#!/usr/bin/env python3
"""Check the constants of every spin block's Lean statements, as the kernel elaborated them.

For each block record su2-split/lean-blocks/<block>.readback.txt this reads

  sector_statement : exists Y, PosDefZ (tq*symOf Bz - tc*symOf Cz + kap*sumTo (Y Y^T) kY) nS
  null_statement   : sum_j v_j (rho*symOf Bz - symOf Cz) = 0 for m < kN, i < nN, independence over l < kI
  B_posDef         : PosDefZ (symOf Bz) nB

and checks, exactly, that

  * tq / (tc * rho) = q, with q = 49/1600 for pair sectors and 1/20 for triple sectors,
    rho being the one in the null statement (so qB - C is tested with the same scale
    rho that makes rho*Bz - Cz = rho*(B - C));
  * tc > 0, rho > 0 and kap > 0 (Y is existential, so any positive kap serves);
  * kY = kN = kI = k and nS = nN = nB = n, the counts in the block's record;
  * every statement depends only on propext, Classical.choice and Quot.sound.

A block with k = 0 has no null statement and an empty Y (sumTo ... 0), so its test is
tq*Bz - tc*Cz > 0 alone and its readback prints no rho; there the rho is the one that all
the sector's other blocks carry (checked to be a single value per sector) and whose size
the block's record gives as rho_bits.

A cross-family check proposed this test (aklt-gaps check #my5u588p-n0f9c7).
Writes su2-split/lean-blocks/CONSTANTS.json and prints a summary.
"""
import json, re, sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LB = ROOT / "su2-split" / "lean-blocks"
Q = {"pair": Fraction(49, 1600), "triple": Fraction(1, 20)}
STD = "[propext, Classical.choice, Quot.sound]"

NUM = r"(?:(\d+)\s*\*\s*)?"


def squash(s):
    return re.sub(r"\s+", " ", s)


def parse(block, text):
    t = squash(text)
    b = re.escape(f"Cert.{block}")
    m = re.search(
        rf"{b}\.sector_statement : ∃ Y, PDCert\.PosDefZ \(fun i j => {NUM}PDCert\.SoundS\.symOf {b}\.Bz i j - "
        rf"{NUM}PDCert\.SoundS\.symOf {b}\.Cz i j \+ {NUM}PDCert\.sumTo \(fun l => Y i l \* Y j l\) (\d+)\) (\d+)",
        t)
    if not m:
        raise ValueError("sector_statement not in the expected form")
    tq, tc, kap = (int(g) if g else 1 for g in m.group(1, 2, 3))
    kY, nS = int(m.group(4)), int(m.group(5))
    m = re.search(
        rf"{b}\.null_statement : \(∀ \(i : Nat\), i < (\d+) → ∀ \(m : Nat\), m < (\d+) → PDCert\.sumTo "
        rf"\(fun j => PDCert\.NullP\.vval j m {b}\.nvE \* \({NUM}PDCert\.SoundS\.symOf {b}\.Bz i j - "
        rf"PDCert\.SoundS\.symOf {b}\.Cz i j\)\) (\d+) = 0\) ∧ ∀ \(c : Nat → Int\), \(∀ \(i : Nat\), i < (\d+) → "
        rf"PDCert\.sumTo \(fun l => c l \* PDCert\.NullP\.vval i l {b}\.nvE\) (\d+) = 0\) → ∀ \(l : Nat\), l < (\d+) → c l = 0",
        t)
    if m:
        nN, kN, rho, nN2, nN3, kI, kI2 = m.groups()
        rho = int(rho) if rho else 1
        nN, kN = [int(nN), int(nN2), int(nN3)], [int(kN), int(kI), int(kI2)]
    elif f"Cert.{block}.null_statement" in t:
        raise ValueError("null_statement not in the expected form")
    else:  # k = 0: no null vectors, nothing to state
        rho, nN, kN = None, [], []
    m = re.search(rf"{b}\.B_posDef : PDCert\.PosDefZ \(PDCert\.SoundS\.symOf {b}\.Bz\) (\d+)", t)
    if not m:
        raise ValueError("B_posDef not in the expected form")
    nB = int(m.group(1))
    axioms = {name: (f"'Cert.{block}.{name}' depends on axioms: {STD}" in t)
              for name in ("sector_statement", "null_statement", "B_posDef")}
    if rho is None:
        del axioms["null_statement"]
    return dict(tq=tq, tc=tc, kap=kap, rho=rho, kY=kY, nS=nS, nB=nB, nN=nN, kN=kN, axioms=axioms)


def main():
    rows, problems = [], []
    recs = sorted(p for p in LB.glob("*.json") if p.name not in ("VERIFY.json", "CONSTANTS.json"))
    parsed, sector_rho = [], {}
    for p in recs:
        rec = json.loads(p.read_text())
        try:
            c = parse(rec["block"], (LB / f"{rec['block']}.readback.txt").read_text())
        except Exception as e:  # report, don't stop
            problems.append(f"{rec['block']}: {e}")
            continue
        parsed.append((rec, c))
        if c["rho"] is not None:
            sector_rho.setdefault(rec["sector"], set()).add(c["rho"])
    for sec, rs in sector_rho.items():
        if len(rs) != 1:
            problems.append(f"sector {sec}: its blocks carry {len(rs)} different rho")
    rho_from_sector = 0
    for rec, c in parsed:
        blk, kind, n, k = rec["block"], rec["kind"], rec["n"], rec["k"]
        q = Q[kind]
        bad = []
        if c["rho"] is None:
            if k != 0:
                bad.append("no null statement but k > 0")
            rs = sector_rho.get(rec["sector"], set())
            if len(rs) != 1:
                problems.append(f"{blk}: no rho in its sector's other blocks")
                continue
            c["rho"] = next(iter(rs))
            rho_from_sector += 1
        if c["rho"].bit_length() != rec.get("rho_bits", c["rho"].bit_length()):
            bad.append("rho's size differs from the record's rho_bits")
        if not (c["tc"] > 0 and c["rho"] > 0 and c["kap"] > 0):
            bad.append("a constant is not positive")
        if Fraction(c["tq"], c["tc"] * c["rho"]) != q:
            bad.append(f"tq/(tc*rho) = {Fraction(c['tq'], c['tc'] * c['rho'])} != {q}")
        if not (c["nS"] == c["nB"] == n and all(x == n for x in c["nN"])):
            bad.append("order differs from the record")
        if not (c["kY"] == k and all(x == k for x in c["kN"])):
            bad.append("k differs from the record")
        if not all(c["axioms"].values()):
            bad.append("non-standard axioms")
        problems += [f"{blk}: {b}" for b in bad]
        ratio = Fraction(c["kap"], c["tc"] * c["rho"])
        rows.append(dict(block=blk, kind=kind, n=n, k=k, q=str(q), tc=c["tc"],
                         rho_bits=c["rho"].bit_length(), kap_over_tc_rho=str(ratio),
                         ok=not bad))
    ratios = sorted({r["kap_over_tc_rho"] for r in rows}, key=Fraction)
    out = dict(blocks=len(rows), pairs=sum(r["kind"] == "pair" for r in rows),
               triples=sum(r["kind"] == "triple" for r in rows), sectors=len(sector_rho),
               k0_blocks_rho_from_sector=rho_from_sector,
               kap_over_tc_rho_values=ratios, problems=problems, rows=rows)
    (LB / "CONSTANTS.json").write_text(json.dumps(out, indent=1) + "\n")
    print(f"blocks {out['blocks']} (pairs {out['pairs']}, triples {out['triples']}; sectors {out['sectors']}; "
          f"k=0 blocks with the sector's rho {rho_from_sector}); "
          f"kap/(tc*rho) values: {', '.join(ratios)}; problems {len(problems)}")
    for pr in problems[:20]:
        print("  ", pr)
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
