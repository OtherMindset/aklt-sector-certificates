"""Add `set_option maxHeartbeats 0` to the generated modules of one block that are not built yet.

maxHeartbeats limits only the elaborator's work; it plays no part in the kernel check and changes
no statement or axiom. The largest chunk statements of the order-1,915 and order-1,925 blocks
exceeded the default limit (200000) while being elaborated (module C164 of t_pp_pp_pp_J3).
Modules that already have a build marker are left untouched, so the source hashes the scheduler
records at the end are those of the files Lean compiled. The module being built is skipped.

usage: python3 -I gen/no_heartbeat_limit.py <block> [<module being built>]
"""
import os, re, sys

ROOT = os.environ.get("CERT_ROOT", "/home/claude/lean7-sectors")
name = sys.argv[1]
skip = set(sys.argv[2:])
d = os.path.join(ROOT, "certs", "Cert", name)
marks = os.path.join(ROOT, "state", name, "mods")
LINE = "set_option maxHeartbeats 0"
done = set(f[:-5] for f in os.listdir(marks)) if os.path.isdir(marks) else set()
patched = kept = 0
for f in sorted(os.listdir(d)):
    if not f.endswith(".lean"):
        continue
    m = f[:-5]
    if m in done or m in skip or m == "Readback":
        kept += 1
        continue
    p = os.path.join(d, f)
    src = open(p).read()
    if re.search(r"^" + re.escape(LINE) + r"$", src, re.M):
        kept += 1
        continue
    lines = src.split("\n")
    last_import = max([i for i, l in enumerate(lines) if l.startswith("import ")], default=-1)
    lines.insert(last_import + 1, "\n" + LINE if last_import >= 0 else LINE)
    tmp = p + ".tmp"
    open(tmp, "w").write("\n".join(lines))
    os.replace(tmp, p)
    patched += 1
print("block %s: patched %d modules, left %d (built, being built, or already set)" % (name, patched, kept))
