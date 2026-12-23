# Driver: SU(2)-split one sector of the kagome certificate and certify every highest-weight block.
# Usage (in a cell): run(kind, ts, outdir)  -> writes <outdir>/<name>.json and returns the record.
import sys, json, time, os, resource
sys.path.insert(0, '/home/claude/su2')
import numpy as np
import su2split as S

def name_of(kind, ts):
    return '-'.join(ts) if kind == 'pair' else '(%s,%s)|%s' % ts

def float_top(BJ, CJ, rho, one_tol=1e-9):
    """Exploration only: largest eigenvalue of B^-1 C below 1 (floating point)."""
    import scipy.linalg as sl
    def tf(a):
        mb = max(abs(int(x)).bit_length() for x in a.flatten()); sh = max(0, mb - 900)
        return np.array([float(int(x) >> sh) if x >= 0 else -float((-int(x)) >> sh) for x in a.flatten()]).reshape(a.shape), sh
    Bf, sb = tf(BJ); Cf, sc = tf(CJ)
    ev = sl.eigh(Cf, Bf, eigvals_only=True)*2.0**(sc - sb)/rho
    below = ev[ev < 1 - one_tol]
    return float(below.max()) if len(below) else None

def run(kind, ts, outdir='/home/claude/su2/out', explore=True):
    os.makedirs(outdir, exist_ok=True)
    t0 = time.time(); name = name_of(kind, ts)
    n_exp, k_exp, m_exp, kJ_exp = S.expected(kind, *ts)
    qn, qd = (49, 1600) if kind == 'pair' else (1, 20)
    logl = []
    rec = dict(sector=name, kind=kind, types=list(ts), n=n_exp, k=k_exp, q='%d/%d' % (qn, qd), blocks=[], log=logl)
    base = name.replace('|', '_').replace('(', '').replace(')', '').replace(',', '_')
    part = os.path.join(outdir, base + '.partial.jsonl')
    if os.path.exists(part):   # resume after a restart: keep finished blocks, compute the others
        rec['blocks'] = [json.loads(l) for l in open(part) if l.strip()]
        for b in rec['blocks']:   # records written before the key was renamed
            if 'lift_pass' in b: b['lift_ok'] = b.pop('lift_pass')
        rec['resumed_blocks'] = [b['J'] for b in rec['blocks']]
    todoJ = [J for J in sorted(m_exp) if J not in {b['J'] for b in rec['blocks']}]
    t_split = 0.0
    tb = time.time()
    for J, BJ, CJ, rho in S.split_iter(kind, *ts, Js=todoJ, log=lambda s: logl.append((round(time.time() - t0, 1), s))):
        rec['rho_bits'] = rho.bit_length(); t_split += time.time() - tb; tb = time.time()
        r = S.certify_block(BJ, CJ, rho, qn, qd, kJ_exp.get(J, 0))
        r['J'] = J; r['m_exp'] = m_exp[J]
        if explore: r['float_top'] = float_top(BJ, CJ, rho)
        r['seconds'] = round(time.time() - tb, 1)
        rec['blocks'].append(r); del BJ, CJ; tb = time.time()
        with open(part, 'a') as fh: fh.write(json.dumps(r) + '\n')
        print(name, 'J=%d m=%d k=%d (exp %d) B_posdef=%s lift_ok=%s prec=%d top=%s %.0fs' % (
            J, r['m'], r['k'], r['k_exp'], r['B_posdef'], r['lift_ok'], r['prec'], r.get('float_top'), r['seconds']), flush=True)
    rec['blocks'].sort(key=lambda b: b['J']); bl = rec['blocks']
    assert sorted(b['J'] for b in bl) == sorted(m_exp), ("block spins", sorted(b['J'] for b in bl), sorted(m_exp))
    rec['split_seconds'] = round(t_split, 1)
    rec['sum_m'] = sum(b['m'] for b in bl); rec['sum_k'] = sum(b['k'] for b in bl)
    rec['all_ok'] = all(b['B_posdef'] and b['lift_ok'] and b['sym'] and b['m'] == b['m_exp'] and b['k'] == b['k_exp'] for b in bl) \
        and rec['sum_m'] == n_exp and rec['sum_k'] == k_exp
    rec['seconds'] = round(time.time() - t0, 1)
    rec['peak_rss_MB'] = round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1024)
    rec['max_float_top'] = max([b['float_top'] for b in bl if b.get('float_top') is not None], default=None)
    fn = os.path.join(outdir, base + '.json')
    json.dump(rec, open(fn, 'w'), indent=1)
    print('SECTOR', name, 'n=%d sum_m=%d k=%d sum_k=%d ALL_OK=%s max_top=%s split %.0fs total %.0fs peak %d MB' % (
        n_exp, rec['sum_m'], k_exp, rec['sum_k'], rec['all_ok'], rec['max_float_top'], t_split, rec['seconds'], rec['peak_rss_MB']), flush=True)
    return rec
