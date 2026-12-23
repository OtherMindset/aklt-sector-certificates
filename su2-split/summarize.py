import json, glob, os, csv
rows = []
for fn in sorted(glob.glob('/home/claude/su2/out/*.json')):
    r = json.load(open(fn))
    bl = r['blocks']
    ok_key = 'all_ok' if 'all_ok' in r else 'all_pass'
    lk = 'lift_ok' if 'lift_ok' in bl[0] else 'lift_pass'
    tops = [(b['float_top'], b['J']) for b in bl if b.get('float_top') is not None]
    tmax, Jmax = max(tops)
    rows.append(dict(sector=r['sector'], kind=r['kind'], n=r['n'], k=r['k'], q=r['q'], blocks=len(bl), largest=max(b['m'] for b in bl),
                     sum_m=r['sum_m'], sum_k=r['sum_k'], all_blocks=all(b['B_posdef'] and b[lk] and b['sym'] for b in bl),
                     k_match=all(b['k'] == b['k_exp'] for b in bl), ok=r[ok_key], maxprec=max(b['prec'] for b in bl),
                     top=round(tmax, 5), top_J=Jmax, seconds=r['seconds'], peak_MB=r['peak_rss_MB']))
rows.sort(key=lambda x: (x['kind'] != 'pair', x['n']))
with open('/home/claude/su2/results_22.csv', 'w', newline='') as fh:
    w = csv.DictWriter(fh, fieldnames=list(rows[0])); w.writeheader(); w.writerows(rows)
print(len(rows), 'sectors; all ok:', all(x['ok'] for x in rows))
for x in rows:
    print('%-12s n=%5d k=%4d blocks=%2d largest=%4d sum_m=%5d sum_k=%4d q=%-7s %s prec<=%d top=%.5f (J=%d) %ds' % (
        x['sector'], x['n'], x['k'], x['blocks'], x['largest'], x['sum_m'], x['sum_k'], x['q'], 'PASS' if x['ok'] else 'FAIL', x['maxprec'], x['top'], x['top_J'], x['seconds']))
