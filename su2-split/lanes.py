# Deterministic split of the 22 large sectors into two lanes balanced by sum_J m_J^3.
import sys; sys.path.insert(0, '/home/claude/su2')
import su2split as S

LARGE = [('pair', ('x', 'pp')), ('pair', ('x', 'x')), ('pair', ('pp', 'pp')),
         ('triple', ('mm', 'x', 'pp')), ('triple', ('mm', 'x', 'x')), ('triple', ('mm', 'pp', 'pp')),
         ('triple', ('pm', 'pm', 'mp')), ('triple', ('pm', 'x', 'mp')), ('triple', ('pm', 'pp', 'mp')),
         ('triple', ('x', 'x', 'mp')), ('triple', ('pp', 'x', 'mp')), ('triple', ('pp', 'pp', 'mp')),
         ('triple', ('pm', 'pm', 'pm')), ('triple', ('pm', 'pm', 'x')), ('triple', ('pm', 'pm', 'pp')),
         ('triple', ('pm', 'x', 'x')), ('triple', ('pm', 'x', 'pp')), ('triple', ('pm', 'pp', 'pp')),
         ('triple', ('x', 'x', 'x')), ('triple', ('x', 'x', 'pp')), ('triple', ('pp', 'x', 'pp')),
         ('triple', ('pp', 'pp', 'pp'))]

def cost(kind, ts):
    n, k, m, kj = S.expected(kind, *ts); return sum(v**3 for v in m.values())

def lanes(done=()):
    todo = sorted([s for s in LARGE if s not in done], key=lambda s: -cost(*s))
    L = [[], []]; c = [0, 0]
    for s in todo:
        i = 0 if c[0] <= c[1] else 1; L[i].append(s); c[i] += cost(*s)
    return L, c
