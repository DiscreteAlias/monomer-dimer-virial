"""Optional exact cross-check against the other checker, kept outside independent.py."""
import runpy
from walks import compute
P,D,C=compute()
m=runpy.run_path('../dim26_analytic/verify4.py',run_name='__main__')
assert m['POLYS']==[list(q) for j,q in P.items() if j>=6] and C==m['C']
print('Exact polynomial coefficient comparison passed')
print('Exact contour max',max(k[2] for k in m['perimeter']), 'min margin',min(k[3] for k in m['perimeter']))
print('Exact access max',max(k[2] for k in m['access']), 'scale',m['B'])
print('Stricter settings in the original checker')
m=runpy.run_path('../dim26_analytic/verify4.py',run_name='__main__',init_globals={'STRICT':True})
assert m['RHO']==9932*m['I']//10
assert min(k[3] for k in m['perimeter'])>3*m['I']//2
print('Exact contour max',max(k[2] for k in m['perimeter']), 'min margin',min(k[3] for k in m['perimeter']))
print('Exact access max',max(k[2] for k in m['access']), 'scale',m['B'])
