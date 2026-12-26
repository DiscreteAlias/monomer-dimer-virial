from math import isqrt,log2

def prime(q):
 return q>1 and all(q%d for d in range(2,isqrt(q)+1))

for q,h5,h7 in [(937,17,14),(1339567,29,29)]:
 assert prime(q)
 assert q**4>=max(5**h5,7**h7)
 assert q**2>7**7 and q+1>2*(180-1)
 assert all(2*r*max(1,q+1-2*r)>=q+1 for r in range(1,q))
 C=6*q**3*(q*q-1)
 print("Conic", q, "C", f"{C:,}", "log2",log2(C))

