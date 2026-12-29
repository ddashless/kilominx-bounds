exec(open('geo.py').read().split("with open('geo.txt'")[0])
# 120 elements of Ih as face perms; first 60 = G in geo.txt order, 60+i = G[i]*central inversion
anti=tuple(int(np.argmin(ico@v)) for v in ico)
A=G+[tuple(g[anti[i]] for i in range(12)) for g in G]
ia={g:i for i,g in enumerate(A)}
with open('geo2.txt','w') as o:
    for a in A:o.write(' '.join(str(ia[tuple(a[b[i]] for i in range(12))]) for b in A)+'\n')
    base=ver[0]
    # stabiliser of base corner as a set (order 6)
    st=[i for i,a in enumerate(A) if frozenset(a[f] for f in base)==frozenset(base)]
    o.write(' '.join(map(str,st))+'\n')
    o.write(' '.join(str(vi[frozenset(a[f] for f in base)]) for a in A)+'\n')
    assert len(st)==6
