import sys
from fetch import get
for a in sys.argv[1:]:
    r=get('id:'+a)
    if isinstance(r,dict): r=r['results']
    e=r[0]
    print('='*20,a,e.get('time'),'offset',e.get('offset'),'kw',e.get('keyword'))
    print('NAME',e['name']); print('DATA',e['data'][:600])
    for sec in ('comment','formula','example','link','reference','program','xref'):
        for l in e.get(sec,[]):
            if sec in('program','example') and len(l)>300: l=l[:300]
            print(sec.upper()[:4],l[:1500])
    print('AUTHOR',e.get('author'))
