import json,sys,urllib.parse as P,urllib.request as U,datetime,pathlib,time
D=pathlib.Path(__file__).resolve().parent.parent
q=sys.argv[1]; cur=None; allr=[]
for _ in range(20):
  url='https://data.palomar-registry.org/api/v1/results?'+P.urlencode({'q':q,**({'cursor':cur} if cur else {})})
  j=json.loads(U.urlopen(U.Request(url,headers={'User-Agent':'math-literature-check/1.0'}),timeout=60).read())
  allr+=j.get('entries',[]); cur=j.get('next')
  if not cur: break
  time.sleep(0.5)
open(D/'queries.log','a').write(f"{datetime.datetime.now(datetime.UTC).isoformat()}\tpalomar\t{q}\tok\tn={len(allr)}\n")
(D/'dl-web'/('palomar_all_'+q.replace(' ','_')+'.json')).write_text(json.dumps(allr))
print(q,len(allr))
for e in allr: print(' ',e.get('id'),'|',str(e.get('title'))[:140],'|',(e.get('repository') or {}).get('repository') if isinstance(e.get('repository'),dict) else e.get('repository'))
