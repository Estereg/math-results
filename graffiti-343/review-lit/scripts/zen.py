import json,sys,re,urllib.parse as P,urllib.request as U,datetime,pathlib,html,time
D=pathlib.Path(__file__).resolve().parent.parent
q=sys.argv[1]; pages=int(sys.argv[2]) if len(sys.argv)>2 else 2; full='-f' in sys.argv
for page in range(1,pages+1):
  url=f'https://zenodo.org/api/records?size=25&page={page}&sort=mostrecent&q='+P.quote(q)
  try: raw=U.urlopen(U.Request(url,headers={'User-Agent':'math-literature-check/1.0'}),timeout=60).read().decode()
  except Exception as e: print('ERR',e); break
  (D/'dl-api'/('zen-'+re.sub(r'\W+','_',q)[:60]+f'-p{page}.json')).write_text(raw)
  j=json.loads(raw); tot=j['hits']['total']
  open(D/'queries.log','a').write(f"{datetime.datetime.now(datetime.UTC).isoformat()}\tzenodo\t{q} (page {page})\tok\ttotal={tot}\n")
  if page==1: print('total',tot)
  for r in j['hits']['hits']:
    m=r['metadata']; d=re.sub('<[^>]+>',' ',html.unescape(m.get('description','')))
    print('*',r.get('doi'),m.get('publication_date'),'|',m.get('title'),'|',[c['name'] for c in m.get('creators',[])][:3])
    if full: print('   ',re.sub(r'\s+',' ',d)[:1500])
  if page*25>=tot: break
  time.sleep(1.5)
