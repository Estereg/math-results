import json,sys,urllib.parse as P,urllib.request as U,datetime,pathlib,time
D=pathlib.Path(__file__).resolve().parent.parent
for q in sys.argv[1:]:
  url='https://api.zbmath.org/v1/document/_search?'+P.urlencode({'search_string':q,'page':0,'results_per_page':5})
  try: j=json.loads(U.urlopen(U.Request(url,headers={'User-Agent':'math-literature-check/1.0'}),timeout=60).read())
  except Exception as e: print('ERR',q,e); continue
  open(D/'queries.log','a').write(f"{datetime.datetime.now(datetime.UTC).isoformat()}\tzbmath-doc\t{q}\tok\n")
  print('##',q)
  for r in j.get('result',[]):
    src=r.get('source',{}); ser=src.get('series',[{}]); pages=src.get('pages')
    links=[l.get('identifier') for l in r.get('links',[]) if l.get('type') in ('doi','arxiv')]
    t=r.get('title',{}); t=t.get('title') if isinstance(t,dict) else t
    print('  ',r.get('identifier'),r.get('year'),'|',[a.get('name') for a in r.get('contributors',{}).get('authors',[])],'|',t,'|',src.get('source'),'| doi/arxiv',links)
  time.sleep(1)
