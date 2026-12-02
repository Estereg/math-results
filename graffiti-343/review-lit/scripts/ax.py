import sys,re,urllib.parse as P,urllib.request as U,datetime,pathlib,time
D=pathlib.Path(__file__).resolve().parent.parent
q=sys.argv[1]; n=sys.argv[2] if len(sys.argv)>2 else '100'; grep=sys.argv[3] if len(sys.argv)>3 else None
url=f'https://export.arxiv.org/api/query?search_query={P.quote(q)}&max_results={n}&sortBy=submittedDate'
for t in range(4):
  try: raw=U.urlopen(U.Request(url,headers={'User-Agent':'math-literature-check/1.0'}),timeout=60).read().decode(); break
  except Exception as e: print('retry',e); time.sleep(8)
(D/'dl-api'/('ax-'+re.sub(r'\W+','_',q)[:70]+'.xml')).write_text(raw)
tot=re.findall(r'<opensearch:totalResults[^>]*>(\d+)',raw)
open(D/'queries.log','a').write(f"{datetime.datetime.now(datetime.UTC).isoformat()}\tarxiv\t{q}\tok\ttotal={tot}\n")
print('==',q,'total',tot)
for ent in raw.split('<entry>')[1:]:
  g=lambda tag: re.sub(r'\s+',' ',(re.search(f'<{tag}>(.*?)</{tag}>',ent,re.S) or [None,''])[1])
  t,a,i,dt=g('title'),g('summary'),g('id'),g('published')[:10]
  au='; '.join(re.findall(r'<name>(.*?)</name>',ent))
  if grep and not re.search(grep,t+' '+a,re.I): 
    print('  -',i,dt,'|',t[:110]); continue
  print('  *',i,dt,'|',au[:80],'|',t); 
  if grep: print('      ',a[:900])
