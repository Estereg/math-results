import json,sys,re,urllib.request as U,datetime,pathlib,html
D=pathlib.Path(__file__).resolve().parent.parent
for rid in sys.argv[1:]:
  url='https://zenodo.org/api/records/'+rid
  try: raw=U.urlopen(U.Request(url,headers={'User-Agent':'math-literature-check/1.0'}),timeout=60).read().decode()
  except Exception as e: print(rid,'ERR',e); continue
  (D/'dl-api'/f'zrec-{rid}.json').write_text(raw)
  open(D/'queries.log','a').write(f"{datetime.datetime.now(datetime.UTC).isoformat()}\tzenodo-record\t{rid}\tok\n")
  j=json.loads(raw); m=j['metadata']
  d=re.sub(r'\s+',' ',re.sub('<[^>]+>',' ',html.unescape(m.get('description',''))))
  print('=====',rid,m.get('publication_date'),m.get('title'),[c['name'] for c in m.get('creators',[])])
  print('files:',[(f['key'],f['links']['self']) for f in j.get('files',[])][:6])
  print('related:',m.get('related_identifiers'))
  print(d[:3000])
