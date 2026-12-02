import json,sys,urllib.request as U,datetime,pathlib,hashlib
D=pathlib.Path(__file__).resolve().parent.parent
url=sys.argv[1]; out=sys.argv[2]
raw=U.urlopen(U.Request(url,headers={'User-Agent':'math-literature-check/1.0'}),timeout=60).read().decode()
(D/'dl-api'/out).write_text(raw)
open(D/'queries.log','a').write(f"{datetime.datetime.now(datetime.UTC).isoformat()}\tget\t{url}\tok\n")
