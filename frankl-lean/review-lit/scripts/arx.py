import sys,xml.etree.ElementTree as E
ns={'a':'http://www.w3.org/2005/Atom','x':'http://arxiv.org/schemas/atom'}
t=E.parse(sys.argv[1])
full = len(sys.argv)>2
r=t.getroot()
tr=r.find('{http://a9.com/-/spec/opensearch/1.1/}totalResults')
if tr is not None: print('TOTAL', tr.text)
for e in t.findall('a:entry',ns):
  ti=e.find('a:title',ns)
  if ti is None: continue
  au=', '.join(a.find('a:name',ns).text for a in e.findall('a:author',ns))
  jr=e.find('x:journal_ref',ns); dd=e.find('x:doi',ns)
  print(e.find('a:id',ns).text.split('/abs/')[-1], '|', ' '.join(ti.text.split()), '|', e.find('a:published',ns).text[:10], '|', au, '|', (jr.text if jr is not None else ''), (dd.text if dd is not None else ''))
  if full: print('   ', ' '.join(e.find('a:summary',ns).text.split())[:1500])
