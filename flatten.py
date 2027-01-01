"""Join the nineteen proof modules, keeping a section for each source file."""
from pathlib import Path
import re
mods=['Base','Boxes','Menu','Checked','Faces','Sound','FullMiddle','Hull','Penalty',
      'Select','Ends','Matches','Family','Optimal','Reduce','Witness','Layers','GlobalResult']
src=[Path('Heddon')/(m+'.lean') for m in mods]+[Path('Heddon.lean')]
imports=[]; parts=[]
for p in src:
 text=p.read_text(encoding='utf-8')
 for d in re.findall(r'^import .*',text,re.M):
  if 'Heddon' not in d and d not in imports:imports.append(d)
 body=re.sub(r'^import .*','',text,flags=re.M).strip()
 ends=body.count('noncomputable section')-len(re.findall('^end$',body,re.M))
 assert ends in (0,1)
 parts.append('/- '+p.as_posix()+' -/\nsection\n'+body+'\n'+'end\n'*(ends+1))
target=Path('standalone/Standalone.lean')
target.parent.mkdir(exist_ok=True)
target.write_text('\n'.join(imports)+'\n\n'+'\n'.join(parts),encoding='utf-8')
