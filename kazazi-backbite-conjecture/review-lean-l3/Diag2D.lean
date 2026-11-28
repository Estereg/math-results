import Kazazi.L3Cert.Step2D.P00
open Kazazi Kazazi.Calc Kazazi.KL Kazazi.L3Cert.Step2D.P00

/-! Diagnosis of the accepted Step2D-chain corruption (diagnostic `#eval` only, not a proof). -/

def Y0 : List Item := [(0,false),(1,false),(2,false),(3,false),(4,false),(5,false)]
def kids := splitKids .dirac x0 Y0 (0,false) (5,true)
#eval kids.length
#eval kids.map contra
def W3 := kids.getD 2 x0
def W3a := (nameChildren W3 0 false).getD 0 x0
def W3b := (nameChildren W3a 5 true).getD 0 x0
#eval (contra W3, contra W3a, contra W3b)
#eval W3b.xArr
#eval W3b.xp
def good : List Item := [(1,false),(0,false),(5,false),(4,false),(3,false),(2,false)]
def bad  : List Item := [(1,true),(0,false),(5,false),(4,false),(3,false),(2,false)]
#eval (W3b.size, W3b.kinds)
#eval (validArr W3b good, validArr W3b bad)
#eval (jdist W3b W3b.xArr bad, jdist W3b bad [(1,false),(0,false),(5,false),(4,false),(2,false),(3,false)])
#eval (consec W3b good, consec W3b bad)
-- candidate meaningful corruption: swap items 1 and 5 in the 2nd arrangement
def bad2 : List Item := [(5,false),(0,false),(1,false),(4,false),(3,false),(2,false)]
#eval (validArr W3b bad2, jdist W3b W3b.xArr bad2)
-- the uncorrupted certificate checks, and checking it at level 0 fails (the level matters)
#eval (checkM .dirac 1 [] x0 c0, checkM .dirac 0 [] x0 c0)
