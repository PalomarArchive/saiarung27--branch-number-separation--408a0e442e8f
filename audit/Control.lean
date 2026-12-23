module

import BranchSeparation
open Branch
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

def changed (s : List Nat) (x : Word 4) := bits 14 ((s[value x]?.getD 0) / 16)
def changedSeed (s : List Nat) (x : Word 5) := bits 61 (s[value x]?.getD 0)
example : DB (changed (table.set 4 71188)) 9 := by apply checkD; decide +kernel
example : DB (witness 15) 10 := by apply checkD; decide +kernel
example : Good (mat 4 14 cols4) 8 := by apply checked; decide +kernel
example : 8*((14:Int)-10)*(19-14) ≤ 160 := by decide +kernel
example : DB (changedSeed (seedRows.set 0 209215870591827968)) 34 := by apply checkD; decide +kernel
example : Good (mat 5 15 cols5) 9 := by apply checked; decide +kernel
