import OplomoFormal

open OplomoFormal.ColombiaCDT
open OplomoFormal.MexicoCAT

def main : IO Unit := do
  IO.println "=== OplomoFormal Lean 4.36.0 Exact Verification Grid ==="
  let principals := [10000000, 50000000]
  let rates := [1000, 1150] -- 10.00% and 11.50% E.A.
  let terms := [30, 90, 180, 360, 365, 540]
  IO.println "principal,rate_bp,days,gross_365,ret_365,net_365,gross_360,ret_360,net_360,linear_365,linear_360"
  for p in principals do
    for r in rates do
      for d in terms do
        let o := simulateCdtOfficial365 p r d
        let c := simulateCdtCommercial360 p r d
        let l365 := linearGrossRound p r d 365
        let l360 := linearGrossRound p r d 360
        IO.println s!"{p},{r},{d},{o.gross},{o.retefuente},{o.netInterest},{c.gross},{c.retefuente},{c.netInterest},{l365},{l360}"
