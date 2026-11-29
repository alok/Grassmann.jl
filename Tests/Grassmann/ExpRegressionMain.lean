import Tests.Grassmann.ExpRegression

def main : IO Unit := do
  let checks := GrassmannTests.ExpRegression.checks
  let failures := checks.filter (fun c => !c.1)
  for (_, message) in failures do IO.eprintln message
  IO.println s!"exp regression: {checks.size - failures.size} passed, {failures.size} failed"
  if !failures.isEmpty then throw (IO.userError "exponential regression failed")
