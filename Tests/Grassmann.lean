/-
Grassmann core suites (the element layer, the reference kernels and the typed
algebra):

* `props`: algebraic properties over exact coefficients in `E2`-`E4`, `M4`,
  `PGA3`, `CGA3`, `DUAL3` and `TAN2` (`Tests/Grassmann/Props.lean`);
* `kernel`: the plan kernels against DirectSum's blade rules for every operation
  and layout pair, plan strictness and caching (`Tests/Grassmann/Kernel.lean`);
* `golden`: a spot check of dense results against the Julia oracle goldens
  (`oracle/golden/{products,unary,arith}`, read relative to the repository root;
  `Tests/Grassmann/Golden.lean`);
* `types`, `extension`: static result types, storage orders, conversions, Julia
  display, inverses, and the `Kernels` extension point (`Tests/Grassmann/Types.lean`);
* `conformal`: the conformal-model utilities in CGA2–CGA4 (`Tests/Grassmann/Conformal.lean`);
* `identities`: classical identities (trace property of `⟨⟩₀`, antisymmetrised products,
  contraction rules, `antisandwich`, `pseudograde`) in the `props` spaces
  (`Tests/Grassmann/Identities.lean`);
* `metric`: products with a runtime (also non-diagonal) metric against the kernels and the
  outermorphism of a congruence (`Tests/Grassmann/Metric.lean`).
-/
import Tests.Grassmann.Common
import Tests.Grassmann.Props
import Tests.Grassmann.Kernel
import Tests.Grassmann.Golden
import Tests.Grassmann.Types
import Tests.Grassmann.Conformal
import Tests.Grassmann.Projective
import Tests.Grassmann.Identities
import Tests.Grassmann.Metric
import Tests.Grassmann.ExpRegression
import Tests.Grassmann.AlgebraRegression

open GrassmannTests

/-- Run every Grassmann core suite; returns `(passed, failed)`. -/
def Tests.Grassmann.run : IO (Nat × Nat) := do
  let expRegression : IO Tally := pure (ExpRegression.checks.foldl
    (fun tally (cond, msg) => tally.check cond msg) (default : Tally))
  let algebraRegression : IO Tally := pure (AlgebraRegression.checks.foldl
    (fun tally (cond, msg) => tally.check cond msg) (default : Tally))
  let suites : List (String × IO Tally) :=
    [ ("grassmann/props", Props.run), ("grassmann/kernel", Kernel.run),
      ("grassmann/golden", Golden.run),
      ("grassmann/types", Types.run), ("grassmann/basis", Basis.run),
      ("grassmann/extension", Extension.run),
      ("grassmann/conformal", ConformalSuite.run),
      ("grassmann/projective", ProjectiveSuite.run),
      ("grassmann/identities", Identities.run),
      ("grassmann/metric", MetricSuite.run), ("grassmann/exp-regression", expRegression),
      ("grassmann/algebra-regression", algebraRegression) ]
  let mut pass := 0
  let mut fail := 0
  for (name, suite) in suites do
    let t ← suite
    t.report name
    pass := pass + t.pass
    fail := fail + t.fail
  return (pass, fail)
