module

public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import QatlibQuantumCircuits.Concepts.Zx.GreenSpider

/-! # Differentiating the one-legged green spider

Wang, Yeung and Koch, arXiv:2201.13250v7, Lemma 11.
-/

@[expose] public section

namespace QatlibQuantumCircuits.AnalyticZx24

/-- The exponential of a real differentiable phase obeys the complex chain rule. -/
theorem phase_hasDerivAt {f : ℝ → ℝ} {df point : ℝ} (h : HasDerivAt f df point) :
    HasDerivAt (fun t => Complex.exp (Complex.I * (f t : ℂ)))
      ((df : ℂ) * (Complex.I * Complex.exp (Complex.I * (f point : ℂ)))) point := by
  have a : HasDerivAt (fun t : ℂ => Complex.I * t) Complex.I (f point : ℂ) := by
    simpa using (hasDerivAt_id (f point : ℂ)).const_mul Complex.I
  have b := ((Complex.hasDerivAt_exp (Complex.I * (f point : ℂ))).comp (f point : ℂ) a).comp_ofReal
  simpa [Function.comp_def, mul_comm, Complex.real_smul] using b.scomp point h

/-- In the one-wire green spider, all derivative entries vanish except the all-one
diagonal coefficient. -/
theorem green_spider_entry_hasDerivAt {f : ℝ → ℝ} {df point : ℝ} (h : HasDerivAt f df point)
    (i j : Bool) :
    HasDerivAt (fun t => Zx.wire (Complex.exp (Complex.I * (f t : ℂ))) i j)
      (if i && j then (df : ℂ) * (Complex.I * Complex.exp (Complex.I * (f point : ℂ))) else 0) point := by
  cases i <;> cases j
  · simpa [Zx.wire] using (hasDerivAt_const point (1 : ℂ))
  · simpa [Zx.wire] using (hasDerivAt_const point (0 : ℂ))
  · simpa [Zx.wire] using (hasDerivAt_const point (0 : ℂ))
  · simpa [Zx.wire] using phase_hasDerivAt h

end QatlibQuantumCircuits.AnalyticZx24
