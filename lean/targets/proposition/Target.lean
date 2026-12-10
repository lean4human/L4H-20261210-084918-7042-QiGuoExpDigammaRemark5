import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma

noncomputable def qiGuoExpDigammaDefect (x : ℝ) : ℝ :=
  Real.exp (logDeriv Real.Gamma (x + 1)) - x

def wishpool_target_prop : Prop :=
  ∀ (k : ℕ) (x : ℝ), -1 < x →
    0 ≤ (-1 : ℝ) ^ k * iteratedDeriv k qiGuoExpDigammaDefect x
