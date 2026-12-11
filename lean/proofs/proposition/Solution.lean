-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.Analytic.QiGuoExpDigamma.Refutation

open ConjectureMachines.Semantics.Riemann.DigammaBinet
open D5.S3.Analytic.QiGuoExpDigamma.Refutation (Q)
open Filter
open scoped Topology

private theorem qiGuo_pos_smooth : ContDiffOn ℝ ⊤ Q (Set.Ioi 0) := by
  intro x hx
  have hx_pos : 0 < x := hx
  let complexExpDigamma : ℂ → ℂ := fun z => Complex.exp (Complex.digamma z)
  let realExpDigamma : ℝ → ℝ := fun s => (complexExpDigamma (s : ℂ)).re
  have hdigamma : AnalyticOnNhd ℂ Complex.digamma {z : ℂ | 0 < z.re} :=
    differentiableOn_digamma_rightHalfPlane.analyticOnNhd
      (isOpen_lt continuous_const Complex.continuous_re)
  have hx_halfplane : ((x + 1 : ℝ) : ℂ) ∈ {z : ℂ | 0 < z.re} := by
    simpa using (show 0 < x + 1 by linarith)
  have hexp : AnalyticAt ℂ complexExpDigamma ((x + 1 : ℝ) : ℂ) :=
    analyticAt_cexp.comp (hdigamma _ hx_halfplane)
  have hsmooth : ContDiffAt ℝ ⊤ realExpDigamma (x + 1) :=
    hexp.contDiffAt.real_of_complex
  have hshift : ContDiffAt ℝ ⊤ (fun t : ℝ => realExpDigamma (t + 1) - t) x :=
    (hsmooth.comp (f := fun t : ℝ => t + 1) x
      (contDiffAt_id.add contDiffAt_const)).sub contDiffAt_id
  have hEq : Q =ᶠ[𝓝 x] fun t : ℝ => realExpDigamma (t + 1) - t := by
    filter_upwards [lt_mem_nhds hx_pos] with t ht
    change 0 < t at ht
    have ht_pos : 0 < t + 1 := by linarith
    change Q t = (Complex.exp (Complex.digamma ((t + 1 : ℝ) : ℂ))).re - t
    rw [Q, digamma_ofReal_eq_deriv_log_Gamma ht_pos,
      Real.deriv_log_comp_eq_logDeriv (Real.hasDerivAt_Gamma_of_pos ht_pos).differentiableAt
        (Real.Gamma_pos_of_pos ht_pos).ne', ← Complex.ofReal_exp, Complex.ofReal_re]
  exact (hshift.congr_of_eventuallyEq hEq).contDiffWithinAt

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  unfold wishpool_target_prop at h
  refine D5.S3.Analytic.QiGuoExpDigamma.Refutation.result ?_
  unfold D5.S3.Analytic.QiGuoExpDigamma.Refutation.claim
    D5.S3.Analytic.ExpRatioCM.Defs.CompletelyMonotoneOn
  refine ⟨qiGuo_pos_smooth, ?_⟩
  intro k x hx
  exact h k x (lt_trans (by norm_num : (-1 : ℝ) < 0) hx)
