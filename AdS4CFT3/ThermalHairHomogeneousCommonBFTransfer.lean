import AdS4CFT3.ThermalHairPolarUniformBoundaryTrace
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Common quantitative BF transfer for the full two-row integrable system

The homogeneous exact logarithm-subtracted BF system has both diagonal
and off-diagonal entries, in contrast with a transfer based on an
assumed nonzero reference solution. If both derivative rows satisfy
a common C/r² norm bound times the state norm, its positive quadratic
norm is bounded by an explicit integrating-factor comparison, without
assuming a priori boundedness. This supplies a common integrable
derivative envelope for every frequency in a bounded window; the
existing genuine terminal theorem then gives finite traces, analytic
frequency dependence, and the power margin needed by the strong
logarithmic normal BF condition.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter MeasureTheory Complex ComplexConjugate
open Polar.UniformBoundary
open scoped Topology

theorem homogeneous_normSq_jet {f:ℝ→ℂ} {r:ℝ} {v:ℂ}
    (J:HasDerivAt f v r):
    HasDerivAt (fun t=>Complex.normSq (f t)) (2*(conj (f r)*v).re) r:=by
  have R:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt r J
  have I:=Complex.imCLM.hasFDerivAt.comp_hasDerivAt r J
  apply ((R.fun_mul R).fun_add (I.fun_mul I)).congr_deriv
  simp only [Function.comp_apply,Complex.reCLM_apply,Complex.imCLM_apply,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem pair_norm_sq_upper (C:ℝ) (Cp:0≤C) (x y dx dy:ℂ)
    (X:‖dx‖≤C*(‖x‖+‖y‖)) (Y:‖dy‖≤C*(‖x‖+‖y‖)):
    2*((conj x*dx).re+(conj y*dy).re)≤4*C*(Complex.normSq x+Complex.normSq y):=by
  have re(z:ℂ):z.re≤‖z‖:=(le_abs_self _).trans (Complex.abs_re_le_norm _)
  have xp:(conj x*dx).re≤‖x‖*‖dx‖:=by
    simpa only [norm_mul,Complex.norm_conj] using re (conj x*dx)
  have yp:(conj y*dy).re≤‖y‖*‖dy‖:=by
    simpa only [norm_mul,Complex.norm_conj] using re (conj y*dy)
  have a:=xp.trans (mul_le_mul_of_nonneg_left X (norm_nonneg _))
  have b:=yp.trans (mul_le_mul_of_nonneg_left Y (norm_nonneg _))
  have sq: (‖x‖+‖y‖)^2≤2*(‖x‖^2+‖y‖^2):=by nlinarith [sq_nonneg (‖x‖-‖y‖)]
  calc
    _ ≤ 2*(‖x‖*(C*(‖x‖+‖y‖))+‖y‖*(C*(‖x‖+‖y‖))):=
      mul_le_mul_of_nonneg_left (add_le_add a b) (by norm_num)
    _ = 2*C*(‖x‖+‖y‖)^2:=by ring
    _ ≤ 2*C*(2*(‖x‖^2+‖y‖^2)):=mul_le_mul_of_nonneg_left sq (by positivity)
    _ = _ :=by rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq];ring

theorem actual_two_trace_tail_norm_bound {c C K:ℝ}
    (cp:0<c) (Cp:0≤C) (Kp:0≤K)
    {f n jf jn:ℝ→ℂ}
    (F:∀r≥c,HasDerivAt f (jf r) r) (N:∀r≥c,HasDerivAt n (jn r) r)
    (B:∀r≥c,‖jf r‖≤C/r^2*(‖f r‖+‖n r‖)∧‖jn r‖≤C/r^2*(‖f r‖+‖n r‖))
    (base:Complex.normSq (f c)+Complex.normSq (n c)≤K):
    ∀r≥c,Complex.normSq (f r)+Complex.normSq (n r)≤K*Real.exp (4*C/c):=by
  let E:=fun r=>Complex.normSq (f r)+Complex.normSq (n r)
  let W:=fun r=>E r*Real.exp (4*C/r)
  let Q:=fun r=>2*((conj (f r)*jf r).re+(conj (n r)*jn r).re)
  have Ej(r:ℝ)(hr:c≤r):HasDerivAt E (Q r) r:=by
    apply ((homogeneous_normSq_jet (F r hr)).add (homogeneous_normSq_jet (N r hr))).congr_deriv
    unfold Q
    ring
  have Qb(r:ℝ)(hr:c≤r):Q r≤4*C/r^2*E r:=by
    have h:=pair_norm_sq_upper (C/r^2) (by positivity) (f r) (n r) (jf r) (jn r)
      (B r hr).1 (B r hr).2
    unfold Q E
    convert h using 1 <;> ring
  have Wj(r:ℝ)(hr:c≤r):HasDerivAt W
      (Real.exp (4*C/r)*(Q r-(4*C/r^2)*E r)) r:=by
    have rn:r≠0:=(cp.trans_le hr).ne'
    have inv:HasDerivAt (fun t:ℝ=>4*C/t) (-(4*C/r^2)) r:=by
      apply (hasDerivAt_const r (4*C)).div (hasDerivAt_id' r) rn |>.congr_deriv
      ring
    apply ((Ej r hr).fun_mul inv.exp).congr_deriv
    ring
  have mono:AntitoneOn W (Ici c):=by
    apply antitoneOn_of_deriv_nonpos (convex_Ici c)
      (fun r hr=>(Wj r hr).continuousAt.continuousWithinAt)
    · intro r hr
      rw [interior_Ici] at hr
      exact (Wj r hr.le).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Ici] at hr
      rw [(Wj r hr.le).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (sub_nonpos.mpr (Qb r hr.le))
  intro r hr
  have pos:0≤E r:=add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  have one:1≤Real.exp (4*C/r):=by
    rw [←Real.exp_zero]
    exact Real.exp_le_exp.mpr (div_nonneg (mul_nonneg (by norm_num) Cp) (cp.trans_le hr).le)
  have cmp:=mono (show c∈Ici c from mem_Ici.mpr le_rfl) (show r∈Ici c from hr) hr
  calc
    E r=E r*1:=by ring
    _ ≤ W r:=mul_le_mul_of_nonneg_left one pos
    _ ≤ W c:=cmp
    _ ≤ K*Real.exp (4*C/c):=mul_le_mul_of_nonneg_right base (Real.exp_nonneg _)

theorem actual_two_trace_common_normal {c C K:ℝ}
    (cp:0<c) (Cp:0≤C) (Kp:0≤K)
    {Ω:Set ℂ} {f n jf jn:ℝ→ℂ→ℂ}
    (F:∀z∈Ω,∀r≥c,HasDerivAt (fun t=>f t z) (jf r z) r)
    (N:∀z∈Ω,∀r≥c,HasDerivAt (fun t=>n t z) (jn r z) r)
    (B:∀z∈Ω,∀r≥c,‖jf r z‖≤C/r^2*(‖f r z‖+‖n r z‖)∧
      ‖jn r z‖≤C/r^2*(‖f r z‖+‖n r z‖))
    (base:∀z∈Ω,Complex.normSq (f c z)+Complex.normSq (n c z)≤K):
    let H:=C*(K*Real.exp (4*C/c)+2)
    CommonNormal Ω c f jf (fun r=>H/r^2)∧CommonNormal Ω c n jn (fun r=>H/r^2):=by
  let H:=C*(K*Real.exp (4*C/c)+2)
  have E(z:ℂ)(hz:z∈Ω)(r:ℝ)(hr:c≤r):‖f r z‖+‖n r z‖≤K*Real.exp (4*C/c)+2:=by
    have q:=actual_two_trace_tail_norm_bound cp Cp Kp (F z hz) (N z hz) (B z hz) (base z hz) r hr
    rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq] at q
    nlinarith [sq_nonneg (‖f r z‖-1),sq_nonneg (‖n r z‖-1)]
  have bound(z:ℂ)(hz:z∈Ω)(r:ℝ)(hr:c≤r):‖jf r z‖≤H/r^2∧‖jn r z‖≤H/r^2:=by
    have h0:0≤C/r^2:=by positivity
    have mul:=mul_le_mul_of_nonneg_left (E z hz r hr) h0
    have Eq:C/r^2*(K*Real.exp (4*C/c)+2)=H/r^2:=by unfold H;ring
    rw [Eq] at mul
    exact ⟨(B z hz r hr).1.trans mul,(B z hz r hr).2.trans mul⟩
  have inte:IntegrableOn (fun r:ℝ=>H/r^2) (Ioi c):=by
    have J:IntegrableOn (fun r:ℝ=>r^(-2:ℝ)) (Ioi c):=
      integrableOn_Ioi_rpow_of_lt (by norm_num) cp
    have JH:IntegrableOn (fun r:ℝ=>H*r^(-2:ℝ)) (Ioi c):=J.const_mul H
    apply JH.congr_fun _ measurableSet_Ioi
    intro r rr
    change H*r^(-2:ℝ)=H/r^2
    rw [Real.rpow_neg (cp.trans rr).le,Real.rpow_two]
    ring
  exact ⟨⟨F,fun z hz r hr=>(bound z hz r hr).1,inte⟩,
    ⟨N,fun z hz r hr=>(bound z hz r hr).2,inte⟩⟩

theorem common_normal_inverse_square_error {Ω:Set ℂ} {c H:ℝ} (cp:0<c)
    {f j:ℝ→ℂ→ℂ} (N:CommonNormal Ω c f j (fun r=>H/r^2))
    {z:ℂ} (hz:z∈Ω) {r:ℝ} (hr:c≤r):
    ‖terminal f z-f r z‖≤H/r:=by
  have rp:=cp.trans_le hr
  have T:=N.uniform_error hz hr
  have eq:(∫t in Ioi r,H/t^2)=H/r:=by
    calc
      _ = ∫t in Ioi r,H*t^(-2:ℝ):=by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        change H/t^2=H*t^(-2:ℝ)
        rw [Real.rpow_neg (rp.trans ht).le,Real.rpow_two]
        ring
      _ = H/r:=by
        rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) rp]
        norm_num [Real.rpow_neg rp.le]
        ring
  rwa [eq] at T

#print axioms actual_two_trace_tail_norm_bound
#print axioms actual_two_trace_common_normal
#print axioms common_normal_inverse_square_error
end AdS4CFT3.Scalar.Thermal.Homogeneous
