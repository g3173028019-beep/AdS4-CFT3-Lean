import AdS4CFT3.ThermalHairHomogeneousCommonBFTransfer

/-!
# Affine integrable two-row BF tail energy estimate

An inhomogeneous actual static BF transfer has rows bounded
by C/r² times (|Y|+|N|+1), rather than the homogeneous state
norm. Including the constant coordinate 1 gives the
positive energy E=1+|Y|²+|N|². Its derivative is bounded
by 6C E/r². A genuine integrating factor bounds E globally
on the UV tail; no prior bound on the forced solution is
assumed. This is the estimate needed for strong BF traces
with an independent thermal source.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter MeasureTheory Complex ComplexConjugate
open scoped Topology

theorem integrable_tail_positive_energy_bound {a C:ℝ}
    (ap:0<a) (Cp:0≤C) {E q:ℝ→ℝ}
    (pos:∀r≥a,0≤E r) (D:∀r≥a,HasDerivAt E (q r) r)
    (upper:∀r≥a,q r≤C/r^2*E r):
    ∀r≥a,E r≤E a*Real.exp (C/a):=by
  let W:=fun r=>E r*Real.exp (C/r)
  have Wj(r:ℝ)(hr:a≤r):HasDerivAt W (Real.exp (C/r)*(q r-C/r^2*E r)) r:=by
    have rn:r≠0:=(ap.trans_le hr).ne'
    have inv:HasDerivAt (fun t:ℝ=>C/t) (-(C/r^2)) r:=by
      apply ((hasDerivAt_const r C).div (hasDerivAt_id' r) rn).congr_deriv
      ring
    apply ((D r hr).fun_mul inv.exp).congr_deriv
    ring
  have anti:AntitoneOn W (Ici a):=by
    apply antitoneOn_of_deriv_nonpos (convex_Ici a) (fun r hr=>(Wj r hr).continuousAt.continuousWithinAt)
    · intro r hr
      rw [interior_Ici] at hr
      exact (Wj r hr.le).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Ici] at hr
      rw [(Wj r hr.le).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (sub_nonpos.mpr (upper r hr.le))
  intro r hr
  have one:1≤Real.exp (C/r):=by
    rw [←Real.exp_zero]
    exact Real.exp_le_exp.mpr (div_nonneg Cp (ap.trans_le hr).le)
  calc
    E r=E r*1:=by ring
    _ ≤ W r:=mul_le_mul_of_nonneg_left one (pos r hr)
    _ ≤ W a:=anti (mem_Ici.mpr le_rfl) hr hr

theorem affine_pair_norm_sq_upper (C:ℝ) (Cp:0≤C) (x y dx dy:ℂ)
    (X:‖dx‖≤C*(‖x‖+‖y‖+1)) (Y:‖dy‖≤C*(‖x‖+‖y‖+1)):
    2*((conj x*dx).re+(conj y*dy).re)≤6*C*(1+Complex.normSq x+Complex.normSq y):=by
  have re(z:ℂ):z.re≤‖z‖:=(le_abs_self _).trans (Complex.abs_re_le_norm _)
  have xp:(conj x*dx).re≤‖x‖*‖dx‖:=by simpa only [norm_mul,Complex.norm_conj] using re (conj x*dx)
  have yp:(conj y*dy).re≤‖y‖*‖dy‖:=by simpa only [norm_mul,Complex.norm_conj] using re (conj y*dy)
  have a:=xp.trans (mul_le_mul_of_nonneg_left X (norm_nonneg _))
  have b:=yp.trans (mul_le_mul_of_nonneg_left Y (norm_nonneg _))
  have sq:(‖x‖+‖y‖)*(‖x‖+‖y‖+1)≤3*(1+‖x‖^2+‖y‖^2):=by
    nlinarith [sq_nonneg (‖x‖-‖y‖),sq_nonneg (‖x‖-1),sq_nonneg (‖y‖-1)]
  calc
    _ ≤ 2*(‖x‖*(C*(‖x‖+‖y‖+1))+‖y‖*(C*(‖x‖+‖y‖+1))):=
      mul_le_mul_of_nonneg_left (add_le_add a b) (by norm_num)
    _ = (2*C)*((‖x‖+‖y‖)*(‖x‖+‖y‖+1)):=by ring
    _ ≤ (2*C)*(3*(1+‖x‖^2+‖y‖^2)):=mul_le_mul_of_nonneg_left sq (by positivity)
    _ = _ :=by rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq];ring

theorem affine_two_trace_tail_norm_bound {a C:ℝ}
    (ap:0<a) (Cp:0≤C) {f n jf jn:ℝ→ℂ}
    (F:∀r≥a,HasDerivAt f (jf r) r) (N:∀r≥a,HasDerivAt n (jn r) r)
    (B:∀r≥a,‖jf r‖≤C/r^2*(‖f r‖+‖n r‖+1)∧
      ‖jn r‖≤C/r^2*(‖f r‖+‖n r‖+1)):
    ∀r≥a,1+Complex.normSq (f r)+Complex.normSq (n r)≤
      (1+Complex.normSq (f a)+Complex.normSq (n a))*Real.exp (6*C/a):=by
  let E:=fun r=>1+Complex.normSq (f r)+Complex.normSq (n r)
  let q:=fun r=>2*((conj (f r)*jf r).re+(conj (n r)*jn r).re)
  have D(r:ℝ)(hr:a≤r):HasDerivAt E (q r) r:=by
    apply (((homogeneous_normSq_jet (F r hr)).const_add 1).fun_add (homogeneous_normSq_jet (N r hr))).congr_deriv
    unfold q
    ring
  have bound(r:ℝ)(hr:a≤r):q r≤(6*C)/r^2*E r:=by
    have h:=affine_pair_norm_sq_upper (C/r^2) (by positivity) (f r) (n r) (jf r) (jn r)
      (B r hr).1 (B r hr).2
    unfold E q
    convert h using 1 <;> ring
  exact integrable_tail_positive_energy_bound ap (mul_nonneg (by norm_num) Cp)
    (fun r hr=>add_nonneg (add_nonneg zero_le_one (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _)) D bound

#print axioms affine_two_trace_tail_norm_bound
end AdS4CFT3.Scalar.Thermal.Homogeneous
