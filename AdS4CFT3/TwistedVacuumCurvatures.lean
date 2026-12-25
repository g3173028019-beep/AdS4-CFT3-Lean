import AdS4CFT3.TwistedVacuumCut
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
/-! # Elliptic scalar kernels for the physical finite Bethe variational problem
The radial and angular forces satisfy a genuine local Maxwell relation.
The common positive curvature gives convexity in ordered radii and
concavity in angles; no continuum trial or assumed Hessian is used. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Real Set Filter
def ell (s a:ℝ):ℝ:=Real.pi-2*Real.arctan (Real.sinh s/Real.cos a)
def delta (s a:ℝ):ℝ:=Real.cosh s^2-Real.sin a^2
def crossK (s a:ℝ):ℝ:= -(2*Real.sinh s*Real.sin a)/delta s a
def pureK (s a:ℝ):ℝ:=2*Real.cosh s*Real.cos a/delta s a
theorem delta_alt (s a:ℝ):delta s a=Real.sinh s^2+Real.cos a^2:=by unfold delta;linarith [Real.cosh_sq_sub_sinh_sq s,Real.sin_sq_add_cos_sq a]
theorem delta_pos (s:ℝ){a:ℝ}(ha:angle a):0<delta s a:=by rw [delta_alt];exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (Real.cos_pos_of_mem_Ioo ha))
theorem pure_pos (s:ℝ){a:ℝ}(ha:angle a):0<pureK s a:=div_pos (mul_pos (mul_pos (by norm_num) (Real.cosh_pos _)) (Real.cos_pos_of_mem_Ioo ha)) (delta_pos s ha)
theorem A_factors_pos (s:ℝ){a:ℝ}(ha:angle a):0<Real.cosh s+Real.sin a ∧ 0<Real.cosh s-Real.sin a:=by
  have c:=Real.cos_pos_of_mem_Ioo ha;have tr:=Real.sin_sq_add_cos_sq a
  have l: -1 < Real.sin a:=by nlinarith [Real.neg_one_le_sin a,sq_pos_of_pos c]
  have u: Real.sin a<1:=by nlinarith [Real.sin_le_one a,sq_pos_of_pos c]
  constructor <;>linarith [Real.one_le_cosh s]
theorem deriv_A_s (s:ℝ){a:ℝ}(h:angle a):HasDerivAt (fun x=>A x a) (crossK s a) s:=by
  obtain ⟨u,v⟩:=A_factors_pos s h
  have d:=((((Real.hasDerivAt_cosh s).add_const (Real.sin a)).div ((Real.hasDerivAt_cosh s).sub_const (Real.sin a)) v.ne').log (div_ne_zero u.ne' v.ne'))
  apply d.congr_deriv
  try simp only [Pi.div_apply]
  unfold crossK delta;rw [show Real.cosh s^2-Real.sin a^2=(Real.cosh s+Real.sin a)*(Real.cosh s-Real.sin a) by ring]
  field_simp [v.ne',u.ne'];ring
theorem deriv_A_a (s:ℝ){a:ℝ}(h:angle a):HasDerivAt (A s) (pureK s a) a:=by
  obtain ⟨u,v⟩:=A_factors_pos s h
  have d:=((((Real.hasDerivAt_sin a).const_add (Real.cosh s)).div ((Real.hasDerivAt_sin a).const_sub (Real.cosh s)) v.ne').log (div_ne_zero u.ne' v.ne'))
  apply d.congr_deriv
  try simp only [Pi.div_apply]
  unfold pureK delta;rw [show Real.cosh s^2-Real.sin a^2=(Real.cosh s+Real.sin a)*(Real.cosh s-Real.sin a) by ring]
  field_simp [v.ne',u.ne'];ring
theorem deriv_ell_s (s:ℝ){a:ℝ}(h:angle a):HasDerivAt (fun x=>ell x a) (-pureK s a) s:=by
  have c:=Real.cos_pos_of_mem_Ioo h
  have d:=((((Real.hasDerivAt_sinh s).div_const (Real.cos a)).arctan).const_mul 2).const_sub Real.pi
  apply d.congr_deriv
  try simp only [Pi.div_apply]
  unfold pureK;rw [delta_alt];field_simp [c.ne',show 0<Real.sinh s^2+Real.cos a^2 from by simpa only [←delta_alt] using delta_pos s h] <;>ring
theorem deriv_ell_a (s:ℝ){a:ℝ}(h:angle a):HasDerivAt (ell s) (crossK s a) a:=by
  have c:=Real.cos_pos_of_mem_Ioo h
  have d:=((((hasDerivAt_const a (Real.sinh s)).div (Real.hasDerivAt_cos a) c.ne').arctan).const_mul 2).const_sub Real.pi
  apply d.congr_deriv
  try simp only [Pi.div_apply]
  unfold crossK;rw [delta_alt];field_simp [c.ne',show 0<Real.sinh s^2+Real.cos a^2 from by simpa only [←delta_alt] using delta_pos s h] <;>ring
theorem debt_eq_ell {N:ℕ}{w:Point N}(S:State 1 w)(i j:Fin N):phaseDebt w i j=ell (rpart w i-rpart w j) (apart w i+apart w j):=by
  unfold phaseDebt ell;rw [B_formula (halfangles S i j)]
theorem ell_pos (s:ℝ){a:ℝ}(ha:angle a):0<ell s a:=by
  unfold ell;linarith [Real.arctan_lt_pi_div_two (Real.sinh s/Real.cos a)]
theorem ell_decreasing {a:ℝ}(ha:angle a):Antitone (fun s=>ell s a):=by
  intro s t st
  have e:=Real.arctan_le_arctan_iff.mpr (div_le_div_of_nonneg_right (Real.sinh_le_sinh.mpr st) (Real.cos_pos_of_mem_Ioo ha).le)
  unfold ell;linarith
theorem A_increasing (s:ℝ):StrictMonoOn (A s) (Ioo (-(Real.pi/2)) (Real.pi/2)):=by
  apply strictMonoOn_of_deriv_pos (convex_Ioo ..)
  · intro a ha;exact (deriv_A_a s ha).continuousAt.continuousWithinAt
  · intro a ha;have h:angle a:=interior_subset ha;rw [(deriv_A_a s h).deriv];exact pure_pos s h
open scoped Topology
theorem A_infty {a:ℝ}(ha:angle a):Tendsto (fun s=>A s a) atTop (𝓝 0):=by
  have ch:Tendsto Real.cosh atTop atTop:=by
    rw [tendsto_atTop];intro p;filter_upwards [eventually_ge_atTop (max p (0:ℝ))] with s hs
    exact ((le_max_left _ _).trans hs).trans ((Real.self_le_sinh_iff.mpr ((le_max_right _ _).trans hs)).trans ((le_abs_self _).trans (Real.abs_sinh_lt_cosh s).le))
  have t:Tendsto (fun s=>Real.sin a/Real.cosh s) atTop (𝓝 0):=tendsto_const_nhds.div_atTop ch
  have p:=((tendsto_const_nhds (x:=(1:ℝ))).add t).div ((tendsto_const_nhds (x:=(1:ℝ))).sub t) (by norm_num)
  have q:=p.log (by norm_num)
  have eq(s:ℝ):(1+Real.sin a/Real.cosh s)/(1-Real.sin a/Real.cosh s)=(Real.cosh s+Real.sin a)/(Real.cosh s-Real.sin a):=by
    field_simp [(Real.cosh_pos s).ne',(A_factors_pos s ha).2.ne']
  simpa only [Pi.div_apply,eq,add_zero,sub_zero,div_one,Real.log_one,A] using q
#print axioms deriv_ell_a
#print axioms A_increasing
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy

