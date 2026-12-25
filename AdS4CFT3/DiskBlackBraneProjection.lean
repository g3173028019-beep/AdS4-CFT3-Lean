import AdS4CFT3.DiskBlackBraneThermalVolume

/-!
# Projected horizon area and the sharp lower thermal coefficient

Projecting the thermal disk to its boundary radius gives a finite
cutoff-independent lower estimate on its outside segment. The UV
bending cost bounds the radius lost before that segment. For m=r⁹,
the resulting renormalized excess is at least r⁶/2−8r⁴, i.e. the
horizon-density coefficient 1/2 up to a subleading error.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.DiskThermal.BlackBrane

/-- Squared boundary projection radius in units of the chosen disk radius. -/
def projectedSq (u : ℝ→ℝ) (t : ℝ) : ℝ := exp (2*u t)*ang t

theorem projectedSq_d {m : ℝ} {u p : ℝ→ℝ} (s : Extremal m u p) {t : ℝ} (ht : t∈Ioo (0:ℝ) 1) :
    HasDerivAt (projectedSq u) (2*exp (2*u t)*(ang t*p t-t)) t := by
  apply ((((s.tangent t ht).const_mul 2).exp).fun_mul (((hasDerivAt_id' t).fun_pow 2).const_sub 1)).congr_deriv
  unfold ang; ring

theorem below_horizon {scale t u : ℝ} (hscale : 0<scale) (ht : 0<t) (hk : load (scale^3) t u<1) :
    scale*exp u*t<1 := by
  have C : exp (3*u)=exp u^3 := by rw [show 3*u=u+u+u by ring,exp_add,exp_add]; ring
  have E : (scale*exp u*t)^3=load (scale^3) t u := by unfold load; rw [C]; ring
  by_contra n
  have D := pow_le_pow_left₀ (show (0:ℝ)≤1 by norm_num) (le_of_not_gt n) 3
  rw [E] at D
  norm_num at D
  linarith

theorem projected_integrand {scale : ℝ} {u p : ℝ→ℝ} (s : Extremal (scale^3) u p)
    (sp : 0<scale) {t : ℝ} (ht : t∈Ioo (0:ℝ) 1) :
    scale^2*exp (2*u t)*(t-ang t*p t) ≤ lagrangian t (load (scale^3) t (u t)) (p t) := by
  let k := load (scale^3) t (u t)
  have e : k<1 := s.exterior t ⟨ht.1,ht.2.le⟩
  have G : (ang t*p t-t)^2≤gram t k (p t) := by
    unfold gram
    linarith [div_nonneg (mul_nonneg (ang_pos ht).le (sq_nonneg (1+t*p t))) (sub_pos.mpr e).le]
  have S : t-ang t*p t ≤ sqrt (gram t k (p t)) := by
    calc
      _ = -(ang t*p t-t) := by ring
      _ ≤ |ang t*p t-t| := neg_le_abs _
      _ = sqrt ((ang t*p t-t)^2) := (sqrt_sq_eq_abs _).symm
      _ ≤ _ := sqrt_le_sqrt G
  have dec := (extremal_in_sector s (pow_pos sp 3).le ht).decay
  have kr : 0≤loadRatio t k := div_nonneg (load_nonneg (pow_pos sp 3).le ht.1.le _) (taper_pos ht e).le
  have p0 : p t≤0 := dec.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.1.le) kr)
  have B : 0≤t-ang t*p t := sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos (ang_pos ht).le p0).trans ht.1.le)
  have H := below_horizon sp ht.1 e
  have Q : scale^2*exp (2*u t)*t^2 ≤ 1 := by
    rw [show 2*u t=u t+u t by ring,exp_add]
    have X := pow_le_pow_left₀ (mul_nonneg (mul_nonneg sp.le (exp_pos _).le) ht.1.le) H.le 2
    nlinarith [show (scale*exp (u t)*t)^2=scale^2*(exp (u t)*exp (u t))*t^2 by ring]
  unfold lagrangian
  apply (le_div_iff₀ (sq_pos_of_pos ht.1)).mpr
  calc
    _ = (scale^2*exp (2*u t)*t^2)*(t-ang t*p t) := by ring
    _ ≤ 1*(t-ang t*p t) := mul_le_mul_of_nonneg_right Q B
    _ ≤ _ := by simpa using S

theorem projected_cutoff_lower {scale e : ℝ} {u p : ℝ→ℝ} (s : Extremal (scale^3) u p)
    (sp : 0<scale) (he : e∈Ioo (0:ℝ) 1) :
    1-1/e+scale^2*projectedSq u e/2 ≤ excessArea (scale^3) u p := by
  let m := scale^3
  have hm : 0<m := pow_pos sp 3
  let F (t : ℝ) := partialArea m u p t-1/t+scale^2*projectedSq u t/2
  have sub : Icc e 1 ⊆ Icc (0:ℝ) 1 := fun _ h=>⟨he.1.le.trans h.1,h.2⟩
  have C : ContinuousOn (projectedSq u) (Icc e 1) :=
    (continuous_exp.comp_continuousOn (continuousOn_const.mul (s.continuous.mono sub))).mul path_ang_cont.continuousOn
  have d {t : ℝ} (ht : t∈Ioo e 1) : HasDerivAt F
      (excessDensity m u p t +1/t^2+scale^2*exp (2*u t)*(ang t*p t-t)) t := by
    have I : t∈Ioo (0:ℝ) 1 := ⟨he.1.trans ht.1,ht.2⟩
    have V := (hasDerivAt_const t (1:ℝ)).fun_div (hasDerivAt_id' t) I.1.ne'
    apply (((partialArea_deriv (excess_cont s hm.le) I).fun_sub V).fun_add
      (((projectedSq_d s I).const_mul (scale^2)).div_const 2)).congr_deriv
    ring
  have M : MonotoneOn F (Icc e 1) := by
    apply monotoneOn_of_deriv_nonneg (f:=F) (convex_Icc _ _)
      ((((partialArea_cont (excess_cont s hm.le)).mono sub).sub (continuousOn_const.div continuousOn_id
        (fun t h=>(he.1.trans_le h.1).ne'))).add ((continuousOn_const.mul C).div_const 2))
    · intro t ht; rw [interior_Icc] at ht; exact (d ht).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Icc] at ht; rw [(d ht).deriv]
      have I : t∈Ioo (0:ℝ) 1 := ⟨he.1.trans ht.1,ht.2⟩
      have P := projected_integrand s sp I
      have E : excessDensity m u p t+1/t^2=lagrangian t (load m t (u t)) (p t) := by
        unfold excessDensity lagrangian; ring
      rw [E]
      linarith [show scale^2*exp (2*u t)*(ang t*p t-t) = -(scale^2*exp (2*u t)*(t-ang t*p t)) by ring]
  have H := M (show e∈Icc e 1 from ⟨le_rfl,he.2.le⟩) (show (1:ℝ)∈Icc e 1 from ⟨he.2.le,le_rfl⟩) he.2.le
  have B := partialArea_mono s hm (show (0:ℝ)∈Icc 0 1 by norm_num) (Ioo_subset_Icc_self he) he.1.le
  have b0 : partialArea m u p 0=0 := by simp [partialArea]
  change partialArea m u p 0≤_ at B
  rw [b0] at B
  have f1 : F 1=excessArea m u p-1 := by simp [F,partialArea,excessArea,projectedSq,ang]
  rw [f1] at H
  dsimp only [F] at H
  linarith

theorem projection_at_short_ray {scale e : ℝ} (hscale : 1≤scale) {u p : ℝ→ℝ}
    (s : Extremal (scale^3) u p) (he : 0<e) (eh : e≤1/2) :
    1-4*e-(9*scale^2+1)*e^2 ≤ projectedSq u e := by
  have sp := zero_lt_one.trans_le hscale
  have hm := pow_pos sp 3
  have E : e∈Icc (0:ℝ) 1 := ⟨he.le,by linarith⟩
  have A : 0≤ang e := sub_nonneg.mpr (pow_le_one₀ E.1 E.2)
  have G := near_anchor_area_cost s hm he eh
  have M := partialArea_mono s hm E (show (1:ℝ)∈Icc 0 1 by norm_num) E.2
  have X : partialArea (scale^3) u p e ≤ (9*scale^2-3)/4 := M.trans (thermal_upper hscale s)
  have N : 1-4*e-9*scale^2*e^2 ≤ exp (2*u e) := by
    nlinarith [mul_le_mul_of_nonneg_left X (sq_nonneg e),Real.add_one_le_exp (2*u e),sq_nonneg e]
  have H := mul_le_mul_of_nonneg_right N A
  unfold projectedSq ang at *
  nlinarith [mul_nonneg (pow_nonneg he.le 3) (by norm_num : (0:ℝ)≤4),
    mul_nonneg (sq_nonneg scale) (pow_nonneg he.le 4)]

theorem horizon_coefficient_lower {r : ℝ} (hr : 2≤r) {u p : ℝ→ℝ}
    (s : Extremal ((r^3)^3) u p) : r^6/2-8*r^4 ≤ excessArea ((r^3)^3) u p := by
  have r0 : 0<r := by linarith
  have r1 : 1≤r := by linarith
  let e := 1/r^4
  have r4 := pow_le_pow_left₀ (show (0:ℝ)≤2 by norm_num) hr 4
  have e0 : 0<e := one_div_pos.mpr (pow_pos r0 _)
  have eh : e≤1/2 := (div_le_iff₀ (pow_pos r0 4)).mpr (by norm_num at r4; linarith)
  have l1 : 1≤r^3 := one_le_pow₀ r1
  have P := projection_at_short_ray l1 s e0 eh
  have H := projected_cutoff_lower s (pow_pos r0 3) ⟨e0,by linarith⟩
  have K := mul_le_mul_of_nonneg_left P (sq_nonneg (r^3))
  have alg : 1-1/e+(r^3)^2*(1-4*e-(9*(r^3)^2+1)*e^2)/2 =
      r^6/2-(11/2)*r^4-2*r^2 +1-1/(2*r^2) := by
    unfold e; field_simp [r0.ne'] <;> ring
  have L : r^6/2-(11/2)*r^4-2*r^2+1-1/(2*r^2) ≤ excessArea ((r^3)^3) u p := by
    rw [←alg]; linarith
  apply le_trans _ L
  have one : 1≤r^2 := one_le_pow₀ r1
  have R : r^2≤r^4 := by nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr one)]
  have inv : 1/(2*r^2) ≤ 1 := (div_le_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos r0))).mpr (by linarith)
  linarith

#print axioms projected_cutoff_lower
#print axioms horizon_coefficient_lower
end AdS4CFT3.DiskThermal.BlackBrane
