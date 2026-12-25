import AdS4CFT3.DiskBlackBraneSecondVariation

/-!
# Monotonicity of the complete radial Euler gradient

The radial-force and momentum components are jointly differentiated
in a height/slope direction. The normalization in the second variation
is t² G^(3/2). Combining this identity with positivity on the convex
physical sector gives strict two-point monotonicity at positive mass.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.DiskThermal.BlackBrane

def firstVariation (t k p a b : ℝ) : ℝ := a*force t k p+b*momentum t k p

theorem gram_path_d {a b s t : ℝ} {K p : ℝ→ℝ} (hk : K s<1)
    (dk : HasDerivAt K (3*K s*a) s) (dp : HasDerivAt p b s) :
    HasDerivAt (fun x=>gram t (K x) (p x))
      (2*(radiusN t (K s) (p s)*a+slopeN t (K s) (p s)*b)) s := by
  have J := (dp.const_mul t).const_add 1
  have Z := (dp.const_mul (ang t)).sub_const t
  apply ((((J.fun_pow 2).const_mul (ang t)).fun_div (dk.const_sub 1)
    (sub_pos.mpr hk).ne').fun_add (Z.fun_pow 2)).congr_deriv
  unfold radiusN slopeN coeffA coeffB taper
  field_simp [(sub_pos.mpr hk).ne']
  unfold ang
  ring

private theorem slopeN_path_d {a b s t : ℝ} {K p : ℝ→ℝ} (hk : K s<1)
    (dk : HasDerivAt K (3*K s*a) s) (dp : HasDerivAt p b s) :
    HasDerivAt (fun x=>slopeN t (K x) (p x))
      (mixedN t (K s) (p s)*a+coeffA t (K s)*b) s := by
  have w := dk.const_sub 1
  have d := (sub_pos.mpr hk).ne'
  have T := (dk.const_mul (ang t)).const_sub 1
  have A := (T.const_mul (ang t)).fun_div w d
  have B := (dk.const_mul (ang t*t)).fun_div w d
  apply ((A.fun_mul dp).fun_add B).congr_deriv
  unfold mixedN coeffA taper
  field_simp [d]
  unfold ang
  ring

private theorem radiusN_path_d {a b s t : ℝ} {K p : ℝ→ℝ} (hk : K s<1)
    (dk : HasDerivAt K (3*K s*a) s) (dp : HasDerivAt p b s) :
    HasDerivAt (fun x=>radiusN t (K x) (p x))
      (radiusNN t (K s) (p s)*a+mixedN t (K s) (p s)*b) s := by
  have J := (dp.const_mul t).const_add 1
  have W := ((dk.const_sub 1).fun_pow 2).const_mul 2
  have D := (mul_pos (by norm_num : (0:ℝ)<2) (sq_pos_of_pos (sub_pos.mpr hk))).ne'
  have N := ((dk.const_mul 3).mul_const (ang t)).fun_mul (J.fun_pow 2)
  apply (N.fun_div W D).congr_deriv
  unfold radiusNN mixedN
  field_simp [(sub_pos.mpr hk).ne']
  ring

theorem firstVariation_ratio (t k p a b : ℝ) :
    firstVariation t k p a b=(a*radiusN t k p+b*slopeN t k p)/(t^2*sqrt (gram t k p)) := by
  unfold firstVariation force momentum radiusN slopeN
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

/-- Correct derivative of the gradient contracted with the *same*
direction. No extremal, Taylor expansion or on-shell substitution is used. -/
theorem firstVariation_path {a b s t : ℝ} {K p : ℝ→ℝ}
    (ht : t∈Ioo (0:ℝ) 1) (hk : K s<1) (dk : HasDerivAt K (3*K s*a) s)
    (dp : HasDerivAt p b s) :
    HasDerivAt (fun x=>firstVariation t (K x) (p x) a b)
      (hessianQ t (K s) (p s) a b/(t^2*gram t (K s) (p s)*sqrt (gram t (K s) (p s)))) s := by
  have G0 := gram_pos ht hk (p s)
  have GD := gram_path_d (t:=t) hk dk dp
  have N := ((radiusN_path_d (t:=t) hk dk dp).const_mul a).fun_add ((slopeN_path_d (t:=t) hk dk dp).const_mul b)
  simp_rw [firstVariation_ratio]
  apply (N.fun_div ((GD.sqrt G0.ne').const_mul (t^2)) (denom_pos ht hk _).ne').congr_deriv
  let K₀ := K s
  let p₀ := p s
  let Q := sqrt (gram t K₀ p₀)
  have qr : Q^2=gram t K₀ p₀ := sq_sqrt G0.le
  have qnz : Q≠0 := (sqrt_pos.mpr G0).ne'
  let U := radiusN t K₀ p₀
  let Y := mixedN t K₀ p₀
  let Z := radiusNN t K₀ p₀
  let B := slopeN t K₀ p₀
  let A := coeffA t K₀
  have E : hessianQ t K₀ p₀ a b =
    (Z*Q^2-U^2)*a^2+2*(Y*Q^2-U*B)*a*b+(A*Q^2-B^2)*b^2 := by
    unfold hessianQ Huu Hup
    rw [Hpp_gram hk p₀,qr]
  change ((a*(Z*a+Y*b)+b*(Y*a+A*b))*(t^2*Q) -
    (a*U+b*B)*(t^2*((2*(U*a+B*b))/(2*Q))))/(t^2*Q)^2 =
    hessianQ t K₀ p₀ a b/(t^2*gram t K₀ p₀*Q)
  rw [E,←qr]
  field_simp [qnz,ht.1.ne']
  ring

theorem mix_d (u v s : ℝ) : HasDerivAt (mix u v) (v-u) s := by
  apply ((((hasDerivAt_id' s).const_sub 1).mul_const u).fun_add
    ((hasDerivAt_id' s).mul_const v)).congr_deriv
  ring

theorem load_mix_d (m t u v s : ℝ) :
    HasDerivAt (fun x=>load m t (mix u v x)) (3*load m t (mix u v s)*(v-u)) s :=
  (dload m t _).comp s (mix_d u v s)

theorem sector_gradient_strict {m t u p v q : ℝ} (h : DiskSector m t u p) (g : DiskSector m t v q)
    (hm : 0<m) (ht : t∈Ioo (0:ℝ) 1) (hneq : u≠v ∨ p≠q) :
    0 < (v-u)*(force t (load m t v) q-force t (load m t u) p) +
      (q-p)*(momentum t (load m t v) q-momentum t (load m t u) p) := by
  let f (s : ℝ) := firstVariation t (load m t (mix u v s)) (mix p q s) (v-u) (q-p)
  have d (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      HasDerivAt f (hessianQ t (load m t (mix u v s)) (mix p q s) (v-u) (q-p)/
        (t^2*gram t (load m t (mix u v s)) (mix p q s)*sqrt (gram t (load m t (mix u v s)) (mix p q s)))) s :=
    firstVariation_path ht (h.interpolate g hm.le ht hs).exterior (load_mix_d _ _ _ _ _) (mix_d _ _ _)
  have M : StrictMonoOn f (Icc 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun s hs=>(d s hs).continuousAt.continuousWithinAt)
    intro s hs
    rw [interior_Icc] at hs
    have J := h.interpolate g hm.le ht (Ioo_subset_Icc_self hs)
    rw [(d s (Ioo_subset_Icc_self hs)).deriv]
    have G := gram_pos ht J.exterior (mix p q s)
    exact div_pos (sector_hessian_positive J hm ht
      (hneq.imp (fun n=>sub_ne_zero.mpr (Ne.symm n)) (fun n=>sub_ne_zero.mpr (Ne.symm n))))
      (mul_pos (mul_pos (sq_pos_of_pos ht.1) G) (sqrt_pos.mpr G))
  have R := M (show (0:ℝ)∈Icc 0 1 by norm_num) (show (1:ℝ)∈Icc 0 1 by norm_num) zero_lt_one
  simp only [f,mix,sub_zero,one_mul,zero_mul,add_zero,sub_self,zero_add,firstVariation] at R
  linarith [show (v-u)*(force t (load m t v) q-force t (load m t u) p) +
    (q-p)*(momentum t (load m t v) q-momentum t (load m t u) p) =
    ((v-u)*force t (load m t v) q+(q-p)*momentum t (load m t v) q)-
      ((v-u)*force t (load m t u) p+(q-p)*momentum t (load m t u) p) by ring]

#print axioms firstVariation_path
#print axioms sector_gradient_strict
end AdS4CFT3.DiskThermal.BlackBrane
