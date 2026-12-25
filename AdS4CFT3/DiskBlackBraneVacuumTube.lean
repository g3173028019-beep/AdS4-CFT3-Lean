import AdS4CFT3.DiskBlackBraneCapExistence

/-!
# A single nonsingular chart for the vacuum-neighborhood boundary problem

Use state (u,W), W=8P/(1−t²), and factor the two velocity components as
V=A W+m B and S=m C. The first component is integrated from the UV;
the second is the weighted primitive integrated backward from the cap.
The mass in S cancels the apparent t⁻² singularity. Uniform Lipschitz
control of the coefficients follows on a compact convex tube containing
the entire hemisphere, not just a germ at one end.
-/
noncomputable section
open Real Set Metric
open scoped NNReal
namespace AdS4CFT3.DiskThermal.BlackBrane

abbrev Joint := ℝ×ℝ×(ℝ×ℝ)
def tubeMass : ℝ := 1/(2*exp 3)
def vacuumTube : Set Joint := (Icc (0:ℝ) 1) ×ˢ ((Icc (0:ℝ) tubeMass) ×ˢ closedBall (0:ℝ×ℝ) 1)

def jetK (s : Joint) : ℝ := load s.2.1 s.1 s.2.2.1
def jetY (s : Joint) : ℝ := s.2.2.2/8
def jetV (s : Joint) : ℝ := axisVelocity s.1 (jetK s) (jetY s)
def jetN (s : Joint) : ℝ := axisNorm s.1 (jetK s) (jetY s)

def jetA (s : Joint) : ℝ := (1-jetK s)*s.1^2*jetN s/(8*taper s.1 (jetK s))
def jetB (s : Joint) : ℝ := -exp (3*s.2.2.1)*s.1^4/taper s.1 (jetK s)
def jetC (s : Joint) : ℝ :=
  -12*s.1*exp (3*s.2.2.1)*(1+s.1*jetV s)^2/((1-jetK s)^2*jetN s)
def jetCoeffs (s : Joint) : Phase := (jetA s,jetB s,jetC s)
def diskField (m t : ℝ) (Z : ℝ×ℝ) : ℝ×ℝ :=
  let s := (t,m,Z)
  (jetA s*Z.2+m*jetB s,m*jetC s)

theorem tubeMass_pos : 0<tubeMass := one_div_pos.mpr (mul_pos (by norm_num) (exp_pos _))

theorem tube_geometry {s : Joint} (h : s∈vacuumTube) :
    0≤jetK s ∧ jetK s≤1/2 ∧ 1/2≤taper s.1 (jetK s) ∧ 0<axisGap s.1 (jetK s) (jetY s) := by
  have T := h.1
  have M := h.2.1
  have Z : ‖s.2.2‖≤1 := by simpa only [mem_closedBall,dist_zero_right] using h.2.2
  have u1 : s.2.2.1≤1 := (le_abs_self _).trans ((norm_fst_le s.2.2).trans Z)
  have w1 : |s.2.2.2|≤1 := (norm_snd_le s.2.2).trans Z
  have t3 : s.1^3≤1 := pow_le_one₀ T.1 T.2
  have e3 : exp (3*s.2.2.1)≤exp 3 := exp_le_exp.mpr (by linarith)
  have K0 : 0≤jetK s := load_nonneg M.1 T.1 _
  have tpos := pow_nonneg T.1 3
  have K1 : jetK s≤1/2 := by
    calc
      jetK s ≤ tubeMass*exp 3*1 := mul_le_mul (mul_le_mul M.2 e3 (exp_pos _).le tubeMass_pos.le)
        t3 tpos (mul_nonneg tubeMass_pos.le (exp_pos _).le)
      _ = _ := by unfold tubeMass; field_simp [(exp_pos (3:ℝ)).ne'] <;> ring
  have a0 : 0≤ang s.1 := sub_nonneg.mpr (pow_le_one₀ T.1 T.2)
  have a1 : ang s.1≤1 := by unfold ang; linarith [sq_nonneg s.1]
  have B : 1/2≤taper s.1 (jetK s) := by unfold taper; linarith [mul_le_mul_of_nonneg_right a1 K0]
  refine ⟨K0,K1,B,?_⟩
  have v : |s.1^2*jetY s|≤1/8 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _),jetY,abs_div]
    rw [abs_of_pos (show (0:ℝ)<8 by norm_num)]
    exact (mul_le_mul (pow_le_one₀ T.1 T.2) (div_le_div_of_nonneg_right w1 (by norm_num))
      (div_nonneg (abs_nonneg _) (by norm_num)) zero_le_one).trans_eq (one_mul _)
  have v2 : (s.1^2*jetY s)^2≤(1/8:ℝ)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) v 2
  have q : (1-jetK s)*ang s.1≤1 := by
    simpa using mul_le_mul (by linarith : 1-jetK s≤1) a1 a0 zero_le_one
  have d := mul_le_mul q v2 (sq_nonneg _) zero_le_one
  unfold axisGap
  linarith

theorem tube_coeff_smooth {s : Joint} (h : s∈vacuumTube) : ContDiffAt ℝ 1 jetCoeffs s := by
  obtain ⟨_,kh,tp,gp⟩ := tube_geometry h
  have k' : ContDiffAt ℝ 1 jetK s := by unfold jetK load; fun_prop
  have y' : ContDiffAt ℝ 1 jetY s := by unfold jetY; fun_prop
  have t' : ContDiffAt ℝ 1 (fun x:Joint=>x.1) s := by fun_prop
  have e' : ContDiffAt ℝ 1 (fun x:Joint=>exp (3*x.2.2.1)) s := by fun_prop
  have one : ContDiffAt ℝ 1 (fun _:Joint=>(1:ℝ)) s := contDiffAt_const
  have a := one.sub (t'.pow 2)
  have b : ContDiffAt ℝ 1 (fun x:Joint=>taper x.1 (jetK x)) s := one.sub (a.mul k')
  have d : ContDiffAt ℝ 1 (fun x:Joint=>axisGap x.1 (jetK x) (jetY x)) s :=
    b.sub (((one.sub k').mul a).mul (((t'.pow 2).mul y').pow 2))
  have n : ContDiffAt ℝ 1 jetN s := (one.div d gp.ne').sqrt (one_div_pos.mpr gp).ne'
  have bp : 0<taper s.1 (jetK s) := by linarith
  have np : 0<jetN s := sqrt_pos.mpr (one_div_pos.mpr gp)
  have w : 0<1-jetK s := by linarith
  have v : ContDiffAt ℝ 1 jetV s := (((((one.sub k').mul (t'.pow 2)).mul y').mul n).sub (t'.mul k')).div b bp.ne'
  have A : ContDiffAt ℝ 1 jetA s := (((one.sub k').mul (t'.pow 2)).mul n).div
    (contDiffAt_const.mul b) (mul_pos (by norm_num) bp).ne'
  have B : ContDiffAt ℝ 1 jetB s := (e'.neg.mul (t'.pow 4)).div b bp.ne'
  have C : ContDiffAt ℝ 1 jetC s := (((contDiffAt_const.mul t').mul e').mul ((one.add (t'.mul v)).pow 2)).div
    (((one.sub k').pow 2).mul n) (mul_pos (sq_pos_of_pos w) np).ne'
  exact A.prodMk (B.prodMk C)

theorem uniform_coefficient_lipschitz : ∃ K, LipschitzOnWith K jetCoeffs vacuumTube := by
  have D : ContDiffOn ℝ 1 jetCoeffs vacuumTube := fun _ h=>(tube_coeff_smooth h).contDiffWithinAt
  exact D.exists_lipschitzOnWith one_ne_zero
    ((convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_closedBall _ _)))
    (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall _ _)))

theorem vacuum_coefficients (t : ℝ) :
    jetCoeffs (t,0,(0,0))=(t^2/8,-t^4,-12*t) := by
  simp [jetCoeffs,jetA,jetB,jetC,jetV,jetK,jetN,jetY,axisVelocity,axisNorm,axisGap,taper,load]

theorem diskField_velocity (m t : ℝ) (z : ℝ×ℝ) : (diskField m t z).1=jetV (t,m,z) := by
  simp only [diskField,jetA,jetB,jetV,axisVelocity,jetN,jetK,jetY,load]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem diskField_divergence {m t : ℝ} (ht : t≠0) (z : ℝ×ℝ) :
    (diskField m t z).2= -8*axisSource t (load m t z.1) (z.2/8) := by
  let k:=load m t z.1
  let v:=axisVelocity t k (z.2/8)
  let n:=axisNorm t k (z.2/8)
  change m*(-12*t*exp (3*z.1)*(1+t*v)^2/((1-k)^2*n))= -8*(3*k*(1+t*v)^2/(2*t^2*(1-k)^2*n))
  conv_rhs => arg 2; arg 1; rw [show k=m*exp (3*z.1)*t^3 from rfl]
  by_cases d : (1-k)^2*n=0
  · rw [mul_eq_zero] at d
    rcases d with d|d <;> simp [d]
  · field_simp [ht] <;> ring

#print axioms uniform_coefficient_lipschitz
end AdS4CFT3.DiskThermal.BlackBrane
