import AdS4CFT3.TwistedFlavorJointCollisionControl
/-!
# Strict phase deficit at microscopic four-flavor radial gaps

Even at angular distances tending to zero with rank, a single genuine
four-flavor scatterer at sufficiently small radial separation cannot
carry a full π phase on either side. In fact its absolute phase is at
most 2π/3, uniformly over the entire open strip. This strict margin is
what an adjacent pair of quantized Bethe labels must make up from other
roots; mere strict monotonicity of the phase is not enough.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Complex Finset Chamber Chamber.Homotopy Independent Baryonic

theorem physical_phase_arg (p : Region) (s q : ℝ) : phK p s q= -(-chi p (sa s q)).arg := by
  simp [phK,logChi,Homotopy.center,Complex.mul_im,Complex.log_im]

theorem real_scattering_numerator (p : Region) (s q : ℝ) :
    (chi p (sa s q)).re =
      (((Real.sin q+a p)*(Real.sin q-b p))+(Real.sinh s)^2+
        (a p-b p)*(Real.cosh s-1)*Real.sin q)/Complex.normSq (pole (-a p) (sa s q)) := by
  rw [chi,Complex.div_re,pole_re,pole_re,pole_im,pole_im,←add_div]
  congr 1
  linear_combination (Real.sinh s)^2*(Real.sin_sq_add_cos_sq q)+
    (Real.sin q)^2*(Real.cosh_sq_sub_sinh_sq s)

theorem real_scattering_cap {p : Region} {q : ℝ} (h : Independent.allowed p q) (s : ℝ) :
    (chi p (sa s q)).re ≤ 2*(Real.sinh s)^2/Complex.normSq (pole (-a p) (sa s q)) := by
  have sr := sin_range h
  have factors : (Real.sin q+a p)*(Real.sin q-b p)≤0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith only [sr.1]) (sub_nonpos.mpr sr.2.le)
  have diff : |a p-b p|≤2 :=
    (abs_sub _ _).trans (by linarith only [abs_a_le p,abs_b_le p])
  have au : (a p-b p)*Real.sin q≤2 := by
    calc
      _ ≤ |(a p-b p)*Real.sin q| := le_abs_self _
      _ ≤ 2*1 := by rw [abs_mul];exact mul_le_mul diff (Real.abs_sin_le_one _) (abs_nonneg _) (by norm_num)
      _ = 2 := mul_one _
  have cosh1 := Real.one_le_cosh s
  have rem := mul_le_mul_of_nonneg_right au (sub_nonneg.mpr cosh1)
  rw [real_scattering_numerator]
  apply div_le_div_of_nonneg_right _ (Complex.normSq_nonneg _)
  nlinarith only [factors,rem,Real.cosh_sq_sub_sinh_sq s,sq_nonneg (Real.cosh s-1)]

theorem pole_half_cone {p : Region} {q s : ℝ} (ha : 0<p.α) (hb : 0<p.β)
    (h : Independent.allowed p q) (small : 4*|Real.sinh s|≤(a p+b p)*cosFloor p) :
    2*(chi p (sa s q)).re≤‖chi p (sa s q)‖ := by
  let D := Complex.normSq (pole (-a p) (sa s q))
  have dp : 0<D := Complex.normSq_pos.mpr (pole_regular h s).2
  have c0 := Real.cos_pos_of_mem_Ioo (Independent.angles h)
  have p0 := sumpos p
  have c := floor_bound p ha hb ⟨h.1.le,h.2.le⟩
  have e : |(chi p (sa s q)).im|=|Real.sinh s| *Real.cos q*(a p+b p)/D := by
    rw [chi_im,abs_div,abs_mul,abs_mul,abs_of_pos c0,abs_of_pos p0,abs_of_pos dp]
  have upper := real_scattering_cap h s
  have small' := small.trans (mul_le_mul_of_nonneg_left c p0.le)
  have sq := mul_le_mul_of_nonneg_right small' (abs_nonneg (Real.sinh s))
  calc
    2*(chi p (sa s q)).re ≤ 2*(2*Real.sinh s^2/D) := by linarith only [upper]
    _ ≤ |(chi p (sa s q)).im| := by
      rw [e,←mul_div_assoc]
      apply div_le_div_of_nonneg_right _ dp.le
      nlinarith only [sq,sq_abs (Real.sinh s)]
    _ ≤ _ := Complex.abs_im_le_norm _

theorem phase_margin_of_half_cone {z : ℂ} (nz : z≠0) (cone : 2*z.re≤‖z‖) :
    |(-z).arg|≤2*Real.pi/3 := by
  have zn : -z≠0 := neg_ne_zero.mpr nz
  have cp : -(1/2:ℝ)≤Real.cos |(-z).arg| := by
    rw [Real.cos_abs,Complex.cos_arg zn,Complex.neg_re,norm_neg]
    apply (le_div_iff₀ (norm_pos_iff.mpr nz)).mpr
    linarith only [cone]
  have angle := Complex.abs_arg_le_pi (-z)
  have special : Real.cos (2*Real.pi/3)= -(1/2:ℝ) := by
    rw [show 2*Real.pi/3=Real.pi-Real.pi/3 by ring,Real.cos_pi_sub,Real.cos_pi_div_three]
  by_contra! large
  have c := Real.strictAntiOn_cos (show 2*Real.pi/3∈Set.Icc 0 Real.pi by
    constructor <;> linarith [Real.pi_pos]) ⟨abs_nonneg _,angle⟩ large
  linarith only [cp,special,c]

/-- The chemically determined microscopic neighborhood is independent
of rank, wall depth, and even the baryonic phase. -/
theorem uniform_small_phase (p : Region) (ha : 0<p.α) (hb : 0<p.β) :
    ∃ r : ℝ,0<r ∧ ∀ {q s : ℝ},Independent.allowed p q → |s|≤r → |phK p s q|≤2*Real.pi/3 := by
  let C := (a p+b p)*cosFloor p/4
  have C0 : 0<C := div_pos (mul_pos (sumpos p) (floor_positive p ha hb)) (by norm_num)
  obtain ⟨r,r0,near⟩ := (Metric.continuousAt_iff.mp (Real.continuous_sinh.continuousAt (x:=0))) C C0
  refine ⟨r/2,by linarith,?_⟩
  intro q s ok bounded
  have sm : |Real.sinh s|<C := by
    simpa [Real.dist_eq] using near (show dist s 0<r by simpa [Real.dist_eq] using bounded.trans_lt (by linarith))
  have cone := pole_half_cone ha hb ok (s:=s) (by dsimp [C] at sm;linarith)
  have nz : chi p (sa s q)≠0 := div_ne_zero (pole_regular ok s).1 (pole_regular ok s).2
  rw [physical_phase_arg,abs_neg]
  exact phase_margin_of_half_cone nz cone

#print axioms uniform_small_phase
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
