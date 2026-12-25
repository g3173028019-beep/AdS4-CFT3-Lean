import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace AdS4CFT3.Scalar
open MeasureTheory Filter
open scoped Topology
noncomputable section

/-- Unrenormalized zero-momentum Euclidean quadratic form per unit boundary
volume on a finite Poincaré slab (overall positive factors suppressed). -/
def slabEnergy (μ : ℝ) (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ z in a..b, (deriv f z)^2 / z^2 + μ*(f z)^2 / z^4

/-- In logarithmic depth s=log z write f(z)=z^(3/2) w(s). -/
def bfLift (w : ℝ → ℝ) (z : ℝ) : ℝ := z ^ (3/2 : ℝ) * w (Real.log z)

theorem bfLift_deriv {w : ℝ → ℝ} (hw : Differentiable ℝ w) {z : ℝ} (hz : 0 < z) :
    deriv (bfLift w) z = z ^ (1/2 : ℝ) * ((3/2)*w (Real.log z) + deriv w (Real.log z)) := by
  have h := (Real.hasDerivAt_rpow_const (p := (3/2 : ℝ)) (Or.inl hz.ne')).mul
    (((hw (Real.log z)).hasDerivAt).comp z (Real.hasDerivAt_log hz.ne'))
  have hpow : z ^ (3/2 : ℝ) = z ^ (1/2 : ℝ) * z := by
    calc
      _ = z ^ ((1/2 : ℝ) + 1) := by norm_num
      _ = _ := by rw [Real.rpow_add hz, Real.rpow_one]
  change deriv (fun t : ℝ => t^(3/2 : ℝ)*w (Real.log t)) z = _
  rw [show deriv (fun t : ℝ => t ^ (3/2 : ℝ) * w (Real.log t)) z =
    (3/2)* z^((3/2 : ℝ)-1)*w (Real.log z) +
      z ^ (3/2 : ℝ) * (deriv w (Real.log z)*z⁻¹) from h.deriv]
  rw [show (3/2 : ℝ)-1 = 1/2 by norm_num, hpow]
  field_simp

/-- Exact change of variables in the bulk energy, including the radial
Jacobian. No boundary-layer or scaling approximation. -/
theorem slabEnergy_bfLift {w : ℝ → ℝ} (hw : Differentiable ℝ w) (hc : Continuous (deriv w))
    (μ : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    slabEnergy μ (bfLift w) a b =
    ∫ s in Real.log a..Real.log b, ((3/2)*w s + deriv w s)^2 + μ*(w s)^2 := by
  let G := fun s : ℝ => ((3/2)*w s + deriv w s)^2 + μ*(w s)^2
  have hp (z : ℝ) (hz : z ∈ Set.uIcc a b) : 0 < z := lt_of_lt_of_le (lt_min ha hb) hz.1
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (g := G) (fun z hz => Real.hasDerivAt_log (hp z hz).ne')
    (continuousOn_id.inv₀ (fun z hz => (hp z hz).ne'))
    (show Continuous G from (((continuous_const.mul hw.continuous).add hc).pow 2).add
      (continuous_const.mul (hw.continuous.pow 2)))
  unfold slabEnergy
  refine (intervalIntegral.integral_congr ?_).trans hsub
  intro z hz
  have hzero := hp z hz
  have hhalf : (z ^ (1/2 : ℝ))^2 = z := by
    rw [sq, ← Real.rpow_add hzero]
    norm_num
  have hthree : (z ^ (3/2 : ℝ))^2 = z^3 := by
    rw [sq, ← Real.rpow_add hzero]
    norm_num
  change (deriv (bfLift w) z)^2/z^2+μ*(bfLift w z)^2/z^4 = G (Real.log z) * z⁻¹
  rw [bfLift_deriv hw hzero]
  simp only [bfLift, G, mul_pow, hhalf, hthree]
  field_simp

/-- The exact integrated Hardy factorization; equality includes the finite
endpoint flux. At Dirichlet endpoints the flux vanishes. -/
theorem bf_energy_factorization (μ a b : ℝ) {w : ℝ → ℝ} (hw : Differentiable ℝ w)
    (hc : Continuous (deriv w)) :
    (∫ s in a..b, ((3/2)*w s + deriv w s)^2 + μ*(w s)^2) =
    (∫ s in a..b, (deriv w s)^2 + (μ+9/4)*(w s)^2) + (3/2)*((w b)^2-(w a)^2) := by
  have hG : Continuous (fun s : ℝ => deriv w s ^ 2 + (μ + 9/4)*w s ^ 2) :=
    (hc.pow 2).add (continuous_const.mul (hw.continuous.pow 2))
  have hH : Continuous (fun s : ℝ => 3*w s*deriv w s) :=
    (continuous_const.mul hw.continuous).mul hc
  have hi : (∫ s in a..b, 3*w s * deriv w s) = (3/2)*((w b)^2-(w a)^2) := by
    have H (s : ℝ) : HasDerivAt (fun t : ℝ => (3/2)*w t^2) (3*w s*deriv w s) s := by
      apply (((hw s).hasDerivAt.pow 2).const_mul (3/2 : ℝ)).congr_deriv
      norm_num
      ring
    calc
      _ = (3/2)*(w b)^2 - (3/2)*(w a)^2 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ => (3/2) * w s^2) (f' := fun s : ℝ => 3*w s*deriv w s) (fun x _ => H x) (hH.intervalIntegrable a b)
      _ = _ := by ring
  calc
    _ = ∫ s in a..b, (deriv w s ^ 2 + (μ+9/4)*w s ^ 2) + 3*w s*deriv w s :=
      intervalIntegral.integral_congr (fun s _ => by ring)
    _ = _ := by rw [intervalIntegral.integral_add (hG.intervalIntegrable a b) (hH.intervalIntegrable a b), hi]

/-- At or above BF the radial quadratic form is positive semidefinite on
every positive finite slab with Dirichlet endpoints. -/
theorem slabEnergy_nonneg_of_bf {μ a b : ℝ} (hμ : -(9/4 : ℝ) ≤ μ)
    (ha : 0 < a) (hab : a ≤ b) {w : ℝ → ℝ} (hw : Differentiable ℝ w) (hc : Continuous (deriv w))
    (hwa : w (Real.log a) = 0) (hwb : w (Real.log b) = 0) :
    0 ≤ slabEnergy μ (bfLift w) a b := by
  have hb := lt_of_lt_of_le ha hab
  rw [slabEnergy_bfLift hw hc μ ha hb, bf_energy_factorization μ _ _ hw hc, hwa, hwb]
  simp only [zero_pow (by decide : 2≠0), sub_self, mul_zero, add_zero]
  exact intervalIntegral.integral_nonneg_of_forall (Real.log_le_log ha hab)
    (fun s => add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _)))

/-- Every classical profile on the open Poincare patch admits this pointwise
rescaling. The factorization is not a restriction to a sinusoidal ansatz. -/
theorem bfLift_recovers (f : ℝ → ℝ) {z : ℝ} (hz : 0 < z) :
    bfLift (fun s => Real.exp (-(s*(3/2)))*f (Real.exp s)) z = f z := by
  rw [bfLift, Real.rpow_def_of_pos hz, Real.exp_log hz, ← mul_assoc, ← Real.exp_add]
  simp

/-- Unnormalized Dirichlet test packet in log-depth. Nonzero for 0<s<T. -/
def bfTest (T s : ℝ) : ℝ := s*(T-s)

private theorem bfTest_hasDerivAt (T s : ℝ) :
    HasDerivAt (bfTest T) (T-2*s) s := by
  apply ((hasDerivAt_id s).mul ((hasDerivAt_const s T).sub (hasDerivAt_id s))).congr_deriv
  change 1*(T-s)+s*(0-1) = _
  ring

private theorem bfTest_deriv (T : ℝ) : deriv (bfTest T) = fun s => T-2*s := by
  funext s
  exact (bfTest_hasDerivAt T s).deriv

/-- Exact energy of an expanding Dirichlet test function. The gradient cost
is T³/3, whereas the shifted mass term is (μ+9/4)T⁵/30. -/
theorem bf_test_energy (μ T : ℝ) :
    slabEnergy μ (bfLift (bfTest T)) 1 (Real.exp T) =
      T^3/3 + (μ+9/4)*T^5/30 := by
  have hw : Differentiable ℝ (bfTest T) := fun s => (bfTest_hasDerivAt T s).differentiableAt
  have hc : Continuous (deriv (bfTest T)) := by rw [bfTest_deriv]; fun_prop
  rw [slabEnergy_bfLift hw hc μ zero_lt_one (Real.exp_pos T), Real.log_one, Real.log_exp,
    bf_energy_factorization μ 0 T hw hc, bfTest_deriv]
  simp only [bfTest, sub_self, mul_zero, zero_mul, zero_pow (by decide : 2≠0), add_zero]
  let c := μ+9/4
  let K := fun s : ℝ => T^2*s-(2*T)*s^2+(4/3)*s^3
  let M := fun s : ℝ => (T^2/3)*s^3-(T/2)*s^4+(1/5)*s^5
  have HK (s : ℝ) : HasDerivAt K ((T-2*s)^2) s := by
    apply ((((hasDerivAt_id s).const_mul (T^2)).sub
      ((hasDerivAt_pow 2 s).const_mul (2*T))).add
      ((hasDerivAt_pow 3 s).const_mul (4/3))).congr_deriv
    norm_num
    ring
  have HM (s : ℝ) : HasDerivAt M ((s*(T-s))^2) s := by
    apply ((((hasDerivAt_pow 3 s).const_mul (T^2/3)).sub
      ((hasDerivAt_pow 4 s).const_mul (T/2))).add
      ((hasDerivAt_pow 5 s).const_mul (1/5))).congr_deriv
    norm_num
    ring
  have H (s : ℝ) : HasDerivAt (fun t => K t+c*M t)
      ((T-2*s)^2+c*(s*(T-s))^2) s := (HK s).add ((HM s).const_mul c)
  have hcont : Continuous (fun s => (T-2*s)^2+c*(s*(T-s))^2) := by fun_prop
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ => K s+c*M s) (f' := fun s : ℝ => (T-2*s)^2+c*(s*(T-s))^2)
    (fun s _ => H s) (hcont.intervalIntegrable 0 T)
  change (∫ s in 0..T, (T-2*s)^2+c*(s*(T-s))^2) = _
  rw [hi]
  dsimp [K, M, c]
  ring

/-- Sharp BF variational threshold for the *finite-slab radial Dirichlet
forms*, varying the slab. The converse includes an explicit family of
negative-energy test functions; it is not inferred from complex powers. -/
theorem bf_iff_slab_Dirichlet_nonnegative (μ : ℝ) :
    -(9/4 : ℝ) ≤ μ ↔
    ∀ a b : ℝ, 0 < a → a ≤ b → ∀ w : ℝ → ℝ, Differentiable ℝ w →
      Continuous (deriv w) → w (Real.log a) = 0 → w (Real.log b) = 0 →
      0 ≤ slabEnergy μ (bfLift w) a b := by
  constructor
  · exact fun hm _ _ ha hab _ hw hc hwa hwb => slabEnergy_nonneg_of_bf hm ha hab hw hc hwa hwb
  · intro h
    by_contra! hm
    let k : ℝ := -(μ+9/4)
    have hk : 0 < k := by dsimp [k]; linarith
    let T : ℝ := 2+10/k
    have hT : 1 < T := by dsimp [T]; linarith [div_pos (show (0 : ℝ) < 10 by norm_num) hk]
    have hT' : 0 < T := lt_trans zero_lt_one hT
    have hkT : 10 < k*T := by dsimp [T]; field_simp; nlinarith
    have hkT2 : 10 < k*T^2 := by
      nlinarith only [hkT, mul_pos (show 0 < k*T by positivity) (sub_pos.mpr hT)]
    have hw : Differentiable ℝ (bfTest T) := fun s => (bfTest_hasDerivAt T s).differentiableAt
    have hc : Continuous (deriv (bfTest T)) := by rw [bfTest_deriv]; fun_prop
    have hE := h 1 (Real.exp T) zero_lt_one (Real.one_le_exp hT'.le)
      (bfTest T) hw hc (by simp [bfTest]) (by simp [bfTest])
    rw [bf_test_energy] at hE
    have hstrict := mul_pos (show 0<T^3 by positivity) (sub_pos.mpr hkT2)
    dsimp [k] at hstrict
    nlinarith only [hstrict, hE]

#print axioms slabEnergy_bfLift
#print axioms bf_energy_factorization
#print axioms slabEnergy_nonneg_of_bf
#print axioms bfLift_recovers
#print axioms bf_test_energy
#print axioms bf_iff_slab_Dirichlet_nonnegative

end
end AdS4CFT3.Scalar
