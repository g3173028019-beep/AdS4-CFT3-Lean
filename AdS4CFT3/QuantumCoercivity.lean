import AdS4CFT3.QuantumPairPotential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # A finite-particle lower certificate for the exact ABJM interaction

The exponential modes of the exact two-particle logarithm are Gram kernels.
Their Gram representation gives a global (not saddle-point-local) lower
bound by completing a square against a compact triangular test potential.
-/
noncomputable section
namespace AdS4CFT3.QuantumGas
open Set MeasureTheory Filter
open scoped Topology

/-- One-sided factor of the exponential Green kernel. -/
def feature (c x : ℝ) : ℝ → ℝ := (Iic x).indicator fun t => Real.exp (c*(t-x))

private theorem feature_product (c x y : ℝ) :
    (fun t => feature c x t * feature c y t) =
      (Iic (min x y)).indicator (fun t => Real.exp (-c*(x+y))*Real.exp ((2*c)*t)) := by
  funext t
  unfold feature
  by_cases hx : t ≤ x <;> by_cases hy : t ≤ y <;>
    simp [Set.indicator, hx,hy, le_min_iff]
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1; ring

theorem feature_product_integrable {c : ℝ} (hc : 0 < c) (x y : ℝ) :
    Integrable (fun t => feature c x t * feature c y t) := by
  rw [feature_product,integrable_indicator_iff measurableSet_Iic]
  exact (integrableOn_exp_mul_Iic (by positivity : 0 < 2*c) _).const_mul _

theorem feature_gram {c : ℝ} (hc : 0 < c) (x y : ℝ) :
    (∫ t, feature c x t * feature c y t) = Real.exp (-c*|x-y|)/(2*c) := by
  rw [feature_product,integral_indicator measurableSet_Iic,integral_const_mul,
    integral_exp_mul_Iic (by positivity : 0 < 2*c),mul_div_assoc',←Real.exp_add]
  congr 2
  rcases le_total x y with h|h
  · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]; ring

/-- Explicit certificate for all real signed particle weights, in any finite configuration. -/
theorem gram_nonneg {c : ℝ} (hc : 0 < c) {n : ℕ} (x b : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, b i*b j*Real.exp (-c*|x i - x j|) := by
  have hInt (i j : Fin n) : Integrable (fun t => (b i*b j)*(feature c (x i) t*feature c (x j) t)) :=
    (feature_product_integrable hc _ _).const_mul _
  have hfun (t : ℝ) : (∑ i, ∑ j, (b i*b j)*(feature c (x i) t*feature c (x j) t)) =
      (∑ i, b i * feature c (x i) t)^2 := by
    simp only [sq,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _; ring
  have hpos : 0 ≤ ∫ t, ∑ i, ∑ j, (b i*b j)*(feature c (x i) t*feature c (x j) t) :=
    integral_nonneg fun t => (hfun t).symm ▸ sq_nonneg _
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hInt i j))] at hpos
  simp_rw [integral_finsetSum _ (fun j _ => hInt _ j),integral_const_mul,feature_gram hc,
    ← mul_div_assoc, ← Finset.sum_div] at hpos
  simpa using (le_div_iff₀ (show 0 < 2*c by positivity)).mp hpos

/-- Density h'+ch for the tent h(x)=(A−|x|)₊, defined at its kinks by half-open intervals. -/
def tentTest (c A : ℝ) (t : ℝ) : ℝ :=
  (Ioc (-A) 0).indicator (fun s => 1+c*(s+A)) t +
  (Ioc 0 A).indicator (fun s => -1+c*(A-s)) t
def tent (A x : ℝ) : ℝ := max (A-|x|) 0

private def affinePiece (c a d l r : ℝ) : ℝ → ℝ :=
  (Ioc l r).indicator (fun t => d+c*(a+d*t))

private theorem feature_piece (c x a d l r : ℝ) :
    (fun t => feature c x t * affinePiece c a d l r t) =
    (Ioc l (min r x)).indicator (fun t => Real.exp (c*(t-x))*(d+c*(a+d*t))) := by
  funext t
  by_cases hx : t ≤ x <;> by_cases hl : l < t <;> by_cases hr : t ≤ r <;>
    simp [feature,affinePiece,Set.indicator,hx,hl,hr,le_min_iff]

private theorem feature_piece_integrable (c x a d l r : ℝ) :
    Integrable (fun t => feature c x t * affinePiece c a d l r t) := by
  rw [feature_piece,integrable_indicator_iff measurableSet_Ioc]
  exact (show Continuous (fun t : ℝ => Real.exp (c*(t-x))*(d+c*(a+d*t))) by
    fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self

private theorem exp_affine_interval (c x a d l r : ℝ) :
    (∫ t in l..r, Real.exp (c*(t-x))*(d+c*(a+d*t))) =
      Real.exp (c*(r-x))*(a+d*r) - Real.exp (c*(l-x))*(a+d*l) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ ((by fun_prop :
    Continuous (fun t : ℝ => Real.exp (c*(t-x))*(d+c*(a+d*t)))).intervalIntegrable ..)
  intro t _
  have hh := ((((hasDerivAt_id t).sub_const x).const_mul c).exp).mul
    (((hasDerivAt_id t).const_mul d).const_add a)
  apply (show HasDerivAt (fun t : ℝ => Real.exp (c*(t-x))*(a+d*t)) _ t from hh).congr_deriv
  dsimp; ring

private theorem feature_piece_integral (c x a d l r : ℝ) :
    (∫ t, feature c x t * affinePiece c a d l r t) =
    if l ≤ min r x then
      Real.exp (c*(min r x-x))*(a+d*min r x) - Real.exp (c*(l-x))*(a+d*l)
    else 0 := by
  rw [feature_piece,integral_indicator measurableSet_Ioc]
  split_ifs with h
  · rw [← intervalIntegral.integral_of_le h,exp_affine_interval]
  · rw [Ioc_eq_empty_of_le (le_of_not_ge h),setIntegral_empty]

private theorem tentTest_eq (c A t : ℝ) :
    tentTest c A t = affinePiece c A 1 (-A) 0 t + affinePiece c A (-1) 0 A t := by
  unfold tentTest affinePiece
  congr 1 <;> congr 1 <;> ext s <;> ring

theorem feature_test_integrable (c A x : ℝ) : Integrable (fun t => feature c x t*tentTest c A t) := by
  simp_rw [tentTest_eq,mul_add]
  exact (feature_piece_integrable ..).add (feature_piece_integrable ..)

/-- Reproducing identity for the nonsmooth triangular test; no differentiability at its kinks
is assumed and it holds for particles at those kinks. -/
theorem tent_reproduced {A : ℝ} (hA : 0 ≤ A) (c x : ℝ) :
    (∫ t, feature c x t * tentTest c A t) = tent A x := by
  simp_rw [tentTest_eq, mul_add]
  rw [integral_add (feature_piece_integrable ..) (feature_piece_integrable ..),
    feature_piece_integral,feature_piece_integral]
  unfold tent
  by_cases h₁ : x ≤ -A
  · have h₀ : x ≤ 0 := by linarith
    have hxA : x ≤ A := by linarith
    rw [min_eq_right h₀,min_eq_right hxA,abs_of_nonpos h₀,max_eq_right (by linarith)]
    split_ifs <;> simp_all <;> ring_nf <;> try grind
    have hx : x = 0 := by linarith
    subst x; simp_all; linarith
  · by_cases h₂ : x ≤ 0
    · have hxA : x ≤ A := by linarith
      rw [min_eq_right h₂,min_eq_right hxA, abs_of_nonpos h₂,max_eq_left (by linarith)]
      split_ifs <;> simp_all <;> ring_nf <;> try grind
      have hx : x = 0 := by linarith
      subst x; simp
    · have hx₀ := le_of_not_ge h₂
      rw [min_eq_left hx₀,abs_of_nonneg hx₀]
      by_cases h₃ : x ≤ A
      · rw [min_eq_right h₃,max_eq_left (by linarith)]
        split_ifs <;> simp_all <;> ring_nf <;> try grind
      · rw [min_eq_left (le_of_not_ge h₃), max_eq_right (by linarith)]
        split_ifs <;> simp_all <;> ring_nf <;> try grind

private theorem test_square (c A : ℝ) :
    (fun t => (tentTest c A t)^2) =
      (fun t => (Ioc (-A) 0).indicator (fun s => (1+c*(s+A))^2) t +
        (Ioc 0 A).indicator (fun s => (-1+c*(A-s))^2) t) := by
  funext t
  by_cases h₁ : t ∈ Ioc (-A) 0 <;> by_cases h₂ : t ∈ Ioc 0 A
  · exact False.elim (not_lt_of_ge h₁.2 h₂.1)
  all_goals simp [tentTest,Set.indicator,h₁,h₂]

private theorem polynomial_piece_integrable (c a b l r : ℝ) :
    Integrable ((Ioc l r).indicator (fun t : ℝ => (a+c*(t+b))^2)) := by
  rw [integrable_indicator_iff measurableSet_Ioc]
  exact (by fun_prop : Continuous (fun t : ℝ => (a+c*(t+b))^2)).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self

private theorem right_piece_integrable (c A : ℝ) :
    Integrable ((Ioc 0 A).indicator (fun s : ℝ => (-1+c*(A-s))^2)) := by
  rw [integrable_indicator_iff measurableSet_Ioc]
  exact (by fun_prop : Continuous (fun t : ℝ => (-1+c*(A-t))^2)).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self

theorem test_square_integrable (c A : ℝ) : Integrable (fun t => (tentTest c A t)^2) := by
  rw [test_square]
  exact (polynomial_piece_integrable ..).add (right_piece_integrable ..)

private def polyPrimitive (m b t : ℝ) := m^2*t^3/3+m*b*t^2+b^2*t
private theorem affine_square_interval (m b l r : ℝ) :
    (∫ t in l..r, (m*t+b)^2) = polyPrimitive m b r - polyPrimitive m b l := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ ((by fun_prop :
    Continuous (fun t : ℝ => (m*t+b)^2)).intervalIntegrable ..)
  intro t _
  unfold polyPrimitive
  have h := (((((hasDerivAt_id t).pow 3).const_mul (m^2)).div_const 3).add
    (((hasDerivAt_id t).pow 2).const_mul (m*b))).add ((hasDerivAt_id t).const_mul (b^2))
  apply (show HasDerivAt (fun t : ℝ => m^2*t^3/3+m*b*t^2+b^2*t) _ t from h).congr_deriv
  dsimp; ring

theorem test_square_integral {A : ℝ} (hA : 0 ≤ A) (c : ℝ) :
    (∫ t, (tentTest c A t)^2) = 2*A+2*c^2*A^3/3 := by
  rw [test_square,integral_add (polynomial_piece_integrable ..) (right_piece_integrable ..),
    integral_indicator measurableSet_Ioc,integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le (neg_nonpos.mpr hA), ← intervalIntegral.integral_of_le hA]
  have hl (s : ℝ) : 1+c*(s+A) = c*s+(1+c*A) := by ring
  have hr (s : ℝ) : -1+c*(A-s) = (-c)*s+(-1+c*A) := by ring
  simp_rw [hl,hr,affine_square_interval]
  unfold polyPrimitive
  ring

/-- A sharp explicit global lower certificate for each exponential interaction, for arbitrary
(possibly coincident) particles, tent radius, and test amplitude. -/
theorem exponential_tent_bound {c A : ℝ} (hc : 0 < c) (hA : 0 ≤ A) {n : ℕ}
    (x : Fin n → ℝ) (u : ℝ) :
    u * (∑ i, tent A (x i)) - u^2*(A/(2*c)+c*A^3/6) ≤
      (∑ i, ∑ j, Real.exp (-c*|x i-x j|))/2 := by
  let G (t : ℝ) := ∑ i, feature c (x i) t
  have hg (t : ℝ) : G t ^ 2 = ∑ i, ∑ j, feature c (x i) t*feature c (x j) t := by
    simp only [G,sq,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _; exact mul_comm _ _
  have hgI : Integrable (fun t => G t^2) := by
    simp_rw [hg]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => feature_product_integrable hc _ _
  have hgV : (∫ t, G t^2) = (∑ i, ∑ j, Real.exp (-c*|x i-x j|))/(2*c) := by
    simp_rw [hg]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => feature_product_integrable hc _ _))]
    simp_rw [integral_finsetSum _ (fun j _ => feature_product_integrable hc _ _),feature_gram hc,
      ← Finset.sum_div]
  have htI : Integrable (fun t => G t*tentTest c A t) := by
    simp only [G,Finset.sum_mul]
    exact integrable_finsetSum _ fun i _ => feature_test_integrable _ _ _
  have htV : (∫ t, G t*tentTest c A t) = ∑ i, tent A (x i) := by
    simp only [G,Finset.sum_mul]
    rw [integral_finsetSum _ (fun i _ => feature_test_integrable _ _ _)]
    simp_rw [tent_reproduced hA]
  have hpos : 0 ≤ ∫ t, ((2*c)^2*G t^2 - (4*c*u)*(G t*tentTest c A t)) +
      u^2*tentTest c A t^2 := by
    apply integral_nonneg; intro t
    change 0 ≤ (2*c)^2*G t^2 - (4*c*u)*(G t*tentTest c A t) + u^2*(tentTest c A t)^2
    calc 0 ≤ (2*c*G t - u*tentTest c A t)^2 := sq_nonneg _
         _ = _ := by ring
  have hi₁ : Integrable (fun t => (2*c)^2*G t^2 - (4*c*u)*(G t*tentTest c A t)) :=
    (hgI.const_mul _).sub (htI.const_mul _)
  rw [integral_add hi₁ ((test_square_integrable c A).const_mul (u^2)),
    integral_sub (hgI.const_mul _) (htI.const_mul _),integral_const_mul,integral_const_mul,
    integral_const_mul,hgV,htV,test_square_integral hA] at hpos
  field_simp at hpos ⊢
  nlinarith only [hpos]

#print axioms exponential_tent_bound

/-! Generic affine certificates reused by the asymmetric imaginary-mass trap.
Public aliases keep the original proofs and private constant names intact. -/
abbrev affineSegment := affinePiece
abbrev squarePrimitive := polyPrimitive
alias feature_affineSegment_integrable := feature_piece_integrable
alias feature_affineSegment_integral := feature_piece_integral
alias affine_square_integral := affine_square_interval

end AdS4CFT3.QuantumGas
