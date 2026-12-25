import AdS4CFT3.HydroGibbsDensityKMS
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Kubo's thermal weight and static linear response

The logarithmic-mean weight converts a Wightman density into the static
dispersion integrand. Its value at zero retains transitions within
degenerate eigenspaces. In a finite Gibbs ensemble it integrates the
imaginary-time two-point function, rather than postulating a sum rule.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval BigOperators
namespace AdS4CFT3.Planar.Hydro.Spectral.Kubo

def kernel (β ω : ℝ) : ℝ :=
  if ω=0 then 1 else (1 - Real.exp (-β*ω))/(β*ω)

@[simp] theorem kernel_zero (β : ℝ) : kernel β 0=1 := by simp [kernel]

theorem kernel_positive {β : ℝ} (bp : 0<β) (ω : ℝ) : 0<kernel β ω := by
  rcases lt_trichotomy ω 0 with h|h|h
  · rw [kernel,ite_eq_right h.ne]
    exact div_pos_of_neg_of_neg (sub_neg.mpr (Real.one_lt_exp_iff.mpr (by nlinarith [mul_neg_of_pos_of_neg bp h])))
      (mul_neg_of_pos_of_neg bp h)
  · simp [h]
  · rw [kernel,ite_eq_right h.ne']
    exact div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos bp h]))) (mul_pos bp h)

theorem kernel_continuous {β : ℝ} (bp : 0<β) : Continuous (kernel β) := by
  apply continuous_iff_continuousAt.mpr
  intro ω
  by_cases hm : ω=0
  · subst ω
    apply continuousAt_iff_punctured_nhds.mpr
    rw [kernel_zero]
    have d := (Gibbs.thermal_slope β).div_const β
    rw [div_self bp.ne'] at d
    apply d.congr'
    filter_upwards [self_mem_nhdsWithin (s:=({0}ᶜ : Set ℝ))] with x hx
    rw [kernel,ite_eq_right (show x≠0 from hx)]
    ring
  · have hn : ∀ᶠ x in 𝓝 ω, x≠0 := eventually_ne_nhds hm
    have C : ContinuousAt (fun x : ℝ => (1-Real.exp (-β*x))/(β*x)) ω := by
      fun_prop (disch := exact mul_ne_zero bp.ne' hm)
    apply C.congr_of_eventuallyEq
    filter_upwards [hn] with x hx
    simp [kernel,hx]

/-- Real imaginary-time average for each Lehmann gap (including zero). -/
theorem kernel_interval {β : ℝ} (bp : 0<β) (ω : ℝ) :
    kernel β ω = ∫ t : ℝ in 0..1, Real.exp ((-β*ω)*t) := by
  by_cases n : ω=0
  · simp [n]
  · have hn : -β*ω ≠ 0 := mul_ne_zero (neg_ne_zero.mpr bp.ne') n
    rw [intervalIntegral.integral_comp_mul_left Real.exp hn,integral_exp,kernel,ite_eq_right n]
    simp only [mul_one,mul_zero,Real.exp_zero,smul_eq_mul]
    field_simp [n,bp.ne']; ring

/-- Single-transition detailed balance makes the spectral Kubo weight a
symmetric function of the pair of energy levels. This remains true at
an accidental degeneracy, where a naive quotient would lose the term. -/
theorem swap_levels (β : ℝ) (u v : ℝ) :
    Real.exp (-β*u)*kernel β (v-u) = Real.exp (-β*v)*kernel β (u-v) := by
  by_cases eq : u=v
  · simp [eq]
  · have uv : u-v≠0 := sub_ne_zero.mpr eq
    have vu : v-u≠0 := sub_ne_zero.mpr (Ne.symm eq)
    have eu : Real.exp (-β*(u-v))*Real.exp (-β*v)=Real.exp (-β*u) := by
      rw [← Real.exp_add]; congr 1; ring
    have ev : Real.exp (-β*(v-u))*Real.exp (-β*u)=Real.exp (-β*v) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [kernel,kernel,ite_eq_right uv,ite_eq_right vu]
    have n₁ : Real.exp (-β*u)*(1-Real.exp (-β*(v-u))) =
        Real.exp (-β*u)-Real.exp (-β*v) := by linear_combination -ev
    have n₂ : Real.exp (-β*v)*(1-Real.exp (-β*(u-v))) =
        Real.exp (-β*v)-Real.exp (-β*u) := by linear_combination -eu
    rw [← mul_div_assoc,← mul_div_assoc,n₁,n₂,show β*(u-v)= -(β*(v-u)) by ring,div_neg,← neg_div,neg_sub]

/-- This is the Euclidean-time averaged density correlator. The
parameter t runs from 0 to 1, i.e. Euclidean time τ = β t. -/
def imaginaryCorrelator {ι : Type*} [Fintype ι] (β : ℝ) (E : ι → ℝ)
    (A : ι → ι → ℝ) (t : ℝ) : ℝ :=
  (∑ i, ∑ j, (Real.exp (-β*E i)*A i j) * Real.exp ((-β*(E j-E i))*t)) /
    Gibbs.partition β E

def transitionAverage {ι : Type*} [Fintype ι] (β : ℝ) (E : ι → ℝ)
    (A : ι → ι → ℝ) : ℝ :=
  (∑ i, ∑ j, (Real.exp (-β*E i)*A i j)*kernel β (E j-E i)) /
    Gibbs.partition β E

/-- For any finite spectrum the Kubo sum equals the imaginary-time
thermal average exactly; no real-time continuation or infinite-volume
limit occurs here. If A is not centred, a disconnected term is included. -/
theorem euclidean_average {ι : Type*} [Fintype ι] {β : ℝ} (bp : 0<β)
    (E : ι → ℝ) (A : ι → ι → ℝ) :
    (∫ t : ℝ in 0..1, imaginaryCorrelator β E A t) = transitionAverage β E A := by
  classical
  let atom := fun (i j : ι) (t : ℝ) =>
    (Real.exp (-β*E i)*A i j)*Real.exp ((-β*(E j-E i))*t)
  have integr (i j : ι) : IntervalIntegrable (atom i j) volume 0 1 := by
    apply Continuous.intervalIntegrable
    unfold atom; fun_prop
  unfold imaginaryCorrelator transitionAverage
  rw [intervalIntegral.integral_div]
  congr 1
  change (∫ t : ℝ in 0..1, ∑ i, ∑ j, atom i j t)=_
  rw [intervalIntegral.integral_finsetSum (f:=fun i t => ∑ j, atom i j t) (fun i _ => by apply Continuous.intervalIntegrable; apply continuous_finsetSum; intro j _; unfold atom; fun_prop)]
  apply Finset.sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_finsetSum (fun j _ => integr i j)]
  apply Finset.sum_congr rfl
  intro j _
  unfold atom
  rw [intervalIntegral.integral_const_mul,kernel_interval bp]

/-- The retarded input is tested independently of its static sum; at
all nonzero frequencies the Kubo integral equals the unsubtracted
static dispersion integrand with the stated convention. -/
theorem kernel_pair {β ω S B R : ℝ} (bp : 0<β) (wn : ω≠0)
    (H : Gibbs.PairAt β ω S B R) : kernel β ω*S = (2/β)*(R/ω) := by
  rw [kernel,ite_eq_right wn]
  have ne := mul_ne_zero bp.ne' wn
  field_simp [bp.ne',wn]
  simpa only [neg_mul] using H.balance

end AdS4CFT3.Planar.Hydro.Spectral.Kubo
