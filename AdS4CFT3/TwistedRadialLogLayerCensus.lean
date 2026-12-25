import AdS4CFT3.TwistedRadialLogCosts
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.Floor.Semiring
/-!
# A finite layer-cake for the logarithmic price of small spacings

For 0 < x ≤ 1, its height records exactly the number of integer
logarithmic thresholds below which x falls. At each rank the sum over
all sites is exactly a finite sum of bad-site counts. Replacing the true
logarithmic price log(1+x⁻¹) by this count changes it by at most a
constant per site and therefore does not affect the N sqrt N test.
-/
noncomputable section
namespace AdS4CFT3.Twisted.RadialPinning
open Finset Real Filter
open scoped Topology

def logHeight (x : ℝ) : ℕ := ⌈-Real.log x⌉₊

def expCut (m : ℕ) : ℝ := Real.exp (-(m:ℝ))

theorem expCut_pos (m : ℕ) : 0<expCut m := Real.exp_pos _

theorem expCut_le_one (m : ℕ) : expCut m≤1 := by
  simp [expCut]

theorem active_height {x : ℝ} (pos : 0<x) (m : ℕ) : m<logHeight x ↔ x<expCut m := by
  rw [logHeight,Nat.lt_ceil,expCut,←Real.log_lt_iff_lt_exp pos]
  exact ⟨fun h=>by linarith,fun h=>by linarith⟩

theorem price_and_height {x : ℝ} (pos : 0<x) (cap : x≤1) :
    Real.log (1+x⁻¹)≤(logHeight x:ℝ)+Real.log 2 ∧
      (logHeight x:ℝ)≤Real.log (1+x⁻¹)+1 := by
  have logInv := Real.log_inv x
  have inverse : 1≤x⁻¹ := (one_le_inv₀ pos).mpr cap
  have half : Real.log (1+x⁻¹) ≤ Real.log 2 + Real.log x⁻¹ := by
    rw [←Real.log_mul (by norm_num : (2:ℝ)≠0) (inv_ne_zero pos.ne')]
    exact Real.log_le_log (by positivity) (by linarith)
  have bottom : Real.log x⁻¹≤Real.log (1+x⁻¹) := Real.log_le_log (inv_pos.mpr pos) (by linarith)
  have h₁ := Nat.le_ceil (-Real.log x)
  have h₂ := Nat.ceil_lt_add_one (neg_nonneg.mpr (Real.log_nonpos pos.le cap))
  change Real.log (1+x⁻¹)≤(⌈-Real.log x⌉₊:ℝ)+Real.log 2 ∧ _
  constructor
  · linarith only [h₁,half,logInv]
  · change (⌈-Real.log x⌉₊:ℝ) ≤ Real.log (1+x⁻¹)+1
    linarith only [h₂,logInv,bottom]

theorem finite_height_layers {ι : Type*} [Fintype ι] (height : ι→ℕ) (M : ℕ)
    (upper : ∀ i,height i≤M) :
    (∑ m∈range M,(univ.filter (fun i=>m<height i)).card)=∑ i,height i := by
  simp_rw [Finset.card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [←Finset.card_filter]
  have e : (range M).filter (fun m=>m<height i)=range (height i) := by
    ext m
    simp only [mem_filter,mem_range]
    exact ⟨And.right,fun z=>⟨z.trans_le (upper i),z⟩⟩
  rw [e,card_range]

def maxHeight {ι : Type*} [Fintype ι] (x : ι→ℝ) : ℕ := univ.sup (logHeight ∘ x)

theorem exact_price_census {ι : Type*} [Fintype ι] (x : ι→ℝ) (pos : ∀ i,0<x i) :
    (∑ m∈range (maxHeight x),(univ.filter (fun i=>x i<expCut m)).card)=∑ i,logHeight (x i) := by
  have h := finite_height_layers (fun i=>logHeight (x i)) (maxHeight x) (fun i=>le_sup (f:=logHeight ∘ x) (mem_univ i))
  simpa only [active_height (pos _) _] using h

theorem log_price_from_census {N : ℕ} (x : Fin N→ℝ) (pos : ∀ i,0<x i) (cap : ∀ i,x i≤1) :
    (∑ i,Real.log (1+(x i)⁻¹)) ≤
      ((∑ m∈range (maxHeight x),(univ.filter (fun i=>x i<expCut m)).card):ℕ)+(N:ℝ)*Real.log 2 := by
  rw [exact_price_census x pos]
  have h := sum_le_sum (s:=univ) (fun i _=>(price_and_height (pos i) (cap i)).1)
  simpa [sum_add_distrib,nsmul_eq_mul] using h

theorem log_price_at_cutoff {N : ℕ} (x : Fin N→ℝ) (pos : ∀ i,0<x i) (cap : ∀ i,x i≤1)
    (M : ℕ) (stopped : ∀ i,expCut M≤x i) :
    (∑ i,Real.log (1+(x i)⁻¹)) ≤
      ((∑ m∈range M,(univ.filter (fun i=>x i<expCut m)).card):ℕ)+(N:ℝ)*Real.log 2 := by
  have bound (i) : logHeight (x i)≤M :=
    le_of_not_gt (fun gt=>(not_lt.mpr (stopped i)) ((active_height (pos i) _).mp gt))
  have exactCensus := finite_height_layers (fun i=>logHeight (x i)) M bound
  simp only [active_height (pos _) _] at exactCensus
  rw [exactCensus]
  have h := sum_le_sum (s:=univ) (fun i _=>(price_and_height (pos i) (cap i)).1)
  simpa [sum_add_distrib,nsmul_eq_mul] using h

theorem census_from_log_price {N : ℕ} (x : Fin N→ℝ) (pos : ∀ i,0<x i) (cap : ∀ i,x i≤1) :
    ((∑ m∈range (maxHeight x),(univ.filter (fun i=>x i<expCut m)).card):ℕ) ≤
      (∑ i,Real.log (1+(x i)⁻¹))+(N:ℝ) := by
  rw [exact_price_census x pos]
  have h := sum_le_sum (s:=univ) (fun i _=>(price_and_height (pos i) (cap i)).2)
  simpa [sum_add_distrib,nsmul_eq_mul] using h

#print axioms exact_price_census
#print axioms log_price_from_census
end AdS4CFT3.Twisted.RadialPinning
