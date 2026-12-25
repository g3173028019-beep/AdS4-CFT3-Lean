import AdS4CFT3.M2FIRankTwoLocalizedMultitrace
/-! # Decoupled center and interacting rank-two FI stress two-point functions
For a two-letter holomorphic matrix trace, the identity permutation
represents (Tr X)^2 and the transposition represents Tr X². Removing
(Tr X)^2/2 is the actual U(2) traceless projection. Both null-polarized
insertions are normalized with the microscopic unit jump. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2FIRankTwo
open Finset M2FIRankTwoColorFlow
def twoSingles:Equiv.Perm (Fin 2):=1
def doubleCycle:Equiv.Perm (Fin 2):=Equiv.swap 0 1

/-- Only 2! slot bijections and four vertex colorings on each side. -/
theorem quadratic_counts :
    (multiplicity twoSingles twoSingles 0,multiplicity twoSingles twoSingles 1)=(8,0) ∧
    (multiplicity twoSingles doubleCycle 0,multiplicity twoSingles doubleCycle 1)=(4,0) ∧
    (multiplicity doubleCycle twoSingles 0,multiplicity doubleCycle twoSingles 1)=(4,0) ∧
    (multiplicity doubleCycle doubleCycle 0,multiplicity doubleCycle doubleCycle 1)=(4,4):=by
  decide +kernel

theorem true_quadratic_entry (s t:Equiv.Perm (Fin 2))(ζ:ℝ):
    pairedObservable s t ζ=(multiplicity s t 0:ℂ)/4+
      (multiplicity s t 1:ℂ)/4*((1+4*(ζ:ℂ)^2)/6):=by
  rw [all_closed_trace_pairings]
  norm_num [Finset.sum_range_succ,exactGap,realFactor] <;>ring

theorem full_quadratic_matrix (ζ:ℝ):
    pairedObservable twoSingles twoSingles ζ=2 ∧
    pairedObservable twoSingles doubleCycle ζ=1 ∧
    pairedObservable doubleCycle twoSingles ζ=1 ∧
    pairedObservable doubleCycle doubleCycle ζ=1+(1+4*(ζ:ℂ)^2)/6:=by
  obtain ⟨h₁,h₂,h₃,h₄⟩:=quadratic_counts
  simp only [Prod.mk.injEq] at h₁ h₂ h₃ h₄
  simp only [true_quadratic_entry,h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,h₄.1,h₄.2]
  norm_num

/-- Center C=(Tr X)^2/2 and relative stress R=Tr X²−(Tr X)^2/2,
written bilinearly before performing the physical FI integral. -/
def centerCenter (ζ:ℝ):ℂ:=pairedObservable twoSingles twoSingles ζ/4
def relativeCenter (ζ:ℝ):ℂ:=pairedObservable doubleCycle twoSingles ζ/2-centerCenter ζ
def centerRelative (ζ:ℝ):ℂ:=pairedObservable twoSingles doubleCycle ζ/2-centerCenter ζ
def relativeRelative (ζ:ℝ):ℂ:=pairedObservable doubleCycle doubleCycle ζ-
  pairedObservable twoSingles doubleCycle ζ/2-pairedObservable doubleCycle twoSingles ζ/2+centerCenter ζ

theorem physical_center_removal (ζ:ℝ):
    centerCenter ζ=1/2 ∧ relativeCenter ζ=0 ∧ centerRelative ζ=0 ∧
    relativeRelative ζ=(2/3:ℂ)*(1+(ζ:ℂ)^2):=by
  obtain ⟨a,b,c,d⟩:=full_quadratic_matrix ζ
  refine ⟨?_,?_,?_,?_⟩ <;>simp only [centerCenter,relativeCenter,centerRelative,relativeRelative,a,b,c,d] <;>ring

#print axioms full_quadratic_matrix
#print axioms physical_center_removal
end AdS4CFT3.M2FIRankTwo
