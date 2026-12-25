import AdS4CFT3.D4CollectiveCharacter
import AdS4CFT3.D4CollectiveMixedTrace

/-! # Global external-spin multiplicities after holomorphic quantization

A finite-flux occupation row does not say which external-spin
irreducibles occur. In particular the degree-three quartet line and
the doublet of traceless endomorphisms have different onset. We
transport the gauge-invariant polynomial trace to the holomorphic
sections; its normalized scalar insertion is an actual right inverse.
The resulting seven-by-four table counts spin j=0,1/2,1,3/2 multiplets
and reconstructs every ordinary occupation rank. -/
noncomputable section
namespace AdS4CFT3.D4CollectiveSpinCharacter
open D4CollectiveAnalytic (BivectorSections TangentSections realize)
open D4GoldstinoLevels (sections)
open D4CollectiveMixedTensorAnalytic (hol equivalence)
open D4CollectiveCharacter (occupations)

def trace (d : ℕ) : hol ((d+1:ℕ):ℤ) →ₗ[ℂ] sections d :=
  (realize d).toLinearMap.comp ((D4CollectiveMixedTrace.trace d).comp
    (equivalence (d+1)).symm.toLinearMap)

theorem onto (d : ℕ) : Function.Surjective (trace d) := by
  intro p
  obtain ⟨a,ha⟩ := D4CollectiveMixedTrace.onto d ((realize d).symm p)
  refine ⟨equivalence (d+1) a,?_⟩
  simp [trace,ha]

def scalar (d : ℕ) (p : sections d) : hol ((d+1:ℕ):ℤ) :=
  equivalence (d+1) (D4CollectiveMixedTrace.diagonal d ((realize d).symm p))

theorem scalar_trace (d : ℕ) (p : sections d) : trace d (scalar d p)=(3:ℂ) • p := by
  simp [trace,scalar,D4CollectiveMixedTrace.trace_identity]

def tracefreeEquiv (d : ℕ) :
    LinearMap.ker (D4CollectiveMixedTrace.trace d) ≃ₗ[ℂ] LinearMap.ker (trace d) := by
  letI : AddCommGroup (hol ((d+1:ℕ):ℤ)) := Module.addCommMonoidToAddCommGroup ℂ
  letI : AddCommGroup (D4CollectiveMixedTensorCore.space (d+1)) := Module.addCommMonoidToAddCommGroup ℂ
  exact D4CollectiveAnalytic.restrictEquiv (equivalence (d+1)) _ _ fun a=>by
    change realize d (D4CollectiveMixedTrace.trace d ((equivalence _).symm (equivalence _ a)))=0 ↔ _
    rw [LinearEquiv.symm_apply_apply,← (realize d).map_zero]
    exact (realize d).injective.eq_iff

theorem kernel_rank (d : ℕ) :
    Module.finrank ℂ (LinearMap.ker (trace d))=D4CollectiveMixedTrace.traceless d :=
  (tracefreeEquiv d).finrank_eq.symm

def copies (N : ℕ) := if 2≤N then Module.finrank ℂ (LinearMap.ker (trace (N-2))) else 0

theorem rank_line_and_free (N : ℕ) :
    Module.finrank ℂ (hol ((N:ℤ)-1))=Module.finrank ℂ (sections ((N:ℤ)-2))+copies N := by
  by_cases h : 2≤N
  · let d := N-2
    have e : (N:ℤ)-1=((d+1:ℕ):ℤ) := by dsimp only [d]; omega
    have e' : (N:ℤ)-2=(d:ℤ) := by dsimp only [d]; omega
    rw [e,e',copies,if_pos h,kernel_rank,← (equivalence (d+1)).finrank_eq,
      ← (realize d).finrank_eq,ABJM.four_variable_homogeneous_rank]
    exact (D4CollectiveMixedTrace.split_rank d).symm
  · have hN : N=0 ∨ N=1 := by omega
    rcases hN with rfl|rfl
    · have s : 2*Module.finrank ℂ (hol ((0:ℤ)-1))=0 :=
        D4CollectiveMixedTensorAnalytic.shifted 0 1
      have t : Module.finrank ℂ (sections ((0:ℤ)-2))=0 := D4CollectiveFluxCounts.line_rank 0 2
      change Module.finrank ℂ (hol ((0:ℤ)-1))=Module.finrank ℂ (sections ((0:ℤ)-2))+copies 0
      rw [t,copies,if_neg (by omega)]; omega
    · have s : 2*Module.finrank ℂ (hol ((1:ℤ)-1))=0 :=
        D4CollectiveMixedTensorAnalytic.shifted 1 1
      have t : Module.finrank ℂ (sections ((1:ℤ)-2))=0 := D4CollectiveFluxCounts.line_rank 1 2
      change Module.finrank ℂ (hol ((1:ℤ)-1))=Module.finrank ℂ (sections ((1:ℤ)-2))+copies 1
      rw [t,copies,if_neg (by omega)]; omega

/-- Each entry counts *copies of the irreducible*, not magnetic
components. The four columns denote twice spin 0,1,2,3. -/
def multiplets (N : ℕ) : Fin 7 → Fin 4 → ℕ := ![
  ![Module.finrank ℂ (sections N),0,0,0],
  ![0,Module.finrank ℂ (BivectorSections N),0,0],
  ![Module.finrank ℂ (D4CollectiveCurvatureAnalytic.hol N),0,
    Module.finrank ℂ (TangentSections ((N:ℤ)-1)),0],
  ![0,copies N,0,Module.finrank ℂ (sections ((N:ℤ)-2))],
  ![Module.finrank ℂ (D4CollectiveSymmetricAnalytic.SymmetricSections ((N:ℤ)-2)),0,
    Module.finrank ℂ (BivectorSections ((N:ℤ)-2)),0],
  ![0,Module.finrank ℂ (TangentSections ((N:ℤ)-3)),0,0],
  ![Module.finrank ℂ (sections ((N:ℤ)-4)),0,0,0]]

def dimension (a : Fin 4 → ℕ) := a 0+2*a 1+3*a 2+4*a 3

theorem dimension_recovers (N : ℕ) (q : Fin 7) : dimension (multiplets N q)=occupations N q := by
  fin_cases q <;> simp [dimension,multiplets,occupations,D4CollectiveFourth.allFour,
    D4CollectiveFourth.middle_count,rank_line_and_free] <;> omega

/-- Character for the external-spin maximal torus. There are no
denominators singular at unit fugacity: use the finite character
rather than a Weyl quotient. -/
def su2 (a : Fin 4 → ℕ) (z : ℂ) :=
  (a 0:ℂ)+(a 1:ℂ)*(z+z⁻¹)+(a 2:ℂ)*(z^2+1+(z⁻¹)^2)+
    (a 3:ℂ)*(z^3+z+z⁻¹+(z⁻¹)^3)

theorem conjugate_weight (a : Fin 4 → ℕ) (z : ℂ) : su2 a z⁻¹=su2 a z := by
  unfold su2; rw [inv_inv]; ring

theorem at_one (a : Fin 4 → ℕ) : su2 a 1=(dimension a:ℕ) := by
  simp [dimension,su2]; ring

theorem at_center (a : Fin 4 → ℕ) :
    su2 a (-1)=(a 0:ℂ)-2*(a 1:ℂ)+3*(a 2:ℂ)-4*(a 3:ℂ) := by
  norm_num [su2]; ring

theorem unrefined (N : ℕ) (q : Fin 7) : su2 (multiplets N q) 1=(occupations N q:ℕ) := by
  rw [at_one,dimension_recovers]

/-- Odd exterior occupations have half-odd-integral external spin;
even ones have integral spin. This is a representation statement
independent of the SU(4) center acting on flavor. -/
theorem spin_statistics (N : ℕ) (q : Fin 7) :
    su2 (multiplets N q) (-1)=(-1:ℂ)^q.val*(occupations N q:ℕ) := by
  rw [← dimension_recovers N q,at_center]
  fin_cases q <;> simp [multiplets,dimension] <;> ring

theorem middle_examples : copies 2=0 ∧ copies 3=20 ∧ copies 4=64 ∧ copies 5=140 := by
  rcases D4CollectiveMixedTrace.first_traceless with ⟨a,b,c,d⟩
  exact ⟨(kernel_rank 0).trans a,(kernel_rank 1).trans b,
    (kernel_rank 2).trans c,(kernel_rank 3).trans d⟩

end AdS4CFT3.D4CollectiveSpinCharacter
#print axioms AdS4CFT3.D4CollectiveSpinCharacter.tracefreeEquiv
#print axioms AdS4CFT3.D4CollectiveSpinCharacter.spin_statistics
