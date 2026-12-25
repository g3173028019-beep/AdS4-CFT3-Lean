import AdS4CFT3.D4CollectiveSpinCharacter
import AdS4CFT3.D4CollectiveRankObstruction
import AdS4CFT3.D4CollectiveSupercurrentColor

/-! # Rank-two collective slot versus the extra-current short multiplet

Standard physical input for this comparison: the 3D N=6 extra
supersymmetry-current short multiplet and its conjugate, with
superprimary of dimension 1. See Shan Hu, Phys. Rev. D 104, 125018,
arXiv:2110.01335v3, eqs. (10.36)–(10.37). One Q has dimension 1/2.
Encode only the indicated spin multiplicities, in one orientation.
The independently derived rank-two D4 orbit reproduces this entire
spin table, not only the total number of components. The top quartet
has the explicit kinetic derivative-symbol candidate of the preceding
work. This comparison does not identify the monopole dressing or
different possible copies of the interacting short multiplet. -/
noncomputable section
namespace AdS4CFT3.D4CollectiveQuartetContent
open D4CollectiveSpinCharacter (multiplets dimension copies)
open D4CollectiveCharacter (occupations)
open D4CollectiveAnalytic (BivectorSections TangentSections)
open D4GoldstinoLevels (sections)

def short : Fin 7→Fin 4→ℕ := ![
  ![10,0,0,0],![0,15,0,0],![10,0,6,0],![0,0,0,1],
  ![0,0,0,0],![0,0,0,0],![0,0,0,0]]

theorem zero_of_dim (a : Fin 4→ℕ) (h : dimension a=0) : a=0 := by
  unfold dimension at h; funext i;fin_cases i
  · change a 0=0;omega
  · change a 1=0;omega
  · change a 2=0;omega
  · change a 3=0;omega

theorem spin_match : multiplets 2=short := by
  have ranks := D4CollectiveCharacter.small_flux.2.2.1
  have d0:=D4CollectiveSpinCharacter.dimension_recovers 2 0
  have d1:=D4CollectiveSpinCharacter.dimension_recovers 2 1
  have d3:=D4CollectiveSpinCharacter.dimension_recovers 2 3
  rw [ranks] at d0 d1 d3
  have c0 : Module.finrank ℂ (sections 2)=10 := by simpa [dimension,multiplets] using d0
  have c1 : Module.finrank ℂ (BivectorSections 2)=15 := by
    change 0+2*Module.finrank ℂ (BivectorSections 2)+3*0+4*0=30 at d1;omega
  have c2s : Module.finrank ℂ (D4CollectiveCurvatureAnalytic.hol 2)=10 := by
    simpa using D4CollectiveCurvatureAnalytic.rank 2
  have c2t : Module.finrank ℂ (TangentSections ((2:ℤ)-1))=6 := by
    have e:=D4CollectiveFluxCounts.tangent_rank 2 1
    change 2*Module.finrank ℂ (TangentSections ((2:ℤ)-1))=12 at e;omega
  have c3 : Module.finrank ℂ (sections ((2:ℤ)-2))=1 := by
    have e:=D4CollectiveFluxCounts.line_rank 2 2; simpa using e
  have d4 : multiplets 2 4=0 := zero_of_dim _ ((D4CollectiveSpinCharacter.dimension_recovers 2 4).trans (congrFun ranks 4))
  have d5 : multiplets 2 5=0 := zero_of_dim _ ((D4CollectiveSpinCharacter.dimension_recovers 2 5).trans (congrFun ranks 5))
  have d6 : multiplets 2 6=0 := zero_of_dim _ ((D4CollectiveSpinCharacter.dimension_recovers 2 6).trans (congrFun ranks 6))
  funext q;fin_cases q
  · change ![Module.finrank ℂ (sections 2),0,0,0]=_;rw [c0];rfl
  · change ![0,Module.finrank ℂ (BivectorSections 2),0,0]=_;rw [c1];rfl
  · change ![Module.finrank ℂ (D4CollectiveCurvatureAnalytic.hol 2),0,
      Module.finrank ℂ (TangentSections ((2:ℤ)-1)),0]=_;rw [c2s,c2t];rfl
  · change ![0,copies 2,0,Module.finrank ℂ (sections ((2:ℤ)-2))]=_
    rw [D4CollectiveSpinCharacter.middle_examples.1,c3];rfl
  · change multiplets 2 4=_; rw [d4];funext i;fin_cases i <;> rfl
  · change multiplets 2 5=_; rw [d5];funext i;fin_cases i <;> rfl
  · change multiplets 2 6=_; rw [d6];funext i;fin_cases i <;> rfl

def delta (q : Fin 7) : ℚ := 1+(q.val:ℚ)/2
def spin (s : Fin 4) : ℚ := (s.val:ℚ)/2

theorem top_quantum_numbers : multiplets 2 3=![0,0,0,1] ∧ delta 3=5/2 ∧ spin 3=3/2 := by
  rw [spin_match];norm_num [short,delta,spin]

theorem vector_quantum_numbers : multiplets 2 2=![10,0,6,0] ∧ delta 2=2 ∧ spin 2=1 := by
  rw [spin_match];norm_num [short,delta,spin]

theorem forbidden_replacement_present_quartet (E : Type*) :
    Module.finrank ℂ (D4CollectiveRankObstruction.pure E 2 3)=0 ∧
    multiplets 2 3=![0,0,0,1] ∧
    (∃ (Y Ψ : D4CollectiveSupercurrentColor.Fields) (u v z : D4CollectiveSupercurrentSymbol.S),
      MvPolynomial.eval z (D4CollectiveSupercurrentColor.candidate Y Ψ u v)≠0) :=
  ⟨(D4CollectiveRankObstruction.first_failure E).1,top_quantum_numbers.1,
    D4CollectiveSupercurrentColor.distinct_from_pure.2⟩

end AdS4CFT3.D4CollectiveQuartetContent
#print axioms AdS4CFT3.D4CollectiveQuartetContent.spin_match
#print axioms AdS4CFT3.D4CollectiveQuartetContent.forbidden_replacement_present_quartet
