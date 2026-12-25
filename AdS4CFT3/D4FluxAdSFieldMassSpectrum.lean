import AdS4CFT3.D4FluxElevenDimensionalKKFields

/-! # Effective masses and boundary-condition options for the full M2 spectrum

We use the standard AdS₄ mass/energy dictionaries, distinguishing the
Fierz–Pauli graviton mass (vanishes at Δ=3), Proca mass (vanishes at
Δ=2), scalar mass and signed first-order fermion mass magnitude. In
particular a massless gravitino has curvature mass |mL|=1, not zero.
The complete round-sphere table singles out a unique BF-saturating
scalar level and exactly three allowed scalar field families/levels
strictly inside the two-quantization window. The endpoint itself is not
included in the ordinary two-normalizable-falloff criterion. -/
namespace AdS4CFT3.D4FluxAdSFieldMassSpectrum
open D4FluxElevenDimensionalKKFields (Family table allowed energy spin)
def twice (n:ℕ) (s:Family):ℕ:=n+s.energyShift
def scalarMass (Δ:ℚ):ℚ:=Δ*(Δ-3)
def vectorMass (Δ:ℚ):ℚ:=(Δ-1)*(Δ-2)
def spinTwoMass (Δ:ℚ):ℚ:=Δ*(Δ-3)
def firstOrder (Δ:ℚ):ℚ:=Δ-3/2
def alternateScalar (Δ:ℚ):Prop:=-9/4<scalarMass Δ ∧ scalarMass Δ< -5/4
theorem energy_twice (n:ℕ) (s:Family):energy n s=(twice n s:ℚ)/2:=by simp [energy,twice]
theorem scalar_BF (Δ:ℚ): -9/4≤ scalarMass Δ := by unfold scalarMass;nlinarith [sq_nonneg (2*Δ-3)]
theorem BF_eq (Δ:ℚ):scalarMass Δ= -9/4 ↔ Δ=3/2 := by
  rw [show scalarMass Δ=(Δ-3/2)^2-9/4 by unfold scalarMass;ring]
  constructor
  · intro H;have z:(Δ-3/2)^2=0:=by linarith
    have E:=pow_eq_zero_iff (by decide:2≠0) |>.mp z;linarith
  · rintro rfl;norm_num
theorem alternate_energy (e:ℕ):alternateScalar ((e:ℚ)/2) ↔e=2 ∨e=4 := by
  constructor
  · intro H
    unfold alternateScalar scalarMass at H
    have low:1<(e:ℚ):=by by_contra! h;nlinarith [sq_nonneg ((e:ℚ)-1)]
    have hi:(e:ℚ)<5:=by by_contra! h;nlinarith [sq_nonneg ((e:ℚ)-5)]
    have G:1<e:=by exact_mod_cast low
    have B:e<5:=by exact_mod_cast hi
    interval_cases e <;>norm_num at *
  · rintro (rfl|rfl) <;>norm_num [alternateScalar,scalarMass]
/-- Closed classification computed once; the variable level is handled
symbolically rather than repeatedly expanding all fifteen table entries. -/
theorem scalar_bands :∀j:Fin 15,(table j).spin2=0→
    (j=10 ∧(table j).energyShift=2) ∨(j=11 ∧(table j).energyShift=4) ∨
    (6≤(table j).energyShift ∧j≠10 ∧j≠11) := by decide
theorem fermion_bands :∀j:Fin 15,((table j).spin2=1 ∨(table j).spin2=3)→3≤(table j).energyShift := by decide
theorem dirac_bands :∀j:Fin 15,(table j).spin2=1→
    (j=6 ∧(table j).energyShift=3) ∨(j≠6 ∧5≤(table j).energyShift) := by decide
theorem scalar_window (n:ℕ) (j:Fin 15) (A:allowed n (table j)) (S:(table j).spin2=0):
    alternateScalar (energy n (table j)) ↔
      (n=0 ∧j=10) ∨(n=0 ∧j=11) ∨(n=2 ∧j=10) := by
  rw [energy_twice,alternate_energy]
  unfold twice;rcases scalar_bands j S with ⟨J,B⟩|⟨J,B⟩|⟨B,J,Q⟩ <;>omega
theorem scalar_BF_level (n:ℕ) (j:Fin 15) (A:allowed n (table j)) (S:(table j).spin2=0):
    scalarMass (energy n (table j))= -9/4 ↔n=1 ∧j=10 := by
  rw [BF_eq,energy_twice]
  have eq:(twice n (table j):ℚ)/2=3/2 ↔twice n (table j)=3:=by
    constructor
    · intro H;have E:(twice n (table j):ℚ)=3:=by linarith
      exact_mod_cast E
    · intro H;rw [H];norm_num
  rw [eq]
  unfold twice;rcases scalar_bands j S with ⟨J,B⟩|⟨J,B⟩|⟨B,J,Q⟩ <;>omega
theorem lowest_pair:
    scalarMass (energy 0 (table 10))= -2 ∧scalarMass (energy 0 (table 11))= -2 ∧
    energy 0 (table 10)=1 ∧energy 0 (table 11)=2 := by norm_num [scalarMass,energy,table,Matrix.cons_val_succ]
theorem shadow (Δ:ℚ):scalarMass (3-Δ)=scalarMass Δ := by unfold scalarMass;ring
theorem quantization_roots (Δ σ:ℚ):scalarMass Δ=scalarMass σ ↔Δ=σ ∨Δ=3-σ := by
  rw [←sub_eq_zero,show scalarMass Δ-scalarMass σ=(Δ-σ)*(Δ-(3-σ)) by unfold scalarMass;ring,mul_eq_zero,sub_eq_zero,sub_eq_zero]
theorem fermion_energy (n:ℕ) (j:Fin 15) (S:(table j).spin2=1 ∨(table j).spin2=3):
    3≤twice n (table j) := by
  have B:=fermion_bands j S;unfold twice;omega
theorem dirac_option (n:ℕ) (j:Fin 15) (S:(table j).spin2=1):
    |firstOrder (energy n (table j))|<1/2 ↔n=0 ∧j=6 := by
  have F:=fermion_energy n j (Or.inl S)
  have P:(3:ℚ)≤twice n (table j):=by exact_mod_cast F
  rw [energy_twice,firstOrder,abs_of_nonneg (by linarith)]
  have E:(twice n (table j):ℚ)/2-3/2<1/2 ↔twice n (table j)<4:=by
    constructor
    · intro H;have B:(twice n (table j):ℚ)<4:=by linarith
      exact_mod_cast B
    · intro h;have B:(twice n (table j):ℚ)<4:=by exact_mod_cast h
      linarith
  rw [E];unfold twice;rcases dirac_bands j S with ⟨J,B⟩|⟨J,B⟩ <;>omega
theorem graviton (n:ℕ):spinTwoMass (energy n (table 0))=(n:ℚ)*(n+6)/4 := by
  simp [spinTwoMass,energy,table];ring
theorem massless_gravitino:firstOrder (energy 0 (table 1))=1 := by norm_num [firstOrder,energy,table]
theorem massless_vector:vectorMass (energy 0 (table 3))=0 := by norm_num [vectorMass,energy,table]
theorem gauge_fields (n:ℕ):
    spinTwoMass (energy n (table 0))=0 ↔n=0 := by
  have E:(n:ℚ)+6≠0:=by positivity
  rw [graviton,div_eq_zero_iff,mul_eq_zero];simp [E]
end AdS4CFT3.D4FluxAdSFieldMassSpectrum
#print axioms AdS4CFT3.D4FluxAdSFieldMassSpectrum.scalar_window
#print axioms AdS4CFT3.D4FluxAdSFieldMassSpectrum.scalar_BF_level
