import AdS4CFT3.D4FluxHalfBPSDressedFermions
import AdS4CFT3.D4FluxM5SphereGiant
import AdS4CFT3.D4FluxM2AdSDualGiant

/-! # Column/row dictionary for ordinary half-BPS ABJM giants on the M-theory cover

Use the standard probe identification of a single column with the
expanded M5 and a single row with the AdS M2 dual giant on k=1.
A column adds one flux unit to J different eigenvalues; a row gives J
units to a single eigenvalue. The former exists only for J≤N; the
latter exists for arbitrarily large J already at finite positive N.
For BOTH, the concrete finite-rank monopole dressing and the independently
reduced brane Hamiltonian yield Δ=J/2. This is not an assertion that
their wavefunctions coincide, that probes have backreacted into a
smooth geometry, or that both structures survive all orbifold levels. -/
noncomputable section
namespace AdS4CFT3.D4FluxHalfBPSGiantDictionary
open D4FluxHalfBPSFermiSea (GNO boxes RCharge fill delta)
def column (a J:ℕ):GNO (a+J):=⟨fun i=>if a≤i.val then 1 else 0,by
  intro i j h;by_cases A:a≤i.val
  · have B:a≤j.val:=A.trans h;simp [A,B]
  · simp [A]⟩
theorem column_boxes (a J:ℕ):boxes (column a J)=J := by
  rw [boxes,Fin.sum_univ_add]
  have A (i:Fin a):¬a≤(Fin.castAdd J i).val:=by simp;omega
  have B (j:Fin J):a≤(Fin.natAdd a j).val:=by simp
  simp [column,A,B]
def row (a J:ℕ):GNO (a+1):=⟨fun i=>if i=Fin.last a then J else 0,by
  intro i j h;by_cases A:i=Fin.last a
  · have B:j=Fin.last a:=le_antisymm (Fin.le_last _) (A▸h);simp [A,B]
  · simp [A]⟩
theorem row_boxes (a J:ℕ):boxes (row a J)=J := by simp [row,boxes]
theorem energies (a J:ℕ):
    delta 1 (fill (column a J))=(J:ℚ)/2 ∧delta 1 (fill (row a J))=(J:ℚ)/2 := by
  simp [D4FluxHalfBPSFermiSea.BPS,RCharge,column_boxes,row_boxes]
theorem actual_dressings (a J:ℕ) (b:Fin 4):
    ABJM.Hilbert.vacuumFunctions (a+J) 1 (D4FluxSingleFlavorWeylOrbit.degree 1 (column a J).val)
      (D4FluxSingleFlavorWeylOrbit.symmetrized 1 (column a J).val b)≠0 ∧
    ABJM.Hilbert.vacuumFunctions (a+1) 1 (D4FluxSingleFlavorWeylOrbit.degree 1 (row a J).val)
      (D4FluxSingleFlavorWeylOrbit.symmetrized 1 (row a J).val b)≠0:=
  ⟨D4FluxSingleFlavorWeylOrbit.actual_nonzero _ _ _,D4FluxSingleFlavorWeylOrbit.actual_nonzero _ _ _⟩
theorem M5_column (a J:ℕ) (J₀:0<J):
    ∃x:ℝ,0<x ∧x≤1 ∧x^4=(J:ℝ)/(a+J) ∧
      ((a:ℝ)+J)*D4FluxM5SphereGiant.energy x 1/2=(delta 1 (fill (column a J)):ℝ) := by
  have N:0<a+J:=by omega
  obtain ⟨x,X,U,Q⟩:=D4FluxM5SphereGiant.expanded_exists N J₀ (by omega : J≤a+J)
  have C:(0:ℝ)<a+J:=by exact_mod_cast N
  push_cast at Q;refine ⟨x,X,U,Q,?_⟩
  rw [(D4FluxM5SphereGiant.BPS_speed X).2,Q,(energies a J).1]
  push_cast;field_simp [C.ne']
theorem M5_exclusion {N J:ℕ} (N₀:0<N) (J₀:0<J):
    (∃x:ℝ,0<x ∧x≤1 ∧x^4=(J:ℝ)/N) ↔J≤N := by
  constructor
  · rintro ⟨x,X,U,E⟩;exact D4FluxM5SphereGiant.maximal N₀ X U E.symm
  · exact D4FluxM5SphereGiant.expanded_exists N₀ J₀
theorem M2_row (a J:ℕ):∃u:ℝ,0≤u ∧u=(J:ℝ)/Real.sqrt (2*(a+1)) ∧
    Real.sqrt (2*((a:ℝ)+1))*D4FluxM2AdSDualGiant.effective u ((J:ℝ)/Real.sqrt (2*(a+1)))/2=
      (delta 1 (fill (row a J)):ℝ) := by
  have K:0<Real.sqrt (2*((a:ℝ)+1)):=by positivity
  obtain ⟨u,U,Q,H⟩:=D4FluxM2AdSDualGiant.expanded_for_each K J
  exact ⟨u,U,Q,by rw [H,(energies a J).2];norm_cast⟩
end AdS4CFT3.D4FluxHalfBPSGiantDictionary
#print axioms AdS4CFT3.D4FluxHalfBPSGiantDictionary.M5_exclusion
#print axioms AdS4CFT3.D4FluxHalfBPSGiantDictionary.M2_row
