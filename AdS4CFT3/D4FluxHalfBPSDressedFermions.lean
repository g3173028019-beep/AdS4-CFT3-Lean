import AdS4CFT3.D4FluxSingleFlavorWeylOrbit
import AdS4CFT3.D4FluxHalfBPSSlaterSpectrum
import Mathlib.Data.Fin.Tuple.Sort

/-! # From gauge-invariant one-flavor monopoles to radial fermion energy eigenstates

The magnetic profile of the actual finite-rank Cartan determinant dressing
is not a priori a Young diagram: the residual Weyl group permutes the
branes, even when some fluxes repeat. Sort the profile, fill the Fermi
sea, and prove that equality of the resulting occupation packets is
equivalent to equality of the original gauge-invariant exponent labels.
The reduced Slater energy is half the *actual electric polynomial degree*.
Closure of the chosen half-BPS sector and the standard operator/state
identification are physical inputs. This does not reconstruct an
unprotected ABJM operator from its vacuum eigenvalues. -/
noncomputable section
namespace AdS4CFT3.D4FluxHalfBPSDressedFermions
open D4FluxSingleFlavorWeylOrbit (Profile electric degree symmetrized)
open D4FluxHalfBPSFermiSea (GNO Occupation boxes momentum fill unfill RCharge raw ground)
open D4FluxHalfBPSSlaterSpectrum (Hamiltonian slater)
def sorted {N:ℕ} (m:Profile N):GNO N:=⟨m ∘Tuple.sort m,Tuple.monotone_sort m⟩
def levels {N:ℕ} (m:Profile N):Occupation N:=fill (sorted m)
theorem ordered {N:ℕ} (u:GNO N):sorted u.val=u := by
  apply Subtype.ext
  have H:=Tuple.unique_monotone (Tuple.monotone_sort u.val) (σ:=Tuple.sort u.val) (τ:=Equiv.refl _) (by exact u.property)
  exact H
theorem invariant {N:ℕ} (m:Profile N) (π:Equiv.Perm (Fin N)):sorted (m ∘π)=sorted m := by
  apply Subtype.ext;exact Tuple.comp_perm_comp_sort_eq_comp_sort _ _
theorem magnetic_sum {N:ℕ} (m:Profile N):boxes (sorted m)=∑i,m i := by
  change (∑i:Fin N,m (Tuple.sort m i))=∑i,m i
  exact Equiv.sum_comp (Tuple.sort m) m
theorem number {N:ℕ} (k:ℕ) (m:Profile N):RCharge k (sorted m)=degree k m := by rw [RCharge,magnetic_sum,degree]
theorem chamber {N:ℕ} (m p:Profile N):
    sorted m=sorted p ↔∃π:Equiv.Perm (Fin N),∀i,m i=p (π i) := by
  constructor
  · intro H;refine ⟨(Tuple.sort m).symm.trans (Tuple.sort p),?_⟩
    intro i
    have E:=congrFun (congrArg Subtype.val H) ((Tuple.sort m).symm i)
    simpa [sorted] using E
  · rintro ⟨π,E⟩
    rw [show m=p ∘π from funext E,invariant]
theorem label_correspondence {N:ℕ} (k:ℕ) [NeZero k] (m p:Profile N) (A:Fin 4):
    ABJM.Hilbert.labels (electric k m A)=ABJM.Hilbert.labels (electric k p A) ↔levels m=levels p := by
  rw [D4FluxSingleFlavorWeylOrbit.label_iff,←chamber]
  exact ⟨congrArg fill,fun H=>(D4FluxHalfBPSFermiSea.states N).injective H⟩
theorem surjective (N:ℕ):Function.Surjective (levels (N:=N)):=by
  intro u;refine ⟨(unfill u).val,?_⟩;rw [levels,ordered,D4FluxHalfBPSFermiSea.fill_unfill]
theorem highest_weight {N:ℕ} (m:Profile N) (i j:Fin N) (h:i≤j):
    (sorted m).val (Fin.rev j)≤(sorted m).val (Fin.rev i):=(sorted m).property (Fin.rev_le_rev.mpr h)
theorem on_shell {N:ℕ} (k:ℕ) (m:Profile N) (x:Fin N→ℝ) (X:∀i,0<x i):
    (k:ℝ)/8*Hamiltonian (slater (levels m).val) x-(raw k (ground N):ℝ)*slater (levels m).val x=
      (degree k m:ℝ)/2*slater (levels m).val x := by
  rw [←number k m];exact D4FluxHalfBPSSlaterSpectrum.physical k (sorted m) x X
theorem map_operator {N:ℕ} (k:ℕ) [NeZero k] (m:Profile N) (A:Fin 4) (x:Fin N→ℝ) (X:∀i,0<x i):
    ABJM.Hilbert.vacuumFunctions N k (degree k m) (symmetrized k m A)≠0 ∧
    (k:ℝ)/8*Hamiltonian (slater (levels m).val) x-(raw k (ground N):ℝ)*slater (levels m).val x=
      (degree k m:ℝ)/2*slater (levels m).val x :=
  ⟨D4FluxSingleFlavorWeylOrbit.actual_nonzero k m A,on_shell k m x X⟩
theorem vacuum_subtraction {N:ℕ} (k:ℕ) (m:Profile N):
    raw k (levels m)=(k:ℚ)*N^2/4+(degree k m:ℚ)/2 := by
  have D:=D4FluxHalfBPSFermiSea.BPS k (sorted m)
  rw [D4FluxHalfBPSFermiSea.delta,D4FluxHalfBPSFermiSea.vacuum_energy,number] at D
  change raw k (fill (sorted m))=_;linarith
end AdS4CFT3.D4FluxHalfBPSDressedFermions
#print axioms AdS4CFT3.D4FluxHalfBPSDressedFermions.label_correspondence
#print axioms AdS4CFT3.D4FluxHalfBPSDressedFermions.map_operator
