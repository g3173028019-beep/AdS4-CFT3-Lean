import AdS4CFT3.D4FluxActualResidualHilbertSpace
import AdS4CFT3.D4FluxActualResidualOccupancyLabels

/-! # Exact finite plethystic coefficient for the actual four-flavor ring

Introduce two formal counting variables (particle number, total
matter degree). At target N,D, the true finite Hilbert coefficient
is the coefficient of x^N y^D in
  ∏_{row r, allowed weight≤D} (Σ_{a=0}^N x^a y^{a weight(r)}).
This is a finite polynomial identity over ℕ, justified by literal
occupations. No infinite geometric-series convergence and no
reordering of a divergent product enters the theorem. Combined
with the actual operator coefficient equivalence, the standard
bosonic plethystic counting is a consequence rather than a postulate. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualResidualPlethysticCoefficient
open MvPolynomial
open D4FluxActualResidualHomogeneousOrbitLabels (RowAlphabet)
open D4FluxActualResidualOccupancyLabels (Occupancies Occupation number energy actual_label_count)
open D4FluxActualMultiflavorResidualRing (weight)
open D4FluxActualResidualHilbertSpace (sector actual_hilbert_coefficient)
variable (N k D:ℕ)
abbrev CountPoly:=MvPolynomial (Fin 2) ℕ
def index (n d:ℕ):Fin 2→₀ℕ:=Finsupp.equivFunOnFinite.symm (fun i=>if i=0 then n else d)
@[simp] theorem index_zero (n d:ℕ):index n d 0=n:=rfl
@[simp] theorem index_one (n d:ℕ):index n d 1=d:=rfl
theorem index_inj {n d n' d':ℕ}:index n d=index n' d' ↔ n=n' ∧ d=d':=by
  constructor
  · intro E
    exact ⟨congrArg (fun e:Fin 2→₀ℕ=>e 0) E,congrArg (fun e:Fin 2→₀ℕ=>e 1) E⟩
  · rintro ⟨rfl,rfl⟩;rfl
def factor (r:RowAlphabet k D):CountPoly:=
  ∑a:Fin (N+1),monomial (index a.val (a.val*weight r.val)) 1
def truncated:CountPoly:=∏r:RowAlphabet k D,factor N k D r
theorem index_sum (u:Occupancies N k D):
    ∑r:RowAlphabet k D,index (u r).val ((u r).val*weight r.val)=
      index (number N k D u) (energy N k D u):=by
  ext i
  fin_cases i <;>simp [number,energy,Finsupp.sum_apply]
theorem actual_expansion:
    truncated N k D=∑u:Occupancies N k D,monomial (index (number N k D u) (energy N k D u)) 1:=by
  unfold truncated factor
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [←monomial_sum_one,index_sum]
theorem actual_coefficient:
    (truncated N k D).coeff (index N D)=Fintype.card (Occupation N k D):=by
  classical
  rw [actual_expansion,coeff_sum]
  simp_rw [coeff_monomial,index_inj]
  rw [Fintype.card_subtype]
  change (∑u:Occupancies N k D,if N=number N k D u ∧ D=energy N k D u then 1 else 0)=_
  have E (u:Occupancies N k D):
      (if N=number N k D u ∧ D=energy N k D u then 1 else 0:ℕ)=
        if number N k D u=N ∧ energy N k D u=D then 1 else 0:=by
    simp [eq_comm]
  simp_rw [E]
  rw [←Finset.sum_filter]
  simp
theorem actual_hilbert_plethystic [NeZero k]:
    Module.finrank ℂ (sector N k D)=(truncated N k D).coeff (index N D):=by
  rw [actual_hilbert_coefficient,actual_label_count,actual_coefficient]
end AdS4CFT3.D4FluxActualResidualPlethysticCoefficient
#print axioms AdS4CFT3.D4FluxActualResidualPlethysticCoefficient.actual_hilbert_plethystic
