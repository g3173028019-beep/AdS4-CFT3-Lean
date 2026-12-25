import AdS4CFT3.TwistedBethePassiveReturn
import AdS4CFT3.TwistedBetheWallPolynomial
/-!
# Grounding arbitrary proper sets of Bethe walls

The imaginary power is strictly positive on every nonzero source supported
on a proper subset of the self-interaction sites. Unlike the corank-one
argument for maximal cofactors, this controls principal minors of *all*
orders. The omitted sites may be any nonempty set and the response is
not assumed Hermitian, normal, or entrywise sign-definite.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.WallTransfer
open Matrix Finset Complex
open scoped Matrix ComplexConjugate
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def onSector (s : Finset ι) (z : s→ℂ) (i : ι) : ℂ :=
  if h : i∈s then z ⟨i,h⟩ else 0

theorem onSector_read (T : Matrix ι ι ℂ) (s : Finset ι) (z : s→ℂ) (i : s) :
    (T *ᵥ onSector s z) i = (T.submatrix (Subtype.val : s→ι) Subtype.val *ᵥ z) i := by
  change (∑ j,T i j*onSector s z j) = ∑ j:s,T i j*z j
  rw [←Fintype.sum_subtype_add_sum_subtype (fun j=>j∈s) (fun j=>T i j*onSector s z j)]
  have off (j : {j : ι // j∉s}) : onSector s z j=0 := by simp [onSector,j.property]
  have inside (j : s) : onSector s z j=z j := by simp [onSector,j.property]
  simp only [off,inside,mul_zero,sum_const_zero,add_zero]
  apply Finset.sum_congr (Finset.ext fun _=>by simp)
  intro j _
  rfl

theorem onSector_power (T : Matrix ι ι ℂ) (s : Finset ι) (z : s→ℂ) :
    sourcePower (onSector s z) (T *ᵥ onSector s z) =
      sourcePower z (T.submatrix (Subtype.val : s→ι) Subtype.val *ᵥ z) := by
  unfold sourcePower
  rw [←Fintype.sum_subtype_add_sum_subtype (fun j=>j∈s)
    (fun j=>(conj (onSector s z j)*(T *ᵥ onSector s z) j).im)]
  have off (j : {j : ι // j∉s}) : onSector s z j=0 := dif_neg j.property
  have inside (j : s) : onSector s z j=z j := dif_pos j.property
  simp only [off,inside,onSector_read,map_zero,zero_mul,zero_im,sum_const_zero,add_zero]
  apply Finset.sum_congr (Finset.ext fun _=>by simp)
  intro j _
  rfl

theorem proper_extension_nonconstant {s : Finset ι} (proper : s≠univ) {z : s→ℂ}
    (nz : z≠0) : ¬∃ c : ℂ,onSector s z=fun _=>c := by
  rintro ⟨c,all⟩
  have missing : ∃ j,j∉s := by
    by_contra! none
    exact proper (eq_univ_iff_forall.mpr none)
  obtain ⟨j,hj⟩ := missing
  have c0 : c=0 := by simpa [onSector,hj] using (congrFun all j).symm
  apply nz
  funext i
  simpa [onSector,i.property,c0] using congrFun all (i:ι)

theorem proper_sector_strict {N : ℕ} (hn : 0<N) {k : ℝ} (hk : k≠0)
    (g : Fin N→Fin N→ℂ) (Y : ∀ i j,i≠j → 0 < -(g i j).im)
    {s : Finset (Fin N)} (proper : s≠univ) {z : s→ℂ} (nz : z≠0) :
    let T := wallTransfer (jMatrix (k:ℂ) (removeSelf g))
    0<sourcePower z (T.submatrix (Subtype.val : s→Fin N) Subtype.val *ᵥ z) := by
  dsimp only
  rw [←onSector_power]
  exact (strict_relative_passivity hn hk g Y _).2 (proper_extension_nonconstant proper nz)

theorem proper_wall_minor_nonzero {N : ℕ} (hn : 0<N) {k : ℝ} (hk : k≠0)
    (g : Fin N→Fin N→ℂ) (Y : ∀ i j,i≠j → 0 < -(g i j).im)
    {s : Finset (Fin N)} (proper : s≠univ) :
    sectorMinor (wallTransfer (jMatrix (k:ℂ) (removeSelf g))) s ≠ 0 := by
  intro singular
  obtain ⟨z,nz,hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr singular
  have positive := proper_sector_strict hn hk g Y proper nz
  dsimp only at positive
  rw [hz] at positive
  simpa [sourcePower] using positive

#print axioms proper_wall_minor_nonzero
end AdS4CFT3.Twisted.AlgebraicBethe.WallTransfer
