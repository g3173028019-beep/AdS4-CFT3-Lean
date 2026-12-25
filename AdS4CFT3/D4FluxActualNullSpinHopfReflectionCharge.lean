import AdS4CFT3.D4FluxActualNullSpinHopfReflection
import AdS4CFT3.D4FluxActualSpinDeckDiracCovariance

/-! # Exact charge reversal of the actual reflected spinor coefficients

The null exponent permutation swaps the weights +1 and −1,
while the verified four-Clifford Fock reflection negates the
occupation weight. Nonzero coefficient support is transported
by these literal maps. Therefore both the full continuous
integer charge and every true finite cyclic residue are negated,
not merely the central parity.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualNullSpinHopfReflectionCharge
open D4FluxActualNullSpinHopfReflection (reflectNull reflect_apply dualEquiv)
open D4FluxActualFockHopfReflection (mirrorKet mirror_spinWeight)
open D4FluxRaritaHopfNullClifford (dual dual_involutive)
open D4FluxRaritaHopfPolynomialCharge (weight_dual)
open D4FluxActualSpinDeckDiracCovariance (same_sign)
open D4FluxActualNullCoframeTransform (weight)
open D4FluxActualNullFormBasisCharge (polynomialWeight)
open D4FluxActualFermionCentralCharacter (character fockWeight)
open D4FluxActualScalarSpinChargeCoupling (charged residue)
open D4FluxRaritaActualPolynomialOps (F)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

theorem mirror_charge (c:Bool) (s:D4FluxEightCliffordChiralRealization.Ket):
    fockWeight c (mirrorKet s)= -fockWeight c s:=mirror_spinWeight c s

theorem actual_weight_dual (i:Axis):weight (dual i)= -weight i:=by
  rw [←same_sign,weight_dual,same_sign]

theorem weight_sum (e:Axis→₀ℕ):polynomialWeight e=∑i:Axis,(e i:ℤ)*weight i:=by
  unfold polynomialWeight
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ h
  simp [Finsupp.notMem_support_iff.mp h]

theorem exponent_reflection (e:Axis→₀ℕ):
    polynomialWeight (e.mapDomain dual)= -polynomialWeight e:=by
  rw [weight_sum,weight_sum]
  rw [←Equiv.sum_comp dualEquiv (fun i:Axis=>((e.mapDomain dual i:ℕ):ℤ)*weight i)]
  have E(i:Axis):(e.mapDomain dual) (dual i)=e i:=
    Finsupp.mapDomain_apply_of_injective (show Function.Injective dual from dualEquiv.injective) e i
  simp only [dualEquiv,Equiv.coe_fn_mk,E,actual_weight_dual,mul_neg,Finset.sum_neg_distrib]

theorem coefficient_preimage {f:F} {c:Bool} {s:D4FluxEightCliffordChiralRealization.Ket} {e:Axis→₀ℕ}
    (H:(reflectNull f c s).coeff e≠0):
    ∃d:Axis→₀ℕ,d.mapDomain dual=e∧(f c (mirrorKet s)).coeff d≠0:=by
  rw [reflect_apply,coeff_C_mul] at H
  exact coeff_rename_ne_zero dual _ _ (fun Z=>H (by rw [Z,mul_zero]))

theorem actual_character_reverse (c:Bool) (s:D4FluxEightCliffordChiralRealization.Ket) (d:Axis→₀ℕ):
    character c s (d.mapDomain dual)= -character c (mirrorKet s) d:=by
  unfold character
  rw [exponent_reflection,mirror_charge]
  ring

theorem reflect_charge {q:ℤ} {f:F} (H:charged q f):charged (-q) (reflectNull f):=by
  intro c s e he
  obtain ⟨d,rfl,hd⟩:=coefficient_preimage he
  rw [actual_character_reverse,H c (mirrorKet s) d hd]

theorem reflect_residue {k:ℕ} {m:ℤ} {f:F} (H:residue k m f):residue k (-m) (reflectNull f):=by
  intro c s e he
  obtain ⟨d,rfl,hd⟩:=coefficient_preimage he
  have E:=H c (mirrorKet s) d hd
  rw [actual_character_reverse,show -character c (mirrorKet s) d- -m=-(character c (mirrorKet s) d-m) by ring]
  exact dvd_neg.mpr E

end D4FluxActualNullSpinHopfReflectionCharge
#print axioms AdS4CFT3.D4FluxActualNullSpinHopfReflectionCharge.reflect_charge
#print axioms AdS4CFT3.D4FluxActualNullSpinHopfReflectionCharge.reflect_residue
