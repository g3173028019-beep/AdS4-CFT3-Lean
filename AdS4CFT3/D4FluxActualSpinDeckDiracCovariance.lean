import AdS4CFT3.D4FluxActualSpinNullCharacter
import AdS4CFT3.D4FluxRaritaHopfPolynomialSlash

/-! # Actual Cartesian Dirac and normal slash preserve geometric deck character

Identify the actual complex Clifford null-coordinate substitution
with the already established physical Hopf null coordinate basis.
The previously verified polynomial null Dirac / dual-slash
intertwiners and finite coefficient weight identities now imply
preservation of the actual geometric Cartesian spinor deck
character. Radius squared also preserves it by real Clifford
square. This allows the genuine ordinary and cubic Fischer maps
to restrict to all prescribed physical charge sectors.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualSpinDeckDiracCovariance
open D4FluxActualSpinHarmonicDeckRank (selectedField selected_smul selected_add)
open D4FluxActualSpinNullCharacter (toCart toNull null_cart cart_null null_physical_iff selected_physical_iff)
open D4FluxActualScalarSpinChargeCoupling (residue)
open D4FluxActualFermionCentralCharacter (character fockWeight)
open D4FluxActualNullCoframeTransform (nullX nullify evenAxis oddAxis plane weight polynomialTransform)
open D4FluxActualNullFormBasisCharge (polynomialWeight)
open D4FluxRaritaHopfBasisTransform (U realEntry imagEntry)
open D4FluxRaritaHopfNullClifford (even odd vectorWeight spinWeight)
open D4FluxRaritaHopfPolynomialCoordinates (z substitute)
open D4FluxRaritaHopfPolynomialDirac (liftSubst nullD D_intertwiner)
open D4FluxRaritaHopfPolynomialCharge (selected totalWeight monoWeight nullSlash D_preserves slash_preserves)
open D4FluxRaritaHopfPolynomialSlash (slash_intertwiner)
open D4FluxRaritaWeylCliffordAlgebra (Axis D slash radius2 slash_square)
open D4FluxRaritaActualPolynomialOps (P F actual)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000

theorem same_sign:∀i:Axis,vectorWeight i=weight i:=by decide
theorem same_even:∀i:Axis,even i=evenAxis (plane i):=by decide
theorem same_odd:∀i:Axis,odd i=oddAxis (plane i):=by decide

theorem coordinate_agrees (i:Axis):z i=nullX i:=by
  unfold z U realEntry imagEntry nullX nullify
  simp only [same_even,same_odd,same_sign,apply_ite,Int.cast_zero,Int.cast_one,
    map_add,map_mul,map_one,map_zero,add_mul,Finset.sum_add_distrib]
  have E:(∑a:Axis,(if a=evenAxis (plane i) then (1:P) else 0)*X a)=X (evenAxis (plane i)):=by
    rw [Finset.sum_eq_single (evenAxis (plane i))]
    · simp
    · intro a _ h;simp [h]
    · simp
  have G:(∑a:Axis,(if a=oddAxis (plane i) then C (weight i:ℂ) else 0)*C Complex.I*X a)=
      C (weight i:ℂ)*C Complex.I*X (oddAxis (plane i)):=by
    rw [Finset.sum_eq_single (oddAxis (plane i))]
    · simp
    · intro a _ h;simp [h]
    · simp
  rw [E,G,smul_eq_C_mul,map_mul]
  ring

theorem substitution_agrees:substitute=polynomialTransform:=by
  unfold substitute polynomialTransform
  rw [show z=nullX from funext coordinate_agrees]
theorem lift_agrees (f:F):liftSubst f=toCart f:=by
  funext c s
  change substitute (f c s)=polynomialTransform (f c s)
  rw [substitution_agrees]

theorem same_character (c:Bool) (s:D4FluxEightCliffordChiralRealization.Ket) (e:Axis→₀ℕ):
    totalWeight c s e=character c s e:=by
  have W:monoWeight e=polynomialWeight e:=by
    unfold monoWeight polynomialWeight
    simp only [same_sign]
    symm
    apply Finset.sum_subset (Finset.subset_univ e.support)
    intro i _ hi
    rw [Finsupp.notMem_support_iff.mp hi,Nat.cast_zero,zero_mul]
  simp only [totalWeight,character,W,spinWeight,fockWeight]

def pred (k:ℕ) (m:ℤ) (q:ℤ):Prop:=(k:ℤ)∣q-m
instance (k:ℕ) (m:ℤ):DecidablePred (pred k m):=fun q=>inferInstanceAs (Decidable ((k:ℤ)∣q-m))
theorem selection_iff (k:ℕ) (m:ℤ) (f:F):selected (pred k m) f↔residue k m f:=by
  unfold selected residue pred
  simp only [same_character]

theorem dirac_physical {k:ℕ} (hk:0<k) {m:ℤ} {f:F}
    (h:selectedField k m f):selectedField k m (D actual f):=by
  have E: D actual f=toCart (nullD (toNull f)):=by
    conv_lhs=>rw [←cart_null f,←lift_agrees]
    rw [D_intertwiner,lift_agrees]
  rw [E]
  apply (null_physical_iff hk m _).mpr
  apply (selection_iff k m _).mp
  exact D_preserves _ _ ((selection_iff k m _).mpr ((selected_physical_iff hk m f).mp h))

theorem slash_physical {k:ℕ} (hk:0<k) {m:ℤ} {f:F}
    (h:selectedField k m f):selectedField k m (slash actual f):=by
  have E:slash actual f=toCart (nullSlash (toNull f)):=by
    conv_lhs=>rw [←cart_null f,←lift_agrees]
    rw [slash_intertwiner,lift_agrees]
  rw [E]
  apply (null_physical_iff hk m _).mpr
  apply (selection_iff k m _).mp
  exact slash_preserves _ _ ((selection_iff k m _).mpr ((selected_physical_iff hk m f).mp h))

theorem radius_physical {k:ℕ} (hk:0<k) {m:ℤ} {f:F}
    (h:selectedField k m f):selectedField k m (radius2 actual f):=by
  rw [←slash_square]
  exact slash_physical hk (slash_physical hk h)

theorem selected_sub {k:ℕ} {m:ℤ} {f g:F}
    (hf:selectedField k m f) (hg:selectedField k m g):selectedField k m (f-g):=by
  rw [sub_eq_add_neg,←neg_one_smul ℂ g]
  exact selected_add hf (selected_smul hg (-1))

end D4FluxActualSpinDeckDiracCovariance
#print axioms AdS4CFT3.D4FluxActualSpinDeckDiracCovariance.dirac_physical
#print axioms AdS4CFT3.D4FluxActualSpinDeckDiracCovariance.slash_physical
