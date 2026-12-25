import AdS4CFT3.D4FluxActualHighestSpinHopfEdge
import AdS4CFT3.D4FluxActualScalarChargeCubicDictionary
import AdS4CFT3.D4FluxActualSpinContinuousSpectrumCharge

/-! # Positive null coordinate raises the actual maximal scalar parent

A positive null coordinate has genuine scalar Hopf charge +1.
Multiplication with a degree-n maximal null scalar coefficient
raises homogeneous degree and exact continuous charge by one.
The actual fully occupied Weyl ket lift is therefore again
monogenic by the previously established highest-edge theorem.
This is the needed local true scalar-to-vector-spin parent map,
without rebuilding a full finite-dimensional rank closure.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualHighestScalarCoordinateLift
open D4FluxActualHighestSpinHopfEdge (highest_lift topKet)
open D4FluxActualScalarChargeCubicDictionary (WeightSupport exact_null_charge)
open D4FluxActualScalarCubicHopfSelection (Charged product_has_charge)
open D4FluxActualNullCoframeTransform (evenAxis nullX weight_even polynomialTransform poly_X)
open D4FluxActualFormHopfPullback (polyRotate_null)
open D4FluxActualSpinContinuousSpectrumCharge (totalCharged coefficient_character)
open D4FluxActualPureFockDiracSelection (ketField)
open D4FluxRaritaHopfPolynomialDirac (liftSubst lift_apply)
open D4FluxActualOrdinaryRankFromScalarFischer (MS MS_mem)
open D4FluxRaritaActualPolynomialOps (P)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 90000

theorem coordinate_hopf (a:Fin 4):
    Charged 1 (polynomialTransform (X (evenAxis a))) :=by
  intro t
  rw [poly_X,polyRotate_null,weight_even]

theorem positive_raise_charge {n:ℕ} {f:P} (Q:WeightSupport n f) (a:Fin 4):
    WeightSupport ((n:ℤ)+1) (X (evenAxis a)*f):=by
  apply (exact_null_charge _ _).mp
  rw [map_mul,add_comm]
  exact product_has_charge (coordinate_hopf a) ((exact_null_charge _ _).mpr Q)

theorem positive_raise_hom {n:ℕ} {f:P} (H:f.IsHomogeneous n) (a:Fin 4):
    (X (evenAxis a)*f).IsHomogeneous (n+1):=by
  rw [Nat.add_comm]
  exact (isHomogeneous_X _ _).mul H

theorem negative_support {q:ℤ} {f:P} (Q:WeightSupport q f):
    WeightSupport q (-f):=by
  intro e he
  exact Q e (fun Z=>he (by simp [Z]))

/-- Genuine physical ordinary monogenic source of a raised pure
    highest-Hopf scalar coefficient. -/
def raisedKet {n:ℕ} (f:P) (H:f.IsHomogeneous n) (Q:WeightSupport n f) (a:Fin 4):MS false (n+1):=
  ⟨liftSubst (ketField false topKet (X (evenAxis a)*f)),by
    apply (MS_mem false (n+1) _).mpr
    have W:=highest_lift (n+1) (positive_raise_hom H a)
      (by simpa only [Nat.cast_add,Nat.cast_one] using positive_raise_charge Q a)
    exact ⟨W.1,by intro c hc s;simp [lift_apply,ketField,hc]⟩⟩

theorem raised_charge {n:ℕ} (f:P) (H:f.IsHomogeneous n) (Q:WeightSupport n f) (a:Fin 4):
    totalCharged ((n:ℤ)+3) (raisedKet f H Q a).val:=by
  have W:=highest_lift (n+1) (positive_raise_hom H a)
    (by simpa only [Nat.cast_add,Nat.cast_one] using positive_raise_charge Q a)
  have E:= (coefficient_character _ _).mpr W.2
  have T:(((n+1:ℕ):ℤ)+2)=(n:ℤ)+3:=by push_cast;ring
  rw [T] at E
  exact E

end D4FluxActualHighestScalarCoordinateLift
#print axioms AdS4CFT3.D4FluxActualHighestScalarCoordinateLift.raised_charge
