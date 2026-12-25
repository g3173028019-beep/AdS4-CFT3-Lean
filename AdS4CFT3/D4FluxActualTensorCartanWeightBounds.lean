import AdS4CFT3.D4FluxActualTensorCartanFieldCircles
import AdS4CFT3.D4FluxActualCartanOrbitalOccupations
import AdS4CFT3.D4FluxActualSpinPlaneSphereCharacter
import AdS4CFT3.D4FluxActualTensorChargedCoordinates

/-! # Uniform degree bounds for the actual scalar, vector and tensor weights

A nonzero coefficient of a true homogeneous harmonic field
has exactly its true polynomial degree in null coordinates.
Each independent orbital weight is the difference of two
nonnegative slot occupations of that degree. Each real
covector contributes at most one in absolute value. Thus
actual scalar, vector, tensor weights are uniformly bounded
by n, n+1, n+2 respectively on the whole true harmonic module.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorCartanWeightBounds
open D4FluxActualTensorCartanFieldCircles (Exp scalarCoord scalarCoord_apply vectorCoord vectorCoord_apply tensorCoord tensorCoord_apply)
open D4FluxActualTensorCartanPlaneAction (coeffNull tensorWeight)
open D4FluxActualTensorCartanVectorAction (vectorCoeff vectorWeight)
open D4FluxActualCartanOrbitalOccupations (orbital_imbalance actual_plane_slots)
open D4FluxActualSpinPlaneSphereCharacter (nullInverse_homogeneous)
open D4FluxActualTensorChargedCoordinates (vread_h read_h)
open D4FluxActualTensorPolynomialTT
open D4FluxActualTensorVectorHarmonic
open D4FluxActualTensorHarmonicCoordinates (SH)
open D4FluxActualNullCoframeTransform (polynomialInverse)
open D4FluxActualTensorNullCoordinates (read VRead)
open D4FluxActualSpinPlanePolynomialCharge (planeMonWeight)
open D4FluxActualFockPlaneWeights (slotPlaneWeight)
open D4FluxRaritaActualEulerHomogeneity (homogeneous_iff)
open D4FluxActualAmbientExteriorForms (P)
open D4FluxAmbientFormOscillator (Axis)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 110000

theorem occupation_le_degree (e:Exp) (i:Axis):e i≤e.degree:=by
  rw [Finsupp.degree_eq_sum]
  exact Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)

theorem orbital_bound (a:Fin 4) (e:Exp): (planeMonWeight a e).natAbs≤e.degree:=by
  rw [orbital_imbalance]
  have H:=occupation_le_degree e (D4FluxActualNullCoframeTransform.evenAxis a)
  have G:=occupation_le_degree e (D4FluxActualNullCoframeTransform.oddAxis a)
  omega

theorem slot_bound (a:Fin 4) (i:Axis):(slotPlaneWeight a i).natAbs≤1:=by
  rw [actual_plane_slots]
  split_ifs <;>decide

theorem true_harmonic_coeff_degree {n:ℕ} {f:P} (H:scalarHarmonic n f) {e:Exp}
    (N:(polynomialInverse f).coeff e≠0):e.degree=n:=by
  by_contra D
  exact N ((nullInverse_homogeneous ((homogeneous_iff _ _).mp H.1)).coeff_eq_zero D)

theorem scalar_harmonic_weight_bound (n:ℕ) (f:H n) (a:Fin 4) (e:Exp) (N:scalarCoord e f.val≠0):
    (planeMonWeight a e).natAbs≤n:=by
  rw [scalarCoord_apply] at N
  rw [←true_harmonic_coeff_degree ((H_mem _ _).mp f.2) N]
  exact orbital_bound a e

theorem vector_harmonic_weight_bound (n:ℕ) (v:V n) (a:Fin 4) (i:Axis×Exp)
    (N:vectorCoord i v.val≠0):(vectorWeight a i.1 i.2).natAbs≤n+1:=by
  rw [vectorCoord_apply,vectorCoeff] at N
  have D:=true_harmonic_coeff_degree (vread_h ((V_mem _ _).mp v.2) i.1) N
  unfold vectorWeight
  have O:=orbital_bound a i.2
  rw [D] at O
  have S:=slot_bound a i.1
  exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add O S)

theorem tensor_harmonic_weight_bound (n:ℕ) (T:SH n) (a:Fin 4) (i:(Axis×Axis)×Exp)
    (N:tensorCoord i T.val≠0):(tensorWeight a i.1 i.2).natAbs≤n+2:=by
  rw [tensorCoord_apply,coeffNull] at N
  have D:=true_harmonic_coeff_degree (read_h T.2.1 i.1) N
  unfold tensorWeight
  have O:=orbital_bound a i.2
  rw [D] at O
  have S:=slot_bound a i.1.1
  have R:=slot_bound a i.1.2
  have E := (Int.natAbs_add_le (planeMonWeight a i.2) (slotPlaneWeight a i.1.1)).trans (Nat.add_le_add O S)
  exact (Int.natAbs_add_le _ _).trans (by omega)

end D4FluxActualTensorCartanWeightBounds
#print axioms AdS4CFT3.D4FluxActualTensorCartanWeightBounds.tensor_harmonic_weight_bound
