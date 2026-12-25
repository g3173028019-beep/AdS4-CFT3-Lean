import AdS4CFT3.D4FluxActualSpinDeckDiracCovariance
import AdS4CFT3.D4FluxActualTensorPolynomialTT
import AdS4CFT3.D4FluxActualSpinPlanePolynomialCharge

/-! # Actual scalar Laplacian in the four independently charged null planes

Use the genuine invertible Cartesian/null chain rule. The
bilinear (not Hermitian) product of the actual coordinate
vectors is two on opposite null slots and zero otherwise.
The actual real scalar Laplacian is therefore conjugate to
twice the sum over all eight paired null derivatives. Each
of these paired derivatives preserves all four independent
plane weights, not just their total.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualNullScalarCartanLaplacian
open D4FluxRaritaHopfBasisTransform (U realEntry imagEntry)
open D4FluxRaritaHopfNullClifford (dual)
open D4FluxRaritaHopfPolynomialCoordinates (substitute chain)
open D4FluxActualSpinDeckDiracCovariance (substitution_agrees)
open D4FluxActualNullCoframeTransform (polynomialTransform polynomialInverse poly_left poly_right)
open D4FluxActualTensorPolynomialTT (scalarLap scalarLap_apply)
open D4FluxActualSpinPlanePolynomialCharge (planeMonWeight plane_weight_add dual_plane_weight)
open D4FluxRaritaActualPolynomialOps (P)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 130000

theorem finite_bilinear_real : ∀(i j:Axis),
    (∑a:Axis,(realEntry a i*realEntry a j-imagEntry a i*imagEntry a j))=if j=dual i then 2 else 0:=by decide +revert
theorem finite_bilinear_imag : ∀(i j:Axis),
    (∑a:Axis,(realEntry a i*imagEntry a j+imagEntry a i*realEntry a j))=0:=by decide +revert

theorem bilinear_one (a i j:Axis):
    U a i*U a j=
      ((realEntry a i*realEntry a j-imagEntry a i*imagEntry a j:ℤ):ℂ)+
      ((realEntry a i*imagEntry a j+imagEntry a i*realEntry a j:ℤ):ℂ)*Complex.I:=by
  unfold U
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem true_bilinear_null (i j:Axis):
    (∑a:Axis,U a i*U a j)=if j=dual i then 2 else 0:=by
  simp only [bilinear_one,Finset.sum_add_distrib,←Finset.sum_mul]
  rw [←Int.cast_sum,←Int.cast_sum,finite_bilinear_real,finite_bilinear_imag]
  split <;>norm_num

def traceNull:P→ₗ[ℂ]P:=∑i:Axis,(pderiv (dual i)).toLinearMap.comp (pderiv i).toLinearMap
theorem traceNull_apply (f:P):traceNull f=∑i:Axis,pderiv (dual i) (pderiv i f):=by
  simp [traceNull,LinearMap.sum_apply]

theorem expanded_laplacian (f:P):
    scalarLap (substitute f)=∑a:Axis,∑i:Axis,∑j:Axis,
      C (U a i*U a j)*substitute (pderiv j (pderiv i f)):=by
  rw [scalarLap_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [chain]
  simp only [map_sum,pderiv_C_mul,chain,Finset.mul_sum,←mul_assoc,←map_mul]

theorem contracted_laplacian (f:P):
    scalarLap (substitute f)=(2:ℂ) • substitute (traceNull f):=by
  rw [expanded_laplacian,traceNull_apply,map_sum,Finset.smul_sum,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  have Q(j:Axis):(∑a:Axis,C (U a i*U a j)*substitute (pderiv j (pderiv i f)))=
      C (if j=dual i then (2:ℂ) else 0)*substitute (pderiv j (pderiv i f)):=by
    rw [←Finset.sum_mul,←map_sum,true_bilinear_null]
  simp only [Q]
  rw [Finset.sum_eq_single (dual i)]
  · simp [smul_eq_C_mul]
  · intro j _ H;simp [H]
  · simp

theorem true_cartesian_null_trace (f:P):
    scalarLap (polynomialTransform f)=(2:ℂ) • polynomialTransform (traceNull f):=by
  simpa only [substitution_agrees] using contracted_laplacian f

theorem true_scalar_harmonic_null (f:P):
    scalarLap (polynomialTransform f)=0↔traceNull f=0:=by
  rw [true_cartesian_null_trace]
  constructor
  · intro H
    have E:polynomialTransform (traceNull f)=0:=(smul_eq_zero.mp H).resolve_left (by norm_num)
    have Q:=congrArg polynomialInverse E
    simpa only [poly_left,map_zero] using Q
  · intro H;rw [H,map_zero,smul_zero]

theorem paired_plane_weight (a:Fin 4) (i:Axis) (e:Axis→₀ℕ):
    planeMonWeight a (e+Finsupp.single i 1+Finsupp.single (dual i) 1)=planeMonWeight a e:=by
  rw [plane_weight_add,plane_weight_add,dual_plane_weight]
  ring

end D4FluxActualNullScalarCartanLaplacian
#print axioms AdS4CFT3.D4FluxActualNullScalarCartanLaplacian.true_cartesian_null_trace
#print axioms AdS4CFT3.D4FluxActualNullScalarCartanLaplacian.true_scalar_harmonic_null
