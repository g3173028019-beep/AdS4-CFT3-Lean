import AdS4CFT3.D4FluxActualTensorWeakTests
import AdS4CFT3.D4FluxActualHaarExteriorAdjoint

/-! # Actual tensor normal, trace, antisymmetry and derivative Haar adjoints

All tests against a true tensor polynomial reduce to the
corresponding componentwise scalar Haar pairing. Coordinate
multiplication is genuinely self-adjoint, trace and transpose
tests use the exact finite component sum, and projected scalar
derivative has the verified round adjoint −K_i+7X_i.
The raw derivative test against an actual harmonic tangential
TT tensor therefore vanishes: both radial corrections vanish
by true normal tangency, and ambient divergence is already
proved from harmonicity. This establishes the reverse physical
weak inclusion without assuming a distributional KK table. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorTestAdjoints
open D4FluxAmbientFormOscillator (Axis degree)
open D4FluxActualAmbientExteriorForms (P actual)
open D4FluxActualTensorPolynomialTT
open D4FluxActualTensorHaarHarmonicLayers
open D4FluxActualTensorWeakTests
open D4FluxActualHaarFormHilbertRestriction (restrict)
open D4FluxActualHaarExteriorAdjoint (basis_pair coordinate_adjoint)
open D4FluxActualExteriorBasisCreation (basis_empty)
open D4FluxActualHaarFormGradientAdjoint (projectedDerivative scalar_gradient_green)
open D4FluxRaritaActualEulerHomogeneity (scalarEuler)
open D4FluxRealSphereRotationalGreen (pair)
open D4FluxRealSpherePolynomialDensity (evalPoly)
open MvPolynomial
open scoped InnerProductSpace

theorem scalar_pair (f g:P):inner ℂ (scalarRep f) (scalarRep g)=pair (evalPoly f) (evalPoly g):=by
  change inner ℂ (restrict 0 (scalarEmbed f)) (restrict 0 (scalarEmbed g))=_
  rw [scalarEmbed_apply,scalarEmbed_apply,←basis_empty,basis_pair]
  simp
theorem scalar_coordinate_adjoint (a:Axis) (f g:P):
    inner ℂ (scalarRep (X a*f)) (scalarRep g)=inner ℂ (scalarRep f) (scalarRep (X a*g)):=by
  simp only [scalar_pair]
  exact D4FluxActualHaarExteriorAdjoint.coord_pair a f g
theorem scalar_grad_green (a:Axis) (f g:P):
    inner ℂ (scalarRep (projectedDerivative a f)) (scalarRep g)=
      -inner ℂ (scalarRep f) (scalarRep (projectedDerivative a g))+
        (7:ℂ)*inner ℂ (scalarRep f) (scalarRep (X a*g)):=by
  simp only [scalar_pair]
  exact scalar_gradient_green a f g
theorem column_pair (j:Axis) (F:Axis→P) (T:Field):
    inner ℂ (tensorRep (fun ij=>if ij.2=j then F ij.1 else 0)) (tensorRep T)=
    ∑a:Axis,inner ℂ (scalarRep (F a)) (scalarRep (T (a,j))):=by
  rw [tensor_inner,Fintype.sum_prod_type]
  simp only [tensor_coordinate]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ H;simp [H]
  · simp
theorem normal_pair (j:Axis) (f:P) (T:Field):
    inner ℂ (tensorRep (normalTest j f)) (tensorRep T)=
      inner ℂ (scalarRep f) (scalarRep (normal T j)):=by
  unfold normalTest
  rw [column_pair j (fun a=>X a*f) T,normal,map_sum,inner_sum]
  simp only [scalar_coordinate_adjoint]
theorem trace_pair (f:P) (T:Field):
    inner ℂ (tensorRep (traceTest f)) (tensorRep T)=
      inner ℂ (scalarRep f) (scalarRep (traceField T)):=by
  rw [tensor_inner,Fintype.sum_prod_type,traceField,map_sum,inner_sum]
  simp only [tensor_coordinate,traceTest]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ H;simp [Ne.symm H]
  · simp
theorem single_pair (i:Idx) (f:P) (T:Field):
    inner ℂ (tensorRep (Pi.single i f)) (tensorRep T)=inner ℂ (scalarRep f) (scalarRep (T i)):=by
  have E:tensorRep (Pi.single i f)=insert i (scalarRep f):=by
    apply coords.injective
    funext j
    simp only [tensor_coordinate,D4FluxActualTensorHaarHarmonicLayers.insert,LinearEquiv.apply_symm_apply]
    by_cases H:j=i
    · subst j;simp
    · simp [Pi.single_eq_of_ne H]
  rw [E,insert_inner,tensor_coordinate]
theorem anti_pair (i j:Axis) (f:P) (T:Field):
    inner ℂ (tensorRep (antiTest i j f)) (tensorRep T)=
      inner ℂ (scalarRep f) (scalarRep (T (i,j)-T (j,i))):=by
  rw [antiTest,map_sub,inner_sub_left,single_pair,single_pair,map_sub,inner_sub_right]
theorem raw_derivative_pair (a:Axis) (f g:P):
    inner ℂ (scalarRep (pderiv a f)) (scalarRep g)=
      -inner ℂ (scalarRep f) (scalarRep (pderiv a g))+
        inner ℂ (scalarRep f) (scalarRep (X a*scalarEuler g))+
        (7:ℂ)*inner ℂ (scalarRep f) (scalarRep (X a*g))+
        inner ℂ (scalarRep (scalarEuler f)) (scalarRep (X a*g)):=by
  have E:=scalar_grad_green a f g
  simp only [projectedDerivative,map_sub,inner_sub_left,inner_sub_right,scalar_coordinate_adjoint] at E
  linear_combination E
theorem derivative_pair_zero {n:ℕ} {T:Field} (h:tensorTT n T) (j:Axis) (f:P):
    inner ℂ (tensorRep (derivativeTest j f)) (tensorRep T)=0:=by
  unfold derivativeTest
  rw [column_pair j (fun a=>pderiv a f) T]
  simp only [raw_derivative_pair,Finset.sum_add_distrib,Finset.sum_neg_distrib,←Finset.mul_sum,
    ←inner_sum,←map_sum]
  have D:(∑a:Axis,pderiv a (T (a,j)))=0:=harmonic_divergence h.1 h.2.2.2 j
  have N:(∑a:Axis,X a*T (a,j))=0:=h.2.2.2 j
  have E:(∑a:Axis,X a*scalarEuler (T (a,j)))=(n:ℂ) • normal T j:=by
    simp only [(h.1 _).1,smul_eq_C_mul,normal,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [D,E,N,h.2.2.2 j]
  simp
theorem tt_weak {n:ℕ} {T:Field} (h:tensorTT n T):tensorRep T∈weakTT:=by
  apply (tests.mem_orthogonal _).mpr
  intro v hv
  have E:tests ≤ (LinearMap.ker (innerₛₗ ℂ (tensorRep T))) := by
    -- The first inner argument is conjugate-linear; instead use hermitian symmetry.
    apply Submodule.span_le.mpr
    intro w hw
    change w∈LinearMap.ker (innerₛₗ ℂ (tensorRep T))
    apply LinearMap.mem_ker.mpr
    change inner ℂ (tensorRep T) w=0
    change ValidTest w at hw
    have J:inner ℂ w (tensorRep T)=0:=by
      cases hw with
      | normal hh j=>rw [normal_pair,h.2.2.2 j,map_zero,inner_zero_right]
      | derivative hh j=>exact derivative_pair_zero h j _
      | trace hh=>rw [trace_pair,h.2.2.1,map_zero,inner_zero_right]
      | anti hh i j=>rw [anti_pair,h.2.1 i j,sub_self,map_zero,inner_zero_right]
    rw [←inner_conj_symm (tensorRep T) w,J,map_zero]
  have F:=E hv
  have F':inner ℂ (tensorRep T) v=0:=LinearMap.mem_ker.mp F
  rw [←inner_conj_symm v (tensorRep T),F',map_zero]
end D4FluxActualTensorTestAdjoints
#print axioms AdS4CFT3.D4FluxActualTensorTestAdjoints.tt_weak
