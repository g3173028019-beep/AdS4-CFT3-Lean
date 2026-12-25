import AdS4CFT3.D4FluxActualCartanVectorHaarSelection
import AdS4CFT3.D4FluxActualOrdinarySpinPlaneCubicSelection
import AdS4CFT3.D4FluxActualCartanTransversePhysicalSource

/-! # True scalar insertion selection for both signed transverse RS angular branches

Multiply the actual original vector-spinor polynomial
coefficients by the scalar harmonic coordinate polynomial.
This commutes with the genuine real vector-slot transform.
Every actual component then acquires twice the scalar
orbital weight in each independent Cartan direction, and
the actual vector/Spin Haar orthogonality eliminates the
entire angular insertion unless all four charge additions
hold. The positive physical RS branch uses the genuine
normal slash, whose full vector Cartan character is
preserved. This is an exact compact angular overlap
selection, not the full dynamical eleven-dimensional
gravitino coupling or SCFT OPE.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualCartanTransverseScalarCoupling
open D4FluxActualCartanVectorHaarSelection (true_vector_Cartan_orthogonal actual_vector_slash_Cartan)
open D4FluxActualCartanVectorPlaneCharacter (vectorCartanCharacter true_vector_Cartan_character)
open D4FluxActualCartanVectorNullTangency (shiftedVector)
open D4FluxActualCartanTransversePhysicalSource (actualCartanKernel geometric_kernel_mem)
open D4FluxActualOrdinarySpinPlaneCubicSelection (ScalarPlaneCharged multiplyScalar actual_scalar_shift)
open D4FluxActualSpinPlaneCoefficientAction (exact_plane_character)
open D4FluxActualSpinNullCharacter (toNull)
open D4FluxActualSpinVectorSlotCoordinates (readSlots)
open D4FluxActualTransverseReflectionHaar (vectorPair)
open D4FluxActualTransverseRankFromScalarFischer (Kernel values)
open D4FluxRaritaActualPolynomialOps (P F actual)
open D4FluxRaritaWeylCliffordAlgebra (Axis slash)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

def vectorScalarMultiply (p:P) (w:Axis→F):Axis→F:=fun i=>multiplyScalar p (w i)

theorem scalar_read_commutes (p:P) (w:Axis→F) (i:Axis):
    readSlots (vectorScalarMultiply p w) i=multiplyScalar p (readSlots w i):=by
  funext c s
  simp only [readSlots,vectorScalarMultiply,multiplyScalar,Finset.sum_apply,Pi.smul_apply,smul_eq_C_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

def scalarAddCartan (q r:Fin 4→ℤ):Fin 4→ℤ:=fun a=>2*q a+r a

theorem true_vector_scalar_character {q r:Fin 4→ℤ} {p:P} {w:Axis→F}
    (H:∀a:Fin 4,ScalarPlaneCharged a (q a) p) (K:vectorCartanCharacter r w):
    vectorCartanCharacter (scalarAddCartan q r) (vectorScalarMultiply p w):=by
  apply (true_vector_Cartan_character _ _).mpr
  intro i a
  rw [scalar_read_commutes]
  have V:=(true_vector_Cartan_character r w).mp K i a
  have U:=actual_scalar_shift (H a) ((exact_plane_character a _ _).mpr V)
  have E:2*q a+shiftedVector r i a=shiftedVector (scalarAddCartan q r) i a:=by
    unfold shiftedVector scalarAddCartan
    ring
  rw [E] at U
  exact (exact_plane_character a _ _).mp U

def transverseAngularOverlap (b:Bool) (p:P) (u v:Axis→F):ℂ:=
  vectorPair b v (vectorScalarMultiply p u)

theorem true_transverseScalar_selection {b:Bool} {q r z:Fin 4→ℤ} {p:P} {u v:Axis→F}
    (H:∀a:Fin 4,ScalarPlaneCharged a (q a) p) (U:vectorCartanCharacter r u) (V:vectorCartanCharacter z v)
    (N:∃a:Fin 4,2*q a+r a≠z a):transverseAngularOverlap b p u v=0:=by
  unfold transverseAngularOverlap
  apply true_vector_Cartan_orthogonal V (true_vector_scalar_character H U)
  intro E
  obtain ⟨a,J⟩:=N
  have W:=congrFun E a
  exact J W.symm

def signedVectorCoefficients (b:Bool) (n:ℕ) (sgn:Bool):
    Kernel (if sgn then !b else b) n→Axis→F:=by
  cases sgn
  · exact fun w=>values b n w.val
  · exact fun w j=>slash actual (values (!b) n w.val j)

theorem signedVector_Cartan_character (b:Bool) (n:ℕ) (sgn:Bool) (q:Fin 4→ℤ)
    (w:actualCartanKernel (if sgn then !b else b) n q):
    vectorCartanCharacter q (signedVectorCoefficients b n sgn w.val):=by
  cases sgn
  · exact (geometric_kernel_mem b n q w.val).mp w.2
  · exact actual_vector_slash_Cartan ((geometric_kernel_mem (!b) n q w.val).mp w.2)

theorem true_signed_transverse_scalar_cartan_selection {q r z:Fin 4→ℤ} {n l:ℕ}
    (b:Bool) (sin sout:Bool) {p:P}
    (u:actualCartanKernel (if sin then !b else b) n r)
    (v:actualCartanKernel (if sout then !b else b) l z)
    (H:∀a:Fin 4,ScalarPlaneCharged a (q a) p)
    (N:∃a:Fin 4,2*q a+r a≠z a):
    transverseAngularOverlap b p (signedVectorCoefficients b n sin u.val) (signedVectorCoefficients b l sout v.val)=0:=
  true_transverseScalar_selection H (signedVector_Cartan_character b n sin r u)
    (signedVector_Cartan_character b l sout z v) N

end D4FluxActualCartanTransverseScalarCoupling
#print axioms AdS4CFT3.D4FluxActualCartanTransverseScalarCoupling.true_signed_transverse_scalar_cartan_selection
