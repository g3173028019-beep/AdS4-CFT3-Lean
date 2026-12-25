import AdS4CFT3.D4FluxActualLensHilbertProjection
import AdS4CFT3.D4FluxRaritaHopfPhysicalTower

/-! # The actual lens projector preserves the physical kernel at every level

Starting from a genuine Cartesian transverse kernel, transport all
vector and spinor coefficients to the independent null-coordinate
model. Its physical monogenicity, chirality and tangency imply the
same constraints after the verified mask. The literal angular
Hilbert deck average is therefore represented by the corresponding
charge-selected CP52 kernel, for both signs of the internal Dirac.
The positive sign requires commutation of the actual normal
Clifford multiplication with the coefficient mask. -/
noncomputable section
namespace AdS4CFT3.D4FluxLensProjectedPhysicalKernel
open D4FluxRaritaActualPolynomialOps (F actual)
open D4FluxRaritaWeylCliffordAlgebra (Axis slash tangency)
open D4FluxRaritaActualTowerRank (Kernel)
open D4FluxRaritaActualTowerPhysicalResidual (coefficients coefficients_mono coefficients_tangent)
open D4FluxRaritaHopfPhysicalTower (K cartKernel wcoeff)
open D4FluxRaritaHopfChargeKernelRank (NM_mem mapT)
open D4FluxRaritaChiralKernelRank (CM_mem)
open D4FluxRaritaActualChiralParity (grading)
open D4FluxRaritaHopfVectorTransform (vectorLift back vector_back back_mono tangent_intertwiner)
open D4FluxRaritaHopfTangencySurjectivity (back_chiral mask_hom mask_chiral mask_zero)
open D4FluxRaritaHopfPolynomialDirac (liftSubst lift_injective)
open D4FluxRaritaHopfPolynomialCharge (nullSlash)
open D4FluxRaritaHopfPolynomialSlash (slash_intertwiner)
open D4FluxRaritaHopfPolynomialProjection (mask mask_selected mask_fixed D_mask slash_mask vectorMask tangent_mask nullTangent)
open D4FluxRaritaHopfNullClifford (vectorWeight)
open D4FluxRaritaHopfBasisTransform (toCart)
open D4FluxWeakTTPhysicalTowerSpan (negativeRep positiveRep negative_apply positive_apply)
open D4FluxActualLensHilbertProjection (projector selectedCoefficients projector_polynomial)

def admissible (k:ℕ) (m:ℤ) (q:ℤ):Prop:=(k:ℤ)∣q-m
instance (k:ℕ) (m:ℤ):DecidablePred (admissible k m):=fun _=>inferInstanceAs (Decidable (_∣_))

def nullCoefficients (p:ℕ) (b:Bool) (u:Kernel p b):Axis→F:=back (coefficients p b u)
theorem null_tangent (p:ℕ) (b:Bool) (u:Kernel p b):
    nullTangent (nullCoefficients p b u)=0:=by
  apply lift_injective
  rw [←tangent_intertwiner,nullCoefficients,vector_back,coefficients_tangent,map_zero]
theorem null_chiral (p:ℕ) (b:Bool) (u:Kernel p b) (i:Axis):
    D4FluxRaritaPolynomialChirality.chiral grading b (nullCoefficients p b u i):=
  back_chiral b _ (fun a=>((CM_mem grading b _ _).mp (u.1 a).2).2) i
theorem mask_projected_mem (k:ℕ) (m:ℤ) (p:ℕ) (b:Bool) (u:Kernel p b) (i:Axis):
    vectorMask (admissible k m) (nullCoefficients p b u) i∈
      D4FluxRaritaHopfChargeKernelRank.NM (fun q=>admissible k m (q+vectorWeight i)) b (p:ℂ):=by
  have B:=back_mono (p:ℂ) (coefficients p b u) (coefficients_mono p b u) i
  change D4FluxRaritaPolynomialGrades.hom actual (p:ℂ) (nullCoefficients p b u i)∧
    D4FluxRaritaHopfPolynomialDirac.nullD (nullCoefficients p b u i)=0 at B
  apply (NM_mem _ b _ _).mpr
  refine ⟨⟨mask_hom _ p _ B.1,mask_chiral _ b _ (null_chiral p b u i)⟩,mask_selected _ _,?_⟩
  rw [vectorMask,D_mask,B.2,mask_zero]
theorem mask_tangent (k:ℕ) (m:ℤ) (p:ℕ) (b:Bool) (u:Kernel p b):
    nullTangent (vectorMask (admissible k m) (nullCoefficients p b u))=0:=by
  rw [tangent_mask,null_tangent,mask_zero]

def projectedKernel (k:ℕ) (m:ℤ) (p:ℕ) (b:Bool) (u:Kernel p b):
    K (admissible k m) b p:=
  ⟨fun i=>⟨vectorMask (admissible k m) (nullCoefficients p b u) i,
    mask_projected_mem k m p b u i⟩,Subtype.ext (mask_tangent k m p b u)⟩

theorem slash_vector (w:Axis→F) (a:Axis):
    slash actual (vectorLift w a)=vectorLift (fun i=>nullSlash (w i)) a:=by
  simp only [vectorLift,toCart,map_sum,map_smul,slash_intertwiner]
theorem slash_selected (k:ℕ) (m:ℤ) (w:Axis→F):
    selectedCoefficients k m (fun i=>nullSlash (w i))=
      fun i=>nullSlash (selectedCoefficients k m w i):=by
  funext i
  exact (slash_mask _ _).symm

theorem project_negative {k:ℕ} (hk:0<k) (m:ℤ) (p:ℕ) (b:Bool) (u:Kernel p b):
    projector b k m (negativeRep p b u)=
      negativeRep p b (cartKernel (admissible k m) b p (projectedKernel k m p b u)):=by
  rw [negative_apply,negative_apply]
  have W:vectorLift (nullCoefficients p b u)=coefficients p b u:=vector_back _
  rw [←W,projector_polynomial hk]
  rfl

theorem project_positive {k:ℕ} (hk:0<k) (m:ℤ) (p:ℕ) (b:Bool) (u:Kernel p (!b)):
    projector b k m (positiveRep p b u)=
      positiveRep p b (cartKernel (admissible k m) (!b) p (projectedKernel k m p (!b) u)):=by
  rw [positive_apply,positive_apply]
  have W:vectorLift (nullCoefficients p (!b) u)=coefficients p (!b) u:=vector_back _
  rw [←W]
  have Q (w:Axis→F):(fun a=>slash actual (vectorLift w a))=vectorLift (fun a=>nullSlash (w a)):=funext (slash_vector w)
  rw [Q,projector_polynomial hk,slash_selected]
  change D4FluxWeakTTModeTangency.vectorRep b (vectorLift (fun a=>nullSlash
    (selectedCoefficients k m (nullCoefficients p (!b) u) a)))=
    D4FluxWeakTTModeTangency.vectorRep b (fun a=>slash actual (vectorLift
      (selectedCoefficients k m (nullCoefficients p (!b) u)) a))
  rw [Q]

theorem charged_selected (k:ℕ) (m:ℤ) (p:ℕ) (b:Bool)
    (u:K (admissible k m) b p):
    selectedCoefficients k m (wcoeff (admissible k m) b p u)=
      wcoeff (admissible k m) b p u:=by
  funext i
  exact mask_fixed _ _ ((NM_mem _ _ _ _).mp (u.1 i).2).2.1

theorem charged_negative_fixed {k:ℕ} (hk:0<k) (m:ℤ) (p:ℕ) (b:Bool)
    (u:K (admissible k m) b p):
    projector b k m (negativeRep p b (cartKernel (admissible k m) b p u))=
      negativeRep p b (cartKernel (admissible k m) b p u):=by
  rw [negative_apply]
  change projector b k m (D4FluxWeakTTModeTangency.vectorRep b
    (vectorLift (wcoeff (admissible k m) b p u)))=_
  rw [projector_polynomial hk,charged_selected]
  rfl

theorem charged_positive_fixed {k:ℕ} (hk:0<k) (m:ℤ) (p:ℕ) (b:Bool)
    (u:K (admissible k m) (!b) p):
    projector b k m (positiveRep p b (cartKernel (admissible k m) (!b) p u))=
      positiveRep p b (cartKernel (admissible k m) (!b) p u):=by
  rw [positive_apply]
  change projector b k m (D4FluxWeakTTModeTangency.vectorRep b
    (fun a=>slash actual (vectorLift (wcoeff (admissible k m) (!b) p u) a)))=_
  have Q:(fun a=>slash actual (vectorLift (wcoeff (admissible k m) (!b) p u) a))=
    vectorLift (fun a=>nullSlash (wcoeff (admissible k m) (!b) p u a)):=funext (slash_vector _)
  rw [Q,projector_polynomial hk,slash_selected,charged_selected]
  change D4FluxWeakTTModeTangency.vectorRep b (vectorLift (fun a=>nullSlash (wcoeff (admissible k m) (!b) p u a)))=
    D4FluxWeakTTModeTangency.vectorRep b (fun a=>slash actual (vectorLift (wcoeff (admissible k m) (!b) p u) a))
  rw [Q]
end D4FluxLensProjectedPhysicalKernel
#print axioms AdS4CFT3.D4FluxLensProjectedPhysicalKernel.project_negative
#print axioms AdS4CFT3.D4FluxLensProjectedPhysicalKernel.project_positive
#print axioms AdS4CFT3.D4FluxLensProjectedPhysicalKernel.charged_positive_fixed
