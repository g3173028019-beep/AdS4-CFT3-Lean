import AdS4CFT3.D4FluxRaritaHopfFischerRank
import AdS4CFT3.D4FluxRaritaHopfOrdinaryMultiplicity
import AdS4CFT3.D4FluxRaritaActualTowerPhysicalResidual

/-! # The general Hopf charge kernel injects into the actual physical tower

For any exact Hopf charge predicate (in particular a lens spin
character), transport the actual dependent vector coefficient kernel
into the Cartesian transverse polynomial kernel. Evaluation on the
real sphere is injective. The actual 4d Freund–Rubin spinor residual
is inherited for each such field, so the refined rank counts true
physical polynomial eigenmodes rather than a formal charge
subtraction. The usual identification of deck-equivariant fields
with sections on the quotient is the standard lens geometry input. -/
noncomputable section
namespace AdS4CFT3.D4FluxRaritaHopfPhysicalTower
open D4FluxRaritaHopfChargeKernelRank
open D4FluxRaritaHopfVectorTransform
open D4FluxRaritaHopfTangencySurjectivity (lift_hom lift_chiral_pres)
open D4FluxRaritaHopfPolynomialDirac (liftSubst lift_injective nullD)
open D4FluxRaritaHopfPolynomialProjection (nullTangent)
open D4FluxRaritaHopfBasisTransform (toCart)
open D4FluxRaritaActualPolynomialOps (F actual)
open D4FluxRaritaActualChiralParity (grading)
open D4FluxRaritaChiralKernelRank (CM_mem CC chiralTangent)
open D4FluxRaritaActualTowerRank (Kernel Spin valueMap valueMap_inj)
open D4FluxRaritaActualTowerPhysicalResidual (actualData liftedResidual)
open D4FluxRaritaPolynomialGrades
open D4FluxRaritaPolynomialChirality
open D4FluxRaritaWeylCliffordAlgebra (Axis D tangency)
open D4FluxRaritaHopfNullClifford (vectorWeight)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere)

variable (P:ℤ→Prop) [DecidablePred P]
abbrev K (b:Bool) (p:ℕ):=LinearMap.ker (mapT P b p)
def wcoeff (b:Bool) (p:ℕ) (u:K P b p):Axis→F:=fun i=>(u.1 i).1
theorem cart_mono (b:Bool) (p:ℕ) (u:K P b p) (a:Axis):
    mono actual (p:ℂ) (vectorLift (wcoeff P b p u) a) ∧
    chiral grading b (vectorLift (wcoeff P b p u) a):=by
  have H (i:Axis):=(NM_mem (fun q=>P (q+vectorWeight i)) b (p:ℂ) _).mp (u.1 i).2
  refine ⟨⟨hom_sum _ fun i=>hom_smul (lift_hom _ _ (H i).1.1) _,?_⟩,?_⟩
  · rw [D_vector,show (fun i=>nullD (wcoeff P b p u i))=0 by
      funext i;exact (H i).2.2,vector_zero]
    rfl
  · exact chiral_sum _ fun i=>chiral_smul (lift_chiral_pres _ _ (H i).1.2) _
theorem cart_tangent (b:Bool) (p:ℕ) (u:K P b p):
    tangency actual (vectorLift (wcoeff P b p u))=0:=by
  have H:mapT P b p u.1=0:=u.2
  have E:nullTangent (wcoeff P b p u)=0:=congrArg (fun x:NC P b ((p:ℂ)+1)=>x.1) H
  rw [tangent_intertwiner,E,map_zero]
def cartKernel (b:Bool) (p:ℕ):K P b p→ₗ[ℂ] Kernel p b where
  toFun u:=⟨fun a=>⟨vectorLift (wcoeff P b p u) a,
    (CM_mem grading b _ _).mpr (cart_mono P b p u a)⟩,Subtype.ext (cart_tangent P b p u)⟩
  map_add' u v:=by
    apply Subtype.ext;funext a;apply Subtype.ext
    simp [wcoeff,vectorLift,toCart,Finset.sum_add_distrib,map_add,smul_add]
  map_smul' r u:=by
    apply Subtype.ext;funext a;apply Subtype.ext
    simp only [wcoeff,Submodule.coe_smul,Pi.smul_apply,RingHom.id_apply,vectorLift,toCart,
      map_smul,Finset.smul_sum]
    apply Finset.sum_congr rfl;intro i _;rw [smul_comm]
theorem cartKernel_inj (b:Bool) (p:ℕ):Function.Injective (cartKernel P b p):=by
  intro u v H
  apply Subtype.ext;funext i;apply Subtype.ext
  have E:vectorLift (wcoeff P b p u)=vectorLift (wcoeff P b p v):=by
    funext a
    exact congrArg Subtype.val (congrFun (congrArg Subtype.val H) a)
  exact congrFun (vectorLift_inj E) i
def chargedField (b:Bool) (p:ℕ):K P b p→ₗ[ℂ] (Sphere→Axis→Spin):=
  (valueMap p b).comp (cartKernel P b p)
theorem charged_field_rank (b:Bool) (p:ℕ):
    Module.finrank ℂ (LinearMap.range (chargedField P b p))=Module.finrank ℂ (K P b p):=
  LinearMap.finrank_range_of_inj ((valueMap_inj p b).comp (cartKernel_inj P b p))
theorem charged_mass {R:ℝ} (hR:R≠0) (b:Bool) (p:ℕ) (u:K P b p) (n:Sphere) (a:Axis) (k:Spin):
    let d:=actualData p b (cartKernel P b p u) n
    liftedResidual R k (d.w a) ((R:ℂ)⁻¹ • D4FluxRaritaHomogeneousSphereJets.sphereD d a)=0 ↔
      k=(((p:ℂ)+5)/2) • d.w a:=
  D4FluxRaritaActualTowerPhysicalResidual.negative_mass hR p b (cartKernel P b p u) n a k
theorem charged_positive_mass {R:ℝ} (hR:R≠0) (b:Bool) (p:ℕ) (u:K P b p) (n:Sphere) (a:Axis) (k:Spin):
    let d:=actualData p b (cartKernel P b p u) n
    let v:=D4FluxAmbientSphereCliffordSplit.normal D4FluxRaritaPolynomialFieldJets.G
      (D4FluxRaritaHomogeneousSphereRestriction.complexify n.1) (d.w a)
    liftedResidual R k v ((R:ℂ)⁻¹ • (∑i,
      D4FluxAmbientSphereCliffordSplit.intrinsic D4FluxRaritaPolynomialFieldJets.G
      (D4FluxRaritaHomogeneousSphereRestriction.complexify n.1) i
      (D4FluxRaritaHomogeneousSphereJets.conjugateJet d i a)))=0 ↔
      k=(-((p:ℂ)+2)/2) • v:=
  D4FluxRaritaActualTowerPhysicalResidual.positive_mass hR p b (cartKernel P b p u) n a k
end AdS4CFT3.D4FluxRaritaHopfPhysicalTower
#print axioms AdS4CFT3.D4FluxRaritaHopfPhysicalTower.charged_field_rank
#print axioms AdS4CFT3.D4FluxRaritaHopfPhysicalTower.charged_positive_mass
