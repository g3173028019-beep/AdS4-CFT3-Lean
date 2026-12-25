import AdS4CFT3.D4FluxRaritaActualTowerRank
import AdS4CFT3.D4FluxRaritaPolynomialFieldJets

/-! # Genuine all-level chiral fields in the Freund–Rubin spinor equation

The coefficient kernel is now evaluated on the real sphere and
differentiated by the actual spherical covariant jet. The normal
transform, using the opposite input chirality, is an injective
second family. Both have the independently computed chiral
multiplicity. Inserting RD_RS=±(p+7/2) into the original internal
vector-spinor residual gives exactly the two signed dimensionless
AdS Dirac masses, not an inferred label. -/
noncomputable section
namespace AdS4CFT3.D4FluxRaritaActualTowerPhysicalResidual
open D4FluxRaritaActualTowerRank (Kernel Spin valueMap valueMap_inj kernel_rank)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere complexify complex_unit)
open D4FluxRaritaPolynomialFieldJets (G G_full data hessian)
open D4FluxRaritaActualPolynomialOps
open D4FluxRaritaActualChiralParity (grading)
open D4FluxRaritaChiralKernelRank (CM_mem)
open D4FluxRaritaPolynomialGrades (mono)
open D4FluxRaritaWeylCliffordAlgebra (tangency)
open D4FluxAmbientSphereCliffordSplit
open D4FluxRaritaHomogeneousSphereJets

def coefficients (p:ℕ) (b:Bool) (w:Kernel p b):Axis→F:=fun i=>(w.1 i).1
theorem coefficients_mono (p:ℕ) (b:Bool) (w:Kernel p b) (i:Axis):
    mono actual (p:ℂ) (coefficients p b w i):=
  ((CM_mem grading b _ _).mp (w.1 i).2).1
theorem coefficients_tangent (p:ℕ) (b:Bool) (w:Kernel p b):
    tangency actual (coefficients p b w)=0:=by
  have H:D4FluxRaritaChiralKernelRank.chiralTangent grading b (p:ℂ) w.1=0:=w.2
  have E:=congrArg (fun x:D4FluxRaritaChiralKernelRank.CC grading b ((p:ℂ)+1)=>x.1) H
  exact E

def actualData (p:ℕ) (b:Bool) (w:Kernel p b) (n:Sphere):Data G (complexify n.1) p:=
  data p (coefficients p b w) (coefficients_mono p b w) (coefficients_tangent p b w) (complexify n.1)
theorem negative_eigen (p:ℕ) (b:Bool) (w:Kernel p b) (n:Sphere):
    let d:=actualData p b w n
    (∑i,intrinsic G (complexify n.1) i (d.w i))=0 ∧sphereDiv d=0 ∧
    ∀a,sphereD d a= -((p:ℂ)+7/2) • d.w a:=
  D4FluxRaritaTangencySecondJet.physical_negative
    (hessian p (coefficients p b w) (coefficients_mono p b w) (coefficients_tangent p b w) _)
    G_full (complex_unit n)
theorem positive_eigen (p:ℕ) (b:Bool) (w:Kernel p b) (n:Sphere):
    let d:=actualData p b w n
    (∑i,intrinsic G (complexify n.1) i (normal G (complexify n.1) (d.w i)))=0 ∧
    (∑i,conjugateJet d i i)=0 ∧
    ∀a,(∑i,intrinsic G (complexify n.1) i (conjugateJet d i a))=
      ((p:ℂ)+7/2) • normal G (complexify n.1) (d.w a):=
  D4FluxRaritaTangencySecondJet.physical_positive
    (hessian p (coefficients p b w) (coefficients_mono p b w) (coefficients_tangent p b w) _)
    G_full (complex_unit n)
def positiveMap (p:ℕ) (b:Bool):Kernel p (!b)→ₗ[ℂ] (Sphere→Axis→Spin) where
  toFun w n a:=normal G (complexify n.1) (valueMap p (!b) w n a)
  map_add' w v:=by funext n a;simp only [map_add,Pi.add_apply]
  map_smul' r w:=by funext n a;simp only [map_smul,RingHom.id_apply,Pi.smul_apply]
theorem positiveMap_inj (p:ℕ) (b:Bool):Function.Injective (positiveMap p b):=by
  intro w v H
  apply valueMap_inj p (!b)
  funext n a
  have E:=congrArg (normal G (complexify n.1)) (congrFun (congrFun H n) a)
  change normal G (complexify n.1) (normal G (complexify n.1) (valueMap p (!b) w n a))=
    normal G (complexify n.1) (normal G (complexify n.1) (valueMap p (!b) v n a)) at E
  simpa only [normal_square G G_full _ (complex_unit n)] using E
theorem positive_rank {p:ℕ} (hp:0<p) (b:Bool):
    (Module.finrank ℂ (LinearMap.range (positiveMap p b)):ℚ)=
      D4FluxRaritaExactPolynomialMultiplicity.transverseRank p:=by
  rw [LinearMap.finrank_range_of_inj (positiveMap_inj p b),kernel_rank hp]

def liftedResidual (R:ℝ) (K w Du:Spin):Spin:=
  K-(1/2:ℂ) • ((3/2:ℂ) • w-(R:ℂ) • Du)
theorem negative_mass {R:ℝ} (hR:R≠0) (p:ℕ) (b:Bool) (w:Kernel p b) (n:Sphere) (a:Axis) (K:Spin):
    let d:=actualData p b w n
    liftedResidual R K (d.w a) ((R:ℂ)⁻¹ • sphereD d a)=0 ↔K=(((p:ℂ)+5)/2) • d.w a:=by
  dsimp only
  have H:(R:ℂ)≠0:=by exact_mod_cast hR
  have E:(1/2:ℂ)*(3/2-(-((p:ℂ)+7/2)))=((p:ℂ)+5)/2:=by ring
  rw [liftedResidual,(negative_eigen p b w n).2.2 a,smul_smul,smul_smul,
    mul_inv_cancel₀ H,one_mul,←sub_smul,smul_smul,E,sub_eq_zero]
theorem positive_mass {R:ℝ} (hR:R≠0) (p:ℕ) (b:Bool) (w:Kernel p b) (n:Sphere) (a:Axis) (K:Spin):
    let d:=actualData p b w n
    let u:=normal G (complexify n.1) (d.w a)
    liftedResidual R K u ((R:ℂ)⁻¹ • (∑i,intrinsic G (complexify n.1) i (conjugateJet d i a)))=0 ↔
      K=(-((p:ℂ)+2)/2) • u:=by
  dsimp only
  have H:(R:ℂ)≠0:=by exact_mod_cast hR
  have E:(1/2:ℂ)*(3/2-((p:ℂ)+7/2))= -((p:ℂ)+2)/2:=by ring
  rw [liftedResidual,(positive_eigen p b w n).2.2 a,smul_smul,smul_smul,
    mul_inv_cancel₀ H,one_mul,←sub_smul,smul_smul,E,sub_eq_zero]
end AdS4CFT3.D4FluxRaritaActualTowerPhysicalResidual
#print axioms AdS4CFT3.D4FluxRaritaActualTowerPhysicalResidual.negative_mass
#print axioms AdS4CFT3.D4FluxRaritaActualTowerPhysicalResidual.positive_mass
