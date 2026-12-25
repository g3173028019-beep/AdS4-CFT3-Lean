import AdS4CFT3.D4FluxRaritaActualTowerPhysicalResidual
import AdS4CFT3.D4FluxRaritaNoConstantTransverse

/-! # Recover a genuine TT polynomial from ordinary component representatives

The inverse component reduction makes an ordinary spinor spectral
resolution sufficient for the TT sector. This lemma formalizes the
remaining global polynomial compatibility step: even if the
ordinary spinor eigenfunctions are obtained component-by-component,
their tangency on the real sphere implies the polynomial tangency
identity on all ambient coordinates, by homogeneous restriction
injectivity. Hence the reconstructed polynomial lies in the EXACT
chiral kernel of the transverse tower, not just in an ambient
vector tensor product. This also proves uniqueness and rules out the
degree-zero transverse level for any field obtained this way.

For the positive branch, normal Clifford multiplication converts
to the opposite ambient chirality. It preserves tangency and is
its own inverse on the sphere; again the ordinary monogenic
representatives give a unique true transverse kernel element. -/
noncomputable section
namespace AdS4CFT3.D4FluxRaritaSmoothPolynomialLift
open D4FluxRaritaActualPolynomialOps (F actual value)
open D4FluxRaritaActualChiralParity (grading)
open D4FluxRaritaActualTowerRank (Kernel Spin valueMap valueMap_inj)
open D4FluxRaritaActualTowerPhysicalResidual (positiveMap positiveMap_inj)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere complexify field_injective complex_unit)
open D4FluxRaritaWeylCliffordAlgebra (Axis tangency)
open D4FluxRaritaPolynomialFieldJets (evaluate evaluate_X G G_full)
open D4FluxRaritaPolynomialGrades (hom hom_tangent)
open D4FluxRaritaChiralKernelRank (CM CM_mem chiralTangent CC)
open D4FluxAmbientSphereCliffordSplit (normal normal_square)
abbrev Field:=Sphere→Axis→Spin
def tangent (w:Field):Prop:=∀n:Sphere,(∑i,(complexify n.1 i) • w n i)=0
def component (p:ℕ) (b:Bool) (w:Field):Prop:=
  ∀a,∃f:CM grading b (p:ℂ),∀n:Sphere,evaluate (complexify n.1) f.1=w n a
theorem recover_tangency (p:ℕ) (b:Bool) (f:Axis→CM grading b (p:ℂ))
    (w:Field) (h:∀a n,evaluate (complexify n.1) (f a).1=w n a) (ht:tangent w):
    tangency actual (fun i=>(f i).1)=0:=by
  have hh:hom actual ((p:ℂ)+1) (tangency actual (fun i=>(f i).1)):=
    hom_tangent fun i=>((CM_mem grading b _ _).mp (f i).2).1.1
  have H:hom actual ((p+1:ℕ):ℂ) (tangency actual (fun i=>(f i).1)):=by simpa using hh
  apply field_injective (p+1) H
  · unfold hom;simp
  · intro n
    change evaluate (complexify n.1) (tangency actual (fun i=>(f i).1))=
      evaluate (complexify n.1) 0
    simp only [tangency,map_sum,evaluate_X,map_zero,h]
    exact ht n
theorem lift_negative (p:ℕ) (b:Bool) (w:Field) (ht:tangent w) (hc:component p b w):
    ∃!u:Kernel p b,valueMap p b u=w:=by
  choose f hf using hc
  have E:=recover_tangency p b f w hf ht
  have M:chiralTangent grading b (p:ℂ) f=0:=Subtype.ext E
  let u:Kernel p b:=⟨f,M⟩
  refine ⟨u,?_,?_⟩
  · funext n a;exact hf a n
  · intro v Hv
    apply valueMap_inj p b
    rw [Hv]
    funext n a;exact (hf a n).symm

theorem negative_bottom_zero (b:Bool) (w:Field) (ht:tangent w) (hc:component 0 b w):w=0:=by
  obtain ⟨u,H,_⟩:=lift_negative 0 b w ht hc
  rw [←H,D4FluxRaritaNoConstantTransverse.bottom b u,map_zero]

def normalField (w:Field):Field:=fun n a=>normal G (complexify n.1) (w n a)
theorem normal_tangent {w:Field} (h:tangent w):tangent (normalField w):=by
  intro n
  simp only [normalField,←map_smul,←map_sum,h n,map_zero]
theorem normal_involution (w:Field):normalField (normalField w)=w:=by
  funext n a
  exact normal_square G G_full _ (complex_unit n) _
theorem lift_positive (p:ℕ) (b:Bool) (w:Field) (ht:tangent w)
    (hc:component p (!b) (normalField w)):
    ∃!u:Kernel p (!b),positiveMap p b u=w:=by
  obtain ⟨u,H,_⟩:=lift_negative p (!b) (normalField w) (normal_tangent ht) hc
  have E:positiveMap p b u=normalField (valueMap p (!b) u):=rfl
  have W:positiveMap p b u=w:=by rw [E,H,normal_involution]
  exact ⟨u,W,fun v hv=>positiveMap_inj p b (hv.trans W.symm)⟩
theorem positive_bottom_zero (b:Bool) (w:Field) (ht:tangent w)
    (hc:component 0 (!b) (normalField w)):w=0:=by
  obtain ⟨u,H,_⟩:=lift_positive 0 b w ht hc
  rw [←H,D4FluxRaritaNoConstantTransverse.bottom (!b) u,map_zero]
end AdS4CFT3.D4FluxRaritaSmoothPolynomialLift
#print axioms AdS4CFT3.D4FluxRaritaSmoothPolynomialLift.lift_negative
#print axioms AdS4CFT3.D4FluxRaritaSmoothPolynomialLift.lift_positive
