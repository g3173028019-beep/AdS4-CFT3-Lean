import AdS4CFT3.D4FluxRaritaHopfVectorTransform
import AdS4CFT3.D4FluxRaritaCubicFischerSplit
import AdS4CFT3.D4FluxRaritaActualEulerHomogeneity
import AdS4CFT3.D4FluxRaritaActualChiralParity

/-! # Surjectivity of actual homogeneous tangency in every lens character

Transport a homogeneous cubic-monogenic target to the Cartesian
polynomial Dirac system. The explicit Fischer right inverse gives
a monogenic vector polynomial preimage. Transport it back through
the inverse vector/coordinate transform, then project its vector
components to the prescribed total Hopf charge. Because both D and
tangency commute with the actual coefficient mask, this preimage
still has its original target, now in the chosen charge sector.
The projection also preserves polynomial degree and Fock chirality.
No unrefined multiplicity division or surjectivity assumption on
an infinite-dimensional space is required. -/
noncomputable section
namespace AdS4CFT3.D4FluxRaritaHopfTangencySurjectivity
open D4FluxRaritaActualPolynomialOps (F actual)
open D4FluxRaritaHopfPolynomialDirac
open D4FluxRaritaHopfPolynomialCharge
open D4FluxRaritaHopfPolynomialProjection
open D4FluxRaritaHopfVectorTransform
open D4FluxRaritaHopfBasisTransform (fromCart)
open D4FluxRaritaHopfPolynomialCoordinates (substitute unsubst)
open D4FluxRaritaActualEulerHomogeneity (actual_hom_iff)
open D4FluxRaritaActualChiralParity (grading actual_chiral_iff)
open D4FluxRaritaWeylCliffordAlgebra (D Euler Axis tangency)
open D4FluxRaritaPolynomialGrades (mono hom)
open D4FluxRaritaPolynomialChirality (chiral lift_chiral)
open D4FluxRaritaTangencyPreimages (a)
open D4FluxRaritaCubicFischerSplit (lift lift_tangent lift_is_mono)
open D4FluxRaritaHopfNullClifford (vectorWeight)
open MvPolynomial

variable (P:ℤ→Prop) [DecidablePred P]
theorem mask_zero:mask P (0:F)=0:=by
  funext c b;ext e;simp [coeff_mask]
theorem mask_hom (d:ℕ) (f:F) (h:hom actual (d:ℂ) f):
    hom actual (d:ℂ) (mask P f):=by
  apply (actual_hom_iff _ _).mpr
  intro c b e H
  apply (actual_hom_iff _ _).mp h c b
  intro Z;apply H;simp [coeff_mask,Z]
theorem mask_chiral (b:Bool) (f:F) (h:chiral grading b f):
    chiral grading b (mask P f):=by
  apply (actual_chiral_iff _ _).mpr
  intro c hc s
  have H: f c s=0:=(actual_chiral_iff _ _).mp h c hc s
  ext e;simp [coeff_mask,H]
theorem lift_hom (d:ℂ) (f:F) (h:hom actual d f):hom actual d (liftSubst f):=by
  change Euler actual f=d • f at h
  change Euler actual (liftSubst f)=d • liftSubst f
  rw [Euler_intertwiner,h,map_smul]
theorem lift_chiral_pres (b:Bool) (f:F) (h:chiral grading b f):chiral grading b (liftSubst f):=by
  apply (actual_chiral_iff _ _).mpr
  intro c hc s
  simp [lift_apply,(actual_chiral_iff _ _).mp h c hc s]
theorem back_chiral (b:Bool) (w:Axis→F) (h:∀a,chiral grading b (w a)) (i:Axis):
    chiral grading b (back w i):=by
  apply (actual_chiral_iff _ _).mpr
  intro c hc s
  change unsubst ((fromCart w i) c s)=0
  have E:fromCart w i c s=0:=by
    simp [fromCart,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      fun a=>(actual_chiral_iff _ _).mp (h a) c hc s]
  rw [E,map_zero]
theorem projected_surjective (d:ℕ) (b:Bool) (f:F)
    (hf:hom actual ((d:ℂ)+1) f) (hc:chiral grading b f)
    (hD:nullD (nullD (nullD f))=0) (hs:selected P f):
    ∃w:Axis→F,(∀i,hom actual (d:ℂ) (w i) ∧nullD (w i)=0 ∧chiral grading b (w i) ∧
      selected (fun q=>P (q+vectorWeight i)) (w i)) ∧nullTangent w=f:=by
  have Hh:=lift_hom ((d:ℂ)+1) f hf
  have HD:D actual (D actual (D actual (liftSubst f)))=0:=by
    simp only [D_intertwiner,hD,map_zero]
  have N:a (d:ℂ)≠0:=by unfold a;exact_mod_cast (by omega:6+2*d≠0)
  have N8:(8:ℂ)+2*(d:ℂ)≠0:=by exact_mod_cast (by omega:8+2*d≠0)
  have N1:(d:ℂ)+1≠0:=by exact_mod_cast (by omega:d+1≠0)
  have N6:(d:ℂ)+6≠0:=by exact_mod_cast (by omega:d+6≠0)
  let W:=lift actual (d:ℂ) (liftSubst f)
  have hw:∀i,mono actual (d:ℂ) (W i):=lift_is_mono actual (d:ℂ) _ Hh HD N N8
  have ht:tangency actual W=liftSubst f:=lift_tangent actual (d:ℂ) _ Hh HD N N8 N1 N6
  have cw:∀i,chiral grading b (W i):=lift_chiral (lift_chiral_pres b f hc) d
  have hb:=back_mono (d:ℂ) W hw
  have cb:=back_chiral b W cw
  have B:nullTangent (back W)=f:=by
    apply lift_injective
    rw [←tangent_intertwiner,vector_back,ht]
  refine ⟨vectorMask P (back W),?_,?_⟩
  · intro i
    refine ⟨mask_hom _ _ _ (hb i).1,?_,mask_chiral _ _ _ (cb i),mask_selected _ _⟩
    rw [vectorMask,D_mask,(hb i).2,mask_zero]
  · rw [tangent_mask,B,mask_fixed P f hs]
end AdS4CFT3.D4FluxRaritaHopfTangencySurjectivity
#print axioms AdS4CFT3.D4FluxRaritaHopfTangencySurjectivity.projected_surjective
