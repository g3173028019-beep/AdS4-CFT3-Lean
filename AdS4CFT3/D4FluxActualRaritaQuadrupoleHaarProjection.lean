import AdS4CFT3.D4FluxActualRaritaQuadrupoleAngularProjection
import AdS4CFT3.D4FluxActualRaritaHaarModeImage

/-! # True transverse rank-160 Haar orthogonal quadrupole projection

Pack the checked continuous real vector-spinor coordinate
representatives into the actual product Haar Hilbert space
with its positive spin/vector/component inner product.
The previously derived skew+gamma trace quadrupole
compression realizes the genuine orthogonal projection onto
the actual rank-160 transverse angular field subspace.
Thus the exact insertion formula holds as a Hilbert-space
identity, not merely as a test coefficient matrix element.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualRaritaQuadrupoleHaarProjection
open D4FluxActualRaritaQuadrupoleAngularProjection (rsInsertion compressedRS compressedRS_mem exact_transverse_insertion)
open D4FluxActualRaritaHaarProjectionNorm (field fieldPair)
open D4FluxActualKillingSpinorRaritaProjection (TwoSpin Transverse physical_rank)
open D4FluxActualRaritaHaarModeImage (realMode realMode_inj)
open D4FluxActualQuadraticLinearOverlap (Mat quad symmetric tracefree)
open D4FluxRealSphereAngularMeasure (HilbScalar embed)
open D4FluxRealSphereRotationalGreen (pair)
open D4FluxEightCliffordChiralRealization (Ket)
open D4FluxChiralRaritaTwoFormRank (Axis)
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000

abbrev HaarVector:=PiLp 2 (fun _:Axis×Ket=>HilbScalar)

def pack:(Axis→Ket→HilbScalar)→ₗ[ℂ](Axis×Ket→HilbScalar) where
  toFun f x:=f x.1 x.2
  map_add' f g:=by funext x;rfl
  map_smul' r f:=by funext x;rfl

theorem pack_inj:Function.Injective pack:=by
  intro f g E
  funext i s
  exact congrFun E (i,s)

def haarMap:TwoSpin→ₗ[ℂ]HaarVector:=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _:Axis×Ket=>HilbScalar)).symm.toLinearMap.comp
    (pack.comp realMode)

theorem haarMap_coord (t:TwoSpin) (x:Axis×Ket):
    (PiLp.continuousLinearEquiv 2 ℂ (fun _:Axis×Ket=>HilbScalar) (haarMap t)) x=
      embed (field t x.1 x.2):=by
  simp [haarMap,pack,realMode]

theorem haarMap_inj:Function.Injective haarMap:=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _:Axis×Ket=>HilbScalar)).symm.injective.comp
    (pack_inj.comp realMode_inj)

def transverseHaar (c:Bool):Submodule ℂ HaarVector:=
  LinearMap.range (haarMap.comp (Transverse c).subtype)
instance transverseHaarFinite (c:Bool):FiniteDimensional ℂ (transverseHaar c):=by
  unfold transverseHaar
  infer_instance
instance transverseHaarComplete (c:Bool):CompleteSpace (transverseHaar c):=FiniteDimensional.complete ℂ _

theorem true_rank (c:Bool):Module.finrank ℂ (transverseHaar c)=160:=by
  have H:Function.Injective (haarMap.comp (Transverse c).subtype):=by
    intro u v E
    exact Subtype.ext (haarMap_inj E)
  rw [transverseHaar,LinearMap.finrank_range_of_inj H,physical_rank]

def weightedHaar (A:Mat) (t:TwoSpin):HaarVector:=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _:Axis×Ket=>HilbScalar)).symm
    (fun x=>embed (quad A*field t x.1 x.2))

theorem weighted_coord (A:Mat) (t:TwoSpin) (x:Axis×Ket):
    (PiLp.continuousLinearEquiv 2 ℂ (fun _:Axis×Ket=>HilbScalar) (weightedHaar A t)) x=
      embed (quad A*field t x.1 x.2):=by
  unfold weightedHaar
  rw [ContinuousLinearEquiv.apply_symm_apply]

theorem physical_inner (t u:TwoSpin):inner ℂ (haarMap t) (haarMap u)=fieldPair t u:=by
  rw [PiLp.inner_apply,Fintype.sum_prod_type]
  unfold fieldPair
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro s _
  change inner ℂ
    ((PiLp.continuousLinearEquiv 2 ℂ (fun _:Axis×Ket=>HilbScalar) (haarMap t)) (i,s))
    ((PiLp.continuousLinearEquiv 2 ℂ (fun _:Axis×Ket=>HilbScalar) (haarMap u)) (i,s))=_
  rw [haarMap_coord,haarMap_coord]
  rfl

theorem insertion_inner (A:Mat) (t u:TwoSpin):
    inner ℂ (haarMap t) (weightedHaar A u)=rsInsertion A t u:=by
  rw [PiLp.inner_apply,Fintype.sum_prod_type]
  unfold rsInsertion
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro s _
  change inner ℂ
    ((PiLp.continuousLinearEquiv 2 ℂ (fun _:Axis×Ket=>HilbScalar) (haarMap t)) (i,s))
    ((PiLp.continuousLinearEquiv 2 ℂ (fun _:Axis×Ket=>HilbScalar) (weightedHaar A u)) (i,s))=_
  rw [haarMap_coord,weighted_coord]
  rfl

theorem actual_transverse_projection (c:Bool) (A:Mat) (hs:symmetric A) (ht:tracefree A) (u:TwoSpin):
    (transverseHaar c).starProjection (weightedHaar A u)=haarMap (compressedRS c A u):=by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact ⟨⟨compressedRS c A u,compressedRS_mem c A u⟩,rfl⟩
  · intro y hy
    obtain ⟨t,rfl⟩:=hy
    change inner ℂ (weightedHaar A u-haarMap (compressedRS c A u)) (haarMap t.1)=0
    rw [inner_eq_zero_symm,inner_sub_right,insertion_inner,physical_inner]
    exact sub_eq_zero.mpr (exact_transverse_insertion c A hs ht t.1 u t.2)

end D4FluxActualRaritaQuadrupoleHaarProjection
#print axioms AdS4CFT3.D4FluxActualRaritaQuadrupoleHaarProjection.actual_transverse_projection
