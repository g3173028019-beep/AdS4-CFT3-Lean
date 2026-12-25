import AdS4CFT3.D4FluxActualMonoQuadraticProjectionCore
import AdS4CFT3.D4FluxActualOrdinaryHaarRankFromFischer

/-! # Actual ordinary degree-one monogenic Haar quadrupole compression

Identify the true finite harmonic spinor coefficient
gamma-trace kernel via actual polynomial Dirac, and transport
its explicit orthogonal trace-removing projector through the
genuine continuous-to-Haar evaluation and sesquilinear
pairing. The physical degree-one negative-branch layer is
the already checked true ordinary monogenic Haar image;
not merely a surrogate finite coefficient space.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualMonoQuadraticHaarProjection
open D4FluxActualMonoQuadraticProjectionCore (compressedMonogenic compressed_monogenic exact_monogenic_insertion)
open D4FluxActualLinearMonogenicCoordinates (gammaTrace spinPoly spinPoly_evaluated every_linear_monogenic actual_monogenic_iff)
open D4FluxActualSpinQuadraticLinearOverlap (SpinLinear insertion)
open D4FluxActualQuadraticLinearOverlap (Mat quad symmetric tracefree)
open D4FluxActualCoordinateSpinHaarNorm (physicalField physicalPair)
open D4FluxActualOrdinaryRankFromScalarFischer (MS)
open D4FluxActualOrdinaryHaarRankFromFischer (WeylHilbert continuousHaar continuousHaar_coords negativeRep evaluatedMap ordinaryLayer)
open D4FluxActualRealScalarSpinGradientNorm (Field)
open D4FluxRealSphereAngularMeasure (HilbScalar embed)
open D4FluxRealSphereRotationalGreen (pair)
open D4FluxEightCliffordChiralRealization (Ket)
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000

def monoLayer (c:Bool):Submodule ℂ WeylHilbert:=LinearMap.range (negativeRep c 1)
instance monoLayerFinite (c:Bool):FiniteDimensional ℂ (monoLayer c):=by
  unfold monoLayer
  infer_instance
instance monoLayerComplete (c:Bool):CompleteSpace (monoLayer c):=FiniteDimensional.complete ℂ _

theorem ordinary_true_layer (c:Bool):monoLayer c=ordinaryLayer c 1 false:=by
  rfl

def insertedField (A:Mat) (v:SpinLinear):Field:=fun s=>quad A*physicalField v s

theorem continuous_pair (u v:Field):inner ℂ (continuousHaar u) (continuousHaar v)=
    ∑s:Ket,pair (u s) (v s):=by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro s _
  change inner ℂ
    ((PiLp.continuousLinearEquiv 2 ℂ (fun _:Ket=>HilbScalar) (continuousHaar u)) s)
    ((PiLp.continuousLinearEquiv 2 ℂ (fun _:Ket=>HilbScalar) (continuousHaar v)) s)=_
  rw [continuousHaar_coords,continuousHaar_coords]
  rfl

theorem rep_agrees (c:Bool) (v:SpinLinear) (h:gammaTrace c v=0):
    negativeRep c 1 ⟨spinPoly c v,(actual_monogenic_iff c v).mpr h⟩=
      continuousHaar (physicalField v):=by
  change continuousHaar (D4FluxActualScalarSpinNormIntertwiner.evaluated c (spinPoly c v))=_
  rw [spinPoly_evaluated]

theorem genuine_monogenic_projection (c:Bool) (A:Mat) (hs:symmetric A) (ht:tracefree A) (v:SpinLinear):
    (monoLayer c).starProjection (continuousHaar (insertedField A v))=
      continuousHaar (physicalField (compressedMonogenic c A v)):=by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact ⟨⟨spinPoly c (compressedMonogenic c A v),
      (actual_monogenic_iff c _).mpr (compressed_monogenic c A v)⟩,
      rep_agrees c _ (compressed_monogenic c A v)⟩
  · intro y hy
    obtain ⟨f,rfl⟩:=hy
    obtain ⟨u,U,E⟩:=every_linear_monogenic c f
    have R:negativeRep c 1 f=continuousHaar (physicalField u):=by
      have J:f=(⟨spinPoly c u,(actual_monogenic_iff c u).mpr U⟩:MS c 1):=Subtype.ext E.symm
      rw [J]
      exact rep_agrees c u U
    rw [R,inner_eq_zero_symm,inner_sub_right,continuous_pair,continuous_pair]
    exact sub_eq_zero.mpr (exact_monogenic_insertion c A hs ht u v U)

end D4FluxActualMonoQuadraticHaarProjection
#print axioms AdS4CFT3.D4FluxActualMonoQuadraticHaarProjection.genuine_monogenic_projection
