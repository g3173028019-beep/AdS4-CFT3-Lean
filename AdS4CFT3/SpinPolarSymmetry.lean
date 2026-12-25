import AdS4CFT3.SpinAngularRotation
import AdS4CFT3.LensSpinorL2
import AdS4CFT3.LensOrthogonality
import AdS4CFT3.FockSpinMetric
/-! Symmetry of the actual round Dirac angular polynomial on spinors
in the true L² pairing. Rotation derivatives are skew by differentiation
of their isometric sphere action; Clifford matrices are Hermitian. -/
noncomputable section
namespace AdS4CFT3.SpinPolarSymmetry
open Gravity ABJM MvPolynomial HopfClifford SphereSpinConnection SevenSpinPolynomials
open SpinorFischerSplit SpinAngularRotation SpherePolynomialDensity SpinorWeightCoordinates
open MonogenicRestriction SphereHilbertCasimir LensOrthogonality MeasureTheory L2HopfProjection
open scoped ComplexConjugate InnerProductSpace
local instance : IsFiniteMeasure sphereAngular:=inferInstanceAs (IsFiniteMeasure (volume:Measure Transverse).toSphere)
abbrev W:=SevenSpinPolynomials.Field
abbrev Full:=PiLp 2 (fun _:State=>H)
def polys: P→ₗ[ℂ]HopfWeightedDensity.SFun:=spherePoly.toLinearMap.comp dict.symm.toLinearMap
def vec:W→ₗ[ℂ]Full:=(PiLp.continuousLinearEquiv 2 ℂ _).symm.toLinearMap.comp (LinearMap.pi fun s:State=>embed.toLinearMap.comp (polys.comp (LinearMap.proj s)))
def spair (F G:W):ℂ:=inner ℂ (vec F) (vec G)
theorem polys_at (p:P) (u:SevenSphere):polys p u=scalar (LensKillingSpinors.normal u) p:=by
  change spherePoly (dict.symm p) u=_;rw [spherePoly_apply,←normal_points u,←scalar_dict,dict.apply_symm_apply]

theorem pair_sum (F G:W):spair F G=∑s:State,cPair sphereAngular (polys (F s)) (polys (G s)):=by
  rw [spair,PiLp.inner_apply];rfl

theorem pair_int (F G:W):spair F G=∫u:SevenSphere,FockSpinMetric.hc (value (LensKillingSpinors.normal u) F) (value (LensKillingSpinors.normal u) G) ∂sphereAngular:=by
  rw [pair_sum];simp_rw [cPair_integral,FockSpinMetric.hc]
  have eq (s:State) (u:SevenSphere):conj (value (LensKillingSpinors.normal u) F s)*value (LensKillingSpinors.normal u) G s=
    inner ℂ (polys (F s) u) (polys (G s) u):=by rw [polys_at,polys_at];simp [value,RCLike.inner_apply,mul_comm]
  simp_rw [eq]
  rw [integral_finsetSum _ (fun s _=>((polys (F s)).continuous.inner (𝕜:=ℂ) (polys (G s)).continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]

theorem cliff_adjoint (i:Axis) (F G:W):spair (cliff i F) G=spair F (cliff i G):=by
  simp only [pair_int,value_cliff,FockSpinMetric.gamma_hermitian]

theorem to_real (p:P):mixedLift (dict.symm p)=rename frame.symm p:=by rw [decode,mixedLift_right_inv]

theorem ren_rot (i j:Axis) (p:P):rename frame.symm (AngularCasimir.planeRotation i j p)=
  AngularCasimir.planeRotation (frame.symm i) (frame.symm j) (rename frame.symm p):=by
  simp only [AngularCasimir.planeRotation,map_sub,map_mul,rename_X,pderiv_rename frame.symm.injective]

theorem scalar_skew (i j:Axis) (p q:P):
    cPair sphereAngular (polys p) (polys (AngularCasimir.planeRotation i j q))+
    cPair sphereAngular (polys (AngularCasimir.planeRotation i j p)) (polys q)=0:=by
  change cPair sphereAngular (spherePoly (dict.symm p)) (spherePoly (dict.symm (AngularCasimir.planeRotation i j q)))+cPair sphereAngular (spherePoly (dict.symm (AngularCasimir.planeRotation i j p))) (spherePoly (dict.symm q))=0
  simp only [same_sphere_pair,to_real,ren_rot]
  exact skew_rotation (frame.symm i) (frame.symm j) (rename frame.symm p) (rename frame.symm q)

theorem res_skew (i j:Axis) (F G:W):spair (rot i j F) G= -spair F (rot i j G):=by
  rw [eq_neg_iff_add_eq_zero,pair_sum,pair_sum,←Finset.sum_add_distrib]
  apply Finset.sum_eq_zero;intro s _;exact (add_comm _ _).trans (scalar_skew i j (F s) (G s))

theorem rot_cliff (i j a:Axis) (F:W):rot i j (cliff a F)=cliff a (rot i j F):=by
  funext s;simp [rot,cliff,AngularCasimir.planeRotation,pderiv_C_mul];ring

theorem rot_swap (i j:Axis) (F:W):rot i j F= -rot j i F:=by funext s;simp [rot,AngularCasimir.planeRotation]
theorem cliff_neg (i:Axis) (F:W):cliff i (-F)= -cliff i F:=by funext s;simp [cliff]

theorem one_symmetric (i j:Axis) (F G:W):
    spair (cliff i (cliff j (rot i j F))) G=spair F (cliff j (cliff i (rot j i G))):=by
  rw [cliff_adjoint,cliff_adjoint,res_skew,rot_cliff,rot_cliff,rot_swap i j G,cliff_neg,cliff_neg]
  simp [spair]

theorem symmetric (F G:W):spair (raw F) G=spair F (raw G):=by
  simp only [spair,raw,map_sum,sum_inner,inner_sum]
  change (∑i:Axis,∑j:Axis,spair (cliff i (cliff j (rot i j F))) G)=∑i:Axis,∑j:Axis,spair F (cliff i (cliff j (rot i j G)))
  simp_rw [one_symmetric];rw [Finset.sum_comm]

end AdS4CFT3.SpinPolarSymmetry
#print axioms AdS4CFT3.SpinPolarSymmetry.symmetric
