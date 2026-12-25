import AdS4CFT3.D4FluxActualOrdinaryRankFromScalarFischer
import AdS4CFT3.D4FluxActualScalarSpinNormIntertwiner

/-! # Both actual ordinary chiral sphere images from the new Fischer ranks

The actual fixed-chirality monogenic coefficient kernel
injects into the genuine Weyl angular Hilbert space by
evaluation on the real sphere and the actual full-support
Haar embedding. The positive branch uses the real normal
Clifford transform of the opposite input chirality. Prove
that normal transform equals the evaluation of the
original actual polynomial slash operator, and its
pointwise real unit-normal inverse squares to identity
between chiralities. Both actual signed physical angular
images therefore have exactly the new independently
scalar-derived ordinary monogenic dimension.

This uses the same actual polynomial and Haar fields as
the previous smooth ordinary spectrum; the original
differential eigen-jet and FR equation inputs are separate.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualOrdinaryHaarRankFromFischer
open D4FluxActualOrdinaryRankFromScalarFischer (MS MS_mem actual_monogenic_rank)
open D4FluxActualScalarSpinNormIntertwiner (evaluated evaluated_point)
open D4FluxActualRealScalarSpinGradientNorm (Field atPoint normalLift point_normal)
open D4FluxActualFockRealCliffordCombination (comboM comboP combo_square opposite_combo real_unit_norm)
open D4FluxActualScalarSpinHarmonicCoupling (supported)
open D4FluxRaritaActualPolynomialOps (F actual value value_sum value_x value_gp x gp)
open D4FluxRaritaActualEulerHomogeneity (actual_hom_iff)
open D4FluxRaritaHomogeneousSphereRestriction (eval_injective complexify)
open D4FluxRaritaWeylCliffordAlgebra (Axis slash slash_apply)
open D4FluxRealSpherePolynomialDensity (coord evalPoly eval_apply)
open D4FluxRealSphereAngularMeasure (HilbScalar embed embed_inj)
open D4FluxEightCliffordChiralRealization (Ket S roots phase flip)
open D4FluxActualFermionLevelArithmetic (ordinaryPolynomial)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

abbrev WeylHilbert:=PiLp 2 (fun _:Ket=>HilbScalar)

def continuousHaar:Field→ₗ[ℂ]WeylHilbert:=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _:Ket=>HilbScalar)).symm.toLinearMap.comp
    (LinearMap.pi (fun s=>embed.toLinearMap.comp (LinearMap.proj s)))

theorem continuousHaar_coords (w:Field) (s:Ket):
    (PiLp.continuousLinearEquiv 2 ℂ (fun _:Ket=>HilbScalar) (continuousHaar w)) s=embed (w s):=by
  simp [continuousHaar]
theorem continuousHaar_inj:Function.Injective continuousHaar:=by
  intro v w H
  funext s
  apply embed_inj
  have E:=congrArg (fun z:WeylHilbert=>(PiLp.continuousLinearEquiv 2 ℂ
    (fun _:Ket=>HilbScalar) z) s) H
  simpa only [continuousHaar_coords] using E

def evaluatedMap (b:Bool) (p:ℕ):MS b p→ₗ[ℂ]Field where
  toFun f:=evaluated b f.1
  map_add' f g:=by
    funext s
    exact map_add evalPoly (f.1 b s) (g.1 b s)
  map_smul' r f:=by
    funext s
    exact map_smul evalPoly r (f.1 b s)

theorem evaluated_inj (b:Bool) (p:ℕ):Function.Injective (evaluatedMap b p):=by
  intro f g E
  have H:=(MS_mem b p _).mp f.2
  have K:=(MS_mem b p _).mp g.2
  apply Subtype.ext
  funext c s
  by_cases J:c=b
  · subst c
    have U:= (actual_hom_iff _ _).mp H.1.1 b s
    have V:= (actual_hom_iff _ _).mp K.1.1 b s
    apply eval_injective U V
    intro n
    have Q:=congrArg (fun w:Field=>w s n) E
    simpa only [evaluatedMap,evaluated,LinearMap.coe_mk,AddHom.coe_mk,eval_apply] using Q
  · rw [H.2 c J s,K.2 c J s]

theorem normal_involution (b:Bool) (w:Field):normalLift (!b) (normalLift b w)=w:=by
  funext s
  ext n
  have E:atPoint (normalLift (!b) (normalLift b w)) n=atPoint w n:=by
    rw [point_normal,point_normal,opposite_combo b,combo_square,real_unit_norm n.1 n.2,one_smul]
  exact congrFun E s
theorem normal_inj (b:Bool):Function.Injective (normalLift b):=by
  intro v w H
  have E:=congrArg (normalLift (!b)) H
  rw [normal_involution,normal_involution] at E
  exact E

def normalMap (b:Bool):Field→ₗ[ℂ]Field where
  toFun:=normalLift b
  map_add' v w:=by
    funext s
    simp only [normalLift,Pi.add_apply,mul_add,smul_add,Finset.sum_add_distrib]
  map_smul' r v:=by
    funext s
    ext n
    simp only [normalLift,Pi.smul_apply,ContinuousMap.sum_apply,ContinuousMap.smul_apply,
      ContinuousMap.mul_apply,mul_smul_comm,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [smul_eq_mul,RingHom.id_apply]
    ring

theorem slash_evaluation (b:Bool) (f:F):
    evaluated b (slash actual f)=normalLift b (evaluated (!b) f):=by
  funext s
  ext n
  rw [evaluated_point,slash_apply,value_sum]
  have G0 (i:Axis):actual.Γ i=gp i:=rfl
  have X0 (i:Axis):actual.X i=x i:=rfl
  simp only [Finset.sum_apply,G0,X0,value_x,value_gp,normalLift,
    ContinuousMap.sum_apply,ContinuousMap.smul_apply,ContinuousMap.mul_apply,evaluated_point]
  apply Finset.sum_congr rfl
  intro i _
  change complexify n.1 i*(roots (phase b i s)*value (complexify n.1) f (!b) (flip i s))=
    roots (phase b i s)*(complexify n.1 i*value (complexify n.1) f (!b) (flip i s))
  ring

def negativeRep (b:Bool) (p:ℕ):MS b p→ₗ[ℂ]WeylHilbert:=
  continuousHaar.comp (evaluatedMap b p)
def positiveRep (b:Bool) (p:ℕ):MS (!b) p→ₗ[ℂ]WeylHilbert:=
  continuousHaar.comp ((normalMap b).comp (evaluatedMap (!b) p))

theorem negative_inj (b:Bool) (p:ℕ):Function.Injective (negativeRep b p):=
  continuousHaar_inj.comp (evaluated_inj b p)
theorem positive_inj (b:Bool) (p:ℕ):Function.Injective (positiveRep b p):=
  continuousHaar_inj.comp ((normal_inj b).comp (evaluated_inj (!b) p))
theorem positive_rep_is_slash (b:Bool) (p:ℕ) (f:MS (!b) p):
    positiveRep b p f=continuousHaar (evaluated b (slash actual f.1)):=by
  rw [slash_evaluation]
  rfl

def ordinaryLayer (b:Bool) (p:ℕ) (s:Bool):Submodule ℂ WeylHilbert:=
  if s then LinearMap.range (positiveRep b p) else LinearMap.range (negativeRep b p)

theorem true_ordinary_Haar_rank (b:Bool) (p:ℕ) (s:Bool):
    (Module.finrank ℂ (ordinaryLayer b p s):ℚ)=ordinaryPolynomial p:=by
  cases s
  · change (Module.finrank ℂ (LinearMap.range (negativeRep b p)):ℚ)=ordinaryPolynomial p
    rw [LinearMap.finrank_range_of_inj (negative_inj b p),actual_monogenic_rank]
  · change (Module.finrank ℂ (LinearMap.range (positiveRep b p)):ℚ)=ordinaryPolynomial p
    rw [LinearMap.finrank_range_of_inj (positive_inj b p),actual_monogenic_rank]

end D4FluxActualOrdinaryHaarRankFromFischer
#print axioms AdS4CFT3.D4FluxActualOrdinaryHaarRankFromFischer.true_ordinary_Haar_rank
