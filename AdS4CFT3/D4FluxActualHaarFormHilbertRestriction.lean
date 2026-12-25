import AdS4CFT3.D4FluxAmbientDualRadialOscillator
import AdS4CFT3.D4FluxActualAmbientFormEvaluation
import AdS4CFT3.D4FluxRealSphereRotationalGreen
import AdS4CFT3.D4FluxActualFormHomogeneousShellRank
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # True exterior-valued angular Hilbert restriction by physical form grade

Use the actual round Haar angular measure of CP53 and the actual
exterior-basis coefficient polynomials of CP54. The grade-p
Hilbert space is the finite Hilbert sum of scalar L² factors over
the genuine exterior p-subsets, with their orthonormal coframe
pairing. Restriction has unit-radius invariance, preserves all
coefficient values, is injective on homogeneous grade-p forms,
and grade-p polynomials have dense range in this actual Hilbert
space. This establishes the genuine Hilbert space independently
of the subsequent angular spectral decomposition. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualHaarFormHilbertRestriction
open D4FluxAmbientFormOscillator (Axis End degree compose_apply)
open D4FluxActualAmbientExteriorForms (P A Form actual left right xP_apply pP_apply left_tmul right_tmul)
open D4FluxActualAmbientHodgeStar (S exbasis)
open D4FluxActualAmbientFormEvaluation (evaluate coeff coeff_tmul coeff_eval restriction_injective)
open D4FluxActualAmbientHodgeDeRham (degree_right)
open D4FluxActualExteriorGradeParity (numberA number_basis)
open D4FluxAmbientDualRadialOscillator (radiusSquare)
open D4FluxRealSpherePolynomialDensity (evalPoly eval_apply)
open D4FluxRealSphereAngularMeasure (HilbScalar embed embed_inj embed_dense)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere complexify complex_unit)
open MvPolynomial TensorProduct
open scoped TensorProduct InnerProductSpace
abbrev Grade (p:ℕ):=Set.powersetCard Axis p
abbrev H (p:ℕ):=PiLp 2 (fun _:Grade p=>HilbScalar)
def coordinates (p:ℕ):H p≃ₗ[ℂ] (Grade p→HilbScalar):=
  (PiLp.continuousLinearEquiv 2 ℂ _).toLinearEquiv
def scalarRestrict:P→ₗ[ℂ] HilbScalar:=embed.toLinearMap.comp evalPoly.toLinearMap
def restrict (p:ℕ):Form→ₗ[ℂ] H p:=
  (coordinates p).symm.toLinearMap.comp (LinearMap.pi fun s=>scalarRestrict.comp (coeff s.1))
theorem restrict_coordinate (p:ℕ) (T:Form) (s:Grade p):
    coordinates p (restrict p T) s=embed (evalPoly (coeff s.1 T)):=rfl
theorem coeff_left (F:End P) (s:S) (T:Form):coeff s (left F T)=F (coeff s T):=by
  induction T using TensorProduct.induction_on with
  | zero=>simp
  | tmul p a=>simp [left_tmul,coeff_tmul,map_smul]
  | add u v hu hv=>simp [map_add,hu,hv]
theorem coeff_coordinate (i:Axis) (s:S) (T:Form):
    coeff s (actual.x i T)=X i*coeff s T:=by
  rw [show actual.x i=D4FluxActualAmbientExteriorForms.left (D4FluxActualAmbientExteriorForms.xP i) from rfl,
    coeff_left,xP_apply]
theorem coeff_derivative (i:Axis) (s:S) (T:Form):
    coeff s (actual.p i T)=pderiv i (coeff s T):=by
  rw [show actual.p i=D4FluxActualAmbientExteriorForms.left (D4FluxActualAmbientExteriorForms.pP i) from rfl,
    coeff_left,pP_apply]
theorem coeff_radius (s:S) (T:Form):
    coeff s (radiusSquare actual T)=(∑i:Axis,X i*X i)*coeff s T:=by
  simp only [radiusSquare,compose_apply,map_sum,coeff_coordinate,Finset.sum_mul,mul_assoc]
theorem restrict_radius (p:ℕ) (T:Form):restrict p (radiusSquare actual T)=restrict p T:=by
  apply (coordinates p).injective
  funext s
  rw [restrict_coordinate,restrict_coordinate,coeff_radius]
  apply congrArg embed
  ext n
  change evalPoly ((∑i:Axis,X i*X i)*coeff s.1 T) n=evalPoly (coeff s.1 T) n
  rw [eval_apply,eval_apply,map_mul,map_sum]
  have E:(∑i:Axis,eval (complexify n.1) (X i*X i))=1:=by
    calc
      _=∑i:Axis,(complexify n.1 i)^2:=by
        apply Finset.sum_congr rfl
        intro i _
        rw [map_mul,eval_X,pow_two]
      _=1:=complex_unit n
  rw [E,one_mul]

theorem ext_number_coeff (s:S) (a:A):exbasis.repr (numberA a) s=(s.card:ℂ)*exbasis.repr a s:=by
  have E:(exbasis.coord s).comp numberA=(s.card:ℂ) • exbasis.coord s:=by
    apply exbasis.ext
    intro t
    simp only [LinearMap.comp_apply,LinearMap.smul_apply,number_basis,map_smul,Module.Basis.coord_apply,
      Module.Basis.repr_self,Finsupp.single_apply,smul_eq_mul]
    split_ifs with h
    · subst t;rfl
    · simp
  exact DFunLike.congr_fun E a
theorem coeff_degree (s:S) (T:Form):coeff s (degree actual T)=(s.card:ℂ) • coeff s T:=by
  rw [degree_right]
  induction T using TensorProduct.induction_on with
  | zero=>simp
  | tmul p a=>simp [right_tmul,coeff_tmul,ext_number_coeff,smul_smul]
  | add u v hu hv=>simp [map_add,hu,hv,smul_add]
theorem wrong_coeff_zero {p:ℕ} {T:Form} (h:degree actual T=(p:ℂ) • T) {s:S} (hs:s.card≠p):
    coeff s T=0:=by
  have E:=congrArg (coeff s) h
  rw [coeff_degree,map_smul] at E
  have Q:((s.card:ℂ)-(p:ℂ)) • coeff s T=0:=by
    calc
      _=(s.card:ℂ) • coeff s T-(p:ℂ) • coeff s T:=sub_smul _ _ _
      _=0:=by rw [E,sub_self]
  exact (smul_eq_zero.mp Q).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hs))

theorem restrict_injective_hom (n p:ℕ) {T U:Form}
    (heT:D4FluxAmbientFormOscillator.euler actual T=(n:ℂ) • T)
    (heU:D4FluxAmbientFormOscillator.euler actual U=(n:ℂ) • U)
    (hdT:degree actual T=(p:ℂ) • T) (hdU:degree actual U=(p:ℂ) • U)
    (hEq:restrict p T=restrict p U):T=U:=by
  apply restriction_injective n heT heU
  intro x
  apply exbasis.repr.injective
  ext s
  rw [coeff_eval,coeff_eval]
  by_cases hs:s.card=p
  · have E:=congrArg (fun T:H p=>coordinates p T ⟨s,hs⟩) hEq
    have K:=embed_inj (by simpa only [restrict_coordinate] using E)
    simpa only [eval_apply] using congrArg (fun f:C(Sphere,ℂ)=>f x) K
  · rw [wrong_coeff_zero hdT hs,wrong_coeff_zero hdU hs]

def build (p:ℕ) (f:Grade p→P):Form:=∑s:Grade p,f s⊗ₜ[ℂ]exbasis s.1
theorem build_coeff (p:ℕ) (f:Grade p→P) (s:Grade p):coeff s.1 (build p f)=f s:=by
  simp only [build,map_sum,coeff_tmul,Module.Basis.repr_self,Finsupp.single_apply]
  rw [Finset.sum_eq_single s]
  · simp
  · intro t _ h
    have H:t.1≠s.1:=fun E=>h (Subtype.ext E)
    simp [Ne.symm H]
  · simp
theorem build_grade (p:ℕ) (f:Grade p→P):degree actual (build p f)=(p:ℂ) • build p f:=by
  simp only [build,map_sum,degree_right,right_tmul,number_basis,Set.powersetCard.card_eq,
    TensorProduct.tmul_smul,Finset.smul_sum]
theorem polynomial_restriction_dense (p:ℕ):DenseRange (fun f:Grade p→P=>restrict p (build p f)):=by
  let E:=PiLp.continuousLinearEquiv 2 ℂ (fun _:Grade p=>HilbScalar)
  have Hs:DenseRange (fun f:P=>embed (evalPoly f)):=
    embed_dense.comp D4FluxRealSpherePolynomialDensity.dense_eval embed.continuous
  have H:DenseRange (Pi.map fun _:Grade p=>(fun f:P=>embed (evalPoly f))):=
    DenseRange.piMap (fun _=>Hs)
  have K:=E.symm.surjective.denseRange.comp H E.symm.continuous
  have Eq:(fun f:Grade p→P=>restrict p (build p f))=fun f=>E.symm (fun s=>embed (evalPoly (f s))):=by
    funext f
    apply (coordinates p).injective
    funext s
    rw [restrict_coordinate,build_coeff]
    rfl
  rw [Eq]
  exact K
end D4FluxActualHaarFormHilbertRestriction
#print axioms AdS4CFT3.D4FluxActualHaarFormHilbertRestriction.restrict_radius
#print axioms AdS4CFT3.D4FluxActualHaarFormHilbertRestriction.restrict_injective_hom
#print axioms AdS4CFT3.D4FluxActualHaarFormHilbertRestriction.polynomial_restriction_dense
