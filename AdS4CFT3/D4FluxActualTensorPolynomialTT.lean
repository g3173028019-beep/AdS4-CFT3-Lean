import AdS4CFT3.D4FluxActualHaarHarmonicOrthogonality
import AdS4CFT3.D4FluxActualHaarFormGradientAdjoint
import AdS4CFT3.D4FluxActualNullFormGradedShell

/-! # Actual symmetric transverse-traceless rank-two tensor polynomial calculus

Use genuine eight-variable complex polynomial coefficients for
the symmetric covariant two-tensor. Its normal contraction,
trace, divergence, and coefficient Laplacian are the actual
Cartesian operations. Harmonicity and normal tangency imply
the ambient divergence vanishes by the differentiated normal
identity. Constant tensor modes vanish by differentiating
normal tangency once; degree-one symmetric modes vanish by
the cyclic conflict between symmetry in the first two
indices and antisymmetry of the linear tensor in the first
and third indices. Thus true internal TT harmonic tensors
begin in degree two, independently of the standard SO(8)
spin-two tensor harmonic table. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorPolynomialTT
open D4FluxAmbientFormOscillator (Axis euler lap degree)
open D4FluxActualAmbientExteriorForms (P Form A actual left_tmul pP_apply xP_apply)
open D4FluxActualAmbientFormEvaluation (coeff coeff_tmul)
open D4FluxActualAmbientHodgeStar (S exbasis)
open D4FluxActualExteriorBasisCreation (basis_empty)
open D4FluxRaritaActualEulerHomogeneity (scalarEuler scalar_add homogeneous_iff negative_zero)
open D4FluxActualAmbientFormEvaluation (scalarEuler_smul)
open D4FluxAmbientFormGradeShift (euler_p)
open D4FluxActualNullFormGradedShell (euler_tmul)
open MvPolynomial
open scoped TensorProduct
abbrev Field:=Axis×Axis→P
abbrev VecField:=Axis→P

def scalarLap:P→ₗ[ℂ] P:=∑a:Axis,(pderiv a).toLinearMap.comp (pderiv a).toLinearMap
theorem scalarLap_apply (f:P):scalarLap f=∑a:Axis,pderiv a (pderiv a f):=by
  simp [scalarLap,LinearMap.sum_apply]
def scalarEmbed:P→ₗ[ℂ] Form where
  toFun f:=f⊗ₜ[ℂ](1:A)
  map_add' f g:=TensorProduct.add_tmul _ _ _
  map_smul' r f:=TensorProduct.smul_tmul' _ _ _
theorem scalarEmbed_apply (f:P):scalarEmbed f=f⊗ₜ[ℂ](1:A):=rfl
theorem scalarEmbed_coeff (f:P):coeff ∅ (scalarEmbed f)=f:=by
  rw [scalarEmbed_apply,coeff_tmul,←basis_empty,Module.Basis.repr_self_apply,if_pos rfl,one_smul]
theorem scalarEmbed_inj:Function.Injective scalarEmbed:=fun f g E=>by
  have K:=congrArg (coeff ∅) E
  rwa [scalarEmbed_coeff,scalarEmbed_coeff] at K
theorem scalarEmbed_euler (f:P):euler actual (scalarEmbed f)=scalarEmbed (scalarEuler f):=by
  simp only [scalarEmbed_apply,euler_tmul]
theorem scalarEmbed_lap (f:P):lap actual (scalarEmbed f)=scalarEmbed (scalarLap f):=by
  simp only [scalarEmbed_apply,lap,D4FluxAmbientFormOscillator.compose_apply,actual,left_tmul,pP_apply,
    scalarLap_apply,TensorProduct.sum_tmul]
theorem scalarEmbed_grade (f:P):degree actual (scalarEmbed f)=0:=by
  simp only [scalarEmbed_apply,D4FluxActualAmbientHodgeDeRham.degree_right,
    D4FluxActualAmbientExteriorForms.right_tmul,←basis_empty,
    D4FluxActualExteriorGradeParity.number_basis,Finset.card_empty,Nat.cast_zero,zero_smul,
    TensorProduct.tmul_zero]
theorem scalarEmbed_derivative (i:Axis) (f:P):actual.p i (scalarEmbed f)=scalarEmbed (pderiv i f):=by
  simp [scalarEmbed_apply,actual,left_tmul,pP_apply]
theorem scalarEuler_derivative (i:Axis) (f:P):scalarEuler (pderiv i f)=pderiv i (scalarEuler f)-pderiv i f:=by
  apply scalarEmbed_inj
  have E:=euler_p actual i (scalarEmbed f)
  rw [scalarEmbed_derivative,scalarEmbed_euler,scalarEmbed_euler,scalarEmbed_derivative,
    ←map_sub] at E
  exact E
theorem scalarEmbed_X (a:Axis) (f:P):actual.x a (scalarEmbed f)=scalarEmbed (X a*f):=by
  simp [scalarEmbed_apply,actual,left_tmul,xP_apply]
theorem scalarLap_X (i:Axis) (f:P):scalarLap (X i*f)=X i*scalarLap f+(2:ℂ) • pderiv i f:=by
  apply scalarEmbed_inj
  rw [←scalarEmbed_lap,←scalarEmbed_X,D4FluxAmbientFormOscillator.lap_x,scalarEmbed_lap,scalarEmbed_X,
    scalarEmbed_derivative,map_add,map_smul]
theorem scalarEuler_hom_derivative {n:ℕ} {f:P} (h:scalarEuler f=(n:ℂ) • f) (i:Axis):
    scalarEuler (pderiv i f)=((n:ℂ)-1) • pderiv i f:=by
  rw [scalarEuler_derivative,h,smul_eq_C_mul,pderiv_C_mul,←smul_eq_C_mul,sub_smul,one_smul]
theorem degree_zero_derivative {f:P} (h:scalarEuler f=0) (i:Axis):pderiv i f=0:=by
  apply negative_zero
  rw [scalarEuler_derivative,h,map_zero,zero_sub]
  module
theorem degree_one_second {f:P} (h:scalarEuler f=(1:ℂ) • f) (i j:Axis):
    pderiv i (pderiv j f)=0:=by
  apply degree_zero_derivative
  have E:=scalarEuler_hom_derivative (n:=1) (by simpa using h) j
  norm_num at E
  exact E

def normal (T:Field) (j:Axis):P:=∑i:Axis,X i*T (i,j)
def divergence (T:Field) (j:Axis):P:=∑i:Axis,pderiv i (T (i,j))
def traceField (T:Field):P:=∑i:Axis,T (i,i)
def symmetric (T:Field):Prop:=∀i j:Axis,T (i,j)=T (j,i)
def scalarHarmonic (n:ℕ) (f:P):Prop:=scalarEuler f=(n:ℂ) • f∧scalarLap f=0
def tensorHarmonic (n:ℕ) (T:Field):Prop:=∀i:Axis×Axis,scalarHarmonic n (T i)
def tensorTT (n:ℕ) (T:Field):Prop:=
  tensorHarmonic n T∧symmetric T∧traceField T=0∧∀j:Axis,normal T j=0
theorem scalarLap_normal (T:Field) (j:Axis):
    scalarLap (normal T j)=
      (∑i:Axis,X i*scalarLap (T (i,j)))+(2:ℂ) • divergence T j:=by
  simp only [normal,map_sum,scalarLap_X,Finset.sum_add_distrib,←Finset.smul_sum,divergence]
theorem normal_derivative (T:Field) (i j:Axis):
    pderiv i (normal T j)=T (i,j)+∑a:Axis,X a*pderiv i (T (a,j)):=by
  simp only [normal,map_sum,pderiv_mul,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i]
  · rw [pderiv_X_self,one_mul]
  · intro a _ h
    rw [pderiv_X_of_ne h,zero_mul]
  · simp
theorem harmonic_divergence {n:ℕ} {T:Field} (h:tensorHarmonic n T) (hn:∀j:Axis,normal T j=0):
    ∀j:Axis,divergence T j=0:=by
  intro j
  have E:=scalarLap_normal T j
  simp only [hn j,map_zero,fun i=> (h (i,j)).2,mul_zero,Finset.sum_const_zero,zero_add] at E
  exact (smul_eq_zero.mp E.symm).resolve_left (by norm_num)
theorem tt_normal_second {n:ℕ} {T:Field} (h:tensorTT n T) (i:Axis):∑j:Axis,X j*T (i,j)=0:=by
  rw [←h.2.2.2 i]
  apply Finset.sum_congr rfl
  intro j _
  rw [h.2.1 i j]
theorem tt_degree_zero {T:Field} (h:tensorTT 0 T):T=0:=by
  funext a
  rcases a with ⟨i,j⟩
  have H:=normal_derivative T i j
  rw [h.2.2.2 j,map_zero] at H
  have E:∀a:Axis,pderiv i (T (a,j))=0:=fun a=>degree_zero_derivative (by simpa using (h.1 (a,j)).1) i
  simp only [E,mul_zero,Finset.sum_const_zero,add_zero] at H
  exact H.symm
theorem tt_degree_one_swap {T:Field} (h:tensorTT 1 T) (i j k:Axis):
    pderiv k (T (i,j))= -pderiv i (T (k,j)):=by
  have E:=normal_derivative T i j
  rw [h.2.2.2 j,map_zero] at E
  have F:=congrArg (pderiv k) E
  rw [map_zero,map_add,map_sum] at F
  have H (a:Axis):pderiv k (X a*pderiv i (T (a,j)))=
      if a=k then pderiv i (T (k,j)) else 0:=by
    rw [pderiv_mul,degree_one_second (by simpa using (h.1 (a,j)).1) k i,mul_zero,add_zero,pderiv_X,Pi.single_apply]
    split_ifs with Q
    · subst a;simp
    · simp [Q]
  simp only [H,Finset.sum_ite_eq',Finset.mem_univ,if_true] at F
  exact eq_neg_iff_add_eq_zero.mpr F.symm
theorem tt_degree_one_derivative_zero {T:Field} (h:tensorTT 1 T) (i j k:Axis):
    pderiv k (T (i,j))=0:=by
  have C:pderiv k (T (i,j))= -pderiv k (T (i,j)):=by
    calc
      _=pderiv k (T (j,i)):=by rw [h.2.1 i j]
      _= -pderiv j (T (k,i)):=tt_degree_one_swap h j i k
      _= -pderiv j (T (i,k)):=by rw [h.2.1 k i]
      _=pderiv i (T (j,k)):=by rw [tt_degree_one_swap h i k j,neg_neg]
      _=pderiv i (T (k,j)):=by rw [h.2.1 j k]
      _=_:=tt_degree_one_swap h k j i
  have E:(2:ℂ) • pderiv k (T (i,j))=0:=by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp C
  exact (smul_eq_zero.mp E).resolve_left (by norm_num)
theorem tt_degree_one {T:Field} (h:tensorTT 1 T):T=0:=by
  funext a
  rcases a with ⟨i,j⟩
  have E:scalarEuler (T (i,j))=0:=by
    simp [scalarEuler,tt_degree_one_derivative_zero h]
  have C:scalarEuler (T (i,j))=T (i,j):=by simpa using (h.1 (i,j)).1
  rw [E] at C
  exact C.symm
end D4FluxActualTensorPolynomialTT
#print axioms AdS4CFT3.D4FluxActualTensorPolynomialTT.harmonic_divergence
#print axioms AdS4CFT3.D4FluxActualTensorPolynomialTT.tt_degree_one
