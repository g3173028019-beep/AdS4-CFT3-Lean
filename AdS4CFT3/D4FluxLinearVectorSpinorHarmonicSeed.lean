import AdS4CFT3.D4FluxRaritaTransverseJet

/-! # Global degree-one seed for a transverse vector-spinor harmonic on S⁷

An ambient gamma-traceless spinor-valued **two-form** T_AB yields
ψ_A(n)=T_AB n^B. Skewness forces tangency for all n; contraction of
the first index of T with Clifford matrices gives the actual gamma
trace of the field, and skewness kills the flat divergence. The
ambient directional jet is computed directly. These are the global
linear ansatz and its constraints, not yet a claim about its intrinsic
sphere Dirac eigenvalue. The complex coordinates restrict to real
unit normals in the round eight-dimensional embedding. -/
noncomputable section
namespace AdS4CFT3.D4FluxLinearVectorSpinorHarmonicSeed
abbrev Axis:=Fin 8
variable {S:Type*} [AddCommGroup S] [Module ℂ S]
abbrev TwoForm (S:Type*):=Axis→Axis→S
def field (T:TwoForm S) (n:Axis→ℂ) (a:Axis):S:=∑b,n b • T a b
def antisymmetric (T:TwoForm S):Prop:=∀a b,T a b= -T b a
theorem exact_jet (T:TwoForm S) (n v:Axis→ℂ) (a:Axis) (t:ℂ):
    field T (n+t • v) a=field T n a+t • field T v a :=by
  simp [field,Pi.smul_apply,smul_eq_mul,add_smul,smul_smul,Finset.sum_add_distrib,Finset.smul_sum]
theorem tangent (T:TwoForm S) (H:antisymmetric T) (n:Axis→ℂ):
    (∑a,n a • field T n a)=0 :=by
  simp only [field,Finset.smul_sum,smul_smul]
  let z:=∑a:Axis,∑b:Axis,(n a*n b) • T a b
  have E:z= -z:=by
    calc z=(∑a:Axis,∑b:Axis,(n b*n a) • T b a):=Finset.sum_comm
         _= -z:=by
            dsimp only [z];simp only [←Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl;intro a _;apply Finset.sum_congr rfl;intro b _
            rw [H b a,smul_neg,mul_comm (n b) (n a)]
  have D:(2:ℂ) • z=0:=by rw [show (2:ℂ)=1+1 by norm_num,add_smul,one_smul];exact eq_neg_iff_add_eq_zero.mp E
  exact (smul_eq_zero.mp D).resolve_left (by norm_num)
theorem diagonal (T:TwoForm S) (H:antisymmetric T) (a:Axis):T a a=0:=by
  have D:(2:ℂ) • T a a=0:=by
    rw [show (2:ℂ)=1+1 by norm_num,add_smul,one_smul];exact eq_neg_iff_add_eq_zero.mp (H a a)
  exact (smul_eq_zero.mp D).resolve_left (by norm_num)
theorem flat_divergence (T:TwoForm S) (H:antisymmetric T):(∑a:Axis,T a a)=0:=by simp [diagonal T H]
theorem trace (T:TwoForm S) (G:Axis→S→ₗ[ℂ] S) (H:∀b,∑a:Axis,G a (T a b)=0) (n:Axis→ℂ):
    (∑a:Axis,G a (field T n a))=0:=by
  simp only [field,map_sum,map_smul];rw [Finset.sum_comm];simp only [←Finset.smul_sum,H,smul_zero,Finset.sum_const_zero]
end AdS4CFT3.D4FluxLinearVectorSpinorHarmonicSeed
#print axioms AdS4CFT3.D4FluxLinearVectorSpinorHarmonicSeed.tangent
