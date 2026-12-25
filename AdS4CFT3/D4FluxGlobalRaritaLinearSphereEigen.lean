import AdS4CFT3.D4FluxAmbientSphereCliffordSplit

/-! # Intrinsic spherical Dirac operator on the linear transverse seed

For a gamma-traceless constant ambient skew two-form T, W(n)_a=T_ab n_b.
The spherical covariant derivative of W along P e_i uses two distinct
connections: (1) project the ambient vector derivative, producing
T_ai−n_i W_a+n_a W_i, and (2) add the spin connection
½γ(n)γ(Pe_i)W_a. The intrinsic (unprojected) Dirac operator then gives
exactly −(1+7/2)W. Its intrinsic divergence and Clifford trace vanish.
This derives the actual first nonconstant transverse eigenvalue, not a
lookup from the round spectrum. Working in the redundant projected
ambient frame is valid since Σ_i (Pe_i)⊗(Pe_i)=P. -/

noncomputable section
namespace AdS4CFT3.D4FluxGlobalRaritaLinearSphereEigen
open D4FluxAmbientSphereCliffordSplit
variable {S:Type*} [AddCommGroup S] [Module ℂ S]
abbrev TwoForm (S:Type*):=Axis→Axis→S
def W (T:TwoForm S) (n:X) (a:Axis):S:=∑ b,n b • T a b
def skew (T:TwoForm S):Prop:=∀a b,T a b= -T b a
def columnTrace (G:Gamma S) (T:TwoForm S):Prop:=∀ b,∑a,G a (T a b)=0

theorem W_tangent (T:TwoForm S) (hT:skew T) (n:X):
    (∑a,n a • W T n a)=0:=by
  simp only [W,Finset.smul_sum,smul_smul]
  let z:=∑a:Axis,∑b:Axis,(n a*n b) • T a b
  have E:z= -z:=by
    calc z=(∑a:Axis,∑b:Axis,(n b*n a) • T b a):=Finset.sum_comm
         _= -z:=by
            dsimp only [z];simp only [←Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl;intro a _;apply Finset.sum_congr rfl;intro b _
            rw [hT b a,smul_neg,mul_comm (n b) (n a)]
  have D:(2:ℂ) • z=0:=by rw [two_smul];exact eq_neg_iff_add_eq_zero.mp E
  exact (smul_eq_zero.mp D).resolve_left (by norm_num)
theorem ambient_gamma_trace (G:Gamma S) (T:TwoForm S) (hC:columnTrace G T) (n:X):
    (∑a,G a (W T n a))=0:=by
  unfold columnTrace at hC
  simp only [W,map_sum,map_smul]
  rw [Finset.sum_comm]
  simp only [←Finset.smul_sum,hC,smul_zero,Finset.sum_const_zero]
theorem rowTrace (G:Gamma S) (T:TwoForm S) (hT:skew T) (hC:columnTrace G T) (a:Axis):
    (∑i,G i (T a i))=0:=by
  unfold columnTrace at hC
  have E:(∑i,G i (T a i))= -(∑i,G i (T i a)):=by
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl;intro i _
    rw [hT a i,map_neg]
  rw [E,hC a,neg_zero]
theorem W_diagonal (T:TwoForm S) (hT:skew T) (i:Axis):T i i=0:=by
  have H:(2:ℂ) • T i i=0:=by rw [two_smul];exact eq_neg_iff_add_eq_zero.mp (hT i i)
  exact (smul_eq_zero.mp H).resolve_left (by norm_num)
theorem projected_trace (G:Gamma S) (T:TwoForm S) (hT:skew T)
    (hC:columnTrace G T) (n:X):
    (∑i,tangent G n i (W T n i))=0:=by
  simp only [tangent_apply,Finset.sum_sub_distrib,ambient_gamma_trace G T hC,zero_sub]
  have H:(∑i,n i • normal G n (W T n i))=normal G n (∑i,n i • W T n i):=by
    simp [map_sum,map_smul]
  rw [H,W_tangent T hT,map_zero,neg_zero]
theorem intrinsic_trace (G:Gamma S) (T:TwoForm S) (hT:skew T)
    (hC:columnTrace G T) (n:X):
    (∑i,intrinsic G n i (W T n i))=0:=by
  simp only [intrinsic_apply,←map_sum,projected_trace G T hT hC,map_zero]

def vectorJet (T:TwoForm S) (n:X) (i a:Axis):S:=
  T a i-n i • W T n a+n a • W T n i
def sphereJet (G:Gamma S) (T:TwoForm S) (n:X) (i a:Axis):S:=
  vectorJet T n i a+(1/2:ℂ) • intrinsic G n i (W T n a)
def sphereD (G:Gamma S) (T:TwoForm S) (n:X) (a:Axis):S:=
  ∑i,intrinsic G n i (sphereJet G T n i a)
def sphereDiv (G:Gamma S) (T:TwoForm S) (n:X):S:=
  ∑i,sphereJet G T n i i

theorem original_vector_connection (T:TwoForm S) (hT:skew T) (n:X)
    (hn:unit n) (i a:Axis):
    vectorJet T n i a=(T a i-n i • W T n a)-
      n a • (∑b,n b • (T b i-n i • W T n b)):=by
  have H:(∑b,n b • T b i)= -W T n i:=by
    simp_rw [hT _ i,smul_neg,Finset.sum_neg_distrib,W]
  simp only [vectorJet,smul_sub,Finset.sum_sub_distrib,H]
  have Z:(∑b,n b • (n i • W T n b))=(n i) • (∑b,n b • W T n b):=by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl;intro b _;rw [smul_comm]
  rw [Z,W_tangent T hT]
  simp
theorem vectorDirac (G:Gamma S) (H:full G) (T:TwoForm S)
    (hT:skew T) (hC:columnTrace G T) (n:X) (hn:unit n) (a:Axis):
    (∑i,intrinsic G n i (vectorJet T n i a))= -W T n a:=by
  have first:(∑i,tangent G n i (T a i))= -normal G n (W T n a):=by
    simp only [tangent_apply,Finset.sum_sub_distrib,rowTrace G T hT hC,zero_sub]
    congr 1
    simp [W,map_sum,map_smul]
  simp only [intrinsic_apply,←map_sum,vectorJet,map_add,map_sub,map_smul,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,first,tangent_weighted G n hn,←Finset.smul_sum,
    projected_trace G T hT hC,smul_zero,sub_zero,add_zero,map_neg,normal_square G H n hn]
  simp only [←map_smul,←map_sum,tangent_weighted G n hn,map_zero,smul_zero,sub_zero,add_zero]
  simp only [map_smul,tangent_weighted G n hn,map_zero,sub_zero]
theorem transverse (G:Gamma S) (T:TwoForm S) (hT:skew T)
    (hC:columnTrace G T) (n:X):
    sphereDiv G T n=0:=by
  simp [sphereDiv,sphereJet,vectorJet,W_diagonal T hT,Finset.sum_add_distrib,
    ←Finset.smul_sum,intrinsic_trace G T hT hC]
theorem actual_eigen (G:Gamma S) (H:full G) (T:TwoForm S)
    (hT:skew T) (hC:columnTrace G T) (n:X) (hn:unit n) (a:Axis):
    sphereD G T n a=(-9/2:ℂ) • W T n a:=by
  simp only [sphereD,sphereJet,map_add,map_smul,Finset.sum_add_distrib,
    ←Finset.smul_sum,vectorDirac G H T hT hC n hn,
    intrinsic_clifford_trace G H n hn]
  module
theorem genuine_TT (G:Gamma S) (H:full G) (T:TwoForm S)
    (hT:skew T) (hC:columnTrace G T) (n:X) (hn:unit n):
    (∑i,n i • W T n i)=0 ∧(∑i,intrinsic G n i (W T n i))=0 ∧
    sphereDiv G T n=0 ∧∀a,sphereD G T n a=(-9/2:ℂ) • W T n a:=
  ⟨W_tangent T hT n,intrinsic_trace G T hT hC n,transverse G T hT hC n,
    actual_eigen G H T hT hC n hn⟩
end AdS4CFT3.D4FluxGlobalRaritaLinearSphereEigen
#print axioms AdS4CFT3.D4FluxGlobalRaritaLinearSphereEigen.genuine_TT
