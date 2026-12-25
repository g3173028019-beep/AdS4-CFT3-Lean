import AdS4CFT3.D4FluxRaritaHopfNullClifford

/-! # Exact invertible Cartesian/Hopf basis transform

The unnormalized complex vectors e_(2r)±i e_(2r+1) have Hermitian
norm squared two. Their inverse coordinate matrix is U†/2.
This finite lemma lets the charge-refined null-basis contraction
map back to actual ambient Cartesian two-form coefficients and
hence to the spherical differential fields. -/
noncomputable section
namespace AdS4CFT3.D4FluxRaritaHopfBasisTransform
open D4FluxChiralRaritaTwoFormRank (Axis)
open D4FluxRaritaHopfNullClifford (even odd vectorWeight)
def realEntry (a i:Axis):ℤ:=if a=even i then 1 else 0
def imagEntry (a i:Axis):ℤ:=if a=odd i then vectorWeight i else 0
def U (a i:Axis):ℂ:=(realEntry a i:ℂ)+(imagEntry a i:ℂ)*Complex.I
def V (i a:Axis):ℂ:=((realEntry a i:ℂ)-(imagEntry a i:ℂ)*Complex.I)/2
theorem finite_real:∀(i j:Axis),
    (∑a:Axis,(realEntry a i*realEntry a j+imagEntry a i*imagEntry a j))=
      if i=j then 2 else 0:=by decide
theorem finite_imag:∀(i j:Axis),
    (∑a:Axis,(realEntry a i*imagEntry a j-imagEntry a i*realEntry a j))=0:=by decide
theorem entry_product (i j a:Axis):
    V i a*U a j=(1/2:ℂ)*(
      ((realEntry a i*realEntry a j+imagEntry a i*imagEntry a j:ℤ):ℂ)+
      ((realEntry a i*imagEntry a j-imagEntry a i*realEntry a j:ℤ):ℂ)*Complex.I):=by
  unfold U V
  push_cast
  ring_nf
  simp [Complex.I_sq]
  ring
theorem inverse (i j:Axis):(∑a,V i a*U a j)=if i=j then 1 else 0:=by
  simp only [entry_product,←Finset.mul_sum]
  rw [Finset.sum_add_distrib,←Finset.sum_mul,←Int.cast_sum,←Int.cast_sum,finite_real,finite_imag]
  by_cases h:i=j <;>simp [h]

variable {E:Type*} [AddCommGroup E] [Module ℂ E]
def toCart (x:Axis→E) (a:Axis):E:=∑i,U a i • x i
def fromCart (x:Axis→E) (i:Axis):E:=∑a,V i a • x a
theorem inverse_vector (x:Axis→E) (i:Axis):fromCart (toCart x) i=x i:=by
  simp only [fromCart,toCart,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp_rw [←Finset.sum_smul,inverse]
  simp [ite_smul]
theorem toCart_injective:Function.Injective (toCart : (Axis→E)→Axis→E):=by
  intro x y H
  funext i
  have h:=congrFun (congrArg fromCart H) i
  simpa only [inverse_vector] using h
def tensor (t:Axis→Axis→E) (a b:Axis):E:=
  ∑i,U a i • (∑j,U b j • t i j)
theorem tensor_injective:Function.Injective (tensor:(Axis→Axis→E)→Axis→Axis→E):=by
  intro x y H
  have Q:∀b,toCart (fun i=>toCart (x i) b)=toCart (fun i=>toCart (y i) b):=by
    intro b
    funext a
    exact congrFun (congrFun H a) b
  funext i
  apply toCart_injective
  funext b
  exact congrFun (toCart_injective (Q b)) i
theorem tensor_skew (t:Axis→Axis→E) (h:∀i j,t i j= -t j i) (a b:Axis):
    tensor t a b= -tensor t b a:=by
  simp only [tensor,Finset.smul_sum,smul_smul,←Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _
  rw [h j i,smul_neg,mul_comm (U a j) (U b i)]
end AdS4CFT3.D4FluxRaritaHopfBasisTransform
#print axioms AdS4CFT3.D4FluxRaritaHopfBasisTransform.tensor_injective
