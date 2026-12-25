import AdS4CFT3.M2FramedKMS
/-! # Free ordered test algebra and the kinematic color representation condition -/
namespace AdS4CFT3.M2ColorTestAlgebra
noncomputable section
open Finset MeasureTheory MvPolynomial Real M2GasLoopAlgebra M2GasLoopIBP M2GasLoopIntegral M2GasCenterShift M2FramingWick M2CentralWard M2GaugeDiagonal M2FramedKMS
open M2FramingWick.Letter
open scoped BigOperators
variable {n:ℕ}
abbrev E (n:ℕ):=MonoidAlgebra ℝ (FreeMonoid (Letter n))
abbrev End (n:ℕ):=Module.End ℝ (A n)
def op (a:Letter n):End n where
  toFun:=L a
  map_add':=L_add _
  map_smul' r u:=by
    rw [show r • u=up (C r)*u by simp [up,Algebra.smul_def,algebraMap_eq],L_scale]
    simp [up,Algebra.smul_def,algebraMap_eq]
def rep:E n→ₐ[ℝ] End n:=MonoidAlgebra.lift ℝ (End n) _ (FreeMonoid.lift op)
def readout:End n→ₗ[ℝ]Pol n:=down.toLinearMap.comp ((LinearMap.applyₗ : A n→ₗ[ℝ](End n→ₗ[ℝ]A n)) 1)
def val:E n→ₗ[ℝ] Pol n:=readout.comp rep.toLinearMap
def mon (w:List (Letter n)):E n:=MonoidAlgebra.of ℝ _ (FreeMonoid.ofList w)
def gen (a:Letter n):E n:=mon [a]
lemma mon_app (l r:List (Letter n)):mon (l++r)=mon l*mon r:=(MonoidAlgebra.of ℝ (FreeMonoid (Letter n))).map_mul _ _
lemma mon_cons (a:Letter n)(w:List (Letter n)):mon (a::w)=gen a*mon w:=mon_app [a] w
lemma rep_mon (w:List (Letter n))(u:A n):rep (mon w) u=act w u:=by
  simp only [rep,mon,MonoidAlgebra.lift_of,FreeMonoid.lift_apply,FreeMonoid.ofList_toList]
  induction w with
  | nil=>rfl
  | cons a w ih=>change op a (((w.map op).prod) u)=_;rw [ih];rfl
lemma val_mon (w:List (Letter n)):val (mon w)=W w:=by
  change down (rep (mon w) 1)=_;rw [rep_mon];have h:act w 1=symbol w:=by simpa [symbol] using (symbol_act w []).symm
  rw [h];rfl
def mu (i j:Fin n):E n:=(∑k:Fin n,(gen (adj i k false)*gen (adj k j true)-gen (adj k j false)*gen (adj i k true)))+gen (I j)*gen (J i)
lemma pre (a b:Letter n)(w:List (Letter n)):gen a*gen b*mon w=mon (a::b::w):=by rw [mul_assoc,←mon_cons,←mon_cons]
lemma post (a b:Letter n)(w:List (Letter n)):mon w*(gen a*gen b)=mon (w++[a,b]):=by rw [mon_app,mon_cons];rfl
lemma left_mon (i j:Fin n)(w:List (Letter n)):val (mu i j*mon w)=muW i j w:=by
  simp only [mu,add_mul,Finset.sum_mul,sub_mul,pre,map_add,map_sum,map_sub,val_mon,muW]
lemma right_mon (i j:Fin n)(w:List (Letter n)):val (mon w*mu i j)=muR i j w:=by
  simp only [mu,mul_add,Finset.mul_sum,mul_sub,post,map_add,map_sum,map_sub,val_mon,muR]
theorem diagonal (i:Fin n)(B:E n):val (mu i i*B)=diagonalP i*val B-shift i (val B):=by
  induction B using MonoidAlgebra.induction_on with
  | of w=>change val (mu i i*mon w.toList)=diagonalP i*val (mon w.toList)-shift i (val (mon w.toList));rw [left_mon,diag_word,val_mon]
  | add B C h k=>simp only [mul_add,map_add,h,k];ring
  | smul c B h=>rw [mul_smul_comm,map_smul,h,map_smul,Derivation.map_smul];simp [Algebra.smul_def,algebraMap_eq];ring
theorem kms (z:Cfg n)(i j:Fin n)(B:E n):atPoint z (val (B*mu i j))=
    exp (-(2*(z i-z j)))*atPoint z (val (mu i j*B)):=by
  induction B using MonoidAlgebra.induction_on with
  | of w=>change atPoint z (val (mon w.toList*mu i j))=_;rw [right_mon];change _= _*atPoint z (val (mu i j*mon w.toList));rw [left_mon,matrix_kms]
  | add B C h k=>simp only [add_mul,mul_add,map_add,h,k]
  | smul c B h=>simp only [smul_mul_assoc,mul_smul_comm,map_smul,smul_eq_mul,h];ring
/-- Equivariance is an independent *operator commutator* condition, before any trace,
integration or quotient. It expresses the contragredient convention of (2.4). -/
def Cov (B:Fin n→Fin n→E n):Prop:=∀i j k l,rep (mu i j*B k l-B k l*mu i j)=
    (2:ℝ) • ((if i=l then rep (B k j) else 0)-(if j=k then rep (B i l) else 0))
lemma root_test {B:Fin n→Fin n→E n}(h:Cov B)(i j:Fin n):
    val (mu i j*B j i)-val (B j i*mu i j)= -(2:ℝ) • (val (B i i)-val (B j j)):=by
  have t:=congrArg readout (h i j j i)
  simp only [if_pos rfl,map_sub,map_smul] at t
  change val (mu i j*B j i)-val (B j i*mu i j)=(2:ℝ) • (val (B j j)-val (B i i)) at t
  rw [t];module
#print axioms diagonal
#print axioms kms
end
end AdS4CFT3.M2ColorTestAlgebra
