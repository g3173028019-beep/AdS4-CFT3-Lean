import AdS4CFT3.KetTensor
import AdS4CFT3.UnitaryBPS
/-! The actual graded tensor coproduct on positive finite-ket domains.
Different constituent odd operators anticommute because the second is
twisted by the physical first-factor fermion parity. -/
noncomputable section
namespace AdS4CFT3.GradedKetModel
open SingletonKets KetTensor Module Orthosymplectic GravitinoClifford
set_option backward.isDefEq.respectTransparency false
abbrev Op (I:Type*) := Module.End ℂ (Ket I)
structure Model (ι I:Type*) [Fintype ι] [DecidableEq ι] [DecidableEq I] where
  even : (Internal ι×RMat)→ₗ[ℝ]Op I
  odd : Odd ι→ₗ[ℝ]Op I
  parity : Op I
  involution : parity*parity=1
  parity_sym : Adj parity parity
  parity_odd : ∀ Q,parity*odd Q= -(odd Q*parity)
  sym : ∀ Q,Adj (odd Q) (odd Q)
  square : ∀ Q,even (ri Q Q,ad Q Q)=(2:ℝ) • (odd Q*odd Q)

variable {ι I J:Type*} [Fintype ι] [DecidableEq ι] [DecidableEq I] [DecidableEq J]

theorem real_op (c:ℝ) (x:Op I) : c • x=(c:ℂ) • x := by
  apply LinearMap.ext;intro u;apply Finsupp.ext;intro i;exact (Complex.coe_smul c (x u i)).symm
private theorem rl (c:ℝ) (X:Op I) (Y:Op J) : both (c • X) Y=c • both X Y := by rw [real_op,smul_l,real_op]
private theorem rr (c:ℝ) (X:Op I) (Y:Op J) : both X (c • Y)=c • both X Y := by rw [real_op,smul_r,real_op]
private theorem fneg {K:Type*} (v:Ket K) : -v=(-1:ℂ) • v := by apply Finsupp.ext;intro i;change -(v i)=(-1:ℂ)*(v i);ring
private theorem nl (X:Op I) (Y:Op J) : both (-X) Y= -both X Y := by
  apply ext_pure;intro x y;change both (-X) Y (pure x y)= -(both X Y (pure x y))
  rw [both_pure,both_pure];change pure (-(X x)) (Y y)= -pure (X x) (Y y);rw [fneg (X x),pure_smul_l,←fneg]
private theorem nr (X:Op I) (Y:Op J) : both X (-Y)= -both X Y := by
  apply ext_pure;intro x y;change both X (-Y) (pure x y)= -(both X Y (pure x y))
  rw [both_pure,both_pure];change pure (X x) (-(Y y))= -pure (X x) (Y y);rw [fneg (Y y),pure_smul_r,←fneg]

def even (A:Model ι I) (B:Model ι J) : (Internal ι×RMat)→ₗ[ℝ]Op (I×J) where
  toFun X:=both (A.even X) 1+both 1 (B.even X)
  map_add' X Y:=by simp only [map_add,add_l,add_r];abel
  map_smul' c X:=by rw [map_smul,map_smul,rl,rr,smul_add];rfl

def odd (A:Model ι I) (B:Model ι J) : Odd ι→ₗ[ℝ]Op (I×J) where
  toFun Q:=both (A.odd Q) 1 + both A.parity (B.odd Q)
  map_add' X Y:=by simp only [map_add,add_l,add_r];abel
  map_smul' c X:=by rw [map_smul,map_smul,rl,rr,smul_add];rfl

private theorem square_sum (R:Type*) [Ring R] (u v:R) (h:u*v= -(v*u)) :
    (u+v)*(u+v)=u*u+v*v := by rw [add_mul,mul_add,mul_add,h];abel

theorem tensor_square (A:Model ι I) (B:Model ι J) (Q:Odd ι) :
    even A B (ri Q Q,ad Q Q)=(2:ℝ) • (odd A B Q*odd A B Q) := by
  let x:=A.odd Q;let y:=B.odd Q;let g:=A.parity
  have ha : g*x= -(x*g):=A.parity_odd Q
  have hc : both x (1:Op J)*both g y= -(both g y*both x 1) := by
    rw [both_mul,both_mul,one_mul,mul_one,ha,nl];exact (@neg_neg (Op (I×J)) _ _).symm
  change both (A.even _) 1+both 1 (B.even _)=(2:ℝ) • ((both x 1+both g y)*(both x 1+both g y))
  rw [A.square,B.square,rl,rr,square_sum (Op (I×J)) _ _ hc,both_mul,both_mul,one_mul,show g*g=1 from A.involution,smul_add]
  
private theorem tensor_parity (A:Model ι I) (B:Model ι J) (Q:Odd ι) :
    both A.parity B.parity*odd A B Q= -(odd A B Q*both A.parity B.parity) := by
  change _*(both (A.odd Q) 1+both A.parity (B.odd Q))= -((both (A.odd Q) 1+both A.parity (B.odd Q))*_)
  rw [mul_add,add_mul,both_mul,both_mul,both_mul,both_mul,mul_one,one_mul,A.parity_odd,B.parity_odd,nl,nr];exact (@neg_add (Op (I×J)) _ _ _).symm

private theorem adj_sum {U W X Y:Op I} (hu:Adj U W) (hx:Adj X Y) : Adj (U+X) (W+Y) := by
  intro x y;change pair (U x+X x) y=pair x (W y+Y y);rw [pair_add_left,pair_add_right,hu,hx]

def product (A:Model ι I) (B:Model ι J) : Model ι (I×J) where
  even:=even A B
  odd:=odd A B
  parity:=both A.parity B.parity
  involution:=by rw [both_mul,A.involution,B.involution,both_one]
  parity_sym:=adj A.parity_sym B.parity_sym
  parity_odd:=tensor_parity A B
  sym:=fun Q=>adj_sum (adj (A.sym Q) (show Adj (1:Op J) 1 from fun _ _=>rfl)) (adj A.parity_sym (B.sym Q))
  square:=tensor_square A B

end AdS4CFT3.GradedKetModel
#print axioms AdS4CFT3.GradedKetModel.product
