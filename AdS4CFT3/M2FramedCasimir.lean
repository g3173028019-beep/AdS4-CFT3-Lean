import AdS4CFT3.M2AdjointMoment
/-! # The one-framing quantum moment-map Casimir, with only a left endpoint Ward test
The constraint is deliberately not imposed as a two-sided relation on elementary oscillators. -/
namespace AdS4CFT3.M2FramedCasimir
noncomputable section
open Finset
open scoped BigOperators
variable {n:ℕ} {A:Type*} [Ring A] [Algebra ℝ A]
abbrev Idx (n:ℕ):=Fin n
def δ (i j:Idx n) (x:ℝ):ℝ:=if i=j then x else 0
structure Osc (n:ℕ) (A:Type*) [Ring A] [Algebra ℝ A] (h:ℝ) where
  I:Idx n→A
  J:Idx n→A
  JJ:∀i j,J i*J j=J j*J i
  JI:∀i j,J i*I j=I j*J i+(δ i j h) • (1:A)
variable {h:ℝ}
def Q (o:Osc n A h) (i j:Idx n):A:=o.I i*o.J j
def number (o:Osc n A h):A:=∑i,Q o i i
def cap (V:Idx n→Idx n→A):A:=∑i,∑j,V i j*V j i
lemma Q_expand (o:Osc n A h) (a b c d:Idx n):
    Q o a b*Q o c d=o.I a*o.I c*(o.J b*o.J d)+δ b c h • Q o a d:=by
  change o.I a*o.J b*(o.I c*o.J d)=_
  rw [mul_assoc,←mul_assoc (o.J b),o.JI,add_mul,mul_add,smul_mul_assoc,one_mul,mul_smul_comm]
  unfold Q;noncomm_ring
theorem frame_cap (o:Osc n A h):cap (Q o)=number o*number o+(((n:ℝ)-1)*h) • number o:=by
  have cp(i j:Idx n):Q o i j*Q o j i=o.I i*o.I j*(o.J i*o.J j)+h • Q o i i:=by rw [Q_expand,o.JJ j i,δ,if_pos rfl]
  have np(i j:Idx n):Q o i i*Q o j j=o.I i*o.I j*(o.J i*o.J j)+δ i j h • Q o i j:=Q_expand _ _ _ _ _
  have iden(i:Idx n):(∑j:Idx n,δ i j h • Q o i j)=h • Q o i i:=by
    rw [Finset.sum_eq_single i] <;>simp_all [δ,eq_comm]
  have num_sq:number o*number o= (∑i:Idx n,∑j:Idx n,o.I i*o.I j*(o.J i*o.J j))+h • number o:=by
    unfold number
    rw [Finset.sum_mul];simp_rw [Finset.mul_sum,np,Finset.sum_add_distrib,iden];rw [Finset.smul_sum]
  rw [num_sq,cap];simp only [cp,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  have co(i:Idx n):n • h • Q o i i=(n:ℝ) • h • Q o i i:=by rw [Nat.cast_smul_eq_nsmul]
  simp_rw [co,←Finset.smul_sum];change _+(n:ℝ) • h • number o=_
  module
/-- The trace acts only on leftmost constraint insertions. The adjoint entries commute
with the *independent* fundamental oscillators' bilinears, not with each other. -/
structure Ward (o:Osc n A h) (lam:ℝ) where
  adj:Idx n→Idx n→A
  trace:A→ₗ[ℝ]ℝ
  traceless:(∑i,adj i i)=0
  separate:∀i j k l,Commute (adj i j) (Q o k l)
  endpoint:∀i j (v:A),trace ((adj i j+Q o i j)*v)=δ i j lam*trace v
variable {o:Osc n A h} {lam:ℝ}
lemma number_test (w:Ward o lam) (v:A):w.trace (number o*v)=(n:ℝ)*lam*w.trace v:=by
  have hi (i:Idx n):w.trace (w.adj i i*v)+w.trace (Q o i i*v)=lam*w.trace v:=by
    simpa only [add_mul,map_add,δ,if_true] using w.endpoint i i v
  have hh:=congrArg (fun f:Idx n→ℝ=>∑i,f i) (funext hi)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  have zero:(∑i:Idx n,w.trace (w.adj i i*v))=0:=by rw [←map_sum,←Finset.sum_mul,w.traceless,zero_mul,map_zero]
  rw [zero,zero_add,←map_sum,←Finset.sum_mul] at hh
  change w.trace (number o*v)=_ at hh;rw [hh];ring
lemma diag_eval (w:Ward o lam) (V:Idx n→Idx n→A):
    (∑i:Idx n,∑j:Idx n,δ i j lam*w.trace (V j i))=lam*w.trace (∑i,V i i):=by
  have e (i:Idx n):(∑j:Idx n,δ i j lam*w.trace (V j i))=lam*w.trace (V i i):=by
    rw [Finset.sum_eq_single i] <;>simp_all [δ,eq_comm]
  simp_rw [e];rw [map_sum,Finset.mul_sum]
/-- The universal rank-n central-character Ward prediction, with exact normal ordering. -/
theorem quantum_prediction (w:Ward o lam):
    w.trace (cap w.adj)=(n:ℝ)*((n:ℝ)-1)*lam*(lam+h)*w.trace 1:=by
  have ep (i j:Idx n)(v:A):w.trace (w.adj i j*v)=δ i j lam*w.trace v-w.trace (Q o i j*v):=by
    have hh:=w.endpoint i j v;rw [add_mul,map_add] at hh;linarith
  have step (i j:Idx n):w.trace (w.adj i j*w.adj j i)=
      δ i j lam*w.trace (w.adj j i)-δ j i lam*w.trace (Q o i j)+w.trace (Q o j i*Q o i j):=by
    rw [ep i j,(w.separate j i i j).eq.symm,ep j i];ring
  have swap:(∑i:Idx n,∑j:Idx n,δ j i lam*w.trace (Q o i j))=lam*w.trace (number o):=by rw [Finset.sum_comm,diag_eval];rfl
  have trans:(∑i:Idx n,∑j:Idx n,w.trace (Q o j i*Q o i j))=w.trace (cap (Q o)):=by rw [Finset.sum_comm];simp [cap,map_sum]
  have en:=number_test w 1;rw [mul_one] at en
  calc w.trace (cap w.adj)= (∑i:Idx n,∑j:Idx n,δ i j lam*w.trace (w.adj j i))-
          (∑i:Idx n,∑j:Idx n,δ j i lam*w.trace (Q o i j))+(∑i:Idx n,∑j:Idx n,w.trace (Q o j i*Q o i j)):=by
            simp only [cap,map_sum,step,Finset.sum_add_distrib,Finset.sum_sub_distrib]
       _=_:=by rw [diag_eval,swap,trans,w.traceless,map_zero,frame_cap,map_add,map_smul,number_test,en];simp only [smul_eq_mul];ring
#print axioms frame_cap
#print axioms quantum_prediction
abbrev T (n:ℕ):=MvPolynomial (Fin n) ℝ
def creation (n:ℕ) (i:Fin n):Module.End ℝ (T n):=LinearMap.mulLeft ℝ (MvPolynomial.X i)
def annihilation (n:ℕ) (h:ℝ) (i:Fin n):Module.End ℝ (T n):=h • (MvPolynomial.pderiv i).toLinearMap
def model (n:ℕ) (h:ℝ):Osc n (Module.End ℝ (T n)) h where
  I:=creation n
  J:=annihilation n h
  JJ:=by
    intro i j;apply LinearMap.ext;intro u
    change h • (MvPolynomial.pderiv i) (h • (MvPolynomial.pderiv j) u)=h • (MvPolynomial.pderiv j) (h • (MvPolynomial.pderiv i) u)
    have sc (k:Fin n)(p:T n):MvPolynomial.pderiv k (h • p)=h • MvPolynomial.pderiv k p:=(MvPolynomial.pderiv k).toLinearMap.map_smul h p
    rw [sc,sc,MvPolynomial.pderiv_comm]
  JI:=by
    intro i j;apply LinearMap.ext;intro u
    change h • (MvPolynomial.pderiv i) (MvPolynomial.X j*u)=MvPolynomial.X j*(h • (MvPolynomial.pderiv i) u)+δ i j h • u
    rw [Derivation.leibniz,smul_add,mul_smul_comm]
    by_cases eq:i=j
    · subst i;simp [δ] <;>module
    · simp [δ,eq,MvPolynomial.pderiv_X_of_ne,Ne.symm eq]
theorem massless (w:Ward o (-h/2)) (hn:w.trace 1=1):
    w.trace (cap w.adj)= -(n:ℝ)*((n:ℝ)-1)*h^2/4:=by rw [quantum_prediction,hn];ring
/-- The separated-framing left-ideal prediction agrees with the independently
integrated squared mirror adjoint color current. At zero FI (ε₂=−ε₁/2), h=ε₁=2. -/
theorem measured_rank_three {o:Osc 3 A 2} (w:Ward o (-1)) (hw:w.trace 1=1):
    w.trace (cap w.adj)=M2AdjointMoment.physicalCasimir:=by
  rw [quantum_prediction,hw,M2AdjointMoment.microscopic_casimir];norm_num
#print axioms model
#print axioms measured_rank_three
end
end AdS4CFT3.M2FramedCasimir
