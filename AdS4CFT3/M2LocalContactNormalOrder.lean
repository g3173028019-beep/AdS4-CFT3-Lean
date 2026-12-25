import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic
/-! # Multi-contact normal ordering of protected words
Every term is a *partial* matching between the two words, not a
vacuum pairing: uncontracted operators remain in their original
relative order. The coefficient and the number of contacts are
retained separately. The only physical input of this algebraic core
is the central one-entry contact; the companion physical file derives
it for the interacting mirror matrices. -/
noncomputable section
namespace AdS4CFT3.M2LocalContact
variable {α β A:Type*} [Ring A] [Algebra ℝ A]

def sumL {ι B:Type*}[AddMonoid B](l:List ι)(f:ι→B):B:=(l.map f).sum
@[simp] theorem sum_nil {ι B:Type*}[AddMonoid B](f:ι→B):sumL [] f=0:=rfl
@[simp] theorem sum_cons {ι B:Type*}[AddMonoid B](a:ι)(l:List ι)(f:ι→B):
    sumL (a::l) f=f a+sumL l f:=rfl
theorem sum_map {ι κ B:Type*}[AddMonoid B](l:List ι)(g:ι→κ)(f:κ→B):
    sumL (l.map g) f=sumL l (fun i=>f (g i)):=by simp [sumL,Function.comp_def]
theorem sum_append {ι B:Type*}[AddMonoid B](l r:List ι)(f:ι→B):
    sumL (l++r) f=sumL l f+sumL r f:=by simp [sumL]
theorem sum_flat {ι κ B:Type*}[AddMonoid B](l:List ι)(g:ι→List κ)(f:κ→B):
    sumL (l.flatMap g) f=sumL l (fun i=>sumL (g i) f):=by
  induction l with
  | nil=>rfl
  | cons a l ih=>rw [List.flatMap_cons,sum_append,ih,sum_cons]
theorem sum_left {ι:Type*}(l:List ι)(x:A)(f:ι→A):
    sumL l (fun i=>x*f i)=x*sumL l f:=by
  induction l with | nil=>simp | cons a l ih=>simp [ih,mul_add]
theorem sum_right {ι:Type*}(l:List ι)(f:ι→A)(x:A):
    sumL l (fun i=>f i*x)=sumL l f*x:=by
  induction l with | nil=>simp | cons a l ih=>simp [ih,add_mul]
theorem sum_scale {ι:Type*}(l:List ι)(r:ℝ)(f:ι→A):
    sumL l (fun i=>r • f i)=r • sumL l f:=by
  induction l with | nil=>simp | cons a l ih=>simp [ih,smul_add]

def word {ι:Type*}(v:ι→A)(l:List ι):A:=(l.map v).prod
@[simp] theorem word_nil {ι:Type*}(v:ι→A):word v []=1:=rfl
@[simp] theorem word_cons {ι:Type*}(v:ι→A)(i:ι)(l:List ι):word v (i::l)=v i*word v l:=rfl
theorem word_append {ι:Type*}(v:ι→A)(l r:List ι):word v (l++r)=word v l*word v r:=by simp [word]

/-- One row per labeled position, so repeated equal fields do not lose
their contraction multiplicity. -/
def cuts :List β→List (β×List β)
  | []=>[]
  | b::v=>(b,v)::((cuts v).map (fun e=>(e.1,b::e.2)))

theorem every_cut_shorter (v:List β)(e:β×List β)(he:e∈cuts v):e.2.length+1=v.length:=by
  induction v generalizing e with
  | nil=>simp [cuts] at he
  | cons b v ih=>
    simp only [cuts,List.mem_cons,List.mem_map] at he
    rcases he with rfl|⟨f,h,rfl⟩
    · simp
    · have:=ih f h;simp;omega

def correction (c:α→β→ℝ)(y:β→A)(a:α)(v:List β):A:=
  sumL (cuts v) (fun e=>c a e.1 • word y e.2)

theorem correction_cons (c:α→β→ℝ)(y:β→A)(a:α)(b:β)(v:List β):
    correction c y a (b::v)=c a b • word y v+y b*correction c y a v:=by
  simp only [correction,cuts,sum_cons,sum_map,word_cons,←mul_smul_comm,sum_left]

theorem one_crossing (x:α→A)(y:β→A)(c:α→β→ℝ)
    (contact:∀a b,x a*y b=y b*x a+c a b • (1:A))(a:α)(v:List β):
    x a*word y v=word y v*x a+correction c y a v:=by
  induction v with
  | nil=>simp [correction,cuts]
  | cons b v ih=>
    rw [word_cons,←mul_assoc,contact a b,add_mul,smul_mul_assoc,one_mul,mul_assoc,ih,
      mul_add,correction_cons]
    simp only [mul_assoc];abel

structure Term (α β:Type*) where
  coefficient:ℝ
  right:List β
  left:List α
  contacts:ℕ

def value (x:α→A)(y:β→A)(t:Term α β):A:=
  t.coefficient • (word y t.right*word x t.left)

def addField (c:α→β→ℝ)(a:α)(t:Term α β):List (Term α β):=
  ⟨t.coefficient,t.right,a::t.left,t.contacts⟩::((cuts t.right).map fun e=>
    ⟨t.coefficient*c a e.1,e.2,t.left,t.contacts+1⟩)

/-- The full finite OPE table: right fields precede left fields in the
residual operator, and each contact deletes one field on either side. -/
def productTable (c:α→β→ℝ):List α→List β→List (Term α β)
  | [],v=>[⟨1,v,[],0⟩]
  | a::u,v=>(productTable c u v).flatMap (addField c a)

theorem add_field_value (x:α→A)(y:β→A)(c:α→β→ℝ)
    (contact:∀a b,x a*y b=y b*x a+c a b • (1:A))(a:α)(t:Term α β):
    sumL (addField c a t) (value x y)=x a*value x y t:=by
  rw [addField,sum_cons,sum_map]
  change t.coefficient • (word y t.right*(x a*word x t.left))+
    sumL (cuts t.right) (fun e=>(t.coefficient*c a e.1) • (word y e.2*word x t.left))=
    x a*(t.coefficient • (word y t.right*word x t.left))
  have transport:(fun e:β×List β=>(t.coefficient*c a e.1) • (word y e.2*word x t.left))=
      (fun e=>t.coefficient • ((c a e.1 • word y e.2)*word x t.left)):=by
    funext e;rw [smul_mul_assoc,smul_smul]
  rw [transport,sum_scale,sum_right,←smul_add,mul_smul_comm]
  congr 1
  have hc:=congrArg (fun w:A=>w*word x t.left) (one_crossing x y c contact a t.right)
  simpa only [correction,add_mul,mul_assoc] using hc.symm

theorem exact_word_product (x:α→A)(y:β→A)(c:α→β→ℝ)
    (contact:∀a b,x a*y b=y b*x a+c a b • (1:A))(u:List α)(v:List β):
    word x u*word y v=sumL (productTable c u v) (value x y):=by
  induction u with
  | nil=>simp [productTable,value]
  | cons a u ih=>
    rw [word_cons,mul_assoc,ih,productTable,sum_flat]
    simp only [add_field_value x y c contact,sum_left]

/-- Filtration by contacts: every term of the degree-r OPE reduces
the lengths of the two words by exactly r, even for singular kernels. -/
theorem contact_lengths (c:α→β→ℝ)(u:List α)(v:List β)(t:Term α β)
    (ht:t∈productTable c u v):
    t.left.length+t.contacts=u.length ∧ t.right.length+t.contacts=v.length:=by
  induction u generalizing t with
  | nil=>simp only [productTable,List.mem_singleton] at ht;subst t;simp
  | cons a u ih=>
    obtain ⟨s,hs,ht⟩:=List.mem_flatMap.mp ht
    obtain ⟨l,r⟩:=ih s hs
    simp only [addField,List.mem_cons,List.mem_map] at ht
    rcases ht with rfl|⟨e,he,rfl⟩
    · simp;omega
    · have sh:=every_cut_shorter s.right e he;simp;omega

#print axioms exact_word_product
#print axioms contact_lengths
end AdS4CFT3.M2LocalContact

