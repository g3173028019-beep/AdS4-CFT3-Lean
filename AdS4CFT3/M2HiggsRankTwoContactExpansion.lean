import AdS4CFT3.M2HiggsRankTwoLieContacts
/-! # Finite all-word expansion of the first noncommutative contact
Expand the commutator of two words by cutting one letter in each.
Every surviving term is shorter by exactly one, with its true
integer sl₂ coefficient. The ordering of all spectator letters is
retained. The same expansion can be tested in either realized algebra. -/
namespace AdS4CFT3.M2HiggsRankTwoPBW
open MesonShiftTrace
abbrev ContactRow:=ℤ×List Letter
def prefixRows (w:List Letter)(T:List ContactRow):List ContactRow:=T.map (fun p=>(p.1,w++p.2))
def suffixRows (T:List ContactRow)(w:List Letter):List ContactRow:=T.map (fun p=>(p.1,p.2++w))

def singleCut (a:Letter):List Letter→List ContactRow
  | []=>[]
  | b::v=>((channel a b).1,(channel a b).2::v)::prefixRows [b] (singleCut a v)
def cuts :List Letter→List Letter→List ContactRow
  | [],_=>[]
  | a::u,v=>prefixRows [a] (cuts u v)++suffixRows (singleCut a v) u

theorem single_cut_length (a:Letter)(v:List Letter){t:ContactRow}(mem:t∈singleCut a v):
    t.2.length=v.length:=by
  induction v generalizing t with
  | nil=>simp [singleCut] at mem
  | cons b v ih=>
    rw [singleCut,List.mem_cons] at mem
    rcases mem with rfl|other
    · rfl
    · obtain ⟨s,inside,rfl⟩:=List.mem_map.mp other
      simpa using congrArg Nat.succ (ih inside)

theorem exactly_one_order_lower (u v:List Letter){t:ContactRow}(mem:t∈cuts u v):
    t.2.length+1=u.length+v.length:=by
  induction u generalizing t with
  | nil=>simp [cuts] at mem
  | cons a u ih=>
    rw [cuts,List.mem_append] at mem
    rcases mem with left|right
    · obtain ⟨s,inside,rfl⟩:=List.mem_map.mp left
      have :=ih inside
      simp only [List.cons_append,List.nil_append,List.length_cons];omega
    · obtain ⟨s,inside,rfl⟩:=List.mem_map.mp right
      have :=single_cut_length a v inside
      simp only [List.length_append,List.length_cons];omega

section
variable {R:Type*}[Ring R]
def interpretWord (g:Letter→R)(w:List Letter):R:=(w.map g).prod
def interpretRows (g:Letter→R)(T:List ContactRow):R:=(T.map (fun t=>t.1 • interpretWord g t.2)).sum

theorem interpreted_concat (g:Letter→R)(a b:List Letter):
    interpretWord g (a++b)=interpretWord g a*interpretWord g b:=by simp [interpretWord]
theorem interpreted_cons (g:Letter→R)(a:Letter)(v:List Letter):
    interpretWord g (a::v)=g a*interpretWord g v:=rfl

theorem interpreted_prefix (g:Letter→R)(w:List Letter)(T:List ContactRow):
    interpretRows g (prefixRows w T)=interpretWord g w*interpretRows g T:=by
  induction T with
  | nil=>simp [prefixRows,interpretRows]
  | cons p T ih=>
    change p.1 • interpretWord g (w++p.2)+interpretRows g (prefixRows w T)=
      interpretWord g w*(p.1 • interpretWord g p.2+interpretRows g T)
    rw [interpreted_concat,ih,mul_add,mul_smul_comm]

theorem interpreted_suffix (g:Letter→R)(w:List Letter)(T:List ContactRow):
    interpretRows g (suffixRows T w)=interpretRows g T*interpretWord g w:=by
  induction T with
  | nil=>simp [suffixRows,interpretRows]
  | cons p T ih=>
    change p.1 • interpretWord g (p.2++w)+interpretRows g (suffixRows T w)=
      (p.1 • interpretWord g p.2+interpretRows g T)*interpretWord g w
    rw [interpreted_concat,ih,add_mul,smul_mul_assoc]

/-- A bookkeeping lemma for two *implemented* biderivations.
No trace cyclicity, quotient faithfulness or classicality is assumed. -/
structure ContactRealization (R:Type*)[Ring R] where
  g:Letter→R
  act:R→R→R
  unit_left:∀x,act 1 x=0
  unit_right:∀x,act x 1=0
  left:∀x y z,act (x*y) z=x*act y z+act x z*y
  right:∀x y z,act x (y*z)=act x y*z+y*act x z
  contact:∀a b,act (g a) (g b)=(channel a b).1 • g (channel a b).2

theorem eval_single_cut (M:ContactRealization R)(a:Letter)(v:List Letter):
    interpretRows M.g (singleCut a v)=M.act (M.g a) (interpretWord M.g v):=by
  induction v with
  | nil=>exact (M.unit_right _).symm
  | cons b v ih=>
    change (channel a b).1 • interpretWord M.g ((channel a b).2::v)+
      interpretRows M.g (prefixRows [b] (singleCut a v))=M.act _ (M.g b*interpretWord M.g v)
    rw [interpreted_cons,interpreted_prefix,ih,M.right,M.contact,smul_mul_assoc]
    simp [interpretWord]

theorem eval_word_cuts (M:ContactRealization R)(u v:List Letter):
    interpretRows M.g (cuts u v)=M.act (interpretWord M.g u) (interpretWord M.g v):=by
  induction u with
  | nil=>exact (M.unit_left _).symm
  | cons a u ih=>
    have app (p q:List ContactRow):interpretRows M.g (p++q)=interpretRows M.g p+interpretRows M.g q:=by
      simp [interpretRows]
    rw [cuts,app,interpreted_prefix,interpreted_suffix,ih,eval_single_cut,interpreted_cons M.g a u,M.left]
    simp [interpretWord]
end
#print axioms exactly_one_order_lower
#print axioms eval_word_cuts
end AdS4CFT3.M2HiggsRankTwoPBW

