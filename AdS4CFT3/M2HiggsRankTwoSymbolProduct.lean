import AdS4CFT3.M2HiggsRankTwoGeometricLayer
import AdS4CFT3.M2HiggsRankTwoFilteredWords
/-! # Principal multiplication for every physical filtered observable
Both sides are operations on actual observables. Lower-word contact
terms vanish in the appropriate layer; linear combinations may
cancel there, but multiplication of their top symbols still holds. -/
noncomputable section
namespace AdS4CFT3.M2HiggsRankTwoPBW
open MesonShiftTrace MesonPBW M2HiggsMixedTrace

def opWord (l:ℝ)(w:List Letter):Ops:=(w.map (generator l)).prod
def clWord (w:List Letter):Functions 2:=(w.map classicalLetter).prod

theorem op_concat (l:ℝ)(u v:List Letter):opWord l (u++v)=opWord l u*opWord l v:=by simp [opWord]
theorem cl_concat (u v:List Letter):clWord (u++v)=clWord u*clWord v:=by simp [clWord]

theorem word_symbol_at_bound (l:ℝ)(m:ℕ)(w:List Letter)(bound:w.length≤m):
    realPrincipal m (opWord l w)=if w.length=m then clWord w else 0:=by
  by_cases eq:w.length=m
  · subst m;rw [if_pos rfl];exact ordered_symbol l w
  · rw [if_neg eq]
    change geometricLayer m (layer m (w.map (generator l)).prod)=0
    rw [strictly_shorter_vanishes m l w (by omega),map_zero]

theorem word_symbol_product (l:ℝ)(m n:ℕ)(u v:List Letter)(hu:u.length≤m)(hv:v.length≤n):
    realPrincipal (m+n) (opWord l u*opWord l v)=realPrincipal m (opWord l u)*realPrincipal n (opWord l v):=by
  rw [←op_concat,word_symbol_at_bound l _ _ (by rw [List.length_append];omega),
    word_symbol_at_bound l m u hu,word_symbol_at_bound l n v hv,List.length_append,cl_concat]
  by_cases a:u.length=m <;>by_cases b:v.length=n
  · simp [a,b]
  · have ne:u.length+v.length≠m+n:=by omega
    simp [ne,b]
  · have ne:u.length+v.length≠m+n:=by omega
    simp [ne,a]
  · have ne:u.length+v.length≠m+n:=by omega
    simp [ne,a]

theorem within_length_filtration (l:ℝ)(m n:ℕ){A B:Ops}(a:A∈filtered l m)(b:B∈filtered l n):
    A*B∈filtered l (m+n):=by
  refine Submodule.span_induction₂ (p:=fun x y _ _=>x*y∈filtered l (m+n)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ a b
  · rintro _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩;apply Submodule.subset_span;use u++v
    exact ⟨by rw [List.length_append];omega,op_concat l u v⟩
  · intro _ _;simp
  · intro _ _;simp
  · intro x y z _ _ _ p q;rw [add_mul];exact (filtered l _).add_mem p q
  · intro x y z _ _ _ p q;rw [mul_add];exact (filtered l _).add_mem p q
  · intro c x y _ _ p;rw [smul_mul_assoc];exact (filtered l _).smul_mem c p
  · intro c x y _ _ p;rw [mul_smul_comm];exact (filtered l _).smul_mem c p

theorem physical_principal_product (l:ℝ)(m n:ℕ){A B:Ops}(a:A∈filtered l m)(b:B∈filtered l n):
    realPrincipal (m+n) (A*B)=realPrincipal m A*realPrincipal n B:=by
  refine Submodule.span_induction₂ (p:=fun x y _ _=>realPrincipal (m+n) (x*y)=realPrincipal m x*realPrincipal n y)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ a b
  · rintro _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩;exact word_symbol_product l m n u v hu hv
  · intro _ _;simp
  · intro _ _;simp
  · intro x y z _ _ _ p q;simp only [add_mul,map_add,p,q]
  · intro x y z _ _ _ p q;simp only [mul_add,map_add,p,q]
  · intro c x y _ _ p;simp only [smul_mul_assoc,map_smul,p]
  · intro c x y _ _ p;simp only [mul_smul_comm,map_smul,p]

#print axioms within_length_filtration
#print axioms physical_principal_product
end AdS4CFT3.M2HiggsRankTwoPBW

