import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

/-! # Rank of the lowest transverse vector-spinor family in either chirality

A constant gamma-traceless ambient spinor-valued two-form in eight
dimensions gives the degree-one vector-spinor family on the sphere.
The Clifford contraction to a vector of opposite-chirality spinors
is surjective. Its explicit right inverse is the skew Clifford
insertion of v/6 − γ c(v)/84. Thus each chiral kernel has complex
dimension 28·8−8·8=160. In particular 48 (the dimension of the
intrinsic RS fiber) is not the dimension of this global family.
Clifford relations are the standard finite-dimensional Euclidean
ones; no spherical spectral multiplicity is assumed. -/

noncomputable section
namespace AdS4CFT3.D4FluxChiralRaritaTwoFormRank
abbrev Axis:=Fin 8
abbrev Pair:={x:Axis×Axis // x.1<x.2}
variable {E F:Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F]

/-- Clifford maps in opposite directions between the two eight dimensional
semispinor spaces. -/
structure Clifford (E F:Type*) [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] where
  p:Axis→E→ₗ[ℂ] F
  m:Axis→F→ₗ[ℂ] E
  p_square : ∀ a x,p a (m a x)=x
  m_square : ∀ a x,m a (p a x)=x
  mixed : ∀ a b x,p a (m b x)+p b (m a x)=if a=b then (2:ℂ) • x else 0

def expand (t:Pair→E) (a b:Axis):E:=
  if h:a<b then t ⟨(a,b),h⟩
  else if h:b<a then -t ⟨(b,a),h⟩ else 0
theorem expand_add (t u:Pair→E) (a b:Axis):
    expand (t+u) a b=expand t a b+expand u a b:=by
  by_cases h:a<b
  · simp [expand,h]
  · by_cases k:b<a <;> simp [expand,h,k,add_comm]
theorem expand_smul (c:ℂ) (t:Pair→E) (a b:Axis):
    expand (c • t) a b=c • expand t a b:=by
  by_cases h:a<b
  · simp [expand,h]
  · by_cases k:b<a <;> simp [expand,h,k,smul_neg]
def contraction (G:Clifford E F):(Pair→E)→ₗ[ℂ] (Axis→F) where
  toFun t b:=∑ a,G.p a (expand t a b)
  map_add' t u:=by
    funext b
    simp only [expand_add,map_add,Finset.sum_add_distrib,Pi.add_apply]
  map_smul' c t:=by
    funext b
    simp only [RingHom.id_apply,expand_smul,map_smul,Pi.smul_apply,Finset.smul_sum]
def wedge (G:Clifford E F) (v:Axis→F):Pair→E:=
  fun ab=>G.m ab.1.1 (v ab.1.2)-G.m ab.1.2 (v ab.1.1)
theorem expanded_wedge (G:Clifford E F) (v:Axis→F) (a b:Axis):
    expand (wedge G v) a b=G.m a (v b)-G.m b (v a):=by
  rcases lt_trichotomy a b with H|rfl|H
  · simp [expand,wedge,H]
  · simp [expand]
  · simp [expand,wedge,H,not_lt_of_ge (le_of_lt H),neg_sub]

def ctrace (G:Clifford E F) (v:Axis→F):E:=∑ a,G.m a (v a)
theorem contraction_wedge (G:Clifford E F) (v:Axis→F) (b:Axis):
    contraction G (wedge G v) b=(6:ℂ) • v b+G.p b (ctrace G v):=by
  classical
  have H (a:Axis):G.p a (G.m b (v a))=
      (if a=b then (2:ℂ) • v a else 0)-G.p b (G.m a (v a)):=by
    rw [← G.mixed a b (v a)]
    abel
  change (∑ a,G.p a (expand (wedge G v) a b))=_
  simp only [expanded_wedge,map_sub,G.p_square,Finset.sum_sub_distrib,H]
  have D:(∑ a:Axis,if a=b then (2:ℂ) • v a else 0)=(2:ℂ) • v b:=by simp
  rw [D,← map_sum]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,ctrace]
  rw [← Nat.cast_smul_eq_nsmul ℂ]
  module
def adjust (G:Clifford E F) (v:Axis→F):Axis→F:=
  fun b=>(1/6:ℂ) • v b-(1/84:ℂ) • G.p b (ctrace G v)
theorem trace_adjust (G:Clifford E F) (v:Axis→F):
    ctrace G (adjust G v)=(1/14:ℂ) • ctrace G v:=by
  simp only [adjust,ctrace,map_sub,map_smul,G.m_square,Finset.sum_sub_distrib,
    ← Finset.smul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ]
  module
theorem right_inverse (G:Clifford E F) (v:Axis→F):
    contraction G (wedge G (adjust G v))=v:=by
  funext b
  rw [contraction_wedge,trace_adjust,map_smul,adjust]
  module
theorem surjective (G:Clifford E F):Function.Surjective (contraction G):=
  fun v=>⟨wedge G (adjust G v),right_inverse G v⟩

theorem pairs_card:Fintype.card Pair=28:=by decide
theorem family_rank [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    (G:Clifford E F) (hE:Module.finrank ℂ E=8) (hF:Module.finrank ℂ F=8):
    Module.finrank ℂ (LinearMap.ker (contraction G))=160:=by
  have R:LinearMap.range (contraction G)=⊤:=LinearMap.range_eq_top.mpr (surjective G)
  have D:Module.finrank ℂ (Pair→E)=224:=by
    rw [Module.finrank_pi_fintype]
    simp [hE,pairs_card]
  have C:Module.finrank ℂ (Axis→F)=64:=by
    rw [Module.finrank_pi_fintype]
    simp [hF,Axis]
  have h:Module.finrank ℂ (LinearMap.range (contraction G))+
      Module.finrank ℂ (LinearMap.ker (contraction G))=Module.finrank ℂ (Pair→E):=
    LinearMap.finrank_range_add_finrank_ker (contraction G)
  rw [D,R,finrank_top,C] at h
  omega
end AdS4CFT3.D4FluxChiralRaritaTwoFormRank
#print axioms AdS4CFT3.D4FluxChiralRaritaTwoFormRank.family_rank
