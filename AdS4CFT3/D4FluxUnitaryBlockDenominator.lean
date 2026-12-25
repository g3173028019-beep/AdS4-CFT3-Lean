import AdS4CFT3.D4FluxResidualWeylAlternant
import AdS4CFT3.D4FluxAnyRankResidualWeylIntegral

/-! # Unitarity turns the signed ordered-root product into |Vandermonde|²

Every ordered root required by the ordinary-index numerator is
retained. Pairing i→j with j→i on the compact torus yields the
positive unitary Weyl density as an exact identity of functions,
including coincident holonomies. No division by a Weyl determinant
and no removal of its zero set is necessary. -/
noncomputable section
namespace AdS4CFT3.D4FluxUnitaryBlockDenominator
open MeasureTheory
open scoped ComplexConjugate
open D4FluxResidualWeylAlternant (Cartan wave alt staircase vacuum vacuum_integral)
open D4FluxIndexHaarProjection (Holonomy character probability at_edge)
open D4FluxAnyRankResidualWeylIntegral (Color Root root density)
def factor (x y:RankOneBF.T):ℂ:=1-wave x*conj (wave y)
def block {n:ℕ} (x:Cartan n):ℂ:=∏i,∏j,if i≠j then factor (x i) (x j) else 1
theorem modulus (x:RankOneBF.T):wave x*conj (wave x)=1:=by
  rw [wave,←AddCircle.fourier_sub];simp [AddCircle.fourier_zero]
theorem ratio (x y:RankOneBF.T):RankOneBF.ch 1 (x-y)=wave x*conj (wave y):=by
  rw [RankOneBF.ch_sub,AddCircle.fourier_neg];rfl
theorem opposite (x y:RankOneBF.T):factor x y*factor y x=(wave y-wave x)*conj (wave y-wave x):=by
  rw [map_sub];unfold factor
  calc
    _=1-wave x*conj (wave y)-wave y*conj (wave x)+(wave x*conj (wave x))*(wave y*conj (wave y)):=by ring
    _=wave y*conj (wave y)-wave x*conj (wave y)-wave y*conj (wave x)+wave x*conj (wave x):=by simp [modulus]
    _=_:=by ring
theorem pair_product {n:ℕ} (f:Fin n→Fin n→ℂ):
    (∏i,∏j,if i≠j then f i j else 1)=∏i,∏j∈Finset.Ioi i,f i j*f j i := by
  classical
  have h (i j:Fin n):(if i≠j then f i j else 1)=
      (if i < j then f i j else 1)*(if j < i then f i j else 1):=by
    rcases lt_trichotomy i j with e|rfl|e
    · simp [e,e.ne,not_lt_of_gt e]
    · simp
    · simp [e,e.ne',not_lt_of_gt e]
  calc
    _=(∏i,∏j,if i < j then f i j else 1)*(∏i,∏j,if j < i then f i j else 1):=by simp only [h,Finset.prod_mul_distrib]
    _=(∏i,∏j,if i < j then f i j else 1)*(∏i,∏j,if i < j then f j i else 1):=by congr 1;exact Finset.prod_comm
    _=_:=by
      rw [←Finset.prod_mul_distrib];apply Finset.prod_congr rfl;intro i _
      have Q:Finset.Ioi i=Finset.univ.filter (fun j=>i < j):=by ext j;simp
      rw [←Finset.prod_mul_distrib,Q,Finset.prod_filter]
      · apply Finset.prod_congr rfl;intro j _;split_ifs <;>simp
theorem squared {n:ℕ} (x:Cartan n):
    block x=(Matrix.vandermonde (fun i=>wave (x i))).det*conj ((Matrix.vandermonde (fun i=>wave (x i))).det) := by
  rw [block,pair_product,Matrix.det_vandermonde]
  simp only [map_prod,←Finset.prod_mul_distrib,opposite,map_sub]
theorem fourier {n:ℕ} (x:Cartan n):block x=alt (staircase n) x*conj (alt (staircase n) x) := by rw [squared,vacuum]
theorem block_integral (n:ℕ):(∫x:Cartan n,block x ∂probability (Fin n))=(n.factorial:ℂ) := by simp_rw [squared];exact vacuum_integral n
theorem restricted {X:Type*} [Fintype X] (p:X→Prop) [DecidablePred p] (f:X→ℂ):
    (∏a:{x//p x},f a.val)=∏a,if p a then f a else 1 := by
  rw [←Finset.prod_filter]
  exact (Finset.prod_subtype _ (by simp) f).symm
theorem two_nodes {n:ℕ} (x:Holonomy (Color n)):
    density x=block (fun i=>x (false,i))*block (fun i=>x (true,i)) := by
  have a (u:Root n):1-character (root u) x=factor (x (u.val.1,u.val.2.1)) (x (u.val.1,u.val.2.2)):=by rw [root,at_edge,ratio,factor]
  simp only [density,a]
  rw [restricted (fun u:Bool×Fin n×Fin n=>u.2.1≠u.2.2)
      (fun u=>factor (x (u.1,u.2.1)) (x (u.1,u.2.2)))]
  simp only [Fintype.prod_prod_type,Fintype.prod_bool,block];ring
end AdS4CFT3.D4FluxUnitaryBlockDenominator
#print axioms AdS4CFT3.D4FluxUnitaryBlockDenominator.block_integral
#print axioms AdS4CFT3.D4FluxUnitaryBlockDenominator.two_nodes
