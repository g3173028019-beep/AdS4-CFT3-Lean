import AdS4CFT3.RankOneBFHaar
import Mathlib.MeasureTheory.Integral.Pi

/-! # Integrating color charges of localized S²×S¹ monopole letters

The normalized compact-holonomy integral is an actual integral over
a finite product of circles. Each bifundamental and each root couples
to a difference of two angles, while a bare CS background couples to
a single angle. Finite truncations can be projected without any
assumption on convergence of the infinite formal index. -/
noncomputable section
namespace AdS4CFT3.D4FluxIndexHaarProjection
open MeasureTheory
open RankOneBF (T μ ch ch_mean ch_sub)
variable {C:Type*} [Fintype C] [DecidableEq C]
abbrev Weight (C:Type*):=C→ℤ
abbrev Holonomy (C:Type*):=C→T
def character (q:Weight C) (x:Holonomy C):ℂ:=∏i,ch (q i) (x i)
abbrev probability (C:Type*) [Fintype C]:Measure (Holonomy C):=Measure.pi fun _=>μ
theorem mean (q:Weight C):
    (∫x,character q x ∂probability C)=if q=0 then 1 else 0 := by
  classical
  unfold character probability;rw [integral_fintype_prod_eq_prod];simp_rw [ch_mean]
  by_cases E:q=0
  · simp [E]
  · obtain ⟨i,hi⟩:=(Function.ne_iff.mp E)
    rw [if_neg E];apply Finset.prod_eq_zero (Finset.mem_univ i)
    change q i≠0 at hi;simp [hi]
theorem char_add (q t:Weight C) (x:Holonomy C):character (q+t) x=character q x*character t x:=by
  simp [character,AddCircle.fourier_add,Finset.prod_mul_distrib]
theorem char_zero (x:Holonomy C):character 0 x=1:=by simp [character,AddCircle.fourier_zero]
def atom (i:C) (n:ℤ):Weight C:=Pi.single i n
theorem at_atom (i:C) (n:ℤ) (x:Holonomy C):character (atom i n) x=ch n (x i) := by
  classical
  unfold character;rw [Finset.prod_eq_single i];simp [atom]
  · intro j _ h;simpa [atom,Pi.single_eq_of_ne h,AddCircle.fourier_zero]
  · simp
def edge (i j:C) (n:ℤ):Weight C:=atom i n+atom j (-n)
theorem at_edge (i j:C) (n:ℤ) (x:Holonomy C):character (edge i j n) x=ch n (x i-x j):=by
  rw [edge,char_add,at_atom,at_atom,ch_sub]
theorem cont (q:Weight C):Continuous (character q):=by
  unfold character;apply continuous_finsetProd;intro i _;exact (ch (q i)).continuous.comp (continuous_apply i)
theorem integrable (q:Weight C):Integrable (character q) (probability C):=(cont q).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
variable {J:Type*}
theorem finite_terms (S:Finset J) (q:J→Weight C) (a:J→ℂ):
    (∫x,∑j∈S,a j*character (q j) x ∂probability C)=
    ∑j∈S,if q j=0 then a j else 0 := by
  rw [integral_finsetSum _ fun j _=>(integrable (q j)).const_mul (a j)]
  apply Finset.sum_congr rfl;intro j _
  rw [integral_const_mul,mean];split_ifs <;>simp
end AdS4CFT3.D4FluxIndexHaarProjection
#print axioms AdS4CFT3.D4FluxIndexHaarProjection.finite_terms
