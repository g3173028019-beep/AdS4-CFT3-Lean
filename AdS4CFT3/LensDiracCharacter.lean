import AdS4CFT3.LensDiracResolvent
import AdS4CFT3.HopfChargedHarmonics
/-! Character filter and exact shell recursion for the full lens
Dirac asymmetry; these are needed before summing a Molien series. -/
noncomputable section
namespace AdS4CFT3.LensDiracCharacter
open ABJM Gravity HopfClifford MonogenicMultiplicity LensSpinorCoefficientCount LensSpinorBands
open SpinorChargedPrimitive HopfWeightedDensity HopfChargedHarmonics LensReynolds LensDiracBasis
open scoped BigOperators
local instance (k:ℕ) [NeZero k]:Fintype (HopfGroup k):=hopfFinite k

def choose3 (n:ℕ):ℂ:=((n+3).choose 3:ℕ)
def spinSign (b:Bool):ℂ:=if b then -1 else 1
def imbalance (k:ℕ) [NeZero k] (t:ℤ) (d:ℕ):ℂ:=(count k t (d,false):ℂ)-(count k t (d,true):ℂ)
def upper (k:ℕ) (t:ℤ) (d:ℕ):ℂ:=(shellCount k t d false:ℂ)-(shellCount k t d true:ℂ)

theorem exact_seq (k:ℕ) [NeZero k] (t:ℤ) (d:ℕ) (b:Bool):
    (count k t (d+1,b):ℂ)+(shellCount k t d (!b):ℂ)=(shellCount k t (d+1) b:ℂ):=by
  have h:=(restricted k t (d+1) b).finrank_range_add_finrank_ker
  rw [dirac_onto,num_shell,num_shell,closed,closed] at h
  have e:count k t (d+1,b)+shellCount k t d (!b)=shellCount k t (d+1) b:=by
    change shellCount k t d (!b)+count k t (d+1,b)=shellCount k t (d+1) b at h;omega
  exact_mod_cast e

theorem zero (k:ℕ) [NeZero k] (t:ℤ):imbalance k t 0=upper k t 0:=by
  simp only [imbalance,upper,count,ground,closed]
theorem succ (k:ℕ) [NeZero k] (t:ℤ) (d:ℕ):imbalance k t (d+1)=upper k t (d+1)+upper k t d:=by
  have f:=exact_seq k t d false;have e:=exact_seq k t d true
  simp only [Bool.not_false,Bool.not_true] at f e;unfold imbalance upper;linear_combination f-e

theorem char_filter (k:ℕ) [NeZero k] (v:ℤ):charMean k v=if (k:ℤ)∣v then 1 else 0:=by
  by_cases h:(k:ℤ)∣v
  · rw [if_pos h];have q (g:HopfGroup k):HopfWeightedDensity.weight v g=1:=(residual_int_character_iff k v).mpr h g
    unfold charMean;simp_rw [q];exact Fintype.expect_const _
  · rw [if_neg h]
    have n:¬∀g:HopfGroup k,HopfWeightedDensity.weight v g=1:=fun u=>h ((residual_int_character_iff k v).mp u)
    push_neg at n;obtain ⟨g,ng⟩:=n
    have z:=identity k v 0 g
    have e:charMean k v*(HopfWeightedDensity.weight v g-1)=0:=by
      simp only [sub_zero,HopfWeightedDensity.weight,zpow_zero,one_mul] at z
      unfold HopfWeightedDensity.weight;linear_combination z
    exact (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr ng)

def residue (t:ℤ) (s:State) (a j:ℕ):ℤ:=((a:ℤ)-j)-(t+HopfClifford.weight s)
def part (k:ℕ) [NeZero k] (t:ℤ) (s:State) (d:ℕ):ℂ:=
    ∑a:Fin (d+1),charMean k (residue t s a.val (d-a.val))*choose3 a.val*choose3 (d-a.val)

theorem shell_character (k:ℕ) [NeZero k] (t:ℤ) (d:ℕ) (b:Bool):
    (shellCount k t d b:ℂ)=∑s:Weyl b,part k t s.val d:=by
  classical
  let f:=fun x:Weyl b×Fin (d+1)=>choose3 x.2.val*choose3 (d-x.2.val)
  let pr:=fun x:Weyl b×Fin (d+1)=>bandTest k t d x.1.val x.2.val
  have e:(shellCount k t d b:ℂ)=∑x:Band k t d b,f x.val:=by simp [shellCount,choose3,f]
  rw [e,←Finset.sum_subtype (Finset.univ.filter pr) (by simp [pr]) f,Finset.sum_filter,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl;intro s _
  unfold part;apply Finset.sum_congr rfl;intro a _
  rw [char_filter];by_cases h:pr (s,a)
  · have q:(k:ℤ)∣residue t s.val a.val (d-a.val):=h;change bandTest k t d s.val a.val at h;simp [h,q,f]
  · have q:¬(k:ℤ)∣residue t s.val a.val (d-a.val):=h;change ¬bandTest k t d s.val a.val at h;simp [h,q,f]

end AdS4CFT3.LensDiracCharacter
#print axioms AdS4CFT3.LensDiracCharacter.shell_character
#print axioms AdS4CFT3.LensDiracCharacter.succ
