import AdS4CFT3.LensParityPhase
import AdS4CFT3.LensArea
/-! The **unsigned** geometric Dirac multiplicities on the lens.
The only singular image of the round cylinder trace is its identity,
which is exactly the universal S⁷ trace divided by k. -/
noncomputable section
namespace AdS4CFT3.LensUnsignedSeries
open Gravity HopfClifford LensDiracBasis LensSpinorBands LensSpinorCoefficientCount LensReynolds
open LensDiracCharacter LensDiracMolien LensDiracSupertrace MonogenicMultiplicity SpinorChargedPrimitive
open scoped BigOperators
local instance (k:ℕ) [NeZero k]:Fintype (HopfGroup k):=hopfFinite k

def sumN (k:ℕ) [NeZero k] (t:ℤ) (d:ℕ):ℕ:=count k t (d,false)+count k t (d,true)
def heads (k:ℕ) (t:ℤ) (d:ℕ):ℂ:=(shellCount k t d false:ℂ)+shellCount k t d true
def shifted (k:ℕ) (t:ℤ):ℕ→ℂ|0=>0|d+1=>heads k t d
def fullNum (g:Circle) (t:ℤ):ℂ:=(∑s:Weyl false,pref g t s.val)+(∑s:Weyl true,pref g t s.val)
def termNum (g:Circle) (t:ℤ):ℂ:=if (g:ℂ)=1 then 0 else fullNum g t
def total (k:ℕ) [NeZero k] (t:ℤ) (z:ℂ):ℂ:=𝔼 g:HopfGroup k, fullNum g.val t*denom g.val z
def trimmed (k:ℕ) [NeZero k] (t:ℤ) (z:ℂ):ℂ:=𝔼 g:HopfGroup k, termNum g.val t*denom g.val z
def model (d:ℕ):ℂ:=16*((d+6).choose 6:ℂ)
def correction (k:ℕ) [NeZero k] (t:ℤ) (d:ℕ):ℂ:=((sumN k t d:ℂ)-model d/(k:ℂ))/2

theorem head_series (k:ℕ) [NeZero k] (t:ℤ) {z:ℂ} (hz:‖z‖<1):HasSum (fun d:ℕ=>heads k t d*z^d) (total k t z):=by
  have h:=(upper_chiral k t false hz).add (upper_chiral k t true hz)
  convert h using 1
  · funext d;unfold heads;ring
  · unfold total fullNum;rw [←Finset.expect_add_distrib];apply Finset.expect_congr rfl;intro g _;ring
theorem shifted_series (k:ℕ) [NeZero k] (t:ℤ) {z:ℂ} (hz:‖z‖<1):HasSum (fun d:ℕ=>shifted k t d*z^d) (z*total k t z):=by
  rw [←hasSum_nat_add_iff' 1];simp only [Finset.sum_range_one,shifted,mul_zero,zero_mul,sub_zero]
  convert (head_series k t hz).mul_left z using 1;funext d;rw [pow_succ];ring
theorem full_series (k:ℕ) [NeZero k] (t:ℤ) {z:ℂ} (hz:‖z‖<1):HasSum (fun d:ℕ=>(sumN k t d:ℂ)*z^d) ((1-z)*total k t z):=by
  convert (head_series k t hz).sub (shifted_series k t hz) using 1
  · funext d
    have e:(sumN k t d:ℂ)=heads k t d-shifted k t d:=by
      cases d with
      | zero=>simp [sumN,heads,shifted,count,ground,closed]
      | succ n=>
        have f:=exact_seq k t n false;have a:=exact_seq k t n true
        simp only [Bool.not_false,Bool.not_true] at f a
        simp only [sumN,Nat.cast_add,heads,shifted];linear_combination f+a
    rw [e];ring
  · ring
theorem full_one (t:ℤ):fullNum 1 t=16:=by
  simp [fullNum,pref,show Fintype.card (Weyl false)=8 by decide,show Fintype.card (Weyl true)=8 by decide];norm_num

theorem split (k:ℕ) [NeZero k] (t:ℤ) (z:ℂ):total k t z-trimmed k t z=16*denom 1 z/(k:ℂ):=by
  classical
  unfold total trimmed;rw [←Finset.expect_sub_distrib,Fintype.expect_eq_sum_div_card,LensArea.card_hopf]
  congr 1;rw [Finset.sum_eq_single (1:HopfGroup k)]
  · change fullNum 1 t*denom 1 z-termNum 1 t*denom 1 z=_
    simp [full_one,termNum]
  · intro g _ hg;have h:(g.val:ℂ)≠1:=by intro e;apply hg;apply Subtype.ext;exact Circle.ext e
    simp [termNum,h]
  · simp
theorem corrected (k:ℕ) [NeZero k] (t:ℤ) {z:ℂ} (hz:‖z‖<1):HasSum
    (fun d:ℕ=>correction k t d*z^d) ((1-z)*trimmed k t z/2):=by
  have ss:=hasSum_choose_mul_geometric_of_norm_lt_one 6 hz
  have h:=((full_series k t hz).sub (ss.mul_left (16/(k:ℂ)))).mul_right (1/2)
  have hk:(k:ℂ)≠0:=by exact_mod_cast NeZero.ne k
  have he:1-z≠0:=by intro e;have q:z=1:=(sub_eq_zero.mp e).symm;simpa [q] using hz
  convert h using 1
  · funext d;unfold correction model;ring
  · have e:=split k t z
    unfold denom at e;simp only [Circle.coe_one,inv_one,one_mul] at e
    have H:(1-z)*(total k t z-trimmed k t z)=16/(k:ℂ)*(1/(1-z)^7):=by rw [e];field_simp [he,hk] <;> ring
    linear_combination -(1/2:ℂ)*H

end AdS4CFT3.LensUnsignedSeries
#print axioms AdS4CFT3.LensUnsignedSeries.corrected
