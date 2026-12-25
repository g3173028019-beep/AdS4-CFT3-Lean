import AdS4CFT3.LensDiracMolien
/-! Weyl supercharacter and the complete signed Dirac generating
function for every lens order and spin/character twist. -/
noncomputable section
namespace AdS4CFT3.LensDiracSupertrace
open Gravity HopfClifford LensSpinorSections MonogenicMultiplicity LensDiracCharacter LensDiracMolien
open LensSpinorBands LensReynolds HopfWeightedDensity
open scoped BigOperators
local instance (k:ℕ) [NeZero k]:Fintype (HopfGroup k):=hopfFinite k

def pref (g:Circle) (t:ℤ) (s:State):ℂ:=(g:ℂ)^(-(t+HopfClifford.weight s))
def numerator (g:Circle) (t:ℤ):ℂ:= -((g:ℂ)^(-t-2))*(1-(g:ℂ))^4
theorem exterior (g:ℂ):(∑s:State,(-g)^s.card)=(1-g)^4:=by
  simpa [sub_eq_add_neg] using (Finset.prod_one_add (s:=(Finset.univ:Finset Slot)) (f:=fun _=>-g)).symm

theorem split_sum (f:State→ℂ):(∑s:Weyl false,f s.val)-(∑s:Weyl true,f s.val)=∑s:State,spinSign (bit s)*f s:=by
  have e (b:Bool):(∑s:Weyl b,f s.val)=∑s:State,if bit s=b then f s else 0:=by
    rw [←Finset.sum_subtype (Finset.univ.filter (fun s:State=>bit s=b)) (by simp) f,Finset.sum_filter]
  rw [e,e,←Finset.sum_sub_distrib];apply Finset.sum_congr rfl;intro s _;cases h:bit s <;> simp [spinSign]

theorem sign (s:State):spinSign (bit s)= -((-1:ℂ)^s.card):=by
  rcases Nat.even_or_odd s.card with e|o
  · simp [bit,spinSign,e,e.neg_one_pow]
  · have n:¬Even s.card:=by rintro ⟨a,ha⟩;obtain ⟨b,hb⟩:=o;omega
    simp [bit,spinSign,n,o.neg_one_pow]

theorem phase (g:Circle) (t:ℤ) (s:State):pref g t s=(g:ℂ)^(-t-2)*(g:ℂ)^s.card:=by
  unfold pref HopfClifford.weight;rw [←zpow_natCast,←zpow_add₀ (Circle.coe_ne_zero _)]
  congr 1;ring

theorem super (g:Circle) (t:ℤ):(∑s:Weyl false,pref g t s.val)-(∑s:Weyl true,pref g t s.val)=numerator g t:=by
  rw [split_sum]
  calc
    _ = ∑s:State,-((g:ℂ)^(-t-2))*(-(g:ℂ))^s.card:=by
      apply Finset.sum_congr rfl;intro s _;rw [sign,phase,←neg_one_mul (g:ℂ),mul_pow];ring
    _ = _:=by rw [←Finset.mul_sum,exterior];rfl

def images (k:ℕ) [NeZero k] (t:ℤ) (z:ℂ):ℂ:=𝔼 g:HopfGroup k,numerator g.val t*denom g.val z

theorem upper_chiral (k:ℕ) [NeZero k] (t:ℤ) (b:Bool) {z:ℂ} (hz:‖z‖<1):HasSum
    (fun d:ℕ=>(shellCount k t d b:ℂ)*z^d) (𝔼 g:HopfGroup k,(∑s:Weyl b,pref g.val t s.val)*denom g.val z):=by
  have h:=hasSum_sum (fun (s:Weyl b) (_:s∈Finset.univ)=>component k t s.val hz)
  convert h using 1
  · funext d;rw [shell_character,Finset.sum_mul]
  · simp_rw [Finset.sum_mul];rw [Finset.expect_sum_comm];rfl

theorem upper_series (k:ℕ) [NeZero k] (t:ℤ) {z:ℂ} (hz:‖z‖<1):HasSum (fun d:ℕ=>upper k t d*z^d) (images k t z):=by
  have h:=(upper_chiral k t false hz).sub (upper_chiral k t true hz)
  convert h using 1
  · funext d;unfold upper;ring
  · unfold images;rw [←Finset.expect_sub_distrib];apply Finset.expect_congr rfl;intro g _
    rw [←sub_mul,super]

def previous (k:ℕ) (t:ℤ):ℕ→ℂ|0=>0|d+1=>upper k t d
theorem previous_sum (k:ℕ) [NeZero k] (t:ℤ) {z:ℂ} (hz:‖z‖<1):HasSum (fun d:ℕ=>previous k t d*z^d) (z*images k t z):=by
  rw [←hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one,previous,mul_zero,zero_mul,sub_zero]
  convert (upper_series k t hz).mul_left z using 1;funext d;rw [pow_succ];ring

theorem signed_series (k:ℕ) [NeZero k] (t:ℤ) {z:ℂ} (hz:‖z‖<1):HasSum
    (fun d:ℕ=>imbalance k t d*z^d) ((1+z)*images k t z):=by
  convert (upper_series k t hz).add (previous_sum k t hz) using 1
  · funext d;cases d with
    | zero=>simp [previous,zero]
    | succ d=>rw [succ,previous];ring
  · ring

end AdS4CFT3.LensDiracSupertrace
#print axioms AdS4CFT3.LensDiracSupertrace.signed_series
