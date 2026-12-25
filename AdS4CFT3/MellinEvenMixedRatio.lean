import AdS4CFT3.MellinEvenMixedInversion
/-! # Finite even-charge mixed optical weight, including the curvature remainder

Separating the two primary-source masters: the hypergeometric component
has exactly the same universal quadratic in the physical twist as on odd
shells, while the digamma piece is a nonzero finite-radius correction.
Each expression is in cT-stripped conventions for k=1; changing the
single R⁴ Wilson coefficient rescales both components linearly. -/
namespace AdS4CFT3.MellinEvenMixedRatio
open Real Finset MellinEvenMixedInversion MellinOddKKChu MellinEvenKKR4Physical
open MellinEvenKKR4Sum
open MellinOddKKSource (rising)
open MellinTwistFourOPE (hf)
noncomputable section
def d (m:ℕ):ℚ:=10*(m:ℚ)^2+45*m+38
def correction (m:ℕ):ℚ:=let r:ℚ:=m;9*hf m^2*(2*r+1)*(2*r+3)/
    (224*f m^2*(r+1)^2*(r+2)^2*(r+3)*(r+4))
def c (b:Bool)(m:ℕ):ℚ:=if b then d m/112 else correction m
theorem sc (r:ℕ):scale r=MellinEvenKKFromBulk.W 0 r*(f (2*r+5):ℝ)/(f (r+2):ℝ)^4:=by
  have v:=MellinEvenKKFromBulk.scalar_block 0 r
  dsimp only at v
  rw [show MellinKKContactTransform.T (ch 0) r=ch r by unfold MellinKKContactTransform.T ch;norm_num;ring,
    gf (2*r+5) (by unfold ch;push_cast;ring),gf (r+2) (by unfold A ch;push_cast;ring)] at v
  exact v.symm
def core (b:Bool)(r:ℕ):ℝ:=let F:ℕ→ℝ:=fun n=>(f n:ℝ);let h:ℕ→ℝ:=fun n=>(hf n:ℝ)
  (if b then 6*524288/315*h (r+4)*F (r+4)/(F r*h (2*r+4)*h r*24)
   else 6*1024/105*h (r+4)*h (r+2)/(F r*h (2*r+4)*F (r+2)*(3/4)))*
  physP b r/(MellinEvenKKFromBulk.W 0 r*F (2*r+5)/F (r+2)^4)
theorem reduce (b:Bool)(r:ℕ):4*π^2*packed b r/scale r=C₄ 1*core b r:=by
  have fn:(r.factorial:ℝ)=(f r:ℝ):=rfl
  have ss:sqrt π≠0:=(sqrt_pos.mpr pi_pos).ne'
  rw [sc];unfold packed C MellinOddKKChu.val S core;dsimp only
  rw [gh (2*r+4) (by push_cast;ring),gh (r+4) (by push_cast;ring),fn]
  cases b
  · simp only [Bool.false_eq_true,ite_false,H]
    rw [gh (r+2) (by push_cast;ring),gf (r+2) (by push_cast;ring),gh 2 (by norm_num;ring)]
    have h2:(hf 2:ℝ)=3/4:=by norm_num [hf,Nat.doubleFactorial]
    rw [h2];simp only [div_eq_mul_inv,mul_inv_rev,inv_pow,mul_pow]
    field_simp [pi_ne_zero,ss] <;>ring
  · simp only [ite_true,H]
    rw [gf (r+4) (by push_cast;ring),gh r (by push_cast;ring),gf 4 (by norm_num;ring)]
    have f4:(f 4:ℝ)=24:=by norm_num [f,Nat.factorial]
    rw [f4];simp only [div_eq_mul_inv,mul_inv_rev,inv_pow,mul_pow]
    field_simp [pi_ne_zero,ss] <;>ring
theorem fs (r j:ℕ):((f (r+j)):ℝ)=rising j ((r:ℝ)+1)*(f r:ℝ):=by
  induction j with
  | zero=>simp [rising]
  | succ j ih=>rw [←Nat.add_assoc,MellinKKPhaseGrowth.fs (r+j),rising];push_cast;rw [ih];ring
theorem hs (r j:ℕ):((hf (r+j)):ℝ)=rising j ((r:ℝ)+1/2)*(hf r:ℝ):=by
  induction j with
  | zero=>simp [rising]
  | succ j ih=>rw [←Nat.add_assoc,MellinDescendantWeights.hf_succ (r+j),rising];push_cast;rw [ih];ring
theorem cores (b:Bool)(r:ℕ):core b r=((factor r*c b r:ℚ):ℝ):=by
  have p:(4:ℝ)^(2*r+6)=4096*((2:ℝ)^(2*r))^2:=by
    rw [←show (2:ℝ)^2=4 by norm_num,←pow_mul,←pow_mul,show 2*(2*r+6)=(2*r)*2+12 by omega,pow_add];norm_num;ring
  have v:(2:ℝ)^(2*r+12)=4096*(2:ℝ)^(2*r):=by rw [pow_add];ring
  have h (i:ℕ):0<(hf i:ℝ):=by exact_mod_cast MellinEvenKKR4Sum.hp _
  have f₀ (i:ℕ):0<(f i:ℝ):=by exact_mod_cast fp _
  unfold core factor vHead gHead c correction d physP baseP MellinEvenKKFromBulk.W MellinKKContactTransform.T ch
  simp only [Nat.cast_zero,mul_zero,zero_add,Nat.zero_add]
  have hr:0≤(r:ℝ):=Nat.cast_nonneg _
  have zz:0<(2:ℝ)^(2*r):=by positivity
  have wt:2+2*(r:ℝ)-1≠0:=by linarith
  cases b <;>simp only [Bool.false_eq_true,ite_false,ite_true,mul_one] <;>push_cast <;>
    simp only [p,v,fs r 4,fs r 3,fs r 2,fs (2*r) 4,fs (2*r) 5,hs r 4,hs r 2,hs (2*r) 4] <;>
    norm_num only [rising,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,add_zero,mul_one,Nat.cast_mul] <;>
    field_simp (disch := first | positivity | linarith | exact (h _).ne' | exact (f₀ _).ne') <;>ring_nf
  all_goals field_simp (disch := first | positivity | linarith | exact (h _).ne' | exact (f₀ _).ne') <;>ring
def DD (r:ℕ):ℝ:=4*π^2*log2 r
theorem total (r:ℕ):DD r=C₄ 1*(factor r:ℝ)*((correction r+d r/112:ℚ):ℝ):=by
  have h (b:Bool):4*π^2*packed b r/scale r=C₄ 1*((factor r*c b r:ℚ):ℝ):=by rw [reduce,cores]
  unfold DD log2;rw [mul_div_assoc' (4*π^2),mul_add,add_div,h false,h true];simp [c];ring
#print axioms total
end
end AdS4CFT3.MellinEvenMixedRatio
