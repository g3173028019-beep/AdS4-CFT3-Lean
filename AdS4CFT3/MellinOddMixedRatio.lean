import AdS4CFT3.MellinOddMixedInversion
/-! # Finite odd-twist R|R⁴/R⁴|R⁴ optical ratio, and first-shell closure -/
namespace AdS4CFT3.MellinOddMixedRatio
open Real Finset MellinOddMixedInversion MellinOddKKR4 MellinOddKKThreshold
open MellinEvenKKR4Physical MellinEvenKKR4Sum
open MellinTwistFourOPE (hf)
noncomputable section
def d (r:ℕ):ℚ:=10*(r:ℚ)^2+55*r+63
def Q (r:ℕ):ℚ:=vO r^2/gO r*d r/224
def rawQ (r:ℕ):ℝ:=65536/315*(hf (r+5):ℝ)*(f (r+4):ℝ)*(hf (r+3):ℝ)^4*PB r/
  ((f r:ℝ)*(hf (2*r+5):ℝ)*(hf (r+1):ℝ)*(f (2*r+6):ℝ)*W r)
theorem realQ (r:ℕ):mixed r=π^2*C₄ 1*rawQ r:=by
  unfold mixed packed constant MellinOddKKAllOPE.scalar MellinOddKKDiagonal.t MellinOddKKChu.A
    MellinOddKKChu.val S H rawQ
  simp only [Nat.zero_add]
  rw [gh (2*r+5) (by push_cast;ring),gh (r+5) (by push_cast;ring),gf (r+4) (by push_cast;ring),
    gh (r+1) (by push_cast;ring),gf 4 (by push_cast;ring),
    gf (2*r+6) (by unfold o;push_cast;ring),gh (r+3) (by unfold o;push_cast;ring)]
  have F:(f 4:ℝ)=24:=by norm_num [f,Nat.factorial]
  have eq:(r.factorial:ℝ)=(f r:ℝ):=rfl
  rw [F,eq]
  have z:sqrt π≠0:=(sqrt_pos.mpr pi_pos).ne'
  have ha:(hf (r+3):ℝ)≠0:=by exact_mod_cast (hp _).ne'
  simp only [div_eq_mul_inv,mul_inv_rev,inv_pow,mul_pow]
  generalize hq:sqrt π=v at z ⊢
  have zz:=sq_sqrt pi_nonneg;rw [hq] at zz;rw [←zz]
  field_simp [z,ha] <;>ring
theorem FQ (r:ℕ):rawQ r=(Q r:ℝ):=by
  have fac (i:ℕ):((f (i+1)):ℝ)=((i:ℝ)+1)*(f i:ℝ):=by rw [MellinKKPhaseGrowth.fs];push_cast;rfl
  have h4:((hf (r+4)):ℝ)=((r:ℝ)+7/2)*(hf (r+3):ℝ):=by rw [MellinDescendantWeights.hf_succ (r+3)];push_cast;ring
  have h5:((hf (r+5)):ℝ)=((r:ℝ)+9/2)*((r:ℝ)+7/2)*(hf (r+3):ℝ):=by rw [MellinDescendantWeights.hf_succ (r+4)];push_cast;rw [h4];ring
  have pw:(4:ℝ)^(2*r+7)=256*((2:ℝ)^(2*r+3))^2:=by
    rw [←show (2:ℝ)^2=4 by norm_num,←pow_mul,←pow_mul,
      show 2*(2*r+7)=(2*r+3)*2+8 by omega,pow_add];norm_num;ring
  have pO:(2:ℝ)^(2*r+13)=1024*(2:ℝ)^(2*r+3):=by rw [show 2*r+13=(2*r+3)+10 by omega,pow_add];ring
  unfold rawQ Q W vO gO d PB o;push_cast
  rw [pw,h5,h4,fac (2*r+5),pO];push_cast
  -- keep the shared Gamma/factorial atoms opaque to polynomial normalization
  have nzh (i:ℕ):(hf i:ℝ)≠0:=by exact_mod_cast (hp i).ne'
  have nzf (i:ℕ):(f i:ℝ)≠0:=by exact_mod_cast (fp i).ne'
  have ht:0≤(r:ℝ):=Nat.cast_nonneg _
  have poW:0<2*(r:ℝ)+3-1:=by linarith
  have poX:0<2*(r:ℝ)+3+3:=by linarith
  field_simp [nzh,nzf,poW.ne',poX.ne',show (2:ℝ)^(2*r+3)≠0 by positivity,
    show (r:ℝ)+7/2≠0 by positivity,show (r:ℝ)+9/2≠0 by positivity,
    show 2*(r:ℝ)+5+1≠0 by positivity] <;>ring_nf
  all_goals field_simp (disch := positivity) <;>ring
theorem normalized (r:ℕ):mixed r=π^2*C₄ 1*(Q r:ℝ):=by rw [realQ,FQ]
theorem first:mixed 0=1828915200*π^2*C₄ 1 ∧ mixed 0=
    2*MellinOddGravityThreshold.G 0*ope 0 0/freeΓ (o 0) (o 0):=by
  have q:Q 0=1828915200:=by decide +kernel
  rw [normalized,q,MellinOddGravityThreshold.first_three.1,MellinUnorbifoldedOptical.first_shell.1,
    MellinUnorbifoldedOptical.first_shell.2.1];push_cast;constructor <;>ring
theorem mixed_two_cuts (r:ℕ):2*mixed r=
    MellinUnorbifoldedOptical.oddDD r 1*(d r:ℝ)/(56*π^2*C₄ 1*MellinOddKKPhase.massO r):=by
  rw [normalized,MellinUnorbifoldedOptical.oddrow,MellinOddKKPhase.normalized]
  unfold Q;push_cast
  have cp:0<C₄ 1:=by unfold C₄;positivity
  field_simp [pi_ne_zero,cp.ne',(MellinOddKKPhase.positive r).ne'] <;>ring
#print axioms first
#print axioms mixed_two_cuts
end
end AdS4CFT3.MellinOddMixedRatio
