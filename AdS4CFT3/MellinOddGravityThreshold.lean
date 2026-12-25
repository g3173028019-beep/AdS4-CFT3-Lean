import AdS4CFT3.MellinOddGravitySource
/-! # Spin-zero odd Einstein KK threshold in signed OPE normalization

The independently computed bulk Mellin rows fix every first-shell
three-point-product coefficient. These mixed OPE products need not be
positive; the sign is held fixed in the same source convention as the
five contact D-bar functions and the independently resummed odd cut. -/
namespace AdS4CFT3.MellinOddGravityThreshold
open Real MellinOddKKR4 MellinOddKKThreshold MellinEvenKKR4Physical MellinOddKKAllOPE
open MellinOddGravitySource
noncomputable section
def G (b:ℕ):ℝ:=sgn b*16*dy (o b)*(o b)^2*Gamma (o b/2)/(sqrt π*Gamma ((o b+1)/2))
theorem joined (b:ℕ):source b=((W b*G b:ℝ):ℂ):=by
  rw [source_eq];apply congrArg ((↑):ℝ→ℂ)
  have hp:1<o b:=by unfold o;linarith [Nat.cast_nonneg (α:=ℝ) b]
  have aa:MellinOddGravityTower.a b=o b/2+2:=by unfold MellinOddGravityTower.a MellinOddGravityTower.B o;ring
  have bb:MellinOddGravityTower.B b=(o b+3)/2:=by unfold MellinOddGravityTower.B o;ring
  have ga:0<Gamma (o b/2+2):=Gamma_pos_of_pos (by linarith)
  have gb:0<Gamma ((o b+3)/2):=Gamma_pos_of_pos (by linarith)
  have b0:0<Gamma ((o b-1)/2):=Gamma_pos_of_pos (by linarith)
  have hplus:Gamma ((o b+1)/2)=(o b-1)/2*Gamma ((o b-1)/2):=by
    rw [show (o b+1)/2=(o b-1)/2+1 by ring,Gamma_add_one (by linarith)]
  have gp:Gamma (o b/2+1)=(o b/2)*Gamma (o b/2):=Gamma_add_one (by linarith)
  have pw:(4:ℝ)^(2*b+7)=256*dy (o b)^2:=by
    rw [dyn,←show (2:ℝ)^2=4 by norm_num,←pow_mul,←pow_mul]
    rw [show 2*(2*b+7)=(2*b+3)*2+8 by omega,pow_add];norm_num;ring
  unfold MellinOddGravityTower.answer
  rw [aa,bb,show 1-(o b/2+2)= -1-o b/2 by ring,show 2*(o b/2+2)=o b+4 by ring,
    dnorm _ hp]
  change 2*K b*Gamma (-1-o b/2)/π*(2*Gamma (o b/2+2)^2*Gamma ((o b+3)/2)/
    (4*dy (o b)*(o b+3)*Gamma ((o b+3)/2)*Gamma (o b/2+2)/sqrt π))=_
  have expr:Gamma (-1-o b/2)=sgn b*π/Gamma (o b/2+2):=(eq_div_iff ga.ne').2 (reflection b)
  rw [expr]
  unfold G W K
  rw [gp,hplus,pw]
  field_simp [(dpos _).ne',(sqrt_pos.mpr pi_pos).ne',ga.ne',gb.ne',b0.ne',pi_ne_zero,
    show o b+3≠0 by linarith,show o b-1≠0 by linarith]
  ring_nf
  all_goals rw [sq_sqrt pi_nonneg] <;>ring
theorem infer (b:ℕ)(v:ℂ)(row:source b=(W b:ℂ)*v):v=(G b:ℂ):=by
  rw [joined,Complex.ofReal_mul] at row
  exact (mul_left_cancel₀ (by exact_mod_cast (wt b).ne':(W b:ℂ)≠0) row).symm
theorem rational (b:ℕ):G b=sgn b*16*2^(2*b+3)*(o b)^2*
    (MellinTwistFourOPE.hf (b+1):ℝ)/(MellinEvenKKR4Sum.f (b+1):ℝ):=by
  unfold G;rw [dyn,gh (b+1) (by unfold o;push_cast;ring),gf (b+1) (by unfold o;push_cast;ring)]
  field_simp [(sqrt_pos.mpr pi_pos).ne'] <;>ring
theorem first_three:G 0= -576 ∧ G 1=4800 ∧ G 2= -31360:=by
  simp only [rational];norm_num [sgn,o,MellinTwistFourOPE.hf,MellinEvenKKR4Sum.f,Nat.factorial,Nat.doubleFactorial]
#print axioms joined
#print axioms first_three
end
end AdS4CFT3.MellinOddGravityThreshold
