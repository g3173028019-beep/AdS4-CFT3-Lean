import AdS4CFT3.TwistedGeneralLevelPhaseLaw
import AdS4CFT3.TwistedVacuumWallCost
/-! At level k the diagonal near-wall force is controlled by k|r|,
with the same microscopic logarithmic wall penalty. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Finset Set Real
private theorem level_sin_quarter_lt:Real.sin (Real.pi/4)<1:=by
  rw [←Real.sin_pi_div_two];apply Real.strictMonoOn_sin <;>first |constructor <;>linarith [Real.pi_pos] |linarith [Real.pi_pos]
theorem level_wallMargin_pos {N:ℕ}{t:ℝ}{w:Point N}(S:State t w)(i:Fin N):0<wallMargin w i:=sub_pos.mpr (abs_lt.mpr (angles S i))
private theorem small_angle_force (s:ℝ){e:ℝ}(en:0≤e)(et:e≤Real.pi/4):A s e≤wallSlope*e:=by
  have ha:angle e:=by constructor <;>linarith [Real.pi_pos]
  obtain ⟨pu,pv⟩:=A_factors_pos s ha
  have si:Real.sin e≤Real.sin (Real.pi/4):=Real.strictMonoOn_sin.monotoneOn (by constructor <;>linarith [Real.pi_pos]) (by constructor <;>linarith [Real.pi_pos]) et
  have d:1-Real.sin (Real.pi/4)≤Real.cosh s-Real.sin e:=by linarith [Real.one_le_cosh s]
  have u:0≤Real.sin e:=Real.sin_nonneg_of_mem_Icc ⟨en,by linarith [Real.pi_pos]⟩
  unfold A;calc
    _≤(Real.cosh s+Real.sin e)/(Real.cosh s-Real.sin e)-1:=Real.log_le_sub_one_of_pos (div_pos pu pv)
    _=2*Real.sin e/(Real.cosh s-Real.sin e):=by field_simp [pv.ne'] <;>ring
    _≤2*e/(1-Real.sin (Real.pi/4)):=div_le_div₀ (by positivity) (by linarith [Real.sin_le en]) (sub_pos.mpr level_sin_quarter_lt) d
    _=wallSlope*e:=by unfold wallSlope;ring
private theorem diag_force {x e:ℝ}(xp:0≤x)(ep:0<e)(xe:x+e=Real.pi/4):
    Real.log (1/e)≤A 0 (2*x)/2+Real.log 2:=by
  have eb:e≤Real.pi/4:=by linarith
  have ci:1/2≤Real.cos e:=by
    rw [←Real.cos_pi_div_three];apply Real.cos_le_cos_of_nonneg_of_le_pi ep.le (by linarith [Real.pi_pos]);linarith [Real.pi_pos]
  have si:0<Real.sin e:=Real.sin_pos_of_pos_of_lt_pi ep (by linarith [Real.pi_pos])
  have cp:0<Real.cos e:=by linarith
  have trig:Real.sin (2*x)=Real.cos (2*e):=by rw [show 2*x=Real.pi/2-2*e by linarith,Real.sin_pi_div_two_sub]
  have exp:A 0 (2*x)=2*Real.log (Real.cos e/Real.sin e):=by
    unfold A;rw [Real.cosh_zero,trig,Real.cos_two_mul]
    have u:1+(2*Real.cos e^2-1)=2*Real.cos e^2:=by ring
    have v:1-(2*Real.cos e^2-1)=2*Real.sin e^2:=by nlinarith [Real.sin_sq_add_cos_sq e]
    rw [u,v,show 2*Real.cos e^2/(2*Real.sin e^2)=(Real.cos e/Real.sin e)^2 by field_simp <;>ring,Real.log_pow];push_cast;rfl
  have ratio:1/e≤2*(Real.cos e/Real.sin e):=by
    rw [←mul_div_assoc];apply (div_le_div_iff₀ ep si).mpr;nlinarith [mul_nonneg ep.le (sub_nonneg.mpr ci),Real.sin_le ep.le]
  have z:=Real.log_le_log (by positivity:0<1/e) ratio
  rw [Real.log_mul (by norm_num : (2:ℝ)≠0) (div_ne_zero cp.ne' si.ne')] at z;rw [exp];linarith
private theorem row_diag {N:ℕ}(i:Fin N)(f s:Fin N→ℝ)(si:s i=0)(ff:allowed f)(fi:0≤f i):
    A 0 (2*f i)≤(∑j,A (s j) (f i+f j))+(N:ℝ)*wallSlope*(Real.pi/4-f i):=by
  let e:=Real.pi/4-f i;have ep:0<e:=sub_pos.mpr (ff i).2
  have eb:e≤Real.pi/4:=by unfold e;linarith
  have mn:angle (-e):=by constructor <;>linarith [Real.pi_pos]
  have E(j:Fin N):0≤A (s j) (f i+f j)+wallSlope*e:=by
    have h: -e≤f i+f j:=by unfold e;linarith [(ff j).1]
    have l:=(A_increasing (s j)).monotoneOn mn (allowed_pair ff i j) h
    rw [A_odd] at l;linarith [small_angle_force (s j) ep.le eb]
  have H:=single_le_sum (s:=univ) (f:=fun j=>A (s j) (f i+f j)+wallSlope*e) (fun j _=>E j) (mem_univ i)
  rw [si,←two_mul,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at H
  change A 0 (2*f i)≤(∑j,A (s j) (f i+f j))+(N:ℝ)*wallSlope*e;linarith [mul_nonneg wallSlope_pos.le ep.le]
theorem level_diagonal_margin_cost {N K:ℕ}(kp:0<K){w:Point N}(S:State (levelTime K kp) w)(i:Fin N):
    Real.log (1/wallMargin w i)≤(K:ℝ)*|rpart w i|/2+(N:ℝ)*wallSlope*wallMargin w i/2+Real.log 2:=by
  let r:=rpart w;let a:=apart w;let e:=wallMargin w i
  have ep:0<e:=level_wallMargin_pos S i
  have E:Real.log (1/e)≤A 0 (2*|a i|)/2+Real.log 2:=diag_force (abs_nonneg _) ep (by dsimp [e,a,wallMargin];ring)
  have eq0:=real_eq S i
  change r i=(K:ℝ)⁻¹*(∑j,A (r i-r j) (a i+a j)) at eq0
  have kn:(K:ℝ)≠0:=by exact_mod_cast kp.ne'
  rw [←mul_comm,←div_eq_mul_inv] at eq0
  have eq:(K:ℝ)*r i=∑j,A (r i-r j) (a i+a j):=by simpa [mul_comm] using (eq_div_iff kn).mp eq0
  have H:A 0 (2*|a i|)≤(K:ℝ)*|r i|+(N:ℝ)*wallSlope*e:=by
    rcases le_or_gt 0 (a i) with pos|neg
    · have Q:=row_diag i a (fun j=>r i-r j) (sub_self _) (angles S) pos;rw [←eq] at Q
      rw [abs_of_nonneg pos];dsimp [e,wallMargin];change _≤(K:ℝ)*|r i|+(N:ℝ)*wallSlope*(Real.pi/4-|a i|)
      rw [abs_of_nonneg pos];linarith [mul_le_mul_of_nonneg_left (le_abs_self (r i)) (Nat.cast_nonneg (α:=ℝ) K)]
    · let f:=fun j=> -a j
      have ok:allowed f:=by intro j;constructor <;>dsimp [f] <;>linarith [(angles S j).1,(angles S j).2]
      have Q:=row_diag i f (fun j=>r i-r j) (sub_self _) ok (neg_nonneg.mpr neg.le)
      have ae(j:Fin N):A (r i-r j) (f i+f j)= -A (r i-r j) (a i+a j):=by unfold f;rw [←neg_add,A_odd]
      simp_rw [ae] at Q;rw [sum_neg_distrib,←eq] at Q
      rw [abs_of_neg neg];change _≤(K:ℝ)*|r i|+(N:ℝ)*wallSlope*(Real.pi/4-|a i|);rw [abs_of_neg neg];dsimp [f] at Q
      linarith [mul_le_mul_of_nonneg_left (neg_le_abs (r i)) (Nat.cast_nonneg (α:=ℝ) K)]
  change Real.log (1/e)≤(K:ℝ)*|r i|/2+(N:ℝ)*wallSlope*e/2+Real.log 2;linarith

#print axioms level_diagonal_margin_cost
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
