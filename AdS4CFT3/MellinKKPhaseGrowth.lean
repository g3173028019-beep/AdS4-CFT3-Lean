import AdS4CFT3.MellinKKPhaseInverse
import Mathlib.Analysis.Real.Pi.Wallis
/-! # Absolute growth of the normalized eleven-dimensional inelastic cut

The p=2 elastic tree mean is an eighth-degree polynomial in the twist.
Its share of the complete squared tree contribution is the inverse of
a seventh-degree polynomial times the Wallis product. This separates
tree growth from the seven-dimensional KK sum without conflating a
squared mean with an OPE weighted second moment. -/
namespace AdS4CFT3.MellinKKPhaseGrowth
open Real MellinTwistFourOPE MellinEvenKKR4Physical MellinEvenKKR4Sum MellinEvenKKConvolution
noncomputable section
theorem fs (j:ℕ):f (j+1)=((j:ℚ)+1)*f j:=by unfold f;rw [Nat.factorial_succ];push_cast;rfl
theorem double (m:ℕ):f (2*m)=(4:ℚ)^m*f m*hf m:=by
  induction m with
  | zero=>norm_num [f,hf,Nat.doubleFactorial,Nat.factorial]
  | succ m ih=>
    rw [show 2*(m+1)=(2*m+1)+1 by omega,fs,fs,fs m,MellinDescendantWeights.hf_succ,ih,pow_succ]
    push_cast;ring
theorem g0 (m:ℕ):free m 0=hf m*f (2*m+4)/(8*hf (2*m+4)*hf (m+1)):=by
  simp only [free,gHead,gCharge,gTail,Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.sub_zero,
    Nat.cast_zero,mul_zero,zero_add,pow_zero,one_mul]
  norm_num only [show f 3=6 by decide,show f 5=120 by decide]
  field_simp [(fp _).ne',(hp _).ne'] <;>ring
def pol (m:ℕ):ℚ:=let j:ℚ:=m;
  -4096*(j+1)*(j+2)*(j+3)*(j+4)*(j+1/2)*(j+3/2)*(j+5/2)*(j+7/2)
theorem roots (m:ℕ):four m 0=pol m*free m 0:=by
  rw [g0];simp only [four,vHead,vCharge,vTail,Nat.mul_zero,Nat.add_zero,Nat.sub_zero,pow_zero,
    show f 0=1 by decide,one_div,one_pow,mul_one]
  have shift (j:ℕ):f (j+4)=((j:ℚ)+4)*(j+3)*(j+2)*(j+1)*f j:=by
    rw [fs (j+3),fs (j+2),fs (j+1),fs];push_cast;ring
  rw [shift (2*m),shift m,fs (m+1),fs m,double m,
    MellinDescendantWeights.hf_succ (m+3),MellinDescendantWeights.hf_succ (m+2),
    MellinDescendantWeights.hf_succ (m+1),MellinDescendantWeights.hf_succ m,
    show (2:ℚ)^(2*m+12)=4^m*4096 by rw [pow_add,pow_mul];norm_num]
  unfold pol;push_cast
  field_simp [(fp _).ne',(hp _).ne',show (m:ℚ)+1/2≠0 by positivity] <;>ring
theorem W (m:ℕ):Wallis.W m*(H m:ℝ)^2=(2*(m:ℝ)+1)/4:=by
  have d:=congrArg (fun u:ℚ=>(u:ℝ)) (double m)
  unfold f at d;push_cast at d
  rw [Wallis.W_eq_factorial_ratio,d,show (2:ℝ)^(4*m)=((4:ℝ)^m)^2 by rw [pow_right_comm,pow_mul];norm_num]
  unfold H;rw [MellinDescendantWeights.hf_succ];push_cast
  field_simp [show (4:ℝ)^m≠0 by positivity,show (m.factorial:ℝ)≠0 by positivity,
    (MellinProtectedTower.hf_pos m).ne',show 2*(m:ℝ)+1≠0 by positivity] <;>ring
def D (m:ℕ):ℚ:=let j:ℚ:=m;(j+1)^2*(j+2)^2*(j+3)^2*(j+4)
theorem ratio₀ (m:ℕ):Wallis.W m*(D m:ℝ)*(MellinEvenKKConvolution.measure m 0:ℝ)=144*(weight m:ℝ):=by
  have shift:(m+1:ℚ)*(m+2)*(m+3)*H (m+3)=(m+3/2)*(m+5/2)*(m+7/2)*H m:=by
    have a:=Hsucc (m+2);have b:=Hsucc (m+1);have c:=Hsucc m;push_cast at a b c
    linear_combination ((m:ℚ)+1)*(m+2)*a+((m:ℚ)+1)*(m+7/2)*b+((m:ℚ)+5/2)*(m+7/2)*c
  have z:=congrArg (fun u:ℚ=>(u:ℝ)) shift;push_cast at z
  have w:=W m
  unfold D MellinEvenKKConvolution.measure weight;norm_num only [Nat.add_zero,Nat.sub_zero,Nat.cast_zero,mul_zero,zero_add]
  rw [show MellinEvenKKConvolution.P 3 3=360 by norm_num [MellinEvenKKConvolution.P]];push_cast
  linear_combination 360*Wallis.W m*((m:ℝ)+1)*(m+2)*(m+3)*(m+4)*(H m:ℝ)*z+
    360*((m:ℝ)+1)*(m+2)*(m+3)*(m+4)*(m+3/2)*(m+5/2)*(m+7/2)*w
def mean (m:ℕ)(k:ℝ):ℝ:=treeΓ 0 (ch 0) (ch m) k/freeΓ (ch 0) (ch m)
def second (m:ℕ)(k:ℝ):ℝ:=8*coefficient k m/freeΓ (ch 0) (ch m)
theorem positive0 (m:ℕ):0<free m 0:=by rw [g0];have :=hp m;have :=fp (2*m+4);have :=hp (2*m+4);have :=hp (m+1);positivity
theorem first (m:ℕ)(k:ℝ):mean m k=C₄ k*(pol m:ℝ):=by
  unfold mean;rw [tree_real m 0 (by omega),free_real m 0 (by omega),roots];push_cast
  field_simp [show (free m 0:ℝ)≠0 by exact_mod_cast (positive0 m).ne']
theorem share (m:ℕ)(k:ℝ):second m k*MellinKKPhaseInverse.rate m 0=(mean m k)^2:=by
  have w:0<(weight m:ℝ):=by unfold weight;push_cast;positivity
  have a:=congrArg (fun u:ℚ=>(u:ℝ)) (each m 0);push_cast at a
  unfold mean second MellinKKPhaseInverse.rate
  rw [tree_real m 0 (by omega),free_real m 0 (by omega),physical];push_cast
  field_simp [(show (free m 0:ℝ)≠0 by exact_mod_cast (positive0 m).ne'),w.ne'] at a ⊢
  linear_combination -(C₄ k)^2*a
theorem all (m:ℕ)(k:ℝ):second m k=(mean m k)^2*Wallis.W m*(D m:ℝ)/144:=by
  have a:=ratio₀ m;have b:=share m k;unfold MellinKKPhaseInverse.rate at b
  have w:0<(weight m:ℝ):=by unfold weight;push_cast;positivity
  field_simp [w.ne'] at b
  apply mul_right_cancel₀ (b:=(weight m:ℝ)) w.ne'
  linear_combination -second m k*a/144+Wallis.W m*(D m:ℝ)*b/144
#print axioms all
end
end AdS4CFT3.MellinKKPhaseGrowth
