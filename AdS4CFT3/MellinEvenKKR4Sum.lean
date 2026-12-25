import AdS4CFT3.MellinEvenKKConvolution
import AdS4CFT3.MellinProtectedTower
/-! # Exact all-even-KK R⁴|R⁴ contribution to the ABJM one-loop highest log

Specialize the published ACR (2.14),(2.30) GFFT/R⁴ rows to p=2b+2 and
τ=2m+2, j=0. The full charge sum of two quartic vertices now collapses
to a *single explicit factorial/hypergeometric coefficient at each twist*.
The common factor of each quartic vertex is
2^(1/3)/(3^(5/3) π^(8/3) k^(2/3)); it must be squared for this cut. -/
namespace AdS4CFT3.MellinEvenKKR4Sum
open Finset MellinEvenKKConvolution MellinTwistFourOPE
noncomputable section
def f (n:ℕ):ℚ:=n.factorial
theorem fp (n:ℕ):0<f n:=by unfold f;exact_mod_cast n.factorial_pos
theorem hp (n:ℕ):0<hf n:=by exact_mod_cast MellinProtectedTower.hf_pos n
def vHead (m:ℕ):ℚ:=(2*(m:ℚ)+3)*2^(2*m+12)*f (m+2)*f (m+4)/hf (2*m+4)
def gHead (m:ℕ):ℚ:=45*hf m*f m*f (2*m+4)/(f (m+3)*hf (2*m+4)*hf (m+4))
def vCharge (b:ℕ):ℚ:=(2:ℚ)^(2*b)/f (2*b)
def gCharge (b:ℕ):ℚ:=(4:ℚ)^(2*b)*(2*(b:ℚ)+1)*(2*(b:ℚ)+2)/(f (2*b+3)*f (2*b+5))
def vTail (m b:ℕ):ℚ:=hf (m+b+4)/f (m-b)
def gTail (m b:ℕ):ℚ:=f (m+b+3)*hf (m+b+4)/(f (m-b)*hf (m-b+1))
def four (m b:ℕ):ℚ:=(-1)^(b+1)*vHead m*vCharge b*vTail m b
def free (m b:ℕ):ℚ:=gHead m*gCharge b*gTail m b
def factor (m:ℕ):ℚ:=(vHead m)^2/gHead m
theorem charge (b:ℕ):vCharge b^2/gCharge b=P 3 (2*(b:ℚ)+3):=by
  unfold vCharge gCharge
  rw [div_pow,show ((2:ℚ)^(2*b))^2=4^(2*b) by rw [pow_right_comm];norm_num]
  have f' (n:ℕ):f (n+1)=((n:ℚ)+1)*f n:=by unfold f;rw [Nat.factorial_succ];push_cast;rfl
  rw [show f (2*b+5)=((2*b:ℕ)+1:ℚ)*((2*b:ℕ)+2:ℚ)*((2*b:ℕ)+3:ℚ)*((2*b:ℕ)+4:ℚ)*((2*b:ℕ)+5:ℚ)*f (2*b) by
    simp only [show 2*b+5=(2*b+4)+1 by omega,show 2*b+4=(2*b+3)+1 by omega,
      show 2*b+3=(2*b+2)+1 by omega,show 2*b+2=(2*b+1)+1 by omega,f'];push_cast;ring]
  rw [show f (2*b+3)=((2*b:ℕ)+1:ℚ)*((2*b:ℕ)+2:ℚ)*((2*b:ℕ)+3:ℚ)*f (2*b) by
    simp only [show 2*b+3=(2*b+2)+1 by omega,show 2*b+2=(2*b+1)+1 by omega,f'];push_cast;ring]
  unfold P;push_cast
  field_simp [(fp (2*b)).ne',show 2*(b:ℚ)+1≠0 by positivity,show 2*(b:ℚ)+2≠0 by positivity] <;>ring
theorem tail (m b:ℕ):vTail m b^2/gTail m b=H (m+b+3)*H (m-b):=by
  unfold vTail gTail H
  change _=(hf (m+b+4)/f (m+b+3))*(hf (m-b+1)/f (m-b))
  field_simp [(fp _).ne',(hp _).ne'] <;>ring
theorem each (m b:ℕ):four m b^2/free m b=factor m*measure m b:=by
  have s:((-1:ℚ)^(b+1))^2=1:=by rw [pow_right_comm];norm_num
  unfold four free factor MellinEvenKKConvolution.measure;rw [←charge,mul_assoc (_^2/_) (H _) (H _),←tail]
  simp only [mul_pow,s,one_mul,div_eq_mul_inv,mul_inv_rev];ring
theorem summed (m:ℕ):∑b∈range (m+1),four m b^2/free m b=factor m*weight m:=by
  simp only [each,←mul_sum,MellinEvenKKConvolution.fold]
#print axioms summed
end
end AdS4CFT3.MellinEvenKKR4Sum
