import AdS4CFT3.MellinEvenKKR4Sum
import AdS4CFT3.MellinEvenKKAllCut
/-! # Physically normalized c_T^(−10/3) R⁴|R⁴ closed form

The ACR 2107.10274 (2.14),(2.30) Gamma expressions are the *input*
GFFT scalar norm and tree R⁴ insertion. We reduce them to the rational
rows, sum every allowed internal p≤τ, and thus obtain a strictly positive
highest-log R⁴|R⁴ coefficient at each even twist. No mixing eigenvalue
or joint diagonalization is used. -/
namespace AdS4CFT3.MellinEvenKKR4Physical
open Finset Real MellinEvenKKR4Sum MellinTwistFourOPE
noncomputable section
def ch (b:ℕ):ℝ:=2*b+2
def freeΓ (p t:ℝ):ℝ:=
  45*sqrt π*(4:ℝ)^(p-2)*(p-1)*p*Gamma ((t-1)/2)*Gamma (t/2)*Gamma (t+3)*
    Gamma (p/2+t/2+2)*Gamma (p/2+t/2+5/2)/
  (Gamma (p+2)*Gamma (p+4)*Gamma ((t+6)/2)*Gamma (t+5/2)*Gamma (t/2+7/2)*
    Gamma (-p/2+t/2+1)*Gamma (-p/2+t/2+3/2))
def C₄ (k:ℝ):ℝ:=(2:ℝ)^(1/3:ℝ)/((3:ℝ)^(5/3:ℝ)*π^(8/3:ℝ)*k^(2/3:ℝ))
def treeΓ (b:ℕ)(p t k:ℝ):ℝ:=(-1)^(b+1)*(t+1)*(2:ℝ)^(p+t+25/3)*
  Gamma (t/2+2)*Gamma (t/2+4)*Gamma ((p+t+5)/2)/
  ((3:ℝ)^(5/3:ℝ)*π^(8/3:ℝ)*k^(2/3:ℝ)*Gamma (p-1)*Gamma (t+5/2)*Gamma ((-p+t+2)/2))
theorem gf (n:ℕ){x:ℝ}(e:x=(n:ℝ)+1):Gamma x=(f n:ℝ):=by rw [e,Gamma_nat_eq_factorial];rfl
theorem gh (n:ℕ){x:ℝ}(e:x=(n:ℝ)+1/2):Gamma x=(hf n:ℝ)*sqrt π:=by rw [e,halfG]
theorem trim {x L R:ℝ}(h:x≠0)(e:L=x^3*(x⁻¹)^3*R):L=R:=by rw [e,←mul_pow,mul_inv_cancel₀ h,one_pow,one_mul]
theorem free_real (m b:ℕ)(h:b≤m):freeΓ (ch b) (ch m)=(free m b:ℝ):=by
  unfold freeΓ
  rw [show ((4:ℝ)^(ch b-2))=(4:ℝ)^(2*b) by rw [show ch b-2=((2*b:ℕ):ℝ) by unfold ch;push_cast;ring,Real.rpow_natCast],
    gh m (by unfold ch;ring),gf m (by unfold ch;ring),gf (2*m+4) (by unfold ch;push_cast;ring),
    gf (m+b+3) (by unfold ch;push_cast;ring),gh (m+b+4) (by unfold ch;push_cast;ring),
    gf (2*b+3) (by unfold ch;push_cast;ring),gf (2*b+5) (by unfold ch;push_cast;ring),
    gf (m+3) (by unfold ch;push_cast;ring),gh (2*m+4) (by unfold ch;push_cast;ring),
    gh (m+4) (by unfold ch;push_cast;ring),gf (m-b) (by unfold ch;rw [Nat.cast_sub h];ring),
    gh (m-b+1) (by unfold ch;push_cast [Nat.cast_sub h];ring)]
  unfold free gHead gCharge gTail ch;push_cast
  apply trim (x:=sqrt π) (sqrt_pos.mpr pi_pos).ne'
  simp only [div_eq_mul_inv,mul_inv_rev];ring
theorem tree_real (m b:ℕ)(h:b≤m)(k:ℝ):treeΓ b (ch b) (ch m) k=C₄ k*(four m b:ℝ):=by
  unfold treeΓ
  rw [show (2:ℝ)^(ch b+ch m+25/3)=(2:ℝ)^(1/3:ℝ)*2^(2*m+12)*2^(2*b) by
        rw [show ch b+ch m+25/3=1/3+((2*m+12:ℕ):ℝ)+((2*b:ℕ):ℝ) by unfold ch;push_cast;ring,
          Real.rpow_add (by norm_num),Real.rpow_add (by norm_num),Real.rpow_natCast,Real.rpow_natCast],
    gf (m+2) (by unfold ch;push_cast;ring),gf (m+4) (by unfold ch;push_cast;ring),
    gh (m+b+4) (by unfold ch;push_cast;ring),gf (2*b) (by unfold ch;push_cast;ring),
    gh (2*m+4) (by unfold ch;push_cast;ring),gf (m-b) (by unfold ch;rw [Nat.cast_sub h];ring)]
  unfold C₄ four vHead vCharge vTail ch;push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  have sq:= (sqrt_pos.mpr pi_pos).ne'
  field_simp [sq] <;>ring
def coefficient (k:ℝ)(m:ℕ):ℝ:=∑b∈range (m+1),treeΓ b (ch b) (ch m) k^2/(8*freeΓ (ch b) (ch m))
theorem physical (k:ℝ)(m:ℕ):
    coefficient k m=(C₄ k)^2/8*((factor m*MellinEvenKKConvolution.weight m:ℚ):ℝ):=by
  rw [←summed,Rat.cast_sum,mul_sum];unfold coefficient;apply sum_congr rfl;intro b hb
  have h:b≤m:=by have :=mem_range.mp hb;omega
  rw [tree_real m b h k,free_real m b h];push_cast
  simp only [div_eq_mul_inv,mul_inv_rev];ring
theorem positive (k:ℝ)(hk:0<k)(m:ℕ):0<coefficient k m:=by
  have h₁:0<vHead m:=by unfold vHead;have :=fp (m+2);have :=fp (m+4);have :=hp (2*m+4);positivity
  have h₂:0<gHead m:=by
    unfold gHead;have :=hp m;have :=fp m;have :=fp (2*m+4);have :=fp (m+3)
    have :=hp (2*m+4);have :=hp (m+4);positivity
  have h₃:0<MellinEvenKKConvolution.weight m:=by unfold MellinEvenKKConvolution.weight;positivity
  have h₄:0<C₄ k:=by unfold C₄;positivity
  have a:0<factor m*MellinEvenKKConvolution.weight m:=mul_pos (div_pos (sq_pos_of_pos h₁) h₂) h₃
  rw [physical];exact mul_pos (div_pos (sq_pos_of_pos h₄) (by norm_num)) (by exact_mod_cast a)
#print axioms physical
end
end AdS4CFT3.MellinEvenKKR4Physical
