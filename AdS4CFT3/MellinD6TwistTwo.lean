import AdS4CFT3.MellinD6Spectrum
import AdS4CFT3.MellinFlatMatching
import AdS4CFT3.MellinEinsteinGFFT
/-! # Finite-radius leading twist at order c_T^{-10/3}
The two nondegenerate tree products are R|D⁶R⁴ and R⁴|R⁴. Their relative
normalization is fixed, rather than arbitrary: after removing the common
positive factor 6^(2/3)/(π^(16/3) k^(4/3)), the latter is weighted by
1120²/9. The highest log cannot depend on the unknown second-order
dimensions or OPE corrections. It does not fix lower logs or higher twists. -/
namespace AdS4CFT3.MellinD6TwistTwo
open Real Complex MellinTwistFourOPE MellinD6Spectrum MellinOneLoopMonodromy
open MellinFlatMatching
noncomputable section
def K:ℚ:=1120^2/9
def mixed (j:ℕ):ℚ:=a2 j*long₂ j*shift j/4
def square (j:ℕ):ℚ:=a2 j*(MellinR4Data.low j)^2/8
def total (j:ℕ):ℚ:=mixed j+K*square j
theorem combined: mixed 0= -367001600/3 ∧ mixed 2= -237699596288/15 ∧
    total 0=1394606080/3 ∧ total 2= -237699596288/15:=by
  norm_num [mixed,square,total,K,MellinR4Data.low,shift,a2,hf,long₂,Nat.doubleFactorial,Nat.factorial]
theorem support {j:ℕ}(h:4≤j):mixed j=0 ∧ square j=0 ∧ total j=0:=by
  have a:j≠0:=by omega
  have b:j≠2:=by omega
  simp [total,mixed,square,shift,MellinR4Data.low,a,b]
/-- Positive k=2 common factor for the mixed graph, including its gravity
π⁻². The R⁴ coefficient is the k=2 tree value 1120 W. -/
def common:ℝ:=(6:ℝ)^(2/3:ℝ)/(π^(16/3:ℝ)*(2:ℝ)^(4/3:ℝ))
theorem relative:(1120*wilson)^2=common*(K:ℝ):=by
  have a:A^4=(2:ℝ)^(2/3:ℝ):=by convert! rp (z:=2) (by norm_num) 4 6 using 1 <;>norm_num
  have aa:A^8=(2:ℝ)^(4/3:ℝ):=by convert! rp (z:=2) (by norm_num) 8 6 using 1 <;>norm_num
  have b:B^2=(3:ℝ)^(2/3:ℝ):=by convert! rp (z:=3) (by norm_num) 2 3 using 1 <;>norm_num
  have d:D^32=π^(16/3:ℝ):=by convert! rp (z:=π) pi_pos.le 32 6 using 1 <;>norm_num
  have e:(6:ℝ)^(2/3:ℝ)=A^4*B^2:=by rw [show (6:ℝ)=2*3 by norm_num,mul_rpow (by norm_num) (by norm_num),a,b]
  have c:B^6=9:=by rw [show 6=3*2 by decide,pow_mul,powers.2.1];norm_num
  unfold wilson common K;rw [e,←aa,←d];push_cast
  field_simp [pos.1.ne',pos.2.1.ne',pos.2.2.ne'];linear_combination -c
/-- Standard superprimary projection of the genuine two-coupling Taylor jet:
the unwanted lower powers of log U carry wholly arbitrary coefficients. -/
def leg (a g b c d:ℂ)(L:ℂ):=level 1 L*jet a b c g d L
def packet (j:ℕ)(bc de ff:Fin 4→ℂ)(L:ℂ):=
  leg (a2 j) ((long₂ j:ℂ)+(shift j:ℂ)) (bc 0) (de 0) (ff 0) L-
  leg (a2 j) (long₂ j) (bc 1) (de 1) (ff 1) L-
  leg (a2 j) (shift j) (bc 2) (de 2) (ff 2) L+
  (K:ℂ)*leg (a2 j) (MellinR4Data.low j) (bc 3) (de 3) (ff 3) L
theorem constDD (a:ℂ)(f:ℂ→ℂ)(L:ℂ):dd (fun z=>a*f z) L=a*dd f L:=by unfold dd;ring
theorem discontinuity (j:ℕ)(bc de ff:Fin 4→ℂ){U:ℝ}(hU:0<U):
    dd (packet j bc de ff) (Real.log U:ℂ)=(U:ℂ)*4*(π:ℂ)^2*(total j:ℂ):=by
  change dd (fun L=>packet j bc de ff L) _=_
  unfold packet;rw [MellinMixedLoop.addDD,MellinMixedLoop.subDD,MellinMixedLoop.subDD,constDD]
  have one (a g b c d:ℂ):dd (leg a g b c d) (Real.log U:ℂ)=(U:ℂ)*((π:ℂ)^2*a*g^2/2):=by
    unfold leg;rw [actual,MellinOneLoopGravity.level_positive 1 hU,pow_one]
  simp only [one,total,mixed,square]
  push_cast;ring
#print axioms relative
#print axioms discontinuity
#print axioms combined
end
end AdS4CFT3.MellinD6TwistTwo
