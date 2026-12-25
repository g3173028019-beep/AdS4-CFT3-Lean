import AdS4CFT3.MellinInversionCrossed
/-! # Protected semishort CFT datum from an actual one-loop Lorentzian inversion
k=2 ABJM; order c_T^{−8/3}; ℓ=4 lies in the unsubtracted convergence range.
The physical inputs are the published fully resummed crossed R|R⁴ [0040] cut
and the normalized Caron–Huot protected inversion map. Neither the value of
the OPE coefficient nor a numerical fit enters the proof. -/
namespace AdS4CFT3.MellinProtectedLoop
open Real MeasureTheory MellinInversionZeta MellinInversionCrossed MellinTwistFourOPE
noncomputable section
def scale:ℝ:=(2/3:ℝ)^(2/3:ℝ)/π^(8/3:ℝ)
def crossedDD (z:ℝ):=16384*scale*crossed z
def kernelNorm:ℝ:=Gamma (13/2)/(4^8*sqrt π*(6).factorial)*(Gamma 14/Gamma 7^2)
def block₈₆ (z:ℝ):=kernelNorm*block z
def inversionNorm:ℝ:=12*13*Gamma 7^4/(Gamma (13/2)^2*Gamma (15/2)^2)
def OPE:ℝ:=inversionNorm*∫z,block₈₆ z/z*crossedDD z ∂mu
theorem normal:16384*inversionNorm*kernelNorm=17179869184/(17787*π^2):=by
  have g7:Gamma 7=720:=by convert! Gamma_nat_eq_factorial 6 using 1 <;> norm_num
  have g14:Gamma 14=6227020800:=by convert! Gamma_nat_eq_factorial 13 using 1 <;>norm_num
  have g6:=halfG 6;have g7':=halfG 7
  norm_num [hf,Nat.doubleFactorial] at g6 g7'
  unfold inversionNorm kernelNorm;rw [g7,g14,g6,g7']
  norm_num [Nat.factorial];have ss:=sq_sqrt pi_nonneg;have sp:=sqrt_pos.mpr pi_pos
  generalize ev:sqrt π=y at ss sp ⊢;rw [←ss];field_simp [sp.ne'] <;>ring
theorem measured:OPE=scale*(22291954008064/(4357815*π^2)+1561306511441920/6298655363):=by
  have lin (z:ℝ):block₈₆ z/z*crossedDD z=(kernelNorm*16384*scale)*(block z/z*crossed z):=by unfold block₈₆ crossedDD;ring
  unfold OPE;simp_rw [lin];rw [integral_const_mul,physical]
  rw [show inversionNorm*(kernelNorm*16384*scale*(20761/3920+272640/1062347*π^2))=
      (16384*inversionNorm*kernelNorm)*(20761/3920+272640/1062347*π^2)*scale by ring,normal]
  field_simp [Real.pi_ne_zero] <;>ring
#print axioms measured
end
end AdS4CFT3.MellinProtectedLoop
