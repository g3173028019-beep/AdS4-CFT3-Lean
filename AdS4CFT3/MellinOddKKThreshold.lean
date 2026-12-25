import AdS4CFT3.MellinOddKKSource
/-! # The entire lowest odd KK shell from the bulk quartic vertex

At τ=p=3,5,... the first nonvanishing [0040] coefficient of the genuine
D-bar correlator, divided by the scalar superblock normalization, gives
the signed odd 22pp OPE coefficient. The π and alternating sign follow
from reflection of the noncolliding radial Gamma function. -/
namespace AdS4CFT3.MellinOddKKThreshold
open Real Finset MellinOddKKSource MellinOddKKR4 MellinEvenKKR4Physical
noncomputable section
def sgn (b:ℕ):ℝ:=(-1)^(b+3)
def W (b:ℕ):ℝ:=128*(o b-1)/(3*(o b+3)*4^(2*b+7))
theorem wt (b:ℕ):0<W b:=by
  have h:o b>1:=by unfold o;linarith [Nat.cast_nonneg (α:=ℝ) b]
  unfold W;positivity
theorem reflection (b:ℕ):Gamma (-1-o b/2)*Gamma (o b/2+2)=sgn b*π:=by
  have t:=Gamma_mul_Gamma_one_sub (-1-o b/2)
  have wave:sin (π*(-1-o b/2))=sgn b:=by
    rw [show π*(-1-o b/2)= -π/2-((b+2:ℕ):ℝ)*π by unfold o;push_cast;ring,
      sin_sub_nat_mul_pi,show -π/2= -(π/2) by ring,sin_neg,sin_pi_div_two]
    unfold sgn;rw [show b+3=(b+2)+1 by omega,pow_succ];ring
  rw [show 1-(-1-o b/2)=o b/2+2 by ring,wave] at t
  have u:(sgn b)^2=1:=by unfold sgn;rw [pow_right_comm];norm_num
  have z:sgn b≠0:=by unfold sgn;positivity
  rw [t];apply (div_eq_iff z).2;linear_combination -π*u
theorem positive_shift {x:ℝ}(h:0<x)(n:ℕ):Gamma (x+n)=rising n x*Gamma x:=by
  induction n with
  | zero=>simp [rising]
  | succ j ih=>rw [Nat.cast_succ,←add_assoc,Gamma_add_one (by positivity),ih,rising];ring
theorem ope_threshold (b:ℕ):ope b b=sgn b*π*C₄ 1*(o b+1)*2^(2*(2*b+3)+7)*
    Gamma (o b/2+2)*Gamma (o b/2+4)/Gamma (o b-1):=by
  unfold ope treeΓ C₄ sgn
  have h:0<o b+5/2:=by unfold o;positivity
  rw [show (o b+o b+5)/2=o b+5/2 by ring,show (-o b+o b+2)/2=1 by ring,Gamma_one,
    show (2:ℝ)^(o b+o b+25/3)=(2:ℝ)^(1/3:ℝ)*2^(2*(2*b+3)+7)*2 by
      rw [show o b+o b+25/3=1/3+((2*(2*b+3)+7:ℕ):ℝ)+1 by unfold o;push_cast;ring,
        Real.rpow_add (by norm_num),Real.rpow_add (by norm_num),Real.rpow_natCast,Real.rpow_one]]
  have nz:Gamma (o b+5/2)≠0:=(Gamma_pos_of_pos h).ne'
  generalize he:Gamma (o b+5/2)=T at nz ⊢
  simp only [div_eq_mul_inv,mul_inv_rev];field_simp [nz] <;>ring
theorem weighted (b:ℕ):W b*ope b b=64/3*C₄ 1*(sgn b*π)*
    ((o b-1)*(o b+1)/(o b+3))*Gamma (o b/2+2)*Gamma (o b/2+4)/Gamma (o b-1):=by
  rw [ope_threshold]
  have pwr:(4:ℝ)^(2*b+7)=2^(2*(2*b+3)+7)*2:=by
    rw [←pow_succ,←show (2:ℝ)^2=4 by norm_num,←pow_mul];congr 1 <;>omega
  unfold W;rw [pwr]
  field_simp [show (2:ℝ)^(2*(2*b+3)+7)≠0 by positivity] <;>ring
theorem measured_primary (b:ℕ):measured b 2 0=((W b*ope b b:ℝ):ℂ):=by
  have hp:1<o b:=by unfold o;linarith [Nat.cast_nonneg (α:=ℝ) b]
  have pos:0<o b/2:=by linarith
  have p₄:Gamma (o b+4)=(o b+3)*(o b+2)*(o b+1)*o b*(o b-1)*Gamma (o b-1):=by
    rw [show o b+4=(o b-1)+((5:ℕ):ℝ) by norm_num;ring,positive_shift (by linarith:0<o b-1)]
    norm_num only [rising,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one];ring
  have x₂:Gamma (o b/2+2)=(o b/2+1)*(o b/2)*Gamma (o b/2):=by
    simpa [rising] using positive_shift pos 2
  have x₄:Gamma (o b/2+4)=(o b/2+3)*(o b/2+2)*Gamma (o b/2+2):=by
    rw [show o b/2+4=(o b/2+2)+((2:ℕ):ℝ) by norm_num;ring,positive_shift (by linarith:0<o b/2+2)]
    norm_num only [rising,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one];ring
  rw [MellinOddKKSource.first,weighted];apply congrArg ((↑):ℝ→ℂ)
  calc
    _=amp b*(Gamma (-1-o b/2)*Gamma (o b/2+2))*(o b-1)*(o b+1)*(o b+4)*(o b+6)*
      (Gamma (o b/2+2))^3/Gamma (o b+4):=by ring
    _=_:=by
      rw [reflection,p₄,x₄,x₂];unfold amp
      field_simp [(Gamma_pos_of_pos pos).ne',(Gamma_pos_of_pos (show 0<o b-1 by linarith)).ne',
        (show o b-1≠0 by linarith),(show o b+3≠0 by linarith),(show o b+2≠0 by linarith),
        (show o b+1≠0 by linarith),(show o b≠0 by linarith)] <;>ring
/-- The only interface here is the named superprimary projection at the
first allowed shell. The absolute OPE row is inferred, not provided. -/
theorem infer (b:ℕ)(A:ℂ)(projected:measured b 2 0=(W b:ℂ)*A):A=(ope b b:ℂ):=by
  rw [measured_primary,Complex.ofReal_mul] at projected
  exact (mul_left_cancel₀ (by exact_mod_cast (wt b).ne':(W b:ℂ)≠0) projected).symm
#print axioms measured_primary
#print axioms infer
end
end AdS4CFT3.MellinOddKKThreshold
