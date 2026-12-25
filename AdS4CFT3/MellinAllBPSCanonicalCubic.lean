import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
/-!
# Canonically normalized half-BPS cubic data entering higher-charge Mellin exchange

Alday–Zhou arXiv:2006.12505v3 (33)–(38), with the AdS₄×S⁷
normalization of single-trace BPS primaries. The extremal operator
mixing exception does not enter: a,b>h for the exchanged level 2h.
The absolute M2 charge is kept, as is the R-symmetry factorial
gluing factor. This does not identify a multi-trace extremal CFT
operator with a canonically normalized supergravity single particle.
-/
namespace AdS4CFT3.MellinAllBPSCanonicalCubic
open Real
noncomputable section

def alpha (a b c:ℝ):ℝ:=(b+c-a)/2
def dim (a b c:ℝ):ℝ:=(a+b+c)/2

/-- The d=3 BPS structure constant, in the convention with unit
two-point function for each of the three operators. -/
def three (N a b c:ℝ):ℝ:=
  π*(2:ℝ)^(-dim a b c-1/4)*sqrt (Gamma (a+2))*sqrt (Gamma (b+2))*sqrt (Gamma (c+2))/
    (N^(3/4:ℝ)*Gamma (dim a b c/2+1)*Gamma ((alpha a b c+1)/2)*
      Gamma ((alpha b a c+1)/2)*Gamma ((alpha c a b+1)/2))

theorem exchange (N a b c:ℝ):three N a b c=three N b a c:=by
  unfold three alpha dim
  simp only [show b+a=a+b by ring]
  ring

theorem cyclic (N a b c:ℝ):three N a b c=three N b c a:=by
  unfold three alpha dim
  rw [show b+c+a=a+b+c by ring,show c+a=a+c by ring,show b+a=a+b by ring,show c+b=b+c by ring]
  ring

def form (a:ℝ) (h:ℕ):ℝ:=
  Gamma (a+2)/(Gamma ((a+h)/2+1)*Gamma ((a-h+1)/2))
def unit (N:ℝ) (h:ℕ):ℝ:=
  π*(2:ℝ)^(-(h:ℝ)-1/4)*sqrt (Gamma (2*h+2))/
    (N^(3/4:ℝ)*Gamma (((h:ℝ)+1)/2)^2)

/-- All external-charge dependence is a real Gamma quotient prior
to using Legendre duplication. -/
theorem paired {a:ℝ} (ha:0<a) (h:ℕ) (N:ℝ):
    three N a a (2*h)=unit N h*((2:ℝ)^(-a)*form a h):=by
  have G:0<Gamma (a+2):=Gamma_pos_of_pos (by linarith)
  have A:dim a a (2*h)=a+h:=by unfold dim;ring
  have B:alpha a a (2*h)=h:=by unfold alpha;ring
  have C:alpha (2*h) a a=a-h:=by unfold alpha;ring
  unfold three unit form
  rw [A,B,C,show -(a+(h:ℝ))-1/4=(-((h:ℝ))-1/4)+(-a) by ring,rpow_add (by norm_num:0<(2:ℝ))]
  have P:(sqrt (Gamma (a+2)))^2=Gamma (a+2):=sq_sqrt G.le
  simp only [div_eq_mul_inv,mul_inv_rev,inv_pow]
  linear_combination (norm:=ring)
    (π * 2^(-(h:ℝ)-1/4) * 2^(-a) * sqrt (Gamma (2*(h:ℝ)+2)) *
      (N^(3/4:ℝ))⁻¹*(Gamma (((h:ℝ)+1)/2))⁻¹^2*
      (Gamma ((a+h)/2+1))⁻¹*(Gamma ((a-h+1)/2))⁻¹)*P

/-- Ward scaling of the stress multiplet in the true source
normalization: C_{aa2} is linear rather than quadratic in a. -/
theorem stress_form {a:ℝ} (ha:0<a):
    form a 1=(2:ℝ)^a*a/sqrt π:=by
  have V:=Gamma_mul_Gamma_add_half (a/2+1)
  have Q:=Gamma_add_one (s:=a/2) (by positivity)
  have R:2*(a/2+1)=a+2:=by ring
  rw [R,show 1-(a+2)= -a-1 by ring,show a/2+1+1/2=(a+1)/2+1 by ring,
    Q,show -a-1= -a+(-1) by ring,rpow_add (by norm_num:0<(2:ℝ)),rpow_neg (by norm_num:0≤(2:ℝ)),
    rpow_neg (by norm_num:0≤(2:ℝ)),rpow_one] at V
  unfold form
  norm_num only [Nat.cast_one,show (a-1+1)/2=a/2 by ring]
  have A:= (Gamma_pos_of_pos (by linarith:0<(a+1)/2+1)).ne'
  have B:= (Gamma_pos_of_pos (by linarith:0<a/2)).ne'
  have D: sqrt π≠0:=(sqrt_pos.mpr pi_pos).ne'
  have E: (2:ℝ)^a≠0:=(rpow_pos_of_pos (by norm_num) _).ne'
  field_simp [A,B,D,E] at V ⊢
  linear_combination (norm:=ring) V

/-- The first massive KK cubic coupling is *not* obtained by the
linear Ward rescaling. Its external-charge dependence is the
independent rational (a²−1)/(a+2) times a common positive unit. -/
theorem massive_form {a:ℝ} (ha:2<a):
    form a 2=(2:ℝ)^a*(a^2-1)/((a+2)*sqrt π):=by
  have X:0<(a-1)/2:=by linarith
  have A:=Gamma_mul_Gamma_add_half ((a-1)/2)
  rw [show (a-1)/2+1/2=a/2 by ring,show 2*((a-1)/2)=a-1 by ring,
    show 1-(a-1)=(-a)+2 by ring,rpow_add (by norm_num:0<(2:ℝ)),rpow_neg (by norm_num:0≤(2:ℝ))] at A
  norm_num only [rpow_two] at A
  have G:Gamma (a+2)=(a+1)*a*(a-1)*Gamma (a-1):=by
    have S:=Gamma_add_one (s:=a-1) (by linarith)
    rw [show a-1+1=a by ring] at S
    rw [show a+2=a+1+1 by ring,Gamma_add_one (by linarith:a+1≠0),
      Gamma_add_one (by linarith:a≠0),S];ring
  have B:Gamma ((a+2)/2+1)=(a/2+1)*(a/2)*Gamma (a/2):=by
    rw [show (a+2)/2+1=a/2+1+1 by ring,Gamma_add_one (by linarith:a/2+1≠0),
      Gamma_add_one (by linarith:a/2≠0)];ring
  unfold form;norm_num only [Nat.cast_ofNat,show (a-2+1)/2=(a-1)/2 by ring]
  rw [G,B]
  have hB:Gamma (a/2)≠0:=(Gamma_pos_of_pos (by linarith)).ne'
  have hC:Gamma ((a-1)/2)≠0:=(Gamma_pos_of_pos X).ne'
  have hD:sqrt π≠0:=(sqrt_pos.mpr pi_pos).ne'
  have hE:(2:ℝ)^a≠0:=(rpow_pos_of_pos (by norm_num) _).ne'
  field_simp [hE,hB,hC,hD,show a≠0 by linarith,show a+2≠0 by linarith,
    show a/2+1≠0 by linarith] at A ⊢
  linear_combination (norm:=ring) -(a+1)*a*(a-1)*(a+2)*A

theorem stress (N:ℝ) {a:ℝ} (ha:0<a):
    three N a a 2=unit N 1*a/sqrt π:=by
  have P:=paired ha 1 N
  norm_num only [Nat.cast_one,mul_one] at P
  rw [P,stress_form ha,rpow_neg (by norm_num:0≤(2:ℝ))]
  field_simp [(rpow_pos_of_pos (by norm_num:0<(2:ℝ)) a).ne'] <;> ring

theorem massive (N:ℝ) {a:ℝ} (ha:2<a):
    three N a a 4=unit N 2*(a^2-1)/((a+2)*sqrt π):=by
  have P:=paired (by linarith:0<a) 2 N
  norm_num only [Nat.cast_ofNat,show (2:ℝ)*2=4 by norm_num] at P
  rw [P,massive_form ha,rpow_neg (by norm_num:0≤(2:ℝ))]
  field_simp [(rpow_pos_of_pos (by norm_num:0<(2:ℝ)) a).ne'] <;> ring

def glued (N a b:ℝ) (h:ℕ):ℝ:=
  ((h.factorial:ℝ)^2/(2*h).factorial)*three N a a (2*h)*three N b b (2*h)

theorem first_two {a b:ℝ} (ha:2<a) (hb:2<b) (N:ℝ):
    glued N a b 1=(unit N 1)^2*a*b/(2*π) ∧
    glued N a b 2=(unit N 2)^2*(a^2-1)*(b^2-1)/(6*π*(a+2)*(b+2)):=by
  have P:=sq_sqrt pi_pos.le
  unfold glued
  norm_num only [Nat.reduceMul,Nat.factorial_succ,Nat.factorial_zero,Nat.cast_mul,Nat.cast_one,
    Nat.cast_ofNat,show (2:ℝ)*2=4 by norm_num,mul_one]
  rw [stress N (by linarith),stress N (by linarith),massive N ha,massive N hb]
  have D:sqrt π≠0:=(sqrt_pos.mpr pi_pos).ne'
  constructor
  all_goals field_simp [D,pi_ne_zero,show a+2≠0 by linarith,show b+2≠0 by linarith] <;>
    rw [←P] <;> ring

#print axioms stress
#print axioms massive
end
end AdS4CFT3.MellinAllBPSCanonicalCubic
