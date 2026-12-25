import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic
/-! # Physical angle-lift restriction of the reciprocal torus slice
The exact meromorphic Bethe equations depend on fugacities.
A unitary reciprocal pair is therefore a legitimate analytic
parameter slice, but not an interior point of the usual real
chemical-potential chamber Δ_a>0 and ΣΔ_a=2π. On that chamber's
closure a reciprocal pair must sum to either 0 or 2π, so one
complete pair lies at zero if both pairs are reciprocal.
This prevents transferring compact forest phase/dominance
statements to the principal black-hole angle chamber. -/
noncomputable section
namespace AdS4CFT3.Twisted.CyclicSector.Star
open Real Complex

private theorem reciprocal_pair_integer_sum (x y:ℝ)
    (H:Complex.exp ((x:ℂ)*I)*Complex.exp ((y:ℂ)*I)=1):
    ∃n:ℤ,x+y=(n:ℝ)*(2*Real.pi):=by
  rw [←Complex.exp_add,←add_mul] at H
  obtain ⟨n,E⟩:=Complex.exp_eq_one_iff.mp H
  have R:=congrArg Complex.im E
  refine ⟨n,?_⟩
  simp only [Complex.mul_im,Complex.mul_re,Complex.add_re,Complex.add_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.intCast_re,Complex.intCast_im,Complex.I_re,Complex.I_im,
    Complex.re_ofNat,Complex.im_ofNat] at R
  linarith

/-- On the closed standard positive-angle chamber every inverse
pair is either the zero pair or uses the entire 2π angle budget. -/
theorem reciprocal_nonnegative_pair_sum (x y:ℝ)(X:0≤x)(Y:0≤y)
    (B:x+y≤2*Real.pi)
    (H:Complex.exp ((x:ℂ)*I)*Complex.exp ((y:ℂ)*I)=1):
    x+y=0∨x+y=2*Real.pi:=by
  obtain ⟨n,E⟩:=reciprocal_pair_integer_sum x y H
  have pi:0<2*Real.pi:=by positivity
  have n0:0≤n:=by
    by_contra h
    have neg:(n:ℝ)<0:=by exact_mod_cast (lt_of_not_ge h)
    have R:=mul_neg_of_neg_of_pos neg pi
    linarith
  have n1:n≤1:=by
    by_contra h
    have G:2≤n:=by omega
    have H:(2:ℝ)≤(n:ℝ):=by exact_mod_cast G
    have Z:=mul_le_mul_of_nonneg_right H pi.le
    linarith
  have ncases:n=0∨n=1:=by omega
  rcases ncases with ncases|ncases <;>simp [ncases] at E
  · exact Or.inl E
  · exact Or.inr E

theorem reciprocal_pairs_on_closed_standard_chamber
    (d₁ d₂ d₃ d₄:ℝ)(H₁:0≤d₁)(H₂:0≤d₂)(H₃:0≤d₃)(H₄:0≤d₄)
    (S:d₁+d₂+d₃+d₄=2*Real.pi)
    (A:Complex.exp ((d₁:ℂ)*I)*Complex.exp ((d₃:ℂ)*I)=1)
    (B:Complex.exp ((d₂:ℂ)*I)*Complex.exp ((d₄:ℂ)*I)=1):
    (d₁=0∧d₃=0)∨(d₂=0∧d₄=0):=by
  have H:=reciprocal_nonnegative_pair_sum d₁ d₃ H₁ H₃ (by linarith) A
  have K:=reciprocal_nonnegative_pair_sum d₂ d₄ H₂ H₄ (by linarith) B
  rcases H with H|H
  · exact Or.inl ⟨by linarith,by linarith⟩
  · exact Or.inr ⟨by linarith,by linarith⟩

theorem reciprocal_pairs_outside_open_standard_chamber
    (d₁ d₂ d₃ d₄:ℝ)(H₁:0<d₁)(H₂:0<d₂)(H₃:0<d₃)(H₄:0<d₄)
    (S:d₁+d₂+d₃+d₄=2*Real.pi):
    ¬(Complex.exp ((d₁:ℂ)*I)*Complex.exp ((d₃:ℂ)*I)=1∧
      Complex.exp ((d₂:ℂ)*I)*Complex.exp ((d₄:ℂ)*I)=1):=by
  rintro ⟨A,B⟩
  rcases reciprocal_pairs_on_closed_standard_chamber _ _ _ _ H₁.le H₂.le H₃.le H₄.le S A B with Z|Z
  · exact H₁.ne' Z.1
  · exact H₂.ne' Z.1

#print axioms reciprocal_pairs_outside_open_standard_chamber
end AdS4CFT3.Twisted.CyclicSector.Star

