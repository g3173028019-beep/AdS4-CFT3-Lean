import AdS4CFT3.M2AllRankProtectedStressCenterMassJet
/-!
# Actual center-stripped mass Ward equations imply the relative OPE values

No assumption is made that the stripped mass partition alone
determines the full interacting CFT. Given the original
topological four-point crossing and integrated stress/Ward
projections for that relative stress multiplet, the true
partition derivatives imply uniquely the relative stress
and both short coefficients. Combined with the actual
center-removed source moment theorem, this closes the
conditional interacting short-multiplet presence statement
without a broad historical import closure.
-/
namespace AdS4CFT3.M2AllRankProtectedStressBounds
open Real
noncomputable section

theorem relative_ward_reconstruction {N:ℕ} (H:2≤N) {s b c:ℝ}
    (J₂:iteratedDeriv 2 (centerStrippedMass N) 0= -(π^2/2)*relativeG N)
    (J₄:iteratedDeriv 4 (centerStrippedMass N) 0=(π^4/8)*(3*relativeA N-4*relativeG N))
    (Cross:4*s-5*b+c+16=0)
    (Two:s*iteratedDeriv 2 (centerStrippedMass N) 0= -4*π^2)
    (Four:iteratedDeriv 4 (centerStrippedMass N) 0=
      (1+b/4+c/16)*(iteratedDeriv 2 (centerStrippedMass N) 0)^2):
    RelativeWardValues N s b c:=by
  have U:0<relativeG N:=relative_G_positive H
  have P:π≠0:=pi_pos.ne'
  rw [J₂] at Two
  rw [J₂,J₄] at Four
  have S:s*relativeG N=8:=by
    apply mul_left_cancel₀ (pow_ne_zero 2 P)
    linear_combination -2*Two
  have M:3*relativeA N-4*relativeG N=
      2*relativeG N^2*(1+b/4+c/16):=by
    apply mul_left_cancel₀ (pow_ne_zero 4 P)
    linear_combination 8*Four
  have B:b*relativeG N^2=(8/3)*relativeA N:=by
    linear_combination (-8/9)*M+(-relativeG N^2/9)*Cross+(4/9*relativeG N)*S
  have s_eq:s=relativeStressSquared N:=
    (eq_div_iff U.ne').2 S
  have b_eq:b=relativePlusSquared N:=
    (eq_div_iff (pow_ne_zero 2 U.ne')).2 B
  refine ⟨s_eq,b_eq,?_⟩
  rw [s_eq,b_eq] at Cross
  unfold relativeStressSquared relativePlusSquared at Cross
  unfold relativeTwoSquared
  linear_combination Cross

/-- The real protected short (B,2) coefficient cannot vanish in a
relative Ward realization at rank N≥3. The only CFT assumptions
are the displayed actual integrated Ward equations and crossing. -/
theorem relative_Btwo_nonzero_from_mass {N:ℕ} (H:3≤N) {s b ell:ℝ}
    (J₂:iteratedDeriv 2 (centerStrippedMass N) 0= -(π^2/2)*relativeG N)
    (J₄:iteratedDeriv 4 (centerStrippedMass N) 0=(π^4/8)*(3*relativeA N-4*relativeG N))
    (Cross:4*s-5*b+ell^2+16=0)
    (Two:s*iteratedDeriv 2 (centerStrippedMass N) 0= -4*π^2)
    (Four:iteratedDeriv 4 (centerStrippedMass N) 0=
      (1+b/4+ell^2/16)*(iteratedDeriv 2 (centerStrippedMass N) 0)^2):
    ell≠0:=
  relative_physical_Btwo_presence H
    (relative_ward_reconstruction (by omega) J₂ J₄ Cross Two Four)

end
end AdS4CFT3.M2AllRankProtectedStressBounds
