import AdS4CFT3.M2AllRankProtectedStressCenterRemovedMoments
/-!
# Nonzero short (B,2) candidate in the center-stripped stress sector

The physical center-stripped stress Ward input is explicitly
the same normalization rule applied to its genuine relative
source moments. Its full interacting SCFT interpretation is
not inferred merely from factorization of the localized
generator. The strict finite-rank inequalities below are
derived from the actual relative source, and show what any
such Ward realization must satisfy.
-/
namespace AdS4CFT3.M2AllRankProtectedStressBounds
noncomputable section

def relativeStressSquared (N:ℕ):ℝ:=8/relativeG N
def relativePlusSquared (N:ℕ):ℝ:=(8/3)*relativeA N/(relativeG N)^2
def relativeTwoSquared (N:ℕ):ℝ:=(40/3)*relativeA N/(relativeG N)^2-32/relativeG N-16

def RelativeWardValues (N:ℕ) (s b c:ℝ):Prop:=
  s=relativeStressSquared N∧b=relativePlusSquared N∧c=relativeTwoSquared N

theorem relative_crossing (N:ℕ):
    4*relativeStressSquared N-5*relativePlusSquared N+relativeTwoSquared N+16=0:=by
  unfold relativeStressSquared relativePlusSquared relativeTwoSquared
  ring

theorem relative_stress_rank_bounds {N:ℕ} (H:2≤N):
    16/((N:ℝ)^2-1)≤relativeStressSquared N∧
      relativeStressSquared N≤16/((N:ℝ)-1):=by
  have NP:2≤(N:ℝ):=by exact_mod_cast H
  have P:0<(N:ℝ)^2-1:=by nlinarith
  have Q:0<(N:ℝ)-1:=by linarith
  have G0:=relative_G_positive H
  unfold relativeStressSquared
  constructor
  · apply (div_le_div_iff₀ P G0).2
    linarith [(relative_G_bounds N).2]
  · apply (div_le_div_iff₀ G0 Q).2
    linarith [(relative_G_bounds N).1]

theorem relative_Bplus_positive {N:ℕ} (H:2≤N):0<relativePlusSquared N:=by
  have NP:2≤(N:ℝ):=by exact_mod_cast H
  have A0:0<relativeA N:=by nlinarith [relative_A_lower N,sq_nonneg (relativeG N)]
  unfold relativePlusSquared
  exact div_pos (mul_pos (by norm_num) A0) (sq_pos_of_pos (relative_G_positive H))

theorem relative_Btwo_fraction {N:ℕ} (H:2≤N):
    relativeTwoSquared N=(40*relativeA N-96*relativeG N-48*relativeG N^2)/
      (3*relativeG N^2):=by
  unfold relativeTwoSquared
  field_simp [(relative_G_positive H).ne'] <;> ring

theorem relative_Btwo_lower {N:ℕ} (H:2≤N):
    8*(4*relativeG N^2-12*relativeG N+5*((N:ℝ)-1))/(3*relativeG N^2)
      ≤relativeTwoSquared N:=by
  rw [relative_Btwo_fraction H]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith [relative_A_lower N]

theorem relative_Btwo_strict {N:ℕ} (H:3≤N):0<relativeTwoSquared N:=by
  have NP:3≤(N:ℝ):=by exact_mod_cast H
  have P:0<4*relativeG N^2-12*relativeG N+5*((N:ℝ)-1):=by
    nlinarith [sq_nonneg (2*relativeG N-3)]
  have H0:2≤N:=by omega
  exact (div_pos (mul_pos (by norm_num) P)
    (mul_pos (by norm_num) (sq_pos_of_pos (relative_G_positive H0)))).trans_le
      (relative_Btwo_lower H0)

theorem relative_physical_Btwo_presence {N:ℕ} (H:3≤N) {s b ell:ℝ}
    (W:RelativeWardValues N s b (ell^2)):ell≠0:=by
  have P:=relative_Btwo_strict H
  rw [←W.2.2] at P
  intro Z
  rw [Z] at P
  norm_num at P

/-- In the usual stress Ward convention cT=256/λStress².
The identity is for the recovered normalized stress parameters,
not an assumption of a finite-N classical AdS graviton equality. -/
theorem recovered_central_addition {N:ℕ} (H:2≤N):
    256/stressSquared N=256/relativeStressSquared N+16:=by
  have H0:0<N:=by omega
  unfold stressSquared relativeStressSquared
  rw [div_div_eq_mul_div,div_div_eq_mul_div]
  unfold relativeG
  ring

end
end AdS4CFT3.M2AllRankProtectedStressBounds
