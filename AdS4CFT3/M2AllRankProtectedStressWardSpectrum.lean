import AdS4CFT3.M2AllRankProtectedStressActualMomentBounds
/-!
# Strict all-rank protected stress OPE information at k=1, zero FI

The original established topological Ward normalization
(M2AllRankPhysicalSquaredOPE.complete_grouped_OPE) reconstructs
the three squared coefficients from G,A. Its larger historical
OLean closure is not replayed here: that reconstruction is
stated explicitly as the physical input. We prove new exact
inequalities of its actual groupedReadout formulas, hence
constraints on any real protected OPE data satisfying that
named Ward reconstruction. In particular (B,2) must occur in
the full stress OPE at every N≥2; at N=1 it is absent.
-/
namespace AdS4CFT3.M2AllRankProtectedStressBounds
noncomputable section

def stressSquared (N:ℕ):ℝ:=8/G N
def shortPlusSquared (N:ℕ):ℝ:=(8/3)*A N/(G N)^2
def shortTwoSquared (N:ℕ):ℝ:=(40/3)*A N/(G N)^2-32/G N-16

/-- The exact stated historical Ward reconstruction, not an assertion
that an independently unspecified interacting SCFT realizes it. -/
def WardValues (N:ℕ) (s b c:ℝ):Prop:=
  s=stressSquared N∧b=shortPlusSquared N∧c=shortTwoSquared N

theorem recovered_crossing (N:ℕ):4*stressSquared N-5*shortPlusSquared N+
    shortTwoSquared N+16=0:=by
  unfold stressSquared shortPlusSquared shortTwoSquared
  ring

theorem stress_rank_bounds {N:ℕ} (H:0<N):
    16/(N:ℝ)^2≤stressSquared N∧stressSquared N≤16/(N:ℝ):=by
  have NP:0<(N:ℝ):=by exact_mod_cast H
  have G0:=G_positive H
  unfold stressSquared
  constructor
  · apply (div_le_div_iff₀ (sq_pos_of_pos NP) G0).2
    linarith [(G_bounds N).2]
  · apply (div_le_div_iff₀ G0 NP).2
    linarith [(G_bounds N).1]

theorem Bplus_lower {N:ℕ} (H:0<N):
    (8/3)*(2*G N^2+N)/G N^2≤shortPlusSquared N:=by
  unfold shortPlusSquared
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (A_lower N) (by norm_num))
    (sq_nonneg (G N))

theorem Bplus_positive {N:ℕ} (H:0<N):0<shortPlusSquared N:=by
  have NP:0<(N:ℝ):=by exact_mod_cast H
  have P:0<2*G N^2+N:=by positivity
  exact (div_pos (mul_pos (by norm_num) P) (sq_pos_of_pos (G_positive H))).trans_le (Bplus_lower H)

theorem Btwo_fraction {N:ℕ} (H:0<N):
    shortTwoSquared N=(40*A N-96*G N-48*G N^2)/(3*G N^2):=by
  unfold shortTwoSquared
  field_simp [(G_positive H).ne']
  <;>ring

theorem Btwo_lower {N:ℕ} (H:0<N):
    8*(4*G N^2-12*G N+5*N)/(3*G N^2)≤shortTwoSquared N:=by
  rw [Btwo_fraction H]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith [A_lower N]

theorem Btwo_strict {N:ℕ} (H:2≤N):0<shortTwoSquared N:=by
  have NP:2≤(N:ℝ):=by exact_mod_cast H
  have P:0<4*G N^2-12*G N+5*N:=by
    nlinarith [sq_nonneg (2*G N-3)]
  have H0:0<N:=by omega
  exact (div_pos (mul_pos (by norm_num) P)
    (mul_pos (by norm_num) (sq_pos_of_pos (G_positive H0)))).trans_le (Btwo_lower H0)

theorem rank_one_exact:stressSquared 1=16∧shortPlusSquared 1=16∧shortTwoSquared 1=0:=by
  rcases rank_one_actual with ⟨g,a⟩
  unfold stressSquared shortPlusSquared shortTwoSquared
  rw [g,a]
  norm_num

theorem physical_Btwo_presence {N:ℕ} (H:2≤N) {s b ell:ℝ}
    (W:WardValues N s b (ell^2)):ell≠0:=by
  have P:=Btwo_strict H
  rw [←W.2.2] at P
  exact fun Z=>by rw [Z,zero_pow (by decide:2≠0)] at P;linarith

theorem physical_rank_one_absence {s b ell:ℝ} (W:WardValues 1 s b (ell^2)):ell=0:=by
  have E:=W.2.2
  rw [rank_one_exact.2.2] at E
  nlinarith [E]

end
end AdS4CFT3.M2AllRankProtectedStressBounds
