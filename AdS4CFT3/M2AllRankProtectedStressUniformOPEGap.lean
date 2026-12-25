import AdS4CFT3.M2AllRankProtectedStressRelativeWardSpectrum
/-!
# Quantitative finite-rank short-multiplet spectral gap

Complete the square in the already proved genuine diagonal
contact plus variance bound. This removes the unknown actual
stress expectation from the lower bound on the recovered
(B,2) squared coefficient. The bound tends to the standard
disconnected normalization 32/3 from below; no large-N
limit or quantum bulk OPE is inferred from this inequality.
-/
namespace AdS4CFT3.M2AllRankProtectedStressBounds
noncomputable section

theorem complete_square_bound {d g:ℝ} (D:0<d) (G0:0<g):
    32/3-96/(5*d)≤8*(4*g^2-12*g+5*d)/(3*g^2):=by
  have E:8*(4*g^2-12*g+5*d)/(3*g^2)-(32/3-96/(5*d))=
      8*(5*d-6*g)^2/(15*d*g^2):=by
    field_simp [D.ne',G0.ne'] <;> ring
  exact sub_nonneg.mp (E.symm ▸ div_nonneg (by positivity) (by positivity))

theorem full_Btwo_uniform {N:ℕ} (H:0<N):
    32/3-96/(5*(N:ℝ))≤shortTwoSquared N:=
  (complete_square_bound (by exact_mod_cast H) (G_positive H)).trans (Btwo_lower H)

theorem relative_Btwo_uniform {N:ℕ} (H:2≤N):
    32/3-96/(5*((N:ℝ)-1))≤relativeTwoSquared N:=by
  have NP:2≤(N:ℝ):=by exact_mod_cast H
  exact (complete_square_bound (by linarith) (relative_G_positive H)).trans
    (relative_Btwo_lower H)

theorem relative_Btwo_rank3_uniform {N:ℕ} (H:3≤N):
    (16/15:ℝ)≤relativeTwoSquared N:=by
  have NP:3≤(N:ℝ):=by exact_mod_cast H
  calc
    16/15=32/3-96/(5*(2:ℝ)):=by norm_num
    _≤32/3-96/(5*((N:ℝ)-1)):=by
      apply sub_le_sub_left
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    _≤relativeTwoSquared N:=relative_Btwo_uniform (by omega)

end
end AdS4CFT3.M2AllRankProtectedStressBounds
