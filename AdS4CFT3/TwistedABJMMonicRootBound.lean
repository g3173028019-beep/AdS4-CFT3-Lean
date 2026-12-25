import AdS4CFT3.TwistedABJMSymmetricQuotientChart
/-! # Bounded symmetric coefficients give bounded physical roots
This elementary Cauchy estimate is applied to the genuine monic
characteristic chart, and is independent of the large-N Bethe
asymptotics. If its N lower coefficients are bounded by M≥0,
every root has modulus ≤ max(1,N M). It is sufficient for finite
dimensional compact extraction of unordered spectra when passing
to nearby coefficient zeros. -/
noncomputable section
open scoped Classical Polynomial
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial
variable {N:ℕ}

theorem monicCoefficientPoly_eval (c:Fin N→ℂ)(z:ℂ):
    (monicCoefficientPoly c).eval z=z^N+∑i:Fin N,z^i.val*c i:=by
  rw [monicCoefficientPoly,eval_add,eval_X_pow,coefficientPoly_eval]

theorem monic_root_bound (c:Fin N→ℂ){M:ℝ}(m0:0≤M)(H:∀i,‖c i‖≤M)
    {z:ℂ}(root:(monicCoefficientPoly c).IsRoot z):
    ‖z‖≤max 1 ((N:ℝ)*M):=by
  by_contra! large
  have z1:1<‖z‖:=(le_max_left _ _).trans_lt large
  have zn:0<‖z‖:=by linarith
  have nz:z≠0:=norm_pos_iff.mp zn
  have npos:0<N:=by
    by_contra! E
    have Z:N=0:=by omega
    subst N
    change (monicCoefficientPoly c).eval z=0 at root
    rw [monicCoefficientPoly_eval] at root
    simp at root
  change (monicCoefficientPoly c).eval z=0 at root
  rw [monicCoefficientPoly_eval] at root
  have A:z^N= -(∑i:Fin N,z^i.val*c i):=eq_neg_of_add_eq_zero_left root
  have B:‖z‖^N=‖∑i:Fin N,z^i.val*c i‖:=by
    rw [←norm_pow,A,norm_neg]
  have C:‖∑i:Fin N,z^i.val*c i‖≤(N:ℝ)*(‖z‖^(N-1)*M):=by
    calc
      _≤∑i:Fin N,‖z^i.val*c i‖:=norm_sum_le _ _
      _≤∑i:Fin N,‖z‖^(N-1)*M:=by
        apply sum_le_sum
        intro i _
        rw [norm_mul,norm_pow]
        exact mul_le_mul (pow_le_pow_right₀ z1.le (by have E:=i.isLt;omega)) (H i)
          (norm_nonneg _) (pow_nonneg zn.le _)
      _=_:=by simp
  have C0:‖z‖^N≤(N:ℝ)*(‖z‖^(N-1)*M):=B.trans_le C
  have P:‖z‖^N=‖z‖^(N-1)*‖z‖:=by rw [←pow_succ,show N-1+1=N by omega]
  rw [P] at C0
  have C':‖z‖^(N-1)*‖z‖≤‖z‖^(N-1)*((N:ℝ)*M):=by
    calc
      _≤(N:ℝ)*(‖z‖^(N-1)*M):=C0
      _=_:=by ring
  have bound:‖z‖≤(N:ℝ)*M:=le_of_mul_le_mul_left C' (pow_pos zn _)
  exact (not_le_of_gt ((le_max_right _ _).trans_lt large)) bound

theorem coefficient_neighborhood_root_bound (c₀ c:CoeffPoint N)(near:‖c-c₀‖<1):
    (∀a:(Fin N),‖lowerTuple c a‖≤‖c₀‖+1)∧(∀a:(Fin N),‖upperTuple c a‖≤‖c₀‖+1):=by
  have H(u:CoeffIndex N):‖c u‖≤‖c₀‖+1:=by
    have T:‖c‖≤‖c-c₀‖+‖c₀‖:=by
      simpa only [sub_add_cancel] using norm_add_le (c-c₀) c₀
    exact (norm_le_pi_norm c u).trans (T.trans (by linarith))
  exact ⟨fun i=>H (.inl i),fun j=>H (.inr j)⟩

#print axioms monic_root_bound
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
