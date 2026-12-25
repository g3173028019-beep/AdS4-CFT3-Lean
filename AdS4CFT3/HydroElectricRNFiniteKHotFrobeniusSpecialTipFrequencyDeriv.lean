import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusSpecialNormalized
/-!
# Actual frequency derivative of the incoming horizon series

The Cauchy estimate on a fixed frequency disk inside the
half-strip transfers the existing uniform radial majorant to
the true frequency derivatives of both horizon series. Thus
the frequency derivative functions themselves are holomorphic
in the complex radial variable, including the future tip.
This is the missing canonical fourth-jet input at the special
Darboux point, not just convergence of two radial derivatives.
-/
noncomputable section
set_option maxHeartbeats 175000
open Real Complex Set Metric Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius

lemma incoming_frequency_closed_ball {a:ℝ} {s:ℂ} (S:s∈incomingOpenHalfStrip a):
    ∃δ:ℝ,0<δ∧closedBall s δ⊆incomingOpenHalfStrip a:=by
  obtain ⟨r,R,E⟩:=Metric.mem_nhds_iff.mp ((incomingOpenHalfStrip_open a).mem_nhds S)
  exact ⟨r/2,half_pos R,(closedBall_subset_ball (by linarith)).trans E⟩

theorem incoming_term_deriv_bound {a K c:ℝ} (hot:a<3) {s x:ℂ} {δ:ℝ}
    (D:0<δ) (C:closedBall s δ⊆incomingOpenHalfStrip a)
    (X:‖x‖≤frobRadius a K c) (n:ℕ):
    ‖deriv (fun z=>frobTerm a K c z 1 x n) s‖≤frobSeriesMajorant a K c 1 0 n/δ:=by
  have A:DifferentiableOn ℂ (fun z=>frobTerm a K c z 1 x n) (incomingOpenHalfStrip a):=
    (incoming_coeff_holomorphic (K:=K) (c:=c) hot (1:ℂ) n).mul_const (x^n)
  rw [←Complex.cderiv_eq_deriv (incomingOpenHalfStrip_open a) A D C]
  exact Complex.norm_cderiv_le D (fun z Z=>incoming_term_bound hot
    (incoming_open_mem (C (sphere_subset_closedBall Z))) X n)

theorem incoming_first_deriv_bound {a K c:ℝ} (hot:a<3) {s x:ℂ} {δ:ℝ}
    (D:0<δ) (C:closedBall s δ⊆incomingOpenHalfStrip a)
    (X:‖x‖≤frobRadius a K c) (n:ℕ):
    ‖deriv (fun z=>frobFirstTerm a K c z 1 x n) s‖≤frobSeriesMajorant a K c 1 1 n/δ:=by
  have A:DifferentiableOn ℂ (fun z=>frobFirstTerm a K c z 1 x n) (incomingOpenHalfStrip a):=
    ((incoming_coeff_holomorphic (K:=K) (c:=c) hot (1:ℂ) (n+1)).const_mul ((n+1:ℕ):ℂ)).mul_const (x^n)
  rw [←Complex.cderiv_eq_deriv (incomingOpenHalfStrip_open a) A D C]
  exact Complex.norm_cderiv_le D (fun z Z=>incoming_first_bound hot
    (incoming_open_mem (C (sphere_subset_closedBall Z))) X n)

lemma incoming_term_deriv_formula {a K c:ℝ} (hot:a<3) {s:ℂ} (S:s∈incomingOpenHalfStrip a)
    (x:ℂ) (n:ℕ):
    deriv (fun z=>frobTerm a K c z 1 x n) s=
      deriv (fun z=>frobCoeff a K c z 1 n) s*x^n:=by
  have A:=(incoming_coeff_holomorphic (K:=K) (c:=c) hot (1:ℂ) n).differentiableAt
    ((incomingOpenHalfStrip_open a).mem_nhds S)
  exact (A.hasDerivAt.mul_const (x^n)).deriv

lemma incoming_first_deriv_formula {a K c:ℝ} (hot:a<3) {s:ℂ} (S:s∈incomingOpenHalfStrip a)
    (x:ℂ) (n:ℕ):
    deriv (fun z=>frobFirstTerm a K c z 1 x n) s=
      (((n+1:ℕ):ℂ)*deriv (fun z=>frobCoeff a K c z 1 (n+1)) s)*x^n:=by
  have A:=(incoming_coeff_holomorphic (K:=K) (c:=c) hot (1:ℂ) (n+1)).differentiableAt
    ((incomingOpenHalfStrip_open a).mem_nhds S)
  exact ((A.hasDerivAt.const_mul ((n+1:ℕ):ℂ)).mul_const (x^n)).deriv

theorem incoming_field_frequency_deriv_tsum {a K c:ℝ} (hot:a<3) {s x:ℂ}
    (S:s∈incomingOpenHalfStrip a) (X:‖x‖≤frobRadius a K c):
    deriv (fun z=>frobField a K c z 1 x) s=
      ∑'n,deriv (fun z=>frobTerm a K c z 1 x n) s:=by
  exact (Complex.hasSum_deriv_of_summable_norm (frob_majorant_summable a K c 1 0)
    (fun n=>(incoming_coeff_holomorphic hot (1:ℂ) n).mul_const (x^n))
    (incomingOpenHalfStrip_open a)
    (fun n z Z=>incoming_term_bound hot (incoming_open_mem Z) X n) S).tsum_eq.symm

theorem incoming_first_frequency_deriv_tsum {a K c:ℝ} (hot:a<3) {s x:ℂ}
    (S:s∈incomingOpenHalfStrip a) (X:‖x‖≤frobRadius a K c):
    deriv (fun z=>frobFirst a K c z 1 x) s=
      ∑'n,deriv (fun z=>frobFirstTerm a K c z 1 x n) s:=by
  exact (Complex.hasSum_deriv_of_summable_norm (frob_majorant_summable a K c 1 1)
    (fun n=>((incoming_coeff_holomorphic hot (1:ℂ) (n+1)).const_mul ((n+1:ℕ):ℂ)).mul_const (x^n))
    (incomingOpenHalfStrip_open a)
    (fun n z Z=>incoming_first_bound hot (incoming_open_mem Z) X n) S).tsum_eq.symm

theorem incoming_field_frequency_deriv_radial_analytic {a K c:ℝ} (hot:a<3) {s:ℂ}
    (S:s∈incomingOpenHalfStrip a):
    AnalyticAt ℂ (fun x=>deriv (fun z=>frobField a K c z 1 x) s) 0:=by
  obtain ⟨δ,D,C⟩:=incoming_frequency_closed_ball S
  let f:=fun x:ℂ=>∑'n,deriv (fun z=>frobTerm a K c z 1 x n) s
  have W:DifferentiableOn ℂ f (ball (0:ℂ) (frobRadius a K c)):=by
    unfold f
    apply Complex.differentiableOn_tsum_of_summable_norm ((frob_majorant_summable a K c 1 0).div_const δ)
    · intro n
      simp only [incoming_term_deriv_formula hot S]
      exact ((differentiable_id.pow n).const_mul _).differentiableOn
    · exact isOpen_ball
    · intro n x X
      exact incoming_term_deriv_bound hot D C (frob_radial_ball_norm X) n
  apply (W.analyticOnNhd isOpen_ball 0 (mem_ball_self (frobRadius_pos hot K c))).congr
  filter_upwards [ball_mem_nhds (0:ℂ) (frobRadius_pos hot K c)] with x X
  exact (incoming_field_frequency_deriv_tsum hot S (frob_radial_ball_norm X)).symm

theorem incoming_first_frequency_deriv_radial_analytic {a K c:ℝ} (hot:a<3) {s:ℂ}
    (S:s∈incomingOpenHalfStrip a):
    AnalyticAt ℂ (fun x=>deriv (fun z=>frobFirst a K c z 1 x) s) 0:=by
  obtain ⟨δ,D,C⟩:=incoming_frequency_closed_ball S
  let f:=fun x:ℂ=>∑'n,deriv (fun z=>frobFirstTerm a K c z 1 x n) s
  have W:DifferentiableOn ℂ f (ball (0:ℂ) (frobRadius a K c)):=by
    unfold f
    apply Complex.differentiableOn_tsum_of_summable_norm ((frob_majorant_summable a K c 1 1).div_const δ)
    · intro n
      simp only [incoming_first_deriv_formula hot S]
      exact ((differentiable_id.pow n).const_mul _).differentiableOn
    · exact isOpen_ball
    · intro n x X
      exact incoming_first_deriv_bound hot D C (frob_radial_ball_norm X) n
  apply (W.analyticOnNhd isOpen_ball 0 (mem_ball_self (frobRadius_pos hot K c))).congr
  filter_upwards [ball_mem_nhds (0:ℂ) (frobRadius_pos hot K c)] with x X
  exact (incoming_first_frequency_deriv_tsum hot S (frob_radial_ball_norm X)).symm

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
