import AdS4CFT3.TwistedABJMRankThreeLevelOneQuarticLeading
import AdS4CFT3.TwistedABJMRankThreeLevelOneFullyPolynomial
import Mathlib.Topology.Sequences
/-! # Local compact root control for the jointly polynomial square test
At a balanced chemical point with nonzero universal quartic
leading coefficient, every balanced nearby parameter has all
quartic roots in one fixed compact disk. The coefficient
bound follows from ordinary continuity of the explicit scalar
quartic coefficients, not from physical regularity of the
candidate roots. Consequently a sample with no algebraic
common root of the universal two-polynomial tests has a whole
neighborhood free of such common roots. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Filter Finset

theorem level_one_quartic_leading_continuous:Continuous levelOneQuarticLeading:=by
  unfold levelOneQuarticLeading;fun_prop
theorem level_one_quartic_coeffs_continuous:
    Continuous levelOneQuarticCoeff0∧Continuous levelOneQuarticCoeff1∧
      Continuous levelOneQuarticCoeff2∧Continuous levelOneQuarticCoeff3:=by
  unfold levelOneQuarticCoeff0 levelOneQuarticCoeff1 levelOneQuarticCoeff2 levelOneQuarticCoeff3
    fourLinearCoeff0 fourLinearCoeff1 fourLinearCoeff2 fourLinearCoeff3
  refine ⟨?_,?_,?_,?_⟩ <;>fun_prop

theorem level_one_quartic_uniform_local_root_bound (Y₀:Flavors)
    (L:levelOneQuarticLeading Y₀≠0):
    ∃M:ℝ,0<M∧∀ᶠY in 𝓝 Y₀,balanced Y→∀z:ℂ,levelOneSquareQuartic Y z=0→‖z‖≤M:=by
  let δ:ℝ:=‖levelOneQuarticLeading Y₀‖/2
  let K:ℝ:=‖levelOneQuarticCoeff0 Y₀‖+‖levelOneQuarticCoeff1 Y₀‖+
    ‖levelOneQuarticCoeff2 Y₀‖+‖levelOneQuarticCoeff3 Y₀‖+1
  have dp:0<δ:=by unfold δ;exact div_pos (norm_pos_iff.mpr L) (by norm_num)
  have kp:0<K:=by unfold K;positivity
  have HC:δ<‖levelOneQuarticLeading Y₀‖:=by unfold δ;linarith [norm_pos_iff.mpr L]
  have A:∀ᶠY in 𝓝 Y₀,δ≤‖levelOneQuarticLeading Y‖:=
    ((level_one_quartic_leading_continuous.continuousAt.tendsto.norm).eventually (Ioi_mem_nhds HC)).mono
      (fun Y h=>le_of_lt h)
  obtain ⟨C0,C1,C2,C3⟩:=level_one_quartic_coeffs_continuous
  have H0:‖levelOneQuarticCoeff0 Y₀‖<K:=by unfold K;linarith [norm_nonneg (levelOneQuarticCoeff1 Y₀),norm_nonneg (levelOneQuarticCoeff2 Y₀),norm_nonneg (levelOneQuarticCoeff3 Y₀)]
  have H1:‖levelOneQuarticCoeff1 Y₀‖<K:=by unfold K;linarith [norm_nonneg (levelOneQuarticCoeff0 Y₀),norm_nonneg (levelOneQuarticCoeff2 Y₀),norm_nonneg (levelOneQuarticCoeff3 Y₀)]
  have H2:‖levelOneQuarticCoeff2 Y₀‖<K:=by unfold K;linarith [norm_nonneg (levelOneQuarticCoeff0 Y₀),norm_nonneg (levelOneQuarticCoeff1 Y₀),norm_nonneg (levelOneQuarticCoeff3 Y₀)]
  have H3:‖levelOneQuarticCoeff3 Y₀‖<K:=by unfold K;linarith [norm_nonneg (levelOneQuarticCoeff0 Y₀),norm_nonneg (levelOneQuarticCoeff1 Y₀),norm_nonneg (levelOneQuarticCoeff2 Y₀)]
  have E0:∀ᶠY in 𝓝 Y₀,‖levelOneQuarticCoeff0 Y‖≤K:=
    (C0.continuousAt.tendsto.norm.eventually (Iio_mem_nhds H0)).mono (fun Y h=>le_of_lt h)
  have E1:∀ᶠY in 𝓝 Y₀,‖levelOneQuarticCoeff1 Y‖≤K:=
    (C1.continuousAt.tendsto.norm.eventually (Iio_mem_nhds H1)).mono (fun Y h=>le_of_lt h)
  have E2:∀ᶠY in 𝓝 Y₀,‖levelOneQuarticCoeff2 Y‖≤K:=
    (C2.continuousAt.tendsto.norm.eventually (Iio_mem_nhds H2)).mono (fun Y h=>le_of_lt h)
  have E3:∀ᶠY in 𝓝 Y₀,‖levelOneQuarticCoeff3 Y‖≤K:=
    (C3.continuousAt.tendsto.norm.eventually (Iio_mem_nhds H3)).mono (fun Y h=>le_of_lt h)
  refine ⟨max 1 (4*K/δ),lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  filter_upwards [A,E0,E1,E2,E3] with Y a e0 e1 e2 e3
  intro Bal z E
  rw [level_one_quartic_expansion Bal] at E
  exact scalar_quartic_root_bound dp kp.le a e3 e2 e1 e0 E

#print axioms level_one_quartic_uniform_local_root_bound
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
