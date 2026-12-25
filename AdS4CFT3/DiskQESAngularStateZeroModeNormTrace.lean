import AdS4CFT3.DiskQESAngularStateZeroModeQuantitativeTrace
import AdS4CFT3.DiskQESAngularStateForceGlobalMeasuredMode

/-!
# Quantitative measured zero-mode trace in the full state force norm
The actual closed radial mode retains its genuine finite
axis value and uniform closed-chart height estimate.
The physical full-circle moment contraction gives an
explicit linear dependence on the actual two-dimensional
measured state force, with no norm introduced by hand.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_state_zero_mode_closed_norm_trace {h₀ : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h₀) (P : CirclePeriodicGraph h₀) (F : DiskGradientL2):
    let u:=periodicHeightForce H P F
    let z:=periodicHeightOperator H P u
    ∃v:ℝ→ℝ,Continuous v ∧
      v=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] weakPointwiseCosMoment z 0 0 ∧
      ∀t∈Icc (0:ℝ) 1,|v t|≤8*sqrt (2*π)*‖F‖*t*sqrt t := by
  dsimp only
  let u:=periodicHeightForce H P F
  let z:=periodicHeightOperator H P u
  let J:=weakPointwiseCosMoment F 0 0
  let K:=sqrt (∫s in Ioo (0:ℝ) 1,J s^2)
  have KN:0≤K:=sqrt_nonneg _
  obtain ⟨v,V,R,A,I,L⟩:=actual_state_force_global_measured_mode H P F 0 0
  have F0:=actual_cos_moment_memLp (Lp.memLp F) 0 0
  obtain ⟨axis,L1⟩:=actual_state_zero_mode_axis_height V R F0
  let w:=closedStateModeHeight v axis
  have C:=closed_state_mode_height_continuous (fun t T=>(V.C1 t T).1.continuousAt) L L1
  obtain ⟨WM,WD⟩:=actual_closed_state_mode_height_measured V axis
  have B:K≤sqrt (2*π)*‖F‖:=by
    have E:=actual_cos_moment_squared_bound (Lp.memLp F) 0 0
    rw [←disk_L2_norm_sq_integral] at E
    have B:=sqrt_le_sqrt E
    rw [sqrt_mul (by positivity : 0≤2*π),sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)] at B
    exact B
  refine ⟨w,C,WM,?_⟩
  have I0:Ioo (0:ℝ) 1⊆{t:ℝ | |w t|≤8*sqrt (2*π)*‖F‖*t*sqrt t}:=by
    intro t T
    change |closedStateModeHeight v axis t|≤_
    rw [closed_state_mode_height_interior T]
    have M:|v t|≤8*K*t*sqrt t:=by
      by_cases E:t≤1/2
      · have X:=actual_state_zero_mode_height_source_rim V R F0 L T.1 E
        have Y:t≤sqrt t:=by
          apply (sq_le_sq₀ T.1.le (sqrt_nonneg _)).mp
          rw [sq_sqrt T.1.le]
          nlinarith only [mul_le_mul_of_nonneg_left T.2.le T.1.le]
        have Z:t^3≤t*sqrt t:=by
          have P:t^2≤t:=by nlinarith only [mul_le_mul_of_nonneg_left T.2.le T.1.le]
          calc
            t^3=t*t^2:=by ring
            _≤_:=mul_le_mul_of_nonneg_left (P.trans Y) T.1.le
        have K0:=mul_le_mul_of_nonneg_left Z (mul_nonneg (by norm_num : 0≤(2/3:ℝ)) KN)
        have K1:=mul_le_mul_of_nonneg_right (show (2/3:ℝ)*K≤8*K by linarith only [KN])
          (mul_nonneg T.1.le (sqrt_nonneg t))
        change |v t|≤(2/3)*K*t^3 at X
        linarith only [X,K0,K1]
      · have X:=actual_state_zero_mode_height_source_bound V R F0 L T
        have Y:1/2≤t:=le_of_not_ge E
        have S:t≤sqrt t:=by
          apply (sq_le_sq₀ T.1.le (sqrt_nonneg _)).mp
          rw [sq_sqrt T.1.le]
          nlinarith only [mul_le_mul_of_nonneg_left T.2.le T.1.le]
        have U:1/4≤t*sqrt t:=by nlinarith only [mul_le_mul Y (Y.trans S) (by norm_num : (0:ℝ)≤1/2) T.1.le]
        have Z:=mul_le_mul_of_nonneg_left U (by positivity : 0≤8*K)
        change |v t|≤2*K at X
        linarith only [X,Z]
    have M0:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left B (by norm_num : (0:ℝ)≤8))
      (mul_nonneg T.1.le (sqrt_nonneg t))
    nlinarith only [M,M0]
  have C0:IsClosed {t:ℝ | |w t|≤8*sqrt (2*π)*‖F‖*t*sqrt t}:=
    isClosed_le C.abs ((continuous_const.mul continuous_id).mul continuous_sqrt)
  have I1:=closure_minimal I0 C0
  rw [closure_Ioo zero_ne_one] at I1
  exact I1

#print axioms actual_state_zero_mode_closed_norm_trace
end AdS4CFT3.DiskQES.Angular
