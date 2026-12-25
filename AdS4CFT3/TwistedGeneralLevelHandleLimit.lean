import AdS4CFT3.TwistedGeneralLevelRemoveCutoff
import AdS4CFT3.TwistedGeneralLevelHandle
import AdS4CFT3.TwistedHandleBasel
/-! # Actual selected Bethe handle asymptotics at every fixed positive k

No microscopic density or angular ansatz is assumed: all modes and both
singular cutoff removals have been established for the finite solutions
at each level. Compare the original single-vacuum handle with the
independently derived round-sphere Fermi-gas partition function. This does
not assert absence of cancellation of the full sum over all Bethe orbits. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Real Filter Finset AdS4CFT3.TwistedContinuumCertificate
open scoped Topology

theorem level_offdiag_scale {N K:ℕ}(kp:0<K)(w:Point N)(θ:Fin N→Fin N→ℝ)(a:ℝ):
    offdiagLog w θ a=sqrt (K:ℝ)*levelOffdiagLog K w θ a:=by
  have kr:0<(K:ℝ):=by exact_mod_cast kp
  have sk:0<sqrt (K:ℝ):=sqrt_pos.mpr kr
  have eq:levelScaleV K N=sqrt (K:ℝ)*scaleV N:=by
    unfold levelScaleV levelWidth scaleV
    field_simp [sk.ne'];rw [Real.sq_sqrt kr.le];ring
  unfold offdiagLog levelOffdiagLog;rw [eq]
  by_cases nz:scaleV N=0
  · simp [nz]
  · field_simp [sk.ne',nz]

theorem level_pair_kernel_limits (K:ℕ)(kp:0<K)(w:(N:ℕ)→Point N)(S:∀N,State (levelTime K kp) (w N)):
    Tendsto (fun N=>offdiagLog (w N) (chiralAngle (w N)) 2) atTop (𝓝 0) ∧
    Tendsto (fun N=>offdiagLog (w N) (vectorAngle (w N)) 1) atTop (𝓝 (sqrt (K:ℝ)*(-(Real.pi^2*rho0/3)))):=by
  have hv:=level_vector_remove_cutoff K kp w S (fun k=> -(∑'n,vectorModeLimit (cutoffRadius k) n)) _
    (fun k=>level_cutoff_limit_from_modes K kp w S (fun N=>vectorAngle (w N)) (by norm_num)
      (cutoffRadius_pos k) _ (vectorMode_sum (cutoffRadius_pos k).le) (fun n=>level_genuine_vector_mode K kp w S (cutoffRadius_pos k) n)) vector_cutoff_basel
  have hc0(k:ℕ):Tendsto (fun N=>levelActualCutLog K (w N) (chiralAngle (w N)) 2 (cutoffRadius k)) atTop (𝓝 0):=by
    have t:=level_cutoff_limit_from_modes K kp w S (fun N=>chiralAngle (w N)) (a:=2) (δ:=cutoffRadius k)
      (by norm_num) (cutoffRadius_pos k) (fun _=>0) summable_zero (fun n=>level_genuine_chiral_mode K kp w S (cutoffRadius_pos k) n)
    simpa using t
  have hc:=level_chiral_remove_cutoff K kp w S (fun _=>0) 0 hc0 tendsto_const_nhds
  constructor
  · have h:=hc.const_mul (sqrt (K:ℝ));rw [mul_zero] at h
    exact h.congr (fun N=>(level_offdiag_scale kp (w N) (chiralAngle (w N)) 2).symm)
  · exact (hv.const_mul (sqrt (K:ℝ))).congr (fun N=>(level_offdiag_scale kp (w N) (vectorAngle (w N)) 1).symm)

theorem genuine_level_handle_limit (K:ℕ)(kp:0<K)(w:(N:ℕ)→Point N)(S:∀N,State (levelTime K kp) (w N)):
    Tendsto (fun N=>Real.log ‖handleAt K (hol (shiftPoint (levelShift K) (w N)))‖/scaleV N)
      atTop (𝓝 (sqrt (K:ℝ)*(4*Real.pi^2*rho0/3))) := by
  obtain ⟨hc,hv⟩:=level_pair_kernel_limits K kp w S
  have h:=level_actual_handle_from_kernels K kp w S 0 _ hc hv
  convert h using 2 <;>ring

theorem genuine_level_handle_round_ratio (K:ℕ)(kp:0<K):
    Tendsto (fun N:ℕ=>Real.log ‖handleAt K (hol (shiftPoint (levelShift K) (genuineLevelVacuum K kp N)))‖/
      (-Real.log (QuantumGas.reducedPartition K N))) atTop (𝓝 2) := by
  have h:=genuine_level_handle_limit K kp (genuineLevelVacuum K kp) (genuineLevelVacuum_state K kp)
  have F:Tendsto (fun N:ℕ=> -Real.log (QuantumGas.reducedPartition K N)/((N:ℝ)*Real.sqrt N)) atTop (𝓝 (Real.pi/3*Real.sqrt (2*(K:ℝ)))):=by simpa using QuantumGas.reduced_partition_large_N (k:=K) kp
  have kr:0<(K:ℝ):=by exact_mod_cast kp
  have sk:0<sqrt (K:ℝ):=sqrt_pos.mpr kr
  have ratio:=h.div F (by positivity)
  have eq: (sqrt (K:ℝ)*(4*Real.pi^2*rho0/3))/(Real.pi/3*Real.sqrt (2*(K:ℝ)))=2:=by
    unfold rho0
    rw [Real.sqrt_mul (by norm_num : 0≤(2:ℝ))]
    field_simp [Real.pi_ne_zero,show Real.sqrt 2≠0 by positivity,sk.ne']
    rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
    ring
  rw [eq] at ratio
  apply ratio.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hn
  unfold scaleV
  exact div_div_div_cancel_right₀ (by positivity : (N:ℝ)*Real.sqrt N≠0) _ _

#print axioms genuine_level_handle_limit
#print axioms genuine_level_handle_round_ratio
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
