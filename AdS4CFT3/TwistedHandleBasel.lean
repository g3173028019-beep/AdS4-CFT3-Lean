import AdS4CFT3.TwistedHandleRemoveCutoff
import AdS4CFT3.TwistedVacuumPhysical
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Normed.Group.Tannery

/-! The final vector cutoff moment sum and flat chiral average imply the
actual finite Bethe handle limit, with all singular terms already justified
by the microscopic uniform-integrability theorems. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Real Filter AdS4CFT3.TwistedContinuumCertificate
open scoped Topology

def vectorModeLimit (δ:ℝ)(n:ℕ):ℝ :=
  2*rho0*Real.exp (-(n:ℝ)*δ)/(n:ℝ)^2
def vectorBasel (n:ℕ):ℝ:=2*rho0*(1/(n:ℝ)^2)

theorem vectorMode_dom {δ:ℝ}(hd:0≤δ)(n:ℕ):
    ‖vectorModeLimit δ n‖≤vectorBasel n:=by
  have h:exp (-(n:ℝ)*δ)≤1:=Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α:=ℝ) n])
  unfold vectorModeLimit vectorBasel
  rw [Real.norm_of_nonneg (by positivity [rho0_pos])]
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left h (show 0≤2*rho0 by positivity [rho0_pos])]

theorem basel_summable : Summable vectorBasel :=
  hasSum_zeta_two.summable.mul_left (2*rho0)

theorem vectorMode_sum {δ:ℝ}(hd:0≤δ):Summable (vectorModeLimit δ):=
  basel_summable.of_norm_bounded (vectorMode_dom hd)

theorem vectorBasel_sum : (∑'n,vectorBasel n)=Real.pi^2*rho0/3 := by
  unfold vectorBasel
  rw [tsum_mul_left,hasSum_zeta_two.tsum_eq]
  ring

theorem vector_cutoff_basel :
    Tendsto (fun k=> -(∑'n,vectorModeLimit (cutoffRadius k) n)) atTop
        (𝓝 (-(Real.pi^2*rho0/3))) := by
  have hn(n:ℕ):Tendsto (fun k=>vectorModeLimit (cutoffRadius k) n) atTop (𝓝 (vectorBasel n)) := by
    have h:Continuous (fun δ:ℝ=>vectorModeLimit δ n):=by
      unfold vectorModeLimit
      fun_prop
    have lim:=h.continuousAt (x:=0) |>.tendsto
    have eq:vectorModeLimit 0 n=vectorBasel n:=by unfold vectorModeLimit vectorBasel; simp [div_eq_mul_inv]
    rw [eq] at lim
    exact lim.comp cutoffRadius_zero
  have lim:=tendsto_tsum_of_dominated_convergence basel_summable hn (.of_forall (fun k n=>vectorMode_dom (cutoffRadius_pos k).le n))
  rw [vectorBasel_sum] at lim
  exact lim.neg

theorem genuine_handle_from_modes (w:(N:ℕ)→Point N)(S:∀N,State 1 (w N))
    (hvec:∀k n,Tendsto (fun N=>cutMode (w N) (vectorAngle (w N)) 1 (cutoffRadius k) n) atTop (𝓝 (vectorModeLimit (cutoffRadius k) n)))
    (hch:∀k n,Tendsto (fun N=>cutMode (w N) (chiralAngle (w N)) 2 (cutoffRadius k) n) atTop (𝓝 0)):
    Tendsto (fun N=>Real.log ‖handleAt 1 (hol (w N))‖/scaleV N) atTop (𝓝 (4*Real.pi^2*rho0/3)) := by
  have hv:=vector_remove_cutoff w S (fun k=> -(∑'n,vectorModeLimit (cutoffRadius k) n)) _
    (fun k=>cutoff_limit_from_modes w S (fun N=>vectorAngle (w N)) (by norm_num)
      (cutoffRadius_pos k) _ (vectorMode_sum (cutoffRadius_pos k).le) (hvec k)) vector_cutoff_basel
  have hc0(k:ℕ):Tendsto (fun N=>actualCutLog (w N) (chiralAngle (w N)) 2 (cutoffRadius k)) atTop (𝓝 0):=by
    have t:=cutoff_limit_from_modes w S (fun N=>chiralAngle (w N)) (a:=2) (δ:=cutoffRadius k)
      (by norm_num) (cutoffRadius_pos k) (fun _=>0) summable_zero (hch k)
    simpa using t
  have hc:=chiral_remove_cutoff w S (fun _=>0) 0 hc0 tendsto_const_nhds
  have h:=actual_handle_from_kernels w S 0 (-(Real.pi^2*rho0/3)) hc hv
  convert h using 2 <;>ring

theorem genuine_handle_round_ratio (w:(N:ℕ)→Point N)(S:∀N,State 1 (w N))
    (hvec:∀k n,Tendsto (fun N=>cutMode (w N) (vectorAngle (w N)) 1 (cutoffRadius k) n) atTop (𝓝 (vectorModeLimit (cutoffRadius k) n)))
    (hch:∀k n,Tendsto (fun N=>cutMode (w N) (chiralAngle (w N)) 2 (cutoffRadius k) n) atTop (𝓝 0)):
    Tendsto (fun N=>Real.log ‖handleAt 1 (hol (w N))‖/(-Real.log (QuantumGas.reducedPartition 1 N))) atTop (𝓝 2) := by
  have h:=genuine_handle_from_modes w S hvec hch
  have F:Tendsto (fun N:ℕ=> -Real.log (QuantumGas.reducedPartition 1 N)/((N:ℝ)*Real.sqrt N)) atTop (𝓝 (Real.pi/3*Real.sqrt 2)):=by simpa using QuantumGas.reduced_partition_large_N (k:=1) (by decide)
  have ratio:=h.div F (by positivity)
  have eq: (4*Real.pi^2*rho0/3)/(Real.pi/3*Real.sqrt 2)=2:=by
    unfold rho0
    field_simp [Real.pi_ne_zero,show Real.sqrt 2≠0 by positivity]
    rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
    ring
  rw [eq] at ratio
  apply ratio.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hn
  unfold scaleV
  exact div_div_div_cancel_right₀ (by positivity : (N:ℝ)*Real.sqrt N≠0) _ _

#print axioms vector_cutoff_basel
#print axioms genuine_handle_from_modes
#print axioms genuine_handle_round_ratio
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
