import AdS4CFT3.RenyiStressResponse
import AdS4CFT3.OrdinaryRenyi
import AdS4CFT3.CenteredStressLimit
import AdS4CFT3.MassGasTwoWard
/-! # Ordinary (unprotected) disk Rényi slope from the interacting ABJM mass jet
The replica-thermal Ward input is a hyperbolic polar integral of the CFT
stress tensor, not the output coefficient. The separate localization mass
Ward identity fixes the microscopic position-space C_T at each finite rank.
No derivative of a large-N limiting free energy is interchanged. -/
noncomputable section
namespace AdS4CFT3.Renyi.Response
open Real Filter Set MassGas
open scoped Topology
/-- Input: the replica thermal energy covariance, before radial integration. -/
def ThermalWard (s C:ℝ):Prop:=Tendsto (wardSlope C) atTop (𝓝 s)
lemma thermal_answer {s C:ℝ}(h:ThermalWard s C):s=π^4*C/12:=tendsto_nhds_unique h (universal_slope C)
theorem finite_rank {k n:ℕ}{c s:ℝ}(hw:MassGas.MassWard k n c)
    (hR:ThermalWard s (3/(32*π^2)*c)):
    s=deriv (deriv (MassGas.free k n)) 0/2:=by
  rw [thermal_answer hR,hw];field_simp [pi_ne_zero] <;> ring
theorem two_k1 {c s:ℝ}(hw:MassGas.MassWard 1 2 c)(hR:ThermalWard s (3/(32*π^2)*c)):s=7*π^2/24:=by
  rw [finite_rank hw hR,Two.hessian_k1];ring
theorem two_k2 {c s:ℝ}(hw:MassGas.MassWard 2 2 c)(hR:ThermalWard s (3/(32*π^2)*c)):s=π^2/3:=by
  rw [finite_rank hw hR,Two.hessian_k2];ring
theorem planar_ordinary {k:ℕ}(hk:0<k){c s:ℕ→ℝ}(hw:∀n,MassGas.MassWard k n (c n))
    (hR:∀n,ThermalWard (s n) (3/(32*π^2)*c n)):
    Tendsto (fun n=>s n/Tilt.size n) atTop (𝓝 (π*sqrt (2*(k:ℝ))/6)):=by
  have h:=(Centered.hessian_limit hk).div_const 2
  have ee:Tilt.rate k/2=π*sqrt (2*(k:ℝ))/6:=by unfold Tilt.rate;ring
  rw [ee] at h;apply h.congr;intro n;rw [finite_rank (hw n) (hR n)];change (deriv (deriv (MassGas.free k n)) 0/Tilt.size n)/2=_;ring
theorem independent_bulk {L G:ℝ} (hG:0<G):
    deriv (fun q=>Ordinary.S q (roundF L G)) 1=π^4*CFT.Stress.central L G/12 ∧
    deriv (fun q=>finitePart q (roundF L G)) 1=deriv (fun q=>Ordinary.S q (roundF L G)) 1/2:=by
  rw [(Ordinary.slope _).deriv,(Ordinary.supersymmetric_slope _).deriv];unfold CFT.Stress.central roundF;constructor <;> field_simp [hG.ne',pi_ne_zero] <;> ring
theorem microscopic_bulk {k:ℕ}(hk:0<k){c s:ℕ→ℝ}(hw:∀n,MassGas.MassWard k n (c n))
    (hR:∀n,ThermalWard (s n) (3/(32*π^2)*c n)):
    Tendsto (fun n=>s n/Tilt.size n) atTop (𝓝 (deriv (fun q=>Ordinary.S q (π*sqrt (2*(k:ℝ))/3)) 1)):=by
  rw [(Ordinary.slope _).deriv];convert planar_ordinary hk hw hR using 2 <;> ring
end AdS4CFT3.Renyi.Response
