import AdS4CFT3.ThermalHairBaldPolarFundamentalFrame
import AdS4CFT3.ThermalHairBaldPolarFundamentalAmplitude

/-!
# The elementary damped gravitational modes are actually ingoing

For a damped z the stationary lapse and shift blow up at the horizon;
discarding these terms would incorrectly rule out the mode. Instead,
their singular parts cancel in J−H. We explicitly construct the two
advanced metric fields, the finite advanced size derivative and their
limit on the future horizon, with a nonzero smooth size amplitude.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Bald
open Set Filter Complex
open scoped Topology

def regularFrame (r z T : ℂ) : Advanced where
  size:=q z*T/r
  matter:=0
  shift:=2*q z*T/(r*(r+1)^2)
  normal:=0
  lapse:= -2*q z*T*(r+1/r)
  volumeJet:=-q z*T*(1+z/(r+1))/r^2

def incomingFrame (z : ℂ) (r : ℝ) := regularFrame r z (smooth z r)

theorem reconstruct_stationary {r z : ℂ} (rn : r≠0) (fnz : f r≠0) (np : r+1≠0) (h T : ℂ) :
    stationary r (f r) z h (regularFrame r z T) = fun i=>h*T*frame r z i := by
  funext i;fin_cases i <;> dsimp [regularFrame,stationary,frame,pack] <;>
    field_simp [rn,fnz,np] <;> (try dsimp [f]) <;> ring

theorem regular_mixed_row {r z : ℂ} (rn : r≠0) (fnz : f r≠0) (pn : r+1≠0) (zn : z≠0) (nn : z+2≠0)
    (γ h T : ℂ) :
    offSlope r 1 (f r) (2*r) 0 γ (branch z) z (fun i=>h*T*frame r z i)=sizeNormal (f r) z h (regularFrame r z T) := by
  dsimp [offSlope,frame,pack,branch,q,sizeNormal,regularFrame]
  field_simp [rn,fnz,pn,zn,nn] <;> dsimp [f] <;> ring

theorem horizon_frame_continuous (z : ℂ) :
    ContinuousAt (fun r : ℝ=>asFields (incomingFrame z r)) 1 := by
  apply continuousAt_pi.mpr;intro i;fin_cases i <;>
    dsimp [asFields,incomingFrame,regularFrame,smooth] <;> fun_prop (disch:=norm_num)

theorem actual_ingoing (z γ : ℂ) (zn : z≠0) (np : z+2≠0) :
    Ingoing 1 (fun _=>1) speed (fun r=>2*(r:ℂ)) (fun _=>0) γ (branch z) z
      (metric z (amplitude z)) (phase z) (incomingFrame z) (incomingFrame z 1) := by
  refine ⟨(horizon_frame_continuous z).tendsto.mono_left nhdsWithin_le_nhds,Eventually.of_forall (fun _=>Complex.exp_ne_zero _),?_,?_⟩
  · filter_upwards [self_mem_nhdsWithin] with r er
    have p:(r:ℂ)+1≠0:=by exact_mod_cast (show r+1≠0 by change 1<r at er;linarith)
    exact (reconstruct_stationary (nonzero_radius er) (speed_nonzero er) p (z:=z) (phase z r) (smooth z r)).symm
  · filter_upwards [self_mem_nhdsWithin] with r er
    have p:(r:ℂ)+1≠0:=by exact_mod_cast (show r+1≠0 by change 1<r at er;linarith)
    exact regular_mixed_row (nonzero_radius er) (speed_nonzero er) p zn np γ (phase z r) (smooth z r)

theorem size_at_horizon {z : ℂ} (zn : z≠0) (np : z+2≠0) :
    (incomingFrame z 1).size≠0 := by
  dsimp [incomingFrame,regularFrame,q]
  exact div_ne_zero (mul_ne_zero (div_ne_zero zn np) (Complex.exp_ne_zero _)) (by norm_num)

#print axioms actual_ingoing
#print axioms size_at_horizon
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Bald
