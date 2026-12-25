import AdS4CFT3.TwistedABJMSignedForceDiskMass
import AdS4CFT3.TwistedDilogAngle
/-! # Continuous marked observables for the two independent magnetic laws
The true radial disk at positive separation is smooth in both color
angles. The weighted force uses the same diagonal selector on the
left color label. These are exactly the observables to which the
original joint marked annulus law applies. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.IndependentDisk
open Real Set MeasureTheory Filter
open AdS4CFT3.Twisted.RadialBethe
open AdS4CFT3.Twisted.CyclicSector.SplitDiagonal

def colorPhase (η:ℝ)(z:(ℝ×ℝ)×ℝ):ℝ:=η-(z.1.1+z.1.2)/2
def markedSplitKernel (b:Bool)(α β η:ℝ)(z:(ℝ×ℝ)×ℝ):ℝ:=
  splitKernel b α β (colorPhase η z) z.2
def markedSignedKernel (b:Bool)(α β η:ℝ)(z:(ℝ×ℝ)×ℝ):ℝ:=
    signedSelector b α β (η-z.1.1)*signedRadialDisk α β (colorPhase η z) z.2

theorem disk_node_positive_distance (θ:ℝ){s:ℝ}(S:0<s):node θ (-s)≠0:=by
  intro N
  have H:=congrArg norm (sub_eq_zero.mp N).symm
  change ‖(Real.exp (-s):ℂ)*phase θ‖=‖(1:ℂ)‖ at H
  rw [norm_mul,norm_phase,mul_one,norm_one,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le] at H
  exact (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr S)).ne H

theorem continuous_disk_log_at {E:Type*}[TopologicalSpace E]{θ s:E→ℝ}{x:E}
    (C:ContinuousAt θ x)(D:ContinuousAt s x)(S:0<s x):
    ContinuousAt (fun z=>diskLog (θ z) (s z)) x:=by
  have H:=joint_realLog (disk_node_positive_distance (θ x) S)
  have L:=H.comp (f:=fun z=>(-s z,θ z)) (D.neg.prodMk C)
  have G: (fun z=>diskLog (θ z) (s z))=(fun z=> -(realLog (θ z) (-(s z)))):=by
    funext z;unfold diskLog realLog;ring
  rw [G]
  exact L.neg

theorem marked_split_cont_on_positive (b:Bool)(α β η:ℝ):
    ContinuousOn (markedSplitKernel b α β η) {z:(ℝ×ℝ)×ℝ|0<z.2}:=by
  have C:Continuous (colorPhase η):=by unfold colorPhase;fun_prop
  have A:Continuous (fun z=>(lowLeft α (colorPhase η z))):=by unfold lowLeft;fun_prop
  have B:Continuous (fun z=>(lowRight α (colorPhase η z))):=by unfold lowRight;fun_prop
  have D:Continuous (fun z=>(highLeft β (colorPhase η z))):=by unfold highLeft;fun_prop
  have E:Continuous (fun z=>(highRight β (colorPhase η z))):=by unfold highRight;fun_prop
  intro z hz
  have S:0<z.2:=hz
  cases b
  · exact ((continuous_disk_log_at E.continuousAt continuous_snd.continuousAt S).sub
      (continuous_disk_log_at D.continuousAt continuous_snd.continuousAt S)).continuousWithinAt
  · exact ((continuous_disk_log_at A.continuousAt continuous_snd.continuousAt S).sub
      (continuous_disk_log_at B.continuousAt continuous_snd.continuousAt S)).continuousWithinAt

theorem marked_signed_cont_on_positive (b:Bool)(α β η:ℝ):
    ContinuousOn (markedSignedKernel b α β η) {z:(ℝ×ℝ)×ℝ|0<z.2}:=by
  have C:Continuous (colorPhase η):=by unfold colorPhase;fun_prop
  have A:Continuous (fun z=>(lowLeft α (colorPhase η z))):=by unfold lowLeft;fun_prop
  have B:Continuous (fun z=>(lowRight α (colorPhase η z))):=by unfold lowRight;fun_prop
  have D:Continuous (fun z=>(highLeft β (colorPhase η z))):=by unfold highLeft;fun_prop
  have E:Continuous (fun z=>(highRight β (colorPhase η z))):=by unfold highRight;fun_prop
  have W:Continuous (fun z:(ℝ×ℝ)×ℝ=>signedSelector b α β (η-z.1.1)):=
    (split_signed_selector_cont b α β).comp (continuous_const.sub (continuous_fst.comp continuous_fst))
  intro z hz
  have S:0<z.2:=hz
  have U:=continuous_disk_log_at A.continuousAt continuous_snd.continuousAt S
  have V:=continuous_disk_log_at B.continuousAt continuous_snd.continuousAt S
  have W1:=continuous_disk_log_at D.continuousAt continuous_snd.continuousAt S
  have W2:=continuous_disk_log_at E.continuousAt continuous_snd.continuousAt S
  exact (W.continuousAt.mul (((U.add V).sub W1).sub W2)).continuousWithinAt

theorem marked_split_coincident (b:Bool)(α β η v s:ℝ):
    markedSplitKernel b α β η ((v,v),s)=splitKernel b α β (η-v) s:=by
  unfold markedSplitKernel colorPhase
  rw [show (v+v)/2=v by ring]

theorem marked_signed_coincident (b:Bool)(α β η v s:ℝ):
    markedSignedKernel b α β η ((v,v),s)=signedSelector b α β (η-v)*signedRadialDisk α β (η-v) s:=by
  unfold markedSignedKernel colorPhase
  rw [show (v+v)/2=v by ring]

theorem actual_marked_split_on_pair (b:Bool)(α β η x y s:ℝ):
    markedSplitKernel b α β η ((η-2*x,η-2*y),s)=splitKernel b α β (x+y) s:=by
  unfold markedSplitKernel colorPhase
  rw [show η-((η-2*x)+(η-2*y))/2=x+y by ring]

theorem actual_marked_signed_on_pair (b:Bool)(α β η x y s:ℝ):
    markedSignedKernel b α β η ((η-2*x,η-2*y),s)=
      signedSelector b α β (2*x)*signedRadialDisk α β (x+y) s:=by
  unfold markedSignedKernel colorPhase
  rw [show η-((η-2*x)+(η-2*y))/2=x+y by ring,show η-(η-2*x)=2*x by ring]

#print axioms marked_split_cont_on_positive
#print axioms marked_signed_cont_on_positive
end AdS4CFT3.Twisted.CyclicSector.IndependentDisk

