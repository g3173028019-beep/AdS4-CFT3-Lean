import AdS4CFT3.ThermalHairPolarDynamicRobinUVScale
import AdS4CFT3.ThermalHairPolarDynamicUVNormalizedBlocks

/-!
# Exact full-radius Robin S-deformation with a regular running cutoff

In the transition region the reciprocal-log jet is not inserted
by fiat: tau=r*theta′ is the actual derivative of the cutoff
function. Near the horizon theta=tau=0, while in the UV
tau=−theta². This preserves the exact local canonical algebra.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale

def robinBhatJet (q:Data) (theta tau:ℝ):ℝ:=
  -2*q.gamma*FDot q*theta-2*q.gamma*q.F*tau

def robinV22scaleJet (q:Data) (theta tau:ℝ):ℝ:=
  robinV22scaled q theta+robinBhatJet q theta tau-robinBhatDot q theta

theorem robin_jet_uv (q:Data) (theta:ℝ):
    robinBhatJet q theta (-theta^2)=robinBhatDot q theta:=by
  unfold robinBhatJet robinBhatDot
  ring

theorem robin_V22scale_uv (q:Data) (theta:ℝ):
    robinV22scaleJet q theta (-theta^2)=robinV22scaled q theta:=by
  unfold robinV22scaleJet
  rw [robin_jet_uv]
  ring

theorem robin_zero_shift (q:Data):
    robinV22scaleJet q 0 0=correctedV22scaled q ∧ robinV12 q 0=correctedV12 q:=by
  simp [robinV22scaleJet,robinV22scaled,robinV12,robinBhatJet,robinBhatDot,robinBhat]

def robinPointShift (q:Data) (r theta:ℝ):SymShift:=
  {pointShift q r with b:=(pointShift q r).b+r^3*robinBhat q theta}

def robinPointShiftJet (q:Data) (r theta tau:ℝ):SymShift:=
  {pointShiftJet q r with b:=(pointShiftJet q r).b+
    r^2*(3*robinBhat q theta+robinBhatJet q theta tau)}

def robinReference (q:Data) (r theta tau:ℝ):RealBlocks:=
  fullShiftBlocks (compactReference q r) (robinPointShift q r theta) (robinPointShiftJet q r theta tau)

theorem robin_reference_exact (q:Data) (r theta tau:ℝ) (rn:r≠0) (h:q.rho=(r⁻¹)^2):
    (robinReference q r theta tau).v11=deformedV11normalized q/r^2 ∧
    (robinReference q r theta tau).v12=robinV12 q theta ∧
    (robinReference q r theta tau).v22=r^2*robinV22scaleJet q theta tau:=by
  obtain ⟨a,b,c⟩:=normalized_shifted_entries q r rn h
  have V11:(robinReference q r theta tau).v11=(correctedReference q r).v11:=rfl
  have V12:(robinReference q r theta tau).v12=(correctedReference q r).v12+
      robinBhat q theta*(drift21 q-q.rho*K12 q*aHat q-K22 q*cHat q):=by
    dsimp [robinReference,robinPointShift,robinPointShiftJet,correctedReference,
      fullShiftBlocks,pointShift,pointShiftJet,compactReference]
    rw [h]
    field_simp [rn] <;> ring
  have V22:(robinReference q r theta tau).v22=(correctedReference q r).v22+
      r^2*(robinBhatJet q theta tau+3*robinBhat q theta+
        2*robinBhat q theta*drift22 q-2*q.rho*K12 q*cHat q*robinBhat q theta-
          K22 q*(2*correctedBhat q*robinBhat q theta+(robinBhat q theta)^2)):=by
    dsimp [robinReference,robinPointShift,robinPointShiftJet,correctedReference,
      fullShiftBlocks,pointShift,pointShiftJet,compactReference]
    rw [h]
    field_simp [rn] <;> ring
  rw [V11,V12,V22,a,b,c]
  unfold robinV12 robinV22scaleJet robinV22scaled
  refine ⟨rfl,rfl,?_⟩
  ring

#print axioms robin_reference_exact
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
