import AdS4CFT3.ThermalHairPolarDynamicNormalizedTipCoefficients

/-! Actual ordinary canonical state independence from normalized advanced tip data and radial IVP uniqueness. -/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex
open scoped Topology

theorem NormalizedAdvancedPair.independent_at_every_radius {P:PhysicalWeylProblem} (B:WeylBackground P)
    {z:ℂ} (zn:z≠0) (H:NormalizedAdvancedPair P z) {r:ℝ} (rr:P.R<r):
    LinearIndependent ℂ (fun i=>stateCell (actualReducedPhase P.d P.s P.Z P.p P.b P.g P.lam z (H.w i) r)):=by
  apply Fintype.linearIndependent_iff.mpr
  intro c eq
  let u:=actualReducedPhase P.d P.s P.Z P.p P.b P.g P.lam z
  let W:=waveCombine (c 0) (c 1) (H.w 0) (H.w 1)
  let V:=waveCombine 0 0 (H.w 0) (H.w 1)
  have WJ:=IncomingPacket.linear (H.packet 0) (H.packet 1) (c 0) (c 1)
  have VJ:=IncomingPacket.linear (H.packet 0) (H.packet 1) 0 0
  have zV:∀t:ℝ,V t=0:=by intro t;funext i;simp [V,waveCombine,cellCombine]
  have stateW:stateCell (u W r)=0:=by
    rw [actual_stateCell_is_reduced]
    change (∑i:Fin 2,c i•stateCell (u (H.w i) r))=0 at eq
    rw [Fin.sum_univ_two,actual_stateCell_is_reduced,actual_stateCell_is_reduced] at eq
    rw [←eq]
    funext i
    exact reduced_canonical_linear _ _ _ _ _ _ _ _ _ _ _ _ r i
  have stateV:stateCell (u V r)=0:=by
    rw [actual_stateCell_is_reduced]
    change reducedCanonicalCurve _ _ _ _ _ _ _ _ V r=0
    funext i
    simp only [V,reduced_canonical_linear,zero_mul,add_zero,Pi.zero_apply]
  have raw:=original_state_eq_at_radius B zn WJ.onShell VJ.onShell rr (stateW.trans stateV.symm)
  have path:=actual_original_mode_IVP_unique B.exterior zn WJ.onShell VJ.onShell rr raw
  obtain ⟨a,b⟩:=H.coefficients_zero_of_wave_zero (fun t ht=>(path t ht).trans (zV t))
  intro i
  fin_cases i
  · exact a
  · exact b

def NormalizedAdvancedPair.physicalBasis {P:PhysicalWeylProblem} (B:WeylBackground P)
    {z:ℂ} (zn:z≠0) (H:NormalizedAdvancedPair P z):PhysicalIncomingBasis P z where
  r₀:=P.R+1
  ordinary:=lt_add_one P.R
  w:=H.w
  m:=H.m
  α:=H.α
  β:=H.β
  packet:=H.packet
  independent:=H.independent_at_every_radius B zn (lt_add_one P.R)

#print axioms NormalizedAdvancedPair.independent_at_every_radius
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
