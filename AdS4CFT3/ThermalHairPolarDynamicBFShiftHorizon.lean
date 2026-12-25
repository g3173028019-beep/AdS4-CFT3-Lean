import AdS4CFT3.ThermalHairPolarDynamicPhysicalBFShift

/-!
# Regularity of the actual BF energy deformation at the future horizon

The remaining diagonal S-shift is finite at a regular nonextremal
tip with positive L; its scalar part even vanishes with s. Since
the true reduced phase tends to zero, the complete real canonical
energy, not just its imaginary part, has a zero ingoing horizon end.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Complex ComplexConjugate Filter Set
open scoped Topology

theorem physical_BF_shift_horizon_limits {R:ℝ} {d s Z:ℝ→ℝ} {D k γ lam:ℝ}
    (rp:0<R) (dz:Tendsto (realLift d) (𝓝[>]R) (𝓝 (D:ℂ))) 
    (sz:Tendsto (realLift s) (𝓝[>]R) (𝓝 0)) (Zz:Tendsto (realLift Z) (𝓝[>]R) (𝓝 (k:ℂ)))
    (en:ellR R D 0 k lam≠0):
    Tendsto (fun r:ℝ=>(physicalBFShift d s Z γ lam r).a) (𝓝[>]R)
      (𝓝 (-lam^2*(lam+2)/(R*(ellR R D 0 k lam)^2))) ∧
    Tendsto (fun r:ℝ=>(physicalBFShift d s Z γ lam r).b) (𝓝[>]R) (𝓝 0):=by
  have d0:Tendsto d (𝓝[>]R) (𝓝 D):=by
    simpa [Function.comp_def,realLift] using (Complex.continuous_re.tendsto (D:ℂ)).comp dz
  have s0:Tendsto s (𝓝[>]R) (𝓝 0):=by
    simpa [Function.comp_def,realLift] using (Complex.continuous_re.tendsto (0:ℂ)).comp sz
  have Z0:Tendsto Z (𝓝[>]R) (𝓝 k):=by
    simpa [Function.comp_def,realLift] using (Complex.continuous_re.tendsto (k:ℂ)).comp Zz
  have h:Tendsto (fun r:ℝ=>r) (𝓝[>]R) (𝓝 R):=tendsto_id.mono_left nhdsWithin_le_nhds
  have H:Tendsto (fun r:ℝ=>ellR r (d r) (s r) (Z r) lam) (𝓝[>]R) (𝓝 (ellR R D 0 k lam)):=by
    unfold ellR;exact ((h.mul Z0).sub (s0.const_mul 2)).add (d0.const_mul lam)
  constructor
  · dsimp [physicalBFShift]
    simpa only [Pi.div_def] using tendsto_const_nhds.div (h.mul (H.pow 2)) (mul_ne_zero rp.ne' (pow_ne_zero 2 en))
  · simpa [physicalBFShift] using ((h.const_mul (3*γ)).mul s0)

theorem reduced_full_BF_energy_horizon_zero {R:ℝ} {d s Z:ℝ→ℝ} {D k γ lam:ℝ}
    (rp:0<R) (dz:Tendsto (realLift d) (𝓝[>]R) (𝓝 (D:ℂ))) 
    (sz:Tendsto (realLift s) (𝓝[>]R) (𝓝 0)) (Zz:Tendsto (realLift Z) (𝓝[>]R) (𝓝 (k:ℂ)))
    (en:ellR R D 0 k lam≠0) {v:ℝ→PhaseCell}
    (H:∀i,Tendsto (fun r=>v r i) (𝓝[>]R) (𝓝 0)):
    Tendsto (fun r=>pairEnergy (fullShift (physicalBFShift d s Z γ lam r) (canonicalRead (v r))))
      (𝓝[>]R) (𝓝 0):=by
  obtain ⟨a,b⟩:=physical_BF_shift_horizon_limits (γ:=γ) (lam:=lam) rp dz sz Zz en
  have a':Tendsto (fun r:ℝ=>((physicalBFShift d s Z γ lam r).a:ℂ)) (𝓝[>]R)
      (𝓝 ((-lam^2*(lam+2)/(R*(ellR R D 0 k lam)^2):ℝ):ℂ)):=
    (Complex.continuous_ofReal.tendsto _).comp a
  have b':Tendsto (fun r:ℝ=>((physicalBFShift d s Z γ lam r).b:ℂ)) (𝓝[>]R) (𝓝 0):=by
    simpa only [Complex.ofReal_zero,Function.comp_def] using (Complex.continuous_ofReal.tendsto (0:ℝ)).comp b
  have X:Tendsto (fun r=>conj (v r 0)) (𝓝[>]R) (𝓝 0):=by
    simpa only [Function.comp_def,map_zero] using (Complex.continuous_conj.tendsto (0:ℂ)).comp (H 0)
  have Y:Tendsto (fun r=>conj (v r 1)) (𝓝[>]R) (𝓝 0):=by
    simpa only [Function.comp_def,map_zero] using (Complex.continuous_conj.tendsto (0:ℂ)).comp (H 1)
  have P:= (H 2).add (a'.mul (H 0))
  have Q:= (H 3).add (b'.mul (H 1))
  have E:= (X.mul P).add (Y.mul Q)
  have J:Tendsto (fun r=>conj (v r 0)*(v r 2+(physicalBFShift d s Z γ lam r).a*v r 0)+
      conj (v r 1)*(v r 3+(physicalBFShift d s Z γ lam r).b*v r 1)) (𝓝[>]R) (𝓝 0):=by simpa using E
  simpa [pairEnergy,fullShift,canonicalRead,physicalBFShift,Function.comp_def] using
    (Complex.continuous_re.tendsto (0:ℂ)).comp J

#print axioms physical_BF_shift_horizon_limits
#print axioms reduced_full_BF_energy_horizon_zero
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
