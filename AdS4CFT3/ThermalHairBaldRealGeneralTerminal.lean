import AdS4CFT3.ThermalHairPolarUVPowerTerminal

/-!
# Real quantitative terminal lemma for BF momenta

The previously checked complex terminal theorem is specialized to
the actual real solution by real embedding/projection. This allows
the same rigorous logarithmically weighted power tail to be used
without re-proving improper integration or assuming a UV expansion.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.RealGeneral
open Set Filter Real
open scoped Topology

theorem real_terminal_power {c K δ : ℝ} (cp : 0<c) (kp : 0≤K) (dp : 0<δ)
    {f g : ℝ→ℝ} (J : ∀r≥c,HasDerivAt f (g r) r)
    (B : ∀r≥c,|g r|≤K*r^(-1-δ)):
    ∃ L : ℝ,Tendsto f atTop (𝓝 L) ∧ (∀r≥c,|f r-L|≤(K/δ)/r^δ) ∧
      Tendsto (fun r=>log r*(f r-L)) atTop (𝓝 0):=by
  let F:=fun r=>(f r:ℂ)
  let G:=fun r=>(g r:ℂ)
  have j:∀r≥c,HasDerivAt F (G r) r:=fun r h=>(J r h).ofReal_comp
  have b:∀r≥c,‖G r‖≤K*r^(-1-δ):=fun r h=>by simpa [G,Complex.norm_real,Real.norm_eq_abs] using B r h
  have T:=Polar.UV.terminal_power cp kp dp j b
  let L:=limUnder atTop F
  change Tendsto F atTop (𝓝 L) ∧ (∀r≥c,‖F r-L‖≤(K/δ)/r^δ) ∧
    Tendsto (fun r=>(log r:ℂ)*(F r-L)) atTop (𝓝 0) at T
  refine ⟨L.re,?_,?_,?_⟩
  · exact Complex.continuous_re.continuousAt.tendsto.comp T.1
  · intro r h
    have e:|f r-L.re|=|(F r-L).re|:=by simp [F,Complex.sub_re]
    rw [e]
    exact (Complex.abs_re_le_norm _).trans (T.2.1 r h)
  · have q:=Complex.continuous_re.continuousAt.tendsto.comp T.2.2
    change Tendsto (fun r=>((log r:ℂ)*(F r-L)).re) atTop (𝓝 (0:ℂ).re) at q
    simpa [F,Complex.mul_re,Complex.sub_re] using q

#print axioms real_terminal_power
end AdS4CFT3.Scalar.Thermal.BF.RealGeneral
