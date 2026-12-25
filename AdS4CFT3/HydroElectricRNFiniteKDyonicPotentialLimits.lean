import AdS4CFT3.HydroElectricRNFiniteKDyonicPotentialAnalytic
import AdS4CFT3.HydroElectricRNFiniteKDyonicPotentialGlobal
/-!
# Actual full magnetic-angle retarded laboratory limiting absorption

At any physical real k≠0 and hot nonneutral charge the actual
potential-source laboratory outputs are identified with
the analytic curves. Their closed-domain limits therefore
equal the true static response at s=0 and the true undamped
nonzero-frequency response everywhere else. This completes
the static-frequency source-chart issue without dividing
a zero electric frequency by the Maxwell admittance.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicLab

theorem LabFamily.actual_potential_graph (F:LabFamily) {s:ℂ} (H:s∈closedRight)
    (atLab ayLab h:ℂ):
    StaticGraph F.k (potentialL F.ha F.hot F.hk H F.μ) (potentialU F.ha F.hot F.hk H)
      (potentialV F.ha F.hot F.hk H F.μ) (potentialW F.ha F.hot F.hk H F.μ)
      (potentialT F.ha F.hot F.hk H F.μ) F.C F.S atLab ayLab h
      (staticX F.k (F.l s) (F.u s) (F.v s) F.C F.S atLab ayLab h)
      (staticY F.k (F.l s) (F.u s) (F.v s) F.C F.S atLab ayLab h)
      (F.J0 atLab ayLab h s) (F.Jy atLab ayLab h s) (F.energy atLab ayLab h s):=by
  have A:=actual_static_graph (v:=F.v s) (w:=F.w s) (t:=F.t s) F.hk (F.det_ne H) F.angle atLab ayLab h
  obtain ⟨l,u,v,w,t⟩:=F.actual_coefficients H
  rw [←l,←u,←v,←w,←t]
  exact A

theorem LabFamily.actual_static (F:LabFamily) (atLab ayLab h:ℂ):
    F.J0 atLab ayLab h 0=staticLabDensity F.k (staticL F.ha F.hot F.hk F.μ)
      (staticU F.ha F.hot F.hk) (staticV F.ha F.hot F.hk F.μ) F.C F.S atLab ayLab h ∧
    F.Jy atLab ayLab h 0=staticLabCurrent F.k (staticL F.ha F.hot F.hk F.μ)
      (staticU F.ha F.hot F.hk) (staticV F.ha F.hot F.hk F.μ) F.C F.S atLab ayLab h ∧
    F.energy atLab ayLab h 0=staticLabEnergy F.k (staticL F.ha F.hot F.hk F.μ)
      (staticU F.ha F.hot F.hk) (staticV F.ha F.hot F.hk F.μ)
      (staticW F.ha F.hot F.hk F.μ) (staticT F.ha F.hot F.hk F.μ) F.C F.S atLab ayLab h:=by
  have H:(0:ℂ)∈closedRight:=by simp [closedRight]
  obtain ⟨l,u,v,w,t⟩:=F.actual_coefficients H
  unfold LabFamily.J0 LabFamily.Jy LabFamily.energy
  rw [l,u,v,w,t]
  exact ⟨rfl,rfl,rfl⟩

theorem LabFamily.laboratory_limiting_absorption (F:LabFamily)
    (ω:ℝ) (atLab ayLab h:ℂ):
    Tendsto (fun ε:ℝ=>F.J0 atLab ayLab h (realAxis ω+(ε:ℂ))) (𝓝[>](0:ℝ))
      (𝓝 (F.J0 atLab ayLab h (realAxis ω))) ∧
    Tendsto (fun ε:ℝ=>F.Jy atLab ayLab h (realAxis ω+(ε:ℂ))) (𝓝[>](0:ℝ))
      (𝓝 (F.Jy atLab ayLab h (realAxis ω))) ∧
    Tendsto (fun ε:ℝ=>F.energy atLab ayLab h (realAxis ω+(ε:ℂ))) (𝓝[>](0:ℝ))
      (𝓝 (F.energy atLab ayLab h (realAxis ω))):=by
  have E:Tendsto (fun ε:ℝ=>realAxis ω+(ε:ℂ)) (𝓝[>](0:ℝ))
    (𝓝[closedRight](realAxis ω)):=by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have q:=Complex.continuous_ofReal.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0))
      simpa only [Complex.ofReal_zero,add_zero] using q.const_add (realAxis ω)
    · filter_upwards [self_mem_nhdsWithin] with ε (E:0<ε)
      show 0≤(realAxis ω+(ε:ℂ)).re
      simpa [realAxis,Complex.mul_re,Complex.add_re] using E.le
  have C:=F.lab_closed atLab ayLab h
  exact ⟨(C.1 _ (realAxis_mem ω)).tendsto.comp E,(C.2.1 _ (realAxis_mem ω)).tendsto.comp E,
    (C.2.2 _ (realAxis_mem ω)).tendsto.comp E⟩

theorem LabFamily.true_static_limit (F:LabFamily) (atLab ayLab h:ℂ):
    Tendsto (fun ε:ℝ=>F.J0 atLab ayLab h (ε:ℂ)) (𝓝[>](0:ℝ))
      (𝓝 (staticLabDensity F.k (staticL F.ha F.hot F.hk F.μ)
        (staticU F.ha F.hot F.hk) (staticV F.ha F.hot F.hk F.μ) F.C F.S atLab ayLab h)) ∧
    Tendsto (fun ε:ℝ=>F.Jy atLab ayLab h (ε:ℂ)) (𝓝[>](0:ℝ))
      (𝓝 (staticLabCurrent F.k (staticL F.ha F.hot F.hk F.μ)
        (staticU F.ha F.hot F.hk) (staticV F.ha F.hot F.hk F.μ) F.C F.S atLab ayLab h)) ∧
    Tendsto (fun ε:ℝ=>F.energy atLab ayLab h (ε:ℂ)) (𝓝[>](0:ℝ))
      (𝓝 (staticLabEnergy F.k (staticL F.ha F.hot F.hk F.μ)
        (staticU F.ha F.hot F.hk) (staticV F.ha F.hot F.hk F.μ)
        (staticW F.ha F.hot F.hk F.μ) (staticT F.ha F.hot F.hk F.μ) F.C F.S atLab ayLab h)):=by
  have A:=F.laboratory_limiting_absorption 0 atLab ayLab h
  have h0:realAxis 0=0:=by simp [realAxis]
  rw [h0] at A
  simp only [zero_add] at A
  obtain ⟨p,q,r⟩:=F.actual_static atLab ayLab h
  rw [p,q,r] at A;exact A

end AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicLab
