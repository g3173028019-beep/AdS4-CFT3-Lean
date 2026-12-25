import AdS4CFT3.ThermalHairPolarFluxRealReflection
import AdS4CFT3.ThermalHairPolarFluxBalance

/-!
# Zero physical source forces zero incoming data at nonzero real frequency

This statement treats the *coupled* compact angular metric and scalar
at finite hair. It concerns the real-frequency axis, not the whole upper
half-plane, a semigroup decay rate, or uniqueness in a different horizon
regularity class. The coupling κ is arbitrary real and can run with μ.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux
open Complex Filter Set
open scoped Topology ComplexConjugate

theorem MetricTrace.reflected {z m h j : ℂ} {w : ℝ→Cell} (M : MetricTrace z w m h j) (iz : z.re=0) :
    MetricTrace (-z) (conjugateWave w) (conj m) (conj h) (conj j) := by
  have two:conj (2:ℂ)=2:=by simpa using Complex.conj_ofReal (2:ℝ)
  have q:=pure_imaginary_conj iz
  constructor
  · exact Complex.continuous_conj.continuousAt.tendsto.comp M.angular
  · simpa [Function.comp_def,conjugateWave,cc,two,q] using Complex.continuous_conj.continuousAt.tendsto.comp M.lapse
  · simpa [Function.comp_def,conjugateWave,cc,two,q] using Complex.continuous_conj.continuousAt.tendsto.comp M.shift
  · simpa [Function.comp_def,conjugateWave,cc,two,q] using Complex.continuous_conj.continuousAt.tendsto.comp M.size
  · simpa [Function.comp_def,conjugateWave,cc,two,q] using Complex.continuous_conj.continuousAt.tendsto.comp M.current

theorem BFPacket.reflected {log weight s : ℝ→ℝ} {w : ℝ→Cell} {α β : ℂ}
    (B : BFPacket (reField log) (reField weight) (reField s) w α β) :
    BFPacket (reField log) (reField weight) (reField s) (conjugateWave w) (conj α) (conj β) := by
  have two:conj (2:ℂ)=2:=by simpa using Complex.conj_ofReal (2:ℝ)
  have three:conj (3:ℂ)=3:=by simpa using Complex.conj_ofReal (3:ℝ)
  constructor
  · simpa [Function.comp_def,conjugateWave,cc,reField] using Complex.continuous_conj.continuousAt.tendsto.comp B.response
  · simpa [Function.comp_def,conjugateWave,cc,reField,two,three] using Complex.continuous_conj.continuousAt.tendsto.comp B.normal

structure RealBackground (R d₀ k p₀ b₀ : ℝ) (d s Z p b log weight : ℝ→ℝ) : Prop where
  radial : Background R (reField d) (reField s) (reField Z) (reField p) (reField b)
  horizon : HorizonGeometry R (reField d) (reField s) (reField Z) (reField p) (reField b) d₀ k p₀ b₀
  infinity : MetricInfinity (reField d) (reField s) (reField Z) (reField p)
  scale : Scale (reField log) (reField weight)
  lapse : 0<d₀

structure TracedMode (R γ lam : ℝ) (d s Z p b mass log weight : ℝ→ℝ) (phase : ℝ→ℂ) (z m h j α β : ℂ)
    (w : ℝ→Cell) (a : ℝ→Advanced) (t : Advanced) : Prop where
  physical : OnShell R (reField d) (reField s) (reField Z) (reField p) (reField b) (reField mass) γ lam z w
  horizon : Ingoing R (reField d) (reField s) (reField Z) (reField p) γ lam z w phase a t
  geometry : MetricTrace z w m h j
  scalar : BFPacket (reField log) (reField weight) (reField s) w α β
  decay : Tendsto (fun r : ℝ=>(r:ℂ)*w r 3) atTop (𝓝 0)

theorem clock_unit (z : ℂ) (iz : z.re=0) (t : ℝ) :
    Complex.exp (z*(t:ℂ))*conj (Complex.exp (z*(t:ℂ)))=1 := by
  rw [←Complex.exp_conj,map_mul,Complex.conj_ofReal,pure_imaginary_conj iz,←Complex.exp_add]
  rw [show z*(t:ℂ)+ -z*(t:ℂ)=0 by ring,Complex.exp_zero]

theorem TracedMode.absorptive_balance {R d₀ k p₀ b₀ γ lam : ℝ} {d s Z p b mass log weight τ : ℝ→ℝ}
    (G : RealBackground R d₀ k p₀ b₀ d s Z p b log weight) (lp : 0<lam) {z m h j α β : ℂ} (iz : z.re=0) (nz : z≠0)
    {w : ℝ→Cell} {a : ℝ→Advanced} {t : Advanced}
    (V : TracedMode R γ lam d s Z p b mass log weight (fun r=>Complex.exp (z*(τ r:ℂ))) z m h j α β w a t) :
    boundaryValue γ lam z m h j α β (conj m) (conj h) (conj j) (conj α) (conj β)=
      -4*z*(R:ℂ)^2*(ingoingNorm R d₀ p₀ γ lam z t.size t.matter:ℂ) := by
  have r2:Tendsto (fun r : ℝ=>(r:ℂ)*conjugateWave w r 3) atTop (𝓝 0):=by
    simpa [Function.comp_def,conjugateWave,cc] using Complex.continuous_conj.continuousAt.tendsto.comp V.decay
  exact actual_two_end_balance G.radial G.infinity G.scale G.horizon G.lapse lp nz iz V.physical (V.physical.reflected iz)
    V.horizon (V.horizon.reflected iz) (Eventually.of_forall fun r=>clock_unit z iz _) rfl rfl
    V.geometry (V.geometry.reflected iz) V.scalar V.scalar.reflected V.decay r2

theorem TracedMode.Robin_no_axis_drive {R d₀ k p₀ b₀ γ lam κ : ℝ} {d s Z p b mass log weight τ : ℝ→ℝ}
    (G : RealBackground R d₀ k p₀ b₀ d s Z p b log weight) (gp : 0<γ) (lp : 0<lam) {z h j α β : ℂ} (iz : z.re=0) (nz : z≠0)
    {w : ℝ→Cell} {a : ℝ→Advanced} {t : Advanced}
    (V : TracedMode R γ lam d s Z p b mass log weight (fun r=>Complex.exp (z*(τ r:ℂ))) z 0 h j α β w a t)
    (mixed : β=(κ:ℂ)*α) : t.size=0 ∧ t.matter=0 := by
  have E:=V.absorptive_balance G lp iz nz
  have sc:conj β=(κ:ℂ)*conj α:=by rw [mixed,map_mul,Complex.conj_ofReal]
  simp only [map_zero] at E
  rw [real_pair_boundary_zero _ _ _ _ _ _ _ _ _ _ _ _ mixed sc] at E
  exact no_incoming_drive_of_zero_flux G.radial.radius G.lapse gp lp nz iz E.symm

theorem TracedMode.Dirichlet_no_axis_drive {R d₀ k p₀ b₀ γ lam : ℝ} {d s Z p b mass log weight τ : ℝ→ℝ}
    (G : RealBackground R d₀ k p₀ b₀ d s Z p b log weight) (gp : 0<γ) (lp : 0<lam) {z h j β : ℂ} (iz : z.re=0) (nz : z≠0)
    {w : ℝ→Cell} {a : ℝ→Advanced} {t : Advanced}
    (V : TracedMode R γ lam d s Z p b mass log weight (fun r=>Complex.exp (z*(τ r:ℂ))) z 0 h j 0 β w a t) :
    t.size=0 ∧ t.matter=0 := by
  have E:=V.absorptive_balance G lp iz nz;simp only [map_zero] at E
  rw [Dirichlet_pair_boundary_zero] at E
  exact no_incoming_drive_of_zero_flux G.radial.radius G.lapse gp lp nz iz E.symm

#print axioms TracedMode.Robin_no_axis_drive
#print axioms TracedMode.Dirichlet_no_axis_drive
end AdS4CFT3.Scalar.Thermal.Polar.Flux
