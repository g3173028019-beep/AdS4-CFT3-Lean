import AdS4CFT3.ThermalHairPolarDynamicKineticEnergy
import AdS4CFT3.ThermalHairPolarFluxConservation

/-!
# Exact nonstatic finite-hair master jets and conserved Darboux form

The two geometric configuration variables are differentiated on
an actual original constrained exterior solution, using the
Einstein–KG background speed and scalar-gradient jets. The
canonical bracket is transported from the established on-shell
±z current by a genuine reversal of the stationary shift.
The result is a differential, nonstatic physical chart, not only
a pointwise linear-algebra normal form.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Set Filter Complex
open scoped Topology

variable {R : ℝ} {d s Z p b mass : ℝ→ℂ} {γ lam z : ℂ}

structure PhysicalJets (R : ℝ) (d s Z p b : ℝ→ℂ) (γ : ℂ) : Prop where
  background : Background R d s Z p b
  speed : ∀r>R,HasDerivAt s (speedJet r (s r) (Z r) (p r) γ) r
  gradient : ∀r>R,HasDerivAt p (scalarGradientJet r (d r) (s r) (Z r) (p r) (b r) γ) r
  chartTotal : ∀r>R,total r (d r) (s r) (Z r) (p r) γ lam≠0

theorem time_flip_velocity (r d s Z p b M γ lam z : ℂ) (w : Cell):
    velocity r d s Z p b M γ lam (-z) (flipTime w)=flipTime (velocity r d s Z p b M γ lam z w):=by
  have e:offSlope r d s Z p γ lam (-z) (flipTime w)=offSlope r d s Z p γ lam z w:=by
    simp [offSlope,flipTime,pack,div_neg,neg_div]
  funext i
  fin_cases i <;> simp [velocity,offSlope,flipTime,pack,pow_two,div_neg,neg_div] <;> ring

theorem time_flip_hamiltonian (r d s Z p b γ lam z : ℂ) (w : Cell):
    diagonal r d s Z p b γ lam (-z) (flipTime w)=diagonal r d s Z p b γ lam z w:=by
  unfold diagonal offSlope hamiltonLoad
  simp [flipTime,pack,pow_two,div_neg,neg_div]

theorem time_flip_solution {w : ℝ→Cell} (W : OnShell R d s Z p b mass γ lam z w):
    OnShell R d s Z p b mass γ lam (-z) (fun r=>flipTime (w r)):=by
  constructor
  · intro r hr i
    rw [time_flip_velocity]
    fin_cases i
    · exact W.wave r hr 0
    · exact (W.wave r hr 1).neg
    · exact W.wave r hr 2
    · exact W.wave r hr 3
    · exact W.wave r hr 4
  · intro r hr
    rw [time_flip_hamiltonian];exact W.hamiltonian r hr

def curve (s p : ℝ→ℂ) (z : ℂ) (w : ℝ→Cell) (r : ℝ):Quad:=read r (s r) (p r) z (w r)

theorem actual_grav_jet (G : PhysicalJets (lam:=lam) R d s Z p b γ) {w : ℝ→Cell}
    (W : OnShell R d s Z p b mass γ lam z w) (zn : z≠0) {r : ℝ} (hr : R<r):
    HasDerivAt (fun t=>(curve s p z w t).grav)
      (gravVelocity r (d r) (s r) (Z r) (p r) (b r) (mass r) γ lam z (w r)) r:=by
  have j:HasDerivAt (fun r : ℝ=>(r:ℂ)) 1 r:=by simpa using (hasDerivAt_id' r).ofReal_comp
  have H:=((j.fun_mul (W.wave r hr 2)).fun_sub (((G.speed r hr).fun_mul (W.wave r hr 1)).div_const (2*z)))
  convert H using 1 <;> dsimp [curve,read,gravVelocity] <;> ring

theorem actual_scalar_jet (G : PhysicalJets (lam:=lam) R d s Z p b γ) {w : ℝ→Cell}
    (W : OnShell R d s Z p b mass γ lam z w) {r : ℝ} (hr : R<r):
    HasDerivAt (fun t=>(curve s p z w t).scalar)
      (scalarVelocity r (d r) (s r) (Z r) (p r) (b r) (mass r) γ lam z (w r)) r:=by
  have j:HasDerivAt (fun r : ℝ=>(r:ℂ)) 1 r:=by simpa using (hasDerivAt_id' r).ofReal_comp
  have H:=(W.wave r hr 3).fun_sub ((j.fun_mul (G.gradient r hr)).fun_mul (W.wave r hr 2))
  convert H using 1 <;> dsimp [curve,read,scalarVelocity] <;> ring

theorem actual_chart_reconstruction (G : PhysicalJets (lam:=lam) R d s Z p b γ) {w : ℝ→Cell}
    (W : OnShell R d s Z p b mass γ lam z w) (zn : z≠0) {r : ℝ} (hr : R<r):
    restore r (d r) (s r) (Z r) (p r) (b r) γ lam z (curve s p z w r)=w r:=
  restore_read (Complex.ofReal_ne_zero.mpr (G.background.radius.trans hr).ne')
    (G.background.positiveSpeed r hr) zn (d r) (Z r) (p r) (b r) γ lam (G.chartTotal r hr) (w r) (W.hamiltonian r hr)

def pairCurve (d s Z p b : ℝ→ℂ) (γ lam z : ℂ) (w y : ℝ→Cell) (r : ℝ):ℂ:=
  canonicalPair r (d r) (s r) (Z r) (p r) (b r) γ lam z (curve s p z w r) (curve s p z y r)

theorem actual_canonical_pair_reading (G : PhysicalJets (lam:=lam) R d s Z p b γ)
    {w y : ℝ→Cell}
    (W : OnShell R d s Z p b mass γ lam z w) (Y : OnShell R d s Z p b mass γ lam z y)
    (zn : z≠0) {r : ℝ} (hr : R<r):
    pairCurve d s Z p b γ lam z w y r=
      value d s Z p γ lam z w (fun t=>flipTime (y t)) r:=by
  unfold pairCurve value
  rw [←true_canonical_pair (G.background.positiveSpeed r hr) zn r (d r) (Z r) (p r) (b r) γ lam (G.chartTotal r hr),
    actual_chart_reconstruction G W zn hr,actual_chart_reconstruction G Y zn hr]

theorem actual_canonical_pair_conserved (G : PhysicalJets (lam:=lam) R d s Z p b γ)
    {w y : ℝ→Cell}
    (W : OnShell R d s Z p b mass γ lam z w) (Y : OnShell R d s Z p b mass γ lam z y)
    (zn : z≠0) {r t : ℝ} (hr : R<r) (ht : R<t):
    pairCurve d s Z p b γ lam z w y r=pairCurve d s Z p b γ lam z w y t:=by
  rw [actual_canonical_pair_reading G W Y zn hr,actual_canonical_pair_reading G W Y zn ht]
  exact current_const G.background W (time_flip_solution Y) zn hr ht

#print axioms actual_grav_jet
#print axioms actual_scalar_jet
#print axioms actual_canonical_pair_conserved
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
