import AdS4CFT3.ThermalHairPolarAbelFaithful
import AdS4CFT3.ThermalHairPolarAbelObservablePole
import AdS4CFT3.ThermalHairSchwarzDirichletResponse

/-!
# Rank-one observable poles of actual incoming finite-hair modes

Use the independent geometric and matter amplitudes at the future
horizon, not an independent five-field shooting frame supplied by the
caller. Nonzero horizon data cannot give a wave with all five boundary
readings zero: this follows from the radial five-field Abel law and
the inverse advanced conversion. Both standard and real mixed scalar
ensembles therefore have observable genuine simple source zeros.
The implication is local; it does not postulate or locate a pole.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Abel
open Set Filter Complex Window
open scoped Topology

theorem two_incoming_separate {R a g γ lam : ℝ} {d s Z φ p τ : ℝ→ℝ}
    (chart : ∀t : ℝ,R<t → RealExterior t d s Z φ p g)
    (density : ∀t : ℝ,R<t → ArealDensity t γ d s Z p) (F : GeometricRates d s Z φ p)
    (ra : R<a) {z : ℂ} {v u : ℂ→Cell} (j : AnalyticAt ℂ v z) (k : AnalyticAt ℂ u z)
    (S : CenterColumn R a g γ lam d s Z φ p τ v z) (T : CenterColumn R a g γ lam d s Z φ p τ u z)
    (sc : S.tip.size=1) (sv : S.tip.matter=0) (tc : T.tip.size=0) (tv : T.tip.matter=1) :
    let H:=chart a ra
    separates (H.seedChannels γ lam v) (H.seedChannels γ lam u) z :=by
  let H:=chart a ra;let U:=H.seedChannels γ lam v;let V:=H.seedChannels γ lam u
  have X:=H.traced_at_center ra (density a ra) F j S.matching S.field S.ingoing (μ:=1) zero_lt_one
  have Y:=H.traced_at_center ra (density a ra) F k T.matching T.field T.ingoing (μ:=1) zero_lt_one
  change separates U V z
  intro c b zero
  have h:c*U.h z+b*V.h z=0:=congrFun zero 0
  have l:c*U.j z+b*V.j z=0:=congrFun zero 1
  have m:c*U.m z+b*V.m z=0:=congrFun zero 2
  have β:c*U.beta z+b*V.beta z=0:=congrFun zero 3
  have α:c*U.alpha z+b*V.alpha z=0:=congrFun zero 4
  have B:=X.scalar.combine Y.scalar c b
  change BFPacket _ _ _ _ (c*U.alpha z+b*V.alpha z) (c*U.betaAt 1 z+b*V.betaAt 1 z) at B
  have bp:c*U.betaAt 1 z+b*V.betaAt 1 z=0:=by simpa [BoundaryChannels.betaAt] using β
  rw [α,bp] at B
  have J:=X.geometry.combine Y.geometry c b
  change MetricTrace z _ (c*U.m z+b*V.m z) (c*U.h z+b*V.h z) (c*U.j z+b*V.j z) at J
  rw [m,h,l] at J
  have van:=physical_no_silent_wave chart density F (S.field.combine T.field c b) J B
  obtain ⟨cc,bb⟩:=Schwarz.tip_of_zero_physical_state (S.ingoing.combine T.ingoing c b) van
  simpa only [advCombo,sc,tc,sv,tv,mul_one,mul_zero,zero_add,add_zero] using And.intro cc bb

def VisiblePole (M : SpectralMatrix) (U V : ℂ→Cell) (z : ℂ) :=
  ∀d : ℂ,HasDerivAt M.det d z → d≠0 → M.det z=0 →
  (M.poleVector U V 1 0 z d≠0 ∨ M.poleVector U V 0 1 z d≠0) ∧
  ((¬∃L : Cell,Tendsto (M.tensor U V 1 0) (𝓝[≠]z) (𝓝 L)) ∨
   (¬∃L : Cell,Tendsto (M.tensor U V 0 1) (𝓝[≠]z) (𝓝 L))) ∧
  ∀i j : Fin 5,M.poleVector U V 1 0 z d i*M.poleVector U V 0 1 z d j-
    M.poleVector U V 1 0 z d j*M.poleVector U V 0 1 z d i=0

theorem simple_visible {M : SpectralMatrix} {U V : ℂ→Cell} {z : ℂ}
    (a : M.IsAnalyticAt z) (j : AnalyticAt ℂ U z) (k : AnalyticAt ℂ V z)
    (v : M.observable U V z) : VisiblePole M U V z :=by
  intro d jet nz zero
  exact ⟨M.visible_residue a jet nz zero v,M.full_response_pole a j k jet nz zero v⟩

theorem incoming_poles_visible {R a g γ lam : ℝ} {d s Z φ p τ : ℝ→ℝ}
    (chart : ∀t : ℝ,R<t → RealExterior t d s Z φ p g)
    (density : ∀t : ℝ,R<t → ArealDensity t γ d s Z p) (F : GeometricRates d s Z φ p)
    (ra : R<a) {z : ℂ} {v u : ℂ→Cell} (j : AnalyticAt ℂ v z) (k : AnalyticAt ℂ u z)
    (S : CenterColumn R a g γ lam d s Z φ p τ v z) (T : CenterColumn R a g γ lam d s Z φ p τ u z)
    (sc : S.tip.size=1) (sv : S.tip.matter=0) (tc : T.tip.size=0) (tv : T.tip.matter=1)
    (A B κ : ℂ) (μ : ℝ) :
    let H:=chart a ra;let U:=H.seedChannels γ lam v;let V:=H.seedChannels γ lam u
    VisiblePole (fixedMatrix U V) (U.dirFields γ lam A B μ) (V.dirFields γ lam A B μ) z ∧
    VisiblePole (mixedMatrix U V κ μ) (U.mixFields γ lam A B κ μ) (V.mixFields γ lam A B κ μ) z :=by
  let H:=chart a ra;let U:=H.seedChannels γ lam v;let V:=H.seedChannels γ lam u
  have h:U.IsAnalyticAt z:=(H.five_counterterm_channels (density a ra) F (lam:=lam) j).1
  have l:V.IsAnalyticAt z:=(H.five_counterterm_channels (density a ra) F (lam:=lam) k).1
  have T:=two_incoming_separate chart density F ra j k S T sc sv tc tv
  obtain ⟨X,Y⟩:=true_output_visibility U V T γ lam A B κ μ
  have j₁:=BoundaryChannels.all_stress_analytic h γ lam A B κ μ
  have j₂:=BoundaryChannels.all_stress_analytic l γ lam A B κ μ
  have ad:(fixedMatrix U V).IsAnalyticAt z:=⟨h.m,l.m,h.alpha,l.alpha⟩
  have am:(mixedMatrix U V κ μ).IsAnalyticAt z:=⟨h.m,l.m,j₁.2.2,j₂.2.2⟩
  exact ⟨simple_visible ad j₁.1 j₂.1 X,simple_visible am j₁.2.1 j₂.2.1 Y⟩

#print axioms two_incoming_separate
#print axioms incoming_poles_visible
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Abel
