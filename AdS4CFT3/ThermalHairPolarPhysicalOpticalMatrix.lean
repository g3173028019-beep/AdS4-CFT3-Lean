import AdS4CFT3.ThermalHairPolarAbsorptionDeterminant
import AdS4CFT3.ThermalHairPolarSourceReciprocity

/-!
# Realized unit-source Green matrix on every nonzero real frequency

Work with the same actual normalized horizon columns that supply the
invertible source matrix. Both boundary unit drivers are realized
before taking their dissipative determinant. Positivity therefore
does not assume independence of two unconstructed test sources.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux
open Set Filter Complex
open scoped Topology ComplexConjugate

structure ModePacket (R γ lam : ℝ) (d s Z p b mass log weight τ : ℝ→ℝ) (z : ℂ) where
  boundary : BoundaryColumn
  wave : ℝ→Cell
  profile : ℝ→Advanced
  tip : Advanced
  physics : TracedMode R γ lam d s Z p b mass log weight (fun r=>Complex.exp (z*(τ r:ℂ)))
    z boundary.m boundary.h boundary.j boundary.α boundary.β wave profile tip

def Sources.robinC (S : Sources) (κ : ℂ) := κ*S.alphaC-S.betaC
def Sources.robinV (S : Sources) (κ : ℂ) := κ*S.alphaV-S.betaV

theorem Sources.actual_row (S : Sources) (κ c v : ℂ) :
    robinDrive κ (S.α c v) (S.β c v)=S.robinC κ*c+S.robinV κ*v := by
  dsimp [robinDrive,Sources.α,Sources.β,Sources.robinC,Sources.robinV,drive];ring

theorem Realized.actual_driver {R d₀ k p₀ b₀ γ lam : ℝ} {d s Z p b mass log weight τ : ℝ→ℝ}
    (G : RealBackground R d₀ k p₀ b₀ d s Z p b log weight) (gp : 0<γ) (lp : 0<lam) {z : ℂ} (iz : z.re=0) (nz : z≠0)
    {S : Sources} (E : Realized R γ lam d s Z p b mass log weight τ z S) (κ : ℝ) (m j : ℂ) :
    ∃ W : ModePacket R γ lam d s Z p b mass log weight τ z,
      mixedSources κ W.boundary=(m,j) ∧
      S.metricC*W.tip.size+S.metricV*W.tip.matter=m ∧ S.robinC κ*W.tip.size+S.robinV κ*W.tip.matter=j := by
  obtain ⟨⟨c,v⟩,⟨cm,cj⟩,_⟩:=E.Robin_driven G gp lp iz nz κ m j
  obtain ⟨h,q,w,a,t,tc,tv,U⟩:=E.wave c v
  let bnd:BoundaryColumn:=⟨S.m c v,h,q,S.α c v,S.β c v⟩
  let W:ModePacket R γ lam d s Z p b mass log weight τ z:=⟨bnd,w,a,t,U⟩
  refine ⟨W,Prod.ext cm cj,?_,?_⟩
  · change S.metricC*t.size+S.metricV*t.matter=m;rw [tc,tv];exact cm
  · change S.robinC κ*t.size+S.robinV κ*t.matter=j;rw [tc,tv,←S.actual_row];exact cj

theorem Realized.two_port_green {R d₀ k p₀ b₀ γ lam : ℝ} {d s Z p b mass log weight τ : ℝ→ℝ}
    (G : RealBackground R d₀ k p₀ b₀ d s Z p b log weight) (gp : 0<γ) (lp : 0<lam) {z : ℂ} (iz : z.re=0) (nz : z≠0)
    {S : Sources} (E : Realized R γ lam d s Z p b mass log weight τ z S) (A₀ κ : ℝ) (clock : MonotoneOn τ (Ioi R)) :
    ∃ W V : ModePacket R γ lam d s Z p b mass log weight τ z,
      let T:=mixedResponse γ lam A₀ κ z;let J:=mixedSources κ;let L:=normalizedDissipation T J z
      J W.boundary=(1,0) ∧ J V.boundary=(0,1) ∧ (T W.boundary).2=(T V.boundary).1 ∧
      L W.boundary W.boundary*L V.boundary V.boundary-L W.boundary V.boundary*L V.boundary W.boundary=
        ((R^4*γ*horizonWeight R d₀ lam/(Complex.normSq (S.robinDet κ)*Complex.normSq (gap R d₀ lam z)):ℝ):ℂ) ∧
      0<(L W.boundary W.boundary*L V.boundary V.boundary-L W.boundary V.boundary*L V.boundary W.boundary).re := by
  obtain ⟨W,wj,wm,ws⟩:=E.actual_driver G gp lp iz nz κ 1 0
  obtain ⟨V,vj,vm,vs⟩:=E.actual_driver G gp lp iz nz κ 0 1
  have rpc:=(W.physics.fixed_and_Robin_reciprocity G lp iz.ge nz V.physics clock A₀ 0 κ).1
  have det:=normalized_horizon_determinant wm ws vm vs R d₀ p₀ γ lam z
  have r0:=G.radial.radius
  have S0:=Complex.normSq_pos.mpr (E.all_real_Robin_det G gp lp iz nz κ)
  have G0:=Complex.normSq_pos.mpr (gap_real r0 G.lapse lp iz)
  have dpos:=G.lapse
  have pos:0<R^4*γ*horizonWeight R d₀ lam/(Complex.normSq (S.robinDet κ)*Complex.normSq (gap R d₀ lam z)):=by
    dsimp [horizonWeight];positivity
  let L:=normalizedDissipation (mixedResponse γ lam A₀ κ z) (mixedSources κ) z
  have join:L W.boundary W.boundary*L V.boundary V.boundary-L W.boundary V.boundary*L V.boundary W.boundary=
    ((R^4*γ*horizonWeight R d₀ lam/(Complex.normSq (S.robinDet κ)*Complex.normSq (gap R d₀ lam z)):ℝ):ℂ):=by
    unfold L
    rw [W.physics.absorption_entry G lp iz nz W.physics A₀ κ,V.physics.absorption_entry G lp iz nz V.physics A₀ κ,
      W.physics.absorption_entry G lp iz nz V.physics A₀ κ,V.physics.absorption_entry G lp iz nz W.physics A₀ κ]
    have eq:S.robinDet κ=S.metricC*S.robinV κ-S.metricV*S.robinC κ:=rfl
    rw [eq];push_cast at det ⊢
    linear_combination (norm:=ring) (R:ℂ)^4*det
  refine ⟨W,V,wj,vj,mixed_reciprocal_entries wj vj rpc,join,?_⟩
  change 0<(L W.boundary W.boundary*L V.boundary V.boundary-L W.boundary V.boundary*L V.boundary W.boundary).re
  rw [join,Complex.ofReal_re];exact pos

#print axioms Realized.two_port_green
end AdS4CFT3.Scalar.Thermal.Polar.Flux
