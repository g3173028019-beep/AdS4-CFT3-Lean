import AdS4CFT3.ThermalHairPolarGenuineRetardedStress
import AdS4CFT3.ThermalHairPolarStrictAbsorptivePort

/-!
# Absolute coupled polar Kubo matrix directly from a regular black hole

The original two-port flux theorem used a prescribed realized source
plane. Construct that plane out of the same regular Einstein–scalar
background here. Reciprocity, strict absorption in every nonzero
complex source direction, and the absolute determinant with its
Newton constant, harmonic norm and measured BF scale now coexist for
the same pair of unity-normalized future-horizon columns.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Complex
open scoped Topology

namespace StationaryHair
variable {R k d₀ p₀ p₁ l B₀ U₀ g γ lam μ : ℝ} {d s Z φ p τ : ℝ→ℝ}
variable (H : StationaryHair R k d₀ p₀ p₁ l B₀ U₀ g γ d s Z φ p τ)
include H

theorem clock_monotone : MonotoneOn τ (Ioi R) :=by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi R)
  · exact fun r h=>(H.clock r h).continuousAt.continuousWithinAt
  · exact fun r h=>(H.clock r (interior_subset h)).differentiableAt.differentiableWithinAt
  · intro r h;rw [(H.clock r (interior_subset h)).deriv];exact div_nonneg zero_le_one (H.tip.speed r (interior_subset h)).le

theorem genuine_onsager_and_absorption {b G₄ N : ℝ} (rb : R<b) (F : GeometricRates d s Z φ p)
    (gp : 0<γ) (lp : 0<lam) (mp : 0<μ) (gravity : 0<G₄) (norm : 0<N)
    {z : ℂ} (axis : z.re=0) (nz : z≠0) (κ A₀ : ℝ) :
    let P:=ModePacket R γ lam d s Z p (fun r=>quarticPrime g (φ r)) (fun r=>quarticHessian g (φ r))
      (fun r=>Real.log (r/μ)) (fun r=>r^(3/2:ℝ)) τ z
    let T:=scaledResponse (Newton.portScale G₄ N) (mixedResponse γ lam A₀ κ z)
    let J:=mixedSources κ;let L:=normalizedDissipation T J z
    ∃U V : BoundaryChannels,U.IsAnalyticAt z ∧ V.IsAnalyticAt z ∧
      (∀m j : ℂ,¬(m=0 ∧ j=0) → ∃W : P,J W.boundary=(m,j) ∧ (L W.boundary W.boundary).im=0 ∧ 0<(L W.boundary W.boundary).re) ∧
      ∃W Y : P,J W.boundary=(1,0) ∧ J Y.boundary=(0,1) ∧ (T W.boundary).2=(T Y.boundary).1 ∧
        twoDet L W.boundary Y.boundary=
          (((Newton.portScale G₄ N)^2*R^4*γ*horizonWeight R d₀ lam/
            (Complex.normSq ((mixedMatrix U V κ μ).det z)*Complex.normSq (Flux.gap R d₀ lam z)):ℝ):ℂ) ∧
        0<(twoDet L W.boundary Y.boundary).re :=by
  obtain ⟨a,e,v,u,j,h,W⟩:=H.genuine_frequency_pair rb gp.le lp axis.ge nz
  let G:=H.chart a e.1;let U:=G.seedChannels γ lam v;let V:=G.seedChannels γ lam u
  obtain ⟨S,T,sc,sv,tc,tv⟩:=W.self_of_nhds
  obtain ⟨aU,aV,E⟩:=from_two_center_modes G e.1 (H.exterior_density a e.1) F j h S T sc sv tc tv mp
  have O:=H.optical_background F mp
  refine ⟨U,V,aU,aV,?_,?_⟩
  · intro m j n;obtain ⟨w,d,_,hp⟩:=E.strict_mixed_absorption O gp lp axis nz A₀ κ m j n gravity norm
    exact ⟨w,d,hp⟩
  · obtain ⟨W,Y,w,y,r,K,p⟩:=E.Newton_two_port_green O gp lp axis nz A₀ κ H.clock_monotone gravity norm
    refine ⟨W,Y,w,y,r,K.trans ?_,p⟩
    change (((Newton.portScale G₄ N)^2*(R^4*γ*horizonWeight R d₀ lam/(Complex.normSq ((mixedMatrix U V κ μ).det z)*_)):ℝ):ℂ)=_
    push_cast;ring

end StationaryHair
#print axioms StationaryHair.genuine_onsager_and_absorption
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
