import AdS4CFT3.MellinMixedKKSeventhResolvent
import AdS4CFT3.MellinMixedKKSevenSmoothBorelLaws
import AdS4CFT3.MellinMixedKKOpticalMoments
/-!
# A genuine 11D KK readout separates the smooth seven-moment alternatives

The unperturbed response is the independently derived logarithmic
Einstein/R⁴ cut, with its 7/8 normalization restored. Every interior
physical charge separates the smooth laws; at threshold their splitting
starts at exactly order seven, with a positive non-fitted coefficient.
-/
namespace AdS4CFT3.MellinMixedKKSeventhPhysicalChargeReadout
open Filter MeasureTheory
open scoped Topology Interval
open MellinMixedKKSeventhResolvent (signal deviation squared norm_bounds norm_identity)
open MellinMixedKKAngularDividedDifference (poly exterior)
open MellinMixedKKInvisibleSevenMoments (u)
open MellinMixedKKSevenSmoothBorelLaws (law observe)
open MellinMixedKKAllEdgeOrders (ratio)
noncomputable section
def scaled (h:ℝ) : ℝ := 5014575/16-(6500375/4)*h+(57255303/16)*h^2-
  (34695045/8)*h^3+(49979405/16)*h^4-1336965*h^5+(5037165/16)*h^6-(251701/8)*h^7
theorem rescale {h:ℝ} (h0:0<h) : poly h⁻¹*h^7=scaled h := by
  unfold poly scaled;field_simp [h0.ne'];ring
theorem exponent_ratio {h:ℝ} (h0:0<h) (h1:h<1) : deviation h / h^7 = squared h / scaled h := by
  have Q:1≤h⁻¹:=by rw [←one_div];exact (le_div_iff₀ h0).2 (by linarith)
  rw [←rescale h0,←norm_identity h0 h1]
  field_simp [(exterior Q).ne',h0.ne']
theorem near : ∀ᶠ h:ℝ in 𝓝[>] 0,0<h ∧ h<1 := by
  have lim:Tendsto (fun h:ℝ=>h) (𝓝[>] 0) (𝓝 0) :=tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  exact (show ∀ᶠ h:ℝ in 𝓝[>] 0,0<h from self_mem_nhdsWithin).and (lim.eventually_lt_const (by norm_num))
theorem square_limit : Tendsto squared (𝓝[>] 0) (𝓝 (1/29)) := by
  have C:ContinuousAt (fun h:ℝ=>1/(29*(1-h))) 0:=by fun_prop (disch:=norm_num)
  have H:=C.continuousWithinAt (s:=Set.Ioi (0:ℝ)) |>.tendsto
  simp only [sub_zero,mul_one] at H
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x:=(1/29:ℝ))) H
    (near.mono (fun _ a=>(norm_bounds a.1 a.2).1)) (near.mono (fun _ a=>(norm_bounds a.1 a.2).2))
theorem first_split : Tendsto (fun h:ℝ=>deviation h/h^7) (𝓝[>] 0) (𝓝 (16/145422675)) := by
  have C:ContinuousAt scaled 0:=by unfold scaled;fun_prop
  have H:=C.continuousWithinAt (s:=Set.Ioi (0:ℝ)) |>.tendsto
  have Q:=square_limit.div H (show scaled 0≠0 by norm_num [scaled])
  rw [show (1/29:ℝ)/scaled 0=16/145422675 by norm_num [scaled] ] at Q
  exact Q.congr' (near.mono fun _ a=>(exponent_ratio a.1 a.2).symm)

theorem bulk (x:ℝ) (x0:0<x) (x1:x<1) : signal 0 (1-x)=ratio x/(7/8) := by
  rw [MellinMixedKKOpticalMoments.stieltjes x0 x1]
  simp [signal,MellinMixedKKSeventhAngularMode.density,MellinMixedKKOpticalMoments.kernel,
    MellinMixedKKInwardJets.h,MellinMixedKKOpticalMoments.coord,u]
theorem measurement {s:ℝ} (amp:|s|≤1) (h:ℝ) :
    (∫z, 1/(1-h*z) ∂law s)=signal s h := by
  rw [observe amp (by fun_prop)]
  unfold signal;congr 1;funext t;ring
theorem two_sided {x:ℝ} (x0:0<x) (x1:x<1) {a:ℝ} (a0:0<a) (a1:a≤1) :
    (∫z, 1/(1-(1-x)*z) ∂law (-a)) < ratio x/(7/8) ∧
    ratio x/(7/8) < (∫z, 1/(1-(1-x)*z) ∂law a) := by
  have A:|a|≤1:=by rwa [abs_of_pos a0]
  have B:|-a|≤1:=by simpa only [abs_neg] using A
  rw [measurement B,measurement A,←bulk x x0 x1]
  constructor <;> apply MellinMixedKKSeventhResolvent.strictly_ordered <;> linarith
theorem edge_readout (s:ℝ) :
    Tendsto (fun h:ℝ=>(signal s h-signal 0 h)/h^7) (𝓝[>] 0)
      (𝓝 (s*(16/145422675))) := by
  apply (first_split.const_mul s).congr'
  filter_upwards [near] with h H
  rw [MellinMixedKKSeventhResolvent.signal_linear s H.1 H.2];ring
#print axioms two_sided
#print axioms edge_readout
end
end AdS4CFT3.MellinMixedKKSeventhPhysicalChargeReadout
