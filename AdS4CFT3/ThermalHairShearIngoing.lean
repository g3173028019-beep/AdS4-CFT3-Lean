import AdS4CFT3.ThermalHairShearArealConjugation
import AdS4CFT3.ThermalHairShearGlobalReconstruction
import AdS4CFT3.ThermalHairJostClosedSlab
import AdS4CFT3.ThermalHairJostIndicialExistence

/-!
# Normalized infalling solutions of the separated odd radial pencil

The areal conjugation imports only the previously proved singular
Volterra construction. It yields a global normalized infalling shear
wave for arbitrary real radial separation parameter and the full closed Laplace
half-plane. Its correctly shifted first horizon jet is derived.
The auxiliary planar-gauge components exist globally in radius for
z≠0. For a compact hyperbolic horizon the physical dictionary instead
selects q²=λ+2. No ultraviolet source or quasinormal condition is assumed.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Shear
open Set Filter
open scoped Topology

structure ArealData (R k D0 : ℝ) (D S τ : ℝ→ℝ) : Prop where
  optical : Jost.Background R k D0 S D τ
  radial : ∀ r,R<r → DifferentiableAt ℝ S r
  radialCont : ContinuousOn (deriv S) (Ioi R)
  radialTip : Tendsto (deriv S) (𝓝[>]R) (𝓝 k)

variable {R k D0 : ℝ} {D S τ : ℝ→ℝ}

lemma ArealData.tip_zero (G : ArealData R k D0 D S τ) : Tendsto S (𝓝[>]R) (𝓝 0) := by
  have t:Tendsto (fun x : ℝ=>x) (𝓝[>]R) (𝓝 R):=tendsto_id.mono_left nhdsWithin_le_nhds
  have h:=G.optical.normal.mul (t.sub_const R)
  rw [sub_self,mul_zero] at h; apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x p using div_mul_cancel₀ _ (sub_pos.mpr (show R<x from p)).ne'

def ArealData.conjugated (G : ArealData R k D0 D S τ) (q : ℝ) :
    Jost.Background R k (q^2*D0-2*R*k) S (effective q D S) τ :=
  ⟨G.optical.radius,G.optical.nonextreme,G.optical.speed,G.optical.positive,G.optical.normal,
    effective_continuous G.optical.potential G.optical.speed G.radialCont q,
    effective_horizon G.optical.radius G.optical.tip G.tip_zero G.radialTip q,G.optical.clock⟩

def horizonField (G : ArealData R k D0 D S τ) (q : ℝ) (a z : ℂ) :=
  rescale (Jost.selected (G.conjugated q) (a/(R:ℂ)^2) z)
def staticShear (G : ArealData R k D0 D S τ) (q : ℝ) (a z : ℂ) :=
  Jost.staticField z τ (horizonField G q a z)
def horizonJet (R k D0 q : ℝ) (a z : ℂ) :=
  (((q^2*D0:ℝ):ℂ)+2*z*(R:ℂ))*a/((R:ℂ)^2*((k:ℂ)+2*z))

lemma horizon_field_value (G : ArealData R k D0 D S τ) (q : ℝ) (a : ℂ) {z : ℂ} (Z : 0≤z.re) :
    horizonField G q a z R=a := by
  unfold horizonField rescale
  rw [(Jost.selected_spec (G.conjugated q) (a/(R:ℂ)^2) Z).1.horizon]
  field_simp [Complex.ofReal_ne_zero.mpr G.optical.radius.ne']

theorem horizon_field_tip (G : ArealData R k D0 D S τ) (q : ℝ) (a : ℂ) {z : ℂ} (Z : 0≤z.re) :
    Tendsto (horizonField G q a z) (𝓝[>]R) (𝓝 a) ∧
    Tendsto (deriv (horizonField G q a z)) (𝓝[>]R) (𝓝 (horizonJet R k D0 q a z)) := by
  let B:=G.conjugated q
  let u:=a/(R:ℂ)^2
  let h:=Jost.selected B u z
  obtain ⟨E,M⟩:=Jost.selected_spec B u Z
  have H:Tendsto h (𝓝[>]R) (𝓝 u):=E.horizon ▸ E.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have t:Tendsto (fun x : ℝ=>(x:ℂ)) (𝓝[>]R) (𝓝 (R:ℂ)):=Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have rn:(R:ℂ)≠0:=Complex.ofReal_ne_zero.mpr G.optical.radius.ne'
  constructor
  · have v:=(t.pow 2).mul H
    have id:(R:ℂ)^2*u=a:=by dsimp [u]; field_simp [rn]
    rwa [id] at v
  · have j:=(((t.const_mul 2).mul H).add ((t.pow 2).mul (E.regular_derivative B Z)))
    have eq:2*(R:ℂ)*u+(R:ℂ)^2*Jost.indicial R k (q^2*D0-2*R*k) z u=horizonJet R k D0 q a z:=by
      unfold Jost.indicial horizonJet u; push_cast
      field_simp [rn,Jost.tip_denominator G.optical.nonextreme Z] <;> ring
    rw [eq] at j; apply j.congr'
    filter_upwards [self_mem_nhdsWithin] with x p using (rescale_jet (M.field x p)).deriv.symm

theorem incoming_master (G : ArealData R k D0 D S τ) (q : ℝ) (a : ℂ) {z : ℂ} (Z : 0≤z.re) :
    Master R q z D S (staticShear G q a z) := by
  let B:=G.conjugated q
  have Q:=(Jost.selected_spec B (a/(R:ℂ)^2) Z).2.static B
  have W:=scalar_to_shear Q G.optical.radius G.radial G.optical.positive
  convert W using 1
  funext r; unfold staticShear Jost.staticField horizonField rescale; ring

theorem incoming_metric (G : ArealData R k D0 D S τ) (q : ℝ) {z : ℂ} (Z : 0≤z.re) (nz : z≠0) :
    ∃ At Ax : ℝ→ℂ,At (R+1)=0 ∧
      Currents R q z D S At Ax (fun r=>iq q*staticShear G q 1 z r) (fun r=>z*staticShear G q 1 z r) ∧
      ∀ r,electric z q At Ax r=flux S (staticShear G q 1 z) r :=
  (incoming_master G q 1 Z).metric_gauge nz G.optical.radius G.optical.positive G.optical.potential (lt_add_one _)

lemma horizon_field_analytic (G : ArealData R k D0 D S τ) (q : ℝ) (a : ℂ) {z : ℂ} (Z : 0<z.re) {r : ℝ} (e : R≤r) :
    AnalyticAt ℂ (fun v=>horizonField G q a v r) z :=
  analyticAt_const.fun_mul (Jost.selected_analytic (G.conjugated q) _ Z e)

#print axioms horizon_field_tip
#print axioms incoming_metric
end AdS4CFT3.Scalar.Thermal.Shear
