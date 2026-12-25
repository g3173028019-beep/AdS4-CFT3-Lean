import AdS4CFT3.HydroElectricRNFiniteKAnalyticMaster
import AdS4CFT3.HydroElectricRNFiniteKCanonicalSpectrum
/-!
# True causal master Green function and limiting absorption at every real frequency

The normalizable derivative is read from the same Volterra field by
its absolutely convergent inner integral at the regular outer
endpoint. Its holomorphy and closed-relative continuity follow from
the actual source-family estimates. Dividing by the nonvanishing
master source gives the unique physical retarded master response,
including static and undamped real-frequency data.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability
open AdS4CFT3.Scalar.Thermal

def sourceCurve (a K c:ℝ) (ha:0≤a) (hot:a<3) (s:ℂ):ℂ:=selected a K c ha hot 1 s 1
def slopeCurve (a K c:ℝ) (ha:0≤a) (hot:a<3) (s:ℂ):ℂ:=
  -lightSlope a K c s (selected a K c ha hot 1 s) 1
def greenCurve (a K c:ℝ) (ha:0≤a) (hot:a<3) (s:ℂ):ℂ:=
  slopeCurve a K c ha hot s/sourceCurve a K c ha hot s-s

lemma selected_radialC {a K c:ℝ} (ha:0≤a) (hot:a<3) {s:ℂ} (S:s∈closedRight):
    Continuous (selected a K c ha hot 1 s):=by
  rw [selected_eq ha hot 1 S]
  exact (slab_solution (K:=K) (c:=c) ha hot S 1).continuous

lemma selected_cap {a K c:ℝ} (ha:0≤a) (hot:a<3) {s:ℂ} (S:s∈closedRight) {x:ℝ}
    (X:x∈Ioc (0:ℝ) 1):
    ‖selected a K c ha hot 1 s x‖≤amplitudeCap a K c 1:=by
  rw [selected_eq ha hot 1 S]
  have Q:=slab_solution (K:=K) (c:=c) ha hot S 1
  exact (slab_cap ha hot S Q x ⟨X.1.le,X.2⟩).trans
    (mul_le_mul_of_nonneg_left (weight_le (K:=K) (c:=c) ha hot X.2) (by positivity))

theorem source_hol {a K c:ℝ} (ha:0≤a) (hot:a<3):
    DifferentiableOn ℂ (sourceCurve a K c ha hot) openRight:=
  selected_hol ha hot 1 (by norm_num)
theorem source_closed {a K c:ℝ} (ha:0≤a) (hot:a<3):
    ContinuousOn (sourceCurve a K c ha hot) closedRight:=
  selected_closed ha hot 1 (by norm_num)

lemma light_flux_boundary (a K c:ℝ) (s:ℂ) (Y:ℝ→ℂ):
    lightSlope a K c s Y 1=Jost.flux 0 1 (w a s) (load a K c) (p a) Y 1:=by
  simp [lightSlope,Jost.flux,Jost.trim,show (1:ℝ)∈Ioc 0 1 by norm_num]

theorem slope_hol {a K c:ℝ} (ha:0≤a) (hot:a<3):
    DifferentiableOn ℂ (slopeCurve a K c ha hot) openRight:=by
  have f:=flux_hol (K:=K) (c:=c) (Y:=selected a K c ha hot 1) ha hot (show (1:ℝ)∈Ioc 0 1 by norm_num)
    (fun s S=>selected_radialC ha hot (open_closed S))
    (fun t T=>selected_hol ha hot 1 ⟨T.1.le,T.2⟩)
    (fun s S t T=>selected_cap ha hot (open_closed S) T)
  have e:slopeCurve a K c ha hot= -(fun s=>Jost.flux 0 1 (w a s) (load a K c) (p a) (selected a K c ha hot 1 s) 1):=by
    funext s;unfold slopeCurve;rw [light_flux_boundary];rfl
  rw [e];exact f.neg

theorem slope_closed {a K c:ℝ} (ha:0≤a) (hot:a<3):
    ContinuousOn (slopeCurve a K c ha hot) closedRight:=by
  have f:=flux_closed (K:=K) (c:=c) (Y:=selected a K c ha hot 1) ha hot (show (1:ℝ)∈Ioc 0 1 by norm_num)
    (fun s S=>selected_radialC ha hot S)
    (fun t T=>selected_closed ha hot 1 ⟨T.1.le,T.2⟩)
    (fun s S t T=>selected_cap ha hot S T)
  have e:slopeCurve a K c ha hot= -(fun s=>Jost.flux 0 1 (w a s) (load a K c) (p a) (selected a K c ha hot 1 s) 1):=by
    funext s;unfold slopeCurve;rw [light_flux_boundary];rfl
  rw [e];exact f.neg

theorem actual_readouts {a K c:ℝ} {s:ℂ} (ha:0≤a) (hot:a<3) (S:s∈closedRight):
    sourceCurve a K c ha hot s=incomingField (K:=K) (c:=c) ha hot S 1 0 ∧
      slopeCurve a K c ha hot s=incomingSlope (K:=K) (c:=c) ha hot S 1 0:=by
  constructor
  · unfold sourceCurve incomingField reverseField
    simp [selected_eq ha hot 1 S]
  · unfold slopeCurve incomingSlope reverseSlope filledSlope
    simp [selected_eq ha hot 1 S]

theorem curve_nonzero {a K c:ℝ} {s:ℂ} (ha:0≤a) (hot:a<3) (hK:0<K)
    (root:rootEq a K c) (S:s∈closedRight):sourceCurve a K c ha hot s≠0:=by
  rw [(actual_readouts ha hot S).1]
  exact incoming_source_ne ha hot hK root S

theorem actual_green {a K c:ℝ} {s:ℂ} (ha:0≤a) (hot:a<3) (hK:0<K)
    (root:rootEq a K c) (S:s∈closedRight):
    greenCurve a K c ha hot s=response (K:=K) (c:=c) ha hot S:=by
  have e:=actual_readouts (K:=K) (c:=c) ha hot S
  have ne:=incoming_source_ne ha hot hK root S
  unfold greenCurve response canonical unitField unitSlope
  rw [e.1,e.2,inv_mul_cancel₀ ne,mul_one];ring

theorem true_green_holomorphic {a K c:ℝ} (ha:0≤a) (hot:a<3) (hK:0<K) (root:rootEq a K c):
    DifferentiableOn ℂ (greenCurve a K c ha hot) openRight:=
  ((slope_hol ha hot).div (source_hol ha hot)
    (fun z Z=>curve_nonzero ha hot hK root (open_closed Z))).sub differentiableOn_id

theorem true_green_closed {a K c:ℝ} (ha:0≤a) (hot:a<3) (hK:0<K) (root:rootEq a K c):
    ContinuousOn (greenCurve a K c ha hot) closedRight:=
  ((slope_closed ha hot).div (source_closed ha hot)
    (fun z Z=>curve_nonzero ha hot hK root Z)).sub continuousOn_id

def realAxis (ω:ℝ):ℂ:=-(ω:ℂ)*I
lemma realAxis_mem (ω:ℝ):realAxis ω∈closedRight:=by simp [closedRight,realAxis,Complex.mul_re]

theorem actual_limiting_absorption {a K c:ℝ} (ha:0≤a) (hot:a<3) (hK:0<K)
    (root:rootEq a K c) (ω:ℝ):
    Tendsto (fun ε:ℝ=>greenCurve a K c ha hot (realAxis ω+(ε:ℂ)))
      (𝓝[>](0:ℝ)) (𝓝 (response (K:=K) (c:=c) ha hot (realAxis_mem ω))) :=by
  rw [←actual_green ha hot hK root (realAxis_mem ω)]
  apply (true_green_closed ha hot hK root (realAxis ω) (realAxis_mem ω)).tendsto.comp
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have q:=Complex.continuous_ofReal.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0))
    simpa only [Complex.ofReal_zero,add_zero] using q.const_add (realAxis ω)
  · filter_upwards [self_mem_nhdsWithin] with ε (E:0<ε)
    show 0≤(realAxis ω+(ε:ℂ)).re
    simpa [realAxis,Complex.mul_re,Complex.add_re] using E.le

end AdS4CFT3.Planar.Hydro.FiniteKStability
