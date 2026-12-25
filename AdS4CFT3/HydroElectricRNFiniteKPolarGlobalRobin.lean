import AdS4CFT3.HydroElectricRNFiniteKPolarRobinRigidity
/-!
# Actual all-causal polar Robin source problem

For every physical hot RN charge, nonzero real momentum and either
charged master root, arbitrary complex holographic Robin source
has a unique regular incoming solution. Its horizon-normalized
Robin source cannot vanish, including real Fourier frequencies,
static point, and algebraically special frequencies.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar

lemma robin_scale (K c:ℝ) (s g:ℂ) (Y D:ℝ→ℂ):
    robin K c s (fun u=>g*Y u) (fun u=>g*D u)=g*robin K c s Y D:=by unfold robin;ring

lemma robin_sub (K c:ℝ) (s:ℂ) (Y D X Q:ℝ→ℂ):
    robin K c s (fun u=>Y u-X u) (fun u=>D u-Q u)=robin K c s Y D-robin K c s X Q:=by unfold robin;ring

def incomingSource {a K c:ℝ} {s:ℂ} (ha:0≤a) (hot:a<3) (K0:0<K)
    (rt:rootEq a K c) (causal:0≤s.re):ℂ:=
  robin K c s (incomingY ha hot K0 rt causal 1) (incomingD ha hot K0 rt causal 1)

theorem incoming_source_ne {a K c:ℝ} {s:ℂ} (ha:0≤a) (hot:a<3) (K0:0<K)
    (rt:rootEq a K c) (causal:0≤s.re):
    incomingSource ha hot K0 rt causal≠0:=by
  obtain ⟨A,H,_⟩:=incoming_spec ha hot K0 rt causal 1
  intro e
  have z:=closed_causal_no_robin_mode ha hot K0 rt causal A e
  have Q:Tendsto (incomingY ha hot K0 rt causal 1) (𝓝[<](1:ℝ)) (𝓝 0):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with u U
    exact (z u U).symm
  exact one_ne_zero (H.symm.trans (tendsto_nhds_unique (end_right A.fieldC) Q))

def unitY {a K c:ℝ} {s:ℂ} (ha:0≤a) (hot:a<3) (K0:0<K)
    (rt:rootEq a K c) (causal:0≤s.re) (u:ℝ):ℂ:=
  (incomingSource ha hot K0 rt causal)⁻¹*incomingY ha hot K0 rt causal 1 u
def unitD {a K c:ℝ} {s:ℂ} (ha:0≤a) (hot:a<3) (K0:0<K)
    (rt:rootEq a K c) (causal:0≤s.re) (u:ℝ):ℂ:=
  (incomingSource ha hot K0 rt causal)⁻¹*incomingD ha hot K0 rt causal 1 u

theorem unit_spec {a K c:ℝ} {s:ℂ} (ha:0≤a) (hot:a<3) (K0:0<K)
    (rt:rootEq a K c) (causal:0≤s.re):
    Regular a K c s (unitY ha hot K0 rt causal) (unitD ha hot K0 rt causal) ∧
    robin K c s (unitY ha hot K0 rt causal) (unitD ha hot K0 rt causal)=1 ∧
    unitY ha hot K0 rt causal 1≠0:=by
  obtain ⟨A,H,_⟩:=incoming_spec ha hot K0 rt causal 1
  have ne:=incoming_source_ne ha hot K0 rt causal
  refine ⟨A.scale _,?_,?_⟩
  · unfold unitY unitD
    rw [robin_scale]
    exact inv_mul_cancel₀ ne
  · unfold unitY;rw [H,mul_one];exact inv_ne_zero ne

/-- Each arbitrary Robin source has a true regular solution; every
other strong solution with that same source agrees at every physical
radial point. Source uniqueness is distinct from choosing an
arbitrary function extension outside the physical interval. -/
theorem actual_robin {a K c:ℝ} {s:ℂ} (ha:0≤a) (hot:a<3) (K0:0<K)
    (rt:rootEq a K c) (causal:0≤s.re) (R:ℂ):
    ∃Y D:ℝ→ℂ,Regular a K c s Y D ∧ robin K c s Y D=R ∧
      ∀X Q:ℝ→ℂ,Regular a K c s X Q → robin K c s X Q=R → EqOn X Y (Icc 0 1):=by
  obtain ⟨A,src,_⟩:=unit_spec ha hot K0 rt causal
  let Y:=fun u=>R*unitY ha hot K0 rt causal u
  let D:=fun u=>R*unitD ha hot K0 rt causal u
  have B:Regular a K c s Y D:=A.scale R
  have source:robin K c s Y D=R:=by unfold Y D;rw [robin_scale,src,mul_one]
  refine ⟨Y,D,B,source,?_⟩
  intro X Q C x
  have z:robin K c s (fun u=>X u-Y u) (fun u=>Q u-D u)=0:=by rw [robin_sub,x,source,sub_self]
  have e:=closed_causal_no_robin_mode ha hot K0 rt causal (C.sub B) z
  have Z:EqOn X Y (Ioo 0 1):=fun u U=>sub_eq_zero.mp (e u U)
  intro u U
  rcases U.1.eq_or_lt with l|l
  · subst u
    apply tendsto_nhds_unique (end_left C.fieldC)
    apply (end_left B.fieldC).congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with v V using (Z V).symm
  rcases U.2.eq_or_lt with r|r
  · subst u
    apply tendsto_nhds_unique (end_right C.fieldC)
    apply (end_right B.fieldC).congr'
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with v V using (Z V).symm
  · exact Z ⟨l,r⟩

def response {a K c:ℝ} {s:ℂ} (ha:0≤a) (hot:a<3) (K0:0<K)
    (rt:rootEq a K c) (causal:0≤s.re):ℂ:= -unitY ha hot K0 rt causal 0

lemma response_actual {a K c:ℝ} {s:ℂ} (ha:0≤a) (hot:a<3) (K0:0<K)
    (rt:rootEq a K c) (causal:0≤s.re) {Y D:ℝ→ℂ}
    (A:Regular a K c s Y D):
    -Y 0=robin K c s Y D*response ha hot K0 rt causal:=by
  have U:=unit_spec ha hot K0 rt causal
  let X:=fun u=>robin K c s Y D*unitY ha hot K0 rt causal u
  let Q:=fun u=>robin K c s Y D*unitD ha hot K0 rt causal u
  have x:=U.1.scale (robin K c s Y D)
  have e:robin K c s X Q=robin K c s Y D:=by unfold X Q;rw [robin_scale,U.2.1,mul_one]
  have z:=closed_causal_no_robin_mode ha hot K0 rt causal (A.sub x)
    (show robin K c s (fun u=>Y u-X u) (fun u=>D u-Q u)=0 by rw [robin_sub,e,sub_self])
  have T:Tendsto Y (𝓝[>](0:ℝ)) (𝓝 (X 0)):=by
    apply (end_left x.fieldC).congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u X
    exact (sub_eq_zero.mp (z u X)).symm
  have h:=tendsto_nhds_unique (end_left A.fieldC) T
  unfold response
  rw [h]
  unfold X
  ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
