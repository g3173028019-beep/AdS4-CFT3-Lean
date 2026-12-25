import AdS4CFT3.HydroElectricRNFiniteKPolarIndicial
import AdS4CFT3.HydroElectricRNFiniteKGlobalEF
/-!
# Actual strong polar EF incoming fields

The compact polar Volterra field has the recovered first slope
on the entire closed exterior and a genuine ordinary
second derivative at every interior point. Reverse the
light coordinate to the physical inverse radius. No
Darboux rank assumption or artificial boundary source enters.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
open AdS4CFT3.Scalar.Thermal

structure Regular (a K c:ℝ) (s:ℂ) (Y D:ℝ→ℂ):Prop where
  fieldC : ContinuousOn Y (Icc 0 1)
  slopeC : ContinuousOn D (Icc 0 1)
  equation : ∀u∈Ioo (0:ℝ) 1,∃Z:ℂ,
    HasDerivAt Y (D u) u ∧ HasDerivAt D Z u ∧
      (f a u:ℂ)*Z+((fp a u:ℂ)-2*s)*D u-(potential a K c u:ℂ)*Y u=0

def filledSlope (a K c:ℝ) (s H:ℂ) (Y:ℝ→ℂ) (x:ℝ):ℂ:=
  if x=0 then polarHorizonSlope a K c s H else lightSlope a K c s Y x
def reverseSlope (a K c:ℝ) (s H:ℂ) (Y:ℝ→ℂ) (u:ℝ):ℂ:= -filledSlope a K c s H Y (1-u)

lemma fill_continuous {a K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (K0:0<K) (rt:rootEq a K c) (causal:0≤s.re)
    (A:Jost.Solves 0 1 (w a s) (loadP a K c) (p a) H Y):
    ContinuousOn (filledSlope a K c s H Y) (Icc 0 1):=by
  let G:=patch ha hot K0 rt causal
  have C:ContinuousOn (lightSlope a K c s Y) (Ioc 0 1):=
    (G.inner_continuous A.continuous).continuousOn.div
      (G.phase.mul (Complex.continuous_ofReal.comp_continuousOn G.principal))
      (fun x X=>mul_ne_zero (w_nonzero a s x) (p_nonzero ha hot X))
  intro x X
  rcases X.1.eq_or_lt with eq|xp
  · subst x
    have T:=polar_light_slope_horizon ha hot K0 rt causal A
    have Q:ContinuousWithinAt (filledSlope a K c s H Y) (Ici 0) 0:=by
      apply continuousWithinAt_Ioi_iff_Ici.mp
      change Tendsto (filledSlope a K c s H Y) (𝓝[>](0:ℝ)) (𝓝 (filledSlope a K c s H Y 0))
      rw [filledSlope,if_pos rfl]
      apply T.congr'
      filter_upwards [self_mem_nhdsWithin] with x (X:0<x)
      exact (if_neg X.ne').symm
    exact Q.mono Icc_subset_Ici_self
  · have N:Ioc (0:ℝ) 1∈𝓝[Icc 0 1]x:=by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds xp),self_mem_nhdsWithin] with v (V:0<v) (W:v∈Icc (0:ℝ) 1)
      exact ⟨V,W.2⟩
    have e:filledSlope a K c s H Y=ᶠ[𝓝[Icc 0 1] x]lightSlope a K c s Y:=by
      filter_upwards [N] with v V
      exact if_neg V.1.ne'
    exact (C x ⟨xp,X.2⟩).mono_of_mem_nhdsWithin N |>.congr_of_eventuallyEq e (if_neg xp.ne')

theorem actual_regular {a K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (K0:0<K) (rt:rootEq a K c) (causal:0≤s.re)
    (A:Jost.Solves 0 1 (w a s) (loadP a K c) (p a) H Y):
    Regular a K c s (reverseField Y) (reverseSlope a K c s H Y):=by
  constructor
  · exact (A.continuous.comp (continuous_const.sub continuous_id)).continuousOn
  · exact ((fill_continuous ha hot K0 rt causal A).comp (continuous_const.sub continuous_id).continuousOn reverse_maps).neg
  · intro u U
    let x:=1-u
    have X:=reverse_chart_open U
    have RX:HasDerivAt (fun v:ℝ=>1-v) (-1) u:=((hasDerivAt_const u (1:ℝ)).fun_sub (hasDerivAt_id' u)).congr_deriv (by ring)
    obtain ⟨B,C⟩:=light_jets ha hot K0 rt causal A X
    have E:reverseSlope a K c s H Y=ᶠ[𝓝 u] fun v=>-lightSlope a K c s Y (1-v):=by
      filter_upwards [Iio_mem_nhds U.2] with v V
      unfold reverseSlope filledSlope;rw [if_neg (sub_ne_zero.mpr V.ne')]
    let Z:ℂ:=(loadP a K c x*Y x+((fp a (1-x):ℂ)-2*s)*lightSlope a K c s Y x)/(p a x:ℂ)
    refine ⟨Z,?_,?_,?_⟩
    · apply (B.scomp u RX).congr_deriv
      unfold reverseSlope filledSlope;rw [if_neg (sub_ne_zero.mpr U.2.ne')]
      simp [Complex.real_smul]
    · apply (((C.scomp u RX).neg).congr_of_eventuallyEq E).congr_deriv
      simp [Z,x]
    · have d:p a x=f a u:=by unfold p x;congr 1;ring
      have k:1-x=u:=by dsimp [x];ring
      have p0:(f a u:ℂ)≠0:=ofReal_ne_zero.mpr (exterior_positive ha hot ⟨U.1.le,U.2⟩).ne'
      unfold Z loadP;rw [d,k]
      unfold reverseSlope filledSlope reverseField
      rw [if_neg (sub_ne_zero.mpr U.2.ne')]
      dsimp [x]
      field_simp [p0] <;>ring

def incomingY {a K c:ℝ} {s:ℂ} (ha:0≤a) (hot:a<3) (K0:0<K)
    (rt:rootEq a K c) (causal:0≤s.re) (H:ℂ):ℝ→ℂ:=
  reverseField (lightField ha hot K0 rt causal H)
def incomingD {a K c:ℝ} {s:ℂ} (ha:0≤a) (hot:a<3) (K0:0<K)
    (rt:rootEq a K c) (causal:0≤s.re) (H:ℂ):ℝ→ℂ:=
  reverseSlope a K c s H (lightField ha hot K0 rt causal H)

theorem incoming_spec {a K c:ℝ} {s:ℂ} (ha:0≤a) (hot:a<3) (K0:0<K)
    (rt:rootEq a K c) (causal:0≤s.re) (H:ℂ):
    Regular a K c s (incomingY ha hot K0 rt causal H) (incomingD ha hot K0 rt causal H) ∧
      incomingY ha hot K0 rt causal H 1=H ∧
      incomingD ha hot K0 rt causal H 1= -polarHorizonSlope a K c s H:=by
  refine ⟨actual_regular ha hot K0 rt causal (light_spec ha hot K0 rt causal H),?_,?_⟩
  · simpa [incomingY,reverseField] using (light_spec ha hot K0 rt causal H).horizon zero_le_one
  · simp [incomingD,reverseSlope,filledSlope]

lemma Regular.scale {a K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (A:Regular a K c s Y D) (g:ℂ):Regular a K c s (fun u=>g*Y u) (fun u=>g*D u):=by
  refine ⟨continuousOn_const.mul A.fieldC,continuousOn_const.mul A.slopeC,?_⟩
  intro u U;obtain ⟨Z,B,C,e⟩:=A.equation u U
  exact ⟨g*Z,B.const_mul g,C.const_mul g,by linear_combination (norm:=ring) g*e⟩

lemma Regular.sub {a K c:ℝ} {s:ℂ} {Y D X Q:ℝ→ℂ}
    (A:Regular a K c s Y D) (B:Regular a K c s X Q):Regular a K c s (fun u=>Y u-X u) (fun u=>D u-Q u):=by
  refine ⟨A.fieldC.sub B.fieldC,A.slopeC.sub B.slopeC,?_⟩
  intro u U
  obtain ⟨Z,z,d,e⟩:=A.equation u U
  obtain ⟨W,w,q,f⟩:=B.equation u U
  exact ⟨Z-W,z.fun_sub w,d.fun_sub q,by linear_combination (norm:=ring) e-f⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
