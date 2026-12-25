import AdS4CFT3.HydroElectricRNFiniteKIndicialReadout
import AdS4CFT3.HydroElectricRNFiniteKPhysicalRigidity
/-!
# Actual all-frequency, all-real-momentum horizon-normalized master fields

Convert the physically solved compact light-coordinate problem back
to the inverse radius u. The slope limit at x=0 is the actual
indicial derivative. At u=0 the boundary is an ordinary endpoint;
there are no hidden analyticity assumptions at either endpoint.
The closed-retarded rigidity proof then guarantees a nonvanishing
Dirichlet source and a unique radial response for each applied source.
-/
noncomputable section
open Set Filter Real Complex
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability
open AdS4CFT3.Scalar.Thermal

def filledSlope (a K c:ℝ) (s H:ℂ) (Y:ℝ→ℂ) (x:ℝ):ℂ:=
  if x=0 then horizonSlope a K c s H else lightSlope a K c s Y x
def reverseField (Y:ℝ→ℂ) (u:ℝ):ℂ:=Y (1-u)
def reverseSlope (a K c:ℝ) (s H:ℂ) (Y:ℝ→ℂ) (u:ℝ):ℂ:=
  -filledSlope a K c s H Y (1-u)

lemma fill_continuous {a K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (causal:0≤s.re)
    (A:Jost.Solves 0 1 (w a s) (load a K c) (p a) H Y):
    ContinuousOn (filledSlope a K c s H Y) (Icc 0 1):=by
  let G:=global_patch (K:=K) (c:=c) ha hot causal
  have C:ContinuousOn (lightSlope a K c s Y) (Ioc 0 1):=
    (G.inner_continuous A.continuous).continuousOn.div
      (G.phase.mul (Complex.continuous_ofReal.comp_continuousOn G.principal))
      (fun x X=>mul_ne_zero (w_nonzero a s x) (p_nonzero ha hot X))
  intro x X
  rcases X.1.eq_or_lt with eq|xp
  · subst x
    have T:=light_slope_horizon ha hot causal A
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

lemma reverse_maps:MapsTo (fun u:ℝ=>1-u) (Icc 0 1) (Icc 0 1):=
  fun u U=>⟨sub_nonneg.mpr U.2,sub_le_self _ U.1⟩

theorem actual_regular {a K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (causal:0≤s.re)
    (A:Jost.Solves 0 1 (w a s) (load a K c) (p a) H Y):
    RegularEF a K c s (reverseField Y) (reverseSlope a K c s H Y):=by
  constructor
  · exact (A.continuous.comp (continuous_const.sub continuous_id)).continuousOn
  · exact ((fill_continuous ha hot causal A).comp (continuous_const.sub continuous_id).continuousOn reverse_maps).neg
  · intro u U
    let x:=1-u
    have X:=reverse_chart_open U
    have X0:x≠0:=X.1.ne'
    have RX:HasDerivAt (fun v:ℝ=>1-v) (-1) u:=((hasDerivAt_const u (1:ℝ)).fun_sub (hasDerivAt_id' u)).congr_deriv (by ring)
    have B:=light_fieldD ha hot causal A X
    have E:reverseSlope a K c s H Y=ᶠ[𝓝 u] fun v=>-lightSlope a K c s Y (1-v):=by
      filter_upwards [Iio_mem_nhds U.2] with v V
      unfold reverseSlope filledSlope;rw [if_neg (sub_ne_zero.mpr V.ne')]
    have C:=light_slopeD ha hot causal A X
    let Z:ℂ:=(load a K c x*Y x+((fp a (1-x):ℂ)-2*s)*lightSlope a K c s Y x)/(p a x:ℂ)
    refine ⟨Z,?_,?_,?_⟩
    · apply (B.scomp u RX).congr_deriv
      unfold reverseSlope filledSlope;rw [if_neg (sub_ne_zero.mpr U.2.ne')]
      simp [Complex.real_smul]
    · apply (((C.scomp u RX).neg).congr_of_eventuallyEq E).congr_deriv
      simp [Z,x]
    · have d:p a x=f a u:=by unfold p x;congr 1;ring
      have k:1-x=u:=by dsimp [x];ring
      have p0:(f a u:ℂ)≠0:=ofReal_ne_zero.mpr (exterior_positive ha hot ⟨U.1.le,U.2⟩).ne'
      unfold Z load;rw [d,k]
      unfold reverseSlope filledSlope reverseField
      rw [if_neg (sub_ne_zero.mpr U.2.ne')]
      dsimp [x]
      field_simp [p0] <;>ring

def incomingField {a K c:ℝ} {s:ℂ} (ha:0≤a) (hot:a<3) (causal:0≤s.re) (H:ℂ):ℝ→ℂ:=
  reverseField (slabSolution (K:=K) (c:=c) ha hot causal H)
def incomingSlope {a K c:ℝ} {s:ℂ} (ha:0≤a) (hot:a<3) (causal:0≤s.re) (H:ℂ):ℝ→ℂ:=
  reverseSlope a K c s H (slabSolution (K:=K) (c:=c) ha hot causal H)

theorem incoming_spec {a K c:ℝ} {s:ℂ} (ha:0≤a) (hot:a<3) (causal:0≤s.re) (H:ℂ):
    RegularEF a K c s (incomingField (K:=K) (c:=c) ha hot causal H) (incomingSlope (K:=K) (c:=c) ha hot causal H) ∧
      incomingField (K:=K) (c:=c) ha hot causal H 1=H ∧
      incomingSlope (K:=K) (c:=c) ha hot causal H 1= -horizonSlope a K c s H:=by
  refine ⟨actual_regular ha hot causal (slab_solution ha hot causal H),?_,?_⟩
  · simpa [incomingField,reverseField] using (slab_solution (K:=K) (c:=c) ha hot causal H).horizon zero_le_one
  · simp [incomingSlope,reverseSlope,filledSlope]

lemma RegularEF.scale {a K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (A:RegularEF a K c s Y D) (g:ℂ):
    RegularEF a K c s (fun u=>g*Y u) (fun u=>g*D u):=by
  refine ⟨continuousOn_const.mul A.fieldC,continuousOn_const.mul A.slopeC,?_⟩
  intro u U;obtain ⟨Z,B,C,e⟩:=A.equation u U
  exact ⟨g*Z,B.const_mul g,C.const_mul g,by linear_combination (norm:=ring) g*e⟩

lemma RegularEF.sub {a K c:ℝ} {s:ℂ} {Y D X Q:ℝ→ℂ}
    (A:RegularEF a K c s Y D) (B:RegularEF a K c s X Q):
    RegularEF a K c s (fun u=>Y u-X u) (fun u=>D u-Q u):=by
  refine ⟨A.fieldC.sub B.fieldC,A.slopeC.sub B.slopeC,?_⟩
  intro u U
  obtain ⟨Z,z,d,e⟩:=A.equation u U
  obtain ⟨W,w,q,f⟩:=B.equation u U
  exact ⟨Z-W,z.fun_sub w,d.fun_sub q,by linear_combination (norm:=ring) e-f⟩

theorem horizon_unique {a K c:ℝ} {s:ℂ} {Y D X Q:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (causal:0≤s.re)
    (A:RegularEF a K c s Y D) (B:RegularEF a K c s X Q) (H:Y 1=X 1):
    EqOn Y X (Icc 0 1):=by
  have h:=regular_zero_tip ha hot causal (A.sub B) (sub_eq_zero.mpr H)
  exact fun u U=>sub_eq_zero.mp (h u U)

theorem incoming_source_ne {a K c:ℝ} {s:ℂ} (ha:0≤a) (hot:a<3)
    (hK:0<K) (root:rootEq a K c) (causal:0≤s.re):
    incomingField (K:=K) (c:=c) ha hot causal 1 0≠0:=by
  intro e
  obtain ⟨A,h,_⟩:=incoming_spec (K:=K) (c:=c) ha hot causal 1
  have z:=closed_retarded_no_master ha hot hK root causal A e
  have B:Tendsto (incomingField (K:=K) (c:=c) ha hot causal 1) (𝓝[<](1:ℝ)) (𝓝 0):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with u U
    exact (z u U).symm
  exact one_ne_zero (h.symm.trans (tendsto_nhds_unique (end_right A.fieldC) B))

def unitField {a K c:ℝ} {s:ℂ} (ha:0≤a) (hot:a<3) (causal:0≤s.re) (u:ℝ):ℂ:=
  (incomingField (K:=K) (c:=c) ha hot causal 1 0)⁻¹*incomingField (K:=K) (c:=c) ha hot causal 1 u
def unitSlope {a K c:ℝ} {s:ℂ} (ha:0≤a) (hot:a<3) (causal:0≤s.re) (u:ℝ):ℂ:=
  (incomingField (K:=K) (c:=c) ha hot causal 1 0)⁻¹*incomingSlope (K:=K) (c:=c) ha hot causal 1 u

theorem unit_spec {a K c:ℝ} {s:ℂ} (ha:0≤a) (hot:a<3) (hK:0<K)
    (root:rootEq a K c) (causal:0≤s.re):
    RegularEF a K c s (unitField (K:=K) (c:=c) ha hot causal) (unitSlope (K:=K) (c:=c) ha hot causal) ∧
      unitField (K:=K) (c:=c) ha hot causal 0=1 ∧
      unitField (K:=K) (c:=c) ha hot causal 1≠0:=by
  obtain ⟨A,h,_⟩:=incoming_spec (K:=K) (c:=c) ha hot causal 1
  have ne:=incoming_source_ne ha hot hK root causal
  refine ⟨A.scale (incomingField (K:=K) (c:=c) ha hot causal 1 0)⁻¹,?_,?_⟩
  · unfold unitField;exact inv_mul_cancel₀ ne
  · unfold unitField;rw [h,mul_one];exact inv_ne_zero ne

/-- Every applied complex Dirichlet source determines a unique strong
field on the full interval, for both true axial master roots. Equality
of fields (rather than equality of arbitrary extensions) is asserted. -/
theorem actual_dirichlet {a K c:ℝ} {s:ℂ} (ha:0≤a) (hot:a<3) (hK:0<K)
    (root:rootEq a K c) (causal:0≤s.re) (S:ℂ):
    ∃Y D:ℝ→ℂ,RegularEF a K c s Y D ∧ Y 0=S ∧
      ∀X Q:ℝ→ℂ,RegularEF a K c s X Q→X 0=S→EqOn X Y (Icc 0 1):=by
  obtain ⟨A,src,_⟩:=unit_spec ha hot hK root causal
  let Y:=fun u=>S*unitField (K:=K) (c:=c) ha hot causal u
  let D:=fun u=>S*unitSlope (K:=K) (c:=c) ha hot causal u
  have B:RegularEF a K c s Y D:=A.scale S
  have y:Y 0=S:=by simp [Y,src]
  refine ⟨Y,D,B,y,?_⟩
  intro X Q C x
  have gap0:(fun u=>X u-Y u) 0=0:=sub_eq_zero.mpr (x.trans y.symm)
  have z:=closed_retarded_no_master ha hot hK root causal (C.sub B) gap0
  have Z:EqOn X Y (Ioo 0 1):=fun u U=>sub_eq_zero.mp (z u U)
  intro u U
  rcases U.1.eq_or_lt with l|l
  · rw [←l,x,y]
  rcases U.2.eq_or_lt with r|r
  · subst u
    apply tendsto_nhds_unique (end_right C.fieldC)
    apply (end_right B.fieldC).congr'
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with v V using (Z V).symm
  · exact Z ⟨l,r⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability
