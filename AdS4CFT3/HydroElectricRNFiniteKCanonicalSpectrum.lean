import AdS4CFT3.HydroElectricRNFiniteKGlobalEF
/-!
# Actual transverse master boundary response and spectral weight

The canonical boundary response for an EF field with unit source
is its Schwarzschild derivative D(0)−s. The exact same normalized
field constructed by the global Volterra equation supplies the
Wronskian, both future-horizon and boundary limits. There is no
frequency-dependent normalization ambiguity. Each real nonzero
frequency absorbs strictly positive flux in each real-k master.
-/
noncomputable section
open Real Complex Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability

def canonical (s:ℂ) (Y D:ℝ→ℂ):ℂ:=D 0-s*Y 0
def response {a K c:ℝ} {s:ℂ} (ha:0≤a) (hot:a<3) (causal:0≤s.re):ℂ:=
  canonical s (unitField (K:=K) (c:=c) ha hot causal) (unitSlope (K:=K) (c:=c) ha hot causal)

lemma slope_eqOn {a K c:ℝ} {s:ℂ} {Y D Q X:ℝ→ℂ}
    (A:RegularEF a K c s Y D) (B:RegularEF a K c s X Q) (F:EqOn Y X (Icc 0 1)):
    EqOn D Q (Icc 0 1):=by
  have z:EqOn D Q (Ioo 0 1):=by
    intro u U
    obtain ⟨_,d,_,_⟩:=A.equation u U
    obtain ⟨_,q,_,_⟩:=B.equation u U
    have E:Y=ᶠ[𝓝 u]X:=by
      filter_upwards [Ioo_mem_nhds U.1 U.2] with v V using F ⟨V.1.le,V.2.le⟩
    exact d.unique (q.congr_of_eventuallyEq E)
  intro u U
  rcases U.1.eq_or_lt with l|l
  · subst u
    apply tendsto_nhds_unique (end_left A.slopeC)
    apply (end_left B.slopeC).congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with v V using (z V).symm
  · rcases U.2.eq_or_lt with r|r
    · subst u
      apply tendsto_nhds_unique (end_right A.slopeC)
      apply (end_right B.slopeC).congr'
      filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with v V using (z V).symm
    · exact z ⟨l,r⟩

theorem physical_response {a K c:ℝ} {s:ℂ} (ha:0≤a) (hot:a<3) (hK:0<K)
    (root:rootEq a K c) (causal:0≤s.re):
    ∀Y D:ℝ→ℂ,RegularEF a K c s Y D→canonical s Y D=Y 0*response (K:=K) (c:=c) ha hot causal:=by
  intro Y D A
  obtain ⟨B,src,_⟩:=unit_spec ha hot hK root causal
  let X:=fun u=>Y 0*unitField (K:=K) (c:=c) ha hot causal u
  let Q:=fun u=>Y 0*unitSlope (K:=K) (c:=c) ha hot causal u
  have BX:RegularEF a K c s X Q:=B.scale _
  have XX:X 0=Y 0:=by simp [X,src]
  obtain ⟨U,W,C,R,uniq⟩:=actual_dirichlet ha hot hK root causal (Y 0)
  have f:EqOn Y X (Icc 0 1):=
    (uniq Y D A rfl).trans (uniq X Q BX XX).symm
  have d:=slope_eqOn A BX f (show (0:ℝ)∈Icc 0 1 by norm_num)
  unfold response canonical
  rw [d,show unitField (K:=K) (c:=c) ha hot causal 0=1 from src]
  unfold Q;ring

lemma boundary_mom_limit {a:ℝ} {s:ℂ} {Y D:ℝ→ℂ} (ha:0≤a) (hot:a<3)
    (Yc:ContinuousOn Y (Icc 0 1)) (Dc:ContinuousOn D (Icc 0 1)):
    Tendsto (momSch a s Y D) (𝓝[>](0:ℝ)) (𝓝 (canonical s Y D)):=by
  have E:=phase_boundary ha hot s
  have F:Tendsto (fun u:ℝ=>(f a u:ℂ)) (𝓝[>](0:ℝ)) (𝓝 1):=by
    have f0:(f a 0:ℂ)=1:=by simp [f]
    simpa only [f0] using (fp_is_deriv a 0).ofReal_comp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h:=E.mul ((F.mul (end_left Dc)).sub ((end_left Yc).const_mul s))
  change Tendsto (fun u=>phase a s u*((f a u:ℂ)*D u-s*Y u)) _ _
  simpa [canonical] using h

theorem boundary_cross_limit {a:ℝ} {s:ℂ} {Y D:ℝ→ℂ} (ha:0≤a) (hot:a<3)
    (Yc:ContinuousOn Y (Icc 0 1)) (Dc:ContinuousOn D (Icc 0 1)):
    Tendsto (fun u=>cross (fieldSch a s Y u) (momSch a s Y D u))
      (𝓝[>](0:ℝ)) (𝓝 (cross (Y 0) (canonical s Y D))):=by
  have y:Tendsto (fieldSch a s Y) (𝓝[>](0:ℝ)) (𝓝 (Y 0)):=by
    change Tendsto (fun u=>phase a s u*Y u) _ _
    simpa using (phase_boundary ha hot s).mul (end_left Yc)
  exact cross_limit y (boundary_mom_limit ha hot Yc Dc)

theorem axis_identity {a K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (axis:s.re=0) (A:RegularEF a K c s Y D):
    cross (Y 0) (canonical s Y D)= -s.im*normSq (Y 1):=by
  have W:=physical_wave ha hot A
  let F:=fun u=>cross (fieldSch a s Y u) (momSch a s Y D u)
  have m:(1/2:ℝ)∈Ioo (0:ℝ) 1:=by norm_num
  have E:∀u∈Ioo (0:ℝ) 1,F u=F (1/2):=fun u U=>cross_const axis W U m
  have UL:Tendsto F (𝓝[>](0:ℝ)) (𝓝 (F (1/2))):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u U using (E u U).symm
  have IR:Tendsto F (𝓝[<](1:ℝ)) (𝓝 (F (1/2))):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with u U using (E u U).symm
  exact (tendsto_nhds_unique (boundary_cross_limit ha hot A.fieldC A.slopeC) UL).trans
    (tendsto_nhds_unique IR (oscillatory_tip_flux axis A))

theorem named_axis_weight {a K c:ℝ} {s:ℂ} (ha:0≤a) (hot:a<3) (hK:0<K)
    (root:rootEq a K c) (axis:s.re=0):
    (response (K:=K) (c:=c) ha hot (le_of_eq axis.symm)).im=
      -s.im*normSq (unitField (K:=K) (c:=c) ha hot (le_of_eq axis.symm) 1):=by
  obtain ⟨A,Y,_⟩:=unit_spec ha hot hK root (le_of_eq axis.symm)
  have I:=axis_identity ha hot axis A
  rw [Y] at I
  simpa [cross,response] using I

theorem positive_absorption {a K c:ℝ} {ω:ℝ} (ha:0≤a) (hot:a<3)
    (hK:0<K) (root:rootEq a K c) (hw:ω≠0):
    0<(response (K:=K) (c:=c) (s:=-(ω:ℂ)*I) ha hot (by simp [Complex.mul_re])).im/ω:=by
  have axis:(-(ω:ℂ)*I).re=0:=by simp [Complex.mul_re]
  have Iw:=named_axis_weight ha hot hK root axis
  have A:=unit_spec ha hot hK root (le_of_eq axis.symm)
  have yn:0<normSq (unitField (K:=K) (c:=c) ha hot (le_of_eq axis.symm) 1):=
    lt_of_le_of_ne (normSq_nonneg _) (fun E=>A.2.2 (normSq_eq_zero.mp E.symm))
  rw [Iw];simp only [Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,zero_mul,mul_one,add_zero,zero_add,neg_neg]
  rw [mul_div_cancel_left₀ _ hw]
  exact yn

end AdS4CFT3.Planar.Hydro.FiniteKStability
