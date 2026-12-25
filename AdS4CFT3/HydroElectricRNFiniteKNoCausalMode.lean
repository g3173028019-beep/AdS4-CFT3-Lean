import AdS4CFT3.HydroElectricRNFiniteKDeformedEnergy
/-!
# No growing transverse master normal modes with vanishing endpoint flux

Strict monotonicity is supplied by the deformed *actual* radial energy,
not an assumption about the sign of V. Taking both endpoint flux limits
gives the zero-source rigidity in the open causal half-plane and the
static Dirichlet sector. The separate real-frequency horizon amplitude
condition follows from the ordinary Wronskian. Here endpoint limits are
stated explicitly; the following bridge obtains them from the physical
ingoing/normalizable endpoint conditions.
-/
noncomputable section
open Set Filter Real Complex
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability

lemma flux_monotone {a K c:ℝ} {s:ℂ} {Y D P:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (hK:0<K) (eq:rootEq a K c) (S:Wave a K c s Y D P)
    (hs:0≤s.re):MonotoneOn (flux a s Y P) (Ioo 0 1):=by
  apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
  · intro u U;exact (actual_energyD ha hot S U).continuousAt.continuousWithinAt
  · intro u U;exact (actual_energyD ha hot S (interior_subset U)).differentiableAt.differentiableWithinAt
  · intro u U;rw [interior_Ioo] at U
    rw [(actual_energyD ha hot S U).deriv];exact mul_nonneg hs (density_nonneg ha hot hK eq U)

lemma static_monotone {a K c:ℝ} {Y D P:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (hK:0<K) (eq:rootEq a K c) (S:Wave a K c 0 Y D P):
    MonotoneOn (zeroFlux a Y P) (Ioo 0 1):=by
  apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
  · intro u U;exact (static_energyD ha hot S U).continuousAt.continuousWithinAt
  · intro u U;exact (static_energyD ha hot S (interior_subset U)).differentiableAt.differentiableWithinAt
  · intro u U;rw [interior_Ioo] at U
    rw [(static_energyD ha hot S U).deriv];exact density_nonneg ha hot hK eq U

lemma zero_from_endpoints {E:ℝ→ℝ} (M:MonotoneOn E (Ioo 0 1))
    (L:Tendsto E (𝓝[>](0:ℝ)) (𝓝 0)) (R:Tendsto E (𝓝[<](1:ℝ)) (𝓝 0)):
    ∀u∈Ioo (0:ℝ) 1,E u=0:=by
  intro u U
  have lo:0≤E u:=by
    apply le_of_tendsto L
    filter_upwards [Ioo_mem_nhdsGT U.1] with v V
    exact M ⟨V.1,V.2.trans U.2⟩ U V.2.le
  have hi:E u≤0:=by
    apply ge_of_tendsto R
    filter_upwards [Ioo_mem_nhdsLT U.2] with v V
    exact M U ⟨U.1.trans V.1,V.2⟩ V.1.le
  exact le_antisymm hi lo

theorem no_growing_master {a K c:ℝ} {s:ℂ} {Y D P:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (hK:0<K) (eq:rootEq a K c)
    (S:Wave a K c s Y D P) (hs:0<s.re)
    (UV:Tendsto (flux a s Y P) (𝓝[>](0:ℝ)) (𝓝 0))
    (IR:Tendsto (flux a s Y P) (𝓝[<](1:ℝ)) (𝓝 0)):
    ∀u∈Ioo (0:ℝ) 1,Y u=0:=by
  have F:=zero_from_endpoints (flux_monotone ha hot hK eq S hs.le) UV IR
  intro u U
  have z:HasDerivAt (flux a s Y P) 0 u:=by
    apply (hasDerivAt_const u (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds U.1 U.2] with v V using F v V
  by_contra e
  have pp:=mul_pos hs (density_strict (s:=s) (v:=D u) ha hot hK eq U e)
  exact pp.ne' ((actual_energyD ha hot S U).unique z)

theorem no_static_master {a K c:ℝ} {Y D P:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (hK:0<K) (eq:rootEq a K c)
    (S:Wave a K c 0 Y D P)
    (UV:Tendsto (zeroFlux a Y P) (𝓝[>](0:ℝ)) (𝓝 0))
    (IR:Tendsto (zeroFlux a Y P) (𝓝[<](1:ℝ)) (𝓝 0)):
    ∀u∈Ioo (0:ℝ) 1,Y u=0:=by
  have F:=zero_from_endpoints (static_monotone ha hot hK eq S) UV IR
  intro u U
  have z:HasDerivAt (zeroFlux a Y P) 0 u:=by
    apply (hasDerivAt_const u (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds U.1 U.2] with v V using F v V
  by_contra e
  exact (density_strict (s:=0) (v:=D u) ha hot hK eq U e).ne' ((static_energyD ha hot S U).unique z)

lemma cross_const {a K c:ℝ} {s:ℂ} {Y D P:ℝ→ℂ}
    (hs:s.re=0) (S:Wave a K c s Y D P) {u v:ℝ}
    (U:u∈Ioo (0:ℝ) 1) (V:v∈Ioo (0:ℝ) 1):
    cross (Y u) (P u)=cross (Y v) (P v):=by
  apply isOpen_Ioo.is_const_of_deriv_eq_zero (s:=Ioo (0:ℝ) 1)
    (convex_Ioo 0 1).isPreconnected _ _ U V
  · intro x X;exact (real_axis_fluxD hs S X).differentiableAt.differentiableWithinAt
  · intro x X;exact (real_axis_fluxD hs S X).deriv

theorem real_axis_amplitude {a K c:ℝ} {s:ℂ} {Y D P:ℝ→ℂ} {H:ℂ}
    (hs:s.re=0) (hs0:s≠0) (S:Wave a K c s Y D P)
    (UV:Tendsto (fun u=>cross (Y u) (P u)) (𝓝[>](0:ℝ)) (𝓝 0))
    (IR:Tendsto (fun u=>cross (Y u) (P u)) (𝓝[<](1:ℝ)) (𝓝 (-s.im*normSq H))):
    H=0:=by
  have m:(1/2:ℝ)∈Ioo (0:ℝ) 1:=by norm_num
  have E:∀u∈Ioo (0:ℝ) 1,cross (Y u) (P u)=cross (Y (1/2)) (P (1/2)):=
    fun u U=>cross_const hs S U m
  have L:Tendsto (fun _ :ℝ=>cross (Y (1/2)) (P (1/2))) (𝓝[>](0:ℝ)) (𝓝 0):=by
    apply UV.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u U
    exact E u U
  have lv:=tendsto_nhds_unique L tendsto_const_nhds
  have R:Tendsto (fun u=>cross (Y u) (P u)) (𝓝[<](1:ℝ)) (𝓝 0):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with u U
    exact ((E u U).trans lv.symm).symm
  have val:=tendsto_nhds_unique IR R
  have si:s.im≠0:=by intro e;apply hs0;apply Complex.ext <;> simp [hs,e]
  exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp val).resolve_left (neg_ne_zero.mpr si))

end AdS4CFT3.Planar.Hydro.FiniteKStability
