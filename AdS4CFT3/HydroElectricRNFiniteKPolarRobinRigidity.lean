import AdS4CFT3.HydroElectricRNFiniteKPolarPhysicalEnds
import AdS4CFT3.HydroElectricRNFiniteKPolarHorizonUnique
/-!
# Closed-causal polar Robin rigidity at every real nonzero momentum

The conformal boundary condition for the EJL polar master is the
shifted source instead of an axial Dirichlet value. The adapted
positive energy proves no growing or static zero-source mode.
At real nonzero frequency the phase-independent physical
Wronskian fixes the horizon amplitude, then actual regular-tip
uniqueness excludes the mode. No exception at algebraically
special Laplace frequencies is needed.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar

lemma flux_monotone {a K c:ℝ} {s:ℂ} {Y D P:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (K0:0<K) (rt:rootEq a K c) (A:Wave a K c s Y D P)
    (hs:0≤s.re):MonotoneOn (flux a K c s Y P) (Ioo 0 1):=by
  apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
  · intro u U;exact (energy_derivative ha hot K0 rt A U).continuousAt.continuousWithinAt
  · intro u U;exact (energy_derivative ha hot K0 rt A (interior_subset U)).differentiableAt.differentiableWithinAt
  · intro u U;rw [interior_Ioo] at U
    rw [(energy_derivative ha hot K0 rt A U).deriv];exact mul_nonneg hs (density_nn ha hot K0 rt U)

lemma static_monotone {a K c:ℝ} {Y D P:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (K0:0<K) (rt:rootEq a K c) (A:Wave a K c 0 Y D P):
    MonotoneOn (staticFlux a K c Y P) (Ioo 0 1):=by
  apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
  · intro u U;exact (static_derivative ha hot K0 rt A U).continuousAt.continuousWithinAt
  · intro u U;exact (static_derivative ha hot K0 rt A (interior_subset U)).differentiableAt.differentiableWithinAt
  · intro u U;rw [interior_Ioo] at U
    rw [(static_derivative ha hot K0 rt A U).deriv];exact density_nn ha hot K0 rt U

theorem no_growing {a K c:ℝ} {s:ℂ} {Y D P:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (K0:0<K) (rt:rootEq a K c) (A:Wave a K c s Y D P)
    (hs:0<s.re)
    (UV:Tendsto (flux a K c s Y P) (𝓝[>](0:ℝ)) (𝓝 0))
    (IR:Tendsto (flux a K c s Y P) (𝓝[<](1:ℝ)) (𝓝 0)):
    ∀u∈Ioo (0:ℝ) 1,Y u=0:=by
  have F:=zero_from_endpoints (flux_monotone ha hot K0 rt A hs.le) UV IR
  intro u U
  have z:HasDerivAt (flux a K c s Y P) 0 u:=by
    apply (hasDerivAt_const u (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds U.1 U.2] with v V using F v V
  by_contra e
  have pp:=mul_pos hs (density_pos (s:=s) (D:=D u) ha hot K0 rt U e)
  exact pp.ne' ((energy_derivative ha hot K0 rt A U).unique z)

theorem no_static {a K c:ℝ} {Y D P:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (K0:0<K) (rt:rootEq a K c) (A:Wave a K c 0 Y D P)
    (UV:Tendsto (staticFlux a K c Y P) (𝓝[>](0:ℝ)) (𝓝 0))
    (IR:Tendsto (staticFlux a K c Y P) (𝓝[<](1:ℝ)) (𝓝 0)):
    ∀u∈Ioo (0:ℝ) 1,Y u=0:=by
  have F:=zero_from_endpoints (static_monotone ha hot K0 rt A) UV IR
  intro u U
  have z:HasDerivAt (staticFlux a K c Y P) 0 u:=by
    apply (hasDerivAt_const u (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds U.1 U.2] with v V using F v V
  by_contra e
  exact (density_pos (s:=0) (D:=D u) ha hot K0 rt U e).ne' ((static_derivative ha hot K0 rt A U).unique z)

lemma cross_const {a K c:ℝ} {s:ℂ} {Y D P:ℝ→ℂ}
    (hs:s.re=0) (A:Wave a K c s Y D P) {u v:ℝ}
    (U:u∈Ioo (0:ℝ) 1) (V:v∈Ioo (0:ℝ) 1):
    cross (Y u) (P u)=cross (Y v) (P v):=by
  apply isOpen_Ioo.is_const_of_deriv_eq_zero (s:=Ioo (0:ℝ) 1)
    (convex_Ioo 0 1).isPreconnected _ _ U V
  · intro x X;exact (real_axis_flux hs A X).differentiableAt.differentiableWithinAt
  · intro x X;exact (real_axis_flux hs A X).deriv

theorem real_axis_amplitude {a K c:ℝ} {s:ℂ} {Y D P:ℝ→ℂ} {H:ℂ}
    (hs:s.re=0) (hs0:s≠0) (A:Wave a K c s Y D P)
    (UV:Tendsto (fun u=>cross (Y u) (P u)) (𝓝[>](0:ℝ)) (𝓝 0))
    (IR:Tendsto (fun u=>cross (Y u) (P u)) (𝓝[<](1:ℝ)) (𝓝 (-s.im*normSq H))):
    H=0:=by
  have m:(1/2:ℝ)∈Ioo (0:ℝ) 1:=by norm_num
  have E:∀u∈Ioo (0:ℝ) 1,cross (Y u) (P u)=cross (Y (1/2)) (P (1/2)):=
    fun u U=>cross_const hs A U m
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

theorem closed_causal_no_robin_mode {a K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (K0:0<K) (rt:rootEq a K c)
    (causal:0≤s.re) (A:Regular a K c s Y D) (src:robin K c s Y D=0):
    ∀u∈Ioo (0:ℝ) 1,Y u=0:=by
  have W:=physical_wave ha hot A
  have B:=boundary_shift_limit ha hot K0 rt A
  rw [src] at B
  have F:=boundary_field_limit ha hot A
  rcases causal.lt_or_eq with growing|axis
  · have UV:Tendsto (flux a K c s (fieldSch a s Y) (momSch a s Y D)) (𝓝[>](0:ℝ)) (𝓝 0):=by
      change Tendsto (fun u=>dot (s*fieldSch a s Y u)
        (shiftMomentum a K c u (fieldSch a s Y u) (momSch a s Y D u))) _ _
      simpa [dot] using dot_limit (F.const_mul s) B
    have q:=no_growing ha hot K0 rt W growing UV (growing_tip ha hot K0 rt growing A)
    intro u U;have e:=q u U;unfold fieldSch at e
    exact (mul_eq_zero.mp e).resolve_left (Complex.exp_ne_zero _)
  · by_cases S:s=0
    · subst s
      have UV:Tendsto (staticFlux a K c (fieldSch a 0 Y) (momSch a 0 Y D)) (𝓝[>](0:ℝ)) (𝓝 0):=by
        change Tendsto (fun u=>dot (fieldSch a 0 Y u)
          (shiftMomentum a K c u (fieldSch a 0 Y u) (momSch a 0 Y D u))) _ _
        simpa [dot] using dot_limit F B
      have q:=no_static ha hot K0 rt W UV (static_tip ha hot K0 rt A)
      intro u U;simpa [fieldSch,phase] using q u U
    · have UV:Tendsto (fun u=>cross (fieldSch a s Y u) (momSch a s Y D u)) (𝓝[>](0:ℝ)) (𝓝 0):=by
        have T:=cross_limit F B
        simp only [cross,Complex.zero_re,Complex.zero_im,mul_zero,sub_zero] at T
        exact T.congr' (Eventually.of_forall (fun u=>by
          change cross (fieldSch a s Y u) _=cross (fieldSch a s Y u) _
          exact cross_shift a K c u _ _))
      have tip:=real_axis_amplitude axis.symm S W UV (real_axis_tip axis.symm A)
      exact fun u U=>regular_zero_tip ha hot K0 rt causal A tip u ⟨U.1.le,U.2.le⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
