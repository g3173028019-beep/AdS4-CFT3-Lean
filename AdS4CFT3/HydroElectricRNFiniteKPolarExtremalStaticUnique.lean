import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalStaticEnergy
/-!
# Uniqueness in the physical static extremal outer class

The physically selected static class is the solution with
continuous boundary data and vanishing field and momentum
at the extremal throat. Even when the IR power is less than
one, the genuine physical Robin boundary-value problem admits
at most one solution in this class; no ordinary horizon
derivative assumption is needed.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal

structure StaticOuterRegular (K c:ℝ) (Y D P:ℝ→ℂ):Prop where
  wave:Polar.Wave 3 K c 0 Y D P
  uvY:Tendsto Y (𝓝[>](0:ℝ)) (𝓝 (Y 0))
  uvP:Tendsto P (𝓝[>](0:ℝ)) (𝓝 (P 0))
  irY:Tendsto Y (𝓝[<](1:ℝ)) (𝓝 0)
  irP:Tendsto P (𝓝[<](1:ℝ)) (𝓝 0)

lemma StaticOuterRegular.sub {K c:ℝ} {Y D P X E Q:ℝ→ℂ}
    (A:StaticOuterRegular K c Y D P) (B:StaticOuterRegular K c X E Q):
    StaticOuterRegular K c (fun u=>Y u-X u) (fun u=>D u-E u) (fun u=>P u-Q u):=by
  refine ⟨?_,A.uvY.sub B.uvY,A.uvP.sub B.uvP,?_,?_⟩
  · constructor
    · intro u U;exact (A.wave.field u U).fun_sub (B.wave.field u U)
    · intro u U;rw [A.wave.momentum u U,B.wave.momentum u U];ring
    · intro u U;apply ((A.wave.equation u U).fun_sub (B.wave.equation u U)).congr_deriv
      ring
  · simpa only [sub_zero] using A.irY.sub B.irY
  · simpa only [sub_zero] using A.irP.sub B.irP

lemma static_regular_zero {K c:ℝ} {Y D P:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (A:StaticOuterRegular K c Y D P)
    (src:P 0+((c/K:ℝ):ℂ)*Y 0=0):
    EqOn Y 0 (Ico 0 1) ∧ EqOn D 0 (Ioo 0 1) ∧ EqOn P 0 (Ico 0 1):=by
  have SC:=ext_shift_continuous K0 rt
  have W0:=end_left SC
  rw [uv_shift 3 K c K0.ne'] at W0
  have uv:=A.uvP.add (W0.mul A.uvY)
  rw [src] at uv
  have UV:Tendsto (staticFlux 3 K c Y P) (𝓝[>](0:ℝ)) (𝓝 0):=by
    unfold staticFlux shiftMomentum
    simpa [dot] using dot_limit A.uvY uv
  have IR:Tendsto (staticFlux 3 K c Y P) (𝓝[<](1:ℝ)) (𝓝 0):=by
    unfold staticFlux shiftMomentum
    simpa [dot] using dot_limit A.irY (A.irP.add ((end_right SC).mul A.irY))
  have z:=ext_static_no_robin K0 rt A.wave UV IR
  have d:∀u∈Ioo (0:ℝ) 1,D u=0:=by
    intro u U
    have h:HasDerivAt Y 0 u:=by
      apply (hasDerivAt_const u (0:ℂ)).congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds U.1 U.2] with v V using z v V
    exact (A.wave.field u U).unique h
  have p:∀u∈Ioo (0:ℝ) 1,P u=0:=by
    intro u U;rw [A.wave.momentum u U,d u U,mul_zero]
  have y0:Y 0=0:=tendsto_nhds_unique A.uvY (by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u U using (z u U).symm)
  have p0:P 0=0:=tendsto_nhds_unique A.uvP (by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u U using (p u U).symm)
  refine ⟨?_,fun u U=>d u U,?_⟩
  · intro u U
    rcases U.1.eq_or_lt with e|h
    · subst u;exact y0
    · exact z u ⟨h,U.2⟩
  · intro u U
    rcases U.1.eq_or_lt with e|h
    · subst u;exact p0
    · exact p u ⟨h,U.2⟩

theorem static_outer_unique {K c:ℝ} {Y D P X E Q:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (A:StaticOuterRegular K c Y D P)
    (B:StaticOuterRegular K c X E Q)
    (same:P 0+((c/K:ℝ):ℂ)*Y 0=Q 0+((c/K:ℝ):ℂ)*X 0):
    EqOn Y X (Ico 0 1)∧EqOn D E (Ioo 0 1)∧EqOn P Q (Ico 0 1):=by
  have Z:=static_regular_zero K0 rt (A.sub B) (by
    change P 0-Q 0+((c/K:ℝ):ℂ)*(Y 0-X 0)=0
    linear_combination same)
  exact ⟨fun u U=>sub_eq_zero.mp (Z.1 U),fun u U=>sub_eq_zero.mp (Z.2.1 U),
    fun u U=>sub_eq_zero.mp (Z.2.2 U)⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
