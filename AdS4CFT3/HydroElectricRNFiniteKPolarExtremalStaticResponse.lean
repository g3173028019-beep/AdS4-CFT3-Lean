import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalStaticUnique
/-!
# Real strict physical static extremal susceptibility

The exact positive deformation gives the outward static
flux sign with the project Robin source convention. In the
decaying throat class the flux strictly increases toward zero
for every nonzero source, hence the boundary static response
has a strictly negative real field/source coefficient (the
project's response uses its negative). Real coefficients and
actual Robin uniqueness enforce exact reality for real source.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology ComplexConjugate
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal

lemma static_conj_jet {Y:ℝ→ℂ} {D:ℂ} {u:ℝ} (A:HasDerivAt Y D u):
    HasDerivAt (fun x=>conj (Y x)) (conj D) u:=
  Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt u A

lemma StaticOuterRegular.conjugate {K c:ℝ} {Y D P:ℝ→ℂ}
    (A:StaticOuterRegular K c Y D P):
    StaticOuterRegular K c (fun u=>conj (Y u)) (fun u=>conj (D u)) (fun u=>conj (P u)):=by
  have C (z:ℂ):ContinuousAt conj z:=Complex.continuous_conj.continuousAt
  refine ⟨?_,(C (Y 0)).tendsto.comp A.uvY,(C (P 0)).tendsto.comp A.uvP,?_,?_⟩
  · constructor
    · intro u U;exact static_conj_jet (A.wave.field u U)
    · intro u U;rw [A.wave.momentum u U,map_mul,Complex.conj_ofReal]
    · intro u U
      simpa [map_mul,map_add,map_div₀] using static_conj_jet (A.wave.equation u U)
  · simpa only [map_zero,Function.comp_def] using (C 0).tendsto.comp A.irY
  · simpa only [map_zero,Function.comp_def] using (C 0).tendsto.comp A.irP

theorem static_extremal_real {K c:ℝ} {Y D P:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (A:StaticOuterRegular K c Y D P)
    (R:ℝ) (src:P 0+((c/K:ℝ):ℂ)*Y 0=R):
    (∀u∈Ico (0:ℝ) 1,conj (Y u)=Y u) ∧
      (∀u∈Ioo (0:ℝ) 1,conj (D u)=D u) ∧
      (∀u∈Ico (0:ℝ) 1,conj (P u)=P u):=by
  have e:conj (P 0)+((c/K:ℝ):ℂ)*conj (Y 0)=R:=by
    simpa only [map_add,map_mul,Complex.conj_ofReal] using congrArg (fun z:ℂ=>conj z) src
  have J:=static_outer_unique K0 rt A.conjugate A (e.trans src.symm)
  exact ⟨fun u U=>J.1 U,fun u U=>J.2.1 U,fun u U=>J.2.2 U⟩

theorem static_extremal_uv_strict {K c:ℝ} {R:ℂ} {Y D P:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (A:StaticOuterRegular K c Y D P)
    (R0:R≠0) (src:P 0+((c/K:ℝ):ℂ)*Y 0=R):
    dot (Y 0) R<0:=by
  have SC:=ext_shift_continuous K0 rt
  have W0:=end_left SC
  rw [uv_shift 3 K c K0.ne'] at W0
  have T:=A.uvP.add (W0.mul A.uvY)
  rw [src] at T
  have UV:Tendsto (staticFlux 3 K c Y P) (𝓝[>](0:ℝ)) (𝓝 (dot (Y 0) R)):=by
    unfold staticFlux shiftMomentum
    exact dot_limit A.uvY T
  have IR:Tendsto (staticFlux 3 K c Y P) (𝓝[<](1:ℝ)) (𝓝 0):=by
    unfold staticFlux shiftMomentum
    simpa [dot] using dot_limit A.irY (A.irP.add ((end_right SC).mul A.irY))
  have mono:=ext_static_monotone K0 rt A.wave
  have mid:(1/2:ℝ)∈Ioo 0 1:=by norm_num
  have lo:dot (Y 0) R≤staticFlux 3 K c Y P (1/2):=by
    apply le_of_tendsto UV
    filter_upwards [Ioo_mem_nhdsGT mid.1] with u U
    exact mono ⟨U.1,U.2.trans mid.2⟩ mid U.2.le
  have hi:staticFlux 3 K c Y P (1/2)≤0:=by
    apply ge_of_tendsto IR
    filter_upwards [Ioo_mem_nhdsLT mid.2] with u U
    exact mono mid ⟨mid.1.trans U.1,U.2⟩ U.1.le
  have nonpos:=lo.trans hi
  by_contra h
  have e:dot (Y 0) R=0:=le_antisymm nonpos (le_of_not_gt h)
  rw [e] at UV
  have z:=ext_static_no_robin K0 rt A.wave UV IR
  have p:∀u∈Ioo (0:ℝ) 1,P u=0:=by
    intro u U
    have D0:HasDerivAt Y 0 u:=by
      apply (hasDerivAt_const u (0:ℂ)).congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds U.1 U.2] with x X using z x X
    rw [A.wave.momentum u U,(A.wave.field u U).unique D0,mul_zero]
  have y0:Y 0=0:=tendsto_nhds_unique A.uvY (by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u U using (z u U).symm)
  have p0:P 0=0:=tendsto_nhds_unique A.uvP (by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u U using (p u U).symm)
  apply R0
  rwa [y0,p0,mul_zero,zero_add,eq_comm] at src

theorem static_extremal_unit_response_positive {K c:ℝ} {Y D P:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (A:StaticOuterRegular K c Y D P)
    (src:P 0+((c/K:ℝ):ℂ)*Y 0=1):
    0<(-Y 0).re ∧ (-Y 0).im=0:=by
  have E:=static_extremal_uv_strict K0 rt A one_ne_zero src
  have C:conj (Y 0)=Y 0:=(static_extremal_real K0 rt A 1 (by simpa using src)).1 0 (by norm_num)
  have h:=congrArg Complex.im C
  constructor
  · simp [dot] at E
    simpa only [Complex.neg_re] using neg_pos.mpr E
  · simp [Complex.conj_im] at h
    rw [Complex.neg_im]
    linarith

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
