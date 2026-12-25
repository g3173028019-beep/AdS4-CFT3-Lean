import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalStaticEnergy
import AdS4CFT3.HydroElectricRNFiniteKExtremalPhysicalOuter
/-!
# Actual static extremal polar source response and IR power

The previously verified axial outer-power solutions yield the
true polar companion through the static Darboux map. The UV
Robin source is nonzero by actual static positivity; the
polar horizon exponent equals the axial exponent, with the
leading coefficient multiplied by nonzero b. Thus one obtains
a genuine static polar branch for arbitrary complex Robin
source. A power exponent below one is not declared C¹ at
the extremal horizon.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
open ExtremeOuter

lemma outer_momentum_uv_value {c l:ℝ} (h:0≤l):
    uP (c:=c) h 0=uD (c:=c) h 0:=by
  unfold uP uD outerP momentum waveD
  norm_num [Q]

lemma static_outer_data {K c l:ℝ} (h:0<l)
    (mass:V 3 K c 1=6*l*(l+1)):
    Tendsto (uY (c:=c) h.le) (𝓝[>](0:ℝ)) (𝓝 (uY (c:=c) h.le 0))∧
    Tendsto (uP (c:=c) h.le) (𝓝[>](0:ℝ)) (𝓝 (uP (c:=c) h.le 0))∧
    Tendsto (uY (c:=c) h.le) (𝓝[<](1:ℝ)) (𝓝 0)∧
    Tendsto (uP (c:=c) h.le) (𝓝[<](1:ℝ)) (𝓝 0):=by
  refine ⟨end_left (uY_continuous h.le),?_,?_,?_⟩
  · rw [outer_momentum_uv_value h.le]
    exact uv_momentum_limit h.le mass
  · exact (outerY_tip (c:=c) h).comp distance_tip
  · change Tendsto (fun u:ℝ=> -outerP (c:=c) h.le (1-u)) _ _
    simpa only [neg_zero,Function.comp_apply] using ((outerP_tip (c:=c) h.le).comp distance_tip).neg

lemma static_outer_Y_power {c l:ℝ} (h:0<l):
    Tendsto (fun u=>uY (c:=c) h.le u/((1-u)^l:ℝ)) (𝓝[<](1:ℝ)) (𝓝 1):=
  (outer_tip_amplitude (c:=c) h.le).comp distance_tip

lemma static_outer_P_power {c l:ℝ} (h:0<l):
    Tendsto (fun u=>uP (c:=c) h.le u/((1-u)^l:ℝ)) (𝓝[<](1:ℝ)) (𝓝 0):=by
  have T:=outer_tip_momentum (c:=c) h.le
  have x:Tendsto (fun v:ℝ=>(v:ℂ)) (𝓝[>](0:ℝ)) (𝓝 0):=
    Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have Z:Tendsto (fun v=>outerP (c:=c) h.le v/(v^l:ℝ)) (𝓝[>](0:ℝ)) (𝓝 0):=by
    have A:=T.mul x
    simp only [mul_zero] at A
    apply A.congr'
    filter_upwards [self_mem_nhdsWithin] with v V
    have v0:0<v:=V
    have d:((v^(l+1):ℝ):ℂ)=((v^l:ℝ):ℂ)*(v:ℂ):=by exact_mod_cast (power_step (l:=l) v0).1
    rw [d]
    field_simp [ofReal_ne_zero.mpr v0.ne',ofReal_ne_zero.mpr (Real.rpow_pos_of_pos v0 _).ne']
  simpa [uP,Function.comp_apply,neg_div,neg_zero] using (Z.comp distance_tip).neg

/-- The exact unnormalized static polar companion. Its
selected leading coefficient in the actual extremal power
chart is b, nonzero for either physical root. -/
theorem static_polar_outer_branch {K c l:ℝ}
    (K0:0<K) (rt:rootEq 3 K c) (h:0<l)
    (mass:V 3 K c 1=6*l*(l+1)):
    let Y:=uY (c:=c) h.le
    let D:=uD (c:=c) h.le
    let P:=uP (c:=c) h.le
    Polar.Wave 3 K c 0 (partnerY K c Y P) (partnerD K c Y D) (partnerP K c Y P)∧
    partnerP K c Y P 0+((c/K:ℝ):ℂ)*partnerY K c Y P 0≠0∧
    Tendsto (fun u=>partnerY K c Y P u/((1-u)^l:ℝ)) (𝓝[<](1:ℝ)) (𝓝 (b K c:ℂ)):=by
  dsimp only
  have A:=actual_outer_wave h.le mass
  obtain ⟨UVY,UVP,IRY,IRP⟩:=static_outer_data h mass
  have B:=partner_static_uv_nonzero K0 rt A UVY UVP IRY IRP (outer_source_nonzero h K0 rt mass)
  refine ⟨extremal_static_partner K0 rt A,B,?_⟩
  have Wc:ContinuousOn (staticW K c) (Icc 0 1):=by
    intro u U
    have d:=denom_positive (by norm_num:0≤(3:ℝ)) le_rfl K0 rt U
    exact (staticWD (d.1.trans_le d.2).ne').continuousAt.continuousWithinAt
  have W:=end_right Wc
  have d:=denom_positive (by norm_num:0≤(3:ℝ)) le_rfl K0 rt (show (1:ℝ)∈Icc 0 1 by norm_num)
  have w1:staticW K c 1=(b K c:ℂ):=by
    unfold staticW;rw [tip_shift (d.1.trans_le d.2).ne',add_zero]
  rw [w1] at W
  have T:=(W.mul (static_outer_Y_power (c:=c) h)).sub (static_outer_P_power (c:=c) h)
  simp only [mul_one,sub_zero] at T
  apply T.congr'
  filter_upwards [] with u
  unfold partnerY
  simp only [sub_div,mul_div_assoc]

/-- The true polar static branch normalized to arbitrary
physical Robin source R, with its independently verified
nonzero normalization and exact IR exponent. -/
theorem actual_static_polar_robin_outer {K c l:ℝ}
    (K0:0<K) (rt:rootEq 3 K c) (h:0<l)
    (mass:V 3 K c 1=6*l*(l+1)) (R:ℂ):
    ∃Y D P:ℝ→ℂ,∃C:ℂ,
      Polar.Wave 3 K c 0 Y D P ∧
      P 0+((c/K:ℝ):ℂ)*Y 0=R ∧
      Tendsto (fun u=>Y u/((1-u)^l:ℝ)) (𝓝[<](1:ℝ)) (𝓝 C) ∧
      (C=0↔R=0):=by
  obtain ⟨A,n,T⟩:=static_polar_outer_branch K0 rt h mass
  let Y:=partnerY K c (uY (c:=c) h.le) (uP (c:=c) h.le)
  let D:=partnerD K c (uY (c:=c) h.le) (uD (c:=c) h.le)
  let P:=partnerP K c (uY (c:=c) h.le) (uP (c:=c) h.le)
  let g:=R/(P 0+((c/K:ℝ):ℂ)*Y 0)
  have n0:P 0+((c/K:ℝ):ℂ)*Y 0≠0:=n
  refine ⟨fun u=>g*Y u,fun u=>g*D u,fun u=>g*P u,g*(b K c:ℂ),?_,?_,?_,?_⟩
  · constructor
    · intro u U;exact (A.field u U).const_mul _
    · intro u U
      have e:P u=(f 3 u:ℂ)*D u:=A.momentum u U
      rw [e];ring
    · intro u U
      apply ((A.equation u U).const_mul g).congr_deriv
      ring
  · unfold g
    field_simp [n0] <;>ring
  · have W:=T.const_mul g
    apply W.congr'
    filter_upwards [] with u
    change g*(Y u/((1-u)^l:ℝ))=_
    ring
  · constructor
    · intro q
      have h:= (mul_eq_zero.mp q).resolve_right (static_b_nonzero K0 rt)
      exact (div_eq_zero_iff.mp h).resolve_right n0
    · intro q
      unfold g
      simp [q]

theorem actual_static_polar_pair {K:ℝ} (K0:0<K) (Rplus Rminus:ℂ):
    ∃Y D P X Q T:ℝ→ℂ,∃Cp Cm:ℂ,
      Polar.Wave 3 K (rootP 3 K) 0 Y D P ∧
      Polar.Wave 3 K (rootM 3 K) 0 X Q T ∧
      P 0+((rootP 3 K/K:ℝ):ℂ)*Y 0=Rplus ∧
      T 0+((rootM 3 K/K:ℝ):ℂ)*X 0=Rminus ∧
      Tendsto (fun u=>Y u/((1-u)^lp K:ℝ)) (𝓝[<](1:ℝ)) (𝓝 Cp) ∧
      Tendsto (fun u=>X u/((1-u)^lm K:ℝ)) (𝓝[<](1:ℝ)) (𝓝 Cm):=by
  have rt:=roots (by norm_num:0≤(3:ℝ)) K0.le
  obtain ⟨Y,D,P,Cp,A,B,C,_⟩:=actual_static_polar_robin_outer K0 rt.1 (lp_pos K0) (lp_mass K0) Rplus
  obtain ⟨X,Q,T,Cm,E,F,G,_⟩:=actual_static_polar_robin_outer K0 rt.2 (lm_pos K0) (lm_mass K0) Rminus
  exact ⟨Y,D,P,X,Q,T,Cp,Cm,A,E,B,F,C,G⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
