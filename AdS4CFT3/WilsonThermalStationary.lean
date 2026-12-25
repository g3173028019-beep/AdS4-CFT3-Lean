import AdS4CFT3.WilsonThermalGraph
/-! All stationary positive-slope graph branches with a vertical turn
are the derived family: the cyclic-coordinate first integral and
actual limiting momentum determine the slope uniquely. -/
noncomputable section
namespace AdS4CFT3.WilsonThermal
open Real Set Filter
open scoped Topology

theorem momentum_ratio {Z t p:ℝ}(hz:Z∈Ioo 0 1)(ht:t∈Ioo 0 1)(hp:0<p):
    momentum Z t p=black (Z*t)/(t^2*sqrt (black (Z*t)+(p⁻¹)^2)):=by
  have tz:Z*t∈Ioo 0 1:=⟨mul_pos hz.1 ht.1,(mul_lt_mul_of_pos_left ht.2 hz.1).trans_le (by simpa using hz.2.le)⟩
  have b:=StripThermal.black_pos tz
  have pos:0<black (Z*t)+(p⁻¹)^2:=by positivity
  have e:sqrt (1+black (Z*t)*p^2)=p*sqrt (black (Z*t)+(p⁻¹)^2):=by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
    rw [sq_sqrt (by positivity),mul_pow,sq_sqrt pos.le]
    field_simp [hp.ne'];ring
  unfold momentum
  rw [e]
  field_simp [ht.1.ne',hp.ne',(sqrt_pos.mpr pos).ne'] <;>ring

theorem momentum_turn_limit {Z:ℝ}(hz:Z∈Ioo 0 1){p:ℝ→ℝ}(hp:Tendsto p (𝓝[<]1) atTop):
    Tendsto (fun t=>momentum Z t (p t)) (𝓝[<]1) (𝓝 (sqrt (black Z))) :=by
  have b:=StripThermal.black_pos hz
  have B:ContinuousAt (fun t:ℝ=>black (Z*t)) 1:=by unfold black StripThermal.black;fun_prop
  have T:=B.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio 1))
  rw [mul_one] at T
  have v:=tendsto_inv_atTop_zero.comp hp
  have H:=T.add (v.pow 2)
  norm_num at H
  have sq:=Real.continuous_sqrt.continuousAt.tendsto.comp H
  have I:Tendsto (fun t:ℝ=>t^2) (𝓝[<]1) (𝓝 1):=by
    have C:ContinuousAt (fun t:ℝ=>t^2) 1:=by fun_prop
    simpa using C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio 1))
  have D:=I.mul sq
  rw [one_mul] at D
  have L:=T.div D (sqrt_pos.mpr b).ne'
  have e:black Z/sqrt (black Z)=sqrt (black Z):=by
    field_simp [(sqrt_pos.mpr b).ne'];exact (sq_sqrt b.le).symm
  rw [e] at L
  apply L.congr'
  filter_upwards [near_one,hp.eventually (eventually_gt_atTop (0:ℝ))] with t ht hpt
  change black (Z*t)/(t^2*sqrt (black (Z*t)+(p t^2)⁻¹))=momentum Z t (p t)
  rw [←inv_pow]
  exact (momentum_ratio hz ht hpt).symm

theorem stationary_turn_unique {Z:ℝ}(hz:Z∈Ioo 0 1){p:ℝ→ℝ}
    (hp:Tendsto p (𝓝[<]1) atTop)
    (euler:∀t∈Ioo (0:ℝ) 1,HasDerivAt (fun u=>momentum Z u (p u)) 0 t):
    EqOn p (turnSlope Z) (Ioo 0 1):=by
  obtain ⟨c,hc⟩:=isOpen_Ioo.exists_is_const_of_deriv_eq_zero (convex_Ioo (0:ℝ) 1).isPreconnected
    (fun t ht=>(euler t ht).differentiableAt.differentiableWithinAt)
    (fun t ht=>(euler t ht).deriv)
  have C:Tendsto (fun t=>momentum Z t (p t)) (𝓝[<]1) (𝓝 c):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [near_one] with t ht
    exact (hc t ht).symm
  have eq:c=sqrt (black Z):=tendsto_nhds_unique C (momentum_turn_limit hz hp)
  intro t ht
  exact momentum_unique hz ht ((hc t ht).trans eq)

theorem stationary_width {Z:ℝ}(hz:Z∈Ioo 0 1){p q:ℝ→ℝ}
    (hp:Tendsto p (𝓝[<]1) atTop)(hq:Tendsto q (𝓝[<]1) atTop)
    (ep:∀t∈Ioo (0:ℝ) 1,HasDerivAt (fun u=>momentum Z u (p u)) 0 t)
    (eq:∀t∈Ioo (0:ℝ) 1,HasDerivAt (fun u=>momentum Z u (q u)) 0 t):
    graphWidth Z p q=width Z:=by
  have p1:=stationary_turn_unique hz hp ep
  have q1:=stationary_turn_unique hz hq eq
  have P:(∫t in Ioo (0:ℝ) 1,p t)=∫t in Ioo (0:ℝ) 1,turnSlope Z t:=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioo p1
  have Q:(∫t in Ioo (0:ℝ) 1,q t)=∫t in Ioo (0:ℝ) 1,turnSlope Z t:=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioo q1
  unfold graphWidth width
  rw [P,Q];ring

#print axioms stationary_turn_unique
#print axioms stationary_width
end AdS4CFT3.WilsonThermal
