import AdS4CFT3.HydroElectricRNDyonicGrandChart
/-!
# Fixed-T, fixed-μ susceptibility of the dyonic plasma

The horizon shifts when the external magnetic induction is varied.
An exact finite chord equation controls this shift, establishes
continuity, and gives the differential magnetization of the actual
grand-canonical horizon, without assuming an implicit response slope.
-/
noncomputable section
set_option maxHeartbeats 325000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium

theorem magnetic_chord {t:ℝ} (tp:0<t) (μ b y:ℝ):
    let h:=horizon t μ b;let g:=horizon t μ y
    g-h=(y^2-b^2)/(4*g^3*chord μ b h g):=by
  obtain ⟨hp,H⟩:=horizon_spec tp μ b;obtain ⟨gp,G⟩:=horizon_spec tp μ y
  let h:=horizon t μ b;let g:=horizon t μ y
  have C:=exact_chord hp gp μ μ b y;rw [H,G,sub_self,sub_self,zero_div,sub_zero,mul_zero] at C
  have c:0<chord μ b h g:=lt_of_lt_of_le (by norm_num) (chord_bound hp gp μ b)
  change g-h=_
  apply (eq_div_iff (mul_ne_zero (by positivity : 4*g^3≠0) c.ne')).mpr
  dsimp [g,h];field_simp [gp.ne'] at C;linear_combination (norm:=ring) -C

theorem horizon_magnetic_cont {t:ℝ} (tp:0<t) (μ b:ℝ):ContinuousAt (horizon t μ) b:=by
  let h:=horizon t μ b;let l:=floorH t
  have lp:0<l:=floor_positive tp
  rw [Metric.continuousAt_iff];intro ε ep
  have v:ContinuousAt (fun y:ℝ=>|y^2-b^2|/(12*l^3)) b:=((continuousAt_id.pow 2).sub_const (b^2)).abs.div_const _
  have sm:∀ᶠ y in 𝓝 b,|y^2-b^2|/(12*l^3)<ε:=v.tendsto.eventually_lt_const (by simpa using ep)
  apply Metric.eventually_nhds_iff.mp (sm.mono ?_)
  intro y hy;let g:=horizon t μ y
  have hp:0<h:=(horizon_spec tp μ b).1;have gp:0<g:=(horizon_spec tp μ y).1
  have cb:3≤chord μ b h g:=chord_bound hp gp μ b
  have fb:l≤g:=lower_radius tp μ y
  have d:12*l^3≤4*g^3*chord μ b h g:=by
    calc 12*l^3=4*l^3*3:=by ring
         _≤4*g^3*chord μ b h g:=by gcongr
  rw [Real.dist_eq,magnetic_chord tp,abs_div,abs_of_pos (show 0<4*g^3*chord μ b h g by positivity [lt_of_lt_of_le (by norm_num : (0:ℝ)<3) cb])]
  exact lt_of_le_of_lt (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity : 0<12*l^3) d) hy

theorem horizon_magnetic_deriv {t:ℝ} (tp:0<t) (μ b:ℝ):
    let h:=horizon t μ b
    HasDerivAt (horizon t μ) (b/(2*h^3*slope μ b h)) b:=by
  let h:=horizon t μ b;have hp:0<h:=(horizon_spec tp μ b).1
  have co:=horizon_magnetic_cont tp μ b
  let c:=fun y:ℝ=>chord μ b h (horizon t μ y)
  have cc:ContinuousAt c b:=by unfold c chord;fun_prop (disch:=first | assumption | positivity)
  have cn:0<c b:=lt_of_lt_of_le (by norm_num) (chord_bound hp hp μ b)
  let R:=fun y:ℝ=>(y+b)/(4*(horizon t μ y)^3*c y)
  have C:ContinuousAt R b:=(continuousAt_id.add_const b).div ((continuousAt_const.mul (co.pow 3)).mul cc) (by positivity)
  rw [hasDerivAt_iff_tendsto_slope]
  have lim:=C.tendsto.mono_left (nhdsWithin_le_nhds (s:={(b:ℝ)}ᶜ))
  have v:R b=b/(2*h^3*slope μ b h):=by unfold R c;rw [tangent_chord hp];ring
  rw [v] at lim;apply lim.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  have yn:y≠b:=hy
  rw [slope_def_field,magnetic_chord tp];unfold R c
  have gp:0<horizon t μ y:=(horizon_spec tp μ y).1
  have ch:0<chord μ b h (horizon t μ y):=lt_of_lt_of_le (by norm_num) (chord_bound hp gp μ b)
  dsimp [h] at ch ⊢;field_simp [gp.ne',ch.ne',sub_ne_zero.mpr yn] <;>ring

def magneticSusceptibility (h μ b:ℝ):ℝ:= -(12*h^4+μ^2*h^2+b^2)/(h*(12*h^4+μ^2*h^2+3*b^2))

theorem strictly_diamagnetic {t:ℝ} (tp:0<t) (μ b:ℝ):
    let h:=horizon t μ b
    HasDerivAt (fun y=>magnetization (horizon t μ y) y) (magneticSusceptibility h μ b) b ∧
      magneticSusceptibility h μ b<0:=by
  let h:=horizon t μ b;have hp:0<h:=(horizon_spec tp μ b).1
  have d:=horizon_magnetic_deriv tp μ b
  have den:0<12*h^4+μ^2*h^2+3*b^2:=by positivity
  have s:0<slope μ b h:=lt_of_lt_of_le (by norm_num) (slope_lower hp μ b)
  refine ⟨(((hasDerivAt_id' b).neg).fun_div d hp.ne').congr_deriv ?_,?_⟩
  · change (-(1:ℝ)*h- -b*(b/(2*h^3*slope μ b h)))/h^2=magneticSusceptibility h μ b
    unfold magneticSusceptibility;field_simp [hp.ne',s.ne',den.ne'];unfold slope;field_simp [hp.ne'] <;>ring
  · change magneticSusceptibility h μ b<0;unfold magneticSusceptibility;exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (mul_pos hp den)

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium
