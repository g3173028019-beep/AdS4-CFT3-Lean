import AdS4CFT3.HydroElectricRNDyonicGrandChart
import AdS4CFT3.HydroElectricRNDyonicEnergyDiffusivity
/-!
# Electric and thermal susceptibilities of the actual grand-canonical horizon

Magnetic susceptibility alone does not determine the coupled fluid
spectrum. At fixed magnetic field the true hot horizon is solved from
the boundary sources T,μ; both partial derivatives and the associated
charge-energy Jacobian are obtained from that solution.
-/
noncomputable section
set_option maxHeartbeats 330000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium
namespace GrandResponse

def ht (h μ b:ℝ):ℝ:=4*Real.pi/slope μ b h
def hm (h μ b:ℝ):ℝ:=μ/(2*h*slope μ b h)

theorem strict_chart {h:ℝ} (hp:0<h) (μ b:ℝ):
    HasStrictDerivAt (chart μ b) (slope μ b h/(4*Real.pi)) h:=by
  have H:HasStrictDerivAt (fun y:ℝ=>y) 1 h:=hasStrictDerivAt_id h
  apply ((((H.const_mul (3:ℝ)).fun_sub ((hasStrictDerivAt_const h (μ^2)).fun_div (H.const_mul 4) (by positivity))).fun_sub
    ((hasStrictDerivAt_const h (b^2)).fun_div ((H.fun_pow 3).const_mul 4) (by positivity))).div_const (4*Real.pi)).congr_deriv
  unfold slope;field_simp [hp.ne',Real.pi_ne_zero] <;>ring

theorem thermal_radius {t:ℝ} (tp:0<t) (μ b:ℝ):
    HasDerivAt (fun y=>horizon y μ b) (ht (horizon t μ b) μ b) t:=by
  let h:=horizon t μ b;let f:=chart μ b;let d:=slope μ b h/(4*Real.pi)
  obtain ⟨hp,H⟩:=horizon_spec tp μ b
  have C:HasStrictDerivAt f d h:=strict_chart hp μ b
  have c:0<slope μ b h:=lt_of_lt_of_le (by norm_num) (slope_lower hp μ b)
  have z:d≠0:=(div_pos c (by positivity)).ne'
  let g:=C.localInverse f d h z
  have D:HasDerivAt g d⁻¹ (f h):=(C.to_localInverse z).hasDerivAt
  have x:g (f h)=h:=(C.eventually_left_inverse z).self_of_nhds
  have F:f h=t:=H
  rw [F] at D x
  have ri:∀ᶠ y in 𝓝 t,f (g y)=y:=F ▸ C.eventually_right_inverse z
  have gp:0<g t:=x ▸ hp
  apply (D.congr_of_eventuallyEq ?_).congr_deriv
  · dsimp only [d,ht,h];rw [inv_div]
  · filter_upwards [ri,D.continuousAt.tendsto.eventually_const_lt gp,Ioi_mem_nhds tp] with y inv pos hot
    have hy:=horizon_spec hot μ b
    exact (chart_monotone μ b).injOn hy.1 pos (hy.2.trans inv.symm)

theorem chemical_chord {t:ℝ} (tp:0<t) (μ b y:ℝ):
    let h:=horizon t μ b;let g:=horizon t y b
    g-h=(y^2-μ^2)/(4*g*chord μ b h g):=by
  obtain ⟨hp,H⟩:=horizon_spec tp μ b;obtain ⟨gp,G⟩:=horizon_spec tp y b
  let h:=horizon t μ b;let g:=horizon t y b
  have C:=exact_chord hp gp μ y b b;rw [H,G,sub_self,sub_self,zero_div,sub_zero,mul_zero] at C
  have c:0<chord μ b h g:=lt_of_lt_of_le (by norm_num) (chord_bound hp gp μ b)
  change g-h=_
  apply (eq_div_iff (mul_ne_zero (by positivity : 4*g≠0) c.ne')).mpr
  dsimp [g,h];field_simp [gp.ne'] at C;linear_combination (norm:=ring) -C

theorem chemical_radius {t:ℝ} (tp:0<t) (μ b:ℝ):
    HasDerivAt (fun y=>horizon t y b) (hm (horizon t μ b) μ b) μ:=by
  let g:=fun y=>horizon t y b;let h:=g μ;let l:=floorH t
  have hp:0<h:=(horizon_spec tp μ b).1;have lp:0<l:=floor_positive tp
  have co:ContinuousAt g μ:=by
    rw [Metric.continuousAt_iff];intro ε ep
    have v:ContinuousAt (fun y:ℝ=>|y^2-μ^2|/(12*l)) μ:=((continuousAt_id.pow 2).sub_const (μ^2)).abs.div_const _
    have sm:∀ᶠ y in 𝓝 μ,|y^2-μ^2|/(12*l)<ε:=v.tendsto.eventually_lt_const (by simpa using ep)
    apply Metric.eventually_nhds_iff.mp (sm.mono ?_)
    intro y hy
    have gp:0<g y:=(horizon_spec tp y b).1
    have cb:3≤chord μ b h (g y):=chord_bound hp gp μ b
    have fb:l≤g y:=lower_radius tp y b
    have bound:12*l≤4*g y*chord μ b h (g y):=by calc
      12*l=4*l*3:=by ring
      _≤4*g y*chord μ b h (g y):=by gcongr
    rw [Real.dist_eq,chemical_chord tp,abs_div,abs_of_pos (show 0<4*g y*chord μ b h (g y) by
      positivity [lt_of_lt_of_le (by norm_num : (0:ℝ)<3) cb])]
    exact (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity : 0<12*l) bound).trans_lt hy
  let c:=fun y=>chord μ b h (g y)
  have cc:ContinuousAt c μ:=by unfold c chord;fun_prop (disch:=first | exact hp.ne' | positivity)
  have cn:0<c μ:=lt_of_lt_of_le (by norm_num) (chord_bound hp hp μ b)
  let R:=fun y:ℝ=>(y+μ)/(4*g y*c y)
  have C:ContinuousAt R μ:=(continuousAt_id.add_const μ).div ((continuousAt_const.mul co).mul cc) (by positivity)
  have v:R μ=hm h μ b:=by unfold R c hm;rw [tangent_chord hp];ring
  rw [hasDerivAt_iff_tendsto_slope]
  have lim:=C.tendsto.mono_left (nhdsWithin_le_nhds (s:={(μ:ℝ)}ᶜ))
  rw [v] at lim;apply lim.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  have yn:y≠μ:=hy
  rw [slope_def_field,chemical_chord tp];unfold R c
  have gp:0<g y:=(horizon_spec tp y b).1
  have ch:0<chord μ b h (g y):=lt_of_lt_of_le (by norm_num) (chord_bound hp gp μ b)
  dsimp only [g,h] at ch gp ⊢;field_simp [gp.ne',ch.ne',sub_ne_zero.mpr yn] <;>ring

def density (t μ b:ℝ):ℝ:=μ*horizon t μ b
def grandEnergy (t μ b:ℝ):ℝ:=energy (horizon t μ b) (density t μ b) b
def nt (h μ b:ℝ):ℝ:=μ*ht h μ b
def chi (h μ b:ℝ):ℝ:=h+μ*hm h μ b
def et (h t μ b:ℝ):ℝ:=t*(8*Real.pi*h*ht h μ b)+μ*nt h μ b
def em (h t μ b:ℝ):ℝ:=t*(8*Real.pi*h*hm h μ b)+μ*chi h μ b

theorem actual_partials {t:ℝ} (tp:0<t) (μ b:ℝ):
    let h:=horizon t μ b
    HasDerivAt (fun y=>density y μ b) (nt h μ b) t ∧
    HasDerivAt (fun y=>density t y b) (chi h μ b) μ ∧
    HasDerivAt (fun y=>grandEnergy y μ b) (et h t μ b) t ∧
    HasDerivAt (fun y=>grandEnergy t y b) (em h t μ b) μ:=by
  let h:=horizon t μ b
  have H:=horizon_spec tp μ b
  have c:=chart_matches H.1 μ b
  have temp:temperature h (μ*h) b=t:=c.1.symm.trans H.2
  have T:=thermal_radius tp μ b;have M:=chemical_radius tp μ b
  have N:HasDerivAt (fun y=>density y μ b) (nt h μ b) t:=T.const_mul μ
  have K:HasDerivAt (fun y=>density t y b) (chi h μ b) μ:=((hasDerivAt_id' μ).fun_mul M).congr_deriv (by unfold chi;ring)
  dsimp only;refine ⟨N,K,?_,?_⟩
  · have e:=dyonic_first_law T N (hasDerivAt_const t b) H.1
    apply e.congr_deriv;change temperature h (μ*h) b*_+chemical h (μ*h)*_-_ *0=_
    rw [temp,c.2];unfold et;ring
  · have e:=dyonic_first_law M K (hasDerivAt_const μ b) H.1
    apply e.congr_deriv;change temperature h (μ*h) b*_+chemical h (μ*h)*_-_ *0=_
    rw [temp,c.2];unfold em;ring

theorem source_values {t:ℝ} (tp:0<t) (μ b:ℝ):
    temperature (horizon t μ b) (density t μ b) b=t ∧ chemical (horizon t μ b) (density t μ b)=μ:=by
  obtain ⟨hp,H⟩:=horizon_spec tp μ b
  have v:=chart_matches hp μ b
  exact ⟨v.1.symm.trans H,v.2⟩

/-- The pressure entering the force equation is the Gibbs pressure, not
the mechanical Brown–York stress; these differ by MB already at rest. -/
theorem actual_pressure_gradient {t:ℝ} (tp:0<t) (μ b:ℝ):
    let p:=fun T M=>pressure (horizon T M b) (density T M b) b
    HasDerivAt (fun y=>p y μ) (entropy (horizon t μ b)) t ∧
    HasDerivAt (p t) (density t μ b) μ:=by
  have S:=actual_partials tp μ b;dsimp only at S
  have A:=gibbs_duhem (thermal_radius tp μ b) S.1 (hasDerivAt_const t b) (horizon_spec tp μ b).1
  have B:=gibbs_duhem (chemical_radius tp μ b) S.2.1 (hasDerivAt_const μ b) (horizon_spec tp μ b).1
  let T:=fun y=>temperature (horizon y μ b) (density y μ b) b
  let M:=fun y=>chemical (horizon y μ b) (density y μ b)
  have et:T=ᶠ[𝓝 t] id:=by filter_upwards [Ioi_mem_nhds tp] with y hy using (source_values hy μ b).1
  have em:M=ᶠ[𝓝 t] (fun _=>μ):=by filter_upwards [Ioi_mem_nhds tp] with y hy using (source_values hy μ b).2
  have ft:(fun y=>temperature (horizon t y b) (density t y b) b)=fun _=>t:=funext fun y=>(source_values tp y b).1
  have fm:(fun y=>chemical (horizon t y b) (density t y b))=id:=funext fun y=>(source_values tp y b).2
  dsimp only;constructor
  · apply A.congr_deriv
    change _*deriv T t+_*deriv M t+_*0=_
    rw [et.deriv_eq,em.deriv_eq,deriv_id,deriv_const];ring
  · apply B.congr_deriv
    change _*deriv (fun y=>temperature (horizon t y b) (density t y b) b) μ+
      _*deriv (fun y=>chemical (horizon t y b) (density t y b)) μ+_*0=_
    rw [ft,fm,deriv_id,deriv_const];ring

theorem positive_chi {h:ℝ} (hp:0<h) (μ b:ℝ):0<chi h μ b:=by
  have sp:0<slope μ b h:=lt_of_lt_of_le (by norm_num) (slope_lower hp μ b)
  unfold chi hm;rw [←mul_div_assoc];exact add_pos_of_pos_of_nonneg hp (div_nonneg (mul_self_nonneg _) (by positivity))

theorem jacobian {h:ℝ} (hp:0<h) (t μ b:ℝ):
    et h t μ b*chi h μ b-em h t μ b*nt h μ b=
      8*Real.pi*h^2*t*ht h μ b:=by unfold et em nt chi;ring

theorem canonical_jacobian {h:ℝ} (hp:0<h) (μ b:ℝ):
    let t:=temperature h (μ*h) b
    (et h t μ b*chi h μ b-em h t μ b*nt h μ b)/chi h μ b=Caloric.capacity h (μ*h) b:=by
  have sp:0<slope μ b h:=lt_of_lt_of_le (by norm_num) (slope_lower hp μ b)
  have cp:0<chi h μ b:=positive_chi hp μ b
  have Tp:=Caloric.positive_tempSlope hp (μ*h) b
  dsimp only;rw [jacobian hp];unfold Caloric.capacity
  field_simp [cp.ne',Tp.ne'];unfold ht chi hm
  field_simp [hp.ne',sp.ne'];unfold slope Caloric.tempSlope Caloric.a
  field_simp [hp.ne',Real.pi_ne_zero] <;>ring

end GrandResponse
end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium
