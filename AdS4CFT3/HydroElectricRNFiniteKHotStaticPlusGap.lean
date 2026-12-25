import AdS4CFT3.HydroElectricRNFiniteKHotPolynomialActualGap
import AdS4CFT3.HydroElectricRNFiniteKHotPolarSoundScaling
/-!
# Genuine static longitudinal positive master threshold
At exactly s=0, the charged polynomial Wronskian gives
G₊−c₊/K=−I/(U/K), so this difference has the nonzero
limit −c₀/2. The exact static Darboux equation can then
be divided by its nonzero factors. The true K²P₊ limit
is −2c₀, obtained directly from static bulk fields rather
than exchanging static and dynamic limits.
-/
noncomputable section
set_option maxHeartbeats 190000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
open HotDarboux Polar

theorem actual_hot_static_positive_gap {ι:Type*} {l:Filter ι} {a:ℝ}
    (ha:0<a) (hot:a<3) {K:ι→ℝ} (Kpos:∀i,0<K i) (KL:Tendsto K l (𝓝 0)):
    Tendsto (fun i=>positiveGap a (K i) ha.le hot 0) l (𝓝 (-(c0 a:ℂ)/2)):=by
  have Z:∀ᶠ _i:ι in l,(0:ℂ)∈closedRight:=Eventually.of_forall (fun _=>by simp [closedRight])
  have R:Tendsto (fun i=>(0:ℂ)/(K i:ℂ)) l (𝓝 0):=by
    simp only [zero_div]
    exact tendsto_const_nhds
  obtain ⟨I,B,U⟩:=positive_gap_moments_limit ha hot Kpos KL
    (show Tendsto (fun _:ι=>(0:ℂ)) l (𝓝 0) from tendsto_const_nhds) Z R
  have dn:(shearD a:ℂ)≠0:=ofReal_ne_zero.mpr (shearD_pos ha.le).ne'
  have T:=I.neg.div U dn
  have C:(c0 a:ℂ)≠0:=ofReal_ne_zero.mpr (by unfold c0;linarith)
  have E:-(1/2:ℂ)/(shearD a:ℂ)= -(c0 a:ℂ)/2:=by
    unfold shearD
    push_cast
    field_simp [C] <;>ring
  rw [E] at T
  apply T.congr'
  exact Eventually.of_forall (fun i=>by
    have H:=actual_positive_gap_Wronskian ha hot (Kpos i)
      (show (0:ℂ)∈closedRight from by simp [closedRight])
    change -(positiveMoment0 a (K i) ha.le hot 0)/
      (sourceCurve a (K i) (rootP a (K i)) ha.le hot 0/(K i:ℂ))=_
    simpa only [zero_div,zero_mul,add_zero] using H.symm)

lemma static_plus_scaled_exact {k p b H P:ℂ} (k0:k≠0) (p0:p≠0) (h0:H≠0)
    (B:2*p*b=k^2) (E:b*H*P=b-H):
    k^2*P=k^2/H-2*p:=by
  have bb:b≠0:=by intro H;rw [H,mul_zero] at B;exact (pow_ne_zero 2 k0) B.symm
  have T:2*p*(b*H*P)=2*p*(b-H):=congrArg (fun x=>2*p*x) E
  field_simp [h0]
  linear_combination (norm:=ring) T-(H*P-1)*B

theorem actual_hot_static_positive_polar_limit {ι:Type*} {l:Filter ι} {a:ℝ}
    (ha:0<a) (hot:a<3) {K:ι→ℝ} (Kpos:∀i,0<K i) (KL:Tendsto K l (𝓝 0)):
    Tendsto (fun i=>(K i:ℂ)^2*trueHotPolarPlusTrace a (K i) ha.le hot (Kpos i) 0)
      l (𝓝 (-2*(c0 a:ℂ))) :=by
  let p:=fun i=>(rootP a (K i):ℂ)
  let H:=fun i=>positiveGap a (K i) ha.le hot 0
  let P:=fun i=>trueHotPolarPlusTrace a (K i) ha.le hot (Kpos i) 0
  have G:Tendsto H l (𝓝 (-(c0 a:ℂ)/2)):=actual_hot_static_positive_gap ha hot Kpos KL
  have C:(c0 a:ℂ)≠0:=ofReal_ne_zero.mpr (by unfold c0;linarith)
  have hn:-(c0 a:ℂ)/2≠0:=div_ne_zero (neg_ne_zero.mpr C) (by norm_num)
  have KC:Tendsto (fun i=>(K i:ℂ)) l (𝓝 0):=by
    simpa only [Function.comp_def,ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp KL
  have PL:Tendsto p l (𝓝 (c0 a:ℂ)):=by
    have T:Tendsto (fun i=>rootP a (K i)) l (𝓝 (rootP a 0)):=((rootP_cont a).tendsto 0).comp KL
    rw [rootP_zero ha.le] at T
    exact (Complex.continuous_ofReal.tendsto _).comp T
  have T:=((KC.pow 2).div G hn).sub (PL.const_mul 2)
  simp only [zero_pow (by norm_num:2≠0),zero_div,zero_sub,Pi.div_apply] at T
  have E:-(2*(c0 a:ℂ))= -2*(c0 a:ℂ):=by ring
  rw [E] at T
  apply T.congr'
  filter_upwards [G.eventually_ne hn] with i Ni
  have k0:(K i:ℂ)≠0:=ofReal_ne_zero.mpr (Kpos i).ne'
  have pp:0<rootP a (K i):=lt_of_lt_of_le (by unfold c0;linarith) (roots_order ha.le (Kpos i).le).2.1
  have pn:p i≠0:=ofReal_ne_zero.mpr pp.ne'
  have Bi:2*p i*(b (K i) (rootP a (K i)):ℂ)=(K i:ℂ)^2:=by
    change 2*(rootP a (K i):ℂ)*(b (K i) (rootP a (K i)):ℂ)=(K i:ℂ)^2
    exact_mod_cast b_identity (K:=K i) pp.ne' 
  have D:=true_hot_plus_trace_identity ha hot (Kpos i)
    (show (0:ℂ)∈closedRight from by simp [closedRight])
  let g:=greenCurve a (K i) (rootP a (K i)) ha.le hot 0
  let b0:ℂ:=(b (K i) (rootP a (K i)):ℂ)
  have E:(b0*g-(K i:ℂ)/2-0^2)*P i=b0+p i/(K i:ℂ)-g:=by
    push_cast at D
    exact D
  have Eq:b0*H i*P i=b0-H i:=by
    change b0*(g-p i/(K i:ℂ))*P i=b0-(g-p i/(K i:ℂ))
    have F:b0*p i/(K i:ℂ)=(K i:ℂ)/2:=by
      field_simp [k0]
      linear_combination Bi
    rw [mul_sub,←mul_div_assoc,F]
    simp only [zero_pow (by norm_num:2≠0),sub_zero] at E
    linear_combination (norm:=ring) E
  exact (static_plus_scaled_exact k0 pn Ni Bi Eq).symm

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
