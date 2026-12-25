import AdS4CFT3.RenyiShapeBPS
import Mathlib.Analysis.Calculus.LHopital
/-! # Actual normalizable coefficient, fixed without numerical shooting
We prove the UV limit (V−1+u²/2)/u³ rather than defining β to be
the coefficient of an asserted expansion. -/
noncomputable section
namespace AdS4CFT3.Renyi.Shape
open Real Filter Set
open scoped Topology
def topUV(H u:ℝ):=V H u-1+u^2/2
def innerUV(H u:ℝ):=1-(1+m H*u)*V H u/D (m H) u
lemma D0(M:ℝ):D M 0=1:=by simp [D]
lemma DD0(M:ℝ):HasDerivAt (D M) 0 0:=by
  have u:=hasDerivAt_id' (0:ℝ)
  apply (((u.fun_pow 2).fun_mul (((u.const_mul M).const_add 1).fun_pow 2)).const_sub 1).congr_deriv;norm_num
lemma V0D {H:ℝ}(hH:1/2<H):HasDerivAt (V H) 0 0:=by
  have hp:0<H:=by linarith
  simpa [logU] using (VD hH le_rfl (one_div_pos.mpr hp))
lemma innerD0 {H:ℝ}(hH:1/2<H):HasDerivAt (innerUV H) (-(m H)) 0:=by
  have h:=((((((hasDerivAt_id' (0:ℝ)).const_mul (m H)).const_add 1).fun_mul (V0D hH)).fun_div (DD0 (m H)) (by simp [D0])).const_sub 1)
  apply h.congr_deriv;rw [D0,Vzero];ring
lemma beta_derivative {H:ℝ}(hH:1/2<H):
    Tendsto (fun u:ℝ=>innerUV H u/u) (𝓝[>] 0) (𝓝 (-m H)):=by
  have d:=(hasDerivAt_iff_tendsto_slope_left_right.mp (innerD0 hH)).2
  have e:_root_.slope (innerUV H) 0=(fun u=>innerUV H u/u):=by
    funext u;rw [_root_.slope_def_field,show innerUV H 0=0 by simp [innerUV,Vzero,D0]];simp
  rwa [e] at d
theorem normalizable {H:ℝ}(hH:1/2<H):
    Tendsto (fun u:ℝ=>(V H u-1+u^2/2)/u^3) (𝓝[>] 0) (𝓝 (-m H/3)):=by
  have hp:0<H:=by linarith
  have hs:∀ᶠ u:ℝ in 𝓝[>] 0,0<u ∧ u<1/H:=by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (one_div_pos.mpr hp))] with u hu h using ⟨hu,h⟩
  have d:∀ᶠ u:ℝ in 𝓝[>] 0,HasDerivAt (topUV H) (u*innerUV H u) u:=by
    filter_upwards [hs] with u hu
    apply (((VD hH hu.1.le hu.2).sub_const 1).fun_add (((hasDerivAt_id' u).fun_pow 2).div_const 2)).congr_deriv
    unfold innerUV logU;ring
  have d₂:∀ᶠ u:ℝ in 𝓝[>] 0,HasDerivAt (fun s:ℝ=>s^3) (3*u^2) u:=Eventually.of_forall (fun u=>by
    apply ((hasDerivAt_id' u).fun_pow 3).congr_deriv;ring)
  have ne:∀ᶠ u:ℝ in 𝓝[>] 0,(3*u^2)≠0:=hs.mono (fun _ h=>mul_ne_zero (by norm_num) (pow_ne_zero _ h.1.ne'))
  have c:ContinuousAt (topUV H) 0:=((V0D hH).continuousAt.sub continuousAt_const).add ((continuousAt_id.pow 2).div_const 2)
  have z:Tendsto (topUV H) (𝓝[>] 0) (𝓝 0):=by simpa [topUV,Vzero] using c.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have z₂:Tendsto (fun u:ℝ=>u^3) (𝓝[>] 0) (𝓝 0):=by
    have hh:Continuous (fun u:ℝ=>u^3):=by fun_prop
    simpa only [zero_pow (by norm_num:3≠0)] using (hh.continuousAt (x:=(0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have lim:Tendsto (fun u:ℝ=>(u*innerUV H u)/(3*u^2)) (𝓝[>] 0) (𝓝 (-m H/3)):=by
    apply ((beta_derivative hH).div_const 3).congr';filter_upwards [hs] with u hu
    field_simp [hu.1.ne'] <;> ring
  exact HasDerivAt.lhopital_zero_nhdsGT d d₂ ne z z₂ lim
theorem boundary {H:ℝ}(hH:1/2<H):
    Tendsto (fun r:ℝ=>r^3*(radial H r-1+1/(2*r^2))) atTop (𝓝 (-m H/3)):=by
  have hi:Tendsto (fun r:ℝ=>1/r) atTop (𝓝[>] 0):=by simpa [one_div] using (tendsto_inv_atTop_nhdsGT_zero (𝕜:=ℝ))
  apply ((normalizable hH).comp hi).congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  dsimp [Function.comp_def,radial];field_simp [hr.ne'] <;> ring
end AdS4CFT3.Renyi.Shape
