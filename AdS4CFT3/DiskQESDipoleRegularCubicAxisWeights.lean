import AdS4CFT3.DiskQESDipoleRegularCubicSource
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Finite exceptional dipole weights for the true regular cubic forcing

The reduction-of-order singular dipole companion grows as
1/(2 sqrt(1-t²)); its exact product with the regular square
root nevertheless tends to 1/2, since x log x→0. The stronger
first harmonic cubic cancellation at n=1 then gives finite
both-branch products even in this exceptional mode. The generated
third harmonic uses the ordinary n=3 Green kernel.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Dipole
open Harmonic

theorem dipole_axis_gap_log_zero :
    Tendsto (fun t:ℝ=>(1-t^2)*(log (1+t)-log (1-t))) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have X:Tendsto (fun t:ℝ=>t) (𝓝[<] (1:ℝ)) (𝓝 1):=tendsto_id.mono_left nhdsWithin_le_nhds
  have X1:Tendsto (fun _ :ℝ=>(1:ℝ)) (𝓝[<] (1:ℝ)) (𝓝 1):=tendsto_const_nhds
  have A:Tendsto (fun t:ℝ=>1-t) (𝓝[<] (1:ℝ)) (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using X1.sub X
    · filter_upwards [self_mem_nhdsWithin] with t (T:t<1)
      exact sub_pos.mpr T
  have B:=tendsto_log_mul_rpow_nhdsGT_zero (r:=1) zero_lt_one
  have C:=B.comp A
  simp only [Function.comp_def,rpow_one] at C
  have D:=X1.add X
  have E:=D.mul C
  rw [mul_zero] at E
  have G:(Tendsto (fun t:ℝ=>(1-t^2)*log (1-t)) (𝓝[<] (1:ℝ)) (𝓝 0)):=by
    apply E.congr;intro t;ring
  have P:ContinuousAt (fun t:ℝ=>log (1+t)) 1:=by fun_prop (disch:=norm_num)
  have Q:ContinuousAt (fun t:ℝ=>1-t^2) 1:=by fun_prop
  have R: Tendsto (fun t:ℝ=>(1-t^2)*log (1+t)) (𝓝[<] (1:ℝ)) (𝓝 0):=by
    have L:=Q.continuousWithinAt.tendsto (s:=Iio (1:ℝ))
    have M:=P.continuousWithinAt.tendsto (s:=Iio (1:ℝ))
    norm_num at L
    have H:=L.mul M
    rw [zero_mul] at H
    exact H
  have H:=R.sub G;rw [sub_zero] at H
  apply H.congr;intro t;ring

theorem dipole_rim_axis_product {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    rimMode t*axisMode t=t/2-(1-t^2)*(log (1+t)-log (1-t))/4 := by
  have E:=axis_square ⟨T.1.le,T.2⟩
  unfold rimMode seed
  rw [show axisMode t * (t / (2 * (1 - t ^ 2)) - (log (1+t)-log (1-t))/4) * axisMode t =
    (axisMode t)^2 * (t / (2 * (1 - t ^ 2)) - (log (1+t)-log (1-t))/4) by ring,E]
  field_simp [(gap_positive ⟨T.1.le,T.2⟩).ne'] <;>ring

theorem dipole_rim_axis_product_limit :
    Tendsto (fun t=>rimMode t*axisMode t) (𝓝[<] (1:ℝ)) (𝓝 (1/2)) := by
  have X:Tendsto (fun t:ℝ=>t) (𝓝[<] (1:ℝ)) (𝓝 1):=tendsto_id.mono_left nhdsWithin_le_nhds
  have H:=(X.div_const 2).sub (dipole_axis_gap_log_zero.div_const 4)
  norm_num at H
  apply H.congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t T
  exact (dipole_rim_axis_product T).symm

theorem dipole_first_rim_weight_axis_limit (c : ℝ):
    Tendsto (fun t=>rimMode t*sourceOne 1 (fun x=>c*axisMode x) (fun x=>c*axisSlope x) t)
      (𝓝[<] (1:ℝ)) (𝓝 (c^3/2)) := by
  have F:ContinuousAt (fun t:ℝ=>c^3/4*(3*t^2+1)/t^2) 1:=by fun_prop (disch:=norm_num)
  have K:=F.continuousWithinAt.tendsto (s:=Iio (1:ℝ))
  have E:c^3/4*(3*(1:ℝ)^2+1)/1^2=c^3:=by norm_num
  rw [E] at K
  have H:=K.mul dipole_rim_axis_product_limit
  rw [mul_one_div] at H
  apply H.congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t T
  rw [dipole_first_source_exact T c];ring

theorem dipole_first_regular_weight_axis_limit (c : ℝ):
    Tendsto (fun t=>axisMode t*sourceOne 1 (fun x=>c*axisMode x) (fun x=>c*axisSlope x) t)
      (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have F:ContinuousAt (fun t:ℝ=>c^3/4*(3*t^2+1)/t^2*(1-t^2)) 1:=by fun_prop (disch:=norm_num)
  have H:=F.continuousWithinAt.tendsto (s:=Iio (1:ℝ));norm_num at H
  apply H.congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t T
  rw [dipole_first_source_exact T c,←axis_square ⟨T.1.le,T.2⟩]
  ring

#print axioms dipole_first_rim_weight_axis_limit
#print axioms dipole_first_regular_weight_axis_limit
end AdS4CFT3.DiskQES.Dipole
