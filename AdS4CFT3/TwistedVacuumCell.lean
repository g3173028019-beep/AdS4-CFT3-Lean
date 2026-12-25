import AdS4CFT3.TwistedVacuumStencil
/-! # Sharp, configuration-independent radial cell lower bound
The bound holds for any finite labelled cloud in an interval, including
repeated positions. Its limiting coefficient is the exact angular kernel
mass, with one uniform, explicit truncation error. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Real Finset MeasureTheory Set Filter
open scoped Topology
theorem cell_certificate {ι:Type*}(J:Finset ι)(x:ι→ℝ){u W T a:ℝ}(w0:0≤W)(t0:0<T)(ha:angle a)(cell:∀i∈J,x i∈Icc u (u+W)):
    (J.card:ℝ)^2/(W+T)*(2*pairMass a-tailErr T)≤∑i∈J,∑j∈J,potential |x i-x j| a:=by
  let C:ℝ:=(J.card:ℝ)^2/(W+T)
  let O:=fun t i j=>overlap t |x i-x j|
  have pwt:0<W+T:=by linarith
  have cp:0≤C:=div_nonneg (sq_nonneg _) pwt.le
  have cv(i j):Continuous (fun t=>O t i j*pureK t a):=by
    apply Continuous.mul _ (pure_cont ha);unfold O overlap;fun_prop
  have L:Continuous (fun t:ℝ=>C*(t^2*pureK t a)):=continuous_const.mul ((continuous_id.pow 2).mul (pure_cont ha))
  have R:Continuous (fun t:ℝ=>∑i∈J,∑j∈J,O t i j*pureK t a):=by fun_prop (disch:=exact cv _ _)
  have cmp(t:ℝ)(ht:t∈Ioo 0 T):C*(t^2*pureK t a)≤∑i∈J,∑j∈J,O t i j*pureK t a:=by
    have b:=window_cell_bound J x w0 ht.1 cell
    have nn:0≤∑i∈J,∑j∈J,O t i j:=sum_nonneg fun i _=>sum_nonneg fun j _=>le_max_right _ _
    have ub:(W+t)*(∑i∈J,∑j∈J,O t i j)≤(W+T)*(∑i∈J,∑j∈J,O t i j):=by gcongr;exact ht.2.le
    have p:C*t^2≤∑i∈J,∑j∈J,O t i j:=by
      unfold C;rw [div_mul_eq_mul_div,div_le_iff₀ pwt,mul_comm _ (W+T)]
      nlinarith [b.trans ub]
    simp only [←sum_mul];rw [←mul_assoc];exact mul_le_mul_of_nonneg_right p (pure_pos t ha).le
  have I:=intervalIntegral.integral_mono_on_of_le_Ioo (μ:=volume) t0.le (L.intervalIntegrable 0 T) (R.intervalIntegrable 0 T) cmp
  have row(i):Continuous (fun t:ℝ=>∑j∈J,O t i j*pureK t a):=continuous_finsetSum _ (fun j _=>cv i j)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum (fun i _=>(row i).intervalIntegrable 0 T)] at I
  simp_rw [intervalIntegral.integral_finsetSum (fun j _=>(cv _ j).intervalIntegrable 0 T)] at I
  have P:=sum_le_sum (s:=J) (fun i _=>sum_le_sum (s:=J) (fun j _=>curvature_kernel_lower (abs_nonneg (x i-x j)) t0.le ha))
  exact (mul_le_mul_of_nonneg_left (truncated_mass_lower t0.le ha) cp).trans (I.trans P)
#print axioms cell_certificate
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy

