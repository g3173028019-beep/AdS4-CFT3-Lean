import AdS4CFT3.HydroElectricRNFluidGravityTensor
import AdS4CFT3.PlanarPhase
import Mathlib.Analysis.Analytic.Constructions
/-!
# Regular integral operator for the time-dependent RN shear tensor

Use u=r_h/r and ℓ=λ/r_h. The source-normalized ingoing derivative is written
Y'=ℓ+u²V: the subtraction removes both the UV singularity in radial
momentum and the apparent horizon singularity. The resulting operator on
continuous complex profiles has no frequency-dependent singular coefficients.
-/
noncomputable section
set_option maxHeartbeats 360000
open Real Complex Filter Set MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Relax.Kernel
abbrev X:=DC.Space

def inner (V:X) (s:ℝ):ℂ := ∫t in (0:ℝ)..1,((t^2:ℝ):ℂ)*DC.lift V (s*t)
def diff (V:X) (s:ℝ):ℂ := inner V s-DC.lift V s
def outer (V:X) (u:ℝ):ℂ := ∫t in (0:ℝ)..1,diff V (u+(1-u)*t)

theorem inner_cont (V:X):Continuous (inner V) := by
  have c:Continuous (fun x:ℝ×ℝ=>((x.2^2:ℝ):ℂ)*DC.lift V (x.1*x.2)):=by
    apply Continuous.mul (by fun_prop);exact (DC.liftC V).comp (continuous_fst.mul continuous_snd)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ:=volume) (f:=fun s:ℝ=>fun t:ℝ=>((t^2:ℝ):ℂ)*DC.lift V (s*t)) c 0 1

theorem diff_cont (V:X):Continuous (diff V):=(inner_cont V).sub (DC.liftC V)

theorem outer_cont (V:X):Continuous (outer V) := by
  have c:Continuous (fun x:ℝ×ℝ=>diff V (x.1+(1-x.1)*x.2)):=(diff_cont V).comp (by fun_prop)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ:=volume) (f:=fun u:ℝ=>fun t:ℝ=>diff V (u+(1-u)*t)) c 0 1

theorem inner_bound (V:X) (s:ℝ):‖inner V s‖≤‖V‖ := by
  have B:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=1)
    (f:=fun t:ℝ=>((t^2:ℝ):ℂ)*DC.lift V (s*t)) (C:=‖V‖) (fun t ht=>by
      rw [uIoc_of_le zero_le_one] at ht
      have p:t^2≤1:=by nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) (show 0≤1+t by linarith only [ht.1])]
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
      exact (mul_le_mul_of_nonneg_right p (norm_nonneg _)).trans (by simpa using DC.lift_bound V (s*t)))
  simpa only [inner,sub_zero,abs_one,mul_one] using B

theorem diff_bound (V:X) (s:ℝ):‖diff V s‖≤2*‖V‖ :=
  (norm_sub_le ..).trans (by linarith only [inner_bound V s,DC.lift_bound V s])

theorem outer_bound (V:X) (u:ℝ):‖outer V u‖≤2*‖V‖ := by
  have B:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=1)
    (f:=fun t:ℝ=>diff V (u+(1-u)*t)) (C:=2*‖V‖) (fun t _=>diff_bound V _)
  simpa only [outer,sub_zero,abs_one,mul_one] using B

theorem inner_integrable (V:X) (s:ℝ) :
    IntervalIntegrable (fun t:ℝ=>((t^2:ℝ):ℂ)*DC.lift V (s*t)) volume 0 1 :=
  ((show Continuous (fun t:ℝ=>((t^2:ℝ):ℂ)) by fun_prop).mul ((DC.liftC V).comp (by fun_prop))).intervalIntegrable ..

theorem inner_add (V W:X) (s:ℝ):inner (V+W) s=inner V s+inner W s := by
  unfold inner;rw [←intervalIntegral.integral_add (inner_integrable V s) (inner_integrable W s)]
  apply intervalIntegral.integral_congr;intro t _;exact mul_add .. 

theorem inner_smul (c:ℂ) (V:X) (s:ℝ):inner (c•V) s=c*inner V s := by
  unfold inner;rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr;intro t _
  change ((t^2:ℝ):ℂ)*(c*DC.lift V (s*t))=c*(((t^2:ℝ):ℂ)*DC.lift V (s*t));ring

theorem outer_add (V W:X) (u:ℝ):outer (V+W) u=outer V u+outer W u := by
  have ci (T:X):IntervalIntegrable (fun t:ℝ=>diff T (u+(1-u)*t)) volume 0 1 :=
    ((diff_cont T).comp (by fun_prop)).intervalIntegrable ..
  unfold outer;rw [←intervalIntegral.integral_add (ci V) (ci W)]
  apply intervalIntegral.integral_congr;intro t _;dsimp only [diff];rw [inner_add]
  change _-(DC.lift V _+DC.lift W _)=_;ring

theorem outer_smul (c:ℂ) (V:X) (u:ℝ):outer (c•V) u=c*outer V u := by
  unfold outer;rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr;intro t _;dsimp only [diff];rw [inner_smul]
  change _-c*DC.lift V _=_;ring

def redshift {a:ℝ} (hot:a<3):X :=
  ⟨fun u=>2/((Tensor.regularizer a u:ℝ):ℂ),by
    apply continuous_const.div (by unfold Tensor.regularizer;fun_prop)
    exact fun u=>Complex.ofReal_ne_zero.mpr (Tensor.regularizer_positive hot u.property).ne'⟩

def seed {a:ℝ} (hot:a<3):X :=
  ⟨fun u=> -(1-(a:ℂ)*(u:ℝ))/((Tensor.regularizer a u:ℝ):ℂ),by
    apply Continuous.div (by fun_prop) (by unfold Tensor.regularizer;fun_prop)
    exact fun u=>Complex.ofReal_ne_zero.mpr (Tensor.regularizer_positive hot u.property).ne'⟩

def lin {a:ℝ} (hot:a<3):X→ₗ[ℂ]X where
  toFun V:=redshift hot*⟨fun u=>outer V u,(outer_cont V).comp continuous_subtype_val⟩
  map_add' V W:=by ext u;change redshift hot u*outer (V+W) u=_;rw [outer_add];exact mul_add .. 
  map_smul' c V:=by
    ext u;change redshift hot u*outer (c•V) u=c*(redshift hot u*outer V u);rw [outer_smul];ring

def cost {a:ℝ} (hot:a<3):ℝ := 2*‖redshift hot‖
theorem bound {a:ℝ} (hot:a<3) (V:X):‖lin hot V‖≤cost hot*‖V‖ := by
  apply (ContinuousMap.norm_le _ (by unfold cost;positivity)).mpr;intro u
  change ‖redshift hot u*outer V u‖≤_
  rw [norm_mul];calc _≤‖redshift hot‖*(2*‖V‖):=mul_le_mul ((redshift hot).norm_coe_le_norm u)
                         (outer_bound V u) (norm_nonneg _) (norm_nonneg _)
                     _=_:=by unfold cost;ring

def op {a:ℝ} (hot:a<3):X→L[ℂ]X:=(lin hot).mkContinuous (cost hot) (bound hot)
theorem op_norm {a:ℝ} (hot:a<3):‖op hot‖≤cost hot:=(lin hot).mkContinuous_norm_le (by unfold cost;positivity) _

end AdS4CFT3.Planar.Hydro.FluidGravity.Relax.Kernel
