import AdS4CFT3.HydroElectricRNTensorSlopeOperator
import Mathlib.MeasureTheory.Integral.Prod
/-! # Reduction of the retarded second-order shear coefficient to one radial integral
Fubini exchanges the nested horizon averages, and a finite-boundary
integration by parts removes the primitive. This identifies the second
coefficient without interchanging a frequency expansion with an
improper integral at either end of the brane.
-/
noncomputable section
set_option maxHeartbeats 340000
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Relax.Moment
open Kernel

def P (V:X) (x:ℝ):ℂ:=∫t in (0:ℝ)..x,DC.lift V t
theorem pDerivative (V:X) (x:ℝ):HasDerivAt (P V) (DC.lift V x) x :=
  intervalIntegral.integral_hasDerivAt_right ((DC.liftC V).intervalIntegrable ..)
    (DC.liftC V).aestronglyMeasurable.stronglyMeasurableAtFilter (DC.liftC V).continuousAt

theorem inner_fubini (V:X):
    (∫s in (0:ℝ)..1,inner V s)=∫t in (0:ℝ)..1,(t:ℂ)*P V t := by
  let F:=fun s t:ℝ=>((t^2:ℝ):ℂ)*DC.lift V (s*t)
  have C:Continuous (Function.uncurry F):=by
    change Continuous (fun z:ℝ×ℝ=>((z.2^2:ℝ):ℂ)*DC.lift V (z.1*z.2))
    exact (by fun_prop:Continuous (fun z:ℝ×ℝ=>((z.2^2:ℝ):ℂ))).mul ((DC.liftC V).comp (continuous_fst.mul continuous_snd))
  have ib:IntegrableOn (Function.uncurry F) (uIoc (0:ℝ) 1 ×ˢ uIoc (0:ℝ) 1):=
    (C.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  change (∫s in (0:ℝ)..1, ∫t in (0:ℝ)..1,F s t)=_
  rw [intervalIntegral_intervalIntegral_swap ib];apply intervalIntegral.integral_congr;intro t _
  have H:=intervalIntegral.smul_integral_comp_mul_right (f:=DC.lift V) (a:=(0:ℝ)) (b:=1) t
  rw [zero_mul,one_mul,Complex.real_smul] at H
  change (∫s in (0:ℝ)..1,((t^2:ℝ):ℂ)*DC.lift V (s*t))=(t:ℂ)*P V t
  rw [intervalIntegral.integral_const_mul,show P V t=_ from H.symm];push_cast;ring

theorem parts (V:X) :
    2*(∫t in (0:ℝ)..1,(t:ℂ)*P V t)+(∫t in (0:ℝ)..1,(t:ℂ)^2*DC.lift V t)=P V 1 := by
  have pc:Continuous (P V):=continuous_iff_continuousAt.mpr fun x=>(pDerivative V x).continuousAt
  let F:=fun t:ℝ=>(t:ℂ)^2*P V t
  let G:=fun t:ℝ=>(2:ℂ)*((t:ℂ)*P V t)+(t:ℂ)^2*DC.lift V t
  have A:Continuous (fun t:ℝ=>(2:ℂ)*((t:ℂ)*P V t)):=by fun_prop
  have B:Continuous (fun t:ℝ=>(t:ℂ)^2*DC.lift V t):=(Complex.continuous_ofReal.pow 2).mul (DC.liftC V)
  have D (t:ℝ):HasDerivAt F (G t) t:=by
    have X:HasDerivAt (fun x:ℝ=>(x:ℂ)) 1 t:=by simpa using (hasDerivAt_id' t).ofReal_comp
    apply ((X.fun_pow 2).fun_mul (pDerivative V t)).congr_deriv;unfold G;ring
  have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1) (fun t _=>D t) ((A.add B).intervalIntegrable ..)
  unfold G F at E;rw [intervalIntegral.integral_add (A.intervalIntegrable ..) (B.intervalIntegrable ..),intervalIntegral.integral_const_mul] at E
  simpa using E

/-- At u=0 the composition of the true two regularizers produces exactly
the one-dimensional weight 1+u², with no endpoint distribution. -/
theorem projected_operator {a:ℝ} (hot:a<3) (V:X) :
    DC.lift (op hot V) 0= -(∫u in (0:ℝ)..1,(1+(u:ℂ)^2)*DC.lift V u) := by
  have c:(DC.clip 0:ℝ)=0:=DC.clip_val (by simp)
  change (2/((Tensor.regularizer a (DC.clip 0):ℝ):ℂ))*outer V (DC.clip 0)=_
  rw [c];norm_num [Tensor.regularizer,outer,diff]
  have integ:IntervalIntegrable (fun x:ℝ=>(x:ℂ)^2*DC.lift V x) volume 0 1:=
    ((Complex.continuous_ofReal.pow 2).mul (DC.liftC V)).intervalIntegrable ..
  rw [intervalIntegral.integral_sub ((inner_cont V).intervalIntegrable ..) ((DC.liftC V).intervalIntegrable ..),inner_fubini]
  have s:(∫u in (0:ℝ)..1,(1+(u:ℂ)^2)*DC.lift V u)=P V 1+(∫u in (0:ℝ)..1,(u:ℂ)^2*DC.lift V u):=by
    unfold P;rw [←intervalIntegral.integral_add ((DC.liftC V).intervalIntegrable ..) integ]
    apply intervalIntegral.integral_congr;intro t _;ring
  rw [s];change 2*((∫t in (0:ℝ)..1,(t:ℂ)*P V t)-P V 1)=_
  linear_combination (norm:=ring) parts V

end AdS4CFT3.Planar.Hydro.FluidGravity.Relax.Moment
