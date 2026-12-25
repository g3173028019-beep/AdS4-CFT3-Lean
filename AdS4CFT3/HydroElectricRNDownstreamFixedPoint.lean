import AdS4CFT3.HydroElectricRNConvectiveChargeKernel
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Finite-flux stationary charge equation as a contraction

For a proper charge coordinate χ the exact scalar equation has the form
χ′=χ−G(χ)−b(z). If G is a contraction, the downstream Green operator
is nonexpansive in the supremum norm. This produces a globally bounded
differentiable solution without a perturbation expansion in electric flux.
The physical RN mobility and an invariant subextremal interval are
separate obligations; an arbitrary Lipschitz extension is not an EOS.
-/
noncomputable section
set_option maxHeartbeats 470000
open Real Set Filter MeasureTheory BoundedContinuousFunction
open scoped Topology NNReal
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Viscous.Steady.Charge

abbrev Trace := ℝ →ᵇ ℝ

theorem average_bound {f:ℝ→ℝ} {C:ℝ} (cap:∀z,‖f z‖≤C) (x:ℝ) : ‖downstream f x‖≤C := by
  have est:=norm_integral_le_of_norm_le (μ:=volume.restrict (Ioi (0:ℝ))) (f:=fun t:ℝ=>Real.exp (-t)*f (x+t))
    ((integrableOn_exp_neg_Ioi 0).mul_const C) (ae_of_all _ (fun t=>by
      rw [norm_mul,Real.norm_of_nonneg (Real.exp_nonneg _)];exact mul_le_mul_of_nonneg_left (cap _) (Real.exp_nonneg _)))
  simpa only [downstream,integral_mul_const,integral_exp_neg_Ioi_zero,one_mul] using est

def averaged (b:Trace) : Trace := BoundedContinuousFunction.ofNormedAddCommGroup (downstream b)
  (continuous_iff_continuousAt.mpr (fun x=>(downstream_derivative b.continuous b.norm_coe_le_norm x).continuousAt))
  ‖b‖ (average_bound b.norm_coe_le_norm)

theorem shifted_integrable (b:Trace) (x:ℝ) :
    IntegrableOn (fun t:ℝ=>Real.exp (-t)*b (x+t)) (Ioi 0) := by
  exact exp_tail_integrable (b:=fun t:ℝ=>b (x+t)) (b.continuous.comp (continuous_const.add continuous_id))
    (fun z=>b.norm_coe_le_norm _) 0

theorem average_sub (b d:Trace) (x:ℝ) : averaged b x-averaged d x=averaged (b-d) x := by
  change (∫t in Ioi 0,Real.exp (-t)*b (x+t))-(∫t in Ioi 0,Real.exp (-t)*d (x+t))=
    (∫t in Ioi 0,Real.exp (-t)*(b (x+t)-d (x+t)))
  rw [←integral_sub (shifted_integrable b x) (shifted_integrable d x)]
  simp only [mul_sub]

theorem average_lipschitz : LipschitzWith 1 averaged := by
  apply LipschitzWith.of_dist_le_mul;intro b d
  apply (BoundedContinuousFunction.dist_le (by positivity)).2;intro x
  rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm,average_sub]
  exact average_bound (b-d).norm_coe_le_norm x

def update {k:ℝ≥0} (G:ℝ→ℝ) (lip:LipschitzWith k G) (b:Trace) (f:Trace) : Trace :=
  averaged (f.comp G lip+b)

theorem update_contraction {k:ℝ≥0} {G:ℝ→ℝ} (small:k<1) (lip:LipschitzWith k G) (b:Trace) :
    ContractingWith k (update G lip b) := by
  refine ⟨small,LipschitzWith.of_dist_le_mul ?_⟩;intro f g
  calc dist (update G lip b f) (update G lip b g)≤dist (f.comp G lip+b) (g.comp G lip+b) := by
         simpa [update] using average_lipschitz.dist_le_mul (f.comp G lip+b) (g.comp G lip+b)
       _=dist (f.comp G lip) (g.comp G lip) := dist_add_right .. 
       _≤(k:ℝ)*dist f g := (BoundedContinuousFunction.lipschitz_comp lip).dist_le_mul f g

def boundedCharge {k:ℝ≥0} (G:ℝ→ℝ) (small:k<1) (lip:LipschitzWith k G) (b:Trace) : Trace :=
  ContractingWith.fixedPoint (update G lip b) (update_contraction small lip b)

theorem boundedCharge_equation {k:ℝ≥0} {G:ℝ→ℝ} (small:k<1) (lip:LipschitzWith k G) (b:Trace) :
    let f:=boundedCharge G small lip b
    (∀x:ℝ,HasDerivAt f (f x-G (f x)-b x) x) ∧
    ∀d:Trace,update G lip b d=d→d=f := by
  let f:=boundedCharge G small lip b;let h:=f.comp G lip+b
  have eq:update G lip b f=f := (update_contraction small lip b).fixedPoint_isFixedPt
  have t:(fun x:ℝ=>downstream h x)=(fun x:ℝ=>f x) := congrArg (fun a:Trace=>(a:ℝ→ℝ)) eq
  refine ⟨?_,fun d e=>(update_contraction small lip b).fixedPoint_unique e⟩;intro x
  have der:=downstream_derivative h.continuous h.norm_coe_le_norm x
  change HasDerivAt (fun x:ℝ=>downstream h x) (downstream h x-h x) x at der
  rw [congrFun t x,t] at der;apply der.congr_deriv;change f x-(G (f x)+b x)=_;ring

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Viscous.Steady.Charge
