import AdS4CFT3.HydroElectricRNViscousLengthChart
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Downstream-selected electric drift on a finite-amplitude shock

A bounded stationary charge perturbation is selected by the
downstream, not upstream, reservoir. In the integrated positive drift
coordinate, the exact bounded solution is the exponentially weighted
*future* average of the frozen equilibrium source. All statements use
ordinary integrals; no kinetic boundary condition at finite distance
is introduced.
-/
noncomputable section
set_option maxHeartbeats 440000
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Viscous.Steady.Charge

def downstream (b : ℝ→ℝ) (x : ℝ) := ∫t in Ioi (0:ℝ),Real.exp (-t)*b (x+t)

theorem exp_tail_integrable {b : ℝ→ℝ} {C : ℝ} (bc : Continuous b) (cap : ∀z,‖b z‖≤C) (x : ℝ) :
    IntegrableOn (fun t:ℝ=>Real.exp (-t)*b t) (Ioi x) := by
  have i:IntegrableOn (fun t:ℝ=>b t*Real.exp (-t)) (Ioi x) :=
    (integrableOn_exp_neg_Ioi x).bdd_mul bc.aestronglyMeasurable (ae_of_all _ cap)
  simpa [mul_comm] using i

theorem downstream_tail (b : ℝ→ℝ) (x : ℝ) :
    downstream b x=Real.exp x*(∫s in Ioi x,Real.exp (-s)*b s) := by
  let f:=fun t:ℝ=>x+t
  have mp:MeasurePreserving f volume volume := measurePreserving_add_left volume x
  have me:MeasurableEmbedding f := (Homeomorph.addLeft x).measurableEmbedding
  have pre:f ⁻¹' Ioi x=Ioi 0 := by ext t;simp [f]
  have sub:=mp.setIntegral_preimage_emb me (fun t:ℝ=>Real.exp (-t)*b t) (Ioi x)
  rw [pre] at sub
  unfold downstream;rw [←sub,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi;intro t _
  change Real.exp (-t)*b (x+t)=Real.exp x*(Real.exp (-(x+t))*b (x+t))
  rw [←mul_assoc,←Real.exp_add,show x+ -(x+t)= -t by ring]

theorem downstream_derivative {b : ℝ→ℝ} {C : ℝ} (bc : Continuous b) (cap : ∀z,‖b z‖≤C) (x : ℝ) :
    HasDerivAt (downstream b) (downstream b x-b x) x := by
  let g:=fun t:ℝ=>Real.exp (-t)*b t;let Z:=∫s in Ioi (0:ℝ),g s
  have gc:Continuous g := (Real.continuous_exp.comp continuous_neg).mul bc
  have eq (y:ℝ):downstream b y=Real.exp y*(Z-lengthOf g y) := by
    rw [downstream_tail];congr 1
    exact eq_sub_of_add_eq' (intervalIntegral.integral_interval_add_Ioi (exp_tail_integrable bc cap 0) (exp_tail_integrable bc cap y))
  rw [funext eq];apply ((Real.hasDerivAt_exp x).fun_mul ((length_derivative gc x).const_sub Z)).congr_deriv
  have h:Real.exp x*Real.exp (-x)=1 := by rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
  unfold g;linear_combination (norm:=ring) -(b x)*h

theorem downstream_converges {l : Filter ℝ} [l.IsCountablyGenerated] {b:ℝ→ℝ} {c C : ℝ}
    (bc:Continuous b) (cap:∀z,‖b z‖≤C) (shift : ∀t:ℝ,Tendsto (fun x:ℝ=>b (x+t)) l (𝓝 c)) :
    Tendsto (downstream b) l (𝓝 c) := by
  have w (x:ℝ):AEStronglyMeasurable (fun t:ℝ=>Real.exp (-t)*b (x+t)) (volume.restrict (Ioi 0)) :=
    ((Real.continuous_exp.comp continuous_neg).mul (bc.comp (continuous_const.add continuous_id))).aestronglyMeasurable
  have H:=tendsto_integral_filter_of_dominated_convergence (μ:=volume.restrict (Ioi (0:ℝ)))
    (F:=fun x t:ℝ=>Real.exp (-t)*b (x+t)) (f:=fun t:ℝ=>Real.exp (-t)*c)
    (fun t:ℝ=>Real.exp (-t)*C) (Eventually.of_forall w)
    (Eventually.of_forall (fun x=>ae_of_all _ (fun t=>by rw [norm_mul,Real.norm_of_nonneg (Real.exp_nonneg _)];exact mul_le_mul_of_nonneg_left (cap _) (Real.exp_nonneg _))))
    ((integrableOn_exp_neg_Ioi 0).mul_const C)
    (ae_of_all _ (fun t=>(shift t).const_mul (Real.exp (-t))))
  change Tendsto (fun x:ℝ=>∫t in Ioi (0:ℝ),Real.exp (-t)*b (x+t)) l (𝓝 c)
  simpa only [integral_mul_const,integral_exp_neg_Ioi_zero,one_mul] using H

theorem downstream_ends {b:ℝ→ℝ} {l r C:ℝ} (bc:Continuous b) (cap:∀z,‖b z‖≤C)
    (left:Tendsto b atBot (𝓝 l)) (right:Tendsto b atTop (𝓝 r)) :
    Tendsto (downstream b) atBot (𝓝 l) ∧ Tendsto (downstream b) atTop (𝓝 r) := by
  refine ⟨downstream_converges bc cap (fun t=>left.comp ?_),downstream_converges bc cap (fun t=>right.comp ?_)⟩
  · exact tendsto_atBot_add_const_right atBot t tendsto_id
  · exact tendsto_atTop_add_const_right atTop t tendsto_id

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Viscous.Steady.Charge
