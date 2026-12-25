import AdS4CFT3.ThermalHairPolarDynamicOffshellPair
import AdS4CFT3.ThermalHairPolarDynamicConstraintPropagation

/-!
# Canonical symplectic conservation for arbitrary admissible local jets

The off-shell flux identity and exact diagonal residual propagation
allow local differentiation without assuming a global spanning
family of physical waves. At any radius where two cells satisfy
the original diagonal constraint and their first jets follow the
five original rows, the induced Darboux bracket has zero derivative.
This is the tangent-space conservation needed for a local
Hamiltonian matrix and subsequent deformed potential analysis.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Set Filter Complex
open scoped Topology

variable {R : ℝ} {d s Z p b M : ℝ→ℂ} {γ lam z : ℂ}

def weightCurve (d s Z p : ℝ→ℂ) (γ lam z : ℂ) (w : ℝ→Cell) (r : ℝ):ℂ:=
  weightedConfiguration r (d r) (s r) (Z r) (p r) γ lam (curve s p z w r)
def residualCurve (d s Z p b : ℝ→ℂ) (γ lam z : ℂ) (w : ℝ→Cell) (r : ℝ):ℂ:=
  diagonal r (d r) (s r) (Z r) (p r) (b r) γ lam z (w r)
def multiplierCurve (d s Z p : ℝ→ℂ) (γ lam : ℂ) (r : ℝ):ℂ:=
  2*(r:ℂ)^2/total r (d r) (s r) (Z r) (p r) γ lam

theorem local_weight_differentiable (G : ConstraintGeometry R d s Z p b M γ)
    {w : ℝ→Cell} {r : ℝ} (hr : R<r) (zn : z≠0)
    (J : ∀i,DifferentiableAt ℝ (fun t=>w t i) r):
    DifferentiableAt ℝ (weightCurve d s Z p γ lam z w) r:=by
  have a:=(G.lapse r hr).differentiableAt
  have c:=(G.speed r hr).differentiableAt
  have e:=(G.redshift r hr).differentiableAt
  have f:=(G.gradient r hr).differentiableAt
  have x:DifferentiableAt ℝ (fun t : ℝ=>(t:ℂ)) r:=Complex.ofRealCLM.differentiableAt
  have i:=J 0;have j:=J 1;have k:=J 2;have l:=J 3
  unfold weightCurve weightedConfiguration curve read ell
  fun_prop (disch:=exact mul_ne_zero (by norm_num) zn)

theorem local_multiplier_differentiable (G : ConstraintGeometry R d s Z p b M γ)
    {r : ℝ} (hr : R<r) (tn : total r (d r) (s r) (Z r) (p r) γ lam≠0):
    DifferentiableAt ℝ (multiplierCurve d s Z p γ lam) r:=by
  have a:=(G.lapse r hr).differentiableAt
  have c:=(G.speed r hr).differentiableAt
  have e:=(G.redshift r hr).differentiableAt
  have f:=(G.gradient r hr).differentiableAt
  have x:DifferentiableAt ℝ (fun t : ℝ=>(t:ℂ)) r:=Complex.ofRealCLM.differentiableAt
  unfold multiplierCurve
  unfold total ell at tn ⊢
  fun_prop (disch:=exact tn)

theorem local_canonical_pair_zero_jet (G : PhysicalJets (lam:=lam) R d s Z p b γ)
    (B : ConstraintGeometry R d s Z p b M γ)
    {w y : ℝ→Cell} {r : ℝ} (hr : R<r) (zn : z≠0)
    (W : ∀i,HasDerivAt (fun t=>w t i) (velocity r (d r) (s r) (Z r) (p r) (b r) (M r) γ lam z (w r) i) r)
    (Y : ∀i,HasDerivAt (fun t=>y t i) (velocity r (d r) (s r) (Z r) (p r) (b r) (M r) γ lam z (y r) i) r)
    (dw:diagonal r (d r) (s r) (Z r) (p r) (b r) γ lam z (w r)=0)
    (dy:diagonal r (d r) (s r) (Z r) (p r) (b r) γ lam z (y r)=0):
    HasDerivAt (pairCurve d s Z p b γ lam z w y) 0 r:=by
  have rn:=Complex.ofReal_ne_zero.mpr (G.background.radius.trans hr).ne'
  have sn:=G.background.positiveSpeed r hr
  have tn:=G.chartTotal r hr
  have Yf : ∀i,HasDerivAt (fun t=>flipTime (y t) i)
      (velocity r (d r) (s r) (Z r) (p r) (b r) (M r) γ lam (-z) (flipTime (y r)) i) r:=by
    intro i;rw [time_flip_velocity]
    fin_cases i
    · exact Y 0
    · exact (Y 1).neg
    · exact Y 2
    · exact Y 3
    · exact Y 4
  have J:=form_jet (G.background.coeff_jet hr γ lam z) W Yf
  have original:HasDerivAt (value d s Z p γ lam z w (fun t=>flipTime (y t))) 0 r:=by
    apply J.congr_deriv
    apply on_shell_cancellation rn sn zn
    · exact dw
    · rw [time_flip_hamiltonian];exact dy
  have A:=actual_constraint_residual_jet (lam:=lam) B zn hr W
  have C:=actual_constraint_residual_jet (lam:=lam) B zn hr Y
  rw [dw,mul_zero] at A
  rw [dy,mul_zero] at C
  have DA:HasDerivAt (residualCurve d s Z p b γ lam z w) 0 r:=A
  have DC:HasDerivAt (residualCurve d s Z p b γ lam z y) 0 r:=C
  have E:=local_weight_differentiable (lam:=lam) B hr zn (fun i=>(W i).differentiableAt)
  have F:=local_weight_differentiable (lam:=lam) B hr zn (fun i=>(Y i).differentiableAt)
  have E0:HasDerivAt (weightCurve d s Z p γ lam z w) (deriv (weightCurve d s Z p γ lam z w) r) r:=E.hasDerivAt
  have F0:HasDerivAt (weightCurve d s Z p γ lam z y) (deriv (weightCurve d s Z p γ lam z y) r) r:=F.hasDerivAt
  let Q:=fun t=>residualCurve d s Z p b γ lam z w t*weightCurve d s Z p γ lam z y t-
    weightCurve d s Z p γ lam z w t*residualCurve d s Z p b γ lam z y t
  have q0:Q r=0:=by dsimp [Q,residualCurve];rw [dw,dy,zero_mul,mul_zero,sub_self]
  have qj:HasDerivAt Q 0 r:=by
    apply ((DA.fun_mul F0).fun_sub (E0.fun_mul DC)).congr_deriv
    unfold residualCurve
    rw [dw,dy];ring
  have Mj:=(local_multiplier_differentiable (lam:=lam) B hr tn).hasDerivAt
  have C0:HasDerivAt (fun t=>multiplierCurve d s Z p γ lam t*Q t) 0 r:=by
    apply (Mj.fun_mul qj).congr_deriv
    rw [q0];ring
  have J:HasDerivAt (fun t=>value d s Z p γ lam z w (fun t=>flipTime (y t)) t-multiplierCurve d s Z p γ lam t*Q t) 0 r:=by
    simpa only [sub_zero] using original.fun_sub C0
  apply J.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with t ht
  have er:=Complex.ofReal_ne_zero.mpr (G.background.radius.trans ht).ne'
  have ej:=offshell_pair_exact er (G.background.positiveSpeed t ht) zn
    (d t) (Z t) (p t) (b t) γ lam (G.chartTotal t ht) (w t) (y t)
  unfold value pairCurve multiplierCurve Q residualCurve weightCurve curve
  rw [ej];ring

#print axioms local_canonical_pair_zero_jet
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
