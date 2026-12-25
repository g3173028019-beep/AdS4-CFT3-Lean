import AdS4CFT3.ThermalHairPolarUVOperatorTail
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Every true exterior polar evolution stays bounded at conformal infinity

No source, scattering trace or asymptotic solution ansatz is assumed.
The geometric remainder bound and the BF-Jordan energy estimate together
provide a tail bound for the actual perturbation. The conformal-size
combination C+H/2 then has an absolutely convergent normal derivative.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV
open Set Filter MeasureTheory Hamilton
open scoped Topology

def coordinates (w : ℝ→Vec) (r : ℝ) := jordan (chart w r)

theorem adapted_ode {g γ R lam : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ) {z : ℂ}
    {w : ℝ→Vec} {r : ℝ} (e : R<r) (n : 0<qOrbitSlope D S r)
    (W : HasDerivAt w (dyn g γ lam D S φ z r (w r)) r) :
    let y:=coordinates w
    HasDerivAt y ((r:ℂ)⁻¹ • (damp (y r)+remainder g γ lam D S φ z r (y r))) r := by
  have y:=original_euler_ode A e n W
  have l:=(assemble jordanLinear).restrictScalars ℝ |>.hasFDerivAt.comp_hasDerivAt r y
  change HasDerivAt (fun t=>assemble jordanLinear (chart w t))
    (assemble jordanLinear ((r:ℂ)⁻¹ • radiusEuler g γ lam D S φ z r (chart w r))) r at l
  simp only [assemble_apply,map_smul] at l
  apply l.congr_deriv
  dsimp only [coordinates]
  rw [remainder_identity,jordan_relations]
  change _=_ • (damp (jordan (chart w r))+(jordan _-damp (jordan (chart w r))))
  simp [jordanLinear]

structure BoundedEvolution (R : ℝ) (y residual : ℝ→Vec) : Prop where
  velocity : ∀ r,R<r → HasDerivAt y ((r:ℂ)⁻¹ • (damp (y r)+residual r)) r
  tail : ∃ c : ℝ,1<c ∧ R<c ∧ ∃ B M : ℝ,0≤B ∧ 0≤M ∧
    ∀ r,c≤r → ‖y r‖≤B ∧ ‖residual r‖≤M/r

theorem true_bounded {g γ R lam : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    (F : Rates D S φ) (Z : ∀ r,R<r → 0<qOrbitSlope D S r) {z : ℂ} {w : ℝ→Vec}
    (W : ∀ r,R<r → HasDerivAt w (dyn g γ lam D S φ z r (w r)) r) :
    BoundedEvolution R (coordinates w) (fun r=>remainder g γ lam D S φ z r (coordinates w r)) := by
  let y:=coordinates w
  let f:=fun r=>remainder g γ lam D S φ z r (y r)
  have J (r : ℝ) (e : R<r) := adapted_ode A e (Z r e) (W r e)
  obtain ⟨K,k,b,rb,H⟩:=remainder_operator_bound (lam:=lam) A F z
  let c:=max 1 b+1
  have bc:b<c:=(le_max_right ..).trans_lt (lt_add_one _)
  have c1:1<c:=(le_max_left ..).trans_lt (lt_add_one _)
  let L:=Real.sqrt (Real.exp (10*K/c)*energy (y c))
  refine ⟨J,c,c1,rb.trans bc,L,K*L,Real.sqrt_nonneg _,mul_nonneg k (Real.sqrt_nonneg _),?_⟩
  intro r cr
  have e:=energy_control (A.radius.trans rb) k (fun t h=>J t (rb.trans h)) (fun t h=>H t h (y t)) bc cr
  have B:‖y r‖≤L:=Real.le_sqrt_of_sq_le ((sup_sq_le_energy (y r)).trans e)
  refine ⟨B,?_⟩
  calc
    _ ≤ K/r*‖y r‖:=H r (bc.trans_le cr) _
    _ ≤ K/r*L:=mul_le_mul_of_nonneg_left B (div_nonneg k ((zero_lt_one.trans c1).le.trans cr))
    _ = _:=by ring

theorem conformal_source_limit {R : ℝ} {y f : ℝ→Vec} (B : BoundedEvolution R y f) :
    Tendsto (fun r=>y r 2) atTop (𝓝 (limUnder atTop (fun r=>y r 2))) := by
  obtain ⟨c,c1,rc,L,M,l,m,H⟩:=B.tail
  let g:=fun r : ℝ=>(r:ℂ)⁻¹*f r 2
  have j (r : ℝ) (e : c<r) : HasDerivAt (fun r=>y r 2) (g r) r:=by
    apply (hasDerivAt_pi.mp (B.velocity r (rc.trans e)) (2:Fin 5)).congr_deriv
    change (r:ℂ)⁻¹*(0+f r 2)=_;rw [zero_add]
  have h (r : ℝ) (e : c<r) : ‖g r‖≤M*r^(-2:ℝ):=by
    have p:=zero_lt_one.trans (c1.trans e)
    dsimp [g];rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p]
    calc
      _ ≤ r⁻¹*(M/r):=mul_le_mul_of_nonneg_left ((norm_le_pi_norm (f r) 2).trans (H r e.le).2) (inv_nonneg.mpr p.le)
      _ = _:=by rw [Real.rpow_neg p.le];norm_num;ring
  apply tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi j
  apply ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) (zero_lt_one.trans c1)).const_mul M).mono'
  · have eq:g=ᵐ[volume.restrict (Ioi c)] deriv (fun t=>y t 2):=by
      filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi c) measurableSet_Ioi] with r e using (j r e).deriv.symm
    exact ((measurable_deriv (fun t=>y t 2)).aestronglyMeasurable).congr eq.symm
  · filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi c) measurableSet_Ioi] with r e using h r e

#print axioms true_bounded
#print axioms conformal_source_limit
end AdS4CFT3.Scalar.Thermal.Polar.UV
