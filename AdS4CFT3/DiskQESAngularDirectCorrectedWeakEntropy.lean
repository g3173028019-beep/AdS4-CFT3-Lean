import AdS4CFT3.DiskQESAngularInfiniteCubicDirectPhysicalCutoff
import AdS4CFT3.DiskQESAngularPeriodicWeakStateEntropyCutoff

/-!
# Direct physical-z generalized entropy of the angular-regular corrected shape
The actual leading infinite physical graph and its
angular-regular full cubic correction have an actual
measured sum height, with t^(3/2) trace. By linearity
of the genuine weak height reconstruction it is the
actual height of λ leading + λ³ cubic gradient. Its
direct physical-z area has the exact finite part, and
a specified bounded state Taylor entropy adds its genuine
L² height value. This removes the ordered Fourier
regulator for the measured full corrected shape under
the additional physical angular Sobolev hypothesis.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem direct_corrected_weak_height_identity {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    {u : DiskEnergyHilbert} (U : u∈physicalGradientClosure) {f : ℝ×ℝ→ℝ}
    (F : f=ᵐ[diskMeasure] (physicalClosureHeight H U:DiskGradientL2)) (lam : ℝ):
    (fun x=>lam*measuredGraphHeight h x+lam^3*f x)=ᵐ[diskMeasure]
      (physicalClosureHeight H (physicalGradientClosure.add_mem
        (physicalGradientClosure.smul_mem lam (disk_energy_vector_mem_closure H))
        (physicalGradientClosure.smul_mem (lam^3) U)):DiskGradientL2) := by
  let a:=physicalClosureHeight H (disk_energy_vector_mem_closure H)
  let b:=physicalClosureHeight H U
  have E:physicalClosureHeight H (physicalGradientClosure.add_mem
      (physicalGradientClosure.smul_mem lam (disk_energy_vector_mem_closure H))
      (physicalGradientClosure.smul_mem (lam^3) U))=lam • a+lam^3 • b:=by
    rw [physical_closure_height_add H (physicalGradientClosure.smul_mem lam (disk_energy_vector_mem_closure H))
      (physicalGradientClosure.smul_mem (lam^3) U),physical_closure_height_scale H (disk_energy_vector_mem_closure H),
      physical_closure_height_scale H U]
  rw [E]
  have A:a=diskPhysicalHeightL2 H:=actual_physical_closure_height_on_vector H H
  have A0:(a:ℝ×ℝ→ℝ)=ᵐ[diskMeasure] measuredGraphHeight h:=by
    rw [A]
    exact (physical_graph_height_memLp H).coeFn_toLp
  filter_upwards [F,A0,Lp.coeFn_add (lam • a) (lam^3 • b),Lp.coeFn_smul lam a,Lp.coeFn_smul (lam^3) b] with x F0 A1 R X Y
  rw [R,Pi.add_apply,X,Y,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,A1]
  exact congrArg (fun y=>lam*measuredGraphHeight h x+lam^3*y) F0

theorem actual_cubic_direct_corrected_entropy {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ}
    {a b c C : ℝ} {M : ℕ→ℝ} (H : CommonSupportFourierData n j a b c C M)
    (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α) (S : PhysicalCubicSourceAngularRegularity (infiniteClosedGraph n α j))
    (lam : ℝ) (F : DiskGradientL2) (K : DiskStateHessian) (T : DiskStateThirdForce) {eps : ℝ} (E : 0<eps):
    let h:=infiniteClosedGraph n α j
    let H0:=infinite_closed_graph_physical H.smooth α O
    let P:=infinite_closed_graph_circle_periodic n α j
    let B:0 ≤ infinitePhysicalEnergySup a b c M:=mul_nonneg (sq_nonneg _)
      (uniform_physical_energy_envelope_nonneg H.smooth.uniform.gap H.rim_positive H.middle H.axis_interior)
    let u:=periodicCubicWeakCorrection H0 P B (fun x X=>actual_infinite_quad_uniform_bound H α X)
    let U:u∈periodicPhysicalClosure H0 P:=(periodicPhysicalClosure H0 P).starProjection_apply_mem _
    let v:=lam • diskEnergyVector H0+lam^3 • u
    let V:v∈periodicPhysicalClosure H0 P:=(periodicPhysicalClosure H0 P).add_mem
      ((periodicPhysicalClosure H0 P).smul_mem lam (periodic_gradient_mem H0 P H0 P))
      ((periodicPhysicalClosure H0 P).smul_mem (lam^3) U)
    ∃(cs sn:ℕ+→ℝ→ℝ) (D:ℝ),
      let g:=fun x=>lam*measuredGraphHeight h x+lam^3*actualFullUniformFourierHeight (actualCubicMeanGraph h) cs sn x
      Measurable g ∧ g=ᵐ[diskMeasure] (physicalClosureHeight H0 (periodic_gradient_closure_le H0 P V):DiskGradientL2) ∧
      0≤D ∧ (∀t∈Icc (0:ℝ) 1,∀φ,|g (t,φ)|≤D*t*sqrt t) ∧
      Tendsto (fun p:ℝ=>fullPhysicalArea p g (weakUnweightedR v) (weakUnweightedA v)/eps-2*π/(p*eps)+
        boundedStateTaylorEntropy F K T (periodicHeightOperator H0 P ⟨v,V⟩))
        (𝓝[>] (0:ℝ)) (𝓝 (-2*π/eps+periodicWeakStateShapeEntropy H0 P F K T ⟨v,V⟩ eps)) := by
  dsimp only
  let h:=infiniteClosedGraph n α j
  have H0:=infinite_closed_graph_physical H.smooth α O
  have P:=infinite_closed_graph_circle_periodic n α j
  have B:0 ≤ infinitePhysicalEnergySup a b c M:=mul_nonneg (sq_nonneg _)
    (uniform_physical_energy_envelope_nonneg H.smooth.uniform.gap H.rim_positive H.middle H.axis_interior)
  let u:=periodicCubicWeakCorrection H0 P B (fun x X=>actual_infinite_quad_uniform_bound H α X)
  have U:u∈periodicPhysicalClosure H0 P:=(periodicPhysicalClosure H0 P).starProjection_apply_mem _
  let v:=lam • diskEnergyVector H0+lam^3 • u
  have V:v∈periodicPhysicalClosure H0 P:=(periodicPhysicalClosure H0 P).add_mem
    ((periodicPhysicalClosure H0 P).smul_mem lam (periodic_gradient_mem H0 P H0 P))
    ((periodicPhysicalClosure H0 P).smul_mem (lam^3) U)
  obtain ⟨cs,sn,D,MF,ID,D0,TB,CL⟩:=actual_infinite_cubic_direct_physical_cutoff H α O S
  let f:=actualFullUniformFourierHeight (actualCubicMeanGraph h) cs sn
  let g:=fun x=>lam*measuredGraphHeight h x+lam^3*f x
  have MG:Measurable g:=(measurable_const.mul H0.measuredHeight).add (measurable_const.mul MF)
  have GI:g=ᵐ[diskMeasure] (physicalClosureHeight H0 (periodic_gradient_closure_le H0 P V):DiskGradientL2):=
    direct_corrected_weak_height_identity H0 (periodic_gradient_closure_le H0 P U) ID lam
  obtain ⟨C1,C0,T0⟩:=H0.uvCubic
  let A:=|lam| * C1 + |lam^3| * D
  have A0:0≤A:=by unfold A;positivity
  have Gtrace:∀t∈Icc (0:ℝ) 1,∀φ,|g (t,φ)|≤A*t*sqrt t:=by
    intro t tT φ
    have Z:t≤sqrt t:=by
      apply (sq_le_sq₀ tT.1 (sqrt_nonneg _)).mp
      rw [sq_sqrt tT.1]
      nlinarith only [mul_le_mul_of_nonneg_left tT.2 tT.1]
    have L:|h t φ|≤C1*t*sqrt t:=by
      apply (T0 t tT φ).trans
      have Z1:t^2≤sqrt t:=(by nlinarith only [mul_le_mul_of_nonneg_left tT.2 tT.1] : t^2≤t).trans Z
      nlinarith only [mul_le_mul_of_nonneg_left Z1 (mul_nonneg C0 tT.1)]
    have X:=abs_add_le (lam*h t φ) (lam^3*f (t,φ))
    rw [abs_mul,abs_mul] at X
    change |lam*h t φ+lam^3*f (t,φ)|≤_
    have Q:|f (t,φ)|≤D*t*sqrt t:=TB t tT φ
    have LL:=mul_le_mul_of_nonneg_left L (abs_nonneg lam)
    have RR:=mul_le_mul_of_nonneg_left Q (abs_nonneg (lam^3))
    unfold A
    nlinarith only [X,LL,RR]
  have L:=direct_weak_measured_physical_finite_part MG v A0 Gtrace
  have R: Tendsto (fun p:ℝ=>(fullPhysicalArea p g (weakUnweightedR v) (weakUnweightedA v)-2*π/p)/eps+
      boundedStateTaylorEntropy F K T (periodicHeightOperator H0 P ⟨v,V⟩)) (𝓝[>] (0:ℝ))
      (𝓝 ((-2*π+weakPhysicalAreaDefect v)/eps+boundedStateTaylorEntropy F K T (periodicHeightOperator H0 P ⟨v,V⟩))):=
    (L.div_const eps).add_const _
  refine ⟨cs,sn,A,MG,GI,A0,Gtrace,?_⟩
  rw [show (-2*π+weakPhysicalAreaDefect v)/eps+boundedStateTaylorEntropy F K T (periodicHeightOperator H0 P ⟨v,V⟩)=
    -2*π/eps+periodicWeakStateShapeEntropy H0 P F K T ⟨v,V⟩ eps by unfold periodicWeakStateShapeEntropy;ring] at R
  apply R.congr
  intro p
  ring

#print axioms actual_cubic_direct_corrected_entropy
end AdS4CFT3.DiskQES.Angular
