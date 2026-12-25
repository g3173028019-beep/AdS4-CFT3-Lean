import AdS4CFT3.ThermalHairOrderedJostExistence
import AdS4CFT3.ThermalHairJostWaveQuadratures
import AdS4CFT3.ThermalHairJostBFMatching
import AdS4CFT3.ThermalHairRetardedSourceMap

/-!
# Physical finite-hair retarded response without a hypothetical nonzero seed

The normalization h_H=1 produces a genuine nontrivial incoming candidate.
Its strong BF data are proved by the Jacobi transfer argument. On the
stable ordered branch a vanishing mixed UV drive would then contradict
the already established no-kernel theorem. Consequently every pair of
real boundary drives is realized and a unique two-quadrature response
actually exists. Pointwise existence is not holomorphic dependence.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal
open Set Filter
open scoped Topology

variable {R μ k U0 : ℝ} {D F U f : ℝ→ℝ} {x0 : QBFTrace} {z : ℂ}

theorem qJost_driven_seed (m : 0<μ) (N : QCharNormalGeometry R k U0 D F U) (pos : 0<k)
    (T : QBFStabilityReference R 1 D F U f x0) (Z : 0≤z.re) :
    ∃ u v x y,QDrivenCandidate R μ z.re z.im D F U u v x y ∧ ∃ r,R<r ∧ (u r≠0 ∨ v r≠0) := by
  let τ:=qArealTortoise R D F
  let S:=qArealSpeed D F
  have G:=qJost_background N pos T.potentialCont
  obtain ⟨h,A,B,E,Q,tip,trace⟩:=Jost.global_ingoing_BF_connection G (qJost_reference_static T)
    (fun r p=>Complex.ofReal_ne_zero.mpr (T.nodeless r p)) (qAreal_speed_boundary T)
    (qJost_reference_BF T) (Complex.ofReal_ne_zero.mpr T.source) z 1 Z
  let ψ:=Jost.staticField z τ h
  have W:=Q.static G
  have hf:Tendsto h (𝓝[>]R) (𝓝 1):=E.horizon ▸ E.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have inf:=qJost_ingoing_pair R D F z Q.field hf tip
  obtain ⟨rx,ix⟩:=qJost_physical_BF_scheme m trace W.field
  refine ⟨qJostX ψ,qJostY ψ,_,_,⟨qJost_original_pencil W,⟨_,_,inf⟩,rx,ix⟩,?_⟩
  obtain ⟨r,p,hn⟩:=((show ∀ᶠ r in 𝓝[>]R,R<r from self_mem_nhdsWithin).and (hf.eventually_ne one_ne_zero)).exists
  have n:ψ r≠0:=mul_ne_zero (Complex.exp_ne_zero _) hn
  refine ⟨r,p,?_⟩; by_contra! eq
  apply n; exact Complex.ext (by simpa [qJostX] using eq.1) (by simpa [qJostY] using eq.2)

lemma qJost_nonzero_drive {R μ κ s ω : ℝ} {D F U u v : ℝ→ℝ} {x y : QBFTrace}
    (K : QDrivenNoKernel R μ κ s ω D F U) (Q : QDrivenCandidate R μ s ω D F U u v x y)
    (N : ∃ r,R<r ∧ (u r≠0 ∨ v r≠0)) : qMixedDriveSquare κ x y≠0 := by
  intro n; unfold qMixedDriveSquare at n
  have a:qMixedDrive κ x=0:=by nlinarith only [n,sq_nonneg (qMixedDrive κ x),sq_nonneg (qMixedDrive κ y)]
  have b:qMixedDrive κ y=0:=by nlinarith only [n,sq_nonneg (qMixedDrive κ x),sq_nonneg (qMixedDrive κ y)]
  obtain ⟨r,e,g⟩:=N; obtain ⟨u0,v0⟩:=K Q a b r e; exact g.elim (fun h=>h u0) (fun h=>h v0)

theorem actual_ordered_retarded_operator_exists {μ g γ : ℝ} (m : 0<μ) (G : 0≤g) (Y : 0<γ) :
    ∀ᶠ a : ℝ in 𝓝[≠]0,∀ z : ℂ,(0<z.re ∨ (z.re=0 ∧ z.im≠0)) →
      ∃! χ : ℝ×ℝ,QRetardedOperator (qTR g γ a) μ (qCritical μ) z.re z.im
        (qThermalHessianD g γ a) (qThermalHessianF g γ a) (qThermalHessianU g γ a) χ.1 χ.2 := by
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (actual_ordered_surface_gravity g γ),
    eventually_nhdsWithin_of_eventually_nhds (actual_ordered_positive_temperature g γ),
    actual_thermal_jacobi_reference zero_lt_one Y.ne' g,actual_ordered_retarded_uniqueness m G Y] with a N temp ref K
  intro z e
  have Z:0≤z.re:=e.elim (fun x=>x.le) (fun h=>h.1.ge)
  obtain ⟨u,v,x,y,Q,nonzero⟩:=qJost_driven_seed m N (by positivity) ref Z
  have J:=qRetarded_from_seed m (K e) Q (qJost_nonzero_drive (K e) Q nonzero)
  refine ⟨⟨_,_⟩,J,?_⟩
  intro χ B; obtain ⟨r,i⟩:=B.unique J; exact Prod.ext r i

#print axioms qJost_driven_seed
#print axioms actual_ordered_retarded_operator_exists
end AdS4CFT3.Scalar.Thermal
