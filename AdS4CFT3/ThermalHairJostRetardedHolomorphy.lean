import AdS4CFT3.ThermalHairJostDrivenGreen
import AdS4CFT3.ThermalHairJostBoundaryAbsorption

/-!
# Pole-free holomorphic retarded susceptibility on the actual finite-hair branch

At each admissible small nonzero thermal hair the same horizon-normalized
field determines the response throughout the open right Laplace half-plane.
The mixed source cannot vanish there (or at nonzero imaginary frequency):
otherwise a nonzero regular global solution would be annihilated by the
real two-quadrature no-kernel theorem. Every boundary drive is attained.
This is a statement for the original homogeneous coupled scalar/metric
master channel, not for all spatial momenta or all CFT operators.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal
open Set Filter
open scoped Topology

variable {R k U0 μ κ : ℝ} {D F U f : ℝ→ℝ} {x : QBFTrace}

abbrev QBGR (R k U0 : ℝ) (D F U : ℝ→ℝ) :=
  Jost.Background R k U0 (qArealSpeed D F) U (qArealTortoise R D F)

theorem qJost_canonical_driven (G : QBGR R k U0 D F U) (T : QBFStabilityReference R 1 D F U f x)
    {z : ℂ} (p : 0≤z.re) (m : 0<μ) :
    let ψ:=Jost.outgoingField G 1 z; let A:=qJostSource G f x z; let B:=qJostResponseAt G f x μ z
    QDrivenCandidate R μ z.re z.im D F U (qJostX ψ) (qJostY ψ) (qJostTraceX A B) (qJostTraceY A B) ∧
      ∃ r,R<r ∧ (qJostX ψ r≠0 ∨ qJostY ψ r≠0) := by
  obtain ⟨E,M⟩:=Jost.selected_spec G 1 p
  have der:=E.regular_derivative G p
  have ht:Tendsto (Jost.selected G 1 z) (𝓝[>]R) (𝓝 1):=by
    have j:Tendsto (Jost.selected G 1 z) (𝓝[>]R) (𝓝 (Jost.selected G 1 z R)):=
      E.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rwa [E.horizon] at j
  have I:=qJost_ingoing_pair R D F z M.field ht der
  obtain ⟨X,Y⟩:=qJost_physical_BF_trace G T m p
  refine ⟨⟨qJost_original_pencil (M.static G),⟨_,_,I⟩,X,Y⟩,?_⟩
  obtain ⟨r,h,nonzero⟩:=((show ∀ᶠ r in 𝓝[>]R,R<r from self_mem_nhdsWithin).and (ht.eventually_ne one_ne_zero)).exists
  have n:Jost.outgoingField G 1 z r≠0:=mul_ne_zero (Complex.exp_ne_zero _) nonzero
  refine ⟨r,h,?_⟩; by_contra! eq
  apply n; exact Complex.ext (by simpa [qJostX] using eq.1) (by simpa [qJostY] using eq.2)

lemma qJost_drive_square (κ : ℝ) (A B : ℂ) :
    Complex.normSq (qJostBoundaryDrive κ A B)=qMixedDriveSquare κ (qJostTraceX A B) (qJostTraceY A B) := by
  obtain ⟨e,j⟩:=qJostBoundaryDrive_components κ A B
  rw [Complex.normSq_apply,e,j]; unfold qMixedDriveSquare qMixedDrive; simp [qJostTraceX,qJostTraceY,pow_two]

lemma qJost_green_quadratures (κ : ℝ) (A B : ℂ) :
    (A/qJostBoundaryDrive κ A B).re=qMixedSusceptReal κ (qJostTraceX A B) (qJostTraceY A B) ∧
    (A/qJostBoundaryDrive κ A B).im=qMixedSusceptImag κ (qJostTraceX A B) (qJostTraceY A B) := by
  obtain ⟨u,v⟩:=qJostBoundaryDrive_components κ A B
  rw [Complex.div_re,Complex.div_im,qJost_drive_square,u,v]
  unfold qMixedSusceptReal qMixedSusceptImag qMixedDrive
  simp only [qJostTraceX,qJostTraceY]; constructor <;> ring

theorem qJost_no_pole_response (G : QBGR R k U0 D F U) (T : QBFStabilityReference R 1 D F U f x)
    {z : ℂ} (p : 0≤z.re) (m : 0<μ) (K : QDrivenNoKernel R μ κ z.re z.im D F U) :
    qJostDrive G f x μ κ z≠0 ∧ QRetardedOperator R μ κ z.re z.im D F U
      (qJostGreen G f x μ κ z).re (qJostGreen G f x μ κ z).im := by
  obtain ⟨Q,N⟩:=qJost_canonical_driven G T p m
  have n:=qJost_nonzero_drive K Q N
  let A:=qJostSource G f x z; let B:=qJostResponseAt G f x μ z
  have d:qJostDrive G f x μ κ z≠0:=by
    intro e; apply n; rw [←qJost_drive_square]; change Complex.normSq (qJostDrive G f x μ κ z)=0
    rw [e]; exact map_zero _
  obtain ⟨r,i⟩:=qJost_green_quadratures κ A B
  refine ⟨d,?_⟩
  change QRetardedOperator _ _ _ _ _ _ _ _ (A/qJostBoundaryDrive κ A B).re (A/qJostBoundaryDrive κ A B).im
  rw [r,i]; exact qRetarded_from_seed m K Q n

theorem actual_ordered_holomorphic_retarded_response {μ g γ : ℝ} (m : 0<μ) (G : 0≤g) (Y : 0<γ) :
    ∀ᶠ a : ℝ in 𝓝[≠]0,∃ χ : ℂ→ℂ,
      (∀ z : ℂ,0<z.re → AnalyticAt ℂ χ z) ∧
      ∀ z : ℂ,(0<z.re ∨ (z.re=0 ∧ z.im≠0)) →
        ContinuousWithinAt χ Jost.retardedDomain z ∧
        QRetardedOperator (qTR g γ a) μ (qCritical μ) z.re z.im
          (qThermalHessianD g γ a) (qThermalHessianF g γ a) (qThermalHessianU g γ a) (χ z).re (χ z).im := by
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (actual_ordered_surface_gravity g γ),
    eventually_nhdsWithin_of_eventually_nhds (actual_ordered_positive_temperature g γ),
    actual_thermal_jacobi_reference zero_lt_one Y.ne' g,actual_ordered_retarded_uniqueness m G Y] with a N temp ref K
  have J:=qJost_background N (by positivity) ref.potentialCont
  refine ⟨qJostGreen J (qThermalNeutral g γ a) (qLevelTrace 1 g γ a) μ (qCritical μ),?_,?_⟩
  · intro z p; exact qJost_analytic_green_at J ref p (qJost_no_pole_response J ref p.le m (K (Or.inl p))).1
  · intro z p
    have z0:0≤z.re:=p.elim (fun e=>e.le) (fun e=>e.1.ge)
    obtain ⟨d,boundary⟩:=qJost_no_pole_response J ref z0 m (K p)
    exact ⟨qJost_green_limiting_absorption J ref z0 d,boundary⟩

#print axioms actual_ordered_holomorphic_retarded_response
end AdS4CFT3.Scalar.Thermal
