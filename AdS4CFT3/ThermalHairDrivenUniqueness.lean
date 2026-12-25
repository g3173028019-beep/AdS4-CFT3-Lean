import AdS4CFT3.ThermalHairResponseLinearity

/-!
# Source-to-response uniqueness of the nonstatic mixed boundary problem

A vanishing homogeneous kernel on its own is not yet a response map:
one must transport the horizon condition, strong UV traces, and master
equations under subtraction. For a nonzero ingoing seed, complex scaling
also constructs a solution at *any* desired two-quadrature source.
This separates the remaining normalized horizon-existence problem from
range/uniqueness. Statements are about the physical exterior only.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

structure QDrivenCandidate (R μ s ω : ℝ) (D F U u v : ℝ→ℝ) (x y : QBFTrace) : Prop where
  wave : QArealWavePair R s ω D F U u v
  horizon : ∃ a b : ℝ,QArealIngoingPair R s ω D F u v a b
  realUV : QBFScalarTraceAt μ u x
  imagUV : QBFScalarTraceAt μ v y

variable {R μ s ω κ : ℝ} {D F U f u v h k : ℝ→ℝ} {z x y p q : QBFTrace}

lemma QDrivenCandidate.lin (X : QDrivenCandidate R μ s ω D F U u v x y) (Y : QDrivenCandidate R μ s ω D F U h k p q) (c d : ℝ) :
    QDrivenCandidate R μ s ω D F U (qWaveLin c d u h) (qWaveLin c d v k) (x.lin c d p) (y.lin c d q) := by
  obtain ⟨a,b,A⟩:=X.horizon; obtain ⟨e,f,F⟩:=Y.horizon
  exact ⟨X.wave.linear2 Y.wave c d,⟨_,_,A.linear2 F c d⟩,
    qWaveLin_trace X.realUV Y.realUV X.wave.x.scalar Y.wave.x.scalar c d,
    qWaveLin_trace X.imagUV Y.imagUV X.wave.y.scalar Y.wave.y.scalar c d⟩

lemma QDrivenCandidate.scale (X : QDrivenCandidate R μ s ω D F U u v x y) (c d : ℝ) :
    QDrivenCandidate R μ s ω D F U (qWaveLin c (-d) u v) (qWaveLin d c u v) (x.lin c (-d) y) (x.lin d c y) := by
  obtain ⟨a,b,A⟩:=X.horizon
  exact ⟨X.wave.complex_scale c d,⟨_,_,A.complex_scale c d⟩,
    qWaveLin_trace X.realUV X.imagUV X.wave.x.scalar X.wave.y.scalar c (-d),
    qWaveLin_trace X.realUV X.imagUV X.wave.x.scalar X.wave.y.scalar d c⟩

lemma qDriven_equal_field_trace {u v : ℝ→ℝ} (M : 0<μ) (X : QBFScalarTraceAt μ u x) (Y : QBFScalarTraceAt μ v y)
    (e : ∀ r,R<r → u r=v r) : x=y := by
  have E:∀ᶠ r in atTop,qBFScaledX u r=qBFScaledX v r:=(eventually_gt_atTop R).mono (fun r p=>by unfold qBFScaledX; rw [e r p])
  have a:=tendsto_nhds_unique (qBFTrace_normalized M X.response) ((qBFTrace_normalized M Y.response).congr'
    (E.mono (fun r p=>by dsimp only; rw [p])))
  apply QBFTrace.ext a
  exact tendsto_nhds_unique X.response (Y.response.congr' (E.mono (fun r p=>by dsimp only; rw [p,a])))

def QDrivenNoKernel (R μ κ s ω : ℝ) (D F U : ℝ→ℝ) :=
  ∀ {u v : ℝ→ℝ} {x y : QBFTrace},QDrivenCandidate R μ s ω D F U u v x y →
    qMixedDrive κ x=0 → qMixedDrive κ y=0 → ∀ r,R<r → u r=0 ∧ v r=0

lemma qDriven_growing_kernel (N : QArealOpticalEnd R D F) (A : QBFStabilityReference R μ D F U f z)
    (K : z.response/z.source≤κ) (S : 0<s) : QDrivenNoKernel R μ κ s ω D F U := by
  intro u v x y Q dx dy
  obtain ⟨a,b,i⟩:=Q.horizon
  unfold qMixedDrive at dx dy
  exact qAreal_homogeneous_growth_excluded N A K S Q.wave i Q.realUV Q.imagUV (by linarith) (by linarith)

lemma qDriven_oscillatory_kernel (N : QArealOpticalEnd R D F) (A : QBFStabilityReference R μ D F U f z)
    (reg : QWaveTransferRegular R D F U) (O : ω≠0) : QDrivenNoKernel R μ κ 0 ω D F U := by
  intro u v x y Q dx dy
  obtain ⟨a,b,i⟩:=Q.horizon
  have H:=qAreal_scattering_flux_match N A Q.wave i Q.realUV Q.imagUV
  rw [←qBF_current_drive κ,dx,dy,mul_zero,mul_zero,sub_self] at H
  have zero:=(mul_eq_zero.mp H.symm).resolve_left (mul_ne_zero (sq_pos_of_pos N.radius).ne' O)
  exact qWave_coupled_zero_tip N reg O Q.wave i (by constructor <;> nlinarith [sq_nonneg a,sq_nonneg b])

theorem qDriven_fixed_source_unique (M : 0<μ) (kernel : QDrivenNoKernel R μ κ s ω D F U)
    (X : QDrivenCandidate R μ s ω D F U u v x y) (Y : QDrivenCandidate R μ s ω D F U h k p q)
    (real : qMixedDrive κ x=qMixedDrive κ p) (imag : qMixedDrive κ y=qMixedDrive κ q) :
    (∀ r,R<r → u r=h r ∧ v r=k r) ∧ x=p ∧ y=q := by
  have drive (i j : QBFTrace) (H : qMixedDrive κ i=qMixedDrive κ j) : qMixedDrive κ (i.lin 1 (-1) j)=0:=by
    unfold qMixedDrive QBFTrace.lin at *; dsimp; linarith only [H]
  have Z:=kernel (X.lin Y 1 (-1)) (drive _ _ real) (drive _ _ imag)
  have Eq (r : ℝ) (a : R<r) : u r=h r ∧ v r=k r:=by simpa [qWaveLin,sub_eq_add_neg,←sub_eq_zero] using Z r a
  exact ⟨Eq,qDriven_equal_field_trace M X.realUV Y.realUV (fun _ a=>(Eq _ a).1),
    qDriven_equal_field_trace M X.imagUV Y.imagUV (fun _ a=>(Eq _ a).2)⟩

/-- Existence for every boundary drive given *one* driven seed. The
coefficient is just the inverse complex source amplitude, so no
separate profile family is assumed to span the boundary data. -/
theorem qDriven_range_from_seed (X : QDrivenCandidate R μ s ω D F U u v x y) (B : qMixedDriveSquare κ x y≠0) (jx jy : ℝ) :
    ∃ u' v' x' y',QDrivenCandidate R μ s ω D F U u' v' x' y' ∧ qMixedDrive κ x'=jx ∧ qMixedDrive κ y'=jy := by
  let a:=qMixedDrive κ x; let b:=qMixedDrive κ y; let n:=qMixedDriveSquare κ x y
  let c:=(jx*a+jy*b)/n; let d:=(jy*a-jx*b)/n
  have j₁:c*a-d*b=jx:=by dsimp only [c,d,n]; field_simp [B]; unfold qMixedDriveSquare; dsimp [a,b]; ring
  have j₂:d*a+c*b=jy:=by dsimp only [c,d,n]; field_simp [B]; unfold qMixedDriveSquare; dsimp [a,b]; ring
  refine ⟨_,_,_,_,X.scale c d,?_,?_⟩
  · dsimp only [a,b,qMixedDrive] at j₁; unfold qMixedDrive QBFTrace.lin; dsimp; linear_combination j₁
  · dsimp only [a,b,qMixedDrive] at j₂; unfold qMixedDrive QBFTrace.lin; dsimp; linear_combination j₂

theorem actual_ordered_retarded_uniqueness {μ g γ : ℝ} (M : 0<μ) (G : 0≤g) (Y : 0<γ) :
    ∀ᶠ a : ℝ in 𝓝[≠]0,∀ {s ω : ℝ},(0<s ∨ (s=0 ∧ ω≠0)) →
      QDrivenNoKernel (qTR g γ a) μ (qCritical μ) s ω (qThermalHessianD g γ a) (qThermalHessianF g γ a) (qThermalHessianU g γ a) := by
  filter_upwards [actual_thermal_jacobi_reference M Y.ne' g,fixed_boundary_above_transverse M G Y,
    eventually_nhdsWithin_of_eventually_nhds (actual_ordered_optical_end g γ),
    eventually_nhdsWithin_of_eventually_nhds (actual_ordered_transfer_regular g γ)] with a A K N reg
  intro s ω F; rcases F with S|⟨rfl,O⟩
  · exact qDriven_growing_kernel N A K.le S
  · exact qDriven_oscillatory_kernel N A reg O

#print axioms qDriven_fixed_source_unique
#print axioms qDriven_range_from_seed
end
end AdS4CFT3.Scalar.Thermal
