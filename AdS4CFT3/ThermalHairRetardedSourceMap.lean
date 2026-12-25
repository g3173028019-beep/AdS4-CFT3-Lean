import AdS4CFT3.ThermalHairDrivenUniqueness

/-!
# Conditional construction of the scalar retarded boundary operator

At a fixed nonstatic frequency use a single nonzero driven candidate as
a reference. Complex multiplication creates every other driven solution
and the no-kernel theorem forces agreement with every admissible field
on the exterior. In particular the susceptibility inferred from the BF
trace is an observable independent of which ingoing profile was used
to calculate it. No construction of an ingoing seed from scratch is
silently assumed.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

variable {R μ κ s ω : ℝ} {D F U u v h k : ℝ→ℝ} {x y p q : QBFTrace}

def qDriveScaleReal (κ : ℝ) (x y : QBFTrace) (jx jy : ℝ) :=
  (jx*qMixedDrive κ x+jy*qMixedDrive κ y)/qMixedDriveSquare κ x y
def qDriveScaleImag (κ : ℝ) (x y : QBFTrace) (jx jy : ℝ) :=
  (jy*qMixedDrive κ x-jx*qMixedDrive κ y)/qMixedDriveSquare κ x y

lemma qDriven_scaled_readout (B : qMixedDriveSquare κ x y≠0) (jx jy : ℝ) :
    let c:=qDriveScaleReal κ x y jx jy; let d:=qDriveScaleImag κ x y jx jy
    qMixedDrive κ (x.lin c (-d) y)=jx ∧ qMixedDrive κ (x.lin d c y)=jy ∧
    (x.lin c (-d) y).source=qMixedSusceptReal κ x y*jx-qMixedSusceptImag κ x y*jy ∧
    (x.lin d c y).source=qMixedSusceptImag κ x y*jx+qMixedSusceptReal κ x y*jy := by
  have drive (a b : ℝ) : qMixedDrive κ (x.lin a b y)=a*qMixedDrive κ x+b*qMixedDrive κ y:=by
    unfold qMixedDrive QBFTrace.lin; dsimp; ring
  dsimp only
  rw [drive,drive]
  unfold qDriveScaleReal qDriveScaleImag qMixedSusceptReal qMixedSusceptImag QBFTrace.lin; dsimp only
  constructor
  · field_simp [B]; unfold qMixedDriveSquare; ring
  constructor
  · field_simp [B]; unfold qMixedDriveSquare; ring
  constructor <;> ring

/-- Full exterior profile as well as boundary amplitudes: any driven
solution equals the real and imaginary parts of the same rescaled seed. -/
theorem qDriven_recover_solution (M : 0<μ) (kernel : QDrivenNoKernel R μ κ s ω D F U)
    (X : QDrivenCandidate R μ s ω D F U u v x y) (B : qMixedDriveSquare κ x y≠0)
    (Z : QDrivenCandidate R μ s ω D F U h k p q) :
    let jx:=qMixedDrive κ p;let jy:=qMixedDrive κ q
    let c:=qDriveScaleReal κ x y jx jy;let d:=qDriveScaleImag κ x y jx jy
    (∀ r,R<r → h r=c*u r-d*v r ∧ k r=d*u r+c*v r) ∧
    p.source=qMixedSusceptReal κ x y*jx-qMixedSusceptImag κ x y*jy ∧
    q.source=qMixedSusceptImag κ x y*jx+qMixedSusceptReal κ x y*jy := by
  let jx:=qMixedDrive κ p;let jy:=qMixedDrive κ q
  let c:=qDriveScaleReal κ x y jx jy;let d:=qDriveScaleImag κ x y jx jy
  obtain ⟨rx,ry,a,b⟩:=qDriven_scaled_readout B jx jy
  obtain ⟨field,p0,q0⟩:=qDriven_fixed_source_unique M kernel Z (X.scale c d) rx.symm ry.symm
  refine ⟨?_,(congrArg QBFTrace.source p0).trans a,(congrArg QBFTrace.source q0).trans b⟩
  intro r e
  simpa only [qWaveLin,neg_mul,←sub_eq_add_neg] using field r e

structure QRetardedOperator (R μ κ s ω : ℝ) (D F U : ℝ→ℝ) (χR χI : ℝ) : Prop where
  existsDrive : ∀ jx jy : ℝ,∃ h k p q,QDrivenCandidate R μ s ω D F U h k p q ∧ qMixedDrive κ p=jx ∧ qMixedDrive κ q=jy
  response : ∀ {u v : ℝ→ℝ} {p q : QBFTrace},QDrivenCandidate R μ s ω D F U u v p q →
    p.source=χR*qMixedDrive κ p-χI*qMixedDrive κ q ∧ q.source=χI*qMixedDrive κ p+χR*qMixedDrive κ q

theorem qRetarded_from_seed (M : 0<μ) (kernel : QDrivenNoKernel R μ κ s ω D F U)
    (X : QDrivenCandidate R μ s ω D F U u v x y) (B : qMixedDriveSquare κ x y≠0) :
    QRetardedOperator R μ κ s ω D F U (qMixedSusceptReal κ x y) (qMixedSusceptImag κ x y) :=
  ⟨qDriven_range_from_seed X B,fun Z=>(qDriven_recover_solution M kernel X B Z).2⟩

lemma QRetardedOperator.unique {a b c d : ℝ} (A : QRetardedOperator R μ κ s ω D F U a b)
    (B : QRetardedOperator R μ κ s ω D F U c d) : a=c ∧ b=d := by
  obtain ⟨_,_,_,_,solution,jx,jy⟩:=A.existsDrive 1 0
  obtain ⟨ux,uy⟩:=A.response solution; obtain ⟨wx,wy⟩:=B.response solution
  simpa only [jx,jy,mul_one,mul_zero,sub_zero,add_zero] using And.intro (ux.symm.trans wx) (uy.symm.trans wy)

theorem actual_ordered_retarded_from_one_seed {μ g γ : ℝ} (M : 0<μ) (G : 0≤g) (Y : 0<γ) :
    ∀ᶠ a : ℝ in 𝓝[≠]0,∀ {s ω : ℝ} {u v : ℝ→ℝ} {x y : QBFTrace}, (0<s ∨ (s=0 ∧ ω≠0)) →
      QDrivenCandidate (qTR g γ a) μ s ω (qThermalHessianD g γ a) (qThermalHessianF g γ a) (qThermalHessianU g γ a) u v x y →
      qMixedDriveSquare (qCritical μ) x y≠0 →
      QRetardedOperator (qTR g γ a) μ (qCritical μ) s ω (qThermalHessianD g γ a) (qThermalHessianF g γ a) (qThermalHessianU g γ a)
        (qMixedSusceptReal (qCritical μ) x y) (qMixedSusceptImag (qCritical μ) x y) := by
  filter_upwards [actual_ordered_retarded_uniqueness M G Y] with a ker
  intro s ω u v x y sω Q J; exact qRetarded_from_seed M (ker sω) Q J

#print axioms qDriven_recover_solution
#print axioms actual_ordered_retarded_from_one_seed
end
end AdS4CFT3.Scalar.Thermal
