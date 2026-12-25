import AdS4CFT3.ThermalHairJostBackground

/-!
# The constructed exterior seed solves the finite-hair differential pencil

Differentiate the already constructed integral equations. In advanced
time the frequency-dependent source is U−2zr and the drag acts on the
radial derivative. Neither the differential equation nor the existence
of a single retarded seed was postulated in the path space.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Jost
open Set Filter
open scoped Topology

variable {R b c M k U0 : ℝ} {w V h : ℝ→ℂ} {p S U τ : ℝ→ℝ} {z a : ℂ}

lemma Solves.field_jet (A : Patch R b c M w V p) (H : Solves R b w V p a h) {x : ℝ} (e : x∈Ioo R b) :
    HasDerivAt h (inner R b w V h x/(w x*(p x:ℂ))) x := by
  apply ((A.integral_jet H.continuous e).const_add a).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds e.1 e.2] with y q using H.equation y ⟨q.1.le,q.2.le⟩

def momentum (p : ℝ→ℝ) (h : ℝ→ℂ) (x : ℝ) := (p x:ℂ)*deriv h x

lemma Solves.momentum_value (A : Patch R b c M w V p) (H : Solves R b w V p a h) {x : ℝ} (e : x∈Ioo R b) :
    momentum p h x=inner R b w V h x/w x := by
  have i:x∈Ioc R b:=⟨e.1,e.2.le⟩
  rw [momentum,(H.field_jet A e).deriv]
  field_simp [A.nonzero x i,Complex.ofReal_ne_zero.mpr (A.positive i).ne']

structure Master (R : ℝ) (z : ℂ) (S U : ℝ→ℝ) (h : ℝ→ℂ) : Prop where
  field : ∀ x,R<x → DifferentiableAt ℝ h x
  kg : ∀ x,R<x → HasDerivAt (momentum (principal S) h)
    (load z U x*h x-2*z*(x:ℂ)^2*deriv h x) x

lemma ExteriorSeed.master (G : Background R k U0 S U τ) (H : 0≤z.re)
    (Q : ExteriorSeed R (phase z τ) (load z U) (principal S) a h) :
    Master R z S U h := by
  have d (x : ℝ) (x0 : R<x) : ∃ b c M : ℝ,x<b ∧ Patch R b c M (phase z τ) (load z U) (principal S):=by
    have B:R<x+1:=x0.trans (lt_add_one _)
    obtain ⟨c,M,A⟩:=G.admissible H _ B
    exact ⟨x+1,c,M,lt_add_one _,A⟩
  constructor
  · intro x x0; obtain ⟨b,c,M,e,A⟩:=d x x0
    exact ((Q.slab b A.width).field_jet A ⟨x0,e⟩).differentiableAt
  · intro x x0
    obtain ⟨b,c,M,e,A⟩:=d x x0
    let e0:x∈Ioo R b:=⟨x0,e⟩
    have J:=Q.slab b A.width
    have w0:=A.nonzero x ⟨x0,e.le⟩
    have p0:=Complex.ofReal_ne_zero.mpr (A.positive (show x∈Ioc R b from ⟨x0,e.le⟩)).ne'
    have sn:=Complex.ofReal_ne_zero.mpr (G.positive x x0).ne'
    have V:HasDerivAt (fun y=>inner R b (phase z τ) (load z U) h y/phase z τ y)
         ((phase z τ x*(load z U x*h x)*phase z τ x-
           inner R b (phase z τ) (load z U) h x*(phase z τ x*(2*z*(S x:ℂ)⁻¹)))/(phase z τ x)^2) x :=
      (A.inner_jet J.continuous e0).fun_div (G.phase_jet x0) w0
    apply (V.congr_of_eventuallyEq ?_).congr_deriv
    · rw [(J.field_jet A e0).deriv]
      have pr:(principal S x:ℂ)=(x:ℂ)^2*(S x:ℂ):=by unfold principal; push_cast; rfl
      field_simp [w0,p0,sn]; rw [pr]; ring
    · filter_upwards [Ioo_mem_nhds x0 e] with y q using J.momentum_value A q

theorem Background.exists_master_seed (G : Background R k U0 S U τ) (H : 0≤z.re) (a : ℂ) :
    ∃ h,ExteriorSeed R (phase z τ) (load z U) (principal S) a h ∧ Master R z S U h := by
  obtain ⟨h,J⟩:=global_seed (G.admissible H) a
  exact ⟨h,J,J.master G H⟩

#print axioms Background.exists_master_seed
end AdS4CFT3.Scalar.Thermal.Jost
