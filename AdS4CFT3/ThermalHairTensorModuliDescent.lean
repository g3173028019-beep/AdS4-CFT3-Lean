import AdS4CFT3.ThermalHairTensorModuliAngular
import AdS4CFT3.ThermalHairShearSurfaceOrientation

/-!
# A true rank-two tensor mode on the specified compact quotient

The covariant tensor descends via both Jacobian slots, not via the
one-form or scalar pullback law. The pullback by each actual oriented
hyperbolic isometry preserves trace-freeness; hence the two independent
components determine the third across all deck identifications. The
existence, genus and dimension of the moduli space of a specified
quotient are not assumed as three extra scalar mode equations.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.TensorModuli
open HorizonVector

def pullSym (g : DeckMap) (y x : ℝ) (T : Sym2) : Sym2 :=
  let a:=g.yy y x; let b:=g.yx y x; let c:=g.xy y x; let d:=g.xx y x
  ⟨a^2*T.yy+2*a*c*T.yx+c^2*T.xx,a*b*T.yy+(a*d+b*c)*T.yx+c*d*T.xx,
    b^2*T.yy+2*b*d*T.yx+d^2*T.xx⟩

theorem pull_preserves_trace (g : DeckMap) (y x : ℝ) (T : Pair) :
    let h:=pullSym g y x (tensor (Real.exp (g.Y y x)) T)
    h.xx= -(Real.exp y)^2*h.yy := by
  obtain ⟨_,D,B⟩:=rotation_relations (Real.exp_pos _) (Real.exp_pos _)
    (g.metricY y x) (g.metricX y x) (g.orthogonal y x) (g.oriented y x)
  have d:g.xx y x=Real.exp y*g.yy y x/Real.exp (g.Y y x):=by
    apply (eq_div_iff (Real.exp_ne_zero _)).mpr;linear_combination D
  dsimp [pullSym,tensor]
  rw [d,B]
  field_simp [Real.exp_ne_zero];ring

def sectionTensor (F : Form) (y x : ℝ) := tensor (Real.exp y) (F.jet y x).v

structure Mode {Γ : Type*} (T : Γ→DeckMap) (F : Form) : Prop where
  nonzero : ∃ y x,(F.jet y x).v≠(0,0)
  transverse : ∀ y x,chartDiv F y x=(0,0)
  descended : ∀ γ y x,sectionTensor F y x=pullSym (T γ) y x (sectionTensor F ((T γ).Y y x) ((T γ).X y x))

theorem mode_full_descent {Γ : Type*} {T : Γ→DeckMap} {F : Form}
    (pair : ∀ γ y x,
      let h:=pullSym (T γ) y x (sectionTensor F ((T γ).Y y x) ((T γ).X y x))
      (F.jet y x).v=(h.yy,h.yx)) (γ : Γ) (y x : ℝ) :
    sectionTensor F y x=pullSym (T γ) y x (sectionTensor F ((T γ).Y y x) ((T γ).X y x)) := by
  let h:=pullSym (T γ) y x (sectionTensor F ((T γ).Y y x) ((T γ).X y x))
  have eq:(F.jet y x).v=(h.yy,h.yx):=pair γ y x
  have xx:h.xx= -(Real.exp y)^2*h.yy:=pull_preserves_trace (T γ) y x _
  change tensor (Real.exp y) (F.jet y x).v=h
  rw [eq]
  cases e:h with
  | mk a b c =>
    rw [e] at xx;dsimp at xx;subst c;rfl

theorem Mode.curvature {Γ : Type*} {T : Γ→DeckMap} {F : Form} (M : Mode T F) (y x : ℝ) :
    codazzi (Real.exp y) (F.jet y x)=(0,0) ∧
    rough (Real.exp y) (F.jet y x)=mulPair (-2) (F.jet y x).v ∧
    lichnerowicz (Real.exp y) (F.jet y x)=mulPair (-2) (F.jet y x).v := by
  refine ⟨?_,hyperbolic_rough F M.transverse y x,tensor_eigenvalue F M.transverse y x⟩
  rw [transverse_codazzi (Real.exp_ne_zero _),show divergence (Real.exp y) (F.jet y x)=(0,0) from M.transverse y x]
  simp

/-- An actual normalized constant radial tensor deformation does not
vanish as boundary conformal metric: this is not a normalizable zero
mode, since its angular tensor is not identically zero. -/
theorem Mode.nonzero_boundary_metric {Γ : Type*} {T : Γ→DeckMap} {F : Form} (M : Mode T F) :
    ∃ y x,(sectionTensor F y x).yy≠0 ∨ (sectionTensor F y x).yx≠0 := by
  obtain ⟨y,x,n⟩:=M.nonzero
  by_cases a:(F.jet y x).v.1=0
  · exact ⟨y,x,Or.inr (fun b=>n (Prod.ext a b))⟩
  · exact ⟨y,x,Or.inl a⟩

#print axioms Mode.curvature
end AdS4CFT3.Scalar.Thermal.TensorModuli
