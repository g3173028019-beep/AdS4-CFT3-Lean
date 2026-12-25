import AdS4CFT3.ThermalHairShearHyperbolicHarmonics

/-!
# Descended co-closed angular eigenforms

The coefficient jets below are constrained by ordinary coordinate
HasDerivAt statements for the very same component functions. In particular
the derivative of div V vanishes by differentiating the actual co-closure
identity; it is not an assumed curvature commutator. A descended one-form
obeys the covector transition law under the deck maps of the chosen
hyperbolic quotient. Existence of a compact quotient and a global spectrum
are not inferred solely from the local chart, exactly as in the original
background. This module applies to each nonzero eigenform supplied on it.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.HorizonVector

abbrev Component := ℝ → ℝ → ℝ

structure ComponentC2 where
  val : Component
  y : Component
  x : Component
  yy : Component
  yx : Component
  xx : Component
  valY : ∀ t u,HasDerivAt (fun v=>val v u) (y t u) t
  valX : ∀ t u,HasDerivAt (val t) (x t u) u
  yY : ∀ t u,HasDerivAt (fun v=>y v u) (yy t u) t
  xY : ∀ t u,HasDerivAt (fun v=>x v u) (yx t u) t
  yX : ∀ t u,HasDerivAt (y t) (yx t u) u
  xX : ∀ t u,HasDerivAt (x t) (xx t u) u

structure Form where
  eta : ComponentC2
  xi : ComponentC2

def Form.jet (f : Form) (y x : ℝ) : Jet where
  v:=(f.eta.val y x,f.xi.val y x)
  y:=(f.eta.y y x,f.xi.y y x)
  x:=(f.eta.x y x,f.xi.x y x)
  yy:=(f.eta.yy y x,f.xi.yy y x)
  yx:=(f.eta.yx y x,f.xi.yx y x)
  xx:=(f.eta.xx y x,f.xi.xx y x)

def Form.div (f : Form) (y x : ℝ) :=
  f.eta.y y x+f.eta.val y x+f.xi.x y x/(Real.exp y)^2

lemma Form.div_eq (f : Form) (y x : ℝ) :
    f.div y x=divergence (Real.exp y) (f.jet y x) :=
  (divergence_formula (Real.exp_ne_zero y) (f.jet y x)).symm

theorem Form.div_y (f : Form) (y x : ℝ) :
    HasDerivAt (fun t=>f.div t x) (gradDiv (Real.exp y) (f.jet y x)).1 y := by
  apply (((f.eta.yY y x).add (f.eta.valY y x)).add
    ((f.xi.xY y x).div ((Real.hasDerivAt_exp y).pow 2) (pow_ne_zero _ (Real.exp_ne_zero y)))).congr_deriv
  simp [gradDiv,Form.jet] <;> field_simp <;> ring

theorem Form.div_x (f : Form) (y x : ℝ) :
    HasDerivAt (f.div y) (gradDiv (Real.exp y) (f.jet y x)).2 x := by
  exact (((f.eta.yX y x).add (f.eta.valX y x)).add
    ((f.xi.xX y x).div_const ((Real.exp y)^2))).congr_deriv (by rfl)

theorem Form.coclosed_gradient (f : Form) (c : ∀ y x,f.div y x=0) (y x : ℝ) :
    gradDiv (Real.exp y) (f.jet y x)=(0,0) := by
  have dy:= (f.div_y y x).deriv
  have dx:= (f.div_x y x).deriv
  rw [show (fun t=>f.div t x) = fun _=>0 from funext (fun t=>c t x),deriv_const] at dy
  rw [show f.div y = fun _=>0 from funext (c y),deriv_const] at dx
  exact Prod.ext dy.symm dx.symm

/-- A deck map in horocyclic coordinates, with its actual Jacobian.
The metric pullback identities express a local isometry of dy²+e²ʸdx². -/
structure DeckMap where
  Y : Component
  X : Component
  yy : Component
  yx : Component
  xy : Component
  xx : Component
  Yy : ∀ y x,HasDerivAt (fun t=>Y t x) (yy y x) y
  Yx : ∀ y x,HasDerivAt (Y y) (yx y x) x
  Xy : ∀ y x,HasDerivAt (fun t=>X t x) (xy y x) y
  Xx : ∀ y x,HasDerivAt (X y) (xx y x) x
  metricY : ∀ y x,(yy y x)^2+(Real.exp (Y y x))^2*(xy y x)^2=1
  metricX : ∀ y x,(yx y x)^2+(Real.exp (Y y x))^2*(xx y x)^2=(Real.exp y)^2
  orthogonal : ∀ y x,yy y x*yx y x+(Real.exp (Y y x))^2*xy y x*xx y x=0
  oriented : ∀ y x,0<yy y x*xx y x-yx y x*xy y x

def DeckMap.pull (T : DeckMap) (y x : ℝ) (v : Pair) : Pair :=
  (T.yy y x*v.1+T.xy y x*v.2,T.yx y x*v.1+T.xx y x*v.2)

/-- Fiberwise descent under the actual deck transformations; in
particular arbitrary plane waves in horocyclic x are not assumed to descend. -/
def Descends {Γ : Type*} (T : Γ→DeckMap) (f : Form) :=
  ∀ γ y x,(f.jet y x).v=(T γ).pull y x (f.jet ((T γ).Y y x) ((T γ).X y x)).v

structure Admissible {Γ : Type*} (T : Γ→DeckMap) (lam : ℝ) (f : Form) : Prop where
  descended : Descends T f
  nonzero : ∃ y x,(f.jet y x).v≠(0,0)
  coclosed : ∀ y x,f.div y x=0
  hodge : ∀ y x,hodgeLaplace (Real.exp y) (f.jet y x)=mulPair lam (f.jet y x).v
  nonneg : 0≤lam

def axialMass (lam : ℝ) := lam+2
def radialParameter (lam : ℝ) := Real.sqrt (axialMass lam)

variable {Γ : Type*} {T : Γ→DeckMap} {lam : ℝ} {f : Form}

lemma Admissible.angular_rough (H : Admissible T lam f) (y x : ℝ) :
    connectionLaplace (Real.exp y) (f.jet y x)=mulPair (-(lam+1)) (f.jet y x).v :=
  rough_eigenvalue (Real.exp_ne_zero _) _ (H.hodge y x)

theorem Admissible.angular_axial (H : Admissible T lam f) (y x : ℝ) :
    divStrain (Real.exp y) (f.jet y x)=mulPair (-(axialMass lam)) (f.jet y x).v :=
  axial_mass_of_hodge (Real.exp_ne_zero _) _ (f.coclosed_gradient H.coclosed y x) (H.hodge y x)

theorem Admissible.mass_gap (H : Admissible T lam f) :
    2≤axialMass lam ∧ (radialParameter lam)^2=axialMass lam ∧ Real.sqrt 2≤radialParameter lam := by
  have p:2≤axialMass lam:=by unfold axialMass; linarith [H.nonneg]
  exact ⟨p,Real.sq_sqrt (by linarith),Real.sqrt_le_sqrt p⟩

theorem Admissible.no_global_exception (H : Admissible T lam f) :
    ¬∀ y x,divStrain (Real.exp y) (f.jet y x)=(0,0) := by
  obtain ⟨y,x,nz⟩:=H.nonzero
  exact fun e=>not_exceptional (Real.exp_ne_zero _) H.nonneg _
    (f.coclosed_gradient H.coclosed y x) (H.hodge y x) nz (e y x)

/-- On the harmonic one-form sector the gravitational angular mass is
exactly two; the absence of a zero-vector-mass sector is not absence of
cohomological modes. No claim of computing their multiplicity here. -/
theorem harmonic_sector {f : Form} (H : Admissible T 0 f) :
    (∀ y x,divStrain (Real.exp y) (f.jet y x)=mulPair (-2) (f.jet y x).v) ∧
    radialParameter 0=Real.sqrt 2 := by
  exact ⟨fun y x=>by simpa [axialMass] using H.angular_axial y x,by simp [radialParameter,axialMass]⟩

/-- The only global input in positivity may equivalently be supplied
as the integrated Hodge Green identity on the given closed surface. -/
theorem eigen_nonneg_of_green {lam norm2 exactEnergy coexactEnergy : ℝ}
    (N : 0<norm2) (D : 0≤exactEnergy) (C : 0≤coexactEnergy)
    (green : lam*norm2=exactEnergy+coexactEnergy) : 0≤lam := by
  apply nonneg_of_mul_nonneg_left _ N
  rw [green]; exact add_nonneg D C

#print axioms Admissible.angular_axial
#print axioms Admissible.no_global_exception
end AdS4CFT3.Scalar.Thermal.HorizonVector
