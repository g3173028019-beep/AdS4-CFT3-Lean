import AdS4CFT3.AdSSpinConnection
import AdS4CFT3.LensKillingSpinors
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The rigid spinor factors live on the actual unwrapped AdS hyperboloid
and the free lens cover. Positive-radius Freund-Rubin Killing equations
are imposed in both factors, together with the internal reality, chirality
and deck action. Evaluation gives all solutions, not just examples. -/
noncomputable section
namespace AdS4CFT3.GlobalKillingSpinors
open Geometry Geometry.GlobalTime GravitinoClifford AdSSpinConnection
open HopfClifford HopfSpinCover HopfMajorana Gravity
abbrev SpaceTime := ℝ × Spatial
def line (p w : SpaceTime) (t : ℝ) : SpaceTime := p+t • w
def position (L : ℝ) (p : SpaceTime) : Ambient := (globalProjection L p).val
def normal (L : ℝ) (p : SpaceTime) : Ambient := L⁻¹ • position L p
def velocity (L : ℝ) (p w : SpaceTime) (t : ℝ) : Ambient := deriv (fun r => position L (line p w r)) t

theorem normal_time (L : ℝ) (hL : L≠0) (p : SpaceTime) : B (normal L p) (normal L p) = -1 := by
  have he : B (position L p) (position L p) = -L^2 := (globalProjection L p).property
  rw [normal,B_smul,he];field_simp

theorem worldLine_differentiable (L : ℝ) (hL : 0<L) (p w : SpaceTime) (t : ℝ) :
    DifferentiableAt ℝ (fun r => position L (line p w r)) t := by
  have hnorm : DifferentiableAt ℝ (fun r : ℝ => toradius L (line p w r).2) t := by
    unfold toradius;apply DifferentiableAt.sqrt
    · simp only [normSq3,line,Prod.snd_add,Prod.smul_snd,Pi.add_apply,Pi.smul_apply,smul_eq_mul];fun_prop
    · dsimp [normSq3];positivity
  apply differentiableAt_pi.mpr;intro i
  fin_cases i <;>
    simp only [position,globalProjection,globalPoint,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_succ,Circle.coe_exp,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,Fin.isValue]
  · apply hnorm.mul;change DifferentiableAt ℝ (fun r : ℝ => Real.cos (p.1+r*w.1)) t;fun_prop
  · apply hnorm.mul;change DifferentiableAt ℝ (fun r : ℝ => Real.sin (p.1+r*w.1)) t;fun_prop
  all_goals dsimp [line];fun_prop

theorem normal_derivative (L : ℝ) (hL : 0<L) (p w : SpaceTime) (t : ℝ) :
    HasDerivAt (fun r => normal L (line p w r)) (L⁻¹ • velocity L p w t) t :=
  ((worldLine_differentiable L hL p w t).hasDerivAt).const_smul L⁻¹

theorem metric_derivative {n y : ℝ → Ambient} {nd yd : Ambient} {t : ℝ}
    (hn : HasDerivAt n nd t) (hy : HasDerivAt y yd t) :
    HasDerivAt (fun r => B (n r) (y r)) (B nd (y t)+B (n t) yd) t := by
  have prod (i : Fin 5) := (hasDerivAt_pi.mp hn i).fun_mul (hasDerivAt_pi.mp hy i)
  convert (((((prod 0).neg.sub (prod 1)).add (prod 2)).add (prod 3)).add (prod 4)) using 1 <;>
    first | rfl | (dsimp [B];ring)

theorem worldLine_tangent (L : ℝ) (hL : 0<L) (p w : SpaceTime) (t : ℝ) :
    B (normal L (line p w t)) (velocity L p w t)=0 := by
  let X := fun r => position L (line p w r)
  let v := velocity L p w t
  have hx : HasDerivAt X v t := (worldLine_differentiable L hL p w t).hasDerivAt
  have eqn := (metric_derivative hx hx).deriv
  have hh (r : ℝ) : B (X r) (X r) = -L^2 := (globalProjection L (line p w r)).property
  simp_rw [hh] at eqn
  rw [B_symmetric v (X t)] at eqn;simp only [deriv_const'] at eqn
  have h0 : B (X t) v=0 := by linarith
  change B (L⁻¹ • X t) v=0
  have he:= B_smul L⁻¹ 1 (X t) v;simpa [h0] using he

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
abbrev World (W : Type*) := Fiber → W
def act (M : RMat) (v : World W) : World W := fun i => ∑ j, M i j • v j

theorem act_scalar (a : ℝ) (M : RMat) (v : World W) : act (a • M) v = a • act M v := by
  funext i;simp only [act,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul]

/-- The positive real AdS Killing equation using the effective Lorentz
gamma whose frame value is γ_m J. Directions come from the derivative
of the global covering projection (including unwrapped time). -/
def Killing (L : ℝ) (ψ : SpaceTime → World W) : Prop :=
  ∀ p w t, ∃ vd : World W,
    HasDerivAt (fun r => ψ (line p w r)) vd t ∧
      vd+act (term L (normal L (line p w t)) (velocity L p w t)) (ψ (line p w t)) =
        (2*L)⁻¹ • act (effective (normal L (line p w t)) (velocity L p w t)) (ψ (line p w t))

theorem external_constant (L : ℝ) (ψ : SpaceTime → World W) :
    Killing L ψ ↔ ∀ p, ψ p=ψ 0 := by
  constructor
  · intro hh p;let f:=fun r => ψ (line (0:SpaceTime) p r)
    have hd (t : ℝ) : HasDerivAt f 0 t := by
      obtain ⟨v,hv,he⟩:=hh 0 p t
      rw [term,act_scalar] at he;exact (add_eq_right.mp he) ▸ hv
    have h := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) 1 0
    simpa [f,line] using h
  · intro h p w t;refine ⟨0,?_,?_⟩
    · simp_rw [h (line p w _)];exact hasDerivAt_const _ _
    · rw [zero_add,term,act_scalar]

abbrev Field := SpaceTime → SevenSphere → World Spinor

/-- The product supersymmetry parameter need not be a single simple
tensor; arbitrary fields and all four independent external components are
included. Internal `Physical` means the actual Killing equation on all
chart lines plus deck equivariance, chirality and Majorana reality. -/
def ProductKilling (L : ℝ) (k : ℕ) (q : ℤ) (ψ : Field) : Prop :=
  (∀ s : SevenSphere, Killing L (fun p => ψ p s)) ∧
    ∀ p i, LensKillingSpinors.Physical (2*L) k q (fun s => ψ p s i)

theorem product_iff (L : ℝ) (k : ℕ) (q : ℤ) (ψ : Field) :
    ProductKilling L k q ψ ↔ (∀ p s, ψ p s=ψ 0 s) ∧
      ∀ i, LensKillingSpinors.Physical (2*L) k q (fun s => ψ 0 s i) := by
  constructor
  · rintro ⟨hx,hi⟩;exact ⟨fun p s => (external_constant L _).mp (hx s) p,hi 0⟩
  · rintro ⟨hx,hi⟩;refine ⟨fun s => (external_constant L _).mpr (fun p => hx p s),?_⟩
    intro p i;convert hi i using 1;funext s;rw [hx p s]

def solutions (L : ℝ) (k : ℕ) (q : ℤ) : Submodule ℝ Field where
  carrier := {ψ | ProductKilling L k q ψ}
  zero_mem' := (product_iff _ _ _ _).mpr ⟨fun _ _ => rfl,fun _ => (LensKillingSpinors.solutionSpace _ _ _).zero_mem⟩
  add_mem' {x y} hx hy := by
    obtain ⟨xc,xi⟩:=(product_iff _ _ _ _).mp hx;obtain ⟨yc,yi⟩:=(product_iff _ _ _ _).mp hy
    exact (product_iff _ _ _ _).mpr ⟨fun p s => congrArg₂ (·+·) (xc p s) (yc p s),
      fun i => (LensKillingSpinors.solutionSpace _ _ _).add_mem (xi i) (yi i)⟩
  smul_mem' r x hx := by
    obtain ⟨xc,xi⟩:=(product_iff _ _ _ _).mp hx
    exact (product_iff _ _ _ _).mpr ⟨fun p s => congrArg (r • ·) (xc p s),
      fun i => (LensKillingSpinors.solutionSpace _ _ _).smul_mem r (xi i)⟩

def evaluation (L : ℝ) (k : ℕ) (q : ℤ) : solutions L k q ≃ₗ[ℝ] (Fiber → LensKillingSpinors.solutionSpace (2*L) k q) where
  toFun ψ i := ⟨fun s => ψ.val 0 s i,((product_iff _ _ _ _).mp ψ.property).2 i⟩
  invFun v := ⟨fun _ s i => (v i).val s,(product_iff _ _ _ _).mpr ⟨fun _ _ => rfl,fun i => (v i).property⟩⟩
  left_inv ψ := Subtype.ext (funext fun p => funext fun s => (((product_iff _ _ _ _).mp ψ.property).1 p s).symm)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

local instance internalFinite (R : ℝ) (k : ℕ) (q : ℤ) :
    Module.Finite ℝ (LensKillingSpinors.solutionSpace R k q) :=
  Module.Finite.equiv (LensKillingSpinors.evaluation R k q).symm

/-- Geometric real Killing fields in the Freund–Rubin factor equations on
the universal-time cover. This is a bulk supergravity calculation, not an
independent construction of interacting SCFT supercharges. -/
theorem standard_supercharges (L : ℝ) (k : ℕ) [NeZero k] :
    Module.finrank ℝ (solutions L k 0)=if k≤2 then 32 else 24 := by
  rw [(evaluation L k 0).finrank_eq,Module.finrank_pi_fintype]
  simp only [LensKillingSpinors.standard_killing_dimension];split_ifs <;> simp [Fiber]

theorem alternate_supercharges (L : ℝ) (m : ℕ) [NeZero (2*m)] :
    Module.finrank ℝ (solutions L (2*m) (m:ℤ))=if m=2 then 8 else 0 := by
  rw [(evaluation L _ _).finrank_eq,Module.finrank_pi_fintype]
  simp only [LensKillingSpinors.alternate_killing_dimension];split_ifs <;> simp [Fiber]

end AdS4CFT3.GlobalKillingSpinors
#print axioms AdS4CFT3.GlobalKillingSpinors.standard_supercharges
#print axioms AdS4CFT3.GlobalKillingSpinors.alternate_supercharges
