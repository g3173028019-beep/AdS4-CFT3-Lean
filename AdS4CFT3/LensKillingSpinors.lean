import AdS4CFT3.SphereSpinDerivatives
import AdS4CFT3.HopfMajorana
import AdS4CFT3.SphereAtlas
import Mathlib.Analysis.Calculus.MeanValue

/-! Actual real, equivariant positive-chirality round Killing spinor fields.
The Killing equation in the ambient spin frame is tested on every straight
line in every stereographic chart, with real derivatives and the previously
verified metric-compatible spin connection.  Covering-space equivariance is
the associated-bundle model for quotient spinor sections. -/
noncomputable section
namespace AdS4CFT3.LensKillingSpinors
open Gravity FluxForms SphereChartGeneral LensHarmonicModes SphereAtlas
open HopfClifford HopfSpinCover HopfMajorana SphereSpinConnection SphereSpinDerivatives

local instance : MulAction Circle SevenSphere :=
  inferInstanceAs (MulAction (Metric.sphere (0:ℂ) 1) (Metric.sphere (0:Transverse) 1))

def normal (s : SevenSphere) (a : Axis) : ℝ := coords s (a.2,a.1)
def curve (e : Frame) (y w : Coord 7) (t : ℝ) : SevenSphere := sphereChart e (y+t • w)
def velocity (R : ℝ) (e : Frame) (y w : Coord 7) (t : ℝ) : Vec :=
  R • deriv (fun r => normal (curve e y w r)) t

theorem normal_unit (s : SevenSphere) : dot (normal s) (normal s)=1 := by
  have h := EuclideanSpace.norm_sq_eq s.val
  rw [mem_sphere_zero_iff_norm.mp s.property,one_pow] at h
  simp only [Complex.sq_norm,Complex.normSq_apply] at h
  simp only [dot,normal,coords,Fintype.sum_prod_type,Fintype.sum_bool,Bool.false_eq_true,if_false,if_true]
  simpa [add_comm] using h.symm

private theorem normal_chart (e : Frame) (y : Coord 7) (a : Axis) :
    normal (sphereChart e y) a=position y (e (a.2,a.1)) := by rcases a with ⟨j,b⟩;cases b <;> rfl

private theorem line_B (y w : Coord 7) (t : ℝ) :
    DifferentiableAt ℝ (fun r : ℝ => B (y+r • w)) t := by
  unfold B;apply DifferentiableAt.div
  · fun_prop
  · change DifferentiableAt ℝ (fun r : ℝ => 1+∑ i, (y i+r*w i)^2) t
    fun_prop
  · exact (pos (y+t • w)).ne'

theorem normal_hasDerivAt (R : ℝ) (hR : R≠0) (e : Frame) (y w : Coord 7) (t : ℝ) :
    HasDerivAt (fun r => normal (curve e y w r)) (R⁻¹ • velocity R e y w t) t := by
  rw [velocity,smul_smul,inv_mul_cancel₀ hR,one_smul]
  apply DifferentiableAt.hasDerivAt;apply differentiableAt_pi.mpr;intro a
  simp only [curve,normal_chart]
  generalize e (a.2,a.1)=i;cases i using Fin.cases with
  | zero => simp only [position_zero];exact (line_B y w t).sub_const 1
  | succ i => simp only [position_succ];apply (line_B y w t).mul
              simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul];fun_prop

theorem velocity_tangent (R : ℝ) (hR : R≠0) (e : Frame) (y w : Coord 7) (t : ℝ) :
    dot (normal (curve e y w t)) (velocity R e y w t)=0 := by
  let f := fun r => normal (curve e y w r)
  let X := velocity R e y w t
  have hd : HasDerivAt f (R⁻¹ • X) t := normal_hasDerivAt R hR e y w t
  have h := (dot_derivative hd hd).deriv
  have hu (r : ℝ) : dot (f r) (f r)=1 := normal_unit _
  simp_rw [hu] at h
  have comm (a b : Vec) : dot a b=dot b a := by simp [dot,mul_comm]
  rw [comm (f t) _,dot_smul_left] at h
  simp only [deriv_const'] at h
  have hz : R⁻¹*dot X (f t)=0 := by linarith
  exact (comm (f t) X).trans ((mul_eq_zero.mp hz).resolve_left (inv_ne_zero hR))

/-- Positive sign in the spinorial Gauss convention, κ=+1/(2R). -/
def Killing (R : ℝ) (ψ : SevenSphere → Spinor) : Prop :=
  ∀ (e : Frame) (y w : Coord 7) (t : ℝ), ∃ vd : Spinor,
    HasDerivAt (fun r => ψ (curve e y w r)) vd t ∧
    nabla R (normal (curve e y w t)) (velocity R e y w t) (ψ (curve e y w t)) vd =
      ((2*(R:ℂ))⁻¹) • intrinsic (normal (curve e y w t)) (velocity R e y w t) (ψ (curve e y w t))

def base : SevenSphere :=
  ⟨EuclideanSpace.single 0 (1:ℂ),mem_sphere_zero_iff_norm.mpr (by simp)⟩

private theorem base_chart (e : Frame) : ∃ y, sphereChart e y=base := by
  apply point_of_coefficients;generalize e.symm 0=a;rcases a with ⟨b,j⟩
  cases b <;> by_cases h:j=0 <;> simp [coords,base,PiLp.single_apply,h,eq_comm] <;> norm_num

theorem killing_iff_constant (R : ℝ) (ψ : SevenSphere → Spinor) :
    Killing R ψ ↔ ∀ s, ψ s=ψ base := by
  constructor
  · intro hh s
    obtain ⟨e,y,rfl⟩:=sphere_covered s standardFrame
    obtain ⟨b,hb⟩:=base_chart e
    let f := fun t => ψ (curve e y (b-y) t)
    have hd (t : ℝ) : HasDerivAt f 0 t := by
      obtain ⟨v,hv,he⟩:=hh e y (b-y) t
      have eqv : v=0 := add_eq_right.mp he
      exact eqv ▸ hv
    have he := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) 0 1
    simpa [f,curve,hb] using he
  · intro h e y w t;refine ⟨0,?_,?_⟩
    · simp_rw [h (curve e y w _)];exact hasDerivAt_const _ _
    · simp [nabla,connectionTerm]

/-- Independently defined equation, fiber chirality/reality and deck
equivariance for an actual field on the sphere cover. -/
def Physical (R : ℝ) (k : ℕ) (q : ℤ) (ψ : SevenSphere → Spinor) : Prop :=
  Killing R ψ ∧ (∀ s, chirality (ψ s)=ψ s ∧ charge (ψ s)=ψ s) ∧
    ∀ (g : ABJM.residual k) (s : SevenSphere), ψ (g • s)=twisted q g.val (ψ s)

theorem physical_iff (R : ℝ) (k : ℕ) (q : ℤ) (ψ : SevenSphere → Spinor) :
    Physical R k q ψ ↔ (∀ s, ψ s=ψ base) ∧ ψ base∈majorana (fixedChiral k q) := by
  rw [Physical,killing_iff_constant,majorana_iff,mem_fixed];constructor
  · rintro ⟨h,hw,he⟩;refine ⟨h,⟨(hw base).1,?_⟩,(hw base).2⟩
    intro g;exact (he g base).symm.trans (h (g • base))
  · rintro ⟨h,⟨hc,hg⟩,hr⟩;refine ⟨h,fun s => by rw [h s];exact ⟨hc,hr⟩,?_⟩
    intro g s;rw [h (g • s),h s,hg g]

def solutionSpace (R : ℝ) (k : ℕ) (q : ℤ) : Submodule ℝ (SevenSphere → Spinor) where
  carrier := {ψ | Physical R k q ψ}
  zero_mem' := (physical_iff R k q _).mpr ⟨fun _ => rfl,(majorana _).zero_mem⟩
  add_mem' {x y} hx hy := by
    obtain ⟨xc,xv⟩:=(physical_iff R k q _).mp hx;obtain ⟨yc,yv⟩:=(physical_iff R k q _).mp hy
    exact (physical_iff R k q _).mpr ⟨fun s => congrArg₂ (·+·) (xc s) (yc s),(majorana _).add_mem xv yv⟩
  smul_mem' r x hx := by
    obtain ⟨xc,xv⟩:=(physical_iff R k q _).mp hx
    exact (physical_iff R k q _).mpr ⟨fun s => congrArg (r • ·) (xc s),(majorana _).smul_mem r xv⟩

def evaluation (R : ℝ) (k : ℕ) (q : ℤ) : solutionSpace R k q ≃ₗ[ℝ] majorana (fixedChiral k q) where
  toFun ψ := ⟨ψ.val base,((physical_iff R k q _).mp ψ.property).2⟩
  invFun v := ⟨fun _ => v.val,(physical_iff R k q _).mpr ⟨fun _ => rfl,v.property⟩⟩
  left_inv ψ := Subtype.ext (funext fun s => (((physical_iff R k q _).mp ψ.property).1 s).symm)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem standard_killing_dimension (R : ℝ) (k : ℕ) [NeZero k] :
    Module.finrank ℝ (solutionSpace R k 0)=if k≤2 then 8 else 6 := by
  rw [(evaluation R k 0).finrank_eq,standard_real]

theorem alternate_killing_dimension (R : ℝ) (m : ℕ) [NeZero (2*m)] :
    Module.finrank ℝ (solutionSpace R (2*m) (m:ℤ))=if m=2 then 2 else 0 := by
  rw [(evaluation R (2*m) (m:ℤ)).finrank_eq,alternate_real]

end AdS4CFT3.LensKillingSpinors
#print axioms AdS4CFT3.LensKillingSpinors.standard_killing_dimension
#print axioms AdS4CFT3.LensKillingSpinors.alternate_killing_dimension
