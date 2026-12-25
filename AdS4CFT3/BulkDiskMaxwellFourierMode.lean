import AdS4CFT3.BulkDiskMaxwellAffineFisher
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# A source-free finite momentum Maxwell mode in the AdS₄ ball

The electrostatic radial transfer is sinh(kz)/k (with continuous
zero-momentum limit z), not exp(−kz), because the boundary source
itself vanishes. A local wedge may use these normalizable data even
though the isolated static Fourier mode grows at the Poincaré horizon.
We derive its complete field, Maxwell divergence and stress before
integrating; no globally regular static vacuum mode is implied.
-/
noncomputable section
open Real Set Filter
open scoped BigOperators
namespace AdS4CFT3.BulkDiskModular.Maxwell.Fourier

def radial (k z : ℝ) := if k=0 then z else sinh (k*z)/k
def phase (k θ x : ℝ) := k*x+θ
def potential (a k θ : ℝ) (X : Vec) := -a*(cos (phase k θ (X 1))*radial k (X 3))
def Ex (a k θ x z : ℝ) := -a*k*sin (phase k θ x)*radial k z
def Ez (a k θ x z : ℝ) := a*cos (phase k θ x)*cosh (k*z)
def electric (a k θ : ℝ) (X U : Vec) :=
  Ex a k θ (X 1) (X 3)*(U 1)+Ez a k θ (X 1) (X 3)*(U 3)
def field (a k θ : ℝ) (X U V : Vec) := U 0*electric a k θ X V-V 0*electric a k θ X U
def strength (a k θ : ℝ) (X : Vec) (i j : Fin 4) := field a k θ X (frame i) (frame j)
def localSq (a k θ x z : ℝ) := Ex a k θ x z^2+Ez a k θ x z^2

theorem radial_identity (k z : ℝ) : k*radial k z=sinh (k*z) := by
  by_cases K:k=0
  · simp [K]
  · unfold radial; rw [if_neg K]; field_simp [K]

theorem radial_d (k z : ℝ) : HasDerivAt (radial k) (cosh (k*z)) z := by
  by_cases K:k=0
  · subst k; unfold radial; simp only [if_pos rfl,zero_mul,cosh_zero]; exact hasDerivAt_id' z
  · unfold radial; simp only [if_neg K]; apply ((((hasDerivAt_id' z).const_mul k).sinh).div_const k).congr_deriv
    field_simp [K]

theorem radial_wave (k z : ℝ) : HasDerivAt (fun w=>cosh (k*w)) (k^2*radial k z) z := by
  apply ((hasDerivAt_id' z).const_mul k).cosh.congr_deriv
  rw [show k^2*radial k z=k*(k*radial k z) by ring,radial_identity]; ring

theorem potential_d (a k θ : ℝ) (X U : Vec) :
    HasDerivAt (fun s=>potential a k θ (line X U s)) (-(electric a k θ X U)) 0 := by
  have d:=affine_jet X U
  have H:=(radial_d k (X 3)).comp_of_eq 0 (d 3) (by simp [line])
  have V:=(((d 1).const_mul k).add_const θ).cos
  unfold potential phase; apply ((V.fun_mul H).const_mul (-a)).congr_deriv
  simp [line,electric,Ex,Ez,phase]; ring

theorem source_free (a k θ x z : ℝ) :
    deriv (fun x=>Ex a k θ x z) x+deriv (Ez a k θ x) z=0 := by
  have D:=((((hasDerivAt_id' x).const_mul k).add_const θ).sin.const_mul (-a*k)).mul_const (radial k z)
  have E:=(radial_wave k z).const_mul (a*cos (phase k θ x))
  change deriv (fun x=> -a*k*sin (phase k θ x)*radial k z) x+
    deriv (fun z=>a*cos (phase k θ x)*cosh (k*z)) z=0
  unfold phase at E ⊢; rw [D.deriv,E.deriv]; ring

theorem no_source (a k θ t x y : ℝ) : potential a k θ (v4 t x y 0)=0 := by simp [potential,v4,radial]

theorem normalizable_current (a k θ x : ℝ) : Ez a k θ x 0=a*cos (phase k θ x) := by simp [Ez]

theorem measured_square (a k θ x z : ℝ) :
    localSq a k θ x z=a^2*(cos (phase k θ x)^2+sinh (k*z)^2) := by
  unfold localSq Ex Ez
  have E : -a*k*sin (phase k θ x)*radial k z=-a*sin (phase k θ x)*sinh (k*z) := by
    rw [←radial_identity]; ring
  rw [E]; have s:=sin_sq_add_cos_sq (phase k θ x); have h:=cosh_sq_sub_sinh_sq (k*z)
  linear_combination (norm:=ring_nf) a^2*sinh (k*z)^2*s+a^2*cos (phase k θ x)^2*h

theorem paired_square (a k θ x z : ℝ) :
    localSq a k θ x z+localSq a k (θ+π/2) x z=a^2*cosh (2*k*z) := by
  rw [measured_square,measured_square]
  have E : phase k (θ+π/2) x=phase k θ x+π/2 := by unfold phase; ring
  rw [E,cos_add_pi_div_two,show 2*k*z=2*(k*z) by ring,cosh_two_mul]
  have s:=sin_sq_add_cos_sq (phase k θ x); have h:=cosh_sq_sub_sinh_sq (k*z)
  linear_combination (norm:=ring_nf) a^2*s-a^2*h

#print axioms potential_d
#print axioms source_free
#print axioms paired_square
end AdS4CFT3.BulkDiskModular.Maxwell.Fourier
