import AdS4CFT3.SpinCartanFrame
import AdS4CFT3.ProtectedHarmonic
/-! Physical Cartan flow on the lens space and the resulting comparison.
Only the existence and quantum numbers of a boundary representation
vector and the scalar radial equation are hypotheses; positivity and
shortening are consequences. -/
noncomputable section
namespace AdS4CFT3.ProtectedCartan
open ABJM ProtectedHarmonic SpinCartanFrame BPSSquares UnitaryBPS
open HopfClifford HopfMajorana KillingSuperalgebra LensTraceSplit SphereSpinConnection
open SpinCartan Gravity InternalKillingBracket

theorem measured_weight (p q : ℕ) : ProtectedHarmonic.weight speed p q=((p+q:ℕ):ℝ)/2 := by
  unfold ProtectedHarmonic.weight speed coordsign;norm_num;ring

theorem phase_derivative (a : ℝ) (v : ℂ) :
    HasDerivAt (fun t:ℝ=>(Circle.exp (a*t):ℂ)*v) (Complex.I*(a:ℂ)*v) 0 := by
  have h := ((Complex.hasDerivAt_exp ((Complex.I*(a:ℂ))*(0:ℂ))).comp (0:ℂ)
    ((hasDerivAt_id (0:ℂ)).const_mul (Complex.I*(a:ℂ)))).comp_ofReal.mul_const v
  convert h using 1
  · funext t;rw [Circle.coe_exp];simp [id];congr 2;push_cast;ring <;> simp
  · simp

/-- The circle flow used to measure the scalar charge differentiates to
the very same geometric rotation that lifts to the unit R-plane. -/
theorem orbit_velocity (x : Vec) (j : Slot) : HasDerivAt (fun t=>flow speed t (toC x) j)
    (toC (cartan x) j) 0 := by
  have he:toC (cartan x) j=Complex.I*(speed j:ℂ)*toC x j := by
    obtain ⟨h₁,h₂⟩:=angular_components x j
    apply Complex.ext <;> simp [toC,h₁,h₂,Complex.mul_re,Complex.mul_im] <;> ring
  rw [he];exact phase_derivative _ _

def sphereFlow (a : Fin 4→ℝ) (t : ℝ) (x : SevenSphere) : SevenSphere :=
  ⟨WithLp.toLp 2 (flow a t (fun i=>x.val i)),by
    apply mem_sphere_zero_iff_norm.mpr
    have hx:=mem_sphere_zero_iff_norm.mp x.property
    have hs:‖(WithLp.toLp 2 (flow a t (fun i=>x.val i)):Transverse)‖^2=‖x.val‖^2:=by
      rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq];apply Finset.sum_congr rfl
      intro i _;change ‖(Circle.exp (a i*t):ℂ)*x.val i‖^2=_;rw [norm_mul,Circle.norm_coe,one_mul]
    rw [hx] at hs;nlinarith [norm_nonneg (WithLp.toLp 2 (flow a t (fun i=>x.val i)):Transverse)]⟩

local instance : MulAction Circle SevenSphere :=
  inferInstanceAs (MulAction (Metric.sphere (0 : ℂ) 1) (Metric.sphere (0 : Transverse) 1))

def lensFlow (k : ℕ) (a : Fin 4→ℝ) (t : ℝ) : Lens k→Lens k := Quotient.map (sphereFlow a t) (by
  rintro x y ⟨g,hg⟩;refine ⟨g,?_⟩
  rw [←hg];apply Subtype.ext;ext j
  change (g.val:ℂ)*((Circle.exp (a j*t):ℂ)*y.val j)=(Circle.exp (a j*t):ℂ)*((g.val:ℂ)*y.val j)
  ring)

theorem lens_character (k p q : ℕ) [NeZero k] (hk : (k:ℤ)∣((p:ℤ)-q))
    (a : Fin 4→ℝ) (t : ℝ) (x : Lens k) :
    mixedLensRestriction k p q (descended k p q hk) (lensFlow k a t x)=
      (Circle.exp (ProtectedHarmonic.weight a p q*t):ℂ)*mixedLensRestriction k p q (descended k p q hk) x := by
  induction x using Quotient.inductionOn with | _ x=>exact character a p q t (fun i=> x.val i)

/-- -i times the infinitesimal Lie derivative of the geometric scalar
mode gives its unit-normalized R-charge d/2, on the actual quotient. -/
theorem lens_charge (k p q : ℕ) [NeZero k] (hk : (k:ℤ)∣((p:ℤ)-q)) (x : Lens k) :
    HasDerivAt (fun t=>mixedLensRestriction k p q (descended k p q hk) (lensFlow k speed t x))
      (Complex.I*(((p+q:ℕ):ℝ)/2:ℝ)*mixedLensRestriction k p q (descended k p q hk) x) 0 := by
  simp_rw [lens_character,measured_weight];exact phase_derivative _ _

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- For d>3 the shadow is excluded by unitarity for this charged scalar,
and at d=3 both roots coincide. No BPS condition is a hypothesis. -/
theorem branch_forced (k d : ℕ) (hd : 3≤d) (π : Core (Label k 0) V) (v : V) (hv : v≠0) (Δ : ℝ)
    (hw : Weight π (SpinCartanFrame.frame k) v Δ 0 ((d:ℝ)/2)) (hKG : Δ*(Δ-3)=chiralMassL2 d) :
    Δ=(d:ℝ)/2 ∧ ∀ b, π.odd (BPSSquares.charge (SpinCartanFrame.frame k) b true) v=0 := by
  have hpos:=weight_bound π (SpinCartanFrame.frame k) (SpinCartanFrame.orthonormal k) v hv Δ 0 ((d:ℝ)/2) hw
  rw [abs_zero,zero_add,abs_of_nonneg (by positivity)] at hpos
  have he : Δ=(d:ℝ)/2 := by
    rcases (chiral_indicial_roots d Δ).mp hKG with h|h
    · exact h
    · have hh:(3:ℝ)≤d:=by exact_mod_cast hd
      linarith
  subst Δ;exact ⟨rfl,scalar_shortening π _ (SpinCartanFrame.orthonormal k) v hv _ hw⟩

/-- At d=2 both 1 and 2 pass the necessary inequality. Each saturating
supercharge distinguishes the alternate root (1) from the upper root (2). -/
theorem alternate_iff (k : ℕ) (π : Core (Label k 0) V) (v : V) (hv : v≠0) (Δ : ℝ)
    (hw : Weight π (SpinCartanFrame.frame k) v Δ 0 1) (hKG : Δ*(Δ-3)=chiralMassL2 2) (b : Bool) :
    (Δ=1 ∨ Δ=2) ∧ (π.odd (BPSSquares.charge (SpinCartanFrame.frame k) b true) v=0 ↔ Δ=1) := by
  constructor
  · have h:=(chiral_indicial_roots 2 Δ).mp hKG;norm_num at h;exact h
  · rw [shortening_iff π _ (SpinCartanFrame.orthonormal k) b true v hv Δ 0 1 hw]
    simp [sig,signZ];constructor <;> intro h <;> linarith

end AdS4CFT3.ProtectedCartan
#print axioms AdS4CFT3.ProtectedCartan.lens_charge
#print axioms AdS4CFT3.ProtectedCartan.branch_forced
#print axioms AdS4CFT3.ProtectedCartan.alternate_iff
