import AdS4CFT3.D4VacuumSixPolarizations
import AdS4CFT3.D4VacuumFinitePotential

/-! # Normalized cylinder frequencies from the microscopic ABJM Hessian

The usual physical matrix bracket has coefficient λ=2π/k. With
the Bagger--Lambert potential (2/3)‖Υ‖² this multiplies the
archived normalized ‖2Υ‖² by λ²/6. Passing from a constant field
on the unit S² to its normalized zero-mode coordinate requires
Y=x/√(4π), including the same rescaling for fluctuations. These
two conversions turn the directly computed factor 6Δ into precisely
Δ/(4k²), not 6Δ or π²Δ/k². Adding the *standard* sphere harmonic
and conformal curvature inputs yields the Berenstein--Trancanelli
scalar result, arXiv:0808.2503 (66). This is a classical cylinder
frequency for a gauge-fixed color fluctuation, not the protected
dimension of an isolated gauge-invariant local primary. -/
noncomputable section
namespace AdS4CFT3.D4VacuumCFTSphereFrequency
open Real Complex
open D4CollectiveCSDiagonalVacua (V aligned)
open D4CollectiveHiggsGram (radius gap overlap)
open D4VacuumPairKernel (Pair)
open D4VacuumMatterDiscriminant (energy lengthSq leftOverlap rightOverlap Horizontal)
open D4VacuumFlavorMetric (dot dot_scale)
open D4VacuumGramContractions (dot_scale_left)
def scale (s:ℝ) (a : V) : V := (s:ℂ) • a
def scalePair (s:ℝ) (x:Pair) : Pair := (scale s x.1,scale s x.2)
def area : ℝ :=4*π
def sphereFactor : ℝ :=(Real.sqrt area)⁻¹
def physicalPotential (k:ℝ) : ℝ :=(2*π/k)^2/6

theorem area_pos : 0<area:=by unfold area;positivity
theorem normalization : sphereFactor^2=area⁻¹ := by
  rw [sphereFactor,inv_pow,Real.sq_sqrt area_pos.le]

theorem radius_scale (s:ℝ) (a:V) : radius (scale s a)=s^2*radius a := by
  change radius (fun i=>(s:ℂ)*a i)=_
  rw [D4CollectiveHiggsGram.homogeneous_radius,Complex.normSq_ofReal];ring

theorem cross_scale (s:ℝ) (a b:V) : overlap (scale s a) (scale s b)=(s:ℂ)^2*overlap a b := by
  simp only [overlap,scale,Pi.smul_apply,smul_eq_mul,star_mul,Complex.star_def,Complex.conj_ofReal,
    Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _;ring

theorem gap_scale (s:ℝ) (a b:V) : gap (scale s a) (scale s b)=s^4*gap a b := by
  simp only [gap,radius_scale,cross_scale,Complex.normSq_mul,map_pow,Complex.normSq_ofReal];ring

theorem length_scale (s:ℝ) (x:Pair) : lengthSq (scalePair s x)=s^2*lengthSq x := by
  simp only [lengthSq,scalePair,radius_scale];ring

theorem scale_left (s:ℝ) (a b:V) (x:Pair) :
    leftOverlap (scale s a) (scale s b) (scalePair s x)=(s:ℂ)^2*leftOverlap a b x := by
  simp only [leftOverlap,D4VacuumMatterDiscriminant.pOne,scalePair,scale,star_smul,Complex.star_def,
    Complex.conj_ofReal,dot_scale_left,dot_scale];ring
theorem scale_right (s:ℝ) (a b:V) (x:Pair) :
    rightOverlap (scale s a) (scale s b) (scalePair s x)=(s:ℂ)^2*rightOverlap a b x := by
  simp only [rightOverlap,D4VacuumMatterDiscriminant.pTwo,scalePair,scale,star_smul,Complex.star_def,
    Complex.conj_ofReal,dot_scale_left,dot_scale];ring

theorem horizontal_scale {a b:V} {x:Pair} (H : Horizontal a b x) (s:ℝ) :
    Horizontal (scale s a) (scale s b) (scalePair s x) := by
  constructor <;> simp only [scale_left,scale_right,H.1,H.2,mul_zero]

def integrated (k:ℝ) (a b:V) (x:Pair) :=area*physicalPotential k*
  energy (scale sphereFactor a) (scale sphereFactor b) (scalePair sphereFactor x)

theorem normalized_mass {k:ℝ} (hk:k≠0) {a b:V} {x:Pair} (h:Horizontal a b x) :
    integrated k a b x=gap a b/(4*k^2)*lengthSq x := by
  rw [integrated,D4VacuumMatterDiscriminant.horizontal_mass (horizontal_scale h sphereFactor),
    gap_scale,length_scale,show sphereFactor^4=(sphereFactor^2)^2 by ring,normalization]
  unfold area physicalPotential
  field_simp [hk,Real.pi_ne_zero];ring

/-- Unit cylinder: ℓ(ℓ+1) is the kinetic eigenvalue of −Δ on
S²; the canonically coupled scalar has ξR=(1/8)×2=1/4. -/
def cylinder (k:ℝ) (l:ℕ) (a b:V) (x:Pair) :=
  ((l:ℝ)*(l+1)+(1/8:ℝ)*2)*lengthSq x+integrated k a b x

def frequencySq (k:ℝ) (l:ℕ) (a b:V) :=((l:ℝ)+1/2)^2+gap a b/(4*k^2)

theorem scalar_mode {k:ℝ} (hk:k≠0) (l:ℕ) {a b:V} {x:Pair} (h:Horizontal a b x) :
    cylinder k l a b x=frequencySq k l a b*lengthSq x := by
  rw [cylinder,normalized_mass hk h,frequencySq];ring

theorem six_modes {k:ℝ} (hk:k≠0) (l:ℕ) {a b:V} (sep:gap a b≠0) :
    Module.finrank ℂ (D4VacuumSixPolarizations.horizontalSpace a b)=6 ∧
    ∀ x∈D4VacuumSixPolarizations.horizontalSpace a b,cylinder k l a b x=frequencySq k l a b*lengthSq x :=
  ⟨D4VacuumSixPolarizations.six sep,fun _ h=>scalar_mode hk l (D4VacuumSixPolarizations.mem_horizontal.mp h)⟩

theorem floor_iff {k:ℝ} (hk:k≠0) (l:ℕ) (a b:V) :
    frequencySq k l a b=((l:ℝ)+1/2)^2 ↔ aligned a b := by
  rw [frequencySq,← D4CollectiveHiggsGram.signature]
  constructor
  · intro e;have f:gap a b/(4*k^2)=0:=by linarith
    exact (div_eq_zero_iff.mp f).resolve_right (mul_ne_zero (by norm_num) (pow_ne_zero 2 hk))
  · intro e;rw [e,zero_div,add_zero]

end AdS4CFT3.D4VacuumCFTSphereFrequency
#print axioms AdS4CFT3.D4VacuumCFTSphereFrequency.six_modes
