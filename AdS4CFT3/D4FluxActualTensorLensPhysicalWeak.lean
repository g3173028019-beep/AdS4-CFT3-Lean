import AdS4CFT3.D4FluxActualTensorHaarLensSpectrum
import AdS4CFT3.D4FluxActualTensorFreundRubinMass

/-! # Actual local Freund--Rubin mass dictionary for every true lens TT weak mode

The weak cyclic sector is tested with the actual TT polynomial
Lichnerowicz mass operator, not just against a supplied
frequency list. The verified local FR mass identity makes
these true weak tests equivalent to the spectral test on
each actual geometric lens layer. Every nonzero weak
eigenvector is then represented by a genuine TT harmonic
tensor with a nonzero pointwise component and the standard
local 11D scalar residual on the same angular wave.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorLensPhysicalWeak
open D4FluxAmbientFormOscillator (Axis)
open D4FluxActualTensorPolynomialTT
open D4FluxActualTensorHaarHarmonicLayers
open D4FluxActualTensorWeakMassSpectrum (massOp actual_mass frequency tensorRep_eq_of_sphere)
open D4FluxActualWeakTensorTTCompleteness (physical_mem_iff)
open D4FluxActualTensorHaarLensSpectrum (hCircle lens lensWeak weakLensEigen lens_exhausted)
open D4FluxActualTensorExactReynolds (fixed fixed_character)
open D4FluxActualTensorFreundRubinMass (residual physical_mode massSq delta mass_boundary)
open D4FluxActualTensorIntrinsicConnection (ev)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere)
open D4FluxActualFormCircleCharacter (angle phase)
open scoped InnerProductSpace

def actualWeak (k:ℕ) (m:ℤ) (lam:ℝ) (v:HT):Prop:=
  ∀n:ℕ,∀T:Field,tensorTT (n+2) T→tensorRep T∈fixed hCircle k m→
    inner ℂ (tensorRep (massOp T)) v=(lam:ℂ)*inner ℂ (tensorRep T) v
theorem actual_weak_iff (k:ℕ) (m:ℤ) (lam:ℝ) (v:HT):
    actualWeak k m lam v↔weakLensEigen k m lam v:=by
  constructor
  · intro h n w hw
    obtain ⟨T,hT,rfl⟩:=(physical_mem_iff _ _).mp hw.1
    have G:=h n T hT hw.2
    rw [actual_mass hT,inner_smul_left,show (starRingEnd ℂ) (massSq (n+2):ℂ)=(massSq (n+2):ℂ) by simp] at G
    unfold frequency
    linear_combination -G
  · intro h n T hT he
    have G:=h n _ ⟨(physical_mem_iff _ _).mpr ⟨T,hT,rfl⟩,he⟩
    rw [actual_mass hT,inner_smul_left,show (starRingEnd ℂ) (massSq (n+2):ℂ)=(massSq (n+2):ℂ) by simp]
    unfold frequency at G
    linear_combination -G
theorem nonzero_component {T:Field} (hn:tensorRep T≠0):
    ∃x:Sphere,∃ij:Axis×Axis,ev x (T ij)≠0:=by
  by_contra H
  push_neg at H
  apply hn
  rw [←map_zero tensorRep]
  apply tensorRep_eq_of_sphere
  intro x ij
  rw [H x ij]
  simp [ev]
theorem actual_physical_lens_mode (k:ℕ) (m:ℤ) (hk:0<k) (lam:ℝ) (v:HT)
    (hv:v∈lensWeak k m) (he:actualWeak k m lam v) (hn:v≠0):
    ∃n:ℕ,∃T:Field,tensorTT (n+2) T∧tensorRep T=v∧
      tensorRep T∈fixed hCircle k m∧lam=massSq (n+2)∧
      (∀R:ℝ,R≠0→∀phi boxphi:ℂ,
        (∀x:Sphere,∀ij:Axis×Axis,residual T R phi boxphi x ij=0)↔
        boxphi=(((n+2:ℕ):ℂ)*(((n+2:ℕ):ℂ)+6)/(R:ℂ)^2)*phi)∧
      delta (n+2)*(delta (n+2)-3)=massSq (n+2):=by
  obtain ⟨n,E,H⟩:=lens_exhausted k m hk lam v hv ((actual_weak_iff k m lam v).mp he) hn
  obtain ⟨T,hT,F⟩:=(physical_mem_iff _ _).mp H.1
  have N:tensorRep T≠0:=by rwa [F]
  refine ⟨n,T,hT,F,by rw [F];exact H.2,E,?_,mass_boundary _⟩
  intro R hR phi boxphi
  simpa only [Nat.cast_add] using physical_mode hT R hR phi boxphi (nonzero_component N)
end D4FluxActualTensorLensPhysicalWeak
#print axioms AdS4CFT3.D4FluxActualTensorLensPhysicalWeak.actual_physical_lens_mode
