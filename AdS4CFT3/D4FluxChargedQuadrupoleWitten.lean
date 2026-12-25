import AdS4CFT3.D4FluxChargedQuadrupoleCubic
import AdS4CFT3.D4FluxChargedQuadrupoleHarmonic
import AdS4CFT3.KKChiralThree

/-! # Charged dimension-two primaries at three distinct CFT positions

Glue the independently normalized charged lens calculation to the
established upper-half-space integral in the original project. The
formerly conditional three-kernel moment is discharged by the original
finite-position inversion theorem, without sending any point to infinity
or treating a position-dependent factor as an OPE coefficient.
Quatruple Hopf charge requires k|4: in ABJM quotient conventions the
operators carry U(1)top charges +4/k,−4/k,0. The theorem is a tree-level
supergravity prediction; it is not an all-orders equality with an
independent finite-N localization or bootstrap computation. -/
noncomputable section
namespace AdS4CFT3.D4FluxChargedQuadrupoleWitten
open MeasureTheory Real Gravity CFT Scalar
open D4FluxChargedQuadrupoleCubic (strip ope kinetic coupling leg contact actionScale)
abbrev d:=KKChiralThree.data KKChiralThree.equalTwo
theorem original_vertex:kinetic=KKChiralThree.kinetic 2 ∧coupling=KKChiralThree.gbar 2 2 2 ∧
    leg=KKChiralThree.legC 2 ∧contact=AdSContactThree.contactCoefficient d:=by
  rw [KKChiralThree.kinetic_two,KKChiralThree.vertex_two,KKChiralThree.leg_two,KKChiralThree.D222]
  exact ⟨rfl,rfl,rfl,rfl⟩
def density (Z:AdSContactThree.Point):ℝ:=Z.1^(-(4:ℝ))
def kernel (x:E3) (Z:AdSContactThree.Point):ℝ:=scalarBulkKernel 2 Z.1 Z.2 x
theorem actual_contact {x y w:E3} (xy:x≠y) (yw:y≠w) (xw:x≠w):
    (∫Z,density Z*kernel x Z*kernel y Z*kernel w Z ∂AdSContactThree.halfSpace)=
      contact*KKChiralThree.position d x y w:=by
  obtain ⟨a,b,c⟩:=KKChiralThree.dims KKChiralThree.equalTwo
  have e:=AdSContactThree.contact_three d xy yw xw
  rw [AdSContactThree.fullIntegral] at e
  simpa only [AdSContactThree.fullDensity,density,kernel,d,a,b,c,KKChiralThree.position,
    (original_vertex).2.2.2] using e
def diagram (k:ℕ) [NeZero k] (K:k∣4) (P:ℝ) (x y w:E3):ℂ:=
  D4FluxChargedQuadrupoleCubic.tree k K P AdSContactThree.halfSpace density (kernel x) (kernel y) (kernel w)
theorem finite_position (k:ℕ) [NeZero k] (K:k∣4) (P:ℝ) {x y w:E3}
    (xy:x≠y) (yw:y≠w) (xw:x≠w):
    diagram k K P x y w=((ope P*KKChiralThree.position d x y w:ℝ):ℂ):=
  D4FluxChargedQuadrupoleCubic.separated k K P _ _ _ _ _ _ (actual_contact xy yw xw)
theorem prediction (k N:ℕ) [NeZero k] (K:k∣4) (NP:0<N) (R ell:ℝ) (RP:0<R) (LP:0<ell)
    (F:(6/R)*(R^7*unitLensVolume k)=(2*π*ell)^6*N) {x y w:E3} (xy:x≠y) (yw:y≠w) (xw:x≠w):
    ∃c:ℝ,0<c ∧c^2=50/(π*sqrt (2*(k:ℝ)*(N:ℝ)^3)) ∧
    diagram k K (actionScale (R/2) (reducedNewton ell R k)) x y w=
      ((c*KKChiralThree.position d x y w:ℝ):ℂ) := by
  let P:=actionScale (R/2) (reducedNewton ell R k)
  have h:0<P:=by
    dsimp [P];rw [D4FluxChargedQuadrupoleCubic.scale_flux (NeZero.pos k) RP LP F];positivity
  exact ⟨ope P,D4FluxChargedQuadrupoleCubic.positive h,
    D4FluxChargedQuadrupoleCubic.quantized (NeZero.pos k) NP RP LP F,finite_position k K P xy yw xw⟩
end AdS4CFT3.D4FluxChargedQuadrupoleWitten
#print axioms AdS4CFT3.D4FluxChargedQuadrupoleWitten.prediction
