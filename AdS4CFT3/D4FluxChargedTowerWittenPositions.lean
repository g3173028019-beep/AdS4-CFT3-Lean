import AdS4CFT3.D4FluxChargedQuadrupoleTower
import AdS4CFT3.D4FluxChargedQuadrupoleHarmonic
import AdS4CFT3.AdSContactThree

/-! # Charged quadratic-density KK exchange with all insertion positions finite

Join the whole q≥4 charged family to the original convergent half-space
integral. Here the three scalar dimensions are (d,d,2) with d=q/2;
the exponents on the boundary distances are (2−2d,−2,−2). The factors
which normalize the two charged legs are the inverses of actual scalar
kernel integrals; the overall result does not insert a conjectural
position-space OPE at infinity. -/
noncomputable section
namespace AdS4CFT3.D4FluxChargedTowerWittenPositions
open Real MeasureTheory Gravity CFT Scalar
open scoped ComplexConjugate
open HarmonicNorm (lensProbability)
open D4FluxChargedQuadrupoleLensMoment (charged quadrupole)
open D4FluxChargedQuadrupoleCubic (leg source normY actionScale)
open D4FluxChargedQuadrupoleTower (dim kernel D twoZ vertex raw polarized)
def data (d:ℝ) (h:2≤d):AdSContactThree.Data where
  p:=d-1
  q:=1
  r:=1
  hp:=by linarith
  hq:=by norm_num
  hr:=by norm_num
  total:=by linarith
theorem dimensions (d:ℝ) (h:2≤d):
    (data d h).a=d ∧(data d h).b=d ∧(data d h).c=2 ∧(data d h).u=d-1/2 :=by
  dsimp [AdSContactThree.Data.a,AdSContactThree.Data.b,AdSContactThree.Data.c,AdSContactThree.Data.u,data]
  exact ⟨by ring,by ring,by norm_num,by ring⟩
theorem true_kernel (d:ℝ) (h:2≤d):kernel d=(kernelMass d)⁻¹:=by
  rw [kernelMass_gamma (by linarith),inv_div];rfl
theorem true_contact (d:ℝ) (h:2≤d):
    AdSContactThree.contactCoefficient (data d h)=D d :=by
  obtain ⟨a,b,c,u⟩:=dimensions d h
  rw [AdSContactThree.contactCoefficient,a,b,c,u];change
    π^(3/2:ℝ)/2*(Gamma (d-1/2)*Gamma (d-1)*Gamma 1*Gamma 1)/(Gamma d*Gamma d*Gamma 2)=_
  norm_num [D,D4FluxChargedQuadrupoleTower.piVol,Real.Gamma_nat_eq_factorial,pow_two]
def position (d:ℝ) (x y w:E3):ℝ:=
  (dist x y)^(2-2*d)*(dist y w)^(-2:ℝ)*(dist x w)^(-2:ℝ)
theorem integrated (d:ℝ) (h:2≤d) {x y w:E3} (a:x≠y) (b:y≠w) (c:x≠w):
    AdSContactThree.fullIntegral (data d h) x y w=D d*position d x y w :=by
  rw [AdSContactThree.contact_three _ a b c,true_contact]
  unfold position;dsimp [data];ring_nf
def strip (P:ℝ) (q:ℕ):ℝ:=2*P*vertex q*kernel (dim q)^2*leg*source P normY/twoZ P q
def tree (k q:ℕ) [NeZero k] (K:k∣q) (Q:4≤q) (P:ℝ) (x y w:E3):ℂ:=
  (strip P q:ℂ)*(∫p,quadrupole k p*(charged k q K p*conj (charged k q K p)) ∂lensProbability k)*
    (AdSContactThree.fullIntegral (data (dim q) (D4FluxChargedQuadrupoleTower.admissible Q)) x y w:ℂ)
theorem finite_separation (k q:ℕ) [NeZero k] (K:k∣q) (Q:4≤q) (P:ℝ) {x y w:E3}
    (a:x≠y) (b:y≠w) (c:x≠w):
    tree k q K Q P x y w=((polarized P q*position (dim q) x y w:ℝ):ℂ) :=by
  rw [tree,integrated _ _ a b c,D4FluxChargedQuadrupoleLensMoment.triple]
  unfold strip polarized raw D4FluxChargedQuadrupoleTower.angular;push_cast;ring
theorem prediction (k n q:ℕ) [NeZero k] (K:k∣q) (N:0<n) (Q:4≤q) (R ell:ℝ) (U:0<R) (E:0<ell)
    (F:(6/R)*(R^7*unitLensVolume k)=(2*π*ell)^6*n) {x y w:E3} (a:x≠y) (b:y≠w) (c:x≠w):
    ∃s:ℝ,s^2=8*((q:ℝ)^2-1)^2/((q+2)^2*π*sqrt (2*(k:ℝ)*(n:ℝ)^3)) ∧
      tree k q K Q (actionScale (R/2) (reducedNewton ell R k)) x y w=((s*position (dim q) x y w:ℝ):ℂ) :=
  ⟨_,D4FluxChargedQuadrupoleTower.quantized (NeZero.pos k) N Q U E F,finite_separation k q K Q _ a b c⟩
end AdS4CFT3.D4FluxChargedTowerWittenPositions
#print axioms AdS4CFT3.D4FluxChargedTowerWittenPositions.prediction
