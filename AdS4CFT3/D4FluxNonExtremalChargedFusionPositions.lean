import AdS4CFT3.D4FluxNonExtremalChargedFusionWitten
import AdS4CFT3.AdSContactThree

/-! # From three separated ordinary Poincaré sources to a charged M2 OPE

No boundary coefficient is inserted here. The contact density is the
archived half-space measure times the three Euclidean bulk-to-boundary
power kernels. Its non-extremal exponents are (1,b/2,a/2). The compact
integral is the actual product of three descended lens functions.
Both are finite; the answer exhibits the same three boundary powers as
the independent rank-one free-field space-time contractions. -/
noncomputable section
namespace AdS4CFT3.D4FluxNonExtremalChargedFusionPositions
open Gravity CFT Scalar MeasureTheory Real
open scoped ComplexConjugate
open D4FluxChargedFusionTriangle (inletX inletY outlet cin cout)
open D4FluxNonExtremalChargedFusionWitten (dim out leg radial vertex coefficient reduced)
open HarmonicNorm (lensProbability)
open D4FluxKKTraceFluxScalarMixing (kinetic)
def data (a b:ℝ) (A:2≤a) (B:2≤b):AdSContactThree.Data where
  p:=1
  q:=b/2
  r:=a/2
  hp:=by norm_num
  hq:=by linarith
  hr:=by linarith
  total:=by linarith
theorem dimensions (a b:ℝ) (A:2≤a) (B:2≤b):
    (data a b A B).a=dim a ∧(data a b A B).b=dim b ∧(data a b A B).c=out a b ∧
    (data a b A B).u=out a b-1/2:=by
  dsimp [AdSContactThree.Data.a,AdSContactThree.Data.b,AdSContactThree.Data.c,AdSContactThree.Data.u,data,dim,out]
  exact ⟨by ring,by ring,by ring,by ring⟩
theorem true_contact (a b:ℝ) (A:2≤a) (B:2≤b):
    AdSContactThree.contactCoefficient (data a b A B)=radial a b :=by
  obtain ⟨x,y,z,u⟩:=dimensions a b A B
  rw [AdSContactThree.contactCoefficient,x,y,z,u]
  change π^(3/2:ℝ)/2*(Gamma (out a b-1/2)*Gamma 1*Gamma (b/2)*Gamma (a/2))/
    (Gamma (dim a)*Gamma (dim b)*Gamma (out a b))=_
  rw [Gamma_one];unfold radial D4FluxChargedQuadrupoleTower.piVol;ring
def position (a b:ℝ) (x y z:E3):ℝ:=
  (dist x y)^(-2:ℝ)*(dist y z)^(-b)*(dist x z)^(-a)
theorem separated (a b:ℝ) (A:2≤a) (B:2≤b) {x y z:E3} (xy:x≠y) (yz:y≠z) (xz:x≠z):
    AdSContactThree.fullIntegral (data a b A B) x y z=radial a b*position a b x y z :=by
  rw [AdSContactThree.contact_three _ xy yz xz,true_contact];unfold position;dsimp [data];ring_nf
def sourced (P:ℝ) {k a b:ℕ} [NeZero k] (K:k∣a ∧k∣b) (A:2≤a) (B:2≤b) (x y z:E3):ℂ:=
  ((2*P*vertex a b * leg P (kinetic (a+2)) (cin a) (dim a)*
      leg P (kinetic (b+2)) (cin b) (dim b)*leg P (kinetic (a+b)) (cout (a+b)) (out a b):ℝ):ℂ)*
    (∫s,inletX K s*inletY K s*conj (outlet K s) ∂lensProbability k)*
    (AdSContactThree.fullIntegral (data a b (by exact_mod_cast A) (by exact_mod_cast B)) x y z:ℂ)
theorem tensor (P:ℝ) {k a b:ℕ} [NeZero k] (K:k∣a ∧k∣b) (A:2≤a) (B:2≤b)
    {x y z:E3} (xy:x≠y) (yz:y≠z) (xz:x≠z):
    sourced P K A B x y z=((coefficient P a b*position a b x y z:ℝ):ℂ) :=by
  rw [sourced,(D4FluxChargedFusionTriangle.lens_measure K).2.2.2,separated _ _ _ _ xy yz xz]
  unfold coefficient;push_cast;ring
end AdS4CFT3.D4FluxNonExtremalChargedFusionPositions
#print axioms AdS4CFT3.D4FluxNonExtremalChargedFusionPositions.tensor
