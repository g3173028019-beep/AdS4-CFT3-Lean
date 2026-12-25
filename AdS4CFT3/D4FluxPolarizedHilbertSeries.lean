import AdS4CFT3.D4FluxPolarizedGaussLayers
import AdS4CFT3.D4FluxRankTwoSignedCrossSum
import Mathlib.RingTheory.PowerSeries.Basic

/-! # Flavor-refined Hilbert series at fixed topological charge

X counts neutral A–B pairs above the k|m| ground, not unshifted
matter degree. The two SU(2) traces determine an order-four
recurrence whose characteristic polynomial is the four meson
weights. The exact finite numerator distinguishes arbitrary
positive momentum layers from the neutral conifold ring. The
identity is an equality of formal power series; poles, convergence
at unit fugacity and division by r−r⁻¹ do not enter. -/
noncomputable section
namespace AdS4CFT3.D4FluxPolarizedHilbertSeries
open D4FluxRankTwoGroundCharacter (chi one zero rec)
open D4FluxAbelianFirstIndexCharacter (lower)
open D4FluxRankTwoSignedCrossSum (up)
open D4FluxPolarizedGaussLayers (Sector flavor trace baseP baseQ)
open PowerSeries
def A (r:ℂ):ℂ:=r+r⁻¹
def B (a b:ℂ):ℂ:=a^2+b^2-2
def layer (p:ℕ) (r s:ℂ) (j:ℕ):ℂ:=chi (p+j) r*chi j s
def series (p:ℕ) (r s:ℂ):PowerSeries ℂ:=PowerSeries.mk (layer p r s)
def second (p:ℕ) (r:ℂ):ℂ:=A r*lower p r-chi p r
def numerator (p:ℕ) (r s:ℂ):PowerSeries ℂ:=
  C (chi p r)+X*(C (-A s*lower p r)+X*C (second p r))
def denominator (r s:ℂ):PowerSeries ℂ:=
  1-C (A r*A s)*X+C (B (A r) (A s))*X^2-C (A r*A s)*X^3+X^4
def transfer (a b:ℂ) (f:PowerSeries ℂ):PowerSeries ℂ:=
  f-X*(C (a*b)*f-X*(C (B a b)*f-X*(C (a*b)*f-X*f)))
theorem product_model (r s:ℂ) (f:PowerSeries ℂ):denominator r s*f=transfer (A r) (A s) f := by
  unfold denominator transfer;ring
theorem two_sequences (a b:ℂ) (U V:ℕ→ℂ)
    (R:∀i,U (i+2)=a*U (i+1)-U i) (S:∀i,V (i+2)=b*V (i+1)-V i) (i:ℕ):
    U (i+4)*V (i+4)-(a*b*(U (i+3)*V (i+3))-(B a b*(U (i+2)*V (i+2))-
      (a*b*(U (i+1)*V (i+1))-U i*V i)))=0 := by
  rw [R (i+2),S (i+2),R (i+1),S (i+1),R i,S i];unfold B;ring
theorem recurrence (p:ℕ) {r s:ℂ} (R:r≠0) (S:s≠0) (i:ℕ):
    layer p r s (i+4)-(A r*A s*layer p r s (i+3)-(B (A r) (A s)*layer p r s (i+2)-
      (A r*A s*layer p r s (i+1)-layer p r s i)))=0 := by
  apply two_sequences (A r) (A s) (fun j=>chi (p+j) r) (fun j=>chi j s) _ _ i
  · intro j;simpa [A,Nat.add_assoc] using rec (p+j) r R
  · intro j;exact rec j s S
theorem first_three (p:ℕ) {r s:ℂ} (hr:r≠0) (hs:s≠0):
    layer p r s 1-A r*A s*layer p r s 0= -A s*lower p r ∧
    layer p r s 2-(A r*A s*layer p r s 1-B (A r) (A s)*layer p r s 0)=second p r ∧
    layer p r s 3-(A r*A s*layer p r s 2-(B (A r) (A s)*layer p r s 1-A r*A s*layer p r s 0))=0 := by
  simp only [layer,Nat.add_zero,zero,one,mul_one,A,B,second]
  rw [rec (p+1) r hr,rec 1 s hs,rec p r hr,rec 0 s hs,up p hr,one,zero]
  constructor
  · ring
  · constructor <;>ring
theorem rational (p:ℕ) {r s:ℂ} (hr:r≠0) (hs:s≠0):
    denominator r s*series p r s=numerator p r s := by
  rw [product_model];apply PowerSeries.ext;intro n
  obtain (_|(_|(_|(_|n)))):=n
  all_goals simp only [transfer,series,numerator,map_sub,map_add,coeff_zero_X_mul,coeff_succ_X_mul,coeff_zero_C,coeff_succ_C,coeff_C_mul,coeff_mk,add_zero,sub_zero,zero_add,mul_zero]
  · simp [layer,zero]
  · exact (first_three p hr hs).1
  · exact (first_three p hr hs).2.1
  · exact (first_three p hr hs).2.2
  · exact recurrence p hr hs n
def exact (k:ℕ) (m:ℤ) (r s:ℂ):PowerSeries ℂ:=PowerSeries.mk (fun j=>∑w:Sector k m j,flavor w.val r s)
theorem positive_flux {k:ℕ} {m:ℤ} (h:0≤m) (r s:ℂ):exact k m r s=series (k*m.natAbs) r s := by
  have Q:baseQ k m=0:=by unfold baseQ;apply Int.toNat_of_nonpos;exact neg_nonpos.mpr (mul_nonneg (Int.natCast_nonneg _) h)
  have P:baseP k m=k*m.natAbs:=by simpa [Q,D4FluxExtremalKKDoublet.level] using D4FluxPolarizedGaussLayers.magnitude k m
  apply PowerSeries.ext;intro j;simp [exact,series,trace,layer,P,Q]
theorem negative_flux {k:ℕ} {m:ℤ} (h:m≤0) (r s:ℂ):exact k m r s=series (k*m.natAbs) s r := by
  apply PowerSeries.ext;intro j;simp only [exact,series,coeff_mk,trace,layer]
  have a:baseP k m=0:=by unfold baseP;apply Int.toNat_of_nonpos;exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) h
  have b:baseQ k m=k*m.natAbs:=by simpa [a,D4FluxExtremalKKDoublet.level] using D4FluxPolarizedGaussLayers.magnitude k m
  rw [a,b,zero_add,mul_comm]
end AdS4CFT3.D4FluxPolarizedHilbertSeries
#print axioms AdS4CFT3.D4FluxPolarizedHilbertSeries.rational
