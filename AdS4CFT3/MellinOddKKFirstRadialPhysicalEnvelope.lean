import AdS4CFT3.MellinOddKKFirstRadialShellPolynomials
import AdS4CFT3.MellinOddKKFirstRadialEnvelopeFactor
import AdS4CFT3.MellinOddKKCollinearBasisEnvelope
/-!
# Attach the two angular polynomials to the actual first-depth block

The general exact polynomial block theorem supplies the full
original integrated Mack/Barnes normalization. Its two radial
terms at d=1 are the previously calculated marked polynomials.
The common Taylor envelope differs from the lowest normalized
collinear kernel by precisely the two remaining rising factors.
-/
namespace AdS4CFT3.MellinOddKKFirstRadialPhysicalEnvelope
open Finset Polynomial
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKPrimaryFourLegFactor (append)
open MellinOddKKChargeReadout (head₀ mag₀ block₀)
open MellinOddKKDescendantTaylorPolynomial (full column eval_fin)
open MellinOddKKFirstRadialShellPolynomials (polynomial)
open MellinOddKKFirstRadialMarkPolynomials (P Cwidth)
open MellinOddKKFirstRadialShellFactors (firstNorm firstScale)
open MellinOddKKPhysicalCollinearKernel (kernel)
open MellinOddKKMarkedCollinearPolynomial (envelope)
noncomputable section

theorem envelope_step {A:ℚ} (hA:0<A) (s x:ℕ):
    envelope A s (s+2) (s+x)=
      (poch A s^2/poch (2*A) (2*s))*kernel A s (s+x)/
        (Cwidth A s x*(Cwidth A s x+1)):=by
  have U:=MellinOddKKCollinearBasisEnvelope.absolute hA s (s+x)
  unfold MellinOddKKCollinearBasisEnvelope.unit at U
  rw [ite_eq_left (by omega)] at U
  rw [←U]
  unfold envelope Cwidth
  have E:s+2+(s+x)=(s+(s+x))+2:=by omega
  rw [E,append (2*A) (s+(s+x)) 2]
  have T:2*A+((s+(s+x):ℕ):ℚ)=2*A+2*s+x:=by push_cast;ring
  rw [T];norm_num only [poch,Nat.cast_one,Nat.cast_zero,add_zero,mul_one]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem block_shells (p i j x:ℕ):
    let V:ℤ:=(p:ℤ)+4+2*i
    let A:ℚ:=(V:ℚ)/2
    let s:=2*j
    let J:=s+2
    block₀ p i J 1 (s+x)=head₀ p i J*envelope (A+1) s J (s+x)*
      (firstNorm A V J 0*polynomial A J (P (A+1) s x) (Cwidth (A+1) s x) x+
       firstNorm A V J 1*(Cwidth (A+1) s x*(Cwidth (A+1) s x+1))) :=by
  let V:ℤ:=(p:ℤ)+4+2*i;let A:ℚ:=(V:ℚ)/2
  let s:=2*j;let J:=s+2
  change block₀ p i J 1 (s+x)=head₀ p i J*envelope (A+1) s J (s+x)*
      (firstNorm A V J 0*polynomial A J (P (A+1) s x) (Cwidth (A+1) s x) x+
       firstNorm A V J 1*(Cwidth (A+1) s x*(Cwidth (A+1) s x+1)))
  have J0:2≤J:=by unfold J;omega
  have S:J-2*1=s:=by unfold J;omega
  have A0:1/2<A:=by
    unfold A V;push_cast
    linarith [Nat.cast_nonneg (α:=ℚ) p,Nat.cast_nonneg (α:=ℚ) i]
  have E:(((p+4+2*i:ℕ):ℚ)/2+(1:ℚ))=A+1:=by unfold A V;push_cast;ring
  rw [←MellinOddKKIntegerReplay.block_exact,full p i J 1 (s+x) (by omega),S]
  norm_num only [Nat.cast_one]
  rw [E]
  rw [show s+x-s=x by omega]
  unfold column
  change envelope (A+1) s J (s+x)*
    (Polynomial.C (head₀ p i J*mag₀ A J 1)*
      ∑r∈range (min 1 (J/2)+1),Polynomial.C
        (MellinOddKKIntegerReplay.radial V J 1 r/MellinOddKKIntegerAngular.denom J r*
          MellinOddKKDescendantFourLegFactor.scale (A-1/2) A J r)*
        MellinOddKKDescendantTaylorPolynomial.marked (A+1) (A-1/2+r) (A+r) s J (J-2*r) (1-r)).eval (x:ℚ)=_
  rw [min_eq_left (by omega:1≤J/2)]
  simp only [eval_mul,eval_C,eval_fin,show 1+1=2 by decide,sum_range_succ,sum_range_zero,zero_add,
    Nat.mul_zero,Nat.mul_one,Nat.sub_zero,Nat.sub_self,Nat.cast_zero,Nat.cast_one,add_zero,S,
    show J-2=s by omega]
  simp only [eval_add,eval_mul,eval_C]
  have F:=MellinOddKKFirstRadialShellPolynomials.first A0 j x
  change (MellinOddKKDescendantTaylorPolynomial.marked (A+1) (A-1/2) A s J J 1).eval (x:ℚ)=polynomial A J (P (A+1) s x) (Cwidth (A+1) s x) x at F
  rw [F,show A-1/2+1=A+1/2 by ring]
  have G:=MellinOddKKFirstRadialShellPolynomials.second (A:=A) j x
  change (MellinOddKKDescendantTaylorPolynomial.marked (A+1) (A+1/2) (A+1) s J s 0).eval (x:ℚ)=Cwidth (A+1) s x*(Cwidth (A+1) s x+1) at G
  rw [G]
  unfold firstNorm firstScale
  ring

#print axioms envelope_step
#print axioms block_shells
end
end AdS4CFT3.MellinOddKKFirstRadialPhysicalEnvelope
