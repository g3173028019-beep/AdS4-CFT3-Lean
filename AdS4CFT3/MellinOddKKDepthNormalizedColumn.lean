import AdS4CFT3.MellinOddKKClippedRadialNormalizer
import AdS4CFT3.MellinOddKKMarkedScalarAtDepth
import AdS4CFT3.MellinOddKKCollinearBasisEnvelope
/-!
# Entire large-spin descendant from depth-bounded scalar arithmetic

At arbitrary even J the absolute physical column can be normalized to
the leading kernel at its lowest allowed spin s=J−2d. The
remaining observation has only d-length radial factors and
2d-length marked angular factors. This theorem is derived from
the *original* integrated Mack column, including the exact head
and every radial shell, and holds at all angular Taylor orders.
-/
namespace AdS4CFT3.MellinOddKKDepthNormalizedColumn
open Finset Polynomial
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryFourLegFactor (append)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKChargeReadout (head₀ mag₀ block₀)
open MellinOddKKDescendantTaylorPolynomial (full column eval_fin marked)
open MellinOddKKMarkedCollinearPolynomial (envelope)
open MellinOddKKMarkedScalarAtDepth (angular angular_exact)
open MellinOddKKGeneralRadialShellRatio (physicalNorm physicalScale radialFactor scaleFactor)
open MellinOddKKGeneralRadialEnvelopeFactor (lowest)
open MellinOddKKClippedRadialNormalizer (clipped every)
open MellinOddKKPhysicalCollinearKernel (kernel)
noncomputable section

def observation (A:ℚ) (J d x:ℕ):ℚ:=
  let s:=J-2*d
  clipped A J d*
    (∑r∈range (min d (J/2)+1),
       radialFactor A J d r*scaleFactor A J r*
       angular (A+d) (A-1/2+r) (A+r) s J (J-2*r) (d-r) x)/
    poch (2*(A+d+s)+x) (J-s)

theorem common_envelope {A:ℚ} (hA:0<A) (J d x:ℕ):
    let s:=J-2*d
    envelope (A+d) s J (s+x)=
      lowest A J d*kernel (A+d) s (s+x)/poch (2*(A+d+s)+x) (J-s):=by
  let s:=J-2*d;let a:=A+d
  have a0:0<a:=by unfold a;positivity
  change envelope a s J (s+x)=lowest A J d*kernel a s (s+x)/_
  have H:=MellinOddKKCollinearBasisEnvelope.absolute a0 s (s+x)
  unfold MellinOddKKCollinearBasisEnvelope.unit at H
  rw [ite_eq_left (by omega)] at H
  change _=(poch a s^2/poch (2*a) (2*s))*kernel a s (s+x)/_
  rw [←H];unfold envelope
  rw [show J+(s+x)=(s+(s+x))+(J-s) by unfold s;omega,append (2*a) (s+(s+x)) (J-s)]
  rw [show 2*a+((s+(s+x):ℕ):ℚ)=2*(A+d+s)+x by unfold a;push_cast;ring]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem actual (p i j d x:ℕ):
    let V:ℤ:=(p:ℤ)+4+2*i;let A:ℚ:=(V:ℚ)/2
    let J:=2*j;let s:=J-2*d
    block₀ p i J d (s+x)=head₀ p i J*kernel (A+d) s (s+x)*observation A J d x:=by
  let V:ℤ:=(p:ℤ)+4+2*i;let A:ℚ:=(V:ℚ)/2
  let J:=2*j;let s:=J-2*d
  change block₀ p i J d (s+x)=head₀ p i J*kernel (A+d) s (s+x)*observation A J d x
  have V0:1<V:=by unfold V;omega
  have A0:0<A:=by
    unfold A V;push_cast;positivity
  have E:(((p+4+2*i:ℕ):ℚ)/2+(d:ℚ))=A+d:=by unfold A V;push_cast;ring
  rw [←MellinOddKKIntegerReplay.block_exact,full p i J d (s+x) (by unfold s;omega)]
  change envelope (((p+4+2*i:ℕ):ℚ)/2+d) s J (s+x)*
    (column p i J d).eval ((s+x-s:ℕ):ℚ)=_
  rw [E,show s+x-s=x by omega,common_envelope A0 J d x]
  unfold column
  change (lowest A J d*kernel (A+d) s (s+x)/poch (2*(A+d+s)+x) (J-s))*
    (Polynomial.C (head₀ p i J*mag₀ A J d)*
      ∑r∈range (min d (J/2)+1),Polynomial.C
        (MellinOddKKIntegerReplay.radial V J d r/MellinOddKKIntegerAngular.denom J r*
          MellinOddKKDescendantFourLegFactor.scale (A-1/2) A J r)*
        marked (A+d) (A-1/2+r) (A+r) s J (J-2*r) (d-r)).eval (x:ℚ)=_
  simp only [eval_mul,eval_C,eval_fin,angular_exact]
  unfold observation
  let f:=fun r:ℕ=>angular (A+d) (A-1/2+r) (A+r) s J (J-2*r) (d-r) x
  let T:=range (min d (J/2)+1)
  let K:=kernel (A+d) s (s+x)
  let C:=poch (2*(A+d+s)+x) (J-s)
  let H:=head₀ p i J
  change (lowest A J d*K/C)*(H*mag₀ A J d*
    ∑r∈T,MellinOddKKIntegerReplay.radial V J d r/MellinOddKKIntegerAngular.denom J r*
      MellinOddKKDescendantFourLegFactor.scale (A-1/2) A J r*f r)=
      H*K*(clipped A J d*(∑r∈T,radialFactor A J d r*scaleFactor A J r*f r)/C)
  have Q:(mag₀ A J d*lowest A J d)*(∑r∈T,
       MellinOddKKIntegerReplay.radial V J d r/MellinOddKKIntegerAngular.denom J r*
       MellinOddKKDescendantFourLegFactor.scale (A-1/2) A J r*f r)=
      ∑r∈T,(physicalNorm V J d r*lowest A J d)*f r:=by
    rw [mul_sum]
    apply sum_congr rfl;intro r hr
    unfold physicalNorm physicalScale
    change _=(mag₀ A J d*MellinOddKKIntegerReplay.radial V J d r*
      (MellinOddKKDescendantFourLegFactor.scale (A-1/2) A J r/MellinOddKKIntegerAngular.denom J r)*lowest A J d)*f r
    ring
  have R:(∑r∈T,(physicalNorm V J d r*lowest A J d)*f r)=
    clipped A J d*(∑r∈T,radialFactor A J d r*scaleFactor A J r*f r):=by
    rw [mul_sum];apply sum_congr rfl;intro r hr
    have h:r≤j:=by unfold T J at hr;have:=mem_range.mp hr;omega
    have P:=every V j d r V0 h
    change physicalNorm V J d r*lowest A J d=clipped A J d*(radialFactor A J d r*scaleFactor A J r) at P
    rw [P];ring
  calc
    _=H*K*((mag₀ A J d*lowest A J d)*(∑r∈T,
      MellinOddKKIntegerReplay.radial V J d r/MellinOddKKIntegerAngular.denom J r*
      MellinOddKKDescendantFourLegFactor.scale (A-1/2) A J r*f r))/C:=by ring
    _=_:=by rw [Q,R];ring

#print axioms common_envelope
#print axioms actual
end
end AdS4CFT3.MellinOddKKDepthNormalizedColumn
