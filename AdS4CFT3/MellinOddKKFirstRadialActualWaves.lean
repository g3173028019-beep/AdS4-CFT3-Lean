import AdS4CFT3.MellinOddKKFirstRadialPhysicalEnvelope
import AdS4CFT3.MellinOddKKFirstRadialReducedWaves
/-!
# Exact actual first-depth even Mack transfer coefficients

The complete original block is first reconstructed with its two
radial shells and normalized by the physical lowest collinear
kernel. Its normalized observation is precisely the verified
rational expression in Taylor displacement. The proved even
two-wave expansion then yields the absolute lower-spin and
same-spin coefficients from the actual source.
-/
namespace AdS4CFT3.MellinOddKKFirstRadialActualWaves
open MellinOddKKChargeReadout (a₀ head₀ block₀)
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPhysicalCollinearKernel (kernel)
open MellinOddKKFirstRadialShellFactors (firstNorm envelope)
open MellinOddKKFirstRadialReducedWaves (relative norm numerator observed stepTwo)
open MellinOddKKFirstRadialPublishedFactor (X Y)
open MellinOddKKRationalDescendantCollinearExpansion (weight base low)
open MellinOddKKRationalPhysicalProjection (transfer)
noncomputable section

theorem combine (H E K M R P C:ℚ) (hc:C≠0) (hc1:C+1≠0):
    H*(E*K/(C*(C+1)))*(M*P+M*R*(C*(C+1)))=
      H*K*(M*E)*(P/(C*(C+1))+R):=by
  field_simp [hc,hc1] <;> ring

theorem normalized (p i j x:ℕ):
    let A:=a₀ (p:ℚ)+i;let s:=2*j;let J:=s+2
    block₀ p i J 1 (s+x)=head₀ p i J*kernel (A+1) s (s+x)*observed A J x:=by
  let V:ℤ:=(p:ℤ)+4+2*i
  let A:ℚ:=(V:ℚ)/2
  let s:=2*j;let J:=s+2
  have V0:1<V:=by unfold V;omega
  have Apos:1/2<A:=by
    unfold A
    have H:(1:ℚ)<V:=by exact_mod_cast V0
    linarith
  have E:a₀ (p:ℚ)+i=A:=by unfold A V a₀;push_cast;ring
  rw [E]
  change block₀ p i J 1 (s+x)=head₀ p i J*kernel (A+1) s (s+x)*observed A J x
  rw [MellinOddKKFirstRadialPhysicalEnvelope.block_shells,
    MellinOddKKFirstRadialPhysicalEnvelope.envelope_step (by linarith:0<A+1)]
  change _=_
  have J0:2≤J:=by unfold J;omega
  have R:=MellinOddKKFirstRadialShellFactors.norm_ratio V J J0 V0
  change firstNorm A V J 1=firstNorm A V J 0*relative A J at R
  rw [R]
  have C0:0<MellinOddKKFirstRadialMarkPolynomials.Cwidth (A+1) s x:=by
    unfold MellinOddKKFirstRadialMarkPolynomials.Cwidth;positivity
  rw [combine _ _ _ _ _ _ _ C0.ne' (by positivity)]
  have Env:poch (A+1) s^2/poch (2*(A+1)) (2*s)=envelope A J:=by
    unfold envelope
    rw [show J-2=s by omega,show 2*(A+1)=2*A+2 by ring]
  rw [Env]
  have H:=MellinOddKKFirstRadialEnvelopeFactor.combined V (j+1) V0 (by omega)
  dsimp only at H
  rw [show 2*(j+1)=J by unfold J s;omega] at H
  change firstNorm A V J 0*envelope A J=norm A J at H
  rw [H]
  have P:MellinOddKKFirstRadialMarkPolynomials.P (A+1) s x=A+J-1+x:=by
    unfold MellinOddKKFirstRadialMarkPolynomials.P J;push_cast;ring
  have C:MellinOddKKFirstRadialMarkPolynomials.Cwidth (A+1) s x=2*(A+J-1)+x:=by
    unfold MellinOddKKFirstRadialMarkPolynomials.Cwidth J;push_cast;ring
  rw [P,C]
  unfold observed numerator
  change head₀ p i J*kernel (A+1) s (s+x)*norm A J*
    (MellinOddKKFirstRadialShellPolynomials.polynomial A J (A+J-1+x) (2*(A+J-1)+x) x/
      ((2*(A+J-1)+x)*(2*(A+J-1)+x+1))+relative A J)=_
  ring

theorem kernel_two {A:ℚ} (ha:1/2<A) (s:ℕ):
    kernel (A+1) s (s+2)=stepTwo A (s+2:ℕ):=by
  unfold kernel stepTwo
  rw [ite_eq_left (by omega),show s+2-s=2 by omega]
  norm_num only [poch,Nat.factorial_succ,Nat.factorial_zero,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,add_zero,
    mul_one,Nat.cast_add]
  have C:0<A+1+s:=by positivity
  have D:0<2*(A+1+s)+1:=by positivity
  field_simp [C.ne',D.ne'] <;> ring_nf
  have E:3+A*2+(s:ℚ)*2≠0:=by positivity
  field_simp [E] <;> ring

theorem lower (p i j:ℕ) (hp:1<(p:ℚ)):
    transfer p i (2*(j+1)) 1 (2*j)=head₀ p i (2*(j+1))*Y (2*(j+1):ℕ):=by
  let J:=2*(j+1);let s:=2*j;let A:=a₀ (p:ℚ)+i
  have E:J=s+2:=by unfold J s;omega
  have lowE:low J 1=s:=by unfold low;omega
  unfold transfer MellinOddKKCollinearBandProjection.band
  rw [lowE,ite_eq_left (by omega),Nat.sub_self]
  rw [MellinOddKKFirstRadialTwoWave.lower hp i (j+1) (by omega)]
  change block₀ p i J 1 s=_
  have H:=normalized p i j 0
  simp only [Nat.add_zero,Nat.cast_zero] at H
  rw [←E] at H
  rw [H]
  have K:kernel (A+1) s s=1:=by simp [kernel,poch]
  rw [K,mul_one,MellinOddKKFirstRadialReducedWaves.lower]
  · unfold a₀;linarith [Nat.cast_nonneg (α:=ℚ) i]
  · exact_mod_cast (show 2≤J by omega)

theorem upper (p i j:ℕ) (hp:1<(p:ℚ)):
    transfer p i (2*(j+1)) 1 (2*(j+1))=
      head₀ p i (2*(j+1))*X (a₀ p+i) (2*(j+1):ℕ):=by
  let J:=2*(j+1);let s:=2*j;let A:=a₀ (p:ℚ)+i
  have E:J=s+2:=by unfold J s;omega
  have lowE:low J 1=s:=by unfold low;omega
  unfold transfer MellinOddKKCollinearBandProjection.band
  rw [lowE,ite_eq_left (by omega),show J-s=2 by omega]
  rw [MellinOddKKFirstRadialTwoWave.upper hp i (j+1) (by omega)]
  change block₀ p i J 1 J-block₀ p i J 1 s*kernel (base p i 1) s J=_
  have H0:=normalized p i j 0
  have H2:=normalized p i j 2
  simp only [Nat.add_zero,Nat.cast_zero] at H0
  change block₀ p i (s+2) 1 (s+2)=head₀ p i (s+2)*kernel (A+1) s (s+2)*observed A (s+2:ℕ) 2 at H2
  change block₀ p i (s+2) 1 s=head₀ p i (s+2)*kernel (A+1) s s*observed A (s+2:ℕ) 0 at H0
  rw [←E] at H0 H2
  rw [H0,H2]
  have K:kernel (A+1) s s=1:=by simp [kernel,poch]
  have Apos:1/2<A:=by unfold A a₀;linarith [Nat.cast_nonneg (α:=ℚ) i]
  have B:base p i 1=A+1:=by unfold base A;norm_num
  have K2:kernel (A+1) s J=stepTwo A J:=by
    rw [E,kernel_two Apos]
  rw [K,mul_one,B,K2]
  rw [show head₀ p i J*stepTwo A (J:ℚ)*observed A (J:ℚ) 2-
       head₀ p i J*observed A (J:ℚ) 0*stepTwo A (J:ℚ)=
       head₀ p i J*(stepTwo A J*(observed A J 2-observed A J 0)) by ring,
    MellinOddKKFirstRadialReducedWaves.upper Apos (by exact_mod_cast (show 2≤J by omega))]

#print axioms normalized
#print axioms lower
#print axioms upper
end
end AdS4CFT3.MellinOddKKFirstRadialActualWaves
