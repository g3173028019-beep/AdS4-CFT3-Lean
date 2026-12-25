import AdS4CFT3.MellinOddRRAllOddSixthRawCore
/-!
# Original Mellin s=17 (physical odd τ=13) raw RR source at all even spins

The literal u=3 outer mixture contains sixteen modes and seven
coincident reciprocal labels. Their exact integer-projector
contraction is determined from the already established original
Barnes source readout, without using any of the six independent
tree charge channels or their descendant subtraction.
-/
namespace AdS4CFT3.MellinOddRRAllOddSixthRawRatio
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddRRAllOddRawSpinParity (rawSpin)
open MellinOddRRAllOddHigherRawSpin (K mix c projectedPole)
open MellinOddRRAllOddBarnesCrossingKernel (aQ)
open MellinOddRRAllOddReciprocalProjector (B)
open MellinOddRRAllOddAbsoluteNormalization (ddFactor)
open MellinOddRRAllOddLowSpinExact (raw0)
open MellinOddRROddSevenTreeNormalization (shape)
open MellinOddKKPrimaryFourLegFactor (append)
noncomputable section

theorem exact (l:ℕ):rawSpin 5 (2*l)=rawSpin 0 (2*l)*ratio (2*l:ℕ):=by
  rw [projected,raw0]
  let J:=2*l
  have E:poch (17/2) J=poch (7/2) J*((7/2+(J:ℚ))*(9/2+(J:ℚ))*(11/2+(J:ℚ))*(13/2+(J:ℚ))*(15/2+(J:ℚ)))/(135135/32:ℚ):=by
    rw [show (17/2:ℚ)=7/2+((5:ℕ):ℚ) by norm_num,shift (by norm_num:0<(7/2:ℚ))]
    norm_num [poch] <;> ring_nf <;> simp
  have D:poch 16 (2*J)=poch 6 (2*J)*((6+(2*J:ℕ))*(7+(2*J:ℕ))*(8+(2*J:ℕ))*(9+(2*J:ℕ))*(10+(2*J:ℕ))*(11+(2*J:ℕ))*(12+(2*J:ℕ))*(13+(2*J:ℕ))*(14+(2*J:ℕ))*(15+(2*J:ℕ)))/10897286400:=by
    rw [show (16:ℚ)=6+((10:ℕ):ℚ) by norm_num,shift (by norm_num:0<(6:ℚ))]
    norm_num [poch] <;> push_cast <;> ring_nf <;> simp
  change 2*(65536/5746615875:ℚ)*(821766070125/1099511627776:ℚ)*(poch (17/2) J^2/poch 16 (2*J))*
    combination J=7560*shape J*ratio J
  rw [E,D]
  have H:=coefficient (J:=(J:ℚ)) (by positivity)
  have Q:poch (7/2) J≠0:=(MellinOddKKPrimaryAngularNormalization.positive (by norm_num) _).ne'
  have R:poch 6 (2*J)=4^J*poch 3 J*poch (7/2) J:=by
    rw [show (6:ℚ)=2*3 by norm_num,MellinOddRROddSevenBarnesCrossing.duplication]
    norm_num
  unfold shape
  have S:poch (7/2) J/(4^J*poch 3 J*((J:ℚ)+1)*(J+3)*(J+5))=
      (poch (7/2) J^2/poch 6 (2*J))/(((J:ℚ)+1)*(J+3)*(J+5)):=by
    rw [R]
    field_simp [Q] <;> ring
  rw [S]
  have T:=congrArg (fun x:ℚ=>x*(poch (7/2) J^2/poch 6 (2*J))) H
  convert T using 1 <;> push_cast <;> simp only [div_eq_mul_inv,mul_inv_rev,mul_pow,inv_inv] <;> ring

#print axioms exact
end
end AdS4CFT3.MellinOddRRAllOddSixthRawRatio
