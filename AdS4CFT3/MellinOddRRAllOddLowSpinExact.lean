import AdS4CFT3.MellinOddRRAllOddLowProjectorRatios
import AdS4CFT3.MellinOddRROddSevenBarnesCrossing
/-!
# Exact r=0,1 raw RR spin coefficients at every even spin

Both low odd angular rows are represented by their true
reciprocal-pole kernels, and the universal finite inverse
has been proved. The first-shell result agrees exactly
with the previously independent first odd readout.
The next shell has an explicit relative rational quartic
before any lower-shell descendant subtraction.
-/
namespace AdS4CFT3.MellinOddRRAllOddLowSpinExact
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKClosedCollinearProjection (project)
open MellinOddRRAllOddRawSpinParity (rawSpin even_factor)
open MellinOddRRAllOddCrossedJets (row)
open MellinOddRRAllOddBarnesCrossingKernel (aQ)
open MellinOddRRAllOddAbsoluteNormalization (ddFactor P)
open MellinOddRRAllOddLowRows (K₀ K₁)
open MellinOddRRAllOddReciprocalProjector (raw B)
open MellinOddRROddSevenTreeNormalization (shape)
noncomputable section

theorem dd0:ddFactor 0=16384/135:=by norm_num [ddFactor,P,poch,Nat.factorial]
theorem dd1:ddFactor 1=32768/2835:=by norm_num [ddFactor,P,poch,Nat.factorial]

theorem even_sign (l:ℕ):(-1:ℚ)^(2*l)=1:=by rw [pow_mul];norm_num

theorem project0 (l:ℕ):project (7/2) (row 0) (2*l)=K₀*
    (poch (7/2) (2*l)^2/poch 6 (2*(2*l)))*
      (24/((((2*l:ℕ):ℚ)+1)*(((2*l:ℕ):ℚ)+3)*(((2*l:ℕ):ℚ)+5))):=by
  have E:project (7/2) (row 0) (2*l)=K₀*
      (4*project (7/2) (raw (7/2) 4) (2*l)+3*project (7/2) (raw (7/2) 5) (2*l)):=by
    rw [funext MellinOddRRAllOddLowRows.zero,MellinOddKKClosedCollinearProjection.linear]
    congr 1
    unfold project
    rw [mul_sum,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    ring
  rw [E,MellinOddRRAllOddReciprocalProjector.inverse (by norm_num:1/2<(7/2:ℚ)) (by norm_num:0<(4:ℚ)),
    MellinOddRRAllOddReciprocalProjector.inverse (by norm_num:1/2<(7/2:ℚ)) (by norm_num:0<(5:ℚ)),even_sign]
  norm_num only [B,one_mul,show 2*(7/2:ℚ)-1=6 by norm_num,show (6:ℚ)-4=2 by norm_num,show (6:ℚ)-5=1 by norm_num]
  have H:=MellinOddRROddSevenCollinearInverse.rational_pair (2*l)
  linear_combination K₀*(poch (7/2) (2*l)^2/poch 6 (2*(2*l)))*H

theorem raw0 (l:ℕ):rawSpin 0 (2*l)=7560*shape (2*l):=by
  rw [even_factor]
  unfold aQ
  norm_num only [Nat.cast_zero,zero_add]
  rw [project0,dd0]
  unfold K₀ shape
  rw [show (6:ℚ)=2*3 by norm_num,MellinOddRROddSevenBarnesCrossing.duplication 3 (2*l)]
  norm_num only [show (3:ℚ)+1/2=7/2 by norm_num]
  have P:poch (7/2) (2*l)≠0:=(MellinOddKKPrimaryAngularNormalization.positive (by norm_num) _).ne'
  field_simp [P] <;> ring

theorem project1 (l:ℕ):project (9/2) (row 1) (2*l)=K₁*
    (poch (9/2) (2*l)^2/poch 8 (2*(2*l)))*
      MellinOddRRAllOddLowProjectorRatios.ratio (2*l:ℕ):=by
  have E:project (9/2) (row 1) (2*l)=K₁*
      (155*project (9/2) (raw (9/2) 7) (2*l)+
       126*project (9/2) (raw (9/2) 6) (2*l)+32*project (9/2) (raw (9/2) 5) (2*l)):=by
    rw [funext MellinOddRRAllOddLowRows.one,MellinOddKKClosedCollinearProjection.linear]
    congr 1
    unfold project
    rw [mul_sum,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    ring
  rw [E,MellinOddRRAllOddReciprocalProjector.inverse (by norm_num:1/2<(9/2:ℚ)) (by norm_num:0<(7:ℚ)),
    MellinOddRRAllOddReciprocalProjector.inverse (by norm_num:1/2<(9/2:ℚ)) (by norm_num:0<(6:ℚ)),
    MellinOddRRAllOddReciprocalProjector.inverse (by norm_num:1/2<(9/2:ℚ)) (by norm_num:0<(5:ℚ)),even_sign]
  norm_num only [B,one_mul,show 2*(9/2:ℚ)-1=8 by norm_num,show (8:ℚ)-7=1 by norm_num,
    show (8:ℚ)-6=2 by norm_num,show (8:ℚ)-5=3 by norm_num]
  have H:=MellinOddRRAllOddLowProjectorRatios.combined (2*l)
  linear_combination K₁*(poch (9/2) (2*l)^2/poch 8 (2*(2*l)))*H

def ratio (J:ℚ):ℚ:=5*(2*J+7)*MellinOddRRAllOddLowProjectorRatios.polynomial J/
    (56*(J+2)*(J+3)*(J+4)*(J+6)*(J+7))

theorem ratio_factor (J:ℚ) (H:0≤J):
    2*(32768/2835:ℚ)*K₁*((7/2+J)/(7/2))^2*
      (42/((6+2*J)*(7+2*J)))*MellinOddRRAllOddLowProjectorRatios.ratio J=
        7560*ratio J/((J+1)*(J+3)*(J+5)):=by
  unfold K₁ ratio MellinOddRRAllOddLowProjectorRatios.ratio
  field_simp (disch:=positivity) <;> ring

theorem raw1 (l:ℕ):rawSpin 1 (2*l)=rawSpin 0 (2*l)*ratio (2*l:ℕ):=by
  rw [even_factor,raw0]
  unfold aQ
  norm_num only [Nat.cast_one,show (1:ℚ)+7/2=9/2 by norm_num]
  rw [project1,dd1]
  let J:=2*l
  have E:poch (9/2) J=poch (7/2) J*((7/2+(J:ℚ))/(7/2)):=by
    rw [show (9/2:ℚ)=7/2+1 by norm_num,MellinOddKKFirstRadialWeightShifts.poch_shift (by norm_num:0<(7/2:ℚ))]
    ring
  have D:poch 8 (2*J)=poch 6 (2*J)*(6+(2*J:ℕ))*(7+(2*J:ℕ))/42:=by
    rw [show (8:ℚ)=7+1 by norm_num,MellinOddKKFirstRadialWeightShifts.poch_shift (by norm_num:0<(7:ℚ)),
      show (7:ℚ)=6+1 by norm_num,MellinOddKKFirstRadialWeightShifts.poch_shift (by norm_num:0<(6:ℚ))]
    ring
  change 2*(32768/2835:ℚ)*(K₁*(poch (9/2) J^2/poch 8 (2*J))*
    MellinOddRRAllOddLowProjectorRatios.ratio J)=7560*shape J*ratio J
  rw [E,D]
  have H:=ratio_factor (J:ℚ) (by positivity)
  have P:poch (6:ℚ) (2*J)≠0:=(MellinOddKKPrimaryAngularNormalization.positive (by norm_num) _).ne'
  have Q:poch (7/2) J≠0:=(MellinOddKKPrimaryAngularNormalization.positive (by norm_num) _).ne'
  have R:poch 6 (2*J)=4^J*poch 3 J*poch (7/2) J:=by
    rw [show (6:ℚ)=2*3 by norm_num,MellinOddRROddSevenBarnesCrossing.duplication]
    norm_num
  unfold shape
  -- use the exact common leading kernel before the ratio.
  have S:poch (7/2) J/(4^J*poch 3 J*((J:ℚ)+1)*(J+3)*(J+5))=
      (poch (7/2) J^2/poch 6 (2*J))/(((J:ℚ)+1)*(J+3)*(J+5)):=by rw [R];field_simp [Q] <;> ring
  rw [S]
  have T:=congrArg (fun x:ℚ=>x*(poch (7/2) J^2/poch 6 (2*J))) H
  convert T using 1 <;> push_cast <;> simp only [div_eq_mul_inv,mul_inv_rev,mul_pow,inv_inv] <;> ring

#print axioms raw0
#print axioms raw1
end
end AdS4CFT3.MellinOddRRAllOddLowSpinExact
