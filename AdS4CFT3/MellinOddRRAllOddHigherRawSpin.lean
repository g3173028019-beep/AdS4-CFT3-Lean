import AdS4CFT3.MellinOddRRAllOddLowRows
import AdS4CFT3.MellinOddRRAllOddReciprocalProjector
/-!
# Closed finite raw even-spin readout at every higher odd RR twist

At r=u+2 the true independently computed angular row
is a finite mixture of the physical reciprocal kernels.
The exact inverse acts on each mixture component and
removes the angular Taylor summation completely.
The remaining finite sum over i≤3 and l≤u is the
literal higher-shell bulk source, not the primary
coefficient until physical lower-shell subtraction.
-/
namespace AdS4CFT3.MellinOddRRAllOddHigherRawSpin
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddRRAllOddResultRational (Q b commonQ tailQ higherQ)
open MellinOddRRAllOddBarnesModePolynomial (pref C)
open MellinOddRRAllOddBarnesOuterHigher (T)
open MellinOddRRAllOddBarnesCrossingKernel (aQ)
open MellinOddRRAllOddCrossedJets (row)
open MellinOddRRAllOddRawSpinParity (rawSpin even_factor)
open MellinOddRRAllOddReciprocalProjector (raw B)
open MellinOddKKClosedCollinearProjection (project)
noncomputable section

def c (u i l:ℕ):ℚ:=(b (u+2) 0:ℚ)-i-l

def mix (u i l:ℕ):ℚ:=C (u+2) i*T u i l*((i+l).factorial:ℚ)

def K (u:ℕ):ℚ:=commonQ (u+2) 0*pref (u+2)/((b (u+2) 0).factorial:ℚ)

theorem c_pos {u i l:ℕ} (I:i∈range 4) (L:l∈range (u+1)):0<c u i l:=by
  have I3:(i:ℚ)≤3:=by exact_mod_cast (show i≤3 by have:=mem_range.mp I;omega)
  have Lu:(l:ℚ)≤u:=by exact_mod_cast (show l≤u by have:=mem_range.mp L;omega)
  unfold c b
  push_cast
  linarith [Nat.cast_nonneg (α:=ℚ) u]

theorem raw_factor (u i l n:ℕ):
    (poch (aQ (u+2)) n^2/(n.factorial:ℚ))*tailQ (i+l) (b (u+2) n)=
      ((i+l).factorial:ℚ)/((b (u+2) 0).factorial:ℚ)*raw (aQ (u+2)) (c u i l) n:=by
  rw [show b (u+2) n=b (u+2) 0+n by unfold b;omega,MellinOddRRAllOddLowRows.tail_factor]
  unfold raw B c b aQ
  push_cast
  have E:((2*((u:ℚ)+2)+5+0)+1)=2*((u:ℚ)+2+7/2)-1:=by ring
  rw [E]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem row_exact (u n:ℕ):
    row (u+2) n=K u*
      ∑i∈range 4,∑l∈range (u+1),mix u i l*raw (aQ (u+2)) (c u i l) n:=by
  unfold row
  change higherQ u n/(n.factorial:ℚ)=_
  unfold higherQ K mix
  rw [MellinOddRRAllOddLowRows.common_shift]
  have E:commonQ (u+2) 0*poch (aQ (u+2)) n^2*pref (u+2)*
      (∑i∈range 4,C (u+2) i*(∑l∈range (u+1),T u i l*tailQ (i+l) (b (u+2) n)))/(n.factorial:ℚ)=
        (commonQ (u+2) 0*pref (u+2))*
          (∑i∈range 4,C (u+2) i*(∑l∈range (u+1),T u i l*tailQ (i+l) (b (u+2) n)))*
            (poch (aQ (u+2)) n^2/(n.factorial:ℚ)):=by ring
  rw [E]
  calc
    _=(commonQ (u+2) 0*pref (u+2))*
      (∑i∈range 4,C (u+2) i*(∑l∈range (u+1),T u i l*
       ((poch (aQ (u+2)) n^2/(n.factorial:ℚ))*tailQ (i+l) (b (u+2) n)))):=by
      rw [mul_assoc,sum_mul]
      congr 1
      apply sum_congr rfl
      intro i hi
      rw [mul_assoc,sum_mul]
      congr 1
      apply sum_congr rfl
      intro l hl
      ring
    _=(commonQ (u+2) 0*pref (u+2))*
      (∑i∈range 4,C (u+2) i*(∑l∈range (u+1),T u i l*
        (((i+l).factorial:ℚ)/((b (u+2) 0).factorial:ℚ)*raw (aQ (u+2)) (c u i l) n))) :=by
      simp_rw [raw_factor]
    _=_:=by
      rw [mul_sum,mul_sum]
      apply sum_congr rfl
      intro i hi
      simp_rw [mul_sum]
      apply sum_congr rfl
      intro l hl
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring

def projectedPole (u i l J:ℕ):ℚ:=poch (aQ (u+2)) J^2/poch (B (aQ (u+2))) (2*J)*
  (poch (B (aQ (u+2))-c u i l) J/poch (c u i l) (J+1))

theorem projected (u J:ℕ):project (aQ (u+2)) (row (u+2)) (2*J)=K u*
    ∑i∈range 4,∑l∈range (u+1),mix u i l*projectedPole u i l (2*J):=by
  rw [funext (row_exact u),MellinOddKKClosedCollinearProjection.linear,
    MellinOddKKClosedCollinearProjection.finite_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [MellinOddKKClosedCollinearProjection.finite_sum]
  apply sum_congr rfl
  intro l hl
  rw [MellinOddKKClosedCollinearProjection.linear,
    MellinOddRRAllOddReciprocalProjector.inverse (by unfold aQ;linarith [Nat.cast_nonneg (α:=ℚ) (u+2)]) (c_pos hi hl)]
  unfold projectedPole
  rw [pow_mul]
  norm_num

theorem exact (u J:ℕ):rawSpin (u+2) (2*J)=
    2*MellinOddRRAllOddAbsoluteNormalization.ddFactor (u+2)*K u*
      ∑i∈range 4,∑l∈range (u+1),mix u i l*projectedPole u i l (2*J):=by
  rw [even_factor,projected]
  ring

#print axioms exact
end
end AdS4CFT3.MellinOddRRAllOddHigherRawSpin
