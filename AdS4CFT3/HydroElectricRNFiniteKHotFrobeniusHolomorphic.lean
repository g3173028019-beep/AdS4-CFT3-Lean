import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusDenominator
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
/-!
# Holomorphic actual recurrence coefficients across the real-frequency axis
The regular Frobenius recurrence contains no singular
parameter denominator anywhere in |s|<κ/4. For fixed
physical RN a,K,c and horizon unit H all coefficients
are differentiable in the complex parameter there.
This is an open disk containing both positive and
negative Re s, not merely a closed causal limit.
-/
noncomputable section
set_option maxHeartbeats 170000
open Real Complex Set Metric
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius

def frobOpenDisk (a:ℝ):Set ℂ:={s|‖s‖<hotKappa a/4}

lemma frobOpenDisk_eq_ball (a:ℝ):frobOpenDisk a=ball (0:ℂ) (hotKappa a/4):=by
  ext s
  simp [frobOpenDisk,mem_ball,dist_zero_right]

lemma frobOpenDisk_isOpen (a:ℝ):IsOpen (frobOpenDisk a):=by
  rw [frobOpenDisk_eq_ball]
  exact isOpen_ball

lemma frobDen_holomorphic (a:ℝ) (n:ℕ):
    Differentiable ℂ (fun s=>frobDen a s n):=by
  unfold frobDen
  exact ((differentiable_id.const_mul 2).const_add ((hotKappa a:ℂ)*(n:ℂ))).const_mul _

theorem frob_state_holomorphic {a K c:ℝ} (hot:a<3) (H:ℂ):
    ∀n:ℕ,DifferentiableOn ℂ (fun s=>(frobState a K c s H n).1) (frobOpenDisk a)∧
      DifferentiableOn ℂ (fun s=>(frobState a K c s H n).2.1) (frobOpenDisk a)∧
      DifferentiableOn ℂ (fun s=>(frobState a K c s H n).2.2) (frobOpenDisk a):=by
  intro n
  induction n with
  |zero=>
    refine ⟨?_,?_,?_⟩ <;> exact differentiableOn_const _
  |succ n ih=>
    obtain ⟨A,B,C⟩:=ih
    have X: DifferentiableOn ℂ (fun s=>
      frobA a K c (n+1)*(frobState a K c s H n).1+
      frobB a c (n+1)*(frobState a K c s H n).2.1+
      frobC a (n+1)*(frobState a K c s H n).2.2) (frobOpenDisk a):=
      ((A.const_mul _).add (B.const_mul _)).add (C.const_mul _)
    have Y: DifferentiableOn ℂ (fun s=>frobDen a s (n+1)) (frobOpenDisk a):=
      (frobDen_holomorphic a (n+1)).differentiableOn
    have N:∀s∈frobOpenDisk a,frobDen a s (n+1)≠0:=fun s S=>
      frobDen_ne_zero hot (frobDisk_mem_of_norm_lt S) (Nat.succ_pos n)
    exact ⟨X.div Y N,A,B⟩

theorem frob_coeff_holomorphic {a K c:ℝ} (hot:a<3) (H:ℂ) (n:ℕ):
    DifferentiableOn ℂ (fun s=>frobCoeff a K c s H n) (frobOpenDisk a):=
  (frob_state_holomorphic hot H n).1

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
