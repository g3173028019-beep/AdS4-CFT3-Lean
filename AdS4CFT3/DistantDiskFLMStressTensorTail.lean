import AdS4CFT3.DistantDiskFLMSpinTwoCharacter
import AdS4CFT3.DistantDiskFLMCurrentTail

/-!
# Conserved stress tensor and current tails in a CFT₃

For Δ=3 the real scalar modular integral is evaluated exactly by
the Euler-beta factorial identity. The five-dimensional symmetric
traceless Lorentz character supplies the spin-two polarization factor,
with arbitrary equal- or unequal-orientation normals. As for the
current, this is a specific separated replica channel, not the entire
mutual information in a theory with lighter fields.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DistantDiskFLM.Vector

def stressExchange (r R x : ℝ) (n m l : V) :=
  coefficient 3*(r*R)^6*x^12*tracelessTrace (normalM n (inv l m))

theorem scalar_three : coefficient 3=512/3003 := by have H:=half_integer_values 6; norm_num [Nat.factorial] at H; exact H

theorem stress_coefficient (r R x : ℝ) {n m l : V} (N : pair n n= -1) (M : pair m m= -1) (L : pair l l=1) :
    stressExchange r R x n m l=512/3003*(16*orientation n m l^4-12*orientation n m l^2+1)*(r*R)^6*x^12 := by
  unfold stressExchange; rw [scalar_three,oriented_spin_two N M L]; ring

theorem equal_time_stress (r R x : ℝ) :
    stressExchange r R x ![1,0,0] ![1,0,0] sep=2560/3003*(r*R)^6*x^12 := by
  rw [stress_coefficient] <;> norm_num [sep,pair,orientation] <;> ring

theorem enhanced_character {w : ℝ} (W : 1≤w) :
    5≤16*w^4-12*w^2+1 := by
  have H : 1≤w^2:=by nlinarith only [W,sq_nonneg (w-1)]
  have E:=mul_nonneg (sub_nonneg.mpr H) (show 0≤16*w^2+4 by positivity)
  nlinarith only [E]

theorem physical_spin_two_excess {r R x : ℝ} (rp : 0<r) (Rp : 0<R) (xp : 0<x)
    {n m : V} (N : future n) (M : future m) :
    stressExchange r R x ![1,0,0] ![1,0,0] sep≤stressExchange r R x n m sep := by
  rw [equal_time_stress,stress_coefficient r R x N.1 M.1 (by norm_num [sep,pair])]
  have H:=enhanced_character (orientation_ge_one N M)
  have K:=mul_le_mul_of_nonneg_right H (show 0≤(512/3003:ℝ)*(r*R)^6*x^12 by positivity)
  nlinarith only [K]

theorem stress_subleading_to_current {r R : ℝ} (rp : 0<r) (Rp : 0<R) :
    Tendsto (fun x:ℝ=>stressExchange r R x ![1,0,0] ![1,0,0] sep/
      currentExchange r R x ![1,0,0] ![1,0,0] sep) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have H : Tendsto (fun x:ℝ=>x) (𝓝[>] (0:ℝ)) (𝓝 0):=nhdsWithin_le_nhds
  have T:=(H.pow 4).const_mul (200/143*(r*R)^2)
  simp only [zero_pow (by decide : (4:ℕ)≠0),mul_zero] at T
  apply T.congr'; filter_upwards [self_mem_nhdsWithin] with x (X:0<x)
  rw [equal_time_stress,equal_time_current]
  field_simp [rp.ne',Rp.ne',X.ne'] <;> ring

#print axioms stress_coefficient
#print axioms equal_time_stress
#print axioms physical_spin_two_excess
end AdS4CFT3.DistantDiskFLM.Vector
