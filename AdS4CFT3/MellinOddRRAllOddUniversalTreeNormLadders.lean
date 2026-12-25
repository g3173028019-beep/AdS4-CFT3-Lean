import AdS4CFT3.MellinOddRRAllOddSixthRawCore
import AdS4CFT3.MellinOddRROddSevenTreeNormalization
/-!
# General physical free Gram norm relative to the first odd shell

For all physical charge labels b≤m the exact six Gamma ladders
are shifts of the first-shell six base parameters by
(m,2m,m+b,2m,m,m−b), respectively. Each shift is an explicit
short product independent of the spin length. This is the
original independently calibrated free CFT norm, not a value
derived from the bulk RR loop.
-/
namespace AdS4CFT3.MellinOddRRAllOddUniversalTreeNormLadders
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKSpinningFreeNorm (spin factor coord)
open MellinOddKKFiniteTwistCutFrame (free)
open MellinOddRRAllOddSixthRawRatio (shift)
noncomputable section

def ladder (a:ℚ) (s J:ℕ):ℚ:=poch (a+J) s/poch a s

theorem term {a:ℚ} (h:0<a) (s J:ℕ):
    poch (a+s) J=poch a J*ladder a s J:=by
  rw [shift h]
  unfold ladder
  ring

def relative (m b J:ℕ):ℚ:=
  ladder (3/2) m J*ladder 6 (2*m) J*ladder (11/2) (m+b) J/
    (ladder (11/2) (2*m) J*ladder 5 m J*ladder (3/2) (m-b) J)

theorem factor_exact (m b J:ℕ) (H : b ≤ m):
    factor m b J=factor 0 0 J*relative m b J:=by
  have C0:coord m b 0=3/2+(m:ℚ):=by simp [coord] <;> ring
  have C1:coord m b 1=6+((2*m:ℕ):ℚ):=by simp [coord] <;> push_cast <;> ring
  have C2:coord m b 2=11/2+((m+b:ℕ):ℚ):=by simp [coord] <;> push_cast <;> ring
  have C3:coord m b 3=11/2+((2*m:ℕ):ℚ):=by simp [coord] <;> push_cast <;> ring
  have C4:coord m b 4=5+(m:ℚ):=by simp [coord] <;> ring
  have C5:coord m b 5=3/2+((m-b:ℕ):ℚ):=by simp [coord,Nat.cast_sub H] <;> ring
  unfold factor relative
  rw [C0,C1,C2,C3,C4,C5,
    term (by norm_num:0<(3/2:ℚ)) m J,
    term (by norm_num:0<(6:ℚ)) (2*m) J,
    term (by norm_num:0<(11/2:ℚ)) (m+b) J,
    term (by norm_num:0<(11/2:ℚ)) (2*m) J,
    term (by norm_num:0<(5:ℚ)) m J,
    term (by norm_num:0<(3/2:ℚ)) (m-b) J]
  norm_num [coord]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

def normRatio (m b J:ℕ):ℚ:=(free m b/(8/7))*relative m b J

theorem exact (m b J:ℕ) (H : b ≤ m):
    spin m b J=spin 0 0 J*normRatio m b J:=by
  unfold spin normRatio
  rw [factor_exact m b J H,MellinOddRROddSevenTreeNormalization.norm_scalar]
  ring

#print axioms exact
end
end AdS4CFT3.MellinOddRRAllOddUniversalTreeNormLadders
