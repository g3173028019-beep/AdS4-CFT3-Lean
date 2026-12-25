import AdS4CFT3.MellinOddKKFiniteTwistCutFrameCore
import AdS4CFT3.MellinOddKKRegularChargeContinuation
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
/-!
# Correct spinning free norm on the physical odd KK lattice

The independent generalized-free input is ACR, arXiv:2107.10274v4,
eq. (2.14), applied on the k=1 odd charge lattice as prescribed by
arXiv:2207.11138v3, eq. (2.23). Relative to its measured scalar
normalization, exactly six Gamma factors change with the physical
spin J. A finite Ward-table label l denotes J=2l, **not** J=l.
-/
namespace AdS4CFT3.MellinOddKKSpinningFreeNorm
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKRegularChargeContinuation (rising_pos)
open MellinOddKKFiniteTwistCutFrame (free)
def coord (m b:ℕ):Fin 6→ℚ:=
  ![(m:ℚ)+3/2,2*(m:ℚ)+6,(m:ℚ)+b+11/2,2*(m:ℚ)+11/2,(m:ℚ)+5,(m:ℚ)-b+3/2]
def factor (m b J:ℕ):ℚ:=
  (2*(J:ℚ)+1)*poch (coord m b 0) J*poch (coord m b 1) J*poch (coord m b 2) J/
  (poch (coord m b 3) J*poch (coord m b 4) J*poch (coord m b 5) J)
def spin (m b J:ℕ):ℚ:=free m b*factor m b J
theorem positive_coord {m b:ℕ} (hb:b≤m) (i:Fin 6):0<coord m b i:=by
  have B:(b:ℚ)≤(m:ℚ):=by exact_mod_cast hb
  fin_cases i <;> simp [coord] <;> first | positivity | linarith
theorem factor_pos {m b:ℕ} (hb:b≤m) (J:ℕ):0<factor m b J:=by
  have pos (i:Fin 6):0<poch (coord m b i) J:=rising_pos _ (positive_coord hb i)
  unfold factor
  exact div_pos (mul_pos (mul_pos (mul_pos (by positivity) (pos 0)) (pos 1)) (pos 2))
    (mul_pos (mul_pos (pos 3) (pos 4)) (pos 5))
theorem scalar (m b:ℕ):spin m b 0=free m b:=by simp [spin,factor,poch]
noncomputable section
def gamma (x:ℚ) (J:ℕ):ℝ:=Real.Gamma ((x:ℝ)+J)
def observed (m b J:ℕ):ℝ:=
  (2*(J:ℝ)+1)*gamma (coord m b 0) J*gamma (coord m b 1) J*gamma (coord m b 2) J/
  (gamma (coord m b 3) J*gamma (coord m b 4) J*gamma (coord m b 5) J)
theorem gamma_tower {x:ℚ} (hx:0<x) (J:ℕ):gamma x J=gamma x 0*(poch x J:ℝ):=by
  induction J with
  | zero=>simp [poch]
  | succ J ih=>
    have pp:0<(x:ℝ):=by exact_mod_cast hx
    have G:gamma x (J+1)=((x:ℝ)+J)*gamma x J:=by
      unfold gamma;push_cast;rw [←add_assoc,Real.Gamma_add_one (by positivity)]
    rw [G,ih,poch];push_cast;ring
theorem ratio {m b:ℕ} (hb:b≤m) (J:ℕ):observed m b J=observed m b 0*(factor m b J:ℝ):=by
  have G (i:Fin 6):gamma (coord m b i) J=gamma (coord m b i) 0*(poch (coord m b i) J:ℝ):=
    gamma_tower (positive_coord hb i) J
  unfold observed factor;simp only [G,Nat.cast_zero,mul_zero,zero_add,one_mul]
  push_cast
  simp only [div_eq_mul_inv,_root_.mul_inv_rev];ring
/-- C contains all J-independent Gamma factors. Thus calibrating once
at zero spin suffices, but freezing the norm at that value does not. -/
theorem normalized {m b:ℕ} (hb:b≤m) {C:ℝ} (base:C*observed m b 0=(free m b:ℝ)) (J:ℕ):
    C*observed m b J=(spin m b J:ℝ):=by rw [ratio hb,←mul_assoc,base,spin,Rat.cast_mul]
#print axioms normalized
end
end AdS4CFT3.MellinOddKKSpinningFreeNorm
