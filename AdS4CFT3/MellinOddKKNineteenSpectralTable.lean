import AdS4CFT3.MellinOddKKNineteenIntegerChargeGrid
import AdS4CFT3.MellinOddKKFiniteTwistCutFrame
/-!
# Finite nine-charge tree spectral table and independent τ=19 one-loop cut

The primary table at b=0,1 is the new pair of charge-local diagonals.
All higher charges land within the older all-p triangle (degree≤6).
The loop normalization is the independently projected alternating
quartic Mellin pole from ACR's actual k=1 mixed one-loop amplitude.
Only its scalar projection is tested: no contact amplitude is inferred.
-/
namespace AdS4CFT3.MellinOddKKNineteenSpectralTable
open Finset
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKNineteenIntegerChargeGrid (at3 at5)
open MellinOddKKFiniteTwistCutFrame (tree gravity contact free charge loop)

def coefficient (b i l : ℕ) : ℚ :=
  if b=0 then at3 i l else if b=1 then at5 i l else MellinOddKKSixthTriangle.table (oddCharge b) i l
def scalar (b i : ℕ) : ℚ := coefficient b i 0
def mass (b : ℕ) : ℚ := tree scalar 8 b
def share (b : ℕ) : ℚ := mass b/loop 8
def response (F : ℚ → ℚ) : ℚ := ∑b∈range 9,mass b*F (charge 8 b)

theorem bins : ∀ b : Fin 9, 0<share b.val := by decide +kernel
theorem loop_value : loop 8=31927071474606955046400000/1363783 := by decide +kernel
theorem independently_summed : (∑b∈range 9,mass b)=loop 8 := by decide +kernel

/-- A function of the resolved physical intermediate charge, not an
angular detector on the continuum celestial sphere. -/
theorem detector (F : ℚ → ℚ) :
    response F=loop 8*∑b∈range 9,share b*F (charge 8 b) := by
  have nz : loop 8 ≠ 0 := by rw [loop_value];norm_num
  unfold response share;rw [mul_sum]
  apply sum_congr rfl
  intro b _
  field_simp

def mean : ℚ := ∑b∈range 9,share b*charge 8 b
def variance : ℚ := ∑b∈range 9,share b*(charge 8 b-mean)^2
theorem first_moment : mean=5482543282880363/6298572760809472 := by decide +kernel
theorem endpoints : share 0=599074502705/6298572760809472 ∧
    share 8=285315677647/818191269888 := by decide +kernel
theorem second_central : variance=52658353803294002325024582637517/
    2975401411740829063426551368908800 := by
  unfold variance
  rw [first_moment]
  decide +kernel

/-- The nine individual mixed-channel fractions characterize every
detector on this finite support, not just finitely many moments. -/
theorem mass_at (j : Fin 9) :
    response (fun x=>if x=charge 8 j.val then 1 else 0)=mass j.val := by
  have inj (b:ℕ) : charge 8 b=charge 8 j.val ↔ b=j.val := by
    unfold charge
    rw [div_left_inj₀ (by norm_num:2*((8:ℕ):ℚ)+4≠0)]
    constructor
    · intro e;exact_mod_cast (show (b:ℚ)=j.val by linarith)
    · rintro rfl;rfl
  simp only [response,inj,mul_ite,mul_one,mul_zero]
  simp [j.isLt]
#print axioms independently_summed
#print axioms mass_at
end AdS4CFT3.MellinOddKKNineteenSpectralTable
