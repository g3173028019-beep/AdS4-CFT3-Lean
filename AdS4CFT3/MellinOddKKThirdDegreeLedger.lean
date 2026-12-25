import AdS4CFT3.MellinOddKKRayTriangle
/-!
# Degree and regularity ledger for the spin-six / radial-three triangle

The numerators of the *residual equations*, after multiplying through by
their actual certified pole covers, have degrees at most the table below.
These are bounds from the original four-index dynamics, not degrees
assumed from the proposed closed forms. Every retained exceptional pole
is at or below p=1. The largest cell requires exactly 43 distinct
arithmetic nodes for this certificate.
-/
namespace AdS4CFT3.MellinOddKKThirdDegreeLedger
open MellinOddKKRayTriangle (residual)
open MellinChargeRayCertificate (boundary)
set_option maxHeartbeats 3000000
set_option maxRecDepth 40000

def cap : ℕ→ℕ→ℕ
  | 0,0=>1
  | 0,1=>7
  | 0,2=>17
  | 0,3=>29
  | 1,0=>14
  | 1,1=>27
  | 1,2=>40
  | 2,0=>28
  | 2,1=>42
  | 3,0=>41
  | _,_=>0

def recorded (q l:ℕ):Prop := (residual q l).cap=cap q l ∧ boundary (residual q l)≤1
instance (q l:ℕ):Decidable (recorded q l):=inferInstanceAs (Decidable (_∧_))

theorem row₀ : ∀l:Fin 4,recorded 0 l := by decide +kernel
theorem row₁ : ∀l:Fin 3,recorded 1 l := by decide +kernel
theorem row₂ : ∀l:Fin 2,recorded 2 l := by decide +kernel
theorem row₃ : recorded 3 0 := by decide +kernel

theorem ledger (q l:ℕ) (h:q+l≤3):recorded q l := by
  rcases q with _|_|_|_|q
  · exact row₀ ⟨l,by omega⟩
  · exact row₁ ⟨l,by omega⟩
  · exact row₂ ⟨l,by omega⟩
  · have : l=0:=by omega
    simpa only [this] using row₃
  · omega

end AdS4CFT3.MellinOddKKThirdDegreeLedger
