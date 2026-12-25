import AdS4CFT3.MellinOddKKSeventhInwardData
import AdS4CFT3.MellinOddKKSparsePhysicalFrontier
/-!
# Both independent new tree shells needed by the ninth odd mixed cut

At charge five the old triangle ends at degree six; at charge three it
ends at seven. Store only each new exposed diagonal. The coefficients
were proposed by exact rational contraction of the ordered four-leg
Mack source, with no access to the loop-side alternating pole sum.
A certification file for each new charge will verify those equations.
-/
namespace AdS4CFT3.MellinOddKKWardNineteenTables
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKHigherRowCertificate (trial trial_exact)
abbrev Grid := ℕ → ℕ → ℚ
def graft (d : ℕ) (base : Grid) (edge : ℕ → ℚ) (i j : ℕ) : ℚ :=
  if i+j=d then edge i else base i j

/-- Insert just the next diagonal. Each inserted entry is justified
by a fresh original Ward residual; all older entries are read from the
supplied previously certified triangle. -/
theorem recover {p d : ℕ} {base : Grid} {edge : ℕ → ℚ}
    (old : ∀ i j, i+j≤d → spectrum p i j=base i j)
    (source : ∀ i : Fin (d+2),
      trial (graft (d+1) base edge) p i.val (d+1-i.val)=edge i.val)
    (i j : ℕ) (h : i+j≤d+1) :
    spectrum p i j=graft (d+1) base edge i j := by
  refine MellinOddKKSparsePhysicalFrontier.extend (D:=d) (R:=d+1) ?_ ?_ i j h (by omega)
  · intro a b low
    rw [graft,if_neg (by omega)]
    exact old a b low
  · intro a b shell _
    have eq:=source ⟨a, by omega⟩
    change trial _ p a (d+1-a)=edge a at eq
    rw [show d+1-a=b by omega,trial_exact] at eq
    exact eq.trans (by simp only [graft,if_pos shell])

def below5 : Grid := MellinOddKKSixthTriangle.table 5
def below3 : Grid := MellinOddKKSeventhLocalCompletion.patch 3 MellinOddKKSeventhInwardData.row3

/-- Ordered outer-to-inner, with spin J=2(7−q) at external charge 5. -/
def edge5 : ℕ → ℚ
  | 0 => 899/360
  | 1 => 64148/4797
  | 2 => 16505937/381095
  | 3 => 906392536/8460309
  | 4 => 1207330789/5506710
  | 5 => 58849299684/155105665
  | 6 => 693860263313/1311347895
  | 7 => 26731715696/79062555
  | _ => 0
abbrev grid5 := graft 7 below5 edge5

/-- Ordered outer-to-inner, with spin J=2(8−q) at external charge 3. -/
def edge3 : ℕ → ℚ
  | 0 => 33/17
  | 1 => 18415/2952
  | 2 => 892150/62361
  | 3 => 76140015/2820103
  | 4 => 376012154/8460309
  | 5 => 791105063/12114762
  | 6 => 901176692850/10578206353
  | 7 => 703086835675/7605817791
  | 8 => 5990745027050/129298902447
  | _ => 0
abbrev grid3 := graft 8 below3 edge3

#print axioms recover
end AdS4CFT3.MellinOddKKWardNineteenTables
