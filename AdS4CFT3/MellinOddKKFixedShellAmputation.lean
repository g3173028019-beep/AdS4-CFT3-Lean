import AdS4CFT3.MellinOddKKPackedSixthReplay
import AdS4CFT3.MellinOddKKSparsePhysicalFrontier
/-!
# One new odd-charge OPE shell from original ordered Ward residues

Keep the previously measured triangle fixed. At outward position q
compute only the residual against the old triangle and the q fresh
entries already inserted on the new shell. The newly amputated entry
never appears in its own residual. This is a constructive fixed-charge
solver for higher physical twists: a scalar can be read without a
guessed continuous charge interpolant or any input from the loop.
-/
namespace AdS4CFT3.MellinOddKKFixedShellAmputation
open MellinOddKKPackedSixthReplay (read read_eq)
open MellinOddKKHigherRowCertificate (trial_exact)
open MellinOddKKChargeReadout (spectrum source_read block_read head_read)
open MellinOddKKTriangularReplay (cell addTerms_fin)
open MellinChargeGermCertificate (Entry)
abbrev Grid:=ℕ→ℕ→ℚ

/-- Equality at precisely the visited ancestors suffices; no vanishing
condition is placed on unseen higher-spin sectors. -/
theorem amputate {p d i j:ℕ} {g:Grid} (loc:i+j=d)
    (prior:∀a b,a+b<d ∨ (a+b=d ∧ a < i)→spectrum p a b=g a b):
    spectrum p i j=read g p i j:=by
  rw [read_eq,trial_exact,MellinOddKKChargeReadout.spectrum,cell]
  simp only [source_read,block_read,head_read,Entry.lit_val,addTerms_fin]
  have low (a:Fin i) (b:Fin (j+(i-a.val)+1)):spectrum p a b=g a b:=by
    apply prior;have:=a.isLt;have:=b.isLt;omega
  have angular (b:Fin j):spectrum p i b=g i b:=prior _ _ (.inl (by have:=b.isLt;omega))
  simp only [low,angular]

def grow (p d:ℕ) (base:Grid):ℕ→Grid
  | 0=>base
  | k+1=>
    let earlier:=grow p d base k
    let measured:=read earlier p k (d-k)
    fun i j=>if i=k ∧ i+j=d then measured else earlier i j

theorem checked {p d:ℕ} {base:Grid} (old:∀i j,i+j<d→spectrum p i j=base i j) (k:ℕ):
    ∀i j,i+j<d ∨ (i+j=d ∧ i<k)→spectrum p i j=grow p d base k i j:=by
  induction k with
  | zero=>intro i j h;exact old i j (by omega)
  | succ k ih=>
    intro i j h
    rw [grow]
    dsimp only
    split
    · rename_i hnew
      obtain ⟨rfl,shell⟩:=hnew
      have l:d-i=j:=by omega
      rw [l];exact amputate shell ih
    · rename_i hstay
      exact ih i j (by omega)

/-- Original source-resolved form of the inner scalar; constructive
and independent of any angular-integrated Mellin amplitude. -/
def interior (p d:ℕ) (base:Grid):ℚ:=grow p d base (d+1) d 0
theorem scalar {p d:ℕ} {base:Grid} (old:∀i j,i+j<d→spectrum p i j=base i j):
    spectrum p d 0=interior p d base:=checked old _ _ _ (by omega)

theorem complete {p d:ℕ} {base:Grid} (old:∀i j,i+j<d→spectrum p i j=base i j)
    {i j:ℕ} (inside:i+j≤d):spectrum p i j=grow p d base (d+1) i j:=checked old _ _ _ (by omega)
#print axioms scalar
end AdS4CFT3.MellinOddKKFixedShellAmputation
