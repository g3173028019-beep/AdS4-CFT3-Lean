import AdS4CFT3.MellinOddKKThirdDegreeLedger
/-!
# Exact interpolation certificates on the smaller third-triangle cells

The number of points in each proof is one above the independently
certified residual degree. These finite replays are algebraic
certificates for *all* nonsingular charges, not exploratory simulations.
-/
namespace AdS4CFT3.MellinOddKKThirdLowerReplay
open MellinOddKKTriangularReplay (consistentCell)
set_option maxHeartbeats 12000000
set_option maxRecDepth 60000
def Checked (q l n:ℕ):Prop:=∀i:Fin n,consistentCell ((i.val:ℚ)+2) q l
instance (q l n:ℕ):Decidable (Checked q l n):=inferInstanceAs (Decidable (∀i:Fin n,_))

theorem c00:Checked 0 0 2:=by decide +kernel
theorem c01:Checked 0 1 8:=by decide +kernel
theorem c02:Checked 0 2 18:=by decide +kernel
theorem c10:Checked 1 0 15:=by decide +kernel
theorem c11:Checked 1 1 28:=by decide +kernel
theorem c20:Checked 2 0 29:=by decide +kernel
end AdS4CFT3.MellinOddKKThirdLowerReplay
