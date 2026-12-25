import AdS4CFT3.MellinOddKKTwentyOneSourceGrid
import AdS4CFT3.MellinOddKKFiniteTwistCutFrame
/-!
# The ten-charge finite τ=21 spectral measure, independently of its source gluing

Evaluate the nine-plus-one candidate scalar tree contributions and
compare them with the original one-loop quartic. This file certifies
the arithmetic of the two sides, not the source history of the three
new scalar entries. The original-source theorem is separate. The
charge detector is the finite dimensionless KK ratio, not a probe of
the entire angular measure at the AdS flat limit.
-/
namespace AdS4CFT3.MellinOddKKTwentyOneTenMassTable
open Finset
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKTwentyOneSourceGrid (grid3 grid5 grid7)
open MellinOddKKFiniteTwistCutFrame (tree loop charge)
def readout (b q l:ℕ):ℚ:=
  if b=0 then grid3 q l else if b=1 then grid5 q l else
  if b=2 then grid7 q l else MellinOddKKSixthTriangle.table (oddCharge b) q l
def sample (b q:ℕ):ℚ:=readout b q 0
def mass (b:ℕ):ℚ:=tree sample 9 b
def share (b:ℕ):ℚ:=mass b/loop 9
theorem finite_sum:(∑b∈range 10,mass b)=loop 9 :=by decide +kernel
theorem positives:∀b:Fin 10,0<share b.val:=by decide +kernel
theorem mean_charge:(∑b∈range 10,share b*charge 9 b)=600481553170436567/693537334544564224:=by decide +kernel

theorem source_budget : (7+1)+(8+1)+(9+1)=27 ∧
    ((range 10).sum fun i:ℕ=>i+1)=55 ∧
    ((range 10).sum fun i:ℕ=>(10-i)*(i+1))=220:=by
  refine ⟨by norm_num,?_,?_⟩ <;> decide +kernel

theorem loop_scale : loop 9=5953217276975373079234560000/58642669:=by decide +kernel

theorem endpoints : share 0=9952370134105/189146545784881152 ∧
    share 9=410909181683/1305670057984:=by decide +kernel

def dispersion : ℚ := ∑b∈range 10,share b*
  (charge 9 b-∑j∈range 10,share j*charge 9 j)^2

theorem charge_spread : dispersion=76622960316682881679186042212296935/
    4328946309664609168554250434546499584:=by
  unfold dispersion
  rw [mean_charge]
  decide +kernel

/-- Any finite KK detector can be reconstructed from the ten actual
channel masses once their Ward provenance is supplied. -/
theorem calibrated (f:ℚ→ℚ):
    (∑b∈range 10,mass b*f (charge 9 b))=loop 9*(∑b∈range 10,share b*f (charge 9 b)):=by
  have nz:loop 9≠0:=by rw [loop_scale];norm_num
  unfold share;rw [mul_sum]
  apply sum_congr rfl;intro b _
  field_simp
#print axioms finite_sum
#print axioms charge_spread
end AdS4CFT3.MellinOddKKTwentyOneTenMassTable
