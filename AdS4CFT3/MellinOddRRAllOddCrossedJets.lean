import AdS4CFT3.MellinOddRRAllOddResultRational
import AdS4CFT3.MellinOddRRAllOddBarnesCrossingKernel
/-!
# Actual two crossed angular jets in rational coordinates at all odd twists

The current positive nonlocal angular Barnes row is now
exactly rational times pi. Apply the genuine finite Pfaff
reflection under the physical contour integral before the
infinite radial KK sum. The result is the original
two-orientation angular Taylor row at every odd shell.
-/
namespace AdS4CFT3.MellinOddRRAllOddCrossedJets
open Real Finset MeasureTheory
open MellinOddRRAllOddBarnesInput (Input kernel)
open MellinOddRRAllOddBarnesCrossingKernel (ker w act)
open MellinOddRRAllOddNonlocalWeight (residualWeight)
open MellinOddRRAllOddBarnesIntegrated (measured result)
open MellinOddRRAllOddResultRational (Q)
noncomputable section

def row (r n:ℕ):ℚ:=Q r n/(n.factorial:ℚ)
def angular (r n:ℕ):ℚ:=row r n+act r (row r) n

def jet (o:Bool) (r n k:ℕ):ℂ:=(residualWeight r k:ℂ)*
  ((1/(2*π:ℂ))*(∫y:ℝ,ker o r n k y))

theorem one (B:Input) (r n:ℕ):
    HasSum (jet false r n) ((π:ℂ)*(row r n:ℂ)):=by
  have H:=(MellinOddRRAllOddBarnesIntegrated.integrated B r n).div_const (n.factorial:ℂ)
  have E:(result r n:ℂ)/(n.factorial:ℂ)=(π:ℂ)*(row r n:ℂ):=by
    rw [MellinOddRRAllOddResultRational.actual]
    unfold row
    push_cast
    ring
  rw [E] at H
  apply H.congr_fun
  intro k
  unfold jet ker measured
  simp only [Bool.false_eq_true,ite_false]
  rw [integral_div]
  ring

theorem other (B:Input) (r n:ℕ):
    HasSum (jet true r n) ((π:ℂ)*(act r (row r) n:ℂ)):=by
  have H:HasSum (fun k=>∑i∈range (n+1),(w r n i:ℂ)*jet false r i k)
      (∑i∈range (n+1),(w r n i:ℂ)*((π:ℂ)*(row r i:ℂ))):=
    hasSum_sum (fun i _=>(one B r i).mul_left (w r n i:ℂ))
  have E:(∑i∈range (n+1),(w r n i:ℂ)*((π:ℂ)*(row r i:ℂ)))=
      (π:ℂ)*(act r (row r) n:ℂ):=by
    unfold act
    push_cast
    rw [mul_sum]
    apply sum_congr rfl;intro i hi;ring
  rw [E] at H
  apply H.congr_fun
  intro k
  unfold jet
  rw [MellinOddRRAllOddBarnesCrossingKernel.fixed]
  dsimp only
  rw [integral_finsetSum _ (fun i _=>(MellinOddRRAllOddBarnesCrossingKernel.integrable B r i k).const_mul _)]
  simp_rw [integral_const_mul]
  rw [mul_sum,mul_sum]
  apply sum_congr rfl;intro i hi;ring

theorem actual (B:Input) (r n:ℕ):
    HasSum (fun k=>jet false r n k+jet true r n k) ((π:ℂ)*(angular r n:ℂ)):=by
  have H:=(one B r n).add (other B r n)
  unfold angular
  push_cast
  convert H using 1
  ring

#print axioms actual
end
end AdS4CFT3.MellinOddRRAllOddCrossedJets
