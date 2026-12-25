import AdS4CFT3.MellinOddRRAllOddBarnesInput
import AdS4CFT3.MellinOddRRAllOddBarnesOuterLow
import AdS4CFT3.MellinOddRRAllOddBarnesOuterHigher
/-!
# Exact integrated nonlocal angular RR tower at every odd shell

All radial KK sums and the subsequent outer Barnes sums
are now evaluated. Their original pole-residue weights
are nonnegative, so Tonelli permits the actual double
summation. The sole analytic input is the true generic
historical Barnes resolvent identity at the physical
contour. No descendant/CFT data enters this calculation.
-/
namespace AdS4CFT3.MellinOddRRAllOddBarnesIntegrated
open Real Filter Finset MeasureTheory
open MellinOddRRAllOddBarnesInput (Input kernel coefficient X)
open MellinOddRRAllOddBarnesOuterCore (A Y V outer)
open MellinOddRRAllOddNonlocalWeight (residualWeight column)
open MellinOddRRAllOddNonlocalColumns (value)
open MellinOddKKCompositionQuadrature (poch)
noncomputable section

def result :ℕ→ℕ→ℝ
  | 0=>MellinOddRRAllOddBarnesOuterLow.value0
  | 1=>MellinOddRRAllOddBarnesOuterLow.value1
  | u+2=>MellinOddRRAllOddBarnesOuterHigher.answer u

theorem outer_sum (r n:ℕ):HasSum (outer r n) (result r n):=by
  cases r with
  | zero=>exact MellinOddRRAllOddBarnesOuterLow.summed0 n
  | succ r=>
    cases r with
    | zero=>exact MellinOddRRAllOddBarnesOuterLow.summed1 n
    | succ u=>exact MellinOddRRAllOddBarnesOuterHigher.summed u n

def F (r n j k:ℕ):ℝ:=V r n j*(column r j k:ℝ)

theorem nonnegative (r n j k:ℕ):0≤F r n j k:=by
  have C:0≤(column r j k:ℝ):=by exact_mod_cast MellinOddRRAllOddNonlocalWeight.column_nonnegative r j k
  have P:0<Gamma (Y r n+j):=Gamma_pos_of_pos (by unfold Y;positivity)
  unfold F V
  positivity

theorem column_exact (r n j:ℕ):HasSum (F r n j) (outer r n j):=
  (MellinOddRRAllOddNonlocalColumns.summed r j).mul_left (V r n j)

def measured (r n k:ℕ):ℂ:=(residualWeight r k:ℂ)*((1/(2*π:ℂ))*(∫y:ℝ,kernel r n k y))

theorem term (r n j k:ℕ):F r n j k=(residualWeight r k:ℝ)*coefficient r n k j:=by
  unfold F coefficient X
  rw [MellinOddRRAllOddNonlocalWeight.column_transport]
  push_cast
  ring

theorem integrated (B:Input) (r n:ℕ):HasSum (measured r n) (result r n:ℂ):=by
  have C (j:ℕ):(∑'k,F r n j k)=outer r n j:=(column_exact r n j).tsum_eq
  have S:Summable (Function.uncurry (F r n)):=by
    apply (summable_prod_of_nonneg (f:=Function.uncurry (F r n)) (fun p=>nonnegative r n p.1 p.2)).2
    exact ⟨fun j=>(column_exact r n j).summable,by
      simpa only [Function.uncurry_apply_pair,C] using (outer_sum r n).summable⟩
  have T:(∑'k,∑'j,F r n j k)=result r n:=by
    rw [S.tsum_comm];simp only [C];exact (outer_sum r n).tsum_eq
  have R:HasSum (fun k=>∑'j,F r n j k) (result r n):=T ▸ S.prod_symm.prod.hasSum
  have E (k:ℕ):measured r n k=((∑'j,F r n j k:ℝ):ℂ):=by
    unfold measured
    rw [(B r n k).2]
    simp_rw [term,tsum_mul_left,Complex.ofReal_mul]
    push_cast <;> rfl
  exact (Complex.ofRealCLM.hasSum R).congr_fun (fun k=>by simpa using E k)

#print axioms integrated
end
end AdS4CFT3.MellinOddRRAllOddBarnesIntegrated
