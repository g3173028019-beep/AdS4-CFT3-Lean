import AdS4CFT3.MellinOddKKFiniteTwistCutFrame
import AdS4CFT3.MellinOddKKBarnesNewtonCoordinates
/-!
# Direct pole inversion of the odd scalar loop without any gamma identities

At integer radial level the half-factorial pole residue is a single
rising polynomial in the original pole index. Alternation over the
first m+1 residues is its genuine m-th forward difference. The
monomial calculation below works also above the largest shell where
the two independent boundary trees have been measured completely.
-/
namespace AdS4CFT3.MellinOddKKLoopPoleCalculus
open Finset
open MellinOddKKFiniteTwistCutFrame (h f poles)
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKLeadingWardCrossing (chain)
theorem half_step (n:ℕ):h (n+1)=((n:ℚ)+1/2)*h n:=by
  cases n with
  | zero=>decide +kernel
  | succ n=>
    unfold h
    rw [show 2*(n+1+1)-1=(2*(n+1)-1)+2 by omega,Nat.doubleFactorial_add_two,
      pow_succ (2:ℚ) (n+1),Nat.cast_mul]
    push_cast [Nat.cast_sub (by omega:1≤2*(n+1))]
    ring
theorem hpos (n:ℕ):0<h n:=by unfold h;positivity
theorem fpos (n:ℕ):0<f n:=by unfold f;positivity
theorem fact_step (n:ℕ):f (n+1)=((n:ℚ)+1)*f n:=by simp [f,Nat.factorial_succ]
theorem half_chain (n k:ℕ):h (n+k)=h n*poch ((n:ℚ)+1/2) k:=by
  induction k with
  | zero=>simp [poch]
  | succ k ih=>
    rw [←Nat.add_assoc,half_step,ih,poch];push_cast;ring

def ordinate (m:ℕ):ℚ:=m+11/2
def tower (m j:ℕ):ℚ:=f (m+4+j)/f (4+j)*poch (3/2+m) (4+j)
theorem channel (m i j:ℕ):
    (h (m+i+5)/h (i+1))*poch (ordinate m+i) j=poch (3/2+i) (m+4+j):=by
  rw [show m+i+5=(i+1)+(m+4) by omega,half_chain]
  rw [chain (3/2+i) (m+4) j]
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  rw [show ((i:ℚ)+1)+1/2=3/2+i by ring,show 3/2+(i:ℚ)+(m+4)=ordinate m+i by unfold ordinate;ring]
  field_simp [(hpos _).ne']
theorem falling (m j:ℕ):((m+4+j).descFactorial m:ℚ)=f (m+4+j)/f (4+j):=by
  apply (eq_div_iff (fpos _).ne').2
  have E:=Nat.factorial_mul_descFactorial (by omega : m≤m+4+j)
  rw [show m+4+j-m=4+j by omega,mul_comm] at E
  unfold f;exact_mod_cast E
theorem inverted (m j:ℕ):poles m (fun i=>poch (ordinate m+i) j)=tower m j:=by
  have E:=congrFun (MellinOddKKBarnesNewtonCoordinates.iter (3/2) (m+4+j) m (by omega)) 0
  rw [fwdDiff_iter_eq_sum_shift] at E
  simp only [nsmul_one,zero_add,zsmul_eq_mul,Pi.smul_apply,smul_eq_mul,Int.cast_mul,Int.cast_pow,
    Int.cast_neg,Int.cast_one,Int.cast_natCast,Nat.cast_zero,add_zero] at E
  rw [show m+4+j-m=4+j by omega,falling] at E
  unfold poles tower
  convert E using 1
  apply sum_congr rfl;intro i hi
  rw [mul_assoc _ (h _/h _) _,channel]
  simp
theorem baseline (m:ℕ):poles m (fun _=>1)=tower m 0:=by simpa only [poch] using inverted m 0
theorem positive (m j:ℕ):0<tower m j:=by
  unfold tower;exact mul_pos (div_pos (fpos _) (fpos _))
    (MellinOddKKRegularChargeContinuation.rising_pos _ (by positivity))

def moment (m j:ℕ):ℚ:=poch ((m:ℚ)+5) j*poch (ordinate m) j/poch 5 j
theorem raise (m j:ℕ):tower m (j+1)=tower m j*((m+5+j:ℚ)*(ordinate m+j)/(5+j)):=by
  unfold tower ordinate
  rw [show m+4+(j+1)=(m+4+j)+1 by omega,show 4+(j+1)=(4+j)+1 by omega,
    fact_step,fact_step,poch]
  push_cast;field_simp (disch:=first | positivity | exact (fpos _).ne') <;> ring
theorem normalized (m j:ℕ):tower m j=tower m 0*moment m j:=by
  induction j with
  | zero=>simp [moment,poch]
  | succ j ih=>
    rw [raise,ih];unfold moment
    simp only [poch]
    field_simp (disch:=first | positivity | exact (MellinOddKKRegularChargeContinuation.rising_pos _ (by norm_num:0<(5:ℚ))).ne') <;>ring
#print axioms inverted
end AdS4CFT3.MellinOddKKLoopPoleCalculus
