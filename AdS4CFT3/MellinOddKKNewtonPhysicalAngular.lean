import AdS4CFT3.MellinOddKKNewtonChargeFilter
import AdS4CFT3.MellinOddKKAngularFactorExtraction
/-!
# Joint charge/node degree on the actual four-leg Mack wave

The variable abscissa m must not enter through the summation domain.
The two negative integral Pochhammer legs vanish whenever their index
is beyond m, so the original finite four-leg simplex can be restored
before the Newton test. Each of its terms now has a charge-only part
and precisely J−2r other linear factors; the latter bound also controls
its angular-node degree.
-/
namespace AdS4CFT3.MellinOddKKNewtonPhysicalAngular
open Finset Polynomial
open MellinOddKKNewtonChargeFilter (Good extend replace independent polar)
open MellinChargeRayCertificate (Affine c)
open MellinOddKKPolynomialAngularShell (line line_eval liftP lift_eval scalar)
open MellinOddKKAngularFactorExtraction (pair pair_degree reducedTerm row)
open MellinOddKKCompositionQuadrature (poch)
noncomputable section

theorem affine (a:Affine) (z:ℚ):Good 1 1 (fun p m=>a.at p+z*(m:ℚ)) :=by
  have D:(line a).natDegree≤1:=by unfold line;compute_degree
  have U:=extend (independent (line a) D) (show 1≤1 by decide) (show 0≤1 by decide)
  have V:=polar (C z*X) (D:=1) (by compute_degree)
  simpa only [line_eval,eval_mul,eval_X,eval_C] using MellinOddKKNewtonChargeFilter.add U V

theorem rising (a:Affine) (z:ℚ) (n:ℕ):Good n n (fun p m=>poch (a.at p+z*(m:ℚ)) n) :=by
  induction n with
  | zero=>simpa [poch] using independent (1:ℚ[X]) (D:=0) (by simp)
  | succ n ih=>
    have H:=MellinOddKKNewtonChargeFilter.mul (affine (a+c n) z) ih
    rw [Nat.add_comm 1 n] at H
    apply replace H;intro p m
    simp only [MellinChargeRayCertificate.add_at,MellinChargeRayCertificate.c_at,poch]
    ring

def constant (i j k e:ℕ):ℚ:=(-1:ℚ)^(i+e)/
  ((i.factorial:ℚ)*j.factorial*k.factorial*e.factorial)
def chargePart (a:Affine) (J r i j k e:ℕ):ℚ[X]:=C (constant i j k e)*
  (pair (a-c (1/2)) (J/2) (J-r-i-j) (J-r-k-e)*
    pair (c 1-a-c J) (J/2) (J-r-i-k) (J-r-j-e))

theorem charge_degree (a:Affine) {J r i j k e:ℕ} (hr:2*r≤J) (tot:i+j+k+e=J-2*r):
    (chargePart a J r i j k e).natDegree≤2*J-2*(J/2) :=by
  have U:J/2≤J-r-i-j ∨ J/2≤J-r-k-e:=by omega
  have V:J/2≤J-r-i-k ∨ J/2≤J-r-j-e:=by omega
  apply (natDegree_C_mul_le ..).trans
  apply (MellinOddKKPolynomialAngularShell.mul_cap (pair_degree _ U) (pair_degree _ V)).trans
  omega

theorem term (a:Affine) (J d r i j k e:ℕ) (hr:2*r≤J) (tot:i+j+k+e=J-2*r):
    Good (3*J-2*r-2*(J/2)) (J-2*r) (fun p m=>(reducedTerm a J d m r i j k e).eval p) :=by
  have fixed:=independent _ (charge_degree a hr tot)
  have minus:=MellinOddKKNewtonChargeFilter.mul (rising (c 0) (-1) j) (rising (c 0) (-1) k)
  have plus:=MellinOddKKNewtonChargeFilter.mul (rising (a+c d) 1 i) (rising (a+c d) 1 e)
  have W:=MellinOddKKNewtonChargeFilter.mul (MellinOddKKNewtonChargeFilter.mul fixed minus) plus
  apply replace (extend W (by omega) (by omega));intro p m
  simp only [chargePart,reducedTerm,scalar,constant,eval_mul,eval_C,lift_eval,
    MellinChargeRayCertificate.add_at,MellinChargeRayCertificate.c_at,zero_add,neg_one_mul,one_mul]
  ring

theorem vanished (a:Affine) (J d m r i j k e:ℕ) (p:ℚ) (out:m<j ∨ m<k):
    (reducedTerm a J d m r i j k e).eval p=0:=by
  rcases out with h|h <;> simp [reducedTerm,scalar,MellinOddKKCompositionQuadrature.poch_neg_nat h]

theorem wave (a:Affine) (J d r:ℕ) (hr:2*r≤J):
    Good (3*J-2*r-2*(J/2)) (J-2*r) (fun p m=>(row a J d m r).eval p) :=by
  let I:Finset (Fin 4→Fin (J+1)):=univ.filter (fun K=>(K 0).val+(K 1).val+(K 2).val+(K 3).val=J-2*r)
  have Q:=MellinOddKKNewtonChargeFilter.finite I
    (fun K p m=>(reducedTerm a J d m r (K 0) (K 1) (K 2) (K 3)).eval p)
    (fun K h=>term a J d r _ _ _ _ hr (mem_filter.mp h).2)
  apply replace Q;intro p m
  have E:=MellinOddKKCompositionQuadrature.reindex
    (fun i j k e=>(reducedTerm a J d m r i j k e).eval p) m (M:=J-2*r) (J:=J)
    (by omega) (fun i j k e h=>vanished a J d m r i j k e p h)
  simpa only [row,I,eval_finsetSum] using E

#print axioms wave
end
end AdS4CFT3.MellinOddKKNewtonPhysicalAngular
