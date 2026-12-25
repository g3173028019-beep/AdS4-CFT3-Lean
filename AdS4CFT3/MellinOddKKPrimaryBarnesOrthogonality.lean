import AdS4CFT3.MellinOddKKMixedLegBarnesMoment
/-!
# Physical four-leg leading Mack polynomial under the true Barnes integral

At fixed total angular degree J, the mixed Barnes moment has a common
denominator independent of which leg carries j. Its signed binomial
sum is exactly one Newton difference of (A+m)_n. Thus no guessed
scalar conformal block or assumed all-spin orthogonality enters.
-/
namespace AdS4CFT3.MellinOddKKPrimaryBarnesOrthogonality
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKDirichletNodeFunctional (B)
open MellinOddKKPrimaryColumnCollapse (single)
open MellinOddKKMixedLegBarnesMoment (measure wave first mixed rising_pair ordinary RisingBasis)
open MellinOddKKChargeReadout (newton₀ moment₀ head₀ mag₀)
open MellinOddKKIntegerReplay (sum_range)
noncomputable section

def pref (A:ℚ) (J j:ℕ):ℚ:=(J.choose j:ℚ)*(-1:ℚ)^j/(poch A (J-j)*poch A j)

theorem expansion (A:ℚ) (J:ℕ):
    (fun m:ℕ=>single J (A+m) (-(m:ℚ)))=∑j∈range (J+1),pref A J j • wave A (J-j) j:=by
  funext m;simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,single,pref,wave]
  apply sum_congr rfl;intro j hj
  unfold B;rw [show A+m+ -(m:ℚ)=A by ring]
  simp only [poch,Nat.add_zero,Nat.zero_add,mul_one,one_mul]
  ring

def fixed (A:ℚ) (n J:ℕ):ℚ:=poch A n*poch A J/(poch (2*A) (n+J)*n.factorial)

theorem derivative {A:ℚ} (hA:0<A) (n J:ℕ) (base:RisingBasis J):
    measure A n J (fun m:ℕ=>single J (A+m) (-m))=
      fixed A n J*((J.factorial:ℚ)*newton₀ (fun m=>poch (A+m) n) J):=by
  rw [expansion,map_sum]
  simp only [map_smul,smul_eq_mul]
  have val (j:ℕ) (hj:j≤J):pref A J j*measure A n J (wave A (J-j) j)=
      fixed A n J*((-1:ℚ)^j*(J.choose j:ℚ)*poch (A+j) n):=by
    rw [first hA base n (J-j) j (by omega)]
    have K:=rising_pair hA n J j hj
    unfold pref fixed
    linear_combination ((-1:ℚ)^j*(J.choose j:ℚ))*K
  rw [sum_congr rfl (fun j hj=>val j (by have:=mem_range.mp hj;omega)),←mul_sum]
  unfold newton₀
  field_simp

def origin (A:ℚ) (J:ℕ):ℚ:=(-2:ℚ)^J*poch A J^2/poch (2*A+J-1) J

theorem true_nodes {V:ℤ} (hV:1<V) (n J:ℕ) (base:RisingBasis J):
    let A:ℚ:=(V:ℚ)/2
    measure A n J (MellinOddKKIntegerReplay.node V J 0)=
      origin A J*fixed A n J*((J.factorial:ℚ)*newton₀ (fun m=>poch (A+m) n) J):=by
  let A:ℚ:=(V:ℚ)/2
  have f:MellinOddKKIntegerReplay.node V J 0=origin A J • (fun m:ℕ=>single J (A+m) (-m)):=by
    funext m;rw [MellinOddKKSingleSumPrimaryNode.all_nodes hV,
      MellinOddKKPrimaryAngularNormalization.original hV J]
    change _=origin A J*_
    unfold origin A;rw [show 2*((V:ℚ)/2)=(V:ℚ) by ring]
  dsimp only
  have hv:1<(V:ℚ):=by exact_mod_cast hV
  have H:0<A:=by unfold A;linarith
  rw [f,map_smul,smul_eq_mul,derivative H _ _ base] <;> ring

theorem block_paired (p i J d n:ℕ):
    let V:ℤ:=(p:ℤ)+4+2*i;let A:ℚ:=(V:ℚ)/2
    MellinOddKKIntegerReplay.block p i J d n=
      head₀ p i J*mag₀ A J d*measure (A+d) n J (MellinOddKKIntegerReplay.node V J d):=by
  unfold MellinOddKKIntegerReplay.block;dsimp only
  rw [sum_range,ordinary];congr 1
  apply sum_congr rfl;intro k hk;congr 1
  unfold newton₀;rw [sum_range];congr 1
  apply sum_congr rfl;intro m hm
  have b:m<J+1:=by have:=mem_range.mp hm;have:=mem_range.mp hk;omega
  simp only [List.getElem?_toArray,List.getElem?_map,List.getElem?_range b,Option.map_some,Option.getD_some]

#print axioms derivative
#print axioms true_nodes
end
end AdS4CFT3.MellinOddKKPrimaryBarnesOrthogonality
