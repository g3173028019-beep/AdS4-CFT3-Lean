import AdS4CFT3.TwistedVacuumTightness
import Mathlib.Algebra.Order.Chebyshev
/-! # No atoms in any macroscopic subsequential true vacuum distribution
A finite, uniform occupancy estimate applies to every moving radial interval.
Its normalized mass squared is O(width+N^{-1/2}) on the √N scale; this
rules out collapsing clusters even without knowing the limiting density. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Finset Real
private theorem fiber_occupancy {N:ℕ}(r:Fin N→ℝ)(S:Finset (Fin N)){K:ℕ}(f:Fin N→ℕ)
    (code:∀i∈S,f i<K)(width:∀i∈S,∀j∈S,f i=f j→|r i-r j|≤1):
    (S.card:ℝ)^2≤(K:ℝ)*closePairs r:=by
  let F:=fun k=>S.filter (fun i=>f i=k)
  let n:=fun k=>(F k).card
  have map:(S:Set (Fin N)).MapsTo f (range K):=fun i hi=>mem_range.mpr (code i hi)
  have tot:(S.card:ℝ)=∑k∈range K,(n k:ℝ):=by exact_mod_cast card_eq_sum_card_fiberwise map
  have c2(k:ℕ): (n k:ℝ)^2=∑i∈F k,(n (f i):ℝ):=by
    have e:∀i∈F k,(n (f i):ℝ)=(n k:ℝ):=fun i hi=>congrArg (fun j=>(n j:ℝ)) (mem_filter.mp hi).2
    rw [sum_congr rfl e,sum_const,nsmul_eq_mul,pow_two]
  have sum2:(∑k∈range K,(n k:ℝ)^2)=∑i∈S,(n (f i):ℝ):=by
    simp_rw [c2];exact sum_fiberwise_of_maps_to map (fun i=>(n (f i):ℝ))
  have e(i:Fin N)(hi:i∈S): (n (f i):ℝ)≤∑j:Fin N,if |r i-r j|≤1 then (1:ℝ) else 0:=by
    let Q:=F (f i)
    have q: (n (f i):ℝ)=∑j∈Q,if |r i-r j|≤1 then (1:ℝ) else 0:=by
      have z:∀j∈Q,(if |r i-r j|≤1 then (1:ℝ) else 0)=1:=fun j hj=>if_pos (width i hi j (mem_filter.mp hj).1 (mem_filter.mp hj).2.symm)
      rw [sum_congr rfl z];simp [Q,n]
    rw [q];apply sum_le_sum_of_subset_of_nonneg (subset_univ Q);intros;split_ifs <;>norm_num
  have upper:(∑i∈S,(n (f i):ℝ))≤closePairs r:=by
    apply (sum_le_sum e).trans;unfold closePairs;apply sum_le_sum_of_subset_of_nonneg (subset_univ S)
    intros;apply sum_nonneg;intros;split_ifs <;>norm_num
  have h:=sq_sum_le_card_mul_sum_sq (s:=range K) (f:=fun k=>(n k:ℝ))
  rw [←tot,card_range,sum2] at h;exact h.trans (mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg _))
def intervalCount {N:ℕ}(r:Fin N→ℝ)(u L:ℝ):ℕ:=(univ.filter (fun i=>r i∈Set.Icc u (u+L))).card
theorem interval_occupancy {N:ℕ}(r:Fin N→ℝ)(u:ℝ){L:ℝ}(hL:0≤L):
    (intervalCount r u L:ℝ)^2≤(L+1)*closePairs r:=by
  let S:=univ.filter (fun i=>r i∈Set.Icc u (u+L))
  let f:=fun i=>⌊r i-u⌋₊
  have b(i:Fin N)(hi:i∈S):0≤r i-u ∧ r i-u≤L:=by
    have h:= (mem_filter.mp hi).2;exact ⟨by linarith [h.1],by linarith [h.2]⟩
  have h:=fiber_occupancy r S (K:=⌊L⌋₊+1) f (fun i hi=>by dsimp [f];exact Nat.lt_succ_of_le (Nat.floor_mono (b i hi).2)) (by
    intro i hi j hj eq;dsimp [f] at eq
    have iL:=Nat.floor_le (b i hi).1;have iU:=Nat.lt_floor_add_one (r i-u)
    have jL:=Nat.floor_le (b j hj).1;have jU:=Nat.lt_floor_add_one (r j-u)
    rw [eq] at iL iU;apply abs_le.mpr;constructor <;>linarith)
  have nn:0≤closePairs r:=by unfold closePairs;apply sum_nonneg;intros;apply sum_nonneg;intros;split_ifs <;>norm_num
  exact h.trans (mul_le_mul_of_nonneg_right (by push_cast;linarith [Nat.floor_le hL]) nn)
theorem scaled_occupancy {N:ℕ}{w:Point N}(hN:0<N)(S:State 1 w)(u:ℝ){ε:ℝ}(he:0≤ε):
    potential 1 0*((intervalCount (rpart w) (u*Real.sqrt N) (ε*Real.sqrt N):ℝ)/(N:ℝ))^2
    ≤2*saddleScale*(ε+1/Real.sqrt N):=by
  let n:ℝ:=N;let b:=Real.sqrt n
  have np:0<n:=by dsimp [n];exact_mod_cast hN
  have bp:0<b:=Real.sqrt_pos.mpr np
  have b2:b^2=n:=Real.sq_sqrt np.le
  let m:ℝ:=intervalCount (rpart w) (u*b) (ε*b)
  have P:=interval_occupancy (rpart w) (u*b) (show 0≤ε*b by positivity)
  have C:=vacuum_close_pairs hN S
  have plo:=mul_le_mul_of_nonneg_left P potential_one_pos.le
  have clo:=mul_le_mul_of_nonneg_left C (show 0≤ε*b+1 by positivity)
  change (potential 1 0*m^2)≤_ at plo;change _≤(ε*b+1)*(2*saddleScale*n*b) at clo
  have g:potential 1 0*m^2≤(ε*b+1)*(2*saddleScale*n*b):=by linarith
  change potential 1 0*(m/n)^2≤2*saddleScale*(ε+1/b)
  rw [div_pow,←mul_div_assoc,div_le_iff₀ (sq_pos_of_pos np)]
  apply g.trans_eq;rw [←b2];field_simp [bp.ne'] <;>ring
#print axioms scaled_occupancy
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy

