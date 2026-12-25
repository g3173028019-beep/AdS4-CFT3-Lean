import AdS4CFT3.TwistedHomotopyKernels
/-! # Finite-graph shell exclusion, uniform in the homotopy parameter
An escaping high shell has a gap to its complement. Antisymmetry cancels
all internal edges, and the bounded crossing error cannot compensate the
strict positive phase of every vertex in that shell. No assumption on
spatial ordering of the r_i is required. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Finset
private def shell {N:ℕ}(r:Fin N→ℝ)(R D:ℝ)(m:ℕ):Finset (Fin N):=univ.filter fun i=>R+(m:ℝ)*D<r i
private theorem gap_shell {N:ℕ}{r:Fin N→ℝ}{R D:ℝ}(hD:0≤D)(large:∃i,R+N*D<r i):
    ∃P:Finset (Fin N),P.Nonempty ∧ (∀i∈P,R<r i) ∧ (∀i∈P,∀j∉P,D≤r i-r j):=by
  classical
  let S:=shell r R D
  have down(m:ℕ):S (m+1)⊆S m:=by
    intro i hi;have q: R+((m+1:ℕ):ℝ)*D<r i:=(mem_filter.mp hi).2
    apply mem_filter.mpr;refine ⟨mem_univ _,?_⟩;push_cast at q;linarith
  obtain ⟨i,hi⟩:=large
  have full(m:ℕ)(hm:m≤N):i∈S m:=by
    apply mem_filter.mpr;refine ⟨mem_univ _,?_⟩
    have mn:(m:ℝ)≤(N:ℝ):=by exact_mod_cast hm
    nlinarith [mul_nonneg (sub_nonneg.mpr mn) hD]
  have hit:∃m<N,S m=S (m+1):=by
    by_contra! h
    have descent(m:ℕ)(hm:m≤N):(S m).card+m≤N:=by
      induction m with
      | zero=>simpa using Finset.card_le_univ (S 0)
      | succ m ih=>
        have X:=card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨down m,(h m (by omega)).symm⟩)
        have Y:=ih (by omega);omega
    have g:=descent N le_rfl;have f:=card_pos.mpr (show (S N).Nonempty from ⟨i,full N le_rfl⟩);omega
  obtain ⟨m,hm,eq⟩:=hit;refine ⟨S m,⟨i,full m hm.le⟩,?_,?_⟩
  · intro a ha;have E: R+(m:ℝ)*D<r a:=(mem_filter.mp ha).2;linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hD]
  · intro a ha b hb
    have A:R+((m+1:ℕ):ℝ)*D<r a:=(mem_filter.mp (eq ▸ ha : a∈S (m+1))).2
    have B:r b≤R+(m:ℝ)*D:=le_of_not_gt (fun eb=>hb (mem_filter.mpr ⟨mem_univ _,eb⟩))
    push_cast at A;linarith
private theorem cancel_internal {N:ℕ}(f:Fin N→Fin N→ℝ)(anti:∀i j,f i j= -f j i)(P:Finset (Fin N)):
    (∑i∈P,∑j∈P,f i j)=0:=by
  have s:(∑i∈P,∑j∈P,f i j)= -(∑i∈P,∑j∈P,f i j):=by
    calc
      _=∑i∈P,∑j∈P,-f j i:=sum_congr rfl (fun i _=>sum_congr rfl (fun j _=>anti i j))
      _=_:=by simp only [sum_neg_distrib];rw [Finset.sum_comm]
  linarith
theorem one_sided_cap {N:ℕ}{r φ:Fin N→ℝ}{f:Fin N→Fin N→ℝ}{t R D η ε:ℝ}
    (hD:0≤D)(hη:0<η)(hε:0≤ε)(small:(N:ℝ)*ε<η)(ht:0≤t)(ht1:t≤1)
    (eq:∀i,φ i+t*(∑j,f i j)=0)(anti:∀i j,f i j= -f j i)
    (large:∀i,R<r i→η≤φ i)(tail:∀i j,D≤r i-r j→ -ε≤f i j):
    ∀i,r i≤R+N*D:=by
  classical
  intro o;by_contra! high
  obtain ⟨P,hP,rP,gap⟩:=gap_shell hD ⟨o,high⟩
  let Q:=univ\P
  have split(i): (∑j,f i j)=(∑j∈P,f i j)+∑j∈Q,f i j:=by
    dsimp only [Q];rw [add_comm,Finset.sum_sdiff (subset_univ P)]
  have E:(∑i∈P,φ i)+t*(∑i∈P,∑j∈Q,f i j)=0:=by
    have H:=Finset.sum_eq_zero (s:=P) (fun i _=>eq i)
    simp_rw [split,mul_add] at H
    simp only [sum_add_distrib,←mul_sum,cancel_internal f anti P,mul_zero,zero_add,add_zero] at H
    exact H
  have phi:(P.card:ℝ)*η≤∑i∈P,φ i:=by
    have H:=sum_le_sum (s:=P) (fun i hi=>large i (rP i hi));simpa only [sum_const,nsmul_eq_mul] using H
  have fs:-(P.card:ℝ)*Q.card*ε≤∑i∈P,∑j∈Q,f i j:=by
    have H:=sum_le_sum (s:=P) (fun i hi=>sum_le_sum (s:=Q) (fun j hj=>tail i j (gap i hi j (mem_sdiff.mp hj).2)))
    simp only [sum_const,nsmul_eq_mul] at H;convert H using 1;ring
  have qN:(Q.card:ℝ)≤N:=by exact_mod_cast (show Q.card≤N by simpa using Finset.card_le_univ Q)
  have cp:0<(P.card:ℝ):=by exact_mod_cast card_pos.mpr hP
  have tQ:t*(Q.card:ℝ)*ε≤(N:ℝ)*ε:=mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (Nat.cast_nonneg _) ht1).trans qN) hε
  have e:=mul_le_mul_of_nonneg_left fs ht
  have d:=mul_lt_mul_of_pos_left (lt_of_le_of_lt tQ small) cp
  nlinarith
#print axioms one_sided_cap
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
