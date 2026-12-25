import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Uniform entropy estimate for selected neighboring labels
At each row an integer separation occurs at most twice. The resulting
factorial bound and a log tangent inequality control any subset of close
pairs, with no spacing hypothesis and without charging omitted labels. -/
noncomputable section
namespace AdS4CFT3.TwistedVectorEntropy
open Real Finset Set

variable {N:ℕ}
def labelGap (i j:Fin N):ℕ:=Nat.dist i.val j.val

theorem gap_pos {i j:Fin N}(h:j≠i):0<labelGap i j:=by
  apply Nat.dist_pos_of_ne
  intro h'; exact h (Fin.ext h'.symm)

theorem gap_cast (i j:Fin N):(labelGap i j:ℝ)=|(i:ℝ)-(j:ℝ)|:=by
  by_cases h:i.val ≤ j.val
  · rw [labelGap,Nat.dist_eq_sub_of_le h,Nat.cast_sub h,abs_of_nonpos]
    · ring
    · exact sub_nonpos.mpr (by exact_mod_cast h)
  · have h':j.val ≤ i.val:=le_of_not_ge h
    rw [labelGap,Nat.dist_eq_sub_of_le_right h',Nat.cast_sub h',abs_of_nonneg]
    exact sub_nonneg.mpr (by exact_mod_cast h')

theorem gap_fiber_card (i:Fin N)(s:Finset (Fin N))(q:ℕ):
    (s.filter fun j=>labelGap i j=q).card≤2:=by
  have h:=Finset.card_le_card_of_injOn (s:=s.filter fun j=>labelGap i j=q)
    (t:=(univ:Finset Bool)) (fun j=>decide (j.val ≤ i.val)) (by intro x hx;exact mem_univ _)
    ?_
  · simpa using h
  · intro a ha b hb eq
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    unfold labelGap at ha' hb'
    apply Fin.ext
    by_cases haL:a.val ≤ i.val <;> by_cases hbL:b.val ≤ i.val
    · rw [Nat.dist_eq_sub_of_le_right haL] at ha'
      rw [Nat.dist_eq_sub_of_le_right hbL] at hb'
      omega
    · simp [haL,hbL] at eq
    · simp [haL,hbL] at eq
    · rw [Nat.dist_eq_sub_of_le (le_of_not_ge haL)] at ha'
      rw [Nat.dist_eq_sub_of_le (le_of_not_ge hbL)] at hb'
      omega

theorem log_excess_bound {n q:ℕ}(hn:0<n)(hq:0<q)(D:ℝ)(hD:0≤D):
    Real.log (1+D/(q:ℝ))≤Real.log (1+D/(n:ℝ))+
      (if q≤n then Real.log ((n:ℝ)/q) else 0) := by
  have np:0<(n:ℝ):=by exact_mod_cast hn
  have qp:0<(q:ℝ):=by exact_mod_cast hq
  split_ifs with h
  · have ineq:1+D/(q:ℝ)≤(1+D/(n:ℝ))*((n:ℝ)/q):=by
      rw [show (1+D/(n:ℝ))*((n:ℝ)/q)=((n:ℝ)+D)/q by field_simp [np.ne']]
      apply (le_div_iff₀ qp).2
      have qn:(q:ℝ)≤n:=by exact_mod_cast h
      field_simp [qp.ne'] 
      linarith
    exact (Real.log_le_log (by positivity) ineq).trans_eq
      (Real.log_mul (by positivity) (by positivity))
  · rw [add_zero]
    apply Real.log_le_log (by positivity)
    exact add_le_add le_rfl (div_le_div_of_nonneg_left hD np (by exact_mod_cast le_of_not_ge h))

theorem row_excess (i:Fin N)(s:Finset (Fin N))(hdiag:∀j∈s,j≠i):
    (∑j∈s,if labelGap i j≤s.card then Real.log ((s.card:ℝ)/labelGap i j) else 0)≤2*(s.card:ℝ):=by
  classical
  let n:=s.card
  let t:=s.filter (fun j=>labelGap i j≤n)
  change (∑j∈s,if labelGap i j≤n then Real.log ((n:ℝ)/labelGap i j) else 0)≤2*(n:ℝ)
  rw [←Finset.sum_filter]
  have maps:∀j∈t,labelGap i j∈Finset.Ioc 0 n:=by
    intro j hj
    obtain ⟨h₁,h₂⟩:= mem_filter.mp hj
    exact mem_Ioc.mpr ⟨gap_pos (hdiag j h₁),h₂⟩
  have hbound: (∑j∈t,Real.log ((n:ℝ)/labelGap i j))≤
      ∑q∈Finset.Ioc 0 n,2*Real.log ((n:ℝ)/q):=by
    rw [← sum_fiberwise_of_maps_to maps (fun j=>Real.log ((n:ℝ)/labelGap i j))]
    apply sum_le_sum
    intro q hq
    have hqc:0<(q:ℝ):=by exact_mod_cast (mem_Ioc.mp hq).1
    have hnq:(q:ℝ)≤n:=by exact_mod_cast (mem_Ioc.mp hq).2
    have H:0≤Real.log ((n:ℝ)/q):=Real.log_nonneg ((le_div_iff₀ hqc).2 (by simpa using hnq))
    have eq:(∑j∈t with labelGap i j=q,Real.log ((n:ℝ)/labelGap i j))=
      ((t.filter fun j=>labelGap i j=q).card:ℝ)*Real.log ((n:ℝ)/q):=by
      rw [sum_congr rfl (fun j hj=>by rw [(mem_filter.mp hj).2])]
      simp
    rw [eq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast gap_fiber_card i t q) H
  change (∑j∈t,Real.log ((n:ℝ)/labelGap i j))≤_
  apply hbound.trans
  by_cases hn:n=0
  · simp [hn]
  · have np:0<(n:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero hn
    have L: (∑q∈Finset.Ioc 0 n, Real.log ((n:ℝ)/q))≤(n:ℝ):=by
      rw [sum_congr rfl (fun q hq=>Real.log_div np.ne' (by exact_mod_cast (mem_Ioc.mp hq).1.ne'))]
      rw [sum_sub_distrib,sum_const,Nat.card_Ioc,nsmul_eq_mul,Nat.sub_zero]
      linarith [Real.le_sum_log_nat (N:=n)]
    rw [←mul_sum]
    linarith

theorem row_entropy (i:Fin N)(s:Finset (Fin N))(hdiag:∀j∈s,j≠i)(D:ℝ)(hD:0≤D):
    (∑j∈s,Real.log (1+D/(labelGap i j:ℝ)))≤
      (s.card:ℝ)*(2+Real.log (1+D/(s.card:ℝ))) := by
  by_cases h:s.card=0
  · simp [card_eq_zero.mp h]
  have hp:0<s.card:=Nat.pos_of_ne_zero h
  have H:=sum_le_sum (s:=s) (fun j hj=>log_excess_bound hp (gap_pos (hdiag j hj)) D hD)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at H
  linarith [row_excess i s hdiag]

/-- A tangent-line proof of weighted logarithmic Jensen, permitting zero weights. -/
theorem aggregate_log {I:Type*}[Fintype I](n:I→ℕ)(D:I→ℝ)(hD:∀i,0≤D i)
    (hM:0<∑i,(n i:ℝ)):
    (∑i,(n i:ℝ)*Real.log (1+D i/(n i:ℝ)))≤
      (∑i,(n i:ℝ))*Real.log (1+(∑i,D i)/(∑i,(n i:ℝ))) := by
  let M:=∑i,(n i:ℝ)
  let B:=∑i,D i
  let A:=1+B/M
  have Mp:0<M:=hM
  have b0:0≤B:=sum_nonneg (fun i _=>hD i)
  have Ap:0<A:=by unfold A;positivity
  have H(i:I):(n i:ℝ)*Real.log (1+D i/(n i:ℝ))≤
      (n i:ℝ)*Real.log A+((n i:ℝ)+D i)/A-(n i:ℝ):=by
    by_cases h:n i=0
    · simp [h,div_nonneg (hD i) Ap.le]
    have np:0<(n i:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero h
    have P:0<1+D i/(n i:ℝ):=add_pos_of_pos_of_nonneg one_pos (div_nonneg (hD i) np.le)
    have hlog:=Real.log_le_sub_one_of_pos (div_pos P Ap)
    rw [Real.log_div P.ne' Ap.ne'] at hlog
    have hh:=mul_le_mul_of_nonneg_left hlog np.le
    have eq:(n i:ℝ)*((1+D i/(n i:ℝ))/A-1)=((n i:ℝ)+D i)/A-(n i:ℝ):=by
      field_simp [np.ne',Ap.ne']
    rw [eq] at hh
    linarith
  have hr:=sum_le_sum (s:=univ) (fun i _=>H i)
  simp only [sum_sub_distrib,sum_add_distrib,←sum_div,←sum_mul] at hr
  change _≤M*Real.log A+(M+B)/A-M at hr
  have hh:(M+B)/A=M:=by unfold A;field_simp [Mp.ne',Ap.ne']
  rw [hh] at hr
  change _≤M*Real.log A
  linarith

theorem selected_pair_entropy (U:Fin N→Finset (Fin N))(D:Fin N→ℝ)
    (hdiag:∀i j,j∈U i→j≠i)(hD:∀i,0≤D i)
    (hM:0<∑i,((U i).card:ℝ)):
    (∑i,∑j∈U i,Real.log (1+D i/|(i:ℝ)-(j:ℝ)|))≤
      (∑i,((U i).card:ℝ))*(2+Real.log (1+(∑i,D i)/(∑i,((U i).card:ℝ)))) := by
  simp_rw [←gap_cast]
  have h:=sum_le_sum (s:=univ) (fun i _=>row_entropy i (U i) (hdiag i) (D i) (hD i))
  simp_rw [mul_add,sum_add_distrib,←sum_mul] at h
  have H:=aggregate_log (fun i=>(U i).card) D hD hM
  linarith

#print axioms selected_pair_entropy
end AdS4CFT3.TwistedVectorEntropy
