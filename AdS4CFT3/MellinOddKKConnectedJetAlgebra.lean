import AdS4CFT3.MellinMixedKKAngularMomentPrimitive
/-!
# Remainder-controlled compact charge jets for connected radial readout

A logarithmic derivative of order q subtracts products of raw radial
weights growing as p^q. Matching only their leading powers cannot
justify the much smaller connected result. These finite rational jets
carry a continuous quotient after truncation at t=0, t=1/p: the
cancellations will hence remain valid after division by t^(q-1).
-/
namespace AdS4CFT3.MellinOddKKConnectedJetAlgebra
open Filter
open scoped Topology
open MellinMixedKKAngularMomentPrimitive (Row eval add product scale)
noncomputable section

theorem split (c:Row) (n:ℕ) (t:ℝ) :
    eval c t=eval (c.take n) t + t^n*eval (c.drop n) t := by
  induction n generalizing c with
  | zero=>simp [eval]
  | succ n ih=>cases c with
    | nil=>simp [eval]
    | cons a c=>
      simp only [List.take_succ_cons,List.drop_succ_cons,eval,pow_succ]
      linear_combination t*(ih c)

def allzero (r:Row) : Bool := r.all (·==0)
theorem zero_of_checked {r:Row} (h:allzero r=true) (t:ℝ) : eval r t=0 := by
  induction r with
  | nil=>rfl
  | cons a r ih=>
    simp only [allzero,List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
    rw [eval,h.1,ih h.2];norm_num

structure Rep (n:ℕ) (row:Row) (f:ℝ→ℝ) : Prop where
  cont : ContinuousAt f 0
  limit : ∃r:ℝ→ℝ,ContinuousAt r 0 ∧ ∀ᶠt in 𝓝 (0:ℝ), f t=eval row t+t^n*r t

theorem shorten {n:ℕ} {row:Row} {f:ℝ→ℝ} (H:Rep n row f) : Rep n (row.take n) f := by
  obtain ⟨r,cr,E⟩:=H.limit
  refine ⟨H.cont,fun t=>eval (row.drop n) t+r t,
    (MellinMixedKKAngularMomentPrimitive.continuous _).continuousAt.add cr,?_⟩
  filter_upwards [E] with t ht
  rw [ht,split row n t];ring
theorem base (n:ℕ) (row:Row) : Rep n row (eval row) :=
  ⟨(MellinMixedKKAngularMomentPrimitive.continuous _).continuousAt,
    fun _=>0,continuousAt_const,.of_forall fun t=>by ring⟩
theorem scalar (n:ℕ) (a:ℚ) : Rep n [a] (fun _=>(a:ℝ)) := by
  have h:=base n [a]
  simpa only [eval,mul_zero,add_zero] using h
theorem plus {n:ℕ} {a b:Row} {f g:ℝ→ℝ} (A:Rep n a f) (B:Rep n b g) :
    Rep n ((add a b).take n) (fun t=>f t+g t) := by
  apply shorten
  obtain ⟨r,cr,E⟩:=A.limit;obtain ⟨s,cs,F⟩:=B.limit
  refine ⟨A.cont.add B.cont,fun t=>r t+s t,cr.add cs,?_⟩
  filter_upwards [E,F] with t ht hu
  rw [ht,hu,MellinMixedKKAngularMomentPrimitive.eval_add];ring
theorem mul {n:ℕ} {a b:Row} {f g:ℝ→ℝ} (A:Rep n a f) (B:Rep n b g) :
    Rep n ((product a b).take n) (fun t=>f t*g t) := by
  apply shorten
  obtain ⟨r,cr,E⟩:=A.limit;obtain ⟨s,cs,F⟩:=B.limit
  refine ⟨A.cont.mul B.cont,fun t=>r t*g t+(eval a t)*s t,
    (cr.mul B.cont).add ((MellinMixedKKAngularMomentPrimitive.continuous _).continuousAt.mul cs),?_⟩
  filter_upwards [E,F] with t ht hu
  rw [ht,hu,MellinMixedKKAngularMomentPrimitive.eval_product];ring
theorem smul (k:ℚ) {n:ℕ} {a:Row} {f:ℝ→ℝ} (A:Rep n a f) :
    Rep n (scale k a) (fun t=>(k:ℝ)*f t) := by
  obtain ⟨r,cr,E⟩:=A.limit
  refine ⟨continuousAt_const.mul A.cont,fun t=>(k:ℝ)*r t,continuousAt_const.mul cr,?_⟩
  filter_upwards [E] with t ht
  rw [ht,MellinMixedKKAngularMomentPrimitive.eval_scale];ring

def defect (a b j:Row):Row := add a (scale (-1) (product b j))
theorem quotient (n:ℕ) (a b j:Row) (regular:eval b 0≠0)
    (low:allzero ((defect a b j).take n)=true) :
    Rep n j (fun t=>eval a t/eval b t) := by
  let r:=((defect a b j).drop n)
  have C:=MellinMixedKKAngularMomentPrimitive.continuous
  refine ⟨(C a).continuousAt.div (C b).continuousAt regular,fun t=>eval r t/eval b t,
    (C r).continuousAt.div (C b).continuousAt regular,?_⟩
  filter_upwards [(C b).continuousAt.eventually_ne regular] with t nz
  have E:=split (defect a b j) n t
  rw [zero_of_checked low,zero_add] at E
  simp only [defect,MellinMixedKKAngularMomentPrimitive.eval_add,
    MellinMixedKKAngularMomentPrimitive.eval_scale,MellinMixedKKAngularMomentPrimitive.eval_product,
    Rat.cast_neg,Rat.cast_one,neg_one_mul] at E
  change eval a t + -(eval b t*eval j t)=t^n*eval r t at E
  field_simp [nz]
  linarith only [E]

#print axioms quotient
end
end AdS4CFT3.MellinOddKKConnectedJetAlgebra
