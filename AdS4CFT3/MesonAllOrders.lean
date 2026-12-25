import AdS4CFT3.MesonTopological
import Mathlib.Logic.Equiv.Option

/-! # The all-orders rank-one twisted-Cartan/localization identity
The reduction is a recurrence on permanents with identical auxiliary rows and columns. -/
namespace AdS4CFT3.MesonAllOrders
noncomputable section
open MesonTopological
open scoped BigOperators ComplexConjugate
/-- Bijection sum, allowing different finite source/target index types in minors. -/
def per {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C] (M : R → C → ℤ) : ℤ :=
  ∑ e : R ≃ C, ∏ i, M i (e i)

theorem per_reindex {R C R' C' : Type*} [Fintype R] [Fintype C] [Fintype R'] [Fintype C']
    [DecidableEq R] [DecidableEq C] [DecidableEq R'] [DecidableEq C']
    (e : R ≃ R') (f : C ≃ C') (M : R' → C' → ℤ) :
    per (fun i j => M (e i) (f j)) = per M := by
  unfold per
  rw [← Equiv.sum_comp (e.equivCongr f)]
  apply Finset.sum_congr rfl;intro τ _
  rw [← Equiv.prod_comp e];simp

theorem per_option {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
    (M : Option R → C → ℤ) :
    per M = ∑ j, M none j * per (fun i (y : {v : C // v ≠ j}) => M (some i) y) := by
  unfold per
  let e := Equiv.sigmaFiberEquiv (fun σ : Option R ≃ C => σ none)
  rw [← Equiv.sum_comp e,Fintype.sum_sigma]
  apply Finset.sum_congr rfl;intro j _
  rw [← Equiv.sum_comp (Equiv.optionSubtype (α:=R) j).symm,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro σ _
  change (∏ i, M i (((Equiv.optionSubtype j).symm σ).val i)) = _
  simp [Fintype.prod_option]

abbrev Erase {α : Type*} (a : α) := {x : α // x ≠ a}

theorem per_row {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
    (M : R → C → ℤ) (r : R) :
    per M = ∑ j, M r j * per (fun (i : Erase r) (v : Erase j) => M i.val v.val) := by
  rw [← per_reindex (Equiv.optionSubtypeNe r) (Equiv.refl C) M,per_option]
  simp

theorem per_transpose {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
    (M : R → C → ℤ) : per (fun j i => M i j) = per M := by
  unfold per
  rw [← Equiv.sum_comp (Equiv.symmEquiv R C)]
  apply Finset.sum_congr rfl;intro e _
  rw [← Equiv.prod_comp e];simp

theorem per_row_plus {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
    (M : R → C → ℤ) (r : R) (u : C → ℤ) :
    per (fun i j => M i j + if i=r then u j else 0) =
      per M + ∑ j, u j * per (fun (i : Erase r) (v : Erase j) => M i.val v.val) := by
  rw [per_row _ r,per_row M r,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro j _
  have hn (i : Erase r) : (i:R) ≠ r := i.property
  simp [hn,add_mul]
theorem per_col_plus {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
    (M : R → C → ℤ) (c : C) (v : R → ℤ) :
    per (fun i j => M i j + if j=c then v i else 0) =
      per M + ∑ i, v i * per (fun (u : Erase i) (w : Erase c) => M u.val w.val) := by
  rw [← per_transpose (fun i j => M i j + if j=c then v i else 0),per_row_plus (fun j i => M i j),per_transpose M]
  congr 1;apply Finset.sum_congr rfl;intro i _
  rw [per_transpose (fun (a : Erase i) (b : Erase c) => M a.val b.val)]

variable {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]

def frame (A : α → β → ℤ) (B : γ → δ → ℤ) : α ⊕ γ → β ⊕ δ → ℤ
  | .inl i,.inl j => A i j | .inl _,.inr _ => -1
  | .inr _,.inl _ => 1 | .inr i,.inr j => B i j

def framed (A : α → β → ℤ) (B : γ → δ → ℤ) := per (frame A B)

def erEquiv (α : Type*) {γ : Type*} (g : γ) : α ⊕ Erase g ≃ Erase (Sum.inr g : α ⊕ γ) where
  toFun
    | .inl i => ⟨.inl i,by simp⟩
    | .inr h => ⟨.inr h.val,by simpa using h.property⟩
  invFun
    | ⟨.inl i,_⟩ => .inl i
    | ⟨.inr h,hn⟩ => .inr ⟨h,by simpa using hn⟩
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨i|i,h⟩ <;> rfl

theorem frame_minor (A : α → β → ℤ) (B : γ → δ → ℤ) (p : γ) (q : δ) :
    per (fun (i : Erase (Sum.inr p : α⊕γ)) (j : Erase (Sum.inr q : β⊕δ)) =>
      frame A B i.val j.val) = framed A (fun (i : Erase p) (j : Erase q) => B i.val j.val) := by
  rw [← per_reindex (erEquiv α p) (erEquiv β q)]
  apply congrArg per;funext i j;cases i <;> cases j <;> rfl

def plusRow (B : γ → δ → ℤ) (p : γ) (u : δ → ℤ) := fun i j => B i j + if i=p then u j else 0
def plusCol (B : γ → δ → ℤ) (q : δ) (v : γ → ℤ) := fun i j => B i j + if j=q then v i else 0

theorem framed_row (A : α → β → ℤ) (B : γ → δ → ℤ) (p : γ) (u : δ → ℤ) :
    framed A (plusRow B p u) = framed A B +
      ∑ j, u j * framed A (fun (i : Erase p) (v : Erase j) => B i.val v.val) := by
  let u' : β⊕δ → ℤ := Sum.elim (fun _ => 0) u
  have he : frame A (plusRow B p u) =
      fun i j => frame A B i j + if i = .inr p then u' j else 0 := by
    funext i j;cases i <;> cases j <;> simp [frame,plusRow,u']
  rw [framed,he,per_row_plus,Fintype.sum_sum_type]
  simp only [u',Sum.elim_inl,Sum.elim_inr,zero_mul,Finset.sum_const_zero,zero_add,frame_minor]
  rfl

theorem framed_col (A : α → β → ℤ) (B : γ → δ → ℤ) (q : δ) (v : γ → ℤ) :
    framed A (plusCol B q v) = framed A B +
      ∑ i, v i * framed A (fun (u : Erase i) (w : Erase q) => B u.val w.val) := by
  let v' : α⊕γ → ℤ := Sum.elim (fun _ => 0) v
  have he : frame A (plusCol B q v) =
      fun i j => frame A B i j + if j = .inr q then v' i else 0 := by
    funext i j;cases i <;> cases j <;> simp [frame,plusCol,v']
  rw [framed,he,per_col_plus,Fintype.sum_sum_type]
  simp only [v',Sum.elim_inl,Sum.elim_inr,zero_mul,Finset.sum_const_zero,zero_add,frame_minor]
  rfl

def bordered (A : α → β → ℤ) (r : ℕ) := framed A (0 : Fin r → Fin r → ℤ)

theorem bare {r : ℕ} (A : α → β → ℤ) (hγ : Fintype.card γ=r) (hδ : Fintype.card δ=r) :
    framed A (0 : γ → δ → ℤ) = bordered A r := by
  let e : γ ≃ Fin r := Fintype.equivFinOfCardEq hγ
  let f : δ ≃ Fin r := Fintype.equivFinOfCardEq hδ
  unfold bordered framed
  rw [← per_reindex ((Equiv.refl α).sumCongr e) ((Equiv.refl β).sumCongr f) (frame A (0 : Fin r → Fin r → ℤ))]
  apply congrArg per;funext i j;cases i <;> cases j <;> rfl

theorem erase_card {r : ℕ} (p : γ) (hγ : Fintype.card γ=r+1) : Fintype.card (Erase p)=r := by
  have h:=Fintype.card_congr (Equiv.optionSubtypeNe p)
  change Fintype.card {x : γ // x ≠ p}=r
  simp only [Fintype.card_option,hγ] at h;omega
theorem col_single {r : ℕ} (A : α → β → ℤ) (q : δ) (v : γ → ℤ)
    (hγ : Fintype.card γ=r+1) (hδ : Fintype.card δ=r+1) :
    framed A (plusCol (0 : γ → δ → ℤ) q v) =
      bordered A (r+1) + (∑ i, v i) * bordered A r := by
  rw [framed_col,bare A hγ hδ,Finset.sum_mul]
  congr 1;apply Finset.sum_congr rfl;intro i _
  rw [show (fun (x:Erase i) (y:Erase q) => (0:γ→δ→ℤ) x.val y.val) = 0 by rfl]
  rw [bare A (erase_card i hγ) (erase_card q hδ)]

def outside {γ : Type*} [DecidableEq γ] (p : γ) (v : ℤ) := fun i => if i=p then 0 else v

theorem sum_outside {r : ℕ} (p : γ) (v : ℤ) (hγ : Fintype.card γ=r+1) :
    (∑ i, outside p v i) = r*v := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ p]
  have hn (i : Erase p) : (i:γ) ≠ p := i.property
  simp [outside,hn,show Fintype.card {x:γ // x≠p}=r from erase_card p hγ]

/-- Turn one auxiliary slot into the last real ordered insertion. -/
def raised {γ : Type*} [DecidableEq γ] (p : γ) : γ → γ → ℤ :=
  plusRow (plusCol 0 p (outside p 1)) p (outside p (-1))

theorem raised_value {r : ℕ} (A : α → β → ℤ) (p : γ) (hγ : Fintype.card γ=r+2) :
    framed A (raised p) = bordered A (r+2) - (r+1:ℤ)^2 * bordered A r := by
  have hjv (j : γ) (hj : j≠p) :
      framed A (fun (x : Erase p) (y : Erase j) => plusCol (0:γ→γ→ℤ) p (outside p 1) x.val y.val) =
        bordered A (r+1) + (r+1:ℤ) * bordered A r := by
    let q : Erase j := ⟨p,hj.symm⟩
    have hfun : (fun (x : Erase p) (y : Erase j) => plusCol (0:γ→γ→ℤ) p (outside p 1) x.val y.val) =
        plusCol 0 q (fun _ : Erase p => 1) := by
      funext x y;have hx : x.val ≠ p := x.property
      have hv : y=q ↔ y.val=p := Subtype.ext_iff
      simp [plusCol,hv,outside,hx]
    rw [hfun,col_single A q _ (erase_card p hγ) (erase_card j hγ)]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,erase_card p hγ,Nat.cast_add,Nat.cast_one]
  rw [raised,framed_row,col_single A p _ hγ hγ,sum_outside p 1 hγ]
  let T := bordered A (r+1) + (r+1:ℤ) * bordered A r
  have he (j : γ) :
      outside p (-1) j * framed A (fun (x : Erase p) (y : Erase j) => plusCol (0:γ→γ→ℤ) p (outside p 1) x.val y.val) =
      outside p (-T) j := by
    by_cases hj:j=p
    · subst j;simp [outside]
    · simp [hjv j hj,outside,hj,T]
  simp_rw [he];rw [sum_outside p (-T) hγ]
  unfold T;push_cast;ring
def shift (n r : ℕ) : Fin (n+1) ⊕ Fin r ≃ Fin n ⊕ Fin (r+1) where
  toFun
    | .inl i => Fin.lastCases (.inr 0) (fun j => .inl j) i
    | .inr a => .inr a.succ
  invFun
    | .inl j => .inl j.castSucc
    | .inr a => Fin.cases (.inl (Fin.last n)) (fun b => .inr b) a
  left_inv x := by
    rcases x with i|a
    · induction i using Fin.lastCases <;> simp
    · simp
  right_inv x := by
    rcases x with i|a
    · simp
    · induction a using Fin.cases <;> simp

theorem shift_old {n r : ℕ} (i : Fin n) : shift n r (.inl i.castSucc) = .inl i := by
  simp [shift]
theorem shift_last (n r : ℕ) : shift n r (.inl (Fin.last n)) = .inr 0 := by
  simp [shift]
theorem shift_ghost {n r : ℕ} (i : Fin r) : shift n r (.inr i) = .inr i.succ := rfl

def P (n r : ℕ) := bordered (orderSign : Fin n → Fin n → ℤ) r

theorem reframe (n r : ℕ) :
    P (n+1) r = framed (orderSign : Fin n → Fin n → ℤ) (raised (0 : Fin (r+1))) := by
  unfold P bordered framed
  rw [← per_reindex (shift n r) (shift n r)]
  apply congrArg per; funext i j
  rcases i with i|i <;> rcases j with j|j
  · induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp [shift_last,shift_old,frame,orderSign,raised,plusRow,plusCol,outside,Fin.le_last]
  · induction i using Fin.lastCases <;>
      simp [shift_last,shift_old,shift_ghost,frame,raised,plusRow,plusCol,outside]
  · induction j using Fin.lastCases <;>
      simp [shift_last,shift_old,shift_ghost,frame,raised,plusRow,plusCol,outside]
  · simp [shift_ghost,frame,raised,plusRow,plusCol,outside]

theorem P_rec (n r : ℕ) : P (n+1) (r+1) = P n (r+2) - (r+1:ℤ)^2 * P n r := by
  rw [reframe,raised_value _ _ (Fintype.card_fin (r+2))]
  rfl

theorem P_rec_zero (n : ℕ) : P (n+1) 0 = P n 1 := by
  rw [reframe]
  have hz : raised (0:Fin 1) = 0 := by
    funext i j;rw [Subsingleton.elim i 0,Subsingleton.elim j 0];simp [raised,plusRow,plusCol,outside]
  rw [hz];rfl

theorem P_initial_zero (r : ℕ) : P 0 (r+1) = 0 := by
  unfold P bordered framed per
  apply Finset.sum_eq_zero;intro σ _
  apply Finset.prod_eq_zero (Finset.mem_univ (Sum.inr (0:Fin (r+1))))
  rcases hh : σ (.inr 0) with i|j
  · exact i.elim0
  · rfl

theorem P_initial_one : P 0 0=1 := by simp [P,bordered,framed,per]

theorem P_base (n : ℕ) : P n 0=signMoment n := by
  let e := Equiv.sumEmpty (Fin n) (Fin 0)
  change per (frame orderSign (0 : Fin 0 → Fin 0 → ℤ)) = per (orderSign : Fin n → Fin n → ℤ)
  rw [← per_reindex e e]
  apply congrArg per;funext i j
  rcases i with i|i <;> rcases j with j|j
  · rfl
  all_goals first | exact i.elim0 | exact j.elim0
def sh (x : ℝ) := (Real.cosh x)⁻¹
def nt (x : ℝ) := -(Real.sinh x / Real.cosh x)
def shape (r : ℕ) (x : ℝ) := (r.factorial:ℝ) * sh x * (nt x)^r

theorem sh_has (x : ℝ) : HasDerivAt sh (sh x * nt x) x := by
  apply ((Real.hasDerivAt_cosh x).inv (Real.cosh_pos x).ne').congr_deriv
  unfold sh nt;field_simp [(Real.cosh_pos x).ne']

theorem nt_has (x : ℝ) : HasDerivAt nt ((nt x)^2-1) x := by
  apply (((Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne').neg).congr_deriv
  unfold nt
  field_simp [(Real.cosh_pos x).ne']
  nlinarith [Real.cosh_sq_sub_sinh_sq x]

theorem shape_deriv_zero : deriv (shape 0) = shape 1 := by
  have hz : shape 0 = sh := by funext x;simp [shape]
  rw [hz];funext x;rw [(sh_has x).deriv];simp [shape]

theorem shape_deriv_succ (r : ℕ) :
    deriv (shape (r+1)) = fun x => shape (r+2) x - (r+1:ℝ)^2 * shape r x := by
  funext x
  have h := (((sh_has x).const_mul ((r+1).factorial:ℝ)).fun_mul ((nt_has x).fun_pow (r+1))).deriv
  change deriv (fun x => ((r+1).factorial:ℝ)*sh x*(nt x)^(r+1)) x = _
  rw [h];simp only [shape,Nat.factorial_succ,pow_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.succ_sub_one]
  ring

theorem shape_smooth (r n : ℕ) : ContDiff ℝ n (shape r) := by
  unfold shape sh nt
  fun_prop (disch := exact fun x => (Real.cosh_pos x).ne')

theorem shape_initial (r : ℕ) : shape r 0 = (P 0 r : ℝ) := by
  cases r with
  | zero => simp [shape,sh,nt,P_initial_one]
  | succ r => simp [shape,sh,nt,P_initial_zero]

theorem shape_jet (n r : ℕ) : iteratedDeriv n (shape r) 0 = (P n r:ℝ) := by
  induction n generalizing r with
  | zero => simpa using shape_initial r
  | succ n ih =>
    rw [iteratedDeriv_succ']
    cases r with
    | zero => rw [shape_deriv_zero,P_rec_zero,ih]
    | succ r =>
      rw [shape_deriv_succ,P_rec,iteratedDeriv_fun_sub]
      · rw [iteratedDeriv_const_mul_field,ih,ih];push_cast;ring
      · exact (shape_smooth _ n).contDiffAt
      · exact (contDiff_const.mul (shape_smooth _ n)).contDiffAt
/-- Exact bridge from the signed Gaussian permanent to the analytic all-orders jet. -/
theorem sech_jet (n : ℕ) : iteratedDeriv n sh 0 = (signMoment n : ℝ) := by
  have h : shape 0=sh := by funext x;simp [shape]
  rw [← h,shape_jet,P_base]

theorem rank_one_shape {k : ℕ} (hk : 0 < k) :
    (fun m => RankOneMass.Z k 0 m / RankOneMass.Z k 0 0)= fun m => shape 0 (Real.pi/2*m) := by
  have h : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  funext m;rw [show Real.pi/2*m=Real.pi*m/2 by ring]
  simp [RankOneMass.Z,shape,sh,nt,h]

/-- Every order, every strictly ordered tuple, and every positive CS level. Both sides are
computed independently: the normalized localized rank-one matrix integral on the sphere,
and the actual free-field twisted moment on the Euclidean line. -/
theorem all_order_localization {k n : ℕ} (hk : 0 < k) (t : Fin n → ℝ) (ht : StrictMono t) :
    ((iteratedDeriv n (fun m => RankOneMass.Z k 0 m / RankOneMass.Z k 0 0) 0 : ℝ):ℂ) =
      ((2*Real.pi^2:ℝ):ℂ)^n * orderedMoment t := by
  rw [rank_one_shape hk,iteratedDeriv_comp_const_mul (shape_smooth 0 n)]
  simp only [mul_zero,shape_jet,P_base,ordered_permanent t ht]
  have h : (2*Real.pi^2:ℝ)*scale=Real.pi/2 := by unfold scale;field_simp [Real.pi_ne_zero] <;> ring
  push_cast
  rw [← mul_assoc,← mul_pow]
  simpa using congrArg (fun s : ℝ => (s:ℂ)^n * (signMoment n:ℂ)) h.symm
open Filter
open scoped Topology
/-- Limit of the Gaussian-damped original localized eigenvalue integral. The regulator is
removed *before* taking mass derivatives; no unjustified exchange of these operations occurs. -/
def original (k : ℕ) (m : ℝ) : ℝ :=
  (limUnder (𝓝[>] (0:ℝ)) (RankOneMass.localized k 0 m)).re

theorem original_eq {k : ℕ} (hk : 0 < k) (m : ℝ) : original k m=RankOneMass.Z k 0 m := by
  unfold original;rw [(RankOneMass.localized_limit hk 0 m).limUnder_eq,Complex.ofReal_re]

theorem all_order_original {k n : ℕ} (hk : 0 < k) (t : Fin n → ℝ) (ht : StrictMono t) :
    ((iteratedDeriv n (fun m => original k m/original k 0) 0 : ℝ):ℂ) =
      ((2*Real.pi^2:ℝ):ℂ)^n * orderedMoment t := by
  simp_rw [original_eq hk]
  exact all_order_localization hk t ht

end
end AdS4CFT3.MesonAllOrders
#print axioms AdS4CFT3.MesonAllOrders.P_rec
#print axioms AdS4CFT3.MesonAllOrders.all_order_original

