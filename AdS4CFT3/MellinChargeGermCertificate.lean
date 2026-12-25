import AdS4CFT3.MellinChargePolynomialKernel
/-!
# Certified rational charge fingerprints, with safe cancellation

A numerator and denominator are written as finite lists. We accept any
proposed common-factor reduction **only after** cross multiplication matches
coefficient by coefficient and its putative denominator is not identically
zero. Thus symbolic simplification cannot introduce an assumption. The
semantics are intentionally germs, not equalities at exceptional roots.

`Entry` carries both the concrete rational expression on the physical
charge variable and an exact eventual certificate. Expressions assembled
using the ring operations below therefore provide a constructive replacement
for an existential large-charge power. Zero inverse is handled separately,
matching Lean's totalization convention.
-/
namespace AdS4CFT3.MellinChargeGermCertificate
open Filter
open MellinChargePolynomialKernel
structure RF where
  num : P
  den : P
deriving DecidableEq, Repr

def RF.at (f : RF) (x : ℚ) : ℚ := eval x f.num / eval x f.den

def RF.safe (f : RF) : Prop := trim f.den≠[]

def constant (a : ℚ) : RF := ⟨[a],[1]⟩
def coord : RF := ⟨[0,1],[1]⟩

/-- A nonzero tested denominator is essential: the pair (0,0) passes
many careless polynomial cross-product tests for every function. -/
def check (a b A B : P) : Bool :=
  decide (trim B≠[] ∧ trim (times a B)=trim (times A b))

def pack (a b : P) : RF :=
  if trim b=[] ∨ trim a=[] then constant 0
  else
    if check a b (candidate a b).1 (candidate a b).2 then
      ⟨(candidate a b).1,(candidate a b).2⟩ else ⟨a,b⟩

theorem pack_safe (a b : P) : (pack a b).safe := by
  unfold pack
  split_ifs with h c
  · change trim ([1] : P) ≠ []; decide
  · exact (of_decide_eq_true c).1
  · exact fun z=>h (Or.inl z)

theorem pack_spec (a b : P) :
    (pack a b).at =ᶠ[atTop] (fun x=>eval x a / eval x b) := by
  unfold pack
  split_ifs with h c
  · apply Filter.Eventually.of_forall; intro x
    rcases h with hb|ha
    · simp [RF.at,constant,eval,ev_zero hb]
    · simp [RF.at,constant,eval,ev_zero ha]
  · obtain ⟨nh,id⟩:=of_decide_eq_true c
    have nh' : trim b ≠ [] := fun z=>h (Or.inl z)
    filter_upwards [eventually_nonzero nh,eventually_nonzero nh'] with x hB hb
    apply (div_eq_div_iff hB hb).2
    simpa only [eval_times] using (equal_of_trim id x).symm
  · exact Filter.EventuallyEq.rfl

def plusR (a b : RF) : RF :=
  pack (plus (times a.num b.den) (times b.num a.den)) (times a.den b.den)
def timesR (a b : RF) : RF := pack (times a.num b.num) (times a.den b.den)
def negR (a : RF) : RF := pack (neg a.num) a.den
def invR (a : RF) : RF := pack a.den a.num
def divR (a b : RF) : RF := timesR a (invR b)

def Good (r : RF) (f : ℚ→ℚ) : Prop := r.safe ∧ r.at =ᶠ[atTop] f

theorem constant_good (a : ℚ) : Good (constant a) (fun _=>a) := by
  refine ⟨by change trim ([1] : P) ≠ []; decide,?_⟩
  exact Filter.Eventually.of_forall (by simp [RF.at,constant,eval])

theorem coord_good : Good coord id := by
  refine ⟨by change trim ([1] : P) ≠ []; decide,?_⟩
  exact Filter.Eventually.of_forall (by simp [RF.at,coord,eval])

theorem plus_good {a b : RF} {f g : ℚ→ℚ}
    (A : Good a f) (B : Good b g) : Good (plusR a b) (fun x=>f x+g x) := by
  refine ⟨pack_safe _ _, (pack_spec _ _).trans ?_⟩
  filter_upwards [A.2,B.2,eventually_nonzero A.1,eventually_nonzero B.1] with x hf hg ha hb
  rw [←hf,←hg,eval_plus,eval_times,eval_times,eval_times]
  unfold RF.at; field_simp

theorem times_good {a b : RF} {f g : ℚ→ℚ} (A : Good a f) (B : Good b g) :
    Good (timesR a b) (fun x=>f x*g x) := by
  refine ⟨pack_safe _ _, (pack_spec _ _).trans ?_⟩
  filter_upwards [A.2,B.2] with x hf hg
  rw [←hf,←hg,eval_times,eval_times]
  unfold RF.at; simp only [div_eq_mul_inv,mul_inv_rev]; ring

theorem neg_good {a : RF} {f : ℚ→ℚ} (A : Good a f) :
    Good (negR a) (fun x=> -f x) := by
  refine ⟨pack_safe _ _, (pack_spec _ _).trans ?_⟩
  filter_upwards [A.2] with x hf
  rw [←hf]; unfold RF.at neg; rw [eval_scale]; ring

theorem inv_good {a : RF} {f : ℚ→ℚ} (A : Good a f) :
    Good (invR a) (fun x=> (f x)⁻¹) := by
  refine ⟨pack_safe _ _, (pack_spec _ _).trans ?_⟩
  filter_upwards [A.2] with x hf; rw [←hf,RF.at,inv_div]

theorem div_good {a b : RF} {f g : ℚ→ℚ} (A : Good a f) (B : Good b g) :
    Good (divR a b) (fun x=>f x/g x) := by
  simpa only [div_eq_mul_inv,divR] using times_good A (inv_good B)

/-- The charge function and an explicit symbolic certificate side by side.
All data fields are computable, even though the evidence is filter-valued. -/
structure Entry where
  rf : RF
  phys : ℚ→ℚ
  sound : Good rf phys

namespace Entry
def lit (q : ℚ) : Entry := ⟨constant q,fun _=>q,constant_good q⟩
def charge : Entry := ⟨coord,id,coord_good⟩
def add (x y : Entry) : Entry := ⟨plusR x.rf y.rf,fun p=>x.phys p+y.phys p,plus_good x.sound y.sound⟩
def mul (x y : Entry) : Entry := ⟨timesR x.rf y.rf,fun p=>x.phys p*y.phys p,times_good x.sound y.sound⟩
def neg (x : Entry) : Entry := ⟨negR x.rf,fun p=> -x.phys p,neg_good x.sound⟩
def div (x y : Entry) : Entry := ⟨divR x.rf y.rf,fun p=>x.phys p/y.phys p,div_good x.sound y.sound⟩
instance : Add Entry := ⟨add⟩
instance : Mul Entry := ⟨mul⟩
instance : Neg Entry := ⟨neg⟩
instance : Sub Entry := ⟨fun x y=>x+(-y)⟩
instance : Div Entry := ⟨div⟩
instance (n : ℕ) : OfNat Entry n := ⟨lit n⟩
def power (x : Entry) : ℕ → Entry
  | 0 => lit 1
  | n+1 => x*power x n
instance : HPow Entry ℕ Entry := ⟨power⟩

@[simp] theorem lit_val (v : ℚ) (p : ℚ) : (lit v).phys p=v := rfl
@[simp] theorem charge_val (p : ℚ) : charge.phys p=p := rfl
@[simp] theorem add_val (x y : Entry) (p : ℚ) : (x+y).phys p=x.phys p+y.phys p := rfl
@[simp] theorem mul_val (x y : Entry) (p : ℚ) : (x*y).phys p=x.phys p*y.phys p := rfl
@[simp] theorem neg_val (x : Entry) (p : ℚ) : (-x).phys p= -x.phys p := rfl
@[simp] theorem sub_val (x y : Entry) (p : ℚ) : (x-y).phys p=x.phys p-y.phys p := by change x.phys p+(-y.phys p)=_; ring
@[simp] theorem div_val (x y : Entry) (p : ℚ) : (x/y).phys p=x.phys p/y.phys p := rfl
@[simp] theorem pow_val (x : Entry) (n : ℕ) (p : ℚ) : (x^n).phys p=x.phys p^n := by
  induction n with
  | zero => change (1:ℚ)=(x.phys p)^0; simp
  | succ n ih =>
    change x.phys p*(x^n).phys p=_
    rw [ih,pow_succ']

def sum (g : ℕ→Entry) : ℕ → Entry
  | 0 => lit 0
  | n+1 => sum g n + g n

@[simp] theorem sum_val (g : ℕ→Entry) (n : ℕ) (p : ℚ) :
    (sum g n).phys p= ∑j ∈ Finset.range n,(g j).phys p := by
  induction n with
  | zero => simp [sum]
  | succ n ih => rw [sum,add_val,Finset.sum_range_succ,ih]

/-- After a finite symbolic evaluator returns a specific pair,
its exact eventual charge formula follows without a fit. -/
theorem result (e : Entry) {a b : P} (c : e.rf=⟨a,b⟩) :
    e.phys =ᶠ[atTop] (fun p=>eval p a/eval p b) := by
  have v:=e.sound.2.symm
  rw [c] at v; exact v
end Entry
end AdS4CFT3.MellinChargeGermCertificate
