import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.Tactic
/-!
# Actual higher-external-charge Kaluza–Klein exchange support in AdS₄×S⁷

Alday–Zhou arXiv:2006.12505v3, eqs. (32),(46)–(49),(61).
The overlap of the two subextremal cubic vertices selects finitely
many supermultiplets; that does *not* mean each multiplet has only
finitely many radial poles. In d=3 the latter criterion is divisibility
by four at either vertex, not merely the usual parity constraint.
-/
namespace AdS4CFT3.MellinAllBPSExchangeSupport
open Real
noncomputable section

structure Weights where
  a:ℕ
  b:ℕ
  c:ℕ
  d:ℕ
  deriving DecidableEq,Repr

inductive Chan | s | t | u deriving DecidableEq,Repr
def pair (k:Weights):Chan→Weights
  | .s=>k
  | .t=>⟨k.a,k.d,k.b,k.c⟩
  | .u=>⟨k.a,k.c,k.b,k.d⟩

def E (k:Weights):ℕ:=min k.a ((k.a+k.b+k.c-k.d)/2)
def low (k:Weights):ℕ:=max (Nat.dist k.a k.b) (Nat.dist k.c k.d)
def high (k:Weights):ℕ:=min (k.a+k.b) (k.c+k.d)

/-- The integers in the open parity-selected common three-point
triangle. The two extremal cubic vertices are excluded. -/
def transmits (k:Weights) (p:ℕ):Prop:=
  low k+2≤p ∧ p+2≤high k ∧ (p-low k)%2=0

instance (k:Weights) (p:ℕ):Decidable (transmits k p):=by unfold transmits;infer_instance

def allowed (k:Weights):Prop:=2≤k.a ∧ k.a≤k.b ∧ k.b≤k.c ∧ k.c≤k.d ∧
  k.d≤k.a+k.b+k.c ∧ (k.a+k.b+k.c+k.d)%2=0

theorem common_width {k:Weights} (ok:allowed k) (x:Chan):
    high (pair k x)=low (pair k x)+2*E k:=by
  rcases k with ⟨a,b,c,d⟩
  rcases ok with ⟨ha,hab,hbc,hcd,hd,ev⟩
  dsimp at *
  cases x <;> simp only [high,low,pair,E,Nat.dist,Nat.min_def,Nat.max_def]
  all_goals split_ifs <;> omega

/-- The same E−1 distinct supermultiplets in each channel, but
with channel-dependent lowest KK level. This also covers E=0,1
when there is no subextremal exchange. -/
theorem complete {k:Weights} (ok:allowed k) (x:Chan) (p:ℕ):
    transmits (pair k x) p ↔ ∃r:ℕ,r+2≤E k ∧ p=low (pair k x)+2+2*r:=by
  have W:=common_width ok x
  unfold transmits
  constructor
  · rintro ⟨hp,ht,par⟩
    refine ⟨(p-low (pair k x)-2)/2,?_⟩;omega
  · rintro ⟨r,hr,rfl⟩;omega

def gap (a b p m:ℕ):ℝ:=((a:ℝ)+b-p)/4-m
def gate (k:Weights) (p m:ℕ):ℝ:=1/Gamma (gap k.a k.b p m)/Gamma (gap k.c k.d p m)
def dead (a b p m:ℕ):Prop:=(a+b-p)%4=0 ∧ a+b-p≤4*m
instance (a b p m:ℕ):Decidable (dead a b p m):=by unfold dead;infer_instance

theorem one_end {a b p:ℕ} (h:p≤a+b) (m:ℕ):
    Gamma (gap a b p m)=0 ↔ dead a b p m:=by
  rw [Gamma_eq_zero_iff]
  unfold gap dead
  constructor
  · rintro ⟨l,hl⟩
    have Q:(a:ℝ)+b+4*l=p+4*m:=by linarith
    have N:a+b+4*l=p+4*m:=by exact_mod_cast Q
    omega
  · rintro ⟨z,d⟩
    let l:=m-(a+b-p)/4
    have N:a+b+4*l=p+4*m:=by dsimp [l];omega
    have Q:(a:ℝ)+b+4*l=p+4*m:=by exact_mod_cast N
    exact ⟨l,by linarith⟩

theorem exact_gate {k:Weights} {p:ℕ} (hp:transmits k p) (m:ℕ):
    gate k p m=0 ↔ dead k.a k.b p m ∨ dead k.c k.d p m:=by
  have T:=hp.2.1
  have h:p≤k.a+k.b:=by unfold high at T;omega
  have j:p≤k.c+k.d:=by unfold high at T;omega
  simp [gate,div_eq_zero_iff,one_end h,one_end j]

theorem radial_gap (k:Weights) (p m:ℕ):((p:ℝ)/2+2*(m+1))-((p:ℝ)/2+2*m)=2:=by ring

def triple:Weights:=⟨3,3,3,3⟩
def mixed34:Weights:=⟨3,3,4,4⟩
def four_distinct:Weights:=⟨2,3,4,5⟩

theorem triple_levels (x:Chan) (p:ℕ):transmits (pair triple x) p ↔ p=2 ∨ p=4:=by
  cases x <;> norm_num [pair,triple,transmits,low,high,Nat.dist] <;> omega

/-- In 3333 the p=2 exchanged stress multiplet has just m=0;
p=4 has the entire tower. These are statements about the common
radial Gamma factor before zeros of individual tensor projections. -/
theorem triple_towers (m:ℕ): (gate triple 2 m=0 ↔ 1≤m) ∧ gate triple 4 m≠0:=by
  rw [exact_gate (k:=triple) (p:=2) (by decide),Ne,exact_gate (k:=triple) (p:=4) (by decide)]
  norm_num [triple,dead]

/-- 3344 provides a different analytic regime: both s-channel towers
truncate at the first pole, whereas the crossed 34|34 five-plet does not. -/
theorem mixed_towers (m:ℕ):
    (gate mixed34 2 m=0 ↔ 1≤m) ∧ (gate mixed34 4 m=0 ↔ 1≤m) ∧
    (gate (pair mixed34 .t) 3 m=0 ↔ 1≤m) ∧ gate (pair mixed34 .t) 5 m≠0:=by
  rw [exact_gate (k:=mixed34) (p:=2) (by decide),exact_gate (k:=mixed34) (p:=4) (by decide),
    exact_gate (k:=pair mixed34 .t) (p:=3) (by decide),Ne,
    exact_gate (k:=pair mixed34 .t) (p:=5) (by decide)]
  norm_num [mixed34,pair,dead]

/-- For the genuinely non-pairwise-equal 2345 correlator, the three
crossed channels see different primary charges and the 24|35
branch alone has a finite radial tower. -/
theorem distinct (p m:ℕ):
    (transmits (pair four_distinct .s) p ↔ p=3) ∧
    (transmits (pair four_distinct .t) p ↔ p=5) ∧
    (transmits (pair four_distinct .u) p ↔ p=4) ∧
    gate (pair four_distinct .s) 3 m≠0 ∧ gate (pair four_distinct .t) 5 m≠0 ∧
    (gate (pair four_distinct .u) 4 m=0 ↔ 1≤m):=by
  rw [Ne,exact_gate (k:=pair four_distinct .s) (p:=3) (by decide),Ne,
    exact_gate (k:=pair four_distinct .t) (p:=5) (by decide),
    exact_gate (k:=pair four_distinct .u) (p:=4) (by decide)]
  norm_num [four_distinct,pair,transmits,low,high,Nat.dist,dead];omega

#print axioms complete
#print axioms exact_gate
#print axioms distinct
end
end AdS4CFT3.MellinAllBPSExchangeSupport
