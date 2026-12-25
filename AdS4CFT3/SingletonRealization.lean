import AdS4CFT3.OscillatorBracket
import AdS4CFT3.SingletonFermions
import AdS4CFT3.UnitaryBPS
/-! A concrete nonzero, positive finite-particle domain instantiating the
radial unitary-square interface of the geometric osp(6|4) algebra. This is
the free singleton oscillator construction, not an interacting ABJM
Hilbert-space construction. Primary reference: Papathanasiou–Spradlin,
arXiv:0903.2548, section 2. -/
noncomputable section
namespace AdS4CFT3.SingletonRealization
open SingletonKets SingletonBosons SingletonQuadratures SingletonFermions
open OscillatorAction Orthosymplectic GravitinoClifford Module
set_option backward.isDefEq.respectTransparency false
abbrev V := E S
abbrev Operator := Module.End ℂ V
abbrev CoreSpace := (domain (L S))
local instance isp : InnerProductSpace ℝ CoreSpace := InnerProductSpace.rclikeToReal ℂ CoreSpace

private theorem cu (i:Fiber) (a:Axis) : Commute (u (F:=S) i) (ferm a) := by
  have cc (m r:Bool):Commute (ladder (F:=S) m r) (ferm a):=(boson_commute a m r).symm
  have cx (m:Bool):Commute (X (F:=S) m) (ferm a):=((cc m false).add_left (cc m true)).smul_left h
  have cp (m:Bool):Commute (P (F:=S) m) (ferm a):=(@Commute.sub_left Operator _ _ _ _ (cc m true) (cc m false)).smul_left _
  fin_cases i
  · exact cx false
  · exact cx true
  · exact cp true
  · have hn {R:Type} [Ring R] (x y:R) (hc:Commute x y) : Commute (-x) y := by change (-x)*y=y*(-x);rw [neg_mul,mul_neg,hc.eq]
    exact @hn Operator _ _ _ (cp false)

def model : Data Axis Operator where
  u:=u
  g:=ferm
  ccr:=canonical
  sq:=SingletonFermions.square
  anti:=fun a b h=>SingletonFermions.anti b a (Ne.symm h)
  cross:=cu

private theorem cell_symmetric (i:Fiber) (a:Axis) : Adj (cell model i a) (cell model i a) := by
  have t:=adj_smul (adj_mul (u_sym (F:=S) i) (hermitian a)) h
  rw [h_conj,←(cu i a).eq] at t;exact t

def symmetric : Submodule ℝ Operator where
  carrier:={A|Adj A A}
  zero_mem':=by intro x y;simp
  add_mem':=by intro p q hp hq;exact adj_add hp hq
  smul_mem':=by
    intro t p hp;change Adj (t • p) (t • p)
    have e:=adj_smul hp (t:ℂ)
    have t_eq:t • p=(t:ℂ) • p:=by apply LinearMap.ext;intro x;apply Finsupp.ext;intro i;exact (Complex.coe_smul t (p x i)).symm
    rw [t_eq];simpa only [Complex.conj_ofReal] using e

theorem odd_symmetric (Q:Odd Axis) : Adj (odd model Q) (odd model Q) := by
  change (∑ i,∑ a,Q i a • cell model i a)∈symmetric
  apply Submodule.sum_mem;intro i _;apply Submodule.sum_mem;intro a _
  exact symmetric.smul_mem _ (cell_symmetric i a)

def equiv := toDomain (L S)
def act : Operator→ₗ[ℝ]Module.End ℝ CoreSpace where
  toFun A:=(equiv.conj A).restrictScalars ℝ
  map_add' A B:=by ext1 x;change equiv ((A+B) (equiv.symm x))=_;rw [LinearMap.add_apply,map_add];rfl
  map_smul' c A:=by
    ext1 x;change equiv (c • A (equiv.symm x))=c • equiv (A (equiv.symm x))
    rw [←Complex.coe_smul,←Complex.coe_smul,map_smul]

theorem act_apply (A:Operator) (x:V) : act A (equiv x)=equiv (A x) := by
  change equiv (A (equiv.symm (equiv x)))=_;rw [LinearEquiv.symm_apply_apply]
theorem act_mul (A B:Operator) : act (A*B)=act A*act B := by
  ext1 x;obtain ⟨y,rfl⟩:=equiv.surjective x
  change act (A*B) (equiv y)=act A (act B (equiv y));rw [act_apply,act_apply,act_apply];rfl

theorem equiv_inner (x y:V) : inner ℂ (equiv x) (equiv y)=pair x y := rfl

theorem act_symmetric {A:Operator} (hA:Adj A A) (x y:CoreSpace) : inner ℝ (act A x) y=inner ℝ x (act A y) := by
  obtain ⟨f,rfl⟩:=equiv.surjective x;obtain ⟨g,rfl⟩:=equiv.surjective y
  rw [act_apply,act_apply,real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ,equiv_inner,equiv_inner,hA f g]

/-- A genuine instance, not assumptions about an unknown Hilbert module.
The real inner product is the realification of the positive ℓ² norm. -/
def core : UnitaryBPS.Core Axis CoreSpace where
  even:=act.comp (even model)
  odd:=act.comp (odd model)
  symmetric:=fun Q x y=>act_symmetric (odd_symmetric Q) x y
  square:=by
    intro Q;change act (even model (ri Q Q,ad Q Q))=(2:ℝ) • (act (odd model Q)*act (odd model Q))
    rw [OscillatorBracket.square,map_smul,act_mul]

end AdS4CFT3.SingletonRealization
#print axioms AdS4CFT3.SingletonRealization.core
