import AdS4CFT3.D4FluxEightCliffordChiralRealization

/-! # Actual complex-coordinate Clifford operators and Hopf weights

For each complex plane i, the two null vectors e_(2i)±i e_(2i+1)
have weights ±1. Their Clifford maps are the raising/lowering Fock
operators (twice the usual normalized occupation operator). This
realizes the spin lift of the simultaneous Hopf rotation: the weight
of a semispinor bit pattern is its occupation number minus two. The
null metric pairs opposite signs in the same plane. In this basis
γ_i γ_j+γ_j γ_i=4 δ_(j,i*) and the sum over its dual basis is eight.
These finite identities are checked in exact integer arithmetic. -/
noncomputable section
namespace AdS4CFT3.D4FluxRaritaHopfNullClifford
open D4FluxEightCliffordChiralRealization (Ket S low occ flip G phase roots root_add)
open D4FluxChiralRaritaTwoFormRank (Axis)
def dual (i:Axis):Axis:=Fin.ofNat 8 (Nat.xor i.val 1)
def even (i:Axis):Axis:=Fin.ofNat 8 (2*(i.val/2))
def odd (i:Axis):Axis:=Fin.ofNat 8 (2*(i.val/2)+1)
def pre (i:Axis) (b:Ket):ℕ:=
  if i.val/2=0 then 0 else if i.val/2=1 then low b 0
  else if i.val/2=2 then low b 0+low b 1 else low b 0+low b 1+low b 2
def active (c:Bool) (i:Axis) (b:Ket):Bool:=
  if i.val%2=0 then decide (occ c b (i.val/2)=1) else decide (occ c b (i.val/2)=0)
def coefficient (c:Bool) (i:Axis) (b:Ket):ℤ:=
  if active c i b then (if pre i b%2=0 then 2 else -2) else 0
def spinWeight (c:Bool) (b:Ket):ℤ:=
  (occ c b 0:ℤ)+(occ c b 1:ℤ)+(occ c b 2:ℤ)+(occ c b 3:ℤ)-2
def vectorWeight (i:Axis):ℤ:=if i.val%2=0 then 1 else -1
def K (c:Bool) (i:Axis):S→ₗ[ℂ] S where
  toFun v:=fun b=>(coefficient c i b:ℂ)*v (flip i b)
  map_add' v w:=by ext b;simp [mul_add]
  map_smul' a v:=by ext b;simp [smul_eq_mul];ring
def prod (c:Bool) (i j:Axis) (b:Ket):ℤ:=
  coefficient c i b*coefficient (!c) j (flip i b)
theorem composed (c:Bool) (i j:Axis) (v:S) (b:Ket):
    K c i (K (!c) j v) b=(prod c i j b:ℂ)*v (flip j (flip i b)):=by
  change (coefficient c i b:ℂ)*((coefficient (!c) j (flip i b):ℂ)*_)=_
  push_cast [prod];ring
theorem finite_perm:∀i j b,flip j (flip i b)=flip i (flip j b):=by decide
theorem finite_dual_perm:∀i b,flip (dual i) (flip i b)=b:=by decide
theorem dual_involutive:∀i,dual (dual i)=i:=by decide
theorem finite_anti:∀(c:Bool)(i j:Axis)(b:Ket),
    prod c i j b+prod c j i b=if j=dual i then 4 else 0:=by decide
theorem finite_sum:∀(c:Bool)(b:Ket),∑i:Axis,prod c i (dual i) b=16:=by decide
theorem weight_step:∀(c:Bool)(i:Axis)(b:Ket),active c i b=true→
    spinWeight c b=vectorWeight i+spinWeight (!c) (flip i b):=by decide
theorem coefficient_zero {c:Bool} {i:Axis} {b:Ket} (h:active c i b=false):
    coefficient c i b=0:=by simp [coefficient,h]
theorem anticommutator (c:Bool) (i j:Axis) (v:S):
    K c i (K (!c) j v)+K c j (K (!c) i v)=
      (if j=dual i then (4:ℂ) else 0) • v:=by
  funext b
  change K c i (K (!c) j v) b+K c j (K (!c) i v) b=_
  rw [composed,composed,finite_perm j i b,←add_mul,←Int.cast_add,finite_anti]
  by_cases h:j=dual i
  · subst j;simp [finite_dual_perm,smul_eq_mul]
  · simp [h,smul_eq_mul]
theorem dual_sum (c:Bool) (v:S):
    (∑i:Axis,(1/2:ℂ) • K c i (K (!c) (dual i) v))=(8:ℂ) • v:=by
  funext b
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,composed,finite_dual_perm]
  rw [←Finset.mul_sum,←Finset.sum_mul,←Int.cast_sum,finite_sum]
  push_cast;ring

/-- Finite phase relation to the already realized Cartesian matrices. -/
theorem phase_even:∀(c:Bool)(i:Axis)(b:Ket),
    phase c (even i) b=if pre i b%2=0 then 0 else 2:=by decide
theorem phase_odd:∀(c:Bool)(i:Axis)(b:Ket),
    phase c (odd i) b=phase c (even i) b+
      (if occ c b (i.val/2)=0 then 1 else 3):=by decide
theorem flips:∀(i:Axis)(b:Ket),flip (even i) b=flip i b ∧flip (odd i) b=flip i b:=by decide
theorem bit:∀(c:Bool)(i:Axis)(b:Ket),occ c b (i.val/2)=0 ∨occ c b (i.val/2)=1:=by decide
theorem cartesian (c:Bool) (i:Axis) (v:S):
    K c i v=G c (even i) v+
      ((vectorWeight i:ℂ)*Complex.I) • G c (odd i) v:=by
  funext b
  change (coefficient c i b:ℂ)*v (flip i b)=
    roots (phase c (even i) b)*v (flip (even i) b)+
      ((vectorWeight i:ℂ)*Complex.I)*(roots (phase c (odd i) b)*v (flip (odd i) b))
  rw [(flips i b).1,(flips i b).2,phase_odd,root_add,phase_even]
  rcases bit c i b with H|H <;>
    by_cases E:i.val%2=0 <;>by_cases P:pre i b%2=0 <;>
      simp [coefficient,active,vectorWeight,H,E,P,roots] <;>ring_nf <;>
      simp [Complex.I_sq] <;>ring
end AdS4CFT3.D4FluxRaritaHopfNullClifford
#print axioms AdS4CFT3.D4FluxRaritaHopfNullClifford.cartesian
