import AdS4CFT3.MellinEvenKKGravityDescendants
/-! # Finite spectrum from the 2244,2266,2288 [0040] position correlators

All coefficients through target twist eight and spin two are derived using
the actual Barnes moments and true lower-twist conformal Mack descendants.
Some additional spins through six enter as subtraction data. G denotes
the absolute π²-stripped OPE-weighted mixed Einstein insertion, not G/a_pp. -/
namespace AdS4CFT3.MellinEvenKKGravityData
open Finset MellinEvenKKPositionData MellinEvenKKGravityDescendants
noncomputable section
def data :ℕ→ℕ→ℕ→ℚ
  | 1,0,0=>32768/3
  | 1,0,1=>2097152/105
  | 1,0,2=>536870912/24255
  | 1,0,3=>34359738368/1486485
  | 1,1,0=>2883584/75
  | 1,1,1=>369098752/4655
  | 1,1,2=>115964116992/1266265
  | 1,2,0=>1063256064/11305
  | 1,2,1=>69793218560/334719
  | 2,0,0=> -393216/5
  | 2,0,1=> -16777216/105
  | 2,0,2=> -6442450944/35035
  | 2,1,0=> -8388608/19
  | 2,1,1=> -107374182400/111573
  | 3,0,0=>16777216/35
  | 3,0,1=>2147483648/2079
  | _,_,_=>0
def eqn (b d i:ℕ):Prop:=A' b d (2*i)=first (b+d) (2*i)*data b d i+
    ∑t∈range d,∑l∈range (i+(d-t)+1),data b t l*sub (b+t) (2*l) (d-t) (2*i)
instance (b d i:ℕ):Decidable (eqn b d i):=inferInstanceAs (Decidable (_=_))
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
theorem row100:eqn 1 0 0:=by decide +kernel
theorem row101:eqn 1 0 1:=by decide +kernel
theorem row102:eqn 1 0 2:=by decide +kernel
theorem row103:eqn 1 0 3:=by decide +kernel
theorem row110:eqn 1 1 0:=by decide +kernel
theorem row111:eqn 1 1 1:=by decide +kernel
theorem row112:eqn 1 1 2:=by decide +kernel
theorem row120:eqn 1 2 0:=by decide +kernel
theorem row121:eqn 1 2 1:=by decide +kernel
theorem row200:eqn 2 0 0:=by decide +kernel
theorem row201:eqn 2 0 1:=by decide +kernel
theorem row202:eqn 2 0 2:=by decide +kernel
theorem row210:eqn 2 1 0:=by decide +kernel
theorem row211:eqn 2 1 1:=by decide +kernel
theorem row300:eqn 3 0 0:=by decide +kernel
theorem row301:eqn 3 0 1:=by decide +kernel
theorem certified (b d i:ℕ)(hb:1≤b)(hd:b+d≤3)(hi:b+d+i≤4):eqn b d i:=by
  have u:b≤3:=by omega
  have v:d≤2:=by omega
  have w:i≤3:=by omega
  interval_cases b <;>interval_cases d <;>interval_cases i <;>first | exact row100 | exact row101 | exact row102 | exact row103 | exact row110 | exact row111 | exact row112 | exact row120 | exact row121 | exact row200 | exact row201 | exact row202 | exact row210 | exact row211 | exact row300 | exact row301 | omega
theorem nonzero (b d i:ℕ)(hb:1≤b)(hd:b+d≤3)(hi:b+d+i≤4):first (b+d) (2*i)≠0:=by
  have h:∀b':Fin 4,∀d':Fin 3,∀i':Fin 4,first (b'.val+d'.val) (2*i'.val)≠0:=by decide +kernel
  exact h ⟨b,by omega⟩ ⟨d,by omega⟩ ⟨i,by omega⟩
theorem derived (b d i:ℕ)(E:Matching b)(hb:1≤b)(hd:b+d≤3)(hi:b+d+i≤4):E.G d i=(data b d i:ℂ):=by
  induction d using Nat.strong_induction_on generalizing i with
  | ind d ih=>
    have M:=finite E d i (by omega)
    have v:=certified b d i hb hd hi;unfold eqn at v
    have C:=congrArg (fun x:ℚ=>(x:ℂ)) v;push_cast at C
    have eq: (∑t∈range d,∑l∈range (i+(d-t)+1),E.G t l*(sub (b+t) (2*l) (d-t) (2*i):ℂ))=
        ∑t∈range d,∑l∈range (i+(d-t)+1),(data b t l:ℂ)*(sub (b+t) (2*l) (d-t) (2*i):ℂ):=by
      apply sum_congr rfl;intro t ht
      apply sum_congr rfl;intro l hl;have t':t<d:=mem_range.mp ht
      rw [ih t t' l (by omega) (by have :=mem_range.mp hl;omega)]
    rw [eq] at M
    apply mul_left_cancel₀ (a:=(first (b+d) (2*i):ℂ)) (by exact_mod_cast nonzero b d i hb hd hi)
    exact add_right_cancel (M.symm.trans C)
#print axioms derived
end
end AdS4CFT3.MellinEvenKKGravityData
