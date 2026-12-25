import AdS4CFT3.M2DunklFiniteFilteredProbe
import AdS4CFT3.M2DunklFiniteRegularCotangent
/-! # Principal symbol of every protected multi-trace word
Products are actual compositions in a specified quantum order. Their
leading symbols are ordinary multiplication, independently of c.
The same invariant probe measures the entire family of multi-trace
words on any chosen regular cotangent fiber. -/
noncomputable section
namespace AdS4CFT3.M2DunklFinite
open Finset MvPolynomial
variable {N:ℕ}

def absoluteWord (N:ℕ)(c:ℂ):List (ℕ×ℕ)→Endo N
  | []=>1
  | w::l=>mixedTrace N c w.1 w.2*absoluteWord N c l

def momentumOrder : List (ℕ×ℕ)→ℕ
  | []=>0
  | w::l=>w.1+momentumOrder l

def traceRead (S:Wave N)(w:ℕ×ℕ):Wave N:=
  ∑i:Fin N,(pderiv i S)^w.1*(MvPolynomial.X i)^w.2

theorem one_trace_symbol (c:ℂ)(S:Wave N)(s:S.IsSymmetric)(a b:ℕ):
    cutSymbol (positionMultiplier S) (mixedTrace N c a b) a=positionMultiplier (traceRead S (a,b)):=by
  apply LinearMap.ext;intro F
  rw [cutSymbol,LinearMap.smul_apply,measured_symbol_on_wave _ _ _ _ _ s,smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero a),one_smul];rfl

theorem measured_word (c:ℂ)(S:Wave N)(s:S.IsSymmetric)(l:List (ℕ×ℕ)):
    cutFiltered (positionMultiplier S) (absoluteWord N c l) (momentumOrder l) ∧
    cutSymbol (positionMultiplier S) (absoluteWord N c l) (momentumOrder l)=
      positionMultiplier ((l.map (traceRead S)).prod):=by
  induction l with
  | nil=>
    constructor
    · change bracket 1 (positionMultiplier S)=0;simp [bracket]
    · change (1:ℂ)⁻¹ • (1:Endo N)=positionMultiplier 1
      simp only [inv_one,one_smul];apply LinearMap.ext;intro F;change F=1*F;rw [one_mul]
  | cons w l ih=>
    have first:cutFiltered (positionMultiplier S) (mixedTrace N c w.1 w.2) w.1:=
      strictly_higher_vanishes c w.1 w.2 S s
    constructor
    · exact cut_filtered_product _ _ _ _ _ first ih.1
    · rw [absoluteWord,momentumOrder,product_cut_symbol _ _ _ _ _ first ih.1,one_trace_symbol _ _ s,ih.2]
      apply LinearMap.ext;intro F
      change traceRead S w*(((l.map (traceRead S)).prod)*F)=
        (traceRead S w*(l.map (traceRead S)).prod)*F
      rw [mul_assoc]

theorem regular_multitrace_measurement (c:ℂ)(x y:Fin N→ℂ)(regular:Function.Injective x):
    ∃S:Wave N,S.IsSymmetric ∧ ∀l:List (ℕ×ℕ),
      MvPolynomial.eval x (cutSymbol (positionMultiplier S) (absoluteWord N c l) (momentumOrder l) 1)=
        (l.map (fun w=>M2HiggsMixedTrace.actualTrace (cotangentPoint x y) (w.2,w.1))).prod:=by
  obtain ⟨S,s,g⟩:=whole_regular_fiber x y regular
  refine ⟨S,s,?_⟩;intro l
  rw [(measured_word c S s l).2]
  change MvPolynomial.eval x (((l.map (traceRead S)).prod)*1)=_
  rw [mul_one,map_list_prod,List.map_map]
  apply congrArg List.prod;apply List.map_congr_left;intro w _
  simp [traceRead,map_sum,map_pow,g,classical_symbol_value]

#print axioms measured_word
#print axioms regular_multitrace_measurement
end AdS4CFT3.M2DunklFinite
