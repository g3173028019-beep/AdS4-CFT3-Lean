import AdS4CFT3.MellinOddKKFiniteTwistSpinWedge
/-!
# Out-of-sample spinning tree coefficients from the primary ACR ancillary

Source: ACR, arXiv:2207.11138v3, 3dnotebook2.nb, "22pp tree OPE
coefficients". Its SHA256 is
ee2c73fcd4309124681b68c563cff36afa82d814fe5c5d28403bbb2a0efdf661.
We compare the tabulated general formulas at q=0,1, and the separately
tabulated p=3 formula at q=2. The complete Ward-source extraction is
independent of these data. The ancillary's Einstein orientation is
the negative of the project's signed `gravity` normalization. The
explicit p=9,11, q=1 convenience aliases carry additional printed
multipliers relative to its own `treeOPEForm`; these are not evidence
of literal equality and are separately exposed below.
-/
namespace AdS4CFT3.MellinOddKKPublishedSpinTree
open Finset
open MellinOddKKFiniteTwistCutFrame (h f gravity)
open MellinOddKKFiniteTwistSpinWedge (resolved)
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKSixthFiniteSource (Archive)
def sign (b:ℕ):ℚ:=(-1)^(b+2)
def leading (b J:ℕ):ℚ:=let p:=oddCharge b
  sign b*2^(2*b+7)*p^2*f J*h (J+b+1)/(h J*f (J+b+1))
def first (b J:ℕ):ℚ:=let p:=oddCharge b;let j:ℚ:=J
  sign b*2^(2*b+6)*p*(p-1)*(p+2)*(1+2*j)*(10+3*p+2*j*(5+j+p))*f J*h (J+b+2)/
    ((7+2*j+2*p)*h (J+2)*f (J+b+2))
def second3 (J:ℕ):ℚ:=let j:ℚ:=J
  768*(1+2*j)*(5451+7400*j+3140*j^2+480*j^3+24*j^4)/
    ((1+j)*(2+j)*(3+j)*(15+2*j)*(17+2*j))
def printed (q b J:ℕ):Option ℚ:=
  if q=0 then some (leading b J) else if q=1 then some (first b J)
  else if q=2 ∧ b=0 then some (second3 J) else none
def agrees (m l b:ℕ):Bool:=
  match printed (m-b) b (2*l) with
  | none=>true
  | some v=>decide (v= -(gravity b*resolved m l b))
theorem comparisons:∀m:Fin 8,∀l:Fin (8-m.val),∀b:Fin (m.val+1),agrees m l b=true:=by
  decide +kernel
theorem count:
    (∑m∈range 8,∑l∈range (8-m),∑b∈range (m+1),if (printed (m-b) b (2*l)).isSome then 1 else 0)=70:=by
  decide +kernel
theorem measured {m l b:ℕ} (depth:m+l≤7) (channel:b≤m) (old:Archive (oddCharge b))
    {Y:ℕ→ℕ→ℕ→ℝ} (W:MellinOddKKFiniteTwistWardUnits.Inputs 7 Y) {v:ℚ}
    (sample:printed (m-b) b (2*l)=some v):Y b (m-b) l= -(v:ℝ):=by
  have M:m<8:=by omega
  have L:l<8-m:=by omega
  have B:b<m+1:=by omega
  have E:=comparisons (⟨m,M⟩:Fin 8) (⟨l,L⟩:Fin (8-m)) (⟨b,B⟩:Fin (m+1))
  change agrees m l b=true at E
  simp only [agrees,sample,decide_eq_true_eq] at E
  rw [MellinOddKKFiniteTwistSpinWedge.physical depth channel old W,E]
  push_cast;ring
/-- Why the cherry-picked aliases cannot all be treated as independent raw
signed measurements. The q=1 general function gives the signed values
shown; the two `treeOPE` declarations explicitly multiply that same
function by 405504 and 1464320. -/
theorem aliases:
    first 3 0= -39384576/25 ∧ first 4 0=303022720/29 ∧
    405504*first 3 0≠first 3 0 ∧ 1464320*first 4 0≠first 4 0:=by decide +kernel
#print axioms comparisons
#print axioms measured
end AdS4CFT3.MellinOddKKPublishedSpinTree
