import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic
/-!
# Charge-resolved short OPE at tree and protected derivative orders in ⟨22pp⟩

Source: interacting k=1 ABJM, ACR 2207.11138v3, eq. (22ppc).
For p>2 these are products of real normalized OPE coefficients,
not positive squares. The tree, R⁴ and D⁶R⁴ cT gradings are retained
as different observables. The unknown loop functions f(p),g(p) are
not filled in by a tree extrapolation.
-/
namespace AdS4CFT3.MellinMixedShortTreeData
open Real Finset
noncomputable section

/-- Standard positive-argument trigamma expansion. The geometric
series input is stated in this convention, not a growth ansatz. -/
def psi₁ (a:ℝ):ℝ:=∑'n:ℕ,1/((n:ℝ)+a)^2
def oddH (m:ℕ):ℚ:=∑i∈range m,1/(2*(i:ℚ)+1)^2
def evenH (m:ℕ):ℚ:=∑i∈range (m+1),1/(i:ℚ)^2

def zetaTerm (i:ℕ):ℝ:=1/(i:ℝ)^2

theorem even_sum:HasSum (fun n=>zetaTerm (2*n)) (π^2/24):=by
  have e:=hasSum_zeta_two.mul_left (1/4:ℝ)
  convert! e.congr_fun (g:=fun n=>zetaTerm (2*n)) ?_ using 1
  · ring
  · intro n;unfold zetaTerm;push_cast;rw [mul_pow];ring_nf

theorem odd_sum:HasSum (fun n=>zetaTerm (2*n+1)) (π^2/8):=by
  have o:Summable (fun n=>zetaTerm (2*n+1)):=hasSum_zeta_two.summable.comp_injective
    (i:=fun n=>2*n+1) (by intro a b h;change 2*a+1=2*b+1 at h;omega)
  have v:=tsum_even_add_odd even_sum.summable o
  rw [even_sum.tsum_eq,show (∑'n,zetaTerm n)=π^2/6 from hasSum_zeta_two.tsum_eq] at v
  convert! o.hasSum using 1;linarith

theorem odd_trigamma (m:ℕ):
    psi₁ ((2*m+1:ℝ)/2)=π^2/2-4*(oddH m:ℝ):=by
  have S:HasSum (fun n=>zetaTerm (2*(n+m)+1)) (π^2/8-(oddH m:ℝ)):=by
    rw [hasSum_nat_add_iff (f:=fun n=>zetaTerm (2*n+1)) (k:=m)]
    have E:(oddH m:ℝ)=∑i∈range m,zetaTerm (2*i+1):=by
      unfold oddH zetaTerm;push_cast;rfl
    rw [E,sub_add_cancel];exact odd_sum
  unfold psi₁
  have P:=S.mul_left (4:ℝ)
  calc _ = 4*(π^2/8-(oddH m:ℝ)):=by
         apply HasSum.tsum_eq
         apply P.congr_fun;intro n;unfold zetaTerm;push_cast
         have D:(n:ℝ)+(2*m+1)/2≠0:=by positivity
         have E:(2:ℝ)*(n+m)+1=2*((n:ℝ)+(2*m+1)/2):=by ring
         rw [E];field_simp <;> ring
       _=_:=by ring

theorem even_trigamma (m:ℕ):psi₁ ((m:ℝ)+1)=π^2/6-(evenH m:ℝ):=by
  have S:HasSum (fun n=>zetaTerm (n+(m+1))) (π^2/6-(evenH m:ℝ)):=by
    rw [hasSum_nat_add_iff]
    have E:(evenH m:ℝ)=∑i∈range (m+1),zetaTerm i:=by unfold evenH zetaTerm;push_cast;rfl
    rw [E,sub_add_cancel];exact hasSum_zeta_two
  apply HasSum.tsum_eq
  exact S.congr_fun (by intro n;unfold zetaTerm;push_cast;rfl)

/-- Tree exchange as a function of the one combination of ψ₁ which
enters both short channels. -/
def treePlus (p x:ℝ):ℝ:=256*(p-1)*(p^2*x+8)/(3*π^2*p)
def treeTwo (p x:ℝ):ℝ:=256*(-(p+2)*p^2*x+4*(p-1)*(3*p+4))/(3*π^2*p)
def exchange (p:ℝ):ℝ:=π^2-2*psi₁ (p/2)

theorem classified (m:ℕ):
    exchange (2*m+1)=8*(oddH m:ℝ) ∧
    exchange (2*(m+1))=2*π^2/3+2*(evenH m:ℝ):=by
  unfold exchange
  rw [odd_trigamma,show 2*((m:ℝ)+1)/2=m+1 by ring,even_trigamma]
  constructor <;> ring

/-- The two representations carry opposite trigamma dependence.
This protected linear combination has no unknown ψ₁ contribution
at any positive physical charge. It is not the p=2 crossing law
continued naively to p>2. -/
theorem tree_invariant (p x:ℝ) (hp:p≠0):
    (p+2)*treePlus p x+(p-1)*treeTwo p x=1024*(p^2-1)/π^2:=by
  unfold treePlus treeTwo
  field_simp [hp,pi_ne_zero] <;> ring

theorem first_odd:
    treePlus 3 (exchange 3)=40960/(9*π^2) ∧
    treeTwo 3 (exchange 3)= -65536/(9*π^2):=by
  have E:= (classified 1).1
  norm_num [oddH,Finset.sum_range_succ] at E
  rw [E]
  unfold treePlus treeTwo
  constructor <;> field_simp [pi_ne_zero] <;> ring

/-- Reduced coefficients: multiply the quartic pair by
2^(1/3)/(3^(2/3)π^(8/3)); multiply the six-derivative pair by
2^(2/3)/(3^(1/3)π^(10/3)). -/
def p4 (p:ℚ):ℚ:=(4096/3)*p*(p^2-1)
def t4 (p:ℚ):ℚ:=(8192/3)*(p^3+3*p^2-p-3)
def p6 (p:ℚ):ℚ:= -(4096/45)*(p-1)*p*(p+1)*(23*p*(p+2)-104)
def t6 (p:ℚ):ℚ:= -(32768/9)*(p-1)*(p+1)*(p+3)*(p*(p+2)-4)

theorem quartic_cross (p:ℚ):p*t4 p=2*(p+3)*p4 p:=by unfold p4 t4;ring

theorem derivative_cross (p:ℚ):
    p*t6 p-2*(p+3)*p6 p=
      (8192/15)*p*(p^2-1)*(p+3)*(p-2)*(p+4):=by
  unfold p6 t6;ring

theorem determinant (p:ℚ):
    p4 p*t6 p-t4 p*p6 p=
      (33554432/45)*p*(p-1)^2*(p+1)^2*(p+3)*(p-2)*(p+4):=by
  unfold p4 t4 p6 t6;ring

theorem resolves (p:ℚ) (hp:2<p):
    p4 p*t6 p-t4 p*p6 p≠0:=by
  rw [determinant]
  have h0:0<p:=by linarith
  have h1:0<p-1:=by linarith
  have h2:0<p-2:=sub_pos.mpr hp
  exact ne_of_gt (by positivity)

/-- At nonidentical charge the two protected projections separate the
two derivative tensor patterns. At p=2 both satisfy B₂=5 B₊ and
this discrimination is lost, as required by 1d crossing. -/
theorem characterize {p:ℚ} (hp:2<p) (a b c d:ℚ)
    (first:a*p4 p+b*p6 p=c*p4 p+d*p6 p)
    (second:a*t4 p+b*t6 p=c*t4 p+d*t6 p):
    a=c ∧ b=d:=by
  have D:=resolves p hp
  constructor
  · apply mul_right_cancel₀ D
    linear_combination (t6 p)*first-(p6 p)*second
  · apply mul_right_cancel₀ D
    linear_combination (p4 p)*second-(t4 p)*first

theorem coincident : t4 2=5*p4 2 ∧ t6 2=5*p6 2 ∧ p4 2*t6 2-t4 2*p6 2=0:=by
  decide +kernel
#print axioms classified
#print axioms characterize
end
end AdS4CFT3.MellinMixedShortTreeData
