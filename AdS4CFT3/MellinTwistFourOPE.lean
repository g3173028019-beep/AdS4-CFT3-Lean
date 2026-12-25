import AdS4CFT3.MellinTwistFour
import AdS4CFT3.MellinLongSpectrum
/-! # Next-twist averaged CFT data, including the subtraction of two twist-two descendants
The CFT input is the standard N=8 superblock descendant decomposition (Chester
arXiv:1803.01379, §4.2) and generalized-free weights (Alday–Chester–Raj,
arXiv:2107.10274, 2.14). No anomalous dimension is substituted into the Mellin
integral. Degenerate operators are not mistaken for individually resolved states. -/
namespace AdS4CFT3.MellinTwistFourOPE
open Real MellinTwistFour
noncomputable section
def hf (n:ℕ):ℚ:=(Nat.doubleFactorial (2*n-1):ℚ)/2^n
theorem halfG (n:ℕ):Gamma ((n:ℝ)+1/2)=(hf n:ℝ)*sqrt π:=by
  rw [Gamma_nat_add_half];unfold hf;push_cast;ring
def a2 (j:ℕ):ℚ:=let x:ℚ:=j;(2*x+1)*j.factorial*(j+4).factorial/(8*hf (j+4)*hf (j+1))
def a4 (j:ℕ):ℚ:=let x:ℚ:=j;(2*x+1)*(j+1).factorial*(j+6).factorial/(16*hf (j+6)*hf (j+2))
def long₂ (j:ℕ):ℚ:=let x:ℚ:=j;-256*(2*x+3)*(2*x+5)*(2*x+7)/((x+1)*(x+2)*(x+3)*(x+4))
theorem lower (j:ℕ):(long₂ j:ℝ)=MellinLongSpectrum.coefficient j:=by unfold long₂ MellinLongSpectrum.coefficient;push_cast;ring
def mean₄ (j:ℕ):ℚ:=let x:ℚ:=j;
  (-1024)*(2*x+5)*(2*x+7)*(2*x+9)*(x^2+7*x+8)/((x+1)*(x+2)*(x+3)*(x+4)*(x+5)*(x+6))
/-- Coefficient of a₄ times its unknown average shift. -/
def w (j:ℕ):ℚ:=let x:ℚ:=j;(x+2)*(x+3)*hf j/(4^(j+4)*(2*x+5)*(2*x+7)*j.factorial)
/-- Already-known twist-two contribution at j. -/
def d (j:ℕ):ℚ:=let x:ℚ:=j
  a2 j*(2*(j+4).factorial*(3*x^2+25*x+46)*hf (j+2))/
    (4^(j+2)*(6*x+3)*(2*x+3)^2*(2*x+5)^2*(2*x+7)*(2*x+11)*j.factorial^2)
/-- Already-known twist-two contribution at j+2 (subtracted, not added). -/
def e (j:ℕ):ℚ:=let x:ℚ:=j
  a2 (j+2)*(2*(x+3)^2*(3*x^2+17*x+18)*hf (j+4))/
    (4^(j+3)*(6*x+9)*(2*x+5)*(2*x+7)^2*(2*x+9)*(j+2).factorial)
def spin (i:Fin 6):ℕ:=2*i.val
set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
theorem six : ∀i:Fin 6, let j:=spin i
    (-32:ℚ)*block4 j=w j*a4 j*mean₄ j+d j*long₂ j-e j*long₂ (j+2) ∧
    w j≠0 ∧ a4 j≠0 :=by decide +kernel
/-- The unaveraged N=8 superblock comparison is a physical input.
Only the OPE-weighted mean is forced by this single stress correlator. -/
theorem average {I:Type*}[Fintype I](i:Fin 6)(a γ:I→ℝ)
    (free:∑ m,a m=(a4 (spin i):ℝ))
    (ope:(-32:ℝ)*(block4 (spin i):ℝ)=
      (w (spin i):ℝ)*(∑ m,a m*γ m)+(d (spin i):ℝ)*(long₂ (spin i):ℝ)-(e (spin i):ℝ)*(long₂ (spin i+2):ℝ)):
    (∑ m,a m*γ m)/(∑ m,a m)=(mean₄ (spin i):ℝ):=by
  have h:=congrArg (fun r:ℚ=>(r:ℝ)) (six i).1
  push_cast at h
  rw [free];apply (div_eq_iff (by exact_mod_cast (six i).2.2)).2
  apply mul_left_cancel₀ (a:=(w (spin i):ℝ)) (by exact_mod_cast (six i).2.1)
  linear_combination h-ope
theorem ambiguous {a b:ℝ}(gamma delta t:ℝ)(hb:b≠0):a*(gamma+t)+b*(delta-a*t/b)=a*gamma+b*delta:=by
  field_simp [hb];ring
#print axioms average
end
end AdS4CFT3.MellinTwistFourOPE
