import AdS4CFT3.D4FluxSpinTwoFluxVariation

/-! # Massive spin-two fields from the unprojected Freund-Rubin Einstein variation

Use a genuine covariant TT perturbation with two external indices and
scalar angular dependence. The universal TT Ricci-variation formula
Δ_L h/2 is geometric input; *no graviton mass* is input. Compute the
constant-curvature Riemann contraction in the Lorentzian frame, and
subtract the independently varied electric four-form. Then separate the
internal scalar Laplacian. The AdS tensor wave operator is □₄−2K, not
the ordinary □₄ with no curvature correction. The result is the usual
m²L²=n(n+6)/4, Δ=3+n/2; only the n=0 level is a massless graviton.
Conventions match the round Freund-Rubin spectrum of Sezgin,
arXiv:2003.01135. This is only the external TT block. -/
noncomputable section
namespace AdS4CFT3.D4FluxSpinTwoLinearizedEinstein
open FreundRubin (I4)
open D4FluxSpinTwoFluxVariation (Tensor s η trace EinsteinChange)
def upper (h:Tensor) (a b:I4):ℝ:=s a*s b*h a b
def Riemann (K:ℝ) (i a j b:I4):ℝ:=K*(η i j*η a b-η i b*η a j)
def curvature (K:ℝ) (h:Tensor) (i j:I4):ℝ:=∑a:I4,∑b:I4,Riemann K i a j b*upper h a b
theorem trace_slot (a b:I4):η a b*(s a*s b)=if b=a then s a else 0 := by
  by_cases A:b=a
  · subst b;rw [if_pos rfl,D4FluxSpinTwoFluxVariation.self];linear_combination s a*D4FluxSpinTwoFluxVariation.signature a
  · rw [if_neg A,D4FluxSpinTwoFluxVariation.off a b (Ne.symm A),zero_mul]
theorem cross_slot (i j a b:I4):η i b*η a j*(s a*s b)=if a=j then (if b=i then 1 else 0) else 0 := by
  by_cases A:a=j
  · subst j;rw [if_pos rfl,D4FluxSpinTwoFluxVariation.self]
    by_cases B:b=i
    · subst b;rw [if_pos rfl,D4FluxSpinTwoFluxVariation.self]
      calc
        _=(s i)^2*(s a)^2:=by ring
        _=1:=by rw [D4FluxSpinTwoFluxVariation.signature,D4FluxSpinTwoFluxVariation.signature,one_mul]
    · rw [if_neg B,D4FluxSpinTwoFluxVariation.off i b (Ne.symm B)];ring
  · rw [if_neg A,D4FluxSpinTwoFluxVariation.off a j A];ring
theorem contraction (K:ℝ) (h:Tensor) (i j:I4):curvature K h i j=K*(η i j*trace h-h j i) := by
  have C (a b:I4):Riemann K i a j b*upper h a b=K*(η i j*(if b=a then s a*h a b else 0)-
      (if a=j then (if b=i then h a b else 0) else 0)):=by
    unfold Riemann upper
    calc
      _=K*(η i j*((η a b*(s a*s b))*h a b)-((η i b*η a j)*(s a*s b))*h a b):=by ring
      _=_:=by rw [trace_slot,cross_slot];split_ifs <;>ring
  simp only [curvature,C,←Finset.mul_sum,Finset.sum_sub_distrib]
  simp [Finset.sum_ite_irrel,←Finset.mul_sum,trace]
/-- The KK product metric has no mixed curvature. box is the true
rough wave coefficient of the eleven-dimensional tensor in the TT block. -/
def ricciVariation (K:ℝ) (h box:Tensor) (i j:I4):ℝ:=
  (-box i j+3*K*h i j+3*K*h i j-2*curvature K h i j)/2
def residual (K f:ℝ) (h box:Tensor) (i j:I4):ℝ:=ricciVariation K h box i j-EinsteinChange f h i j
theorem TT (K f:ℝ) (F:f^2= -9*K) (h box:Tensor) (S:∀i j,h i j=h j i) (T:trace h=0) (i j:I4):
    residual K f h box i j= -(box i j-2*K*h i j)/2 := by
  rw [residual,ricciVariation,contraction,D4FluxSpinTwoFluxVariation.external f h S,T,S j i,F];ring
def totalBox (R eigenvalue:ℝ) (h box₄:Tensor) (i j:I4):ℝ:=box₄ i j-(eigenvalue/R^2)*h i j
def PauliFierz (K massSq:ℝ) (h box₄:Tensor):Prop:=∀i j,box₄ i j-2*K*h i j=massSq*h i j
theorem separates (K R eigenvalue f:ℝ) (F:f^2= -9*K) (h box₄:Tensor) (S:∀i j,h i j=h j i) (T:trace h=0):
    (∀i j,residual K f h (totalBox R eigenvalue h box₄) i j=0) ↔PauliFierz K (eigenvalue/R^2) h box₄ := by
  simp only [TT K f F h _ S T,totalBox,PauliFierz]
  constructor <;>intro H i j <;>specialize H i j <;>linarith
def mass (n:ℕ):ℝ:=(n:ℝ)*(n+6)/4
theorem radius (L:ℝ) (P:0<L) (n:ℕ):((n:ℝ)*(n+6))/(2*L)^2=mass n/L^2:=by
  unfold mass;field_simp [P.ne'];ring
theorem normalization (L:ℝ) (P:0<L):(3/L)^2= -9*(-1/L^2):=by field_simp [P.ne'] <;>ring
theorem physical (L:ℝ) (P:0<L) (n:ℕ) (h box₄:Tensor) (S:∀i j,h i j=h j i) (T:trace h=0):
    (∀i j,residual (-1/L^2) (3/L) h (totalBox (2*L) ((n:ℝ)*(n+6)) h box₄) i j=0) ↔
      PauliFierz (-1/L^2) (mass n/L^2) h box₄ := by
  rw [separates _ _ _ _ (normalization L P) h box₄ S T,radius _ P n]
theorem unitary_dimension (n:ℕ) (Δ:ℝ) (U:3≤Δ):Δ*(Δ-3)=mass n ↔Δ=3+(n:ℝ)/2 := by
  have N:0≤(n:ℝ):=by positivity
  constructor
  · intro H;have E:(Δ-(3+(n:ℝ)/2))*(Δ+(n:ℝ)/2)=0:=by unfold mass at H;linear_combination H
    rcases mul_eq_zero.mp E with A|A <;>linarith
  · rintro rfl;unfold mass;ring
theorem conserved (n:ℕ):mass n=0 ↔n=0 := by
  cases n with
  | zero=>simp [mass]
  | succ n=>have P:0<mass (n+1):=by unfold mass;positivity
            simp [P.ne']
end AdS4CFT3.D4FluxSpinTwoLinearizedEinstein
#print axioms AdS4CFT3.D4FluxSpinTwoLinearizedEinstein.physical
