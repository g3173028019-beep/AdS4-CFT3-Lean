import AdS4CFT3.MellinOddGravityTower
/-! # Actual signed [0040] Einstein exchange at every odd-charge threshold

Use the crossed tensor numerator of ACR 2207.11138v3 (2.15) and its
Bose partner, in the inverse-Mellin convention of (2.13). The s channel
is degree one in polarizations. Both protected lower shells vanish from
the two soft zeros. The true simple radial Gamma pole and the entire
non-polynomial angular tower are computed separately, not fitted to
a table of OPE coefficients. -/
namespace AdS4CFT3.MellinOddGravitySource
open Real Filter MeasureTheory Finset BarnesAsym BarnesProfile MellinOddKKR4
open MellinOddGravityTower MellinOddGravityResolvent MellinTwistFourOPE MellinEvenKKR4Sum
open BarnesFirst (P)
open scoped Topology
noncomputable section
/-- Quadratic [0040] projection = (σ²+στ+τ² coefficient sum)/6. -/
def Y (f:ℂ→ℂ→ℂ):ℂ:=(f 1 1+f (-1) (-1)-2*f 0 0)/12
def Nt (p s t σ τ:ℂ):ℂ:=τ*((p+2*t+2)*(p*(2*σ-1)+2*(-σ*s+s+t-1))+2*τ*(p-s)*(p-2*(s+t-1)))
def Ns (p s t σ τ:ℂ):ℂ:=(p-2*t+2)*(p+2*(s+2)*σ-2*(s+t-1))-2*(s+2)*τ*(p-2*(s+t-1))
theorem tensor (p s t:ℂ):Y (Ns p s t)=0 ∧ Y (Nt p s t)=2/3*(p-s)*(p-s+2) ∧
    Y (fun σ τ=>Nt p s (p+2-s-t) τ σ)=2/3*(p-s)*(p-s+2):=by unfold Y Ns Nt;refine ⟨?_,?_,?_⟩ <;>ring
theorem soft (p t:ℂ):Y (Nt p p t)=0 ∧ Y (Nt p (p+2) t)=0 :=by rw [(tensor ..).2.1,(tensor ..).2.1];constructor <;>ring
theorem half (m:ℕ):Gamma (1/2-(m:ℝ))*(hf m:ℝ)=(-1:ℝ)^m*sqrt π:=by
  induction m with
  | zero=>norm_num [hf,Gamma_one_half_eq]
  | succ m ih=>
    have nz:1/2-((m:ℝ)+1)≠0:=by linarith [Nat.cast_nonneg (α:=ℝ) m]
    have g:=Gamma_add_one nz
    rw [show 1/2-((m:ℝ)+1)+1=1/2-m by ring] at g
    rw [g] at ih
    rw [Nat.cast_succ,MellinDescendantWeights.hf_succ,pow_succ];push_cast
    linear_combination -ih
theorem halfweight (m:ℕ):1/Gamma (1/2-(m:ℝ))^2=(hf m:ℝ)^2/π:=by
  have h:=congrArg (fun x:ℝ=>x^2) (half m)
  simp only [mul_pow,pow_right_comm (-1:ℝ) m 2,neg_sq,one_pow,sq_sqrt pi_nonneg,one_mul] at h
  have nn:Gamma (1/2-(m:ℝ))≠0:=by intro e;rw [e] at h;norm_num at h;linarith [Real.pi_pos]
  apply (div_eq_div_iff (pow_ne_zero 2 nn) pi_ne_zero).2
  rw [one_mul,mul_comm];exact h.symm
def tline (b:ℕ)(y:ℝ):ℂ:=(o b:ℂ)/2+1+2*(-(A b:ℂ)+(y:ℂ)*Complex.I)
theorem kinematics (b m:ℕ)(y:ℝ):
    4*(m:ℂ)+o b-2*tline b y=4*den (A b) (x b m) y ∧
    (o b:ℂ)+2-(o b+4)-tline b y=tline b (-y):=by
  unfold tline den z x A a B o;push_cast;constructor <;>ring
def K (b:ℕ):ℝ:=32*o b*Gamma (o b/2+1)/(3*π*Gamma ((o b-1)/2))
def bare (b m:ℕ):ℝ:=1/(Gamma (1/2-(m:ℝ))^2*(m.factorial:ℝ)*Gamma (x b m))
theorem bare_eq (b m:ℕ):bare b m=MellinOddGravityTower.w b m/π:=by
  unfold bare MellinOddGravityTower.w
  rw [show (f m:ℝ)=(m.factorial:ℝ) by unfold MellinEvenKKR4Sum.f;push_cast;rfl]
  rw [show 1/(Gamma (1/2-(m:ℝ))^2*(m.factorial:ℝ)*Gamma (x b m))=
    (1/Gamma (1/2-(m:ℝ))^2)/((m.factorial:ℝ)*Gamma (x b m)) by
      simp only [div_eq_mul_inv,mul_inv_rev];ring,halfweight]
  ring
def line (b m:ℕ)(y:ℝ):ℂ:=((bare b m:ℝ):ℂ)*P (A b) (A b) (A b) (A b) y*
  ((4*(m:ℂ)+o b-2*tline b y)⁻¹+(4*(m:ℂ)+o b-2*tline b (-y))⁻¹)
theorem reflP (a y:ℝ):P a a a a (-y)=P a a a a y:=by unfold P;rw [neg_neg];ring
theorem line_eq (b m:ℕ):line b m=fun y=>((MellinOddGravityTower.w b m/(4*π):ℝ):ℂ)*
    (U (A b) (A b) (A b) (A b) (x b m) 0 y+U (A b) (A b) (A b) (A b) (x b m) 0 (-y)):=by
  funext y;unfold line U;rw [(kinematics b m y).1,(kinematics b m (-y)).1,bare_eq]
  simp only [MellinOddKKSource.rising,Nat.cast_zero,add_zero,Complex.ofReal_one,one_mul];rw [reflP]
  push_cast;simp only [div_eq_mul_inv,mul_inv_rev];ring
theorem line_integral (b m:ℕ):BarnesFirst.B (line b m)=1/(2*(π:ℂ))*measured b m:=by
  have i:=intU (pp b) (pp b) (pp b) (pp b) (dist b m) 0
  unfold measured BarnesFirst.B;rw [line_eq,integral_const_mul,integral_add i i.comp_neg,integral_neg_eq_self]
  push_cast;simp only [div_eq_mul_inv,mul_inv_rev];ring
def radial (b:ℕ):ℝ:=Gamma (1-a b)/2
theorem radial_pole (b:ℕ):Tendsto (fun z:ℂ=>z*Complex.Gamma (z-2)*Complex.Gamma (z+((1-a b:ℝ):ℂ)))
    (𝓝[≠] 0) (𝓝 (radial b:ℂ)):=by
  have e:MellinOddKKSource.a b 2=a b:=by unfold MellinOddKKSource.a a B o;push_cast;ring
  simpa [MellinOddKKSource.radialVal,e,radial,Nat.factorial,div_eq_mul_inv,mul_comm] using MellinOddKKSource.simple_pole b 2 (0:Fin 5)
def source (b:ℕ):ℂ:=∑'m,(8*K b*radial b:ℝ)*BarnesFirst.B (line b m)
theorem source_eq (b:ℕ):source b=(2*K b*Gamma (1-a b)/π*answer b:ℝ):=by
  have e (m:ℕ):((8*K b*radial b:ℝ):ℂ)*BarnesFirst.B (line b m)=
      ((2*K b*Gamma (1-a b)/π:ℝ):ℂ)*measured b m:=by rw [line_integral];unfold radial;push_cast;ring
  unfold source;rw [show (fun m:ℕ=>((8*K b*radial b:ℝ):ℂ)*BarnesFirst.B (line b m))=
    (fun m=>((2*K b*Gamma (1-a b)/π:ℝ):ℂ)*measured b m) by funext m;exact e m]
  rw [tsum_mul_left,(tower b).tsum_eq];push_cast;rfl
#print axioms radial_pole
#print axioms source_eq
end
end AdS4CFT3.MellinOddGravitySource
