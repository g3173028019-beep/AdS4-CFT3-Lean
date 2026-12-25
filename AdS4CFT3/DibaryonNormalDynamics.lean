import Mathlib.Data.Nat.Choose.Cast
import AdS4CFT3.DibaryonNormalGraph
import AdS4CFT3.DibaryonCyclotron
import AdS4CFT3.ProjectiveBochner
/-! Linearized two-derivative D4 transverse dynamics in radius-one global AdS
time. CP² normal bundle sections have Hopf charge +1. The local WZ
coupling is obtained by evaluating the invariant six-form on arbitrary
normal displacements; reversing orientation interchanges the two helicities. -/
noncomputable section
namespace AdS4CFT3.DibaryonNormalDynamics
open DibaryonHyperplanes DibaryonModuliMotion DibaryonModuliWZ ToricGram ToricLift ToricVolume TypeIIAScales TypeIIAFlux ProjectiveBiform ProjectiveBochner ProjectiveLandauWaves ProjectiveLandauOperator HopfMetric Complex
open scoped BigOperators ComplexConjugate
theorem normal_cross {x:Mods} (F:Frame x) (a:ℂ) (t p:Vec 2) (i:Fin 4):
    J (a • F.n) (fiberT F t p i)=0:=by
  have h:inner ℂ (fiberT F t p i) F.n=0:=F.perp _
  rw [J,inner_smul_left,←inner_conj_symm,h,map_zero,mul_zero,Complex.zero_im]
theorem normal_volume {x:Mods} (F:Frame x) (a b:ℂ) (t p:Vec 2) (H:Regular t):
    volume6 (a • F.n) (b • F.n) (fiberT F t p 0) (fiberT F t p 1) (fiberT F t p 2) (fiberT F t p 3)=
      (conj a*b).im*jac t:=by
  simp only [volume6,normal_cross,zero_mul,sub_zero,add_zero,minor,tangent F t p H.1 H.2]
  rw [J,inner_smul_left,inner_smul_right,inner_self_eq_norm_sq_to_K,F.unit,jac,ToricGram.density _ H.1 H.2]
  norm_num [D4WZ.basis,D4WZ.K,ToricKahler.bracket,Fin.sum_univ_two]
/-- RR two-form on the space of normal fields per unit projective volume,
in units of the local DBI coefficient. No normalization from an inferred energy is used. -/
theorem magnetic_coefficient {k N:ℕ} [NeZero k] (v:Data k N):
    2*Real.pi*magnetic v/(2*Real.pi)^5*cp2=12*WrappedD4.energy v.R v.ls v.gs 0:=by
  have H:=D2_flux v
  rw [fluxPeriod,volume_three] at H
  rw [WrappedD4.neutral v,volume_two]
  field_simp [Real.pi_ne_zero] at H ⊢;rw [H];ring
/-- Euler equation tested on an arbitrary complex variation. The spatial
Jacobi operator contributes L=Δ_A+4 in the Euler (negative Hessian) sign. -/
def tested (v a L:ℂ):Prop:=∀u:ℂ,4*(conj u*a).re=12*(conj u*v).im+(conj u*L).re
theorem pairing_zero (w:ℂ) (h:∀u:ℂ,(conj u*w).re=0):w=0:=by
  have H:=h w;rw [DibaryonDBIInertia.conj_self,Complex.ofReal_re] at H
  exact norm_eq_zero.mp ((pow_eq_zero_iff (by decide : 2≠0)).mp H)
theorem equation (v a L:ℂ):tested v a L↔4*a+12*I*v-L=0:=by
  constructor
  · intro h;apply pairing_zero;intro u
    have e:conj u*(4*a+12*I*v-L)=4*(conj u*a)+12*(conj u*v)*I-conj u*L:=by ring
    have H:=h u;rw [e];simp [Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.mul_im] at H ⊢;linarith
  · intro h u;have e:=congrArg (fun w:ℂ=>(conj u*w).re) h
    rw [show conj u*(4*a+12*I*v-L)=4*(conj u*a)+12*(conj u*v)*I-conj u*L by ring] at e
    simp [Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.mul_im] at e ⊢;linarith
def wave (ω τ:ℝ):ℂ:=expz (ω*τ)
theorem timeJet (ω τ:ℝ):
    HasDerivAt (wave ω) (I*ω*wave ω τ) τ ∧
    HasDerivAt (fun t:ℝ=>I*ω*wave ω t) (-(ω:ℂ)^2*wave ω τ) τ:=by
  have d:HasDerivAt (fun t:ℝ=>ω*t) ω τ:=by simpa using (hasDerivAt_id τ).const_mul ω
  have W:HasDerivAt (wave ω) (I*ω*wave ω τ) τ:=by
    have X:HasDerivAt (fun t:ℝ=>expz (ω*t)) (ω • (I*expz (ω*τ))) τ:=(expz_deriv (ω*τ)).scomp τ d
    rw [show I*ω*wave ω τ=ω • (I*expz (ω*τ)) by rw [Complex.real_smul];unfold wave;ring];exact X
  refine ⟨W,?_⟩
  convert W.const_mul (I*(ω:ℂ)) using 1
  linear_combination -(ω:ℂ)^2*wave ω τ*Complex.I_mul_I
def spatialOp (f:Fun 2) (t p:Vec 2):ℂ:=lap 1 f t p+4*f t p
theorem mode_jacobi (j:ℕ) (P:harmonicBiforms 2 (j+1) j) (t p:Vec 2) (ht:Regular t):
    spatialOp (evaluate 2 P.val.val) t p= -(4*(j:ℂ)*(j+3))*evaluate 2 P.val.val t p:=by
  rw [spatialOp,normal j P _ _ ht];ring
theorem frequencies (j:ℕ) (ω:ℝ) {f:ℂ} (hf:f≠0):
    tested (I*ω*f) (-(ω:ℂ)^2*f) (-(4*(j:ℂ)*(j+3))*f)↔ω=(j:ℝ) ∨ ω= -(j+3):=by
  rw [equation]
  have E:4*(-(ω:ℂ)^2*f)+12*I*(I*ω*f)- -(4*(j:ℂ)*(j+3))*f=
      -4*(((ω:ℂ)-j)*(ω+j+3))*f:=by linear_combination 12*(ω:ℂ)*f*Complex.I_mul_I
  rw [E];simp only [mul_eq_zero,neg_eq_zero,OfNat.ofNat_ne_zero,false_or,hf,or_false]
  constructor
  · rintro (a|b)
    · left;exact_mod_cast sub_eq_zero.mp a
    · right;exact_mod_cast (show (ω:ℂ)= -((j:ℂ)+3) by linear_combination b)
  · rintro (rfl|rfl) <;> push_cast <;> simp <;> ring
theorem dimension (j:ℕ):2*Module.finrank ℂ (harmonicBiforms 2 (j+1) j)=(j+1)*(j+2)*(2*j+3):=by
  cases j with
  | zero=>rw [dim_zero];decide
  | succ j=>
    rw [dim_succ]
    let A:=(j+1+1+2).choose 2;let B:=(j+1+2).choose 2;let C:=(j+2).choose 2
    have le₁:C≤A:=Nat.choose_le_choose _ (by omega)
    have H:B*C≤A*B:=by rw [mul_comm A B];exact Nat.mul_le_mul_left _ le₁
    change 2*(A*B-B*C)=_
    apply (Nat.cast_inj (R:=ℚ)).mp
    rw [Nat.cast_mul,Nat.cast_sub H,Nat.cast_mul,Nat.cast_mul]
    dsimp only [A,B,C];simp only [Nat.cast_choose_two, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat];ring
end AdS4CFT3.DibaryonNormalDynamics
#print axioms AdS4CFT3.DibaryonNormalDynamics.magnetic_coefficient
#print axioms AdS4CFT3.DibaryonNormalDynamics.frequencies
#print axioms AdS4CFT3.DibaryonNormalDynamics.dimension
