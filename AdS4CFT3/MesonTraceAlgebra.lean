import AdS4CFT3.MesonAllOrders
import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # A cyclic sl₂ central-character model for the interacting protected trace.
The microscopic identification of a specific ABJM 1d operator algebra with this model
is not assumed or promoted to an axiom. -/
namespace AdS4CFT3.MesonTraceAlgebra
noncomputable section
open Polynomial
open scoped Polynomial
/-- Algebraic inputs only: the canonical central quotient with Casimir c/4, and an ordinary
normalized cyclic trace. It need not be a finite-dimensional matrix trace. -/
structure TraceData (S : Type*) [Ring S] [Algebra ℝ S] (c : ℝ) where
  H : S
  E : S
  F : S
  tr : S →ₗ[ℝ] ℝ
  unit : tr 1=1
  cyclic : ∀ x y : S, tr (x*y)=tr (y*x)
  hE : H*E = E*(H+2)
  hF : H*F = F*(H-2)
  eF : E*F-F*E=H
  casimir : H^2 + 2*H + 4*(F*E) = algebraMap ℝ S c

variable {S : Type*} [Ring S] [Algebra ℝ S] {c : ℝ}

def cartan (T : TraceData S c) : ℝ[X] →ₗ[ℝ] ℝ := T.tr.comp (aeval T.H).toLinearMap

theorem shift_E (T : TraceData S c) (p : ℝ[X]) :
    aeval T.H p * T.E = T.E * aeval (T.H+2) p := by
  induction p using Polynomial.induction_on with
  | C a => simp [Algebra.commutes]
  | add p q hp hq => simp [add_mul,mul_add,hp,hq]
  | monomial n a h =>
    rw [show C a * X^(n+1) = (C a * X^n)*X by ring,map_mul (aeval T.H) (C a*X^n) X,map_mul (aeval (T.H+2)) (C a*X^n) X,aeval_X,aeval_X,mul_assoc,T.hE,← mul_assoc,h,mul_assoc]

def plus (c : ℝ) : ℝ[X] := C c - X^2 + 2*X
def minus (c : ℝ) : ℝ[X] := C c - X^2 - 2*X
def wardPoly (c : ℝ) (p : ℝ[X]) := plus c * p - minus c * p.comp (X+2)

theorem cartan_ward (T : TraceData S c) (p : ℝ[X]) : cartan T (wardPoly c p)=0 := by
  have hminus : aeval T.H (minus c) = 4*(T.F*T.E) := by
    simp only [minus,map_sub,aeval_C,map_pow,aeval_X,map_mul,map_ofNat,← T.casimir];noncomm_ring
  have hplus : aeval T.H (plus c) = 4*(T.E*T.F) := by
    have he : T.E*T.F=T.H+T.F*T.E := eq_add_of_sub_eq T.eF
    simp only [plus,map_sub,map_add,aeval_C,map_pow,aeval_X,map_mul,map_ofNat,← T.casimir,he];noncomm_ring
  change T.tr (aeval T.H (wardPoly c p)) = 0
  have hshift : aeval T.H (p.comp (X+2))=aeval (T.H+2) p := by
    rw [aeval_comp];simp only [map_add,aeval_X,map_ofNat]
  rw [wardPoly,map_sub,map_mul,map_mul,hminus,hplus,hshift,map_sub]
  have hcy := T.cyclic T.E (T.F*aeval T.H p)
  rw [← mul_assoc,mul_assoc T.F _ T.E,shift_E,← mul_assoc T.F T.E] at hcy
  have four (w : S) : T.tr (4*w) = 4*T.tr w := by
    simpa only [nsmul_eq_mul,Nat.cast_ofNat] using map_nsmul T.tr 4 w
  rw [mul_assoc (4:S) (T.E*T.F),mul_assoc (4:S) (T.F*T.E),four,four,hcy,sub_self]
/-- Falling factorials in steps of two; translation becomes bidiagonal in this basis. -/
def fall : ℕ → ℝ[X]
  | 0 => 1
  | n+1 => (X-C (2*(n:ℝ)))*fall n

theorem fall_monic (n : ℕ) : (fall n).Monic := by
  induction n with
  | zero => exact monic_one
  | succ n ih => exact (monic_X_sub_C _).mul ih

theorem fall_degree (n : ℕ) : (fall n).degree=n := by
  induction n with
  | zero => simp [fall]
  | succ n ih => rw [fall,degree_mul,degree_X_sub_C,ih];norm_cast;omega

def falls : Sequence ℝ := ⟨fall,fall_degree⟩
def fallBasis := falls.basis (fun i => by
  change IsUnit (fall i).leadingCoeff;rw [(fall_monic _).leadingCoeff];exact isUnit_one)

theorem fallBasis_apply (n : ℕ) : fallBasis n=fall n := falls.basis_eq_self _ _

theorem fall_shift (n : ℕ) : (fall (n+1)).comp (X+2) = fall (n+1) + C (2*(n+1:ℝ))*fall n := by
  induction n with
  | zero => simp [fall,map_ofNat]
  | succ n ih =>
    rw [fall,mul_comp,sub_comp,X_comp,C_comp,ih]
    rw [fall]
    simp only [Nat.cast_succ,map_mul,map_add,map_natCast,map_ofNat,map_one];ring

theorem x_fall (n : ℕ) : X*fall n = fall (n+1)+C (2*(n:ℝ))*fall n := by rw [fall];ring

theorem ward_one (c : ℝ) : wardPoly c (fall 0) = 4 * fall 1 := by simp [wardPoly,plus,minus,fall];ring

theorem ward_fall (c : ℝ) (n : ℕ) :
    wardPoly c (fall (n+1)) =
      C (2*((n:ℝ)+3)) * fall (n+2) +
      C (8*((n:ℝ)+1)*((n:ℝ)+2)) * fall (n+1) +
      C (2*((n:ℝ)+1)*(4*((n:ℝ)+1)*(n:ℝ)-c))*fall n := by
  rw [wardPoly,fall_shift]
  rw [show fall (n+2)=(X-C (2*((n+1:ℕ):ℝ)))*fall (n+1) from rfl,fall]
  unfold plus minus;simp only [Nat.cast_succ,map_mul,map_add,map_sub,map_natCast,map_ofNat,map_one];ring

structure CartanWard (c : ℝ) (L : ℝ[X] →ₗ[ℝ] ℝ) : Prop where
  unit : L 1=1
  ward : ∀ p, L (wardPoly c p)=0

theorem traceData_ward (T : TraceData S c) : CartanWard c (cartan T) := by
  exact ⟨by simpa [cartan] using T.unit,cartan_ward T⟩

theorem lin_C_mul (L : ℝ[X] →ₗ[ℝ] ℝ) (a : ℝ) (p : ℝ[X]) : L (C a * p)=a*L p := by
  simpa [smul_eq_C_mul] using L.map_smul a p

/-- The central character and cyclicity fix every polynomial moment, without any positivity,
dimension, analyticity or convergence hypothesis on the trace. -/
theorem cartan_unique {L L' : ℝ[X] →ₗ[ℝ] ℝ} (h : CartanWard c L) (h' : CartanWard c L') : L=L' := by
  apply (fallBasis).ext;intro n;rw [fallBasis_apply]
  induction n using Nat.twoStepInduction with
  | zero => exact h.unit.trans h'.unit.symm
  | one =>
    have u:=h.ward (fall 0);have v:=h'.ward (fall 0)
    rw [ward_one,show (4:ℝ[X])=C (4:ℝ) by rw [map_ofNat],lin_C_mul] at u v
    linarith
  | more n i j =>
    have u:=h.ward (fall (n+1));have v:=h'.ward (fall (n+1))
    rw [ward_fall] at u v
    simp only [map_add,lin_C_mul] at u v
    rw [i,j] at u
    have hp : 2*((n:ℝ)+3)≠0 := by positivity
    apply mul_left_cancel₀ hp
    linarith
/-- Discrete antiderivative in the two-step falling-factorial basis. -/
def delta : ℝ[X] →ₗ[ℝ] ℝ[X] := (aeval (X+2:ℝ[X])).toLinearMap - LinearMap.id

lemma delta_apply (p : ℝ[X]) : delta p=p.comp (X+2)-p := rfl

def anti : ℝ[X] →ₗ[ℝ] ℝ[X] :=
  fallBasis.constr ℝ (fun n => (2*((n:ℝ)+1))⁻¹ • fall (n+1))

lemma anti_fall (n : ℕ) : anti (fall n) = (2*((n:ℝ)+1))⁻¹ • fall (n+1) := by
  rw [← fallBasis_apply n];exact fallBasis.constr_basis .. 

lemma delta_fall (n : ℕ) : delta (fall (n+1)) = (2*((n:ℝ)+1)) • fall n := by
  rw [delta_apply,fall_shift,smul_eq_C_mul];abel

theorem delta_anti (p : ℝ[X]) : delta (anti p)=p := by
  have h : delta.comp anti = LinearMap.id := by
    apply fallBasis.ext;intro n
    rw [fallBasis_apply,LinearMap.comp_apply,anti_fall,map_smul,delta_fall,smul_smul,inv_mul_cancel₀ (by positivity),one_smul,LinearMap.id_apply]
  exact LinearMap.congr_fun h p

lemma fall_pos_zero (n : ℕ) : (fall (n+1)).eval 0=0 := by
  induction n with
  | zero => simp [fall]
  | succ n ih => rw [fall,eval_mul,ih,mul_zero]

def atX (x : ℝ) : ℝ[X] →ₗ[ℝ] ℝ := (aeval x).toLinearMap
@[simp] theorem atX_apply (x : ℝ) (p : ℝ[X]) : atX x p=p.eval x := by simp [atX,aeval_def]

def constLift : ℝ →ₗ[ℝ] ℝ[X] := Algebra.linearMap ℝ ℝ[X]
@[simp] theorem constLift_apply (a : ℝ) : constLift a=C a := rfl

theorem anti_delta (p : ℝ[X]) : anti (delta p)=p-C (p.eval 0) := by
  have h : anti.comp delta = LinearMap.id - constLift.comp (atX 0) := by
    apply fallBasis.ext;intro n;cases n with
    | zero => simp [fallBasis_apply,delta_apply,fall]
    | succ n =>
      simp only [fallBasis_apply,LinearMap.comp_apply,delta_fall,map_smul,anti_fall,smul_smul,
        mul_inv_cancel₀ (by positivity : 2*((n:ℝ)+1)≠0),one_smul,LinearMap.sub_apply,
        LinearMap.id_apply,atX_apply,constLift_apply,fall_pos_zero,map_zero,sub_zero]
  exact LinearMap.congr_fun h p

/-- Boundary values of the normalized trace. The coincident roots λ=0 give a derivative,
not division by zero. At positive integral λ these endpoints enclose the usual weight string. -/
def boundary (l : ℝ) : ℝ[X] →ₗ[ℝ] ℝ := if l=0 then 2 • (atX 1).comp derivative
  else l⁻¹ • (atX (1+l) - atX (1-l))

theorem boundary_C (l a : ℝ) : boundary l (C a)=0 := by
  by_cases h:l=0 <;> simp [boundary,h,smul_eq_mul]

def canonical (l : ℝ) : ℝ[X] →ₗ[ℝ] ℝ := (boundary l).comp anti

theorem canonical_delta (l : ℝ) (p : ℝ[X]) : canonical l (delta p)=boundary l p := by
  simp [canonical,anti_delta,boundary_C]

theorem ward_delta (c : ℝ) (p : ℝ[X]) :
    wardPoly c p = -delta (plus c*p) := by
  have h : (plus c).comp (X+2)=minus c := by
    simp [plus,minus];ring
  rw [wardPoly,delta_apply,mul_comp,h];abel

theorem boundary_roots (l : ℝ) (p : ℝ[X]) : boundary l (plus (l^2-1)*p)=0 := by
  by_cases h:l=0
  · subst l;simp [boundary,plus,derivative_mul,derivative_add,derivative_sub,derivative_pow,smul_eq_mul]
    <;> ring_nf <;> simp
  · have he (v : ℝ) (hv : v=1+l ∨ v=1-l) : (plus (l^2-1)).eval v=0 := by
      rcases hv with rfl|rfl <;> simp [plus] <;> ring
    simp [boundary,h,he,eval_mul,smul_eq_mul]

/-- Constructive existence of the unique Cartan trace for all real λ, including the
degenerate λ=0 Casimir and the free λ=1/2 value. -/
theorem canonical_ward (l : ℝ) : CartanWard (l^2-1) (canonical l) := by
  constructor
  · have h : delta (C (1/2:ℝ)*X)=1 := by
      have hc : C (1/2:ℝ) * (2:ℝ[X])=1 := by
        simpa only [map_mul,map_ofNat,map_one] using congrArg (fun s:ℝ => (C s:ℝ[X])) (by norm_num : (1/2:ℝ)*2=1)
      simp only [one_div] at hc
      simp [delta_apply];linear_combination hc
    rw [← h,canonical_delta]
    by_cases hl:l=0
    · simp [boundary,hl,derivative_mul]
    · simp [boundary,hl,smul_eq_mul];field_simp [hl];ring
  · intro p;rw [ward_delta,map_neg,canonical_delta,boundary_roots,neg_zero]

theorem cyclic_matches_canonical (l : ℝ) (T : TraceData S (l^2-1)) : cartan T=canonical l :=
  cartan_unique (traceData_ward T) (canonical_ward l)
/-- Honest finite-dimensional weight traces at every positive integral central character.
For nonintegral λ, and in particular λ=0, the two-endpoint formula is well-defined separately. -/
theorem integer_weights (d : ℕ) (hd : 0<d) (p : ℝ[X]) :
    canonical (d:ℝ) p =
    (∑ j ∈ Finset.range d, p.eval (1-(d:ℝ)+2*j)) / d := by
  have hz : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  let q := anti p
  have hq : delta q=p := delta_anti p
  have he (j : ℕ) : p.eval (1-(d:ℝ)+2*j) =
      q.eval (1-(d:ℝ)+2*((j+1:ℕ):ℝ)) - q.eval (1-(d:ℝ)+2*j) := by
    rw [← hq,delta_apply,eval_sub,eval_comp,eval_add,eval_X,eval_ofNat]
    push_cast;congr 2 <;> ring
  rw [Finset.sum_congr rfl (fun j _ => he j),Finset.sum_range_sub (fun j : ℕ => q.eval (1-(d:ℝ)+2*j))]
  change boundary (d:ℝ) q = _
  simp only [boundary,ite_eq_right hz,LinearMap.smul_apply,LinearMap.sub_apply,atX_apply,smul_eq_mul,Nat.cast_zero,mul_zero,add_zero]
  rw [show 1-(d:ℝ)+2*d=1+d by ring,div_eq_mul_inv,mul_comm]

def jetForm (f : ℝ → ℝ) : ℝ[X] →ₗ[ℝ] ℝ :=
  (basisMonomials ℝ).constr ℝ fun n => iteratedDeriv n f 0

lemma monoBasis (n : ℕ) : basisMonomials ℝ n = X^n := by
  exact monomial_one_right_eq_X_pow n

theorem jet_X (f : ℝ → ℝ) (n : ℕ) : jetForm f (X^n)=iteratedDeriv n f 0 := by
  rw [← monoBasis n];exact (basisMonomials ℝ).constr_basis ..

/-- Translation of test polynomials is multiplication of the exponential generating function.
Derived directly by the finite binomial and Leibniz rules. -/
theorem jet_translate (f : ℝ → ℝ) (hf : ∀ n : ℕ, ContDiff ℝ n f) (v : ℝ) (p : ℝ[X]) :
    jetForm f (p.comp (X+C v)) = jetForm (fun x => f x * Real.exp (v*x)) p := by
  have h : (jetForm f).comp (aeval (X+C v:ℝ[X])).toLinearMap =
      jetForm (fun x => f x * Real.exp (v*x)) := by
    apply (basisMonomials ℝ).ext;intro n
    rw [monoBasis,LinearMap.comp_apply,AlgHom.toLinearMap_apply,map_pow,aeval_X,add_pow,map_sum,jet_X,
      iteratedDeriv_fun_mul ((hf n).contDiffAt) (by fun_prop)]
    apply Finset.sum_congr rfl;intro i _
    have he : (X:ℝ[X])^i * (C v)^(n-i) * (n.choose i : ℝ[X]) =
        C ((v^(n-i))*(n.choose i:ℝ)) * X^i := by simp only [map_mul,map_pow,map_natCast];ring
    rw [he,lin_C_mul,jet_X,iteratedDeriv_exp_const_mul];simp;ring
  exact LinearMap.congr_fun h p

def char (l x : ℝ) := MassGas.Two.sinhc (l*x)/MassGas.Two.sinhc x
theorem char_smooth (l : ℝ) (n : ℕ) : ContDiff ℝ n (char l) := by
  exact ((@MassGas.Two.sinhc_smooth n).comp (contDiff_const.mul contDiff_id)).div
    (@MassGas.Two.sinhc_smooth n) (fun x => (MassGas.Two.sinhc_pos x).ne')

theorem char_zero (l : ℝ) : char l 0=1 := by simp [char,MassGas.Two.sinhc_zero]

theorem exp_double_sub (x : ℝ) : Real.exp (2*x)-1 = 2*Real.exp x*Real.sinh x := by
  rw [Real.sinh_eq,Real.exp_neg,show 2*x=x+x by ring,Real.exp_add]
  field_simp [(Real.exp_pos x).ne'] <;> ring

def flux (l x : ℝ) := if l=0 then 2*x*Real.exp x else
  (Real.exp ((1+l)*x)-Real.exp ((1-l)*x))/l

theorem char_flux (l x : ℝ) : char l x * Real.exp (2*x)-char l x=flux l x := by
  rw [← mul_sub_one,exp_double_sub]
  by_cases hx:x=0
  · subst x;by_cases h:l=0 <;> simp [flux,h]
  · by_cases h:l=0
    · subst l;simp [char,flux,MassGas.Two.sinhc_off hx,MassGas.Two.sinhc_zero]
      field_simp [Real.sinh_ne_zero.mpr hx] <;> ring
    · rw [flux,ite_eq_right h,char,MassGas.Two.sinhc_off hx,MassGas.Two.sinhc_off (mul_ne_zero h hx)]
      rw [show (1+l)*x=x+l*x by ring,show (1-l)*x=x+(-(l*x)) by ring,Real.exp_add,Real.exp_add,Real.sinh_eq (l*x)]
      field_simp [h,hx,Real.sinh_ne_zero.mpr hx] <;> ring
theorem jet_sub (f g : ℝ → ℝ) (hf : ∀ n : ℕ, ContDiff ℝ n f) (hg : ∀ n : ℕ, ContDiff ℝ n g) :
    jetForm (fun x => f x - g x)=jetForm f - jetForm g := by
  apply (basisMonomials ℝ).ext;intro n
  simp only [monoBasis,LinearMap.sub_apply,jet_X,iteratedDeriv_fun_sub (hf n).contDiffAt (hg n).contDiffAt]

theorem iter_xexp (n : ℕ) : iteratedDeriv n (fun x:ℝ => x*Real.exp x) =
    fun x => (x+n)*Real.exp x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext x
    have h := (((hasDerivAt_id x).add_const (n:ℝ)).fun_mul (Real.hasDerivAt_exp x)).deriv
    simp only [id_eq,one_mul] at h
    rw [h,Nat.cast_succ];ring

theorem flux_jets (l : ℝ) : jetForm (flux l) = boundary l := by
  apply (basisMonomials ℝ).ext;intro n
  rw [monoBasis,jet_X];by_cases h:l=0
  · subst l
    rw [show flux 0 = fun x => 2*(x*Real.exp x) by funext x;simp [flux,mul_assoc],
      iteratedDeriv_const_mul_field,iter_xexp]
    simp [boundary,derivative_X_pow,smul_eq_mul]
  · rw [show flux l = fun x => l⁻¹ * (Real.exp ((1+l)*x)-Real.exp ((1-l)*x)) by
      funext x;simp [flux,h,div_eq_mul_inv,mul_comm], iteratedDeriv_const_mul_field,
      iteratedDeriv_fun_sub (by fun_prop) (by fun_prop),iteratedDeriv_exp_const_mul,iteratedDeriv_exp_const_mul]
    simp [boundary,h,smul_eq_mul]

theorem char_delta (l : ℝ) (p : ℝ[X]) : jetForm (char l) (delta p)=boundary l p := by
  rw [delta_apply,map_sub,show (2:ℝ[X])=C (2:ℝ) by rw [map_ofNat],jet_translate (char l) (char_smooth l)]
  have h := jet_sub (fun x => char l x * Real.exp (2*x)) (char l)
    (fun n => (char_smooth l n).mul (by fun_prop)) (char_smooth l)
  have e : (fun x=>char l x*Real.exp (2*x)-char l x)=flux l := funext (char_flux l)
  rw [e,flux_jets] at h
  exact (LinearMap.congr_fun h p).symm

/-- The complete normalized sl₂ Cartan character, including the double-root λ=0.
This is not fitted to the mass integral; it follows from the trace boundary functional. -/
theorem canonical_character (l : ℝ) : jetForm (char l) = canonical l := by
  apply LinearMap.ext;intro p
  calc _ = jetForm (char l) (delta (anti p)) := by rw [delta_anti]
       _ = boundary l (anti p) := char_delta _ _
       _ = _ := rfl

theorem cyclic_character (l : ℝ) (T : TraceData S (l^2-1)) (n : ℕ) :
    T.tr (T.H^n) = iteratedDeriv n (char l) 0 := by
  have h := LinearMap.congr_fun ((cyclic_matches_canonical l T).trans (canonical_character l).symm) (X^n)
  simpa [cartan,jet_X] using h
theorem cartan_linear (T : TraceData S c) : T.tr T.H = 0 := by
  have h:=cartan_ward T (fall 0)
  rw [ward_one,show (4:ℝ[X])=C (4:ℝ) by rw [map_ofNat],lin_C_mul] at h
  have hf : fall 1=X := by simp [fall]
  rw [hf] at h
  have hg : cartan T X=T.tr T.H := by simp [cartan]
  rw [hg] at h;linarith

/-- A single normalized susceptibility determines the central parameter; higher moments
are predictions of the selected algebra, not fitted parameters. -/
theorem casimir_from_quadratic (T : TraceData S c) : c=3*T.tr (T.H^2) := by
  have h:=cartan_ward T X
  have he : wardPoly c X = C (6:ℝ)*X^2+C (4:ℝ)*X-C (2*c)*1 := by
    simp only [wardPoly,plus,minus,X_comp,map_mul,map_ofNat];ring
  rw [he,map_sub,map_add,lin_C_mul,lin_C_mul,lin_C_mul] at h
  simp [cartan,cartan_linear T,T.unit] at h
  linarith

open MassGas.Two
lemma half_char (x : ℝ) : char (1/2) x = (Real.cosh (x/2))⁻¹ := by
  by_cases hx:x=0
  · subst x;simp [char_zero]
  · have h2 : x/2≠0 := div_ne_zero hx (by norm_num)
    rw [char,show 1/2*x=x/2 by ring,sinhc_off h2,sinhc_off hx]
    have h : Real.sinh x=2*Real.sinh (x/2)*Real.cosh (x/2) := by
      convert Real.sinh_two_mul (x/2) using 1 <;> ring
    rw [h];field_simp [h2,hx,Real.sinh_ne_zero.mpr h2,(Real.cosh_pos _).ne'] <;> ring

lemma stripped_char (m : ℝ) : stripped m=char 0 (Real.pi*m) := by
  rw [stripped_eq];simp [interactingFactor,char,sinhc_zero]
lemma free_char (m : ℝ) : freeFactor m=char (1/2) (Real.pi*m) := by
  rw [half_char,freeFactor];congr 2;ring

lemma rank_two_product (m : ℝ) :
    MassGas.normPartition 1 2 m=char 0 (Real.pi*m)*char (1/2) (Real.pi*m) ∧
    MassGas.normPartition 2 2 m=char 0 (Real.pi*m)*char 0 (Real.pi*m) := by
  rw [← stripped_char,← free_char,normalized_k1,normalized_k2,stripped_eq];simp

theorem rank_two_trace (n : ℕ) : iteratedDeriv n stripped 0 =
    Real.pi^n * canonical 0 (X^n) := by
  rw [show stripped = fun m => char 0 (Real.pi*m) from funext stripped_char,
    iteratedDeriv_comp_const_mul (char_smooth 0 n)]
  simp only [mul_zero,← jet_X,canonical_character]

theorem rank_two_cyclic_trace (T : TraceData S ((0:ℝ)^2-1)) (n : ℕ) :
    iteratedDeriv n stripped 0 = Real.pi^n * T.tr (T.H^n) := by
  rw [rank_two_trace,← cyclic_matches_canonical 0 T]
  simp [cartan]

def convolved (a b : ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range (n+1), (n.choose i:ℝ)*canonical a (X^i)*canonical b (X^(n-i))

theorem product_jet (a b : ℝ) (n : ℕ) :
    iteratedDeriv n (fun m=>char a (Real.pi*m)*char b (Real.pi*m)) 0 = Real.pi^n * convolved a b n := by
  have h : (fun m=>char a (Real.pi*m)*char b (Real.pi*m)) =
    fun m => (fun x=>char a x*char b x) (Real.pi*m) := rfl
  rw [h,iteratedDeriv_comp_const_mul ((char_smooth a n).mul (char_smooth b n))]
  simp only [mul_zero,iteratedDeriv_fun_mul (char_smooth a n).contDiffAt (char_smooth b n).contDiffAt,
    ← jet_X,canonical_character,convolved]

/-- Both full rank-two theories at every order: free × λ=0 for k=1 and λ=0 × λ=0 for k=2.
Equality is for one Cartan source. It does not identify the interacting theory with a Gaussian
or establish an isomorphism of its full SCFT/topological operator algebra. -/
theorem rank_two_all_orders (n : ℕ) :
    iteratedDeriv n (MassGas.normPartition 1 2) 0=Real.pi^n * convolved 0 (1/2) n ∧
    iteratedDeriv n (MassGas.normPartition 2 2) 0=Real.pi^n * convolved 0 0 n := by
  rw [show MassGas.normPartition 1 2=(fun m=>char 0 (Real.pi*m)*char (1/2) (Real.pi*m))
    from funext fun m=>(rank_two_product m).1,
    show MassGas.normPartition 2 2=(fun m=>char 0 (Real.pi*m)*char 0 (Real.pi*m))
    from funext fun m=>(rank_two_product m).2]
  exact ⟨product_jet _ _ _,product_jet _ _ _⟩

end
end AdS4CFT3.MesonTraceAlgebra
#print axioms AdS4CFT3.MesonTraceAlgebra.cyclic_matches_canonical
#print axioms AdS4CFT3.MesonTraceAlgebra.rank_two_all_orders

