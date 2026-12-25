import AdS4CFT3.MesonExtremalOPE

/-! # Exact coherent SU(2) flavor polarization of the protected A₁ tower
The spinors here are auxiliary flavor variables, not spacetime points. Noncommutative
operators, actually ordered products, cyclic trace and the full unequal-spin selection
rule are tracked rather than inferred by commuting polarization. -/
namespace AdS4CFT3.MesonPolarization
noncomputable section
open MesonShiftTrace MesonTraceAlgebra MesonPBW MesonReduction MesonExtremalOPE Letter
open scoped BigOperators

section Abstract
variable {A : Type*} [Ring A] [Algebra ℝ A] {l : ℝ} (T : TraceData A (l^2-1))

def shear (s : ℝ) : Letter → A
  | .h => T.H+(2*s) • T.F
  | .e => T.E-s • T.H - s^2 • T.F
  | .f => T.F

def flip : Letter→A
  | .h => -T.H | .e => -T.F | .f => -T.E

theorem normal_EH : T.E*T.H=T.H*T.E-(2:ℝ) • T.E := by
  rw [T.hE,Algebra.smul_def,map_ofNat];noncomm_ring
theorem normal_HF : T.H*T.F=T.F*T.H-(2:ℝ) • T.F := by
  rw [T.hF,Algebra.smul_def,map_ofNat];noncomm_ring
theorem normal_EF : T.E*T.F=T.F*T.E+T.H := by rw [eq_add_of_sub_eq T.eF,add_comm]

local macro "expandShear" : tactic => `(tactic|
  simp only [shear,flip,pow_two,add_mul,mul_add,sub_mul,mul_sub,
    neg_mul,mul_neg,smul_mul_assoc,mul_smul_comm,smul_smul,
    mul_two,two_mul,normal_EH,normal_HF,normal_EF,smul_add,smul_sub,
    smul_neg,smul_smul,neg_sub,neg_neg] <;> module)

theorem shear_rel (s : ℝ) : Relations l (shear T s) := by
  constructor
  · expandShear
  · expandShear
  · expandShear
  · rw [←T.casimir]
    have four (x : A) : 4*x=(4:ℝ) • x := by rw [Algebra.smul_def,map_ofNat]
    simp only [four];expandShear

theorem flip_rel : Relations l (flip T) := by
  constructor
  · expandShear
  · expandShear
  · expandShear
  · rw [←T.casimir]
    have four (x : A) : 4*x=(4:ℝ) • x := by rw [Algebra.smul_def,map_ofNat]
    simp only [four];expandShear
end Abstract

def shearEnd (l s : ℝ) : physical l →ₐ[ℝ] physical l :=
  (universal_property (shear_rel (model l) s)).exists.choose
def flipEnd (l : ℝ) : physical l →ₐ[ℝ] physical l :=
  (universal_property (flip_rel (model l))).exists.choose

theorem shear_gen (l s : ℝ) (a : Letter) :
    shearEnd l s (physicalGen l a)=shear (model l) s a :=
  (universal_property (shear_rel (model l) s)).exists.choose_spec _
theorem flip_gen (l : ℝ) (a : Letter) :
    flipEnd l (physicalGen l a)=flip (model l) a :=
  (universal_property (flip_rel (model l))).exists.choose_spec _

/-- Uniqueness of the normalized cyclic trace makes every unital algebra endomorphism
trace-preserving; in particular shear and Weyl reflection need no extra Ward assumptions. -/
theorem end_trace (l : ℝ) (F : physical l →ₐ[ℝ] physical l) (x : physical l) :
    tr l (F x)=tr l x := by
  let σ : physical l →ₗ[ℝ] ℝ := (tr l).comp F.toLinearMap
  have hi : IsTrace σ := by
    constructor
    · change tr l (F 1)=1;rw [map_one,(model l).unit]
    · intro a b;change tr l (F (a*b))=tr l (F (b*a))
      rw [map_mul F,map_mul F,(model l).cyclic]
  exact LinearMap.congr_fun (unique_model_trace σ hi) x

abbrev Spinor := ℝ×ℝ
def form {A : Type*} [Sub A] [SMul ℝ A] (g : Letter→A) (p : Spinor) : A :=
  p.1^2 • g e - (p.1*p.2) • g h - p.2^2 • g f

def wave (l : ℝ) (p : Spinor) : physical l := form (physicalGen l) p
def top (l : ℝ) (j : ℕ) (p : Spinor) := (wave l p)^j
def ordered (l : ℝ) (ps : List Spinor) := (ps.map (wave l)).prod
def lowerCoeff (ps : List Spinor) := (ps.map (fun p => -p.2^2)).prod

def skew (p q : Spinor) : ℝ := p.1*q.2-p.2*q.1
def move (s : ℝ) (p : Spinor) : Spinor := (p.1,p.2+s*p.1)
def turn (p : Spinor) : Spinor := (-p.2,p.1)

lemma form_map {A B : Type*} [Ring A] [Ring B] [Algebra ℝ A] [Algebra ℝ B]
    (F : A →ₐ[ℝ] B) (g : Letter→A) (p : Spinor) :
    F (form g p)=form (fun i=>F (g i)) p := by simp [form]
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
lemma map_sub_ph (l : ℝ) (F : physical l →ₐ[ℝ] physical l) (a b : physical l) :
    F (a-b)=F a-F b := by
  have hh : F (a-b)+F b=F a := (F.map_add (a-b) b).symm.trans (congrArg F (sub_add_cancel a b))
  exact eq_sub_of_add_eq (a:=F (a-b)) (b:=F a) (c:=F b) hh

lemma map_form_ph (l : ℝ) (F : physical l →ₐ[ℝ] physical l) (p : Spinor) :
    F (form (physicalGen l) p)=form (fun i=>F (physicalGen l i)) p := by
  simp only [form,map_sub_ph,map_smul F]

theorem move_wave (l s : ℝ) (p : Spinor) :
    shearEnd l s (wave l p)=wave l (move s p) := by
  calc _=form (fun i=>shearEnd l s (physicalGen l i)) p := map_form_ph l (shearEnd l s) p
       _=_ := by
         simp only [shear_gen,form,shear,move,wave,smul_sub,smul_add,smul_smul]
         change _=p.1^2 • (model l).E-(p.1*(p.2+s*p.1)) • (model l).H-(p.2+s*p.1)^2 • (model l).F
         module

theorem turn_wave (l : ℝ) (p : Spinor) : flipEnd l (wave l p)=wave l (turn p) := by
  calc _=form (fun i=>flipEnd l (physicalGen l i)) p := map_form_ph l (flipEnd l) p
       _=_ := by
         simp only [flip_gen,form,flip,turn,wave,smul_neg]
         change _=(-p.2)^2 • (model l).E-(-p.2*p.1) • (model l).H-p.1^2 • (model l).F
         module

lemma form_axis {A : Type*} [AddCommGroup A] [Module ℝ A] (g : Letter→A) (x : ℝ) : form g (x,0)=x^2 • g e := by simp [form]
theorem wave_axis (l x : ℝ) : wave l (x,0)=x^2 • EO l := form_axis (physicalGen l) x

def Grade (l : ℝ) (u : physical l) (d : ℤ) := ∃ p : Polynomial ℝ,u.val=term d p
def deg : Letter→ℤ | .h => 0 | .e => -1 | .f => 1
theorem grade_gen (l : ℝ) (i : Letter) : Grade l (physicalGen l i) (deg i) := by
  cases i <;> exact ⟨_,rfl⟩

theorem grade_mul {l : ℝ} {u v : physical l} {d j : ℤ} (hu : Grade l u d) (hv : Grade l v j) :
    Grade l (u*v) (d+j) := by
  obtain ⟨p,hp⟩:=hu;obtain ⟨q,hq⟩:=hv
  exact ⟨_,by change u.val*v.val=_;rw [hp,hq,term_mul]⟩

theorem grade_vanish {l : ℝ} {u : physical l} {d : ℤ} (hu : Grade l u d) (hd : d≠0) :
    tr l u=0 := by
  obtain ⟨p,hp⟩:=hu;change obs l u.val=0;rw [hp,term_trace,if_neg hd]

theorem expand_tr {A : Type*} [Ring A] [Algebra ℝ A] (g : Letter→A) (τ : A →ₗ[ℝ] ℝ)
    (u v : A) (p : Spinor) : τ (u*(form g p*v))=
      p.1^2*τ ((u*g e)*v)-(p.1*p.2)*τ ((u*g h)*v)-p.2^2*τ ((u*g f)*v) := by
  simp only [form,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,map_sub,map_smul,smul_eq_mul,mul_assoc]

lemma tr_cons (l : ℝ) (a : physical l) (p : Spinor) (ps : List Spinor) :
    tr l (a*ordered l (p::ps))=
    p.1^2*tr l ((a*physicalGen l e)*ordered l ps)-
    (p.1*p.2)*tr l ((a*physicalGen l h)*ordered l ps)-
    p.2^2*tr l ((a*physicalGen l f)*ordered l ps) := expand_tr _ _ _ _ _

theorem negative_tail {l : ℝ} (ps : List Spinor) {u : physical l} {d : ℤ}
    (hu : Grade l u d) (hd : d+(ps.length:ℤ)<0) : tr l (u*ordered l ps)=0 := by
  induction ps generalizing u d with
  | nil =>
    change tr l (u*1)=0;rw [mul_one]
    exact grade_vanish hu (by simp at hd;omega)
  | cons p ps ih =>
    simp only [List.length_cons,Nat.cast_succ] at hd
    rw [tr_cons,ih (grade_mul hu (grade_gen l e)) (by change d+(-1)+_ < 0;omega),
      ih (grade_mul hu (grade_gen l h)) (by change d+0+_ < 0;omega),
      ih (grade_mul hu (grade_gen l f)) (by change d+1+_ < 0;omega)];ring

/-- At the triangular edge only the lowering component of *each* distinct spinor can survive. -/
theorem extremal_tail {l : ℝ} (ps : List Spinor) {u : physical l} {d : ℤ}
    (hu : Grade l u d) (hd : d+(ps.length:ℤ)=0) :
    tr l (u*ordered l ps)=lowerCoeff ps * tr l (u*FO l^ps.length) := by
  induction ps generalizing u d with
  | nil => simp [ordered,lowerCoeff]
  | cons p ps ih =>
    simp only [List.length_cons,Nat.cast_succ] at hd
    rw [tr_cons,negative_tail ps (grade_mul hu (grade_gen l e)) (by change d+(-1)+_ < 0;omega),
      negative_tail ps (grade_mul hu (grade_gen l h)) (by change d+0+_ < 0;omega),
      ih (grade_mul hu (grade_gen l f)) (by change d+1+_ = 0;omega)]
    simp only [lowerCoeff,List.map_cons,List.prod_cons,List.length_cons,pow_succ' (FO l),mul_assoc]
    rw [show FO l=physicalGen l f from rfl];ring

theorem e_grade (l : ℝ) (j : ℕ) : Grade l (EO l^j) (-(j:ℤ)) := ⟨1,pow_E j⟩


def detProd (p : Spinor) (ps : List Spinor) := (ps.map (fun q=>(skew p q)^2)).prod
def corr (l : ℝ) (j : ℕ) (p : Spinor) (ps : List Spinor) := tr l (top l j p*ordered l ps)

lemma skew_move (s : ℝ) (p q : Spinor) : skew (move s p) (move s q)=skew p q := by
  unfold skew move;simp;ring
lemma skew_turn (p q : Spinor) : skew (turn p) (turn q)=skew p q := by unfold skew turn;simp;ring

lemma det_move (s : ℝ) (p : Spinor) (ps : List Spinor) :
    detProd (move s p) (ps.map (move s))=detProd p ps := by
  simp only [detProd,List.map_map,Function.comp_def,skew_move]

lemma det_turn (p : Spinor) (ps : List Spinor) :
    detProd (turn p) (ps.map turn)=detProd p ps := by
  simp only [detProd,List.map_map,Function.comp_def,skew_turn]

lemma corr_move (l s : ℝ) (j : ℕ) (p : Spinor) (ps : List Spinor) :
    corr l j p ps=corr l j (move s p) (ps.map (move s)) := by
  unfold corr;rw [←end_trace l (shearEnd l s),map_mul (shearEnd l s)]
  simp only [top,ordered,map_pow (shearEnd l s),map_list_prod (shearEnd l s),List.map_map,
    Function.comp_def,move_wave]
lemma corr_turn (l : ℝ) (j : ℕ) (p : Spinor) (ps : List Spinor) :
    corr l j p ps=corr l j (turn p) (ps.map turn) := by
  unfold corr;rw [←end_trace l (flipEnd l),map_mul (flipEnd l)]
  simp only [top,ordered,map_pow (flipEnd l),map_list_prod (flipEnd l),List.map_map,
    Function.comp_def,turn_wave]

lemma axis_det (x : ℝ) (ps : List Spinor) :
    (x^2)^ps.length * lowerCoeff ps = (-1:ℝ)^ps.length * detProd (x,0) ps := by
  induction ps with
  | nil => simp [lowerCoeff,detProd]
  | cons p ps ih =>
    change (x^2)^(ps.length+1)*(-p.2^2*lowerCoeff ps)=(-1:ℝ)^(ps.length+1)*
      ((skew (x,0) p)^2*detProd (x,0) ps)
    rw [pow_succ,pow_succ];simp only [skew,zero_mul,sub_zero]
    linear_combination -x^2*p.2^2*ih

theorem axis_kernel (l x : ℝ) (j : ℕ) (ps : List Spinor) (hj : ps.length≤j) :
    corr l j (x,0) ps=if j=ps.length then N l j*detProd (x,0) ps else 0 := by
  unfold corr top;rw [wave_axis,smul_pow,smul_mul_assoc,tr_scalar]
  by_cases h : j=ps.length
  · subst j;rw [if_pos rfl,extremal_tail ps (e_grade l _) (by omega)]
    change (x^2)^ps.length*(lowerCoeff ps*B l ps.length)=N l ps.length*detProd (x,0) ps
    rw [←mul_assoc,axis_det];unfold N;ring
  · rw [if_neg h,negative_tail ps (e_grade l _) (by omega),mul_zero]

/-- Simultaneously all independent real spinor polarizations of any extremal number of
ordered lowest-spin factors. If the first spin exceeds the sum of the others, the
correlator is zero. No affine spinor coordinate or nonzero component is excluded. -/
theorem extreme_kernel (l : ℝ) (j : ℕ) (p : Spinor) (ps : List Spinor) (hj : ps.length≤j) :
    corr l j p ps=if j=ps.length then N l j*detProd p ps else 0 := by
  by_cases hp : p.1=0
  · have hu : turn p=(-p.2,0) := Prod.ext rfl hp
    rw [corr_turn,←det_turn p ps,hu,axis_kernel _ _ _ _ (by simpa using hj),List.length_map]
  · let s:= -p.2/p.1
    have hu : move s p=(p.1,0) := by refine Prod.ext (by rfl) ?_;change p.2+(-p.2/p.1)*p.1=0;field_simp <;> ring
    rw [corr_move l s,←det_move s p ps,hu,axis_kernel _ _ _ _ (by simpa using hj),List.length_map]


lemma repeat_ordered (l : ℝ) (k : ℕ) (p : Spinor) :
    ordered l (List.replicate k p)=top l k p := by simp [ordered,top]
lemma repeat_det (p q : Spinor) (k : ℕ) : detProd p (List.replicate k q)=(skew p q)^(2*k) := by
  simp [detProd,pow_mul]

/-- Full ordered two-point in arbitrary, independently polarized SU(2) flavor directions.
Real spinor polarizations determine all components, including the orthogonality of different spins. -/
theorem polarized_two (l : ℝ) (j k : ℕ) (p q : Spinor) :
    tr l (top l j p*top l k q)=if j=k then N l j*(skew p q)^(2*j) else 0 := by
  have hl (a b : ℕ) (x y : Spinor) (h : b≤a) :
      tr l (top l a x*top l b y)=if a=b then N l a*(skew x y)^(2*b) else 0 := by
    have r:=extreme_kernel l a x (List.replicate b y) (by simpa using h)
    simpa only [corr,repeat_ordered,repeat_det,List.length_replicate] using r
  by_cases h : j=k
  · subst k;simpa using hl j j p q le_rfl
  · rw [if_neg h];by_cases hk:k≤j
    · simpa [h] using hl j k p q hk
    · rw [(model l).cyclic];simpa [Ne.symm h] using hl k j q p (by omega)

theorem polarized_extremal_three (l : ℝ) (a b : ℕ) (p q t : Spinor) :
    tr l (top l a p*top l b q*top l (a+b) t)=
      N l (a+b)*(skew t p)^(2*a)*(skew t q)^(2*b) := by
  have h:=extreme_kernel l (a+b) t (List.replicate a p++List.replicate b q) (by simp)
  have od (u v : List Spinor) : ordered l (u++v)=ordered l u*ordered l v := by simp [ordered]
  have dt (u v : List Spinor) : detProd t (u++v)=detProd t u*detProd t v := by simp [detProd]
  rw [(model l).cyclic];simpa only [corr,od,dt,repeat_ordered,repeat_det,List.length_append,
    List.length_replicate,if_true,mul_assoc] using h


section ScalarExtension
open scoped TensorProduct
variable {A : Type*} [Ring A] [Algebra ℝ A]
variable (K : Type*) [CommRing K] [Algebra ℝ K]

/-- Universal ordered multilinear evaluation: complex coefficients multiply the actual
traces of ordered real-generator words, never traces of a symmetrized power. -/
def slots (τ : A →ₗ[ℝ] ℝ) (g : Letter→A) : List (K×K) → A → K
  | [],u => algebraMap ℝ K (τ u)
  | p::ps,u => p.1^2*slots τ g ps (u*g e) - p.1*p.2*slots τ g ps (u*g h) -
      p.2^2*slots τ g ps (u*g f)

lemma real_slots (τ : A →ₗ[ℝ] ℝ) (g : Letter→A) (ps : List (ℝ×ℝ)) (u : A) :
    slots ℝ τ g ps u=τ (u*(ps.map (form g)).prod) := by
  induction ps generalizing u with
  | nil => simp [slots]
  | cons p ps ih =>
    simp only [slots,ih,List.map_cons,List.prod_cons,expand_tr]

variable {L : Type*} [CommRing L] [Algebra ℝ L]
def mapPair {K L : Type*} (F : K→L) (p : K×K) : L×L := (F p.1,F p.2)

theorem slots_natural (F : K →ₐ[ℝ] L) (τ : A →ₗ[ℝ] ℝ) (g : Letter→A) (ps : List (K×K)) (u : A) :
    F (slots K τ g ps u)=slots L τ g (ps.map (mapPair F)) u := by
  induction ps generalizing u with
  | nil => simp [slots]
  | cons p ps ih => simp only [slots,map_sub,map_mul,map_pow,ih,List.map_cons,mapPair]

/-- The multilinear formula is the trace of actual products in the scalar-extended
associative operator algebra (for K=ℂ: the full complexified flavor polarizations). -/
def scalarTrace (τ : A→ₗ[ℝ] ℝ) : K ⊗[ℝ] A →ₗ[ℝ] K :=
  (TensorProduct.rid ℝ K).toLinearMap.comp (TensorProduct.map (LinearMap.id : K →ₗ[ℝ] K) τ)

theorem scalarTrace_pure (τ : A→ₗ[ℝ] ℝ) (z : K) (a : A) :
    scalarTrace K τ (z ⊗ₜ[ℝ] a)=z*algebraMap ℝ K (τ a) := by
  simp [scalarTrace,TensorProduct.rid_tmul,Algebra.smul_def,mul_comm]

theorem scalarTrace_mul (τ : A→ₗ[ℝ] ℝ) (z : K) (w : K ⊗[ℝ] A) :
    scalarTrace K τ ((z ⊗ₜ[ℝ] (1:A)) * w)=z*scalarTrace K τ w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul c a => rw [Algebra.TensorProduct.tmul_mul_tmul,one_mul,scalarTrace_pure,scalarTrace_pure,mul_assoc]
  | add x y hx hy => simp only [mul_add,map_add,hx,hy]

def tensorWave (g : Letter→A) (p : K×K) : K ⊗[ℝ] A :=
  ((p.1^2) ⊗ₜ[ℝ] g e) - ((p.1*p.2) ⊗ₜ[ℝ] g h) - ((p.2^2) ⊗ₜ[ℝ] g f)

theorem slots_tensor (τ : A→ₗ[ℝ] ℝ) (g : Letter→A) (ps : List (K×K)) (u : A) :
    scalarTrace K τ (((1:K) ⊗ₜ[ℝ] u)*(ps.map (tensorWave K g)).prod)=slots K τ g ps u := by
  induction ps generalizing u with
  | nil => simp [slots,scalarTrace_pure]
  | cons p ps ih =>
    let v := (ps.map (tensorWave K g)).prod
    have he (c : K) (w : A) : ((1:K) ⊗ₜ[ℝ] u)*((c ⊗ₜ[ℝ] w)*v)=
        (c ⊗ₜ[ℝ] (1:A))*(((1:K) ⊗ₜ[ℝ] (u*w))*v) := by
      simp only [←mul_assoc,Algebra.TensorProduct.tmul_mul_tmul,one_mul,mul_one]
    change scalarTrace K τ ((1 ⊗ₜ[ℝ] u)*(tensorWave K g p*v))=_
    simp only [tensorWave,sub_mul,mul_sub,map_sub,he,scalarTrace_mul]
    simp only [v,ih,slots]
end ScalarExtension


section UniversalPolynomial
variable {ι : Type*} (K : Type*) [CommRing K] [Algebra ℝ K]

def detK (p q : K×K) := p.1*q.2-p.2*q.1

def leftPoly (l : ℝ) (j : ℕ) (i : ι) (is : List ι) (z : ι→K×K) :=
  slots K (tr l) (physicalGen l) ((List.replicate j i++is).map z) 1
def rightPoly (l : ℝ) (j : ℕ) (i : ι) (is : List ι) (z : ι→K×K) :=
  if j=is.length then algebraMap ℝ K (N l j)*(is.map (fun a=>(detK K (z i) (z a))^2)).prod else 0

lemma left_natural {L : Type*} [CommRing L] [Algebra ℝ L] (F : K→ₐ[ℝ] L)
    (l : ℝ) (j : ℕ) (i : ι) (is : List ι) (z : ι→K×K) :
    F (leftPoly K l j i is z)=leftPoly L l j i is (fun t=>mapPair F (z t)) := by
  rw [leftPoly,slots_natural K F,List.map_map];rfl

lemma right_natural {L : Type*} [CommRing L] [Algebra ℝ L] (F : K→ₐ[ℝ] L)
    (l : ℝ) (j : ℕ) (i : ι) (is : List ι) (z : ι→K×K) :
    F (rightPoly K l j i is z)=rightPoly L l j i is (fun t=>mapPair F (z t)) := by
  by_cases h : j=is.length <;> simp only [rightPoly,h,if_true,if_false,map_zero,
    map_mul,map_list_prod,List.map_map,Function.comp_def,AlgHom.commutes,detK,mapPair,map_sub,map_pow]

lemma real_identity (l : ℝ) (j : ℕ) (i : ι) (is : List ι) (z : ι→ℝ×ℝ) (h : is.length≤j) :
    leftPoly ℝ l j i is z=rightPoly ℝ l j i is z := by
  have q:=extreme_kernel l j (z i) (is.map z) (by simpa using h)
  simp only [leftPoly,real_slots,one_mul,List.map_append,List.map_replicate,List.prod_append,
    List.prod_replicate,rightPoly,Algebra.algebraMap_self_apply]
  simpa only [corr,top,ordered,wave,detProd,List.map_map,Function.comp_def,skew,detK,List.length_map] using q

abbrev Vars (ι : Type*) := MvPolynomial (ι×Bool) ℝ
def universalSpin (i : ι) : Vars ι × Vars ι := (MvPolynomial.X (i,false),MvPolynomial.X (i,true))

theorem polynomial_identity (l : ℝ) (j : ℕ) (i : ι) (is : List ι) (h : is.length≤j) :
    leftPoly (Vars ι) l j i is universalSpin=rightPoly (Vars ι) l j i is universalSpin := by
  apply MvPolynomial.funext;intro v
  let ev : Vars ι→ₐ[ℝ] ℝ:=MvPolynomial.aeval v
  change ev _=ev _
  rw [left_natural (Vars ι) ev,right_natural (Vars ι) ev];exact real_identity _ _ _ _ _ h

/-- A polynomial identity first checked in real directions extends to every commutative real
algebra, including complex spinors. Scalar extension is natural for ordered multilinear traces. -/
theorem scalar_identity (l : ℝ) (j : ℕ) (i : ι) (is : List ι) (z : ι→K×K) (h : is.length≤j) :
    leftPoly K l j i is z=rightPoly K l j i is z := by
  let ev : Vars ι→ₐ[ℝ] K := MvPolynomial.aeval (fun t => if t.2 then (z t.1).2 else (z t.1).1)
  have hz : (fun t : ι=>mapPair ev (universalSpin t))=z := by
    funext t;apply Prod.ext <;> simp [mapPair,ev,universalSpin]
  have q:=congrArg ev (polynomial_identity l j i is h)
  rw [left_natural (Vars ι) ev,right_natural (Vars ι) ev,hz] at q;exact q
end UniversalPolynomial


section ComplexFlavor
open scoped TensorProduct
variable {A : Type*} [Ring A] [Algebra ℝ A] (K : Type*) [CommRing K] [Algebra ℝ K]

theorem scalarTrace_cyclic (τ : A→ₗ[ℝ] ℝ) (ht : ∀ a b,τ (a*b)=τ (b*a))
    (u v : K ⊗[ℝ] A) : scalarTrace K τ (u*v)=scalarTrace K τ (v*u) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul c a =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul d b =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul,scalarTrace_pure]
      rw [ht a b,mul_comm c d]
    | add x y hx hy => simp only [mul_add,add_mul,map_add,hx,hy]
  | add x y hx hy => simp only [mul_add,add_mul,map_add,hx,hy]

abbrev cWave (l : ℝ) (p : ℂ × ℂ) := tensorWave ℂ (physicalGen l) p
abbrev cTrace (l : ℝ) := scalarTrace (A:=physical l) ℂ (tr l)

theorem cTrace_cyclic_aux {c : ℝ} (T : TraceData A c) (u v : ℂ ⊗[ℝ] A) :
    scalarTrace ℂ T.tr (u*v)=scalarTrace ℂ T.tr (v*u) :=
  scalarTrace_cyclic ℂ T.tr T.cyclic u v

abbrev cTrace_cyclic (l : ℝ) := cTrace_cyclic_aux (model l)

theorem complex_extreme (l : ℝ) (j : ℕ) (p : ℂ × ℂ) (ps : List (ℂ × ℂ)) (h : ps.length≤j) :
    cTrace l ((cWave l p)^j*(ps.map (cWave l)).prod)=
    if j=ps.length then (N l j:ℂ)*(ps.map (fun q=>(detK ℂ p q)^2)).prod else 0 := by
  have q:=scalar_identity ℂ l j p ps id h
  have t:=slots_tensor (A:=physical l) ℂ (tr l) (physicalGen l) (List.replicate j p++ps) 1
  have h1 : ((1:ℂ) ⊗ₜ[ℝ] (1:physical l))=1 := rfl
  simp only [h1,one_mul,List.map_append,List.map_replicate,List.prod_append,List.prod_replicate] at t
  simp only [leftPoly,rightPoly,List.map_id,id_eq] at q
  exact t.trans q

theorem complex_polarized_two (l : ℝ) (j k : ℕ) (p q : ℂ × ℂ) :
    cTrace l ((cWave l p)^j*(cWave l q)^k)=
      if j=k then (N l j:ℂ)*(detK ℂ p q)^(2*j) else 0 := by
  have hl (a b : ℕ) (x y : ℂ × ℂ) (h : b≤a) :
      cTrace l ((cWave l x)^a*(cWave l y)^b)=
      if a=b then (N l a:ℂ)*(detK ℂ x y)^(2*b) else 0 := by
    have r:=complex_extreme l a x (List.replicate b y) (by simpa using h)
    simpa only [List.map_replicate,List.prod_replicate,List.length_replicate,pow_mul] using r
  by_cases h : j=k
  · subst k;simpa using hl j j p q le_rfl
  · rw [if_neg h];by_cases hk:k≤j
    · simpa [h] using hl j k p q hk
    · rw [cTrace_cyclic];simpa [Ne.symm h] using hl k j q p (by omega)

theorem complex_polarized_extremal_three (l : ℝ) (a b : ℕ) (p q t : ℂ × ℂ) :
    cTrace l ((cWave l p)^a*(cWave l q)^b*(cWave l t)^(a+b))=
    (N l (a+b):ℂ)*(detK ℂ t p)^(2*a)*(detK ℂ t q)^(2*b) := by
  have h:=complex_extreme l (a+b) t (List.replicate a p++List.replicate b q) (by simp)
  rw [cTrace_cyclic];simpa only [List.map_append,List.map_replicate,List.prod_append,List.prod_replicate,
    List.length_append,List.length_replicate,if_true,mul_assoc,pow_mul] using h

/-- The spinor contractions are invariant under the complexified flavor group SL₂(ℂ),
hence also under its compact SU(2) real form. -/
theorem det_flavor (a b c d : ℂ) (h : a*d-b*c=1) (p q : ℂ × ℂ) :
    detK ℂ (a*p.1+b*p.2,c*p.1+d*p.2) (a*q.1+b*q.2,c*q.1+d*q.2)=detK ℂ p q := by
  simp only [detK];linear_combination (p.1*q.2-p.2*q.1)*h
end ComplexFlavor

#print axioms complex_polarized_two
#print axioms complex_polarized_extremal_three
#print axioms det_flavor
end
end AdS4CFT3.MesonPolarization

