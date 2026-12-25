import AdS4CFT3.MesonPolarization

/-! # All three-point SU(2) flavor tensors in the quantized A₁ sector
An exact finite word formula supplies the coefficient in every algebraically allowed channel,
without replacing ordered products by commuting classical symbols. The spin labels here are
SU(2) flavor spins, not spacetime spin or gauge rank. -/
namespace AdS4CFT3.MesonThreePoint
noncomputable section
open MesonShiftTrace MesonTraceAlgebra MesonPBW MesonReduction MesonExtremalOPE MesonPolarization Letter
open scoped BigOperators

/-- Finite sum over all words of precisely n letters. -/
def wordSum : ℕ → (List Letter → ℝ) → ℝ
  | 0,F => F []
  | n+1,F => wordSum n (fun w=>F (e::w)) + wordSum n (fun w=>F (h::w)) +
      wordSum n (fun w=>F (f::w))

lemma wordSum_congr (n : ℕ) (F G : List Letter → ℝ)
    (h : ∀ w,w.length=n → F w=G w) : wordSum n F=wordSum n G := by
  induction n generalizing F G with
  | zero => exact h [] rfl
  | succ n ih =>
    unfold wordSum;congr 1
    · congr 1
      · exact ih _ _ (fun w hw=>h _ (by simpa using hw))
      · exact ih _ _ (fun w hw=>h _ (by simpa using hw))
    · exact ih _ _ (fun w hw=>h _ (by simpa using hw))

lemma wordSum_smul (n : ℕ) (c : ℝ) (F : List Letter→ℝ) :
    wordSum n (fun w=>c*F w)=c*wordSum n F := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    simp only [wordSum,ih,mul_add]

def amplitude (p : Spinor) : Letter→ℝ
  | .e => p.1^2 | .h => -(p.1*p.2) | .f => -p.2^2
def weight (p : Spinor) (w : List Letter) := (w.map (amplitude p)).prod
def op (l : ℝ) (w : List Letter) := (w.map (physicalGen l)).prod
def packet (l : ℝ) (u v : physical l) (w : List Letter) := tr l (u*(op l w*v))

lemma packet_cons (l : ℝ) (u v : physical l) (i : Letter) (w : List Letter) :
    packet l u v (i::w)=packet l (u*physicalGen l i) v w := by simp [packet,op,mul_assoc]
lemma weight_cons (p : Spinor) (i : Letter) (w : List Letter) :
    weight p (i::w)=amplitude p i*weight p w := rfl

lemma word_expansion (l : ℝ) (p : Spinor) (b : ℕ) (u v : physical l) :
    tr l (u*(top l b p*v))=wordSum b (fun w=>weight p w*packet l u v w) := by
  induction b generalizing u with
  | zero => simp [top,wordSum,weight,packet,op]
  | succ b ih =>
    have step := expand_tr (physicalGen l) (tr l) u (top l b p*v) p
    change tr l (u*((wave l p)^(b+1)*v))=_
    rw [pow_succ',mul_assoc]
    change tr l (u*(form (physicalGen l) p*(top l b p*v)))=_
    rw [step];simp only [wordSum,weight_cons,packet_cons,mul_assoc,wordSum_smul,amplitude,←ih];ring

def xcount : Letter→ℕ | .e=>2 | .h=>1 | .f=>0
def ycount : Letter→ℕ | .e=>0 | .h=>1 | .f=>2
def xp (w : List Letter) := (w.map xcount).sum
def yp (w : List Letter) := (w.map ycount).sum
def degree (w : List Letter) := (w.map deg).sum

lemma weight_coordinates (x y : ℝ) (w : List Letter) :
    weight (x,y) w=x^(xp w)*y^(yp w)*weight (1,1) w := by
  induction w with
  | nil => simp [weight,xp,yp]
  | cons i w ih =>
    cases i <;> simp only [weight_cons,amplitude,xp,yp,List.map_cons,List.sum_cons,
      xcount,ycount,pow_add,one_pow,zero_add,one_mul,one_ne_zero] at * <;> rw [ih] <;> ring

lemma counts (w : List Letter) : (xp w:ℤ)+degree w=w.length ∧ (yp w:ℤ)-degree w=w.length := by
  induction w with
  | nil => simp [xp,yp,degree]
  | cons i w ih =>
    cases i <;> simp only [xp,yp,degree,List.map_cons,List.sum_cons,List.length_cons,
      xcount,ycount,deg,Nat.cast_add,Nat.cast_succ,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero] at * <;> omega

lemma op_grade (l : ℝ) (w : List Letter) : Grade l (op l w) (degree w) := by
  induction w with
  | nil => exact ⟨1,unit_term⟩
  | cons i w ih => exact grade_mul (grade_gen l i) ih

lemma packet_off {l : ℝ} {u v : physical l} {du dv : ℤ} (hu : Grade l u du)
    (hv : Grade l v dv) (w : List Letter) (hw : du+(degree w+dv)≠0) : packet l u v w=0 :=
  grade_vanish (grade_mul hu (grade_mul (op_grade l w) hv)) hw

/-- An initial and final weight force both exponents of the middle spinor. -/
theorem diagonal_block {l : ℝ} {u v : physical l} {du dv : ℤ} (hu : Grade l u du)
    (hv : Grade l v dv) (x y : ℝ) (b : ℕ) :
    tr l (u*(top l b (x,y)*v))=
    x^((b:ℤ)+du+dv).toNat*y^((b:ℤ)-du-dv).toNat*tr l (u*(top l b (1,1)*v)) := by
  rw [word_expansion,word_expansion,←wordSum_smul]
  apply wordSum_congr;intro w hw
  by_cases h : du+(degree w+dv)=0
  · obtain ⟨hx,hy⟩:=counts w
    have Hx : xp w=((b:ℤ)+du+dv).toNat := by omega
    have Hy : yp w=((b:ℤ)-du-dv).toNat := by omega
    rw [weight_coordinates,Hx,Hy];ring
  · rw [packet_off hu hv w h];ring


def Tri (a b c : ℕ) : Prop := a≤b+c ∧ b≤a+c ∧ c≤a+b

def three (l : ℝ) (a b c : ℕ) (p q t : Spinor) :=
  tr l (top l a p*(top l b q*top l c t))
def coeff (l : ℝ) (a b c : ℕ) := three l a b c (1,0) (1,1) (0,1)
def shape (K : Type*) [CommRing K] (a b c : ℕ) (p q t : K×K) :=
  (detK K p q)^(a+b-c)*(detK K q t)^(b+c-a)*(detK K p t)^(a+c-b)

lemma f_grade (l : ℝ) (j : ℕ) : Grade l (FO l^j) (j:ℤ) := by
  induction j with
  | zero => exact ⟨1,unit_term⟩
  | succ j ih =>
    rw [pow_succ,Nat.cast_succ];exact grade_mul ih (grade_gen l f)

lemma form_vertical {A : Type*} [AddCommGroup A] [Module ℝ A] (g : Letter→A) (y : ℝ) :
    form g (0,y)=(-y^2) • g f := by simp [form]

lemma top_axes (l : ℝ) (a c : ℕ) (x y : ℝ) :
    top l a (x,0)=(x^2)^a • EO l^a ∧ top l c (0,y)=(-y^2)^c • FO l^c := by
  have hy : wave l (0,y)=(-y^2) • FO l := by
    change form (physicalGen l) (0,y)=_ • physicalGen l f
    exact form_vertical (A:=physical l) (physicalGen l) y
  constructor
  · rw [top,wave_axis,smul_pow]
  · rw [top,hy,smul_pow]

lemma axis_raw (l x y : ℝ) (a b c : ℕ) (q : Spinor) :
    three l a b c (x,0) q (0,y)=
      (x^2)^a * (-y^2)^c * tr l (EO l^a*(top l b q*FO l^c)) := by
  obtain ⟨hx,hy⟩:=top_axes l a c x y
  rw [three,hx,hy,mul_smul_comm,smul_mul_assoc,mul_smul_comm,tr_scalar,tr_scalar];ring

lemma axis_factor (l x y : ℝ) (a b c : ℕ) (q : Spinor) :
    three l a b c (x,0) q (0,y)=
      coeff l a b c*x^(2*a)*y^(2*c)*q.1^(b+c-a)*q.2^(a+b-c) := by
  rw [axis_raw,coeff,axis_raw]
  have h:=diagonal_block (e_grade l a) (f_grade l c) q.1 q.2 b
  have hx : ((b:ℤ)+ -(a:ℤ)+c).toNat = b+c-a := by omega
  have hy : ((b:ℤ)- -(a:ℤ)-c).toNat = a+b-c := by omega
  rw [hx,hy] at h
  rw [h];simp only [one_pow,one_mul,pow_mul]
  rw [show -y^2=(-1:ℝ)*y^2 by ring,mul_pow];ring

lemma axis_shape (l x y : ℝ) (a b c : ℕ) (hj : Tri a b c) (q : Spinor) :
    three l a b c (x,0) q (0,y)=coeff l a b c*shape ℝ a b c (x,0) q (0,y) := by
  rcases hj with ⟨h1,h2,h3⟩
  have hx : x^(2*a)=x^(a+b-c)*x^(a+c-b) := by rw [←pow_add];congr 1;omega
  have hy : y^(2*c)=y^(b+c-a)*y^(a+c-b) := by rw [←pow_add];congr 1;omega
  rw [axis_factor,hx,hy];simp only [shape,detK,zero_mul,mul_zero,sub_zero,mul_pow];ring

lemma three_corr (l : ℝ) (a b c : ℕ) (p q t : Spinor) :
    three l a b c p q t=corr l a p (List.replicate b q++List.replicate c t) := by
  simp [three,corr,top,ordered]

lemma three_move (l s : ℝ) (a b c : ℕ) (p q t : Spinor) :
    three l a b c p q t=three l a b c (move s p) (move s q) (move s t) := by
  simpa only [three_corr,List.map_append,List.map_replicate] using
    corr_move l s a p (List.replicate b q++List.replicate c t)
lemma three_turn (l : ℝ) (a b c : ℕ) (p q t : Spinor) :
    three l a b c p q t=three l a b c (turn p) (turn q) (turn t) := by
  simpa only [three_corr,List.map_append,List.map_replicate] using
    corr_turn l a p (List.replicate b q++List.replicate c t)

def up (s : ℝ) (p : Spinor) := turn (move s (turn p))
lemma three_up (l s : ℝ) (a b c : ℕ) (p q t : Spinor) :
    three l a b c p q t=three l a b c (up s p) (up s q) (up s t) :=
  (three_turn l _ _ _ _ _ _).trans ((three_move l s _ _ _ _ _ _).trans (three_turn l _ _ _ _ _ _))
lemma skew_up (s : ℝ) (p q : Spinor) : skew (up s p) (up s q)=skew p q := by
  simp only [up,skew_turn,skew_move]
lemma shape_map (r : Spinor→Spinor) (hr : ∀ p q,skew (r p) (r q)=skew p q)
    (a b c : ℕ) (p q t : Spinor) :
    shape ℝ a b c (r p) (r q) (r t)=shape ℝ a b c p q t := by
  change (skew _ _)^_*(skew _ _)^_*(skew _ _)^_ = (skew _ _)^_*(skew _ _)^_*(skew _ _)^_
  rw [hr,hr,hr]

theorem generic_three (l : ℝ) (a b c : ℕ) (hj : Tri a b c) (p q t : Spinor)
    (hp : p.1≠0) (ht : skew p t≠0) :
    three l a b c p q t=coeff l a b c*shape ℝ a b c p q t := by
  let s := -p.2/p.1
  have hP : move s p=(p.1,0) := by
    refine Prod.ext rfl ?_;change p.2+(-p.2/p.1)*p.1=0;field_simp <;> ring
  let T := move s t
  have hT : T.2≠0 := by
    intro h;apply ht;rw [←skew_move s,hP];change p.1*T.2-0*T.1=0;rw [h];ring
  let v := T.1/T.2
  have hL : up v (move s p)=(-p.1,0) := by rw [hP];apply Prod.ext <;> simp [up,turn,move]
  have hR : up v (move s t)=(0,-T.2) := by
    refine Prod.ext ?_ rfl;change -(T.1+(T.1/T.2)* -T.2)=0;field_simp <;> ring
  rw [three_move l s,three_up l v,←shape_map (move s) (skew_move s),
    ←shape_map (up v) (skew_up v),hL,hR]
  exact axis_shape _ _ _ _ _ _ hj _


inductive Label | P | Q | T
open Label

def probes (a b c : ℕ) : List Label := List.replicate a Label.P++(List.replicate b Label.Q++List.replicate c Label.T)
def config {K : Type*} (p q t : K×K) : Label→K×K | .P=>p | .Q=>q | .T=>t

section ScalarIdentity
variable (K : Type*) [CommRing K] [Algebra ℝ K]

def eval3 (l : ℝ) (a b c : ℕ) (z : Label→K×K) :=
  slots K (tr l) (physicalGen l) ((probes a b c).map z) 1
def target3 (l : ℝ) (a b c : ℕ) (z : Label→K×K) :=
  algebraMap ℝ K (coeff l a b c)*shape K a b c (z P) (z Q) (z T)
def frame (z : Label→K×K) := (z P).1*detK K (z P) (z T)

variable {L : Type*} [CommRing L] [Algebra ℝ L]

lemma eval3_map (F : K→ₐ[ℝ] L) (l : ℝ) (a b c : ℕ) (z : Label→K×K) :
    F (eval3 K l a b c z)=eval3 L l a b c (fun t=>mapPair F (z t)) := by
  rw [eval3,slots_natural K F,List.map_map];rfl
lemma target3_map (F : K→ₐ[ℝ] L) (l : ℝ) (a b c : ℕ) (z : Label→K×K) :
    F (target3 K l a b c z)=target3 L l a b c (fun t=>mapPair F (z t)) := by
  simp only [target3,shape,detK,mapPair,map_mul,map_sub,map_pow,AlgHom.commutes]
lemma frame_map (F : K→ₐ[ℝ] L) (z : Label→K×K) :
    F (frame K z)=frame L (fun t=>mapPair F (z t)) := by simp only [frame,detK,mapPair,map_mul,map_sub]

lemma generic_evaluation (l : ℝ) (a b c : ℕ) (hj : Tri a b c) (z : Label→ℝ×ℝ)
    (hf : frame ℝ z≠0) : eval3 ℝ l a b c z=target3 ℝ l a b c z := by
  obtain ⟨hp,ht⟩:=mul_ne_zero_iff.mp hf
  have g:=generic_three l a b c hj (z P) (z Q) (z T) hp ht
  simpa only [eval3,real_slots,one_mul,probes,List.map_append,List.map_replicate,
    List.prod_append,List.prod_replicate,target3,Algebra.algebraMap_self_apply,
    three,top,wave] using g

lemma universal_frame_ne : frame (Vars Label) universalSpin≠0 := by
  let z : Label→ℝ×ℝ := config (1,0) (1,1) (0,1)
  let ev : Vars Label→ₐ[ℝ] ℝ:= MvPolynomial.aeval (fun x => if x.2 then (z x.1).2 else (z x.1).1)
  have hz : (fun t=>mapPair ev (universalSpin t))=z := by
    funext t;apply Prod.ext <;> simp [mapPair,ev,universalSpin]
  intro h;have e:=congrArg ev h
  rw [frame_map, hz,map_zero] at e;norm_num [frame,z,config,detK] at e

/-- Polynomial density removes *all* exceptional frames, including zero or collinear
spinors. Multiplication by the nonzero frame polynomial clears the genericity condition. -/
theorem universal_three (l : ℝ) (a b c : ℕ) (hj : Tri a b c) :
    eval3 (Vars Label) l a b c universalSpin = target3 (Vars Label) l a b c universalSpin := by
  suffices h : frame (Vars Label) universalSpin *
      (eval3 (Vars Label) l a b c universalSpin-target3 (Vars Label) l a b c universalSpin)=0 from
    sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left universal_frame_ne)
  apply MvPolynomial.funext;intro v
  let ev : Vars Label→ₐ[ℝ] ℝ:=MvPolynomial.aeval v
  change ev _=ev _
  rw [map_mul,map_sub,map_zero,eval3_map (Vars Label) ev,target3_map (Vars Label) ev,frame_map (Vars Label) ev]
  by_cases hh : frame ℝ (fun t=>mapPair ev (universalSpin t))=0
  · rw [hh,zero_mul]
  · rw [generic_evaluation _ _ _ _ hj _ hh,sub_self,mul_zero]

theorem scalar_three (l : ℝ) (a b c : ℕ) (hj : Tri a b c) (z : Label→K×K) :
    eval3 K l a b c z=target3 K l a b c z := by
  let ev : Vars Label→ₐ[ℝ] K:=MvPolynomial.aeval (fun x=>if x.2 then (z x.1).2 else (z x.1).1)
  have hz : (fun t=>mapPair ev (universalSpin t))=z := by
    funext t;apply Prod.ext <;> simp [mapPair,ev,universalSpin]
  have q:=congrArg ev (universal_three l a b c hj)
  rw [eval3_map (Vars Label) ev,target3_map (Vars Label) ev,hz] at q;exact q
end ScalarIdentity

def c3 (l : ℝ) (a b c : ℕ) (p q t : ℂ × ℂ) :=
  cTrace l ((cWave l p)^a*((cWave l q)^b*(cWave l t)^c))

theorem complex_three (l : ℝ) (a b c : ℕ) (hj : Tri a b c) (p q t : ℂ × ℂ) :
    c3 l a b c p q t=(coeff l a b c:ℂ)*shape ℂ a b c p q t := by
  open scoped TensorProduct in
  have h1 : ((1:ℂ) ⊗ₜ[ℝ] (1:physical l))=1 := rfl
  have e:=slots_tensor (A:=physical l) ℂ (tr l) (physicalGen l) ((probes a b c).map (config p q t)) 1
  have q:=scalar_three ℂ l a b c hj (config p q t)
  change slots _ _ _ _ _=_ at q
  have h:=e.trans q
  change c3 l a b c p _ t=algebraMap ℝ ℂ (coeff l a b c)*shape ℂ a b c p _ t
  simpa only [h1,one_mul,probes,List.map_append,List.map_replicate,List.prod_append,
    List.prod_replicate,target3,config,c3,cWave,cTrace] using h

theorem c3_cyclic (l : ℝ) (a b c : ℕ) (p q t : ℂ × ℂ) :
    c3 l a b c p q t=c3 l b c a q t p := by
  rw [c3,cTrace_cyclic,mul_assoc];rfl

lemma first_forbidden (l : ℝ) (a b c : ℕ) (hj : b+c<a) (p q t : ℂ × ℂ) :
    c3 l a b c p q t=0 := by
  have e:=complex_extreme l a p (List.replicate b q++List.replicate c t) (by simpa using hj.le)
  simpa only [c3,List.map_append,List.map_replicate,List.prod_append,List.prod_replicate,
    List.length_append,List.length_replicate,if_neg hj.ne'] using e

/-- All three triangle inequalities are necessary, in every ordering and complex direction. -/
theorem triangle_vanishing (l : ℝ) (a b c : ℕ) (hj : ¬Tri a b c) (p q t : ℂ × ℂ) :
    c3 l a b c p q t=0 := by
  unfold Tri at hj
  by_cases ha : b+c<a
  · exact first_forbidden _ _ _ _ ha _ _ _
  by_cases hb : c+a<b
  · rw [c3_cyclic];exact first_forbidden _ _ _ _ hb _ _ _
  · rw [c3_cyclic,c3_cyclic l b c a];exact first_forbidden _ _ _ _ (by omega) _ _ _


def rooted (a c : ℕ) (w : List Letter) := List.replicate a e++(w++List.replicate c f)
def evaluatedWord (l : ℝ) (w : List Letter) :=
  if (word l w).1=0 then canonical l (word l w).2 else 0

/-- The scalar multiplying the invariant tensor is explicitly computable using translated
finite polynomials and the canonical Cartan moment recursion, not an unspecified CFT OPE input. -/
theorem coefficient_finite (l : ℝ) (a b c : ℕ) :
    coeff l a b c=(-1:ℝ)^c*wordSum b
      (fun w=>weight (1,1) w*evaluatedWord l (rooted a c w)) := by
  rw [coeff,axis_raw,word_expansion];simp only [one_pow,one_mul]
  congr 1;apply wordSum_congr;intro w hw;congr 1
  change tr l (physicalGen l e^a*(op l w*physicalGen l f^c))=_
  have h:=mixed_word l (rooted a c w)
  simpa only [packet,op,rooted,List.map_append,List.map_replicate,List.prod_append,
    List.prod_replicate,evaluatedWord,EO,FO,tr] using h

section Formal
variable {A : Type*} [Ring A] [Algebra ℝ A] {c : ℝ} (T : TraceData A c)
lemma cartan_power (j : ℕ) : T.H*T.E^j-T.E^j*T.H=(2*(j:ℝ)) • T.E^j := by
  have base : T.H*T.E-T.E*T.H=(2:ℝ) • T.E := by rw [T.hE,Algebra.smul_def,map_ofNat];noncomm_ring
  induction j with
  | zero => simp
  | succ j ih =>
    have step : T.H*(T.E^j*T.E)-(T.E^j*T.E)*T.H=
        (T.H*T.E^j-T.E^j*T.H)*T.E+T.E^j*(T.H*T.E-T.E*T.H) := by noncomm_ring
    rw [pow_succ,step,ih,base,smul_mul_assoc,mul_smul_comm,←add_smul,Nat.cast_succ];congr 1;ring

lemma middle_cartan (j : ℕ) (hp : PowerComm T j) :
    T.tr (T.E^j*(T.H*T.F^j))= -(j:ℝ)*Bj T j := by
  have h:=congrArg (fun x : A=>T.tr (x*T.F^j)) (cartan_power T j)
  change T.tr ((T.H*T.E^j-T.E^j*T.H)*T.F^j)=T.tr (((2*(j:ℝ)) • T.E^j)*T.F^j) at h
  rw [sub_mul,tr_sub,smul_mul_assoc,tr_scalar,mul_assoc,mul_assoc] at h
  change Aj T j-T.tr (T.E^j*(T.H*T.F^j))=2*(j:ℝ)*Bj T j at h
  rw [one_H_insertion T j hp] at h;linarith
end Formal

/-- Entire nonextremal spin-(j,1,j) Ward channel, including its orientation sign.
For j=0 the forbidden channel vanishes automatically. -/
theorem current_channel (l : ℝ) (j : ℕ) : coeff l j 1 j=(j:ℝ)*N l j := by
  have kill (i : Letter) (hn : deg i≠0) :
      tr l ((EO l^j*physicalGen l i)*FO l^j)=0 :=
    grade_vanish (grade_mul (grade_mul (e_grade l j) (grade_gen l i)) (f_grade l j)) (by omega)
  have e:=expand_tr (physicalGen l) (tr l) (EO l^j) (FO l^j) ((1,1):Spinor)
  have m:=middle_cartan (model l) j (pow_comm l j)
  change tr l (EO l^j*(physicalGen l h*FO l^j))= -(j:ℝ)*B l j at m
  rw [kill .e (by decide),kill .f (by decide),mul_assoc (EO l^j) (physicalGen l h) (FO l^j),m] at e
  rw [coeff,axis_raw];change _ * tr l (EO l^j*((wave l (1,1))^1*FO l^j))=_
  rw [pow_one,wave,e];simp only [one_pow,one_mul,N];ring


instance decidableTri (a b c : ℕ) : Decidable (Tri a b c) :=
  inferInstanceAs (Decidable (a≤b+c ∧ b≤a+c ∧ c≤a+b))

theorem all_channels (l : ℝ) (a b c : ℕ) (p q t : ℂ × ℂ) :
    c3 l a b c p q t= if Tri a b c then
      (((-1:ℝ)^c*wordSum b (fun w=>weight (1,1) w*evaluatedWord l (rooted a c w)):ℝ):ℂ)*
        shape ℂ a b c p q t else 0 := by
  by_cases h : Tri a b c
  · rw [if_pos h,complex_three l a b c h,coefficient_finite]
  · rw [if_neg h,triangle_vanishing l a b c h]

def normalizedSq (l : ℝ) (a b c : ℕ) :=
  (coeff l a b c)^2/(N l a*N l b*N l c)

/-- A normalized current multiplet couples to *every* spin j with fixed squared Ward
coefficient 6j²/(1−λ²) in this three-spinor convention. -/
theorem normalized_current {l : ℝ} (hl : |l|<1) (j : ℕ) :
    normalizedSq l j 1 j=6*(j:ℝ)^2/(1-l^2) := by
  have h1 : 6*N l 1=1-l^2 := by simpa using N_rec l 0
  rw [normalizedSq,current_channel,←h1]
  field_simp [(N_pos hl j).ne',(N_pos hl 1).ne']

theorem current_free_interacting (j : ℕ) :
    normalizedSq 0 j 1 j=6*(j:ℝ)^2 ∧ normalizedSq (1/2) j 1 j=8*(j:ℝ)^2 := by
  constructor <;> rw [normalized_current (by norm_num)] <;> ring

#print axioms all_channels
#print axioms current_free_interacting
end
end AdS4CFT3.MesonThreePoint

