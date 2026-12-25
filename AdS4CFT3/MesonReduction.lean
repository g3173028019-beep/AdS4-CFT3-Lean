import AdS4CFT3.MesonPBW
import AdS4CFT3.MesonTriplet
import Mathlib.Algebra.SkewMonoidAlgebra.Lift

/-! # Weyl oscillator reductions producing the two protected A₁ periods
Two canonical pairs realize the Schwinger moment map; one canonical pair realizes
the free metaplectic bilinears. The protected-sector identification, not a full SCFT
equivalence, is described by Beem–Peelaers–Rastelli (arXiv:1601.05378 §5). -/
namespace AdS4CFT3.MesonReduction
noncomputable section
open MesonShiftTrace MesonTraceAlgebra MesonPBW Polynomial Letter
open scoped Polynomial BigOperators

abbrev Op (V : Type*) := Module.End ℝ (V → ℝ)
def weighted {V : Type*} (w : V→ℝ) (t : V→V) : Op V where
  toFun a v := w v*a (t v)
  map_add' a b := by funext v;simp [mul_add]
  map_smul' a b := by funext v;simp [mul_left_comm]

abbrev Plane := ℝ × ℝ
def q₁ : Op Plane := weighted 1 (fun (s,t) => (s-1,t))
def p₁ : Op Plane := weighted (fun (s,t) => s+1) (fun (s,t) => (s+1,t))
def q₂ : Op Plane := weighted (fun (s,t) => t) (fun (s,t) => (s,t-1))
def p₂ : Op Plane := weighted 1 (fun (s,t) => (s,t+1))

local macro "opExt" : tactic => `(tactic| (apply LinearMap.ext;intro u;funext v;rcases v with ⟨s,t⟩))
local macro "oscSimp" : tactic => `(tactic|
  simp [q₁,p₁,q₂,p₂,weighted,Module.End.mul_apply] <;> ring)

/-- All Heisenberg cross-commutators checked on an actual nonzero representation. -/
theorem weyl_pairs : p₁*q₁-q₁*p₁=1 ∧ p₂*q₂-q₂*p₂=1 ∧
    Commute q₁ q₂ ∧ Commute p₁ p₂ ∧ Commute p₁ q₂ ∧ Commute p₂ q₁ := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> try change _*_=_*_
  all_goals opExt <;> oscSimp

def dOp : Op Plane := q₁*p₁+q₂*p₂
def sch : Letter → Op Plane
  | .h => q₁*p₁-q₂*p₂ | .e => q₁*p₂ | .f => q₂*p₁

def mu : Op Plane := (1/2:ℝ) • (q₁*p₁+p₁*q₁+q₂*p₂+p₂*q₂)

theorem ordered_mu : mu=dOp+1 := by
  opExt;simp [mu,dOp,q₁,p₁,q₂,p₂,weighted,Module.End.mul_apply];ring

lemma D_action (u : Plane→ℝ) (s t : ℝ) : dOp u (s,t)=(s+t)*u (s,t) := by
  simp [dOp,q₁,p₁,q₂,p₂,weighted,Module.End.mul_apply];ring
lemma H_action (u : Plane→ℝ) (s t : ℝ) : sch h u (s,t)=(s-t)*u (s,t) := by
  simp [sch,q₁,p₁,q₂,p₂,weighted,Module.End.mul_apply];ring
lemma E_action (u : Plane→ℝ) (s t : ℝ) : sch e u (s,t)=u (s-1,t+1) := by
  simp [sch,q₁,p₂,weighted,Module.End.mul_apply]
lemma F_action (u : Plane→ℝ) (s t : ℝ) : sch f u (s,t)=t*(s+1)*u (s+1,t-1) := by
  simp [sch,q₂,p₁,weighted,Module.End.mul_apply,mul_assoc]

local macro "schSimp" : tactic => `(tactic|
  simp [Module.End.mul_apply,D_action,H_action,E_action,F_action,LinearMap.add_apply,
    LinearMap.sub_apply,Module.End.one_apply,Pi.add_apply,Pi.sub_apply,pow_two] <;> ring)

theorem schwinger_lie : sch h*sch e=sch e*(sch h+2) ∧
    sch h*sch f=sch f*(sch h-2) ∧ sch e*sch f-sch f*sch e=sch h := by
  refine ⟨?_,?_,?_⟩ <;> opExt <;> schSimp

theorem schwinger_casimir : sch h^2+2*sch h+4*(sch f*sch e)=dOp*(dOp+2) := by
  opExt;schSimp

theorem gauge_neutral (i : Letter) : Commute mu (sch i) := by
  change mu*sch i=sch i*mu
  rw [ordered_mu];cases i <;> opExt <;> schSimp

/-- Fixed symmetrically ordered Euler moment. s+t=l−1, h=s−t. -/
def slice (l : ℝ) (h : ℝ) : Plane := ((l-1+h)/2,(l-1-h)/2)
def restrictLine (l : ℝ) : (Plane→ℝ) →ₗ[ℝ] (ℝ→ℝ) :=
  LinearMap.funLeft ℝ ℝ (slice l)
def extend : (ℝ→ℝ) →ₗ[ℝ] (Plane→ℝ) := LinearMap.funLeft ℝ ℝ (fun (s,t) => s-t)
theorem retract (l : ℝ) (u : ℝ→ℝ) : restrictLine l (extend u)=u := by
  funext h;change u (((l-1+h)/2)-((l-1-h)/2))=u h;congr 1;ring

theorem mu_slice (l : ℝ) (u : Plane→ℝ) : restrictLine l (mu u)=l • restrictLine l u := by
  funext h;rw [ordered_mu];change dOp u (slice l h)+u (slice l h)=l*u (slice l h)
  rw [slice,D_action];ring

theorem h_slice (l : ℝ) (u : Plane→ℝ) (t : ℝ) :
    restrictLine l (sch h u) t=t*restrictLine l u t := by
  change sch h u (slice l t)=t*u (slice l t);rw [slice,H_action];ring

theorem e_slice (l : ℝ) (u : Plane→ℝ) (t : ℝ) :
    restrictLine l (sch e u) t=restrictLine l u (t-2) := by
  change sch e u (slice l t)=u (slice l (t-2));rw [slice,E_action,slice]
  congr 2 <;> ring

theorem f_slice (l : ℝ) (u : Plane→ℝ) (t : ℝ) :
    restrictLine l (sch f u) t=(quad l).eval t*restrictLine l u (t+2) := by
  change sch f u (slice l t)=(quad l).eval t*u (slice l (t+2))
  rw [slice,F_action,slice];apply congrArg₂ (·*·)
  · simp [quad,minus];ring
  · congr 2 <;> ring

def polOp : ℝ[X] →ₐ[ℝ] Op ℝ where
  toFun p := weighted (fun t => p.eval t) id
  map_zero' := by ext u t;simp [weighted]
  map_one' := by ext u t;simp [weighted]
  map_mul' p q := by ext u t;simp [weighted,Module.End.mul_apply,mul_assoc]
  map_add' p q := by ext u t;simp [weighted,add_mul]
  commutes' r := by ext u t;change (C r).eval t * u t=r*u t;rw [eval_C]

def shiftsOp : Shifts →* Op ℝ where
  toFun g := weighted 1 (fun t => t+2*(degreeZ g:ℝ))
  map_one' := by ext u t;change 1*u (t+2*((0:ℤ):ℝ))=u t;norm_num
  map_mul' g h := by
    ext u t
    change 1*u (t+2*((degreeZ g+degreeZ h:ℤ):ℝ))=1*(1*u (t+2*(degreeZ g:ℝ)+2*(degreeZ h:ℝ)))
    push_cast;congr 1 <;> ring_nf

def act : Ops →ₐ[ℝ] Op ℝ :=
  SkewMonoidAlgebra.liftNCAlgHom polOp shiftsOp (by
    intro p g;ext u t
    change (translate (degreeZ g) p).eval t*(1*u (t+2*(degreeZ g:ℝ)))=
      1*(p.eval (t+2*(degreeZ g:ℝ))*u (t+2*(degreeZ g:ℝ)))
    simp [translate,eval_comp])

theorem act_term (d : ℤ) (p : ℝ[X]) (u : ℝ→ℝ) (t : ℝ) :
    act (term d p) u t=p.eval t * u (t+2*(d:ℝ)) := by
  change (SkewMonoidAlgebra.liftNC (polOp : ℝ[X] →+ Op ℝ) shiftsOp (SkewMonoidAlgebra.single (liftZ d) p)) u t=_
  rw [SkewMonoidAlgebra.liftNC_single]
  change p.eval t*(1*u (t+2*(d:ℝ)))=_;rw [one_mul]

theorem probe_coefficient (T : Ops) (d : ℤ) (t : ℝ) :
    act T (fun x => if x=t+2*(d:ℝ) then 1 else 0) t=(T.coeff (liftZ d)).eval t := by
  induction T using SkewMonoidAlgebra.induction_on' with
  | add a b ha hb => simp only [map_add,LinearMap.add_apply,Pi.add_apply,
      SkewMonoidAlgebra.coeff_add,Finsupp.add_apply,eval_add,ha,hb]
  | single g p =>
    change act (term (degreeZ g) p) _ _=_
    rw [act_term,SkewMonoidAlgebra.coeff_single_apply]
    have hc : t+2*(degreeZ g:ℝ)=t+2*(d:ℝ) ↔ degreeZ g=d := by
      constructor
      · intro he;exact_mod_cast (show (degreeZ g:ℝ)=(d:ℝ) by linarith)
      · intro he;rw [he]
    have hh : liftZ d=g ↔ degreeZ g=d := ⟨fun h => congrArg degreeZ h.symm,fun h=>congrArg liftZ h.symm⟩
    by_cases he : degreeZ g=d <;> simp [hc,hh,he]

theorem act_faithful : Function.Injective act := by
  intro A B h;apply SkewMonoidAlgebra.coeff_injective;apply Finsupp.ext;intro g
  apply Polynomial.funext;intro t
  exact (probe_coefficient A (degreeZ g) t).symm.trans
    ((congrArg (fun (a:Op ℝ) => a (fun x => if x=t+2*(degreeZ g:ℝ) then 1 else 0) t) h).trans
      (probe_coefficient B (degreeZ g) t))

/-- The free, even-hypermultiplet Weyl oscillator on the entire real Cartan line.
Q shifts by one, P is the conjugate lowering oscillator; the protected E,F shift by two. -/
def Q : Op ℝ := weighted 1 (fun x => x-1)
def P : Op ℝ := weighted (fun x => x+1/2) (fun x => x+1)
theorem one_weyl : P*Q-Q*P=1 := by
  apply LinearMap.ext;intro u;funext t;simp [P,Q,weighted,Module.End.mul_apply];ring

def metaGen : Letter→Op ℝ
  | .h => Q*P+algebraMap ℝ (Op ℝ) (1/2)
  | .e => Q^2
  | .f => (-1/4:ℝ) • P^2

/-- The free-hyper Casimir parameter one half follows from Weyl ordering, instead of
being fitted to the localized answer. The root-pair normalization is E=Q², F=−P²/4. -/
theorem metaplectic_op (i : Letter) : metaGen i=act (generator (1/2) i) := by
  apply LinearMap.ext;intro u;funext t;cases i
  · rw [generator,act_term];change (1*((t-1+1/2)*u (t-1+1))+(1/2)*u t)=(X:ℝ[X]).eval t * u (t+2*((0:ℤ):ℝ))
    norm_num;ring
  · rw [generator,act_term];change 1*(1*u (t-1-1))=(1:ℝ[X]).eval t * u (t+2*((-1:ℤ):ℝ))
    norm_num;congr 1;ring
  · rw [generator,act_term];change (-1/4)*((t+1/2)*((t+1+1/2)*u (t+1+1)))=(quad (1/2)).eval t *u (t+2*((1:ℤ):ℝ))
    simp [quad,minus,show t+1+1=t+2 by ring];ring


/-- The number-neutral bilinear sector before fixing its quantum moment map. -/
def neutralGen : Option Letter → Op Plane | none => mu | some i => sch i
def neutral := Algebra.adjoin ℝ (Set.range neutralGen)
local instance neutralSemiring : Semiring neutral := (inferInstance : Ring neutral).toSemiring
def nGen (i : Option Letter) : neutral := ⟨neutralGen i,Algebra.subset_adjoin ⟨i,rfl⟩⟩
def chargedFiberGen (l : ℝ) : Option Letter→Op ℝ
  | none => algebraMap ℝ (Op ℝ) l | some i => act (generator l i)

def Descends (l : ℝ) (A : Op Plane) (B : Op ℝ) :=
  ∀ u, restrictLine l (A u)=B (restrictLine l u)

theorem desc_zero (l : ℝ) : Descends l 0 0 := fun _ => map_zero _
theorem desc_one (l : ℝ) : Descends l 1 1 := fun _ => rfl
theorem desc_scalar (l r : ℝ) :
    Descends l (algebraMap ℝ (Op Plane) r) (algebraMap ℝ (Op ℝ) r) :=
  fun u => map_smul (restrictLine l) r u
theorem desc_add {l : ℝ} {A C : Op Plane} {B D : Op ℝ} (ha : Descends l A B)
    (hb : Descends l C D) : Descends l (A+C) (B+D) := by
  intro u;change restrictLine l (A u+C u)=B (restrictLine l u)+D (restrictLine l u)
  rw [map_add,ha,hb]
theorem desc_mul {l : ℝ} {A C : Op Plane} {B D : Op ℝ} (ha : Descends l A B)
    (hb : Descends l C D) : Descends l (A*C) (B*D) := by
  intro u;change restrictLine l (A (C u))=B (D (restrictLine l u));rw [ha,hb]

theorem desc_gen (l : ℝ) (i : Option Letter) : Descends l (neutralGen i) (chargedFiberGen l i) := by
  intro u;cases i with
  | none => exact mu_slice l u
  | some i =>
    funext t;change restrictLine l (sch i u) t=act (generator l i) (restrictLine l u) t
    rw [generator,act_term];cases i with
    | h => simpa [MesonShiftTrace.factor] using h_slice l u t
    | e => simpa [MesonShiftTrace.factor,sub_eq_add_neg] using e_slice l u t
    | f => simpa [MesonShiftTrace.factor] using f_slice l u t

theorem desc_exists (l : ℝ) {A : Op Plane} (h : A∈neutral) : ∃ B,Descends l A B := by
  induction h using Algebra.adjoin_induction with
  | mem o ho => obtain ⟨i,rfl⟩:=ho;exact ⟨_,desc_gen l i⟩
  | algebraMap r => exact ⟨_,desc_scalar l r⟩
  | add a b _ _ ha hb =>
    obtain ⟨u,hu⟩:=ha;obtain ⟨v,hv⟩:=hb;exact ⟨_,desc_add hu hv⟩
  | mul a b _ _ ha hb =>
    obtain ⟨u,hu⟩:=ha;obtain ⟨v,hv⟩:=hb;exact ⟨_,desc_mul hu hv⟩

theorem desc_unique {l : ℝ} {A : Op Plane} {B C : Op ℝ} (b : Descends l A B)
    (c : Descends l A C) : B=C := by
  apply LinearMap.ext;intro u;simpa only [retract] using (b (extend u)).symm.trans (c (extend u))

def induced (l : ℝ) (A : neutral) : Op ℝ := (desc_exists l A.property).choose
theorem induced_spec (l : ℝ) (A : neutral) : Descends l A.val (induced l A) :=
  (desc_exists l A.property).choose_spec

def fiberHom (l : ℝ) : neutral →ₐ[ℝ] Op ℝ where
  toFun := induced l
  map_zero' := desc_unique (induced_spec l 0) (desc_zero l)
  map_one' := desc_unique (induced_spec l 1) (desc_one l)
  map_add' a b := desc_unique (induced_spec l (a+b)) (desc_add (induced_spec l a) (induced_spec l b))
  map_mul' a b := desc_unique (induced_spec l (a*b)) (desc_mul (induced_spec l a) (induced_spec l b))
  commutes' r := desc_unique (induced_spec l (algebraMap ℝ neutral r)) (desc_scalar l r)

theorem on_fiber_generators (l : ℝ) (i : Option Letter) : fiberHom l (nGen i)=chargedFiberGen l i :=
  desc_unique (induced_spec l (nGen i)) (desc_gen l i)

inductive MomentRule (l : ℝ) : neutral → neutral → Prop
  | constraint : MomentRule l (nGen none) (algebraMap ℝ neutral l)

/-- Actual noncommutative quotient of the *invariant bilinear algebra*, not the Weyl
algebra itself, by the value of its symmetrically ordered U(1) moment map. -/
abbrev Reduced (l : ℝ) := RingQuot (MomentRule l)
instance (l : ℝ) : Ring (Reduced l) := RingQuot.instRing (MomentRule l)

def proj (l : ℝ) := RingQuot.mkAlgHom ℝ (MomentRule l)
def reducedGen (l : ℝ) (i : Letter) := proj l (nGen (some i))

theorem fixes_mu (l : ℝ) : proj l (nGen none)=algebraMap ℝ (Reduced l) l := by
  simpa only [proj,AlgHom.commutes] using RingQuot.mkAlgHom_rel ℝ (MomentRule.constraint (l:=l))

def fiber (l : ℝ) : Reduced l →ₐ[ℝ] Op ℝ := RingQuot.liftAlgHom ℝ ⟨fiberHom l,by
  intro a b w;cases w;rw [on_fiber_generators,AlgHom.commutes];rfl⟩

theorem fiber_gen (l : ℝ) (i : Letter) : fiber l (reducedGen l i)=act (generator l i) :=
  on_fiber_generators l (some i)

theorem neutral_generated : Algebra.adjoin ℝ (Set.range nGen)=⊤ := by
  let A:=Algebra.adjoin ℝ (Set.range nGen)
  have inc : neutral ≤ A.map neutral.val := by
    apply Algebra.adjoin_le;rintro v ⟨i,rfl⟩
    exact ⟨nGen i,Algebra.subset_adjoin ⟨i,rfl⟩,rfl⟩
  apply top_unique;intro z _
  obtain ⟨y,hy,hh⟩:=inc z.property;exact (Subtype.ext hh : y=z) ▸ hy

theorem reduced_generated (l : ℝ) : Algebra.adjoin ℝ (Set.range (reducedGen l))=⊤ := by
  let A:=Algebra.adjoin ℝ (Set.range (reducedGen l))
  have hsub : Algebra.adjoin ℝ (Set.range nGen)≤A.comap (proj l) := by
    apply Algebra.adjoin_le;rintro x ⟨i,rfl⟩;change proj l (nGen i)∈A
    cases i with
    | none => rw [fixes_mu];exact A.algebraMap_mem _
    | some i => exact Algebra.subset_adjoin ⟨i,rfl⟩
  rw [neutral_generated] at hsub
  apply top_unique;intro z _;obtain ⟨u,rfl⟩:=RingQuot.mkAlgHom_surjective ℝ (MomentRule l) z
  exact hsub (show u∈(⊤:Subalgebra ℝ neutral) from trivial)


theorem proj_sub (l : ℝ) (a b : neutral) : proj l (a-b)=proj l a-proj l b := by
  apply eq_sub_of_add_eq;rw [←map_add];exact congrArg (proj l) (sub_add_cancel a b)

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 2000000 in
theorem reduction_rel (l : ℝ) : Relations l (reducedGen l) := by
  have he : nGen (some h)*nGen (some e)=nGen (some e)*(nGen (some h)+2) :=
    Subtype.ext schwinger_lie.1
  have hf : nGen (some h)*nGen (some f)=nGen (some f)*(nGen (some h)-2) :=
    Subtype.ext schwinger_lie.2.1
  have ef : nGen (some e)*nGen (some f)-nGen (some f)*nGen (some e)=nGen (some h) :=
    Subtype.ext schwinger_lie.2.2
  have cas : nGen (some h)^2+2*nGen (some h)+4*(nGen (some f)*nGen (some e))=nGen none^2-1 := by
    apply Subtype.ext;change sch h^2+2*sch h+4*(sch f*sch e)=mu^2-1
    rw [schwinger_casimir,ordered_mu];noncomm_ring
  constructor
  · simpa only [reducedGen,map_add,map_mul,map_ofNat] using congrArg (proj l) he
  · simpa only [reducedGen,proj_sub,map_sub,map_mul,map_ofNat] using congrArg (proj l) hf
  · simpa only [reducedGen,proj_sub,map_sub,map_mul] using congrArg (proj l) ef
  · simpa only [reducedGen,proj_sub,map_add,map_sub,map_mul,map_pow,map_one,map_ofNat,fixes_mu]
      using congrArg (proj l) cas

theorem fiber_recovers (l : ℝ) (u : Universal l) :
    fiber l (specialize (reduction_rel l) u)=act ((specialize (physical_rel l) u).val) := by
  have hu : u∈Algebra.adjoin ℝ (Set.range (qgen l)) := by rw [quotient_generated];trivial
  induction hu using Algebra.adjoin_induction with
  | mem a ha => obtain ⟨i,rfl⟩:=ha;rw [specialize_gen,specialize_gen];exact fiber_gen l i
  | algebraMap r => rw [AlgHom.commutes,AlgHom.commutes,AlgHom.commutes];exact (act.commutes r).symm
  | mul a b _ _ ha hb =>
    simp only [map_mul,Subalgebra.coe_mul,ha,hb]
  | add a b _ _ ha hb =>
    simp only [map_add,Subalgebra.coe_add,ha,hb]

theorem reduction_bijective (l : ℝ) : Function.Bijective (specialize (reduction_rel l)) := by
  constructor
  · intro a b h;apply (realization_bijective l).1
    apply Subtype.ext;apply act_faithful
    rw [←fiber_recovers,←fiber_recovers,h]
  · intro z
    have hsub : Algebra.adjoin ℝ (Set.range (reducedGen l))≤(specialize (reduction_rel l)).range := by
      apply Algebra.adjoin_le;rintro y ⟨i,rfl⟩;exact ⟨qgen l i,specialize_gen _ _⟩
    rw [reduced_generated] at hsub;exact hsub (show z∈(⊤:Subalgebra ℝ (Reduced l)) from trivial)

/-- Quantum Hamiltonian reduction of the bilinear sector. This is a faithful algebra
isomorphism for every real moment-map value, not merely a computation of a Casimir. -/
def schwingerEquiv (l : ℝ) : Universal l ≃ₐ[ℝ] Reduced l :=
  AlgEquiv.ofBijective (specialize (reduction_rel l)) (reduction_bijective l)

def shiftToReduced (l : ℝ) : physical l ≃ₐ[ℝ] Reduced l :=
  (faithfulEquiv l).symm.trans (schwingerEquiv l)

theorem shiftToReduced_gen (l : ℝ) (i : Letter) :
    shiftToReduced l (physicalGen l i)=reducedGen l i := by
  have hi : (faithfulEquiv l).symm (physicalGen l i)=qgen l i := by
    apply (faithfulEquiv l).injective;rw [AlgEquiv.apply_symm_apply];exact (specialize_gen (physical_rel l) i).symm
  change schwingerEquiv l ((faithfulEquiv l).symm (physicalGen l i))=_
  rw [hi];exact specialize_gen (reduction_rel l) i


def osc : Bool → Op ℝ | false => Q | true => P
def evenWordSet : Set (Op ℝ) := {T | ∃ w : List Bool, w.length%2=0 ∧ (w.map osc).prod=T}
def freeEven := Algebra.adjoin ℝ evenWordSet
def metaSector := Algebra.adjoin ℝ (Set.range metaGen)

theorem meta_mem (i : Letter) : metaGen i∈metaSector := Algebra.subset_adjoin ⟨i,rfl⟩
theorem pair_even (a b : Bool) : osc a*osc b∈freeEven :=
  Algebra.subset_adjoin ⟨[a,b],by simp,by simp⟩

theorem pair_meta (a b : Bool) : osc a*osc b∈metaSector := by
  have qp : Q*P∈metaSector := by
    have eq : Q*P=metaGen h-algebraMap ℝ (Op ℝ) (1/2) := by simp [metaGen]
    rw [eq];exact metaSector.sub_mem (meta_mem _) (metaSector.algebraMap_mem _)
  cases a <;> cases b
  · simpa [metaGen,sq,osc] using meta_mem e
  · exact qp
  · change P*Q∈metaSector
    rw [eq_add_of_sub_eq one_weyl];exact metaSector.add_mem metaSector.one_mem qp
  · have eq : P*P=(-4:ℝ) • metaGen f := by norm_num [metaGen,smul_smul,sq]
    change P*P∈metaSector;rw [eq];exact metaSector.smul_mem (meta_mem _) _

theorem even_word_meta (w : List Bool) (hw : w.length%2=0) : (w.map osc).prod∈metaSector := by
  induction w using List.twoStepInduction with
  | nil => exact metaSector.one_mem
  | singleton a => simp at hw
  | cons_cons a b w ih _ =>
    have hn : w.length%2=0 := by simp only [List.length_cons] at hw;omega
    simpa only [List.map_cons,List.prod_cons,mul_assoc] using metaSector.mul_mem (pair_meta a b) (ih hn)

/-- All even words of the free single Weyl pair, not just a chosen three-dimensional slice. -/
theorem even_eq_meta : freeEven=metaSector := by
  apply le_antisymm
  · apply Algebra.adjoin_le;rintro x ⟨w,hw,rfl⟩;exact even_word_meta w hw
  · apply Algebra.adjoin_le;rintro x ⟨i,rfl⟩;cases i
    · exact freeEven.add_mem (pair_even false true) (freeEven.algebraMap_mem _)
    · simpa [metaGen,sq,osc] using pair_even false false
    · simpa [metaGen,sq,osc] using freeEven.smul_mem (pair_even true true) (-1/4)

theorem free_image : (physical (1/2)).map act=freeEven := by
  rw [even_eq_meta,physical,act.map_adjoin,←Set.range_comp]
  change Algebra.adjoin ℝ (Set.range fun i => act (generator (1/2) i))=metaSector
  simp only [←metaplectic_op];rfl

/-- The actual entire even-word subalgebra is the λ=1/2 central quotient. -/
def freeEvenEquiv : physical (1/2) ≃ₐ[ℝ] freeEven :=
  ((physical (1/2)).equivMapOfInjective act act_faithful).trans (Subalgebra.equivOfEq _ _ free_image)

theorem freeEvenEquiv_gen (i : Letter) : (freeEvenEquiv (physicalGen (1/2) i)).val=metaGen i :=
  (metaplectic_op i).symm


def redTrace (l : ℝ) : Reduced l →ₗ[ℝ] ℝ := (model l).tr.comp (shiftToReduced l).symm.toLinearMap

theorem red_inv_gen (l : ℝ) (i : Letter) :
    (shiftToReduced l).symm (reducedGen l i)=physicalGen l i := by
  rw [←shiftToReduced_gen l i,AlgEquiv.symm_apply_apply]

theorem reduced_word (l : ℝ) (w : List Letter) :
    redTrace l ((w.map (reducedGen l)).prod)=
      if (word l w).1=0 then canonical l (word l w).2 else 0 := by
  change (model l).tr ((shiftToReduced l).symm ((w.map (reducedGen l)).prod))=_
  rw [map_list_prod,List.map_map]
  simpa only [Function.comp_def,red_inv_gen] using (mixed_word l w)

theorem zero_moment_matches_localized (n : ℕ) :
    iteratedDeriv n MassGas.Two.stripped 0=Real.pi^n * redTrace 0 (reducedGen 0 h^n) := by
  rw [interacting_concrete]
  change _=Real.pi^n*(model 0).tr ((shiftToReduced 0).symm (reducedGen 0 h^n))
  rw [map_pow (shiftToReduced 0).symm,red_inv_gen];rfl


/-- A normalized cyclic functional (not a positive Hilbert-space trace). -/
structure IsTrace {A : Type*} [One A] [Mul A] (τ : A → ℝ) : Prop where
  unit : τ 1=1
  cyclic : ∀ u v,τ (u*v)=τ (v*u)

theorem np_commutator (l : ℝ) (d : ℤ) (p : ℝ[X]) :
    physicalGen l h*np (physicalGen l) d p-np (physicalGen l) d p*physicalGen l h =
    (-2*(d:ℝ)) • np (physicalGen l) d p := by
  apply Subtype.ext
  have hn : (np (physicalGen l) d p).val=term d (p*weight l d) :=
    by
      have hp:=map_np (physical l).val (physicalGen l) d p
      have hg : (fun i => (physical l).val (physicalGen l i))=generator l := rfl
      rw [hg] at hp;exact hp.trans (np_in_shifts l d p)
  change H*(np (physicalGen l) d p).val-(np (physicalGen l) d p).val*H=
    (-2*(d:ℝ)) • (np (physicalGen l) d p).val
  rw [hn,H,Algebra.smul_def,scalar_term,term_mul,term_mul,term_mul]
  simp only [zero_add,add_zero,translate_zero]
  rw [term_sub];apply congrArg (term d)
  simp [translate];ring

theorem trace_zero_grade {l : ℝ} {τ : physical l →ₗ[ℝ] ℝ} (ht : IsTrace τ)
    {d : ℤ} (hd : d≠0) (p : ℝ[X]) : τ (np (physicalGen l) d p)=0 := by
  have q := congrArg τ (np_commutator l d p)
  have msub (a b : physical l) : τ (a-b)=τ a-τ b := by
    apply eq_sub_of_add_eq;rw [←map_add];exact congrArg τ (sub_add_cancel a b)
  rw [msub,ht.cyclic,map_smul,sub_self,smul_eq_mul] at q
  exact (mul_eq_zero.mp q.symm).resolve_left (mul_ne_zero (by norm_num) (by exact_mod_cast hd))

theorem model_isTrace (l : ℝ) : IsTrace (model l).tr := ⟨(model l).unit,(model l).cyclic⟩

/-- A normalized cyclic trace on the *entire* algebra is unique. Off the Cartan its
values are constrained by the integer shift grading, with no positivity or star input. -/
theorem unique_model_trace {l : ℝ} (τ : physical l →ₗ[ℝ] ℝ) (ht : IsTrace τ) :
    τ=(model l).tr := by
  let T : TraceData (physical l) (l^2-1) :=
    { model l with tr:=τ,unit:=ht.unit,cyclic:=ht.cyclic }
  have onNormal (d : ℤ) (p : ℝ[X]) :
      τ (np (physicalGen l) d p)=(model l).tr (np (physicalGen l) d p) := by
    by_cases hd : d=0
    · subst d
      have hc := LinearMap.congr_fun ((cyclic_matches_canonical l T).trans
        (cyclic_matches_canonical l (model l)).symm) p
      change τ ((aeval (physicalGen l h)) p)=(model l).tr ((aeval (physicalGen l h)) p) at hc
      simpa only [np,pw,pow_zero,mul_one] using hc
    · rw [trace_zero_grade ht hd,trace_zero_grade (model_isTrace l) hd]
  apply DFunLike.ext;intro u
  obtain ⟨b,rfl⟩:=normal_spans (physical_rel l) (s:=u) (by rw [physical_generated];trivial)
  induction b using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | single d p => simpa only [render_single] using onNormal d p

theorem red_trace_isTrace (l : ℝ) : IsTrace (redTrace l) where
  unit := by change (model l).tr ((shiftToReduced l).symm 1)=1;rw [map_one,(model l).unit]
  cyclic a b := by
    change (model l).tr ((shiftToReduced l).symm (a*b))=(model l).tr ((shiftToReduced l).symm (b*a))
    rw [map_mul (shiftToReduced l).symm,map_mul (shiftToReduced l).symm,(model l).cyclic]

/-- The oscillator reduction supplies the full algebra and the sphere-normalized cyclic
trace is forced. Thus equality of the all-order mass moments is not a trace chosen to fit. -/
theorem unique_red_trace (l : ℝ) (τ : Reduced l →ₗ[ℝ] ℝ) (ht : IsTrace τ) : τ=redTrace l := by
  let e:=shiftToReduced l
  let σ : physical l →ₗ[ℝ] ℝ := τ.comp e.toLinearMap
  have hu : IsTrace σ := by
    constructor
    · change τ (e 1)=1;rw [map_one,ht.unit]
    · intro x y;change τ (e (x*y))=τ (e (y*x));rw [map_mul e,map_mul e,ht.cyclic]
  have hg:=unique_model_trace σ hu
  apply DFunLike.ext;intro x
  obtain ⟨z,rfl⟩:=e.surjective x
  change τ (e z)=(model l).tr (e.symm (e z));rw [e.symm_apply_apply]
  exact LinearMap.congr_fun hg z

end
end AdS4CFT3.MesonReduction
#print axioms AdS4CFT3.MesonReduction.schwingerEquiv
#print axioms AdS4CFT3.MesonReduction.freeEvenEquiv
#print axioms AdS4CFT3.MesonReduction.unique_red_trace
#print axioms AdS4CFT3.MesonReduction.zero_moment_matches_localized

