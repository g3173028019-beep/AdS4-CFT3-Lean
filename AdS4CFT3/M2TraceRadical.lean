import AdS4CFT3.M2OrderedChannels
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

/-! # Faithfulness of the two-M2 relative trace: no quotient by undetected algebra elements
At Casimir −1 the two roots of the opposed Cartan shift factors lie at −1 and 1.
A nonempty finite root string can end in neither allowed order. This proves
nondegeneracy without adding positivity or a trace-representation hypothesis. -/
namespace AdS4CFT3.M2TraceRadical
noncomputable section
open Polynomial MesonTraceAlgebra MesonShiftTrace MesonPBW
open scoped Polynomial BigOperators
def cartNull:Ideal ℝ[X] where
  carrier:={p | ∀s,canonical 0 (p*s)=0}
  zero_mem':=by intro s;simp
  add_mem':=by intro x y hx hy s;rw [add_mul,map_add,hx,hy,add_zero]
  smul_mem':=by intro a p hp s;change canonical 0 ((a*p)*s)=0
                rw [show a*p*s=p*(a*s) by ring];exact hp _
lemma null_one : (1:ℝ[X])∉cartNull:=by
  intro h;have hn:=h (1:ℝ[X]);simp [(canonical_ward 0).unit] at hn
lemma null_up {p:ℝ[X]} (hp:p∈cartNull):quad 0*translate 1 p∈cartNull:=by
  intro s
  have h:=F_slide 0 (p*translate (-1) s)
  have h1 : translate 1 (p*translate (-1) s)=translate 1 p*s:=by
    rw [show translate 1 (p*translate (-1) s)=translate 1 p*translate 1 (translate (-1) s) by simp [translate],
      ←translate_add];norm_num [translate_zero]
  rw [h1,←mul_assoc,mul_assoc p,hp] at h;exact h
lemma null_down {p:ℝ[X]} (hp:p∈cartNull):translate (-1) (quad 0)*translate (-1) p∈cartNull:=by
  intro s
  have h:=F_slide 0 (translate (-1) p*s)
  have h1:translate 1 (translate (-1) p*s)=p*translate 1 s:=by
    rw [show translate 1 (translate (-1) p*s)=translate 1 (translate (-1) p)*translate 1 s by simp [translate],
      ←translate_add];norm_num [translate_zero]
  rw [h1,show quad 0*(p*translate 1 s)=p*(quad 0*translate 1 s) by ring,hp] at h
  rw [show translate (-1) (quad 0)*translate (-1) p*s=(translate (-1) p*s)*translate (-1) (quad 0) by ring]
  exact h.symm
lemma null_generator_dvd (q:ℝ[X]) (hq:q∈cartNull):Submodule.IsPrincipal.generator cartNull ∣ q :=by
  apply Ideal.mem_span_singleton.mp
  rwa [Ideal.span_singleton_generator]
def cm : ℝ[X]→+*ℂ[X] := Polynomial.mapRingHom (algebraMap ℝ ℂ)
lemma cm_translate (k:ℤ) (p:ℝ[X]) (z:ℂ):
    (cm (translate k p)).eval z=(cm p).eval (z+2*(k:ℂ)):=by
  simp [cm,translate,Polynomial.map_comp,Polynomial.eval_comp]
lemma quad_complex (z:ℂ): (cm (quad 0)).eval z=-(z+1)^2/4 :=by
  norm_num [cm,quad,minus,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_pow] <;> ring
lemma ladder {q:ℂ[X]} (hq:q≠0) {a δ:ℂ} (hd:δ≠0) (h₀:q.eval a=0):
    ∃m:ℕ, q.eval (a+m*δ)=0 ∧ q.eval (a+(m+1)*δ)≠0 :=by
  classical
  let points : ℕ→ℂ :=fun m=>a+m*δ
  have inj:Function.Injective points:=by
    intro m k he;change a+(m:ℂ)*δ=a+(k:ℂ)*δ at he
    exact_mod_cast mul_right_cancel₀ hd (add_left_cancel he)
  have outside:∃m:ℕ,q.eval (points m)≠0:=by
    by_contra! hc
    have sub:Set.range points ⊆ (q.roots.toFinset: Set ℂ):=by
      rintro _ ⟨m,rfl⟩;simpa [Polynomial.mem_roots hq] using hc m
    exact (Set.infinite_range_of_injective inj) (q.roots.toFinset.finite_toSet.subset sub)
  let u:=Nat.find outside
  have hu:q.eval (points u)≠0:=Nat.find_spec outside
  cases he:u with
  | zero=>exfalso;rw [he] at hu;exact hu (by simpa [points] using h₀)
  | succ m=>
    refine ⟨m,?_,?_⟩
    · exact not_not.mp (Nat.find_min outside (show m<Nat.find outside by change m<u;omega))
    · simpa [points,he,Nat.cast_succ] using hu
theorem shift_divisors_constant (q:ℝ[X]) (hq:q≠0)
    (up:q∣quad 0*translate 1 q) (down:q∣translate (-1) (quad 0)*translate (-1) q):
    q.natDegree=0 :=by
  by_contra hdeg
  have cq:cm q≠0:=by simpa [cm] using hq
  have hd:(cm q).degree≠0:=by
    rw [Polynomial.degree_eq_natDegree cq]
    simpa [cm] using hdeg
  obtain ⟨a,ha⟩:=IsAlgClosed.exists_root (cm q) hd
  change (cm q).eval a=0 at ha
  obtain ⟨m,hm,hmu⟩:=ladder cq (a:=a) (δ:=2) (by norm_num) ha
  obtain ⟨k,hk,hkd⟩:=ladder cq (a:=a) (δ:=-2) (by norm_num) ha
  obtain ⟨s,hs⟩:=up;obtain ⟨r,hr⟩:=down
  let z:=a+(m:ℂ)*2
  let w:=a+(k:ℂ)*(-2)
  have H:=congrArg (fun f:ℝ[X]=>(cm f).eval z) hs
  have K:=congrArg (fun f:ℝ[X]=>(cm f).eval w) hr
  simp only [map_mul,Polynomial.eval_mul,cm_translate,quad_complex,Int.cast_one,Int.cast_neg,mul_one,
    mul_neg] at H K
  have H0:(cm q).eval z=0:=hm
  have K0:(cm q).eval w=0:=hk
  have Hn:(cm q).eval (z+2)≠0:=by convert hmu using 2;dsimp [z];ring
  have Kn:(cm q).eval (w+-2)≠0:=by convert hkd using 2;dsimp [w];ring
  rw [H0,zero_mul] at H;rw [K0,zero_mul] at K
  have hu:= (mul_eq_zero.mp H).resolve_right Hn
  have hd:= (mul_eq_zero.mp K).resolve_right Kn
  have hz:z+1=0:=by
    have hh:(z+1)^2=0:=by linear_combination -4*hu
    exact mul_self_eq_zero.mp (by simpa [pow_two] using hh)
  have hw:w-1=0:=by
    have hh:(w-1)^2=0:=by linear_combination -4*hd
    exact mul_self_eq_zero.mp (by simpa [pow_two] using hh)
  have contra : (2:ℂ)*(1+(m:ℂ)+(k:ℂ))=0:=by
    dsimp [z,w] at hz hw;linear_combination hz-hw
  have ca:=congrArg Complex.re contra
  norm_num [Complex.mul_re] at ca
  have hm:0≤(m:ℝ):=by positivity
  have hk:0≤(k:ℝ):=by positivity
  linarith
theorem cartan_faithful {p:ℝ[X]} (h:∀r,canonical 0 (p*r)=0):p=0:=by
  let q:=Submodule.IsPrincipal.generator cartNull
  have hq:q∈cartNull:=Submodule.IsPrincipal.generator_mem _
  have dvd:q∣p:=null_generator_dvd _ h
  by_cases z:q=0
  · simpa [z] using dvd
  · have hdeg:=shift_divisors_constant q z (null_generator_dvd _ (null_up hq)) (null_generator_dvd _ (null_down hq))
    have eq:q=C (q.coeff 0):=Polynomial.eq_C_of_natDegree_eq_zero hdeg
    have hn:q.coeff 0≠0:=by intro he;apply z;rw [eq,he];simp
    have one:C ((q.coeff 0)⁻¹)*q=(1:ℝ[X]):=calc
      _=C ((q.coeff 0)⁻¹)*C (q.coeff 0):=congrArg (fun f=>C ((q.coeff 0)⁻¹)*f) eq
      _=1:=by rw [←map_mul,inv_mul_cancel₀ hn,map_one]
    have mem:=cartNull.mul_mem_left (C ((q.coeff 0)⁻¹)) hq
    rw [one] at mem;exact False.elim (null_one mem)

open MesonExtremalOPE (tr)
lemma normal_val (d:ℤ) (q:ℝ[X]):(np (physicalGen 0) d q).val=term d (q*weight 0 d):=by
  have h:=map_np (physical 0).val (physicalGen 0) d q
  change (np (physicalGen 0) d q).val=np (generator 0) d q at h
  rw [h,np_in_shifts]
lemma paired_shift (a:physical 0) (d:ℤ) (s:ℝ[X]):
    tr 0 (a*np (physicalGen 0) (-d) s)=
    canonical 0 (a.val.coeff (liftZ d)*translate d (s*weight 0 (-d))) := by
  change canonical 0 ((a.val*(np (physicalGen 0) (-d) s).val).coeff 1)=_
  rw [normal_val];apply congrArg (canonical 0)
  apply SkewMonoidAlgebra.coeff_mul_single_aux
  intro x;change (degreeZ x+-d=0 ↔ degreeZ x=d);omega
/-- The normalized protected trace detects every nonzero element by pairing with a
second physical operator, despite the indefinite real trace convention. -/
theorem physical_faithful (a:physical 0) (h:∀b:physical 0,tr 0 (a*b)=0):a=0:=by
  apply Subtype.ext;apply SkewMonoidAlgebra.coeff_injective;apply Finsupp.ext;intro k
  let d:=degreeZ k
  have hd:liftZ d=k:=rfl
  have hp:a.val.coeff k*translate d (weight 0 (-d))=0:=by
    apply cartan_faithful;intro s
    have hh:=h (np (physicalGen 0) (-d) (translate (-d) s))
    rw [paired_shift,hd,show translate d (translate (-d) s*weight 0 (-d))=
        translate d (translate (-d) s)*translate d (weight 0 (-d)) by simp [translate],
      ←translate_add,add_neg_cancel,translate_zero] at hh
    convert hh using 2 <;> ring
  have hk:translate d (weight 0 (-d))≠0:=translate_nonzero _ (weight_ne 0 (-d))
  exact (mul_eq_zero.mp hp).resolve_right hk
theorem nonzero_has_partner {a:physical 0} (ha:a≠0):∃b:physical 0,tr 0 (a*b)≠0:=by
  by_contra! hu;exact ha (physical_faithful a hu)

open MesonPolarization (Spinor wave form ordered)
open M2OrderedChannels (Exp lab obs deg)
def once (n:ℕ):Exp n := Finsupp.equivFunOnFinite.symm (fun _=>1)
lemma once_apply (n:ℕ) (i:Fin n):once n i=1:=rfl
lemma once_lab (n:ℕ):lab (once n)=List.finRange n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    have ht:(once (n+1)).tail=once n:=by ext i;rfl
    simp only [lab,once_apply,ht,ih,List.replicate_one,List.singleton_append,List.finRange_succ]
abbrev Words:=MonoidAlgebra ℝ (FreeMonoid Spinor)
def reading (w:FreeMonoid Spinor):ℝ:=obs w.toList.get (lab (once w.toList.length))/4^deg (once w.toList.length)
def wordOp : FreeMonoid Spinor→*physical 0 where
  toFun w:=ordered 0 w.toList
  map_one':=rfl
  map_mul' a b:=by simp [ordered,FreeMonoid.toList_mul]
def runWords : Words→ₐ[ℝ]physical 0 := MonoidAlgebra.lift ℝ (physical 0) (FreeMonoid Spinor) wordOp
lemma read_word (w:FreeMonoid Spinor) : reading w=tr 0 (wordOp w):=by
  have hh:=M2OrderedChannels.all_ordered_correlators w.toList.get (once w.toList.length)
  change _=tr 0 (ordered 0 w.toList)
  simpa only [reading,once_lab,List.map_get_finRange] using hh
/-- Linear extension of the actual normalized ordered point integrals. -/
def micro (x:Words):ℝ:=x.coeff.sum (fun w a=>a*reading w)
theorem micro_agrees (x:Words):micro x=tr 0 (runWords x):=by
  simp only [micro,read_word,runWords,MonoidAlgebra.lift_apply,Finsupp.sum,map_sum,map_smul,smul_eq_mul]
def singleWave (p:Spinor):Words:=MonoidAlgebra.single (FreeMonoid.of p) 1
lemma gen_eval (p:Spinor):runWords (singleWave p)=wave 0 p:=by
  change MonoidAlgebra.lift ℝ (physical 0) (FreeMonoid Spinor) wordOp (MonoidAlgebra.single (FreeMonoid.of p) 1)=_
  rw [MonoidAlgebra.lift_single,one_smul];change ordered 0 [p]=_
  simp [ordered]
lemma sub_eval (x y:Words):runWords (x-y)=runWords x-runWords y:=by
  apply Subtype.ext
  change ((physical 0).val.comp runWords) (x-y)=((physical 0).val.comp runWords) x-((physical 0).val.comp runWords) y
  exact map_sub _ _ _
theorem run_surjective:Function.Surjective runWords:=by
  have he:wave 0 (1,0)=physicalGen 0 .e:=by
    simp [wave,form];apply Subtype.ext;change (E-0-0:Ops)=E;abel
  have hf:wave 0 (0,1)= -(physicalGen 0 .f):=by
    simp [wave,form];apply Subtype.ext;change (0-0-F 0:Ops)= -F 0;abel
  have hh:wave 0 (1,1)=physicalGen 0 .e-physicalGen 0 .h-physicalGen 0 .f:=by simp [wave,form]
  let a:=singleWave (1,0)
  let b:=0-singleWave (0,1)
  have ea:runWords a=physicalGen 0 .e:=(gen_eval _).trans he
  have fb:runWords b=physicalGen 0 .f:=by
    dsimp [b];rw [sub_eval,map_zero,gen_eval,hf];apply Subtype.ext;change (0- -F 0:Ops)=F 0;abel
  have gen (i:Letter):∃w,runWords w=physicalGen 0 i:=by
    cases i with
    | e=>exact ⟨a,ea⟩
    | f=>exact ⟨b,fb⟩
    | h=>refine ⟨a-b-singleWave (1,1),?_⟩
         rw [sub_eval,sub_eval,ea,fb,gen_eval,hh];apply Subtype.ext
         change E-F 0-(E-H-F 0)=H;abel
  intro y;have hy:y∈Algebra.adjoin ℝ (Set.range (physicalGen 0)):=by rw [physical_generated];trivial
  induction hy using Algebra.adjoin_induction with
  | mem x hx=>obtain ⟨i,rfl⟩:=hx;exact gen i
  | algebraMap r=>exact ⟨algebraMap ℝ Words r,runWords.commutes r⟩
  | add x y _ _ hx hy=>obtain ⟨u,rfl⟩:=hx;obtain ⟨v,rfl⟩:=hy;exact ⟨u+v,map_add _ _ _⟩
  | mul x y _ _ hx hy=>obtain ⟨u,rfl⟩:=hx;obtain ⟨v,rfl⟩:=hy;exact ⟨u*v,map_mul _ _ _⟩
/-- A word combination is null precisely if every physically normalized ordered
two-block concatenation containing it has vanishing microscopic expectation. -/
def Invisible (a:Words):Prop:=∀b:Words,micro (a*b)=0
theorem invisible_iff (a:Words):Invisible a ↔ runWords a=0:=by
  constructor
  · intro h;apply physical_faithful;intro b;obtain ⟨w,rfl⟩:=run_surjective b
    simpa only [micro_agrees,map_mul] using h w
  · intro eq b;rw [micro_agrees,map_mul,eq,zero_mul,map_zero]
def nullIdeal : Ideal Words :=
  (RingHom.ker runWords.toRingHom).copy {a | Invisible a} (Set.ext fun a=>invisible_iff a)
lemma nullIdeal_ker : nullIdeal=RingHom.ker runWords.toRingHom := SetLike.ext (fun a=>invisible_iff a)
instance : nullIdeal.IsTwoSided:=by rw [nullIdeal_ker];infer_instance
set_option maxHeartbeats 600000 in
/-- The actual rank-two protected null-operator quotient, not the algebra of the full QFT,
is isomorphic to the independently presented Casimir −1 quantization. -/
def microscopicQuotient : (Words ⧸ nullIdeal) ≃ₐ[ℝ] physical 0 :=
  (Ideal.quotientEquivAlgOfEq ℝ nullIdeal_ker).trans (Ideal.quotientKerAlgEquivOfSurjective (f:=runWords) run_surjective)
@[simp] theorem microscopicQuotient_mk (w:Words):microscopicQuotient (Ideal.Quotient.mk nullIdeal w)=runWords w:=by
  change Ideal.quotientKerAlgEquivOfSurjective (f:=runWords) run_surjective
    (Ideal.quotientEquivAlgOfEq ℝ nullIdeal_ker (Ideal.Quotient.mk nullIdeal w))=_
  rw [Ideal.quotientEquivAlgOfEq_mk];rfl
#print axioms physical_faithful
#print axioms microscopicQuotient_mk
end
end AdS4CFT3.M2TraceRadical
