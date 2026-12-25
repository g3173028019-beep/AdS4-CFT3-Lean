import AdS4CFT3.GlobalKillingSpinors
import AdS4CFT3.D4GoldstinoProfiles
/-! The source of the triplets is the actual previously proved Freund--Rubin
Killing-spinor space, not an independent SU(3) character with the same size.
The six Hopf-neutral Fock coefficients are the six components of a constant
complex bivector. Reality fixes one triplet in terms of the other. -/
noncomputable section
namespace AdS4CFT3.D4KillingBivectors
open HopfClifford HopfSpinCover HopfMajorana D4GoldstinoProfiles
def pair : Fin 6→State:=![{0,1},{0,2},{1,2},{0,3},{1,3},{2,3}]
def slot (s:State):Option (Fin 6):=if s=pair 0 then some 0 else if s=pair 1 then some 1 else
 if s=pair 2 then some 2 else if s=pair 3 then some 3 else if s=pair 4 then some 4 else if s=pair 5 then some 5 else none
def rev (i:Fin 6):Fin 6:=i.rev
theorem labels : (∀j,slot (pair j)=some j) ∧ (∀s,slot s=none↔s.card≠2) ∧
 (∀s j,slot s=some j→s=pair j) ∧ (∀s,slot s=none→slot sᶜ=none) ∧
 (∀j,(pair j)ᶜ=pair (rev j) ∧ dualSign (pair j)= ![-1,1,-1,-1,1,-1] j) := by decide
def coeff (a b:Z):Fin 6→ℂ:=![star (a 2),-star (a 1),star (a 0),star (b 0),star (b 1),star (b 2)]
def biv (a b:Z):Spinor:=fun s=>(slot s).elim 0 (coeff a b)
theorem at_pair (a b:Z) (i:Fin 6):biv a b (pair i)=coeff a b i:=by simp [biv,labels.1]
def A (v:Spinor):Z:=![star (v (pair 2)),-star (v (pair 1)),star (v (pair 0))]
def B (v:Spinor):Z:=![star (v (pair 3)),star (v (pair 4)),star (v (pair 5))]
theorem inverse (a b:Z):A (biv a b)=a ∧ B (biv a b)=b:=by
 constructor <;> funext i <;> fin_cases i <;> simp [A,B,at_pair,coeff]
theorem neutral (a b:Z) (g:Circle):spinLift g (biv a b)=biv a b:=by
 funext s;change (g:ℂ)^weight s*biv a b s=biv a b s
 cases h:slot s with
 | none=>simp [biv,h]
 | some j=>have H:s.card=2:=by by_contra ne;have e:slot s=none:=(labels.2.1 s).2 ne;rw [e] at h;contradiction
           simp [weight,H]
theorem fixed (k:ℕ) [NeZero k] (a b:Z):biv a b∈fixedChiral k 0:=by
 apply (support_iff _ _ _).2;intro s hs
 have h:slot s=none:=by
  apply (labels.2.1 s).2;intro h;apply hs
  simp [allowed,weight,h]
 simp [biv,h]
theorem reconstruct (k:ℕ) [NeZero k] (hk:2<k) (v:Spinor) (hv:v∈fixedChiral k 0):
 biv (A v) (B v)=v:=by
 funext s;cases h:slot s with
 | none=>
  have z:s∉allowed k 0:=by rw [standard_weights,ABJM.spin_weight_criterion hk];exact (labels.2.1 s).1 h
  rw [(support_iff _ _ _).1 hv s z];simp [biv,h]
 | some i=>
  obtain rfl:=labels.2.2.1 s i h;rw [at_pair]
  fin_cases i <;> simp [A,B,coeff]
theorem real_action (a b:Z):charge (biv a b)=biv (-bar b) (-bar a):=by
 funext s;cases h:slot s with
 | none=>have c:=labels.2.2.2.1 s h;simp [charge,biv,h,c]
 | some i=>
  obtain rfl:=labels.2.2.1 s i h
  change (dualSign (pair i):ℂ)*star (biv a b (pair i)ᶜ)=biv (-bar b) (-bar a) (pair i)
  rw [(labels.2.2.2.2 i).1,(labels.2.2.2.2 i).2,at_pair,at_pair]
  fin_cases i <;> norm_num [rev,coeff,bar]
theorem real_condition (a b:Z):charge (biv a b)=biv a b ↔ b= -bar a:=by
 rw [real_action];constructor
 · intro e;have E:=congrArg B e;rw [(inverse _ _).2,(inverse _ _).2] at E;exact E.symm
 · rintro rfl
   have u: -bar (-bar a)=a:=by funext i;simp [bar]
   rw [u]
theorem sphere_classification (R:ℝ) (k:ℕ) [NeZero k] (hk:2<k) (ψ:Gravity.SevenSphere→Spinor):
 LensKillingSpinors.Physical R k 0 ψ ↔ ∃a:Z,∀s,ψ s=biv a (-bar a):=by
 rw [LensKillingSpinors.physical_iff];constructor
 · rintro ⟨const,h⟩;obtain ⟨hx,hr⟩:=(majorana_iff _ _).1 h
   have e:=reconstruct k hk _ hx;have r:=((real_condition _ _).1 (by rw [e,hr]))
   exact ⟨A (ψ LensKillingSpinors.base),fun s=>(const s).trans (by rw [←r];exact e.symm)⟩
 · rintro ⟨a,ha⟩;refine ⟨fun s=>(ha s).trans (ha _).symm,?_⟩
   rw [ha,majorana_iff];exact ⟨fixed _ _ _,(real_condition _ _).2 rfl⟩
theorem bulk_sources (L:ℝ) (k:ℕ) [NeZero k] (hk:2<k) (ψ:GlobalKillingSpinors.Field):
 GlobalKillingSpinors.ProductKilling L k 0 ψ ↔ ∃a:GravitinoClifford.Fiber→Z,
    ∀p s i,ψ p s i=biv (a i) (-bar (a i)):=by
 rw [GlobalKillingSpinors.product_iff];constructor
 · rintro ⟨ex,int⟩
   choose a ha using fun i=>(sphere_classification (2*L) k hk _).1 (int i)
   exact ⟨a,fun p s i=>(congrFun (ex p s) i).trans (ha i s)⟩
 · rintro ⟨a,h⟩;refine ⟨fun p s=>funext fun i=>(h p s i).trans (h 0 s i).symm,?_⟩
   intro i;apply (sphere_classification (2*L) k hk _).2;exact ⟨a i,fun t=>h 0 t i⟩
end AdS4CFT3.D4KillingBivectors
#print axioms AdS4CFT3.D4KillingBivectors.bulk_sources
