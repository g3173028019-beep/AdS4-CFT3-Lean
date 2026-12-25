import AdS4CFT3.D4FluxFirstExcitedLetterContent

/-! # The first relative U(1) index coefficient from Pauli-respecting modes

Keep the two orientations and two physical flavors of both scalar
and fermion. Commuting species have arbitrary occupations; each
fermionic component has occupation 0 or 1. No derivative survives
at this order by the finite-rank letter bound. Solving the abelian
Gauss constraint and actual letter degree gives exactly two finite
families, without inserting the anticipated index answer by hand.
The zero-charge case is included: its putative fermion family is
empty, while its ordinary bidoublet mesons remain. -/
namespace AdS4CFT3.D4FluxAbelianFirstFockSpace
@[ext] structure Fock where
  a:ℕ
  b:ℕ
  c:ℕ
  d:ℕ
  fa:Bool
  fb:Bool
  fc:Bool
  fd:Bool
  deriving DecidableEq
def positiveF (f:Fock):ℕ:=f.fa.toNat+f.fb.toNat
def negativeF (f:Fock):ℕ:=f.fc.toNat+f.fd.toNat
def charge (f:Fock):ℤ:=(f.a:ℤ)+f.b+positiveF f-f.c-f.d-negativeF f
def degree2 (f:Fock):ℕ:=f.a+f.b+f.c+f.d+3*(positiveF f+negativeF f)
def allowed (p:ℕ) (f:Fock):Prop:=charge f=p ∧ degree2 f=p+2
abbrev First (p:ℕ):={f:Fock//allowed p f}
def Bosonic (p:ℕ) (f:Fock):Prop:=f.a+f.b=p+1 ∧ f.c+f.d=1 ∧ positiveF f=0 ∧ negativeF f=0
def Fermionic (p:ℕ) (f:Fock):Prop:=f.a+f.b+1=p ∧ f.c+f.d=0 ∧ positiveF f=1 ∧ negativeF f=0
theorem split (p:ℕ) (f:Fock):allowed p f ↔ Bosonic p f ∨ Fermionic p f := by
  unfold allowed charge degree2 Bosonic Fermionic;omega
abbrev Labels (p:ℕ):=(Fin (p+2)×Bool)⊕(Fin p×Bool)
def boson {p:ℕ} (u:Fin (p+2)) (v:Bool):Fock:=
  ⟨u.val,p+1-u.val,if v then 1 else 0,if v then 0 else 1,false,false,false,false⟩
def fermion {p:ℕ} (u:Fin p) (v:Bool):Fock:=⟨u.val,p-1-u.val,0,0,v,!v,false,false⟩
theorem boson_ok {p:ℕ} (u:Fin (p+2)) (v:Bool):allowed p (boson u v) := by
  apply (split ..).mpr;left;cases v <;>simp [Bosonic,boson,positiveF,negativeF] <;>omega
theorem fermion_ok {p:ℕ} (u:Fin p) (v:Bool):allowed p (fermion u v) := by
  apply (split ..).mpr;right;cases v <;>simp [Fermionic,fermion,positiveF,negativeF] <;>omega
def represent (p:ℕ):Labels p→First p
  | .inl (u,v)=>⟨boson u v,boson_ok u v⟩
  | .inr (u,v)=>⟨fermion u v,fermion_ok u v⟩
theorem independent (p:ℕ):Function.Injective (represent p) := by
  rintro (⟨u,a⟩|⟨u,a⟩) (⟨v,b⟩|⟨v,b⟩) e
  all_goals have eq:=congrArg Subtype.val e
  · have x: u=v:=Fin.ext (congrArg Fock.a eq)
    have y:=congrArg Fock.c eq
    cases a <;>cases b <;>simp [represent,boson,x] at y ⊢
  · have x:=congrArg (fun f:Fock=>f.c+f.d) eq
    cases a <;>simp [represent,boson,fermion] at x
  · have x:=congrArg (fun f:Fock=>f.c+f.d) eq
    cases b <;>simp [represent,boson,fermion] at x
  · have x:u=v:=Fin.ext (congrArg Fock.a eq)
    have y:a=b:=congrArg Fock.fa eq;rw [x,y]
theorem complete (p:ℕ):Function.Surjective (represent p) := by
  rintro ⟨f,h⟩;rcases (split p f).mp h with h|h
  · obtain ⟨a,b,ff,rr⟩:=h
    let u:Fin (p+2):=⟨f.a,by omega⟩
    have ff0:f.fa=false ∧ f.fb=false:=by cases x:f.fa <;>cases y:f.fb <;>simp [positiveF,x,y] at ff ⊢
    have rr0:f.fc=false ∧ f.fd=false:=by cases x:f.fc <;>cases y:f.fd <;>simp [negativeF,x,y] at rr ⊢
    by_cases w:f.c=1
    · refine ⟨.inl (u,true),Subtype.ext ?_⟩
      change boson u true=f;apply Fock.ext <;>simp [boson,u,ff0.1,ff0.2,rr0.1,rr0.2] <;>omega
    · refine ⟨.inl (u,false),Subtype.ext ?_⟩
      change boson u false=f;apply Fock.ext <;>simp [boson,u,ff0.1,ff0.2,rr0.1,rr0.2] <;>omega
  · obtain ⟨a,b,ff,rr⟩:=h
    let u:Fin p:=⟨f.a,by omega⟩
    have ff0:(!f.fa)=f.fb:=by cases x:f.fa <;>cases y:f.fb <;>simp [positiveF,x,y] at ff ⊢
    have rr0:f.fc=false ∧ f.fd=false:=by cases x:f.fc <;>cases y:f.fd <;>simp [negativeF,x,y] at rr ⊢
    refine ⟨.inr (u,f.fa),Subtype.ext ?_⟩
    change fermion u f.fa=f;apply Fock.ext <;>simp [fermion,u,ff0,rr0.1,rr0.2] <;>omega
noncomputable def occupation (p:ℕ):Labels p≃First p:=Equiv.ofBijective _ ⟨independent p,complete p⟩
noncomputable instance finite (p:ℕ):Fintype (First p):=Fintype.ofEquiv _ (occupation p)
end AdS4CFT3.D4FluxAbelianFirstFockSpace
#print axioms AdS4CFT3.D4FluxAbelianFirstFockSpace.occupation
