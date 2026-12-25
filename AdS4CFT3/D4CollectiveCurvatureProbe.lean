import AdS4CFT3.D4CollectiveCurvatureWard

/-! # Which color curvatures are unobservable to the quartet?

The differential Ward identity is not vacuous on simultaneous
covariant equations and commutators. We construct ordered two-jets
realizing arbitrary external bifundamental colors, at prescribed
rank-two curvature in a chosen spacetime plane. Every such test is
divergence-free exactly for central left and right curvature. This
classifies the defect of the minimal kinetic ansatz, not all possible
current improvements in interacting ABJM theory. -/
noncomputable section
namespace AdS4CFT3.D4CollectiveCurvatureProbe
open D4CollectiveCurrentJets
open D4CollectiveSupercurrentColor (Color epsilon entries)
open D4CollectiveCurvatureWard

theorem nondegenerate {A : Color} (h : ∀ B,epsilon A B=0) : A=0 := by
  have a:=h (Matrix.single 1 1 1);have b:=h (Matrix.single 1 0 1)
  have c:=h (Matrix.single 0 1 1);have d:=h (Matrix.single 0 0 1)
  simp [entries,Matrix.single] at a b c d
  ext i j;fin_cases i <;> fin_cases j <;> assumption

theorem separated {A B : Color} (h : ∀ X,epsilon A X=epsilon B X) : A=B := by
  apply sub_eq_zero.mp;apply nondegenerate;intro X
  convert sub_eq_zero.mpr (h X) using 1
  simp [entries];ring

theorem infinitesimal_scalar {l r : Color} (e : ∀ A B,defect l r A B=0) (A : Color) :
    act l r A=(traceCharge l r/2) • A := by
  apply separated;intro B
  have h:=e A B;rw [subtract_trace] at h
  have q:epsilon ((traceCharge l r/2) • A) B=(traceCharge l r/2)*epsilon A B := by
    simp [entries,smul_eq_mul];ring
  rw [q];linear_combination h/2

/-- All bilinear color experiments are insensitive to (l,r) iff
both field strengths are separately central, not merely conjugate
or equal. In particular the diagonal nonabelian subgroup is seen. -/
theorem invisible_iff (l r : Color) :
    (∀ A B,defect l r A B=0) ↔ ∃ s t : ℂ,l=s • (1:Color) ∧ r=t • (1:Color) := by
  constructor
  · intro h
    let a:=traceCharge l r/2
    have hr0:l-r=a • (1:Color) := by simpa [act,a] using infinitesimal_scalar h (1:Color)
    have hl:l=a • (1:Color)+r:=sub_eq_iff_eq_add.mp hr0
    have comm (A : Color) : Commute A r := by
      have q:=infinitesimal_scalar h A
      change l*A-A*r=a • A at q
      rw [hl,Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul] at q
      change A*r=r*A;exact (add_left_cancel (sub_eq_iff_eq_add.mp q)).symm
    obtain ⟨t,ht⟩:=Matrix.mem_range_scalar_of_commute_single (M:=r) (fun i j _=>comm _)
    have hr:r=t • (1:Color) := by
      rw [← ht];ext i j
      by_cases e:i=j
      · subst j;simp [Matrix.scalar_apply,Matrix.one_apply]
      · simp [Matrix.scalar_apply,Matrix.one_apply,e]
    refine ⟨a+t,t,?_,hr⟩
    rw [hl,hr,add_smul]
  · rintro ⟨s,t,rfl,rfl⟩;exact abelian s t

/-- Curvature in the (2,0) spin-coordinate plane, antisymmetrized
with the commutator convention of the local Ward identity. -/
def plane (L : Color) : Strength := fun a b=>
  if a=2 ∧ b=0 then L else if a=0 ∧ b=2 then -L else 0

def scalarJet (A X : Color) : ColorJet := fun i j=>
  ⟨A i j,0,fun a b=>if a=2 ∧ b=0 then X i j/2 else
    if a=0 ∧ b=2 then -(X i j/2) else 0⟩

def spinJet (B Y : Color) : ColorJet := fun i j=>
  ⟨B i j,0,fun a b=>if a=2 ∧ b=0 then Y i j else 0⟩

def vac : ColorJet := fun _ _=>⟨0,0,0⟩

@[simp] theorem value_scalar (A X : Color) : value (scalarJet A X)=A:=rfl
@[simp] theorem value_spin (A X : Color) : value (spinJet A X)=A:=rfl
@[simp] theorem value_vac : value vac=(0:Color):=rfl

theorem satisfy_matter (A X B Y : Color) : Matter (scalarJet A X) (spinJet B Y) vac := by
  intro i j k m
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp [wave_operators,scalarJet]
  · simp [dirac₀,vac,spinJet]
  · simp [dirac₁,vac,spinJet]
  · intro a;simp [prolong₀,vac,spinJet]
  · intro a;simp [prolong₁,vac,spinJet]

theorem scalar_commutator (l r A : Color) :
    Bifundamental (plane l) (plane r) (scalarJet A (act l r A)) := by
  intro a b;ext i j
  fin_cases a <;> fin_cases b <;>
    simp [flux,scalarJet,plane,curvature,act,value_scalar] <;> ring

theorem spinor_commutator (l r B : Color) :
    Bifundamental (plane l) (plane r) (spinJet B (act l r B)) := by
  intro a b;ext i j
  fin_cases a <;> fin_cases b <;>
    simp [flux,spinJet,plane,curvature,act,value_spin] <;> ring

theorem vac_commutator (l r : Color) :
    Bifundamental (plane l) (plane r) vac := by
  intro a b
  rw [value_vac];simp [act];ext i j;simp [flux,vac,curvature]

/-- Prescribed curvature and arbitrary A,B can be tested without
leaving the symmetric scalar wave equation or either first
prolongation of the spinor Dirac equation. -/
theorem realization (l r A B : Color) :
    ∃ f u v : ColorJet,
      Matter f u v ∧ Bifundamental (plane l) (plane r) f ∧
        Bifundamental (plane l) (plane r) u ∧ Bifundamental (plane l) (plane r) v ∧
        value f=A ∧ value u=B ∧ value v=0 ∧
        polarized f u v 0=3*defect l r A B ∧ polarized f u v 1=0 := by
  let f:=scalarJet A (act l r A)
  let u:=spinJet B (act l r B)
  have E:=satisfy_matter A (act l r A) B (act l r B)
  have F:=scalar_commutator l r A;have U:=spinor_commutator l r B;have V:=vac_commutator l r
  refine ⟨f,u,vac,E,F,U,V,rfl,rfl,rfl,?_⟩
  have q:=covariant_residue E F U V
  change polarized f u vac 0=_ ∧ polarized f u vac 1=_
  have h: value vac=(0:Color):=rfl
  have ha: value f=A:=rfl
  have hb: value u=B:=rfl
  change polarized f u vac 0=_ ∧ polarized f u vac 1=_ at q
  simpa [f,u,plane,defect,entries,act] using q

/-- A statement about the actual color-contracted current, not just
one about a formal curvature insertion. -/
def invisible (l r : Color) : Prop :=
  ∀ f u v : ColorJet,Matter f u v →
    Bifundamental (plane l) (plane r) f → Bifundamental (plane l) (plane r) u →
    Bifundamental (plane l) (plane r) v → ∀ i,polarized f u v i=0

theorem experiments_classify (l r : Color) :
    invisible l r ↔ ∃ s t : ℂ,l=s • (1:Color) ∧ r=t • (1:Color) := by
  rw [← invisible_iff]
  constructor
  · intro h A B
    obtain ⟨f,u,v,E,F,U,V,_,_,_,e,_⟩:=realization l r A B
    have z:=h f u v E F U V 0
    rw [e] at z
    exact (mul_eq_zero.mp z).resolve_left (by norm_num)
  · intro h f u v E F U V i
    have q:=covariant_residue E F U V
    have hz (A B : Color) : defect 0 0 A B=0 := by simp [defect,act,entries]
    simp [plane,h,hz] at q
    fin_cases i;exact q.1;exact q.2

theorem noncentral_on_shell_failure :
    ∃ l f u v,Matrix.trace l=0 ∧ Matter f u v ∧
      Bifundamental (plane l) (plane 0) f ∧ Bifundamental (plane l) (plane 0) u ∧
      Bifundamental (plane l) (plane 0) v ∧ polarized f u v 0=6 := by
  obtain ⟨l,A,B,T,H⟩:=traceless_witness
  obtain ⟨f,u,v,E,F,U,V,_,_,_,q,_⟩:=realization l 0 A B
  refine ⟨l,f,u,v,T,E,F,U,V,?_⟩
  rw [q,H];norm_num

end AdS4CFT3.D4CollectiveCurvatureProbe
#print axioms AdS4CFT3.D4CollectiveCurvatureProbe.experiments_classify
#print axioms AdS4CFT3.D4CollectiveCurvatureProbe.noncentral_on_shell_failure
