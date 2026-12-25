import AdS4CFT3.HydroElectricRNDyonicPolarSourceRotation
/-!
# Finite-k dyonic electromagnetic Dirichlet conditions change the energy readout

Take the two independent current/induction polarizations after their
Ward constraints. At a regular pure-electric boundary point suppose the
bulk solution graph is J=A b+V h, T=W b+S h, with h the metric source.
The same Einstein metric gives the same bare Brown–York observable on
an individually dualized solution, but holding *rotated* induction
fixed selects a different solution. The resulting energy correction
and the exact criterion for a transformed homogeneous EM mode are
computed here; no finite-k value of the pure-electric response is fitted.
-/
noncomputable section
set_option maxHeartbeats 350000
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.PolarDuality
namespace EnergyGraph
abbrev V:=Fin 2→ℂ
structure M where
  a:ℂ
  b:ℂ
  c:ℂ
  d:ℂ
def act (A:M) (v:V) (i:Fin 2):ℂ:=if i=0 then A.a*v 0+A.b*v 1 else A.c*v 0+A.d*v 1
def det (A:M):ℂ:=A.a*A.d-A.b*A.c
def solve (A:M) (v:V) (i:Fin 2):ℂ:=
  if i=0 then (A.d*v 0-A.b*v 1)/det A else (-A.c*v 0+A.a*v 1)/det A

theorem inverse_at (A:M) (nz:det A≠0) (v:V):
    act A (solve A v)=v ∧ solve A (act A v)=v:=by
  constructor <;>ext i <;>fin_cases i <;>norm_num [act,solve] <;>
    field_simp [nz] <;>unfold det <;>ring

structure Block where
  ee:M
  mix:V
  energyX:ℂ
  energyY:ℂ
  energyH:ℂ
def J (a:Block) (x:V) (h:ℂ) (i:Fin 2):ℂ:=act a.ee x i+h*a.mix i
def T (a:Block) (x:V) (h:ℂ):ℂ:=a.energyX*x 0+a.energyY*x 1+a.energyH*h
def P (a:Block) (c s:ℂ):M:=⟨c-s*a.ee.a,-s*a.ee.b,-s*a.ee.c,c-s*a.ee.d⟩
def R (a:Block) (c s:ℂ):M:=⟨c*a.ee.a+s,c*a.ee.b,c*a.ee.c,c*a.ee.d+s⟩

/-- x is the original boundary induction. The external source y is
the *rotated* induction, rather than the unrotated x. -/
def graph (a:Block) (c s:ℂ) (y:V) (h:ℂ) (j:V) (e:ℂ):Prop:=
  ∃x:V,y=(fun i=>c*x i-s*J a x h i) ∧
    j=(fun i=>c*J a x h i+s*x i) ∧ e=T a x h
def originalSource (a:Block) (c s:ℂ) (y:V) (h:ℂ):V:=
  solve (P a c s) (fun i=>y i+s*h*a.mix i)

theorem source_row (a:Block) (c s:ℂ) (x:V) (h:ℂ) (i:Fin 2):
    c*x i-s*J a x h i=act (P a c s) x i-s*h*a.mix i ∧
    c*J a x h i+s*x i=act (R a c s) x i+c*h*a.mix i:=by
  fin_cases i <;>simp [J,P,R,act] <;>constructor <;>ring

theorem constitutive_graph (a:Block) (c s:ℂ) (nz:det (P a c s)≠0) (y:V) (h:ℂ) (j:V) (e:ℂ):
    let x:=originalSource a c s y h
    graph a c s y h j e ↔
      j=(fun i=>act (R a c s) x i+c*h*a.mix i) ∧ e=T a x h:=by
  let x:=originalSource a c s y h
  have I:act (P a c s) x=(fun i=>y i+s*h*a.mix i):=(inverse_at _ nz _).1
  constructor
  · rintro ⟨v,src,cur,ener⟩
    have M:act (P a c s) v=(fun i=>y i+s*h*a.mix i):=by
      funext i;have u:=congrFun src i
      change y i=c*v i-s*J a v h i at u;rw [(source_row ..).1] at u
      linear_combination (norm:=ring) -u
    have X:v=x:=by rw [←(inverse_at _ nz v).2,M];rfl
    rw [X] at cur ener
    exact ⟨cur.trans (funext fun i=>(source_row ..).2),ener⟩
  · rintro ⟨cur,ener⟩;refine ⟨x,?_,cur.trans (funext fun i=>(source_row ..).2.symm),ener⟩
    funext i;rw [(source_row ..).1,congrFun I i];ring

def energyCorrection (a:Block) (c s:ℂ):ℂ:=
  s*(a.energyX*solve (P a c s) a.mix 0+a.energyY*solve (P a c s) a.mix 1)
theorem energy_schur (a:Block) (c s:ℂ) (nz:det (P a c s)≠0) (h:ℂ) (j:V) (e:ℂ)
    (measured:graph a c s 0 h j e):
    e=(a.energyH+energyCorrection a c s)*h:=by
  have eq:=((constitutive_graph a c s nz 0 h j e).mp measured).2
  rw [eq];unfold T originalSource energyCorrection
  norm_num [solve];ring

theorem rotated_kernel (a:Block) (c s:ℂ):
    (∃v:V,v≠0 ∧ act (P a c s) v=0) ↔ det (P a c s)=0:=by
  let A:=P a c s
  change (∃v:V,v≠0 ∧ act A v=0) ↔ det A=0
  constructor
  · rintro ⟨v,N,H⟩;by_contra nz
    have Z:solve A 0=0:=by funext i;fin_cases i <;>simp [solve]
    apply N
    calc v=solve A (act A v):=(inverse_at A nz v).2.symm
         _=0:=by rw [H,Z]
  · intro D;change det A=0 at D
    by_cases u:A.a=0
    · by_cases w:A.b=0
      · by_cases z:A.d=0
        · refine ⟨![0,1],fun e=>one_ne_zero (congrFun e 1),?_⟩
          funext i;fin_cases i <;>simp [act,u,w,z]
        · refine ⟨![-A.d,A.c],fun e=>z (neg_eq_zero.mp (congrFun e 0)),?_⟩
          funext i;fin_cases i <;>norm_num [act,u,w] <;>ring
      · refine ⟨![-A.b,A.a],fun e=>w (neg_eq_zero.mp (congrFun e 0)),?_⟩
        funext i;fin_cases i <;>norm_num [act] <;>unfold det at D <;>first | (ring; done) | linear_combination (norm:=ring) D
    · refine ⟨![-A.b,A.a],fun e=>u (congrFun e 1),?_⟩
      funext i;fin_cases i <;>norm_num [act] <;>unfold det at D <;>first | (ring; done) | linear_combination (norm:=ring) D

theorem homogeneous_observable (a:Block) (c s:ℂ) (unit:c^2+s^2=1) (sing:det (P a c s)=0):
    ∃j:V,∃e:ℂ,j≠0 ∧ graph a c s 0 0 j e:=by
  obtain ⟨v,N,K⟩:=(rotated_kernel a c s).mpr sing
  let j:=fun i=>c*J a v 0 i+s*v i
  have B (i:Fin 2):c*v i-s*J a v 0 i=0:=by rw [(source_row ..).1,congrFun K i];simp
  refine ⟨j,T a v 0,?_,⟨v,funext fun i=>(B i).symm,rfl,rfl⟩⟩
  intro H;apply N;funext i
  have Y:=congrFun H i;change c*J a v 0 i+s*v i=0 at Y
  change v i=0;linear_combination (norm:=ring) c*B i+s*Y-v i*unit

end EnergyGraph
end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.PolarDuality
