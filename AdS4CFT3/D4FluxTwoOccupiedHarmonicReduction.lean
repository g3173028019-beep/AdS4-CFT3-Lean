import AdS4CFT3.D4FluxTwoOccupiedGauge
import AdS4CFT3.D4FluxCSVectorPencil

/-! # Exact reduction of the genuinely mixed two-node harmonic equations

Two occupied distinct flux sites have a nonzero off-diagonal gauge
mixing coefficient. Diagonalize their *first-order* signed Chern–Simons
mass with a constant, pseudo-orthogonal node transformation. The angular
operator acts on both gauge nodes by the same connection since the two
background Gauss fluxes agree at each site. Thus any finite angular
pencil A⊗1+B⊗M has the precise resonance set of the two signed scalar
pencils A±qB, including possible truncations of its helicity rows.
This does not diagonalize the positive Higgs form by an ordinary
unitary rotation or treat coincident radii by dividing by zero. -/
noncomputable section
namespace AdS4CFT3.D4FluxTwoOccupiedHarmonicReduction
open Matrix Complex
open D4FluxTwoOccupiedGauge (Pair boost unboost mix kappa)
variable {n:ℕ}
abbrev Ang (n:ℕ):=Matrix (Fin n) (Fin n) ℂ
abbrev Vector (n:ℕ):=Fin n→ℂ
abbrev Doublet (n:ℕ):=Fin n→Pair
def pack (a b:ℝ) (u v:Vector n):Doublet n:=fun i=>boost a b (u i,v i)
def left (a b:ℝ) (p:Doublet n):Vector n:=fun i=>(unboost a b (p i)).1
def right (a b:ℝ) (p:Doublet n):Vector n:=fun i=>(unboost a b (p i)).2
def scalar (A B:Ang n) (q:ℂ):Ang n:=fun i j=>A i j+q*B i j
def coupled (A B:Ang n) (k a b:ℝ) (p:Doublet n) (i:Fin n):Pair:=
  (∑j:Fin n,(A i j*(p j).1+B i j*(mix k a b (p j)).1),
   ∑j:Fin n,(A i j*(p j).2+B i j*(mix k a b (p j)).2))
def Res (K:Ang n):Prop:=∃u:Vector n,u≠0 ∧ K.mulVec u=0
def Pole (A B:Ang n) (k a b:ℝ):Prop:=∃p:Doublet n,p≠0 ∧ coupled A B k a b p=0
theorem unpack {a b:ℝ} (h:a^2≠b^2) (p:Doublet n):
    pack a b (left a b p) (right a b p)=p := by
  funext i;exact (D4FluxTwoOccupiedGauge.inverse_boost h (p i)).2
theorem pack_zero {a b:ℝ} (h:a^2≠b^2) (u v:Vector n) :
    pack a b u v=0 ↔ u=0 ∧ v=0 := by
  constructor
  · intro eq
    have zero (i:Fin n):(u i,v i)=0:=by
      have t:=congrArg (unboost a b) (congrFun eq i)
      change unboost a b (boost a b (u i,v i))=unboost a b 0 at t
      rw [(D4FluxTwoOccupiedGauge.inverse_boost h _).1] at t
      simpa [unboost] using t
    exact ⟨funext (fun i=>congrArg Prod.fst (zero i)),funext (fun i=>congrArg Prod.snd (zero i))⟩
  · rintro ⟨rfl,rfl⟩;funext i;apply Prod.ext <;>simp [pack,boost]
theorem block_form (A B:Ang n) (k a b:ℝ) (u v:Vector n) :
    coupled A B k a b (pack a b u v)=
      pack a b ((scalar A B (kappa k a b)).mulVec u) ((scalar A B (-(kappa k a b:ℝ):ℝ)).mulVec v) := by
  funext i
  have q (j:Fin n):mix k a b (pack a b u v j)=
      boost a b (((kappa k a b:ℝ):ℂ)*u j,-((kappa k a b:ℝ):ℂ)*v j):=D4FluxTwoOccupiedGauge.intertwine .. 
  apply Prod.ext
  all_goals
    simp only [coupled]
    simp_rw [q]
    simp only [pack,boost,Matrix.mulVec,dotProduct,scalar,Complex.ofReal_neg,Finset.mul_sum]
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro j _;ring
theorem separated {a b:ℝ} (h:a^2≠b^2) (A B:Ang n) (k:ℝ) :
    Pole A B k a b ↔ Res (scalar A B (kappa k a b)) ∨ Res (scalar A B (-(kappa k a b:ℝ):ℝ)) := by
  constructor
  · rintro ⟨p,nonzero,eq⟩
    let u:=left a b p;let v:=right a b p
    have repr:pack a b u v=p:=unpack h p
    rw [←repr,block_form] at eq
    obtain ⟨U,V⟩:=(pack_zero h ..).mp eq
    by_cases z:u=0
    · right;exact ⟨v,fun t=>nonzero (repr.symm.trans ((pack_zero h ..).mpr ⟨z,t⟩)),V⟩
    · left;exact ⟨u,z,U⟩
  · rintro (⟨u,N,U⟩|⟨v,N,V⟩)
    · refine ⟨pack a b u 0,fun e=>N ((pack_zero h ..).mp e).1,?_⟩
      rw [block_form];apply (pack_zero h ..).mpr;exact ⟨U,Matrix.mulVec_zero _⟩
    · refine ⟨pack a b 0 v,fun e=>N ((pack_zero h ..).mp e).2,?_⟩
      rw [block_form];apply (pack_zero h ..).mpr;exact ⟨Matrix.mulVec_zero _,V⟩
end AdS4CFT3.D4FluxTwoOccupiedHarmonicReduction
#print axioms AdS4CFT3.D4FluxTwoOccupiedHarmonicReduction.separated
