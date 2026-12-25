import AdS4CFT3.D4VacuumGaugeResolvedResponse
import AdS4CFT3.D4VacuumSeparatingFlavorSmear

/-! # Degenerate moment eigenvalues: project onto a coincident stack

At mixed strata a color tag cannot isolate individual coincident branes.
Not dividing by any vanishing eigenvalue difference yields well-defined
cluster tags for *every* finite rank and spectrum. They recover the entire
matrix block between two stacks: its norm sums all cross-stack pairs without
choosing a spurious basis inside a degenerate eigenspace. -/
noncomputable section
namespace AdS4CFT3.D4VacuumClusterMatterProjectors
open Matrix
open D4VacuumSpectralColorTags (Smear interpolate selector hadj level momentL momentR)
open D4VacuumMatterVariation (Field Tensor size)
open D4VacuumGaugeResolvedResponse (cut)
open D4CollectiveCSDiagonalVacua (V)
open ABJM (ColorMatrix UN hilbertSchmidtSq)
def others {n : ℕ} (w:Fin n→ℂ) (i:Fin n):List (Fin n) :=
  (List.ofFn id).filter (fun j=>w j≠w i)
def cluster {n : ℕ} (w:Fin n→ℂ) (i:Fin n) (H:ColorMatrix n):ColorMatrix n:=interpolate w i H (others w i)
def projection {n : ℕ} (w:Fin n→ℂ) (i:Fin n):ColorMatrix n:=
  diagonal (fun k=>if w k=w i then 1 else 0)
theorem normalized {n : ℕ} (w:Fin n→ℂ) (i k:Fin n) (e:w k=w i) (ls:List (Fin n))
    (outside:∀j,j∈ls→w j≠w i) : selector w i k ls=1 := by
  induction ls with
  | nil=>rfl
  | cons j js ih=>
    have d:w j≠w i:=outside j (by simp)
    have ne:j≠i:=fun h=>d (congrArg w h)
    have δ:w i-w j≠0:=sub_ne_zero.mpr (Ne.symm d)
    have rest:=ih (fun a h=>outside a (by simp [h]))
    simp [selector,ne,e,δ,rest]
theorem membership {n : ℕ} (w:Fin n→ℂ) (i j:Fin n) : j∈others w i ↔ w j≠w i := by
  simp [others,List.mem_ofFn]
theorem at_vacuum {n : ℕ} (w:Fin n→ℂ) (i:Fin n) : cluster w i (diagonal w)=projection w i := by
  rw [cluster,D4VacuumSpectralColorTags.interpolate_diagonal,projection]
  congr 1;funext k;by_cases e:w k=w i
  · rw [if_pos e];exact normalized w i k e _ (fun j h=>(membership ..).mp h)
  · rw [if_neg e];exact D4VacuumSpectralColorTags.selected_other w (fun h=>e (congrArg w h)) _ ((membership ..).mpr e)
theorem equivariant {n : ℕ} (w:Fin n→ℂ) (i:Fin n) (u:UN n) (H:ColorMatrix n) :
    cluster w i (hadj u H)=hadj u (cluster w i H) := D4VacuumSpectralColorTags.covariance .. 
theorem same_projection {n : ℕ} (w:Fin n→ℂ) {i j:Fin n} (e:w i=w j) :
    projection w i=projection w j := by rw [projection,projection,e]
theorem kills_complement {n : ℕ} (w:Fin n→ℂ) {i j:Fin n} (e:w i≠w j) :
    projection w i*projection w j=0 := by
  simp only [projection,Matrix.diagonal_mul_diagonal]
  ext p q;by_cases eq:p=q
  · subst q;by_cases hi:w p=w i
    · have hj:w p≠w j:=fun h=>e (hi.symm.trans h);simp [hi,hj,e]
    · simp [hi]
  · simp [Matrix.diagonal_apply_ne _ eq]
theorem selects_own {n : ℕ} (w:Fin n→ℂ) (i:Fin n) : projection w i*projection w i=projection w i := by
  simp only [projection,Matrix.diagonal_mul_diagonal]
  congr 1;funext k;split_ifs <;> simp
theorem between {n : ℕ} (w:Fin n→ℂ) (i j:Fin n) (T:Tensor n) (a b c:Fin 4) (p q:Fin n) :
    cut (projection w i) (projection w j) T a b c p q=
      if w p=w i ∧ w q=w j then T a b c p q else 0 := by
  by_cases l:w p=w i <;> by_cases r:w q=w j <;> simp [cut,projection,Matrix.mul_diagonal,Matrix.diagonal_mul,l,r]
theorem reads_block {n : ℕ} (w:Fin n→ℂ) (i j:Fin n) (T:Tensor n) :
    size (cut (cluster w i (diagonal w)) (cluster w j (diagonal w)) T)=
      ∑a,∑b,∑c,∑p,∑q,if w p=w i ∧ w q=w j then Complex.normSq (T a b c p q) else 0 := by
  simp only [at_vacuum,size,hilbertSchmidtSq,between,apply_ite,Complex.normSq_zero]

/-- A calibration which labels the whole aligned stack rather than separating
coincident branes always exists; no freeness of the Higgs stratum is assumed. -/
theorem calibrated {n : ℕ} (v:Fin n→V) :
    ∃s:Smear,∀i j,level s (v i)=level s (v j) ↔ D4CollectiveHiggsGram.gap (v i) (v j)=0 := by
  classical
  let X:=Set.range (fun i=>D4VacuumSeparatingFlavorSmear.gram (v i))
  letI : Fintype X:=Fintype.ofFinite X
  let e:=Fintype.equivFin X
  let rep (x:X):Fin n:=Classical.choose x.property
  have gives (x:X) : D4VacuumSeparatingFlavorSmear.gram (v (rep x))=x.val:=Classical.choose_spec x.property
  let r (a:Fin (Fintype.card X)):=v (rep (e.symm a))
  have distinct (a b:Fin (Fintype.card X)) (d:a≠b) : D4CollectiveHiggsGram.gap (r a) (r b)≠0:=by
    intro z
    have eq: D4VacuumSeparatingFlavorSmear.gram (r a)=D4VacuumSeparatingFlavorSmear.gram (r b):=
      (D4VacuumSeparatingFlavorSmear.gram_iff ..).mpr ((D4CollectiveHiggsGram.signature ..).mp z)
    change D4VacuumSeparatingFlavorSmear.gram (v (rep (e.symm a)))=
      D4VacuumSeparatingFlavorSmear.gram (v (rep (e.symm b))) at eq
    rw [gives,gives] at eq;exact d (e.symm.injective (Subtype.ext eq))
  obtain ⟨s,inj⟩:=D4VacuumSeparatingFlavorSmear.separate r distinct
  let idx (i:Fin n):X:=⟨_,i,rfl⟩
  have agree (i:Fin n) : D4VacuumSeparatingFlavorSmear.gram (r (e (idx i)))=
      D4VacuumSeparatingFlavorSmear.gram (v i):=by
    change D4VacuumSeparatingFlavorSmear.gram (v (rep (e.symm (e (idx i)))))=_;rw [e.symm_apply_apply,gives]
  refine ⟨s,?_⟩;intro i j
  rw [D4CollectiveHiggsGram.signature,←D4VacuumSeparatingFlavorSmear.gram_iff]
  constructor
  · intro h;have q:=inj ((D4VacuumSeparatingFlavorSmear.same_level _ _ s (agree i)).trans
      (h.trans (D4VacuumSeparatingFlavorSmear.same_level _ _ s (agree j)).symm))
    exact congrArg Subtype.val (e.injective q)
  · exact D4VacuumSeparatingFlavorSmear.same_level _ _ s

end AdS4CFT3.D4VacuumClusterMatterProjectors
#print axioms AdS4CFT3.D4VacuumClusterMatterProjectors.calibrated
#print axioms AdS4CFT3.D4VacuumClusterMatterProjectors.reads_block
