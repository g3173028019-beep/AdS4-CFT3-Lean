import AdS4CFT3.D4VacuumGaugeResolvedResponse

/-! # A vacuum-preserving polynomial that extracts the empty stack

At a mixed vacuum the empty color block cannot simply be compressed along a
general nonlinear path: principal submatrices of commuting normal matrices
need not be normal. Instead apply a gauge-covariant polynomial to the *live*
left and right matter densities. Because every exact vacuum is biunitarily
diagonal, the filtered full field is still an exact vacuum. On the reference
vacuum the two filters project exactly onto the zero branes, so the filtered
background itself vanishes. No local choice of eigenvectors or roots enters. -/
noncomputable section
namespace AdS4CFT3.D4MixedZeroStackPolynomial
open Matrix
open ABJM (UN ColorMatrix normalizedPotential)
open D4CollectiveCSDiagonalVacua (V)
open D4CollectiveHiggsGram (radius)
open D4VacuumMatterVariation (Field)
open D4VacuumColorBlocks (diagonalField)
open D4VacuumBiunitaryHessian (transform)
open D4VacuumSpectralColorTags (hadj)
def left {n:ℕ} (Y:Field n):ColorMatrix n:=∑a,Y a*star (Y a)
def right {n:ℕ} (Y:Field n):ColorMatrix n:=∑a,star (Y a)*Y a
theorem left_covariant {n:ℕ} (p:UN n×UN n) (Y:Field n) :
    left (transform p Y)=hadj p.1 (left Y) := by
  change _=D4VacuumSpectralColorTags.adjMap p.1 (∑a,Y a*star (Y a))
  simp only [left,transform,D4VacuumSpectralColorTags.left_product,map_sum];rfl
theorem right_covariant {n:ℕ} (p:UN n×UN n) (Y:Field n) :
    right (transform p Y)=hadj p.2 (right Y) := by
  change _=D4VacuumSpectralColorTags.adjMap p.2 (∑a,star (Y a)*Y a)
  simp only [right,transform,D4VacuumSpectralColorTags.right_product,map_sum];rfl
def weights {n:ℕ} (v:Fin n→V) (i:Fin n):ℂ:=radius (v i)
theorem left_diag {n:ℕ} (v:Fin n→V) : left (diagonalField v)=diagonal (weights v) := by
  ext i j;by_cases e:i=j
  · subst j;simp [left,diagonalField,Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal,Matrix.sum_apply,weights,radius,D4CollectiveHiggsGram.star_norm,mul_comm]
  · simp [left,diagonalField,Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal,Matrix.sum_apply,Matrix.diagonal_apply_ne _ e]
theorem right_diag {n:ℕ} (v:Fin n→V) : right (diagonalField v)=diagonal (weights v) := by
  ext i j;by_cases e:i=j
  · subst j;simp [right,diagonalField,Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal,Matrix.sum_apply,weights,radius,D4CollectiveHiggsGram.star_norm]
  · simp [right,diagonalField,Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal,Matrix.sum_apply,Matrix.diagonal_apply_ne _ e]
def polynomial {n:ℕ} (H:ColorMatrix n):List ℂ→ColorMatrix n
  | []=>1
  | z::zs=>if z=0 then polynomial H zs else (1-z⁻¹ • H)*polynomial H zs
def scalar (t:ℂ):List ℂ→ℂ
  | []=>1
  | z::zs=>if z=0 then scalar t zs else (1-z⁻¹*t)*scalar t zs
theorem poly_covariant {n:ℕ} (p:UN n) (H:ColorMatrix n) (zs:List ℂ) :
    polynomial (hadj p H) zs=hadj p (polynomial H zs) := by
  induction zs with
  | nil=>simp [polynomial,D4VacuumSpectralColorTags.hadj_one]
  | cons z zs ih=>
    by_cases zero:z=0
    · simp [polynomial,zero,ih]
    · have e:1-z⁻¹ • hadj p H=hadj p (1-z⁻¹ • H):=by
        change _=D4VacuumSpectralColorTags.adjMap p (1-z⁻¹ • H)
        rw [map_sub,map_smul];change _=hadj p 1-z⁻¹ • hadj p H;rw [D4VacuumSpectralColorTags.hadj_one]
      simp only [polynomial,if_neg zero,ih,e,D4VacuumSpectralColorTags.hadj_mul]
theorem unit_minus {n:ℕ} (z:ℂ) (w:Fin n→ℂ) :
    1-z • diagonal w=diagonal (fun k=>1-z*w k) := by
  ext i j;by_cases e:i=j
  · subst j;simp
  · simp [Matrix.diagonal_apply_ne _ e,Matrix.one_apply_ne e]
theorem poly_diag {n:ℕ} (w:Fin n→ℂ) (zs:List ℂ) :
    polynomial (diagonal w) zs=diagonal (fun k=>scalar (w k) zs) := by
  induction zs with
  | nil=>simp [polynomial,scalar,Matrix.diagonal_one]
  | cons z zs ih=>by_cases zero:z=0 <;> simp [polynomial,scalar,zero,ih,unit_minus,Matrix.diagonal_mul_diagonal]
theorem at_zero (zs:List ℂ):scalar 0 zs=1 := by
  induction zs with
  | nil=>rfl
  | cons z zs ih=>by_cases e:z=0 <;> simp [scalar,e,ih]
theorem at_root {t:ℂ} (ne:t≠0) (zs:List ℂ) (mem:t∈zs):scalar t zs=0 := by
  induction zs with
  | nil=>simp at mem
  | cons z zs ih=>
    rcases List.mem_cons.mp mem with e|m
    · subst z;simp [scalar,ne]
    · by_cases e:z=0 <;> simp [scalar,e,ih m]
def roots {n:ℕ} (v:Fin n→V):List ℂ:=List.ofFn (weights v)
def zeroProjector {n:ℕ} (v:Fin n→V):ColorMatrix n:=diagonal (fun i=>if v i=0 then 1 else 0)
theorem projector_at {n:ℕ} (v:Fin n→V) : polynomial (diagonal (weights v)) (roots v)=zeroProjector v := by
  rw [poly_diag,zeroProjector];congr 1;funext i
  have zero:weights v i=0 ↔ v i=0:=by simp [weights,D4CollectiveHiggsGram.radius_zero]
  by_cases h:v i=0
  · rw [if_pos h,zero.mpr h,at_zero]
  · rw [if_neg h];exact at_root (fun z=>h (zero.mp z)) _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
def filtered {n:ℕ} (zs:List ℂ) (Y:Field n):Field n:=fun a=>
  polynomial (left Y) zs*Y a*polynomial (right Y) zs
theorem covariant {n:ℕ} (zs:List ℂ) (p:UN n×UN n) (Y:Field n) :
    filtered zs (transform p Y)=transform p (filtered zs Y) := by
  funext a
  simp only [filtered,left_covariant,right_covariant,poly_covariant,transform,D4VacuumGaugeResolvedResponse.sandwich]
theorem filtered_diag {n:ℕ} (zs:List ℂ) (v:Fin n→V) :
    filtered zs (diagonalField v)=diagonalField (fun i a=>scalar (weights v i) zs*v i a*scalar (weights v i) zs) := by
  funext a;simp only [filtered,left_diag,right_diag,poly_diag,diagonalField,Matrix.diagonal_mul_diagonal]
theorem vacuum {n:ℕ} (zs:List ℂ) {Y:Field n} (h:normalizedPotential Y=0) : normalizedPotential (filtered zs Y)=0 := by
  obtain ⟨p,v,e⟩:=(ABJM.vacuum_iff_unitary_orbit_diagonal Y).mp h
  have rep:Y=transform p (diagonalField v):=funext e
  rw [rep,covariant,D4VacuumBiunitaryHessian.action_invariant,filtered_diag];apply ABJM.diagonal_vacuum
theorem annihilates {n:ℕ} (v:Fin n→V) (a:Fin 4) :
    zeroProjector v*diagonalField v a=0 ∧ diagonalField v a*zeroProjector v=0 := by
  have leftZero: (fun i=> (if v i=0 then 1 else 0 :ℂ)*v i a)=(0:Fin n→ℂ):=by
    funext i;by_cases h:v i=0 <;> simp [h]
  have rightZero:(fun i=>v i a*(if v i=0 then 1 else 0 :ℂ))=0:=by simpa only [mul_comm] using leftZero
  simp only [zeroProjector,diagonalField,Matrix.diagonal_mul_diagonal,leftZero,rightZero,Matrix.diagonal_zero',and_self]
theorem initial {n:ℕ} (v:Fin n→V) : filtered (roots v) (diagonalField v)=0 := by
  funext a;simp only [filtered,left_diag,right_diag,projector_at,(annihilates v a).1,Matrix.zero_mul,Pi.zero_apply]

end AdS4CFT3.D4MixedZeroStackPolynomial
#print axioms AdS4CFT3.D4MixedZeroStackPolynomial.vacuum
#print axioms AdS4CFT3.D4MixedZeroStackPolynomial.initial
