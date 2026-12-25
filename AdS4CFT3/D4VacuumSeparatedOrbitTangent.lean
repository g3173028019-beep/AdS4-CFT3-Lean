import AdS4CFT3.D4VacuumFinitePotential
import AdS4CFT3.D4VacuumTangentCone

/-! # Global real orbit tangent at a separated finite-N vacuum

At a separated color tuple, recover one pair of compact gauge
generators for the *entire* variation from the independent complex
coefficients of its unordered color pairs. Their lower entries are
forced by anti-Hermiticity. What remains is exactly the arbitrary
diagonal velocity of the N eigenvalue vectors: arbitrary relative
phases and radial fluctuations have not been incorrectly discarded.
A general differentiable vacuum velocity must satisfy the raw
linearized bracket, even without a second derivative of the curve. -/
noncomputable section
namespace AdS4CFT3.D4VacuumSeparatedOrbitTangent
open Matrix Filter Topology
open ABJM (ColorMatrix normalizedPotential)
open D4VacuumMatterVariation (Field Tensor raw tangent quadratic)
open D4VacuumTangentCone (IsVelocity secant)
open D4CollectiveCSDiagonalVacua (V)
open D4CollectiveHiggsGram (gap)
open D4VacuumColorBlocks (diagonalField block)
open D4VacuumPairKernel (gauge)

theorem first_reduced {n : ℕ} {Y:Field n} (v:normalizedPotential Y=0) (W:Field n) (t:ℝ) :
    raw (Y+t • W)=t • (tangent Y W+t • tangent W Y+t^2 • raw W) := by
  rw [D4VacuumMatterVariation.cubic,(D4VacuumMatterVariation.raw_zero _).mp v,zero_add]
  simp only [smul_add,smul_smul];rw [← pow_two,← pow_succ']

theorem necessary {n : ℕ} {Y Z:Field n} (v:normalizedPotential Y=0) (curve:IsVelocity Y Z) :
    quadratic Y Z=0 := by
  apply (D4VacuumMatterVariation.quadratic_zero _ _).mpr
  obtain ⟨f,a,d,h⟩:=curve
  let S:=secant f Y
  have s:Tendsto S (𝓝[≠] 0) (𝓝 Z):=D4VacuumTangentCone.secant_limit a d
  have t:Tendsto (fun t:ℝ=>t) (𝓝[≠] 0) (𝓝 0):=nhdsWithin_le_nhds
  have p:Tendsto (fun t=>tangent Y (S t)) (𝓝[≠] 0) (𝓝 (tangent Y Z)):=
    (D4VacuumTangentCone.continuous_first Y).continuousAt.tendsto.comp s
  have q:Tendsto (fun t=>tangent (S t) Y) (𝓝[≠] 0) (𝓝 (tangent Z Y)):=
    (D4VacuumTangentCone.continuous_swap Y).continuousAt.tendsto.comp s
  have r:Tendsto (fun t=>raw (S t)) (𝓝[≠] 0) (𝓝 (raw Z)):=
    D4VacuumTangentCone.continuous_raw.continuousAt.tendsto.comp s
  have e:∀ᶠ t in 𝓝[≠] (0:ℝ),tangent Y (S t)+t • tangent (S t) Y+t^2 • raw (S t)=0:=by
    filter_upwards [h,self_mem_nhdsWithin] with t vac ht
    have ne:t≠0:=ht
    have z:raw (Y+t • S t)=0:=by rw [show Y+t • S t=f t from D4VacuumTangentCone.secant_recovers f Y ne];exact (D4VacuumMatterVariation.raw_zero _).mp vac
    rw [first_reduced v] at z;exact (smul_eq_zero.mp z).resolve_left ne
  have l:Tendsto (fun t=>tangent Y (S t)+t • tangent (S t) Y+t^2 • raw (S t))
      (𝓝[≠] (0:ℝ)) (𝓝 (tangent Y Z)):=by
    simpa using (p.add (t.smul q)).add ((t.pow 2).smul r)
  exact tendsto_nhds_unique l (tendsto_const_nhds.congr' (e.mono fun _ eq=>eq.symm))

def antiFill {n : ℕ} (c:Fin n→Fin n→ℂ) : ColorMatrix n :=
  fun i j=>if i < j then c i j else if j < i then -star (c j i) else 0
theorem fill_upper {n : ℕ} (c:Fin n→Fin n→ℂ) {i j:Fin n} (e:i < j) : antiFill c i j=c i j:=by simp [antiFill,e]
theorem fill_lower {n : ℕ} (c:Fin n→Fin n→ℂ) {i j:Fin n} (e:i < j) : antiFill c j i= -star (c i j):=by simp [antiFill,e,not_lt.mpr e.le]
theorem fill_diag {n : ℕ} (c:Fin n→Fin n→ℂ) (i:Fin n) : antiFill c i i=0:=by simp [antiFill]
theorem fill_skew {n : ℕ} (c:Fin n→Fin n→ℂ) : star (antiFill c)= -antiFill c := by
  ext i j;change star (antiFill c j i)= -antiFill c i j
  rcases lt_trichotomy i j with h|h|h
  · simp [fill_upper c h,fill_lower c h]
  · subst j;simp [fill_diag]
  · simp [fill_upper c h,fill_lower c h]

def act {n : ℕ} (L R:ColorMatrix n) (Y:Field n) : Field n :=fun f=>L*Y f-Y f*R
theorem act_entry {n : ℕ} (L R:ColorMatrix n) (v:Fin n→V) (f:Fin 4) (i j:Fin n) :
    act L R (diagonalField v) f i j=L i j*v j f-v i f*R i j := by
  simp [act,diagonalField,Matrix.mul_diagonal,Matrix.diagonal_mul]

def Separated {n : ℕ} (v:Fin n→V) := ∀ i j,i < j → gap (v i) (v j)≠0

theorem decompose {n : ℕ} {v:Fin n→V} (s:Separated v) {Z:Field n} (h:quadratic (diagonalField v) Z=0) :
    ∃ (L R:ColorMatrix n) (z:Fin n→V),star L= -L ∧ star R= -R ∧
      (∀ i,L i i=0 ∧ R i i=0) ∧ z=(fun i f=>Z f i i) ∧
      Z=diagonalField z+act L R (diagonalField v) := by
  have N:=(D4VacuumFinitePotential.null_directions v Z).mp h
  have CF (i j:Fin n) : ∃ α β:ℂ,i < j → block Z i j=gauge (v i) (v j) α β:=by
    by_cases l:i < j
    · obtain ⟨α,β,e⟩:=N i j l (s i j l);exact ⟨α,β,fun _=>e⟩
    · exact ⟨0,0,fun e=>(l e).elim⟩
  choose α β E using CF
  refine ⟨antiFill α,antiFill β,fun i f=>Z f i i,fill_skew _,fill_skew _,
    fun i=>⟨fill_diag _ i,fill_diag _ i⟩,rfl,?_⟩
  funext f;ext i j
  change Z f i j=(diagonal (fun i=>Z f i i)) i j+act (antiFill α) (antiFill β) (diagonalField v) f i j
  rw [act_entry]
  rcases lt_trichotomy i j with l|eq|l
  · have e:=congrArg (fun x:D4VacuumPairKernel.Pair=>x.1 f) (E i j l)
    change Z f i j=α i j*v j f-β i j*v i f at e
    rw [Matrix.diagonal_apply_ne _ l.ne,zero_add,fill_upper _ l,fill_upper _ l,e];ring
  · subst j;simp [fill_diag]
  · have e:=congrArg (fun x:D4VacuumPairKernel.Pair=>star (x.2 f)) (E j i l)
    change star (star (Z f i j))=star (-α j i*star (v j f)+β j i*star (v i f)) at e
    simp only [star_star,star_add,star_mul,star_neg] at e
    rw [Matrix.diagonal_apply_ne _ l.ne',zero_add,fill_lower _ l,fill_lower _ l,e];ring

end AdS4CFT3.D4VacuumSeparatedOrbitTangent
#print axioms AdS4CFT3.D4VacuumSeparatedOrbitTangent.necessary
#print axioms AdS4CFT3.D4VacuumSeparatedOrbitTangent.decompose
