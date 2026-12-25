import AdS4CFT3.D4VacuumMixedStackResponse
import AdS4CFT3.D4VacuumCFTSphereFrequency

/-! # Exact multiplicity and cylinder frequency between stacks of multiplicities r and s

At a mixed finite-color vacuum the rs unordered pairs between two *different*
stacks have a common mass independent of brane phase representatives. The space
of pair fluctuations modulo their two complex gauge modes has dimension 6rs.
The true sphere-normalized quadratic action on this whole space is a scalar:
all its modes have the same frequency. Rank here counts classical complex
polarizations, not gauge-invariant quantum particles or the multiplicity of
spherical harmonics m at a fixed ℓ. -/
noncomputable section
namespace AdS4CFT3.D4VacuumStackBifundamentalSpectrum
open D4CollectiveCSDiagonalVacua (V aligned)
open D4CollectiveHiggsGram (gap radius overlap)
open D4VacuumMatterDiscriminant (lengthSq)
open D4VacuumSixPolarizations (horizontalSpace orbitSpace)
open D4VacuumCFTSphereFrequency (cylinder frequencySq)
open D4VacuumSpectralColorTags (Smear level)
theorem unit_norm {c:ℂ} (h:star c*c=1) : Complex.normSq c=1 := by
  apply Complex.ofReal_injective;rw [D4CollectiveHiggsGram.star_norm,h];rfl
theorem gap_constant {a b a' b':V} (h:aligned a a') (u:aligned b b') : gap a' b'=gap a b := by
  obtain ⟨c,cn,cc⟩:=h;obtain ⟨d,dn,dd⟩:=u
  have ra:radius a'=radius a:=by
    have f:a'=fun k=>c*a k:=funext cc
    rw [f,D4CollectiveHiggsGram.homogeneous_radius,unit_norm cn,one_mul]
  have rb:radius b'=radius b:=by
    have f:b'=fun k=>d*b k:=funext dd
    rw [f,D4CollectiveHiggsGram.homogeneous_radius,unit_norm dn,one_mul]
  have o:overlap a' b'=star c*d*overlap a b:=by
    simp only [overlap,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro k _
    change star (a' k)*b' k=star c*d*(star (a k)*b k)
    rw [cc,dd,star_mul];ring
  rw [gap,gap,ra,rb,o,Complex.normSq_mul,Complex.normSq_mul]
  have nc:Complex.normSq (star c)=1:=by simpa using unit_norm cn
  rw [nc,unit_norm dn,one_mul,one_mul]

abbrev Stack {n : ℕ} (w:Fin n→ℂ) (i:Fin n) := {p:Fin n // w p=w i}
abbrev Edges {n : ℕ} (w:Fin n→ℂ) (i j:Fin n) :=Stack w i×Stack w j
def multiplicity {n : ℕ} (w:Fin n→ℂ) (i:Fin n) := Fintype.card (Stack w i)
abbrev Physical {n : ℕ} (w:Fin n→ℂ) (v:Fin n→V) (i j:Fin n) :=
  (e:Edges w i j) → horizontalSpace (v e.1.val) (v e.2.val)
abbrev Gauge {n : ℕ} (w:Fin n→ℂ) (v:Fin n→V) (i j:Fin n) :=
  (e:Edges w i j) → orbitSpace (v e.1.val) (v e.2.val)
def Coherent {n : ℕ} (w:Fin n→ℂ) (v:Fin n→V) := ∀p q,w p=w q ↔ gap (v p) (v q)=0
theorem cross_gap {n : ℕ} {w:Fin n→ℂ} {v:Fin n→V} (h:Coherent w v) (i j:Fin n) (e:Edges w i j) :
    gap (v e.1.val) (v e.2.val)=gap (v i) (v j) := by
  apply gap_constant
  · exact (D4CollectiveHiggsGram.signature ..).mp ((h ..).mp e.1.property.symm)
  · exact (D4CollectiveHiggsGram.signature ..).mp ((h ..).mp e.2.property.symm)

theorem dimensions {n : ℕ} {w:Fin n→ℂ} {v:Fin n→V} (h:Coherent w v) {i j:Fin n} (sep:w i≠w j) :
    Module.finrank ℂ (Physical w v i j)=6*multiplicity w i*multiplicity w j ∧
    Module.finrank ℂ (Gauge w v i j)=2*multiplicity w i*multiplicity w j := by
  have ne (e:Edges w i j) : gap (v e.1.val) (v e.2.val)≠0:=by
    rw [cross_gap h];exact fun z=>sep ((h ..).mpr z)
  constructor
  · rw [Module.finrank_pi_fintype]
    simp only [fun e:Edges w i j=>D4VacuumSixPolarizations.six (ne e),Finset.sum_const,
      Finset.card_univ,Fintype.card_prod,nsmul_eq_mul,multiplicity,Nat.cast_id];ring
  · rw [Module.finrank_pi_fintype]
    simp only [fun e:Edges w i j=>D4VacuumSixPolarizations.two_orbit (ne e),Finset.sum_const,
      Finset.card_univ,Fintype.card_prod,nsmul_eq_mul,multiplicity,Nat.cast_id];ring

theorem common_frequency {n : ℕ} {w:Fin n→ℂ} {v:Fin n→V} (h:Coherent w v) {i j:Fin n}
    {k:ℝ} (k0:k≠0) (l:ℕ) (x:Physical w v i j) :
    (∑e:Edges w i j,cylinder k l (v e.1.val) (v e.2.val) (x e).val)=
      frequencySq k l (v i) (v j)*∑e:Edges w i j,lengthSq (x e).val := by
  rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro e _
  rw [D4VacuumCFTSphereFrequency.scalar_mode k0 l (D4VacuumSixPolarizations.mem_horizontal.mp (x e).property)]
  simp only [frequencySq,cross_gap h i j e]

theorem all_stacks {n : ℕ} (v:Fin n→V) (k:ℝ) (k0:k≠0) (l:ℕ) :
    ∃s:Smear,let w:=fun p=>level s (v p)
      Coherent w v ∧ ∀i j,w i≠w j →
        Module.finrank ℂ (Physical w v i j)=6*multiplicity w i*multiplicity w j ∧
        ∀x:Physical w v i j,
          (∑e:Edges w i j,cylinder k l (v e.1.val) (v e.2.val) (x e).val)=
            frequencySq k l (v i) (v j)*∑e:Edges w i j,lengthSq (x e).val := by
  obtain ⟨s,h⟩:=D4VacuumClusterMatterProjectors.calibrated v
  refine ⟨s,h,?_⟩;intro i j sep;exact ⟨(dimensions h sep).1,common_frequency h k0 l⟩

end AdS4CFT3.D4VacuumStackBifundamentalSpectrum
#print axioms AdS4CFT3.D4VacuumStackBifundamentalSpectrum.all_stacks
