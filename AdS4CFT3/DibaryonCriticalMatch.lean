import AdS4CFT3.DibaryonChiralSlots
/-! The explicit protected-flavor comparison holds at every complex
critical point, including noncommuting matrices, not just on a
separating diagonal test family. Gauge dressing and possible quantum
operator mixing are separate issues. -/
noncomputable section
namespace AdS4CFT3.DibaryonCriticalMatch
open MvPolynomial Matrix ProjectiveBiform DibaryonChiralFterms DibaryonChiralRing DibaryonExcitedMatch
open ABJM (ColorMatrix)
def evaluate {N:ℕ} (y:Fin 4→ColorMatrix N):R N→ₐ[ℂ]ℂ:=aeval fun u:Slot N=>y u.1 u.2.1 u.2.2
def Critical {N:ℕ} (y:Fin 4→ColorMatrix N):Prop:=∀s:Slot N,evaluate y (pderiv s (W N))=0
def specialize {N:ℕ} (y:Fin 4→ColorMatrix N) (h:Critical y):Ring N→ₐ[ℂ]ℂ:=
  Ideal.Quotient.liftₐ _ (evaluate y) (fun p hp=>show p∈RingHom.ker (evaluate y).toRingHom from
    (Ideal.span_le.mpr (by rintro a ⟨s,rfl⟩;exact h s)) hp)
theorem coordinate {N:ℕ} (y:Fin 4→ColorMatrix N) (h:Critical y) (i:Fin 4):
    (specialize y h).toRingHom.mapMatrix (Q N i)=y i:=by
  apply Matrix.ext;intro a b;change evaluate y (X (i,a,b))=y i a b;simp [evaluate]
theorem fterm {N:ℕ} (y:Fin 4→ColorMatrix N) (h:Critical y):Commute (y 2*y 1) (y 2*y 3):=by
  have H:=(DibaryonChiralRing.commute N).map (specialize y h).toRingHom.mapMatrix
  simpa only [map_mul,coordinate] using H
def colorData {N:ℕ} (y:Fin 4→ColorMatrix N):Data N:=
  (y 0,DibaryonChiralSlots.fields (y 2) (y 1) (y 3))
theorem identity {N:ℕ} (y:Fin 4→ColorMatrix N) (h:Critical y) (a b:ℕ):
    boundary N (a+b) (DibaryonChiralProfiles.mode a b) (colorData y)=
    specialize y h (operator N a b):=by
  let e:Ring N→+*ℂ:=(specialize y h).toRingHom
  have E (i:Fin 4):e.mapMatrix (Q N i)=y i:=coordinate y h i
  change DibaryonDeterminantJet.insertion (y 0) (DibaryonWordLift.liftWord (a+b) (DibaryonChiralSlots.fields (y 2) (y 1) (y 3)) (DibaryonChiralProfiles.profile a b))=
    e (cap (Q N 0) (word (Q N) a b))
  rw [DibaryonChiralSlots.word _ _ _ (fterm y h),cap_map,E]
  unfold word;simp only [map_mul,map_pow,E];rfl
end AdS4CFT3.DibaryonCriticalMatch
#print axioms AdS4CFT3.DibaryonCriticalMatch.identity
