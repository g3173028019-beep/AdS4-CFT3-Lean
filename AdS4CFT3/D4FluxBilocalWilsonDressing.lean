import AdS4CFT3.D4FluxWilsonParallel

/-! # Point-separated color dressing of the monopole particle/antiparticle

Let the positively oriented quiver letter live at the north endpoint and
the opposite letter at the south endpoint. Independent local gauge frames
necessitate two oppositely oriented Wilson parallel transports. We derive
invariance of the actual bilocal trace, and exhibit a failure of the
undressed candidate under an independent endpoint frame change. No
path-independence or nonperturbative path-integral equivalence is asserted.
The local-frame ODE theorem applies to smooth representatives of each path. -/
noncomputable section
namespace AdS4CFT3.D4FluxBilocalWilsonDressing
open Matrix Complex
open ABJM (UN ColorMatrix bifundamental)
open D4VacuumSpectralColorTags (hadj projector)
open D4FluxSingleStringColor (compose trace_basis contraction)
open D4FluxWilsonParallel (Solves endpoint Jet localFrame)
def observable {n:ℕ} (P Q A R B L:ColorMatrix n):ℂ:=
  (P*A*(1-Q)*R*B*L).trace

theorem local_invariance {n:ℕ} (UNd VNd US VS:UN n) (P Q A R B L:ColorMatrix n) :
    observable (hadj UNd P) (hadj VNd Q) (bifundamental (UNd,VNd) A)
      (bifundamental (VNd,VS) R) (bifundamental (VS,US) B) (bifundamental (US,UNd) L)=
        observable P Q A R B L := by
  rw [observable,D4FluxSingleStringColor.complement]
  change (bifundamental (UNd,UNd) P*bifundamental (UNd,VNd) A*
    bifundamental (VNd,VNd) (1-Q)*bifundamental (VNd,VS) R*bifundamental (VS,US) B*
    bifundamental (US,UNd) L).trace=_
  rw [compose,compose,compose,compose,compose,trace_basis];rfl
theorem identity_links {n:ℕ} (P Q A B:ColorMatrix n) :
    observable P Q A 1 B 1=contraction P Q A B := by simp [observable,contraction]
theorem inverse_endpoint {n:ℕ} (G:ℝ→UN n) (T:ℝ→ColorMatrix n) (a t:ℝ) :
    star (endpoint G T a t)=bifundamental (G a,G t) (star (T t)) := by
  simp [endpoint,bifundamental,star_mul,mul_assoc]
theorem wilson {n:ℕ} {PL PR TL TR:ℝ→ColorMatrix n} {a:ℝ}
    (hL:Solves PL TL a) (hR:Solves PR TR a) (G V:ℝ→UN n)
    {Gdot Vdot:ℝ→ColorMatrix n} (g:∀t,Jet (fun s=>(G s).val) (Gdot t) t)
    (v:∀t,Jet (fun s=>(V s).val) (Vdot t) t)
    (P Q A B:ColorMatrix n) (t:ℝ) :
    Solves (localFrame G Gdot PL) (endpoint G TL a) a ∧
    Solves (localFrame V Vdot PR) (endpoint V TR a) a ∧
    observable (hadj (G t) P) (hadj (V t) Q) (bifundamental (G t,V t) A)
      (endpoint V TR a t) (bifundamental (V a,G a) B) (star (endpoint G TL a t))=
      observable P Q A (TR t) B (star (TL t)) := by
  refine ⟨D4FluxWilsonParallel.covariance hL _ _ g,D4FluxWilsonParallel.covariance hR _ _ v,?_⟩
  rw [inverse_endpoint];exact local_invariance .. 
theorem flat_transport (n:ℕ) (a:ℝ) :
    Solves (fun _=>(0:ColorMatrix n)) (fun _=>(1:ColorMatrix n)) a := by
  refine ⟨rfl,fun t=>?_⟩;rw [zero_mul];exact D4FluxWilsonParallel.jet_const _ _
theorem flat_evaluation {n:ℕ} (a t:ℝ) (G V:ℝ→UN n) (P Q A B:ColorMatrix n) :
    observable (hadj (G t) P) (hadj (V t) Q) (bifundamental (G t,V t) A)
      ((V t).val*star (V a).val) (bifundamental (V a,G a) B) ((G a).val*star (G t).val)=
      contraction P Q A B := by
  have h:=local_invariance (G t) (V t) (G a) (V a) P Q A 1 B 1
  simpa [bifundamental,identity_links] using h
theorem incorrect_without_links {n:ℕ} (P Q A B:ColorMatrix n) (nz:contraction P Q A B≠0) :
    contraction P Q (-A) B≠contraction P Q A B := by
  rw [show -A=(-1:ℂ) • A by simp]
  have e:=D4FluxSingleStringColor.oriented_product P Q A B (-1) 1
  simp only [one_smul,mul_one,neg_one_mul] at e;rw [e]
  intro n0;apply nz;linear_combination -n0/2

/-- A single northern central change of frame, with all three other endpoint
    frames fixed, is enough to observe the failure. In the Wilson expression
    the reverse left link changes sign as well and cancels it. -/
theorem central_flip {n:ℕ} (P Q A R B L:ColorMatrix n) :
    observable P Q (-A) R B (-L)=observable P Q A R B L := by
  simp [observable,Matrix.neg_mul,Matrix.mul_neg]
end AdS4CFT3.D4FluxBilocalWilsonDressing
#print axioms AdS4CFT3.D4FluxBilocalWilsonDressing.wilson
#print axioms AdS4CFT3.D4FluxBilocalWilsonDressing.incorrect_without_links
