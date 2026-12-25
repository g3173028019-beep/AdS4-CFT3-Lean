import AdS4CFT3.D4FluxNonabelianHolonomyShell

/-! # Common GNO translation is an exact determinant Wilson insertion

Translating both color spectra by an integer leaves every matter
frequency, all off-diagonal roots, the Casimir shift and both
residual Weyl factors unchanged. It adds a determinant character
(det U / det V)^{kℓ} to the two-node compact measure. The equality
holds at every coefficient, for arbitrary unequal or degenerate
signed spectra. It is not a claim of periodic dependence on flux:
the required Wilson insertion is essential. -/
noncomputable section
namespace AdS4CFT3.D4FluxOrdinaryIndexCommonShift
open MeasureTheory
open D4FluxNonabelianOrdinaryIndexShell
open D4FluxNonabelianHolonomyShell (division stabilizer projected)
open D4FluxIndexHaarProjection (Weight Holonomy character char_add probability)
open D4FluxAnyRankResidualWeylIntegral (Color)
def shift {n:ℕ} (m:Flux n) (a:ℤ):Flux n:=fun i=>m i+a
def determinant (n:ℕ) (q:ℤ):Weight (Color n):=fun c=>if c.1 then -q else q
theorem phase {n:ℕ} (k:ℕ) (m t:Flux n) (l:ℤ):
    singletPhase k (shift m l) (shift t l)=singletPhase k m t+determinant n ((k:ℤ)*l) := by
  funext c;rcases c with ⟨node,i⟩;cases node <;>simp [singletPhase,determinant,shift] <;>ring
theorem modes {n d:ℕ} (m t:Flux n) (l:ℤ) (i:Modes n d):
    cost (shift m l) (shift t l) i=cost m t i := by
  cases i with
  | inl a=>rcases a with ⟨c,b,u⟩;simp [cost,shift]
  | inr a=>rcases a with ⟨⟨b,j,h⟩,ne⟩;cases b <;>simp [cost,shift]
theorem bare {n:ℕ} (m t:Flux n) (l:ℤ) (d:ℕ):
    exponent2 (shift m l) (shift t l) d=exponent2 m t d := by
  simp [exponent2,D4FluxBareCasimirCuts.epsilon,D4FluxBareCasimirCuts.pair,D4FluxBareCasimirCuts.roots,shift]
theorem fixed {n:ℕ} (m:Flux n) (l:ℤ):stabilizer (shift m l)=stabilizer m := by
  classical
  have S:Finset.univ.image (shift m l)=(Finset.univ.image m).image (fun x=>x+l):=by rw [Finset.image_image];rfl
  unfold stabilizer;rw [S,Finset.prod_image (by intro i hi j hj E;exact add_right_cancel E)]
  simp only [shift,add_left_inj]
theorem same_loop {n:ℕ} (d:ℕ) (m t:Flux n) (l:ℤ) (r s:ℂ) (x:Holonomy (Color n)):
    loop d (shift m l) (shift t l) r s x=loop d m t r s x := by simp only [loop,entry,modes]
theorem wilson {n:ℕ} (d k:ℕ) (m t:Flux n) (l:ℤ) (r s:ℂ):
    projected d k (shift m l) (shift t l) r s= division m t*
      ∫x,character (determinant n ((k:ℤ)*l)) x * (character (singletPhase k m t) x*
        (loop d m t r s x).coeff d) ∂probability (Color n) := by
  unfold projected division;simp only [phase,char_add,same_loop,fixed]
  congr 1;apply integral_congr_ae;filter_upwards with x;ring
end AdS4CFT3.D4FluxOrdinaryIndexCommonShift
#print axioms AdS4CFT3.D4FluxOrdinaryIndexCommonShift.wilson
