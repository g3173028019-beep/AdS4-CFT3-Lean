import AdS4CFT3.D4FluxIndexWeylChamberIntegral

/-! # Charge conjugation of the finite-rank full ordinary-index determinant

Interchange the two gauge nodes and simultaneously reverse the
integer cocharacters. This interchanges the two SU(2) flavor
Cartans and reverses the scalar orientation, including the reversed
flavor assignment in the *fermion* numerator. The compact angular
variable swap preserves the real Haar measure. Hence the complete
coefficient at (-m̃,-m) with exchanged flavor arguments equals the
original fixed-sector trace at (m,m̃), independent of flux signs,
multiplicities, or topological charge. -/
noncomputable section
namespace AdS4CFT3.D4FluxIndexChargeConjugation
open MeasureTheory
open D4FluxNonabelianOrdinaryIndexShell
open D4FluxIndexHaarProjection (Holonomy character at_edge probability)
open D4FluxAnyRankResidualWeylIntegral (Color Root root)
open D4FluxAbelianAllOrderFock (Local includeAtom charge1 fermion flav)
open D4FluxIndexWeylRelabel (ordinaryFactor factor)
open D4FluxNonabelianHolonomyShell (stabilizer division projected)
open D4FluxIndexWeylChamberIntegral (haar)
def exchange (n:ℕ):Equiv.Perm (Color n) where
  toFun c:=(!c.1,c.2)
  invFun c:=(!c.1,c.2)
  left_inv c:=by cases c;simp
  right_inv c:=by cases c;simp
def conjugateRoot {n:ℕ} (a:Root n):Root n:=⟨(!a.val.1,a.val.2.1,a.val.2.2),a.property⟩
def conjugateMode {n d:ℕ}:Modes n d→Modes n d
  | .inl (i,j,o,f,b,u)=>.inl (j,i,!o,f,b,u)
  | .inr a=>.inr (conjugateRoot a)
theorem involution (n d:ℕ):Function.Involutive (@conjugateMode n d) := by
  rintro (⟨i,j,o,f,b,u⟩|⟨⟨o,i,j⟩,h⟩) <;>cases o <;>rfl
def oscillators (n d:ℕ):Equiv.Perm (Modes n d):=(involution n d).toPerm _
theorem kind {n d:ℕ} (r s:ℂ) (a:Modes n d):letter s r a=letter r s (conjugateMode a) := by
  rcases a with ⟨i,j,o,f,b,u⟩|h
  · cases o <;>cases f <;>rfl
  · rfl
theorem cost_invariant {n d:ℕ} (m t:Flux n) (a:Modes n d):cost (-t) (-m) a=cost m t (conjugateMode a) := by
  rcases a with ⟨i,j,o,f,b,u⟩|⟨⟨b,i,j⟩,h⟩
  · cases f <;>simp [cost,conjugateMode,D4FluxAbelianAllOrderFock.deg,fermion,includeAtom,sub_eq_add_neg,add_comm]
  · have E (v w:ℤ):(-v - -w).natAbs=(v-w).natAbs:=by rw [show -v - -w= -(v-w) by ring, Int.natAbs_neg]
    cases b
    · change 2*(-t i - -t j).natAbs=2*(t i-t j).natAbs;rw [E]
    · change 2*(-m i - -m j).natAbs=2*(m i-m j).natAbs;rw [E]
theorem cap_invariant {n d:ℕ} (a:Modes n d):maxOcc a=maxOcc (conjugateMode a) := by
  rcases a with ⟨i,j,o,f,b,u⟩|z <;>rfl
theorem unit (x y:RankOneBF.T) (e:ℤ):RankOneBF.ch e (x-y)=RankOneBF.ch (-e) (y-x) := by rw [←RankOneBF.ch_neg,neg_sub]
theorem phase {n d:ℕ} (x:Holonomy (Color n)) (a:Modes n d):
    character (D4FluxNonabelianOrdinaryIndexShell.gauge a) (x ∘ exchange n)=character (D4FluxNonabelianOrdinaryIndexShell.gauge (conjugateMode a)) x := by
  rcases a with ⟨i,j,o,f,b,u⟩|⟨⟨b,i,j⟩,h⟩
  · simp only [conjugateMode,D4FluxNonabelianOrdinaryIndexShell.gauge,at_edge]
    cases o <;>simp only [exchange,Equiv.coe_fn_mk,Function.comp_apply,Bool.not_true,Bool.not_false,charge1,includeAtom,
      ite_true,Bool.false_eq_true,ite_false] <;>simpa using unit (x (false,j)) (x (true,i)) _
  · simp only [conjugateMode,D4FluxNonabelianOrdinaryIndexShell.gauge,root,at_edge];rfl
theorem cs {n:ℕ} (k:ℕ) (m t:Flux n) (x:Holonomy (Color n)):
    character (singletPhase k (-t) (-m)) (x ∘ exchange n)=character (singletPhase k m t) x := by
  unfold character;rw [←Equiv.prod_comp (exchange n) (fun c=>RankOneBF.ch (singletPhase k m t c) (x c))]
  apply Finset.prod_congr rfl;intro c _;rcases c with ⟨b,i⟩
  cases b <;>simp [exchange,singletPhase]
theorem determinant {n:ℕ} (d:ℕ) (m t:Flux n) (r s:ℂ) (x:Holonomy (Color n)):
    loop d (-t) (-m) s r (x ∘ exchange n)=loop d m t r s x := by
  unfold loop;simp_rw [factor]
  rw [←Equiv.prod_comp (oscillators n d) (fun a=>ordinaryFactor m t r s x a)]
  apply Finset.prod_congr rfl;intro a _
  change ordinaryFactor (-t) (-m) s r (x ∘ exchange n) a=ordinaryFactor m t r s x (conjugateMode a)
  unfold ordinaryFactor;rw [cap_invariant a,kind r s a,cost_invariant m t a,phase x a]
theorem opposite {n:ℕ} (m:Flux n):stabilizer (-m)=stabilizer m := by
  have I:Finset.univ.image (-m)=(Finset.univ.image m).image Neg.neg:=by rw [Finset.image_image];rfl
  unfold stabilizer;rw [I,Finset.prod_image (fun _ _ _ _ e=>neg_injective e)]
  apply Finset.prod_congr rfl;intro v _;simp
theorem fixed {n:ℕ} (d k:ℕ) (m t:Flux n) (r s:ℂ):projected d k (-t) (-m) s r=projected d k m t r s := by
  have V:division (-t) (-m)=division m t:=by simp [division,opposite,mul_comm]
  unfold projected;rw [V];apply congrArg (fun z:ℂ=>division m t*z)
  rw [←haar (exchange n) (fun x=>character (singletPhase k (-t) (-m)) x*(loop d (-t) (-m) s r x).coeff d)]
  simp only [cs,determinant]
end AdS4CFT3.D4FluxIndexChargeConjugation
#print axioms AdS4CFT3.D4FluxIndexChargeConjugation.fixed
