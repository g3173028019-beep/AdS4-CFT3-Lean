import AdS4CFT3.D4FluxKKProductWaves
import AdS4CFT3.D4FluxAnyRankFlavorCharacter

/-! # Equal-momentum identical KK particles on the lens quotient

The symmetric wave of a color-stack dressing is built by summing
*distinct ordered occupations* with the same coefficient. It is
independent of the chosen ordering of physical positions. Conversely
linear independence of the actual lens harmonics forces every
coefficient of a vanishing symmetric wave to vanish. Thus the
full compact matrix dressing, not just its dimension, maps linearly
and bijectively onto these concrete free multiparticle KK functions. -/
noncomputable section
namespace AdS4CFT3.D4FluxSymmetricLensWavefunctions
open ABJM (forgetOrdering forgetOrdering_eq_iff forgetOrdering_surjective)
open D4FluxKKProductWaves (ordered all_free)
open D4FluxExtremalKKDoublet (Mode wave level lens_independent)
open D4FluxAnyRankWeylCoefficientSpace (space States)
open D4FluxAnyRankFlavorCharacter (coordEquiv)
def relabel {n:ℕ} (X:Type*) (π:Equiv.Perm (Fin n)):(Fin n→X)≃(Fin n→X) where
  toFun f:=f∘π.symm
  invFun f:=f∘π
  left_inv f:=by funext i;simp
  right_inv f:=by funext i;simp
theorem occup {I:Type*} {n:ℕ} (π:Equiv.Perm (Fin n)) (f:Fin n→I):
    forgetOrdering (relabel I π f)=forgetOrdering f:=(forgetOrdering_eq_iff _ _).mpr ⟨π.symm,fun _=>rfl⟩
theorem relabel_points {I X:Type*} (v:I→X→ℂ) {n:ℕ} (π:Equiv.Perm (Fin n)) (f:Fin n→I) (x:Fin n→X):
    ordered v n f (x∘π)=ordered v n (relabel I π f) x := by
  simpa [ordered,relabel] using (Equiv.prod_comp π (fun j=>v (f (π.symm j)) (x j)))
def packet {I X:Type*} [Fintype I] (v:I→X→ℂ) {n:ℕ} (c:Sym I n→ℂ) (x:Fin n→X):ℂ:=
  ∑f:Fin n→I,c (forgetOrdering f)*ordered v n f x
theorem rotation {I X:Type*} [Fintype I] (v:I→X→ℂ) {n:ℕ} (c:Sym I n→ℂ) (π:Equiv.Perm (Fin n)) (x:Fin n→X):
    packet v c (x∘π)=packet v c x := by
  unfold packet
  calc
    _=∑f:Fin n→I,c (forgetOrdering (relabel I π f))*ordered v n (relabel I π f) x:=by
      apply Finset.sum_congr rfl;intro f _;rw [occup,relabel_points]
    _=_:=Equiv.sum_comp (relabel I π) (fun f=>c (forgetOrdering f)*ordered v n f x)
def rep {X:Type*} {n:ℕ} (s:Sym X n):Fin n→X:=Classical.choose (forgetOrdering_surjective X n s)
theorem rep_eq {X:Type*} {n:ℕ} (s:Sym X n):forgetOrdering (rep s)=s:=Classical.choose_spec (forgetOrdering_surjective X n s)
def descend {I X:Type*} [Fintype I] (v:I→X→ℂ) (n:ℕ):(Sym I n→ℂ)→ₗ[ℂ](Sym X n→ℂ) where
  toFun c:=fun s=>packet v c (rep s)
  map_add' a b:=by
    funext s
    change (∑f:Fin n→I,(a (forgetOrdering f)+b (forgetOrdering f))*ordered v n f (rep s))=packet v a (rep s)+packet v b (rep s)
    simp only [packet,add_mul,Finset.sum_add_distrib]
  map_smul' r a:=by
    funext s
    change (∑f:Fin n→I,(r*a (forgetOrdering f))*ordered v n f (rep s))=r*packet v a (rep s)
    simp only [packet,Finset.mul_sum,mul_assoc]
theorem position_space {I X:Type*} [Fintype I] (v:I→X→ℂ) (n:ℕ) (c:Sym I n→ℂ) (x:Fin n→X):
    descend v n c (forgetOrdering x)=packet v c x := by
  obtain ⟨π,e⟩:=(forgetOrdering_eq_iff (rep (forgetOrdering x)) x).mp (rep_eq _)
  change packet v c (rep (forgetOrdering x))=_
  rw [show rep (forgetOrdering x)=x∘π from funext e,rotation]
theorem faithful {I X:Type*} [Fintype I] (v:I→X→ℂ) (V:LinearIndependent ℂ v) (n:ℕ):
    Function.Injective (descend v n) := by
  classical
  apply LinearMap.ker_eq_bot.mp;apply eq_bot_iff.mpr
  intro c h;change descend v n c=0 at h
  change c=0
  have e:∑f:Fin n→I,c (forgetOrdering f) • ordered v n f=0:=by
    funext x;have a:=congrFun h (forgetOrdering x);rw [position_space] at a
    change packet v c x=0 at a
    simpa [packet,Finset.sum_apply] using a
  have L:=Fintype.linearIndependent_iff.mp (all_free V n) _ e
  funext s;obtain ⟨f,rfl⟩:=forgetOrdering_surjective I n s;exact L f
def bulk (k:ℕ) [NeZero k] (m:ℤ) (n:ℕ):Submodule ℂ (Sym (Gravity.Lens k) n→ℂ):=LinearMap.range (descend (wave k m) n)
def compare (k:ℕ) [NeZero k] (m:ℤ) (n:ℕ):space n (level k m)≃ₗ[ℂ]bulk k m n:=
  (coordEquiv n (level k m)).trans (LinearEquiv.ofInjective (descend (wave k m) n) (faithful _ (lens_independent k m) n))
theorem evaluation (k:ℕ) [NeZero k] (m:ℤ) (n:ℕ) (F:space n (level k m)) (x:Fin n→Gravity.Lens k):
    (compare k m n F).val (forgetOrdering x)=∑u:Fin n→Mode k m,
      (coordEquiv n (level k m) F) (forgetOrdering u)*∏i,wave k m (u i) (x i):=position_space _ _ _ _
end AdS4CFT3.D4FluxSymmetricLensWavefunctions
#print axioms AdS4CFT3.D4FluxSymmetricLensWavefunctions.compare
