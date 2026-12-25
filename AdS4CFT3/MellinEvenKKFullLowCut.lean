import AdS4CFT3.MellinEvenKKFiniteOPE
import AdS4CFT3.MellinEvenKKR4Physical
/-! # Assembly of the finite-radius c_T^(−10/3) singlet highest logarithm

The entire R⁴|R⁴ charge sum is explicit. The remainder is the known
Einstein column paired with only the physical D⁶R⁴ CFT data. The elastic
branch is fixed by localization; every p≥4 branch, to depth n, needs
at most min(3,n+1) spin-two and min(5,n+1) spin-zero inputs. Equality
of these finite inputs suffices for equality of the full highest log.
No unknown finite-radius D⁶R⁴ datum is set to zero. -/
namespace AdS4CFT3.MellinEvenKKFullLowCut
open Finset MellinEvenKKOPE MellinEvenKKAllBarnes MellinEvenKKAllShell MellinEvenKKTomography
open MellinD6MixedWard MellinEvenKKDescendantKinematics MellinEvenKKCutFrame MellinEvenKKAllCut
noncomputable section
abbrev Sector:=ℕ→ℕ→ℕ→ℂ
def column (X:Sector)(b n i:ℕ):ℂ:=X b n i
def vertices (el:Expansion 0 MellinEvenKKElastic.logAt)(M:ℕ→Amp)
    (E:∀k:ℕ,Expansion (k+1) (MellinEvenKKOPE.logAt k (M k))):Sector:=fun b n i=>match b with
  | 0=>el.a n i
  | k+1=>(E k).a n i
def Agree (X Y:Sector)(m:ℕ):Prop:=∀q:Fin (m+1),∀i:ℕ,column X q.val (m-q.val) i=column Y q.val (m-q.val) i
theorem same_column (el et:Expansion 0 MellinEvenKKElastic.logAt)
    (w:el.w=MellinEvenKKDescendantKinematics.phys)(z:et.w=MellinEvenKKDescendantKinematics.phys)
    (M N:ℕ→Amp)(F:∀k:ℕ,FlatLocal k (M k))(G:∀k:ℕ,FlatLocal k (N k))
    (C:∀k:ℕ,Contact k (M k))(D:∀k:ℕ,Contact k (N k))
    (E:∀k:ℕ,Expansion (k+1) (MellinEvenKKOPE.logAt k (M k)))
    (Q:∀k:ℕ,Expansion (k+1) (MellinEvenKKOPE.logAt k (N k)))
    (a:∀k,(E k).w=MellinEvenKKDescendantKinematics.phys)(e:∀k,(Q k).w=MellinEvenKKDescendantKinematics.phys)(m:ℕ)
    (g:∀k:ℕ,k+1≤m→(F k).g=(G k).g)
    (two:∀k:ℕ,k+1≤m→∀t:ℕ,t≤m-(k+1)→t<3→(E k).a t 1=(Q k).a t 1)
    (zero:∀k:ℕ,k+1≤m→∀t:ℕ,t≤m-(k+1)→t<5→(E k).a t 0=(Q k).a t 0):
    Agree (vertices el M E) (vertices et N Q) m:=by
  rintro ⟨b,hb⟩ i;cases b with
  | zero=>
    change el.a (m-0) i=et.a (m-0) i
    rw [MellinEvenKKElasticRecursion.reconstruct el w,MellinEvenKKElasticRecursion.reconstruct et z]
  | succ k=>
    exact MellinEvenKKFiniteOPE.bounded (F k) (G k) (C k) (D k) (g k (by omega))
      (E k) (Q k) (a k) (e k) _ _ (two k (by omega)) (zero k (by omega))
/-- Inputs connecting physical normalizations across independent tree computations. -/
structure Physical {m:ℕ}(X:Sector)(F:Frame m)(H V:Op m)(i:ℕ)(k cD:ℝ):Prop where
  six:∀q:Fin (m+1),entry F (H (MellinEvenKKCutFrame.phys F 0)) q=cD*(column X q.val (m-q.val) i).re
  zeroFrame:i=0→∀q:Fin (m+1),F.free q=MellinEvenKKR4Physical.freeΓ (MellinEvenKKR4Physical.ch q.val) (MellinEvenKKR4Physical.ch m)
  four:∀q:Fin (m+1),entry F (V (MellinEvenKKCutFrame.phys F 0)) q=
    if i=0 then MellinEvenKKR4Physical.treeΓ q.val (MellinEvenKKR4Physical.ch q.val) (MellinEvenKKR4Physical.ch m) k else 0
def mixed {m:ℕ}(X:Sector)(F:Frame m)(A:Op m)(i:ℕ)(cD:ℝ):ℝ:=
  (∑q:Fin (m+1),entry F (A (MellinEvenKKCutFrame.phys F 0)) q*(cD*(column X q.val (m-q.val) i).re)/F.free q)/4
def reduced {m:ℕ}(X:Sector)(F:Frame m)(A:Op m)(i:ℕ)(k cD:ℝ):ℝ:=mixed X F A i cD+
  if i=0 then (MellinEvenKKR4Physical.C₄ k)^2/8*((MellinEvenKKR4Sum.factor m*MellinEvenKKConvolution.weight m:ℚ):ℝ) else 0
theorem all {m:ℕ}{X:Sector}{F:Frame m}{H V:Op m}{i:ℕ}{k cD:ℝ}(D:Physical X F H V i k cD)(A:Op m)
    (sa:isSym A)(sh:isSym H)(sv:isSym V)(L:ℝ):
    full A H V (MellinEvenKKCutFrame.phys F 0) L=L^2*reduced X F A i k cD:=by
  rw [kk_sum F A H V sa sh sv]
  simp only [D.six,D.four,reduced,mixed]
  by_cases h:i=0
  · simp only [h,if_true,D.zeroFrame h]
    rw [←MellinEvenKKR4Physical.physical]
    have r:(∑q:Fin (m+1),MellinEvenKKR4Physical.treeΓ q.val (MellinEvenKKR4Physical.ch q.val) (MellinEvenKKR4Physical.ch m) k*
        MellinEvenKKR4Physical.treeΓ q.val (MellinEvenKKR4Physical.ch q.val) (MellinEvenKKR4Physical.ch m) k/
        MellinEvenKKR4Physical.freeΓ (MellinEvenKKR4Physical.ch q.val) (MellinEvenKKR4Physical.ch m))/8=MellinEvenKKR4Physical.coefficient k m:=by
      rw [MellinEvenKKR4Physical.coefficient,←Fin.sum_univ_eq_sum_range,Finset.sum_div]
      apply sum_congr rfl;intro q _;ring
    rw [←r];ring
  · simp only [if_neg h,zero_mul,zero_div,sum_const_zero,add_zero,mul_zero];ring
theorem finite {m:ℕ}{X Y:Sector}{F:Frame m}(h:Agree X Y m)(A:Op m)(i:ℕ)(k cD:ℝ):
    reduced X F A i k cD=reduced Y F A i k cD:=by
  have z (q:Fin (m+1)):column X q.val (m-q.val) i=column Y q.val (m-q.val) i:=h q i
  unfold reduced mixed;simp only [z]
#print axioms all
#print axioms finite
end
end AdS4CFT3.MellinEvenKKFullLowCut
