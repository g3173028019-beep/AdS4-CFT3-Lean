import AdS4CFT3.D4FluxSymmetricLensWavefunctions
import AdS4CFT3.HarmonicNorm

/-! # Equivariance of the matrix-to-KK dictionary under the two flavor Cartans

A unitary choice (r,s) acts as diag(r,r⁻¹,s⁻¹,s) on C⁴,
commutes with the discrete Hopf quotient, and hence acts on
actual particle positions in the lens space. Its pullback on the
explicit wavefunctions equals the microscopic action on both
matrix flavors. On a negative monopole, conjugation exchanges the
two lower-coordinate weights, so its active fugacity is s, not r.
This is a theorem about functions, stronger than matching traces. -/
noncomputable section
namespace AdS4CFT3.D4FluxLensFlavorIntertwining
open Gravity ABJM
open scoped ComplexConjugate
open D4FluxExtremalKKDoublet (Mode level poly wave reverse left right)
open D4FluxAnyRankFlavorCharacter (oneWeight coordEquiv)
open D4FluxAnyRankWeylCoefficientSpace (space)
open HarmonicNorm (torusRotation)
local instance : MulAction Circle SevenSphere:=inferInstanceAs (MulAction (Metric.sphere (0:ℂ) 1) (Metric.sphere (0:Transverse) 1))
def phase (r s:Circle):Fin 4→Circle:=![r,r⁻¹,s⁻¹,s]
def point (r s:Circle) (x:SevenSphere):SevenSphere:=SphereInvariance.onSphere (torusRotation (phase r s)) x
theorem entry (r s:Circle) (x:SevenSphere) (i:Fin 4):(point r s x).val i=(phase r s i:ℂ)*x.val i := by
  simp [point,SphereInvariance.onSphere,torusRotation,LinearIsometryEquiv.piLpCongrRight_apply,rotation_apply]
theorem commute {k:ℕ} (r s:Circle) (g:HopfGroup k) (x:SevenSphere):point r s (g • x)=g • point r s x := by
  apply Subtype.ext;ext i
  change (point r s (g • x)).val i=(g.val:ℂ)*(point r s x).val i
  rw [entry,entry];change (phase r s i:ℂ)*((g.val:ℂ)*x.val i)=_;ring
def rotate (k:ℕ) (r s:Circle):Lens k→Lens k:=Quotient.map (point r s) (by
  rintro x y ⟨g,e⟩
  exact ⟨g,(commute r s g y).symm.trans (congrArg (point r s) e)⟩)
def active (m:ℤ) (r s:Circle):ℂ:=if reverse m then (s:ℂ) else (r:ℂ)
theorem on_single (k:ℕ) [NeZero k] (m:ℤ) (r s:Circle) (u:Mode k m) (x:Lens k):
    wave k m u (rotate k r s x)=oneWeight (level k m) (active m r s) u*wave k m u x := by
  induction x using Quotient.inductionOn with | _ x=>
    change mixedEval (fun i=>(point r s x).val i) (poly (reverse m) (level k m) u)=
      oneWeight (level k m) (active m r s) u*mixedEval (fun i=>x.val i) (poly (reverse m) (level k m) u)
    cases e:reverse m <;>simp [poly,left,right,entry,mixedEval,phase,oneWeight,active,e,Complex.star_def,←Circle.coe_inv_eq_conj,mul_pow] <;>ring
theorem occupation_action (n p:ℕ) (r:ℂ) (F:space n p) (u:Fin n→Fin (p+1)):
    coordEquiv n p (D4FluxAnyRankFlavorAction.action n p r F) (forgetOrdering u)=
    (∏i,oneWeight p r (u i))*coordEquiv n p F (forgetOrdering u) := by
  let o:D4FluxAnyRankWeylCoefficientSpace.States n p:=forgetOrdering u
  have H:=D4FluxAnyRankFlavorAction.intertwines (n:=n) (p:=p) r F o
  have W:=D4FluxAnyRankFlavorCharacter.multiset_weight n p r o
  have Q:(o.val.map (oneWeight p r)).prod=∏i,oneWeight p r (u i):=by
    simp [o,forgetOrdering,Multiset.map_map,Finset.prod,Function.comp_def]
  exact H.trans (congrArg (fun c=>c*D4FluxAnyRankWeylCoefficientSpace.transform n p F o) (W.symm.trans Q))
theorem actual_intertwining (k:ℕ) [NeZero k] (m:ℤ) (n:ℕ) (r s:Circle) (F:space n (level k m)) (x:Fin n→Lens k):
    (D4FluxSymmetricLensWavefunctions.compare k m n (D4FluxAnyRankFlavorAction.action n (level k m) (active m r s) F)).val (forgetOrdering x)=
      (D4FluxSymmetricLensWavefunctions.compare k m n F).val (forgetOrdering (rotate k r s ∘ x)) := by
  rw [D4FluxSymmetricLensWavefunctions.evaluation,D4FluxSymmetricLensWavefunctions.evaluation]
  apply Finset.sum_congr rfl;intro u _
  simp only [Function.comp_apply,on_single,Finset.prod_mul_distrib,occupation_action];ring
end AdS4CFT3.D4FluxLensFlavorIntertwining
#print axioms AdS4CFT3.D4FluxLensFlavorIntertwining.actual_intertwining
