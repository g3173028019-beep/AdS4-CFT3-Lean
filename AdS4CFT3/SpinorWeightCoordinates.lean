import AdS4CFT3.MonogenicMultiplicity
import AdS4CFT3.LensSpinorWeights
/-! Charge-resolved coordinate dictionary for the actual spin lift.
The coefficient support rule follows from evaluating true Hopf rotations
and the injectivity of restriction to the real z,w=conj(z) locus. -/
noncomputable section
namespace AdS4CFT3.SpinorWeightCoordinates
open ABJM MvPolynomial HopfClifford HopfSpinCover SphereSpinConnection SphereKillingCurrent SevenSpinPolynomials SevenDiracOrbifold
abbrev frame:RealEight≃Axis:=Equiv.prodComm _ _
def dict:MixedPolynomial≃ₐ[ℂ]P:=realComplexPolynomialEquiv.trans (renameEquiv ℂ frame)
theorem encode (p:MixedPolynomial):dict p=rename frame (mixedLift p):=rfl
theorem decode (p:P):dict.symm p=mixedUnlift (rename frame.symm p):=by
  apply dict.injective;rw [dict.apply_symm_apply,encode,mixedLift_right_inv,rename_rename]
  change p=rename id p;rw [rename_id_apply]
theorem dict_hom {d:ℕ} {f:MixedPolynomial} (h:f.IsHomogeneous d):(dict f).IsHomogeneous d:=(mixedLift_total_homogeneous h).rename_isHomogeneous
theorem inv_hom {d:ℕ} {p:P} (h:p.IsHomogeneous d):(dict.symm p).IsHomogeneous d:=by
  rw [decode];exact mixedUnlift_total_homogeneous h.rename_isHomogeneous

def points (n:Vec):C4:=fun j=>LensSpinorWeights.coord j n
theorem all_points : Function.Surjective points:=by
  intro z;use fun a=>if a.2 then (z a.1).im else (z a.1).re
  funext j;apply Complex.ext <;> simp [points,LensSpinorWeights.coord]
theorem points_rot (g:Circle) (n:Vec):points (rotate g n)=g • points n:=by
  funext j;exact LensSpinorWeights.coord_rotate g j n
theorem scalar_dict (p:MixedPolynomial) (n:Vec):scalar n (dict p)=mixedEval (points n) p:=by
  rw [scalar,encode,eval_rename,←eval_mixedLift_realCoords]
  apply congrArg (fun f=>eval f (mixedLift p));funext ⟨b,j⟩;cases b <;> rfl

def Charged (k:ℕ) (m:ℤ) (p:MixedPolynomial):Prop:=∀g:residual k,mixedPhase g.val p=(g.val:ℂ)^m • p
def charge (e:MixedIndex→₀ℕ):ℤ:=((Finsupp.weight biWeight e).1:ℤ)-(Finsupp.weight biWeight e).2
theorem phase_coeff (g:Circle) (p:MixedPolynomial) (e:MixedIndex→₀ℕ):
    (mixedPhase g p).coeff e=(g:ℂ)^(charge e)*p.coeff e:=by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq=>simp [hp,hq,mul_add]
  | monomial f c=>
    let w:=Finsupp.weight biWeight f
    have h:monomial f c∈biSpace w.1 w.2:=isWeightedHomogeneous_monomial biWeight f c rfl
    rw [mixedPhase_biform g h];by_cases ef:e=f
    · subst e;simp [charge,w,smul_eq_mul]
    · simp [coeff_monomial,ef,Ne.symm ef]
theorem support_iff (k:ℕ) [NeZero k] (m:ℤ) (p:MixedPolynomial):Charged k m p ↔
    ∀e,p.coeff e≠0→(k:ℤ)∣charge e-m:=by
  constructor
  · intro h e hn;apply (residual_int_character_iff k _).mp;intro g
    have z:=congrArg (fun q:MixedPolynomial=>q.coeff e) (h g)
    change (mixedPhase g.val p).coeff e=((g.val:ℂ)^m • p).coeff e at z
    rw [phase_coeff] at z;have z':(g.val:ℂ)^charge e=(g.val:ℂ)^m:=mul_right_cancel₀ hn (by simpa [smul_eq_mul] using z)
    rw [zpow_sub₀ (Circle.coe_ne_zero _),z',div_self (zpow_ne_zero _ (Circle.coe_ne_zero _))]
  · intro h g;ext e;rw [phase_coeff];by_cases hz:p.coeff e=0
    · simp [hz]
    · have z:=(residual_int_character_iff k _).mpr (h e hz) g
      rw [zpow_sub₀ (Circle.coe_ne_zero _),div_eq_one_iff_eq (zpow_ne_zero _ (Circle.coe_ne_zero _))] at z
      simp [z,smul_eq_mul]

theorem real_iff (k:ℕ) (m:ℤ) (p:P):Charged k m (dict.symm p) ↔
    ∀ g:residual k,∀n,scalar (rotate g.val n) p=(g.val:ℂ)^m*scalar n p:=by
  let f:=dict.symm p
  have val (n:Vec):scalar n p=mixedEval (points n) f:=by simpa [f] using scalar_dict f n
  constructor
  · intro h g n;rw [val,val,points_rot,←mixedPhase_eval,h g]
    change (aeval _ (_ • f):ℂ)=_;rw [map_smul];rfl
  · intro h g;apply mixedEval_injective;funext z;obtain ⟨n,rfl⟩:=all_points z
    change mixedEval (points n) (mixedPhase g.val f)=(aeval _ (_ • f):ℂ)
    rw [mixedPhase_eval,←points_rot,←val,map_smul];change _=(g.val:ℂ)^m*mixedEval (points n) f;rw [←val];exact h g n

theorem spin_entry (t:ℤ) (g:Circle) (u:Spinor) (s:State):twisted t g u s=(g:ℂ)^(t+weight s)*u s:=by
  simp [twisted,spinLift,zpow_add₀ (Circle.coe_ne_zero g),mul_assoc]
theorem deck_iff (k:ℕ) (t:ℤ) (F:SevenSpinPolynomials.Field):
    Deck k t F ↔ ∀s,Charged k (t+weight s) (dict.symm (F s)):=by
  constructor
  · intro h s;apply (real_iff _ _ _).mpr;intro g n
    exact (congrFun (h g n) s).trans (spin_entry t g.val _ s)
  · intro h g n;funext s;rw [spin_entry];exact (real_iff _ _ _).mp (h s) g n

theorem flat_dict (p:MixedPolynomial):AngularCasimir.flatLaplacian (dict p)=(4:ℂ) • dict (mixedTrace p):=by
  rw [encode,LensHarmonicModes.flat_rename]
  change rename frame (ABJM.flatLaplacian (mixedLift p))=_
  rw [mixed_laplacian_intertwines,map_mul,map_ofNat];change 4*dict (mixedTrace p)=(4:ℂ) • dict (mixedTrace p)
  rw [MvPolynomial.smul_eq_C_mul];congr 1

end AdS4CFT3.SpinorWeightCoordinates
#print axioms AdS4CFT3.SpinorWeightCoordinates.deck_iff

