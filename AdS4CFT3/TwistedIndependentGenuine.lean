import AdS4CFT3.TwistedIndependentContinuation
import AdS4CFT3.TwistedIndependentPhysical
import AdS4CFT3.TwistedFourIsolation
import AdS4CFT3.TwistedGeneralLevelRegular
/-! # All finite ranks: a physical isolated vacuum for two *independent* unequal flavors
For arbitrary 0≤α,β<π/2, the four original chiral fugacities are
i exp(±iα), i exp(±iβ). Fixed canonical labels select one true
nonzero-weight Bethe vacuum throughout the asymmetric chamber, even
off the continuum entropy's flat pairing branches. This theorem has
no hypothesis of perturbative proximity, root existence, or a trial
configuration. It is not a statement about the full localized index. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Independent
open Complex Finset Set Chamber Chamber.Homotopy Physical
def canonicalLog {N:ℕ}(k:ℕ)(p:Region)(v:Point N):Prop:=∀u,logBAE p k v u=(canonical u:ℂ)*period
theorem levelLog {N k:ℕ}{p:Region}(hk:0<k){w:Point N}(S:mState p (levelTime k hk) w)(u:Cartan N):
    logBAE p k w u=(canonical u:ℂ)*period+((k:ℂ)-1)*Homotopy.center:=by
  have kn:(k:ℂ)≠0:=by exact_mod_cast hk.ne'
  have kr:(k:ℝ)≠0:=by exact_mod_cast hk.ne'
  have e:=congrFun S.2 u
  change mField p ((k:ℝ)⁻¹) w u=goal ((k:ℝ)⁻¹) u at e
  rw [scaledField p (inv_ne_zero kr)] at e;rw [one_div,inv_inv] at e
  simp only [goal,Complex.ofReal_inv,Complex.ofReal_natCast] at e
  calc
    logBAE p k w u=(k:ℂ)*((k:ℂ)⁻¹*logBAE p k w u):=by rw [←mul_assoc,mul_inv_cancel₀ kn,one_mul]
    _=_:=by rw [e];field_simp [kn];ring
theorem shiftedLog {N k:ℕ}{p:Region}(hk:0<k){w:Point N}(S:mState p (levelTime k hk) w):
    canonicalLog k p (shiftPoint (levelShift k) w):=by
  intro u;have kn:(k:ℂ)≠0:=by exact_mod_cast hk.ne'
  have f:forceRow p (shiftPoint (levelShift k) w) u=forceRow p w u:=by cases u <;>simp only [forceRow,shift_dif]
  have e:=levelLog hk S u;unfold logBAE at e ⊢
  rw [f];simp only [shiftPoint,levelShift,Complex.ofReal_natCast] at e ⊢;field_simp [kn] at *;linear_combination e
theorem shiftedSpace {N:ℕ}{p:Region}{w:Point N}(h:space p w)(c:ℂ):space p (shiftPoint c w):=by
  intro i j;rw [shift_dif];exact h i j
theorem canonicalSol {N k:ℕ}{p:Region}{v:Point N}(h:space p v)(l:canonicalLog k p v):∀u,rows k (lift p) (hol v) u=1:=by
  intro u;rw [←exp_rows h];exact Complex.exp_eq_one_iff.mpr ⟨canonical u,l u⟩
theorem logSep {N k:ℕ}{p:Region}(hk:0<k){w:Point N}(S:mState p (levelTime k hk) w):separated w:=by
  have lo:Function.Injective (w∘low):=by
    intro i j e;change w (low i)=w (low j) at e
    have g:logBAE p k w (low i)=logBAE p k w (low j):=by
      change (k:ℂ)*w (low i)+(∑l,logChi p (w (high l)-w (low i)))=(k:ℂ)*w (low j)+(∑l,logChi p (w (high l)-w (low j)))
      rw [e]
    rw [levelLog hk S,levelLog hk S] at g
    have per:period≠0:=mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
    have Q:(canonical (low i):ℂ)=(canonical (low j):ℂ):=mul_right_cancel₀ per (add_right_cancel g)
    have Q':canonical (low i)=canonical (low j):=by exact_mod_cast Q
    change -((i:ℕ):ℤ)= -((j:ℕ):ℤ) at Q';apply Fin.ext;omega
  refine ⟨lo,?_⟩;intro i j e;change w (high i)=w (high j) at e
  rw [stateHigh S i,stateHigh S j] at e;exact lo ((starRingEnd ℂ).injective (add_right_cancel e))
private theorem exp_inj_chart {a b:ℂ}(ha:a.im∈Set.Ioo 0 (2*Real.pi))(hb:b.im∈Set.Ioo 0 (2*Real.pi))(H:Complex.exp a=Complex.exp b):a=b:=by
  have c:Homotopy.center.im=Real.pi:=by simp [Homotopy.center,Complex.mul_im]
  apply sub_left_injective (b:=Homotopy.center)
  apply Complex.exp_inj_of_neg_pi_lt_of_le_pi
  · rw [Complex.sub_im,c];linarith [ha.1]
  · rw [Complex.sub_im,c];linarith [ha.2]
  · rw [Complex.sub_im,c];linarith [hb.1]
  · rw [Complex.sub_im,c];linarith [hb.2]
  · rw [Complex.exp_sub,Complex.exp_sub,H]
theorem levelSeparated {N k:ℕ}{p:Region}(hk:0<k){w:Point N}(S:mState p (levelTime k hk) w):
    separated (hol (shiftPoint (levelShift k) w)):=by
  rw [shifted_hol];apply separated_rotate _ (Complex.exp_ne_zero _)
  have chart:=physicalChartState S
  constructor
  · intro i j e;apply (logSep hk S).1;exact exp_inj_chart (chart _) (chart _) e
  · intro i j e;apply (logSep hk S).2;exact exp_inj_chart (chart _) (chart _) e
def activeCanonical {N:ℕ}(k:ℕ)(p:Region)(v:Point N):Prop:=space p v ∧ canonicalLog k p v ∧
    (∀u,fourRows k 1 (fug (lift p)) (hol v) u=1) ∧ regularFour (fug (lift p)) (hol v) ∧ separated (hol v) ∧
    (ordinaryFour k 1 (fug (lift p)) (hol v)).det≠0 ∧ fourHandle k 1 (fug (lift p)) (hol v)≠0 ∧ IsolatedAt (fourSolutions N k 1 (fug (lift p))) (hol v)
theorem allRank_independentFlavor (N k:ℕ)(hk:0<k)(p:Split):∃!v:Point N,activeCanonical k p v:=by
  obtain ⟨w,S,_⟩:=uniqueStage N p (levelTime k hk)
  let v:=shiftPoint (levelShift k) w
  have h:space p v:=shiftedSpace S.1 _
  have l:canonicalLog k p v:=shiftedLog hk S
  have sol:=canonicalSol h l
  have sep:separated (hol v):=levelSeparated hk S
  have eq:hol v∈fourSolutions N k 1 (fug (lift p)):=by intro u;rw [fourRows_chart];exact sol u
  refine ⟨v,⟨h,l,eq,regular_chart h,sep,actualDet hk h sol,actualHandle hk h sol sep,isolateFour (fun _=>Complex.exp_ne_zero _) (regular_chart h) eq (actualDet hk h sol)⟩,?_⟩
  intro q Q;exact unique_logs p (by exact_mod_cast hk.ne':(k:ℝ)≠0) Q.1 h (funext fun u=>(Q.2.1 u).trans (l u).symm)
#print axioms allRank_independentFlavor
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Independent
