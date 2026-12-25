import AdS4CFT3.TwistedFlavorContinuation
import AdS4CFT3.TwistedFlavorStripPhysical
import AdS4CFT3.TwistedGeneralLevelRegular
/-! # Actual, regular ABJM vacua throughout the whole flat flavor segment
For *every* finite rank and positive integral level, and |m|<π/2, there is
exactly one logarithmic vacuum with the fixed canonical labels in the common
physical holomorphic strip. Its original four-flavor Bethe products equal
one, all Weyl and matter denominators are valid, its full ordinary Jacobian
is nonsingular, and its genus-three handle does not vanish. No claim about
all vacua outside this chamber, or their sum, is made. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Strip
open Complex Finset Set Chamber Chamber.Homotopy Physical
theorem win_neg (m:ℝ)(z:ℂ):win (-m) z↔win m z:=by
  have n:imShift (-m)= -imShift m:=by unfold imShift;push_cast;ring
  simp only [win,n,sub_eq_add_neg,neg_neg,and_comm]
theorem log_neg (m:ℝ)(z:ℂ):pairLog (-m) z=pairLog m z:=by
  have n:imShift (-m)= -imShift m:=by unfold imShift;push_cast;ring
  simp only [pairLog,n,sub_eq_add_neg,neg_neg,add_comm]
theorem state_neg {N:ℕ}(m t:ℝ)(w:Point N):mState (-m) t w↔mState m t w:=by
  have f:forceRow (-m) w=forceRow m w:=by funext u;cases u <;>simp [forceRow,log_neg]
  have F:mField (-m) t w=mField m t w:=by funext u;rw [mField,mField,f]
  simp only [mState,space,win_neg,F]
theorem state_abs {N:ℕ}{m t:ℝ}{w:Point N}:mState |m| t w↔mState m t w:=by
  rcases le_total 0 m with p|p
  · rw [abs_of_nonneg p]
  · rw [abs_of_nonpos p,state_neg]
theorem everyFlavor (N:ℕ){m:ℝ}(hm:|m|<Real.pi/2)(t:TwistedContinuation.Interval):∃!w:Point N,mState m t w:=by
  obtain ⟨w,E,U⟩:=uniqueStage N (abs_nonneg m) hm t
  exact ⟨w,state_abs.mp E,fun v h=>U v (state_abs.mpr h)⟩
def canonicalLog {N:ℕ}(k:ℕ)(m:ℝ)(v:Point N):Prop:=∀u,logBAE m k v u=(canonical u:ℂ)*period
theorem levelLog {N k:ℕ}{m:ℝ}(hk:0<k){w:Point N}(S:mState m (levelTime k hk) w)(u:Cartan N):
    logBAE m k w u=(canonical u:ℂ)*period+((k:ℂ)-1)*Homotopy.center:=by
  have kn:(k:ℂ)≠0:=by exact_mod_cast hk.ne'
  have kr:(k:ℝ)≠0:=by exact_mod_cast hk.ne'
  have e:=congrFun S.2 u
  change mField m ((k:ℝ)⁻¹) w u=goal ((k:ℝ)⁻¹) u at e
  rw [scaledField m (inv_ne_zero kr)] at e;rw [one_div,inv_inv] at e
  simp only [goal,Complex.ofReal_inv,Complex.ofReal_natCast] at e
  calc
    logBAE m k w u=(k:ℂ)*((k:ℂ)⁻¹*logBAE m k w u):=by rw [←mul_assoc,mul_inv_cancel₀ kn,one_mul]
    _=_:=by rw [e];field_simp [kn];ring
theorem shiftedLog {N k:ℕ}{m:ℝ}(hk:0<k){w:Point N}(S:mState m (levelTime k hk) w):
    canonicalLog k m (shiftPoint (levelShift k) w):=by
  intro u;have kn:(k:ℂ)≠0:=by exact_mod_cast hk.ne'
  have f:forceRow m (shiftPoint (levelShift k) w) u=forceRow m w u:=by cases u <;>simp only [forceRow,shift_dif]
  have e:=levelLog hk S u;unfold logBAE at e ⊢
  rw [f];simp only [shiftPoint,levelShift,Complex.ofReal_natCast] at e ⊢;field_simp [kn] at *;linear_combination e
theorem shiftedSpace {N:ℕ}{m:ℝ}{w:Point N}(h:space m w)(c:ℂ):space m (shiftPoint c w):=by
  intro i j;rw [shift_dif];exact h i j
theorem canonicalSol {N k:ℕ}{m:ℝ}{v:Point N}(h:space m v)(l:canonicalLog k m v):∀u,rows k (mass m) (hol v) u=1:=by
  intro u;rw [←exp_rows h];exact Complex.exp_eq_one_iff.mpr ⟨canonical u,l u⟩
theorem logSep {N k:ℕ}{m:ℝ}(hk:0<k){w:Point N}(S:mState m (levelTime k hk) w):separated w:=by
  have lo:Function.Injective (w∘low):=by
    intro i j e;change w (low i)=w (low j) at e
    have g:logBAE m k w (low i)=logBAE m k w (low j):=by
      change (k:ℂ)*w (low i)+(∑l,pairLog m (w (high l)-w (low i)))=(k:ℂ)*w (low j)+(∑l,pairLog m (w (high l)-w (low j)))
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
theorem levelSeparated {N k:ℕ}{m:ℝ}(hk:0<k){w:Point N}(S:mState m (levelTime k hk) w):
    separated (hol (shiftPoint (levelShift k) w)):=by
  rw [shifted_hol];apply separated_rotate _ (Complex.exp_ne_zero _)
  have chart:=physicalChartState (abs_nonneg m) (state_abs.mpr S)
  constructor
  · intro i j e;apply (logSep hk S).1;exact exp_inj_chart (chart _) (chart _) e
  · intro i j e;apply (logSep hk S).2;exact exp_inj_chart (chart _) (chart _) e
def activeCanonical {N:ℕ}(k:ℕ)(m:ℝ)(v:Point N):Prop:=space m v ∧ canonicalLog k m v ∧
    (∀u,fourRows k 1 (fug (mass m)) (hol v) u=1) ∧ regularFour (fug (mass m)) (hol v) ∧ separated (hol v) ∧
    (ordinaryFour k 1 (fug (mass m)) (hol v)).det≠0 ∧ fourHandle k 1 (fug (mass m)) (hol v)≠0
theorem allRank_flat_flavor (N k:ℕ)(hk:0<k){m:ℝ}(hm:|m|<Real.pi/2):∃!v:Point N,activeCanonical k m v:=by
  obtain ⟨w,S,_⟩:=everyFlavor N hm (levelTime k hk)
  let v:=shiftPoint (levelShift k) w
  have h:space m v:=shiftedSpace S.1 _
  have l:canonicalLog k m v:=shiftedLog hk S
  have sol:=canonicalSol h l
  have sep:separated (hol v):=levelSeparated hk S
  refine ⟨v,⟨h,l,by rw [fourRows_chart];exact sol,regular_chart h,sep,actualDet hk h sol,actualHandle hk h sol sep⟩,?_⟩
  intro q Q;exact unique_logs m (by exact_mod_cast hk.ne':(k:ℝ)≠0) Q.1 h (funext fun u=>(Q.2.1 u).trans (l u).symm)
#print axioms everyFlavor
#print axioms allRank_flat_flavor
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Strip

