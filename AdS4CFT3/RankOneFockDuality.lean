import AdS4CFT3.AbelianZeroLines
import AdS4CFT3.RankOneFockStates
import AdS4CFT3.RankOnePolarABJM
/-! Direct rank-one gauge/orbifold character equality, including
two polar Wilson sources, general flavor backgrounds and Ω. Both
sides have actual convergent constructions. This compares a protected
compact-contour localization calculation to the free zero-mode
orbifold supertrace, not the entire ABJM/quantum-gravity duality. -/
noncomputable section
namespace AdS4CFT3.RankOneFockDuality
open Complex Filter RankOneBF RankOneBFMolien RankOneWilson RankOneTwistedABJM RankOneTwistedSector RankOnePolarABJM
open TwistedChiralFactor TwistedCircleProduct TwistedABJMMatter DiscreteFock AbelianZeroLines FockStates
open scoped BigOperators Topology
def chamber {d:ℤ} {n:Fl→ℤ} (a:Fl→ℂ) (u:Mode d n):Bool:=decide ((a u.1).im<0)
theorem chamber_damped (d:ℤ) (n:Fl→ℤ) (a:Fl→ℂ) (hs:∀i,(a i).im≠0) (α ω:ℝ) (u:Mode d n):
    ‖energy a (angle α) (ω:ℂ) (chamber a) u‖<1:=by
  have e:(base a (angle α) (ω:ℂ) u).im=(a u.1).im:=by simp [base,angle,Complex.add_im,Complex.mul_im]
  rw [energy,fugacity,Complex.norm_exp,Real.exp_lt_one_iff,Complex.mul_re]
  by_cases h:(a u.1).im<0
  · simp [orient,chamber,h,e]
  · have P:0<(a u.1).im:=lt_of_le_of_ne (le_of_not_gt h) (Ne.symm (hs u.1))
    simp [orient,chamber,h,e,P]
theorem at_root (k:ℕ) (d:ℤ) {n:Fl→ℤ} (tw:twist n) (a:Fl→ℂ) (α:ℝ) (ω:ℂ) (B:Mode d n→Bool) (j:ℕ):
    four d n a (angle (α+j/(k:ℝ))) ω=pref a (angle α) ω B*
      character ferm (energy a (angle α) ω B) (qline B) (shiftCharge d n B) (unitRoot k^j):=by
  have x:fugacity (angle (j/(k:ℝ)))=unitRoot k^j:=by simpa [angle,fugacity] using fug_shift k 0 j
  rw [show angle (α+j/(k:ℝ))=angle α+angle (j/(k:ℝ)) by unfold angle;push_cast;ring,factorization d tw _ _ _ _ B,x]
theorem dressed (k:ℕ) [NeZero k] (d Q:ℤ) {n:Fl→ℤ} {a:Fl→ℂ} {ω:ℂ} (tw:twist n) (h:contour n a ω)
    (α:ℝ) (B:Mode d n→Bool):
    rootMean k (α:T) (decorate Q (hol d tw h))=(fugacity (angle α))^Q*pref a (angle α) ω B*
      avg k (character ferm (energy a (angle α) ω B) (qline B) (Q+shiftCharge d n B)):=by
  have e (j:ℕ):decorate Q (hol d tw h) (roots k (α:T) j)=(fugacity (angle α))^Q*pref a (angle α) ω B*
      character ferm (energy a (angle α) ω B) (qline B) (Q+shiftCharge d n B) (unitRoot k^j):=by
    have nz:(unitRoot k^j)≠0:=pow_ne_zero _ (Complex.exp_ne_zero _)
    rw [show roots k (α:T) j=((α+j/(k:ℝ):ℝ):T) from rfl,decorate,ContinuousMap.mul_apply,fug_char,hol_coe,
      at_root k d tw _ _ _ B,fug_shift,mul_zpow,character,character,zpow_add₀ nz];ring
  unfold rootMean;simp_rw [e];unfold avg;rw [←Finset.mul_sum,mul_left_comm]
def occupations (k:ℕ) (d Q:ℤ) (n:Fl→ℤ) (a:Fl→ℂ):=
  Physical (ι:=Mode d n) k ferm (qline (chamber a)) (Q+shiftCharge d n (chamber a))
def stateTrace (k:ℕ) (d Q:ℤ) (n:Fl→ℤ) (a:Fl→ℂ) (α ω:ℝ) (p:occupations k d Q n a):ℂ:=
  fugacity (angle α)^Q*pref (d:=d) (n:=n) a (angle α) (ω:ℂ) (chamber a)*
    amplitude ferm (energy a (angle α) (ω:ℂ) (chamber a)) p.val
theorem projected_states (k:ℕ) [NeZero k] (d Q:ℤ) {n:Fl→ℤ} {a:Fl→ℂ} (tw:twist n) (ha:∀i,(a i).im≠0) (α ω:ℝ):
    HasSum (stateTrace k d Q n a α ω)
      (rootMean k (α:T) (decorate Q (hol d tw (horizontal_contour n a ha ω)))):=by
  rw [dressed k d Q tw _ α (chamber a)]
  exact (physical_sum k ferm (energy a (angle α) (ω:ℂ) (chamber a)) (qline (chamber a))
    (Q+shiftCharge d n (chamber a)) (fun i _=>chamber_damped d n a ha α ω i)).mul_left _
theorem index_state_character (k:ℕ) [NeZero k] (α ω:ℝ) {n:Fl→ℤ} {a:Fl→ℂ} (tw:twist n) (ha:∀i,(a i).im≠0)
    (D:ℕ→Finset ℤ) (included:∀M,0∈D M):
    Summable (fun p=>‖stateTrace k 0 0 n a α ω p‖) ∧
    Tendsto (fun M=>rawProject k M (α:T) (D M) (fun d=>hol d tw (horizontal_contour n a ha ω))) atTop
      (𝓝 (∑'p,stateTrace k 0 0 n a α ω p)):=by
  have H:=projected_states k 0 0 tw ha α ω
  refine ⟨H.summable.norm,?_⟩;rw [H.tsum_eq]
  have e (f:C(T,ℂ)):decorate 0 f=f:=by ext t;simp only [decorate,ContinuousMap.mul_apply,ch,AddCircle.fourier_zero,one_mul]
  rw [e];exact rank_one_bf k (α:T) D included _
def rotation (k:ℕ) (β:ℝ):ℝ:=2*Real.pi*((k:ℝ)*β)
theorem rot (k:ℕ) (β:ℝ):omega k β=((rotation k β:ℝ):ℂ):=by simp [omega,rotation,angle]
def weightCorrelator (k:ℕ) (d Q Qt:ℤ) (σ τ:Bool) (n:Fl→ℤ) (a:Fl→ℂ) (α β:ℝ)
    (p:occupations k d Q n a):ℂ:=
  omegaPhase k β^(-(sign τ*Qt*d))*stateTrace k d Q n a (shifted α β (sign σ*Q) (sign τ*Qt)) (rotation k β) p
theorem hol_agree (d:ℤ) {n:Fl→ℤ} {a:Fl→ℂ} {ω ω':ℂ} (tw:twist n) (e:ω=ω') (h:contour n a ω'):
    hol d tw (e.symm ▸ h)=hol d tw h:=by subst ω';rfl
theorem wilson_state_character (k:ℕ) [NeZero k] (Q Qt d:ℤ) (σ τ:Bool) (α β:ℝ) (D:ℕ→Finset ℤ)
    {n:Fl→ℤ} {a:Fl→ℂ} (tw:twist n) (ha:∀i,(a i).im≠0) (hit:(k:ℤ)*d+Q+Qt=0) (inc:∀ᶠ M in atTop,d∈D M):
    Summable (fun p=>‖weightCorrelator k d Q Qt σ τ n a α β p‖) ∧
    Tendsto (level k Q Qt σ τ α β D tw ((rot k β).symm ▸ horizontal_contour n a ha (rotation k β))) atTop
      (𝓝 (∑'p,weightCorrelator k d Q Qt σ τ n a α β p)):=by
  have H:HasSum (weightCorrelator k d Q Qt σ τ n a α β)
      (omegaPhase k β^(-(sign τ*Qt*d))*rootMean k ((shifted α β (sign σ*Q) (sign τ*Qt):ℝ):T)
        (decorate Q (hol d tw (horizontal_contour n a ha (rotation k β))))):=
    (projected_states k d Q tw ha _ _).mul_left _
  refine ⟨H.summable.norm,?_⟩;rw [H.tsum_eq]
  unfold level
  have S:=selected k Q Qt (sign σ*Q) (sign τ*Qt) d (α:T) (β:T) D (fun m=>hol m tw (horizontal_contour n a ha (rotation k β))) hit inc
  have eqn:eff (α:T) (β:T) (sign σ*Q) (sign τ*Qt)=((shifted α β (sign σ*Q) (sign τ*Qt):ℝ):T):=by
    rw [eff,←AddCircle.coe_zsmul,zsmul_eq_mul,←AddCircle.coe_sub];rfl
  rw [phase_char,eqn] at S
  convert S using 1
  funext M;apply congrArg (fun F:ℤ→C(T,ℂ)=>RankOneWilson.raw k M Q Qt (sign σ*Q) (sign τ*Qt) (α:T) (β:T) (D M) F)
  funext m;exact hol_agree m tw (rot k β) _
end AdS4CFT3.RankOneFockDuality
#print axioms AdS4CFT3.RankOneFockDuality.index_state_character
#print axioms AdS4CFT3.RankOneFockDuality.wilson_state_character
