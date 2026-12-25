import AdS4CFT3.HydroElectricRNIntrinsicNormalization
import AdS4CFT3.HydroElectricRNModalDivision

/-!
# Reading the fifth optical jet from the classical ingoing equations alone

For any family of actual two-field solutions, the controlled radial
error and the integrated field normalization combine without inserting
a bound or a nonvanishing hypothesis on the boundary source. The master
coefficient below is the exact polar ratio of those boundary traces.
-/
noncomputable section
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false
open Real Complex Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet.Intrinsic

theorem normalized_error_algebra (j y g c D t : ℂ) (yn : y≠0) (b : g=c+D*t^4) :
    j/y-c=(j-g*y)/y+D*t^4 := by
  rw [sub_div,mul_div_cancel_right₀ g yn,b]; abel

theorem division_floor {L T y : ℝ} (lr : L≤T) (tp : 0≤T) (floor : 1/2<y) : L/y≤2*T := by
  have yp:0<y := lt_trans (by norm_num : (0:ℝ)<1/2) floor
  apply (div_le_iff₀ yp).mpr
  calc L≤T := lr
       _≤T*(2*y) := le_mul_of_one_le_right tp (by linarith only [floor])
       _=2*T*y := by ring

theorem ratio_of_weighted_bound {j y g c D t : ℂ} {A : ℝ} (ap : 0≤A) (ly : 1/2<‖y‖)
    (er : ‖j-g*y‖≤A*‖t‖^4) (b : g=c+D*t^4) : ‖j/y-c‖≤(2*A+‖D‖)*‖t‖^4 := by
  have yn:y≠0 := norm_pos_iff.mp (lt_trans (by norm_num : (0:ℝ)<1/2) ly)
  have est:‖(j-g*y)/y‖≤2*(A*‖t‖^4) := (norm_div (j-g*y) y).le.trans (division_floor er (mul_nonneg ap (pow_nonneg (norm_nonneg t) 4)) ly)
  have powD:‖D*t^4‖=‖D‖*‖t‖^4 := (norm_mul D (t^4)).trans (congrArg (fun x:ℝ=>‖D‖*x) (norm_pow t 4))
  have lhs:‖j/y-c‖=‖(j-g*y)/y+D*t^4‖ := congrArg (norm:ℂ→ℝ) (normalized_error_algebra j y g c D t yn b)
  exact lhs.le.trans ((norm_add_le ((j-g*y)/y) (D*t^4)).trans ((add_le_add est powD.le).trans_eq
    ((congrArg (fun x:ℝ=>x+‖D‖*‖t‖^4) (mul_assoc 2 A (‖t‖^4)).symm).trans (add_mul (2*A) ‖D‖ (‖t‖^4)).symm)))

/-- Both the normalized field and its traced current are controlled by
constants depending only on one fixed radial equation. -/
theorem trace_estimate {a : ℝ} (ha : a<3) (k m : ℝ) : ∃C≥0,∃S≥0,
    ∀(s:ℂ) (Y J:ℝ→ℂ),0≤s.re → S<‖s‖ → IsWave a k m s Y J →
      1/2<‖Y 0‖ ∧ ‖J 0/Y 0-Transfer.localCurrent (a:ℂ) k m s⁻¹‖≤C*‖s⁻¹‖^4 := by
  obtain ⟨B,bp,F⟩:=normalization ha k m
  obtain ⟨M,mp,H,hp,E⟩:=tapered_error ha k m
  let A:=(2+Real.exp 2)*M
  let D:=Radial.val (Radial.c₄ (Radial.black a) (Radial.drive a k m)) 0
  refine ⟨2*A+‖D‖,by positivity,max B H,bp.trans (le_max_left ..),?_⟩
  intro s Y J sp large W
  have bs:B<‖s‖ := (le_max_left ..).trans_lt large
  have hs:H<‖s‖ := (le_max_right ..).trans_lt large
  have normed:=F s Y J sp bs W
  have s0:0<‖s‖ := bp.trans_lt bs
  have atzero:(0:ℝ)∈Icc (0:ℝ) 1 := by norm_num
  have near:= (normed 0 atzero).2
  have tr:=norm_add_le (1-Y 0) (Y 0)
  rw [sub_add_cancel,norm_one,norm_sub_rev] at tr
  have lt:‖Y 0-1‖<1/2 := by apply (lt_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr; by_contra! h; nlinarith only [near,bs,mul_nonneg s0.le (sub_nonneg.mpr h)]
  have ly:1/2<‖Y 0‖ := by linarith only [lt,tr]
  refine ⟨ly,?_⟩
  let t:=s⁻¹; let g:=trialQuotient a k m t 0
  let c:=Transfer.localCurrent (a:ℂ) k m t
  have e:=E s Y J sp hs W (fun u hu=>(normed u hu).1) 0 atzero
  have er:=exp_taper_constant (norm_nonneg _) (show 0≤M*‖t‖^4 by positivity) atzero.1 e
  have z:Radial.val (Radial.black a) 0=1 := by simp [Radial.val,Radial.black]
  change ‖J 0-Radial.val (Radial.black a) 0*g*Y 0‖≤(2+Real.exp 2)*(M*‖t‖^4) at er
  rw [z,one_mul,←mul_assoc] at er
  exact ratio_of_weighted_bound (A:=A) (by positivity) ly er (Radial.boundary_jet a k m t)

def polarTrace (B k m : ℂ) (s : ℂ) (Y J : ℝ→ℂ) :=
  Transfer.reducedResponse B k m (J 0/Y 0) s⁻¹/Transfer.reducedSource B k (J 0/Y 0) s⁻¹

/-- No field envelope, horizon Green function bound, analyticity or
source division lemma is included as a premise of the asymptotic result. -/
theorem fifth_from_wave {ι : Type*} {l : Filter ι} {a : ℝ} (ha : a<3) (k m : ℝ)
    {B : ℂ} (root : B*(m:ℂ)=(k:ℂ)^2/2) {s : ι→ℂ} {Y J : ι→ℝ→ℂ}
    (sp : ∀i,0≤(s i).re) (big : Tendsto (fun i=>‖s i‖) l atTop)
    (waves : ∀i,IsWave a k m (s i) (Y i) (J i)) :
    Tendsto (fun i=>(polarTrace B k m (s i) (Y i) (J i)-Transfer.masterJet (a:ℂ) k m (s i)⁻¹)/
      ((s i)⁻¹)^5) l (𝓝 0) := by
  have small:Tendsto (fun i=>(s i)⁻¹) l (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
    (by simpa only [norm_inv,Function.comp_def] using tendsto_inv_atTop_zero.comp big)
  have nonzero:∀ᶠ i in l,(s i)⁻¹≠0 := (big.eventually_gt_atTop 0).mono fun i z=>inv_ne_zero (norm_pos_iff.mp z)
  obtain ⟨C,_,S,_,bound⟩:=trace_estimate ha k m
  exact Transfer.rational_remainder root (a:ℂ) small nonzero (Transfer.third_negligible small nonzero
    ((big.eventually_gt_atTop S).mono fun i z=>(bound _ _ _ (sp i) z (waves i)).2))

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet.Intrinsic
