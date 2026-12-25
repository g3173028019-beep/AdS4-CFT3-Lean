import AdS4CFT3.TwistedABJMActualOrientedLinkMargin
import AdS4CFT3.TwistedABJMActualOffShellLogJacobian
/-! # Symmetric paired real-log trial profile in a strict angular chamber

The actual lower/upper holonomies exp(x_i∓iδ_i/2) have each
pair ratio exp((x_j−x_i)+i(δ_i+δ_j)/2). If the δ profile lies
in a common interval with the true lower/upper chiral angular
orientations, averaging preserves that interval for every pair.
Uniform adjacent radial increments |x_{i+1}−x_i|≤L are sufficient
for the compact staircase links; no bound on the total radial
diameter is imposed. This is a usable inverse criterion for the
usual paired ansatz, but does not assert that its residual is small.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex
variable {m:ℕ}

def actualPairedTrialLog(x δ:Fin (m+1)→ℝ):CoeffPoint (m+1):=
  Sum.elim (fun i=>(x i:ℂ)-I*(δ i:ℂ)/2) (fun i=>(x i:ℂ)+I*(δ i:ℂ)/2)

def actualPhysicalAngleFugacity(θ:Fin 4→ℝ):Flavors:=fun a=>Complex.exp (I*(θ a:ℂ))

def actualPairedMeanAngle(δ:Fin (m+1)→ℝ)(i j:Fin (m+1)):ℝ:=(δ i+δ j)/2

theorem actual_angle_fugacity_unit(θ:Fin 4→ℝ)(a:Fin 4):
    ‖actualPhysicalAngleFugacity θ a‖=1:=Complex.norm_exp_I_mul_ofReal _

theorem actual_paired_trial_ratio(x δ:Fin (m+1)→ℝ)(i j:Fin (m+1)):
    actualExpCartanLogPoint (actualPairedTrialLog x δ) (.inr j)/
      actualExpCartanLogPoint (actualPairedTrialLog x δ) (.inl i)=
      Complex.exp (((x j-x i:ℝ):ℂ)+I*(actualPairedMeanAngle δ i j:ℂ)):=by
  unfold actualExpCartanLogPoint
  rw [←Complex.exp_sub]
  congr 1
  simp only [actualPairedTrialLog,Sum.elim_inr,Sum.elim_inl,actualPairedMeanAngle,Complex.ofReal_div,
    Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_ofNat]
  ring

theorem actual_paired_trial_ratio_norm(x δ:Fin (m+1)→ℝ)(i j:Fin (m+1)):
    ‖actualExpCartanLogPoint (actualPairedTrialLog x δ) (.inr j)/
      actualExpCartanLogPoint (actualPairedTrialLog x δ) (.inl i)‖=Real.exp (x j-x i):=by
  rw [actual_paired_trial_ratio,Complex.norm_exp]
  simp [Complex.mul_re]

def actualPairedLetterAngle(θ:Fin 4→ℝ)(δ:Fin (m+1)→ℝ)(i j:Fin (m+1))(a:Fin 4):ℝ:=
  if a.val<2 then actualPairedMeanAngle δ i j-θ a else actualPairedMeanAngle δ i j+θ a

theorem actual_paired_trial_letter(x δ:Fin (m+1)→ℝ)(θ:Fin 4→ℝ)(i j:Fin (m+1))(a:Fin 4):
    normalizedLetter (actualPhysicalAngleFugacity θ)
      (actualExpCartanLogPoint (actualPairedTrialLog x δ) (.inr j)/
        actualExpCartanLogPoint (actualPairedTrialLog x δ) (.inl i)) a=
      Complex.exp (((x j-x i:ℝ):ℂ)+I*(actualPairedLetterAngle θ δ i j a:ℂ)):=by
  rw [actual_paired_trial_ratio]
  fin_cases a <;>
    simp [normalizedLetter,actualPhysicalAngleFugacity,actualPairedLetterAngle,←Complex.exp_sub,←Complex.exp_add] <;>
    congr 1 <;> ring

theorem actual_paired_trial_letter_im(x δ:Fin (m+1)→ℝ)(θ:Fin 4→ℝ)(i j:Fin (m+1))(a:Fin 4):
    (normalizedLetter (actualPhysicalAngleFugacity θ)
      (actualExpCartanLogPoint (actualPairedTrialLog x δ) (.inr j)/
        actualExpCartanLogPoint (actualPairedTrialLog x δ) (.inl i)) a).im=
      Real.exp (x j-x i)*Real.sin (actualPairedLetterAngle θ δ i j a):=by
  rw [actual_paired_trial_letter,Complex.exp_im]
  simp [Complex.mul_re,Complex.mul_im]

def actualStrictPairedAngleChamber(θ:Fin 4→ℝ)(lo hi σ:ℝ):Prop:=
  ∀t:ℝ,lo≤t→t≤hi→
    Real.sin (t-θ 0)≤ -σ∧Real.sin (t-θ 1)<0∧
    0<Real.sin (t+θ 2)∧0<Real.sin (t+θ 3)

theorem actual_paired_mean_angle_interval(δ:Fin (m+1)→ℝ){lo hi:ℝ}
    (D:∀i,lo≤δ i∧δ i≤hi)(i j:Fin (m+1)):
    lo≤actualPairedMeanAngle δ i j∧actualPairedMeanAngle δ i j≤hi:=by
  unfold actualPairedMeanAngle
  constructor <;>linarith [(D i).1,(D i).2,(D j).1,(D j).2]

theorem actual_paired_oriented_regular(x δ:Fin (m+1)→ℝ)(θ:Fin 4→ℝ){lo hi σ:ℝ}
    (s0:0<σ)(D:∀i,lo≤δ i∧δ i≤hi)(H:actualStrictPairedAngleChamber θ lo hi σ)
    (i j:Fin (m+1)):
    let r:=actualExpCartanLogPoint (actualPairedTrialLog x δ) (.inr j)/
      actualExpCartanLogPoint (actualPairedTrialLog x δ) (.inl i)
    regular (actualPhysicalAngleFugacity θ) r∧
      actualOrientedChiralSigns (actualPhysicalAngleFugacity θ) r∧
      ‖r‖*σ≤ -(normalizedLetter (actualPhysicalAngleFugacity θ) r 0).im:=by
  let r:=actualExpCartanLogPoint (actualPairedTrialLog x δ) (.inr j)/
    actualExpCartanLogPoint (actualPairedTrialLog x δ) (.inl i)
  let Y:=actualPhysicalAngleFugacity θ
  change regular Y r∧actualOrientedChiralSigns Y r∧‖r‖*σ≤ -(normalizedLetter Y r 0).im
  have t:=actual_paired_mean_angle_interval δ D i j
  have A:=H (actualPairedMeanAngle δ i j) t.1 t.2
  have en:0<Real.exp (x j-x i):=Real.exp_pos _
  have im0:(normalizedLetter Y r 0).im=Real.exp (x j-x i)*Real.sin (actualPairedMeanAngle δ i j-θ 0):=by
    simpa [r,Y,actualPairedLetterAngle] using actual_paired_trial_letter_im x δ θ i j 0
  have im1:(normalizedLetter Y r 1).im=Real.exp (x j-x i)*Real.sin (actualPairedMeanAngle δ i j-θ 1):=by
    simpa [r,Y,actualPairedLetterAngle] using actual_paired_trial_letter_im x δ θ i j 1
  have im2:(normalizedLetter Y r 2).im=Real.exp (x j-x i)*Real.sin (actualPairedMeanAngle δ i j+θ 2):=by
    simpa [r,Y,actualPairedLetterAngle] using actual_paired_trial_letter_im x δ θ i j 2
  have im3:(normalizedLetter Y r 3).im=Real.exp (x j-x i)*Real.sin (actualPairedMeanAngle δ i j+θ 3):=by
    simpa [r,Y,actualPairedLetterAngle] using actual_paired_trial_letter_im x δ θ i j 3
  have M:‖r‖*σ≤ -(normalizedLetter Y r 0).im:=by
    rw [show ‖r‖=Real.exp (x j-x i) from actual_paired_trial_ratio_norm x δ i j,im0,←mul_neg]
    exact mul_le_mul_of_nonneg_left (by linarith [A.1]) en.le
  have S0:(normalizedLetter Y r 0).im<0:=by
    rw [im0];exact mul_neg_of_pos_of_neg en (by linarith [A.1])
  have S1:(normalizedLetter Y r 1).im<0:=by rw [im1];exact mul_neg_of_pos_of_neg en A.2.1
  have S2:0<(normalizedLetter Y r 2).im:=by rw [im2];exact mul_pos en A.2.2.1
  have S3:0<(normalizedLetter Y r 3).im:=by rw [im3];exact mul_pos en A.2.2.2
  have safe0:normalizedLetter Y r 0≠1:=by intro e;rw [e,Complex.one_im] at S0;linarith
  have safe1:normalizedLetter Y r 1≠1:=by intro e;rw [e,Complex.one_im] at S1;linarith
  have safe2:normalizedLetter Y r 2≠1:=by intro e;rw [e,Complex.one_im] at S2;linarith
  have safe3:normalizedLetter Y r 3≠1:=by intro e;rw [e,Complex.one_im] at S3;linarith
  have ny(a:Fin 4):Y a≠0:=Complex.exp_ne_zero _
  have n0: Y 0-r≠0:=by
    intro E;apply safe0;change r/Y 0=1
    exact (div_eq_one_iff_eq (ny 0)).mpr (sub_eq_zero.mp E).symm
  have n1: Y 1-r≠0:=by
    intro E;apply safe1;change r/Y 1=1
    exact (div_eq_one_iff_eq (ny 1)).mpr (sub_eq_zero.mp E).symm
  have n2:1-Y 2*r≠0:=by
    intro E;apply safe2;change Y 2*r=1
    exact (sub_eq_zero.mp E).symm
  have n3:1-Y 3*r≠0:=by
    intro E;apply safe3;change Y 3*r=1
    exact (sub_eq_zero.mp E).symm
  exact ⟨⟨mul_ne_zero n2 n3,mul_ne_zero n0 n1⟩,⟨S0.le,S1.le,S2.le,S3.le⟩,M⟩

theorem actual_paired_profile_compact_links(x δ:Fin (m+1)→ℝ)(θ:Fin 4→ℝ)
    {lo hi σ L:ℝ}(s0:0<σ)(L0:0≤L)(D:∀i,lo≤δ i∧δ i≤hi)
    (H:actualStrictPairedAngleChamber θ lo hi σ)
    (A:∀i:Fin m,|x i.succ-x i.castSucc|≤L):
    actualCompactOrientedLinks (actualPhysicalAngleFugacity θ)
      (actualExpCartanLogPoint (actualPairedTrialLog x δ)) σ (Real.exp (-L)) (Real.exp L):=by
  refine ⟨?_,?_,?_⟩
  · intro i j
    have e:=actual_paired_oriented_regular x δ θ s0 D H i j
    exact ⟨e.1,e.2.1⟩
  · intro i
    have e:=actual_paired_oriented_regular x δ θ s0 D H i i
    refine ⟨?_,?_,e.2.2⟩
    · rw [actual_paired_trial_ratio_norm]
      exact Real.exp_le_exp.mpr (by linarith)
    · rw [actual_paired_trial_ratio_norm]
      exact Real.exp_le_exp.mpr (by linarith)
  · intro i
    have e:=actual_paired_oriented_regular x δ θ s0 D H i.succ i.castSucc
    have b:=abs_le.mp (A i)
    refine ⟨?_,?_,e.2.2⟩
    · rw [actual_paired_trial_ratio_norm]
      exact Real.exp_le_exp.mpr (by linarith)
    · rw [actual_paired_trial_ratio_norm]
      exact Real.exp_le_exp.mpr (by linarith)

theorem actual_paired_profile_transverse_inverse(k:ℕ)(x δ:Fin (m+1)→ℝ)(θ:Fin 4→ℝ)
    {lo hi σ L:ℝ}(s0:0<σ)(L0:0≤L)(D:∀i,lo≤δ i∧δ i≤hi)
    (H:actualStrictPairedAngleChamber θ lo hi σ)
    (A:∀i:Fin m,|x i.succ-x i.castSucc|≤L)
    (w:CoeffPoint (m+1))(M:actualZeroNodeMeans w):
    ‖w‖≤(32*((m+1:ℕ):ℝ)^3/(Real.exp (-L)*σ/(1+Real.exp L)^2))*
      ‖actualCenteredLogVector (actualLogJacobianAction k (actualPhysicalAngleFugacity θ)
        (actualExpCartanLogPoint (actualPairedTrialLog x δ)) w)‖:=
  actual_compact_oriented_transverse_inverse k _ _ (actual_angle_fugacity_unit θ)
    s0 (Real.exp_pos _) (Real.exp_pos _).le
    (actual_paired_profile_compact_links x δ θ s0 L0 D H A) w M

#print axioms actual_paired_profile_compact_links
#print axioms actual_paired_profile_transverse_inverse
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
