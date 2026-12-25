import AdS4CFT3.TwistedABJMActualSplitSourceChartContinuity
import AdS4CFT3.TwistedABJMActualJointFlavorHolonomyContinuation
import Mathlib.Analysis.Complex.CauchyIntegral

/-! # Analytic dependence of the true unique all-rank split Bethe saddle

There is an actual unique triangular-label natural-strip
log root for each physical source. Around any balanced real
source and any balanced affine chemical direction, apply the
existing genuine complex active-root implicit branch theorem.
Lift its nearby actual nonzero Cartan holonomies by a
principal logarithm of their ratios to the actual base point.
This gives a local complex analytic log branch. The actual
moving physical natural strip persists and the exact integer
labels are locally constant by the preceding original-row
continuity theorem. Hence local analytic continuation is
forced to coincide with the true selected root along the
real source path, rather than a different nearby root.
-/
noncomputable section
open scoped Classical Topology ContDiff
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter
variable {N k:ℕ}

def actualSplitPhysicalAngles(θ:Fin 4→ℝ):Prop:=
  (∀a,0<θ a∧θ a<Real.pi)∧∑a:Fin 4,θ a=2*Real.pi

def actualSplitSelectedLog(hk:0<k)(hN:0<N)(θ:Fin 4→ℝ):CoeffPoint N:=
  if H:actualSplitPhysicalAngles θ then
    Classical.choose (actual_split_all_rank_positive_triangular_orbit hk hN θ H.1 H.2)
  else 0

theorem actual_split_selected_log_spec(hk:0<k)(hN:0<N)(θ:Fin 4→ℝ)(P:actualSplitPhysicalAngles θ):
    let w:=actualSplitSelectedLog hk hN θ
    actualSplitCartanStrip θ w∧actualSplitIntegerLabel k 0 θ w (actualTriangularPhaseLabels N)∧
      ActiveOriginalVacuum k 1 (actualPhysicalAngleFugacity θ) (actualExpCartanLogPoint w):=by
  dsimp only
  unfold actualSplitSelectedLog
  rw [dif_pos P]
  have H:=(Classical.choose_spec (actual_split_all_rank_positive_triangular_orbit hk hN θ P.1 P.2))
  exact ⟨H.1,H.2.1,H.2.2.1⟩

def actualSplitAffineAngles(θ h:Fin 4→ℝ)(r:ℝ):Fin 4→ℝ:=fun i=>θ i+r*h i

theorem actual_split_affine_physical_eventually(θ h:Fin 4→ℝ)
    (P:actualSplitPhysicalAngles θ)(B:∑a:Fin 4,h a=0):
    ∀ᶠr:ℝ in 𝓝 0,actualSplitPhysicalAngles (actualSplitAffineAngles θ h r):=by
  have A(i:Fin 4):ContinuousAt (fun r=>actualSplitAffineAngles θ h r i) 0:=by
    unfold actualSplitAffineAngles
    fun_prop
  have H(i:Fin 4):∀ᶠr:ℝ in 𝓝 0,0<actualSplitAffineAngles θ h r i∧actualSplitAffineAngles θ h r i<Real.pi:=by
    have E:=A i
    have F:actualSplitAffineAngles θ h 0 i=θ i:=by simp [actualSplitAffineAngles]
    exact (continuousAt_const.eventually_lt E (by rw [F];exact (P.1 i).1)).and
      (E.eventually_lt continuousAt_const (by rw [F];exact (P.1 i).2))
  filter_upwards [eventually_all.mpr H] with r R
  refine ⟨R,?_⟩
  unfold actualSplitAffineAngles
  rw [sum_add_distrib,←mul_sum,P.2,B,mul_zero,add_zero]

theorem actual_split_selected_affine_analytic_at_zero(hk:0<k)(hN:0<N)(θ h:Fin 4→ℝ)
    (P:actualSplitPhysicalAngles θ)(B:∑a:Fin 4,h a=0):
    AnalyticAt ℝ (fun r:ℝ=>actualSplitSelectedLog hk hN (actualSplitAffineAngles θ h r)) 0:=by
  let w:=actualSplitSelectedLog hk hN θ
  let z:=actualExpCartanLogPoint w
  obtain ⟨S,L,V⟩:=actual_split_selected_log_spec hk hN θ P
  let Y:=actualPhysicalAngleFugacity θ
  obtain ⟨G,G0,Gs,Ga,Gu⟩:=actual_joint_active_original_continuation (k:=k) (τ:=1)
    (fun _=>Complex.exp_ne_zero _) (actual_angle_fugacity_balance θ P.2) z V
  let p(s:ℂ):JointFlavorHolonomyParam:=(fun a=>Complex.exp (I*((θ a:ℂ)+s*(h a:ℂ))),1)
  have p0:p 0=(Y,1):=by
    apply Prod.ext
    · funext a;unfold p Y actualPhysicalAngleFugacity;simp
    · rfl
  have pS:ContDiffAt ℂ 2 p 0:=by unfold p;fun_prop
  let g:=G∘p
  have g0:g 0=z:=by change G (p 0)=z;rw [p0];exact G0
  have gS:ContDiffAt ℂ 2 g 0:=by
    have H:ContDiffAt ℂ 2 G (p 0):=by rw [p0];exact Gs
    exact H.comp 0 pS
  have nz(u:CoeffIndex N):z u≠0:=Complex.exp_ne_zero _
  let v(s:ℂ):CoeffPoint N:=fun u=>w u+Complex.log (g s u/z u)
  have v0:v 0=w:=by
    funext u
    change w u+Complex.log (g 0 u/z u)=w u
    rw [g0,div_self (nz u),Complex.log_one,add_zero]
  have vS:ContDiffAt ℂ 2 v 0:=by
    apply contDiffAt_pi.mpr
    intro u
    have C:ContDiffAt ℂ 2 (fun s=>g s u/z u) 0:=
      ((contDiffAt_pi.mp gS) u).div_const _
    have E:g 0 u/z u=1:=by rw [g0,div_self (nz u)]
    have Q:ContDiffAt ℂ 2 Complex.log (g 0 u/z u):=by rw [E];exact Complex.contDiffAt_log Complex.one_mem_slitPlane
    have Q':ContDiffAt ℂ 2 (fun s=>Complex.log (g s u/z u)) 0:=
      ContDiffAt.comp 0 (f:=fun s=>g s u/z u) Q C
    exact contDiffAt_const.add Q' 
  have va:AnalyticAt ℂ v 0:=Complex.analyticAt_iff_eventually_differentiableAt.mpr
    ((vS.eventually (by decide)).mono fun u M=>M.differentiableAt (by norm_num))
  have vaR:AnalyticAt ℝ (fun r:ℝ=>v (r:ℂ)) 0:=by
    have A':AnalyticAt ℝ v (0:ℂ):=va.restrictScalars
    have B':AnalyticAt ℝ (fun r:ℝ=>(r:ℂ)) 0:=Complex.ofRealCLM.analyticAt 0
    exact A'.comp (f:=fun r:ℝ=>(r:ℂ)) B' 
  let θR:=actualSplitAffineAngles θ h
  have θR0:θR 0=θ:=by funext a;simp [θR,actualSplitAffineAngles]
  let vR(r:ℝ):CoeffPoint N:=v (r:ℂ)
  have vR0:vR 0=w:=by simpa only [vR,Complex.ofReal_zero] using v0
  have θC:ContinuousAt θR 0:=by unfold θR actualSplitAffineAngles;fun_prop
  have vC:ContinuousAt vR 0:=vaR.continuousAt
  have phys:=actual_split_affine_physical_eventually θ h P B
  have Gnear:∀ᶠr:ℝ in 𝓝 0,ActiveOriginalVacuum k 1 (actualPhysicalAngleFugacity (θR r)) (g (r:ℂ)):=by
    have Yeq(r:ℝ):p (r:ℂ)=(actualPhysicalAngleFugacity (θR r),1):=by
      apply Prod.ext
      · funext a
        unfold p θR actualSplitAffineAngles actualPhysicalAngleFugacity
        push_cast
        rfl
      · rfl
    have Tc:Tendsto (fun r:ℝ=>p (r:ℂ)) (𝓝 0) (𝓝 (Y,1)):=by
      have Z:ContinuousAt (fun r:ℝ=>(r:ℂ)) 0:=Complex.continuous_ofReal.continuousAt
      have T:ContinuousAt (fun r:ℝ=>p (r:ℂ)) 0:=
        ContinuousAt.comp_of_eq pS.continuousAt Z (by simp)
      simpa only [Complex.ofReal_zero,p0] using T.tendsto
    filter_upwards [Tc.eventually Ga,phys] with r E H
    change balanced (p (r:ℂ)).1→ActiveOriginalVacuum k (p (r:ℂ)).2 (p (r:ℂ)).1 (G (p (r:ℂ))) at E
    rw [Yeq] at E
    change ActiveOriginalVacuum k 1 (actualPhysicalAngleFugacity (θR r)) (G (p (r:ℂ)))
    rw [Yeq]
    exact E (actual_angle_fugacity_balance (θR r) H.2)
  have ve:∀ᶠr:ℝ in 𝓝 0,actualExpCartanLogPoint (vR r)=g (r:ℂ):=by
    filter_upwards [Gnear] with r W
    funext u
    have ne:g (r:ℂ) u≠0:=by
      cases u with
      | inl i=>exact W.1.2.2.1.1 i
      | inr j=>exact W.1.2.2.1.2.1 j
    change Complex.exp (w u+Complex.log (g (r:ℂ) u/z u))=g (r:ℂ) u
    rw [Complex.exp_add,Complex.exp_log (div_ne_zero ne (nz u))]
    change z u*(g (r:ℂ) u/z u)=g (r:ℂ) u
    field_simp [nz u]
  have Vnear:∀ᶠr:ℝ in 𝓝 0,(∀a,0<θR r a∧θR r a<Real.pi)∧(∑a:Fin 4,θR r a)=2*Real.pi∧
      solutions k (Complex.exp 0) (actualPhysicalAngleFugacity (θR r))
        (lowerTuple (actualExpCartanLogPoint (vR r))) (upperTuple (actualExpCartanLogPoint (vR r))):=by
    filter_upwards [phys,Gnear,ve] with r R T E
    rw [E,Complex.exp_zero]
    exact ⟨R.1,R.2,T.1.2.2.2⟩
  have J:=actual_split_source_labels_persist θC vC 0
    (by rw [θR0];exact P.1) (by rw [θR0];exact P.2)
    (by rw [θR0,vR0];exact S) (actualTriangularPhaseLabels N)
    (by rw [θR0,vR0];exact L) Vnear
  have E:∀ᶠr:ℝ in 𝓝 0,vR r=actualSplitSelectedLog hk hN (θR r):=by
    filter_upwards [J,phys] with r H Q
    obtain ⟨W,M,V'⟩:=actual_split_selected_log_spec hk hN (θR r) Q
    exact actual_split_cartan_rows_injective (θR r) Q.1 Q.2 hk 0 H.1 W (funext fun u=>(H.2 u).trans (M u).symm)
  exact vaR.congr E

#print axioms actual_split_selected_affine_analytic_at_zero
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
