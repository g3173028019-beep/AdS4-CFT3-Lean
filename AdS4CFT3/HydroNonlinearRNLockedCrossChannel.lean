import AdS4CFT3.HydroNonlinearRNOpticalNoCrossing

/-!
# No-crossing rigidity also fixes independently driven cross channels

Sweep polarization on the same measured response, keeping the two
master waves fixed. The cross response at arbitrary frequency is
determined by three diagonal measurements. Consequently the unit-mass
shape in the no-crossing theorem controls not only noise powers but
all real mixed-source absorption entries.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 430000
open Real Complex Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
open Mixed Grand GlobalRN

theorem port_cross_sum (m n ν R : ℝ) (A B : ℂ) (u v : Source) :
    let F:=sourcePort m n ν R A B
    F (u+v) (u+v)-F u u-F v v=2*F u v := by
  unfold sourcePort Optical.vertex forceSource
  simp only [Prod.fst_add,Prod.snd_add]
  push_cast; ring

theorem actual_cross_sum (β α K ω : ℝ) (u v : Source) :
    let F:=fun x y=>forceSpectrum β α K x y ω
    F (u+v) (u+v)-F u u-F v v=2*F u v := by
  let q:=K/chartRadius β α; let a:=(chartCharge α)^2
  let m:=rightRoot a (q^2); let n:=leftRoot a (q^2)
  let h:=admissible_chart α; let t:=realAxis (ω/chartRadius β α)
  let R:=chartRadius β α; let ν:=electricUnit (chartCharge α) R
  exact port_cross_sum m n ν (R*RN.horizonTemp (chartCharge α) R) (master h (q^2) m t) (master h (q^2) n t) u v

theorem locked_cross_response {β α b K : ℝ} (bp : 0<β) (ap : 0<α) (lt : α<b) (kn : K≠0)
    (H : LockedShape β α b K) (u v : Source) (ω : ℝ) :
    difference β α b K u v ω=commonShape β α b K ω*measuredArea β α b K u v := by
  let D:=fun x y=>difference β α b K x y ω; let J:=measuredArea β α b K
  let z:=commonShape β α b K ω
  have one (a:ℝ) :=congrArg Complex.im (actual_cross_sum β a K ω u v)
  have p:=one α; have q:=one b
  simp [Complex.sub_im,Complex.mul_im,show (2 : ℂ).re=2 from rfl,show (2 : ℂ).im=0 from rfl] at p q
  have ds:D (u+v) (u+v)-D u u-D v v=2*D u v := by
    unfold D difference; linear_combination (norm:=ring) ω*q-ω*p
  have js:J (u+v) (u+v)-J u u-J v v=2*J u v := by
    unfold J; simp only [finite_bias_matrix bp ap lt kn,Prod.fst_add,Prod.snd_add]; ring
  have a:=H.2 (u+v) ω; have d:=H.2 u ω; have e:=H.2 v ω
  change D (u+v) (u+v)=z*J (u+v) (u+v) at a
  change D u u=z*J u u at d; change D v v=z*J v v at e
  change D u v=z*J u v; linear_combination (norm:=ring) (a-d-e-ds+z*js)/2

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
