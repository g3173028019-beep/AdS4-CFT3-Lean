import AdS4CFT3.TwistedFlavorHandlePowerLaw
import AdS4CFT3.TwistedFlavorPhysicalLimit
/-!
# The exponent for four labeled physical chemical potentials

Undo the within-doublet sorting: the statement below uses the four
original fugacities in the original localization equations. The orbit
is constructed at every positive Chern--Simons level and every rank;
regularity, separation, isolatedness and positivity are properties of
this same orbit. Neither a precomputed root nor a density is supplied.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Complex Finset Filter Chamber Chamber.Homotopy Independent Baryonic Physical FlavorCertificate
open AdS4CFT3.Twisted.RadialPinning
open scoped Topology

theorem physical_quartet_handle_power (k:ℕ) (hk:0<k) (F:Fin 4→ℝ)
    (pos:∀i,0<F i) (total:(∑i,F i)=2*Real.pi)
    (a:F 0≠F 1) (b:F 2≠F 3) :
    ∃z:(n:ℕ)→Point n,
      (∀ n,let Z:=hol (z n);let Y:=physicalY F;
        (∀u,fourRows k 1 Y Z u=1) ∧ regularFour Y Z ∧ separated Z ∧
        (ordinaryFour k 1 Y Z).det≠0 ∧ IsolatedAt (fourSolutions n k 1 Y) Z ∧
        ∃H:ℝ,0<H ∧ fourHandle k 1 Y Z=(H:ℂ)) ∧
      (∃c C:ℝ,0<c ∧ 0<C ∧ ∀ᶠ n:ℕ in atTop,
        c*sizeScale n≤Real.log ‖fourHandle k 1 (physicalY F) (hol (z n))‖ ∧
        Real.log ‖fourHandle k 1 (physicalY F) (hol (z n))‖≤C*sizeScale n*logProfile n) ∧
      Tendsto (fun n:ℕ=>Real.log (Real.log ‖fourHandle k 1 (physicalY F) (hol (z n))‖)/Real.log (n:ℝ))
        atTop (𝓝 (3/2)) := by
  let p:=physicalRegion F pos total;let η:=physicalMean F
  obtain ⟨h,rel⟩:=physical_relabel F pos total
  have hη:Independent.allowed p η:=h
  have ha:0<p.α:=div_pos (abs_pos.mpr (sub_ne_zero.mpr a)) (by norm_num)
  have hb:0<p.β:=div_pos (abs_pos.mpr (sub_ne_zero.mpr b)) (by norm_num)
  let w:=fun n=>chosen n hk p η
  have S (n:ℕ):State p (levelTime k hk) η (w n):=chosen_state n hk hη
  let z:=fun n=>physicalPoint k η (w n)
  have handle (n:ℕ):fourHandle k 1 (physicalY F) (hol (z n))=physicalHandle k p η (w n) :=
    (permHandle rel (hol (z n))).symm
  refine ⟨z,?_,?_,?_⟩
  · intro n Z Y
    have r:∀u,fourRows k 1 Y Z u=1 := by rw [←permRows rel];exact physical_equations hk (S n)
    obtain ⟨H,hp,eq⟩:=positiveHandle hk (S n)
    have m:fourHandle k 1 Y Z=(H:ℂ):=(handle n).trans eq
    have g:=activeConsequences (k:=k) (N:=n) (Y:=Y) (z:=Z)
      (fun i=>Complex.exp_ne_zero _) (fun _=>Complex.exp_ne_zero _) (by rw [m];exact Complex.ofReal_ne_zero.mpr hp.ne') r
    exact ⟨r,g.1,g.2.1,g.2.2.1,g.2.2.2,H,hp,m⟩
  · let c:=selectedLowerRate p η k/2
    have cp:=selected_lower_rate_pos (η:=η) (k:=k) (add_pos ha hb)
    obtain ⟨C,Cp,ub⟩:=genuine_selected_handle_upper_rate hk ha hb hη w S
    have lo:=genuine_selected_handle_lower_rate hk ha hb hη w S (c:=c) (by dsimp [c];linarith)
    refine ⟨c,C,by dsimp [c];positivity,Cp,?_⟩
    filter_upwards [lo,ub,eventually_gt_atTop (0:ℕ)] with n l u hn
    rw [handle];exact ⟨((lt_div_iff₀ (scale_pos hn)).mp l).le,u⟩
  · simpa only [handle] using genuine_handle_rank_power hk ha hb hη w S

#print axioms physical_quartet_handle_power
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
