import AdS4CFT3.BulkBallSphericalPiola

/-!
# Actual Gauss law on the off-center half-ball

The spherical Piola current lives on a rectangular parameter box,
so the Bochner divergence theorem applies even at the collapsed
radial/polar faces. Their fluxes vanish identically; the two
azimuthal faces are periodic and cancel. What remains is precisely
the physical hemisphere and the boundary disk, with opposite normals.
-/
noncomputable section
open Real Set MeasureTheory
namespace AdS4CFT3.BulkBallGravity

def low : Three := ![0,0,0]
def high (R : ℝ) : Three := ![R,π/2,2*π]
def faceBox (R : ℝ) (i : Fin 3) := Icc (low ∘ Fin.succAbove i) (high R ∘ Fin.succAbove i)
def coordVolume (a b : ℝ) (F : Three→Three) (p : Three) :=
  (p 0)^2*sin (p 1)*coordTrace (fderiv ℝ F (location a b (p 0) (p 1) (p 2)))

theorem box_order {R : ℝ} (rp : 0≤R) : low≤high R := by
  intro i; fin_cases i <;> simp [low,high] <;> positivity

theorem smooth_location (a b : ℝ) :
    ContDiff ℝ 1 (fun p:Three=>location a b (p 0) (p 1) (p 2)) := by
  apply contDiff_pi.mpr; intro i; fin_cases i <;> simp [location,rad] <;> fun_prop

theorem smooth_current {F : Three→Three} (C : ContDiff ℝ 1 F) (a b : ℝ) :
    ContDiff ℝ 1 (chartCurrent F a b) := by
  have H:=C.comp (smooth_location a b)
  have K (i:Fin 3) : ContDiff ℝ 1 (fun p:Three=>F (location a b (p 0) (p 1) (p 2)) i) :=
    contDiff_pi.mp H i
  have K0:=K 0; have K1:=K 1; have K2:=K 2
  have loc:=smooth_location a b
  apply contDiff_pi.mpr; intro i; fin_cases i <;>
    simp [chartCurrent,radialCurrent,polarCurrent,azimuthCurrent,flatDot,Fin.sum_univ_succ,rad,mer,az] <;> fun_prop

theorem trace_cont {F : Three→Three} (C : ContDiff ℝ 1 F) :
    Continuous (fun p:Three=>coordTrace (fderiv ℝ F p)) := by
  have component (i : Fin 3) : Continuous (fun p:Three=>fderiv ℝ F p (Pi.single i 1) i) := by
    have V : Continuous (fun p:Three=>fderiv ℝ F p (Pi.single i (1:ℝ) : Three)) :=
      (C.continuous_fderiv (by norm_num)).clm_apply continuous_const
    exact (continuous_apply i).comp V
  exact continuous_finsetSum (Finset.univ : Finset (Fin 3)) (fun i _=>component i)

theorem partial_actual {F : Three→Three} (D : DifferentiableAt ℝ F p) (i:Fin 3) :
    fderiv ℝ F p (Pi.single i 1) i=
      deriv (fun t=>F (Function.update p i t) i) (p i) := by
  have H:=D.hasFDerivAt.comp_hasDerivAt_of_eq (p i) (hasDerivAt_update p i (p i)) (by simp)
  exact (hasDerivAt_pi.mp H i).deriv.symm

theorem chart_trace {F : Three→Three} (C : ContDiff ℝ 1 F) (a b : ℝ) (p : Three) :
    coordTrace (fderiv ℝ (chartCurrent F a b) p)=coordVolume a b F p := by
  have D:=(smooth_current C a b).differentiable one_ne_zero p
  have H:=chart_piola a b (p 0) (p 1) (p 2) (C.differentiable one_ne_zero _).hasFDerivAt
  unfold coordTrace
  rw [show (∑i:Fin 3,fderiv ℝ (chartCurrent F a b) p (Pi.single i 1) i)=
    ∑i:Fin 3,deriv (fun t=>chartCurrent F a b (Function.update p i t) i) (p i) from
    Finset.sum_congr rfl (fun i _=>partial_actual D i)]
  rw [Fin.sum_univ_three]
  simpa [chartCurrent,Function.update_of_ne,coordVolume] using H

theorem coord_gauss {F : Three→Three} (C : ContDiff ℝ 1 F) (a b : ℝ) {R : ℝ} (rp : 0≤R) :
    (∫p in Icc low (high R),coordVolume a b F p)=
    ∑i:Fin 3,((∫q in faceBox R i,chartCurrent F a b (i.insertNth (high R i) q) i)-
        ∫q in faceBox R i,chartCurrent F a b (i.insertNth (low i) q) i) := by
  let K:=chartCurrent F a b
  have CK:=smooth_current C a b
  have T : (fun p=>∑i:Fin 3,fderiv ℝ K p (Pi.single i 1) i)=coordVolume a b F :=
    funext (chart_trace C a b)
  have I : IntegrableOn (fun p=>∑i:Fin 3,fderiv ℝ K p (Pi.single i 1) i) (Icc low (high R)) :=
    (trace_cont CK).continuousOn.integrableOn_compact isCompact_Icc
  have H:=integral_divergence_of_hasFDerivAt_off_countable low (high R) (box_order rp)
    K (fderiv ℝ K) ∅ countable_empty CK.continuous.continuousOn
    (fun p _=>(CK.differentiable one_ne_zero p).hasFDerivAt) I
  rw [←T]; exact H

theorem insert0 (r : ℝ) (q : Fin 2→ℝ) :
    (Fin.insertNth (0:Fin 3) r q : Three)=![r,q 0,q 1] := by
  ext i; fin_cases i <;> rfl
theorem insert1 (θ : ℝ) (q : Fin 2→ℝ) :
    (Fin.insertNth (1:Fin 3) θ q : Three)=![q 0,θ,q 1] := by
  ext i; fin_cases i <;> rfl
theorem insert2 (φ : ℝ) (q : Fin 2→ℝ) :
    (Fin.insertNth (2:Fin 3) φ q : Three)=![q 0,q 1,φ] := by
  ext i; fin_cases i <;> rfl

theorem halfball_gauss {F : Three→Three} (C : ContDiff ℝ 1 F) (a b : ℝ) {R : ℝ} (rp : 0≤R) :
    (∫p in Icc low (high R),coordVolume a b F p)=
      (∫q in faceBox R 0,radialCurrent F a b R (q 0) (q 1))+
       ∫q in faceBox R 1,polarCurrent F a b (q 0) (π/2) (q 1) := by
  have peri (r θ : ℝ) : azimuthCurrent F a b r θ (2*π)=azimuthCurrent F a b r θ 0 := by
    simp [azimuthCurrent,az,location,rad,Real.cos_two_pi,Real.sin_two_pi]
  have D (r φ : ℝ) : polarCurrent F a b r 0 φ=0 := by simp [polarCurrent]
  have E (θ φ : ℝ) : radialCurrent F a b 0 θ φ=0 := by simp [radialCurrent]
  rw [coord_gauss C a b rp]
  change _=_; rw [Fin.sum_univ_three]
  simp only [insert0,insert1,insert2,low,high,chartCurrent,Matrix.cons_val_zero,Matrix.cons_val_one,
    show ∀x y z:ℝ, (![x,y,z] : Three) 2=z from fun _ _ _=>rfl]
  simp [D,E,peri]

#print axioms halfball_gauss
end AdS4CFT3.BulkBallGravity
