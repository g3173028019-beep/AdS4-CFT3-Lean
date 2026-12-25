import AdS4CFT3.BulkBallCartesianFirstLaw

/-!
# Exact half-ball virial identity for deformations of the RT wedge

The dilation-plus-translation current has zero flux through the RT
hemisphere, where its prefactor vanishes, and through the planar
AdS boundary, where its normal component vanishes. The integrated
derivative of a packet is therefore replaced by a local bulk term.
This is the integration by parts needed for the BF-stable entropy
shape response; it is not assumed as a transport axiom.
-/
noncomputable section
open Real Set MeasureTheory
namespace AdS4CFT3.ScalarPacket.Shape
open BulkBallGravity

def translate (vx vy : ℝ) : Three := ![vx,vy,0]
def weight (f : Three→ℝ) (p : Three) := (1-originSq 0 0 p)*f p
def companion (f : Three→ℝ) (vx vy : ℝ) (p : Three) : Three :=
  weight f p • (p+translate vx vy)

theorem companion_smooth {f : Three→ℝ} (C : ContDiff ℝ 1 f) (vx vy : ℝ) :
    ContDiff ℝ 1 (companion f vx vy) := by
  unfold companion weight originSq; fun_prop

theorem trace_times_direction (f : Three→ℝ) {p : Three} (D : DifferentiableAt ℝ f p) (v : Three) :
    coordTrace (fderiv ℝ (fun q:Three=>f q • (q+v)) p)=
      fderiv ℝ f p (p+v)+3*f p := by
  let V:=p+v
  have J:=D.hasFDerivAt.fun_smul ((hasFDerivAt_id p).add_const v)
  simp only [id_eq] at J
  rw [J.fderiv]
  have split : (∑i:Fin 3,V i • (Pi.single i 1:Three))=V := by
    ext k; simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul]
  have S:=congrArg (fderiv ℝ f p) split
  simp only [map_sum,map_smul,smul_eq_mul] at S
  calc coordTrace _=(∑i:Fin 3,V i*(fderiv ℝ f p (Pi.single i 1)))+3*f p := by
        simp [coordTrace,Fin.sum_univ_three,Pi.single_apply,V,smul_eq_mul]; ring
       _=_ := by rw [S]

theorem exact_divergence {f : Three→ℝ} (C : ContDiff ℝ 1 f) (vx vy : ℝ) (p : Three) :
    coordTrace (fderiv ℝ (companion f vx vy) p)=
      (1-originSq 0 0 p)*fderiv ℝ f p (p+translate vx vy)+
        (3-5*originSq 0 0 p-2*((p 0)*vx+(p 1)*vy))*f p := by
  have H : ContDiff ℝ 1 (weight f) := by unfold weight originSq; fun_prop
  change coordTrace (fderiv ℝ (fun q:Three=>weight f q • (q+translate vx vy)) p)=_
  rw [trace_times_direction (weight f) (H.differentiable one_ne_zero p)]
  have X (i:Fin 3) : HasFDerivAt (fun q:Three=>q i) (ContinuousLinearMap.proj i) p :=
    (ContinuousLinearMap.proj i : Three→L[ℝ]ℝ).hasFDerivAt
  have sq (i:Fin 3):= (X i).fun_mul (X i)
  have J:=(((sq 0).fun_add (sq 1)).fun_add (sq 2)).const_sub 1
  have K:=J.fun_mul (C.differentiable one_ne_zero p).hasFDerivAt
  have eq : weight f=fun q:Three=>(1-(q 0*q 0+q 1*q 1+q 2*q 2))*f q := by
    funext q; simp [weight,originSq,pow_two]
  rw [eq,K.fderiv]
  have p0 : Matrix.vecHead p=p 0 := rfl
  have p1 : Matrix.vecHead (Matrix.vecTail p)=p 1 := rfl
  have p2 : Matrix.vecHead (Matrix.vecTail (Matrix.vecTail p))=p 2 := rfl
  simp [originSq,translate,smul_eq_mul,p0,p1,p2]; ring

theorem hemisphere_zero (f : Three→ℝ) (vx vy θ φ : ℝ) :
    radialCurrent (companion f vx vy) 0 0 1 θ φ=0 := by
  have r : originSq 0 0 (location 0 0 1 θ φ)=1 := by
    have H:=coords_radius 0 0 (![1,θ,φ] : Three)
    change originSq 0 0 (location 0 0 1 θ φ)=(1:ℝ)^2 at H
    simpa only [one_pow] using H
  simp [radialCurrent,companion,weight,r,flatDot]

theorem boundary_zero (f : Three→ℝ) (vx vy r φ : ℝ) :
    polarCurrent (companion f vx vy) 0 0 r (π/2) φ=0 := by
  simp [polarCurrent,companion,translate,flatDot,mer,location,rad,Fin.sum_univ_three]

theorem integrated_virial {f : Three→ℝ} (C : ContDiff ℝ 1 f) (vx vy : ℝ) :
    (∫p in capRegion 0 0 1,(1-originSq 0 0 p)*fderiv ℝ f p (p+translate vx vy)+
        (3-5*originSq 0 0 p-2*((p 0)*vx+(p 1)*vy))*f p)=0 := by
  simp_rw [←exact_divergence C vx vy]
  rw [wedge_change (by norm_num : 0<(1:ℝ)) 0 0]
  change (∫p in Icc low (high 1),coordVolume 0 0 (companion f vx vy) p)=0
  rw [halfball_gauss (companion_smooth C vx vy) 0 0 (by norm_num : 0≤(1:ℝ))]
  simp_rw [hemisphere_zero,boundary_zero]; simp

#print axioms integrated_virial
end AdS4CFT3.ScalarPacket.Shape
