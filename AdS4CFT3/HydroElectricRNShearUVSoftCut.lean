import AdS4CFT3.HydroElectricRNShearUVClassicalMinimum
/-!
# Arbitrary cuts of the variational domain at a soft Euclidean horizon

When k/(3−a)≤1 the actual wave need not be C¹ at the RN horizon.
A proof that tests it directly against a global C¹ dual flux omits
this regime. Any admissible path may instead be cut at an arbitrary
inner regulator u<1, with bounded intermediate field and a genuine
nonnegative remaining horizon action.
-/
noncomputable section
set_option maxHeartbeats 330000
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV

def restrictPiece {a k l u:ℝ} (p:Piece a k l u) {j m:ℝ} (lj:l≤j) (jm:j≤m) (mu:m≤u):Piece a k j m where
  y:=p.y
  d:=p.d
  cy:=p.cy.mono (Icc_subset_Icc lj mu)
  cd:=p.cd.mono (Icc_subset_Icc lj mu)
  slope:=fun x h=>p.slope x ⟨lj.trans_lt h.1,h.2.trans_le mu⟩
  finite:= (intervalIntegrable_iff_integrableOn_Ioc_of_le jm).mpr
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le ((lj.trans jm).trans mu)).mp p.finite).mono_set (Ioc_subset_Ioc lj mu))

theorem Chain.uniform_cuts {a k l u v w E:ℝ} (p:Chain a k l v u w E):
    ∃M:ℝ,0≤M ∧ ∀s∈Icc l u,∃y A B,
      |y|≤M ∧ Chain a k l v s y A ∧ Chain a k s y u w B ∧ E=A+B:=by
  induction p with
  | @single l u ord p=>
    obtain ⟨m,h⟩:=isCompact_Icc.exists_bound_of_continuousOn p.cy
    refine ⟨max 0 m,le_max_left ..,?_⟩;intro s hs
    let f:=restrictPiece p (le_refl _) hs.1 hs.2
    let g:=restrictPiece p hs.1 hs.2 (le_refl _)
    have A:=Chain.single hs.1 f;have B:=Chain.single hs.2 g
    refine ⟨p.y s,_,_,?_,A,B,?_⟩
    · simpa only [Real.norm_eq_abs] using (h s hs).trans (le_max_right 0 m)
    · exact (intervalIntegral.integral_add_adjacent_intervals f.finite g.finite).symm
  | @glue l m u yl ym yu e g p q A B=>
    obtain ⟨a,az,i⟩:=A;obtain ⟨b,bz,j⟩:=B
    refine ⟨max a b,az.trans (le_max_left ..),?_⟩;intro s hs
    by_cases cut:s≤m
    · obtain ⟨y,E,F,n,L,R,id⟩:=i s ⟨hs.1,cut⟩
      exact ⟨y,E,F+g,n.trans (le_max_left ..),L,R.glue q,by linarith only [id]⟩
    · obtain ⟨y,E,F,n,L,R,id⟩:=j s ⟨(lt_of_not_ge cut).le,hs.2⟩
      exact ⟨y,e+E,F,n.trans (le_max_right ..),p.glue L,R,by linarith only [id]⟩

structure InteriorStationary (a k δ:ℝ) where
  y : ℝ→ℝ
  d : ℝ→ℝ
  p : ℝ→ℝ
  q : ℝ→ℝ
  cy : ContinuousOn y (Ico δ 1)
  cd : ContinuousOn d (Ico δ 1)
  cp : ContinuousOn p (Ico δ 1)
  cq : ContinuousOn q (Ico δ 1)
  dy : ∀z∈Ioo δ 1,HasDerivAt y (d z) z
  dp : ∀z∈Ioo δ 1,HasDerivAt p (q z) z
  moment : ∀z∈Ico δ 1,p z=Tensor.black a z*d z/z^2
  source : ∀z∈Ico δ 1,q z=k^2*y z/(Tensor.black a z*z^2)
  left : y δ=1
  ytip : Tendsto y (𝓝[<]1) (𝓝 0)
  ptip : Tendsto p (𝓝[<]1) (𝓝 0)

theorem interior_costs {a k δ:ℝ} (hot:a<3) (kp:0<k) (dp:0<δ) (S:InteriorStationary a k δ) {z:ℝ} (h:z∈Ico δ 1):
    density a k S.y S.d z=S.p z*S.d z+S.q z*S.y z ∧
    costate a k S.p S.q z=S.p z*S.d z+S.q z*S.y z:=by
  have zp:=dp.trans_le h.1;have f:=Tensor.black_positive hot ⟨zp.le,h.2⟩
  unfold density energy costate dual
  rw [S.moment z h,S.source z h];constructor <;>field_simp [kp.ne',zp.ne',f.ne'] <;>ring

theorem inner_pairing {a k δ s:ℝ} (hot:a<3) (kp:0<k) (dp:0<δ) (S:InteriorStationary a k δ) (ds:δ≤s) (sh:s<1):
    (∫z in δ..s,density a k S.y S.d z)=S.p s*S.y s-S.p δ ∧
    (∫z in δ..s,costate a k S.p S.q z)=S.p s*S.y s-S.p δ:=by
  let G:=fun z=>S.p z*S.d z+S.q z*S.y z
  have inc:Icc δ s⊆Ico δ 1:=fun _ h=>⟨h.1,h.2.trans_lt sh⟩
  have C:ContinuousOn G (Icc δ s):=((S.cp.mul S.cd).add (S.cq.mul S.cy)).mono inc
  have F:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ds ((S.cp.mul S.cy).mono inc)
    (fun z h=>((S.dp z ⟨h.1,h.2.trans sh⟩).fun_mul (S.dy z ⟨h.1,h.2.trans sh⟩)).congr_deriv
      (show S.q z*S.y z+S.p z*S.d z=G z by dsimp [G];ring)) (C.intervalIntegrable_of_Icc (μ:=volume) ds)
  change (∫z in δ..s,G z)=S.p s*S.y s-S.p δ*S.y δ at F;rw [S.left,mul_one] at F
  constructor
  · rw [←F];apply intervalIntegral.integral_congr;intro z h;rw [uIcc_of_le ds] at h
    exact (interior_costs hot kp dp S (inc h)).1
  · rw [←F];apply intervalIntegral.integral_congr;intro z h;rw [uIcc_of_le ds] at h
    exact (interior_costs hot kp dp S (inc h)).2

end AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV
