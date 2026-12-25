import AdS4CFT3.HydroElectricRNFiniteKExtremalStaticLabSigns
import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalEuclideanMatrixLimit
import AdS4CFT3.HydroElectricRNFiniteKExtremalEuclideanAxialMatrix
/-!
# Exact extremal dyonic Euclidean reactive coefficients at finite momentum

The regular static potential-coordinate coefficients l,u
are the true extremal longitudinal density and transverse
canonical magnetic responses. Their determinant is strictly
nonzero for every angle. Both actual complex bulk wave
families have already been matched on the positive
Euclidean ray. Therefore the longitudinal admittance
vanishes linearly, the transverse reactive coefficient
r σ_T has the exact static-potential limit and the Hall
entry has a finite angle-dependent limit. This is not a
claim about continuity across the real-time axis or a new
normal mode at s=0.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalLab
open Polar Polar.Extremal ExtremalAxial
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium

def extEuclideanLabLong (l u:ℝ→ℂ) (c b:ℝ) (r:ℝ):ℂ:=
  -(r:ℂ)*l r/labDen (l r) (u r) c b
def extEuclideanLabTrans (l u:ℝ→ℂ) (c b:ℝ) (r:ℝ):ℂ:=
  u r/(-(r:ℂ)*labDen (l r) (u r) c b)
def extEuclideanLabHall (l u:ℝ→ℂ) (c b:ℝ) (r:ℝ):ℂ:=
  labHall (l r) (u r) c b

lemma ext_euclidean_den_limit {l u:ℝ→ℂ} {L U:ℂ} {c b:ℝ}
    (P:Tendsto l (𝓝[>](0:ℝ)) (𝓝 L)) (Q:Tendsto u (𝓝[>](0:ℝ)) (𝓝 U)):
    Tendsto (fun r=>labDen (l r) (u r) c b) (𝓝[>](0:ℝ)) (𝓝 (labDen L U c b)):=by
  unfold labDen
  exact (((P.const_mul ((b:ℂ)^2)).mul Q).const_add ((c:ℂ)^2))

theorem ext_euclidean_lab_reactive_limits {l u:ℝ→ℂ} {L U:ℂ} {c b:ℝ}
    (P:Tendsto l (𝓝[>](0:ℝ)) (𝓝 L)) (Q:Tendsto u (𝓝[>](0:ℝ)) (𝓝 U))
    (D:labDen L U c b≠0):
    Tendsto (extEuclideanLabLong l u c b) (𝓝[>](0:ℝ)) (𝓝 0)∧
    Tendsto (fun r:ℝ=>extEuclideanLabLong l u c b r/(r:ℂ)) (𝓝[>](0:ℝ))
      (𝓝 (-L/labDen L U c b))∧
    Tendsto (fun r:ℝ=>(r:ℂ)*extEuclideanLabTrans l u c b r) (𝓝[>](0:ℝ))
      (𝓝 (-U/labDen L U c b))∧
    Tendsto (extEuclideanLabHall l u c b) (𝓝[>](0:ℝ)) (𝓝 (labHall L U c b)):=by
  let den:=fun r=>labDen (l r) (u r) c b
  have T:=ext_euclidean_den_limit (c:=c) (b:=b) P Q
  have rL:Tendsto (fun r:ℝ=>(r:ℂ)) (𝓝[>](0:ℝ)) (𝓝 0):=by
    have h:ContinuousAt (fun r:ℝ=>(r:ℂ)) 0:=Complex.continuous_ofReal.continuousAt
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  have L0:Tendsto (extEuclideanLabLong l u c b) (𝓝[>](0:ℝ)) (𝓝 0):=by
    have C:=(rL.neg.mul P).div T D
    simp only [neg_zero,zero_mul,zero_div] at C
    apply C.congr'
    filter_upwards [] with r
    change -(r:ℂ)*l r/labDen (l r) (u r) c b=extEuclideanLabLong l u c b r
    rfl
  refine ⟨L0,?_,?_,?_⟩
  · apply (P.neg.div T D).congr'
    filter_upwards [T.eventually_ne D,self_mem_nhdsWithin] with r H R
    have r0:(r:ℂ)≠0:=ofReal_ne_zero.mpr (show 0<r from R).ne'
    unfold extEuclideanLabLong
    simp only [Pi.div_apply]
    field_simp [r0,H] <;>ring
  · apply (Q.neg.div T D).congr'
    filter_upwards [T.eventually_ne D,self_mem_nhdsWithin] with r H R
    have r0:(r:ℂ)≠0:=ofReal_ne_zero.mpr (show 0<r from R).ne'
    unfold extEuclideanLabTrans
    simp only [Pi.div_apply]
    field_simp [r0,H] <;>ring
  · unfold extEuclideanLabHall labHall
    exact (((tendsto_const_nhds.sub (P.mul Q)).const_mul ((c:ℂ)*(b:ℂ))).div T D)

lemma ext_euclidean_dynamic_graph_coefficients {l u:ℝ→ℂ} {c b r:ℝ}
    (r0:0<r):
    let L:= -(r:ℂ)*l r
    let U:=u r/(-(r:ℂ))
    labDen L U c b=labDen (l r) (u r) c b∧
    L/labDen L U c b=extEuclideanLabLong l u c b r∧
    U/labDen L U c b=extEuclideanLabTrans l u c b r∧
    labHall L U c b=extEuclideanLabHall l u c b r:=by
  have r0':(r:ℂ)≠0:=ofReal_ne_zero.mpr r0.ne'
  dsimp only
  have E:-(r:ℂ)*l r*(u r/(-(r:ℂ)))=l r*u r:=by field_simp [r0'] <;>ring
  have D:labDen (-(r:ℂ)*l r) (u r/(-(r:ℂ))) c b=labDen (l r) (u r) c b:=by
    unfold labDen
    rw [mul_assoc ((b:ℂ)^2),E]
    ring
  refine ⟨D,?_,?_,?_⟩
  · rw [D];rfl
  · rw [D];unfold extEuclideanLabTrans;rw [div_div]
  · unfold labHall extEuclideanLabHall
    rw [D,E]
    rfl

theorem actual_extremal_euclidean_lab_reactive_coefficients {K ν m:ℝ}
    (K0:0<K) (ch:m^2=4*3*K) {c b:ℝ} (angle:c^2+b^2=1)
    {Xp Ep Pp Xm Em Pm Zp Sp Qp Zm Sm Qm:ℝ→ℂ}
    (A:AxialStaticRegular K (rootP 3 K) Xp Ep Pp) (As:Xp 0=1)
    (B:AxialStaticRegular K (rootM 3 K) Xm Em Pm) (Bs:Xm 0=1)
    (C:StaticOuterRegular K (rootP 3 K) Zp Sp Qp) (Cs:Qp 0+((rootP 3 K/K:ℝ):ℂ)*Zp 0=1)
    (T:StaticOuterRegular K (rootM 3 K) Zm Sm Qm) (Ts:Qm 0+((rootM 3 K/K:ℝ):ℂ)*Zm 0=1)
    {Yp Dp Ym Dm Up Jp Um Jm:ℝ→ℝ→ℂ}
    (Ap:∀r:ℝ,0<r→RegularEF 3 K (rootP 3 K) (r:ℂ) (Yp r) (Dp r)∧Yp r 0=1)
    (Am:∀r:ℝ,0<r→RegularEF 3 K (rootM 3 K) (r:ℂ) (Ym r) (Dm r)∧Ym r 0=1)
    (P:∀r:ℝ,0<r→Regular 3 K (rootP 3 K) (r:ℂ) (Up r) (Jp r)∧robin K (rootP 3 K) (r:ℂ) (Up r) (Jp r)=1)
    (M:∀r:ℝ,0<r→Regular 3 K (rootM 3 K) (r:ℂ) (Um r) (Jm r)∧robin K (rootM 3 K) (r:ℂ) (Um r) (Jm r)=1):
    let l:=fun r:ℝ=>(Longitudinal.response 3 (K:ℂ) (ν:ℂ) (rootP 3 K:ℂ) (rootM 3 K:ℂ) (Up r 0) (Um r 0)).densityElectric
    let u:=fun r:ℝ=>extResponseAA K (canonical (r:ℂ) (Yp r) (Dp r)) (canonical (r:ℂ) (Ym r) (Dm r))
    let L:=(Longitudinal.response 3 (K:ℂ) (ν:ℂ) (rootP 3 K:ℂ) (rootM 3 K:ℂ) (Zp 0) (Zm 0)).densityElectric
    let U:=extResponseAA K (Pp 0) (Pm 0)
    labDen L U c b≠0∧
      Tendsto (extEuclideanLabLong l u c b) (𝓝[>](0:ℝ)) (𝓝 0)∧
      Tendsto (fun r:ℝ=>extEuclideanLabLong l u c b r/(r:ℂ)) (𝓝[>](0:ℝ))
        (𝓝 (-L/labDen L U c b))∧
      Tendsto (fun r:ℝ=>(r:ℂ)*extEuclideanLabTrans l u c b r) (𝓝[>](0:ℝ))
        (𝓝 (-U/labDen L U c b))∧
      Tendsto (extEuclideanLabHall l u c b) (𝓝[>](0:ℝ)) (𝓝 (labHall L U c b)):=by
  dsimp only
  obtain ⟨rp,rm⟩:=roots (by norm_num:0≤(3:ℝ)) K0.le
  have L:=(actual_extremal_longitudinal_Euclidean_matrix_limit (ν:=ν) K0 A As B Bs C Cs T Ts Ap Am P M).2.2.2.1
  have U:=(actual_Euclidean_ext_axial_matrix_limit K0 ch A As B Bs Ap Am).2.2.1
  obtain ⟨l0,li⟩:=ext_static_density_entry_negative (ν:=ν) K0 C Cs T Ts
  obtain ⟨p,q,pr,qr,⟨Y1,D1,P1,F1,ys,pp⟩,⟨Y2,D2,P2,F2,xs,qq⟩,Eq⟩:=
    actual_static_axial_response_matrix K0 ch
  have ep:Pp 0=p:=((axial_static_unique K0 rp A F1 (As.trans ys.symm)).2.2 (by norm_num)).trans pp
  have eq:Pm 0=q:=((axial_static_unique K0 rm B F2 (Bs.trans xs.symm)).2.2 (by norm_num)).trans qq
  obtain ⟨u0,ui⟩:=ext_static_transverse_entry_negative K0 ch pr qr Eq
  rw [←ep,←eq] at u0 ui
  have det:=ext_static_labDen_nonzero l0 li u0 ui angle
  exact ⟨det,ext_euclidean_lab_reactive_limits L U det⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalLab
