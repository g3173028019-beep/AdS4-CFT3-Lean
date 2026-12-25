import AdS4CFT3.HydroElectricRNShearUVSoftHorizonBounds
/-!
# Equality of the complete energy and flux at all positive frequencies

The action need not attain its infimum in the original C¹ trial
class at small k. Approximating the continuous physical wave by an
interior segment and a vanishing-cost cap nevertheless gives exactly
the canonical boundary flux. Together with the arbitrary-test lower
bound this covers the open intermediate range of horizon indices.
-/
noncomputable section
set_option maxHeartbeats 380000
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV

theorem interior_trial {a k δ u:ℝ} (an:0≤a) (hot:a<3) (kp:0<k) (dp:0<δ) (db:δ≤b)
    (cu:c≤u) (uh:u<1) (S:InteriorStationary a k δ):
    action a k δ 1≤S.p u*S.y u-S.p δ+capConstant a k*(S.y u)^2:=by
  have bc:b≤c:=by norm_num [b,c]
  let I:=fun (l r:ℝ)=>∫z in l..r,density a k S.y S.d z
  have cont:ContinuousOn (density a k S.y S.d) (Ico δ 1):=by
    apply ((S.cp.mul S.cd).add (S.cq.mul S.cy)).congr
    exact fun z h=>(interior_costs hot kp dp S h).1
  have i {l r:ℝ} (dl:δ≤l) (lr:l≤r) (rh:r<1):IntervalIntegrable (density a k S.y S.d) volume l r:=
    (cont.mono (show Icc l r⊆Ico δ 1 from fun _ h=>⟨dl.trans h.1,h.2.trans_lt rh⟩)).intervalIntegrable_of_Icc lr
  have path {l r:ℝ} (dl:δ≤l) (lr:l≤r) (rh:r<1):Chain a k l (S.y l) r (S.y r) (I l r):=by
    have inc:Icc l r⊆Ico δ 1:=fun _ h=>⟨dl.trans h.1,h.2.trans_lt rh⟩
    let f:Piece a k l r:=⟨S.y,S.d,S.cy.mono inc,S.cd.mono inc,
      fun z h=>S.dy z ⟨dl.trans_lt h.1,h.2.trans rh⟩,i dl lr rh⟩
    exact Chain.single lr f
  have du:=(db.trans bc).trans cu
  have p:=path (le_refl _) db ((bc.trans cu).trans_lt uh)
  have q:=path db bc (cu.trans_lt uh)
  have v:=path (db.trans bc) cu uh
  have s (l r m:ℝ) (dl:δ≤l) (lr:l≤r) (rm:r≤m) (mh:m<1):I l r+I r m=I l m:=
    intervalIntegral.integral_add_adjacent_intervals (i dl lr (rm.trans_lt mh)) (i (dl.trans lr) rm mh)
  obtain ⟨e,H,E⟩:=tip_trial_bound (v:=S.y u) (k:=k) an hot cu uh
  rw [S.left] at p
  have T:I δ u+e∈atSource a k δ 1:=by
    refine ⟨_,_,_,_,_,p,q,v.glue H,?_⟩
    have x:=s δ b c (le_refl _) db bc (cu.trans_lt uh)
    have y:=s δ c u (le_refl _) (db.trans bc) cu uh;linarith only [x,y]
  have vals:=csInf_le (lower_zero hot dp 1) T
  have Y:I δ u=S.p u*S.y u-S.p δ:=(inner_pairing hot kp dp S du uh).1
  change action a k δ 1≤I δ u+e at vals;linarith only [vals,Y,E]

theorem soft_classical_dirichlet {a k δ:ℝ} (an:0≤a) (hot:a<3) (kp:0<k) (dp:0<δ) (db:δ≤b) (S:InteriorStationary a k δ):
    action a k δ 1= -S.p δ:=by
  have c1:c<1:=by norm_num [c]
  have dh:δ<1:=db.trans_lt (by norm_num [b]:b<1)
  refine le_antisymm ?_ (le_csInf ?_ (fun _ h=>interior_lower hot kp dp dh S h))
  · have F:=((S.ptip.mul S.ytip).sub_const (S.p δ)).add ((S.ytip.pow 2).const_mul (capConstant a k))
    simp only [zero_mul,zero_sub,zero_pow (by decide : 2≠0),mul_zero,add_zero] at F
    apply ge_of_tendsto F
    filter_upwards [Ioo_mem_nhdsLT c1] with u h using interior_trial an hot kp dp db h.1.le h.2 S
  · have f:0<vac k δ:=vacuum_pos kp dp
    obtain ⟨E,h⟩:=(show (atSource a k δ (vac k δ)).Nonempty from ⟨_,vacuum_competitor an hot dp db⟩)
    have H:=membership_scale h (vac k δ)⁻¹
    rw [inv_mul_cancel₀ f.ne'] at H;exact ⟨_,H⟩

end AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV
