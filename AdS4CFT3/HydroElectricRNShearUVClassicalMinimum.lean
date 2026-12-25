import AdS4CFT3.HydroElectricRNShearUVUnitSource
/-!
# The Euclidean Euler equation saturates the charged variational bound

A regular unit-source classical tensor mode is not merely stationary:
its canonical flux supplies the optimal dual calibration, so no other
piecewise-C¹ finite-action horizon profile can have smaller action.
The optimizer is evaluated by the same canonical surface flux that
enters the Euclidean Green function. No uniqueness or existence is
postulated in the variational definition of the earlier continuum limit.
-/
noncomputable section
set_option maxHeartbeats 395000
open Real Set MeasureTheory
open scoped Interval
namespace AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV

structure Stationary (a k δ:ℝ) where
  y : ℝ→ℝ
  d : ℝ→ℝ
  p : ℝ→ℝ
  q : ℝ→ℝ
  cy : ContinuousOn y (Icc δ 1)
  cd : ContinuousOn d (Icc δ 1)
  cp : ContinuousOn p (Icc δ 1)
  cq : ContinuousOn q (Icc δ 1)
  dy : ∀z∈Ioo δ 1,HasDerivAt y (d z) z
  dp : ∀z∈Ioo δ 1,HasDerivAt p (q z) z
  moment : ∀z∈Ico δ 1,p z=Tensor.black a z*d z/z^2
  source : ∀z∈Ico δ 1,q z=k^2*y z/(Tensor.black a z*z^2)
  left : y δ=1
  horizon : y 1=0 ∧ d 1=0 ∧ p 1=0 ∧ q 1=0

def bilinear {a k δ:ℝ} (S:Stationary a k δ) (z:ℝ):ℝ:=S.p z*S.d z+S.q z*S.y z

theorem saturate {a k δ:ℝ} (hot:a<3) (kp:0<k) (dp:0<δ) (S:Stationary a k δ):
    EqOn (density a k S.y S.d) (bilinear S) (Icc δ 1) ∧
    EqOn (costate a k S.p S.q) (bilinear S) (Icc δ 1):=by
  have v (z:ℝ) (h:z∈Icc δ 1):density a k S.y S.d z=bilinear S z ∧ costate a k S.p S.q z=bilinear S z:=by
    rcases h.2.lt_or_eq with h'|rfl
    · have m:=S.moment z ⟨h.1,h'⟩;have j:=S.source z ⟨h.1,h'⟩
      have zp:=dp.trans_le h.1
      have f:=Tensor.black_positive hot ⟨zp.le,h'⟩
      unfold density energy costate dual bilinear;rw [m,j]
      constructor <;>field_simp [kp.ne',zp.ne',f.ne'] <;>ring
    · obtain ⟨y,d,p,q⟩:=S.horizon
      simp [density,energy,costate,dual,bilinear,y,d,p,q,Tensor.black]
  exact ⟨fun z h=>(v z h).1,fun z h=>(v z h).2⟩

theorem classical_dirichlet {a k δ:ℝ} (hot:a<3) (kp:0<k) (dp:0<δ) (db:δ≤b) (S:Stationary a k δ):
    action a k δ 1= -S.p δ :=by
  have bc:b≤c:=by norm_num [b,c]
  have c1:c≤1:=by norm_num [c]
  have d1:=db.trans (bc.trans c1)
  have eq:=saturate hot kp dp S
  have co:ContinuousOn (bilinear S) (Icc δ 1):=(S.cp.mul S.cd).add (S.cq.mul S.cy)
  have ce:ContinuousOn (density a k S.y S.d) (Icc δ 1):=co.congr eq.1
  have cd:ContinuousOn (costate a k S.p S.q) (Icc δ 1):=co.congr eq.2
  let I:=fun (l u:ℝ)=>∫x in l..u,density a k S.y S.d x
  have ir {l u:ℝ} (dl:δ≤l) (lu:l≤u) (uu:u≤1):
      IntervalIntegrable (density a k S.y S.d) volume l u:=(ce.mono (Icc_subset_Icc dl uu)).intervalIntegrable_of_Icc lu
  have path {l u:ℝ} (dl:δ≤l) (lu:l≤u) (uu:u≤1):Chain a k l (S.y l) u (S.y u) (I l u):=by
    have inc:=Icc_subset_Icc dl uu
    let f:Piece a k l u:=⟨S.y,S.d,S.cy.mono inc,S.cd.mono inc,
      fun x h=>S.dy x ⟨dl.trans_lt h.1,h.2.trans_le uu⟩,ir dl lu uu⟩
    exact Chain.single lu f
  have ie:I δ b+I b c+I c 1=I δ 1:=by
    have A:=intervalIntegral.integral_add_adjacent_intervals (ir (le_refl _) db (bc.trans c1)) (ir db bc c1)
    have B:=intervalIntegral.integral_add_adjacent_intervals (ir (le_refl _) (db.trans bc) c1)
      (ir (db.trans bc) c1 (le_refl _))
    change I δ b+I b c=I δ c at A;change I δ c+I c 1=I δ 1 at B;linarith
  have A:=path (le_refl _) db (bc.trans c1);have B:=path db bc c1
  have C:=path (db.trans bc) c1 (le_refl _)
  rw [S.left] at A;rw [S.horizon.1] at C
  have test:I δ 1∈atSource a k δ 1:=⟨_,_,_,_,_,A,B,C,ie.symm⟩
  have per:(∫x in δ..1,bilinear S x)= -(S.p δ):=by
    have F:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le d1 (S.cp.mul S.cy)
      (fun x h=>((S.dp x h).fun_mul (S.dy x h)).congr_deriv
        (show S.q x*S.y x+S.p x*S.d x=bilinear S x by unfold bilinear;ring))
      (co.intervalIntegrable_of_Icc (μ:=volume) d1)
    simpa only [Pi.mul_apply,S.left,S.horizon.1,mul_zero,mul_one,zero_sub] using F
  have energy:I δ 1= -S.p δ:=by
    calc I δ 1=(∫x in δ..1,bilinear S x):=intervalIntegral.integral_congr (by rw [uIcc_of_le d1];exact eq.1)
         _= _:=per
  have dualInt:(∫x in δ..1,costate a k S.p S.q x)= -S.p δ:=by
    calc _=(∫x in δ..1,bilinear S x):=intervalIntegral.integral_congr (by rw [uIcc_of_le d1];exact eq.2)
         _= _:=per
  apply le_antisymm ((csInf_le (lower_zero hot dp 1) test).trans_eq energy)
  apply le_csInf ⟨_,test⟩
  rintro _ ⟨v,w,e,g,t,J,K,M,rfl⟩
  let Z:Calibration a k δ 1:=⟨S.p,S.q,S.cp,S.cq,S.dp,fun z h=>⟨Tensor.black_positive hot ⟨(dp.trans h.1).le,h.2⟩,dp.trans h.1⟩,cd⟩
  have L:=calibration_on_chain kp Z ((J.glue K).glue M) (le_refl _) (le_refl _)
  change 2*(S.p 1*0-S.p δ*1)-(∫x in δ..1,costate a k S.p S.q x)≤_ at L
  rw [dualInt] at L;linarith only [L]

end AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV
