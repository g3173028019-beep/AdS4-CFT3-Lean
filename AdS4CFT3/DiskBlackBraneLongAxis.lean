import AdS4CFT3.DiskBlackBraneDampedKernel

/-!
# A two-component integral flow on any compact radial slab

The singular rotational divergence equation is never divided by its
axis weight. Exponential conjugation, rather than a small-time
hypothesis on the original map, gives an honest contraction on the
entire chosen slab. Only state Lipschitz control is required; dependence
on the independent coordinate may be merely continuous.
-/
noncomputable section
open Real Set Metric Filter MeasureTheory
open scoped Topology Interval NNReal
namespace AdS4CFT3.DiskThermal.BlackBrane

def capPrimitive (U : ℝ) (F : ℝ→ℝ×ℝ) (x : ℝ) : ℝ×ℝ :=
  (U+(∫s in (0:ℝ)..x,(F s).1),axisPrimitive (fun s=>(F s).2) x)

structure StateRegular (K : ℝ≥0) (F : Phase→ℝ×ℝ) : Prop where
  continuous : Continuous F
  state : ∀ x y z, dist (F (x,y)) (F (x,z))≤(K:ℝ)*dist y z

theorem damped_primitive_dist {F G : ℝ→ℝ×ℝ} (cF : Continuous F) (cG : Continuous G)
    {x B c : ℝ} (hx : x∈Icc (0:ℝ) 1) (c0 : 0<c) (B0 : 0≤B) (U V : ℝ)
    (D : ∀ s∈Icc 0 x, dist (F s) (G s)≤B*exp (c*s)) :
    exp (-(c*x))*dist (capPrimitive U F x) (capPrimitive V G x)≤dist U V+B/c := by
  let H (s : ℝ) := B*exp (c*s)
  have cH : Continuous H := by unfold H; fun_prop
  have I := integral_dist_majorant cF.fst cG.fst cH hx.1 (fun s hs=>(le_max_left _ _).trans (D s hs))
  have J := axis_dist_majorant cF.snd cG.snd cH hx (fun s hs=>(le_max_right _ _).trans (D s hs))
  have d0 := (exp_pos (-(c*x))).le
  have dg := damped_exp_gain (x:=x) B0 c0
  have e1 : exp (-(c*x))≤1 := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg c0.le hx.1))
  have ug : exp (-(c*x))*dist U V ≤ dist U V := by
    simpa using mul_le_mul_of_nonneg_right e1 (dist_nonneg (x:=U) (y:=V))
  change exp _*max (dist (U+_) (V+_)) (dist _ _)≤_
  rw [mul_max_of_nonneg _ _ d0]
  apply max_le
  · have T := dist_add_add_le U (∫s in (0:ℝ)..x,(F s).1) V (∫s in (0:ℝ)..x,(G s).1)
    apply (mul_le_mul_of_nonneg_left (T.trans (add_le_add le_rfl I)) d0).trans
    rw [mul_add]; exact add_le_add ug dg
  · exact ((mul_le_mul_of_nonneg_left J d0).trans dg).trans (le_add_of_nonneg_left dist_nonneg)

def liftedPath {d : ℝ} (hd : 0≤d) (c : ℝ) (f : AxisPath d) (s : ℝ) : ℝ×ℝ :=
  rayScale (exp (c*s)) (extendPath hd f s)

theorem liftedPath_cont {d : ℝ} (hd : 0≤d) (c : ℝ) (f : AxisPath d) : Continuous (liftedPath hd c f) := by
  have A := extendPath_cont hd f
  have e : Continuous (fun s:ℝ=>exp (c*s)) := by fun_prop
  exact (e.mul A.fst).prodMk (e.mul A.snd)

def dampStep {d : ℝ} (hd : 0≤d) (d1 : d≤1) {F : Phase→ℝ×ℝ} (cF : Continuous F)
    (c U : ℝ) (f : AxisPath d) : AxisPath d := by
  let G (x : ℝ) := F (x,liftedPath hd c f x)
  have cG : Continuous G := Continuous.comp (f:=fun x:ℝ=>(x,liftedPath hd c f x)) cF
    (continuous_id.prodMk (liftedPath_cont hd c f))
  have p : Continuous (fun x:Icc (0:ℝ) d=>capPrimitive U G x.1) :=
    (continuous_const.add ((intervalIntegral.continuous_primitive (fun a b=>cG.fst.intervalIntegrable a b) 0).comp
      continuous_subtypeVal)).prodMk ((axisPrimitive_cont cG.snd hd d1).domRestrict)
  have e : Continuous (fun x:Icc (0:ℝ) d=>exp (-(c*x.1))) := by fun_prop
  exact ⟨fun x=>rayScale (exp (-(c*x.1))) (capPrimitive U G x.1),(e.mul p.fst).prodMk (e.mul p.snd)⟩

theorem dampStep_contraction {d : ℝ} (hd : 0≤d) (d1 : d≤1) {F : Phase→ℝ×ℝ} {K : ℝ≥0}
    (L : StateRegular K F) (U : ℝ) : ContractingWith (1/2:ℝ≥0) (dampStep hd d1 L.continuous (2*K+1) U) := by
  let c := (2*(K:ℝ)+1)
  have c0 : 0<c := by unfold c; positivity
  have den : (K:ℝ)/c ≤ (1/2:ℝ) := (div_le_iff₀ c0).mpr (by unfold c; linarith)
  constructor
  · norm_num
  · apply LipschitzWith.of_dist_le_mul
    intro f g
    apply (ContinuousMap.dist_le (by positivity)).mpr
    intro x
    let A (s : ℝ) := F (s,liftedPath hd c f s)
    let B (s : ℝ) := F (s,liftedPath hd c g s)
    have ca : Continuous A := Continuous.comp (f:=fun s:ℝ=>(s,liftedPath hd c f s)) L.continuous
      (continuous_id.prodMk (liftedPath_cont hd c f))
    have cb : Continuous B := Continuous.comp (f:=fun s:ℝ=>(s,liftedPath hd c g s)) L.continuous
      (continuous_id.prodMk (liftedPath_cont hd c g))
    have h (s : ℝ) : dist (A s) (B s)≤((K:ℝ)*dist f g)*exp (c*s) := by
      have S := L.state s (liftedPath hd c f s) (liftedPath hd c g s)
      rw [liftedPath,liftedPath,rayScale_dist (exp_pos _).le] at S
      have X := ContinuousMap.dist_apply_le_dist (f:=f) (g:=g) (projIcc 0 d hd s)
      refine S.trans ?_
      calc
        _ ≤ (K:ℝ)*(exp (c*s)*dist f g) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left X (exp_pos _).le) K.coe_nonneg
        _ = _ := by ring
    change dist (rayScale (exp (-(c*x.1))) (capPrimitive U A x.1)) (rayScale _ (capPrimitive U B x.1))≤_
    rw [rayScale_dist (exp_pos _).le]
    have E := damped_primitive_dist ca cb ⟨x.2.1,x.2.2.trans d1⟩ c0 (mul_nonneg K.coe_nonneg dist_nonneg) U U
      (fun s _=>h s)
    rw [dist_self,zero_add] at E
    apply E.trans
    norm_num only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
    calc
      _ = ((K:ℝ)/c)*dist f g := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right den dist_nonneg

theorem long_axis_solution {d : ℝ} (hd : 0≤d) (d1 : d≤1) {F : Phase→ℝ×ℝ} {K : ℝ≥0}
    (L : StateRegular K F) (U : ℝ) : ∃ A : ℝ→ℝ×ℝ, Continuous A ∧
      ∀ x∈Icc (0:ℝ) d, A x=capPrimitive U (fun s=>F (s,A s)) x := by
  let c := 2*(K:ℝ)+1
  let T := dampStep hd d1 L.continuous c U
  have h := dampStep_contraction hd d1 L U
  let f := h.fixedPoint T
  have eq : T f=f := h.fixedPoint_isFixedPt
  let A := liftedPath hd c f
  refine ⟨A,liftedPath_cont hd c f,?_⟩
  intro x hx
  have e := congrArg (fun g:AxisPath d=>g ⟨x,hx⟩) eq.symm
  change f ⟨x,hx⟩=rayScale (exp (-(c*x))) (capPrimitive U (fun s=>F (s,A s)) x) at e
  change rayScale (exp (c*x)) (f (projIcc 0 d hd x))=_
  rw [projIcc_of_mem hd hx,e,rayScale_cancel]

#print axioms long_axis_solution
end AdS4CFT3.DiskThermal.BlackBrane
