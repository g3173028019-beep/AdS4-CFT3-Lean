import AdS4CFT3.DiskBlackBraneShapeStability

/-!
# A regular mass-and-momentum chart for the area excess

Rationalizing the square root before dividing by t² removes the UV
singularity. The exact density is m D + W² E, with D,E smooth on a
common tube containing all small-mass disks, including both endpoints.
This chart makes the second-order *on-shell* entropy accessible without
differentiating an improper area integral.
-/
noncomputable section
open Real Set Metric Filter
open scoped Topology
namespace AdS4CFT3.DiskThermal.BlackBrane

def areaGap (s : Joint) : ℝ := axisGap s.1 (jetK s) (jetY s)
def rootFactor (g : ℝ) : ℝ := 1/(g*(sqrt (1/g)+1))
def areaD (s : Joint) : ℝ := ang s.1*s.1*exp (3*s.2.2.1)*rootFactor (areaGap s)
def areaE (s : Joint) : ℝ := ang s.1*s.1^2*(1-jetK s)/64*rootFactor (areaGap s)
def areaCoeffs (s : Joint) : ℝ×ℝ := (areaD s,areaE s)
def chartExcess (m t : ℝ) (Z : ℝ×ℝ) : ℝ := m*areaD (t,m,Z)+Z.2^2*areaE (t,m,Z)
def vacuumDensity (t : ℝ) : ℝ := ang t*t/2

theorem root_rationalize {d : ℝ} (hd : 0<d) :
    sqrt (1/d)-1=(1-d)*rootFactor d := by
  have P := sq_sqrt (one_div_pos.mpr hd).le
  have G : (sqrt (1/d))^2*d=1 := by rw [P,one_div_mul_cancel hd.ne']
  have H : sqrt (1/d)+1≠0 := by positivity
  unfold rootFactor
  field_simp [hd.ne',H]; nlinarith

theorem chart_density {m t : ℝ} {Z : ℝ×ℝ} (ht : t∈Ioo (0:ℝ) 1)
    (hm : (t,m,Z)∈vacuumTube) :
    (sqrt (gram t (load m t Z.1) (jetV (t,m,Z)))-1)/t^2=chartExcess m t Z := by
  let k := load m t Z.1
  let y := Z.2/8
  have tg := tube_geometry (s:=(t,m,Z)) hm
  have e : k<1 := by change jetK (t,m,Z)<1; linarith [tg.2.1]
  have d : 0<axisGap t k y := tg.2.2.2
  have M : 0<margin t k (ang t*y) := by
    rw [axis_margin e]
    exact mul_pos (div_pos (ang_pos ht) (sub_pos.mpr e)) d
  change (sqrt (gram t k (axisVelocity t k y))-1)/t^2=_
  rw [←axis_velocity_chart ht e d,gram_velocity ht e M,axis_norm_dual ht e d]
  unfold axisNorm; rw [root_rationalize d]
  let r := rootFactor (areaGap (t,m,Z))
  change (1-axisGap t k y)*r/t^2 =
    m*(ang t*t*exp (3*Z.1)*r)+Z.2^2*(ang t*t^2*(1-k)/64*r)
  unfold axisGap taper k load y
  field_simp [ht.1.ne'] <;> ring

theorem valley_area_smooth {s : Joint} (H : s∈vacuumTube) : ContDiffAt ℝ 1 areaCoeffs s := by
  have g0 : 0<areaGap s := (tube_geometry H).2.2.2
  have k : ContDiffAt ℝ 1 jetK s := by unfold jetK load; fun_prop
  have y : ContDiffAt ℝ 1 jetY s := by unfold jetY; fun_prop
  have t : ContDiffAt ℝ 1 (fun x:Joint=>x.1) s := by fun_prop
  have e : ContDiffAt ℝ 1 (fun x:Joint=>exp (3*x.2.2.1)) s := by fun_prop
  have o : ContDiffAt ℝ 1 (fun _:Joint=>(1:ℝ)) s := contDiffAt_const
  have a := o.sub (t.pow 2)
  have g : ContDiffAt ℝ 1 areaGap s := (o.sub (a.mul k)).sub (((o.sub k).mul a).mul (((t.pow 2).mul y).pow 2))
  have n := (o.div g g0.ne').sqrt (one_div_pos.mpr g0).ne'
  have n1 : sqrt (1/areaGap s)+1≠0 := by positivity
  have r : ContDiffAt ℝ 1 (fun x=>rootFactor (areaGap x)) s := o.div (g.mul (n.add o)) (mul_ne_zero g0.ne' n1)
  exact (((a.mul t).mul e).mul r).prodMk (((((a.mul (t.pow 2)).mul (o.sub k)).div contDiffAt_const (by norm_num : (64:ℝ)≠0))).mul r)

theorem area_lipschitz : ∃ L, LipschitzOnWith L areaCoeffs vacuumTube := by
  have D : ContDiffOn ℝ 1 areaCoeffs vacuumTube := fun _ h=>(valley_area_smooth h).contDiffWithinAt
  exact D.exists_lipschitzOnWith one_ne_zero
    ((convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_closedBall _ _)))
    (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall _ _)))

theorem area_vacuum (t : ℝ) :
    areaCoeffs (t,0,(0,0))=(vacuumDensity t,ang t*t^2/128) := by
  simp [areaCoeffs,areaD,areaE,vacuumDensity,rootFactor,areaGap,axisGap,taper,jetK,jetY,load]
  constructor <;> ring

theorem areaE_uniform : ∃ Q≥0, ∀ s∈vacuumTube, |areaE s|≤Q := by
  let V := vacuumTube
  have c : IsCompact V := isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall _ _))
  have cE : ContinuousOn (fun s=>|areaE s|) V := fun s hs=>(valley_area_smooth hs).continuousAt.snd.abs.continuousWithinAt
  have v : (0,0,(0,0))∈V := ⟨⟨le_rfl,zero_le_one⟩,⟨le_rfl,tubeMass_pos.le⟩,mem_closedBall_self zero_le_one⟩
  obtain ⟨x,_,X⟩ := c.exists_isMaxOn ⟨_,v⟩ cE
  exact ⟨_,abs_nonneg (areaE x),fun _ hs=>X hs⟩

#print axioms chart_density
#print axioms area_lipschitz
end AdS4CFT3.DiskThermal.BlackBrane
