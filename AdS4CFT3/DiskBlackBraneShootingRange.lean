import AdS4CFT3.DiskBlackBraneBoundaryMass
import Mathlib.Topology.Order.IntermediateValue

/-!
# The cap shooting map covers every physical dimensionless mass

The square system is regular at the comparison value q=1; there the
load stays exactly one. At any fixed positive floor the actual subhorizon
shots approach that comparison continuously as q rises to one. Thus
their UV masses are unbounded, and the intermediate value theorem
selects a strictly exterior cap for every positive prescribed mass.
-/
noncomputable section
open Real Set Metric Filter
open scoped Topology
namespace AdS4CFT3.DiskThermal.BlackBrane

theorem SlabShot.horizon_static {a : ℝ} {A : ℝ→ℝ×ℝ} (S : SlabShot a 1 A) :
    ∀ x∈Icc (0:ℝ) (1-a), (A x).1=1 := by
  let H := 3/a^3
  have a0 := S.floorPositive
  let k (x : ℝ) := (A x).1
  let W (x : ℝ) := (1-k x)*exp (-H*x)
  have cW : Continuous W := (continuous_const.sub S.continuous.fst).mul (by fun_prop)
  have D (x : ℝ) (hx : x∈interior (Icc (0:ℝ) (1-a))) := S.load_derivative
    (show x∈Ioo (0:ℝ) (1-a) by rwa [interior_Icc] at hx)
  have dW (x : ℝ) (hx : x∈interior (Icc (0:ℝ) (1-a))) :=
    ((D x hx).const_sub 1).fun_mul (((hasDerivAt_id' x).const_mul (-H)).exp)
  have am : AntitoneOn W (Icc 0 (1-a)) := antitoneOn_of_deriv_nonpos (convex_Icc _ _) cW.continuousOn
    (fun x h=>(dW x h).differentiableAt.differentiableWithinAt) (by
      intro x h
      have hx : x∈Icc (0:ℝ) (1-a) := interior_subset h
      let t := 1-x
      let j := shotTilt A x
      have T : t∈Ioc (0:ℝ) 1 := ⟨by unfold t; linarith [hx.2],by unfold t; linarith [hx.1]⟩
      have G := S.square x hx
      have hk : k x∈Icc (0:ℝ) 1 := ⟨G.1,G.2.1⟩
      have g := square_gap_bounds (Ioc_subset_Icc_self T) hk G.2.2
      have tp := (sq_pos_of_pos T.1).trans_le (g.1.trans g.2.1)
      have den : a^3≤t*taper t (k x) := by
        have atb : a≤t := by unfold t; linarith [hx.2]
        calc a^3 ≤ t^3 := pow_le_pow_left₀ a0.le atb 3
             _ = t*t^2 := by ring
             _ ≤ _ := mul_le_mul_of_nonneg_left (g.1.trans g.2.1) T.1.le
      have drive := square_drive_bounds T hk G.2.2
      have n : k x*squareDrive t (k x) j≤1 := by simpa using mul_le_mul hk.2 drive.2 drive.1 zero_le_one
      have RATE : 3*(k x*squareDrive t (k x) j)/(t*taper t (k x))≤H :=
        div_le_div₀ (by norm_num) (by linarith) (pow_pos a0 3) den
      have B : -inwardLoad t (k x) j≤(1-k x)*H := by
        have r := mul_le_mul_of_nonneg_left RATE (sub_nonneg.mpr hk.2)
        unfold inwardLoad; convert r using 1 <;> ring
      have b := mul_le_mul_of_nonneg_right B (exp_pos (-H*x)).le
      change deriv (fun x=>(1-k x)*exp (-H*x)) x≤0; rw [(dW x h).deriv]
      change -(inwardLoad t (k x) j)*exp (-H*x)+(1-k x)*(exp (-H*x)*(-H*1))≤0
      linarith only [b,show (1-k x)*(exp (-H*x)*(-H*1))= -((1-k x)*H*exp (-H*x)) by ring])
  intro x hx
  have K := S.square x hx
  have L := am (show (0:ℝ)∈Icc 0 (1-a) from ⟨le_rfl,sub_nonneg.mpr S.floorLeOne⟩) hx hx.1
  change (1-(A x).1)*exp (-H*x)≤(1-(A 0).1)*exp (-H*0) at L
  rw [S.tip] at L; norm_num only [sub_self,zero_mul] at L
  have := nonpos_of_mul_nonpos_left L (exp_pos _)
  exact le_antisymm K.2.1 (by linarith)

theorem horizon_orbit_mass {x : ℝ} (hx : x∈Ico (0:ℝ) 1) : orbitMass 1 x=1/(1-x)^3 := by
  have S := chooseShot_spec (a:=1-x) (sub_pos.mpr hx.2) (by linarith [hx.1]) (q:=1) ⟨zero_le_one,le_rfl⟩
  have h : x∈Icc (0:ℝ) (1-(1-x)) := ⟨hx.1,by simp⟩
  rw [S.mass_matches h,runningMass,S.horizon_static x h]

theorem shooting_masses_unbounded (m : ℝ) (hm : 0≤m) : ∃ q∈Ioo (0:ℝ) 1,m<boundaryMass q := by
  let t := 1/(m+2)
  have t0 : 0<t := one_div_pos.mpr (by linarith)
  have t1 : t<1 := (div_lt_iff₀ (by linarith : 0<m+2)).mpr (by linarith)
  let x := 1-t
  have hx : x∈Ico (0:ℝ) 1 := ⟨sub_nonneg.mpr t1.le,by unfold x; linarith⟩
  have mlt : m<orbitMass 1 x := by
    rw [horizon_orbit_mass hx]
    change m<1/(1-(1-t))^3; rw [sub_sub_cancel]
    apply (lt_div_iff₀ (pow_pos t0 3)).mpr
    have h3 : t^3≤t := by nlinarith [mul_le_mul_of_nonneg_left (pow_le_one₀ (n:=2) t0.le t1.le) t0.le]
    have e : m*t<1 := by unfold t; rw [mul_one_div,div_lt_one (by linarith : 0<m+2)]; linarith
    exact (mul_le_mul_of_nonneg_left h3 hm).trans_lt e
  have c : ContinuousOn (fun q=>orbitMass q x) (Icc (0:ℝ) 1) := (orbit_section_cont hx).fst.div_const _
  have near : Icc (0:ℝ) 1∈𝓝[<] (1:ℝ) := mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self
  have T := ((c 1 ⟨zero_le_one,le_rfl⟩).mono_of_mem_nhdsWithin near).tendsto
  have E := (tendsto_const_nhds.eventually_lt T mlt).and (Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ)<1))
  obtain ⟨q,mq,hq⟩ := E.exists
  exact ⟨q,hq,mq.trans_le (boundaryMass_bounds (q:=q) (Q:=q) ⟨hq.1.le,le_rfl⟩ hq.2 hx).1⟩

theorem shoot_prescribed_mass {m : ℝ} (hm : 0<m) : ∃ q∈Ioo (0:ℝ) 1,boundaryMass q=m := by
  obtain ⟨r,hr,R⟩ := shooting_masses_unbounded m hm.le
  obtain ⟨q,hq,eq⟩ := intermediate_value_Icc hr.1.le (boundaryMass_continuous hr.2)
    (show m∈Icc (boundaryMass 0) (boundaryMass r) by rw [boundaryMass_zero]; exact ⟨hm.le,R.le⟩)
  have qp : 0<q := lt_of_le_of_ne hq.1 (by intro z; subst q; rw [boundaryMass_zero] at eq; linarith)
  exact ⟨q,⟨qp,hq.2.trans_lt hr.2⟩,eq⟩

#print axioms shoot_prescribed_mass
end AdS4CFT3.DiskThermal.BlackBrane
