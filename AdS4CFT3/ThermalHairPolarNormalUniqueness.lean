import AdS4CFT3.ThermalHairPolarFrequencyNormalRows
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A single regular optical inverse uniquely determines the shifted normal

The uniqueness argument uses the true integrating factor times the
vanishing principal. Equal forcing makes this product times the normal
difference constant. At the horizon it is zero because both normals
are continuous on the closed slab, even if the optical factor has no
limit there. This justifies freezing the inverse on the actual regular
class rather than an artificially selected quotient.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Frequency
open Set Filter Complex
open scoped Topology

variable {R b : ℝ}

theorem extend_continuous {rb : R≤b} (u : SlabPath R b) : Continuous (extendPath rb u) :=
  u.continuous.comp continuous_projIcc

theorem extend_at {rb : R≤b} (u : SlabPath R b) {r : ℝ} (e : r∈Icc R b) :
    extendPath rb u r=u ⟨r,e⟩ := by simp [extendPath,projIcc_of_mem _ e]

structure IntegratingFactor (N : NormalData R b) (z : ℂ) (w : ℝ→ℂ) : Prop where
  nonzero : ∀r∈Ioo R b,w r*N.principal r≠0
  zeroTip : Tendsto (fun r=>w r*N.principal r) (𝓝[>]R) (𝓝 0)
  derivative : ∀r : ℝ,∀ e : r∈Ioo R b,HasDerivAt (fun r=>w r*N.principal r)
    (w r*(N.drift r+z*N.weight ⟨r,Ioo_subset_Icc_self e⟩)) r

theorem IntegratingFactor.unique {N : NormalData R b} {z : ℂ} {w : ℝ→ℂ} (K : IntegratingFactor N z w)
    {f u v : SlabPath R b} (A : RegularRow N z f u) (B : RegularRow N z f v) : u=v := by
  let x:=extendPath N.interval.le u;let y:=extendPath N.interval.le v
  let J:=fun t=>w t*N.principal t*(x t-y t)
  have jet (r : ℝ) (er : r∈Ioo R b) : HasDerivAt J 0 r:=by
    obtain ⟨a,da,ea⟩:=A.exterior r er
    obtain ⟨b',db,eb⟩:=B.exterior r er
    apply ((K.derivative r er).fun_mul (da.fun_sub db)).congr_deriv
    rw [extend_at _ (Ioo_subset_Icc_self er),extend_at _ (Ioo_subset_Icc_self er)]
    linear_combination (norm:=ring) w r*(ea-eb)
  have eq (r t : ℝ) (er : r∈Ioo R b) (et : t∈Ioo R b) : J r=J t:=
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s e=>(jet s e).differentiableAt.differentiableWithinAt) (fun s e=>(jet s e).deriv) er et
  have h0:Tendsto J (𝓝[>]R) (𝓝 0):=by
    have hx:Continuous x:=extend_continuous u;have hy:Continuous y:=extend_continuous v
    simpa only [J,Pi.sub_apply,zero_mul] using K.zeroTip.mul ((hx.sub hy).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have ext:EqOn x y (Ioo R b):=by
    intro r er
    have a:J=ᶠ[𝓝[>]R] fun _=>J r:=by
      filter_upwards [Ioo_mem_nhdsGT N.interval] with t e using eq t r e er
    have d:0=J r:=tendsto_nhds_unique h0 (tendsto_const_nhds.congr' a.symm)
    exact sub_eq_zero.mp ((mul_eq_zero.mp d.symm).resolve_left (K.nonzero r er))
  have all:=ext.closure (extend_continuous u) (extend_continuous v)
  rw [closure_Ioo N.interval.ne] at all
  ext r
  simpa [x,y,extend_at _ r.property] using all r.property

/-- Supplies the original unweighted normal from the actual derivative
of the weighted primitive. The quotient is formed only in a neighborhood
strictly inside the slab. -/
theorem row_from_weighted {N : NormalData R b} {z : ℂ} {w : ℝ→ℂ} (K : IntegratingFactor N z w)
    {u f : SlabPath R b} (left : let x : Icc R b:=⟨R,⟨le_rfl,N.interval.le⟩⟩;
      (N.indicial+z*N.weight x)*u x=f x)
    (E : ∀r : ℝ,∀ e : r∈Ioo R b,HasDerivAt (fun t=>w t*N.principal t*extendPath N.interval.le u t)
      (w r*f ⟨r,Ioo_subset_Icc_self e⟩) r) : RegularRow N z f u := by
  refine ⟨left,?_⟩
  intro r er
  let D:=fun s=>w s*N.principal s;let F:=extendPath N.interval.le u
  have dn:D r≠0:=K.nonzero r er
  have loc:F=ᶠ[𝓝 r] fun s=>D s*F s/D s:=by
    filter_upwards [isOpen_Ioo.mem_nhds er] with s es
    have n:D s≠0:=K.nonzero s es
    field_simp [n]
  have J:=((E r er).fun_div (K.derivative r er) dn).congr_of_eventuallyEq loc
  refine ⟨_,J,?_⟩
  rw [extend_at _ (Ioo_subset_Icc_self er)]
  have d0:=left_ne_zero_of_mul dn;have s0:=right_ne_zero_of_mul dn
  field_simp [d0,s0] <;> ring

theorem RegularRow.add {N : NormalData R b} {z : ℂ} {f g u v : SlabPath R b}
    (A : RegularRow N z f u) (B : RegularRow N z g v) : RegularRow N z (f+g) (u+v) := by
  constructor
  · change _*(u _+v _)=f _+g _
    rw [mul_add,A.endpoint,B.endpoint]
  · intro r er
    obtain ⟨a,d,e⟩:=A.exterior r er;obtain ⟨a',d',e'⟩:=B.exterior r er
    refine ⟨a+a',d.fun_add d',?_⟩
    change _*(a+a')+_*(u _+v _)=f _+g _
    linear_combination (norm:=ring) e+e'

theorem RegularRow.scale {N : NormalData R b} {z : ℂ} {f u : SlabPath R b}
    (A : RegularRow N z f u) (c : ℂ) : RegularRow N z (c • f) (c • u) := by
  constructor
  · change _*(c*u _)=c*f _
    linear_combination (norm:=ring) c*A.endpoint
  · intro r er;obtain ⟨a,d,e⟩:=A.exterior r er
    refine ⟨c*a,d.const_mul c,?_⟩
    change _*(c*a)+_*(c*u _)=c*f _
    linear_combination (norm:=ring) c*e

theorem single_inverse_suffices {N : NormalData R b} {z₀ : ℂ} {w : ℝ→ℂ} (K : IntegratingFactor N z₀ w)
    {M : ℝ} (solution : ∀ f : SlabPath R b,∃ u,RegularRow N z₀ f u ∧ ‖u‖≤M*‖f‖) :
    ∃ A : Op (SlabPath R b),Represents N z₀ A := by
  choose solve js cap using solution
  let L:SlabPath R b→ₗ[ℂ] SlabPath R b:=
    { toFun:=solve
      map_add':=fun f g=>K.unique (js (f+g)) ((js f).add (js g))
      map_smul':=fun c f=>K.unique (js (c • f)) ((js f).scale c) }
  let T:=L.mkContinuous M cap
  refine ⟨T,fun f u=>?_⟩
  constructor
  · intro h;exact K.unique h (js f)
  · intro h;rw [h];exact js f

#print axioms single_inverse_suffices
#print axioms row_from_weighted
end AdS4CFT3.Scalar.Thermal.Polar.Frequency
