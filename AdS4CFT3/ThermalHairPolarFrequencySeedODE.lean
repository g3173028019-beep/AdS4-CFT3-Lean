import AdS4CFT3.ThermalHairPolarAnalyticHorizonMatrix
import AdS4CFT3.ThermalHairPolarAnalyticPrimitive
import AdS4CFT3.ThermalHairPolarNormalUniqueness

/-!
# The frequency-analytic seed satisfies the original six regular EKG rows

Do not characterize the seed by the fixed-point algorithm alone. The six
profiles below obey both first-order constraints, the two primitive
equations with prescribed independent traces, and the two singular
normal differential equations including their indicial values.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Frequency
open Set Filter Complex
open scoped Topology ContDiff

variable {R b : ℝ}
abbrev Domain (R b : ℝ) := Icc R b
abbrev SlabChart (R b : ℝ) := MatterChart (Domain R b)

@[ext] structure Seed (R b : ℝ) where
  area : SlabPath R b
  scalar : SlabPath R b
  metric : SlabPath R b
  areaNormal : SlabPath R b
  scalarNormal : SlabPath R b
  shift : SlabPath R b

def horizonPoint (rb : R≤b) : Domain R b := ⟨R,⟨le_rfl,rb⟩⟩

def PrimitiveEquation (rb : R≤b) (c : ℂ) (u a : SlabPath R b) :=
  a (horizonPoint rb)=c ∧ ∀ x∈Ioo R b,HasDerivAt (extendPath rb a) (extendPath rb u x) x

def totalPrimitive (rb : R≤b) (c : ℂ) (u : SlabPath R b) : SlabPath R b :=
  lift c+integralOp rb u

theorem total_primitive_is_solution (rb : R≤b) (c : ℂ) (u : SlabPath R b) :
    PrimitiveEquation rb c u (totalPrimitive rb c u) :=
  ⟨primitive_initial rb c u,fun _ e=>primitive_normal e c u⟩

theorem unique_primitive {rb : R<b} {c : ℂ} {u a t : SlabPath R b}
    (S : PrimitiveEquation rb.le c u a) (T : PrimitiveEquation rb.le c u t) : a=t := by
  let D:=fun x=>extendPath rb.le a x-extendPath rb.le t x
  have jet (x) (e : x∈Ioo R b) : HasDerivAt D 0 x:=by simpa using (S.2 x e).fun_sub (T.2 x e)
  have done (x y) (ex : x∈Ioo R b) (ey : y∈Ioo R b) : D x=D y:=
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun r e=>(jet r e).differentiableAt.differentiableWithinAt) (fun r e=>(jet r e).deriv) ex ey
  obtain ⟨m,hm1,hm2⟩:=exists_between rb
  have eq:EqOn D (fun _=>D m) (Ioo R b):=fun x e=>done x m e ⟨hm1,hm2⟩
  have cont:Continuous D:=(extend_continuous a).sub (extend_continuous t)
  have eq':=eq.closure cont continuous_const
  rw [closure_Ioo rb.ne] at eq'
  have h0:D R=0:=by
    change extendPath rb.le a R-extendPath rb.le t R=0
    have er : R∈Icc R b:=⟨le_rfl,rb.le⟩
    rw [extend_at a er,extend_at t er]
    exact sub_eq_zero.mpr (S.1.trans T.1.symm)
  have zer:D m=0:=(eq' (horizonPoint rb.le).property).symm.trans h0
  ext x
  have e:D x=0:=(eq' x.property).trans zer
  dsimp [D] at e
  simpa [extend_at a x.property,extend_at t x.property] using sub_eq_zero.mp e

/-- Exactly the original regular advanced system. There is no determinant
inverse or primitive solver in its definition. -/
structure SeedODE (rb : R<b) (H : SlabChart R b) (d s : ℝ→ℝ) (k : ℝ) (γ lam z C V : ℂ)
    (P : Seed R b) : Prop where
  areaPrimitive : PrimitiveEquation rb.le C P.areaNormal P.area
  scalarPrimitive : PrimitiveEquation rb.le V P.scalarNormal P.scalar
  mixed : hGap H.toChart lam z*P.metric-2*lift z*H.speed*P.areaNormal=
    metricForce H.toChart γ lam z P.area P.scalar P.shift
  hamiltonian : (H.redshift+2*lift z)*P.areaNormal-gCoef H.toChart γ*P.metric=
    areaForce H.toChart γ lam z P.area P.scalar P.shift P.scalarNormal
  kleinGordon : RegularRow (scalarNormal rb s k) z
    (effectiveMass H γ lam z*P.scalar-H.metricMix*P.metric) P.scalarNormal
  longitudinalShift : RegularRow (shiftNormal rb d s k) z
    (-2*P.areaNormal-4*lift γ*H.profile*P.scalar) P.shift

def realizeSeed (rb : R≤b) (H : SlabChart R b) (γ lam C V z : ℂ) (q : Three (Domain R b)) : Seed R b where
  area:=totalPrimitive rb C (q 0)
  scalar:=totalPrimitive rb V (q 1)
  metric:=metricSlot H.toChart γ lam z (totalPrimitive rb C (q 0)) (totalPrimitive rb V (q 1)) (q 2) (q 1)
  areaNormal:=q 0
  scalarNormal:=q 1
  shift:=q 2

theorem physical_rows_of_update {rb : R<b} {H : SlabChart R b} {d s : ℝ→ℝ} {k : ℝ}
    {γ lam C V z : ℂ} {A B : Op (SlabPath R b)} (a : Represents (scalarNormal rb s k) z A)
    (h : Represents (shiftNormal rb d s k) z B) (n : IsUnit (schur H.toChart γ lam z))
    (q : Three (Domain R b)) (fixed : ∀i,q i=normalOp (fun _=>A) (fun _=>B) z i
      (physicalLoads H γ lam z (chartFields (integralOp rb.le) C V q) i)) :
    SeedODE rb H d s k γ lam z C V (realizeSeed rb.le H γ lam C V z q) := by
  let P:=realizeSeed rb.le H γ lam C V z q
  have f:P.areaNormal=areaSlot H.toChart γ lam z P.area P.scalar P.shift P.scalarNormal:=fixed 0
  have rc:=original_schur_rows H.toChart n P.area P.scalar P.shift P.scalarNormal
  refine ⟨total_primitive_is_solution ..,total_primitive_is_solution ..,?_,?_,?_,?_⟩
  · change _*P.metric-_*P.areaNormal=_
    rw [f];exact rc.1
  · change _*P.areaNormal-_*P.metric=_
    rw [f];exact rc.2
  · exact (a _ _).mpr (fixed 1)
  · change RegularRow _ _ (-2*P.areaNormal-4*lift γ*H.profile*P.scalar) P.shift
    rw [f];exact (h _ _).mpr (fixed 2)

theorem invert_original_chart {X : Type*} [TopologicalSpace X] [CompactSpace X] {G : Chart X} {γ lam z : ℂ}
    (n : IsUnit (schur G γ lam z)) {C v Y u T B : Path X}
    (E : hGap G lam z*T-2*lift z*G.speed*B=metricForce G γ lam z C v Y)
    (D : (G.redshift+2*lift z)*B-gCoef G γ*T=areaForce G γ lam z C v Y u) :
    T=metricSlot G γ lam z C v Y u ∧ B=areaSlot G γ lam z C v Y u := by
  have k:=Ring.inverse_mul_cancel _ n
  constructor
  · unfold metricSlot;rw [←E,←D]
    calc T=(Ring.inverse (schur G γ lam z)*schur G γ lam z)*T:=by rw [k,one_mul]
         _= _:=by conv_lhs=>arg 1;arg 2;unfold schur
                  ring
  · unfold areaSlot;rw [←E,←D]
    calc B=(Ring.inverse (schur G γ lam z)*schur G γ lam z)*B:=by rw [k,one_mul]
         _= _:=by conv_lhs=>arg 1;arg 2;unfold schur
                  ring

def seedNormals (P : Seed R b) : Three (Domain R b) := ![P.areaNormal,P.scalarNormal,P.shift]

theorem SeedODE.reconstruct {rb : R<b} {H : SlabChart R b} {d s : ℝ→ℝ} {k : ℝ}
    {γ lam C V z : ℂ} {P : Seed R b} (Pde : SeedODE rb H d s k γ lam z C V P)
    (n : IsUnit (schur H.toChart γ lam z)) :
    P=realizeSeed rb.le H γ lam C V z (seedNormals P) := by
  have c:=unique_primitive (rb:=rb) Pde.areaPrimitive (total_primitive_is_solution ..)
  have v:=unique_primitive (rb:=rb) Pde.scalarPrimitive (total_primitive_is_solution ..)
  obtain ⟨x,_⟩:=invert_original_chart n Pde.mixed Pde.hamiltonian
  apply Seed.ext
  · exact c
  · exact v
  · change P.metric=metricSlot H.toChart γ lam z (totalPrimitive rb.le C P.areaNormal)
        (totalPrimitive rb.le V P.scalarNormal) P.shift P.scalarNormal
    rw [←c,←v];exact x
  · rfl
  · rfl
  · rfl

theorem SeedODE.normal_update {rb : R<b} {H : SlabChart R b} {d s : ℝ→ℝ} {k : ℝ}
    {γ lam C V z : ℂ} {P : Seed R b} (Pde : SeedODE rb H d s k γ lam z C V P)
    {A B : Op (SlabPath R b)} (a : Represents (scalarNormal rb s k) z A)
    (h : Represents (shiftNormal rb d s k) z B) (n : IsUnit (schur H.toChart γ lam z)) :
    ∀ i,seedNormals P i=normalOp (fun _=>A) (fun _=>B) z i
      (physicalLoads H γ lam z (chartFields (integralOp rb.le) C V (seedNormals P)) i) := by
  have c:=unique_primitive (rb:=rb) Pde.areaPrimitive (total_primitive_is_solution ..)
  have v:=unique_primitive (rb:=rb) Pde.scalarPrimitive (total_primitive_is_solution ..)
  obtain ⟨x,b'⟩:=invert_original_chart n Pde.mixed Pde.hamiltonian
  intro i;fin_cases i
  · change P.areaNormal=areaSlot H.toChart γ lam z _ _ P.shift P.scalarNormal
    rw [c,v] at b';exact b'
  · have j: P.scalarNormal=A (effectiveMass H γ lam z*P.scalar-H.metricMix*P.metric):=(a _ _).mp Pde.kleinGordon
    change P.scalarNormal=A (effectiveMass H γ lam z*_ - H.metricMix*metricSlot H.toChart γ lam z _ _ P.shift P.scalarNormal)
    rw [x,c,v] at j;exact j
  · have j:P.shift=B (-2*P.areaNormal-4*lift γ*H.profile*P.scalar):=(h _ _).mp Pde.longitudinalShift
    change P.shift=B (-2*areaSlot H.toChart γ lam z _ _ P.shift P.scalarNormal-_)
    rw [b',c,v] at j;exact j

#print axioms invert_original_chart
#print axioms physical_rows_of_update
#print axioms SeedODE.reconstruct
end AdS4CFT3.Scalar.Thermal.Polar.Frequency
