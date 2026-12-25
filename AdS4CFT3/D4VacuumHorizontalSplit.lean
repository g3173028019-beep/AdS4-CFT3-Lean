import AdS4CFT3.D4VacuumMatterDiscriminant

/-! # Resolving gauge and massive directions of the scalar Hessian

The inverse of the orbit Gram matrix gives a gauge-fixed horizontal
representative at every pair with positive discriminant. This covers
parallel branes of different radius as well as two independent
flavor vectors; choosing a nonzero flavor two-minor would miss the
first case. At the enhanced Hopf-phase locus the whole raw linear
variation vanishes, even though some gauge directions still move the
matrices. Thus these strata must not be treated by division by Δ. -/
noncomputable section
namespace AdS4CFT3.D4VacuumHorizontalSplit
open D4CollectiveCSDiagonalVacua (V aligned)
open D4VacuumPairKernel (Pair both top gauge wedge)
open D4VacuumFlavorMetric (dot dot_scale dot_sub dot_add dot_sym)
open D4CollectiveHiggsGram (radius gap overlap star_norm)
open D4VacuumMatterDiscriminant
abbrev rho (a b : V) : ℂ := (radius a+radius b:ℝ)
def gaugeLeft (a b : V) (x : Pair) : ℂ :=
  (rho a b*leftOverlap a b x+2*star (overlap a b)*rightOverlap a b x)/(gap a b:ℂ)
def gaugeRight (a b : V) (x : Pair) : ℂ :=
  (2*overlap a b*leftOverlap a b x+rho a b*rightOverlap a b x)/(gap a b:ℂ)
def rest (a b : V) (x : Pair) : Pair := x-gauge a b (gaugeLeft a b x) (gaugeRight a b x)

theorem gauge_fst (a b : V) (α β : ℂ) : (gauge a b α β).1=α • b-β • a := rfl
theorem gauge_snd (a b : V) (α β : ℂ) : (gauge a b α β).2=(-α) • star a+β • star b := rfl

theorem left_gauge (a b : V) (α β : ℂ) : leftOverlap a b (gauge a b α β)=
    rho a b*α-2*star (overlap a b)*β := by
  simp only [leftOverlap,pOne,gauge_fst,gauge_snd,dot_sub,dot_add,dot_scale,rho,Complex.ofReal_add]
  rw [dot_sym (star b) a,dot_sym a (star a),dot_norm,dot_norm,dot_reverse];ring

theorem right_gauge (a b : V) (α β : ℂ) : rightOverlap a b (gauge a b α β)=
    -2*overlap a b*α+rho a b*β := by
  simp only [rightOverlap,pTwo,gauge_fst,gauge_snd,dot_sub,dot_add,dot_scale,rho,Complex.ofReal_add]
  rw [dot_sym b (star a),dot_sym b (star b),dot_norm,dot_norm,dot_overlap];ring

theorem left_sub (a b : V) (x y : Pair) :
    leftOverlap a b (x-y)=leftOverlap a b x-leftOverlap a b y := by
  simp only [leftOverlap,pOne,Prod.fst_sub,Prod.snd_sub,dot_sub];ring

theorem right_sub (a b : V) (x y : Pair) :
    rightOverlap a b (x-y)=rightOverlap a b x-rightOverlap a b y := by
  simp only [rightOverlap,pTwo,Prod.fst_sub,Prod.snd_sub,dot_sub];ring

theorem determinant (a b : V) : (gap a b:ℂ)=rho a b^2-4*star (overlap a b)*overlap a b := by
  simp [gap,rho,star_norm];ring

theorem coefficients {a b : V} (h : gap a b≠0) (α β : ℂ) :
    gaugeLeft a b (gauge a b α β)=α ∧ gaugeRight a b (gauge a b α β)=β := by
  have n:(gap a b:ℂ)≠0:=by exact_mod_cast h
  constructor <;> simp only [gaugeLeft,gaugeRight,left_gauge,right_gauge] <;>
    field_simp [n] <;> rw [determinant] <;> ring

theorem horizontal {a b : V} (h : gap a b≠0) (x : Pair) : Horizontal a b (rest a b x) := by
  have n:(gap a b:ℂ)≠0:=by exact_mod_cast h
  constructor <;> simp only [rest,left_sub,right_sub,left_gauge,right_gauge,gaugeLeft,gaugeRight] <;>
    field_simp [n] <;> rw [determinant] <;> ring

theorem unique_coefficients {a b : V} (h : gap a b≠0) {x : Pair} {α β : ℂ}
    (r : Horizontal a b (x-gauge a b α β)) :
    α=gaugeLeft a b x ∧ β=gaugeRight a b x := by
  have e:=sub_eq_zero.mp ((left_sub a b x _).symm.trans r.1)
  have f:=sub_eq_zero.mp ((right_sub a b x _).symm.trans r.2)
  have c:=coefficients h α β
  unfold gaugeLeft gaugeRight at c ⊢;rw [e,f];exact ⟨c.1.symm,c.2.symm⟩

theorem fixed {a b : V} {x : Pair} (h : Horizontal a b x) : rest a b x=x := by
  have zeroG:gauge a b 0 0=0:=by apply Prod.ext <;> funext i <;> simp [gauge]
  simp only [rest,gaugeLeft,gaugeRight,h.1,h.2,mul_zero,add_zero,zero_div,zeroG,sub_zero]

theorem project_twice {a b : V} (h : gap a b≠0) (x : Pair) :
    rest a b (rest a b x)=rest a b x := fixed (horizontal h x)

theorem both_sub (a b : V) (x y : Pair) : both a b (x-y)=both a b x-both a b y := by
  apply Prod.ext
  · exact D4VacuumPairKernel.top_sub a b x y
  · exact D4VacuumPairKernel.top_sub (star b) (star a) x.swap y.swap

theorem invariant (a b : V) (x : Pair) (α β : ℂ) :
    energy a b (x-gauge a b α β)=energy a b x := by
  have e:both a b (x-gauge a b α β)=both a b x:=by
    rw [both_sub,D4VacuumPairKernel.both_gauge,sub_zero]
  unfold energy
  rw [show top a b (x-gauge a b α β)=top a b x from congrArg Prod.fst e,e]

theorem mass_split {a b : V} (h : gap a b≠0) (x : Pair) :
    energy a b x=6*gap a b*lengthSq (rest a b x) :=
  (invariant a b x _ _).symm.trans (horizontal_mass (horizontal h x))

theorem length_zero (x : Pair) : lengthSq x=0 ↔ x=0 := by
  constructor
  · intro e
    have p:=D4CollectiveHiggsGram.radius_nonnegative x.1
    have q:=D4CollectiveHiggsGram.radius_nonnegative x.2
    unfold lengthSq at e
    exact Prod.ext ((D4CollectiveHiggsGram.radius_zero _).mp (by linarith))
      ((D4CollectiveHiggsGram.radius_zero _).mp (by linarith))
  · rintro rfl
    change radius 0+radius 0=0
    rw [(D4CollectiveHiggsGram.radius_zero _).mpr rfl];ring

/-- Separated pairs, also including unequal collinear radii, have
no physical massless matter direction. -/
theorem zero_iff_gauge {a b : V} (h : gap a b≠0) (x : Pair) :
    energy a b x=0 ↔ ∃ α β : ℂ,x=gauge a b α β := by
  constructor
  · intro e
    rw [mass_split h,mul_eq_zero] at e
    have l:rest a b x=0:=(length_zero _).mp (e.resolve_left (mul_ne_zero (by norm_num) h))
    exact ⟨_,_,sub_eq_zero.mp l⟩
  · rintro ⟨α,β,rfl⟩
    have t:=D4VacuumPairKernel.both_gauge a b α β
    have u:top a b (gauge a b α β)=0:=congrArg Prod.fst t
    simp [energy,t,u,D4VacuumFlavorMetric.absSq,D4VacuumFlavorMetric.proj,
      D4VacuumFlavorMetric.delta,D4VacuumFlavorMetric.put,D4VacuumFlavorMetric.turn,D4VacuumFlavorMetric.trF]

theorem enhanced_top {a b : V} (h : aligned a b) (x : Pair) : top a b x=0 := by
  obtain ⟨c,n,e⟩:=h;funext k i j
  simp only [top,wedge,e,star_mul,Pi.zero_apply]
  linear_combination (star (a k)*(x.1 i*a j-x.1 j*a i))*(n)

theorem enhanced_reverse {a b : V} (h : aligned a b) : aligned (star b) (star a) := by
  obtain ⟨c,n,e⟩:=h;refine ⟨c,n,?_⟩
  intro i;simp only [Pi.star_apply,e,star_mul];linear_combination -star (a i)*n

theorem enhanced_energy {a b : V} (h : gap a b=0) (x : Pair) : energy a b x=0 := by
  have e:aligned a b:=(D4CollectiveHiggsGram.signature _ _).mp h
  simp [energy,both,enhanced_top e,enhanced_top (enhanced_reverse e),D4VacuumFlavorMetric.absSq,
    D4VacuumFlavorMetric.proj,D4VacuumFlavorMetric.delta,D4VacuumFlavorMetric.put,
    D4VacuumFlavorMetric.turn,D4VacuumFlavorMetric.trF]

end AdS4CFT3.D4VacuumHorizontalSplit
#print axioms AdS4CFT3.D4VacuumHorizontalSplit.mass_split
#print axioms AdS4CFT3.D4VacuumHorizontalSplit.zero_iff_gauge
#print axioms AdS4CFT3.D4VacuumHorizontalSplit.enhanced_energy
