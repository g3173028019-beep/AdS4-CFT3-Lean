import AdS4CFT3.TwistedABJMHalfTurnPairedInversionGauge
/-! # Exact N² Ramond exchange signs for the actual inversion transform

At the paired physical half lift H=(p,q,i/p,i/q), choose
μ²=c to transport each actual Cartan lift. If the lower
and upper lifts of the original roots are P_j,Q_i, the
transformed lifts are μ/Q_i and iμ/P_j. The new relative
half-root is i Q_i/P_j, exactly the abelian antipodal
exchange, with pair indices transposed. Each lower chiral
letter changes to minus the paired upper letter, and each
upper letter to its paired lower letter with no sign.
Multiplying over the entire N×N physical pair matrix gives
exact signs (-1)^(N²) for the two first flavor products.
No diagonal-only or large-rank truncation is made. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N:ℕ}

theorem liftedRamond_relative_root_reduction(H:Flavors){p q:ℂ}(np:p≠0)(nq:q≠0)(a:Fin 4):
    liftedRamond H p q a=liftedRamond H 1 (q/p) a:=by
  have E:p*(q/p)=q:=by field_simp [np]
  have F:=liftedRamond_common_scale_rank_one H np (div_ne_zero nq np) a
  rw [E] at F
  exact F

theorem half_turn_paired_inversion_ramond_pair {p q x y μ:ℂ}(np:p≠0)(nq:q≠0)(nx:x≠0)(ny:y≠0)(nm:μ≠0):
    let H:=halfTurnPhysicalHalfLift p q
    liftedRamond H (μ/y) (I*μ/x) 0= -liftedRamond H x y 2∧
    liftedRamond H (μ/y) (I*μ/x) 1= -liftedRamond H x y 3∧
    liftedRamond H (μ/y) (I*μ/x) 2=liftedRamond H x y 0∧
    liftedRamond H (μ/y) (I*μ/x) 3=liftedRamond H x y 1:=by
  dsimp only
  have E:(I*μ/x)/(μ/y)=I*(y/x):=by field_simp [nx,ny,nm] <;>ring
  have nP:μ/y≠0:=div_ne_zero nm ny
  have nQ:I*μ/x≠0:=div_ne_zero (mul_ne_zero Complex.I_ne_zero nm) nx
  simp_rw [liftedRamond_relative_root_reduction _ nP nQ,E,liftedRamond_relative_root_reduction _ nx ny]
  exact half_turn_paired_lifted_ramond_shift np nq (div_ne_zero ny nx)

theorem half_turn_paired_inversion_ramond_products {p q μ:ℂ}(np:p≠0)(nq:q≠0)(nm:μ≠0)
    (x y:Fin N→ℂ)(nx:∀i,x i≠0)(ny:∀j,y j≠0):
    let H:=halfTurnPhysicalHalfLift p q
    let x':Fin N→ℂ:=fun i=>μ/y i
    let y':Fin N→ℂ:=fun j=>I*μ/x j
    liftedMatterProducts H x' y' 0=(-1:ℂ)^(N*N)*liftedMatterProducts H x y 2∧
    liftedMatterProducts H x' y' 1=(-1:ℂ)^(N*N)*liftedMatterProducts H x y 3∧
    liftedMatterProducts H x' y' 2=liftedMatterProducts H x y 0∧
    liftedMatterProducts H x' y' 3=liftedMatterProducts H x y 1:=by
  dsimp only
  let H:=halfTurnPhysicalHalfLift p q
  have A0(i j:Fin N):liftedRamond H (μ/y i) (I*μ/x j) 0=(-1:ℂ)*liftedRamond H (x j) (y i) 2:=by
    rw [neg_one_mul]
    exact (half_turn_paired_inversion_ramond_pair np nq (nx j) (ny i) nm).1
  have A1(i j:Fin N):liftedRamond H (μ/y i) (I*μ/x j) 1=(-1:ℂ)*liftedRamond H (x j) (y i) 3:=by
    rw [neg_one_mul]
    exact (half_turn_paired_inversion_ramond_pair np nq (nx j) (ny i) nm).2.1
  have A2(i j:Fin N):liftedRamond H (μ/y i) (I*μ/x j) 2=liftedRamond H (x j) (y i) 0:=
    (half_turn_paired_inversion_ramond_pair np nq (nx j) (ny i) nm).2.2.1
  have A3(i j:Fin N):liftedRamond H (μ/y i) (I*μ/x j) 3=liftedRamond H (x j) (y i) 1:=
    (half_turn_paired_inversion_ramond_pair np nq (nx j) (ny i) nm).2.2.2
  refine ⟨?_,?_,?_,?_⟩
  · change (∏i:Fin N,∏j:Fin N,liftedRamond H (μ/y i) (I*μ/x j) 0)=
      (-1:ℂ)^(N*N)*(∏i:Fin N,∏j:Fin N,liftedRamond H (x i) (y j) 2)
    simp only [A0,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,←pow_mul]
    rw [Finset.prod_comm (f:=fun i j=>liftedRamond H (x j) (y i) 2)]
  · change (∏i:Fin N,∏j:Fin N,liftedRamond H (μ/y i) (I*μ/x j) 1)=
      (-1:ℂ)^(N*N)*(∏i:Fin N,∏j:Fin N,liftedRamond H (x i) (y j) 3)
    simp only [A1,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,←pow_mul]
    rw [Finset.prod_comm (f:=fun i j=>liftedRamond H (x j) (y i) 3)]
  · change (∏i:Fin N,∏j:Fin N,liftedRamond H (μ/y i) (I*μ/x j) 2)=
      (∏i:Fin N,∏j:Fin N,liftedRamond H (x i) (y j) 0)
    simp only [A2]
    exact Finset.prod_comm
  · change (∏i:Fin N,∏j:Fin N,liftedRamond H (μ/y i) (I*μ/x j) 3)=
      (∏i:Fin N,∏j:Fin N,liftedRamond H (x i) (y j) 1)
    simp only [A3]
    exact Finset.prod_comm

#print axioms half_turn_paired_inversion_ramond_products
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
