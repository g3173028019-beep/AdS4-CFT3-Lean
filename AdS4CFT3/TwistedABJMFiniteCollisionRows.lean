import AdS4CFT3.TwistedABJMGeneralChiralEscapeLinks
/-! # Exact finite-limit chiral row balance at arbitrary rank
Clear each actual rational row by its complete denominator before
taking the limit. On finite nonzero limiting Cartan roots, a row
contains a chiral zero if and only if it contains a chiral pole.
No assumptions on comparable collision rates, analytic continuation,
or the original Weyl determinants are needed. This is distinct
from the normalized radial escape balance used at infinity. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Complex Filter
variable {J:Type*}[Fintype J][DecidableEq J]
variable {ι:Type*}{F:Filter ι}[NeBot F]

theorem regular_homogeneous_edge {Y:Flavors}{x y:ℂ}(nx:x≠0)(R:regular Y (y/x)):
    regularEdge Y x y:=by
  have N(c:ℂ):x-c*y=x*(1-c*(y/x)):=by field_simp
  have D(c:ℂ):c*x-y=x*(c-y/x):=by field_simp
  unfold regularEdge edgeNum edgeDen
  rw [N,N,D,D]
  exact ⟨mul_ne_zero (mul_ne_zero nx (left_ne_zero_of_mul R.1))
      (mul_ne_zero nx (right_ne_zero_of_mul R.1)),
    mul_ne_zero (mul_ne_zero nx (left_ne_zero_of_mul R.2))
      (mul_ne_zero nx (right_ne_zero_of_mul R.2))⟩

theorem cleared_lower_row {Y:Flavors}{k:ℕ}{τ:ℂ}{x y:J→ℂ}(R:configurationRegular Y x y)
    (S:solutions k τ Y x y)(i:J):
    x i^k*(Y 0*Y 1)^(Fintype.card J)*(∏j:J,edgeNum Y (x i) (y j))=
      ∏j:J,edgeDen Y (x i) (y j):=by
  have H:=S.1 i
  unfold lowRow at H
  simp_rw [←homogeneousLink_is_actual _ (R.1 i),homogeneousLink] at H
  rw [prod_mul_distrib,prod_const,card_univ,prod_div_distrib,←mul_div_assoc,←mul_div_assoc] at H
  have D:(∏j:J,edgeDen Y (x i) (y j))≠0:=
    prod_ne_zero_iff.mpr (fun j _=>(regular_homogeneous_edge (R.1 i) (R.2.2 i j)).2)
  simpa only [mul_assoc,one_mul] using (div_eq_iff D).mp H

theorem cleared_upper_row {Y:Flavors}{k:ℕ}{τ:ℂ}{x y:J→ℂ}(R:configurationRegular Y x y)
    (S:solutions k τ Y x y)(j:J):
    τ*(y j^k*(Y 0*Y 1)^(Fintype.card J))*(∏i:J,edgeNum Y (x i) (y j))=
      ∏i:J,edgeDen Y (x i) (y j):=by
  have H:=S.2 j
  unfold highRow at H
  have E(i:J):matter Y (y j/x i)=homogeneousLink Y (x i) (y j):=(homogeneousLink_is_actual _ (R.1 i)).symm
  simp_rw [E,homogeneousLink] at H
  rw [prod_mul_distrib,prod_const,card_univ,prod_div_distrib,←mul_div_assoc,←mul_div_assoc,←mul_div_assoc] at H
  have D:(∏i:J,edgeDen Y (x i) (y j))≠0:=
    prod_ne_zero_iff.mpr (fun i _=>(regular_homogeneous_edge (R.1 i) (R.2.2 i j)).2)
  have HH:τ*(y j^k*((Y 0*Y 1)^Fintype.card J))*(∏i:J,edgeNum Y (x i) (y j))=
      (∏i:J,edgeDen Y (x i) (y j))*1:=by
    have T:=(div_eq_iff D).mp H
    rw [one_mul] at T;rw [mul_one];convert T using 1 <;> ring
  rw [mul_one] at HH;exact HH

structure LimitRows {Y:Flavors}(ξ η:J→ℂ)(k:ℕ)(τ:ℂ):Prop where
  lower:∀i,ξ i^k*(Y 0*Y 1)^(Fintype.card J)*(∏j:J,edgeNum Y (ξ i) (η j))=
    ∏j:J,edgeDen Y (ξ i) (η j)
  upper:∀j,τ*(η j^k*(Y 0*Y 1)^(Fintype.card J))*(∏i:J,edgeNum Y (ξ i) (η j))=
    ∏i:J,edgeDen Y (ξ i) (η j)

theorem true_finite_limit_rows(k:ℕ)(τ:ℂ){Y₀:Flavors}(Y:ι→Flavors)(HY:Tendsto Y F (𝓝 Y₀))
    (x y:ι→J→ℂ)(ξ η:J→ℂ)(NX:∀i,Tendsto (fun t=>x t i) F (𝓝 (ξ i)))
    (NZ:∀j,Tendsto (fun t=>y t j) F (𝓝 (η j)))
    (S:∀ᶠt in F,solutions k τ (Y t) (x t) (y t))
    (R:∀ᶠt in F,configurationRegular (Y t) (x t) (y t)):
    LimitRows (Y:=Y₀) ξ η k τ:=by
  have L(a:Fin 4):Tendsto (fun t=>Y t a) F (𝓝 (Y₀ a)):=
    ((continuous_apply a).continuousAt.tendsto).comp HY
  have num(i j:J):Tendsto (fun t=>edgeNum (Y t) (x t i) (y t j)) F (𝓝 (edgeNum Y₀ (ξ i) (η j))):=
    ((NX i).sub ((L 2).mul (NZ j))).mul ((NX i).sub ((L 3).mul (NZ j)))
  have den(i j:J):Tendsto (fun t=>edgeDen (Y t) (x t i) (y t j)) F (𝓝 (edgeDen Y₀ (ξ i) (η j))):=
    (((L 0).mul (NX i)).sub (NZ j)).mul (((L 1).mul (NX i)).sub (NZ j))
  have flavor:=((L 0).mul (L 1)).pow (Fintype.card J)
  constructor
  · intro i
    have A:=(((NX i).pow k).mul flavor).mul (tendsto_finsetProd univ (fun j _=>num i j))
    have D:=tendsto_finsetProd univ (fun j _=>den i j)
    have E:(fun t=>x t i^k*(Y t 0*Y t 1)^(Fintype.card J)*(∏j:J,edgeNum (Y t) (x t i) (y t j)))=ᶠ[F]
        (fun t=>∏j:J,edgeDen (Y t) (x t i) (y t j)):=(R.and S).mono (fun t H=>cleared_lower_row H.1 H.2 i)
    exact tendsto_nhds_unique A (D.congr' E.symm)
  · intro j
    have constτ:Tendsto (fun _:ι=>τ) F (𝓝 τ):=tendsto_const_nhds
    have A:=(constτ.mul (((NZ j).pow k).mul flavor)).mul (tendsto_finsetProd univ (fun i _=>num i j))
    have D:=tendsto_finsetProd univ (fun i _=>den i j)
    have E:(fun t=>τ*(y t j^k*(Y t 0*Y t 1)^(Fintype.card J))*(∏i:J,edgeNum (Y t) (x t i) (y t j)))=ᶠ[F]
        (fun t=>∏i:J,edgeDen (Y t) (x t i) (y t j)):=(R.and S).mono (fun t H=>cleared_upper_row H.1 H.2 j)
    exact tendsto_nhds_unique A (D.congr' E.symm)

theorem zero_prod_iff_exists {f:J→ℂ}:(∏i:J,f i)=0↔∃i,f i=0:=by
  rw [Finset.prod_eq_zero_iff];simp

theorem finite_row_has_chiral_zero_iff_pole {Y:Flavors}{k:ℕ}{τ:ℂ}
    {ξ η:J→ℂ}(H:LimitRows (Y:=Y) ξ η k τ)(ny:∀a,Y a≠0)(nt:τ≠0)
    (nx:∀i,ξ i≠0)(nz:∀j,η j≠0):
    (∀i,(∃j,edgeNum Y (ξ i) (η j)=0)↔∃j,edgeDen Y (ξ i) (η j)=0)∧
    (∀j,(∃i,edgeNum Y (ξ i) (η j)=0)↔∃i,edgeDen Y (ξ i) (η j)=0):=by
  constructor
  · intro i
    rw [←zero_prod_iff_exists,←zero_prod_iff_exists,←H.lower i,mul_eq_zero]
    simp [nx i,ny]
  · intro j
    rw [←zero_prod_iff_exists,←zero_prod_iff_exists,←H.upper j,mul_eq_zero]
    simp [nz j,ny,nt]

theorem true_finite_limit_cartan_det (k:ℕ)(τ:ℂ)
    (Y:ι→Flavors)(x y:ι→J→ℂ)(ξ η:J→ℂ)
    (NX:∀i,Tendsto (fun t=>x t i) F (𝓝 (ξ i)))
    (NZ:∀j,Tendsto (fun t=>y t j) F (𝓝 (η j)))
    (S:∀ᶠt in F,solutions k τ (Y t) (x t) (y t)):
    (∏i:J,ξ i)^k=τ^(Fintype.card J)*(∏j:J,η j)^k:=by
  have row:(fun t=>(∏i:J,x t i)^k)=ᶠ[F](fun t=>τ^(Fintype.card J)*(∏j:J,y t j)^k):=by
    filter_upwards [S] with t h
    have C:=physical_cluster_det_conservation h univ univ
    simpa [outsideLower,outsideUpper,prod_pow] using C
  have A: Tendsto (fun t=> (∏i:J,x t i)^k) F (𝓝 ((∏i:J,ξ i)^k)):=
    (tendsto_finsetProd univ (fun i _=>NX i)).pow k
  have B: Tendsto (fun t=> τ^(Fintype.card J)*(∏j:J,y t j)^k) F
      (𝓝 (τ^(Fintype.card J)*(∏j:J,η j)^k)):=
    tendsto_const_nhds.mul ((tendsto_finsetProd univ (fun j _=>NZ j)).pow k)
  exact tendsto_nhds_unique A (B.congr' row.symm)

#print axioms true_finite_limit_rows
#print axioms finite_row_has_chiral_zero_iff_pole
#print axioms true_finite_limit_cartan_det
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
