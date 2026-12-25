import AdS4CFT3.TwistedABJMClusterRadialLimit
/-! # Genuine homogeneous four-flavor links at finite and infinite radial scales
The original scattering ratio is homogeneous in the two gauge roots.
At an escaping scale, the exterior links remain finite and nonzero
whenever the normalized pair avoids the four actual chiral divisors,
even if one normalized color is zero. Neither paired fugacities nor
distinct Weyl roots are needed. At opposite scales the two limits
are exactly one under the superpotential balance. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter
variable {J:Type*}[Fintype J][DecidableEq J]
variable {ι:Type*}{F:Filter ι}[NeBot F]

def edgeNum(Y:Flavors)(x y:ℂ):ℂ:=(x-Y 2*y)*(x-Y 3*y)
def edgeDen(Y:Flavors)(x y:ℂ):ℂ:=(Y 0*x-y)*(Y 1*x-y)
def homogeneousLink(Y:Flavors)(x y:ℂ):ℂ:=(Y 0*Y 1)*(edgeNum Y x y/edgeDen Y x y)
def regularEdge(Y:Flavors)(x y:ℂ):Prop:=edgeNum Y x y≠0 ∧ edgeDen Y x y≠0
def balanced(Y:Flavors):Prop:=∏a:Fin 4,Y a=1

theorem homogeneousLink_is_actual (Y:Flavors){x y:ℂ}(nx:x≠0):
    homogeneousLink Y x y=matter Y (y/x):=by
  have A(c:ℂ):1-c*(y/x)=(x-c*y)/x:=by field_simp
  have B(c:ℂ):c-y/x=(c*x-y)/x:=by field_simp
  unfold homogeneousLink matter numerator denominator edgeNum edgeDen
  rw [A,A,B,B,div_mul_div_comm,div_mul_div_comm,div_div_div_cancel_right₀ (mul_ne_zero nx nx)]

theorem homogeneousLink_scale(Y:Flavors){s x y:ℂ}(ns:s≠0):
    homogeneousLink Y (s*x) (s*y)=homogeneousLink Y x y:=by
  unfold homogeneousLink edgeNum edgeDen
  simp_rw [show ∀c:ℂ,s*x-c*(s*y)=s*(x-c*y) by intro c;ring,
    show ∀c:ℂ,c*(s*x)-s*y=s*(c*x-y) by intro c;ring]
  rw [show s*(x-Y 2*y)*(s*(x-Y 3*y))=s^2*((x-Y 2*y)*(x-Y 3*y)) by ring,
    show s*(Y 0*x-y)*(s*(Y 1*x-y))=s^2*((Y 0*x-y)*(Y 1*x-y)) by ring,
    mul_div_mul_left _ _ (pow_ne_zero _ ns)]

theorem normalized_link_eventually (Y:ι→Flavors)(s x y X Z:ι→ℂ)
    (S:∀ᶠt in F,x t=s t*X t∧y t=s t*Z t)
    (sn:∀ᶠt in F,s t≠0)(xn:∀ᶠt in F,x t≠0):
    (fun t=>matter (Y t) (y t/x t))=ᶠ[F](fun t=>homogeneousLink (Y t) (X t) (Z t)):=by
  filter_upwards [S,sn,xn] with t E ns nx
  rw [←homogeneousLink_is_actual _ nx,E.1,E.2,homogeneousLink_scale _ ns]

theorem link_limit {Y₀:Flavors}{Y:ι→Flavors}{x y:ι→ℂ}{a b:ℂ}
    (HY:Tendsto Y F (𝓝 Y₀))(HX:Tendsto x F (𝓝 a))(HZ:Tendsto y F (𝓝 b))
    (R:regularEdge Y₀ a b):
    Tendsto (fun t=>homogeneousLink (Y t) (x t) (y t)) F (𝓝 (homogeneousLink Y₀ a b)):=by
  have L(i:Fin 4):Tendsto (fun t=>Y t i) F (𝓝 (Y₀ i)):=
    ((continuous_apply i).continuousAt.tendsto).comp HY
  unfold homogeneousLink edgeNum edgeDen
  exact ((L 0).mul (L 1)).mul (((HX.sub ((L 2).mul HZ)).mul (HX.sub ((L 3).mul HZ))).div
    (((L 0).mul HX).sub HZ |>.mul (((L 1).mul HX).sub HZ)) R.2)

theorem regular_link_nonzero {Y:Flavors}(ny:∀i,Y i≠0){x y:ℂ}(R:regularEdge Y x y):
    homogeneousLink Y x y≠0:=mul_ne_zero (mul_ne_zero (ny _) (ny _)) (div_ne_zero R.1 R.2)

theorem one_side_zero_regular (Y:Flavors)(ny:∀i,Y i≠0){x y:ℂ}
    (H:(x≠0∧y=0)∨(x=0∧y≠0)):regularEdge Y x y:=by
  rcases H with ⟨X,rfl⟩|⟨rfl,Z⟩
  · exact ⟨by simp [edgeNum,X],by simp [edgeDen,X,ny]⟩
  · exact ⟨by simp [edgeNum,Z,ny],by simp [edgeDen,Z]⟩

theorem zero_upper_link(Y:Flavors)(ny:∀i,Y i≠0){x:ℂ}(nx:x≠0):
    homogeneousLink Y x 0=1:=by
  unfold homogeneousLink edgeNum edgeDen
  simp only [mul_zero,sub_zero];field_simp [nx,ny]

theorem zero_lower_link(Y:Flavors)(ny:∀i,Y i≠0)(B:balanced Y){y:ℂ}(nz:y≠0):
    homogeneousLink Y 0 y=1:=by
  unfold homogeneousLink edgeNum edgeDen
  simp only [mul_zero,zero_sub]
  unfold balanced at B;rw [Fin.prod_univ_four] at B
  field_simp [nz];linear_combination B

theorem original_general_cluster_balance (k:ℕ)(hk:0<k){τ:ℂ}(nt:τ≠0)
    {Y₀:Flavors}(ny:∀a,Y₀ a≠0)(Y:ι→Flavors)(HY:Tendsto Y F (𝓝 Y₀))
    (x y X Z:ι→J→ℂ)(ξ η:J→ℂ)(s:ι→ℂ)(L U:Finset J)
    (S:∀ᶠt in F,solutions k τ (Y t) (x t) (y t))
    (scale:∀ᶠt in F,(∀i,x t i=s t*X t i)∧∀j,y t j=s t*Z t j)
    (sn:∀ᶠt in F,s t≠0)
    (nz:∀ᶠt in F,(∀i,x t i≠0)∧∀j,y t j≠0)
    (radial:Tendsto s F (𝓝 0)∨Tendsto (fun t=>(s t)⁻¹) F (𝓝 0))
    (NX:∀i,Tendsto (fun t=>X t i) F (𝓝 (ξ i)))
    (NZ:∀j,Tendsto (fun t=>Z t j) F (𝓝 (η j)))
    (nX:∀i∈L,ξ i≠0)(nZ:∀j∈U,η j≠0)
    (EL:∀i∈L,∀j∈univ\U,regularEdge Y₀ (ξ i) (η j))
    (EU:∀j∈U,∀i∈univ\L,regularEdge Y₀ (ξ i) (η j)):
    L.card=U.card ∧
      (∏i∈L,(ξ i)^k)*(∏i∈L,∏j∈univ\U,homogeneousLink Y₀ (ξ i) (η j))=
      τ^U.card*(∏j∈U,(η j)^k)*(∏j∈U,∏i∈univ\L,homogeneousLink Y₀ (ξ i) (η j)):=by
  let E(i j:J):ℂ:=homogeneousLink Y₀ (ξ i) (η j)
  have pair(i j:J)(R:regularEdge Y₀ (ξ i) (η j)):
      Tendsto (fun t=>matter (Y t) (y t j/x t i)) F (𝓝 (E i j)):=
    (link_limit HY (NX i) (NZ j) R).congr'
      (normalized_link_eventually Y s (fun t=>x t i) (fun t=>y t j)
        (fun t=>X t i) (fun t=>Z t j)
        (scale.mono (fun t h=>⟨h.1 i,h.2 j⟩)) sn (nz.mono (fun t h=>h.1 i))).symm
  have LC:Tendsto (fun t=>outsideLower (Y t) (x t) (y t) L U) F
      (𝓝 (∏i∈L,∏j∈univ\U,E i j)):=tendsto_finsetProd L (fun i hi=>
        tendsto_finsetProd (univ\U) (fun j hj=>pair i j (EL i hi j hj)))
  have UC:Tendsto (fun t=>outsideUpper (Y t) (x t) (y t) L U) F
      (𝓝 (∏j∈U,∏i∈univ\L,E i j)):=tendsto_finsetProd U (fun j hj=>
        tendsto_finsetProd (univ\L) (fun i hi=>pair i j (EU j hj i hi)))
  have P:=tendsto_finsetProd L (fun i _=>(NX i).pow k)
  have Q:=tendsto_finsetProd U (fun j _=>(NZ j).pow k)
  have lp:Tendsto (normalizedLowerBlock Y x y X L U k) F
      (𝓝 ((∏i∈L,(ξ i)^k)*(∏i∈L,∏j∈univ\U,E i j))):=P.mul LC
  have up:Tendsto (normalizedUpperBlock Y x y Z L U k τ) F
      (𝓝 (τ^U.card*(∏j∈U,(η j)^k)*(∏j∈U,∏i∈univ\L,E i j))):=
    ((tendsto_const_nhds.mul Q).mul UC)
  exact physical_escape_equal_node_ranks k hk τ Y x y X Z s L U S
    (scale.mono (fun t H=>⟨fun i _=>H.1 i,fun j _=>H.2 j⟩)) sn radial
    (mul_ne_zero (prod_ne_zero_iff.mpr (fun i hi=>pow_ne_zero _ (nX i hi)))
      (prod_ne_zero_iff.mpr (fun i hi=>prod_ne_zero_iff.mpr (fun j hj=>regular_link_nonzero ny (EL i hi j hj)))))
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ nt) (prod_ne_zero_iff.mpr (fun j hj=>pow_ne_zero _ (nZ j hj))))
      (prod_ne_zero_iff.mpr (fun j hj=>prod_ne_zero_iff.mpr (fun i hi=>regular_link_nonzero ny (EU j hj i hi))))) lp up

#print axioms original_general_cluster_balance
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
