import AdS4CFT3.HydroElectricRNDyonicVariableChargeDoublet
/-!
# Reconstruct each actual sheet of the moving-charge Fredholm inverse

For t²=η the even/odd pair recombines into a single incoming derivative.
Its equation retains the full u-dependent eigenpotential splitting B
and drift D, not their values at the reference charge. At η=0 both
sheet values agree, while the divided difference remains well defined.
-/
noncomputable section
open Filter Complex
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd.ChargeKernel
open ChargeVariation

def combine (t:ℂ) (q:Pair):X:=q.1+t • q.2
def sheetField (d:InverseData) (c:Coeffs) (p:Parameters) (t:ℂ):X:=
  combine t (solution d.H c p)

lemma tower_components (H:EndX) (d:Coeffs) (p:Parameters) (q:Pair):
    (tower H d p q).1=diag H d p q.1+p.2.1 • off H d p q.2 ∧
    (tower H d p q).2=diag H d p q.2+off H d p q.1:=by
  constructor
  · change (diag H d p q.1+0+p.2.1 • off H d p q.2)+0=_
    simp only [add_zero]
  · change (0+diag H d p q.2+p.2.1 • (0:X))+off H d p q.1=_
    apply ContinuousMap.ext;intro u
    change 0+diag H d p q.2 u+p.2.1*0+off H d p q.1 u=diag H d p q.2 u+off H d p q.1 u;ring

theorem single_equation (d:InverseData) (c:Coeffs):
    ∀ᶠp in 𝓝 (0:Parameters),∀t:ℂ,t^2=p.2.1 →
      let W:=sheetField d c p t
      W= -d.H ((c.A p+t • c.B p)*(1-primitive W)+c.D p*W):=by
  filter_upwards [(resolved d c).2] with p E;intro t tt
  let V:=solution d.H c p
  have e:= (E V).mpr rfl
  have x:=congrArg Prod.fst e;have y:=congrArg Prod.snd e
  change V.1-(tower d.H c p V).1= -d.H (c.A p) at x
  change V.2-(tower d.H c p V).2= -d.H (c.B p) at y
  obtain ⟨a,b⟩:=tower_components d.H c p V
  rw [a] at x;rw [b] at y
  have hx:=sub_eq_iff_eq_add.mp x;have hy:=sub_eq_iff_eq_add.mp y
  have zz:=congrArg₂ (fun e o:X=>e+t • o) hx hy
  change V.1+t • V.2= -d.H ((c.A p+t • c.B p)*(1-primitive (V.1+t • V.2))+c.D p*(V.1+t • V.2))
  refine zz.trans ?_
  change -d.H (c.A p)+(d.H (c.A p*primitive V.1-c.D p*V.1)+p.2.1 • d.H (c.B p*primitive V.2))+
      t • (-d.H (c.B p)+(d.H (c.A p*primitive V.2-c.D p*V.2)+d.H (c.B p*primitive V.1)))=_
  simp only [map_add,map_sub,map_smul,smul_mul_assoc,mul_smul_comm,smul_smul,smul_sub,smul_add,
    mul_sub,mul_add,add_mul,mul_one]
  rw [←tt];module

theorem center_pair (d:InverseData) (c:Coeffs):solution d.H c 0=(0,d.H coordinate):=by
  have E:=(resolved d c).2.self_of_nhds (0,d.H coordinate)
  apply (E.mp ?_).symm;rw [centre,d.system_zero];unfold forcing
  rw [c.a0,c.b0,map_zero,map_neg,neg_zero,neg_neg]
  apply Prod.ext
  · change (0:X)-0=0;abel
  · change d.H coordinate-d.B 0=d.H coordinate;rw [map_zero,sub_zero]

theorem difference {d:InverseData} {c:Coeffs} (p:Parameters) (t:ℂ):
    sheetField d c p t-sheetField d c p (-t)=(2*t) • (solution d.H c p).2:=by
  unfold sheetField combine;ext u
  change (_+t*_)-(_+(-t)*_)=(2*t)*_;ring

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd.ChargeKernel
