import AdS4CFT3.HydroIsolateGraph
/-! # Divided differences along a moving removable frequency
The two vertical arguments are allowed to approach each other at an arbitrary
rate. Ordinary one-curve differentiability would not justify the result. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Complex Filter Asymptotics
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Graph
theorem moving_slope{ι:Type*}{l:Filter ι}{f:E→ℂ}{x y b:ι→ℂ}(an:AnalyticAt ℂ f 0)
 (xt:Tendsto x l (𝓝 0))(yt:Tendsto y l (𝓝 0))(bt:Tendsto b l (𝓝 0))(ne:∀ᶠi in l,y i≠b i):
 Tendsto (fun i=>(f (x i,y i)-f (x i,b i))/(y i-b i)) l (𝓝 (IFT.B f)):=by
 let P:=fun i=>(x i,y i);let Q:=fun i=>(x i,b i)
 have pt:Tendsto P l (𝓝 (0:E)):=xt.prodMk_nhds yt
 have qt:Tendsto Q l (𝓝 (0:E)):=xt.prodMk_nhds bt
 have o:=an.hasStrictFDerivAt.isLittleO.comp_tendsto (pt.prodMk_nhds qt)
 let A:=fderiv ℂ f (0:E)
 have rem:(fun i=>f (P i)-f (Q i)-A (P i-Q i)) =o[l] (fun i=>y i-b i):=by
  apply o.trans_le;intro i;change ‖((x i,y i):E)-(x i,b i)‖≤‖y i-b i‖;simp[Prod.norm_def]
 have d(i):P i-Q i=(y i-b i) • ((0,1):E):=by apply Prod.ext <;> simp[P,Q]
 have rt:=rem.tendsto_div_nhds_zero.add_const (IFT.B f);rw[zero_add] at rt
 apply rt.congr';filter_upwards[ne] with i n
 change (f (P i)-f (Q i)-A (P i-Q i))/(y i-b i)+IFT.B f=_
 rw[d,map_smul];change (f (P i)-f (Q i)-(y i-b i)*IFT.B f)/(y i-b i)+IFT.B f=(f (P i)-f (Q i))/(y i-b i)
 field_simp[sub_ne_zero.mpr n] <;> ring
end AdS4CFT3.Planar.Hydro.Graph
