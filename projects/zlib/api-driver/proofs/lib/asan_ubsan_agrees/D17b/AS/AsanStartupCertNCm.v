(* SPDX-License-Identifier: MIT *)
(* The join glue of AsanStartupCertNC (AsanStartupCertNCf / NCt check AsanPlan.check's run on startup_plan_segB piece
   by piece over the stage-C path states). Small functions over plans and check results, so that no sentence elaborates
   a `match` on a costly term (the pretyper would reduce such a scrutinee first), and the split lemma of StartupHSMach
   restated with the combinator [comb], whose explicit CErr branches are the form HSM.check_split_both's right side
   elaborates to (it converts by delta and beta only). *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlanCore AsanPlan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require StartupHSMach StartupHSRunCut.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.

Module NCM.

(* the parts of a plan node *)
Definition sp_e (p : plan) : expr := match p with PSplit e _ _ _ => e | _ => ELit 0 end.
Definition sp_mid (p : plan) : Z := match p with PSplit _ m _ _ => m | _ => 0 end.
Definition sp_k1 (p : plan) : plan := match p with PSplit _ _ k1 _ => k1 | q => q end.
Definition sp_k2 (p : plan) : plan := match p with PSplit _ _ _ k2 => k2 | q => q end.
Definition pr_stops (p : plan) : list Z := match p with PRun s _ => s | _ => [] end.
Definition pr_k (p : plan) : plan := match p with PRun _ k => k | _ => PExit end.
Definition lf_sh (p : plan) : shape := match p with PHandoff h => SHole h | _ => SNil end.
Definition lo_of (o : option (Z * Z)) : Z := match o with Some (lo, _) => lo | None => 0 end.
Definition hi_of (o : option (Z * Z)) : Z := match o with Some (_, hi) => hi | None => 0 end.
Definition is_some {T : Type} (o : option T) : bool := match o with Some _ => true | None => false end.
(* forces a loop state's value (the VM keeps it for later checks in the same process) *)
Definition warm_rcl (l : StartupHSRunCut.RCUT.rcl) : bool :=
  match l with StartupHSRunCut.RCUT.RCMore _ _ _ => true | StartupHSRunCut.RCUT.RCDone _ => true end.

(* the result of a split node with both sides checked *)
Definition comb (e : expr) (mid : Z) (a b : cres) : cres :=
  match a with
  | COk s1 => match b with COk s2 => COk (SCase e mid s1 s2) | CErr code where_ cs0 => CErr code where_ cs0 end
  | CErr code where_ cs0 => CErr code where_ cs0
  end.

Lemma comb_ok : forall e mid s1 s2, comb e mid (COk s1) (COk s2) = COk (SCase e mid s1 s2).
Proof. reflexivity. Qed.

Lemma split_both_c : forall segs IT A nx0 LIMIT XN XE XB HS KC bfuel f lc cs e mid k1 k2 lo hi,
  match lc with Some c => Nat.leb (lc_bnd c) (nxt cs) | None => true end = true ->
  expr_vars_lt nx0 e = true -> erange (kn cs) e = Some (lo, hi) -> (Z.leb lo mid && Z.ltb mid hi)%bool = true ->
  check segs IT A nx0 LIMIT XN XE XB HS KC bfuel (S f) lc cs (PSplit e mid k1 k2) =
  comb e mid (check segs IT A nx0 LIMIT XN XE XB HS KC bfuel f lc (set_kn cs (KRange e lo mid :: kn cs)) k1)
             (check segs IT A nx0 LIMIT XN XE XB HS KC bfuel f lc (set_kn cs (KRange e (mid + 1) hi :: kn cs)) k2).
Proof.
  intros segs IT A nx0 LIMIT XN XE XB HS KC bfuel f lc cs e mid k1 k2 lo hi Hg Hv He Hm.
  exact (StartupHSMach.HSM.check_split_both segs IT A nx0 LIMIT XN XE XB HS KC bfuel f lc cs e mid k1 k2 lo hi Hg Hv He Hm).
Qed.

End NCM.
