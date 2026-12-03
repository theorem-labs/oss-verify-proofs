(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SnapshotContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require StreamAccessAU StreamViewAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_irwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import ZdStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
Import ListNotations.
Open Scope Z_scope.
Section Access.
Context {rc:runConstT}.
Variables (F:actxA) (R:footprint) (st:AsanCtrl.astate) (m:mem) (pv floor:Z)
  (LA LBL:list (AsanCtrl.aptr*Z*Z)) (bl:list (N*(AsanCtrl.aptr*Z))%type).
Let LB:=A_minvA.LBa F LA LBL. Let lm:=LibRepA.bmapA bl LBL.
Hypotheses (heap:AMalloc_iface.AHEAP AI (ac_L F) R st LB m) (obj:StreamViewAU.obj_block LB pv) (low:ATOP<=floor).
Lemma mapped b blk : lm b=Some blk -> In (to_ablock blk) LB.
Proof. intros e. apply A_minvA.In_LBa_l,in_or_app;right;apply in_or_app;right;eapply StreamAccessAU.bmap_in;exact e. Qed.
Lemma below blk : In (to_ablock blk) LB -> ab3_addr blk + ab3_size blk <= floor.
Proof. intros inc. destruct blk as [[p a] n]. destruct (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ heap inc) as (_ & _ & t).
  change (a+n<=ATOP) in t. change (a+n<=floor);lia. Qed.
Lemma slice blk : In (to_ablock blk) LB -> A_irwStmt.slice_okIA R m (ab3_addr blk) (ab3_size blk).
Proof. destruct blk as [[p a] n];intros inc k l k0 k1 l0. exact (StreamAccessAU.slice AI _ _ _ _ _ p a n k l heap inc k0 k1 l0). Qed.
Lemma inflate ist sp sz : rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
 rng R (shadow_of AddrAUS.img_lo) (shadow_of AddrAUS.img_hi-shadow_of AddrAUS.img_lo) -> rng R (bv_unsigned sp-sz) sz ->
 A_irwStmt.zi_apartA lm pv ist floor sp /\ A_irwStmt.zi_fpA R m lm pv ist sp sz.
Proof.
 intros img sh stk. destruct obj as (p & a & n & inc & lb & ub).
 split.
 - constructor;[right;pose proof (below (p,a,n) inc) as t;change (a+n<=floor) in t;cbn;lia|].
   apply StreamAccessAU.block_ranges. intros b blk _ e;right;apply below,(mapped b);exact e.
 - split;[exact img|]. split;[exact sh|]. split;[exact stk|]. split.
   + intros k l k0 k1 l0. eapply (slice (p,a,n) inc);cbn;lia.
   + intros b blk _ e. exact (slice blk (mapped b blk e)).
Qed.
End Access.
