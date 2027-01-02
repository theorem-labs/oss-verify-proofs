(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA SA_A18_wkit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require HeaderFieldsA HeaderHeapA HeaderWritesA SA_A18_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmSpillKitSA ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require FreeFrameBand.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations. Local Open Scope Z_scope.
Section Caller.
Context {rc:runConstT}.
Lemma frames resv F FB R (d:DS) s mx sv slot hn z st pv hb pe pn pc me mn mc :
 SA_A18_proof.ctx18 resv F FB sv ->
 HeaderFieldsA.filled F FB R d s mx sv slot hn z st pv hb pe pn pc me mn mc ->
 SA_A18_proof.frame18 F FB sv (wz pn) (wz pe) (wz hn) mx /\ dfkA FB mx.
Proof.
 intros (ctx & top & fake & len & _) (m & ez & nz & cz & start & _ & _ & _ & mu & mono & _ & _ & _ & _ & _ & _ & _ & c72 & c80).
 destruct start as (c & p & pre & tail & lb & er & w72 & before & _ & _ & opened & _ & _ & _ & _ & _ & _ & _ & ((lo & mid & df) & old72 & old80 & hncell) & fk).
 set (G:=arm_ctxA F FB) in *. pose proof (proj1 (ArmFrameKitSA.arm_site_ofSA F FB ctx fake)) as site.
 pose proof opened as (_ & _ & _ & _ & _ & heap & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & stack & _).
 pose proof (HeaderHeapA.geometry G R s m p hb pre tail lb heap) as (_ & htop & _).
 pose proof (HeaderWritesA.broad F m mx hb mu) as broad. pose proof ctx as (_ & floor & depth & _).
 unfold SA_DS_FRAME,ARM_STACK_A in *. pose proof (@ATOP_lo rc);unfold ATOP_MIN in *.
 assert (stk:Frame.stk psegsAS mx (ac_lo F) (ac_sp F)) by (eapply A_dkitF.stk_wmonoA;[exact stack|lia|exact mono]).
 destruct (FreeFrameBand.stack_bytes psegsAS mx _ _ (ac_s1 F) 88 stk ltac:(lia) ltac:(lia)) as (lo' & free).
 split.
 - split.
   + exists lo',mid;eapply ArmSpillKitSA.dframeA_respillSA;[exact df|exact broad| |exact free].
     cbn [disjoint_from]. split;[right;lia|split;[right;lia|exact I]].
   + split;[exact c72|split;[exact c80|]]. eapply rw_cells_transport;[exact hncell|exact broad|exact mono|].
     cbn [disjoint_from cells_size csize];split;[right;lia|split;[right;lia|exact I]].
 - eapply (ArmSpillKitSA.dfkA_presSA AI F FB);[exact (proj2 (ArmFrameKitSA.arm_fb_apartSA LR HP AI F FB R d s m c _ _ er ctx opened))|exact (proj1 (proj2 (ABase.ablk_lin _ _ fake)))|exact fk|].
   eapply (presF_armA AI G R s _ _ m mx _ [(hb,hb+80)] (HeaderHeapA.focus G R s m p hb pre tail lb heap) site broad mono).
   + apply warmA_cons_scr;[now left|]. apply warmA_cons_stk;[change (ac_lo F+4096<=ac_s1 F+72);lia|change (ac_s1 F+80<=ac_sp F);lia|apply warmA_nil].
   + intros iv [<-|[]]. exists (p,hb-16,96);split;[now left|change (hb-16+16<=hb /\ hb<=hb+80 /\ hb+80<=hb-16+96);lia].
Qed.
End Caller.
