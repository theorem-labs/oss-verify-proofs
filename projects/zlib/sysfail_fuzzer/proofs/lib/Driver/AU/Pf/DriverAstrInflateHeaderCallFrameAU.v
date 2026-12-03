(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateHeaderFieldsAU DriverAstrInflateHeaderWritesAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU HeaderReadWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateHeaderFieldsAU HeaderHeapA DriverAstrInflateHeaderWritesAU HeaderSpecAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require SpillFrameAU ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require FreeFrameBand.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Section Caller.
Context {rc:runConstT}.
Lemma frames resv F FB R (d:DS) s mx sv slot hn z st pv hb pe pn pc me mn mc :
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderSpecAU.ctx18 resv F FB sv ->
 DriverAstrInflateHeaderFieldsAU.filled F FB R d s mx sv slot hn z st pv hb pe pn pc me mn mc ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderSpecAU.frame18 F FB sv (wz pe) (wz pn) (wz hn) mx /\ dfkA FB mx.
Proof.
 intros (ctx & top & fake & len & _) (m & ez & nz & cz & start & _ & _ & _ & mu & mono & _ & _ & _ & _ & _ & _ & _ & c72 & c80).
 destruct start as (c & p & pre & tail & lb & er & w72 & before & _ & _ & opened & _ & _ & _ & _ & _ & _ & _ & ((lo & mid & df) & old72 & old80 & hncell) & fk).
 set (G:=arm_ctxA F FB) in *. pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ctx fake)) as site.
 pose proof opened as (_ & _ & _ & _ & _ & heap & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & stack & _).
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderHeapA.geometry G R s m p hb pre tail lb heap) as (_ & htop & _).
 pose proof (DriverAstrInflateHeaderWritesAU.broad F m mx hb mu) as broad. pose proof ctx as (_ & floor & depth & _).
 unfold SAU_DS_FRAME,ARM_STACK_A in *. pose proof (@ATOP_lo rc);unfold ATOP_MIN in *.
 assert (stk:Frame.stk psegsAUS mx (ac_lo F) (ac_sp F)) by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_dkitF.stk_wmonoA;[exact stack|lia|exact mono]).
 destruct (FreeFrameBand.stack_bytes psegsAUS mx _ _ (ac_s1 F) 96 stk ltac:(lia) ltac:(lia)) as (lo' & free).
 split.
 - split.
   + exists lo',mid;eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.SpillFrameAU.dframeA_respillSA;[exact df|exact broad| |exact free].
     cbn [disjoint_from]. split;[right;lia|split;[right;lia|exact I]].
   + split;[exact c72|split;[exact c80|]]. eapply rw_cells_transport;[exact hncell|exact broad|exact mono|].
     cbn [disjoint_from cells_size csize];split;[right;lia|split;[right;lia|exact I]].
 - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.SpillFrameAU.dfkA_presSA AI F FB);[exact (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_fb_apartSA LR HP AI F FB R d s m c _ _ er ctx opened))|exact (proj1 (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ fake)))|exact fk|].
   eapply (presF_armA AI G R s _ _ m mx _ [(hb,hb+80)] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderHeapA.focus G R s m p hb pre tail lb heap) site broad mono).
   + apply warmA_cons_scr;[now left|]. apply warmA_cons_stk;[change (ac_lo F+4096<=ac_s1 F+72);lia|change (ac_s1 F+80<=ac_sp F);lia|apply warmA_nil].
   + intros iv [<-|[]]. exists (p,hb-16,96);split;[now left|change (hb-16+16<=hb /\ hb<=hb+80 /\ hb+80<=hb-16+96);lia].
Qed.
End Caller.
