(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCloseSiteAU DriverAstrDeflateCopyStateAU DriverAstrStreamInsertionAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRuntimeHandleAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU SAU_A12_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DeflateCopyBodyA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require PendingStreamA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module C:=DeflateCopyBodyA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DeflateCopyStateA BufferOutcomeAU RuntimeHandleA RealOutFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverCloseSiteA DriverRuntimeKitA DriverCloseDepthA AcquireReturnA ArmFrameKitSA SpillFrameAU AFpZoneSAU ASpPresSAU A_hsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require FilingModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA.
Module K:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.
Theorem file {rc:runConstT} resv (native:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv): C.HP12_stmt resv LR HP AI OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit DriverAstrDeflateCopyStateAU.pending.
Proof.
 intros F FB R d0 d s m sv hn z st q pv t0 t1 t2 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc
 (ctx & top & fake & len & reserve) (c & nb & lo & mid & closed & fp & df & fk & hw & ptr & hnok) (room & gz & budget & di) kit f0.
 pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ctx fake)) as site. pose proof ctx as (align & _).
 pose proof room as ((_ & ticks & _) & prog0);pose proof (mf_alloc_nA _ _ _ budget) as allocated;rewrite <-(mf_progA _ _ _ budget) in prog0.
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.original _ kit) as [[_ [_ locale]] _].
 set (G:=arm_ctxA F FB). set (sp:=ac_s1 F). set (o:=ZO_def z st). set (rep:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrStreamLawsAU.pending o q hn nb).
 set (frame:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferOutcomeAU.frame FB lo mid sv). assert (size:sp+Z.of_nat(cells_size frame)=ac_sp F) by (unfold sp,frame;rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferOutcomeAU.frame_size by exact len;exact(eq_sym top)).
 destruct (proj1 (MemInvAc_iff _ _ _ G _ _ _ _ _) closed) as (la & lb & er & inv).
 unfold C.mHP12,arm_regsSAU. eapply K.implMDA_mono.
 - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRuntimeHandleAU.insert_handle resv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseDepthA.depth rep G R d s m c la lb er 3 o q hn sp frame);
   first [exact site|exact fp|exact inv|exact di|exact prog0|exact df|exact size|exact ptr|exact hnok|exact kit|exact locale|exact reserve|exact f0|reflexivity|idtac].
   + exact (DriverAstrStreamInsertionAU.laws resv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseDepthA.depth (DriverAstrCloseSiteAU.fixed resv native) o q hn nb ptr).
   + change (sp<=ac_sp F-32);unfold sp,SAU_DS_FRAME in *;lia.
   + unfold sp,SAU_DS_FRAME in *;Z.div_mod_to_equations;lia.
   + change (ac_sp F-131072+49152+64<=sp);unfold sp,SAU_DS_FRAME in *;lia.
   + discriminate.
   + intros bs [H|H];discriminate.
   + unfold GzCloseM.GZCLOSE_TICKS_S,ARM_TICKS_MAX in *;lia.
 - intros [slot e] sx Rx ms (grow & ra & u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & fr' & fc' & mx & dk & cx & -> & good & ordinary & marked & pres & chosen & killed & ok & new_handle & valid & rest).
   assert (fk':dfkA FB mx).
   { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.SpillFrameAU.dfkA_presSA AI F FB);[eapply (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_fb_apartSA rep HP AI F FB R d s m c la lb er ctx inv))| |exact fk|exact pres].
     exact (proj1 (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ fake))). }
   assert (mf:mfSA 15 d e).
   { rewrite new_handle. eapply FilingModel.filed;[pose proof (vw_cur _ (di_wf _ di));lia|].
     replace (FilingModel.cursor d) with (snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteS.u8DA d)) by (unfold FilingModel.cursor,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteS.u8DA;destruct (d_fe d<=?d_pc d);reflexivity). exact killed. }
   assert (fp':fpA F Rx) by (change (fpA G Rx);eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFpZoneSAU.fpA_fpk_minvc;[exact site|exact closed|exact grow|exact fp]).
   change (dframeA F FB lo mid sv mx) in marked.
   pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.RealOutFrameAU.open_frame F FB sv mx (ex_intro _ lo (ex_intro _ mid marked))) as (hw' & j & v & first & out & last).
   cbn [fst snd]. rewrite (MState.ret_pc_even SAU12_RET_HPUT) by (vm_compute;intuition congruence).
   split;[exact grow|]. exists b0,fc',mx,hw'. split;[do 16 eexists;reflexivity|]. split;[exact good|]. split.
   + exists cx. exact (conj fp' (conj ordinary (conj (conj (ex_intro _ lo (ex_intro _ mid marked)) out) fk'))).
   + split;[eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_weaken;[exact pres|intros x H;right;exact H]|].
     exact (conj room (conj gz (conj (mf_transA 27 15 d0 d e budget mf ltac:(lia) ltac:(lia)) valid))).
Qed.
