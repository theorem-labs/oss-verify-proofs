(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateBackFillAU DriverAstrInflateBackFrameAU DriverAstrInflateBackLocalStateAU DriverAstrInflateBackStoreAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr Image Cells Bytes Step InitMem Frame RunConst Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA SAUSpFrame LayoutA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA ArmLocalKitSA ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_i2wStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateBackFrameAU DriverAstrInflateBackLocalStateAU DriverAstrInflateBackStoreAU DriverAstrInflateBackFillAU InflateBackCallsA.
Import ListNotations.
Local Open Scope Z_scope.
Module Back := DriverAstrInflateBackFrameAU.
Module LocalState := DriverAstrInflateBackLocalStateAU.
Module Fill := DriverAstrInflateBackFillAU.
Module Stores := DriverAstrInflateBackStoreAU.
Module Calls := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateBackCallsA.
Module LK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.
Module I := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2wStmt.
#[local] Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation wz := (Z_to_bv 64).
Definition prepared gap callback := I.fresh_zstreamA ++ [CB 32 gap;CB 48 callback].
Definition cleared gap callback := [CB 112 (repeat (Z_to_bv 8 0) 112);CB 32 gap;CB 48 callback].
Section Setup.
Context {rc:runConstT}.
Variables (F:actxA) (fb:Z) (sv:list word).
Hypotheses (ctx:actx_okA F) (top:ac_sp F=ac_s1 F+SAU_DS_FRAME)
 (block:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk fb (fb+1024)) (len:length sv=13%nat).
Variables (x1 x3 x4 x5 x6 x7 x8 x9 a1 a2 a3 a4 a5 a6 a7 x19 x20 x27 x28 x29 x30 x31 bits flag staged global:word) (n:Z) (FR:bvmap 5 word) (fc:bv 32).
Local Abbreviation at_step off := (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_dsl_step+off)).
Local Abbreviation st := (fb+544).
Local Abbreviation win_static := (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_win-2036)).
Local Abbreviation regs ra t0 t1 t2 r10 r11 r12 r13 r14 r15 r16 r17 r24 t3 t4 t5 t6 :=
 (mkR ra (wz (ac_s1 F)) x3 x4 t0 t1 t2 x8 x9 r10 r11 r12 r13 r14 r15 r16 r17 (wz fb) x19
  x20 bits flag (wz st) r24 win_static global x27 t3 t4 t5 t6).
Lemma stream R d s m c bytes window :
 Back.frame F fb R d s m c sv [CB 192 bytes] 0 -> 0<window<2^64 ->
 rw_cells psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_win [C8 (wz window)] ->
 evtF psegsAUS R (fun ms=> exists t0 t1 t2 r15 r16 r17 t3 t4 t5 t6 mx gap callback,
    ms=MS (regs (at_step 0x1450) t0 t1 t2 (wz st) bits (wz window) (wz I.A_ZLIB_VERSION_A) (wz 112) r15 r16 r17 (wz n) t3 t4 t5 t6)
      FR (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflateBackInit_) fc None mx (seg_rom psegsAUS) /\
    Back.frame F fb R d s mx c sv (prepared gap callback) 0 /\ rw_cells psegsAUS mx st I.fresh_zstreamA /\
    presFA AI (arm_ctxA F fb) (winArmSAU F fb) m mx /\
    munch [(ac_s1 F-2224,ac_s1 F);(st,fb+736)] m mx /\ wmono psegsAUS m mx)
  (MS (regs x1 x5 x6 x7 (wz n) a1 a2 a3 a4 a5 a6 a7 staged x28 x29 x30 x31) FR (at_step 0x13f4) fc None m (seg_rom psegsAUS)).
Proof.
 intros slot wp window_cell. pose proof slot as (fp & inv & _ & _ & body & _).
 pose proof fp as (_ & _ & image & _). pose proof (LK.arm_slot_numA fb block) as (fbimg & fbhi & _).
 pose proof ctx as (_ & floor & depth & ceiling & limit & _).
 unfold SAU_DS_FRAME in top. unfold ARM_STACK_A in depth.
 pose proof (@ATOP_lo rc) as atoplo. unfold ATOP_MIN in atoplo.
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ block) as (_ & _ & fbtop & _).
 destruct (LocalState.parts fb m bytes body) as (zstream & gap & callback).
 set (g:=firstn 32 (skipn 112 bytes)) in *. set (b:=skipn 144 bytes) in *.
 eapply Calls.zero_stream. eapply evtF_cut.
 { eapply (Fill.clear F fb ctx top block) with (stream:=true) (d:=d) (s:=s) (c:=c) (sv:=sv) (cl:=[CB 192 bytes]);eassumption. }
 intros ms (t0 & t1 & t2 & u1 & u2 & u3 & u4 & u5 & u6 & u7 & t3 & t4 & t5 & t6 & mx & -> & mu & wm & mi & zeros).
 rewrite MState.ret_pc_even by (vm_compute;intuition congruence).
 change (munch [(ac_s1 F-2224,ac_s1 F);(st,st+112)] m mx) in mu.
 assert (gap1:rw_cells psegsAUS mx (fb+656) [CB 32 g]) by (eapply rw_cells_transport;[exact gap|exact mu|exact wm|cbn [disjoint_from cells_size csize];intuition lia]).
 assert (callback1:rw_cells psegsAUS mx (fb+688) [CB 48 b]) by (eapply rw_cells_transport;[exact callback|exact mu|exact wm|cbn [disjoint_from cells_size csize];intuition lia]).
 assert (win:rw_cells psegsAUS mx OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_win [C8 (wz window)]) by (eapply rw_cells_transport;[exact window_cell|exact mu|exact wm|cbn [disjoint_from cells_size csize];intuition lia]).
 assert (full:rw_cells psegsAUS mx st (cleared g b)).
 { exact (LocalState.join fb mx [CB 112 (repeat (Z_to_bv 8 0) 112)] g [CB 48 b] eq_refl zeros gap1 callback1). }
 assert (local_mu:munch [(ac_s1 F-2224,ac_s1 F);(st,fb+736)] m mx).
 { eapply munch_weaken;[|exact mu]. intros a away;cbn [outside] in *;intuition lia. }
 destruct (Stores.local_call F fb sv ctx top block len R d s m mx c [CB 192 bytes] (cleared g b) 0 eq_refl eq_refl slot local_mu wm mi full) as [cleared_frame keep1].
 pose proof cleared_frame as (_ & inv1 & _). pose proof inv1 as (la & lbl & err & _ & _ & _ & _ & _ & _ & [(ha & (_ & ready) & _) _] & _).
 assert (zero_words:rw_cells psegsAUS mx st
   [CB 64 (repeat (Z_to_bv 8 0) 64);C8 (wz 0);C8 (wz 0);C8 (wz 0);CB 24 (repeat (Z_to_bv 8 0) 24)]).
 { eapply InitMem.rw_cells_recast;[exact zeros|repeat split;reflexivity|reflexivity|reflexivity]. }
 assert (shape:LK.slot_okA 544 112 68 14) by (vm_compute;intuition congruence).
 destruct (LK.arm_slot_rngA LR HP AI F fb R d s mx c 544 112 68 14 shape fp inv1) as [bodyfp _].
 eapply Calls.install_hooks with (window:=window);first [exact image|exact wp|exact mi|exact ready|exact win|exact zero_words|exact bodyfp|lia|idtac].
 intros mf hooks mono valid fresh.
 assert (gap2:rw_cells psegsAUS mf (fb+656) [CB 32 g]) by (eapply rw_cells_transport;[exact gap1|exact hooks|exact mono|cbn [disjoint_from cells_size csize];intuition lia]).
 assert (callback2:rw_cells psegsAUS mf (fb+688) [CB 48 b]) by (eapply rw_cells_transport;[exact callback1|exact hooks|exact mono|cbn [disjoint_from cells_size csize];intuition lia]).
 assert (full2:rw_cells psegsAUS mf st (prepared g b)) by (exact (LocalState.join fb mf I.fresh_zstreamA g [CB 48 b] eq_refl fresh gap2 callback2)).
 assert (local_hooks:munch [(st,fb+736)] mx mf) by (eapply munch_weaken;[|exact hooks];intros a away;cbn [outside] in *;intuition lia).
 destruct (LocalState.update_cells F fb ctx block R d s mx mf c sv (cleared g b) (prepared g b) 0 top len eq_refl eq_refl cleared_frame local_hooks mono valid full2) as [updated keep2].
 apply evtF_done. exists t0,t1,t2,u5,u6,u7,t3,t4,t5,t6,mf,g,b. split;[reflexivity|]. split;[exact updated|]. split;[exact fresh|].
 split;[eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_trans;[exact keep1|exact keep2]|].
 split;[|exact (wmono_trans _ _ _ _ wm mono)]. eapply munch_trans;[exact local_mu|].
 eapply munch_weaken;[|exact local_hooks]. intros a outside_;cbn [outside] in *;tauto.
Qed.
End Setup.
