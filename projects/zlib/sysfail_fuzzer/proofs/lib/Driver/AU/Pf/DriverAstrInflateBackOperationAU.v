(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateBackExitAU DriverAstrInflateBackFrameAU DriverAstrInflateBackHeadAU DriverAstrInflateBackInputMemoryAU DriverAstrInflateBackInvokeAU DriverAstrInflateBackSetupAU DriverAstrInflateBackStageAU DriverAstrOperationsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDeflateNewStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr Image Bytes Cells Frame RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU LayoutA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverOperationsA ASpPresSAU LibRepA A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateBackHeadAU DriverAstrInflateBackStageAU DriverAstrInflateBackFrameAU
 DriverAstrInflateBackExitAU DriverAstrInflateBackSetupAU InflateBackModelA DriverAstrInflateBackInputMemoryAU DriverAstrInflateBackInvokeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hsiteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DeflateNewStateA SA_A16_sites.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FlagModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA DState DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA ArmKitPA.
Import ListNotations.
Local Open Scope Z_scope.
Local Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
Local Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
Section Driver.
Context {rc:runConstT}.
Variable resv:list (Z*Z).
Theorem operation : DriverAstrOperationsAU.operation resv 24%N.
Proof.
 intros F fb R0 d0 s0 lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 t3 t4 t5 t6 fr fc m0
  ctx top block fp (c0 & inv0) len stack fake di0 (room & live) nb reserve -> -> frm cap gr kit.
 set (ch:=A_hsiteSA.choiceDA 8 d0).
 match goal with |- AU.D6A.ImplA.implMDA _ _ _ _ ?ms =>
   unfold AU.D6A.ImplA.implMDA;rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateBackModelA.reads resv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_io d0 s0);
   change (AU.D6A.ImplA.implMDA R0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateBackModelA.guarded resv (8+Z.of_N (fst ch)) (fst (FlagModel.flagD (snd ch))) (snd (FlagModel.flagD (snd ch)))) s0
    (DriverAstrInflateBackExitAU.result F fb sv R0 d0 m0) ms) end.
 destruct (DriverAstrInflateBackFrameAU.open_frame F fb R0 d0 s0 m0 c0 sv fp inv0 (ex_intro _ lo (ex_intro _ mid stack)) fake) as (body & body_len & slot0).
 apply AU.Sp.A_zallocA.implMDA_prefix. eapply DriverAstrInflateBackFrameAU.unpoison with (sv:=sv) (cl:=[CB 192 body]) (c:=c0);
  [exact ctx|exact top|exact block|exact len|reflexivity|exact slot0|].
 intros m1 slot1 p01 writes1.
 assert (models:snd ch=sd_pc d0 (U_u8.u8_pc c0) /\ 8+Z.of_N (fst ch)=Z.land (U_u8.u8_val c0 (to_bytes (d_prog d0))) 7+8).
 { eapply DriverAstrInflateBackHeadAU.window_model with (F:=F) (FB:=fb) (sv:=sv) (cl:=[CB 192 body]);first [exact slot1|exact len|reflexivity]. }
 destruct models as [next width].
 fold ch in next,width. rewrite next,width.
 set (d1:=sd_pc d0 (U_u8.u8_pc c0)).
 set (d2:=snd (FlagModel.flagD d1)).
 set (pre:=fst (FlagModel.flagD d1)).
 set (raw:=U_u8.u8_val c0 (to_bytes (d_prog d0))).
 eapply evtF_cut.
 { eapply DriverAstrInflateBackHeadAU.read_inputs with (sv:=sv) (cl:=[CB 192 body]) (c:=c0);
   [exact ctx|exact top|exact block|exact len|reflexivity|exact slot1|exact live]. }
 intros ms (link & v0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & m2 & -> & rb & pc & slot2 & p12).
 fold raw in rb. fold d1 d2 in slot2. fold raw d1 d2 pre.
 destruct (DriverAstrDeflateNewStateAU.advance d0 _ di0 pc) as (di1 & mf01);fold d1 in di1,mf01.
 pose proof (FlagModel.flagD_mf d1 (proj2 pc)) as mf12.
 pose proof (FlagModel.flagD_dinv d1 di1) as di2;fold d2 in mf12,di2.
 pose proof (mf_transA 0 0 _ _ _ mf01 mf12 ltac:(lia) ltac:(lia)) as mf02.
 assert (live2:0<zlength (d_prog d2)) by (rewrite (mf_progA _ _ _ mf02);exact live).
 assert (wb:8<=Z.land raw 7+8<=15) by (change 7 with (Z.ones 3);rewrite Z.land_ones by lia;pose proof (Z.mod_pos_bound raw 8 ltac:(lia));lia).
 pose proof slot2 as (_ & (_ & _ & _ & _ & _ & _ & _ & (input_ok & _ & _ & win_ok & _) & _) & _).
 apply evtF_done. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateBackModelA.guarded;rewrite input_ok,win_ok. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateBackModelA.stage,bindD at 1;eapply AU.D6A.ImplAKit.implMDA_bind.
 { eapply DriverAstrInflateBackStageAU.run with (sv:=sv) (cl:=[CB 192 body]) (raw:=raw);[exact ctx|exact top|exact block|exact len|reflexivity|exact slot2|exact di2|exact live2|exact rb]. }
 intros [bytes d3] s3 R3 ms3 (u & v & w & b1' & b2' & b3' & b4' & b5' & b6' & b7' & h & i & j & l & m3 & c3 & inp & win & -> & -> & grow &
  slot3 & form & range & di3 & bound & data & mem & ip & wp & ilow & itop & wlow & wtop & ci & cw & p23).
 assert (mf03:mfSA 0 d0 d3) by (rewrite form;apply SA_A16_sites.mf_stage16;[exact mf02|exact range]).
 pose proof slot3 as (_ & (la & lbl & er & open3) & _).
 apply AU.Sp.A_zallocA.implMDA_prefix;eapply evtF_cut.
 { eapply DriverAstrInflateBackSetupAU.stream with (sv:=sv) (c:=c3) (window:=win);[exact ctx|exact top|exact block|exact len|exact slot3|exact wp|exact cw]. }
 intros ms (x & y & z & a5' & a6' & a7' & h' & i' & j' & l' & m4 & g & b & -> & slot4 & fresh & p34 & writes & mono).
 pose proof (DriverAstrInflateBackInputMemoryAU.stores F fb LR R3 d3 s0 m3 c3 la lbl er m4 inp win bytes ctx top block open3 ip bound (conj ci (conj cw mem)) writes mono) as bindings.
 apply evtF_done;eapply DriverAstrInflateBackInvokeAU.run with (c:=c3) (input:=inp) (win:=win) (g:=g) (b:=b);
  first [exact ctx|exact top|exact block|exact len|exact reserve|exact slot4|exact di3|exact room|exact mf03|apply AU.AsanW.AFpZone.fpk_of_le;exact grow|
    exact frm|exact wb|exact ip|exact wp|exact bindings|exact bound|exact data|exact fresh|idtac].
 eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_trans;[exact p01|]. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_trans;[apply DriverAstrInflateBackExitAU.widen;exact p12|].
 eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_trans;[apply DriverAstrInflateBackExitAU.widen;exact p23|exact p34].
Qed.
End Driver.
