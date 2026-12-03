(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SerializerFrameContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame ArmStmtSAU SAUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SerializerSetupAU SerializerGzipReturnAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_serKeptA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_serfrSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_vnvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SerializerGzipReturnAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require SAUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_ser_callS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpKitFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SerializerStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SerializerGeometryAU.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU SerializerStateAU SerializerGeometryAU.
#[local] Abbreviation LIB := LibRepFullA.librepFullA.
#[local] Abbreviation HP := LibRepA.hpA.
#[local] Abbreviation AI := AInstanceFSAU.AI_SA.
#[local] Abbreviation Slot F := (ac_sp F+SAU_S_OFF).
#[local] Abbreviation LB F LA LBL := (A_minvA.LBa F LA LBL).
#[local] Abbreviation WW F := (SerializerGeometryAU.writes (ac_L F) (ac_sp F) (Slot F) (ac_lo F)).
#[local] Abbreviation WO F := (A_vnvA.vnv_entW (ac_L F) (ac_lo F) (ac_sp F)++[(Slot F,Slot F+20)]).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require StreamContextAU.
#[local] Abbreviation WD F := ((AddrAUS.d_ser_win,AddrAUS.d_ser_win+32768)::WO F).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciCellsStatSAU AciLocaleSAU AMalloc_iface ABase AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require StreamLocalsAU DescriptorLocalsAU ser_gz_kind_SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpPresSAU A_serU32A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
Module Ge:=SerializerGeometryAU.
Module St:=SerializerStateAU.
Module Loc:=StreamLocalsAU.
Local Notation win:=AddrAUS.d_ser_win.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require StreamOutputAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_irwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Stdio.
Section State.
Context {rc:runConstT}.
Variables (F:actxA)(K:spconstSAU)(SPE:Z)(R:footprint)(d:DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj)(st:PStateA)(c:VmCells.vmc)
 (LA LBL:list(AsanCtrl.aptr*Z*Z))(errv:word)(f:Z)(m0 start:mem)(hdr:word)(sav:list cell).
Let LB0:=LB F LA LBL. Let BL:=fb f::LB0. Let SPF:=ac_sp F. Let sp:=SPF + -160.
Let S:=Slot F. Let lo:=ac_lo F. Let W:=ARM_STACK_A-160.
Let frame:=St.frame AI (ac_L F) (psa_m st) LB0 R SPF f S lo W start hdr sav.
Hypothesis CTX:spctx_okSAU F K SPE. Hypothesis FP:fpA F R.
Hypothesis MO:A_minvA.MemInvAo LIB HP AI F R d st m0 c LA LBL errv.
Hypothesis KP0:A_serKeptA.ser_keepA LB0 (WD F) m0 start. Hypothesis WM0:wmono psegsAUS m0 start.
Lemma buffer acc m bs : frame acc m -> bytes_at psegsAUS start win (Stdio.to_bytes bs) -> 0<=Prelim.zlength bs<=32768 ->
 bytes_at psegsAUS m win (Stdio.to_bytes bs) /\ A_irwStmt.slice_okIA R m win 32768.
Proof.
 intros [PRE KP WM0' H T SV] BY BLEN. pose proof (wmono_trans _ _ _ _ WM0 WM0') as WM.
 pose proof MO as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & GS & _).
 pose proof (A_serKeptA.ser_keep_munchA _ _ _ _ KP) as MU.
 assert (KPT:A_serKeptA.ser_keepA LB0 (WD F) m0 m).
 { eapply A_serKeptA.ser_keep_callA;[exact KP0|exact MU|exact (A_serKeptA.ser_keep_fkA _ _ _ _ KP)| |auto].
   intros x O;apply (StreamContextAU.sub F K SPE CTX);exact(proj2 O). }
 split.
 - destruct BY as (L & U & B);split;[exact L|];split;[exact U|].
   intros i I. rewrite <- (B i I). unfold mrd. rewrite MU;[reflexivity|]. rewrite wa_unsigned by (unfold Stdio.to_bytes in *;rewrite length_map in *;unfold Prelim.zlength in *;lia).
   apply (StreamContextAU.sub F K SPE CTX). eapply (disjoint_outside _ win 32768);[eapply SerializerGzipReturnAU.ret_img;[exact CTX|lia|lia]|].
   unfold Stdio.to_bytes in I;rewrite length_map in I;unfold Prelim.zlength in BLEN;lia.
 - pose proof FP as (_ & _ & RI & RS & _). apply StreamOutputAU.dictionary_slice;[| |exact RI|exact RS].
   + eapply StreamOutputAU.table_dictionary. eapply (proj1 (SerializerGzipReturnAU.glob_ret (WD F) m0 m (A_serKeptA.ser_keep_munchA _ _ _ _ KPT) WM _ GS)).
     Unshelve. intros a n B E;apply SerializerGzipReturnAU.dict_lowsh with (K:=K)(SPE:=SPE);assumption.
   + exact (wr_at_transport _ _ _ _ _ (proj2 (proj2 GS)) WM).
Qed.
End State.

Section ReturnLocals.
Context {rc:runConstT}.
Variables (SPF f S lo W:Z).
Hypothesis GE:Ge.geom SPF f S lo W.
Let sp:=SPF + -160.
Local Ltac D := pose proof GE as G;unfold Ge.geom,ser_gz_kind_SAU.gz_geom_data in G;cbn [disjoint_from];unfold sp in *;repeat split;try exact I;lia.
Lemma returned df p b n m m' N : 0<N<=8352 -> Loc.live df f m p b 0 ->
 munch [(win,win+32768);(f+Loc.len_slot df,f+Loc.len_slot df+4);(sp-N,sp)] m m' -> wmono psegsAUS m m' ->
 rw_cells psegsAUS m' (f+Loc.len_slot df) [C4(wz n)] -> Loc.live df f m' p b n.
Proof.
 intros NN OLD MU WM LN. destruct df;cbn [Loc.len_slot] in *.
 - destruct OLD as [[LD LH] [[PD PH] [BD BH]]]. split;[split|split;split];first [exact LN|eapply rw_cells_transport;[eassumption|exact MU|exact WM|cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];D]].
 - destruct OLD as [[LD LH] _]. split;[split;[exact LN|]|exact I]. eapply rw_cells_transport;[exact LH|exact MU|exact WM|cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];D].
Qed.
End ReturnLocals.
