(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrSerializerReleaseAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require KeepDefsSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrSerializationFrameAU.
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
Section Finish.
Context {rc:runConstT}.
Lemma release F K SPE RNG d st c LA LBL errv m0 md mt f stream (hdr : word)
    (x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
    (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y21 y22 y23 y24 y26 y27 y28 y29 y30 y31 : word)
    (FR : bvmap 5 word) (fc : bv 32) :
  KeepDefsSAU.astr_okSAU m0 -> SAUSpInv.spctx_okSAU F K SPE -> A_minvA.MemInvAo LIB HP AI F RNG d st m0 c LA LBL errv ->
  A_serKeptA.ser_keepA (LB F LA LBL) (WD F) m0 md -> wmono psegsAUS m0 md ->
  stk_shz0 psegsAUS md (ac_sp F) ARM_STACK_A -> SerializerGzipReturnAU.dictionary_storage md ->
  MemRel.mapped md (shadow_of f) 64 -> frm0 fc -> f mod 64=0 -> rng RNG f 512 -> rng RNG (shadow_of f) 64 ->
  SerializerStateAU.frame AI (ac_L F) (psa_m st) (LB F LA LBL) RNG (ac_sp F) f (Slot F) (ac_lo F) (ARM_STACK_A-160)
    md hdr (A_serfrSAU.ser_saves x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) stream mt ->
  evtF psegsAUS RNG (SAU_ser_callS.ser_postSAU (DriverAstrSerializationFrameAU.with_string LIB) HP AI F RNG m0 stream d st x1 (wz (ac_sp F)) x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
    (MS (mkR y1 (wz (ac_sp F + -160)) x3 x4 y5 y6 y7 (wz (ac_sp F)) (wz (ac_sp F + -160)) y10 y11 y12 y13 y14 y15 y16 y17 (wz (shadow_of f)) (wz f) (wz 0) y21 y22 y23 y24 (wz f) y26 y27 y28 y29 y30 y31) FR (wz A_serfrSAU.A_SER_TAIL) fc None mt (seg_rom psegsAUS)).
Proof.
  intros buffer CTX MO KP0 WM0 Z0 BUF MP FC F64 RF RQ [PT KP WM HDR TAIL SAV].
  destruct PT as (_ & _ & _ & _ & _ & _ & IMG & _ & ROOM & _ & _ & _ & STt & MIt & _ & _ & _ & HAt & _ & _ & TOP & SZt & _ & _ & SCt & RST & RI & _).
  pose proof (A_serKeptA.ser_keep_munchA _ _ _ _ KP) as MU.
  assert (SUB : forall x, outside (WO F) x -> outside (WW F) x).
  { intros x. unfold SerializerGeometryAU.writes,SerializerGeometryAU.child,A_vnvA.vnv_entW. cbn [app outside]. intros (os & oh & rest).
    split; [clear -os ROOM;unfold ARM_STACK_A in *;lia|]. split; [clear -os;lia|]. split; [|exact rest].
    clear -oh. rewrite !ShzArithA.shadow_of_div in *. Z.div_mod_to_equations;lia. }
  assert (KPT : A_serKeptA.ser_keepA (LB F LA LBL) (WD F) m0 mt).
  { eapply A_serKeptA.ser_keep_callA; [exact KP0|exact MU|apply (A_serKeptA.ser_keep_fkA _ _ _ _ KP)|intros x O;apply SUB;exact(proj2 O)|auto]. }
  pose proof (wmono_trans _ _ _ _ WM0 WM) as WMT.
  assert (ZT : stk_shz0 psegsAUS mt (ac_sp F) ARM_STACK_A).
  { eapply (SerializerGzipReturnAU.gz_return_shadowSAU F K SPE CTX md mt);[exact Z0| |exact SZt].
    exact MU. }
  assert (R160 : rng RNG (ac_sp F-160) 160).
  { pose proof (ASpKitFSAU.spctx_s1SAU F K SPE CTX) as (SP & _).
    pose proof (ASpKitFSAU.al_top_speSAU F K SPE CTX). eapply rng_sub; [exact RST|unfold ARM_STACK_A in ROOM;lia|destruct SP;lia]. }
  assert (QHI : AddrAUS.img_hi<=shadow_of f).
  { pose proof HDR as [_ [F0 _]]. rewrite ShzArithA.shadow_of_div. unfold SHB;change AddrAUS.img_hi with 7831552;Z.div_mod_to_equations;lia. }
  assert (MAP : MemRel.mapped mt (shadow_of f) 64).
  { intros x X. specialize (MP x X). pose proof (WM x) as WR. rewrite !ref_wview_overlay in WR by lia. exact (WR MP). }
  assert (BUFT : SerializerGzipReturnAU.dictionary_storage mt).
  { destruct BUF as [bs B];exists bs. eapply A_serKeptA.ser_keep_cellsA;[exact B|exact KP|].
    intros x X. left;apply SUB. eapply (disjoint_outside _ AddrAUS.d_ser_win 32768 x);[eapply SerializerGzipReturnAU.ret_img;[exact CTX|lia|lia]|exact X]. }
  eapply DriverAstrSerializerReleaseAU.release_dictionary with (hdr:=hdr)(LA:=LA)(LBL:=LBL)(errv:=errv)(c:=c)(K:=K)(SPE:=SPE);
    first [eassumption|exact LibRepFullA.lib_lawsA_full|solve [CoreCallsAU.note_laws]].
Qed.
End Finish.
