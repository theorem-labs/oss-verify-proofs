(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrSerializerReleaseAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require KeepDefsSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrSerializationFrameAU.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_serU32AW.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem RunConst Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import ABase AImg AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMallocTail.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStateAU ShadowA DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Abbreviation mem := (word -> option byte).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzqLeaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SerializerGzipReturnAU SerializerGzipModelAU SerializerSetupAU.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk Arr FP RunConst Frame MState Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_vop_libA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpInv.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_ser_callS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_serfrSAU A_vnvA NoteKitA ASpKitFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require ser_gz_kind_SAU ser_gz_raw_SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZSerS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_serKeptA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMallocTail.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a CalleeI6a GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
Section Site.

  Context {rc : runConstT}.
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv  : mem -> (N -> option ablk3) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst -> Prop.
  Variable gz_whinv  : mem -> (N -> option ablk3) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst -> Prop.
  Variable librep    : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp        : option DslZlibS.zobj -> Z -> Prop.
  Variable AI        : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.

  Hypothesis LR_SLOTX : SAU_ser_callS.LR_SLOTX_lawSAU gz_defrep gz_infrep gz_rhinv gz_whinv librep.
  #[local] Abbreviation LIB := librep.
  Hypothesis LAWS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lib_lawsA LIB hp.
#[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Hypothesis FREL : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_release_a AHEAPa.
  Hypothesis RTMS : forall L RNG st LB m, AHEAPa L RNG st LB m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.rt_real_memset m.
  Hypothesis HSM : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 3.
  Hypothesis FFLAG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.FrameFlagA.fake_flag_a AI.
  Hypothesis HSM0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 0.

  Local Open Scope Z_scope.
  Hypothesis TAIL8 : AMallocTail.ablock_tail8 AI.

  Lemma ser_gz_siteSAU : SAU_ser_callS.ser_stmtSAU (DriverAstrSerializationFrameAU.with_string librep) hp AI K_GZ (SAU_ser_callS.ser_gz_streamfSAU ZSerS.ser_gzS).
  Proof.
    intros F K SPE RNG d st c i o n stream ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m0
      CTX FP (LA & LBL & errv & MO) DI PS0 S_ZERO HI NTH SF ESP EGP ETP RA A0 A1 A2 A3 FC.
    change (A_minvA.MemInvAo (DriverAstrSerializationFrameAU.with_string librep) hp AI F RNG d st m0 c LA LBL errv) in MO.
    apply (proj1 (DriverAstrSerializationFrameAU.opened librep _ _ F _ d st m0 c LA LBL errv)) in MO.
    destruct MO as [MO buffer].
    subst sp gp tp a0 a1 a2 a3. change K_GZ with 5 in *.
    eapply evtF_cut.
    { eapply SerializerSetupAU.dispatch with (kind:=5) (LA:=LA) (LBL:=LBL) (errv:=errv); first [eassumption|lia]. }
    intros ms (me & md & f & hdr & tag & b10 & b24 & err0 & ra' & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & -> & PRE & WMIN & SPS & LO & F64 & FB0 & FBE & RF & RQ & HDR & TAIL & SAV & NSAV & MP & TAG & ERR & B10 & B24 & KP0 & WM0 & LR & RT & RS & GS & _ & ZE & ME).
    pose proof PRE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ST & MI & _ & _ & _ & HA & _ & _ & _ & SZ & _).
    destruct (SerializerGzipModelAU.gz_semanticSAU gz_defrep gz_infrep gz_rhinv gz_whinv librep AI LR_SLOTX TAIL8 F K SPE RNG d st c i o n stream LA LBL f md CTX FP LR HA DI HI NTH SF MI GS ST SZ RT RS)
      as (mode & past & pos & skip & err & ma & id & k & str & sl & HB & NK & BLK & GFP & MOK & TC & EC & BPOS & LPOS & RR & RLO & RAPP & RIMG & INB & BSTR & SOK & SEQ).
    eapply evtF_cut.
    { eapply ser_gz_kind_SAU.ser_gz_kind_SAU with (L:=ac_L F) (st:=psa_m st) (LB:=A_minvA.LBa F LA LBL) (lo:=ac_lo F) (W:=ARM_STACK_A-160) (s:=stream)
        (mode:=mode) (past:=past) (pos:=pos) (skip:=skip) (err:=err) (msg0:=ma) (id:=id) (k:=k) (str:=str) (slack:=sl) (hdr:=hdr)
        (sav:=A_serfrSAU.ser_saves ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) (tag:=tag) (b10:=b10) (b24:=b24) (err0:=err0);
        first [eassumption | replace (ac_sp F + -160-32) with (ac_sp F-192) by lia; exact SOK]. }
    intros ms (r' & u0 & u1 & u2 & v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & z5 & z6 & z7 & z8 & z10 & z11 & u3 & u4 & u5 & u6 & mt & -> & PT & KP & WM & HDRt & TAILt & FLAGt & SAVt & MPT).
    set (S := ac_sp F + SAU_S_OFF) in *.
    set (wi := A_vnvA.vnv_entW (ac_L F) (ac_lo F) (ac_sp F+-160) ++ [(S,S+20)]) in *.
    set (wo := A_vnvA.vnv_entW (ac_L F) (ac_lo F) (ac_sp F) ++ [(S,S+20)]) in *.
    pose proof (A_serKeptA.ser_keep_munchA _ _ _ _ KP) as MU.
    assert (SUB : forall x, outside wo x -> outside wi x).
    { intros x. unfold wi,wo,A_vnvA.vnv_entW. cbn [app outside]. intros (os & oh & rest).
      split; [clear -os;lia|]. split; [|exact rest].
      clear -oh. rewrite !ShzArithA.shadow_of_div in *. Z.div_mod_to_equations;lia. }
    assert (KPT : A_serKeptA.ser_keepA (A_minvA.LBa F LA LBL) wo m0 mt).
    { eapply A_serKeptA.ser_keep_callA; [exact KP0|exact MU|apply (A_serKeptA.ser_keep_fkA _ _ _ _ KP)|exact SUB|auto]. }
    pose proof (wmono_trans _ _ _ _ WM0 WM) as WMT.
    destruct PT as (_ & _ & _ & _ & _ & _ & IMG & _ & ROOM & _ & _ & _ & STt & MIt & _ & _ & _ & HAt & _ & _ & TOP & SZt & _ & _ & SCt & RST & RI & _).
    assert (ZT : stk_shz0 psegsAUS mt (ac_sp F) ARM_STACK_A).
    { eapply (SerializerGzipReturnAU.gz_return_shadowSAU F K SPE CTX me mt); [exact ZE| |exact SZt].
      intros x O. rewrite (MU x (proj2 O)). exact (ME x O). }
    assert (R160 : rng RNG (ac_sp F-160) 160).
    { pose proof (ASpKitFSAU.spctx_s1SAU F K SPE CTX) as (SP & _).
      pose proof (ASpKitFSAU.al_top_speSAU F K SPE CTX). eapply rng_sub; [exact RST|lia|destruct SP; lia]. }
    eapply DriverAstrSerializerReleaseAU.gz_releaseSAU with (hdr:=hdr) (LA:=LA) (LBL:=LBL) (errv:=errv) (c:=c) (K:=K) (SPE:=SPE); eassumption.
  Qed.
End Site.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMallocTailI.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_serU32AW LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SerSlotxSAU_proof CoreCallsAU.
Lemma gzip {rc : runConstT} :
  SAU_ser_callS.ser_stmtSAU (DriverAstrSerializationFrameAU.with_string LibRepFullA.librepFullA) LibRepA.hpA AInstanceFSAU.AI_SA
        K_GZ (SAU_ser_callS.ser_gz_streamfSAU ZSerS.ser_gzS).
Proof.
  eapply ser_gz_siteSAU; first [apply SerSlotxSAU_proof.lr_slotx_lawSAU_ok
    |exact LibRepFullA.lib_lawsA_full |solve [CoreCallsAU.note_laws]
    |exact AMallocTailI.AI_SA_tail8].
Qed.
