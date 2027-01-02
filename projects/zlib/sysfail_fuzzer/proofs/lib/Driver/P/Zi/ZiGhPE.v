(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateApi2 InflateIeq GzHeader.
Import -(notations) ZIface InflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS ZRepP ZRepLawsP RMalloc_ifaceP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZtHrepP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZtRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMap. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import ZiStmtDP ZiStmt2DP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require IS6P ZiRepP ZiLawsP ZiEndWalkPProof. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZiKillP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require Import ZiCopyWalkPLem.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require Import ZiApiKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require Import ZiGhP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import ZiStmt2DPE.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
 
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Open Scope Z_scope.
 
Local Ltac lia_nd := first [ (repeat match goal with H : _ \/ _ |- _ => clear H | H : ~ _ |- _ => clear H end); lia | lia ].

#[local] Abbreviation mem := (word -> option byte).

Section GhPE.
  Context {rc : runConstT}.

  Theorem zi_gh_P2_e : inflateGetHeader_stmtP_e ZiRepP.srep_inf ZtHrepP.hrep ZtHrepP.hfp.
  Proof using.
    unfold inflateGetHeader_stmtP_e.
    assert (RC0 : -2^31 <= Z_STREAM_ERROR < 2^31 /\ -2^31 <= Z_OK < 2^31) by (unfold Z_STREAM_ERROR, Z_OK; lia).
    intros until h. intros PRE HID0 EHA HPR HR HFP HBLK HAP.
    destruct PRE as (SR & HP & ERR & AUX & MI & ST & ATL & LOSP & SPAB & AB & SP16 & TP & RAE & FRM & PVz & PV8z & PVR & IBL).
    pose proof SR as SR0.
    destruct (srep_inf_openP_r _ _ _ _ _ _ SR) as (st' & S & W & h0 & (SQ & RQ) & SAt & ZS4 & SM & WRS & S8 & SLO & SHI & PV0 & PV8 & PVH & MR).
    destruct (ZiKillP.seq_core3 ist st' SQ) as (EMD & ESB & EWB).
    assert (EWR : is_wrap st' = is_wrap ist).
    { destruct SQ as (E & _). unfold InflateIeq.icoreq in E. injection E. intros. assumption. }
    pose proof SAt as (_ & _ & SC & _ & _ & RG & BLK & _ & APt & _).
    pose proof (IS6P.is6_wrap _ _ _ _ SC) as CWR. cbn [is_wrap iset_head] in CWR.
    assert (WRC : rw_cells psegsS m (S + 16) [C4 (Z_to_bv 64 (is_wrap st'))]) by (eapply ZiKillP.cell_rw_C4; [exact CWR| exact WRS| lia| lia]).
    rewrite EWR in WRC.
    pose proof (IS6P.is6_head _ _ _ _ SC) as CHD. cbn [is_head iset_head] in CHD.
    assert (HDC : rw_cells psegsS m (S + 56) [C8 (Z_to_bv 64 h0)]) by (eapply ZiKillP.cell_rw_C8; [exact CHD| exact WRS| lia| lia]).
    pose proof HR as (HI0 & (hs & Ehs & GC) & _).
    assert (Ehh : hs = hp) by congruence. subst hs.
    pose proof GC as (G0 & G8 & GH & ex & nm & cm & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & DNC & _).
     
    pose proof BLK as (GS & _). rewrite ESB in GS.
    destruct (hdr_apartP L HA pv ist hid hp h S EHA HFP GS) as (HSAP & HPAP).
    apply ZiEndWalkPProof.zs4_cells_split in ZS4. destruct ZS4 as (ZST & ZZA & ZZF & ZOP).
    apply ZiEndWalkPProof.strm_mode_split in SM. destruct SM as (ISTRM & IMODE).
    pose proof (@ATOP_lo rc) as AL. unfold HEAD, SYNC in MR.
    apply c4_split1P in WRC.
    pose proof (munch_refl [(S + 56, S + 64); (hp + 72, hp + 76)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
    assert (ERRh : hide (rw_cells psegsS m RERRNO [C4 errv])) by exact ERR. clear ERR.
     
    zstep. zstep. zstep. bf B0.
     
    zstep. zstep. bf B1. zstep. zstep. bf B2. zstep. zstep. bf B3.
     
    zstep. zstep. bt B4.
     
    zstep. rewrite (Stdio_pure.sx32_small (is_mode ist)) by lia.
    zstep. zstep. zstep. zstep. zstep.
    rewrite (ZiEndWalkPProof.swrap_mode_e (is_mode ist)) by lia. rewrite (ZiEndWalkPProof.mode_ltu_e (is_mode ist)) by lia. bf B5.
     
    zstep. zstep. zstep.
    rewrite !land2_zx8, land2_b2z.
    assert (CK : Inflate.inflateStateCheck ist = false).
    { unfold Inflate.inflateStateCheck. apply orb_false_iff. unfold HEAD, SYNC. split; apply Z.ltb_ge; lia. }
    unfold InflateApi2.inflateGetHeader_m. rewrite CK, land2_b2z.
    destruct (Z.testbit (is_wrap ist) 1) eqn:TB; cbn [Z.b2z Z.mul Z.eqb].
    - bf B6.
       
      clear ZST ZZA ZZF ZOP ISTRM IMODE WRC.
      zstep. zstep. zstep. zstep. apply evt_done. change (2 =? 0) with false. cbv beta iota.
      split; [exact (proj2 RC0)|].
      unfold ZI_STACK_P in LOSP. unfold hide in ERRh.
      destruct (gh_store_post st LB L HA m m1 (bv_unsigned sp) ab pv z ist st' hid hp h S W h0 errv HP MU WM ERRh AUX
                  ltac:(clear - ATL LOSP; lia) SPAB SQ RQ SAt IBL HID0 EHA HPR HR HFP HBLK HAP HDC DNC)
        as (HP1 & ERR1 & AUX1 & RP1 & SR1 & HR1).
      unfold zi_pure_postP_e. do 16 eexists.
      split; [reflexivity|]. split; [exact FRM|]. split; [exact HP1|]. split; [exact ERR1|]. split; [exact AUX1|].
      split; [exact MI|]. split; [exact ST|]. split; [exact RP1|]. split; [exact SR1| exact HR1].
    - bt B6.
       
      zstep. apply evt_done. cbv beta iota. split; [exact (proj1 RC0)|].
      unfold zi_pure_postP_e. do 16 eexists.
      split; [reflexivity|]. split; [exact FRM|]. split; [exact HP|]. split; [exact ERRh|]. split; [exact AUX|].
      split; [exact MI|]. split; [exact ST|]. split; [apply rpres_refl|]. split; [exact SR0| exact HR].
  Qed.
End GhPE.
