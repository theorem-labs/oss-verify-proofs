(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep ZHooksD DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib PA_zsite.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import dsl_zalloc_spec_r2 zalloc_siteA_r2 zinl_grantO_r2 LibRepGrant_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import zinl_close2O_r2.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Theorem zinl_close2O_r2_proof {rc : runConstT} : @zinl_close2O_r2_stmt rc.
Proof.
  unfold zinl_close2O_r2_stmt.
  intros librep hp LR_FRAME F d d2 st st1 m m1 m2 W c c2 LA LBL errv1 p A n sp AOK IB1 IB2 IB3 G SPS N0 GZ
         MU WM WG MI2 ST2 V2 REL2 WF2 EAR EHV EA EH ET EB EP EC ES EN EST.
  destruct G as (ZC & EV & BR & LOK & V1 & REL1 & WF1 & CH1 & SCR1 & HP1 & CB1 & LR1 & ZR1).
  subst errv1.
  pose proof ZC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SYS1 & SB1 & _).
  assert (SPS1 : sp <= ac_sp F).
  { unfold SU_DS_FRAME in SPS. lia. }
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_zsite.minvc_close_growP_NL hp F d d2 st st1 m m1 m2 W c c2 LA LBL p A n sp
                AOK IB1 IB2 IB3 ZC SPS1 CH1 SCR1 HP1 CB1 BR N0 SYS1 SB1 GZ MU WM WG MI2 ST2 V2 REL2 WF2 EAR EHV
                EA EH ET EB EP EC ES EN EST) as NL.
  apply MemInvSUc_NL.
  exists ((p, A, 16 + n) :: LA), LBL.
  split; [exact NL|].
  clear NL.
   
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC).
  pose proof ATOP_lo as AL.
  pose proof ATOP_hi as AH.
  unfold SU_TR_FRAME, ARM_STACK_SU, SU_V_OFF, SU_DS_FRAME in *.
  pose proof BR as (BA1 & BA2 & BA3 & BA4 & BA5).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP1
                ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
  rewrite (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_zsite.zgrant_fields d p (16 + n))) in CH1.
  cbn [arena_chain] in CH1.
  destruct CH1 as (_ & _ & _ & AP & TR & next & HC & CH1').
  assert (ABO : arena_blocks_of d LA).
  { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.arena_chain_blocks_of. exact CH1'. }
  exists p, A, (16 + n), LA, d.
  split; [reflexivity|].
  split; [exact EA|].
  split; [exact EH|].
  split; [exact ET|].
  split; [exact EB|].
  unfold pws. rewrite EHV. fold (pws c).
  apply (LR_FRAME m1 m2 d (pws c) LA LBL LR1); [| exact ABO].
  intros a Ha. apply MU. unfold PLIB_W_LO, PLIB_W_HI in Ha.
  assert (R : 0 <= a < 2^64 /\ ((exists b0, In b0 (LA ++ LBL) /\ blk_addr b0 <= a < blk_addr b0 + blk_size b0)
                                \/ AddrUS.d_fa_n <= a < AddrUS.d_environ)).
  { destruct Ha as [(b0 & Hb & Hr)|[(b0 & Hb & Hr)|Ha]].
    - assert (HbL : In b0 (ac_lb F ++ ((p, A, 16 + n) :: LA) ++ LBL)).
      { apply in_or_app; right. apply in_or_app; right. exact Hb. }
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP1 HbL) as (Q1 & _ & _ & Q4 & _).
      split; [lia|]. left. exists b0. split; [apply in_or_app; right; exact Hb| exact Hr].
    - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.In_lib_arena in Hb.
      assert (HbL : In b0 (ac_lb F ++ ((p, A, 16 + n) :: LA) ++ LBL)).
      { apply in_or_app; right. apply in_or_app; left. right. exact Hb. }
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP1 HbL) as (Q1 & _ & _ & Q4 & _).
      split; [lia|]. left. exists b0. split; [apply in_or_app; left; exact Hb| exact Hr].
    - split; [lia|]. right. exact Ha. }
  destruct R as [Ra R]. rewrite wa_unsigned by lia.
  destruct R as [(b0 & Hb & Hr)|R].
  - assert (HbL : In b0 (ac_lb F ++ ((p, A, 16 + n) :: LA) ++ LBL)).
    { apply in_or_app; right. apply in_app_or in Hb.
      destruct Hb as [Hb|Hb]; [apply in_or_app; left; right; exact Hb| apply in_or_app; right; exact Hb]. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP1 HbL) as (Q1 & _ & _ & Q4 & _).
    assert (NE : blk_id (p, A, 16 + n) <> blk_id b0).
    { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP1) as ND. intros E.
      rewrite map_app in ND. cbn [map app] in ND. apply List.NoDup_app_remove_l in ND.
      inversion ND as [|x l NI ND']; subst.
      apply NI. rewrite E. apply in_map. exact Hb. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP1
                  ltac:(apply in_or_app; right; apply in_or_app; left; left; reflexivity) HbL NE) as DJ.
    cbn in DJ.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_zsite.wgrow_outside; [exact WG| lia| lia| lia].
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_zsite.wgrow_outside; [exact WG| lia| lia| lia].
Qed.
