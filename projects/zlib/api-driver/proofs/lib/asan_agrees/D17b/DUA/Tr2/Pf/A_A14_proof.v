(*                      (            ;    ,     ;        RA-1 / RA-2): THE PROOF OF ROW A_A14 (ASan arm 14, dsl.c OP_INF_NEW,
   inlined in target_run of the r2 ASan pin         ). Module OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf.A_A14_proof.
   Statement:                 EDITION 2 (        , placed in       as          ): A_A14_stmt := ArmBudAS.arm_stmtAxTSB ..
   (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA) LibRepA.hpA .. 14. Theorem A_A14_body is
   that statement's body, word for word; Theorem A_A14_proof : Seg.A_A14.A_A14_stmt closes the row.
   Route (the 11-15         D17b/DUA/Sp/A14_infnewA.v infnew14_A, replay-free,           's relabel e12): the core
   [infnew14_A] (ArmStmtAS.arm_stmtAxTS at k = 14) splits arm_actA (A_tr_closeA.implMDA_bindDA) at the three ends of my
   r2 walk Sp/A14_infnewA.infnew14_walkA (continuation form) and closes them:
   - the SKIP tail target_run+0x2ba0 (the live cap is exceeded): A_tr_skipA.arm_skipQA / arm_skipQ_closeA (         );
   - rc 0 at target_run+0x2adc (s4 = 14, s8 = the stream): A_tr_closeA e3's arm_selfQ8A, then         's
     A14_accA.accA_rc0 and arm_cnt0_evtA (          's route       );
   - rc 1 back from note_msg at target_run+0x38cc (s3 = 14): A_tr_closeA e4's arm_selfQ3A, then A14_accA.accA_rc1 and
     arm_cnt1_evtA.
   Then [A_A14_body] lifts the core by ArmBudAS.arm_stmtAxTSB_of0 with BK14 / BKK14 (   ).
   SECTION FORM (RULING RA-2): LAWS : AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA (its fields give the walk's GS_ACI and
   ACI_ laws); the representation laws are the placed instance's (LibRepFullA.rep_lawsA_full; A_hputLP.PEND_INTRO_A_ok), not
   hypotheses; the remaining Section hypotheses: the op equation Z14 (ZArmsGen.op_inf_new: op 14 is not among r2's
   changed ops), HCI (A_hookStmt.hook_ciA), MSETF (CalleeF6a.asan_memset_run6aF), the sites HPUT / NSITE_P / NSITE_Q /
   NMSG_H and the two init calls IW1 / IW2 (published site statements), VERS (the version string's byte and shadow, as
   A_wisiteA's), and BK14 / BKK14. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZRepA ZtRepA LibRepFullA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA A_hookStmt A_i2wStmt A_i1wStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CalleeF6a ImplA ImplAKit FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZHooksD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen DslRunD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA ArmKit25A LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_hputLS A_hputLP A_nsiteS A_notemsgS RelroLawsA ATopKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A8_tailA ASpKit A38_kitA A_tr_tailA A_tr_closeA A_tr_skipA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A14_accA A14_segA A14_tlA A14_infnewA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites Require AsanLawsA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ArmStmtAS ArmBudA2 ArmBudAS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require A_A14.   (* the row's statement, edition 2 (RA-1) *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
Local Notation wz z := (Z_to_bv 64 z).
Local Notation rng_sub := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub.
Local Notation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA.

(** FROM       's A3_defnewA r1 l.125-129 (11-15 A14_infnewA's [ret_pc_acc1_14A], word for word): the rc 1 accounting
    piece's address is even: note_msg returns to it as it stands *)
Lemma ret_pc_acc1_14A : ret_pc (wz A14_accA.A_ACC1_14) = wz A14_accA.A_ACC1_14.
Proof.
  apply ret_pc_even; unfold A14_accA.A_ACC1_14; vm_compute;
    first [reflexivity | (split; [intros HH; discriminate HH| reflexivity])].
Qed.

Section A14Top.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable exit_kitA : mem -> Prop.
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation SD := ZdRepA.srep_defA.
  #[local] Abbreviation SI := ZiRepA.srep_infA.
  #[local] Abbreviation TR := ZtRepA.trepA.
  #[local] Abbreviation TF := ZtRepA.tfpA.
  #[local] Abbreviation LIB := (LibRepA.librepA SD SI TR TF).
  #[local] Abbreviation hp := LibRepA.hpA.
  #[local] Abbreviation LR_FRAMEc := A8_tailA.lr_frame_full.
  #[local] Abbreviation LR_VM := A8_tailA.lr_vm_full.
  #[local] Abbreviation ZKD := (zkillD_def (amallocD RESV) afreeD).
  #[local] Abbreviation ZKI := (zkillD_inf (amallocD RESV) afreeD).
  #[local] Abbreviation LQA := (ATopKitA.librepQA SD SI TR TF).

  (** the arm family has op_inf_new at index 14 (r2 did not change op 14:               OP EQUATION) *)
  Hypothesis Z14 : zstepD 14%N = ZArmsGen.op_inf_new (amallocD RESV) afreeD psa_so set_so_psa.
  (** RA-2: the ASan Section-variable laws, one bundle *)
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  (** the hooks' client ranges and the inlined dsl_zalloc's memset *)
  Hypothesis HCI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_ciA CI.
  Hypothesis MSETF : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.asan_memset_run6aF.
  (** the sites and calls the tail cites (A14_tlA's Section hypotheses, word for word) *)
  Hypothesis HPUT : A_hputLS.hput_siteLA_stmt SD SI TR TF hp AI glob_shzA ZKD ZKI.
  Hypothesis NSITE_P : forall o pv n nb,
    A_nsiteS.note_siteA_stmt (A_hputLS.librepPendA SD SI TR TF o pv n nb) hp AI glob_shzA.
  Hypothesis NSITE_Q : forall HA q, A_nsiteS.note_siteA_stmt (LQA HA q) hp AI glob_shzA.
  Hypothesis NMSG_H : forall HA,
    A_notemsgS.note_msg_siteAo_stmt (librepAH SD SI TR TF HA) hp AI glob_shzA.
  Hypothesis IW1 : A_i1wStmt.inflateInit_stmtA AI RESV.
  Hypothesis IW2 : A_i2wStmt.inflateInit2_stmtA AI RESV.
  (** the version string's first byte and its shadow (A14_tlA's and A_wisiteA's VERS) *)
  Hypothesis VERS : forall m, mem_inv psegs m -> glob_shzA m ->
    bytes_at psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_i2wStmt.A_ZLIB_VERSION_A [Z_to_bv 8 49]
    /\ exists vk, u8ro psegs m (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_i2wStmt.A_ZLIB_VERSION_A) [Z_to_bv 8 vk]
                  /\ addr_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_i2wStmt.A_ZLIB_VERSION_A vk /\ 0 <= vk < 256.

  (** THE CORE:       's ArmStmtAS.arm_stmtAxTS at k = 14 (11-15 A14_infnewA.infnew14_A's statement) *)
  Theorem infnew14_A :
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtAS.arm_stmtAxTS RESV zstepD zkill_def zkill_inf zser_def zser_inf
      LIB hp AI glob_shzA exit_kitA 14%N.
  Proof.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtAS.arm_stmtAxTS.
    intros F RNG d s T X hv sn st h2 fsv ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6 FR fc m
           AOK ESP FP [c MC] FSV AF AK DI ROOM BOK BLE BSK NB0 ARS -> -> -> FRM XKm SMF2 TRm S0B.
    (* the laws: LAWS's fields (RA-2), the placed instance's representation laws *)
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.al_gs_frame _ _ LAWS) as GS_ACI.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.al_aci_file _ _ LAWS) as ACI_FILE.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.al_aci_buf _ _ LAWS) as ACI_BUF.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.al_aci_rseg _ _ LAWS) as ACI_RSEG.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.al_aci_bufh _ _ LAWS) as ACI_BUFH.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.al_aci_dslc _ _ LAWS) as ACI_DSLC.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.al_aci_errno _ _ LAWS) as ACI_ERRNO.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.al_aci_gotstd _ _ LAWS) as ACI_GOTSTD.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.al_aci_stdc _ _ LAWS) as ACI_STDC.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.al_aci_auxv _ _ LAWS) as ACI_AUXV.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.al_aci_ssp _ _ LAWS) as ACI_SSP.
    pose proof LibRepFullA.rep_lawsA_full as (SDF & SIF & _ & _ & TRF & TFP & TAR & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputLP.PEND_INTRO_A_ok SD SI TR TF LibRepFullA.rep_lawsA_full)
      as PI.
    (* ==== the split: the walk to one of its three ends, then the closes ==== *)
    unfold arm_actA.
    eapply (A_tr_closeA.implMDA_bindDA RNG _ _ d s
              (fun p s' RNG' ms' =>
                 A_tr_skipA.arm_skipQA LIB hp AI glob_shzA F RNG 14%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0
                   p s' RNG' ms'
                 \/ A_tr_closeA.arm_selfQ8A LIB hp AI glob_shzA F RNG 14%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0
                      A14_accA.A_ACC0 0 p s' RNG' ms'
                 \/ A_tr_closeA.arm_selfQ3A LIB hp AI glob_shzA F RNG 14%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0
                      A14_accA.A_ACC1_14 1 p s' RNG' ms')).
    2: { intros a d' s' RNG' ms' HQ. cbv beta in HQ.
         pose proof AOK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RVc & _).
         destruct (A38_kitA.layout38A F AOK ESP) as (S1Rc & _ & VLOc). unfold VSIZE in VLOc.
         unfold ARM_STACK_A in S1Rc.
         pose proof (@ATOP_lo rc) as ALc.
         destruct HQ as [HQ|[HQ|HQ]].
         - (* the SKIP tail *)
           exact (A_tr_skipA.arm_skipQ_closeA LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF
                    F RNG 14%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0 AOK ESP eq_refl BOK BLE BSK
                    a d' s' RNG' ms' HQ).
         - (* rc 0: the accounting piece at + 0x2adc (A14_accA.accA_rc0), then the rc 0 counter *)
           unfold A_tr_closeA.arm_selfQ8A in HQ. cbn [fst snd] in HQ.
           destruct HQ as (Xe & hve & h2e & me & ra' & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7'
                           & s2' & s3' & s5' & s8' & t3' & t4' & t5' & t6' & FRe & fce & -> & -> & E).
           destruct E as (FPK & RV6 & RS1 & MIe & AFe & AKe & PRe & DIe & AFRe & FCe).
           destruct MIe as [ce MCe].
           destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG' d' s' me ce) MCe) as (LAe & LBLe & errve & MOe).
           pose proof (ASpKit.minv_wfcA LIB hp AI glob_shzA F RNG' d' s' me ce LAe LBLe errve AOK MOe) as WFC.
           pose proof MOe as (Ve & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MIm & _).
           unfold DslRunD.accountD. apply A_tr_closeA.implMDA_modifyA.
           unfold A_tr_closeA.arm_regs8A.
           eapply (A14_accA.accA_rc0 FRe fce (ac_s1 F) (V_A F) _ RNG' me ce (Z.of_N 14)
                     (A_tr_tailA.acct_digestA (mv_digest ce) (Z.of_N 14) 0));
             [ lia | exact (A_tr_closeA.acct_digest_rc0A (mv_digest ce) (Z.of_N 14)) | exact WFC | exact Ve | exact MIm
             | exact RVc | exact RV6 | ].
           intros m' y10 y11 V' MI' MU' WM'.
           eapply (A_tr_closeA.arm_cnt0_evtA LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF
                     F RNG RNG' 14%N d d' s' ce T Xe hve sn st h2e fsv m me m');
             [ exact AOK | exact ESP | exact FPK | exact RV6 | exact RS1 | exact MCe | exact AFe | exact AKe
             | exact PRe | exact DIe | exact AFRe | reflexivity | exact BOK | exact BLE | exact BSK | exact FCe
             | exact MU' | exact WM' | exact MI' | exact V' ].
         - (* rc 1: the accounting piece at + 0x38cc (A14_accA.accA_rc1), then the rc 1 counter *)
           unfold A_tr_closeA.arm_selfQ3A in HQ. cbn [fst snd] in HQ.
           destruct HQ as (Xe & hve & h2e & me & ra' & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7'
                           & s2' & s4' & s5' & s8' & t3' & t4' & t5' & t6' & FRe & fce & -> & -> & E).
           destruct E as (FPK & RV6 & RS1 & MIe & AFe & AKe & PRe & DIe & AFRe & FCe).
           destruct MIe as [ce MCe].
           destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG' d' s' me ce) MCe) as (LAe & LBLe & errve & MOe).
           pose proof (ASpKit.minv_wfcA LIB hp AI glob_shzA F RNG' d' s' me ce LAe LBLe errve AOK MOe) as WFC.
           pose proof MOe as (Ve & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MIm & _).
           destruct (A_tr_closeA.aframe_tail_slotsA _ _ _ _ _ _ _ _ _ AFe) as (_ & _ & _ & SL528).
           unfold DslRunD.accountD. apply A_tr_closeA.implMDA_modifyA.
           unfold A_tr_closeA.arm_regs8A.
           rewrite <- ret_pc_acc1_14A.
           eapply (A14_accA.accA_rc1 FRe fce (ac_s1 F) (V_A F) _ RNG' me ce (Z.of_N 14)
                     (A_tr_tailA.acct_digestA (mv_digest ce) (Z.of_N 14) 1));
             [ lia | exact (A_tr_closeA.acct_digest_rc1A (mv_digest ce) (Z.of_N 14)) | exact WFC | exact Ve | exact MIm
             | exact RVc | exact RV6
             | clear - S1Rc ALc; lia | clear - S1Rc; lia | left; unfold VSIZE; clear - VLOc S1Rc; lia
             | exact SL528
             | eapply rng_sub; [exact RS1| lia| unfold A_TRF_SIZE; lia]
             | ].
           intros m' y10 V' MI' MU' WM'.
           eapply (A_tr_closeA.arm_cnt1_evtA LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF
                     F RNG RNG' 14%N d d' s' ce T Xe hve sn st h2e fsv m me m');
             [ exact AOK | exact ESP | exact FPK | exact RV6 | exact RS1 | exact MCe | exact AFe | exact AKe
             | exact PRe | exact DIe | exact AFRe | reflexivity | exact BOK | exact BLE | exact BSK | exact FCe
             | exact MU' | exact WM' | exact MI' | exact V' ]. }
    (* ==== the walk (Sp/A14_infnewA, continuation form) to its three ends ==== *)
    change (dtD_step (zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf) 14%N d) with (zstepD 14%N d).
    rewrite Z14.
    eapply (A14_infnewA.infnew14_walkA RESV AI glob_shzA).
    all: first [ exact GS_ACI | exact ACI_DSLC | exact ACI_ERRNO | exact ACI_GOTSTD | exact ACI_STDC | exact ACI_AUXV
               | exact ACI_FILE | exact ACI_BUF | exact ACI_SSP | exact ACI_BUFH | exact ACI_RSEG | exact HCI | exact MSETF
               | exact HPUT | exact NSITE_P | exact NSITE_Q | exact NMSG_H | exact TFP | exact TAR | exact PI | exact SDF
               | exact SIF | exact TRF | exact IW1 | exact IW2 | exact VERS
               | exact AOK | exact ESP | exact FP | exact MC | exact FSV | exact AF | exact AK | exact DI | exact ROOM
               | exact NB0 | exact ARS | exact FRM | exact TRm | exact S0B | idtac ].
    - (* KSKIP *)
      intros RNGe de se me FRe fce y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y21 y24 y28 y29 y30 y31 ER.
      cbv beta. left.
      eapply (A_tr_skipA.arm_skipQ_introA LIB hp AI glob_shzA F RNG RNGe 14%N d de se T X hv sn st h2 fsv m me);
        exact ER.
    - (* KOK *)
      intros RNGe de se me FRe fce y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y21 y24 y28 y29 y30 y31 ER.
      cbv beta. right; left.
      eapply (A_tr_closeA.arm_selfQ8_introA LIB hp AI glob_shzA F RNG RNGe 14%N A14_accA.A_ACC0 0 d de se T X hv sn
                st h2 fsv m me); exact ER.
    - (* KERR *)
      intros RNGe de se me FRe fce y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y20 y21 y24 y28 y29 y30 y31 ER.
      cbv beta. right; right.
      change (ret_pc (wz A14_segA.A14_RET_MSG)) with (ret_pc (wz A14_accA.A_ACC1_14)). rewrite ret_pc_acc1_14A.
      eapply (A_tr_closeA.arm_selfQ3_introA LIB hp AI glob_shzA F RNG RNGe 14%N A14_accA.A_ACC1_14 1 d de se T X hv
                sn st h2 fsv m me); exact ER.
  Qed.

  (** the budget lift's two pure model facts for op 14 (   ; the composition discharges them,    ) *)
  Hypothesis BK14 : ArmBudA2.bud_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 14%N.
  Hypothesis BKK14 : ArmBudA2.blk_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 14%N.

  (**                 edition 2's A_A14_stmt, its body word for word *)
  Theorem A_A14_body :
    ArmBudAS.arm_stmtAxTSB RESV zstepD zkill_def zkill_inf zser_def zser_inf
      (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA) LibRepA.hpA AI glob_shzA exit_kitA 14%N.
  Proof.
    apply ArmBudAS.arm_stmtAxTSB_of0; [| exact BK14| exact BKK14].
    exact infnew14_A.
  Qed.

                                           
  Theorem A_A14_proof :
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg.A_A14.A_A14_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf
      AI glob_shzA exit_kitA.
  Proof. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg.A_A14.A_A14_stmt. exact A_A14_body. Qed.
End A14Top.
