(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate ModelOKD to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/Spec/LB_Main.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode Image InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState Driver Prog KLink KEv KEvP StepB ModelInv FreshIface ModelInvC ImgFacts MI_Cnt
     MI_Inv LB_Tables LB_Inv LB_Sum LB_StmtA LB_Raw LB_Logic LB_Alloc LB_Init LB_PTarget LB_PStdio Gap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import TopLevel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require DPSImg DPSImgFacts.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require DUSImg DUSImgFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimDFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LiveD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DriverD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import DriverDFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpineFactsP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpineFactsL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import MutateFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import MutateFactsL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ProgD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZTopDsl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DinvLift SysOkD GzModeTie GzTieD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import OldShims.                   
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import NodesEvs.                   
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require OpenSafeR.                   
Import OpenSafeR.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section OK.
  Variable zstepD : N -> MD PState bptr zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr zt zobj unit.
  Variable zkill_gz : GzStateS.gzst -> MD PState bptr zt zobj unit.                  
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz : zt -> Z -> GzStateS.gzst -> list Z.                  
  Variable zser_fd : zt -> Z -> list Z.                  
  Variable libinv : dstate bptr zt zobj -> Prop.
  Hypothesis AM : arm_model zstepD zkill_def zkill_inf zkill_gz libinv.
   
  Let H27 := mutate_specP zstepD zkill_def zkill_inf zkill_gz libinv AM.

  Let H27L := mutate_specL zstepD zkill_def zkill_inf zkill_gz libinv AM.
  

  Hypothesis KSW : forall k, (k < 59)%N -> k <> 27%N ->
    SysOkD.keeps_sysok (fun d => (dinv d /\ arm_room d /\ DinvLift.DPRE d) /\ SysOkD.sys_ok (zt_sys (d_t d))) (zstepD k).
  Hypothesis KSW27 : SysOkD.keeps_sysok (fun d => (dinv d /\ arm_room d /\ DinvLift.DPRE d) /\ SysOkD.sys_ok (zt_sys (d_t d)))
    (@op_mutateS PState bptr raw_malloc ps_so set_so_ps zkill_def zkill_inf zkill_gz).
  Hypothesis PS_OF : forall d, dinv d -> arm_room d -> libinv d -> SysState.sys_wf (zt_sys (d_t d)) -> DinvLift.DPRE d.
  Hypothesis KSWK_def : forall i z ds, SysOkD.keeps_sysok (fun d => SysOkD.sys_ok (zt_sys (d_t d)) /\ dinv d /\ libinv d
    /\ h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds)) (fun d => zkill_def z ds (hclr i d)).
  Hypothesis KSWK_inf : forall i z st, SysOkD.keeps_sysok (fun d => SysOkD.sys_ok (zt_sys (d_t d)) /\ dinv d /\ libinv d
    /\ h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st)) (fun d => zkill_inf z st (hclr i d)).
  Hypothesis KSWK_gz : forall i g, SysOkD.keeps_sysok (fun d => SysOkD.sys_ok (zt_sys (d_t d)) /\ dinv d /\ libinv d
    /\ h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g)) (fun d => zkill_gz g (hclr i d)).
   
  Hypothesis KTIE : forall k, (k < 59)%N -> k <> 27%N ->
    GzTieD.keeps_tie (fun d => (dinv d /\ arm_room d /\ DinvLift.DPRE d) /\ GzModeTie.gz_mode_tie (d_h d)) (zstepD k).
  Hypothesis KTIE27 : GzTieD.keeps_tie (fun d => (dinv d /\ arm_room d /\ DinvLift.DPRE d) /\ GzModeTie.gz_mode_tie (d_h d))
    (@op_mutateS PState bptr raw_malloc ps_so set_so_ps zkill_def zkill_inf zkill_gz).
   
  Hypothesis KRUN27 : forall s, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.dT
    (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.gz_runs_ok (s - 1) d)
    (@op_mutateS PState bptr raw_malloc ps_so set_so_ps zkill_def zkill_inf zkill_gz)
    (fun _ d' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.gz_runs_ok s d').

  #[local] Abbreviation RUN := (runDP zstepD zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd).
  #[local] Abbreviation PROG := (prog_withD zstepD zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd).
  #[local] Abbreviation TREE := (progDsl zstepD zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd).

   
  Lemma runDP_specP : forall (X : list bptr) bitmap config payload,
    bytes_ok config -> bytes_ok payload -> zlength config < 2^16 -> zlength payload < 2^27 -> 0 <= bitmap < 2^32 ->
    mspecP (GI X) (RUN bitmap config payload) (fun _ s mo => exists J, GI (J ++ X) s mo).
  Proof.
    intros X bitmap config payload HC HP HCl HPl Hbm. unfold runDP, runD_zlibSP, runD_zlibS, runD_zlibS_e.
    apply (target_runD_specP zstepD zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd libinv AM H27
             KSW KSW27 PS_OF KSWK_def KSWK_inf KSWK_gz KTIE KTIE27 KRUN27 X bitmap config payload); [| exact Hbm].
    constructor; try assumption; lia.
  Qed.

   
   
  Theorem prog_withD_P : forall rs argv,
    Forall (fun a => zlength a <= ARG_MAX_LEN) argv -> argok (map (Z_to_bv 8) (nth 1 argv [])) ->
    mspecP (fun s mo => GI [] s mo /\ lowest_fd_none (m_fds mo) = false) (PROG rs argv) (fun _ _ _ => False).
  Proof.
    intros rs argv Hargv Hok. unfold prog_withD.
    eapply mspecP_seq; [apply mspec_mspecP; apply startup_GI_fd|]. intros _.
    eapply mspecP_bind.
    - apply (main_modelD_specP rs RUN runDP_specP [] argv Hargv); [unfold RDX, C31, C40, C44, cntr; cbn; lia| exact Hok].
    - intros code. cbn beta. apply exit_modelD_specP.
  Qed.

   
  Lemma runDP_specL : forall (b : bptr) (j : nat) bitmap config payload,
    (j <= 10)%nat -> bytes_ok config -> bytes_ok payload -> zlength config < 2^16 -> zlength payload < 2^27 -> 0 <= bitmap < 2^32 ->
    mspecL LBUDGET (QI [(b, 65536 * 2 ^ Z.of_nat j)] Pdsl) (RUN bitmap config payload)
           (fun _ s mo => exists J, QI (J ++ [(b, 65536 * 2 ^ Z.of_nat j)]) Pdsl s mo).
  Proof.
    intros b j bitmap config payload Hj HC HP HCl HPl Hbm. unfold runDP, runD_zlibSP, runD_zlibS, runD_zlibS_e.
    apply (target_runD_specL zstepD zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd libinv AM H27L
             KSW KSW27 PS_OF KSWK_def KSWK_inf KSWK_gz KTIE KTIE27 KRUN27); [constructor; try assumption; lia| exact Hbm|].
    exists b, j. auto.
  Qed.

   
  Theorem prog_withD_L : forall rs argv,
    mspecL LBUDGET (LB_PTarget.Q Pdsl []) (PROG rs argv) (fun _ _ _ => False).
  Proof.
    intros rs argv. unfold prog_withD.
    eapply mspecL_seq; [apply (startup_L LBUDGET (LB_PTarget.Q Pdsl []) (QI_minv [] Pdsl) (QI_fds [] Pdsl) (QI_live [] Pdsl))|]. intros _.
    eapply mspecL_bind.
    - apply (main_modelD_L rs RUN runDP_specL argv).
    - intros code. cbn beta. apply exit_modelD_L.
  Qed.

  Theorem never_forced_DSL : forall segs pc ph rs lim en inp,
    0 < reserved_top (segments_reserved segs) ->
    reserved_top (segments_reserved segs) + brk_aslr_max + 4 * PGSZ <= alloc_ceiling_lo ->
    reserved_top (segments_reserved segs) + brk_aslr_max + 2^34 + 8 * PGSZ <= FLOOR ->
    live_bytes (segments_reserved segs) <= 2^30 -> 2^31 <= lim ->
    valid_entry (mkImage segs pc ph) en inp -> valid_input_either inp ->
    reserved_top (segments_reserved segs) + brk_aslr_max <= 2 ^ 33 ->  
    tlive LBUDGET (TREE segs rs inp en) (mo0 segs lim en inp) /\ tnf (TREE segs rs inp en) (mo0 segs lim en inp).
  Proof.
    intros segs pc ph rs lim [sp brk0 mbase dr] inp Hpos Hceil Hfloor Hresv Hlim Hve Hvi Hlow.
    

    assert (Hrd : in_channel_reader inp = true) by exact (vie_reader _ Hvi).    
    assert (Hvim : valid_image inp) by exact (vie_image _ Hvi).
    rewrite (valid_entry_either _ _ _ _ _ _ _ _ Hvi) in Hve. destruct Hve as ((HspL & HspH & _) & Hbrk & (Hmb & _) & _).
    unfold progDsl, progD_itree, mo0, entry_atop. cbn [en_brk en_mmap_base en_sp].
    apply (mspecL_program LBUDGET (LB_PTarget.Q Pdsl []) (PROG rs (argv_Z (in_argv inp))) (fun _ _ _ => False)).
    - apply prog_withD_L.
    - unfold LB_PTarget.Q. apply QI_init; [exact Hbrk| exact Hpos| split; [exact HspL| exact HspH]| reflexivity| exact Hceil| exact Hfloor| exact Hresv| exact Hlim| exact Pdsl_nonneg| exact Pdsl_ok| | exact Hrd| exact Hlow| exact Hmb| exact Hvim].
      rewrite PHI_Pdsl_eq. unfold LBUDGET. lia.
    - intros [].
  Qed.

   
  Theorem model_okD_of_nf : forall segs pc ph rs,
    0 < reserved_top (segments_reserved segs) ->
    reserved_top (segments_reserved segs) + brk_aslr_max + 4 * PGSZ <= alloc_ceiling_lo ->
    reserved_top (segments_reserved segs) + brk_aslr_max <= 2 ^ 33 ->  
    (forall lim en inp, 2^31 <= lim -> valid_entry (mkImage segs pc ph) en inp -> valid_input_either inp ->
       tnf (TREE segs rs inp en) (mo0 segs lim en inp)) ->
    model_okD_stmt zstepD zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd segs pc ph rs.
  Proof.
    intros segs pc ph rs Hpos Hceil Hlow HNF lim en inp Hlim Hen Hinp.
    specialize (HNF lim en inp Hlim Hen Hinp).
    destruct en as [sp brk0 mbase dr]. rewrite (valid_entry_either _ _ _ _ _ _ _ _ Hinp) in Hen.
    destruct Hen as ((HspL & HspH & _) & Hbrk & (Hmb & _) & _).
    assert (Hrd : in_channel_reader inp = true) by exact (vie_reader _ Hinp).    
    assert (Hvim : valid_image inp) by exact (vie_image _ Hinp).
    destruct Hinp as (Hargv & _ & _ & _).
    revert HNF. unfold progDsl, progD_itree, mo0, entry_atop. cbn [en_brk en_mmap_base en_sp]. intros HNF.
     
    apply (mspecP_program (fun s mo => GI [] s mo /\ lowest_fd_none (m_fds mo) = false) (PROG rs (argv_Z (in_argv inp)))).
    - apply prog_withD_P; [apply argv_Z_short; exact Hargv| apply argok_argv_Z; exact Hargv].
    - split; [eapply GI_init; [exact Hbrk| exact Hpos| split; [exact HspL| exact HspH]| reflexivity| exact Hceil| exact Hlow| exact Hmb| exact Hrd| exact Hvim]|].
      vm_compute. reflexivity.
    - exact HNF.
  Qed.
  

  Theorem model_okD : forall segs pc ph rs,
    0 < reserved_top (segments_reserved segs) ->
    reserved_top (segments_reserved segs) + brk_aslr_max + 4 * PGSZ <= alloc_ceiling_lo ->
    reserved_top (segments_reserved segs) + brk_aslr_max + 2^34 + 8 * PGSZ <= FLOOR ->
    live_bytes (segments_reserved segs) <= 2^30 ->
    reserved_top (segments_reserved segs) + brk_aslr_max <= 2 ^ 33 ->  
    model_okD_stmt zstepD zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd segs pc ph rs.
  Proof.
    intros segs pc ph rs Hpos Hceil Hfloor Hresv Hlow. apply model_okD_of_nf; [exact Hpos| exact Hceil| exact Hlow|].
    intros lim en inp Hlim Hen Hinp. eapply never_forced_DSL; eauto.
  Qed.

  

  Theorem model_okD_P : model_okD_stmt zstepD zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd
                          DPSImg.psegsS DPSImg.p_init_pc DPSImg.p_phdrs DPSImg.PREAD_STAGE.
  Proof. exact (model_okD _ _ _ _ DPSImgFacts.top_pos_dslP DPSImgFacts.ceil_dslP DPSImgFacts.floor_dslP DPSImgFacts.resv_dslP DPSImgFacts.low_dslP). Qed.
  Theorem model_okD_U : model_okD_stmt zstepD zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd
                          DUSImg.usegs DUSImg.u_init_pc DUSImg.u_phdrs DUSImg.UREAD_STAGE.
  Proof. exact (model_okD _ _ _ _ DUSImgFacts.top_pos_dslU DUSImgFacts.ceil_dslU DUSImgFacts.floor_dslU DUSImgFacts.resv_dslU DUSImgFacts.low_dslU). Qed.
End OK.
