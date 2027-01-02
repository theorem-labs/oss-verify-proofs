(* [comment removed for export]







 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Decode Image InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState Driver Prog KLink KEv KEvP StepB ModelInv FreshIface ModelInvC ImgFacts MI_Cnt
     MI_Inv LB_Tables LB_Inv LB_Sum LB_StmtA LB_Raw LB_Logic LB_Alloc LB_Init LB_PTarget LB_PStdio Gap.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import TopLevel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg DPImgFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require DUImg DUImgFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimDFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LiveD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DriverD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DriverDFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import SpineFactsP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import SpineFactsL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import MutateFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import MutateFactsL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ProgD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZTopDsl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Export DslZlibD.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import OldShims.                   
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import NodesEvs.                   
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require OpenSafeR.                   
Import OpenSafeR.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section OK.
  Variable zstepD : N -> MD PState bptr zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable libinv : dstate bptr zt zobj -> Prop.
  Hypothesis AM : arm_model zstepD zkill_def zkill_inf libinv.
  (** op 27's two model contracts are PROVED (DslSpec/MutateFacts, MutateFactsL) *)
  Let H27 := mutate_specP zstepD zkill_def zkill_inf libinv AM.

  Let H27L := mutate_specL zstepD zkill_def zkill_inf libinv AM.

  #[local] Abbreviation RUN := (runDP zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Abbreviation PROG := (prog_withD zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Abbreviation TREE := (progDsl zstepD zkill_def zkill_inf zser_def zser_inf).

  (** the VM as the driver's [runD] hypothesis *)
  Lemma runDP_specP : forall (X : list bptr) bitmap config payload,
    bytes_ok config -> bytes_ok payload -> zlength config < 2^16 -> zlength payload < 2^27 -> 0 <= bitmap < 2^32 ->
    mspecP (GI X) (RUN bitmap config payload) (fun _ s mo => exists J, GI (J ++ X) s mo).
  Proof.
    intros X bitmap config payload HC HP HCl HPl Hbm. unfold runDP, runD_zlibP, runD_zlib.
    apply (target_runD_specP zstepD zkill_def zkill_inf zser_def zser_inf libinv AM H27 X bitmap config payload); [| exact Hbm].
    constructor; try assumption; lia.
  Qed.

  (** THE PROGRAM in the pruned strong logic: no leaf is reachable, it never returns *)
  (*        or2 (statement change): + argv[1]'s name facts and a free descriptor at the launch (main's open) *)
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

  (** the VM in the live-byte logic, as the driver's hypothesis *)
  Lemma runDP_specL : forall (b : bptr) (j : nat) bitmap config payload,
    (j <= 10)%nat -> bytes_ok config -> bytes_ok payload -> zlength config < 2^16 -> zlength payload < 2^27 -> 0 <= bitmap < 2^32 ->
    mspecL LBUDGET (QI [(b, 65536 * 2 ^ Z.of_nat j)] Pdsl) (RUN bitmap config payload)
           (fun _ s mo => exists J, QI (J ++ [(b, 65536 * 2 ^ Z.of_nat j)]) Pdsl s mo).
  Proof.
    intros b j bitmap config payload Hj HC HP HCl HPl Hbm. unfold runDP, runD_zlibP, runD_zlib.
    apply (target_runD_specL zstepD zkill_def zkill_inf zser_def zser_inf libinv AM H27L); [constructor; try assumption; lia| exact Hbm|].
    exists b, j. auto.
  Qed.

  (** THE PROGRAM in the live-byte logic: live mapping bytes bounded, no node ever forced *)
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
    reserved_top (segments_reserved segs) + brk_aslr_max <= 2 ^ 33 -> (*                APPENDED, as row 14's 727 LB_Main *)
    tlive LBUDGET (TREE segs rs inp en) (mo0 segs lim en inp) /\ tnf (TREE segs rs inp en) (mo0 segs lim en inp).
  Proof.
    intros segs pc ph rs lim [sp brk0 mbase dr] inp Hpos Hceil Hfloor Hresv Hlim Hve Hvi Hlow.
    (*                the launch facts the 727 QI_init takes, as row 14's LB_Main: the channel reader
       (valid_input_either's 13th conjunct) and mmap_base_min <= mbase (valid_entry's third) *)
    assert (Hrd : in_channel_reader inp = true) by exact (vie_reader _ Hvi).   (*        sp1: #2049 conjuncts *)
    assert (Hvim : valid_image inp) by exact (vie_image _ Hvi).
    rewrite (valid_entry_either _ _ _ _ _ _ _ _ Hvi) in Hve. destruct Hve as ((HspL & HspH & _) & Hbrk & (Hmb & _) & _).
    unfold progDsl, progD_itree, mo0, entry_atop. cbn [en_brk en_mmap_base en_sp].
    apply (mspecL_program LBUDGET (LB_PTarget.Q Pdsl []) (PROG rs (argv_Z (in_argv inp))) (fun _ _ _ => False)).
    - apply prog_withD_L.
    - unfold LB_PTarget.Q. apply QI_init; [exact Hbrk| exact Hpos| split; [exact HspL| exact HspH]| reflexivity| exact Hceil| exact Hfloor| exact Hresv| exact Hlim| exact Pdsl_nonneg| exact Pdsl_ok| | exact Hrd| exact Hlow| exact Hmb| exact Hvim].
      rewrite PHI_Pdsl_eq. unfold LBUDGET. lia.
    - intros [].
  Qed.

  (** model-level well-formedness of the run tree of an image placed like ours, GIVEN never-forced of the tree *)
  Theorem model_okD_of_nf : forall segs pc ph rs,
    0 < reserved_top (segments_reserved segs) ->
    reserved_top (segments_reserved segs) + brk_aslr_max + 4 * PGSZ <= alloc_ceiling_lo ->
    reserved_top (segments_reserved segs) + brk_aslr_max <= 2 ^ 33 -> (*                the 727 GI_init's launch bound, as row 14's ModelInvC *)
    (forall lim en inp, 2^31 <= lim -> valid_entry (mkImage segs pc ph) en inp -> valid_input_either inp ->
       tnf (TREE segs rs inp en) (mo0 segs lim en inp)) ->
    model_okD_stmt zstepD zkill_def zkill_inf zser_def zser_inf segs pc ph rs.
  Proof.
    intros segs pc ph rs Hpos Hceil Hlow HNF lim en inp Hlim Hen Hinp.
    specialize (HNF lim en inp Hlim Hen Hinp).
    destruct en as [sp brk0 mbase dr]. rewrite (valid_entry_either _ _ _ _ _ _ _ _ Hinp) in Hen.
    destruct Hen as ((HspL & HspH & _) & Hbrk & (Hmb & _) & _).
    assert (Hrd : in_channel_reader inp = true) by exact (vie_reader _ Hinp).   (*        sp1: #2049 conjuncts *)
    assert (Hvim : valid_image inp) by exact (vie_image _ Hinp).
    destruct Hinp as (Hargv & _ & _ & _).
    revert HNF. unfold progDsl, progD_itree, mo0, entry_atop. cbn [en_brk en_mmap_base en_sp]. intros HNF.
    (*        or2: + a free descriptor at the launch (the three channels) and argv[1]'s name facts *)
    apply (mspecP_program (fun s mo => GI [] s mo /\ lowest_fd_none (m_fds mo) = false) (PROG rs (argv_Z (in_argv inp)))).
    - apply prog_withD_P; [apply argv_Z_short; exact Hargv| apply argok_argv_Z; exact Hargv].
    - split; [eapply GI_init; [exact Hbrk| exact Hpos| split; [exact HspL| exact HspH]| reflexivity| exact Hceil| exact Hlow| exact Hmb| exact Hrd| exact Hvim]|].
      vm_compute. reflexivity.
    - exact HNF.
  Qed.
  (** MODEL-LEVEL WELL-FORMEDNESS of the DSL run tree for an image placed like ours: ZTopDsl's [MOKP]/[MOKU] up to the four
      image-layout facts (rl's DPImg/DUImg: top_pos / ceil / floor / resv, as F1u2's Spec/ImgFacts) *)
  Theorem model_okD : forall segs pc ph rs,
    0 < reserved_top (segments_reserved segs) ->
    reserved_top (segments_reserved segs) + brk_aslr_max + 4 * PGSZ <= alloc_ceiling_lo ->
    reserved_top (segments_reserved segs) + brk_aslr_max + 2^34 + 8 * PGSZ <= FLOOR ->
    live_bytes (segments_reserved segs) <= 2^30 ->
    reserved_top (segments_reserved segs) + brk_aslr_max <= 2 ^ 33 -> (*                the 727 GI_init's launch bound, as row 14's ModelInvC *)
    model_okD_stmt zstepD zkill_def zkill_inf zser_def zser_inf segs pc ph rs.
  Proof.
    intros segs pc ph rs Hpos Hceil Hfloor Hresv Hlow. apply model_okD_of_nf; [exact Hpos| exact Hceil| exact Hlow|].
    intros lim en inp Hlim Hen Hinp. eapply never_forced_DSL; eauto.
  Qed.

  (** THE TWO INSTANCES = ZTopDsl's [MOKP] / [MOKU], closed with rl's image-layout facts (DP/DPImgFacts, DU/DUImgFacts) *)
  Theorem model_okD_P : model_okD_stmt zstepD zkill_def zkill_inf zser_def zser_inf DPImg.psegs DPImg.p_init_pc DPImg.p_phdrs DPImg.PREAD_STAGE.
  Proof. exact (model_okD _ _ _ _ DPImgFacts.top_pos_dslP DPImgFacts.ceil_dslP DPImgFacts.floor_dslP DPImgFacts.resv_dslP DPImgFacts.low_dslP). Qed.
  Theorem model_okD_U : model_okD_stmt zstepD zkill_def zkill_inf zser_def zser_inf DUImg.usegs DUImg.u_init_pc DUImg.u_phdrs DUImg.UREAD_STAGE.
  Proof. exact (model_okD _ _ _ _ DUImgFacts.top_pos_dslU DUImgFacts.ceil_dslU DUImgFacts.floor_dslU DUImgFacts.resv_dslU DUImgFacts.low_dslU). Qed.
End OK.
