(* [comment removed for export]









 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface DeflateState Deflate InflateState Inflate Uncompr InflateHead.
Import -(notations) ZIface DeflateState Deflate InflateState Inflate Uncompr InflateHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KEv KEvP ModelInv
     LB_Tables LB_Inv LB_StmtA LB_Raw LB_Logic LB_Alloc StepB RSim RSimProg PTotal.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ByteFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslLogic. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimDFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslRunDFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import SpinePure. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import SpineFactsP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import SpineFactsL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LiveD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmKitP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmKitL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import RSimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import EquivD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZLiftFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsFactsP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsFactsL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZArmsFactsR. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZLiftKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Export ZArmsD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).

(** the log lemmas this file consumes (statements; ZLogCompress proves the compress pair).  Two parts each: the REQUEST part
    (from any ghost state, whatever the arguments: every grant asks [1 .. LIBREQ_MAX] bytes — all the lockstep pass needs) and the
    BALANCE part (for well-formed arguments — 0 <= destLen, input bytes in 0..255 —: at most n zalloc calls, balanced log, and the
    entry point's RESULT bytes are bytes, which the arm files through keepD) *)
Definition log_reqs {A} (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A) : Prop :=
  forall t sc cf a g', m (hooksD req garb) (mkG t sc cf []) = Prog.MRet (a, g') -> Forall req_okT (zg_log g').
Definition bytesZ (l : list Z) : Prop := Forall (fun b => 0 <= b < 256) l.
Definition compress_res (r : Z * list Z * Z) : Prop := let '(rc, out, dl') := r in bytesZ out.
(** (            no result fact is needed any more — keepD masks its copy to bytes (DslPrimD.byte_of) — so uncompress2's log
    lemma is purely about the allocation log; kept as a definition so the lemma shapes stay uniform) *)
Definition uncompress_res (r : Z * list Z * Z * Z) : Prop := True.
Definition LOGC2_stmt : Prop :=
  (forall dl inb lvl, log_reqsN 5 req_zc G0 (fun hk => compress2_m hk dl inb lvl))
  /\ (forall dl inb lvl, 0 <= dl -> bytesZ inb -> log_lemmaR 5 req_zc G0 (fun hk => compress2_m hk dl inb lvl) compress_res).
Definition LOGC_stmt : Prop :=
  (forall dl inb, log_reqsN 5 req_zc G0 (fun hk => compress_m hk dl inb))
  /\ (forall dl inb, 0 <= dl -> bytesZ inb -> log_lemmaR 5 req_zc G0 (fun hk => compress_m hk dl inb) compress_res).
Definition LOGU2_stmt : Prop :=
  (forall dl inb n, log_reqsN 2 req_zc G0 (fun hk => uncompress2_hm ivar_16 hk dl inb n))
  /\ (forall dl inb n, 0 <= dl -> bytesZ inb -> log_lemmaR 2 req_zc G0 (fun hk => uncompress2_hm ivar_16 hk dl inb n) uncompress_res).

Lemma LOGC_of_C2 : LOGC2_stmt -> LOGC_stmt.
Proof. intros [H1 H2]. split; [intros dl inb; unfold compress_m; apply H1| intros dl inb; unfold compress_m; apply H2]. Qed.

(** small facts *)
Lemma rc_okZ_range rc : 0 <= rc_okZ rc <= 2.
Proof. unfold rc_okZ, DSL_OK, DSL_LIBERR. destruct (rc =? Z_OK); lia. Qed.
Lemma lib_payload_obj_of_kind kind bs : lib_payload (Some (obj_of_kind kind bs)) = false.
Proof. unfold obj_of_kind. destruct (kind =? K_ZBUF); reflexivity. Qed.
Lemma keep_len (p : list Z) : 0 <= Z.of_N (lengthN (map byte_of (ltakeN KEEP_MAX p) ++ repeatN 0 0)) < 2^64.
Proof.
  rewrite lengthN_length, length_app, length_map, repeatN_repeat. cbn [N.to_nat repeat length]. rewrite Nat.add_0_r.
  pose proof (length_ltakeN_le KEEP_MAX p). unfold KEEP_MAX in *. lia.
Qed.
Lemma K_RAW_range : 1 <= K_RAW <= 64.   Proof. cbv; split; discriminate. Qed.
Lemma compressBound_nonneg n : 0 <= compressBound_m n.
Proof. unfold compressBound_m. apply (proj1 (wrap64_range _)). Qed.
(** the filed copy is a byte list whatever [p] is (dsl_dup masks: DslPrimD.byte_of) *)
Lemma keep_bytes (p : list Z) : Forall (fun b => 0 <= b < 256) (map byte_of (ltakeN KEEP_MAX p) ++ repeatN 0 0).
Proof. rewrite repeatN_repeat. apply Forall_app. split; [apply map_byte_of_bytes| constructor]. Qed.
Lemma K_ZBUF_range : 1 <= K_ZBUF <= 64. Proof. cbv; split; discriminate. Qed.

(* ===================================================================== *)
(** ** P *)
(* ===================================================================== *)
Section P12.
  Variable zstepD : N -> MDP Z.
  Variable libinv : DS -> Prop.
  Hypothesis AM : arm_model zstepD zkillD_defP zkillD_infP libinv.
  Hypothesis LOGC2 : LOGC2_stmt.
  Hypothesis LOGU2 : LOGU2_stmt.

  #[local] Abbreviation MP := (ArmKitP.MP libinv).
  #[local] Abbreviation ST X k d0 := (stG X (MP k d0)).
  #[local] Abbreviation ret_mf := (ArmKitP.ret_mf libinv).
  #[local] Abbreviation MP_pc := (ArmKitP.MP_pc libinv).
  #[local] Abbreviation step_mf := (ArmKitP.step_mf libinv).
  #[local] Abbreviation stepv_mf := (ArmKitP.stepv_mf libinv).
  #[local] Abbreviation ret_rc_mf := (ArmKitP.ret_rc_mf libinv).
  #[local] Abbreviation note_step_mf := (ArmKitP.note_step_mf zstepD zkillD_defP zkillD_infP libinv AM).
  #[local] Abbreviation dsl_choice_mf := (ArmKitP.dsl_choice_mf zstepD zkillD_defP zkillD_infP libinv AM).
  #[local] Abbreviation dsl_flag_mf := (ArmKitP.dsl_flag_mf zstepD zkillD_defP zkillD_infP libinv AM).
  #[local] Abbreviation dsl_bounded_mf := (ArmKitP.dsl_bounded_mf zstepD zkillD_defP zkillD_infP libinv AM).
  #[local] Abbreviation dsl_dup_mfv := (ArmKitP.dsl_dup_mfv zstepD zkillD_defP zkillD_infP libinv AM).
  #[local] Abbreviation dsl_hput_mf := (ArmKitP.dsl_hput_mf zstepD zkillD_defP zkillD_infP libinv AM).
  #[local] Abbreviation dsl_note_mf := (ArmKitP.dsl_note_mf zstepD zkillD_defP zkillD_infP libinv AM).
  #[local] Abbreviation stepk_mf := (ArmKitP.stepk_mf libinv).
  #[local] Abbreviation tget_mfv := (ArmKitP.tget_mfv libinv).
  #[local] Abbreviation stageD_mf := (ZArmsFactsP.stageD_mf zstepD zkillD_defP zkillD_infP libinv AM).
  #[local] Abbreviation zliftD_mf := (ZLiftKit.zliftD_mf zstepD zkillD_defP zkillD_infP libinv AM).
  #[local] Abbreviation zliftD_mfv := (ZLiftKit.zliftD_mfv zstepD zkillD_defP zkillD_infP libinv AM).
  #[local] Abbreviation stageD_mfv := (ZArmsFactsP.stageD_mfv zstepD zkillD_defP zkillD_infP libinv AM).

  Ltac M0 Hd Hl := assert (M0 : MP 0 _ _) by (split; [exact Hd| split; [exact Hl| apply mf_refl; lia]]).

  (** [keepD]: maybe one arena block + one slot filed with a BYTE object (no library payload) *)
  Lemma keepD_mf : forall X (d0 : DS) kind p, dinv d0 -> libinv d0 -> d_pc d0 <= d_fe d0 -> 1 <= kind <= 64 ->
    dspecP (atG X d0) (keepD raw_malloc raw_free kind p) (ST X 0 d0).
  Proof.
    intros X d0 kind p Hd Hl Hpc Hk. unfold keepD. destruct p as [|b p']; [apply ret_mf; auto|].
    eapply bind_stGv; [apply dsl_dup_mfv; auto|]. intros q d1 [M1 Hq].
    destruct q as [bs|].
    - specialize (Hq bs eq_refl).
      eapply (step_mf _ _ X 0 d0 d1 _ M1).
      { intros d D L P. apply dsl_hput_mf; [exact D| exact L| exact P| apply lib_payload_obj_of_kind| exact Hk| rewrite Hq; apply keep_len|].
        rewrite Hq. unfold obj_of_kind. destruct (kind =? K_ZBUF); cbn [zobj_bytes]; apply keep_bytes. }
      intros slot d2 (D2 & L2 & F2). eapply resG_stG; [apply ret_G|]. split; [exact D2| split; [exact L2| exact F2]].
    - destruct M1 as (D1 & L1 & F1). eapply resG_stG; [apply ret_G|]. split; [exact D1| split; [exact L1| exact F1]].
  Qed.

  (** op 1 [compress]: <= 3 lines + <= 5 ticks *)
  Lemma compress_mf : forall X (d0 : DS), dinv d0 -> libinv d0 -> arm_room d0 ->
    dspecP (atG X d0) (opD_compress raw_malloc raw_free ps_so set_so_ps) (stGv X (fun rc d' => MP 8 d0 d' /\ 0 <= rc <= 2)).
  Proof.
    intros X d0 Hd Hl (Hpc & Han & Hob). unfold opD_compress. M0 Hd Hl. destruct LOGC2 as [_ LOGB].
    eapply (step_mf _ _ X 0 d0 d0 _ M0); [intros; eapply dspecP_post; [apply tget_mfv; auto| intros a dd s mo [[_ M] G]; split; [exact M| exact G]]|]. intros t d1 M1.
    destruct (negb _); [apply (ret_rc_mf X 0); [exact M1| lia| unfold DSL_SKIP; lia]|].
    (* the staged input: bytes *)
    eapply (stepv_mf _ _ X 0 d0 d1 (fun inb => bytesZ inb /\ (length inb <= N.to_nat SC_IN)%nat) _ M1); [intros; apply stageD_mfv; auto|].
    intros inb d2 [Hinb _] M2. cbv zeta.
    eapply (step_mf _ _ X 0 d0 d2 _ M2); [intros; apply dsl_flag_mf; auto|]. intros f1 d3 M3.
    (* destLen: non-negative either way *)
    eapply (stepv_mf _ _ X 0 d0 d3 (fun dlen => 0 <= dlen) _ M3).
    { intros d D L P. destruct f1.
      - eapply resG_stGv; [apply ret_G|]. split; [| split; [exact D| split; [exact L| apply mf_refl; lia]]].
        pose proof (compressBound_nonneg (zlength inb)). destruct (Z.ltb_spec (Z.of_N SC_OUT) (compressBound_m (zlength inb))); lia.
      - eapply (bind_stG _ _ X _ (MP 0 d)); [apply dsl_bounded_mf; auto|]. intros b d' M'.
        eapply resG_stGv; [apply ret_G|]. split; [lia| exact M']. }
    intros dlen d4 Hdlen M4.
    eapply (step_mf _ _ X 0 d0 d4 _ M4); [intros; apply dsl_choice_mf; auto|]. intros lv d5 M5.
    eapply (step_mf _ _ X 0 d0 d5 _ M5); [intros; apply dsl_flag_mf; auto|]. intros f2 d6 M6.
    eapply (zliftD_mfv _ _ X 0 5 d0 d6 _ _ compress_res); [exact M6| lia| lia| unfold ARM_TICKS_MAX; lia| exact Han| |].
    { destruct f2; [apply LOGB; [exact Hdlen| exact Hinb]| apply (proj2 (LOGC_of_C2 LOGC2)); [exact Hdlen| exact Hinb]]. }
    intros [[rc out] dlen'] d7 Hout M7. unfold compress_res in Hout. unfold znote.
    eapply (note_step_mf _ X 5 d0 d7); [exact M7| lia| unfold ARM_OUT_MAX, ARM_NOTES_MAX in Hob; lia|]. intros d8 M8.
    destruct (_ && _)%bool.
    - unfold zreport, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_report.
      eapply (stepk_mf _ _ X 6 1 d0 d8 _ M8); [lia| lia| |].
      { destruct M8 as (D8 & L8 & F8).
        eapply (ArmKitP.bind_mf libinv _ _ X 1 0); [apply dsl_note_mf; [exact D8| exact L8| destruct F8; lia| destruct F8; unfold ARM_OUT_MAX, ARM_NOTES_MAX in *; lia]| | lia| lia].
        intros [] d9 (D9 & L9 & F9). apply keepD_mf; [exact D9| exact L9| destruct F9; lia| apply K_ZBUF_range]. }
      intros [] d10 M10. apply (ret_rc_mf X 7); [exact M10| lia| apply rc_okZ_range].
    - eapply (note_step_mf _ X 6 d0 d8); [exact M8| lia| unfold ARM_OUT_MAX, ARM_NOTES_MAX in Hob; lia|]. intros d9 M9.
      apply (ret_rc_mf X 7); [exact M9| lia| apply rc_okZ_range].
  Qed.

  Theorem compress_specP : forall (d : DS) (X : list bptr), dinv d -> libinv d -> arm_room d ->
    mspecP (GI (dheld d ++ X)) (opD_compressP d)
           (fun r s mo => let '(rc, d') := r in GI (dheld d' ++ X) s mo /\ dinv d' /\ libinv d' /\ arm_frame d d' /\ 0 <= rc <= 2).
  Proof.
    intros d X Hd Hl Hr. eapply mspecP_conseq; [exact (compress_mf X d Hd Hl Hr d)| intros s mo HG; split; [reflexivity| exact HG]|].
    intros [rc d'] s mo [[(D & L & F) Hrc] HG]. cbn in *. split; [exact HG|]. split; [exact D|]. split; [exact L|]. split; [| exact Hrc].
    eapply mf_arm_frame; [exact F| cbv; discriminate].
  Qed.

  (** op 2 [uncompress]: <= 2 lines + <= 2 ticks *)
  Lemma uncompress_mf : forall X (d0 : DS), dinv d0 -> libinv d0 -> arm_room d0 ->
    dspecP (atG X d0) (opD_uncompress raw_malloc raw_free ps_so set_so_ps) (stGv X (fun rc d' => MP 4 d0 d' /\ 0 <= rc <= 2)).
  Proof.
    intros X d0 Hd Hl (Hpc & Han & Hob). unfold opD_uncompress. M0 Hd Hl. destruct LOGU2 as [_ LOGB].
    eapply (step_mf _ _ X 0 d0 d0 _ M0); [intros; eapply dspecP_post; [apply tget_mfv; auto| intros a dd s mo [[_ M] G]; split; [exact M| exact G]]|]. intros t d1 M1.
    destruct (negb _); [apply (ret_rc_mf X 0); [exact M1| lia| unfold DSL_SKIP; lia]|].
    eapply (stepv_mf _ _ X 0 d0 d1 (fun inb => bytesZ inb /\ (length inb <= N.to_nat SC_IN)%nat) _ M1); [intros; apply stageD_mfv; auto|].
    intros inb d2 [Hinb _] M2. cbv zeta.
    eapply (step_mf _ _ X 0 d0 d2 _ M2); [intros; apply dsl_bounded_mf; auto|]. intros dl d3 M3.
    eapply (step_mf _ _ X 0 d0 d3 _ M3); [intros; apply dsl_flag_mf; auto|]. intros two d4 M4.
    eapply (zliftD_mfv _ _ X 0 2 d0 d4 _ _ uncompress_res); [exact M4| lia| lia| unfold ARM_TICKS_MAX; lia| exact Han| apply LOGB; [lia| exact Hinb]|].
    intros [[[rc out] dlen'] slen'] d5 Hout M5. unfold uncompress_res in Hout. unfold znote.
    eapply (note_step_mf _ X 2 d0 d5); [exact M5| lia| unfold ARM_OUT_MAX, ARM_NOTES_MAX in Hob; lia|]. intros d6 M6.
    destruct (_ && _)%bool.
    - unfold zreport, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_report.
      eapply (stepk_mf _ _ X 3 1 d0 d6 _ M6); [lia| lia| |].
      { destruct M6 as (D6 & L6 & F6).
        eapply (ArmKitP.bind_mf libinv _ _ X 1 0); [apply dsl_note_mf; [exact D6| exact L6| destruct F6; lia| destruct F6; unfold ARM_OUT_MAX, ARM_NOTES_MAX in *; lia]| | lia| lia].
        intros [] d7 (D7 & L7 & F7). apply keepD_mf; [exact D7| exact L7| destruct F7; lia| apply K_RAW_range]. }
      intros [] d8 M8. apply (ret_rc_mf X 4); [exact M8| lia| apply rc_okZ_range].
    - eapply (step_mf _ _ X 3 d0 d6 _ M6); [intros; apply ret_mf; auto|]. intros [] d7 M7.
      apply (ret_rc_mf X 3); [exact M7| lia| apply rc_okZ_range].
  Qed.

  Theorem uncompress_specP : forall (d : DS) (X : list bptr), dinv d -> libinv d -> arm_room d ->
    mspecP (GI (dheld d ++ X)) (opD_uncompressP d)
           (fun r s mo => let '(rc, d') := r in GI (dheld d' ++ X) s mo /\ dinv d' /\ libinv d' /\ arm_frame d d' /\ 0 <= rc <= 2).
  Proof.
    intros d X Hd Hl Hr. eapply mspecP_conseq; [exact (uncompress_mf X d Hd Hl Hr d)| intros s mo HG; split; [reflexivity| exact HG]|].
    intros [rc d'] s mo [[(D & L & F) Hrc] HG]. cbn in *. split; [exact HG|]. split; [exact D|]. split; [exact L|]. split; [| exact Hrc].
    eapply mf_arm_frame; [exact F| cbv; discriminate].
  Qed.
End P12.

(* ===================================================================== *)
(** ** L (generated from Section P12 by              + the callerX edits of the two spec theorems) *)
(* ===================================================================== *)
Section L12.
  Variable zstepD : N -> MDP Z.
  Variable libinv : DS -> Prop.
  Hypothesis AM : arm_model zstepD zkillD_defP zkillD_infP libinv.
  Hypothesis LOGC2 : LOGC2_stmt.
  Hypothesis LOGU2 : LOGU2_stmt.

  #[local] Abbreviation MPL := (ArmKitL.MPL libinv).
  #[local] Abbreviation ST X k d0 := (stQ X (MPL k d0)).
  #[local] Abbreviation ret_mf := (ArmKitL.ret_mf libinv).
  #[local] Abbreviation MPL_pc := (ArmKitL.MPL_pc libinv).
  #[local] Abbreviation step_mf := (ArmKitL.step_mf libinv).
  #[local] Abbreviation stepv_mf := (ArmKitL.stepv_mf libinv).
  #[local] Abbreviation ret_rc_mf := (ArmKitL.ret_rc_mf libinv).
  #[local] Abbreviation note_step_mf := (ArmKitL.note_step_mf zstepD zkillD_defP zkillD_infP libinv AM).
  #[local] Abbreviation dsl_choice_mf := (ArmKitL.dsl_choice_mf zstepD zkillD_defP zkillD_infP libinv AM).
  #[local] Abbreviation dsl_flag_mf := (ArmKitL.dsl_flag_mf zstepD zkillD_defP zkillD_infP libinv AM).
  #[local] Abbreviation dsl_bounded_mf := (ArmKitL.dsl_bounded_mf zstepD zkillD_defP zkillD_infP libinv AM).
  #[local] Abbreviation dsl_dup_mfv := (ArmKitL.dsl_dup_mfv zstepD zkillD_defP zkillD_infP libinv AM).
  #[local] Abbreviation dsl_hput_mf := (ArmKitL.dsl_hput_mf zstepD zkillD_defP zkillD_infP libinv AM).
  #[local] Abbreviation dsl_note_mf := (ArmKitL.dsl_note_mf zstepD zkillD_defP zkillD_infP libinv AM).
  #[local] Abbreviation stepk_mf := (ArmKitL.stepk_mf libinv).
  #[local] Abbreviation tget_mfv := (ArmKitL.tget_mfv libinv).
  #[local] Abbreviation stageD_mf := (ZArmsFactsL.stageD_mf zstepD zkillD_defP zkillD_infP libinv AM).
  #[local] Abbreviation zliftD_mfL := (ZLiftKit.zliftD_mfL zstepD zkillD_defP zkillD_infP libinv AM).
  #[local] Abbreviation zliftD_mfLv := (ZLiftKit.zliftD_mfLv zstepD zkillD_defP zkillD_infP libinv AM).
  #[local] Abbreviation stageD_mfLv := (ZArmsFactsL.stageD_mfv zstepD zkillD_defP zkillD_infP libinv AM).

  Ltac M0 Hd Hl := assert (M0 : MPL 0 _ _) by (split; [exact Hd| split; [exact Hl| apply mfL_refl; lia]]).

  (** [keepD]: maybe one arena block + one slot filed with a BYTE object (no library payload) *)
  Lemma keepD_mfL : forall X (d0 : DS) kind p, dinv d0 -> libinv d0 -> d_pc d0 <= d_fe d0 -> 1 <= kind <= 64 ->
    dspecL (atQ X d0) (keepD raw_malloc raw_free kind p) (ST X 0 d0).
  Proof.
    intros X d0 kind p Hd Hl Hpc Hk. unfold keepD. destruct p as [|b p']; [apply ret_mf; auto|].
    eapply bind_stQv; [apply dsl_dup_mfv; auto|]. intros q d1 [M1 Hq].
    destruct q as [bs|].
    - specialize (Hq bs eq_refl).
      eapply (step_mf _ _ X 0 d0 d1 _ M1).
      { intros d D L P. apply dsl_hput_mf; [exact D| exact L| exact P| apply lib_payload_obj_of_kind| exact Hk| rewrite Hq; apply keep_len|].
        rewrite Hq. unfold obj_of_kind. destruct (kind =? K_ZBUF); cbn [zobj_bytes]; apply keep_bytes. }
      intros slot d2 (D2 & L2 & F2). eapply resQ_stQ; [apply ret_Q|]. split; [exact D2| split; [exact L2| exact F2]].
    - destruct M1 as (D1 & L1 & F1). eapply resQ_stQ; [apply ret_Q|]. split; [exact D1| split; [exact L1| exact F1]].
  Qed.

  (** op 1 [compress]: <= 3 lines + <= 5 ticks *)
  Lemma compress_mfL : forall X (d0 : DS), dinv d0 -> libinv d0 -> arm_room d0 ->
    dspecL (atQ X d0) (opD_compress raw_malloc raw_free ps_so set_so_ps) (stQv X (fun rc d' => MPL 8 d0 d' /\ 0 <= rc <= 2)).
  Proof.
    intros X d0 Hd Hl (Hpc & Han & Hob). unfold opD_compress. M0 Hd Hl. destruct LOGC2 as [_ LOGB].
    eapply (step_mf _ _ X 0 d0 d0 _ M0); [intros; eapply dspecL_post; [apply tget_mfv; auto| intros a dd s mo [[_ M] G]; split; [exact M| exact G]]|]. intros t d1 M1.
    destruct (negb _); [apply (ret_rc_mf X 0); [exact M1| lia| unfold DSL_SKIP; lia]|].
    (* the staged input: bytes *)
    eapply (stepv_mf _ _ X 0 d0 d1 (fun inb => bytesZ inb /\ (length inb <= N.to_nat SC_IN)%nat) _ M1); [intros; apply stageD_mfLv; auto|].
    intros inb d2 [Hinb _] M2. cbv zeta.
    eapply (step_mf _ _ X 0 d0 d2 _ M2); [intros; apply dsl_flag_mf; auto|]. intros f1 d3 M3.
    (* destLen: non-negative either way *)
    eapply (stepv_mf _ _ X 0 d0 d3 (fun dlen => 0 <= dlen) _ M3).
    { intros d D L P. destruct f1.
      - eapply resQ_stQv; [apply ret_Q|]. split; [| split; [exact D| split; [exact L| apply mfL_refl; lia]]].
        pose proof (compressBound_nonneg (zlength inb)). destruct (Z.ltb_spec (Z.of_N SC_OUT) (compressBound_m (zlength inb))); lia.
      - eapply (bind_stQ _ _ X _ (MPL 0 d)); [apply dsl_bounded_mf; auto|]. intros b d' M'.
        eapply resQ_stQv; [apply ret_Q|]. split; [lia| exact M']. }
    intros dlen d4 Hdlen M4.
    eapply (step_mf _ _ X 0 d0 d4 _ M4); [intros; apply dsl_choice_mf; auto|]. intros lv d5 M5.
    eapply (step_mf _ _ X 0 d0 d5 _ M5); [intros; apply dsl_flag_mf; auto|]. intros f2 d6 M6.
    eapply (zliftD_mfLv _ _ X 0 5 d0 d6 _ _ compress_res); [exact M6| lia| lia| unfold ARM_TICKS_MAX; lia| exact Han| |].
    { destruct f2; [apply LOGB; [exact Hdlen| exact Hinb]| apply (proj2 (LOGC_of_C2 LOGC2)); [exact Hdlen| exact Hinb]]. }
    intros [[rc out] dlen'] d7 Hout M7. unfold compress_res in Hout. unfold znote.
    eapply (note_step_mf _ X 5 d0 d7); [exact M7| lia| unfold ARM_OUT_MAX, ARM_NOTES_MAX in Hob; lia|]. intros d8 M8.
    destruct (_ && _)%bool.
    - unfold zreport, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_report.
      eapply (stepk_mf _ _ X 6 1 d0 d8 _ M8); [lia| lia| |].
      { destruct M8 as (D8 & L8 & F8).
        eapply (ArmKitL.bind_mf libinv _ _ X 1 0); [apply dsl_note_mf; [exact D8| exact L8| destruct F8; lia| destruct F8; unfold ARM_OUT_MAX, ARM_NOTES_MAX in *; lia]| | lia| lia].
        intros [] d9 (D9 & L9 & F9). apply keepD_mfL; [exact D9| exact L9| destruct F9; lia| apply K_ZBUF_range]. }
      intros [] d10 M10. apply (ret_rc_mf X 7); [exact M10| lia| apply rc_okZ_range].
    - eapply (note_step_mf _ X 6 d0 d8); [exact M8| lia| unfold ARM_OUT_MAX, ARM_NOTES_MAX in Hob; lia|]. intros d9 M9.
      apply (ret_rc_mf X 7); [exact M9| lia| apply rc_okZ_range].
  Qed.

  Theorem compress_specL : forall (d : DS) (X : list (bptr * Z)), dinv d -> libinv d -> arm_room d -> callerX X ->
    mspecL LBUDGET (QD X d) (opD_compressP d)
           (fun r s mo => let '(rc, d') := r in QD X d' s mo /\ dinv d' /\ libinv d' /\ arm_frame d d' /\ 0 <= rc <= 2).
  Proof.
    intros d X Hd Hl Hr HX. eapply mspecL_conseq; [exact (compress_mfL X d Hd Hl Hr d)| intros s mo HG; split; [reflexivity| split; [exact HG| exact HX]]|].
    intros [rc d'] s mo [[(D & L & F) Hrc] [HG _]]. cbn in *. split; [exact HG|]. split; [exact D|]. split; [exact L|]. split; [| exact Hrc].
    eapply mfL_arm_frame; [exact F| cbv; discriminate].
  Qed.

  (** op 2 [uncompress]: <= 2 lines + <= 2 ticks *)
  Lemma uncompress_mfL : forall X (d0 : DS), dinv d0 -> libinv d0 -> arm_room d0 ->
    dspecL (atQ X d0) (opD_uncompress raw_malloc raw_free ps_so set_so_ps) (stQv X (fun rc d' => MPL 4 d0 d' /\ 0 <= rc <= 2)).
  Proof.
    intros X d0 Hd Hl (Hpc & Han & Hob). unfold opD_uncompress. M0 Hd Hl. destruct LOGU2 as [_ LOGB].
    eapply (step_mf _ _ X 0 d0 d0 _ M0); [intros; eapply dspecL_post; [apply tget_mfv; auto| intros a dd s mo [[_ M] G]; split; [exact M| exact G]]|]. intros t d1 M1.
    destruct (negb _); [apply (ret_rc_mf X 0); [exact M1| lia| unfold DSL_SKIP; lia]|].
    eapply (stepv_mf _ _ X 0 d0 d1 (fun inb => bytesZ inb /\ (length inb <= N.to_nat SC_IN)%nat) _ M1); [intros; apply stageD_mfLv; auto|].
    intros inb d2 [Hinb _] M2. cbv zeta.
    eapply (step_mf _ _ X 0 d0 d2 _ M2); [intros; apply dsl_bounded_mf; auto|]. intros dl d3 M3.
    eapply (step_mf _ _ X 0 d0 d3 _ M3); [intros; apply dsl_flag_mf; auto|]. intros two d4 M4.
    eapply (zliftD_mfLv _ _ X 0 2 d0 d4 _ _ uncompress_res); [exact M4| lia| lia| unfold ARM_TICKS_MAX; lia| exact Han| apply LOGB; [lia| exact Hinb]|].
    intros [[[rc out] dlen'] slen'] d5 Hout M5. unfold uncompress_res in Hout. unfold znote.
    eapply (note_step_mf _ X 2 d0 d5); [exact M5| lia| unfold ARM_OUT_MAX, ARM_NOTES_MAX in Hob; lia|]. intros d6 M6.
    destruct (_ && _)%bool.
    - unfold zreport, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_report.
      eapply (stepk_mf _ _ X 3 1 d0 d6 _ M6); [lia| lia| |].
      { destruct M6 as (D6 & L6 & F6).
        eapply (ArmKitL.bind_mf libinv _ _ X 1 0); [apply dsl_note_mf; [exact D6| exact L6| destruct F6; lia| destruct F6; unfold ARM_OUT_MAX, ARM_NOTES_MAX in *; lia]| | lia| lia].
        intros [] d7 (D7 & L7 & F7). apply keepD_mfL; [exact D7| exact L7| destruct F7; lia| apply K_RAW_range]. }
      intros [] d8 M8. apply (ret_rc_mf X 4); [exact M8| lia| apply rc_okZ_range].
    - eapply (step_mf _ _ X 3 d0 d6 _ M6); [intros; apply ret_mf; auto|]. intros [] d7 M7.
      apply (ret_rc_mf X 3); [exact M7| lia| apply rc_okZ_range].
  Qed.

  Theorem uncompress_specL : forall (d : DS) (X : list (bptr * Z)), dinv d -> libinv d -> arm_room d -> callerX X ->
    mspecL LBUDGET (QD X d) (opD_uncompressP d)
           (fun r s mo => let '(rc, d') := r in QD X d' s mo /\ dinv d' /\ libinv d' /\ arm_frame d d' /\ 0 <= rc <= 2).
  Proof.
    intros d X Hd Hl Hr HX. eapply mspecL_conseq; [exact (uncompress_mfL X d Hd Hl Hr d)| intros s mo HG; split; [reflexivity| split; [exact HG| exact HX]]|].
    intros [rc d'] s mo [[(D & L & F) Hrc] [HG _]]. cbn in *. split; [exact HG|]. split; [exact D|]. split; [exact L|]. split; [| exact Hrc].
    eapply mfL_arm_frame; [exact F| cbv; discriminate].
  Qed.
End L12.

(* ===================================================================== *)
(** ** R: lockstep (RSimD), generic in the two allocator instances like ZArmsFactsR *)
(* ===================================================================== *)
Section R12.
Context {S1 S2 P1 P2 : Type}.
Variables (step1 step2 : node -> Model -> resp -> Model -> list event -> Prop).
Variables (Phi1 Phi2 : node -> Model -> Prop).
Hypothesis sub1 : forall n mo r mo' e, ~ nf_node n -> step1 n mo r mo' e -> nstep n mo r mo' e.
Hypothesis same1 : forall n mo r e, ~ nf_node n -> nstep n mo r mo e -> step1 n mo r mo e.
Hypothesis io1 : forall n mo r mo' e, io_node n -> nstep n mo r mo' e -> step1 n mo r mo' e.
Hypothesis sub2 : forall n mo r mo' e, ~ nf_node n -> step2 n mo r mo' e -> nstep n mo r mo' e.
Hypothesis same2 : forall n mo r e, ~ nf_node n -> nstep n mo r mo e -> step2 n mo r mo e.
Hypothesis io2 : forall n mo r mo' e, io_node n -> nstep n mo r mo' e -> step2 n mo r mo' e.
Variables (get1 : S1 -> stdout_st) (set1 : stdout_st -> S1 -> S1).
Variables (get2 : S2 -> stdout_st) (set2 : stdout_st -> S2 -> S2).
Variables (malloc1 : Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M S1 (option P1)) (malloc2 : Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M S2 (option P2)).
Variables (free1 : P1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M S1 unit) (free2 : P2 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M S2 unit).
Variable RX : list (P1 * P2 * Z) -> rel S1 S2.
Hypothesis HXget : forall X s1 mo1 s2 mo2, RX X s1 mo1 s2 mo2 -> get1 s1 = get2 s2.
Hypothesis HXset : forall X s1 mo1 s2 mo2 v, RX X s1 mo1 s2 mo2 -> RX X (set1 v s1) mo1 (set2 v s2) mo2.
Hypothesis HXperm : forall X Y s1 mo1 s2 mo2, Permutation.Permutation X Y -> RX X s1 mo1 s2 mo2 -> RX Y s1 mo1 s2 mo2.
(** J3 (e): RSimD's capacity laws, one record (RSimD.CapLaws; True at U / P) *)
Context {RXcap : list (P1 * P2 * Z) -> Z -> Prop}.
Context {CAP : Z -> list (P1 * P2 * Z) -> list (N * (P1 * P2 * Z)) -> list (P1 * P2 * Z) -> Prop}.
Context {LROOM : nat -> Z -> Prop}.
Hypothesis HM : forall X n, 0 <= n <= REQMAXD -> RXcap X n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.RSim.rsim step1 step2 nexit nexit Phi1 Phi2 (RX X) (malloc1 n) (malloc2 n) (QM RX X n).
Variable CL : CapLaws RXcap CAP LROOM.
Hypothesis HF : forall X p q n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.RSim.rsim step1 step2 nexit nexit Phi1 Phi2 (RX ((p, q, n) :: X)) (free1 p) (free2 q) (fun _ _ => RX X).
Hypothesis LOGC2 : LOGC2_stmt.
Hypothesis LOGU2 : LOGU2_stmt.

#[local] Abbreviation RSD := (RSimD.RSD (CAP:=CAP) (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX).
(** ... at the room frame's instance (RSimD.CAPr) *)
#[local] Abbreviation RSDr k := (RSimD.RSD (CAP:=CAPr (CAP:=CAP) (LROOM:=LROOM) k) (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX).
#[local] Abbreviation KILL1 := (z_killD (zkillD_def malloc1 free1) (zkillD_inf malloc1 free1)).
#[local] Abbreviation KILL2 := (z_killD (zkillD_def malloc2 free2) (zkillD_inf malloc2 free2)).

(** a zmodel entry point with library-sized requests, at most [K] grants per call, in lockstep: room [k] to room [k - K] *)
Lemma zliftD_reqRk {A} K (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A) :
  log_reqsN K req garb m -> forall E (w : dstate (P1 * P2) zt zobj) k, 0 <= K <= k -> LROOM (length (d_blocks w)) k ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat (CAP:=CAP) step1 step2 Phi1 Phi2 RX E w (ZHooksD.zliftD malloc1 free1 req garb m) (ZHooksD.zliftD malloc2 free2 req garb m)
    (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) (k - K)).
Proof. exact (zliftD_Rk step1 step2 Phi1 Phi2 malloc1 malloc2 free1 free2 RX HXperm HM CL HF K req garb m). Qed.

(** the concrete kills and [keepD] in lockstep (at CAP, and at the frame's CAPr) *)
Lemma killD_R kind p n : RSD (KILL1 kind p n) (KILL2 kind p n).
Proof. exact (killD_RG step1 step2 Phi1 Phi2 malloc1 malloc2 free1 free2 RX HXperm CL HF kind p n). Qed.
Lemma killD_Rr k : 0 <= k -> forall kind p n, RSDr k (KILL1 kind p n) (KILL2 kind p n).
Proof. intros Hk. exact (killD_RG step1 step2 Phi1 Phi2 malloc1 malloc2 free1 free2 RX HXperm (CL_r CL k Hk) HF). Qed.

Ltac atom12 :=
  idtac;
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hput _ _ _ _ _) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hput _ _ _ _ _) _ => eapply dsl_hput_R; hyps
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (stageD _ _) (stageD _ _) _ => eapply stageD_R; hyps
  | |- _ => gratom_prim
  end.

Lemma keepD_R kind p : RSD (keepD malloc1 free1 kind p) (keepD malloc2 free2 kind p).
Proof.
  pose proof RSimD.Lz_req as HLz. pose proof killD_R as HK.
  unfold keepD. destruct p as [|b p']; [apply RSD_ret'|]. grsolve_with atom12.
Qed.
Lemma keepD_Rr k : 0 <= k -> forall kind p, RSDr k (keepD malloc1 free1 kind p) (keepD malloc2 free2 kind p).
Proof.
  intros Hk kind p. pose proof RSimD.Lz_req as HLz. pose proof (CL_r CL k Hk) as CLr. pose proof (killD_Rr k Hk) as HK.
  unfold keepD. destruct p as [|b p']; [apply RSD_ret'|]. grsolve_with atom12.
Qed.

Ltac atom12k :=
  idtac;
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (keepD _ _ _ _) (keepD _ _ _ _) _ => first [apply keepD_R| apply keepD_Rr; lia]
  | |- _ => atom12
  end.
(** the room chain's budgeted atoms (the library entry points of ops 1 / 2) and its frame set-up *)
Ltac atom12p :=
  idtac;
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (ZHooksD.zliftD _ _ _ _ (fun hk => if ?b then _ else _)) _ _ => destruct b; atom12p
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (ZHooksD.zliftD _ _ _ _ _) (ZHooksD.zliftD _ _ _ _ _) _ =>
      let k := gproom_k in
      first [ eapply (zliftD_reqRk 5 _ _ _ (proj1 LOGC2 _ _ _) _ _ k); [lia| eassumption]
            | eapply (zliftD_reqRk 5 _ _ _ (proj1 (LOGC_of_C2 LOGC2) _ _) _ _ k); [lia| eassumption]
            | eapply (zliftD_reqRk 2 _ _ _ (proj1 LOGU2 _ _ _) _ _ k); [lia| eassumption] ]
  end.
Ltac fsetup12 k := pose proof (CL_r CL k ltac:(lia)) as CLr; pose proof (killD_Rr k ltac:(lia)) as HK.

(** op 1 and op 2 run in lockstep with themselves, from room for one call's grants *)
Theorem compress_Rk : forall E (w : dstate (P1 * P2) zt zobj) k, 5 <= k -> LROOM (length (d_blocks w)) k ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat (CAP:=CAP) step1 step2 Phi1 Phi2 RX E w (opD_compress malloc1 free1 get1 set1) (opD_compress malloc2 free2 get2 set2)
    (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) (k - 5)).
Proof. intros E w k Hk HR. pose proof RSimD.Lz_req as HLz. unfold opD_compress. gpchain atom12p fsetup12 atom12k. Qed.
Theorem uncompress_Rk : forall E (w : dstate (P1 * P2) zt zobj) k, 2 <= k -> LROOM (length (d_blocks w)) k ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat (CAP:=CAP) step1 step2 Phi1 Phi2 RX E w (opD_uncompress malloc1 free1 get1 set1) (opD_uncompress malloc2 free2 get2 set2)
    (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) (k - 2)).
Proof. intros E w k Hk HR. pose proof RSimD.Lz_req as HLz. unfold opD_uncompress. gpchain atom12p fsetup12 atom12k. Qed.
End R12.

(** THE [ar_step] FIELDS for ops 1 / 2 at the PState instance (room is free there: EquivD.CL_P) *)
Theorem compress_RP : LOGC2_stmt -> RSDP opD_compressP opD_compressP.
Proof.
  intros L1 E w. eapply RSDat_room_eqA.
  exact (compress_Rk nstep nstep PhiP PhiP sub1 same1 io1 sub1 same1 io1 ps_so set_so_ps ps_so set_so_ps raw_malloc raw_malloc raw_free raw_free
           RXP RXP_get RXP_set RXP_perm malloc_pairC CL_P free_pair L1 E w 5 ltac:(lia) I).
Qed.
Theorem uncompress_RP : LOGU2_stmt -> RSDP opD_uncompressP opD_uncompressP.
Proof.
  intros L2 E w. eapply RSDat_room_eqA.
  exact (uncompress_Rk nstep nstep PhiP PhiP sub1 same1 io1 sub1 same1 io1 ps_so set_so_ps ps_so set_so_ps raw_malloc raw_malloc raw_free raw_free
           RXP RXP_get RXP_set RXP_perm malloc_pairC CL_P free_pair L2 E w 2 ltac:(lia) I).
Qed.
