(* ZG copy of                    (pc-inflate           , the UWS widening to raw / gzip / auto-detect,           +       ): Requires of the congruence cluster point at ZG; see                    for what is widened. *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import Inftrees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import InflateFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import InftreesCoverage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import AdlerModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefInflateSafeD.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefInflateSafeT.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefInflateSafeH.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefInflateSafeK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZG Require Import RefInflateEqD.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Ltac rstep lem := aflat; eapply RES2_step2; [apply lem | apply lem |]; cbv beta iota.
Ltac rstepr := aflat; eapply RES2_step2; [reflexivity | reflexivity |]; cbv beta iota.
Ltac rfin_run := cbn [RES2]; split; [reflexivity|].

Ltac rlast := unfold us, uc, ur; cbv beta iota delta [w_s w_c w_r wset_s wset_c wset_r]; rfin_run.
(* ZG: W5 is now WFL (is_wrap s) (is_flags s) and F0 the gzip-mode clause gzb mode = true -> W67 wrap. *)
Ltac mode_ne := first [ discriminate | (match goal with H : is_mode ?s = _ |- _ => rewrite H; discriminate end) ].
Ltac gz_ne F0 := first [ (intros X; discriminate X)
                       | (match goal with H : is_mode ?s = _ |- _ => rewrite H; intros X; discriminate X end)
                       | exact F0
                       | (match goal with H : is_mode ?s = _ |- _ => rewrite H; exact F0 end) ].
Ltac uw0 W5 F0 := apply UW_intro0; unfold fixedtables; sacc; [exact W5 | mode_ne | mode_ne | gz_ne F0].
Ltac wmid E W5 F0 := apply WMID_mk; [ieq_close E | uw0 W5 F0].
Ltac notHB HU E W5 F0 := destruct (UW_notHB _ _ _ HU ltac:(rewrite E; first [discriminate | congruence])
  ltac:(rewrite E; first [discriminate | congruence]) ltac:(rewrite E; first [discriminate | congruence])) as [W5 F0].

Ltac lits := repeat (first [ progress change (Z.land 5 4 =? 0) with false | progress change (Z.land 5 2 =? 0) with true
                            | progress change (Z.land 5 1 =? 0) with false | progress change (5 =? 0) with false
                            | progress change (0 =? 0) with true ]); cbn [negb andb orb].
Ltac nrm s1 s2 W5 F0 := unfold fixedtables; sacc; ieq_rw s1 s2; lits.
(* ZG: at wrap 5 / 6 / 7 (W : W567 wrap) the wrap tests read as at wrap 5 *)
Ltac nrm5 s1 s2 W := unfold fixedtables; sacc; ieq_rw s1 s2; rewrite ?(W567_eq0 _ W), ?(W567_land4 _ W); lits.

Ltac rlock SF := eapply RES2_bind_lock; [apply SFREE_LOCK; apply SF | | |].

(* ZG: zlib / gzip past the header (W567, flags set) or raw (wrap 0, flags -1) *)
Lemma WFL_split : forall w f, WFL w f -> w <> 0 -> W567 w /\ f <> -1.
Proof. intros w f [X|[W _]] N; [exact X | exfalso; exact (N W)]. Qed.

Section Simple.
  Variable iv : ivariant.
  Variable flush : Z.

  Lemma arm_BAD_cong : forall F, arm_cong BAD F arm_BAD.
  Proof.
    intros F s1 s2 c r _ E HQ HU. unfold arm_BAD. apply RES2_sfree; [|exact HQ|exact HU].
    apply SFREE_bind; [apply SFREE_ur; intros; split; reflexivity | intros; apply SFREE_leave].
  Qed.
  Lemma arm_DONE_cong : forall M F, arm_cong M F arm_DONE.
  Proof.
    intros M F s1 s2 c r _ E HQ HU. unfold arm_DONE. apply RES2_sfree; [|exact HQ|exact HU].
    apply SFREE_bind; [apply SFREE_ur; intros; split; reflexivity | intros; apply SFREE_leave].
  Qed.
  Lemma arm_MEM_cong : forall F, arm_cong MEM F arm_MEM.
  Proof. intros F s1 s2 c r _ E HQ HU. unfold arm_MEM. apply RES2_return. apply WMID_mk; assumption. Qed.
  Lemma arm_SYNC_cong : forall F, arm_cong SYNC F arm_SYNC.
  Proof. intros F s1 s2 c r _ E HQ HU. unfold arm_SYNC. apply RES2_return. apply WMID_mk; assumption. Qed.

  Lemma arm_LIT_cong : arm_cong LIT FTrue arm_LIT.
  Proof.
    intros s1 s2 c r _ E HQ HU. notHB HU E W5 F0.
    pose proof HQ as HQ0. ieq_open HQ E. unfold arm_LIT.
    rstep gr_eq. destruct (ir_left r =? 0).
    { apply RES2_leave. apply WMID_mk; [exact HQ0 | exact HU]. }
    rstep gs_eq. ieq_rw s1 s2.
    rstep uc_eq. rstep ur_eq. unfold set_mode, us. cbn [w_s w_c w_r wset_s]. rfin_run. wmid E W5 F0.
  Qed.

  (* ZG: LENGTH skips at wrap 0 (raw) and also runs the gzip trailer's length check (flags <> 0): hold and total
     are shared. *)
  Lemma arm_LENGTH_cong : forall M F, M <> HEAD -> M <> BAD -> M <> FLAGS -> arm_cong M F arm_LENGTH.
  Proof.
    intros M F NH NB NF s1 s2 c r _ E HQ HU. notHB HU E W5 F0.
    pose proof HQ as HQ0. ieq_open HQ E. unfold arm_LENGTH.
    rstep gs_eq. ieq_rw s1 s2.
    destruct (Z.eqb_spec (is_wrap s1) 0) as [W0|W0]; cbn [negb andb].
    { rstep aret_eq. unfold set_mode. rstep us_eq.
      apply (arm_DONE_cong DONE FTrue); [exact I | reflexivity | ieq_close E | uw0 W5 F0]. }
    destruct (WFL_split _ _ W5 W0) as [W5' Fs].
    destruct (negb (is_flags s1 =? 0)).
    - aflat. rlock SFREE_NEEDBITS; [exact HQ0 | exact HU |]. intros [] r1 HU1 _. cbv beta. aflat.
      unfold HOLD. rstep gr_eq. rstep gs_eq. nrm5 s1 s2 W5'.
      match goal with |- context [if ?cnd then _ else _] => destruct cnd end.
      + unfold go_bad, set_msg, set_mode. rstep uc_eq. rstep us_eq. rstep aret_eq. apply RES2_ret. wmid E W5 F0.
      + unfold INITBITS. rstep ur_eq. rstep aret_eq. unfold set_mode. rstep us_eq.
        apply (arm_DONE_cong DONE FTrue); [exact I | reflexivity | ieq_close E | uw0 W5 F0].
    - rstep aret_eq. unfold set_mode. rstep us_eq.
      apply (arm_DONE_cong DONE FTrue); [exact I | reflexivity | ieq_close E | uw0 W5 F0].
  Qed.

  (* ZG: CHECK skips at wrap 0 (raw); at wrap 5, 6 or 7 the check is live (flags <> -1) and its update reads the
     shared flags. *)
  Ltac chk_bad E W5 F0 :=
    unfold go_bad, set_msg, set_mode; rstep uc_eq; rstep us_eq; rstep aret_eq; apply RES2_ret; wmid E W5 F0.
  Ltac chk_ok E W5 F0 :=
    unfold INITBITS; rstep ur_eq; rstep aret_eq; unfold set_mode; rstep us_eq;
    apply (arm_LENGTH_cong LENGTH FTrue); [discriminate | discriminate | discriminate | exact I | reflexivity
                                           | ieq_close E | uw0 W5 F0].
  Lemma arm_CHECK_cong : arm_cong CHECK FTrue arm_CHECK.
  Proof.
    intros s1 s2 c r _ E HQ HU. notHB HU E W5 F0.
    pose proof HQ as HQ0. ieq_open HQ E. unfold arm_CHECK.
    rstep gs_eq. ieq_rw s1 s2.
    destruct (Z.eqb_spec (is_wrap s1) 0) as [W0|W0]; cbn [negb].
    { rstep aret_eq. unfold set_mode. rstep us_eq.
      apply (arm_LENGTH_cong LENGTH FTrue); [discriminate | discriminate | discriminate | exact I | reflexivity
                                             | ieq_close E | uw0 W5 F0]. }
    destruct (WFL_split _ _ W5 W0) as [W5' Fs]. specialize (Qcheck Fs).
    aflat. rlock SFREE_NEEDBITS; [exact HQ0 | exact HU |]. intros [] r1 HU1 _. cbv beta. aflat.
    rstep gr_eq. rstep ur_eq. rstep uc_eq. rstep us_eq. rstep gs_eq. unfold UPDATE_CHECK_bytes. nrm5 s1 s2 W5'.
    destruct (wrap32 (ir_out r1 - ir_left r1) =? 0); cbn [negb].
    - rstep aret_eq. rstep ur_eq. unfold HOLD. rstep gr_eq. rstep gs_eq. nrm5 s1 s2 W5'.
      match goal with |- context [if ?cnd then _ else _] => destruct cnd end;
        first [ solve [chk_bad E W5 F0] | solve [chk_ok E W5 F0] ].
    - rstepr. unfold set_adler_check. rstep us_eq. rstep uc_eq. rstep ur_eq. unfold HOLD. rstep gr_eq. rstep gs_eq. nrm5 s1 s2 W5'.
      match goal with |- context [if ?cnd then _ else _] => destruct cnd end;
        first [ solve [chk_bad E W5 F0] | solve [chk_ok E W5 F0] ].
  Qed.

  Lemma arm_TYPEDO_cong : forall M, M = TYPE \/ M = TYPEDO -> arm_cong M FTrue (arm_TYPEDO iv flush).
  Proof.
    intros M HM s1 s2 c r _ E HQ HU.
    assert (NH : M <> HEAD) by (destruct HM as [-> | ->]; discriminate).
    assert (NB : M <> BAD) by (destruct HM as [-> | ->]; discriminate).
    assert (NF : M <> FLAGS) by (destruct HM as [-> | ->]; discriminate).
    notHB HU E W5 F0. pose proof HQ as HQ0.
    assert (E' : is_mode s1 = TYPE \/ is_mode s1 = TYPEDO) by (rewrite E; exact HM).
    clear E HM. destruct E' as [E|E]; ieq_open HQ E; unfold arm_TYPEDO.
    all: rstep gs_eq; nrm s1 s2 W5 F0.
    all: destruct (negb (is_last s1 =? 0)).
    1,3: rlock SFREE_BYTEBITS; [exact HQ0 | exact HU |]; intros [] r1 HU1 _; cbv beta;
         unfold set_mode; rlast; wmid E W5 F0.
    all: rlock SFREE_NEEDBITS; [exact HQ0 | exact HU |]; intros [] r1 HU1 _; cbv beta.
    all: unfold BITS at 1; rstep gr_eq; rstep us_eq; unfold DROPBITS at 1; rstep ur_eq; unfold BITS at 1; rstep gr_eq.
    all: destruct (BITSv _ 2 =? 0); [|destruct (BITSv _ 2 =? 1); [|destruct (BITSv _ 2 =? 2)]].
    all: unfold set_mode, go_bad, set_msg, set_mode, DROPBITS.

    1,5: rstep us_eq; rstep aret_eq; rlast; wmid E W5 F0.

    1,4: rstep us_eq; rstep us_eq; destruct (iv_flush_exits iv && (flush =? Z_TREES));
         [ rstep ur_eq; apply RES2_leave; wmid E W5 F0 | rstep aret_eq; rlast; wmid E W5 F0 ].

    1,3: rstep us_eq; rstep aret_eq; rlast; wmid E W5 F0.

    all: rstep uc_eq; rstep us_eq; rstep aret_eq; rlast; wmid E W5 F0.
  Qed.

  Lemma arm_TYPE_cong : arm_cong TYPE FTrue (arm_TYPE iv flush).
  Proof.
    intros s1 s2 c r _ E HQ HU. unfold arm_TYPE.
    destruct (iv_flush_exits iv && ((flush =? Z_BLOCK) || (flush =? Z_TREES))).
    - apply RES2_leave. apply WMID_mk; assumption.
    - apply (arm_TYPEDO_cong TYPE (or_introl eq_refl) s1 s2 c r I E HQ HU).
  Qed.

  Lemma arm_COPY_cong : arm_cong COPY FTrue arm_COPY.
  Proof.
    intros s1 s2 c r _ E HQ HU. notHB HU E W5 F0. pose proof HQ as HQ0. ieq_open HQ E. unfold arm_COPY.
    rstep gs_eq. nrm s1 s2 W5 F0.
    destruct (negb (is_length s1 =? 0)).
    - rstep gr_eq.
      match goal with |- context [if ?cnd then aleave else _] => destruct cnd end.
      + apply RES2_leave. apply WMID_mk; [exact HQ0 | exact HU].
      + rstep uc_eq. rstep ur_eq. rlast. wmid E W5 F0.
    - unfold set_mode. rlast. wmid E W5 F0.
  Qed.

  Lemma arm_COPY__cong : arm_cong COPY_ FTrue arm_COPY_.
  Proof.
    intros s1 s2 c r _ E HQ HU. notHB HU E W5 F0. pose proof HQ as HQ0. ieq_open HQ E. unfold arm_COPY_, set_mode.
    rstep us_eq. apply arm_COPY_cong; [exact I | reflexivity | ieq_close E | uw0 W5 F0].
  Qed.

  Lemma arm_STORED_cong : arm_cong STORED FTrue (arm_STORED iv flush).
  Proof.
    intros s1 s2 c r _ E HQ HU. notHB HU E W5 F0. pose proof HQ as HQ0. ieq_open HQ E. unfold arm_STORED.
    rlock SFREE_BYTEBITS; [exact HQ0 | exact HU |]; intros [] r1 HU1 _; cbv beta.
    rlock SFREE_NEEDBITS; [exact HQ0 | exact HU1 |]; intros [] r2 HU2 _; cbv beta.
    unfold HOLD. rstep gr_eq.
    match goal with |- context [if ?cnd then _ else _] => destruct cnd end.
    - unfold go_bad, set_msg, set_mode. rstep uc_eq. rlast. wmid E W5 F0.
    - rstep us_eq. unfold INITBITS. rstep ur_eq. unfold set_mode at 1. rstep us_eq.
      destruct (iv_flush_exits iv && (flush =? Z_TREES)).
      + apply RES2_leave. wmid E W5 F0.
      + apply arm_COPY__cong; [exact I | reflexivity | ieq_close E | uw0 W5 F0].
  Qed.

  Lemma arm_DICT_cong : arm_cong DICT FTrue (arm_DICT iv flush).
  Proof.
    intros s1 s2 c r _ E HQ HU. notHB HU E W5 F0. pose proof HQ as HQ0. ieq_open HQ E. unfold arm_DICT.
    rstep gs_eq. nrm s1 s2 W5 F0.
    destruct (is_havedict s1 =? 0).
    - rstep amodify_eq. unfold RESTORE. cbn [w_s w_c w_r]. apply RES2_return. wmid E W5 F0.
    - unfold set_adler_check. rstep us_eq. rstep uc_eq. unfold set_mode at 1. rstep us_eq.
      apply arm_TYPE_cong; [exact I | reflexivity | ieq_close E | uw0 W5 F0].
  Qed.

  Lemma arm_DICTID_cong : arm_cong DICTID FTrue (arm_DICTID iv flush).
  Proof.
    intros s1 s2 c r _ E HQ HU. notHB HU E W5 F0. pose proof HQ as HQ0. ieq_open HQ E. unfold arm_DICTID.
    rlock SFREE_NEEDBITS; [exact HQ0 | exact HU |]; intros [] r1 HU1 _; cbv beta.
    unfold HOLD. rstep gr_eq. unfold set_adler_check. rstep us_eq. rstep uc_eq. unfold INITBITS. rstep ur_eq.
    unfold set_mode at 1. rstep us_eq.
    apply arm_DICT_cong; [exact I | reflexivity | ieq_close E | uw0 W5 F0].
  Qed.
End Simple.

Lemma UW_bad : forall s s' c r r', UW s c r -> is_wrap s' = is_wrap s -> is_flags s' = is_flags s -> is_mode s' = BAD ->
  ir_put r' = ir_put r -> ir_out r' = ir_out r -> UW s' c r'.
Proof.
  intros s s' c r r' (W & G & F) Ew Ef Em Ep Eo. split; [rewrite Ew; exact W|]. rewrite Em.
  split; [intros X; discriminate X|].
  rewrite Ef, Ep, Eo, Ew. destruct F as [(F & _ & _)|(F & _ & P & O)];
    [left; split; [exact F | split; discriminate] | right]. repeat split; try assumption.
  right; left; reflexivity.
Qed.

(* ZG: a header step from HEAD or FLAGS (flags -1, no output yet) that keeps wrap and flags and lands in HEAD, BAD
   or FLAGS with the same output registers *)
Lemma UW_hdr : forall s s' c r r' m, UW s c r -> (is_mode s = HEAD \/ is_mode s = FLAGS) ->
  is_wrap s' = is_wrap s -> is_flags s' = is_flags s -> is_mode s' = m -> (m = HEAD \/ m = BAD \/ m = FLAGS) ->
  (gzb m = true -> W67 (is_wrap s)) -> ir_put r' = ir_put r -> ir_out r' = ir_out r -> UW s' c r'.
Proof.
  intros s s' c r r' m (W & _ & [(_ & NH & NF)|(F & _ & P & O)]) HM Ew Ef Em Hm G Ep Eo.
  - exfalso. destruct HM as [HM|HM]; [exact (NH HM) | exact (NF HM)].
  - split; [rewrite Ew; exact W|]. rewrite Em, Ew. split; [exact G|]. right.
    rewrite Ef, Ep, Eo. split; [exact F|]. split; [exact Hm|]. split; assumption.
Qed.

(* ZG: the FLAGS arm sets the flags from the header word; a state that leaves FLAGS keeps wrap and output
   registers, and if its flags are -1 it went BAD (Z.land (-1) 255 <> 8). *)
Lemma UW_flg : forall s s' c r, UW s c r -> is_mode s = FLAGS -> is_wrap s' = is_wrap s ->
  is_mode s' <> HEAD -> is_mode s' <> FLAGS -> (gzb (is_mode s') = true -> W67 (is_wrap s)) ->
  (is_flags s' = -1 -> is_mode s' = BAD) -> UW s' c r.
Proof.
  intros s s' c r (W & G & [(_ & _ & NF)|(F & _ & P & O)]) E Ew NH NF' G' B.
  - exfalso. exact (NF E).
  - assert (G67 : W67 (is_wrap s)) by (apply G; rewrite E; reflexivity).
    split; [rewrite Ew; exact W|]. rewrite Ew. split; [exact G'|].
    destruct (Z.eq_dec (is_flags s') (-1)) as [Fm|Fn].
    + right. split; [exact Fm|]. split; [right; left; exact (B Fm)|]. split; assumption.
    + left. split; [left; split; [exact (W67_W567 _ G67) | exact Fn]|]. split; assumption.
Qed.

(* ZG: at a gzip header mode past FLAGS the wrap is 6 / 7 and the flags are set *)
Lemma UW_gzarm : forall s c r, UW s c r -> gzb (is_mode s) = true -> is_mode s <> FLAGS ->
  W67 (is_wrap s) /\ is_flags s <> -1.
Proof.
  intros s c r (W & G & [(F & NH & NF)|(Fm & M & _)]) Hg NF'.
  - split; [exact (G Hg)|]. destruct F as [[_ F]|[W0 _]]; [exact F|].
    exfalso. destruct (G Hg) as [X|X]; rewrite W0 in X; discriminate X.
  - exfalso. destruct M as [M|[M|M]]; [rewrite M in Hg; discriminate Hg | rewrite M in Hg; discriminate Hg | exact (NF' M)].
Qed.
Lemma UW_gzi : forall s c r, W67 (is_wrap s) -> is_flags s <> -1 -> is_mode s <> HEAD -> is_mode s <> FLAGS -> UW s c r.
Proof.
  intros s c r G F NH NF. apply UW_intro0; [left; split; [exact (W67_W567 _ G) | exact F] | exact NH | exact NF | intros _; exact G].
Qed.
Ltac uwg G67 Fs := apply UW_gzi; unfold fixedtables; sacc; [exact G67 | exact Fs | mode_ne | mode_ne].
Ltac wmidg E G67 Fs := apply WMID_mk; [ieq_close E | uwg G67 Fs].
Ltac gz_open HU E G67 Fs := destruct (UW_gzarm _ _ _ HU ltac:(rewrite E; reflexivity) ltac:(rewrite E; discriminate)) as [G67 Fs].

Section Head.
  Variable iv : ivariant.

  (* ZG: HEAD at wrap 0 goes to TYPEDO; at wrap 6 / 7 a gzip magic goes to FLAGS; otherwise the zlib header, which
     needs wrap bit 1 (wrap 5 / 7). *)
  Lemma arm_HEAD_cong : arm_cong HEAD FTrue (arm_HEAD iv).
  Proof.
    intros s1 s2 c r _ E HQ HU. pose proof HQ as HQ0.
    pose proof HU as (WK & _ & [(_ & NH & _)|(FM & _ & P0 & O0)]); [exfalso; exact (NH E)|].
    ieq_open HQ E. unfold arm_HEAD.
    rstep gs_eq. ieq_rw s1 s2.
    destruct (Z.eqb_spec (is_wrap s1) 0) as [W0|W0].
    { unfold set_mode. rlast. apply WMID_mk; [ieq_close E|].
      apply UW_intro0; sacc; [right; split; assumption | discriminate | discriminate | intros X; discriminate X]. }
    assert (W5 : W567 (is_wrap s1)) by (destruct WK as [X|X]; [exfalso; exact (W0 X)|exact X]).
    aflat. rlock SFREE_NEEDBITS; [exact HQ0 | exact HU |]. intros [] r1 HU1 _. cbv beta.
    unfold HOLD. rstep gr_eq.
    destruct (negb (Z.land (is_wrap s1) 2 =? 0) && (ir_hold r1 =? 35615)) eqn:GZ.
    { assert (G67 : W67 (is_wrap s1)).
      { apply andb_prop in GZ as [GZ _]. apply W567_land2; [exact W5|].
        destruct (Z.land (is_wrap s1) 2 =? 0); [discriminate GZ | reflexivity]. }
      destruct (is_wbits s1 =? 0); [rstep us_eq | rstep aret_eq].
      all: rstep us_eq; unfold CRC2; rstep us_eq; unfold INITBITS; rstep ur_eq; unfold set_mode; rlast.
      all: apply WMID_mk; [ieq_close E|].
      all: apply (UW_hdr s1 _ c r1 _ FLAGS); [exact HU1 | left; exact E | sacc; reflexivity | sacc; reflexivity
             | sacc; reflexivity | right; right; reflexivity | intros _; exact G67 | reflexivity | reflexivity]. }
    unfold BITS at 1. aflat. rstep gr_eq.
    match goal with |- context [if ?cnd then go_bad _ else _] => destruct cnd end.
    { unfold go_bad, set_msg, set_mode. rstep uc_eq. rlast. apply WMID_mk; [ieq_close E | eapply (UW_bad s1); [exact HU1 | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity]]. }
    unfold BITS at 1. rstep gr_eq.
    destruct (negb (BITSv (ir_hold r1) 4 =? Z_DEFLATED)).
    { unfold go_bad, set_msg, set_mode. rstep uc_eq. rlast. apply WMID_mk; [ieq_close E | eapply (UW_bad s1); [exact HU1 | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity]]. }
    unfold DROPBITS at 1. rstep ur_eq. unfold BITS at 1. rstep gr_eq.
    (* zlib 1.4 (inflate.c l.548-554): the window-size check reads the state first; wbits := len comes after it *)
    rstep gs_eq. sacc. ieq_rw s1 s2.
    match goal with |- context [if ?cnd then go_bad _ else _] => destruct cnd end.
    { unfold go_bad, set_msg, set_mode. rstep uc_eq. rlast. apply WMID_mk; [ieq_close E | eapply (UW_bad s1); [exact HU1 | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity]]. }

    assert (STEP : forall (K : AM unit) ,
      (forall s1' s2', IEQ s1' s2' -> is_wrap s1' = is_wrap s1 -> is_flags s1' = is_flags s1 -> is_mode s1' = HEAD ->
         RES2 (K (mkW s1' c (irset_bits (irset_hold r1 (Z.shiftr (ir_hold r1) 4)) (wrap32 (ir_bits r1 - 4)))))
              (K (mkW s2' c (irset_bits (irset_hold r1 (Z.shiftr (ir_hold r1) 4)) (wrap32 (ir_bits r1 - 4)))))) ->
      RES2 (((if is_wbits s1 =? 0 then us (fun s : inflate_state => iset_wbits s (BITSv (Z.shiftr (ir_hold r1) 4) 4 + 8)) else aret tt);; K)%am
              (mkW s1 c (irset_bits (irset_hold r1 (Z.shiftr (ir_hold r1) 4)) (wrap32 (ir_bits r1 - 4)))))
           (((if is_wbits s1 =? 0 then us (fun s : inflate_state => iset_wbits s (BITSv (Z.shiftr (ir_hold r1) 4) 4 + 8)) else aret tt);; K)%am
              (mkW s2 c (irset_bits (irset_hold r1 (Z.shiftr (ir_hold r1) 4)) (wrap32 (ir_bits r1 - 4)))))).
    { intros K HK. destruct (is_wbits s1 =? 0).
      - rstep us_eq. apply HK; [ieq_close E | sacc; reflexivity | reflexivity | sacc; exact E].
      - rstep aret_eq. apply HK; [exact HQ0 | reflexivity | reflexivity | exact E]. }
    sacc. apply STEP. clear STEP. intros s1' s2' HQ' W5' EF' E'. clear Qmode Qlast Qwrap Qhavedict Qflags Qdmax Qtotal Qhead Qwbits Qwsize Qwhave Qwnext Qwblk Qhold Qbits Qlencode Qdistcode Qnext Qsane Qback Qself QLwin QLlens QLwork QLcodes Qcheck Qwin.
    pose proof HQ' as HQ1. ieq_open HQ' E'.
    unfold aux. destruct (iv_aux iv); cbv iota; [rstep us_eq|rstep aret_eq]; rstep us_eq; unfold set_adler_check; aflat; rstep us_eq; rstep uc_eq;
      unfold HOLD; rstep gr_eq; unfold set_mode; rstep us_eq; unfold INITBITS; rlast;
      match goal with |- context [if ?cnd then DICTID else TYPE] => destruct cnd end;
      (apply WMID_mk; [ ieq_close E' | apply UW_intro0; sacc;
         [left; split; [rewrite W5'; exact W5 | discriminate] | discriminate | discriminate | intros X; discriminate X] ]).
  Qed.
End Head.

(* ZG: the gzip header arms (wrap 6 / 7), last to first: each reads only shared fields (flags, wrap, hold, input),
   and the check, which is live from FLAGS on. *)

Lemma arm_HCRC_cong : arm_cong HCRC FTrue arm_HCRC.
Proof.
  intros s1 s2 c r _ E HQ HU. gz_open HU E G67 Fs.
  pose proof HQ as HQ0. ieq_open HQ E. specialize (Qcheck Fs). unfold arm_HCRC.
  rstep gs_eq. ieq_rw s1 s2.
  destruct (negb (Z.land (is_flags s1) 512 =? 0)).
  - aflat. rlock SFREE_NEEDBITS; [exact HQ0 | exact HU |]. intros [] r1 HU1 _. cbv beta. aflat.
    unfold HOLD. rstep gr_eq. rstep gs_eq. ieq_rw s1 s2.
    match goal with |- context [if ?cnd then _ else _] => destruct cnd end.
    + unfold go_bad, set_msg, set_mode. rstep uc_eq. rstep us_eq. rstep aret_eq. apply RES2_ret. wmidg E G67 Fs.
    + unfold INITBITS. rstep ur_eq. rstep aret_eq. unfold set_adler_check, set_mode. rstep us_eq. rstep uc_eq. rlast.
      wmidg E G67 Fs.
  - rstep aret_eq. unfold set_adler_check, set_mode. rstep us_eq. rstep uc_eq. rlast. wmidg E G67 Fs.
Qed.

(* name_like flag, then K: the scan reads the shared input and registers; the crc update reads the live check *)
Ltac name_like_cong E G67 Fs s1 s2 :=
  unfold name_like; rstep gs_eq; unfold hcrc_on; ieq_rw s1 s2;
  match goal with |- context [if negb (Z.land (is_flags s1) ?fl =? 0) then _ else _] =>
    destruct (negb (Z.land (is_flags s1) fl =? 0)) end;
  [ rstep gr_eq;
    match goal with |- context [if ir_have ?r =? 0 then _ else _] => destruct (ir_have r =? 0) end;
    [ rstep aret_eq; apply RES2_leave; wmidg E G67 Fs
    | rstep aget_eq; cbn [w_c];
      match goal with |- context [scan_zero ?i ?n ?h] => destruct (scan_zero i n h) as [copy len] end;
      match goal with |- context [if ?cnd then crc_input _ else _] => destruct cnd end;
      [ rstepr; sacc | rstep aret_eq ];
      rstep ur_eq;
      (match goal with |- context [if negb (?l =? 0) then aret false else _] => destruct (negb (l =? 0)) end;
       rstep aret_eq; [apply RES2_leave; wmidg E G67 Fs | idtac]) ]
  | rstep aret_eq ].

Lemma arm_COMMENT_cong : arm_cong COMMENT FTrue arm_COMMENT.
Proof.
  intros s1 s2 c r _ E HQ HU. gz_open HU E G67 Fs.
  pose proof HQ as HQ0. ieq_open HQ E. specialize (Qcheck Fs). unfold arm_COMMENT.
  name_like_cong E G67 Fs s1 s2.
  all: unfold set_mode; rstep us_eq; apply arm_HCRC_cong; [exact I | sacc; reflexivity | ieq_close E | uwg G67 Fs].
Qed.

Lemma arm_NAME_cong : arm_cong NAME FTrue arm_NAME.
Proof.
  intros s1 s2 c r _ E HQ HU. gz_open HU E G67 Fs.
  pose proof HQ as HQ0. ieq_open HQ E. specialize (Qcheck Fs). unfold arm_NAME.
  name_like_cong E G67 Fs s1 s2.
  all: rstep us_eq; unfold set_mode; rstep us_eq; apply arm_COMMENT_cong; [exact I | sacc; reflexivity | ieq_close E | uwg G67 Fs].
Qed.

Lemma arm_EXTRA_cong : arm_cong EXTRA FTrue arm_EXTRA.
Proof.
  intros s1 s2 c r _ E HQ HU. gz_open HU E G67 Fs.
  pose proof HQ as HQ0. ieq_open HQ E. specialize (Qcheck Fs). unfold arm_EXTRA.
  rstep gs_eq. unfold hcrc_on. ieq_rw s1 s2.
  destruct (Z.land (is_flags s1) 1024 =? 0) eqn:FX; cbn [negb].
  { rstep aret_eq. rstep us_eq. unfold set_mode. rstep us_eq.
    apply arm_NAME_cong; [exact I | sacc; reflexivity | ieq_close E | uwg G67 Fs]. }
  assert (QL : is_length s2 = is_length s1)
    by (apply Qlength; right; split; [reflexivity | apply Z.eqb_neq; exact FX]).
  ieq_rw s1 s2. rstep gr_eq. cbv zeta.
  match goal with |- context [if negb (?cp =? 0) then _ else _] => destruct (negb (cp =? 0)) end.
  - match goal with |- context [if ?cnd then crc_input _ else _] => destruct cnd end;
      [ rstepr; sacc | rstep aret_eq ].
    all: rstep ur_eq; rstep us_eq; rstep gs_eq; sacc; ieq_rw s1 s2.
    all: match goal with |- context [if negb (?l =? 0) then aret false else _] => destruct (negb (l =? 0)) end.
    all: rstep aret_eq.
    all: first [ (apply RES2_leave; wmidg E G67 Fs)
               | (rstep us_eq; unfold set_mode; rstep us_eq;
                  apply arm_NAME_cong; [exact I | sacc; reflexivity | ieq_close E | uwg G67 Fs]) ].
  - rstep aret_eq. rstep gs_eq. sacc. ieq_rw s1 s2.
    match goal with |- context [if negb (?l =? 0) then aret false else _] => destruct (negb (l =? 0)) end.
    all: rstep aret_eq.
    all: first [ (apply RES2_leave; wmidg E G67 Fs)
               | (rstep us_eq; unfold set_mode; rstep us_eq;
                  apply arm_NAME_cong; [exact I | sacc; reflexivity | ieq_close E | uwg G67 Fs]) ].
Qed.

Lemma arm_EXLEN_cong : arm_cong EXLEN FTrue arm_EXLEN.
Proof.
  intros s1 s2 c r _ E HQ HU. gz_open HU E G67 Fs.
  pose proof HQ as HQ0. ieq_open HQ E. specialize (Qcheck Fs). unfold arm_EXLEN.
  rstep gs_eq. unfold hcrc_on. ieq_rw s1 s2.
  destruct (Z.land (is_flags s1) 1024 =? 0) eqn:FX; cbn [negb].
  { apply Z.eqb_eq in FX.
    rstep aret_eq. unfold set_mode. rstep us_eq.
    apply arm_EXTRA_cong; [exact I | sacc; reflexivity | ieq_close E | uwg G67 Fs]. }
  aflat. rlock SFREE_NEEDBITS; [exact HQ0 | exact HU |]. intros [] r1 HU1 _. cbv beta. aflat.
  unfold HOLD. rstep gr_eq. rstep us_eq.
  match goal with |- context [if ?cnd then CRC2 _ else _] => destruct cnd end;
    [ unfold CRC2; rstep us_eq | rstep aret_eq ].
  all: unfold INITBITS; rstep ur_eq; unfold set_mode; rstep us_eq.
  all: apply arm_EXTRA_cong; [exact I | sacc; reflexivity | ieq_close E | uwg G67 Fs].
Qed.

Lemma arm_OS_cong : arm_cong OS FTrue arm_OS.
Proof.
  intros s1 s2 c r _ E HQ HU. gz_open HU E G67 Fs.
  pose proof HQ as HQ0. ieq_open HQ E. specialize (Qcheck Fs). unfold arm_OS.
  aflat. rlock SFREE_NEEDBITS; [exact HQ0 | exact HU |]. intros [] r1 HU1 _. cbv beta. aflat.
  unfold HOLD. rstep gr_eq. rstep gs_eq. unfold hcrc_on. ieq_rw s1 s2.
  match goal with |- context [if ?cnd then CRC2 _ else _] => destruct cnd end;
    [ unfold CRC2; rstep us_eq | rstep aret_eq ].
  all: unfold INITBITS; rstep ur_eq; unfold set_mode; rstep us_eq.
  all: apply arm_EXLEN_cong; [exact I | sacc; reflexivity | ieq_close E | uwg G67 Fs].
Qed.

Lemma arm_TIME_cong : arm_cong TIME FTrue arm_TIME.
Proof.
  intros s1 s2 c r _ E HQ HU. gz_open HU E G67 Fs.
  pose proof HQ as HQ0. ieq_open HQ E. specialize (Qcheck Fs). unfold arm_TIME.
  aflat. rlock SFREE_NEEDBITS; [exact HQ0 | exact HU |]. intros [] r1 HU1 _. cbv beta. aflat.
  unfold HOLD. rstep gr_eq. rstep gs_eq. unfold hcrc_on. ieq_rw s1 s2.
  match goal with |- context [if ?cnd then CRC4 _ else _] => destruct cnd end;
    [ unfold CRC4; rstep us_eq | rstep aret_eq ].
  all: unfold INITBITS; rstep ur_eq; unfold set_mode; rstep us_eq.
  all: apply arm_OS_cong; [exact I | sacc; reflexivity | ieq_close E | uwg G67 Fs].
Qed.

Lemma arm_FLAGS_cong : arm_cong FLAGS FTrue arm_FLAGS.
Proof.
  intros s1 s2 c r _ E HQ HU.
  assert (G67 : W67 (is_wrap s1)) by (apply (UW_gz _ _ _ HU); rewrite E; reflexivity).
  pose proof HQ as HQ0. ieq_open HQ E. unfold arm_FLAGS.
  aflat. rlock SFREE_NEEDBITS; [exact HQ0 | exact HU |]. intros [] r1 HU1 _. cbv beta. aflat.
  unfold HOLD. rstep gr_eq. rstep us_eq. rstep gs_eq. unfold hcrc_on. sacc. ieq_rw s1 s2.
  destruct (negb (Z.land (swrap32 (ir_hold r1)) 255 =? Z_DEFLATED)) eqn:M8.
  { unfold go_bad, set_msg, set_mode. rstep uc_eq. rlast. apply WMID_mk; [ieq_close E|].
    apply (UW_flg s1 _ _ r1); [exact HU1 | exact E | reflexivity | discriminate | discriminate
                               | intros X; discriminate X | intros _; reflexivity]. }
  destruct (negb (Z.land (swrap32 (ir_hold r1)) 57344 =? 0)).
  { unfold go_bad, set_msg, set_mode. rstep uc_eq. rlast. apply WMID_mk; [ieq_close E|].
    apply (UW_flg s1 _ _ r1); [exact HU1 | exact E | reflexivity | discriminate | discriminate
                               | intros X; discriminate X | intros _; reflexivity]. }
  assert (Fs : swrap32 (ir_hold r1) <> -1) by (intros X; rewrite X in M8; vm_compute in M8; discriminate M8).
  match goal with |- context [if ?cnd then CRC2 _ else _] => destruct cnd end;
    [ unfold CRC2; rstep us_eq | rstep aret_eq ].
  all: unfold INITBITS; rstep ur_eq; unfold set_mode; rstep us_eq.
  all: apply arm_TIME_cong; [exact I | sacc; reflexivity | ieq_close E | uwg G67 Fs].
Qed.
