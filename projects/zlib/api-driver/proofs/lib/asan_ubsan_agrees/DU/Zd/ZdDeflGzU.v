(*              (Part D E7.3,           ): deflate() with the header record (DeflateGz.deflate_core_g, the model the
   statements run) is deflate() at a Z_NULL gzhead (Deflate.deflate_core, what D6U's run computes) whenever the state's
   gzhead is 0 and no gzip header state is pending (srep_def's dsk_legal excludes 69 / 73 / 91 / 103). A zlib stream
   (wrap +-1) never has a nonzero gzhead: deflateSetHeader refuses unless wrap = 2. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees DeflateLz Deflate GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DslModelEq.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtKeepD.
Local Open Scope Z_scope.

Lemma gzhead_flush_pending : forall s, ds_gzhead (flush_pending s) = ds_gzhead s.
Proof. intros s. exact (ZtKeepD.gzk_flush_pending s). Qed.

(** a header step leaves the state busy (DslModelEq's header facts) *)
Lemma status_zlib_header : forall s s', deflate_zlib_header s = (s', None) -> ds_status s' = BUSY_STATE.
Proof. intros s s' E. pose proof (proj2 (DslModelEq.deflate_zlib_header_facts s)) as H. rewrite E in H. exact H. Qed.

Lemma status_gzip_header : forall s s', deflate_gzip_header s = (s', None) -> ds_status s' = BUSY_STATE.
Proof. intros s s' E. pose proof (proj2 (DslModelEq.deflate_gzip_header_facts s)) as H. rewrite E in H. exact H. Qed.

Theorem deflate_core_g_null : forall gzh s f, ds_gzhead s = 0 ->
  ds_status s <> EXTRA_STATE -> ds_status s <> NAME_STATE -> ds_status s <> COMMENT_STATE -> ds_status s <> HCRC_STATE ->
  deflate_core_g gzh s f = deflate_core s f.
Proof.
  intros gzh s f G0 N1 N2 N3 N4.
  unfold deflate_core_g, deflate_core. cbv zeta.
  destruct (deflateStateCheck s || (Z_BLOCK <? f) || (f <? 0)); [reflexivity|].
  destruct ((ds_status s =? FINISH_STATE) && negb (f =? Z_FINISH)); [reflexivity|].
  destruct (cs_avail_out (ds_strm s) =? 0); [reflexivity|].
  (* the pending / no-progress prefix: the same on both sides; it keeps gzhead and status *)
  match goal with |- (match ?e with (_, _) => _ end) = _ => destruct e as [s2 r2] eqn:EP end.
  destruct r2 as [rc|]; [reflexivity|].
  assert (K2 : ds_gzhead s2 = ds_gzhead s /\ ds_status s2 = ds_status s).
  { clear - EP. revert EP.
    repeat match goal with |- context [if ?c then _ else _] => destruct c end;
      intros EP; try (unfold err_return in EP; discriminate EP);
      injection EP as <-; split;
      first [ reflexivity | rewrite gzhead_flush_pending; reflexivity | rewrite DslModelEq.status_flush_pending; reflexivity ]. }
  destruct ((ds_status s2 =? FINISH_STATE) && negb (cs_avail_in (ds_strm s2) =? 0)); [reflexivity|].
  set (s3 := if (ds_status s2 =? INIT_STATE) && (ds_wrap s2 =? 0) then set_status s2 BUSY_STATE else s2).
  assert (K3 : ds_gzhead s3 = ds_gzhead s /\ (ds_status s3 = BUSY_STATE \/ ds_status s3 = ds_status s)).
  { unfold s3. destruct ((ds_status s2 =? INIT_STATE) && (ds_wrap s2 =? 0)).
    - split; [exact (proj1 K2) | left; reflexivity].
    - split; [exact (proj1 K2) | right; exact (proj2 K2)]. }
  clearbody s3.
  (* the zlib header *)
  match goal with |- (match ?e with (_, _) => _ end) = _ => destruct e as [s4 r4] eqn:EZ end.
  destruct r4 as [rc|]; [reflexivity|].
  assert (K4 : ds_gzhead s4 = ds_gzhead s /\ (ds_status s4 = BUSY_STATE \/ ds_status s4 = ds_status s)).
  { revert EZ. destruct (ds_status s3 =? INIT_STATE); intros EZ.
    - pose proof (ZtKeepD.gzk_deflate_zlib_header s3) as GZ. rewrite EZ in GZ. cbn [fst] in GZ. unfold ZtKeepD.gzk in GZ.
      split; [rewrite GZ; exact (proj1 K3) | left; exact (status_zlib_header s3 s4 EZ)].
    - injection EZ as <-. exact K3. }
  (* the gzip header, at a Z_NULL gzhead *)
  assert (G4 : ds_gzhead s4 = 0) by (rewrite (proj1 K4); exact G0).
  rewrite (deflate_gzip_header_g_null gzh s4 G4).
  match goal with |- (match ?e with (_, _) => _ end) = _ => destruct e as [s5 r5] eqn:EG end.
  destruct r5 as [rc|]; [reflexivity|].
  assert (K5 : ds_status s5 = BUSY_STATE \/ ds_status s5 = ds_status s).
  { revert EG. destruct (ds_status s4 =? GZIP_STATE); intros EG.
    - left. exact (status_gzip_header s4 s5 EG).
    - injection EG as <-. exact (proj2 K4). }
  (* the four header-record states are not pending *)
  assert (X1 : (ds_status s5 =? EXTRA_STATE) = false)
    by (apply Z.eqb_neq; unfold BUSY_STATE, EXTRA_STATE in *; clear - K5 N1; lia).
  assert (X2 : (ds_status s5 =? NAME_STATE) = false)
    by (apply Z.eqb_neq; unfold BUSY_STATE, NAME_STATE in *; clear - K5 N2; lia).
  assert (X3 : (ds_status s5 =? COMMENT_STATE) = false)
    by (apply Z.eqb_neq; unfold BUSY_STATE, COMMENT_STATE in *; clear - K5 N3; lia).
  assert (X4 : (ds_status s5 =? HCRC_STATE) = false)
    by (apply Z.eqb_neq; unfold BUSY_STATE, HCRC_STATE in *; clear - K5 N4; lia).
  unfold deflate_extra_state, deflate_name_state, deflate_comment_state, deflate_hcrc_state.
  rewrite X1; cbn [negb]. rewrite X2; cbn [negb]. rewrite X3; cbn [negb]. rewrite X4; cbn [negb].
  reflexivity.
Qed.

Lemma set_gzhead_same : forall s, set_gzhead s (ds_gzhead s) = s.
Proof. intros []; reflexivity. Qed.

(** the call as the statements run it, at a Z_NULL gzhead: the run D6U computes, on the call's stream *)
Corollary deflate_gm_null : forall gzh ds zc f, ds_gzhead ds = 0 ->
  ds_status ds <> EXTRA_STATE -> ds_status ds <> NAME_STATE -> ds_status ds <> COMMENT_STATE -> ds_status ds <> HCRC_STATE ->
  deflate_gm gzh ds zc f =
    (fst (deflate_core (set_strm ds (cstrm_of_call zc)) f),
     zret_of_cs (ds_strm (fst (deflate_core (set_strm ds (cstrm_of_call zc)) f)))
                (snd (deflate_core (set_strm ds (cstrm_of_call zc)) f))).
Proof.
  intros gzh ds zc f G0 N1 N2 N3 N4. unfold deflate_gm. cbv zeta.
  rewrite (deflate_core_g_null gzh (set_strm ds (cstrm_of_call zc)) f G0 N1 N2 N3 N4).
  destruct (deflate_core _ _); reflexivity.
Qed.
