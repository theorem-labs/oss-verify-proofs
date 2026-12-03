(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_dreset.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and addresses changed; 335 of its 509 lines of code are new or changed and 113 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzW/DReset.v of this fuzz target, with its module paths changed. *)
(* reloc-zl14g5 f71927096b159afc730c4fbd7bfaa1af *)
                                                  
(** * GzW.DReset: deflateResetKeep and deflateReset at any wrap on gzio_fuzzer's image
(* reloc_lits: moved to the unpatched link (inv3) *)

    The source's [deflateResetKeep_spec] (projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_dreset.v) and [deflateResetG_spec] (projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Zg_dresetG.v) (compress_fuzzer's
    link) take [0 <= ds_wrap s <= 1].  The code is the same on gzio's link (port/reloc/gzio: RELOC, +0x24f0), and
    these are their proofs with the other wraps added:
    - a negative wrap (deflate(Z_FINISH) leaves -wrap) is negated first ([rk_wrap]);
    - at wrap 2 the status is GZIP_STATE (57) and strm->adler = crc32(0, Z_NULL, 0) ([GzW.Crc32Null]).
    [deflateReset_eq_any] is the model's deflateReset at any wrap.  The two files they need beyond the gzio kit
    (the source's P/Z_dinit_kit, P/Zg_cfgtab) sit on the compress harness layer; the few lemmas used are
    restated here, the configuration table at gzio's address. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge Arr Cells.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import InitMem Z_kit Z_dview Z_drep Z_dkit Z_trees_iface Z_adler32 F_memset Z_tr_init.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz Deflate RefDeflateInitLib FillWinModel RefDeflSafeI5b.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW Require Import Crc32Null.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Notation wz := (Z_to_bv 64).
Local Notation b0 := (Z_to_bv 8 0).

(* ------------------------------------------------------------------------- *)
(* The model at any wrap                                                     *)
(* ------------------------------------------------------------------------- *)

(** deflateResetKeep's first move on the wrap: a negative one (left by deflate(Z_FINISH)) is negated *)
Definition rk_wrap (s : deflate_state) : deflate_state := if ds_wrap s <? 0 then set_wrap s (- ds_wrap s) else s.

Lemma rk_wrap_range : forall s, - 2 <= ds_wrap s <= 2 -> 0 <= ds_wrap (rk_wrap s) <= 2.
Proof. intros s H. unfold rk_wrap. destruct (Z.ltb_spec (ds_wrap s) 0); dsred; lia. Qed.

Lemma deflateReset_eq_any : forall s, deflateStateCheck s = false ->
  deflateReset s = (LM (tr_init (RK0 (rk_wrap s))), Z_OK).
Proof.
  intros s Hc. unfold rk_wrap. cbv beta zeta delta [deflateReset deflateResetKeep RK0]. rewrite Hc.
  destruct (Z.ltb_spec (ds_wrap s) 0) as [Hw|Hw].
  - replace (ds_wrap (set_pending_out (set_pending (set_strm s (cset_data_type (cset_msg (cset_total_out (cset_total_in (ds_strm s) 0) 0) MSG_NULL) Z_UNKNOWN)) 0) 0) <? 0)
      with true by (symmetry; apply Z.ltb_lt; destruct s; cbn; exact Hw).
    cbv beta iota. change (Z_OK =? 0) with true. cbv beta iota. rewrite lm_init_LM. destruct s. reflexivity.
  - replace (ds_wrap (set_pending_out (set_pending (set_strm s (cset_data_type (cset_msg (cset_total_out (cset_total_in (ds_strm s) 0) 0) MSG_NULL) Z_UNKNOWN)) 0) 0) <? 0)
      with false by (symmetry; apply Z.ltb_ge; destruct s; cbn; exact Hw).
    cbv beta iota. change (Z_OK =? 0) with true. cbv beta iota. rewrite lm_init_LM. reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* Cell lemmas (the source's P/Z_dinit_kit, P/Zh_kit)                       *)
(* ------------------------------------------------------------------------- *)

Lemma rw_cells_recast' : forall m A cs cs', rw_cells psegs m A cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs ->
  rw_cells psegs m A cs'.
Proof.
  intros m A cs cs' [[Hwf Hb] Hw] Hwf' Eb.
  assert (Es : cells_size cs' = cells_size cs).
  { rewrite <- (cells_bytes_length cs' Hwf'), <- (cells_bytes_length cs Hwf), Eb. reflexivity. }
  split; [split|]; [exact Hwf'| rewrite Eb; exact Hb| rewrite Es; exact Hw].
Qed.

Lemma cells_merge44 : forall m A pre (a b : word) post, rw_cells psegs m A (pre ++ C4 a :: C4 b :: post) ->
  rw_cells psegs m A (pre ++ CB 8 (le4 a ++ le4 b) :: post).
Proof.
  intros m A pre a b post H. eapply rw_cells_recast'; [exact H| |].
  - destruct H as [[Hwf _] _]. apply cells_wf_app in Hwf. destruct Hwf as [W1 W2]. apply cells_wf_app. split; [exact W1|].
    cbn [cells_wf cell_wf] in *. split; [rewrite length_app, !length_le4; reflexivity| tauto].
  - rewrite !cells_bytes_app. cbn [cells_bytes cbytes]. rewrite <- !app_assoc. reflexivity.
Qed.

Lemma cells_split8_0 : forall m A pre post, rw_cells psegs m A (pre ++ C8 (wz 0) :: post) ->
  rw_cells psegs m A (pre ++ C4 (wz 0) :: C4 (wz 0) :: post).
Proof.
  intros m A pre post H. eapply rw_cells_recast'; [exact H| |].
  - destruct H as [[Hwf _] _]. apply cells_wf_app in Hwf. destruct Hwf as [W1 W2]. apply cells_wf_app. split; [exact W1|].
    cbn [cells_wf cell_wf] in *. tauto.
  - rewrite !cells_bytes_app. cbn [cells_bytes cbytes]. change (le8 (wz 0)) with (le4 (wz 0) ++ le4 (wz 0)). rewrite <- !app_assoc. reflexivity.
Qed.

Lemma u16s_zero_seq : forall (f : Z -> Z) n s, (forall i, Z.of_nat s <= i < Z.of_nat (s + n) -> f i = 0) ->
  u16s (map (fun i => wz (f i)) (map Z.of_nat (seq s n))) = repeat b0 (2 * n).
Proof.
  intros f n. induction n as [|n IH]; intros s Hf; [reflexivity|].
  cbn [seq map u16s]. rewrite Hf by lia. rewrite (IH (S s)) by (intros i Hi; apply Hf; lia).
  replace (2 * S n)%nat with (2 + 2 * n)%nat by lia. rewrite repeat_app. reflexivity.
Qed.

Local Transparent zseq.
Lemma av16_zero : forall (a : arr) n, 0 <= n -> (forall i, 0 <= i < n -> arr_get a i = 0) ->
  u16s (av16 a n) = repeat b0 (Z.to_nat (2 * n)).
Proof.
  intros a n Hn Hf. unfold av16, zseq. rewrite (u16s_zero_seq (arr_get a) (Z.to_nat n) 0) by (intros i Hi; apply Hf; lia).
  f_equal. lia.
Qed.

Lemma c2_u8arr : forall m A (w : word), rw_cells psegs m A [C2 w] -> u8arr psegs m A (le2 w).
Proof.
  intros m A w [[_ Hb] Hw]. cbn [cells_bytes cbytes] in Hb. rewrite app_nil_r in Hb. cbn [cells_size csize] in Hw.
  split; [exact Hb| rewrite length_le2; exact Hw].
Qed.

Lemma head_cleared : forall m A (a : arr),
  rw_cells psegs m A [CB (Z.to_nat 65534) (repeat (Z_to_bv 8 (0 mod 256)) (Z.to_nat 65534))] ->
  rw_cells psegs m (A + 65534) [C2 (wz 0)] -> arr_len a = 32768 ->
  u16arr psegs m A (av16 (arr_fill (arr_set a (32768 - 1) DeflateState.NIL) 0 (32768 - 1) 0) 32768).
Proof.
  intros m A a H1 H2 LEN. apply u8arr_of_rw_cells in H1. apply c2_u8arr in H2.
  unfold u16arr. rewrite (av16_zero _ 32768) by (first [lia | intros i Hi; apply RefDeflSafeI5b.cleared_get; [exact LEN| exact Hi]]).
  replace (repeat b0 (Z.to_nat (2 * 32768))) with (repeat (Z_to_bv 8 (0 mod 256)) (Z.to_nat 65534) ++ le2 (wz 0)).
  - apply u8arr_app. split; [exact H1|]. rewrite repeat_length. replace (A + Z.of_nat (Z.to_nat 65534)) with (A + 65534) by lia. exact H2.
  - change (le2 (wz 0)) with (repeat b0 2). change (Z_to_bv 8 (0 mod 256)) with b0. rewrite <- repeat_app.
    replace (Z.to_nat (2 * 32768)) with (Z.to_nat 65534 + 2)%nat by lia. reflexivity.
Qed.

Lemma dhead_LM_cleared : forall m L X, ds_hash_size X = 32768 -> dlens X ->
  rw_cells psegs m (dl_Ah L) [CB (Z.to_nat 65534) (repeat (Z_to_bv 8 (0 mod 256)) (Z.to_nat 65534))] ->
  rw_cells psegs m (dl_Ah L + 65534) [C2 (wz 0)] -> dhead m L (RefDeflateInitLib.LM X).
Proof.
  intros m L X EHX LENS POST H2.
  unfold dhead, RefDeflateInitLib.LM, DeflateLz.clear_hash. FillWinModel.dsred. rewrite EHX.
  apply head_cleared; [exact POST| exact H2| exact (ln_head _ LENS)].
Qed.

(** a running stream's representation is a reset's input representation (dsBi leaves the descriptor pointers
    free) *)
Lemma DST_DSTi : forall m L s, DST m L s -> DSTi m L s.
Proof.
  intros m L s [A B C D Hlt Hdt Hbt Hblc Hheap Hdep Hwin Hprev Hhead Hpend LENS LAY].
  constructor; try assumption.
  destruct B as (h1 & h2 & h3 & HB).
  exists (wz (dl_As L + 212)), (wz Z_SL_DESC), (wz (dl_As L + 2504)), (wz Z_SD_DESC), (wz (dl_As L + 2748)), (wz Z_SBL_DESC),
    h1, h2, h3.
  exact HB.
Qed.

(* ------------------------------------------------------------------------- *)
(* The configuration table at gzio's address (the source's P/Zg_cfgtab)     *)
(* ------------------------------------------------------------------------- *)

Definition Z_CFG_TABLEG : Z := 0x2d570.

(** deflate_stored / deflate_fast / deflate_slow on gzio's link *)
Definition cfg_faddr (lv : Z) : Z := if lv =? 0 then 0x1a814 else if lv <=? 3 then 0x1b9bc else 0x1c044.

Ltac cfg_row :=
  lazymatch goal with |- rw_cells _ ?m ?a ?cs0 =>
    let cs := fresh "cs" in pose (cs := cs0); change (rw_cells psegs m a cs);
    apply (InitMem.rw_cells_recast psegs m a [CB 16 (cells_bytes cs)] cs);
    [ apply (InitMem.rw_cells_image0 psegs m a (cells_bytes cs));
      [ intros x Hx; match goal with RC : _ |- _ => apply RC end; change (Z.of_nat (length (cells_bytes cs))) with 16 in Hx; lia
      | vm_compute; reflexivity | lia | change (Z.of_nat (length (cells_bytes cs))) with 16; lia ]
    | cbn; repeat split; exact I | vm_compute; reflexivity | reflexivity ]
  end.

Lemma configG_relro : forall m lv, relro_clean m -> 0 <= lv <= 9 ->
  rw_cells psegs m (Z_CFG_TABLEG + 16 * lv)
    [C2 (wz (cfg_good lv)); C2 (wz (cfg_lazy lv)); C2 (wz (cfg_nice lv)); C2 (wz (cfg_chain lv)); C8 (wz (cfg_faddr lv))].
Proof.
  intros m lv RC H. unfold Z_CFG_TABLEG. unfold relro_clean, RELRO_LO, RELRO_HI in RC.
  assert (C : lv = 0 \/ lv = 1 \/ lv = 2 \/ lv = 3 \/ lv = 4 \/ lv = 5 \/ lv = 6 \/ lv = 7 \/ lv = 8 \/ lv = 9) by lia.
  destruct C as [-> |[-> |[-> |[-> |[-> |[-> |[-> |[-> |[-> | ->]]]]]]]]]; cbn; cfg_row.
Qed.

(* ------------------------------------------------------------------------- *)
(* deflateResetKeep (0x18f78)                                                 *)
(* ------------------------------------------------------------------------- *)

Definition Z_DRESETKEEP : Z := 0x1936c.
Definition Z_DRESET : Z := 0x18ec4.
Definition Z_DRESET_STACK : Z := 64.


Lemma state_check_cases : forall d, deflateStateCheck d = false ->
  let st := ds_status d in st = 42 \/ st = 57 \/ st = 69 \/ st = 73 \/ st = 91 \/ st = 103 \/ st = 113 \/ st = 666.
Proof.
  intros d H. unfold deflateStateCheck in H. apply negb_false_iff in H. cbv zeta.
  unfold INIT_STATE, GZIP_STATE, EXTRA_STATE, NAME_STATE, COMMENT_STATE, HCRC_STATE, BUSY_STATE, FINISH_STATE in H.
  repeat (apply orb_true_iff in H; destruct H as [H|H]); apply Z.eqb_eq in H; lia.
Qed.

(** the z_stream's public part (the source's P/Zlib_iface.zs_pub) *)
Definition zs_pub (next_in avail_in total_in next_out avail_out total_out : Z) (pad1 pad2 : list byte) : list cell :=
  [C8 (wz next_in); C4 (wz avail_in); CB 4 pad1; C8 (wz total_in); C8 (wz next_out); C4 (wz avail_out); CB 4 pad2; C8 (wz total_out)].

Definition zs_raw (As ni ai ti no ao to : Z) (p1 p2 : list byte) (msg opq dt : word) (p3 : list byte) (adl resv : word) : list cell :=
  zs_pub ni ai ti no ao to p1 p2 ++ [C8 msg; C8 (wz As); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 opq; C4 dt; CB 4 p3; C8 adl; C8 resv].

(** strm->adler after the reset: crc32's initial value at wrap 2, adler32's otherwise *)
Definition rk_adler (s : deflate_state) : Z := if ds_wrap (rk_wrap s) =? 2 then 0 else 1.

Ltac merge44 H k :=
  lazymatch type of H with rw_cells ?segs ?m ?A ?cs =>
    let pre := eval cbv beta iota delta [firstn] in (firstn k cs) in
    let rest := eval cbv beta iota delta [skipn] in (skipn k cs) in
    lazymatch rest with C4 ?a :: C4 ?b :: ?post =>
      let H' := fresh in pose proof (cells_merge44 m A pre a b post H) as H'; cbn [app] in H'; clear H; rename H' into H end end.
Ltac split8 H k :=
  lazymatch type of H with rw_cells ?segs ?m ?A ?cs =>
    let pre := eval cbv beta iota delta [firstn] in (firstn k cs) in
    let rest := eval cbv beta iota delta [skipn] in (skipn k cs) in
    lazymatch rest with C8 (Z_to_bv 64 0) :: ?post =>
      let H' := fresh in pose proof (cells_split8_0 m A pre post H) as H'; cbn [app] in H'; clear H; rename H' into H end end.

(** the wrap tests the reset's model makes ([W =? 2]), decided by the branch's hypotheses *)
Ltac rk_norm :=
  repeat match goal with |- context [?x =? 2] =>
    first [ replace (x =? 2) with true by (symmetry; apply Z.eqb_eq; lia)
          | replace (x =? 2) with false by (symmetry; apply Z.eqb_neq; lia) ] end;
  unfold INIT_STATE, GZIP_STATE.

(* 1.4: deflateResetKeep also resets part of the match state after _tr_init (block_start := strstart read as an
   unsigned word, match_length := prev_length := 2, match_available := lookahead := 0) and clears gzhead.
   lm_init (deflateReset) overwrites every one of those fields, so LM (RK1 s) = LM (tr_init (RK0 s)). *)
Definition rk1_fields (x : deflate_state) : deflate_state :=
  set_prev_length (set_lookahead (set_match_available (set_match_length (set_block_start x (ds_strstart x mod 2 ^ 32)) 2) 0) 0) 2.
Definition RK1 (s : deflate_state) : deflate_state := rk1_fields (tr_init (RK0 s)).

Lemma LM_rk1_fields : forall x, LM (rk1_fields x) = LM x.
Proof. intros x. destruct x. reflexivity. Qed.

Lemma LM_RK1 : forall s, LM (RK1 s) = LM (tr_init (RK0 s)).
Proof. intros s. apply LM_rk1_fields. Qed.

Lemma tr_init_matches : forall x, ds_matches (tr_init x) = 0.
Proof. intros x. reflexivity. Qed.

(* 1.4: deflateResetKeep keeps s->matches across _tr_init when the level is 0 (a pending slide_hash or hash clear
   for deflateParams; deflate_stored sets it), and zeroes it otherwise. The model's tr_init zeroes it, so
   [deflateResetKeep_any] leaves the matches field open ([set_matches _ k]); lm_init (deflateReset, 1.4) zeroes
   matches again, so deflateReset's result is the model's at every k. *)
Lemma set_matches_id : forall y k, ds_matches y = 0 -> set_matches (set_matches y k) 0 = y.
Proof. intros y k H. destruct y. cbn in H. subst. reflexivity. Qed.

Lemma LM_RK1m : forall x k, LM (tr_init (RK0 x)) = LM (set_matches (set_matches (RK1 x) k) 0).
Proof. intros x k. rewrite set_matches_id by reflexivity. symmetry. apply LM_RK1. Qed.

(** The array-length facts through the reset's setters, by cases on the record.  The same steps inside the walks
    below (a case split on [dlens] in their large contexts) cost the kernel minutes at Qed; as lemmas they cost
    nothing. *)
Lemma dlens_set_wrap : forall s v, dlens s -> dlens (set_wrap s v).
Proof. intros s v H. destruct s. destruct H. constructor; cbn in *; assumption. Qed.

Lemma dlens_RK0 : forall s, dlens s -> dlens (RK0 s).
Proof. intros s H. destruct s. destruct H. constructor; cbn in *; assumption. Qed.

Lemma dlens_rk1_sm : forall y k, dlens y -> dlens (set_matches (rk1_fields y) k).
Proof. intros y k H. destruct y. destruct H. constructor; cbn in *; assumption. Qed.

Lemma dlens_sm : forall x k, dlens x -> dlens (set_matches x k).
Proof. intros x k H. destruct x. destruct H. constructor; cbn in *; assumption. Qed.

Lemma dlens_LM_sm : forall x k, dlens x -> dlens (LM (set_matches x k)).
Proof.
  intros x k H. destruct x. destruct H.
  constructor; unfold LM, clear_hash; dsred; rewrite ?arr_len_fill, ?arr_len_set; cbn in *; assumption.
Qed.

(** The state's representation through the reset's last setters, with the memory and the state abstract: each field
    hypothesis at [y] gives the field at the updated state here, once, rather than by a conversion inside the walks
    below, where the same conversion (a field at [y] against a field at the updated state, over the walk's large
    memory term) costs the kernel minutes at Qed. *)
Lemma DST_rk1_sm : forall m L y k,
  dsA m L (set_matches (rk1_fields y) k) -> dsB m L y -> dsC m L y -> dsD m L (set_matches (rk1_fields y) k) ->
  dlt m L y -> ddt m L y -> dbt m L y -> dblc m L y -> dheap m L y -> ddep m L y ->
  dwin m L y -> dprev m L y -> dhead m L y -> dpend m L y -> dlens y -> dlay_ok L ->
  DST m L (set_matches (rk1_fields y) k).
Proof.
  intros m L y k A B C D lt dt bt blc heap dep win prev head pend LN LY.
  constructor; [exact A| exact B| exact C| exact D| exact lt| exact dt| exact bt| exact blc| exact heap| exact dep
               | exact win| exact prev| exact head| exact pend| exact (dlens_rk1_sm y k LN)| exact LY].
Qed.

Lemma DST_LM_sm : forall m L x k,
  dsA m L (LM (set_matches x k)) -> dsB m L x -> dsC m L x -> dsD m L (LM (set_matches x k)) ->
  dlt m L x -> ddt m L x -> dbt m L x -> dblc m L x -> dheap m L x -> ddep m L x ->
  dwin m L x -> dprev m L x -> dhead m L (LM (set_matches x k)) -> dpend m L x -> dlens x -> dlay_ok L ->
  DST m L (LM (set_matches x k)).
Proof.
  intros m L x k A B C D lt dt bt blc heap dep win prev head pend LN LY.
  constructor; [exact A| exact B| exact C| exact D| exact lt| exact dt| exact bt| exact blc| exact heap| exact dep
               | exact win| exact prev| exact head| exact pend| exact (dlens_LM_sm x k LN)| exact LY].
Qed.

Section RESET.
  Hypothesis HTRI : tr_init_stmt.

  Definition dresetkeep_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (L : dlay) (s : deflate_state) (ni ai no ao : Z) (p1 p2 : list byte) (opq : word) (p3 : list byte) (resv : word) (lo : Z) (m : mem)
      : machine_state -> Prop :=
    fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom psegs)
      /\ munch [(lo, bv_unsigned sp); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 5968)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
      /\ stk psegs m' lo (bv_unsigned sp)
      /\ a0 = wz 0
      /\ rw_cells psegs m' (dl_S L) (zs_raw (dl_As L) ni ai 0 no ao 0 p1 p2 (wz 0) opq (wz 2) p3 (wz (rk_adler s)) resv)
      /\ exists k, DST m' L (set_matches (RK1 (rk_wrap s)) k).

  Lemma deflateResetKeep_any : forall (L : dlay) (s : deflate_state)
         (ni ai ti no ao to : Z) (p1 p2 : list byte) (msg opq dt : word) (p3 : list byte) (adl resv : word) (lo : Z)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
    DSTi m L s ->
    rw_cells psegs m (dl_S L) (zs_raw (dl_As L) ni ai ti no ao to p1 p2 msg opq dt p3 adl resv) ->
    deflateStateCheck s = false -> - 2 <= ds_wrap s <= 2 ->
    ds_gzhead s = 0 ->
    stk psegs m lo (bv_unsigned sp) -> dlay_below L lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 32 ->
    mem_inv psegs m ->
    a0 = wz (dl_S L) ->
    evt psegs (dresetkeep_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L s ni ai no ao p1 p2 opq p3 resv lo m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz Z_DRESETKEEP) fc None m (seg_rom psegs)).
  Proof.
    intros until m. intros ST ZS CHK WR HGZ STK BEL LOSP MI ->.
    open_DST ST. open_A GA. unfold zs_raw, zs_pub in ZS. cbn [app] in ZS.
    pose proof LAY as LAY0. lay_open LAY. below_open BEL.
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia).
    assert (EUs : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
    assert (EUb : bv_unsigned (wz (dl_Ab L)) = dl_Ab L) by (apply unsigned_lit; lia).
    pose proof (munch_refl [(lo, bv_unsigned sp); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 5968)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    pose proof (munch_refl [(lo, bv_unsigned sp); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212)] m) as MUf.
    unfold Z_DRESETKEEP.
    zstep. zstep. if_false. zstep. zstep. if_false. zstep. zstep. if_false.
    carve_frame 32%nat STK.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. if_false. zstep. zstep. if_false. (* 1.4: + sd s2,0(sp) *)
    zstep. zstep.

    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      eapply (evt_cut psegs (fun ms' => exists a3' a4' : word,
        ms' = MS (mkR ra (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz (dl_As L)) s1 (wz (dl_S L)) (wz (-2)) (sx32 (wz (ds_status s)))
                      a3' a4' a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz 0x193cc) fc None mm (seg_rom psegs))) end.
    { pose proof (state_check_cases s CHK) as CS. cbv zeta in CS.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
        let bs := eval vm_compute in (option.default [] (image_bytes psegs 0x10778 8)) in
        assert (MASK : ro_cells psegs mm 0x10778 [CB (length bs) bs])
          by (apply ro_cells_image; [assumption| vm_compute; reflexivity| lia| cbn; lia]) end.
      cbn [length] in MASK.
      destruct CS as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; rewrite E.
      - zstep. zstep. if_true. zstep. zstep. if_false. zstep. zstep. if_true. apply evt_done. do 2 eexists. reflexivity.
      - zstep. zstep. if_false. do 4 zstep. zstep. if_false. apply evt_done. do 2 eexists. reflexivity.
      - zstep. zstep. if_false. do 4 zstep. zstep. if_false. apply evt_done. do 2 eexists. reflexivity.
      - zstep. zstep. if_false. do 4 zstep. zstep. if_false. apply evt_done. do 2 eexists. reflexivity.
      - zstep. zstep. if_false. do 4 zstep. zstep. if_false. apply evt_done. do 2 eexists. reflexivity.
      - zstep. zstep. if_false. do 4 zstep. zstep. if_false. apply evt_done. do 2 eexists. reflexivity.
      - zstep. zstep. if_false. do 4 zstep. zstep. if_false. apply evt_done. do 2 eexists. reflexivity.
      - zstep. zstep. if_true. zstep. zstep. if_true. apply evt_done. do 2 eexists. reflexivity. }
    intros ms' (a3' & a4' & ->).
    zs. zs. zs. zs. zs. zs. zs. zs. zs.

    (* the wrap test (0x192ec): a negative wrap, left by deflate(Z_FINISH), is negated in place; both branches
       reach 0x192f8 with a2 and the stored wrap = ds_wrap (rk_wrap s) *)
    destruct (Z.eq_dec (ds_wrap (rk_wrap s)) 2) as [W2|W2].
    - (* wrap 2 after the reset (0x19320): GZIP_STATE, crc32(0, Z_NULL, 0) *)
      assert (EAD : rk_adler s = 0) by (unfold rk_adler; rewrite W2; reflexivity).
      zstep; if_cases K; zify_cond K; rewrite ?signed_wz in K by lia;
        [ assert (WP : 0 <= ds_wrap s) by (clear - K WR; Z.div_mod_to_equations; lia);
          assert (ERK : rk_wrap s = s)
            by (unfold rk_wrap; replace (ds_wrap s <? 0) with false by (symmetry; apply Z.ltb_ge; exact WP); reflexivity);
          rewrite ERK in W2
        | assert (WN : ds_wrap s < 0) by (clear - K WR; Z.div_mod_to_equations; lia);
          assert (ERK : rk_wrap s = set_wrap s (- ds_wrap s))
            by (unfold rk_wrap; replace (ds_wrap s <? 0) with true by (symmetry; apply Z.ltb_lt; exact WN); reflexivity);
          assert (ENEG : bv_swrap 32 (0 - ds_wrap s mod 18446744073709551616) = - ds_wrap s)
            by (assert (C : ds_wrap s = -1 \/ ds_wrap s = -2) by lia; destruct C as [E|E]; rewrite E; reflexivity);
          zs; rewrite ENEG; zs; rewrite ERK in W2; dsred in W2 ].
      all: zstep; if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia; [ | exfalso; lia].
      all: zs; zs; zs; zs.
      all: zstep; if_cases K3; zify_cond K3; rewrite ?unsigned_lit in K3 by lia; [exfalso; lia| ].
      all: clear K3; zs; zs; zs.
      all: lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
             eapply evt_cut; [eapply crc32_null_spec; eassumption | post_call segs mm] end.
      (* 1.4: li s2,0; lw a1,level; sd crc; li a0,-2; sd zero,gzhead; sw last_flush; then bnez a1 *)
      all: zs; zs; zs; zs; zs; zs.
      (* level <> 0: bnez taken, s2 stays 0; level = 0: lui; add; lw s2 = matches (kept across _tr_init) *)
      all: tr_groups MUf WM; open_D GD.
      all: zstep; if_cases K4; [ zs | zs; zs; zs; zs ].
      all: lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => assert (ST1 : DSTi mm L (RK0 (rk_wrap s))) by
             (rewrite ERK;
              constructor; [ | exact GB | exact GC | do 5 eexists; unfold dsD_cells, RK0; dsred; close_cells GD
                           | exact Glt | exact Gdt | exact Gbt | exact Gblc | exact Gheap
                           | exact Gdep | exact Gwin | exact Gprev | exact Ghead | exact Gpend
                           | first [exact (dlens_RK0 _ LENS) | exact (dlens_RK0 _ (dlens_set_wrap _ _ LENS))]
                           | exact LAY ];
              do 5 eexists; unfold dsA_cells, RK0; dsred; rk_norm; rewrite ?HGZ; close_cells GA) end.
      all: clear GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend; try clear MUf.
      all: zstep; call (HTRI L (RK0 (rk_wrap s))); [exact ST1| eassumption| reflexivity| ].
      (* 1.4: after _tr_init: matches := s2, block_start := strstart, match_length := 2, match_available := 0,
         lookahead := 0, prev_length := 2 (RK1), then the epilogue with ld s2 *)
      all: clear ST1; remember (tr_init (RK0 (rk_wrap s))) as Y eqn:EY.
      all: open_DST POST; open_A GA; open_D GD.
      all: lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
             pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968)] mm) as MUk;
             pose proof (wmono_refl psegs mm) as WMk end.
      all: do 18 zs.
      all: release_frame FR STK (bv_unsigned sp).
      all: apply evt_done; unfold dresetkeep_post; rewrite EAD; do 15 eexists; eexists.
      all: split; [reflexivity|]; split; [exact MU|]; split; [exact WM|];
           split; [lazymatch goal with H : mem_inv psegs ?mm |- mem_inv psegs ?mm => exact H end|];
           split; [exact STK|]; split; [reflexivity|]; split; [unfold zs_raw, zs_pub; cbn [app]; exact ZS|].
      all: tr_groups MUk WMk.
      all: lazymatch type of GD with rw_cells _ _ _ (_ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: C4 ?w :: _) =>
             exists (bv_unsigned w) end.
      all: unfold RK1; rewrite <- EY.
      all: eapply DST_rk1_sm;
        [ abstract (do 5 eexists; unfold dsA_cells, rk1_fields; dsred; close_cells GA;
            unfold zx32; f_equal; rewrite unsigned_lit_wrap; apply Z.mod_mod_divide; exists 4294967296; reflexivity)
        | exact GB | exact GC
        | abstract (do 5 eexists; unfold dsD_cells, rk1_fields; dsred; close_cells GD;
            first [reflexivity | symmetry; apply Z_to_bv_lit_self | apply Z_to_bv_lit_self])
        | exact Glt | exact Gdt | exact Gbt | exact Gblc | exact Gheap | exact Gdep | exact Gwin | exact Gprev | exact Ghead
        | exact Gpend
        | lazymatch goal with |- dlens ?y => lazymatch goal with H : dlens y |- _ => exact H end end
        | exact LAY ].
    - (* wrap 0 or 1 after the reset (0x192fc): INIT_STATE, adler32(0, Z_NULL, 0) *)
      assert (EAD : rk_adler s = 1) by (unfold rk_adler; replace (ds_wrap (rk_wrap s) =? 2) with false by (symmetry; apply Z.eqb_neq; exact W2); reflexivity).
      zstep; if_cases K; zify_cond K; rewrite ?signed_wz in K by lia;
        [ assert (WP : 0 <= ds_wrap s) by (clear - K WR; Z.div_mod_to_equations; lia);
          assert (ERK : rk_wrap s = s)
            by (unfold rk_wrap; replace (ds_wrap s <? 0) with false by (symmetry; apply Z.ltb_ge; exact WP); reflexivity);
          rewrite ERK in W2
        | assert (WN : ds_wrap s < 0) by (clear - K WR; Z.div_mod_to_equations; lia);
          assert (ERK : rk_wrap s = set_wrap s (- ds_wrap s))
            by (unfold rk_wrap; replace (ds_wrap s <? 0) with true by (symmetry; apply Z.ltb_lt; exact WN); reflexivity);
          assert (ENEG : bv_swrap 32 (0 - ds_wrap s mod 18446744073709551616) = - ds_wrap s)
            by (assert (C : ds_wrap s = -1 \/ ds_wrap s = -2) by lia; destruct C as [E|E]; rewrite E; reflexivity);
          zs; rewrite ENEG; zs; rewrite ERK in W2; dsred in W2 ].
      all: zstep; if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia; [exfalso; lia| ].
      all: zs; zs; zs; zs.
      all: zstep; if_cases K3; zify_cond K3; rewrite ?unsigned_lit in K3 by lia; [exfalso; lia| ].
      all: clear K3; zs; zs; zs.
      all: lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
             eapply evt_cut; [eapply adler32_null_spec with (adler := 0) (len := 0); [lia| lia| lia| eassumption] | post_call segs mm] end.
      (* 1.4: j; li s2,0; lw a1,level; sd adler; li a0,-2; sd zero,gzhead; sw last_flush; then bnez a1 *)
      all: zs; zs; zs; zs; zs; zs; zs.
      all: tr_groups MUf WM; open_D GD.
      all: zstep; if_cases K4; [ zs | zs; zs; zs; zs ].
      all: lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => assert (ST1 : DSTi mm L (RK0 (rk_wrap s))) by
             (rewrite ERK;
              constructor; [ | exact GB | exact GC | do 5 eexists; unfold dsD_cells, RK0; dsred; close_cells GD
                           | exact Glt | exact Gdt | exact Gbt | exact Gblc | exact Gheap
                           | exact Gdep | exact Gwin | exact Gprev | exact Ghead | exact Gpend
                           | first [exact (dlens_RK0 _ LENS) | exact (dlens_RK0 _ (dlens_set_wrap _ _ LENS))]
                           | exact LAY ];
              do 5 eexists; unfold dsA_cells, RK0; dsred; rk_norm; rewrite ?HGZ; close_cells GA) end.
      all: clear GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend; try clear MUf.
      all: zstep; call (HTRI L (RK0 (rk_wrap s))); [exact ST1| eassumption| reflexivity| ].
      all: clear ST1; remember (tr_init (RK0 (rk_wrap s))) as Y eqn:EY.
      all: open_DST POST; open_A GA; open_D GD.
      all: lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
             pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968)] mm) as MUk;
             pose proof (wmono_refl psegs mm) as WMk end.
      all: do 18 zs.
      all: release_frame FR STK (bv_unsigned sp).
      all: apply evt_done; unfold dresetkeep_post; rewrite EAD; do 15 eexists; eexists.
      all: split; [reflexivity|]; split; [exact MU|]; split; [exact WM|];
           split; [lazymatch goal with H : mem_inv psegs ?mm |- mem_inv psegs ?mm => exact H end|];
           split; [exact STK|]; split; [reflexivity|]; split; [unfold zs_raw, zs_pub; cbn [app]; exact ZS|].
      all: tr_groups MUk WMk.
      all: lazymatch type of GD with rw_cells _ _ _ (_ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: C4 ?w :: _) =>
             exists (bv_unsigned w) end.
      all: unfold RK1; rewrite <- EY.
      all: eapply DST_rk1_sm;
        [ abstract (do 5 eexists; unfold dsA_cells, rk1_fields; dsred; close_cells GA;
            unfold zx32; f_equal; rewrite unsigned_lit_wrap; apply Z.mod_mod_divide; exists 4294967296; reflexivity)
        | exact GB | exact GC
        | abstract (do 5 eexists; unfold dsD_cells, rk1_fields; dsred; close_cells GD;
            first [reflexivity | symmetry; apply Z_to_bv_lit_self | apply Z_to_bv_lit_self])
        | exact Glt | exact Gdt | exact Gbt | exact Gblc | exact Gheap | exact Gdep | exact Gwin | exact Gprev | exact Ghead
        | exact Gpend
        | lazymatch goal with |- dlens ?y => lazymatch goal with H : dlens y |- _ => exact H end end
        | exact LAY ].
  Qed.


  Definition dreset_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (L : dlay) (s : deflate_state) (ni ai no ao : Z) (p1 p2 : list byte) (opq : word) (p3 : list byte) (resv : word) (lo : Z) (m : mem)
      : machine_state -> Prop :=
    fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom psegs)
      /\ munch [(lo, bv_unsigned sp); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 5968); (dl_Ah L, dl_Ah L + 65536)] m m'
      /\ wmono psegs m m' /\ mem_inv psegs m'
      /\ stk psegs m' lo (bv_unsigned sp)
      /\ a0 = wz 0
      /\ rw_cells psegs m' (dl_S L) (zs_raw (dl_As L) ni ai 0 no ao 0 p1 p2 (wz 0) opq (wz 2) p3 (wz (rk_adler s)) resv)
      /\ DST m' L (LM (tr_init (RK0 (rk_wrap s)))).

  (** deflateReset (0x18ae8) = deflateResetKeep + lm_init, at any wrap ([deflateReset_eq_any] is its model) *)
  Lemma deflateReset_any : forall (L : dlay) (s : deflate_state)
         (ni ai ti no ao to : Z) (p1 p2 : list byte) (msg opq dt : word) (p3 : list byte) (adl resv : word) (lo : Z)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
    DSTi m L s ->
    rw_cells psegs m (dl_S L) (zs_raw (dl_As L) ni ai ti no ao to p1 p2 msg opq dt p3 adl resv) ->
    relro_clean m ->
    deflateStateCheck s = false -> - 2 <= ds_wrap s <= 2 ->
    0 <= ds_level s <= 9 -> ds_w_size s = 32768 -> ds_hash_size s = 32768 ->
    ds_gzhead s = 0 ->  (* 1.4: deflateResetKeep clears s->gzhead; the model keeps it *)
    stk psegs m lo (bv_unsigned sp) -> dlay_below L lo (bv_unsigned sp) -> lo <= bv_unsigned sp - Z_DRESET_STACK ->
    mem_inv psegs m ->
    a0 = wz (dl_S L) ->
    evt psegs (dreset_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L s ni ai no ao p1 p2 opq p3 resv lo m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz Z_DRESET) fc None m (seg_rom psegs)).
  Proof.
    intros until m. intros ST ZS RC CHK WR HLV HW HH HGZ STK BEL LOSP MI ->.
    pose proof (st_lay _ _ _ _ ST) as LAY. pose proof LAY as LAY0. lay_open LAY. pose proof BEL as BEL'. below_open BEL'.
    unfold Z_DRESET_STACK in LOSP. unfold zs_raw, zs_pub in ZS. cbn [app] in ZS.
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia).
    assert (EUs : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
    assert (EUh : bv_unsigned (wz (dl_Ah L)) = dl_Ah L) by (apply unsigned_lit; lia).
    assert (E32 : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply unsigned_lit; lia).
    pose proof (munch_refl [(lo, bv_unsigned sp); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 5968); (dl_Ah L, dl_Ah L + 65536)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MUf.
    unfold Z_DRESET.
    carve_frame 32%nat STK.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. (* 1.4: + sd s2,0(sp) *)
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => assert (ST0 : DSTi mm L s) end.
    { lazymatch goal with |- DSTi ?mm _ _ => apply (DSTi_agree m mm) end; [exact ST|].
      eapply ag_blocks_munch; [exact LAY| exact MUf| exact WM| | | | |]; cbn [disjoint_from]; slia. }
    clear MUf ST.
    call (deflateResetKeep_any L s ni ai ti no ao to p1 p2 msg opq dt p3 adl resv lo).
    1:{ exact ST0. } 1:{ unfold zs_raw, zs_pub; cbn [app]; exact ZS. } 1:{ exact CHK. } 1:{ exact WR. } 1:{ exact HGZ. }
    1:{ rewrite E32. exact STK. } 1:{ rewrite E32. below_close. } 1:{ rewrite E32. lia. } 1:{ exact MI. } 1:{ reflexivity. }
    subst x2. rewrite E32 in PC. rename PC into STK. rename PC1 into ZS. unfold zs_raw, zs_pub in ZS. cbn [app] in ZS. clear ST0.
    destruct POST as [km POST].
    (* the state deflateResetKeep leaves, as a real abstraction X: a remembered state keeps its body in the proof
       term, and a kernel conversion between a setter application and it would reduce that body (rk_wrap's case
       split, tr_init, RK0) at Qed *)
    assert (EWX : ds_w_size (set_matches (RK1 (rk_wrap s)) km) = 32768)
      by (unfold rk_wrap; destruct (ds_wrap s <? 0); exact HW).
    assert (EHX : ds_hash_size (set_matches (RK1 (rk_wrap s)) km) = 32768)
      by (unfold rk_wrap; destruct (ds_wrap s <? 0); exact HH).
    assert (RLX : 0 <= ds_level (set_matches (RK1 (rk_wrap s)) km) <= 9)
      by (unfold rk_wrap; destruct (ds_wrap s <? 0); exact HLV).
    pose proof (LM_RK1m (rk_wrap s) km) as ELM.
    revert POST EWX EHX RLX ELM.
    generalize (set_matches (RK1 (rk_wrap s)) km) as X.
    intros X POST EWX EHX RLX ELM.
    assert (RLX' : - 2^31 <= ds_level X < 2^31) by lia.
    pose proof (cfg_ranges (ds_level X)) as (Rg & Rl & Rn & Rc).
    open_DST POST. open_A GA. open_D GD. rewrite EWX, EHX in GA.

    unfold dhead, u16arr in Ghead.
    pose proof (av16_zlength (ds_head X) 32768 ltac:(lia)) as LH.
    destruct (u8arr_split3 _ (dl_Ah L) _ (Z.to_nat 65534) 2 Ghead ltac:(lia)) as (H1 & H2 & _). clear Ghead.
    replace (dl_Ah L + Z.of_nat (Z.to_nat 65534)) with (dl_Ah L + 65534) in H2 by lia.
    apply rw_cells_of_u8arr in H1. rewrite length_firstn, Nat.min_l in H1 by lia.
    pose proof (munch_refl [(lo, bv_unsigned sp); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968); (dl_Ah L, dl_Ah L + 65536)] x14) as MUf.
    pose proof (wmono_refl psegs x14) as WMf.
    zstep. if_true.
    zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. (* 1.4: + lui / addw / add s2 = s + 5928 *)
    zs.
    zs. zs. zs. zs.
    lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
      eapply evt_cut; [eapply memset_callZ with (D := dl_Ah L) (C := 0) (N := 65534); [exact H1| eassumption| lia| lia| lia| lia] | post_call segs mm] end.
    lazymatch type of POST with rw_cells _ ?mm _ _ => rename mm into mhd end.
    (* 1.4: lm_init zeroes matches too, so the state is LM (set_matches X 0) ([LM_RK1m]) *)
    pose proof (dlens_sm X 0 LENS) as LENSz.
    pose proof (dhead_LM_cleared mhd L (set_matches X 0) EHX LENSz POST H2) as Ghead. clear LENSz.
    clear POST H2.
    pose proof (munch_refl [(lo, bv_unsigned sp); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968)] mhd) as MUg.
    pose proof (wmono_refl psegs mhd) as WMg.
    zs. zs.
    (* 1.4 lm_init: sd zero,0(s2) clears matches and insert (5928..5936); sw zero,32(s2) clears slid (5960, a junk cell) *)
    merge44 GD 8%nat. zs. split8 GD 8%nat.
    zs.
    zs. zs.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => assert (RC' : relro_clean mm) end.
    { eapply relro_clean_munch; [exact RC| exact MU|]. unfold RELRO_LO, RELRO_HI. cbn [disjoint_from].
      destruct (lo_s L LAY) as (_ & _ & _ & Ds). destruct (lo_h L LAY) as (_ & _ & _ & Dh). img_open. lia. }

    pose proof (configG_relro _ (ds_level X) RC' RLX) as CFG.

    replace (Z_CFG_TABLEG + 16 * ds_level X) with (ds_level X * 16 + Z_CFG_TABLEG) in CFG by lia. unfold Z_CFG_TABLEG in CFG.
    zs.
    rewrite (Z.shiftl_mul_pow2 (ds_level X) 4) by lia. change (2^4) with 16.
    zs.

    let b := eval cbv in Z_CFG_TABLEG in replace (wz (b + ds_level X * 16)) with (wz (ds_level X * 16 + b)) by (f_equal; lia).
    zs. zs. zs. zs. zs.
    rewrite !zx16_small by lia.
    zs. zs. zs. zs. zs. zs. zs. zs. zs.
    merge44 GA 31%nat.
    zs.
    split8 GA 31%nat.
    zs. zs. zs. zs. zs. zs. (* 1.4: + ld s2 *)
    release_frame FR STK (bv_unsigned sp).
    apply evt_done. unfold dreset_post. do 15 eexists. eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|].
    split; [lazymatch goal with H : mem_inv psegs ?mm |- mem_inv psegs ?mm => exact H end|].
    split; [exact STK|]. split; [reflexivity|].
    split; [unfold zs_raw, zs_pub; cbn [app]; exact ZS|].
    rewrite ELM. tr_groups MUf WMf. tr_groups MUg WMg.

    eapply DST_LM_sm.
    - abstract (do 5 eexists; unfold dsA_cells, LM, clear_hash; dsred; rewrite EWX, EHX; unfold MIN_MATCH;
      change (3 - 1) with 2; change (2 * 32768) with 65536; close_cells GA).
    - exact GB.
    - exact GC.
    - abstract (do 5 eexists; unfold dsD_cells, LM, clear_hash; dsred; close_cells GD).
    - exact Glt.
    - exact Gdt.
    - exact Gbt.
    - exact Gblc.
    - exact Gheap.
    - exact Gdep.
    - exact Gwin.
    - exact Gprev.
    - exact Ghead.
    - exact Gpend.
    - exact LENS.
    - exact LAY.
  Qed.
End RESET.

(** closed with the kit's _tr_init *)
Definition deflateResetKeep_g := deflateResetKeep_any tr_init_spec.
Definition deflateReset_g := deflateReset_any tr_init_spec.
