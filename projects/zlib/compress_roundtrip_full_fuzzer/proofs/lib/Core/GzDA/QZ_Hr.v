(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * GzDA.QZ_Hr: K3's arms, what deflate_huff and deflate_rle share

                  's arm shape (QZ_ARM): a block function keeps [Br_qzd.QZ] and leaves no pending symbol on a
    block_done.  For huff (mode 1) and rle (mode 2) the facts [QZ] reads are:
    - [Q4] (level, strategy, last_flush, prev_length): no step writes them, so the mode stays, qz_hr's prev_length
      bound carries over and qz_pri stays vacuous ([QZ_of_hr]);
    - match_length below MIN_MATCH (huff sets it to 0; rle's run either emits a match and resets it or is short);
    - [PQ]: a tally advances strstart past block_start, a flush sets block_start = strstart and sym_next = 0
      ([fbo_q]), fill_window moves both together.
    [tail_q] is the shared deflate_tail step.  Lemmas are stated on variable states (kernel speed). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.Deflate ubsan_halts.Z.DeflateSafe ubsan_halts.Z.DeflateOverlay ubsan_halts.Z.FillWinModel
  ubsan_halts.Z.FlushBlockModel ubsan_halts.Z.RefDeflateRel ubsan_halts.Z.RefDeflSafeG ubsan_halts.Z.RefDeflSafeF
  ubsan_halts.Z.RefDeflSafeI1 ubsan_halts.Z.RefDeflSafeI2 ubsan_halts.Z.RefDeflSafeI6 ubsan_halts.Z.RefDeflSafeFB
  ubsan_halts.Z.RefDeflSafeL2 ubsan_halts.Z.RefDeflSafeLF ubsan_halts.Z.RefDeflFastM.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzDA.Br_qzd.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** the fields no huff / rle / stored step writes *)
Definition Q4 (s : deflate_state) : Z * Z * Z * Z := (ds_level s, ds_strategy s, ds_last_flush s, ds_prev_length s).

Local Ltac split_pairs E :=
  repeat match type of E with (_, _) = (_, _) => apply pair_equal_spec in E; destruct E as [E ?] end;
  repeat match goal with H : (_, _) = (_, _) |- _ => apply pair_equal_spec in H; destruct H as [H ?] end.

Lemma Q4_fields : forall a b, Q4 b = Q4 a ->
  ds_level b = ds_level a /\ ds_strategy b = ds_strategy a /\ ds_last_flush b = ds_last_flush a
  /\ ds_prev_length b = ds_prev_length a.
Proof. intros a b E. unfold Q4 in E. split_pairs E. repeat split; assumption. Qed.

Lemma Q4_dmode : forall a b, Q4 b = Q4 a -> dmode b = dmode a.
Proof. intros a b E. destruct (Q4_fields a b E) as (El & Es & _). unfold dmode. rewrite El, Es. reflexivity. Qed.

(** what fill_window keeps (its [fw_rest]) *)
Lemma fwr_q : forall a b, fw_rest b = fw_rest a ->
  Q4 b = Q4 a /\ ds_match_length b = ds_match_length a /\ ds_match_available b = ds_match_available a
  /\ ds_sym_next b = ds_sym_next a.
Proof. intros a b E. unfold fw_rest in E. split_pairs E. unfold Q4. repeat split; congruence. Qed.

(** what a tally keeps (the kit's [TF]) *)
Lemma tf_q : forall a b, TF b = TF a ->
  Q4 b = Q4 a /\ ds_match_available b = ds_match_available a /\ ds_block_start b = ds_block_start a.
Proof. intros a b E. unfold TF in E. split_pairs E. unfold Q4. repeat split; congruence. Qed.

(** what flush_block_only keeps (the kit's [PF]) *)
Lemma pf_q : forall a b, PF b = PF a -> Q4 b = Q4 a /\ ds_match_available b = ds_match_available a.
Proof. intros a b E. unfold PF in E. split_pairs E. unfold Q4. repeat split; congruence. Qed.

(** a block flush: nothing pending after it *)
Lemma fbo_q : forall c0 s last, C0OK c0 -> dwf s -> SV c0 s -> DXX s -> fb_entry s last -> ds_status s <> FINISH_STATE ->
  dmode s <> 0 -> BND s ->
  let s' := flush_block_only s last in
  Q4 s' = Q4 s /\ ds_match_length s' = ds_match_length s /\ ds_match_available s' = ds_match_available s
  /\ ds_sym_next s' = 0 /\ ds_strstart s' = ds_block_start s'.
Proof.
  intros c0 s last HC0 D V XX FE Hst Hm B. cbv zeta.
  pose proof (flush_block_only_facts c0 s last FB_CALL_ok HC0 D V XX FE Hst Hm B) as F. cbv zeta in F.
  destruct F as (_ & _ & _ & _ & EPF & Estr & _ & Ebs & Eml & _ & Esn & _).
  destruct (pf_q _ _ EPF) as [EQ Ema].
  split; [exact EQ|]. split; [exact Eml|]. split; [exact Ema|]. split; [exact Esn|]. rewrite Estr, Ebs. reflexivity.
Qed.

(** deflate_tail after the loop (huff and rle both end with [tail0]) *)
Lemma tail_q : forall c0 L flush, C0OK c0 -> DC c0 L -> ds_pending L = 0 -> dmode L <> 0 -> ds_status L <> FINISH_STATE ->
  PQ L -> ds_match_available L = 0 ->
  let r := tail0 L flush in
  Q4 (fst r) = Q4 L /\ ds_match_length (fst r) = ds_match_length L /\ PQ (fst r)
  /\ (snd r = block_done -> ds_sym_next (fst r) = 0).
Proof.
  intros c0 L flush HC0 HDC Hp Hm Hst HP Hma. cbv zeta. pose proof HDC as [[D X] V].
  pose proof (df_strstart _ D) as Hss. pose proof (dwf_sizes L D) as (Sw & _).
  unfold tail0. set (st := set_insert L 0).
  destruct (DD_set_insert L 0 D X ltac:(lia) ltac:(lia)) as [Dst Xst]. fold st in Dst, Xst.
  assert (Vst : SV c0 st) by (apply (SV_strm c0 L st eq_refl V)).
  assert (DCst : DC c0 st) by (exact (conj (conj Dst Xst) Vst)).
  assert (FQ : forall last, 0 <= last <= 1 ->
    Q4 (flush_block_only st last) = Q4 L /\ ds_match_length (flush_block_only st last) = ds_match_length L
    /\ PQ (flush_block_only st last) /\ ds_sym_next (flush_block_only st last) = 0).
  { intros last Hl.
    pose proof (fbo_q c0 st last HC0 Dst Vst (DX_DXX st Xst) (DC_fb_entry c0 st last HC0 DCst Hp Hm Hl) Hst Hm
                  (DX_BND st Xst)) as F.
    cbv zeta in F. destruct F as (EQ & Eml & Ema & Esn & _).
    split; [exact EQ|]. split; [exact Eml|]. split; [| exact Esn].
    left. split; [rewrite Ema; exact Hma | exact Esn]. }
  unfold deflate_tail. destruct (Z.eqb_spec flush Z_FINISH) as [F|F].
  - rewrite flush_block_eq'. destruct (FQ 1 ltac:(lia)) as (EQ & Eml & HP' & Esn).
    set (sf := flush_block_only st 1) in *. clearbody sf.
    destruct (cs_avail_out (ds_strm sf) =? 0), (ds_pending sf =? 0), (ds_wrap sf =? 0); cbn [fst snd negb Z.eqb orb];
      (split; [exact EQ|]; split; [exact Eml|]; split; [exact HP'|]);
      first [intros H; discriminate H | destruct (negb _); intros H; discriminate H].
  - destruct (Z.eqb_spec (ds_sym_next st) 0) as [S0|S0]; cbn [negb].
    + cbn [fst snd]. split; [reflexivity|]. split; [reflexivity|]. split; [exact HP | intros _; exact S0].
    + rewrite flush_block_eq'. destruct (FQ 0 ltac:(lia)) as (EQ & Eml & HP' & Esn).
      set (sf := flush_block_only st 0) in *. clearbody sf.
      destruct (cs_avail_out (ds_strm sf) =? 0), (ds_pending sf =? 0), (ds_wrap sf =? 0); cbn [fst snd negb Z.eqb orb];
        (split; [exact EQ|]; split; [exact Eml|]; split; [exact HP'|]);
        first [intros _; exact Esn | intros H; discriminate H | destruct (negb _); intros H; discriminate H].
Qed.

(** the arm's [QZ] from what huff / rle keep *)
Lemma QZ_of_hr : forall s s', QZ s -> dmode s = 1 \/ dmode s = 2 -> ds_last_flush s <> -2 ->
  Q4 s' = Q4 s -> PQ s' -> ds_match_length s' < MIN_MATCH -> QZ s'.
Proof.
  intros s s' Q Hm Hlf E HP Hml. destruct (Q4_fields s s' E) as (_ & _ & Elf & Epl).
  pose proof (Q4_dmode s s' E) as Em. constructor.
  - intros M. exfalso. rewrite Em in M. lia.
  - intros _. split; [rewrite Epl; exact (proj1 (qz_hr _ Q Hm)) | exact Hml].
  - intros M. exfalso. rewrite Em in M. lia.
  - exact HP.
  - intros L. exfalso. rewrite Elf in L. exact (Hlf L).
Qed.
