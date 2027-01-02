(*         restore_r1: the       TACTIC text restored over         's conv_large_r1 text; hex and decimal literals moved old ubsan link -> v6 by reloc_map_r3 *)
(*          (pc-inflate           , DEV): the 1.4 head / lens / work of the init recast (                           ) *)
(* w5u-carry (pc-inflate copy of        's tool, DEV 1.4):                , source md5                                 , mover md5                                  *)
(*                          compress UBSan at 1.4, the READABLE twin of the KReplay record Z_iinit_kit.v: the plain file at 1.4 with usegs, the record's imports and the ubsan image's literals (                 ). *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image Arr Bytes.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.P.Startup_glue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dinit_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P Require Import Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dinit_kit.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImage.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation b0 := (Z_to_bv 8 0).

Definition ist_rawA (junk : list byte) : list cell :=
  (* [14] pc-inflate 11-11 (        ): the 1.4 head, 168 bytes: strm 0; mode 8, last 12, wrap 16, reqwrap 20,
     havedict 24, flags 28, dmax 32, pad 36; check 40, total 48, head 56; reqbits 64, wbits 68, wsize 72,
     whave 76, wnext 80, pad 84; window 88, hold 96; bits 104, length 108, offset 112, extra 116; lencode 120,
     distcode 128; lenbits 136, distbits 140, ncode 144, nlen 148, ndist 152, have 156; next 160 *)
  [C8 (jw junk 0); C4 (wz (init_u32 (orc junk) 8 0)); C4 (wz (init_u32 (orc junk) 12 0)); C4 (wz (init_u32 (orc junk) 16 0)); C4 (wz (init_u32 (orc junk) 20 0));
   C4 (wz (init_u32 (orc junk) 24 0)); C4 (wz (init_u32 (orc junk) 28 0)); C4 (wz (init_u32 (orc junk) 32 0)); C4 (wz (init_u32 (orc junk) 36 0));
   C8 (jw junk 40); C8 (jw junk 48); C8 (jw junk 56);
   C4 (wz (init_u32 (orc junk) 64 0)); C4 (wz (init_u32 (orc junk) 68 0)); C4 (wz (init_u32 (orc junk) 72 0)); C4 (wz (init_u32 (orc junk) 76 0)); C4 (wz (init_u32 (orc junk) 80 0)); C4 (wz (init_u32 (orc junk) 84 0));
   C8 (jw junk 88); C8 (jw junk 96);
   C4 (wz (init_u32 (orc junk) 104 0)); C4 (wz (init_u32 (orc junk) 108 0)); C4 (wz (init_u32 (orc junk) 112 0)); C4 (wz (init_u32 (orc junk) 116 0));
   C8 (jw junk 120); C8 (jw junk 128);
   C4 (wz (init_u32 (orc junk) 136 0)); C4 (wz (init_u32 (orc junk) 140 0)); C4 (wz (init_u32 (orc junk) 144 0)); C4 (wz (init_u32 (orc junk) 148 0)); C4 (wz (init_u32 (orc junk) 152 0)); C4 (wz (init_u32 (orc junk) 156 0)); C8 (jw junk 160)].

(* zlib 1.4 (              ): the 7176-byte state's tail is sane | back at 7160, was at 7168, pad at 7172 (the mover
   moved 7144 but not 7152 / 7156) *)
Definition ist_rawT (junk : list byte) : list cell :=
  [C8 (jw junk 7160); C4 (wz (init_u32 (orc junk) 7168 0)); CB 4 (jp junk 7172 4)].

(* Helper lemmas, proved here: the Z_dinit_kit copies are unproven stubs, so they are not used. *)
Lemma orc_range_h : forall junk i, 0 <= orc junk i < 256.
Proof. intros junk i. unfold orc. pose proof (bv_unsigned_in_range 8 (nth (Z.to_nat i) junk b0)) as R. change (bv_modulus 8) with 256 in R. exact R. Qed.

Lemma sub_length_h : forall junk off n, (off + n <= length junk)%nat -> length (sub junk off n) = n.
Proof. intros junk off n H. unfold sub. rewrite length_firstn, length_skipn. lia. Qed.

Lemma sub_S_h : forall junk off n, (off < length junk)%nat -> sub junk off (S n) = nth off junk b0 :: sub junk (S off) n.
Proof.
  intros junk off n H. unfold sub.
  assert (E : skipn off junk = nth off junk b0 :: skipn (S off) junk).
  { revert off H. induction junk as [|x junk IH]; intros off H; cbn [length] in H; [lia|].
    destruct off as [|off]; [reflexivity|]. cbn [skipn nth]. apply IH. lia. }
  rewrite E. reflexivity.
Qed.

Lemma sub_app_h : forall junk off n k, sub junk off n ++ sub junk (off + n) k = sub junk off (n + k).
Proof.
  intros junk off n k. unfold sub. replace (off + n)%nat with (n + off)%nat by lia. rewrite <- (skipn_skipn n off junk).
  generalize (skipn off junk) as l. intros l. revert l. induction n as [|n IH]; intros l; [reflexivity|].
  destruct l as [|x l]; cbn [skipn firstn Nat.add app].
  - rewrite !firstn_nil. reflexivity.
  - rewrite IH. reflexivity.
Qed.

Lemma concat_subs_eq_h : forall junk sizes off, 0 <= off -> concat_subs junk off sizes = sub junk (Z.to_nat off) (sum_nat sizes).
Proof.
  intros junk sizes. induction sizes as [|n r IH]; intros off H0; cbn [concat_subs sum_nat].
  - unfold sub. reflexivity.
  - rewrite IH by lia. replace (Z.to_nat (off + Z.of_nat n)) with (Z.to_nat off + n)%nat by lia. apply sub_app_h.
Qed.

Lemma ole_nonneg_h : forall g, (forall i, 0 <= g i < 256) -> forall n b, 0 <= ole g b n.
Proof. intros g Hg n. induction n as [|n IH]; intros b; cbn [ole]; [lia|]. specialize (IH (b + 1)). specialize (Hg b). lia. Qed.

Lemma ole_app_h : forall g n k b, ole g b (n + k) = ole g b n + 256 ^ Z.of_nat n * ole g (b + Z.of_nat n) k.
Proof.
  intros g n. induction n as [|n IH]; intros k b.
  - cbn [Nat.add ole]. change (Z.of_nat 0) with 0. rewrite Z.add_0_r. cbn. lia.
  - cbn [Nat.add ole]. rewrite IH. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
    replace (b + 1 + Z.of_nat n) with (b + Z.succ (Z.of_nat n)) by lia. ring.
Qed.

Lemma bytes_orc_h : forall junk n off, (off + n <= length junk)%nat ->
  bytes_le_to_Z (sub junk off n) = ole (orc junk) (Z.of_nat off) n.
Proof.
  intros junk n. induction n as [|n IH]; intros off H.
  - reflexivity.
  - rewrite sub_S_h by lia. cbn [bytes_le_to_Z ole]. rewrite IH by lia.
    rewrite lor_shiftl8_add.
    + change (orc junk (Z.of_nat off)) with (bv_unsigned (nth (Z.to_nat (Z.of_nat off)) junk b0)).
      rewrite Nat2Z.id. replace (Z.of_nat off + 1) with (Z.of_nat (S off)) by lia. reflexivity.
    + pose proof (bv_unsigned_in_range 8 (nth off junk b0)) as R. change (bv_modulus 8) with 256 in R. exact R.
    + apply ole_nonneg_h. apply orc_range_h.
Qed.

Lemma le_ole_h : forall junk n off, 0 <= off -> off + Z.of_nat n <= Z.of_nat (length junk) ->
  Z_to_le_bytes n (ole (orc junk) off n) = sub junk (Z.to_nat off) n.
Proof.
  intros junk n off H0 H. rewrite <- (Z2Nat.id off) at 1 by lia. rewrite <- bytes_orc_h by lia.
  rewrite <- (sub_length_h junk (Z.to_nat off) n) at 1 by lia. apply Z_to_le_bytes_inv.
Qed.

Section Init.
Variable g : Z -> Z.
Hypothesis Hg : forall i, 0 <= g i < 256.

Lemma wrap8_g_h : forall i, wrap8 (g i) = g i.
Proof. intros i. rewrite wrap8_mod. change (2^8) with 256. apply Z.mod_small. apply Hg. Qed.

Lemma init_u16_ole_h : forall b i, init_u16 g b i = ole g (b + 2 * i) 2.
Proof using g Hg. intros b i. unfold init_u16. cbn [ole]. rewrite !wrap8_g_h. lia. Qed.

Lemma init_u32_ole_h : forall b i, init_u32 g b i = ole g (b + 4 * i) 4.
Proof using g Hg.
  intros b i. unfold init_u32. rewrite !init_u16_ole_h. change 4%nat with (2 + 2)%nat. rewrite ole_app_h.
  change (256 ^ Z.of_nat 2) with 65536. change (Z.of_nat 2) with 2.
  replace (b + 2 * (2 * i)) with (b + 4 * i) by lia. replace (b + 2 * (2 * i + 1)) with (b + 4 * i + 2) by lia. reflexivity.
Qed.

Lemma init_u64_ole_h : forall b i, init_u64 g b i = ole g (b + 8 * i) 8.
Proof using g Hg.
  intros b i. unfold init_u64. rewrite !init_u32_ole_h. change 8%nat with (4 + 4)%nat. rewrite ole_app_h.
  change (256 ^ Z.of_nat 4) with 4294967296. change (Z.of_nat 4) with 4.
  replace (b + 4 * (2 * i)) with (b + 8 * i) by lia. replace (b + 4 * (2 * i + 1)) with (b + 8 * i + 4) by lia. reflexivity.
Qed.
End Init.

Lemma le8_Z_h : forall v, le8 (wz v) = Z_to_le_bytes 8 v.
Proof. intros v. unfold le8, word_to_le_bytes. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64). apply Z_to_le_bytes_mod. cbn; lia. Qed.
Lemma le4_Z_h : forall v, le4 (wz v) = Z_to_le_bytes 4 v.
Proof. intros v. unfold le4. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64). apply Z_to_le_bytes_mod. cbn; lia. Qed.
Lemma le2_Z_h : forall v, le2 (wz v) = Z_to_le_bytes 2 v.
Proof. intros v. unfold le2. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64). apply Z_to_le_bytes_mod. cbn; lia. Qed.

Local Transparent zseq.
Section Cells.
Variable junk : list byte.
Local Notation g := (orc junk).
Local Notation LEN := (Z.of_nat (length junk)).

Lemma le4_orc_h : forall off, 0 <= off -> off + 4 <= LEN -> le4 (wz (init_u32 g off 0)) = sub junk (Z.to_nat off) 4.
Proof. intros off H0 H. rewrite le4_Z_h, (init_u32_ole_h g (orc_range_h junk)), Z.mul_0_r, Z.add_0_r. apply le_ole_h; [exact H0| exact H]. Qed.
Lemma le8_orc_h : forall off, 0 <= off -> off + 8 <= LEN -> le8 (wz (init_u64 g off 0)) = sub junk (Z.to_nat off) 8.
Proof. intros off H0 H. rewrite le8_Z_h, (init_u64_ole_h g (orc_range_h junk)), Z.mul_0_r, Z.add_0_r. apply le_ole_h; [exact H0| exact H]. Qed.

Lemma u16_map_seq_h : forall (f : Z -> Z) off n s, 0 <= off -> off + 2 * Z.of_nat (s + n) <= LEN ->
  (forall i, Z.of_nat s <= i < Z.of_nat (s + n) -> f i = ole g (off + 2 * i) 2) ->
  u16s (map (fun i => wz (f i)) (map Z.of_nat (seq s n))) = sub junk (Z.to_nat off + 2 * s) (2 * n).
Proof.
  intros f off n. induction n as [|n IH]; intros s H0 H Hf; [reflexivity|].
  cbn [seq map u16s]. rewrite Hf by lia. rewrite le2_Z_h, le_ole_h by lia.
  rewrite (IH (S s)) by (try exact H0; try lia; intros i Hi; apply Hf; lia).
  replace (Z.to_nat (off + 2 * Z.of_nat s)) with (Z.to_nat off + 2 * s)%nat by lia.
  replace (Z.to_nat off + 2 * S s)%nat with (Z.to_nat off + 2 * s + 2)%nat by lia.
  rewrite sub_app_h. f_equal. lia.
Qed.

Lemma av16_orc_h : forall (a : arr) off n, 0 <= off -> 0 <= n -> off + 2 * n <= LEN ->
  (forall i, 0 <= i < n -> arr_get a i = ole g (off + 2 * i) 2) ->
  u16s (av16 a n) = sub junk (Z.to_nat off) (Z.to_nat (2 * n)).
Proof.
  intros a off n H0 Hn H Hf. unfold av16, zseq.
  rewrite (u16_map_seq_h (arr_get a) off (Z.to_nat n) 0) by (try exact H0; try lia; intros i Hi; apply Hf; lia).
  f_equal; lia.
Qed.

Lemma u32_map_seq_h : forall (f : Z -> Z) off n s, 0 <= off -> off + 4 * Z.of_nat (s + n) <= LEN ->
  (forall i, Z.of_nat s <= i < Z.of_nat (s + n) -> Z_to_le_bytes 4 (f i) = Z_to_le_bytes 4 (ole g (off + 4 * i) 4)) ->
  u32s (map (fun i => wz (f i)) (map Z.of_nat (seq s n))) = sub junk (Z.to_nat off + 4 * s) (4 * n).
Proof.
  intros f off n. induction n as [|n IH]; intros s H0 H Hf; [reflexivity|].
  cbn [seq map u32s]. rewrite le4_Z_h, Hf by lia. rewrite le_ole_h by lia.
  rewrite (IH (S s)) by (try exact H0; try lia; intros i Hi; apply Hf; lia).
  replace (Z.to_nat (off + 4 * Z.of_nat s)) with (Z.to_nat off + 4 * s)%nat by lia.
  replace (Z.to_nat off + 4 * S s)%nat with (Z.to_nat off + 4 * s + 4)%nat by lia.
  rewrite sub_app_h. f_equal. lia.
Qed.
End Cells.

Lemma cb_sub_h : forall m A (junk : list byte) (off n : nat), rw_cells usegs m A [CB (length junk) junk] ->
  (off + n <= length junk)%nat -> rw_cells usegs m (A + Z.of_nat off) [CB n (sub junk off n)].
Proof.
  intros m A junk off n H Hn.
  pose proof (rw_cells_split_CB usegs m A [] (length junk) junk [] [off; n; (length junk - off - n)%nat] H ltac:(cbn [sum_nat]; lia)) as S.
  cbn [app mk_CB_cells] in S.
  change ([CB off (firstn off junk); CB n (firstn n (skipn off junk)); CB (length junk - off - n) (firstn (length junk - off - n) (skipn n (skipn off junk)))])
    with ([CB off (firstn off junk)] ++ [CB n (firstn n (skipn off junk))] ++ [CB (length junk - off - n) (firstn (length junk - off - n) (skipn n (skipn off junk)))]) in S.
  apply rw_cells_app in S. destruct S as [_ S]. apply rw_cells_app in S. destruct S as [S _].
  cbn [cells_size csize] in S. rewrite Nat.add_0_r in S. exact S.
Qed.

Lemma cb_subZ_h : forall m A (junk : list byte) (off n : Z), rw_cells usegs m A [CB (length junk) junk] ->
  0 <= off -> 0 <= n -> off + n <= Z.of_nat (length junk) ->
  rw_cells usegs m (A + off) [CB (Z.to_nat n) (sub junk (Z.to_nat off) (Z.to_nat n))].
Proof.
  intros m A junk off n H H0 Hn HL. rewrite <- (Z2Nat.id off) at 1 by lia. apply cb_sub_h; [exact H| lia].
Qed.

Lemma av32_orc : forall junk (a : arr) off n, 0 <= off -> 0 <= n -> off + 4 * n <= Z.of_nat (length junk) ->
  (forall i, 0 <= i < n -> arr_get a i = ole (orc junk) (off + 4 * i) 4) ->
  u32s (av32 a n) = sub junk (Z.to_nat off) (Z.to_nat (4 * n)).
Proof.
  intros junk a off n H0 Hn H Hf. unfold av32, zseq.
  rewrite (u32_map_seq_h junk (arr_get a) off (Z.to_nat n) 0); [f_equal; lia| exact H0| lia|].
  intros i Hi. rewrite Hf by lia. reflexivity.
Qed.
Local Opaque zseq.

Section Recast.
Variable m : mem.
Variable As : Z.
Variable junk : list byte.
Hypothesis H : rw_cells usegs m As [CB (Z.to_nat 7176) junk].
Local Notation g := (orc junk).

Lemma irecast_len : length junk = Z.to_nat 7176.
Proof. exact (proj1 (proj1 (proj1 H))). Qed.
Lemma irecast_lenZ : Z.of_nat (length junk) = 7176.
Proof. rewrite irecast_len. apply Z2Nat.id. lia. Qed.

Local Ltac prep GA off n :=
  pose proof irecast_len as LEN; pose proof irecast_lenZ as LENZ;
  pose proof H as H'; rewrite <- LEN in H';
  pose proof (cb_subZ_h m As junk off n H' ltac:(lia) ltac:(lia) ltac:(lia)) as GA; clear H' LEN.

Lemma irecast_A : rw_cells usegs m As (ist_rawA junk).
Proof.
  prep GA 0 168. rewrite Z.add_0_r in GA.
  eapply rw_cells_recast; [exact GA| |].
  - unfold ist_rawA. cbn [cells_wf cell_wf]. repeat split.
  - unfold ist_rawA, jw. cbn [cells_bytes cbytes].
    rewrite ?le8_orc_h, ?le4_orc_h by lia.
    rewrite (app_nil_r (sub junk (Z.to_nat 0) (Z.to_nat 168))).
    change (sub junk (Z.to_nat 0) (Z.to_nat 168)) with (sub junk (Z.to_nat 0) (sum_nat [8;4;4;4;4;4;4;4;4;8;8;8;4;4;4;4;4;4;8;8;4;4;4;4;8;8;4;4;4;4;4;4;8]%nat)).
    rewrite <- concat_subs_eq_h by lia. reflexivity.
Qed.

Lemma irecast_T : rw_cells usegs m (As + 7160) (ist_rawT junk).
Proof.
  prep GA 7160 16.
  eapply rw_cells_recast; [exact GA| |].
  - unfold ist_rawT, jp. cbn [cells_wf cell_wf]. repeat split. apply sub_length_h. lia.
  - unfold ist_rawT, jw, jp. cbn [cells_bytes cbytes].
    rewrite ?le8_orc_h, ?le4_orc_h by lia.
    rewrite (app_nil_r (sub junk (Z.to_nat 7160) (Z.to_nat 16))).
    change (sub junk (Z.to_nat 7160) (Z.to_nat 16)) with (sub junk (Z.to_nat 7160) (sum_nat [8;4;4]%nat)).
    rewrite <- concat_subs_eq_h by lia. reflexivity.
Qed.

Lemma irecast_lens : u16arr usegs m (As + 168) (av16 (iarr_u16_of g 168 320) 320).
Proof.
  prep GA 168 640. apply u8arr_of_rw_cells in GA. unfold u16arr.
  rewrite (av16_orc_h junk _ 168 320) by (try lia; intros i Hi; unfold iarr_u16_of; rewrite arr_get_init; apply (init_u16_ole_h _ (orc_range_h junk))). exact GA.
Qed.
Lemma irecast_work : u16arr usegs m (As + 808) (av16 (iarr_u16_of g 808 288) 288).
Proof.
  prep GA 808 576. apply u8arr_of_rw_cells in GA. unfold u16arr.
  rewrite (av16_orc_h junk _ 808 288) by (try lia; intros i Hi; unfold iarr_u16_of; rewrite arr_get_init; apply (init_u16_ole_h _ (orc_range_h junk))). exact GA.
Qed.
Lemma irecast_codes : u32arr usegs m (As + 1384) (av32 (iarr_u32_of g 1384 1444) 1444).
Proof.
  prep GA 1384 5776. apply u8arr_of_rw_cells in GA. unfold u32arr. destruct GA as [GB GW]. split.
  - rewrite (av32_orc junk _ 1384 1444) by (try lia; intros i Hi; unfold iarr_u32_of; rewrite arr_get_init; apply (init_u32_ole_h _ (orc_range_h junk))). exact GB.
  - rewrite av32_length. rewrite sub_length_h in GW by lia. exact GW.
Qed.
End Recast.
