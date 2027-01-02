(* unit-d (Part D, rev4,           ; the P twin of           ): dsl.c's static ser_win (the serializer's 32 KiB deflateGetDictionary buffer at
   AddrP.d_ser_win) is free cells in ANY memory. It lies in the image's rw- segment 3, whose bytes the          carries in
   full (.bss included, as valid hex), so every one of its bytes reads and is writable whatever the heap holds. So the
   serializer needs no MemInvPc conjunct for it:        's interim SER_WIN_P (the P twin) is [ser_win_freeP]. *)
(* r1                          (                       ; SUPERSEDES                                       ): PROOF-ONLY speed fix
   (     /     ): in [ser_win_views] the 8-way destruct over the four segment-window tests (256 lia goals, 3.37 s u) is replaced
   by the four tests decided directly (ser_win lies in segment 3, [seg3_lo, img_hi)), as in its DU twin                         
   252e458c. Statements, names and every other sentence unchanged. *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec Mem Cells Step.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_SerWinP () := KReplay.lz_vm "##,5K47Corelib4Init5Logic2eq01I!s@19Datatypes4bool00K!sFA!sf3!t$,0C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b2DP7SerWinP9all_bytesC4ELinuxProcessSemantics?!s<2<MemImageType9seg!se&6!t`,!tY36images5PlainA!s+$_segment_003!uCl;ser_win_offC56Stdlib6ZArith6BinInt1Z6to_nat!wB,7Numbers7BinNums1Z02!sD=8positive!sKI3".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Notation seg3 := Src_zlib_checksum_fuzzer_dsl_segment_003.
(* lia does not evaluate [2 ^ 64] here *)
Lemma two64 : 2 ^ 64 = 18446744073709551616. Proof. reflexivity. Qed.
#[local] Ltac zl := try rewrite two64; lia.

(** [k] bytes of a segment's          from [off] on all decode *)
Fixpoint all_bytes (chunks : list PrimString.string) (off : N) (k : nat) : bool :=
  match k with
  | O => true
  | S k' => match segment_byte_at chunks off with Some _ => all_bytes chunks (off + 1)%N k' | None => false end
  end.
Lemma all_bytes_some : forall k chunks off, all_bytes chunks off k = true ->
  forall i, (i < k)%nat -> segment_byte_at chunks (off + N.of_nat i)%N <> None.
Proof.
  induction k as [|k IH]; intros chunks off H i Hi; [lia|]. cbn [all_bytes] in H.
  destruct (segment_byte_at chunks off) as [b|] eqn:E; [| discriminate H].
  destruct i as [|i].
  - rewrite N.add_0_r, E. discriminate.
  - replace (off + N.of_nat (S i))%N with ((off + 1) + N.of_nat i)%N by lia. apply (IH chunks (off + 1)%N H i). lia.
Qed.

(** ser_win's offset in segment 3, and the          check over its 32768 bytes (by computation) *)
Definition ser_win_off : N := Z.to_N (AddrP.d_ser_win - AddrP.seg3_lo).
Lemma ser_win_bytes_ok : all_bytes (seg_bytes seg3) ser_win_off (Z.to_nat 32768) = true.
Proof. ltac2:(KReplay.run1z (kr_t_SerWinP ()) [] "##$sp%1g0000g000JS1!s-$jS11O2g001JQ!s8$1dg0037g0046O1g0051g006Fg006fg007DS12Q!s%Lg007iO1!s$D3Q11O3do").
Qed.
Lemma seg3_rw : seg_writable seg3 = true /\ seg_readable seg3 = true /\ Z.of_N (seg_base seg3) = AddrP.seg3_lo.
Proof. vm_compute. auto. Qed.

(** each of ser_win's bytes reads and is writable, in any memory *)
Lemma ser_win_views : forall (m : word -> option byte) i, (i < Z.to_nat 32768)%nat ->
  wview psegs m (wa (AddrP.d_ser_win + Z.of_nat i)) <> None /\ mrd psegs m (wa (AddrP.d_ser_win + Z.of_nat i)) <> None.
Proof.
  intros m i Hi.
  assert (Ex : bv_unsigned (wa (AddrP.d_ser_win + Z.of_nat i)) = AddrP.d_ser_win + Z.of_nat i).
  { apply wa_unsigned. zl. }
  pose proof (all_bytes_some _ _ _ ser_win_bytes_ok i Hi) as SB.
  destruct seg3_rw as (W & R & B).
  unfold wview, mrd, seg_rom, memory_read. change (Z.of_N 1) with 1.
  rewrite p_find_segment_1 by (rewrite Ex; lia). rewrite Ex.
  (* r1 (    ): ser_win lies in segment 3 [seg3_lo, img_hi); the four window tests directly *)
  set (x := AddrP.d_ser_win + Z.of_nat i) in *.
  assert (XR : AddrP.seg3_lo <= x /\ x + 1 <= AddrP.img_hi) by (subst x; lia).
  assert (C1 : (AddrP.img_lo <=? x) && (x + 1 <=? AddrP.seg1_lo) = false) by (apply andb_false_iff; right; apply Z.leb_gt; lia).
  assert (C2 : (AddrP.seg1_lo <=? x) && (x + 1 <=? AddrP.seg2_lo) = false) by (apply andb_false_iff; right; apply Z.leb_gt; lia).
  assert (C3 : (AddrP.seg2_lo <=? x) && (x + 1 <=? AddrP.seg3_lo) = false) by (apply andb_false_iff; right; apply Z.leb_gt; lia).
  assert (C4 : (AddrP.seg3_lo <=? x) && (x + 1 <=? AddrP.img_hi) = true) by (apply andb_true_iff; split; apply Z.leb_le; lia).
  rewrite C1, C2, C3, C4. clear C1 C2 C3 C4 XR. subst x.
  rewrite W, R, B.
  replace (Z.to_N (AddrP.d_ser_win + Z.of_nat i - AddrP.seg3_lo)) with (ser_win_off + N.of_nat i)%N by (unfold ser_win_off; lia).
  change (N.to_nat 1) with 1%nat. cbn [segment_read_bytes].
  destruct (segment_byte_at (seg_bytes seg3) (ser_win_off + N.of_nat i)) as [b|] eqn:E; [| contradiction].
  destruct (m (wa (AddrP.d_ser_win + Z.of_nat i))); split; cbv beta iota; discriminate.
Qed.

(** the free-cells fact the serializer needs (       's SER_WIN_P (the P twin), without its MemInvUc premise) *)
Lemma ser_win_freeP : forall (m : word -> option byte),
  exists junk : list byte, rw_cells psegs m AddrP.d_ser_win [CB (Z.to_nat 32768) junk].
Proof.
  intros m.
  set (f := fun i : nat => match mrd psegs m (wa (AddrP.d_ser_win + Z.of_nat i)) with Some b => b | None => Z_to_bv 8 0 end).
  exists (map f (seq 0 (Z.to_nat 32768))).
  assert (L : length (map f (seq 0 (Z.to_nat 32768))) = Z.to_nat 32768) by (rewrite length_map, length_seq; reflexivity).
  split; [split|].
  - cbn [cells_wf cell_wf]. split; [exact L| exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. split; [lia|]. split; [rewrite L; zl|].
    intros i Hi. rewrite L in Hi. rewrite nth_error_map, nth_error_seq.
    replace ((i <? Z.to_nat 32768)%nat) with true by (symmetry; apply Nat.ltb_lt; exact Hi). cbn [option_map]. try rewrite Nat.add_0_l.
    unfold f. destruct (ser_win_views m i ltac:(lia)) as [_ RD].
    destruct (mrd psegs m (wa (AddrP.d_ser_win + Z.of_nat i))); [reflexivity| contradiction].
  - cbn [cells_size csize]. split; [lia|]. split; [zl|].
    intros i Hi. replace (AddrP.d_ser_win + i) with (AddrP.d_ser_win + Z.of_nat (Z.to_nat i)) by lia.
    exact (proj1 (ser_win_views m (Z.to_nat i) ltac:(lia))).
Qed.

Print Assumptions ser_win_freeP.
