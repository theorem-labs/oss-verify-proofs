(*                          (                      ; for          's K_INF and          's K_DEF): the UBSan twin of      's
                     (unit-d rev4, "the P twin of           "; the 11-15            is not in      ), relabelled DP -> DU only:
   AddrP -> AddrU, DPImg -> DUImg, the rw- segment 3 Src_zlib_checksum_fuzzer_dsl_segment_003 ->
   Tgt_checksum_fuzzer_dsl_ubsan_segment_003 (DUImg l.69), the names ser_win_freeP -> ser_win_freeU. Tree path
   D17b/DU/Tr2/Sp/SerWinU.v. dsl.c's static ser_win (the serializer's 32 KiB getdict buffer at AddrU.d_ser_win, r2 UBSan
   segment 3 [seg3_lo, img_hi)) is free cells in ANY memory: the          carries segment 3 in full, so every byte reads and
   is writable whatever the heap holds. *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import PropExec Mem Cells Step Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_SerWinU () := KReplay.lz_vm "##,9K47Corelib4Init5Logic2eq01I!s@19Datatypes4bool00K!sFA!sf3!t$,0C<9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4D17b2DU3Tr22Sp7SerWinU9all_bytesC4ELinuxProcessSemantics?!s<2<MemImageType9seg!se&6!tb,!t[36images5UbsanA!s+$_segment_003!uEn;ser_win_offC56Stdlib6ZArith6BinInt1Z6to_nat!wF,7Numbers7BinNums1Z02!sD=8positive!sKI3".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Notation seg3 := Tgt_checksum_fuzzer_dsl_ubsan_segment_003.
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
Definition ser_win_off : N := Z.to_N (AddrU.d_ser_win - AddrU.seg3_lo).
Lemma ser_win_bytes_ok : all_bytes (seg_bytes seg3) ser_win_off (Z.to_nat 32768) = true.
Proof. ltac2:(KReplay.run1z (kr_t_SerWinU ()) [] "##$sp%1g0000g000JS1!s-$jS11O2g001JQ!s8$1dg0039g0048O1g0053g006Jg006jg007HS12Q!s%Lg007mO1!s$D3Q11O3do").
Qed.
Lemma seg3_rw : seg_writable seg3 = true /\ seg_readable seg3 = true /\ Z.of_N (seg_base seg3) = AddrU.seg3_lo.
Proof. vm_compute. auto. Qed.

(** each of ser_win's bytes reads and is writable, in any memory *)
Lemma ser_win_views : forall (m : word -> option byte) i, (i < Z.to_nat 32768)%nat ->
  wview psegs m (wa (AddrU.d_ser_win + Z.of_nat i)) <> None /\ mrd psegs m (wa (AddrU.d_ser_win + Z.of_nat i)) <> None.
Proof.
  intros m i Hi.
  assert (Ex : bv_unsigned (wa (AddrU.d_ser_win + Z.of_nat i)) = AddrU.d_ser_win + Z.of_nat i).
  { apply wa_unsigned. zl. }
  pose proof (all_bytes_some _ _ _ ser_win_bytes_ok i Hi) as SB.
  destruct seg3_rw as (W & R & B).
  unfold wview, mrd, seg_rom, memory_read. change (Z.of_N 1) with 1.
  rewrite p_find_segment_1 by (rewrite Ex; lia). rewrite Ex.
  (*       ser_win lies in segment 3 [seg3_lo, img_hi); the four window tests directly (SerWinP's 8-way destruct: 3.3 s u) *)
  set (x := AddrU.d_ser_win + Z.of_nat i) in *.
  assert (XR : AddrU.seg3_lo <= x /\ x + 1 <= AddrU.img_hi) by (subst x; lia).
  assert (C1 : (AddrU.img_lo <=? x) && (x + 1 <=? AddrU.seg1_lo) = false) by (apply andb_false_iff; right; apply Z.leb_gt; lia).
  assert (C2 : (AddrU.seg1_lo <=? x) && (x + 1 <=? AddrU.seg2_lo) = false) by (apply andb_false_iff; right; apply Z.leb_gt; lia).
  assert (C3 : (AddrU.seg2_lo <=? x) && (x + 1 <=? AddrU.seg3_lo) = false) by (apply andb_false_iff; right; apply Z.leb_gt; lia).
  assert (C4 : (AddrU.seg3_lo <=? x) && (x + 1 <=? AddrU.img_hi) = true) by (apply andb_true_iff; split; apply Z.leb_le; lia).
  rewrite C1, C2, C3, C4. clear C1 C2 C3 C4 XR. subst x.
  rewrite W, R, B.
  replace (Z.to_N (AddrU.d_ser_win + Z.of_nat i - AddrU.seg3_lo)) with (ser_win_off + N.of_nat i)%N by (unfold ser_win_off; lia).
  change (N.to_nat 1) with 1%nat. cbn [segment_read_bytes].
  destruct (segment_byte_at (seg_bytes seg3) (ser_win_off + N.of_nat i)) as [b|] eqn:E; [| contradiction].
  destruct (m (wa (AddrU.d_ser_win + Z.of_nat i))); split; cbv beta iota; discriminate.
Qed.

(** the free-cells fact the serializer needs *)
Lemma ser_win_freeU : forall (m : word -> option byte),
  exists junk : list byte, rw_cells psegs m AddrU.d_ser_win [CB (Z.to_nat 32768) junk].
Proof.
  intros m.
  set (f := fun i : nat => match mrd psegs m (wa (AddrU.d_ser_win + Z.of_nat i)) with Some b => b | None => Z_to_bv 8 0 end).
  exists (map f (seq 0 (Z.to_nat 32768))).
  assert (L : length (map f (seq 0 (Z.to_nat 32768))) = Z.to_nat 32768) by (rewrite length_map, length_seq; reflexivity).
  split; [split|].
  - cbn [cells_wf cell_wf]. split; [exact L| exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. split; [lia|]. split; [rewrite L; zl|].
    intros i Hi. rewrite L in Hi. rewrite nth_error_map, nth_error_seq.
    replace ((i <? Z.to_nat 32768)%nat) with true by (symmetry; apply Nat.ltb_lt; exact Hi). cbn [option_map]. try rewrite Nat.add_0_l.
    unfold f. destruct (ser_win_views m i ltac:(lia)) as [_ RD].
    destruct (mrd psegs m (wa (AddrU.d_ser_win + Z.of_nat i))); [reflexivity| contradiction].
  - cbn [cells_size csize]. split; [lia|]. split; [zl|].
    intros i Hi. replace (AddrU.d_ser_win + i) with (AddrU.d_ser_win + Z.of_nat (Z.to_nat i)) by lia.
    exact (proj1 (ser_win_views m (Z.to_nat i) ltac:(lia))).
Qed.

(** the same as a stack-style region (         's serwin_stk): every byte of ser_win views and reads, in any memory *)
Lemma serwin_stk : forall (m : word -> option byte), stk psegs m AddrU.d_ser_win (AddrU.d_ser_win + 32768).
Proof.
  intros m. split; [lia|]. split; [zl|]. intros a Ha.
  replace a with (AddrU.d_ser_win + Z.of_nat (Z.to_nat (a - AddrU.d_ser_win))) by lia.
  destruct (ser_win_views m (Z.to_nat (a - AddrU.d_ser_win)) ltac:(lia)) as [W R].
  split; [exact W|]. destruct (mrd psegs m (wa (AddrU.d_ser_win + Z.of_nat (Z.to_nat (a - AddrU.d_ser_win))))) as [b|];
    [exists b; reflexivity| contradiction].
Qed.
