(*                         (                   ;             mapping row SerWinU -> SerWinA, approved       ): the AU twin of
        's D17b/DU/Tr2/Sp/SerWinU.v (             ), relabelled DU -> DUAU: AddrU -> AddrAU, DUImg -> DAUImg, the rw- segment 3
   Tgt_checksum_fuzzer_dsl_ubsan_segment_003 -> Tgt_checksum_fuzzer_dsl_asan_ubsan_segment_003 (DAUImg l.69), the names
   *U -> *A, and ser_win's AU symbol size AddrAU.dz_ser_win (the 32 KiB buffer and its ASan redzone) for U's 32768. Tree path
   D17b/DUAU/Tr2/Sp/SerWinA.v. dsl.c's static ser_win (AU segment 3 [seg3_lo, img_hi)) is free cells in ANY memory: the
            carries segment 3 in full, so every byte reads and is writable whatever the heap holds. *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec Mem Cells Step Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_SerWinA () := KReplay.lz_vm "##,vK47Corelib4Init5Logic2eq01I!s@19Datatypes4bool00K!sFA!sf3!t$,0C<9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b4DUAU3Tr22Sp7SerWinA:all_bytesAC4ELinuxProcessSemantics?!s<2<MemImageType9seg!sf%C6!tj,!tc36images9AsanUbsanE!s0+_segment_003!uUu<ser_win_offAC56Stdlib6ZArith6BinInt1Z6to_nat!w^,7Numbers7BinNums1Z02!sD=8positive!sKI1!sKG3".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Notation seg3 := Tgt_checksum_fuzzer_dsl_asan_ubsan_segment_003.
(* lia does not evaluate [2 ^ 64] here *)
Lemma two64A : 2 ^ 64 = 18446744073709551616. Proof. reflexivity. Qed.
#[local] Ltac zl := try rewrite two64A; lia.

(** [k] bytes of a segment's          from [off] on all decode (SerWinU.all_bytes, word for word) *)
Fixpoint all_bytesA (chunks : list PrimString.string) (off : N) (k : nat) : bool :=
  match k with
  | O => true
  | S k' => match segment_byte_at chunks off with Some _ => all_bytesA chunks (off + 1)%N k' | None => false end
  end.
Lemma all_bytesA_some : forall k chunks off, all_bytesA chunks off k = true ->
  forall i, (i < k)%nat -> segment_byte_at chunks (off + N.of_nat i)%N <> None.
Proof.
  induction k as [|k IH]; intros chunks off H i Hi; [lia|]. cbn [all_bytesA] in H.
  destruct (segment_byte_at chunks off) as [b|] eqn:E; [| discriminate H].
  destruct i as [|i].
  - rewrite N.add_0_r, E. discriminate.
  - replace (off + N.of_nat (S i))%N with ((off + 1) + N.of_nat i)%N by lia. apply (IH chunks (off + 1)%N H i). lia.
Qed.

(** ser_win's offset in segment 3, and the          check over its dz_ser_win bytes (by computation) *)
Definition ser_win_offA : N := Z.to_N (AddrAU.d_ser_win - AddrAU.seg3_lo).
Lemma ser_win_bytes_okA : all_bytesA (seg_bytes seg3) ser_win_offA (Z.to_nat AddrAU.dz_ser_win) = true.
Proof. ltac2:(KReplay.run1z (kr_t_SerWinA ()) [] "##$up%1g0000g000JS1!s-$jS11O2g001JQ!s8$1dg003Ag004@O1g005Cg006bg007Bg007`S12Q!s%Fg008E!s-&jO1!s$D3Q11O3do").
Qed.
Lemma seg3_rwA : seg_writable seg3 = true /\ seg_readable seg3 = true /\ Z.of_N (seg_base seg3) = AddrAU.seg3_lo.
Proof. vm_compute. auto. Qed.

(** each of ser_win's bytes reads and is writable, in any memory *)
Lemma ser_win_viewsA : forall (m : word -> option byte) i, (i < Z.to_nat AddrAU.dz_ser_win)%nat ->
  wview psegs m (wa (AddrAU.d_ser_win + Z.of_nat i)) <> None /\ mrd psegs m (wa (AddrAU.d_ser_win + Z.of_nat i)) <> None.
Proof.
  intros m i Hi.
  assert (Ex : bv_unsigned (wa (AddrAU.d_ser_win + Z.of_nat i)) = AddrAU.d_ser_win + Z.of_nat i).
  { apply wa_unsigned. zl. }
  pose proof (all_bytesA_some _ _ _ ser_win_bytes_okA i Hi) as SB.
  destruct seg3_rwA as (W & R & B).
  unfold wview, mrd, seg_rom, memory_read. change (Z.of_N 1) with 1.
  rewrite p_find_segment_1 by (rewrite Ex; lia). rewrite Ex.
  set (x := AddrAU.d_ser_win + Z.of_nat i) in *.
  assert (XR : AddrAU.seg3_lo <= x /\ x + 1 <= AddrAU.img_hi) by (subst x; lia).
  assert (C1 : (AddrAU.img_lo <=? x) && (x + 1 <=? AddrAU.seg1_lo) = false) by (apply andb_false_iff; right; apply Z.leb_gt; lia).
  assert (C2 : (AddrAU.seg1_lo <=? x) && (x + 1 <=? AddrAU.seg2_lo) = false) by (apply andb_false_iff; right; apply Z.leb_gt; lia).
  assert (C3 : (AddrAU.seg2_lo <=? x) && (x + 1 <=? AddrAU.seg3_lo) = false) by (apply andb_false_iff; right; apply Z.leb_gt; lia).
  assert (C4 : (AddrAU.seg3_lo <=? x) && (x + 1 <=? AddrAU.img_hi) = true) by (apply andb_true_iff; split; apply Z.leb_le; lia).
  rewrite C1, C2, C3, C4. clear C1 C2 C3 C4 XR. subst x.
  rewrite W, R, B.
  replace (Z.to_N (AddrAU.d_ser_win + Z.of_nat i - AddrAU.seg3_lo)) with (ser_win_offA + N.of_nat i)%N by (unfold ser_win_offA; lia).
  change (N.to_nat 1) with 1%nat. cbn [segment_read_bytes].
  destruct (segment_byte_at (seg_bytes seg3) (ser_win_offA + N.of_nat i)) as [b|] eqn:E; [| contradiction].
  destruct (m (wa (AddrAU.d_ser_win + Z.of_nat i))); split; cbv beta iota; discriminate.
Qed.

(** the free-cells fact the serializer needs (the whole symbol: the getdict buffer and its redzone) *)
Lemma ser_win_freeA : forall (m : word -> option byte),
  exists junk : list byte, rw_cells psegs m AddrAU.d_ser_win [CB (Z.to_nat AddrAU.dz_ser_win) junk].
Proof.
  intros m.
  set (f := fun i : nat => match mrd psegs m (wa (AddrAU.d_ser_win + Z.of_nat i)) with Some b => b | None => Z_to_bv 8 0 end).
  exists (map f (seq 0 (Z.to_nat AddrAU.dz_ser_win))).
  assert (L : length (map f (seq 0 (Z.to_nat AddrAU.dz_ser_win))) = Z.to_nat AddrAU.dz_ser_win) by (rewrite length_map, length_seq; reflexivity).
  split; [split|].
  - cbn [cells_wf cell_wf]. split; [exact L| exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. split; [lia|]. split; [rewrite L; zl|].
    intros i Hi. rewrite L in Hi. rewrite nth_error_map, nth_error_seq.
    replace ((i <? Z.to_nat AddrAU.dz_ser_win)%nat) with true by (symmetry; apply Nat.ltb_lt; exact Hi). cbn [option_map]. try rewrite Nat.add_0_l.
    unfold f. destruct (ser_win_viewsA m i ltac:(lia)) as [_ RD].
    destruct (mrd psegs m (wa (AddrAU.d_ser_win + Z.of_nat i))); [reflexivity| contradiction].
  - cbn [cells_size csize]. split; [lia|]. split; [zl|].
    intros i Hi. replace (AddrAU.d_ser_win + i) with (AddrAU.d_ser_win + Z.of_nat (Z.to_nat i)) by lia.
    exact (proj1 (ser_win_viewsA m (Z.to_nat i) ltac:(lia))).
Qed.
