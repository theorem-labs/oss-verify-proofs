(*                      (                         ;                    start,        order,            ed.2 MINE): the AU edition of
   the 11-15 Both D17b/Both/DUA/Zc/ZcKitA2.v (      unreplayed copy, 0 replay lines), names kept (   ), by the Both route:
   port_r4 +            , retarget_r5 +             (                         ).
   The route holds because the AU r2 compress2_z, compress2, compress, deflateInit_, deflateInit2_ and deflateEnd are
   EQUAL up to addresses to the 11-15 Both asan-ubsan build's (1064 / 132 / 136 / 28 / 2276 / 980 bytes, the same
   instruction counts; their 12 differing instructions are low halves of PC-relative pairs that name the same symbol +
   offset on both: the shadow .got slot, the stack-use-after-return flag's .got slot, z_errmsg's .got slot, zcalloc,
   zcfree, the frame description string and the version string (both STR-EQUAL), and one .rodata constant whose loaded
   value is equal); deflate and its block functions likewise (D6A/DeflApiF6a's header). __asan_memset is the runtime
   contract (Hypothesis AMEMSET), the stack-malloc call goes through J6BA/IbRt6a / IbStk6a (          /          ).
   Retarget: no image literal (retarget_r5 made no change). Statements and proofs as the 11-15 text. *)
(*            (shared C5               , rules                ):                           ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* unit-d            (ZC on ASan, W1 block 1e): cell conversions compress2's entry needs on the dsl ASan image. A
   writable range off the image holds some bytes (          's IbPostKitA.rw_cb_of_wviewA, restated); a cell list as
   another with the same bytes; one-byte zero shadow cells as shz0 (I6A/It6a_25r.shz0_of_cells, restated); the
   z_stream as deflateInit_ takes it, from memset's 24 zero bytes between two junk ranges. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Cells Mem Step Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABytes.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).

(** a writable range off the image holds some bytes *)
Lemma zc_rw_cb_of_wview : forall (m : mem) A (n : nat), 0 <= A -> A + Z.of_nat n <= 2^64 ->
  (A + Z.of_nat n <= AddrAU.img_lo \/ AddrAU.img_hi <= A) ->
  (forall a, A <= a < A + Z.of_nat n -> wview psegs m (wa a) <> None) -> exists bs, rw_cells psegs m A [CB n bs].
Proof.
  intros m A n H0 H1 HR W.
  assert (S : stk psegs m A (A + Z.of_nat n)).
  { split; [lia|]. split; [lia|]. intros a Ha. pose proof (W a Ha) as Wa. split; [exact Wa|].
    rewrite ref_wview_overlay in Wa by (rewrite wa_unsigned by lia; lia).
    rewrite ref_mrd_overlay by (rewrite wa_unsigned by lia; lia).
    destruct (m (wa a)) as [b|]; [exists b; reflexivity| contradiction]. }
  destruct (stk_carve psegs m A (A + Z.of_nat n) n S ltac:(lia)) as [_ (junk & RW)].
  replace (A + Z.of_nat n - Z.of_nat n) with A in RW by lia. exists junk. exact RW.
Qed.

(** a cell list as another with the same bytes *)
Lemma zc_rw_cells_rebytes : forall (m : mem) A cs cs', rw_cells psegs m A cs -> cells_wf cs' ->
  cells_bytes cs' = cells_bytes cs -> rw_cells psegs m A cs'.
Proof.
  intros m A cs cs' [[Hwf Hb] Hw] Hwf' E. split; [split; [exact Hwf'| rewrite E; exact Hb]|].
  rewrite <- (cells_bytes_length cs' Hwf'), E, (cells_bytes_length cs Hwf). exact Hw.
Qed.

(** one-byte zero shadow cells over a granule-aligned range make its shz0 *)
Lemma zc_mrd_cell1_0 : forall m a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell s6a_segs m a 1 0 -> Mem.mrd s6a_segs m (Mem.wa a) = Some (Z_to_bv 8 0).
Proof.
  intros m a H. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell in H. change (Z_to_le_bytes 1 0) with [Z_to_bv 8 0] in H.
  rewrite Mem.rdn_unfold in H. cbv beta iota in H. change (Mem.wa a) with (zw a).
  destruct (Mem.mrd s6a_segs m (zw a)) as [b|]; [|discriminate].
  rewrite Mem.rdn_unfold in H. cbv beta iota in H. injection H as Hb. rewrite Hb. reflexivity.
Qed.

Lemma zc_shz0_of_cells : forall m P n, 0 <= P -> P mod 8 = 0 -> 0 < n -> P + 8 * n <= 2 ^ 60 ->
  (forall i, 0 <= i < n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell s6a_segs m (P / 2 ^ 3 + 2147450880 + i) 1 0) -> shz0 s6a_segs m P (8 * n).
Proof.
  intros m P n H0 H8 Hn HT C. unfold shz0, Arr.u8ro, Mem.bytes_at.
  assert (EN : nshz P (8 * n) = Z.to_nat n).
  { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. f_equal. Z.to_euclidean_division_equations; lia. }
  assert (ES : shadow_of P = P / 2 ^ 3 + 2147450880) by apply shadow_of_div.
  rewrite EN, ES, repeat_length. assert (0 <= P / 2 ^ 3 <= 2 ^ 57) by (change (2 ^ 3) with 8; Z.to_euclidean_division_equations; lia).
  split; [lia|]. split; [lia|]. intros i Hi. rewrite nth_error_repeat by exact Hi. apply zc_mrd_cell1_0. apply C. lia.
Qed.

(** the z_stream as deflateInit_ takes it: 64 junk bytes, memset's 24 zero bytes (zalloc, zfree, opaque), 24 junk *)
Lemma zc_strm_of_pieces : forall (m : mem) P a b,
  rw_cells psegs m P [CB 64 a] -> rw_cells psegs m (P + 64) [CB 24 (repeat (MemFill.ms_bb 0) 24)] ->
  rw_cells psegs m (P + 88) [CB 24 b] ->
  rw_cells psegs m P [CB 64 a; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); CB 24 b].
Proof.
  intros m P a b HA HZ HB.
  assert (Z3 : rw_cells psegs m (P + 64) [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]).
  { eapply zc_rw_cells_rebytes; [exact HZ | cbn; tauto | vm_compute; reflexivity]. }
  change [CB 64 a; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); CB 24 b]
    with ([CB 64 a] ++ ([C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)] ++ [CB 24 b])).
  apply (proj2 (ABytes.rw_cells_app psegs m P _ _)). split; [exact HA|].
  apply (proj2 (ABytes.rw_cells_app psegs m _ _ _)). cbn [cells_size csize]. split.
  - replace (P + Z.of_nat (64 + 0)) with (P + 64) by lia. exact Z3.
  - replace (P + Z.of_nat (64 + 0) + Z.of_nat (8 + (8 + (8 + 0)))) with (P + 88) by lia. exact HB.
Qed.
