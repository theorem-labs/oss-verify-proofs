(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: byte_at and bytes_at moved to lib/asan_agrees_alloc_forced_only/FuzzMemBytes.v,
   which it Requires (Export); its section BYTES names them by local notations; lia's entry points first run ZArithSel's
   hypothesis selection (Local redefinitions after its Requires); Proof using lines that clear unused section variables
   on 27 section lemmas; its top-level ::= of Zify.zify_convert_to_euclidean_division_equations_flag is #[export]. *)
(* Modified by Theorem Labs, 2026-12: its #[export] redefinition of
   Zify.zify_convert_to_euclidean_division_equations_flag made Local. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/FuzzMem.v, SHA-256
   5c1c245623b8719118c437fc1b0c2ef58c327ccb3df04ec13ee7f6d466ee889f; only the target's name and the library's path;
   names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out; loads and names of
   other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/FuzzMem.v, SHA-256
   e68eee853e59a5d4988327f3ca10dad64e5567f58941fbd4d0195faedb2dd148; with the module paths of this target. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require PropExec
  WalkBasicsAndTraceLemmas_SeqExec StoreOkAnd2More WalkBasics TraceLemmas_Files.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PropExec
  WalkBasicsAndTraceLemmas_SeqExec.CatExec
  StoreOkAnd2More.StoreOk WalkBasics.Frame
  WalkBasics.RefMemcpyLib StoreOkAnd2More.Hoare
  TraceLemmas_Files.AgentLib.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require
  L10WalkAndFuzzMemBytes.
Export L10WalkAndFuzzMemBytes.FuzzMemBytes.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_noncert).
Section BYTES.
  Variable segs : list Segment.

  Local Notation byte_at := (L10WalkAndFuzzMemBytes.FuzzMemBytes.byte_at segs).
  Local Notation bytes_at := (L10WalkAndFuzzMemBytes.FuzzMemBytes.bytes_at segs).

  Lemma bytes_at_length : forall m n a, length (bytes_at m a n) = n.
  Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m n; induction n as [|n IH]; intros a; cbn; [reflexivity |
    now rewrite IH]. Qed.

  Lemma bytes_at_app : forall m n1 n2 a,
    bytes_at m a (n1 + n2) = bytes_at m a n1 ++ bytes_at m (a + Z.of_nat n1) n2.
  Proof using segs. ltac2:(PinC.pin_clear [@segs]).
    intros m n1; induction n1 as [|n1 IH]; intros n2 a; cbn [L10WalkAndFuzzMemBytes.FuzzMemBytes.bytes_at Nat.add app].
    - now rewrite Z.add_0_r.
    - rewrite IH. do 2 f_equal. f_equal. lia.
  Qed.

  Lemma bytes_at_snoc : forall m n a,
    bytes_at m a (S n) = bytes_at m a n ++ [byte_at m (a + Z.of_nat n)].
  Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m n a. rewrite <- Nat.add_1_r, bytes_at_app. reflexivity.
    Qed.

  Lemma byte_at_range : forall m a, 0 <= byte_at m a < 256.
  Proof using segs. ltac2:(PinC.pin_clear [@segs]).
    intros m a. unfold L10WalkAndFuzzMemBytes.FuzzMemBytes.byte_at.
    destruct (rdn segs m (Z_to_bv 64 a) 1) as [[|b [|]]|]; try lia.
    pose proof (u8_range b). lia.
  Qed.

  Lemma bytes_at_range : forall m n a, Forall (fun b => 0 <= b < 256) (bytes_at m a n).
  Proof using segs. ltac2:(PinC.pin_clear [@segs]).
    intros m n; induction n as [|n IH]; intros a; cbn; constructor; [apply byte_at_range | apply IH].
  Qed.

  Lemma byte_at_rdn : forall m a (b : byte),
    rdn segs m (Z_to_bv 64 a) 1 = Some [b] -> byte_at m a = bv_unsigned b.
  Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m a b H. unfold L10WalkAndFuzzMemBytes.FuzzMemBytes.byte_at.
    now rewrite H. Qed.

  Lemma rdn_byte_at_v : forall m a (b : byte),
    rdn segs m (Z_to_bv 64 a) 1 = Some [b] -> Z_to_bv 64 (bv_unsigned b) = Z_to_bv 64 (byte_at m a).
  Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m a b H. now rewrite (byte_at_rdn m a b H). Qed.

  Lemma byte_at_ext : forall m m' a,
    m' (Z_to_bv 64 a) = m (Z_to_bv 64 a) -> byte_at m' a = byte_at m a.
  Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m m' a H. unfold L10WalkAndFuzzMemBytes.FuzzMemBytes.byte_at.
    cbn [rdn]. now rewrite
    H. Qed.

  Lemma bytes_at_ext : forall m m' n a,
    (forall i, 0 <= i < Z.of_nat n -> m' (Z_to_bv 64 (a + i)) = m (Z_to_bv 64 (a + i))) ->
    bytes_at m' a n = bytes_at m a n.
  Proof using segs. ltac2:(PinC.pin_clear [@segs]).
    intros m m' n; induction n as [|n IH]; intros a H; [reflexivity|]. cbn
      [L10WalkAndFuzzMemBytes.FuzzMemBytes.bytes_at]. f_equal.
    - apply byte_at_ext. rewrite <- (Z.add_0_r a). apply H. lia.
    - apply IH. intros i Hi. replace (a + 1 + i) with (a + (1 + i)) by lia. apply H. lia.
  Qed.

  Lemma bytes_at_frame : forall m m' rs n a,
    frame_mod m m' rs ->
    (forall i, 0 <= i < Z.of_nat n -> outside (Z_to_bv 64 (a + i)) rs) ->
    bytes_at m' a n = bytes_at m a n.
  Proof using segs. ltac2:(PinC.pin_clear [@segs]).
    intros m m' rs n a [Hout _] Hrs. apply bytes_at_ext. intros i Hi. apply Hout, Hrs, Hi.
  Qed.

  Lemma bytes_at_frame1 : forall m m' n a lo k,
    frame_mod m m' [(Z_to_bv 64 lo, k)] ->
    0 <= a -> a + Z.of_nat n <= lo -> 0 <= lo < 2 ^ 64 ->
    bytes_at m' a n = bytes_at m a n.
  Proof using segs. ltac2:(PinC.pin_clear [@segs]).
    intros m m' n a lo k Hf Ha Hn Hlo. eapply bytes_at_frame; [exact Hf|].
    intros i Hi. cbn [outside]. split; [|exact I].
    unfold in_rng. rewrite !u64_lit by lia. lia.
  Qed.

  Lemma bytes_at_wbytes : forall m n a (wa : word) bs,
    0 <= a -> a + Z.of_nat n <= 2 ^ 64 ->
    bv_unsigned wa + Z.of_nat (length bs) <= 2 ^ 64 ->
    (a + Z.of_nat n <= bv_unsigned wa \/ bv_unsigned wa + Z.of_nat (length bs) <= a) ->
    bytes_at (wbytes m wa bs) a n = bytes_at m a n.
  Proof using segs. ltac2:(PinC.pin_clear [@segs]).
    intros m n a wa bs Ha Hn Hwa Hap. apply bytes_at_ext. intros i Hi.
    apply wbytes_outside; [|exact Hwa]. unfold in_rng. rewrite u64_lit by lia. lia.
  Qed.

  Lemma readable_grows : forall m m' a len,
    mem_grows m m' ->
    (forall i, 0 <= i < len -> exists b : byte, rdn segs m (Z_to_bv 64 (a + i)) 1 = Some [b]) ->
    (forall i, 0 <= i < len -> exists b : byte, rdn segs m' (Z_to_bv 64 (a + i)) 1 = Some [b]).
  Proof using segs. ltac2:(PinC.pin_clear [@segs]).
    intros m m' a len Hg H i Hi. destruct (H i Hi) as [b Hb].
    cbn [rdn] in *. destruct (m (Z_to_bv 64 (a + i))) as [b0|] eqn:Hm.
    - assert (Hm' : m' (Z_to_bv 64 (a + i)) <> None) by (apply Hg; congruence).
      destruct (m' (Z_to_bv 64 (a + i))) as [b1|]; [exists b1; reflexivity | congruence].
    - destruct (m' (Z_to_bv 64 (a + i))) as [b1|]; [exists b1; reflexivity|].
      destruct (seg_rom segs (Z_to_bv 64 (a + i))) as [b2|]; [exists b2; reflexivity | discriminate].
  Qed.

End BYTES.
