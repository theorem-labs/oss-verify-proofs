(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 3 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: two new lemmas and a new tactic: img_run_rw_cells (a run of equal bytes that can
   be read and written is one cell; it is run_rw_cells of
   projects/zlib/checksum_fuzzer/proofs/lib/ck/PAD_handoff0.v, sha256
   d80888c6ecc5d85075e19510db96fb19d61dff454939f87bc349b0668c9906b5
   and
   projects/zlib/checksum_fuzzer/proofs/lib/ck/PBD_handoff0.v, sha256
   ace335d860e758b276c1646c767952b03977f133b057d0d46fe30dff5260bb11,
   for any image, with bytes read from the memory or the image), ro_addr_4segs (ro_addr as one range test for an image
   of four adjacent segments) and zeros_first_of (splits off a first cell of zero bytes); 3 comments are new. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken; 1 comment is reworded. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec Mem Cells MachineStepsAndNumberGoals.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState Mem Cells
  MachineStepsAndNumberGoals.Step.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Section WithSegs.
Variable segs : list Segment.

Fixpoint ro_bytes_b (A : Z) (bs : list byte) : bool :=
  match bs with
  | [] => true
  | b :: bs' =>
      match seg_rom segs (wa A) with
      | Some b' => bv_eqb b b' && ro_addr segs (wa A) && ro_bytes_b (A + 1) bs'
      | None => false
      end
  end.

Lemma ro_bytes_b_sound : forall bs A, ro_bytes_b A bs = true -> ro_bytes segs A bs.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  induction bs as [|b bs IH]; intros A H; cbn in *; [exact I|].
  destruct (seg_rom segs (wa A)) as [b'|] eqn:E; [|discriminate].
  apply andb_prop in H. destruct H as [H1 H3]. apply andb_prop in H1. destruct H1 as [H1 H2].
  unfold bv_eqb in H1. apply Z.eqb_eq in H1. apply bv_eq in H1. subst b'.
  split; [split; [exact E| exact H2]|]. apply IH. exact H3.
Qed.

Lemma ro_cells_image : forall m A bs,
  mem_inv segs m -> ro_bytes_b A bs = true -> (0 <= A)%Z -> (A + Z.of_nat (length bs) <= 2^64)%Z ->
  ro_cells segs m A [CB (length bs) bs].
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros m A bs Hinv Hb HA Hl. split.
  - cbn. split; [reflexivity|exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. apply ro_bytes_at; try assumption.
    apply ro_bytes_b_sound. exact Hb.
Qed.

Fixpoint image_bytes (A : Z) (n : nat) : option (list byte) :=
  match n with
  | O => Some []
  | S n' => match seg_rom segs (wa A), image_bytes (A + 1) n' with
            | Some b, Some bs => Some (b :: bs)
            | _, _ => None
            end
  end.

Lemma image_bytes_length : forall n A bs, image_bytes A n = Some bs -> length bs = n.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  induction n as [|n IH]; intros A bs H; cbn in H.
  - inversion H. reflexivity.
  - destruct (seg_rom segs (wa A)); [|discriminate]. destruct (image_bytes (A + 1) n) eqn:E; [|discriminate].
    inversion H. cbn. f_equal. eapply IH. exact E.
Qed.

End WithSegs.

(* A run of n equal bytes b that are read from the memory or, where the memory holds none, from the image, and that are
   all writable: one cell of n bytes. *)
Lemma img_run_rw_cells : forall segs m A n (b : byte),
  (0 <= n)%Z -> (forall i, (0 <= i < n)%Z -> mrd segs m (wa (A + i)) = Some b) -> wr_at segs m A n ->
  rw_cells segs m A [CB (Z.to_nat n) (repeat b (Z.to_nat n))].
Proof.
  intros segs m A n b Hn Hz (W1 & W2 & W3). split.
  - split; [cbn; split; [rewrite repeat_length; reflexivity| exact I]|].
    cbn [cells_bytes cbytes]. rewrite app_nil_r. split; [lia|]. split; [rewrite repeat_length, Z2Nat.id by lia; lia|].
    intros i Hi. rewrite repeat_length in Hi. rewrite (nth_error_repeat b Hi).
    rewrite (Hz (Z.of_nat i) ltac:(lia)). reflexivity.
  - cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by lia. split; [lia|]. split; [lia|]. exact W3.
Qed.

(* Splits off the first of two adjacent cells, the run of [n] zero bytes at [a].  [join] puts two cells together,
   [cover] gives the run from a test that the facts [HM] on the memory [m] cover it, and [chunk] makes the run a cell.
   The test is proved on its own, so that Qed keeps its VM cast; as an argument inside the applied lemma it would
   be evaluated again without the VM. *)
Ltac zeros_first_of join cover chunk V m HM a n :=
  eapply join;
  [let Z := fresh in pose proof (cover V m _ a n HM ltac:(vm_compute; reflexivity)) as Z;
   apply (chunk a n a n Z); lia|].

(* ro_addr as one range test, for an image of four adjacent segments of which the first two are read-only and the last
   two writable.  The first premise is the image's segment search, written as range tests. *)
Lemma ro_addr_4segs : forall segs (a : word) b0 b1 b2 b3 b4 s0 s1 s2 s3,
  find_segment segs (bv_unsigned a) 1
  = (if (b0 <=? bv_unsigned a)%Z && (bv_unsigned a + 1 <=? b1)%Z then Some s0
     else if (b1 <=? bv_unsigned a)%Z && (bv_unsigned a + 1 <=? b2)%Z then Some s1
     else if (b2 <=? bv_unsigned a)%Z && (bv_unsigned a + 1 <=? b3)%Z then Some s2
     else if (b3 <=? bv_unsigned a)%Z && (bv_unsigned a + 1 <=? b4)%Z then Some s3
     else None)%bool ->
  (b0 <= b1)%Z -> (b1 <= b2)%Z -> (b2 <= b3)%Z ->
  seg_writable s0 = false -> seg_writable s1 = false -> seg_writable s2 = true -> seg_writable s3 = true ->
  ro_addr segs a = ((b0 <=? bv_unsigned a)%Z && (bv_unsigned a <? b2)%Z)%bool.
Proof.
  intros segs a b0 b1 b2 b3 b4 s0 s1 s2 s3 F H1 H2 H3 W0 W1 W2 W3. unfold ro_addr. rewrite F. clear F.
  generalize (bv_unsigned a). intros z.
  assert (C : (z < b0 \/ b0 <= z < b1 \/ b1 <= z < b2 \/ b2 <= z < b3 \/ b3 <= z)%Z) by lia.
  repeat destruct C as [C|C];
    repeat match goal with
           | |- context [Z.leb ?x ?y] =>
               first [rewrite (proj2 (Z.leb_le x y)) by lia | rewrite (proj2 (Z.leb_gt x y)) by lia]; cbn [andb]
           | |- context [Z.ltb ?x ?y] =>
               first [rewrite (proj2 (Z.ltb_lt x y)) by lia | rewrite (proj2 (Z.ltb_ge x y)) by lia]; cbn [andb]
           end; rewrite ?W0, ?W1, ?W2; try reflexivity.
  destruct (Z.leb (z + 1) b4); [rewrite W3|]; reflexivity.
Qed.

Definition reservedZ (segs : list Segment) : list (Z * Z) :=
  map (fun p => (bv_unsigned (fst p), bv_unsigned (snd p))) (segments_reserved segs).

