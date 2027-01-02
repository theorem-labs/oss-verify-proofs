(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* B twin (       ,           ;                    option (a)):                  over               , md5                                  *)
(* [B14]                         DEV d1 (              , lit64 census): the two string blocks S_SHORT / S_OVER sit in
   are CS_ACC's (       ,        ) and (       ,        ), the 64-aligned 1.4 rows of        's B RT_rep edition
   (        , l.173) and of the ASan 1.4 W5AB/RTB_drv; the text pass had moved them to (       ,        ) /
   (       ,        ) by a string's delta.  S_SHORT         + 31 and S_OVER         + 31 are inside both. *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(*             ,                   (AF_DRV route (a),           /       ;       's         ).  NEW.
         's RTBA r2 carries drv_consts m in ART (ART_BA := ART_B /\ lay_link /\ drv_consts m).  A contract owner's RTBA
   discharge shows drv_consts at the post.  Of drv_consts' six facts:
   - the four ro_cells (GOT_STDERR / GOT_LLVMINIT at         + 16, STDERR_VAR at         + 8, GOT_SSP at         + 8)
     sit in WRITABLE image segments: they need a frame, [drv_keep m m'];
   - the two accs (S_SHORT 31, S_OVER 31) follow from ART_A at the post: shadow_rep's static_acc covers them through
     CS_ACC's (       ,        ) and (       ,        ) at 1.4 ([art_drv_acc]).
   [drv_consts_keep] puts them together.  [RTB_LDf L] is RTB with ART := ART_B /\ L (lay) /\ drv_consts:       's RTBA r2
   is RTB_LDf of lay_link's two equations, by conversion. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  ubsan_halts.Lib.Arr ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RT_B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RTB_rec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB. From
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtSymsB. Local Notation symaddr x :=
  ltac:(symaddr_of constr:((x)%Z)) (only parsing).
Local Notation asegs := RtImageB.rtb_psegs.
Local Notation mem := (word -> option byte).
Import ListNotations.
Open Scope Z_scope.

(** the frame the four writable cells need *)
(* r-cmp (       ,           s1): and the bcmp cells (D_defs.cmp_cells), last *)
Definition drv_keep (m m' : mem) : Prop :=
  forall a : word, (0xc1128 <= bv_unsigned a < 0xc1130 \/ 0xc1e90 <= bv_unsigned a < 0xc1ea0 \/ 0xc1ec0 <= bv_unsigned a < 0xc1ec8
                    \/ CMP_REALS <= bv_unsigned a < CMP_REALS + 16 \/ CMP_FLAGS <= bv_unsigned a < CMP_FLAGS + 2) ->
    m' a = m a.

Lemma drv_keep_refl : forall m, drv_keep m m.
Proof. intros m a _. reflexivity. Qed.

Lemma drv_keep_trans : forall m1 m2 m3, drv_keep m1 m2 -> drv_keep m2 m3 -> drv_keep m1 m3.
Proof. intros m1 m2 m3 H1 H2 a Ha. rewrite (H2 a Ha). exact (H1 a Ha). Qed.

(** a write set that misses the three windows keeps them *)
Lemma drv_keep_munch : forall W (m m' : mem), munch W m m' ->
  disjoint_from W 0xc1128 8 -> disjoint_from W 0xc1e90 16 -> disjoint_from W 0xc1ec0 8 ->
  disjoint_from W CMP_REALS 16 -> disjoint_from W CMP_FLAGS 2 -> drv_keep m m'.
Proof.
  intros W m m' MU D1 D2 D3 D4 D5 a [Ha|[Ha|[Ha|[Ha|Ha]]]]; apply MU.
  - apply (disjoint_outside W 0xc1128 8); [exact D1| lia].
  - apply (disjoint_outside W 0xc1e90 16); [exact D2| lia].
  - apply (disjoint_outside W 0xc1ec0 8); [exact D3| lia].
  - apply (disjoint_outside W CMP_REALS 16); [exact D4| lia].
  - apply (disjoint_outside W CMP_FLAGS 2); [exact D5| lia].
Qed.

Lemma bytes_at_keep : forall (m m' : mem) A bs, bytes_at asegs m A bs ->
  (forall i, (i < length bs)%nat -> m' (wa (A + Z.of_nat i)) = m (wa (A + Z.of_nat i))) -> bytes_at asegs m' A bs.
Proof.
  intros m m' A bs (H0 & H1 & H) K. split; [exact H0|]. split; [exact H1|].
  intros i Hi. unfold mrd in *. rewrite (K i Hi). exact (H i Hi).
Qed.

Lemma ro_cells_keep8 : forall (m m' : mem) A x, ro_cells asegs m A [C8 x] ->
  (forall a : word, A <= bv_unsigned a < A + 8 -> m' a = m a) -> 0 <= A -> A + 8 <= 2 ^ 64 -> ro_cells asegs m' A [C8 x].
Proof.
  intros m m' A x (Hwf & Hb) K H0 H1. split; [exact Hwf|]. apply (bytes_at_keep m m' A _ Hb).
  intros i Hi. rewrite (cells_bytes_length _ Hwf) in Hi. cbn [cells_size csize Nat.add] in Hi.
  apply K. rewrite wa_unsigned by lia. lia.
Qed.

Lemma acc_sub : forall (m : mem) a n b k, acc asegs m a n -> a <= b -> b + k <= a + n -> acc asegs m b k.
Proof.
  intros m a n b k H H1 H2 i Hi. replace (b + i) with (a + (b - a + i)) by lia. apply H. lia.
Qed.

Lemma art_drv_acc : forall S (m : mem), ART_A S m -> acc asegs m S_SHORT 31 /\ acc asegs m S_OVER 31.
Proof.
  intros S m (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & SA) & _).
  unfold static_acc in SA. rewrite Forall_forall in SA.
  assert (I1 : In ((symaddr (RtSymsB.sec_rodata + 0xf6a0)), (symaddr (RtSymsB.sec_rodata + 0xf720))) CS_ACC) by (unfold CS_ACC; repeat (first [left; reflexivity | right])).
  assert (I2 : In (0x15840, (symaddr (Symbols.AsanUbsan.Sec.s_rodata + 0x55e0))) CS_ACC) by (unfold CS_ACC; repeat
    (first [left; reflexivity | right])).
  pose proof (SA _ I1) as A1. pose proof (SA _ I2) as A2. cbn [fst snd] in A1, A2.
  unfold S_SHORT, S_OVER. split; [apply (acc_sub m _ _ _ _ A1) | apply (acc_sub m _ _ _ _ A2)]; lia.
Qed.

(** r-cmp: any cell list, its byte size given *)
Lemma ro_cells_keepN : forall (m m' : mem) A cs n, Z.of_nat (cells_size cs) = n -> ro_cells asegs m A cs ->
  (forall a : word, A <= bv_unsigned a < A + n -> m' a = m a) -> 0 <= A -> A + n <= 2 ^ 64 -> ro_cells asegs m' A cs.
Proof.
  intros m m' A cs n En (Hwf & Hb) K H0 H1. split; [exact Hwf|]. apply (bytes_at_keep m m' A _ Hb).
  intros i Hi. rewrite (cells_bytes_length _ Hwf) in Hi.
  apply K. rewrite wa_unsigned by lia. lia.
Qed.

Lemma drv_consts_keep : forall S (m m' : mem), drv_consts m -> drv_keep m m' -> ART_A S m' -> drv_consts m'.
Proof.
  intros S m m' ((C1 & C2) & C3 & C4 & _ & _ & (CF & CR)) K HA'.
  pose proof (art_drv_acc S m' HA') as (A1 & A2).
  unfold drv_consts, stderr_cells. unfold GOT_STDERR, STDERR_VAR, GOT_SSP, GOT_LLVMINIT in *.
  refine (conj (conj _ _) (conj _ (conj _ (conj A1 (conj A2 (conj _ _)))))).
  - apply (ro_cells_keep8 m m' _ _ C1); [intros a Ha; apply K; lia | lia | lia].
  - apply (ro_cells_keep8 m m' _ _ C2); [intros a Ha; apply K; lia | lia | lia].
  - apply (ro_cells_keep8 m m' _ _ C3); [intros a Ha; apply K; lia | lia | lia].
  - apply (ro_cells_keep8 m m' _ _ C4); [intros a Ha; apply K; lia | lia | lia].
  - (* r-cmp: the bcmp cells *)
    apply (ro_cells_keepN m m' CMP_FLAGS [Cells.C1 (Z_to_bv 8 1); Cells.C1 (Z_to_bv 8 1)] 2 eq_refl CF);
      [intros a Ha; apply K; lia | lia | lia].
  - apply (ro_cells_keepN m m' CMP_REALS [C8 (Z_to_bv 64 0xba214); C8 (Z_to_bv 64 0xba144)] 16 eq_refl CR);
      [intros a Ha; apply K; lia | lia | lia].
Qed.

(** RTB with ART := ART_B /\ L (lay) /\ drv_consts (      's RTBA r2 shape, for a layout-only L) *)
Definition RTB_LDf (L : layoutA -> Prop) : rt_sig :=
  mkRTS rtsB (fun B m => ART_B B m /\ L (lay (fst B)) /\ drv_consts m) (fun B mo => ARTM_A (fst B) mo) live_B frames_B
    (fun B => rtA_allow (fst B)) sp0_B (fun B => rtA_credit (fst B)) (fun B => l_vsh (lay (fst B))).
