(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * GzI.IRepSK — the laws GzContracts / GzR / GzP take of an inflate relation, for GzI/IRepS's [srepS], over any
      segment list (       , gzio H1d D4; one proof for the plain and the ASan instance)

    - [srepS_agree]: the relation reads only the stream's private 64 bytes [pv + 48, pv + 112), the 7176-byte block
      [S, S + 7176) and the window [W, W + len) (len = the model window's length: SEQ keeps it, [SEQ_win_len]);
    - [srepS_keep]: GzContracts' [zri_keep_law] shape: kept intervals covering those three leave it alone;
    - [srepS_frame]: the frame hypothesis GzR / GzP take: writes that miss them leave it alone (no [wmono] needed:
      writability is read off the bytes, which agree).
    E1/MemRel's cells read through its [agree_out]; [fr_on A n] turns gzio's [agree_on] on [A, A + n) into it. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.Cells ubsan_halts.Lib.Mem ubsan_halts.Lib.Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Gz.GzContracts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.GzP.GzCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface
  ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZlibSpec.zmodel.InflateIeq.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.PropExec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.E1.MemRel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.J6S.ISLayout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzI.IRepS.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Section K.
Context {fx : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.PropExec.FPState}.

(** outside [0, A) and [A + n, A + n + 2^64) is inside [A, A + n) *)
Definition fr_on (A n : Z) : MemRel.franges := [(0, A); (A + n, 2 ^ 64)].

Lemma agree_on_out : forall m m' A n, 0 <= A -> 0 <= n ->
  GzCall.agree_on m m' A n -> MemRel.agree_out (fr_on A n) m m'.
Proof.
  intros m m' A n HA Hn Hag x Hx. apply Hag. unfold fr_on in Hx. cbn [MemRel.in_franges] in Hx.
  pose proof (bv_unsigned_in_range 64 x) as R. unfold bv_modulus in R. cbn in R. lia.
Qed.

Lemma disj_on : forall A n a k, A <= a -> a + k <= A + n -> MemRel.disj_franges (fr_on A n) a k.
Proof. intros A n a k H1 H2 x Hx. unfold fr_on. cbn [MemRel.in_franges]. lia. Qed.

Lemma cells_agree_on : forall segs m m' A n P st w k f,
  GzCall.agree_on m m' A n -> 0 <= A -> 0 <= n -> A <= P -> P + st * k <= A + n -> Z.of_nat w <= st ->
  P + st * k <= 2 ^ 64 ->
  MemRel.cells segs m P st w k f -> MemRel.cells segs m' P st w k f.
Proof.
  intros segs m m' A n P st w k f Hag HA Hn H1 H2 Hw H3 Hc.
  eapply MemRel.cells_agree_out; [exact (agree_on_out m m' A n HA Hn Hag)| apply disj_on; lia| lia| lia| lia| exact Hc].
Qed.

Lemma fields_agree_on : forall segs m m' S L vs size,
  MemRel.fields segs m S L vs -> MemRel.layout_within L size = true -> GzCall.agree_on m m' S size ->
  0 <= S -> 0 <= size -> S + size <= 2 ^ 64 -> MemRel.fields segs m' S L vs.
Proof.
  intros segs m m' S L vs size Hf HL Hag H0 H1 H2.
  eapply MemRel.fields_agree_out; [exact Hf| exact HL| exact (agree_on_out m m' S size H0 H1 Hag)| apply disj_on; lia| lia| lia].
Qed.

Lemma agree_of_munch : forall Wf m m' A n, munch Wf m m' -> disjoint_from Wf A n -> GzCall.agree_on m m' A n.
Proof. intros Wf m m' A n M D x Hx. apply M. eapply disjoint_outside; [exact D| exact Hx]. Qed.

Lemma SEQ_win_len : forall s s', InflateIeq.SEQ s s' -> arr_len (is_window s') = arr_len (is_window s).
Proof. intros s s' (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & WL & _). exact WL. Qed.

Variable segs : list Segment.
Variables (LF DF zc zf : Z) (placed : Z -> Z -> Prop) (msgok : Z -> Z -> Prop).

Lemma srepS_at_agree : forall m m' pv z s S W,
  srepS_at segs LF DF zc zf placed msgok m pv z s S W ->
  GzCall.agree_on m m' (pv + 48) 64 -> GzCall.agree_on m m' S IS_SIZE_S ->
  (W <> 0 -> GzCall.agree_on m m' W (arr_len (is_window s))) ->
  srepS_at segs LF DF zc zf placed msgok m' pv z s S W.
Proof.
  intros m m' pv z s S W H A1 A2 A3.
  unfold srepS_at, zsprivS, isk_wrS, ISLayout.isl_scalars, IS_SIZE_S in *.
  destruct H as (((msgp & jdt & jrs & MO & ZC) & ZR) & HH & HW & HM & SC & CL & CW & CC & CWn & RG & (WS & WW & WP)
                 & AP & IV).
  change ISLayout.isl_SIZE with 7176 in *.
  pose proof WS as (S0 & S1 & _).
  pose proof IV as (_ & _ & _ & _ & _ & _ & _ & IVW & _).
  split; [split; [exists msgp, jdt, jrs; split; [exact MO| eapply GzCall.rw_cells_agree; [exact ZC| exact A1]]| exact ZR]|].
  split; [exact HH|]. split; [exact HW|]. split; [exact HM|].
  split. { apply (fields_agree_on segs m m' S _ _ 7176); [exact SC| exact ISLayout.isl_layout_within| exact A2| lia| lia| lia]. }
  split. { apply (cells_agree_on segs m m' S 7176); [exact A2| lia| lia| lia| lia| lia| lia| exact CL]. }
  split. { apply (cells_agree_on segs m m' S 7176); [exact A2| lia| lia| lia| lia| lia| lia| exact CW]. }
  split. { apply (cells_agree_on segs m m' S 7176); [exact A2| lia| lia| lia| lia| lia| lia| exact CC]. }
  split.
  { intros NZ. pose proof (WW NZ) as (W0 & W1 & _).
    assert (LW : 0 <= arr_len (is_window s)) by (destruct (IVW NZ) as (_ & E & _); rewrite E; apply Z.pow_nonneg; lia).
    eapply cells_agree_on; [exact (A3 NZ)| lia| exact LW| lia| lia| lia| lia| exact (CWn NZ)]. }
  split; [exact RG|].
  split; [split; [|split]|].
  - eapply GzCall.wr_at_agree; [exact WS| exact A2].
  - intros NZ. eapply GzCall.wr_at_agree; [exact (WW NZ)| exact (A3 NZ)].
  - eapply GzCall.wr_at_agree; [exact WP| exact A1].
  - split; [exact AP| exact IV].
Qed.

Lemma srepS_agree : forall m m' pv z s S W,
  srepS segs LF DF zc zf placed msgok m pv z s S W ->
  GzCall.agree_on m m' (pv + 48) 64 -> GzCall.agree_on m m' S IS_SIZE_S ->
  (W <> 0 -> GzCall.agree_on m m' W (arr_len (is_window s))) ->
  srepS segs LF DF zc zf placed msgok m' pv z s S W.
Proof.
  intros m m' pv z s S W (SM & s' & SQ & H) A1 A2 A3. split; [exact SM|].
  exists s'. split; [exact SQ|].
  eapply srepS_at_agree; [exact H| exact A1| exact A2|]. rewrite (SEQ_win_len s s' SQ). exact A3.
Qed.

Lemma srepS_keep : forall K m m' pv z s S W,
  srepS segs LF DF zc zf placed msgok m pv z s S W -> GzContracts.keeps segs K m m' ->
  In (pv + 48, pv + 112) K -> In (S, S + IS_SIZE_S) K ->
  (W <> 0 -> In (W, W + arr_len (is_window s)) K) ->
  srepS segs LF DF zc zf placed msgok m' pv z s S W.
Proof.
  intros K m m' pv z s S W H Hk I1 I2 I3. eapply srepS_agree; [exact H| | |].
  - eapply GzCall.keeps_agree_iv; [exact Hk| exact I1| lia| lia].
  - eapply GzCall.keeps_agree_iv; [exact Hk| exact I2| lia| lia].
  - intros NZ. eapply GzCall.keeps_agree_iv; [exact Hk| exact (I3 NZ)| lia| lia].
Qed.

Lemma srepS_frame : forall Wf m m' pv z s S W,
  srepS segs LF DF zc zf placed msgok m pv z s S W -> munch Wf m m' ->
  disjoint_from Wf (pv + 48) 64 -> disjoint_from Wf S IS_SIZE_S ->
  (W <> 0 -> disjoint_from Wf W (arr_len (is_window s))) ->
  srepS segs LF DF zc zf placed msgok m' pv z s S W.
Proof.
  intros Wf m m' pv z s S W H M D1 D2 D3. eapply srepS_agree; [exact H| | |].
  - eapply agree_of_munch; [exact M| exact D1].
  - eapply agree_of_munch; [exact M| exact D2].
  - intros NZ. eapply agree_of_munch; [exact M| exact (D3 NZ)].
Qed.

End K.
