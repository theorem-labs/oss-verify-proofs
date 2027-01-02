(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* unit-d            C2Eq at 1.4 (         ):               's         text (        ) with 1.4's saturating compressBound in its first lemma. *)
(** * Bridge.C2Bound28 — c2_eq piece (b) (              ,           ). NEW.

    The compress side of compress_fuzzer's Bridge/IBoundary (submission of record, 1.3.1) at compress2's
    memory-mode cap 2^28 in place of 1 MiB: [cb_value28] (compressBound has no 64-bit wrap and is at most
    2 n + 13), [total0] (a fresh stream has written nothing) and [c2_first28] (the harness's compress2 loop stops
    after its first call when that call ends the stream).  The proofs are IBoundary's with the constants moved;
    2 * 2^28 + 13 is still far below the uInt cap ZC_UMAX. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.ZApi ubsan_halts.Spec.ZHarness ubsan_halts.Spec.ZHarnessL ubsan_halts.Spec.ZApiC
  ubsan_halts.Spec.ZHarnessC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.ZIface ubsan_halts.Z.ZApiInst
  ubsan_halts.Z.ZApiInstC ubsan_halts.Z.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZRepro.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Chunk.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(** IBoundary's list / loop helpers, verbatim *)
Lemma iterZL_first : forall {A B} n (step : A -> A + B) dflt a b,
  0 < n -> step a = inr b -> iterZL n step dflt a = b.
Proof.
  intros A B n step dflt a b Hn Hs. rewrite iterZL_nat.
  replace (Z.to_nat n) with (S (Z.to_nat (n - 1))) by lia. cbn [iterNL]. rewrite Hs. reflexivity.
Qed.

Lemma rev_append_twice : forall (l : list Z), rev_append (rev_append l []) [] = l.
Proof. intros l. rewrite !rev_append_rev, !app_nil_r. apply rev_involutive. Qed.

Lemma ztake_all : forall (l : list Z), ztake (zlength l) l = l.
Proof. intros l. unfold ztake, zlength. rewrite Nat2Z.id. apply firstn_all. Qed.

(** compressBound at compress2 sizes: no 64-bit wrap, and well inside a [uInt]. *)
Lemma cb_value28 : forall n, 0 <= n <= 268435456 ->
  Z.Deflate.compressBound_m n = n + Z.shiftr n 12 + Z.shiftr n 14 + Z.shiftr n 25 + 13
  /\ n + 13 <= n + Z.shiftr n 12 + Z.shiftr n 14 + Z.shiftr n 25 + 13 <= 2 * n + 13.
Proof.
  intros n Hn. rewrite !Z.shiftr_div_pow2 by lia.
  assert (A : forall k, 2 <= k -> 0 <= n / 2 ^ k <= n / 4).
  { intros k Hk. split; [apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; lia]|].
    apply Z.div_le_compat_l; [lia|]. split; [lia|].
    replace 4 with (2 ^ 2) by reflexivity. apply Z.pow_le_mono_r; lia. }
  pose proof (A 12 ltac:(lia)). pose proof (A 14 ltac:(lia)). pose proof (A 25 ltac:(lia)).
  pose proof (Z.mul_div_le n 4 ltac:(lia)).
  split; [|lia].
  unfold Z.Deflate.compressBound_m, Z.Deflate.sat_bound64. rewrite !Z.shiftr_div_pow2 by lia.
  rewrite ZIface.wrap64_id by (change (2 ^ 64) with 18446744073709551616; lia).
  (* unit-d           , C2Eq at 1.4: compressBound saturates at 1.4; the sum is at least n here, so it does not *)
  match goal with |- context [if ?a <? ?b then _ else _] => destruct (Z.ltb_spec a b) end; lia.
Qed.

Lemma total0 : forall L, 0 <= L <= 9 -> ZIface.zs_total_out (ZApiInst.dz_z (ZApiInstC.zdc_init L)) = 0.
Proof.
  intros L HL.
  assert (H : L = 0 \/ L = 1 \/ L = 2 \/ L = 3 \/ L = 4 \/ L = 5 \/ L = 6 \/ L = 7 \/ L = 8 \/ L = 9) by lia.
  repeat (destruct H as [->|H]; [vm_compute; reflexivity|]). subst. vm_compute. reflexivity.
Qed.

(** The harness's compress2 loop, when its first call ends the stream: the loop stops on [Z_STREAM_END] whatever
    the call reports as consumed. *)
Lemma c2_first28 : forall L data enc ds' consumed,
  0 <= L <= 9 -> zlength data <= 268435456 -> 0 <= consumed <= zlength data ->
  ZApiInstC.zdc_deflate data (ZApiInstC.zdc_init L) (Z.Deflate.compressBound_m (zlength data)) 4
    = (ds', consumed, enc, 1) ->
  ZIface.zs_total_out (ZApiInst.dz_z ds') = zlength enc ->
  zlength enc <= Z.Deflate.compressBound_m (zlength data) ->
  c2_pure ZApiInstC.zinstC (Z.Deflate.compressBound_m (zlength data)) data L = Some (enc, zlength enc, Z_OK).
Proof.
  intros L data enc ds' consumed HL Hn Hc Hd Ht Hb.
  assert (Hn0 : 0 <= zlength data) by (unfold zlength; lia).
  destruct (cb_value28 (zlength data) ltac:(lia)) as [HNv HNb]; rewrite <- HNv in HNb.
  set (N := Z.Deflate.compressBound_m (zlength data)) in *.
  assert (HNU : (ZC_UMAX <? N) = false) by (apply Z.ltb_ge; unfold ZC_UMAX; lia).
  assert (HdU : (ZC_UMAX <? zlength data) = false) by (apply Z.ltb_ge; unfold ZC_UMAX; lia).
  assert (Hok : c_step_ok ZApiInstC.zinstC (zlength data) N (ZApiInstC.zdc_init L) ds' consumed enc = true).
  { unfold c_step_ok.
    change (dc_total_out ZApiInstC.zinstC ds') with (ZIface.zs_total_out (ZApiInst.dz_z ds')).
    change (dc_total_out ZApiInstC.zinstC (ZApiInstC.zdc_init L))
      with (ZIface.zs_total_out (ZApiInst.dz_z (ZApiInstC.zdc_init L))).
    rewrite Ht, (total0 L HL).
    assert (Hel : 0 <= zlength enc) by (unfold zlength; lia).
    repeat rewrite andb_true_iff. rewrite !Z.leb_le, Z.eqb_eq. lia. }
  assert (Hstep : exists x', c2_stepP ZApiInstC.zinstC (c2_x0 ZApiInstC.zinstC N data L) = inr (Some (x', 1))
                            /\ c2_ds ZApiInstC.zinstC x' = ds' /\ c2_orev ZApiInstC.zinstC x' = rev_append enc []).
  { unfold c2_stepP, c2_refill, c2_x0.
    cbn [c2_aout c2_ain c2_left c2_slen c2_rest c2_ds c2_orev Z.eqb].
    rewrite HNU, HdU. cbn iota beta zeta. rewrite !Z.sub_diag.
    cbn [c2_flush Z.eqb]. unfold Z_FINISH.
    change (dc_deflate ZApiInstC.zinstC) with ZApiInstC.zdc_deflate.
    change (dc_init ZApiInstC.zinstC L) with (ZApiInstC.zdc_init L).
    rewrite ztake_all, Hd. cbn iota beta zeta. rewrite Hok. cbn [Z.eqb Z_OK].
    eexists. split; [reflexivity|]. split; reflexivity. }
  destruct Hstep as (x' & Hs & Hds & Hor).
  unfold c2_pure, c2_loop.
  rewrite (iterZL_first (C2_FUEL N (zlength data)) _ _ _ _ ltac:(unfold C2_FUEL; lia) Hs).
  cbv zeta. rewrite Hor, Hds, rev_append_twice.
  change (dc_total_out ZApiInstC.zinstC ds') with (ZIface.zs_total_out (ZApiInst.dz_z ds')).
  rewrite Ht, Z.eqb_refl. replace (zlength enc <=? N) with true by (symmetry; apply Z.leb_le; exact Hb).
  reflexivity.
Qed.
