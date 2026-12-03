(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require FileArrayCellsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_fillF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A27_H.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Stdio_pure.
Import ListNotations. Local Open Scope Z_scope.
Section Buffer.
Context {rc:runConstT}.
Lemma octets m a n bs : rw_cells psegsAUS m a [CB n bs] -> bytes_at psegsAUS m a bs.
Proof. intros [[_ read] _]. cbn [cells_bytes cbytes] in read. now rewrite app_nil_r in read. Qed.
Lemma result (m mx:mem) sp vm q n pos w bs fresh :
  0<=pos -> 0<=w -> pos+w<=n -> zlength bs=n -> zlength fresh=w ->
  (q+n<=vm \/ vm+VSIZE<=q) -> q+n<=sp-16 ->
  rw_cells psegsAUS m q [CB (Z.to_nat n) (to_bytes bs)] ->
  munch (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_fillF.fillWA sp vm (q+pos) w) m mx -> wmono psegsAUS m mx ->
  rw_cells psegsAUS mx (q+pos) [CB (Z.to_nat w) (to_bytes fresh)] ->
  bytes_at psegsAUS mx q (to_bytes (firstn (Z.to_nat pos) bs++fresh++skipn (Z.to_nat (pos+w)) bs)).
Proof.
  intros p0 w0 endp size drawn apart stack old writes mono fill.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FileArrayCellsAU.rw_cells_CB_split3_29 m q (Z.to_nat n) (Z.to_nat pos) (Z.to_nat w) (to_bytes bs) ltac:(lia) old)
    as (prefix & _ & suffix).
  rewrite !Z2Nat.id in suffix by lia.
  replace (Z.to_nat pos + Z.to_nat w)%nat with (Z.to_nat (pos+w)) in suffix by lia.
  rewrite SU_A27_H.fill_bytes27U;[|exact p0|exact w0|now rewrite size].
  apply bytes_at_app. split.
  - eapply octets. eapply rw_cells_transport;[exact prefix|exact writes|exact mono|].
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_fillF.fillWA disjoint_from cells_size csize fst snd].
    rewrite Nat.add_0_r,Z2Nat.id by lia. unfold VSIZE in apart;intuition lia.
  - rewrite length_firstn,length_map. unfold zlength in size,drawn.
    replace (Z.of_nat (Nat.min (Z.to_nat pos) (length bs))) with pos by lia.
    apply bytes_at_app. split;[exact (octets _ _ _ _ fill)|].
    rewrite length_map,drawn. eapply octets. eapply rw_cells_transport;[exact suffix|exact writes|exact mono|].
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_fillF.fillWA disjoint_from cells_size csize fst snd].
    rewrite Nat.add_0_r. unfold VSIZE in apart;intuition lia.
Qed.
End Buffer.
