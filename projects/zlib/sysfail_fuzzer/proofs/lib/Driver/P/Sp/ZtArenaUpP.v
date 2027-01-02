(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZtRepP.
Import ListNotations.

Lemma trep_arena_up_ok : forall m t LA HA blk a,
  ZtRepP.trep m t LA HA -> ZtRepP.tfp t LA HA a -> ZtRepP.tfp t (blk :: LA) HA a.
Proof.
  intros m t LA HA blk a TR Ta.
  unfold ZtRepP.trep in TR. destruct TR as (_ & WR & _). unfold ZtRepP.win_rep in WR. destruct WR as (L4 & _).
  assert (EW : ZtRepP.sc_win_blk (blk :: LA) = ZtRepP.sc_win_blk LA).
  { unfold ZtRepP.sc_win_blk. cbn [length].
    replace (S (length LA) - 4)%nat with (S (length LA - 4)) by lia. reflexivity. }
  unfold ZtRepP.tfp, ZtRepP.trep_ranges in *. rewrite EW. exact Ta.
Qed.
