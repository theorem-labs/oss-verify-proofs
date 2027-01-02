(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdRdiBlkDefU.
Open Scope Z_scope.

Section BlkDef.
  Context {ptr : Type}.
  #[local] Abbreviation DS := (dstate ptr zt zobj).

   
  Definition dblk (d : DS) : Prop :=
    forall i z ds, h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdRdiBlkDefU.dsk_blk ds.

   
  Lemma dblk_eqh : forall d d', dblk d -> d_h d' = d_h d -> dblk d'.
  Proof. intros d d' H E i z ds Hs. rewrite E in Hs. exact (H i z ds Hs). Qed.

   
  Lemma dblk_slot : forall d i z ds,
    dblk d -> h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdRdiBlkDefU.dsk_blk ds.
  Proof. intros d i z ds H Hs. exact (H i z ds Hs). Qed.

   
  Lemma dblk_nil_like : forall d,
    (forall i z ds, h_p (nthN i (d_h d) h_empty) <> Some (ZO_def z ds)) -> dblk d.
  Proof. intros d N i z ds Hs. exfalso. exact (N i z ds Hs). Qed.
End BlkDef.
