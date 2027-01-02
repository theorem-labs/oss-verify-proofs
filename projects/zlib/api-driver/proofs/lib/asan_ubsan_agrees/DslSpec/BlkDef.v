(*        (seat of             )           , A LABELLED TRIAL in F/trial/tc2 (the dsk_blk carrier for the driver's
   arm 4;             's        of                   and its form of                  ,             's word B2): the
   block-boundary predicate of the arm budget, model level, over any pointer type. [dblk d]: every live def stream of
   the handle table has ZdRdiBlkDefU.dsk_blk (the two block-boundary facts that the driver's patches 18 and 19 stood
   in for). It is the same kind of object as BudDef.dbud (a per-slot fact of the handle table) with no bound.
   - [dblk_eqh]: it reads the handle table only (the mirror of BudDef.dbud_eqh);
   - [dblk_slot]: THE GOAL LEMMA arm 4 cites at its slot, in the place of the open hypothesis SD_BLK;
   - [dblk_nil_like]: a state none of whose slots is a def stream has it.
   STEP 1 of the trial: a NEW standalone text; BudDef is not touched. No open proof and no assumed statement. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiBlkDefU.
Open Scope Z_scope.

Section BlkDef.
  Context {ptr : Type}.
  #[local] Abbreviation DS := (dstate ptr zt zobj).

  (** every live def stream has the two block-boundary facts *)
  Definition dblk (d : DS) : Prop :=
    forall i z ds, h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdRdiBlkDefU.dsk_blk ds.

  (** the predicate reads the handle table only *)
  Lemma dblk_eqh : forall d d', dblk d -> d_h d' = d_h d -> dblk d'.
  Proof. intros d d' H E i z ds Hs. rewrite E in Hs. exact (H i z ds Hs). Qed.

  (** THE GOAL LEMMA: at a live def slot the stream has dsk_blk *)
  Lemma dblk_slot : forall d i z ds,
    dblk d -> h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdRdiBlkDefU.dsk_blk ds.
  Proof. intros d i z ds H Hs. exact (H i z ds Hs). Qed.

  (** a state with no def stream in any slot has it *)
  Lemma dblk_nil_like : forall d,
    (forall i z ds, h_p (nthN i (d_h d) h_empty) <> Some (ZO_def z ds)) -> dblk d.
  Proof. intros d N i z ds Hs. exfalso. exact (N i z ds Hs). Qed.
End BlkDef.
