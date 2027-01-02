(*              (the RDI text through deflateCopy,           ,                item 5): deflateCopy's destination is the
   source's model state with five new block ids (ZdDeqCopyU.dcpy), at the same stream; no field ZdRdiDefU.dsk_rdi reads
   is a block id except the non-None facts of dwf / dcfg, which the new (Some) ids meet. Model level, U and P alike.
   DI's two halves come from ZdRdiCopyU (dcfg_copy, dinvR_copy); zin and the header normalization r_hn commute with
   dcpy (neither reads or writes a block id). *)
From Stdlib Require Import ZArith Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflateSetters.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require RefDeflateRel DeflateInv DeflateDeqLz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDefU ZdDeqCopyU ZdRdiCopyU.
Local Open Scope Z_scope.

(* every field but the five block ids, through dcpy, on a destructed record *)
Local Ltac dc_close := cbn in *; first [assumption | discriminate | idtac].

Lemma dwf_dcpy : forall s b0 bw bp bh bb, RefDeflateRel.dwf s -> RefDeflateRel.dwf (ZdDeqCopyU.dcpy s b0 bw bp bh bb).
Proof.
  intros s b0 bw bp bh bb H. destruct s. unfold ZdDeqCopyU.dcpy in *.
  destruct H; constructor; dc_close.
Qed.

Lemma zin_dcpy : forall s b0 bw bp bh bb,
  DeflateInv.zin (ZdDeqCopyU.dcpy s b0 bw bp bh bb) = ZdDeqCopyU.dcpy (DeflateInv.zin s) b0 bw bp bh bb.
Proof. intros [] b0 bw bp bh bb. reflexivity. Qed.

Lemma DI_dcpy : forall s b0 bw bp bh bb, DeflateInv.DI s -> DeflateInv.DI (ZdDeqCopyU.dcpy s b0 bw bp bh bb).
Proof.
  intros s b0 bw bp bh bb (C & I). split.
  - exact (ZdRdiCopyU.dcfg_copy s b0 bw bp bh bb C).
  - rewrite zin_dcpy. exact (ZdRdiCopyU.dinvR_copy _ _ _ _ b0 bw bp bh bb I).
Qed.

Lemma hn_dcpy : forall s b0 bw bp bh bb,
  ZdRdiDefU.r_hn (ZdDeqCopyU.dcpy s b0 bw bp bh bb) = ZdDeqCopyU.dcpy (ZdRdiDefU.r_hn s) b0 bw bp bh bb.
Proof.
  intros s b0 bw bp bh bb. unfold ZdRdiDefU.r_hn.
  replace (ZdRdiDefU.r_hz (ZdDeqCopyU.dcpy s b0 bw bp bh bb)) with (ZdRdiDefU.r_hz s) by (destruct s; reflexivity).
  destruct (ZdRdiDefU.r_hz s); destruct s; reflexivity.
Qed.

Lemma DIG_dcpy : forall s b0 bw bp bh bb, ZdRdiDefU.r_DIG s -> ZdRdiDefU.r_DIG (ZdDeqCopyU.dcpy s b0 bw bp bh bb).
Proof.
  intros s b0 bw bp bh bb (D & R). split.
  - rewrite hn_dcpy. exact (DI_dcpy _ b0 bw bp bh bb D).
  - destruct s. exact R.
Qed.

Theorem rdi_dcpy : forall ds z b0 bw bp bh bb, ZdRdiDefU.dsk_rdi ds z ->
  ZdRdiDefU.dsk_rdi (ZdDeqCopyU.dcpy ds b0 bw bp bh bb) z.
Proof.
  intros ds z b0 bw bp bh bb (DW & D0 & DG & HW & AD & LF).
  assert (DW' : ds_gzhead ds = 0 -> RefDeflateRel.dwf (ZdDeqCopyU.dcpy ds b0 bw bp bh bb))
    by (intros G; exact (dwf_dcpy ds b0 bw bp bh bb (DW G))).
  assert (D0' : ds_gzhead ds = 0 -> DeflateInv.DI (ZdDeqCopyU.dcpy ds b0 bw bp bh bb))
    by (intros G; exact (DI_dcpy ds b0 bw bp bh bb (D0 G))).
  assert (DG' : ds_gzhead ds <> 0 -> ZdRdiDefU.r_DIG (ZdDeqCopyU.dcpy ds b0 bw bp bh bb)
                  /\ (ds_status ds <> FINISH_STATE -> ds_wrap ds = 2) /\ (ds_wrap ds = 2 \/ ds_wrap ds = -2))
    by (intros G; destruct (DG G) as (DGs & W & W2); exact (conj (DIG_dcpy ds b0 bw bp bh bb DGs) (conj W W2))).
  clear D0 DG DW.
  unfold ZdRdiDefU.dsk_rdi. destruct ds.
  exact (conj DW' (conj D0' (conj DG' (conj HW (conj AD LF))))).
Qed.
