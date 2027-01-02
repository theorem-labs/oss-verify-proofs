(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateIeq.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zi Require ZiSetdictKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zi Require Import H_updwinU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zi Require Import H_isdU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zi Require Import H_uwrunU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
Import ListNotations.
Open Scope Z_scope.

Lemma uw_out'_inv : forall n wh wn copy bs dcb wh' wn' bs',
  ZiSetdictKit.uw_out' n wh wn copy bs dcb = (wh', wn', bs') -> 1 <= n -> 0 <= wh <= n -> 0 <= wn <= n ->
  (wh < n -> wn = wh) -> 0 <= copy ->
  0 <= wh' <= n /\ 0 <= wn' <= n /\ (wh' < n -> wn' = wh').
Proof.
  intros n wh wn copy bs dcb wh' wn' bs' E N1 H1 H2 H3 C0. unfold ZiSetdictKit.uw_out' in E.
  destruct (Z.leb_spec n copy) as [B1|B1].
  - injection E as <- <- _. lia.
  - destruct (Z.leb_spec copy (n - wn)) as [B2|B2].
    + injection E as <- <- _.
      destruct (Z.ltb_spec wh n) as [L|L]; destruct (Z.eqb_spec (wn + copy) n) as [K|K]; [pose proof (H3 L)| pose proof (H3 L)| |]; lia.
    + injection E as <- <- _. lia.
Qed.

Definition garb_of (bs : list byte) : Z -> Z -> Z := fun _ j => bv_unsigned (nth (Z.to_nat j) bs (Z_to_bv 8 0)).

Lemma win_bytes_garb : forall (bs : list byte) n i, 0 <= n -> length bs = Z.to_nat n ->
  ZiSetdictKit.win_bytes n (arr_get (iarr_u8_of (garb_of bs i) 0 n)) = bs.
Proof.
  intros bs n i N0 L. unfold ZiSetdictKit.win_bytes.
  apply (nth_ext _ _ (Z_to_bv 8 0) (Z_to_bv 8 0)); [rewrite length_map, length_seq; lia|].
  intros k Hk. rewrite length_map, length_seq in Hk.
  assert (NM : forall {A} (f : nat -> A) (N k : nat) d, (k < N)%nat -> nth k (map f (seq 0 N)) d = f k).
  { intros A f N k' d Hk'. rewrite (nth_indep _ d (f 0%nat)) by (rewrite length_map, length_seq; exact Hk').
    rewrite map_nth, seq_nth by exact Hk'. reflexivity. }
  rewrite NM by exact Hk.
  unfold iarr_u8_of. rewrite arr_get_init. unfold init_u8, garb_of. rewrite Z.add_0_l, Nat2Z.id.
  pose proof (bv_unsigned_in_range 8 (nth k bs (Z_to_bv 8 0))) as R. unfold bv_modulus in R. change (2 ^ Z.of_N 8) with 256 in R.
  unfold wrap8. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. rewrite Z.mod_small by lia.
  apply bv_eq. rewrite Z_to_bv_unsigned. apply bv_wrap_small. apply bv_unsigned_in_range.
Qed.

Lemma garb_bytes : forall (bs : list byte) n i, (forall j, 0 <= j < n -> 0 <= arr_get (iarr_u8_of (garb_of bs i) 0 n) j < 256).
Proof.
  intros bs n i j Hj. unfold iarr_u8_of. rewrite arr_get_init. unfold init_u8, wrap8.
  change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia.
Qed.
