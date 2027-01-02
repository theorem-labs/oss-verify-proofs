(*              (Part D,             the P twin by                  , for        's E7.5 P; the U original         ): moving DS6u's E1 facts (MemRel.cell / cells / fields) across a call's
   stores, for the state-writing calls (deflateTune, SetHeader, Prime, Reset, ..). Unchanged fields travel by munch;
   changed fields come from the walk's rw_cells through M4's CellBridge. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg ZRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require DS6p.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(** an E1 cell outside the stores' intervals is unchanged *)
Lemma cell_munch : forall W (m m' : mem) a w v,
  MemRel.cell psegs m a w v -> munch W m m' -> 0 <= a -> a + Z.of_nat w <= 2^64 -> disjoint_from W a (Z.of_nat w) ->
  MemRel.cell psegs m' a w v.
Proof.
  intros W m m' a w v C MU A0 A1 D.
  apply CellBridge.cell_ov in C. apply CellBridge.cell_ov.
  change (Z_to_bv 64 a) with (wa a) in *.
  assert (LEN : length (Z_to_le_bytes w v) = w) by apply length_Z_to_le_bytes.
  pose proof (CellBridge.ov_bytes_at psegs m (Z_to_le_bytes w v) a A0 ltac:(rewrite LEN; lia) ltac:(rewrite LEN; exact C)) as B.
  pose proof (bytes_at_transport psegs W m m' a (Z_to_le_bytes w v) B MU ltac:(rewrite LEN; exact D)) as B'.
  pose proof (bytes_at_ov_read psegs m' a (Z_to_le_bytes w v) 0 w B' ltac:(rewrite LEN; lia)) as R.
  rewrite Z.add_0_r in R. cbn [skipn] in R. rewrite firstn_all2 in R; [exact R|]. rewrite ?skipn_O, length_Z_to_le_bytes. lia.
Qed.

(** a cell's value matters only modulo its width *)
Lemma cell_mod : forall (m : mem) a w v v',
  MemRel.cell psegs m a w v -> v mod 2^(8 * Z.of_nat w) = v' mod 2^(8 * Z.of_nat w) -> MemRel.cell psegs m a w v'.
Proof.
  intros m a w v v' C E. unfold MemRel.cell in *.
  rewrite <- (Z_to_le_bytes_mod w v' (8 * Z.of_nat w)) by lia. rewrite <- E.
  rewrite (Z_to_le_bytes_mod w v (8 * Z.of_nat w)) by lia. exact C.
Qed.

(** a store the walk made, as a cell (the four widths the state's scalars use) *)
Lemma rw_C8_cell : forall (m : mem) a v, rw_cells psegs m a [C8 (Z_to_bv 64 v)] -> MemRel.cell psegs m a 8 v.
Proof.
  intros m a v H. apply (cell_mod m a 8 (bv_unsigned (Z_to_bv 64 v))); [exact (CellBridge.rw_cells_C8_cell psegs m a _ H)|].
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  change (2 ^ (8 * Z.of_nat 8)) with (2^64). apply Z.mod_mod. lia.
Qed.

Lemma rw_C4_cell : forall (m : mem) a v, rw_cells psegs m a [C4 (Z_to_bv 64 v)] -> MemRel.cell psegs m a 4 v.
Proof.
  intros m a v H. apply (cell_mod m a 4 (bv_unsigned (Z_to_bv 64 v))); [exact (CellBridge.rw_cells_C4_cell psegs m a _ H)|].
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  change (2 ^ (8 * Z.of_nat 4)) with (2^32).
  rewrite <- (Z.mod_mod_divide v (2^64) (2^32)) by (exists (2^32); reflexivity). reflexivity.
Qed.

(** fields, index by index: each new cell from the old one *)
Lemma fields_upd : forall (m m' : mem) A L vs vs',
  MemRel.fields psegs m A L vs -> length vs' = length vs ->
  (forall k o w v v', nth_error L k = Some (o, w) -> nth_error vs k = Some v -> nth_error vs' k = Some v' ->
     MemRel.cell psegs m (A + o) w v -> MemRel.cell psegs m' (A + o) w v') ->
  MemRel.fields psegs m' A L vs'.
Proof.
  intros m m' A L. induction L as [|[o w] L IH]; intros vs vs' HF HLen H.
  - destruct vs; [|contradiction]. destruct vs'; [exact I| discriminate].
  - destruct vs as [|v vs]; [contradiction|]. destruct vs' as [|v' vs']; [discriminate|].
    destruct HF as [C HF]. split.
    + exact (H 0%nat o w v v' eq_refl eq_refl eq_refl C).
    + apply (IH vs vs' HF); [cbn in HLen; lia|]. intros k o' w' x x' E1 E2 E3 C'. exact (H (Datatypes.S k) o' w' x x' E1 E2 E3 C').
Qed.

(** an E1 array (cells) unchanged by stores apart from it *)
Lemma cells_munch : forall W (m m' : mem) P stride w n f,
  MemRel.cells psegs m P stride w n f -> munch W m m' ->
  (forall i, 0 <= i < n -> 0 <= P + stride * i /\ P + stride * i + Z.of_nat w <= 2^64
                           /\ disjoint_from W (P + stride * i) (Z.of_nat w)) ->
  MemRel.cells psegs m' P stride w n f.
Proof.
  intros W m m' P stride w n f C MU D i Hi. destruct (D i Hi) as (D0 & D1 & D2).
  exact (cell_munch W m m' _ w _ (C i Hi) MU D0 D1 D2).
Qed.

Lemma disjoint_from_sub : forall W a n b k, disjoint_from W a n -> a <= b -> b + k <= a + n -> 0 <= k ->
  disjoint_from W b k.
Proof.
  induction W as [|[lo hi] W IH]; intros a n b k D Hab Hbk Hk; cbn in *; [exact I|].
  destruct D as [D1 D2]. split; [lia|]. exact (IH a n b k D2 Hab Hbk Hk).
Qed.

(** an E1 array lying inside a range the stores avoid *)
Lemma cells_munch_in : forall W (m m' : mem) P stride w n f lo len,
  MemRel.cells psegs m P stride w n f -> munch W m m' -> disjoint_from W lo len -> 0 <= lo -> lo + len <= 2^64 ->
  0 <= stride -> lo <= P -> (n <= 0 \/ P + stride * (n - 1) + Z.of_nat w <= lo + len) ->
  MemRel.cells psegs m' P stride w n f.
Proof.
  intros W m m' P stride w n f lo len C MU D L0 L1 St LP LE.
  apply (cells_munch W m m' P stride w n f C MU). intros i Hi.
  assert (Pi : lo <= P + stride * i) by nia.
  assert (Pe : P + stride * i + Z.of_nat w <= lo + len) by (destruct LE as [LE|LE]; [lia| nia]).
  split; [lia|]. split; [lia|]. apply (disjoint_from_sub W lo len); first [exact D | lia].
Qed.

Lemma wr_at_sub : forall (m : mem) A n a k, wr_at psegs m A n -> A <= a -> a + k <= A + n -> 0 <= k -> wr_at psegs m a k.
Proof.
  intros m A n a k (H0 & H1 & H) Ha Hk K0. split; [lia|]. split; [lia|]. intros i Hi.
  replace (a + i) with (A + (a - A + i)) by lia. apply H. lia.
Qed.

(** the state struct's in-struct arrays (DSLayout.dsl_arrays: S + 212 .. S + 5881) *)
Lemma ds6u_arrays_munch : forall W (m m' : mem) S ds,
  DS6p.ds6p_arrays m S ds -> munch W m m' -> disjoint_from W (S + 212) 5669 -> 0 <= S -> S + 5968 <= 2^64 ->
  DS6p.ds6p_arrays m' S ds.
Proof.
  intros W m m' S ds A MU D S0 S1. unfold DS6p.ds6p_arrays, DSLayout.dsl_arrays in *. unfold DPImg.psegs in *.
  destruct A as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9).
  repeat split; (eapply cells_munch_in; [eassumption | exact MU | exact D | lia | lia | lia | lia | right; cbn; lia]).
Qed.

(** an E1 array in its own range (window / prev / head / pending_buf) *)
Lemma arr_munch : forall W (m m' : mem) P stride w n f,
  MemRel.cells psegs m P stride w n f -> munch W m m' -> disjoint_from W P (stride * n) ->
  0 <= P -> (n <= 0 \/ P + stride * n <= 2^64) -> Z.of_nat w = stride ->
  MemRel.cells psegs m' P stride w n f.
Proof.
  intros W m m' P stride w n f C MU D P0 P1 Ws.
  destruct (Z_le_gt_dec n 0) as [N0|Nz].
  - intros i Hi. lia.
  - destruct P1 as [P1|P1]; [lia|]. eapply (cells_munch_in W m m' P stride w n f P (stride * n)); try eassumption; try lia; try (right; nia).
Qed.

(** the z_stream, across stores apart from it *)
Lemma zsrep_munch : forall W (m m' : mem) pv S z,
  zsrep m pv S z -> munch W m m' -> wmono psegs m m' -> disjoint_from W pv 112 -> zsrep m' pv S z.
Proof.
  intros W m m' pv S z ZS MU WM D. unfold zsrep, zsrep_hz in *.
  destruct ZS as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & (ma & Ema & C9) & (ni & ai & no & ao & rs & D1 & D2 & D3 & D4 & D5) & R).
  assert (T : forall off cs, rw_cells psegs m (pv + off) cs -> 0 <= off -> off + Z.of_nat (cells_size cs) <= 112 ->
                 rw_cells psegs m' (pv + off) cs).
  { intros off cs H O1 O2. eapply rw_cells_transport; [exact H | exact MU | exact WM |].
    apply (disjoint_from_sub W pv 112); first [exact D | lia]. }
  split; [apply T; [exact C1| lia| cbn; lia]|].
  split; [apply T; [exact C2| lia| cbn; lia]|].
  split; [apply T; [exact C3| lia| cbn; lia]|].
  split; [apply T; [exact C4| lia| cbn; lia]|].
  split; [apply T; [exact C5| lia| cbn; lia]|].
  split; [apply T; [exact C6| lia| cbn; lia]|].
  split; [apply T; [exact C7| lia| cbn; lia]|].
  split; [apply T; [exact C8| lia| cbn; lia]|].
  split; [exists ma; split; [exact Ema| apply T; [exact C9| lia| cbn; lia]]|].
  split; [exists ni, ai, no, ao, rs; repeat match goal with |- _ /\ _ => split end; apply T; first [eassumption | lia | cbn; lia]|].
  exact R.
Qed.
