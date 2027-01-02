(* mmap-port            (srep_infP): the shared lemmas under the P representations' laws, on the plain image: the P twin of
   the image-bound head of             's DU/Zd/ZdLawsU (agreement inside a range keeps the cell facts; a grant lies in
   its block; the z_stream's cells across agreement, and across agreement outside the four cursor cells). U's text and
   proofs with DUImg -> DPImg, AddrU -> AddrP, LibRepU -> LibRepP. The cursor cells are P_sync's [zs_curwP] / [cur_ivlP]
   (the same text, so the two read each other); U's two-interval cur_ivl is P's four-cell form here.
   Kept free of srep_def / srep_inf, so a P srep_def's laws can use it too. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg ZRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require LibRepP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** agreement inside a range keeps the cell facts *)

Lemma wr_at_agree : forall (m m' : mem) A n, wr_at psegs m A n ->
  (forall x, A <= x < A + n -> m' (wa x) = m (wa x)) -> wr_at psegs m' A n.
Proof.
  intros m m' A n (H0 & H1 & H) AG. split; [lia|]. split; [lia|]. intros i Hi.
  pose proof (H i Hi) as W. unfold wview in *. rewrite (AG (A + i)) by lia. exact W.
Qed.

Lemma rw_cells_agree : forall (m m' : mem) A cs, rw_cells psegs m A cs ->
  (forall x, A <= x < A + Z.of_nat (cells_size cs) -> m' (wa x) = m (wa x)) -> rw_cells psegs m' A cs.
Proof.
  intros m m' A cs [[Hwf Hb] Hw] AG. split; [split; [exact Hwf|]|].
  - eapply LibRepP.bytes_at_agree; [exact Hb|]. intros x Hx. apply AG. rewrite cells_bytes_length in Hx by exact Hwf. lia.
  - eapply wr_at_agree; [exact Hw| exact AG].
Qed.

Lemma cell_agree : forall (m m' : mem) a w v, MemRel.cell psegs m a w v ->
  (forall x, a <= x < a + Z.of_nat w -> m' (wa x) = m (wa x)) -> 0 <= a -> a + Z.of_nat w <= 2^64 ->
  MemRel.cell psegs m' a w v.
Proof.
  intros m m' a w v C AG A0 A1.
  apply CellBridge.cell_ov in C. apply CellBridge.cell_ov.
  change (Z_to_bv 64 a) with (wa a) in *.
  assert (LEN : length (Z_to_le_bytes w v) = w) by apply length_Z_to_le_bytes.
  pose proof (CellBridge.ov_bytes_at psegs m (Z_to_le_bytes w v) a A0 ltac:(rewrite LEN; lia) ltac:(rewrite LEN; exact C)) as B.
  assert (B' : bytes_at psegs m' a (Z_to_le_bytes w v)).
  { eapply LibRepP.bytes_at_agree; [exact B|]. intros x Hx. apply AG. rewrite LEN in Hx. lia. }
  pose proof (bytes_at_ov_read psegs m' a (Z_to_le_bytes w v) 0 w B' ltac:(rewrite LEN; lia)) as R.
  rewrite Z.add_0_r in R. cbn [skipn] in R. rewrite firstn_all2 in R; [exact R|]. rewrite ?skipn_O, LEN. lia.
Qed.

Lemma cells_agree_in : forall (m m' : mem) P stride w n f lo len,
  MemRel.cells psegs m P stride w n f -> (forall x, lo <= x < lo + len -> m' (wa x) = m (wa x)) ->
  0 <= lo -> lo + len <= 2^64 -> 0 <= stride -> lo <= P -> (n <= 0 \/ P + stride * (n - 1) + Z.of_nat w <= lo + len) ->
  MemRel.cells psegs m' P stride w n f.
Proof.
  intros m m' P stride w n f lo len C AG L0 L1 St LP LE i Hi.
  assert (Pi : lo <= P + stride * i) by nia.
  assert (Pe : P + stride * i + Z.of_nat w <= lo + len) by (destruct LE as [LE|LE]; [lia| nia]).
  apply (cell_agree m m' _ w _ (C i Hi)); [intros x Hx; apply AG; lia | lia | lia].
Qed.

Lemma fields_agree_in : forall (m m' : mem) A L vs size,
  MemRel.fields psegs m A L vs -> MemRel.layout_within L size = true ->
  (forall x, A <= x < A + size -> m' (wa x) = m (wa x)) -> 0 <= A -> A + size <= 2^64 ->
  MemRel.fields psegs m' A L vs.
Proof.
  intros m m' A L. induction L as [|[o w] L IH]; intros vs size HF HL AG A0 A1.
  - destruct vs; [exact I| destruct HF].
  - destruct vs as [|v vs]; [destruct HF|]. destruct HF as [C HF].
    cbn [MemRel.layout_within] in HL. apply andb_prop in HL as [HL HL']. apply andb_prop in HL as [H0 H1].
    apply Z.leb_le in H0. apply Z.leb_le in H1.
    split; [| exact (IH vs size HF HL' AG A0 A1)].
    apply (cell_agree m m' _ w v C); [intros x Hx; apply AG; lia | lia | lia].
Qed.

(* ===================================================================== *)
(** ** a grant lies in its block *)

Lemma grant_in : forall L b ptr n x ids, grant_at L b ptr n -> In b ids -> ptr <= x < ptr + n -> LibRepP.fp_blks L ids x.
Proof.
  intros L b ptr n x ids (blk & LB & E & R) Hin Hx. exists b, blk. split; [exact Hin|]. split; [exact LB|].
  unfold HOOK_HDR in E. lia.
Qed.

(* ===================================================================== *)
(** ** the z_stream *)

(** the z_stream's cells, across agreement on it *)
Lemma zsrep_agree : forall (m m' : mem) pv S z, zsrep m pv S z ->
  (forall x, pv <= x < pv + 112 -> m' (wa x) = m (wa x)) -> zsrep m' pv S z.
Proof.
  intros m m' pv S z ZS AGS. unfold zsrep, zsrep_hz in *.
  destruct ZS as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & (ma & Ema & C9) & (ni & ai & no & ao & rs & D1 & D2 & D3 & D4 & D5) & R).
  assert (T : forall off cs, rw_cells psegs m (pv + off) cs -> 0 <= off -> off + Z.of_nat (cells_size cs) <= 112 ->
                 rw_cells psegs m' (pv + off) cs).
  { intros off cs H O1 O2. eapply rw_cells_agree; [exact H|]. intros x Hx. apply AGS. lia. }
  split; [apply T; [exact C1| lia| cbn; lia]|]. split; [apply T; [exact C2| lia| cbn; lia]|].
  split; [apply T; [exact C3| lia| cbn; lia]|]. split; [apply T; [exact C4| lia| cbn; lia]|].
  split; [apply T; [exact C5| lia| cbn; lia]|]. split; [apply T; [exact C6| lia| cbn; lia]|].
  split; [apply T; [exact C7| lia| cbn; lia]|]. split; [apply T; [exact C8| lia| cbn; lia]|].
  split; [exists ma; split; [exact Ema| apply T; [exact C9| lia| cbn; lia]]|].
  split; [exists ni, ai, no, ao, rs; repeat match goal with |- _ /\ _ => split end; apply T; first [eassumption | lia | cbn; lia]|].
  exact R.
Qed.

(** the four cursor cells (dsl.c stores them before a call) over words, and an address inside one of them (P_sync's
    zs_curwP / cur_ivlP text) *)
Definition zs_curwP (m : mem) (pv : Z) (ni ai no ao : word) : Prop :=
  rw_cells psegs m (pv + AddrP.o_z_stream__next_in) [C8 ni] /\ rw_cells psegs m (pv + AddrP.o_z_stream__avail_in) [C4 ai]
  /\ rw_cells psegs m (pv + AddrP.o_z_stream__next_out) [C8 no] /\ rw_cells psegs m (pv + AddrP.o_z_stream__avail_out) [C4 ao].
Definition cur_ivlP (pv a : Z) : Prop :=
  (pv + AddrP.o_z_stream__next_in <= a < pv + AddrP.o_z_stream__next_in + 8)
  \/ (pv + AddrP.o_z_stream__avail_in <= a < pv + AddrP.o_z_stream__avail_in + 4)
  \/ (pv + AddrP.o_z_stream__next_out <= a < pv + AddrP.o_z_stream__next_out + 8)
  \/ (pv + AddrP.o_z_stream__avail_out <= a < pv + AddrP.o_z_stream__avail_out + 4).

(** the z_stream's cells, across agreement outside the cursors, with the new cursor cells *)
Lemma zsrep_cur : forall (m m' : mem) pv S z ni ai no ao, zsrep m pv S z ->
  (forall x, pv <= x < pv + 112 -> ~ cur_ivlP pv x -> m' (wa x) = m (wa x)) -> zs_curwP m' pv ni ai no ao ->
  zsrep m' pv S z.
Proof.
  intros m m' pv S z ni ai no ao ZS AGS (N1 & N2 & N3 & N4). unfold zsrep, zsrep_hz in *.
  destruct ZS as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & (ma & Ema & C9) & (ni0 & ai0 & no0 & ao0 & rs & D1 & D2 & D3 & D4 & D5) & R).
  assert (T : forall off cs, rw_cells psegs m (pv + off) cs -> 0 <= off -> off + Z.of_nat (cells_size cs) <= 112 ->
                 (off >= 36 \/ (12 <= off /\ off + Z.of_nat (cells_size cs) <= 24)) ->
                 rw_cells psegs m' (pv + off) cs).
  { intros off cs H O1 O2 O3. eapply rw_cells_agree; [exact H|]. intros x Hx. apply AGS; [lia|].
    unfold cur_ivlP. lia. }
  split; [apply T; [exact C1| lia| cbn; lia| cbn; lia]|]. split; [apply T; [exact C2| lia| cbn; lia| cbn; lia]|].
  split; [apply T; [exact C3| lia| cbn; lia| cbn; lia]|]. split; [apply T; [exact C4| lia| cbn; lia| cbn; lia]|].
  split; [apply T; [exact C5| lia| cbn; lia| cbn; lia]|]. split; [apply T; [exact C6| lia| cbn; lia| cbn; lia]|].
  split; [apply T; [exact C7| lia| cbn; lia| cbn; lia]|]. split; [apply T; [exact C8| lia| cbn; lia| cbn; lia]|].
  split; [exists ma; split; [exact Ema| apply T; [exact C9| lia| cbn; lia| cbn; lia]]|].
  split; [exists ni, ai, no, ao, rs; repeat match goal with |- _ /\ _ => split end;
          first [ assumption | apply T; [exact D5| lia| cbn; lia| cbn; lia] ]|].
  exact R.
Qed.
