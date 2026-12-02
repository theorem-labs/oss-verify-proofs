(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA Arr Frame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Deflate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import D_defs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Z_dimgA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzRel GzContracts.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).

Section ZRDA.
(** the state invariant between calls, a parameter as in DInstance *)
Variable dinv : deflate_state -> Prop.

(** the layout of a stream at [S] whose state is in the five blocks, no call buffers (DInstance's [dlay_of S 0 0]) *)
Definition dlayA_of (S As Aw Ap Ah Ab : Z) : dlay := mkDL S As Aw Ap Ah Ab 0 0.

Definition zrdA_of (m : mem) (S As Aw Ap Ah Ab : Z) (x : deflate_state) : Prop :=
  let L := dlayA_of S As Aw Ap Ah Ab in
  let c := ds_strm x in
  (exists p3 resv, rw_cells bsegs m (S + ZSTREAM_PUB) (zs_priv_cells haI L (cs_msg c) (cs_data_type c) (cs_adler c) p3 resv))
  /\ DST haI bsegs m L x /\ dinv x.

(** with the "not finished" flag, as DInstance's [zrdf] *)
Definition zrdfA_of (b : bool) (m : mem) (S As Aw Ap Ah Ab : Z) (x : deflate_state) : Prop :=
  zrdA_of m S As Aw Ap Ah Ab x /\ (b = true -> ds_status x <> FINISH_STATE).

(** the intervals the relation reads: the z_stream's private part and the five blocks *)
Definition zrdA_fp (S As Aw Ap Ah Ab : Z) : list (Z * Z) :=
  [(S + ZSTREAM_PUB, S + ZSTREAM_SIZE); (As, As + 5968); (Aw, Aw + 65536); (Ap, Ap + 65536); (Ah, Ah + 65536); (Ab, Ab + 65536)].

(** an interval [keeps] names is one the two memories agree on *)
Lemma keeps_agreeA : forall W (m m' : mem) lo hi, keeps bsegs W m m' -> In (lo, hi) W -> 0 <= lo -> hi <= 2^64 -> agree_iv lo hi m m'.
Proof.
  intros W m m' lo hi K I L H a Ha.
  assert (NO : ~ outside W (bv_unsigned (wa a))).
  { unfold wa. rewrite (unsigned_lit a) by lia. clear K.
    induction W as [|[l h] W IH]; cbn in *; [contradiction|].
    intros [N O]. destruct I as [E|I]; [inversion E; subst; lia| exact (IH I O)]. }
  exact (proj1 (K (wa a) NO)).
Qed.

Lemma zrdA_keep : forall (m m' : mem) S As Aw Ap Ah Ab x, zrdA_of m S As Aw Ap Ah Ab x ->
  keeps bsegs (zrdA_fp S As Aw Ap Ah Ab) m m' -> zrdA_of m' S As Aw Ap Ah Ab x.
Proof.
  intros m m' S As Aw Ap Ah Ab x ZR K. unfold zrdA_of in ZR |- *. cbv zeta in ZR |- *. destruct ZR as (PR & DS & INV).
  pose proof (st_lay _ _ _ _ _ _ DS) as LAY.
  destruct (dlayA_ranges haI _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  cbn [dlayA_of dl_S dl_As dl_Aw dl_Ap dl_Ah dl_Ab] in Rs, Rw, Rp, Rh, Rb, RS.
  unfold zrdA_fp, ZSTREAM_PUB, ZSTREAM_SIZE in K. unfold ZSTREAM_PUB in PR |- *.
  split; [|split; [|exact INV]].
  - destruct PR as (p3 & resv & PR). exists p3, resv. eapply rw_cells_agree; [exact PR|].
    unfold zs_priv_cells. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
    eapply agree_iv_sub; [eapply (keeps_agreeA _ _ _ _ _ K); [left; reflexivity| lia| lia]| lia| lia].
  - eapply DST_agree; [exact DS|]. unfold ag_blocks. intros a Ha. unfold in_dblocks in Ha.
    cbn [dlayA_of dl_As dl_Aw dl_Ap dl_Ah dl_Ab] in Ha.
    destruct Ha as [Ha|[Ha|[Ha|[Ha|Ha]]]].
    + apply (keeps_agreeA _ _ _ As (As + 5968) K); [right; left; reflexivity| lia| lia| lia].
    + apply (keeps_agreeA _ _ _ Aw (Aw + 65536) K); [do 2 right; left; reflexivity| lia| lia| lia].
    + apply (keeps_agreeA _ _ _ Ap (Ap + 65536) K); [do 3 right; left; reflexivity| lia| lia| lia].
    + apply (keeps_agreeA _ _ _ Ah (Ah + 65536) K); [do 4 right; left; reflexivity| lia| lia| lia].
    + apply (keeps_agreeA _ _ _ Ab (Ab + 65536) K); [do 5 right; left; reflexivity| lia| lia| lia].
Qed.

Lemma zrdfA_keep : forall b (m m' : mem) S As Aw Ap Ah Ab x, zrdfA_of b m S As Aw Ap Ah Ab x ->
  keeps bsegs (zrdA_fp S As Aw Ap Ah Ab) m m' -> zrdfA_of b m' S As Aw Ap Ah Ab x.
Proof. intros b m m' S As Aw Ap Ah Ab x (ZR & LV) K. split; [exact (zrdA_keep m m' S As Aw Ap Ah Ab x ZR K)| exact LV]. Qed.

End ZRDA.
