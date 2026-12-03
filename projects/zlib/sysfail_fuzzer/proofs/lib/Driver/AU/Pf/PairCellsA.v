(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmLocalKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module LK := ArmLocalKitSA.
Definition pad := Z_to_bv 8 (nth 59 SAU_DS_SHPAT 0).
Definition open_byte := Z_to_bv 8 4.
Definition poison := Z_to_bv 8 (-8).
Definition shadow (s:bv 8) := [s;pad;s].
Definition cells (p:word) (gap:list byte) (q:word) := [C4 p;CB 12 gap;C4 q].
Definition loc FB (m:mem) (p q:word) :=
  exists gap, rw_cells psegsAUS m (FB+464) [C4 p] /\
    rw_cells psegsAUS m (FB+468) [CB 12 gap] /\ rw_cells psegsAUS m (FB+480) [C4 q].
Definition shp FB (m:mem) (s:bv 8) :=
  rw_cells psegsAUS m (shadow_of FB+58) [C1 s] /\ rw_cells psegsAUS m (shadow_of FB+59) [C1 pad] /\
  rw_cells psegsAUS m (shadow_of FB+60) [C1 s].
Lemma loc_cells FB m p q : loc FB m p q <-> exists gap, rw_cells psegsAUS m (FB+464) (cells p gap q).
Proof.
  unfold loc,cells. split;intros (gap & H);exists gap.
  all: replace (FB+468) with (FB+464+4) in * by lia;
       replace (FB+480) with (FB+464+4+12) in * by lia.
  - destruct H as (c1 & c2 & c3).
    apply (proj2 (ABytes.rw_cells_app psegsAUS m (FB+464) [C4 p] [CB 12 gap;C4 q])).
    split;[exact c1|]. change (rw_cells psegsAUS m (FB+464+4) ([CB 12 gap]++[C4 q])).
    apply (proj2 (ABytes.rw_cells_app _ _ _ _ _));exact (conj c2 c3).
  - apply (proj1 (ABytes.rw_cells_app psegsAUS m (FB+464) [C4 p] [CB 12 gap;C4 q])) in H as [c1 H].
    change (rw_cells psegsAUS m (FB+464+4) ([CB 12 gap]++[C4 q])) in H.
    apply (proj1 (ABytes.rw_cells_app _ _ _ _ _)) in H as [c2 c3]. exact (conj c1 (conj c2 c3)).
Qed.
Lemma sh_cells FB m s : shp FB m s <-> rw_cells psegsAUS m (shadow_of FB+58) (map C1 (shadow s)).
Proof.
  unfold shp,shadow. cbn [map].
  replace (shadow_of FB+59) with (shadow_of FB+58+1) by lia.
  replace (shadow_of FB+60) with (shadow_of FB+58+1+1) by lia.
  split.
  - intros (a & b & c). apply (proj2 (ABytes.rw_cells_app psegsAUS m _ [C1 s] [C1 pad;C1 s])).
    split;[exact a|]. change (rw_cells psegsAUS m (shadow_of FB+58+1) ([C1 pad]++[C1 s])).
    apply (proj2 (ABytes.rw_cells_app _ _ _ _ _));exact (conj b c).
  - intros H. apply (proj1 (ABytes.rw_cells_app psegsAUS m _ [C1 s] [C1 pad;C1 s])) in H as [a H].
    change (rw_cells psegsAUS m (shadow_of FB+58+1) ([C1 pad]++[C1 s])) in H.
    apply (proj1 (ABytes.rw_cells_app _ _ _ _ _)) in H as [b c]. exact (conj a (conj b c)).
Qed.
Lemma span_ok : LK.slot_okA 464 20 58 3.
Proof. unfold LK.slot_okA, SAU_DS_LOC, SAU_DS_FKN;lia. Qed.
Lemma fake_open FB m : dfkA FB m ->
  exists p q, LK.dfk_rest2A FB 464 20 58 3 m /\ loc FB m p q /\ shp FB m poison.
Proof.
  intro fk. destruct (LK.dfkA_split2A FB m 464 20 58 3 span_ok fk) as (rest & (bs & size & cb) & sh).
  destruct (LK.rw_cells_CB_split3LK m (FB+464) 20 4 12 bs ltac:(lia) cb) as (c1 & c2 & c3).
  destruct (LK.rw_cells_CB4_anyC4LK m (FB+464) (firstn 4 bs) ltac:(rewrite length_firstn,size;reflexivity) c1) as [p rp].
  change (rw_cells psegsAUS m (FB+464+4+12) [CB 4 (skipn 16 bs)]) in c3.
  destruct (LK.rw_cells_CB4_anyC4LK _ _ (skipn 16 bs) ltac:(rewrite length_skipn,size;reflexivity) c3) as [q rq].
  exists p,q;split;[exact rest|]. split.
  - exists (firstn 12 (skipn 4 bs)). replace (FB+468) with (FB+464+4) by lia.
    replace (FB+480) with (FB+464+4+12) by lia. exact (conj rp (conj c2 rq)).
  - apply sh_cells. exact sh.
Qed.
Lemma fake_close FB m p q : LK.dfk_rest2A FB 464 20 58 3 m -> loc FB m p q -> shp FB m poison -> dfkA FB m.
Proof.
  intros rest data sh. apply loc_cells in data as [gap data]. apply sh_cells in sh.
  exact (LK.dfkA_join2A FB m 464 58 (cells p gap q) 3 span_ok rest data sh).
Qed.
