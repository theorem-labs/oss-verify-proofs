(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*              B2b (memory level 1): generated copy of live                           with the lit_bufsize floor at 128 (                    ; B2a's copy had 512,       's 256); every Require of the 45-file cone points to its LB copy; proofs unchanged. *)
(** * Bridge.DEmit.BrSendTree — pair D29 (second half) of           [send_tree], S5 vs RT.

    Both walk the code lengths [0 .. max_code] in runs and emit each run's
    bit-length codes.  S5's [SendModel.send_loop_S] already writes each run
    as [sbs_run] over the calls [st_calls]; RT's [send_go] emits the same
    calls through [send_rep]/[send_code]/[bw_send_bits] ([rt_emit]).  S5's
    safety predicate [send_tree_safe] gives [sbs_ok] for every run, which is
    the room [BrSbs.br_sbs_run] needs.

    As for [scan_tree] ([BrScanTreeLB.scan_cex]), RT's loop fuel is
    [L_CODES + 3], so the statement here adds [max_code < L_CODES] to the
    DTreeIface statement's hypotheses. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees
  ubsan_halts.Z.TreeModel ubsan_halts.Z.ScanModel ubsan_halts.Z.SendModel ubsan_halts.Z.RefSendTree3
  ubsan_halts.Z.RefSendTree4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Trees
  Core.Spec.PngModel.ZBitsOut.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.S5Fields Core.Bridge.BrBits.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsLB
  Core.Bridge.DEmit.DTreeDefsLB Core.Bridge.DEmit.BrSbs.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


(* ------------------------------------------------------------------------- *)
(* 1.  One run's calls on RT's side                                          *)
(* ------------------------------------------------------------------------- *)

Definition rblc (bl : PngModel.Trees.Tree) (c : Z) : Z * Z := (PngModel.Trees.t_code bl c, PngModel.Trees.t_len bl c).

(** [SendModel.st_calls] with RT's bit-length tree. *)
Definition rt_calls (bl : PngModel.Trees.Tree) (mn curlen prevlen count : Z) : list (Z * Z) :=
  if count <? mn then repeat (rblc bl curlen) (Z.to_nat count)
  else if negb (curlen =? 0) then
    (if negb (curlen =? prevlen) then [rblc bl curlen] else [])
      ++ [rblc bl PngModel.Trees.REP_3_6; ((if negb (curlen =? prevlen) then count - 1 else count) - 3, 2)]
  else if count <=? 10 then [rblc bl PngModel.Trees.REPZ_3_10; (count - 3, 3)]
  else [rblc bl PngModel.Trees.REPZ_11_138; (count - 11, 7)].

Lemma send_rep_eq : forall k fuel c bl b, (1 <= k)%nat -> (k <= fuel)%nat ->
  PngModel.Trees.send_rep fuel c bl (Z.of_nat k) b = rt_sbs b (repeat (rblc bl c) k).
Proof.
  induction k as [|k IH]; intros fuel c bl b H1 H2; [lia|].
  destruct fuel as [|fuel]; [lia|]. cbn [PngModel.Trees.send_rep].
  destruct k as [|k'].
  - replace (Z.of_nat 1 - 1 =? 0) with true by reflexivity. reflexivity.
  - replace (Z.of_nat (S (S k')) - 1 =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    replace (Z.of_nat (S (S k')) - 1) with (Z.of_nat (S k')) by lia.
    rewrite IH by lia. reflexivity.
Qed.

(** RT's emission of one run, verbatim from [send_go]. *)
Definition rt_run (bl : PngModel.Trees.Tree) (mn curlen prevlen count : Z) (b : ZBitsOut.BW) : ZBitsOut.BW :=
  if Z.ltb count mn then PngModel.Trees.send_rep 140%nat curlen bl count b
  else if negb (Z.eqb curlen 0) then
    let p := if negb (Z.eqb curlen prevlen)
             then (PngModel.Trees.send_code curlen bl b, count - 1) else (b, count) in
    let b1 := fst p in let c1 := snd p in
    ZBitsOut.bw_send_bits (c1 - 3) 2 (PngModel.Trees.send_code PngModel.Trees.REP_3_6 bl b1)
  else if Z.leb count 10 then
    ZBitsOut.bw_send_bits (count - 3) 3 (PngModel.Trees.send_code PngModel.Trees.REPZ_3_10 bl b)
  else ZBitsOut.bw_send_bits (count - 11) 7 (PngModel.Trees.send_code PngModel.Trees.REPZ_11_138 bl b).

Lemma rt_emit : forall bl mn curlen prevlen count b, (count < mn -> 1 <= count <= 140) ->
  rt_run bl mn curlen prevlen count b = rt_sbs b (rt_calls bl mn curlen prevlen count).
Proof.
  intros bl mn curlen prevlen count b Hc. unfold rt_run, rt_calls.
  destruct (Z.ltb_spec count mn) as [Hlt|Hge].
  - specialize (Hc Hlt). rewrite <- (Z2Nat.id count) at 1 by lia. apply send_rep_eq; lia.
  - destruct (negb (curlen =? 0)).
    + destruct (negb (curlen =? prevlen)); reflexivity.
    + destruct (count <=? 10); reflexivity.
Qed.

Section Codes.
Variable s0 : ubsan_halts.Z.DeflateState.deflate_state.
Variable B : PngModel.Trees.Tree.
Hypothesis Hbl : forall c, 0 <= c < 19 -> ubsan_halts.Z.DeflateState.Code s0 ubsan_halts.Z.DeflateState.TB c =
  PngModel.Trees.t_code B c /\ ubsan_halts.Z.DeflateState.Len s0 ubsan_halts.Z.DeflateState.TB c = PngModel.Trees.t_len
  B c.

Lemma blc_eq : forall c, 0 <= c < 19 -> SendModel.blc s0 c = rblc B c.
Proof. intros c Hc. unfold SendModel.blc, rblc. destruct (Hbl c Hc) as [E1 E2]. rewrite E1, E2. reflexivity. Qed.

Lemma calls_eq : forall mn curlen prevlen count, 0 <= curlen <= 15 ->
  SendModel.st_calls s0 mn curlen prevlen count = rt_calls B mn curlen prevlen count.
Proof.
  intros mn curlen prevlen count Hc. unfold SendModel.st_calls, rt_calls.
  destruct (count <? mn); [rewrite blc_eq by lia; reflexivity|].
  destruct (negb (curlen =? 0)).
  - rewrite (blc_eq ubsan_halts.Z.DeflateState.REP_3_6) by (unfold ubsan_halts.Z.DeflateState.REP_3_6; lia).
    destruct (negb (curlen =? prevlen)); [rewrite blc_eq by lia|]; reflexivity.
  - destruct (count <=? 10); [rewrite (blc_eq ubsan_halts.Z.DeflateState.REPZ_3_10) by (unfold
    ubsan_halts.Z.DeflateState.REPZ_3_10; lia)
                            | rewrite (blc_eq ubsan_halts.Z.DeflateState.REPZ_11_138) by (unfold
                              ubsan_halts.Z.DeflateState.REPZ_11_138; lia)]; reflexivity.
Qed.

End Codes.

(* ------------------------------------------------------------------------- *)
(* 2.  The loops                                                             *)
(* ------------------------------------------------------------------------- *)

Section Loop.
Variable t : ubsan_halts.Z.DeflateState.tree_id.
Variable s0 : ubsan_halts.Z.DeflateState.deflate_state.
Variable T B : PngModel.Trees.Tree.
Variable mc PBL : Z.
Hypothesis Hag : forall i, 0 <= i <= mc + 1 -> ubsan_halts.Z.DeflateState.Len s0 t i = PngModel.Trees.t_len T i.
Hypothesis H15 : forall i, 0 <= i <= mc -> 0 <= ubsan_halts.Z.DeflateState.Len s0 t i <= 15.
Hypothesis Hbl : forall c, 0 <= c < 19 -> ubsan_halts.Z.DeflateState.Code s0 ubsan_halts.Z.DeflateState.TB c =
  PngModel.Trees.t_code B c /\ ubsan_halts.Z.DeflateState.Len s0 ubsan_halts.Z.DeflateState.TB c = PngModel.Trees.t_len
  B c.

Lemma send_loop_rel : forall f g n p q c mx mn s b,
  n + Z.of_nat f = mc + 1 -> (f < g)%nat -> 0 <= n -> q = ubsan_halts.Z.DeflateState.Len s0 t n -> 0 <= c -> 1 <= mn <=
    4 ->
  (forall t' i, ubsan_halts.Z.DeflateState.Len s t' i = ubsan_halts.Z.DeflateState.Len s0 t' i) -> (forall t' i,
    ubsan_halts.Z.DeflateState.Code s t' i = ubsan_halts.Z.DeflateState.Code s0 t' i) ->
  bw_rel s b -> ubsan_halts.Z.DeflateState.ds_pending_out s = 0 -> arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf s)
    = PBL ->
  SendModel.send_tree_ok PBL f s t mc n p q c mx mn ->
  bw_rel (ubsan_halts.Z.Trees.send_tree_loop f s t mc n p q c mx mn) (PngModel.Trees.send_go g T mc n p q c mx mn B b)
  /\ ubsan_halts.Z.DeflateState.ds_pending_out (ubsan_halts.Z.Trees.send_tree_loop f s t mc n p q c mx mn) = 0
  /\ arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf (ubsan_halts.Z.Trees.send_tree_loop f s t mc n p q c mx mn)) =
    PBL.
Proof using t s0 T B mc PBL Hag H15 Hbl.
  induction f as [|f IH]; intros g n p q c mx mn s b Hnf Hfg Hn Hq Hc Hmn HL HC Hb Hpo Hpl Hok.
  - destruct g as [|g]; [lia|]. rewrite SendModel.send_loop_0. cbn [PngModel.Trees.send_go].
    replace (mc <? n) with true by (symmetry; apply Z.ltb_lt; lia).
    split; [exact Hb|]. split; [exact Hpo | exact Hpl].
  - destruct g as [|g]; [lia|]. rewrite SendModel.send_loop_S by lia. cbn [PngModel.Trees.send_go].
    cbn [SendModel.send_tree_ok] in Hok.
    replace (n <=? mc) with true in Hok |- * by (symmetry; apply Z.leb_le; lia).
    replace (mc <? n) with false by (symmetry; apply Z.ltb_ge; lia).
    cbv zeta in Hok |- *. rewrite (HL t (n + 1)), (Hag (n + 1)) in Hok |- * by lia.
    assert (Hq' : PngModel.Trees.t_len T (n + 1) = ubsan_halts.Z.DeflateState.Len s0 t (n + 1)) by (rewrite (Hag (n +
      1)) by lia; reflexivity).
    destruct ((c + 1 <? mx) && (q =? PngModel.Trees.t_len T (n + 1))).
    + apply IH; try assumption; lia.
    + assert (Hq15 : 0 <= q <= 15) by (rewrite Hq; apply H15; lia).
      assert (Hcs : SendModel.st_calls s mn q p (c + 1) = rt_calls B mn q p (c + 1)).
      { unfold SendModel.st_calls, SendModel.blc. rewrite !HC, !HL. fold (SendModel.blc s0).
        change (SendModel.st_calls s0 mn q p (c + 1) = rt_calls B mn q p (c + 1)).
        apply calls_eq; assumption. }
      assert (Hrun : rt_run B mn q p (c + 1) b = rt_sbs b (rt_calls B mn q p (c + 1)))
        by (apply rt_emit; lia).
      rewrite Hcs in Hok |- *.
      assert (HL' : forall t' i, ubsan_halts.Z.DeflateState.Len (SendModel.sbs_run s (rt_calls B mn q p (c + 1))) t' i =
        ubsan_halts.Z.DeflateState.Len s0 t' i)
        by (intros; rewrite SendModel.sbs_Len; apply HL).
      assert (HC' : forall t' i, ubsan_halts.Z.DeflateState.Code (SendModel.sbs_run s (rt_calls B mn q p (c + 1))) t' i
        = ubsan_halts.Z.DeflateState.Code s0 t' i)
        by (intros; rewrite SendModel.sbs_Code; apply HC).
      unfold ubsan_halts.Z.Trees.tree_counts in *.
      destruct (PngModel.Trees.t_len T (n + 1) =? 0); [|destruct (q =? PngModel.Trees.t_len T (n + 1))];
        (destruct Hok as [Hsb Hok']; rewrite <- Hpl in Hsb;
         destruct (br_sbs_run _ s b Hb Hpo Hsb) as (R1 & R2 & R3);
         assert (Hb' : bw_rel (SendModel.sbs_run s (rt_calls B mn q p (c + 1))) (rt_run B mn q p (c + 1) b))
           by (rewrite Hrun; exact R1);
         assert (Hpl' : arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf (SendModel.sbs_run s (rt_calls B mn q p (c +
           1)))) = PBL)
           by (rewrite R3; exact Hpl);
         apply IH; [lia | lia | lia | exact Hq' | lia | lia | exact HL' | exact HC' | exact Hb' | exact R2
                   | exact Hpl' | exact Hok']).
Qed.

End Loop.

(* ------------------------------------------------------------------------- *)
(* 3.  The pair                                                              *)
(* ------------------------------------------------------------------------- *)

Theorem br_send_tree' : forall s b ts t mc,
  bw_rel s b -> trel s ts -> ubsan_halts.Z.TreeModel.tree_lens s -> scan_ok s t mc -> mc <
    ubsan_halts.Z.DeflateState.L_CODES -> bl_lens_ok s ->
  ubsan_halts.Z.DeflateState.ds_pending_out s = 0 ->
  ubsan_halts.Z.RefSendTree4.send_tree_safe (arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf s)) s t mc ->
  bw_rel (ubsan_halts.Z.Trees.send_tree s t mc) (PngModel.Trees.send_tree (PngModel.Trees.ts_trees ts (tk_of t)) mc
    (PngModel.Trees.ts_trees ts PngModel.Trees.TK_BL) b)
  /\ ubsan_halts.Z.DeflateState.ds_pending_out (ubsan_halts.Z.Trees.send_tree s t mc) = 0
  /\ arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf (ubsan_halts.Z.Trees.send_tree s t mc)) = arr_len
    (ubsan_halts.Z.DeflateState.ds_pending_buf s).
Proof.
  intros s b ts t mc Hb H Hl (Htb & Hmc0 & Hmc1 & H15) HmcL _ Hpo Hsafe.
  set (T := PngModel.Trees.ts_trees ts (tk_of t)).
  set (B := PngModel.Trees.ts_trees ts PngModel.Trees.TK_BL).
  destruct H as (T1 & T2 & T3 & T4 & T5 & T6 & _).
  assert (HlenT : forall i, 0 <= i < ubsan_halts.Z.TreeModel.tsize t -> ubsan_halts.Z.DeflateState.Len s t i =
    PngModel.Trees.t_len T i).
  { intros i Hi. subst T. unfold ubsan_halts.Z.DeflateState.Len, PngModel.Trees.t_len. destruct t; cbn
    [ubsan_halts.Z.DeflateState.tree_dl tk_of ubsan_halts.Z.TreeModel.tsize] in *;
      [apply T2 | apply T4 | congruence]; unfold ubsan_halts.Z.DeflateState.HEAP_SIZE,
        ubsan_halts.Z.DeflateState.D_CODES; lia. }
  assert (Hag : forall i, 0 <= i <= mc + 1 -> ubsan_halts.Z.DeflateState.Len s t i = PngModel.Trees.t_len T i) by
    (intros; apply HlenT; lia).
  assert (Hbl : forall c, 0 <= c < 19 -> ubsan_halts.Z.DeflateState.Code s ubsan_halts.Z.DeflateState.TB c =
    PngModel.Trees.t_code B c /\ ubsan_halts.Z.DeflateState.Len s ubsan_halts.Z.DeflateState.TB c = PngModel.Trees.t_len
    B c).
  { intros c Hc. unfold ubsan_halts.Z.DeflateState.Code, ubsan_halts.Z.DeflateState.Len, PngModel.Trees.t_code,
    PngModel.Trees.t_len. cbn [ubsan_halts.Z.DeflateState.tree_fc ubsan_halts.Z.DeflateState.tree_dl].
    split; [apply T5 | apply T6]; unfold ubsan_halts.Z.DeflateState.BL_CODES; lia. }
  unfold ubsan_halts.Z.RefSendTree4.send_tree_safe, ubsan_halts.Z.RefSendTree4.OK, RefSendTree3.cnts0 in Hsafe. replace
    (mc + 1 - 0) with (mc + 1) in Hsafe by lia.
  unfold ubsan_halts.Z.Trees.send_tree, PngModel.Trees.send_tree. cbv zeta. fold T B.
  rewrite <- (Hag 0) by lia.
  destruct (ubsan_halts.Z.DeflateState.Len s t 0 =? 0); cbn [fst snd] in Hsafe |- *;
    (apply (send_loop_rel t s T B mc (arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf s)) Hag H15 Hbl);
     [unfold PngModel.Trees.L_CODES, ubsan_halts.Z.DeflateState.L_CODES in *; lia | unfold PngModel.Trees.L_CODES,
       ubsan_halts.Z.DeflateState.L_CODES in *; lia | lia | reflexivity
     | lia | lia | reflexivity | reflexivity | exact Hb | exact Hpo | reflexivity | exact Hsafe]).
Qed.

