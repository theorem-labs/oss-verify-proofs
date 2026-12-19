(** * Bridge.DMatch.MChainW — J2-G2 batch (g-residue, 2026-11-03): group R's reachable-slot chain clause at the
    bridge's geometry (w_size 32768).

                  's 01:29Z / 01:32Z option A: [mt_inv]'s chain clause constrains [prev] only on the slots a chain
    can reach ([MsDefs.ms_prev_cl]).  The M group's walks ([MLm2], [MFast3], [MLazy1]) read [prev] at the slot of the
    current chain position, so they carry the set [WS] of reachable slots and the fact that the current position's
    slot is in it.  [pv_cl l b WS] is the [prev] half of [ms_prev_cl] at [w_size = 32768]; [rt_ins_at]: after the
    trip's insert at [strstart], the hash head the walk starts from is NIL or on a reachable slot. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Base Chunk Deflate.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge Require Import IRelArr IRelDefl.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge.DMatch Require Import DMatchDefs MLz.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge.Risk Require MsKit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(** The [prev] half of the reachable-slot clause, bound [b]. *)
Definition pv_cl (l : RD.LSt) (b : Z) (WS : Z -> Prop) : Prop :=
  forall q, WS q -> 0 <= RD.ls_prev l q
    /\ (RD.ls_prev l q = 0 \/ (RD.ls_prev l q < b /\ WS (Z.land (RD.ls_prev l q) 32767))).

Lemma pv_cl_mono : forall l b b' WS, b <= b' -> pv_cl l b WS -> pv_cl l b' WS.
Proof.
  intros l b b' WS Hb H q Hq. destruct (H q Hq) as (A & [B|[B C]]); split; [exact A | left; exact B | exact A |].
  right. split; [lia | exact C].
Qed.

Lemma pv_cl_frame : forall l l' b WS, RD.ls_prev l' = RD.ls_prev l -> pv_cl l b WS -> pv_cl l' b WS.
Proof. intros l l' b WS E H. unfold pv_cl. rewrite E. exact H. Qed.

(** From [mt_inv]'s chain clause, at the geometry's sizes. *)
Lemma pv_cl_of_ms : forall g l, cfg_facts g -> RK.ms_chain_ok g l ->
  exists WS, pv_cl l (RD.ls_strstart l) WS
  /\ (forall i, 0 <= i < 32768 -> RD.ls_head l i = 0 \/ WS (Z.land (RD.ls_head l i) 32767)).
Proof.
  intros g l Hc [_ [WS [Hh Hq]]]. exists WS.
  rewrite (cf_w_size _ Hc) in Hq, Hh. rewrite (cf_hash_size _ Hc) in Hh.
  split.
  - intros q HqW. destruct (Hq q HqW) as (_ & A & B). split; [exact A | exact B].
  - exact Hh.
Qed.

Lemma cfg_ok_facts : forall g, cfg_facts g -> MsKit.cfg_ok g.
Proof.
  intros g Hc. unfold MsKit.cfg_ok.
  rewrite (cf_w_size _ Hc), (cf_max_dist _ Hc), (cf_w_mask _ Hc), (cf_hash_size _ Hc), (cf_hash_mask _ Hc).
  unfold RC.MIN_LOOKAHEAD, RC.MAX_MATCH, RC.MIN_MATCH.
  split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
  exists 15. split; [lia | reflexivity].
Qed.

(** After the trip's insert at [strstart]: the head it returns is NIL, or the walk from it stays on the reachable
    slots of the new state, below [strstart]. *)
Lemma rt_ins_at : forall g l, cfg_facts g -> RK.ms_chain_ok g l ->
  let r := RD.insert_string g (RD.ls_strstart l) l in
  fst r = 0 \/ exists WS, pv_cl (snd r) (RD.ls_strstart l) WS /\ WS (Z.land (fst r) 32767).
Proof.
  intros g l Hc Hch r.
  destruct (MsKit.insert_at g (RD.ls_strstart l) l (RD.ls_strstart l) (cfg_ok_facts g Hc) Hch)
    as [E|[WS [[_ Hq] Hw]]].
  - left. exact E.
  - right. exists WS. rewrite (cf_w_size _ Hc) in Hw, Hq. split; [|exact Hw].
    intros q HqW. destruct (Hq q HqW) as (_ & A & B). split; [exact A | exact B].
Qed.
