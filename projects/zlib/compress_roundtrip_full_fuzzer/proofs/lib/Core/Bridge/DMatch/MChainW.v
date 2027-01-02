(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.DMatch.MChainW — J2-G2 batch (g-residue,           ): group R's reachable-slot chain clause at the
    bridge's geometry (w_size 32768).

                  's        /        option A: [mt_inv]'s chain clause constrains [prev] only on the slots a chain
    can reach ([MsDefs.ms_prev_cl]).  The M group's walks ([MLm2], [MFast3], [MLazy1]) read [prev] at the slot of the
    current chain position, so they carry the set [WS] of reachable slots and the fact that the current position's
    slot is in it.  [pv_cl l b WS] is the [prev] half of [ms_prev_cl] at [w_size = 32768]; [rt_ins_at]: after the
    trip's insert at [strstart], the hash head the walk starts from is NIL or on a reachable slot. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs
  Core.Bridge.DMatch.MLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.Risk.MsKit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(** The [prev] half of the reachable-slot clause, bound [b]. *)
(** The [prev] half of the reachable-slot clause at window [2 ^ w], bound [b]. *)
Definition pv_clg (w : Z) (l : RtDeflate14.LSt) (b : Z) (WS : Z -> Prop) : Prop :=
  forall q, WS q -> 0 <= RtDeflate14.ls_prev l q
    /\ (RtDeflate14.ls_prev l q = 0 \/ (RtDeflate14.ls_prev l q < b /\ WS (Z.land (RtDeflate14.ls_prev l q) (2 ^ w -
      1)))).

Definition pv_cl (l : RtDeflate14.LSt) (b : Z) (WS : Z -> Prop) : Prop :=
  forall q, WS q -> 0 <= RtDeflate14.ls_prev l q
    /\ (RtDeflate14.ls_prev l q = 0 \/ (RtDeflate14.ls_prev l q < b /\ WS (Z.land (RtDeflate14.ls_prev l q) 32767))).

Lemma pv_cl_is_g : forall l b WS, pv_cl l b WS <-> pv_clg 15 l b WS.
Proof. intros l b WS. unfold pv_cl, pv_clg. change (2 ^ 15 - 1) with 32767. reflexivity. Qed.
Lemma pv_clg_mono : forall w l b b' WS, b <= b' -> pv_clg w l b WS -> pv_clg w l b' WS.
Proof.
  intros w l b b' WS Hb H q Hq. destruct (H q Hq) as (A & [B|[B C]]); split; [exact A | left; exact B | exact A |].
  right. split; [lia | exact C].
Qed.
(* Corollary of the general lemma above. *)
Lemma pv_cl_mono : forall l b b' WS, b <= b' -> pv_cl l b WS -> pv_cl l b' WS.
Proof.
  intros l b b' WS Hb H. apply (proj2 (pv_cl_is_g l b' WS)).
  apply (pv_clg_mono 15 l b b' WS Hb). exact (proj1 (pv_cl_is_g l b WS) H).
Qed.

Lemma pv_clg_frame : forall w l l' b WS, RtDeflate14.ls_prev l' = RtDeflate14.ls_prev l -> pv_clg w l b WS -> pv_clg w
  l' b WS.
Proof. intros w l l' b WS E H. unfold pv_clg. rewrite E. exact H. Qed.
(* Corollary of the general lemma above. *)
Lemma pv_cl_frame : forall l l' b WS, RtDeflate14.ls_prev l' = RtDeflate14.ls_prev l -> pv_cl l b WS -> pv_cl l' b WS.
Proof.
  intros l l' b WS E H. apply (proj2 (pv_cl_is_g l' b WS)).
  apply (pv_clg_frame 15 l l' b WS E). exact (proj1 (pv_cl_is_g l b WS) H).
Qed.

(** From [mt_inv]'s chain clause, at the geometry's sizes. *)
(** From the chain clause, at the geometry's sizes. *)
Lemma pv_clg_of_ms : forall w m g l, cfg_facts_g w m g -> RiskIface.ms_chain_ok g l ->
  exists WS, pv_clg w l (RtDeflate14.ls_strstart l) WS
  /\ (forall i, 0 <= i < 2 ^ (m + 7) -> RtDeflate14.ls_head l i = 0 \/ WS (Z.land (RtDeflate14.ls_head l i) (2 ^ w -
    1))).
Proof.
  intros w m g l Hc [_ [WS [Hh Hq]]]. exists WS.
  rewrite (cfg_w_size _ _ _ Hc) in Hq, Hh. rewrite (cfg_hash_size _ _ _ Hc) in Hh.
  split.
  - intros q HqW. destruct (Hq q HqW) as (_ & A & B). split; [exact A | exact B].
  - exact Hh.
Qed.
Lemma pv_cl_of_ms : forall g l, cfg_facts g -> RiskIface.ms_chain_ok g l ->
  exists WS, pv_cl l (RtDeflate14.ls_strstart l) WS
  /\ (forall i, 0 <= i < 32768 -> RtDeflate14.ls_head l i = 0 \/ WS (Z.land (RtDeflate14.ls_head l i) 32767)).
Proof.
  intros g l Hc Hch. destruct (pv_clg_of_ms 15 8 g l (cfg_facts_to_g g Hc) Hch) as [WS [A B]].
  exists WS. split; [apply pv_cl_is_g; exact A|]. exact B.
Qed.

Lemma cfg_ok_facts_g : forall w m g, cfg_facts_g w m g -> MsKit.cfg_ok g.
Proof.
  intros w m g Hc. destruct (cfg_geom _ _ _ Hc) as [Hw Hm]. unfold MsKit.cfg_ok.
  rewrite (cfg_w_size _ _ _ Hc), (cfg_max_dist _ _ _ Hc), (cfg_w_mask _ _ _ Hc), (cfg_hash_size _ _ _ Hc),
    (cfg_hash_mask _ _ _ Hc).
  pose proof (pow_pos_w w Hw) as Pw.
  pose proof (pow_pos_m7 m Hm) as Pm.
  unfold Chunk.MIN_LOOKAHEAD, Chunk.MAX_MATCH, Chunk.MIN_MATCH.
  split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
  exists w. split; [lia | reflexivity].
Qed.
(** The original statements, as the [15] / [8] instances (corollary checks). *)
Local Ltac via_g_close := first [ eassumption | lia | reflexivity
  | (apply s5_geom_to_g; eassumption)
  | (apply cfg_facts_to_g; eassumption)
  | (apply mt_inv_to_g; eassumption)
  | (apply (proj1 (pv_cl_is_g _ _ _)); eassumption) ].

(* Corollary of the general lemma above. *)
Lemma cfg_ok_facts : forall g, cfg_facts g -> MsKit.cfg_ok g.
Proof.
  intros. first [ eapply (cfg_ok_facts_g 15 8); via_g_close
    | apply s5_geom_of_g; eapply (cfg_ok_facts_g 15 8); via_g_close ].
Qed.

(** After the trip's insert at [strstart]: the head it returns is NIL, or the walk from it stays on the reachable
    slots of the new state, below [strstart]. *)
(** After the trip's insert at [strstart]: the head it returns is NIL, or the walk from it stays on the reachable
    slots of the new state, below [strstart]. *)
Lemma rt_ins_at_g : forall w m g l, cfg_facts_g w m g -> RiskIface.ms_chain_ok g l ->
  let r := RtDeflate14.insert_string g (RtDeflate14.ls_strstart l) l in
  fst r = 0 \/ exists WS, pv_clg w (snd r) (RtDeflate14.ls_strstart l) WS /\ WS (Z.land (fst r) (2 ^ w - 1)).
Proof.
  intros w m g l Hc Hch r.
  destruct (MsKit.insert_at g (RtDeflate14.ls_strstart l) l (RtDeflate14.ls_strstart l) (cfg_ok_facts_g w m g Hc) Hch)
    as [E|[WS [[_ Hq] Hw]]].
  - left. exact E.
  - right. exists WS. rewrite (cfg_w_size _ _ _ Hc) in Hw, Hq. split; [|exact Hw].
    intros q HqW. destruct (Hq q HqW) as (_ & A & B). split; [exact A | exact B].
Qed.
Lemma rt_ins_at : forall g l, cfg_facts g -> RiskIface.ms_chain_ok g l ->
  let r := RtDeflate14.insert_string g (RtDeflate14.ls_strstart l) l in
  fst r = 0 \/ exists WS, pv_cl (snd r) (RtDeflate14.ls_strstart l) WS /\ WS (Z.land (fst r) 32767).
Proof.
  intros g l Hc Hch r. destruct (rt_ins_at_g 15 8 g l (cfg_facts_to_g g Hc) Hch) as [E|[WS [A B]]].
  - left. exact E.
  - right. exists WS. split; [apply pv_cl_is_g; exact A | exact B].
Qed.
