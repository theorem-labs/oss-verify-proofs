(** * BridgeM.Infl.IGate — the fast-path gate of LEN at zlib 1.4, read on RT's 1.3.1 model (      , 2026-11-12)

    zlib 1.4's [inflate.c] takes [inflate_fast] at LEN only when [have >= 6 && left >= 258 && bits < 8]; RT's model
    ([Spec.PngModel.Inflate], zlib 1.3.1) takes it whenever [have >= 6 && left >= 258].  The two gates agree on every
    state that satisfies

      [gate_ok q]  :=  bits < 8  \/  8 * have + bits < 48  \/  left < 258

    (with [have >= 6] and [left >= 258] only the first disjunct is left).  This file is pure RT: it proves that
    [gate_ok] is kept by every trip of RT's mode machine that the bridge admits ([gate_res]), so that one call run
    from the fresh state (bits = 0) keeps it throughout:
    - the header arms keep [bits < 8] (NEEDBITS n, then n bits dropped: [gkb_nb_drop]; INITBITS; BYTEBITS);
    - [inflate_fast] returns [bits < 8] ([if_model_bits8], from [if_finish]'s own text);
    - the CODELENS loop keeps it over a prefix-deterministic CODES table ([cl_loop_gkb], [codes_view_tblpd]);
    - once LEN's gate is false it stays false: the slow arms only lower the input-bit budget [8 * have + bits] and
      [left] ([bl_le]).
    Also here: [codelens_dist_irrel], the RT fact that lets the bridge follow zlib 1.4's LENLENS store
    [state->lencode = state->distcode = state->next] against RT 1.3.1, which stores only lencode: CODELENS never
    reads the incoming distcode, and overwrites it on every path that is neither BAD nor a leave.

    No Axiom, no Admitted.  NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Import Base.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Import ZBitsIn.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Import Inftrees.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Import InflateFast.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Import Checksum.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Import Inflate.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Import InflateThy.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import GtItTotal.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import CfgBitsTblLeaf.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Import StepReach.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Import StepPres.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.
Local Open Scope bool_scope.
(* a guard, so that a slow tactic names its line *)

(* ------------------------------------------------------------------------- *)
(* 1.  The gate invariant                                                    *)
(* ------------------------------------------------------------------------- *)

(** The reader's half: fewer than 8 bits held, or fewer than 48 bits of input left in all. *)
Definition gkb (b : BR) : Prop := br_bits b < 8 \/ 8 * br_have b + br_bits b < 48.

Definition gate_ok (q : InfSt) : Prop := gkb (q_br q) \/ o_left (q_ob q) < 258.

(** What one trip (or one arm entered by fallthrough) owes: a continuing result that is not BAD keeps the gate. *)
Definition gate_res (r : InfStep) : Prop :=
  match r with
  | InfCont q' => q_mode q' <> M_BAD -> gate_ok q'
  | _ => True
  end.

(** Under the gate invariant, RT 1.3.1's gate and zlib 1.4's gate are the same boolean. *)
Lemma gate_ok_gate : forall q, gate_ok q ->
  Z.leb 6 (br_have (q_br q)) && Z.leb 258 (o_left (q_ob q)) && Z.ltb (br_bits (q_br q)) 8
  = Z.leb 6 (br_have (q_br q)) && Z.leb 258 (o_left (q_ob q)).
Proof.
  intros q Hg. unfold gate_ok, gkb in Hg.
  destruct (Z.leb_spec 6 (br_have (q_br q))) as [H6|H6]; cbn [andb]; [|reflexivity].
  destruct (Z.leb_spec 258 (o_left (q_ob q))) as [H258|H258]; cbn [andb]; [|reflexivity].
  apply Z.ltb_lt. lia.
Qed.

Ltac g_bad := cbn [gate_res]; let Hn := fresh "Hn" in intros Hn; exfalso; apply Hn; reflexivity.
Ltac g_leaf := cbn [gate_res]; intros _; unfold gate_ok, gkb in *; bsimp; lia.
Ltac nb_facts E :=
  let H1 := fresh "Hle" in let H2 := fresh "Hbud" in
  pose proof (inf_nb_ok_le _ _ _ E) as H1;
  pose proof (proj1 (inf_nb_bud _ _ _ E)) as H2.

(* ------------------------------------------------------------------------- *)
(* 2.  The reader: NEEDBITS / DROPBITS, the LENLENS and CODELENS loops       *)
(* ------------------------------------------------------------------------- *)

(** NEEDBITS(n), then n bits dropped (in any number of DROPBITS). *)
Lemma gkb_nb_drop : forall n b b' b2,
  0 <= n -> gkb b -> inf_nb n b = NBOk b' ->
  br_have b2 = br_have b' -> br_bits b2 = br_bits b' - n -> gkb b2.
Proof.
  intros n b b' b2 Hn Hg Enb Eh Eb.
  nb_facts Enb. unfold gkb in *. rewrite Eh, Eb. lia.
Qed.

Lemma ll_go_gkb : forall f ncode have lens b,
  gkb b ->
  match ll_go f ncode have lens b with
  | LlOk _ _ b' => gkb b'
  | LlLeave _ _ _ => True
  end.
Proof.
  induction f as [|f IH]; intros ncode have lens b Hg; cbn [ll_go]; [exact Hg|].
  destruct (Z.ltb have ncode); [|exact Hg].
  destruct (inf_nb 3 b) as [b'|b'] eqn:Enb; [|exact I].
  apply IH. apply (gkb_nb_drop 3 b b'); [lia | exact Hg | exact Enb | reflexivity | reflexivity].
Qed.

(** One trip of the CODELENS loop over a prefix-deterministic table: the root fetch pulls a byte only when the entry
    it selects needs more bits than are held ([StepReach.fetch_root_le]), and each repeat code drops exactly the bits
    its NEEDBITS asked for. *)
Lemma cl_step_gkb : forall t nb tot s,
  TblPD t nb -> gkb (cl_br s) ->
  match cl_step t nb tot s with
  | ClCont s' | ClDone s' => gkb (cl_br s')
  | _ => True
  end.
Proof.
  intros t nb tot s Hpd Hg. unfold cl_step.
  destruct (Z.leb tot (cl_have s)); cbv beta iota; [exact Hg|].
  destruct (inf_fetch t nb (cl_br s)) as [h b|b|] eqn:Ef; cbv beta iota; [|exact I|exact I].
  destruct (fetch_root_le t nb (cl_br s) h b Hpd Ef) as ((i & Hi & Hti) & Hlo & Hc).
  pose proof (proj1 (inf_fetch_bud t nb (cl_br s) h b Ef)) as Hfb.
  assert (Hw : 1 <= c_bits h).
  { destruct Hpd as (_ & _ & Hw & _). specialize (Hw i Hi). rewrite Hti in Hw. lia. }
  destruct (Z.ltb (c_val h) 16); cbv beta iota.
  { cbn [cl_br]. unfold gkb in *. rewrite br_dropbits_bits, br_dropbits_have. lia. }
  cbv zeta.
  destruct (Z.eqb (c_val h) 16); cbv beta iota.
  { destruct (inf_nb (c_bits h + 2) b) as [b'|b'] eqn:Enb; cbv beta iota; [|exact I].
    nb_facts Enb.
    destruct (Z.eqb (cl_have s) 0); cbv beta iota; [exact I|].
    destruct (Z.ltb tot (cl_have s + (3 + br_bits_of 2 (br_dropbits (c_bits h) b')))); cbv beta iota; [exact I|].
    cbn [cl_br]. unfold gkb in *. rewrite !br_dropbits_bits, !br_dropbits_have. lia. }
  destruct (Z.eqb (c_val h) 17); cbv beta iota.
  { destruct (inf_nb (c_bits h + 3) b) as [b'|b'] eqn:Enb; cbv beta iota; [|exact I].
    nb_facts Enb.
    destruct (Z.ltb tot (cl_have s + (3 + br_bits_of 3 (br_dropbits (c_bits h) b')))); cbv beta iota; [exact I|].
    cbn [cl_br]. unfold gkb in *. rewrite !br_dropbits_bits, !br_dropbits_have. lia. }
  destruct (inf_nb (c_bits h + 7) b) as [b'|b'] eqn:Enb; cbv beta iota; [|exact I].
  nb_facts Enb.
  destruct (Z.ltb tot (cl_have s + (11 + br_bits_of 7 (br_dropbits (c_bits h) b')))); cbv beta iota; [exact I|].
  cbn [cl_br]. unfold gkb in *. rewrite !br_dropbits_bits, !br_dropbits_have. lia.
Qed.

Lemma cl_loop_gkb : forall m t nb tot s s',
  TblPD t nb -> gkb (cl_br s) ->
  cl_loop m t nb tot s = Some (ClDone s') -> gkb (cl_br s').
Proof.
  induction m as [|m IH]; intros t nb tot s s' Hpd Hg H; [cbn [cl_loop] in H; discriminate|].
  rewrite cl_loop_S in H.
  pose proof (cl_step_gkb t nb tot s Hpd Hg) as HS.
  destruct (cl_step t nb tot s) as [s1|s1|s1 m1|s1|] eqn:ES.
  - exact (IH t nb tot s1 s' Hpd HS H).
  - injection H as H; subst s'. exact HS.
  - discriminate H.
  - discriminate H.
  - discriminate H.
Qed.

(** The CODES table LENLENS installs (read at offset 0 through [codes_wb]) is prefix-deterministic:
    [CfgBitsTblLeaf.it_tblpd_wf] on the accepted build, moved to the installed view ([StepReach.tblpd_codes_wb0]'s
    argument, with the nonnegative values as a premise instead of [amb_ok]). *)
Lemma codes_view_tblpd : forall cs ls o,
  (forall i, 0 <= i < 19 -> 0 <= ls i <= 15) ->
  it_model CT_CODES ls 19 7 (fun i => cs (0 + i)) = Some o -> o_ret o = 0 ->
  (forall i, 0 <= c_val (codes_wb cs 0 (o_tbl o) i)) ->
  TblPD (fun i => codes_wb cs 0 (o_tbl o) (0 + i)) (o_bits o).
Proof.
  intros cs ls o Hls Hit Hret Hv.
  assert (Hpd : TblPD (o_tbl o) (o_bits o)).
  { apply (it_tblpd_wf CT_CODES ls 19 7 (fun i => cs (0 + i)) o);
      [lia | exact Hls | lia | left; split; [reflexivity | lia] | exact Hit | exact Hret]. }
  apply (tblpd_ext (o_tbl o) _ (o_bits o) Hpd).
  - intros i Hi. cbv beta. unfold codes_wb.
    destruct (Z.leb 0 (0 + i)) eqn:E; [replace (0 + i - 0) with i by lia; reflexivity | apply Z.leb_gt in E; lia].
  - intros i Hi H240 Hnz j Hj. cbv beta.
    assert (Hv' : 0 <= c_val (o_tbl o i)).
    { pose proof (Hv (0 + i)) as Hv0. unfold codes_wb in Hv0.
      destruct (Z.leb 0 (0 + i)) eqn:E; cbv beta iota in Hv0; [|apply Z.leb_gt in E; lia].
      replace (0 + i - 0) with i in Hv0 by lia. exact Hv0. }
    unfold codes_wb.
    destruct (Z.leb 0 (0 + (c_val (o_tbl o i) + j))) eqn:E;
      [replace (0 + (c_val (o_tbl o i) + j) - 0) with (c_val (o_tbl o i) + j) by lia; reflexivity
      | apply Z.leb_gt in E; lia].
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  inflate_fast returns fewer than 8 bits                                *)
(* ------------------------------------------------------------------------- *)

Lemma u32_mod8 : forall x, u32 (x - Z.shiftl (Z.shiftr x 3) 3) < 8.
Proof.
  intros x. rewrite Z.shiftr_div_pow2, Z.shiftl_mul_pow2 by lia. change (2 ^ 3) with 8.
  pose proof (Z.mod_pos_bound x 8 ltac:(lia)) as Hm.
  rewrite (Z.mod_eq x 8) in Hm by lia.
  replace (x - x / 8 * 8) with (x - 8 * (x / 8)) by lia.
  rewrite u32_id by lia. lia.
Qed.

(** [inffast.c]'s exit gives whole bytes back to the input: [bits -= (bits >> 3) << 3] ([InflateFast.if_finish]). *)
Lemma if_finish_bits8 : forall c s e, y_bits (if_finish c s e) < 8.
Proof. intros c s e. unfold if_finish. cbv zeta. cbn [y_bits]. apply u32_mod8. Qed.

(* goal-side over [if_model], as StepPres.if_model_pres does (the kernel discipline of that file) *)
Lemma if_model_bits8' : forall a, match if_model a with Some y => y_bits y < 8 | None => True end.
Proof.
  intros a. unfold if_model. cbv zeta.
  destruct (if_loop (S (Z.to_nat (f_end (if_ctx a) - f_out (if_st0 a)))) (if_ctx a) (if_st0 a)) as [r|];
    [|exact I].
  destruct r as [s'|s'|s'|s' m0|]; cbv beta iota; first [exact I | apply if_finish_bits8].
Qed.

Lemma if_model_bits8 : forall a y, if_model a = Some y -> y_bits y < 8.
Proof. intros a y H. pose proof (if_model_bits8' a) as P. rewrite H in P. exact P. Qed.

(** LEN's fast-path epilogue ([if (state->mode == TYPE) state->back = -1]) keeps the reader. *)
Lemma fast_tail_bits : forall qq X,
  br_bits (q_br (match q_mode qq with M_TYPE => qset_st qq X | _ => qq end)) = br_bits (q_br qq).
Proof. intros qq X. destruct (q_mode qq); reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(* 4.  The slow arms only lower the input-bit budget and [left]              *)
(* ------------------------------------------------------------------------- *)

Definition bl_le (q' q : InfSt) : Prop :=
  8 * br_have (q_br q') + br_bits (q_br q') <= 8 * br_have (q_br q) + br_bits (q_br q)
  /\ o_left (q_ob q') <= o_left (q_ob q).

Definition bl_res (q : InfSt) (r : InfStep) : Prop :=
  match r with
  | InfCont q' => bl_le q' q
  | _ => True
  end.

Lemma bl_res_trans : forall q0 q1 r, bl_le q1 q0 -> bl_res q1 r -> bl_res q0 r.
Proof.
  intros q0 q1 r (H1 & H2) Hr. destruct r as [q'|q'|q' r0|m|]; try exact I.
  cbn [bl_res] in *. destruct Hr as (H3 & H4). split; lia.
Qed.

(** LEN's gate is false and stays false. *)
Definition sok (q : InfSt) : Prop :=
  8 * br_have (q_br q) + br_bits (q_br q) < 48 \/ o_left (q_ob q) < 258.

Lemma sok_gate_res : forall q0 q1 r, sok q0 -> bl_le q1 q0 -> bl_res q1 r -> gate_res r.
Proof.
  intros q0 q1 r Hs (H1 & H2) Hr. destruct r as [q'|q'|q' r0|m|]; try exact I.
  cbn [gate_res bl_res] in *. intros _. destruct Hr as (H3 & H4).
  unfold sok in Hs. unfold gate_ok, gkb. lia.
Qed.

Lemma bl_MATCH : forall q, bl_res q (inf_MATCH q).
Proof.
  intros q. unfold inf_MATCH. cbv zeta.
  destruct (Z.eqb (o_left (q_ob q)) 0); [exact I|].
  destruct (Z.ltb _ (u_offset (s_cur (q_st q)))).
  - destruct (_ && _); [cbn [bl_res]; unfold bl_le; bsimp; lia|].
    destruct (Z.ltb (w_wnext (s_win (q_st q))) _); cbv beta iota;
      (match goal with |- bl_res _ (InfCont (if ?c then _ else _)) => destruct c end);
      cbn [bl_res]; unfold bl_le; bsimp; rewrite ob_copyn_left_eq; lia.
  - (match goal with |- bl_res _ (InfCont (if ?c then _ else _)) => destruct c end);
      cbn [bl_res]; unfold bl_le; bsimp; rewrite ob_copyn_left_eq; lia.
Qed.

Lemma bl_DISTEXT : forall q, 0 <= u_extra (s_cur (q_st q)) -> bl_res q (inf_DISTEXT q).
Proof.
  intros q He. unfold inf_DISTEXT. cbv zeta.
  destruct (Z.eqb (u_extra (s_cur (q_st q))) 0).
  - eapply bl_res_trans; [|apply bl_MATCH]. unfold bl_le. bsimp. lia.
  - destruct (inf_nb (u_extra (s_cur (q_st q))) (q_br q)) as [b|b] eqn:Enb; [|exact I].
    nb_facts Enb.
    eapply bl_res_trans; [|apply bl_MATCH]. unfold bl_le. bsimp. lia.
Qed.

Lemma bl_DIST : forall q,
  (forall i, 0 <= c_bits (tbl_of (q_st q) (t_distcode (s_tab (q_st q))) i)) ->
  bl_res q (inf_DIST q).
Proof.
  intros q Hw. unfold inf_DIST. cbv zeta.
  destruct (inf_decode sub_dist (tbl_of (q_st q) (t_distcode (s_tab (q_st q))))
              (t_distbits (s_tab (q_st q))) (q_br q)) as [h b nb|b|] eqn:Ed; [|exact I|exact I].
  destruct (inf_decode_ok_facts _ _ _ _ _ _ _ Hw Ed) as (_ & Hnb).
  pose proof (proj1 (inf_decode_bud _ _ _ _ _ _ _ Ed)) as Hbud.
  destruct (negb (Z.eqb (Z.land (c_op h) 64) 0)).
  - cbn [bl_res]. unfold bl_le. bsimp. lia.
  - eapply bl_res_trans; [|apply bl_DISTEXT; bsimp; apply land_nonneg_r; lia].
    unfold bl_le. bsimp. lia.
Qed.

Lemma bl_LENEXT : forall q,
  0 <= u_extra (s_cur (q_st q)) ->
  (forall i, 0 <= c_bits (tbl_of (q_st q) (t_distcode (s_tab (q_st q))) i)) ->
  bl_res q (inf_LENEXT q).
Proof.
  intros q He Hw. unfold inf_LENEXT. cbv zeta.
  destruct (Z.eqb (u_extra (s_cur (q_st q))) 0); cbv beta iota.
  - eapply bl_res_trans; [|apply bl_DIST; exact Hw]. unfold bl_le. bsimp. lia.
  - destruct (inf_nb (u_extra (s_cur (q_st q))) (q_br q)) as [b|b] eqn:Enb; cbv beta iota; [|exact I].
    nb_facts Enb.
    eapply bl_res_trans; [|apply bl_DIST; exact Hw]. unfold bl_le. bsimp. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* 5.  The arms                                                              *)
(* ------------------------------------------------------------------------- *)

Lemma gate_LIT : forall q, gate_ok q -> gate_res (inf_LIT q).
Proof.
  intros q Hg. unfold inf_LIT.
  destruct (Z.eqb (o_left (q_ob q)) 0); [exact I|]. g_leaf.
Qed.

Lemma gate_MATCH : forall q, gate_ok q -> gate_res (inf_MATCH q).
Proof.
  intros q Hg. unfold inf_MATCH. cbv zeta.
  destruct (Z.eqb (o_left (q_ob q)) 0); [exact I|].
  destruct (Z.ltb _ (u_offset (s_cur (q_st q)))).
  - destruct (_ && _); [g_bad|].
    destruct (Z.ltb (w_wnext (s_win (q_st q))) _); cbv beta iota;
      (match goal with |- gate_res (InfCont (if ?c then _ else _)) => destruct c end);
      cbn [gate_res]; intros _; unfold gate_ok, gkb in *; bsimp; rewrite ob_copyn_left_eq; lia.
  - (match goal with |- gate_res (InfCont (if ?c then _ else _)) => destruct c end);
      cbn [gate_res]; intros _; unfold gate_ok, gkb in *; bsimp; rewrite ob_copyn_left_eq; lia.
Qed.

(** Entry widths are nonnegative in every table a state can name, when they are in its codes array. *)
Lemma tbl_of_wid0 : forall st r,
  (forall i, 0 <= c_bits (t_codes (s_tab st) i)) -> forall i, 0 <= c_bits (tbl_of st r i).
Proof.
  intros st r H i. destruct r as [off| |]; cbn [tbl_of].
  - apply H.
  - exact (proj1 (proj1 (lenfix_tblside i))).
  - exact (proj1 (proj1 (distfix_tblside i))).
Qed.

(** LEN, both gates: the fast path returns bits < 8; the slow path is taken with the gate false, and keeps it false. *)
Lemma gate_LEN : forall q,
  (forall i, 0 <= c_bits (t_codes (s_tab (q_st q)) i)) ->
  gate_ok q -> gate_res (inf_LEN q).
Proof.
  intros q Hw Hg.
  pose proof (tbl_of_wid0 (q_st q) (t_lencode (s_tab (q_st q))) Hw) as Hwl.
  pose proof (tbl_of_wid0 (q_st q) (t_distcode (s_tab (q_st q))) Hw) as Hwd.
  unfold inf_LEN. cbv zeta.
  destruct (Z.leb 6 (br_have (q_br q)) && Z.leb 258 (o_left (q_ob q))) eqn:G.
  - (* the fast path *)
    destruct (if_model _) as [y|] eqn:Ey; [|exact I].
    pose proof (if_model_bits8 _ _ Ey) as Hy.
    cbn [gate_res]. intros _. left. left. rewrite fast_tail_bits.
    destruct (y_exit y); exact Hy.
  - (* the slow path *)
    assert (Hs : sok q).
    { apply andb_false_iff in G. unfold sok. unfold gate_ok, gkb in Hg.
      destruct G as [G|G]; apply Z.leb_gt in G; lia. }
    destruct (inf_decode sub_len (tbl_of (q_st q) (t_lencode (s_tab (q_st q))))
                (t_lenbits (s_tab (q_st q))) (q_br q)) as [h b' nb|b'|] eqn:Ed; [|exact I|exact I].
    destruct (inf_decode_ok_facts _ _ _ _ _ _ _ Hwl Ed) as (_ & Hnb).
    pose proof (proj1 (inf_decode_bud _ _ _ _ _ _ _ Ed)) as Hbud.
    destruct (Z.eqb (c_op h) 0).
    { eapply sok_gate_res; [exact Hs | | cbn [bl_res]; split; apply Z.le_refl]. unfold bl_le. bsimp. lia. }
    destruct (negb (Z.eqb (Z.land (c_op h) 32) 0)).
    { eapply sok_gate_res; [exact Hs | | cbn [bl_res]; split; apply Z.le_refl]. unfold bl_le. bsimp. lia. }
    destruct (negb (Z.eqb (Z.land (c_op h) 64) 0)).
    { g_bad. }
    eapply sok_gate_res; [exact Hs | | apply bl_LENEXT; [bsimp; apply land_nonneg_r; lia | exact Hwd]].
    unfold bl_le. bsimp. lia.
Qed.

Lemma gate_LEN_ : forall q,
  (forall i, 0 <= c_bits (t_codes (s_tab (q_st q)) i)) ->
  gate_ok q -> gate_res (inf_LEN_ q).
Proof. intros q Hw Hg. exact (gate_LEN (qmode q M_LEN) Hw Hg). Qed.

(** COPY takes [min (have, length, left)] bytes: nonnegative when the three are. *)
Lemma gate_COPY : forall q,
  0 <= br_have (q_br q) -> 0 <= o_left (q_ob q) -> 0 <= u_length (s_cur (q_st q)) ->
  gate_ok q -> gate_res (inf_COPY q).
Proof.
  intros q Hh Hl Hu Hg. unfold inf_COPY. cbv zeta.
  destruct (Z.eqb (u_length (s_cur (q_st q))) 0); [cbn [gate_res]; intros _; exact Hg|].
  destruct (Z.ltb_spec (br_have (q_br q)) (u_length (s_cur (q_st q)))) as [E1|E1]; cbv beta iota.
  - destruct (Z.ltb_spec (o_left (q_ob q)) (br_have (q_br q))) as [E2|E2]; cbv beta iota;
      (match goal with |- gate_res (if Z.eqb ?x 0 then _ else _) => destruct (Z.eqb x 0) end);
      [exact I | g_leaf | exact I | g_leaf].
  - destruct (Z.ltb_spec (o_left (q_ob q)) (u_length (s_cur (q_st q)))) as [E2|E2]; cbv beta iota;
      (match goal with |- gate_res (if Z.eqb ?x 0 then _ else _) => destruct (Z.eqb x 0) end);
      [exact I | g_leaf | exact I | g_leaf].
Qed.

Lemma gate_COPY_ : forall q,
  0 <= br_have (q_br q) -> 0 <= o_left (q_ob q) -> 0 <= u_length (s_cur (q_st q)) ->
  gate_ok q -> gate_res (inf_COPY_ q).
Proof. intros q Hh Hl Hu Hg. exact (gate_COPY (qmode q M_COPY) Hh Hl Hu Hg). Qed.

Lemma gate_STORED : forall c q,
  0 <= br_have (q_br q) -> 0 <= o_left (q_ob q) -> gate_res (inf_STORED c q).
Proof.
  intros c q Hh Hl. unfold inf_STORED.
  destruct (inf_nb 32 (br_bytebits (q_br q))) as [b|b] eqn:Enb; [|exact I].
  pose proof (proj2 (proj2 (inf_nb_bud _ _ _ Enb)) Hh) as Hb0.
  destruct (negb _); [g_bad|].
  cbv zeta. destruct (Z.eqb (n_flush c) Z_TREES); [exact I|].
  apply gate_COPY_.
  - bsimp. exact Hb0.
  - bsimp. exact Hl.
  - bsimp. apply land_nonneg_r. lia.
  - unfold gate_ok, gkb. bsimp. lia.
Qed.

Lemma gate_TYPEDO : forall c q, gate_ok q -> gate_res (inf_TYPEDO c q).
Proof.
  intros c q Hg. unfold inf_TYPEDO. cbv zeta.
  destruct (negb (Z.eqb (h_last (s_hdr (q_st q))) 0)).
  - pose proof (land_nonneg_r (br_bits (q_br q)) 7 ltac:(lia)) as H7. g_leaf.
  - destruct (inf_nb 3 (q_br q)) as [b|b] eqn:Enb; [|exact I].
    nb_facts Enb.
    destruct (Z.eqb (br_bits_of 2 (br_dropbits 1 b)) 0); [g_leaf|].
    destruct (Z.eqb (br_bits_of 2 (br_dropbits 1 b)) 1).
    { destruct (Z.eqb (n_flush c) Z_TREES); [exact I | g_leaf]. }
    destruct (Z.eqb (br_bits_of 2 (br_dropbits 1 b)) 2); [g_leaf | g_bad].
Qed.

Lemma gate_TYPE : forall c q, gate_ok q -> gate_res (inf_TYPE c q).
Proof.
  intros c q Hg. unfold inf_TYPE.
  destruct (_ || _); [exact I | apply gate_TYPEDO; exact Hg].
Qed.

Lemma gate_DICT : forall c q, gate_ok q -> gate_res (inf_DICT c q).
Proof.
  intros c q Hg. unfold inf_DICT.
  destruct (Z.eqb _ 0); [exact I|].
  apply gate_TYPE. exact Hg.
Qed.

Lemma gate_DICTID : forall c q, gate_res (inf_DICTID c q).
Proof.
  intros c q. unfold inf_DICTID.
  destruct (inf_nb 32 (q_br q)) as [b|b]; [|exact I].
  apply gate_DICT. unfold gate_ok, gkb. bsimp. lia.
Qed.

(** The gzip header chain FLAGS .. HCRC: every exit into TYPE has an empty accumulator. *)
Definition b0_res (r : InfStep) : Prop :=
  match r with
  | InfCont q' => q_mode q' <> M_BAD -> br_bits (q_br q') = 0
  | _ => True
  end.

Lemma b0_gate : forall r, b0_res r -> gate_res r.
Proof.
  intros [q'|q'|q' r0|m|] H; try exact I.
  cbn [b0_res gate_res] in *. intros Hn. left. left. rewrite (H Hn). lia.
Qed.

Ltac b0_bad := cbn [b0_res]; let Hn := fresh "Hn" in intros Hn; exfalso; apply Hn; reflexivity.

Lemma b0_HCRC : forall q, br_bits (q_br q) = 0 -> b0_res (inf_HCRC q).
Proof.
  intros q H0. unfold inf_HCRC. cbv zeta.
  destruct (negb (Z.eqb (Z.land (h_flags (s_hdr (q_st q))) 512) 0)).
  - destruct (inf_nb 16 (q_br q)) as [b|b]; [|exact I].
    destruct (_ && _); [b0_bad|]. cbn [b0_res]. intros _. reflexivity.
  - cbn [b0_res]. intros _. exact H0.
Qed.

Lemma b0_COMMENT : forall q, br_bits (q_br q) = 0 -> b0_res (inf_COMMENT q).
Proof.
  intros q H0. unfold inf_COMMENT. cbv zeta.
  destruct (negb (Z.eqb (Z.land (h_flags (s_hdr (q_st q))) 4096) 0)).
  - destruct (Z.eqb (br_have (q_br q)) 0); [exact I|].
    destruct (gz_strz _ _ _ _ _) as [[copy len]|]; [|exact I].
    destruct (negb (Z.eqb len 0)); [exact I|].
    apply b0_HCRC. exact H0.
  - apply b0_HCRC. exact H0.
Qed.

Lemma b0_NAME : forall q, br_bits (q_br q) = 0 -> b0_res (inf_NAME q).
Proof.
  intros q H0. unfold inf_NAME. cbv zeta.
  destruct (negb (Z.eqb (Z.land (h_flags (s_hdr (q_st q))) 2048) 0)).
  - destruct (Z.eqb (br_have (q_br q)) 0); [exact I|].
    destruct (gz_strz _ _ _ _ _) as [[copy len]|]; [|exact I].
    destruct (negb (Z.eqb len 0)); [exact I|].
    apply b0_COMMENT. exact H0.
  - apply b0_COMMENT. exact H0.
Qed.

Lemma b0_EXTRA : forall q, br_bits (q_br q) = 0 -> b0_res (inf_EXTRA q).
Proof.
  intros q H0. unfold inf_EXTRA. cbv zeta.
  destruct (negb (Z.eqb (Z.land (h_flags (s_hdr (q_st q))) 1024) 0)).
  - match goal with |- context [if negb (Z.eqb ?cp 0) then qset_br _ _ else q] =>
      destruct (negb (Z.eqb cp 0)) end.
    + match goal with |- b0_res (if negb (Z.eqb ?x 0) then _ else _) => destruct (negb (Z.eqb x 0)) end;
        [exact I|].
      apply b0_NAME. exact H0.
    + match goal with |- b0_res (if negb (Z.eqb ?x 0) then _ else _) => destruct (negb (Z.eqb x 0)) end;
        [exact I|].
      apply b0_NAME. exact H0.
  - apply b0_NAME. exact H0.
Qed.

Lemma b0_EXLEN : forall q, br_bits (q_br q) = 0 -> b0_res (inf_EXLEN q).
Proof.
  intros q H0. unfold inf_EXLEN. cbv zeta.
  destruct (negb (Z.eqb (Z.land (h_flags (s_hdr (q_st q))) 1024) 0)).
  - destruct (inf_nb 16 (q_br q)) as [b|b]; [|exact I].
    apply b0_EXTRA. reflexivity.
  - apply b0_EXTRA. exact H0.
Qed.

Lemma b0_OS : forall q, b0_res (inf_OS q).
Proof.
  intros q. unfold inf_OS. cbv zeta.
  destruct (inf_nb 16 (q_br q)) as [b|b]; [|exact I].
  apply b0_EXLEN. reflexivity.
Qed.

Lemma b0_TIME : forall q, b0_res (inf_TIME q).
Proof.
  intros q. unfold inf_TIME. cbv zeta.
  destruct (inf_nb 32 (q_br q)) as [b|b]; [|exact I].
  apply b0_OS.
Qed.

Lemma b0_FLAGS : forall q, b0_res (inf_FLAGS q).
Proof.
  intros q. unfold inf_FLAGS. cbv zeta.
  destruct (inf_nb 16 (q_br q)) as [b|b]; [|exact I].
  destruct (negb (Z.eqb (Z.land _ 255) Z_DEFLATED)); [b0_bad|].
  destruct (negb (Z.eqb (Z.land _ 57344) 0)); [b0_bad|].
  apply b0_TIME.
Qed.

Lemma gate_FLAGS : forall q, gate_res (inf_FLAGS q).
Proof. intros q. apply b0_gate, b0_FLAGS. Qed.

Lemma gate_HEAD : forall c q, gate_ok q -> gate_res (inf_HEAD c q).
Proof.
  intros c q Hg. unfold inf_HEAD. cbv zeta.
  destruct (Z.eqb (h_wrap (s_hdr (q_st q))) 0); [apply gate_TYPEDO; exact Hg|].
  destruct (inf_nb 16 (q_br q)) as [b|b]; [|exact I].
  destruct (_ && _); [g_leaf|].
  destruct (_ || _); [g_bad|].
  destruct (negb _); [g_bad|].
  destruct (_ || _); [g_bad|].
  g_leaf.
Qed.

Lemma gate_LENGTH : forall q, gate_res (inf_LENGTH q).
Proof.
  intros q. unfold inf_LENGTH. cbv zeta.
  destruct (_ && _); [|exact I].
  destruct (inf_nb 32 (q_br q)) as [b|b]; [|exact I].
  destruct (_ && _); [g_bad | exact I].
Qed.

Lemma gate_CHECK : forall q, gate_res (inf_CHECK q).
Proof.
  intros q. unfold inf_CHECK. cbv zeta.
  destruct (Z.eqb (h_wrap (s_hdr (q_st q))) 0); [apply gate_LENGTH|].
  destruct (inf_nb 32 (q_br q)) as [b|b]; [|exact I].
  destruct (_ && _); [g_bad | apply gate_LENGTH].
Qed.

(* ------------------------------------------------------------------------- *)
(* 6.  CODELENS does not read the incoming distcode                          *)
(* ------------------------------------------------------------------------- *)

Ltac rsimp :=
  cbv beta iota zeta delta
      [q_st q_z q_br q_ob q_in q_out q_ret qset_st qset_z qset_br qset_ob qset_in qset_out qset_ret
       set_distcode set_lencode set_lenbits set_distbits set_next set_codes set_lens set_have
       s_hdr s_win s_cur s_tab s_bld s_hold s_bits
       t_lencode t_distcode t_lenbits t_distbits t_next t_codes t_sane
       b_ncode b_nlen b_ndist b_have b_lens b_work].

(** zlib 1.4's LENLENS stores distcode with lencode; RT 1.3.1's does not.  From a state whose distcode was replaced,
    CODELENS gives the same result, except that a BAD result or a leave (input exhausted inside the loop, [q_ret]
    untouched) may differ in the state it carries. *)
Lemma codelens_dist_irrel : forall c q d,
  inf_CODELENS c (qset_st q (set_distcode (q_st q) d)) = inf_CODELENS c q
  \/ (exists a b, inf_CODELENS c (qset_st q (set_distcode (q_st q) d)) = InfCont a
                  /\ inf_CODELENS c q = InfCont b /\ q_mode a = M_BAD /\ q_mode b = M_BAD)
  \/ (exists a b, inf_CODELENS c (qset_st q (set_distcode (q_st q) d)) = InfLeave a
                  /\ inf_CODELENS c q = InfLeave b /\ q_ret a = q_ret q /\ q_ret b = q_ret q).
Proof.
  intros c q d.
  destruct q as [st z br ob qi qo qr]. destruct st as [hdr win cur tab bld hold bits].
  destruct tab as [lc dc lb db nx cds sane].
  unfold inf_CODELENS, inf_table, tbl_of. rsimp.
  match goal with |- context [cl_loop ?n ?t ?nb ?tot ?s0] =>
    destruct (cl_loop n t nb tot s0) as [[s|s|s m|s|]|] end; cbv beta iota.
  - left. reflexivity.
  - (* the loop is done *)
    destruct (Z.eqb (cl_lens s 256) 0).
    { right. left. eexists. eexists. split; [reflexivity|]. split; [reflexivity|]. split; reflexivity. }
    match goal with |- context [it_model CT_LENS ?l ?n ?r ?t0] =>
      destruct (it_model CT_LENS l n r t0) as [o|] end; cbv beta iota; [|left; reflexivity].
    destruct (negb (Z.eqb (o_ret o) 0)).
    { right. left. eexists. eexists. split; [reflexivity|]. split; [reflexivity|]. split; reflexivity. }
    rsimp.
    match goal with |- context [it_model CT_DISTS ?l ?n ?r ?t0] =>
      destruct (it_model CT_DISTS l n r t0) as [o2|] end; cbv beta iota; left; reflexivity.
  - right. left. eexists. eexists. split; [reflexivity|]. split; [reflexivity|]. split; reflexivity.
  - right. right. eexists. eexists. split; [reflexivity|]. split; [reflexivity|]. split; reflexivity.
  - left. reflexivity.
  - left. reflexivity.
Qed.
