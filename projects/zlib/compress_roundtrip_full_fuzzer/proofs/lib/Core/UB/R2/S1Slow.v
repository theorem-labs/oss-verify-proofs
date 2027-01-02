(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of             (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.S1Slow — the slow machine's symbol decode under the bit-stream relation (            ,           ; S1 of Z1)

    [SDEC p R T K]: the shape arm_LEN and arm_DIST share — DECODE1 at the root, DECODE2 behind a link (tested by
    [T]), then the drop of the leaf's bits, then [K leaf].  [SDEC_ok]: it reads the leaf the fast lookup reads
    ([fdec]), leaves the slow side related to the fast state after the same drops, and ends below 8 bits unless it
    pulled nothing (then it consumed exactly [cons_at],        's lcons for the length table). *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZSem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZMore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.S1Fast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.S1Bits.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.S1Fwd.
Local Open Scope Z_scope.

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
(* [lia] need not look for quotients in this file. *)
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma abind_ARun : forall {A B} (m : AM A) (k : A -> AM B) w a w1, m w = ARun a w1 -> abind m k w = k a w1.
Proof. intros A B m k w a w1 E. unfold abind. rewrite E. reflexivity. Qed.

Lemma abind_aret : forall {A B} (a : A) (k : A -> AM B) w, abind (aret a) k w = k a w.
Proof. reflexivity. Qed.

Lemma add_back_eq : forall v w,
  add_back ivar_slow v w = ARun tt (wset_s w (iset_back (w_s w) (swrap32 (is_back (w_s w) + v)))).
Proof. reflexivity. Qed.

Lemma set_back_eq : forall v w, set_back ivar_slow v w = ARun tt (wset_s w (iset_back (w_s w) v)).
Proof. reflexivity. Qed.

(** The code length the slow DECODE reads from hold [h] (zero-padded):        's lcons / dcons, for any table. *)
Definition cons_at (s : inflate_state) (p : codeptr) (R h : Z) : Z :=
  let e := code_at s p (Z.land h (Z.ones R)) in
  if (1 <=? code_op e) && (code_op e <=? 15)
  then code_bits e + code_bits (code_at s p (code_val e + Z.land (Z.shiftr h (code_bits e)) (zmask (code_op e))))
  else code_bits e.

Lemma s1_lcons_cons : forall s h, s1_lcons s h = cons_at s (is_lencode s) (is_lenbits s) h.
Proof. reflexivity. Qed.

Definition LINKB (p : codeptr) (l : Z) : AM Z :=
  abind (DECODE2 p l) (fun here => abind (DROPBITS (code_bits l)) (fun _ =>
    abind (add_back ivar_slow (code_bits l)) (fun _ => aret here))).

Definition TAIL (K : Z -> AM unit) (here : Z) : AM unit :=
  abind (DROPBITS (code_bits here)) (fun _ => abind (add_back ivar_slow (code_bits here)) (fun _ => K here)).

Definition SDEC (p : codeptr) (R : Z) (T : Z -> bool) (K : Z -> AM unit) : AM unit :=
  abind (DECODE1 p R) (fun here => abind (if T here then LINKB p here else aret here) (TAIL K)).

Definition back_drop (c : Z) (w : iw) : iw :=
  wset_s (wset_r w (drop_regs c (w_r w))) (iset_back (w_s w) (swrap32 (is_back (w_s w) + c))).

Lemma TAIL_eq : forall K e w, TAIL K e w = K e (back_drop (code_bits e) w).
Proof. reflexivity. Qed.

Lemma LINKB_eq : forall p l w sub w2, DECODE2 p l w = ARun sub w2 -> LINKB p l w = ARun sub (back_drop (code_bits l) w2).
Proof. intros p l w sub w2 E. unfold LINKB. rewrite (abind_ARun _ _ _ _ _ E). reflexivity. Qed.

(** The fast decode's leaf and the fast state after the leaf's drop. *)
Definition dec_e (s : inflate_state) (p : codeptr) (R : Z) (f : ffs) : Z := fst (fdec s p R f).
Definition dec_g (s : inflate_state) (p : codeptr) (R : Z) (f : ffs) : ffs :=
  fdrop (snd (fdec s p R f)) (code_bits (dec_e s p R f)).

Lemma back_drop_c : forall c w, w_c (back_drop c w) = w_c w.
Proof. reflexivity. Qed.
Lemma back_drop_s : forall c w, w_s (back_drop c w) = iset_back (w_s w) (swrap32 (is_back (w_s w) + c)).
Proof. reflexivity. Qed.
Lemma back_drop_r : forall c w, w_r (back_drop c w) = drop_regs c (w_r w).
Proof. reflexivity. Qed.

Lemma drop_regs_same : forall c r, 0 <= c <= ir_bits r -> ir_bits r < 2 ^ 32 ->
  RegsSame r (drop_regs c r) /\ ir_bits (drop_regs c r) = ir_bits r - c /\ ir_next (drop_regs c r) = ir_next r
  /\ ir_have (drop_regs c r) = ir_have r.
Proof.
  intros c r H H32. unfold drop_regs, RegsSame; cbn [irset_bits irset_hold ir_put ir_left ir_in ir_out ir_ret ir_next
                                                    ir_bits ir_have].
  rewrite ?wrap32_id by lia. lia.
Qed.

Lemma Avail_drop : forall lim c r, Avail lim r -> Avail lim (drop_regs c r).
Proof. intros lim c r H. exact H. Qed.

Lemma land_ones_mod : forall h n, 0 <= n -> Z.land h (Z.ones n) = h mod 2 ^ n.
Proof. intros h n H. apply Z.land_ones. exact H. Qed.

Lemma sub_idx_eq : forall h c o, 0 <= c -> 0 <= o -> c + o <= 32 ->
  Z.shiftr (BITSv h (c + o)) c = (h / 2 ^ c) mod 2 ^ o
  /\ Z.land (Z.shiftr h c) (zmask o) = (h / 2 ^ c) mod 2 ^ o.
Proof.
  intros h c o Hc Ho H. split.
  - rewrite BITSv_mod by lia. rewrite Z.shiftr_div_pow2 by lia. apply mod_div_pow2; lia.
  - rewrite land_zmask by lia. rewrite Z.shiftr_div_pow2 by lia. reflexivity.
Qed.

Lemma SDEC_ok : forall p R lens T K f1 lim w,
  TabOK (w_s w) p R lens ->
  (forall i, 0 <= i < 2 ^ R -> T (code_at (w_s w) p i) = true <-> is_link (code_op (code_at (w_s w) p i))) ->
  BS (ic_input (w_c w)) f1 (w_r w) -> 15 <= f_bits f1 -> f_bits f1 < 64 ->
  Avail lim (w_r w) -> f_in f1 <= lim -> lim < rt_bud ->
  Bytes (ic_input (w_c w)) (ir_next (w_r w)) (f_in f1) ->
  exists w', SDEC p R T K w = K (dec_e (w_s w) p R f1) w'
    /\ w_c w' = w_c w /\ (exists b, w_s w' = iset_back (w_s w) b)
    /\ BS (ic_input (w_c w)) (dec_g (w_s w) p R f1) (w_r w') /\ RegsSame (w_r w) (w_r w') /\ Avail lim (w_r w')
    /\ leaf_ok_e lens (dec_e (w_s w) p R f1)
    /\ f_bits f1 - 15 <= f_bits (dec_g (w_s w) p R f1)
    /\ (ir_bits (w_r w') < 8
        \/ (cons_at (w_s w) p R (ir_hold (w_r w)) <= ir_bits (w_r w)
            /\ ir_bits (w_r w') = ir_bits (w_r w) - cons_at (w_s w) p R (ir_hold (w_r w)))).
Proof.
  intros p R lens T K f1 lim w Htab HT Hbs H15 H64 Hav Hl H32 Hby.
  pose proof Htab as (Hr & Hrep & Hent).
  pose proof (bs_bits_nonneg _ _ _ Hbs) as B0. pose proof (bs_clean _ _ _ Hbs) as Cl0.
  pose proof (bs_bits _ _ _ Hbs) as Bi0.
  assert (Ri0 : 0 <= f_hold f1 mod 2 ^ R < 2 ^ R) by (apply Z.mod_pos_bound; apply pow2_pos; lia).
  destruct (DEC 8 p (fun hold => BITSv hold R) code_bits 0 0 R R f1 lim w) as (w1 & E1 & S1 & C1 & Bs1 & Nd1 & Rs1 & Av1 & D1).
  { intros h Hh. rewrite BITSv_mod by lia. rewrite Z.pow_0_r, Z.div_1_r. lia. }
  { intros e. lia. }
  { lia. }
  { lia. }
  { exact Hrep. }
  { intros j Hj. rewrite Z.add_0_l. destruct (Hent j Hj) as [[_ C]|(_ & C & _)]; lia. }
  { exact Hbs. }
  { lia. }
  { lia. }
  { exact H64. }
  { exact Hav. }
  { exact Hl. }
  { exact H32. }
  { exact Hby. }
  { cbn [Z.of_nat Pos.of_succ_nat]. lia. }
  replace (0 + (f_hold f1 / 2 ^ 0) mod 2 ^ R) with (f_hold f1 mod 2 ^ R) in E1, Nd1, D1
    by (rewrite Z.pow_0_r, Z.div_1_r; lia).
  set (e0 := code_at (w_s w) p (f_hold f1 mod 2 ^ R)) in *.
  assert (E1' : DECODE1 p R w = ARun e0 w1) by exact E1.
  unfold SDEC. rewrite (abind_ARun _ _ _ _ _ E1'). cbv beta.
  pose proof (code_bits_range e0) as Cr0.
  destruct (Hent _ Ri0) as [[Lf Cb] | (Lk & Cb & Ro & Rsub & Sub)];
    [change (code_at (w_s w) p (f_hold f1 mod 2 ^ R)) with e0 in Lf, Cb
    |change (code_at (w_s w) p (f_hold f1 mod 2 ^ R)) with e0 in Lk, Cb, Ro, Rsub, Sub].
  - (* a root leaf *)
    assert (NL : ~ is_link (code_op e0)).
    { unfold is_link. intros C. destruct Lf as [[Lf|[_ L]] _].
      - destruct lens; cbv beta iota in Lf; [destruct Lf as [L|L]|]; lia.
      - destruct (link_bits _ C) as (_ & B64 & _). contradiction. }
    assert (Tf : T e0 = false) by (destruct (T e0) eqn:ET; [apply (HT _ Ri0) in ET; contradiction | reflexivity]).
    rewrite Tf, abind_aret, TAIL_eq.
    assert (Fd : fdec (w_s w) p R f1 = (e0, f1)) by (apply fdec_leaf; exact NL).
    unfold dec_g, dec_e. rewrite Fd. cbn [fst snd].
    assert (Bb1 : ir_bits (w_r w1) < 2 ^ 32) by (pose proof (bs_bits _ _ _ Bs1); pose proof (bs_ahead _ _ _ Bs1); lia).
    destruct (drop_regs_same (code_bits e0) (w_r w1) ltac:(lia) Bb1) as (Rd & Bd & Nxd & Hvd).
    exists (back_drop (code_bits e0) w1). split; [reflexivity|].
    rewrite back_drop_c, back_drop_s, back_drop_r.
    split; [exact C1|]. split; [exists (swrap32 (is_back (w_s w1) + code_bits e0)); rewrite S1; reflexivity|].
    split; [rewrite <- C1; apply BS_drop; [rewrite C1; exact Bs1 | lia | lia]|].
    split; [exact (RegsSame_trans _ _ _ Rs1 Rd)|]. split; [exact (Avail_drop _ _ _ Av1)|].
    split; [exact Lf|]. split; [unfold fdrop; cbn [fset_bits fset_hold f_bits]; rewrite ?wrap32_id by lia; lia|].
    destruct D1 as [[W1 Es]|Lt].
    + subst w1. right. unfold cons_at. rewrite land_ones_mod by lia.
      rewrite BITSv_mod in Es by lia. rewrite Es. fold e0.
      replace ((1 <=? code_op e0) && (code_op e0 <=? 15)) with false
        by (symmetry; apply andb_false_iff; unfold is_link in NL;
            destruct (Z_le_dec 1 (code_op e0)); [right; apply Z.leb_gt; lia | left; apply Z.leb_gt; lia]).
      lia.
    + left. lia.
  - (* a root link *)
    assert (Tt : T e0 = true) by (apply (HT _ Ri0); exact Lk).
    rewrite Tt.
    unfold is_link in Lk.
    destruct (DEC 8 p (fun hold => code_val e0 + Z.shiftr (BITSv hold (code_bits e0 + code_op e0)) (code_bits e0))
                 (fun here => wrap32 (code_bits e0 + code_bits here)) (code_val e0) (code_bits e0) (code_op e0)
                 (15 - R) f1 lim w1) as (w2 & E2 & S2 & C2 & Bs2 & Nd2 & Rs2 & Av2 & D2).
    { intros h Hh. f_equal. apply (sub_idx_eq h (code_bits e0) (code_op e0)); lia. }
    { intros e. pose proof (code_bits_range e). rewrite ?wrap32_id by lia. reflexivity. }
    { lia. }
    { lia. }
    { rewrite S1. exact Rsub. }
    { intros j Hj. rewrite S1. destruct (Sub j Hj) as [_ C]. lia. }
    { rewrite C1. exact Bs1. }
    { lia. }
    { lia. }
    { exact H64. }
    { exact Av1. }
    { exact Hl. }
    { exact H32. }
    { rewrite C1. apply (Bytes_sub _ _ _ _ _ Hby); [destruct Rs1 as (_ & _ & _ & _ & _ & Mn); lia | lia]. }
    { cbn [Z.of_nat Pos.of_succ_nat]. lia. }
    rewrite S1, C1 in *.
    set (sub := code_at (w_s w) p (code_val e0 + (f_hold f1 / 2 ^ code_bits e0) mod 2 ^ code_op e0)) in *.
    assert (E2' : DECODE2 p e0 w1 = ARun sub w2) by exact E2.
    rewrite (abind_ARun _ _ _ _ _ (LINKB_eq _ _ _ _ _ E2')), TAIL_eq.
    assert (Fd : fdec (w_s w) p R f1 = (sub, fdrop f1 (code_bits e0))) by (apply fdec_link; fold e0; unfold is_link; lia).
    unfold dec_g, dec_e. rewrite Fd. cbn [fst snd].
    pose proof (code_bits_range sub) as Crs.
    assert (Rj : 0 <= (f_hold f1 / 2 ^ code_bits e0) mod 2 ^ code_op e0 < 2 ^ code_op e0)
      by (apply Z.mod_pos_bound; apply pow2_pos; lia).
    destruct (Sub _ Rj) as [Lfs Cbs]. fold sub in Lfs, Cbs.
    assert (Bb2 : ir_bits (w_r w2) < 2 ^ 32) by (pose proof (bs_bits _ _ _ Bs2); pose proof (bs_ahead _ _ _ Bs2); lia).
    destruct (drop_regs_same (code_bits e0) (w_r w2) ltac:(lia) Bb2) as (Rd2 & Bd2 & Nxd2 & Hvd2).
    set (w3 := back_drop (code_bits e0) w2).
    assert (Bb3 : ir_bits (w_r w3) < 2 ^ 32) by (unfold w3; rewrite back_drop_r; lia).
    assert (Bt3 : ir_bits (w_r w3) = ir_bits (w_r w2) - code_bits e0) by (unfold w3; rewrite back_drop_r; exact Bd2).
    destruct (drop_regs_same (code_bits sub) (w_r w3) ltac:(lia) Bb3) as (Rd3 & Bd3 & Nxd3 & Hvd3).
    exists (back_drop (code_bits sub) w3). split; [reflexivity|].
    rewrite back_drop_c, back_drop_s, back_drop_r.
    assert (Cw3 : w_c w3 = w_c w) by (unfold w3; rewrite back_drop_c; exact C2).
    assert (Sw3 : w_s w3 = iset_back (w_s w) (swrap32 (is_back (w_s w2) + code_bits e0)))
      by (unfold w3; rewrite back_drop_s, S2; reflexivity).
    assert (Rw3 : w_r w3 = drop_regs (code_bits e0) (w_r w2)) by (unfold w3; apply back_drop_r).
    split; [exact Cw3|].
    split; [exists (swrap32 (is_back (w_s w3) + code_bits sub)); rewrite Sw3; reflexivity|].
    split.
    { apply BS_drop; [| lia | unfold fdrop; cbn [fset_bits f_bits]; rewrite ?wrap32_id by lia; lia].
      rewrite Rw3. apply BS_drop; [exact Bs2 | lia | lia]. }
    split; [rewrite Rw3 in Rd3; exact (RegsSame_trans _ _ _ Rs1 (RegsSame_trans _ _ _ Rs2 (RegsSame_trans _ _ _ Rd2 Rd3)))|].
    split; [rewrite Rw3; exact (Avail_drop _ _ _ (Avail_drop _ _ _ Av2))|].
    split; [exact Lfs|].
    split; [unfold fdrop; cbn [fset_bits fset_hold f_bits]; rewrite ?(wrap32_id (f_bits f1 - code_bits e0)) by lia; rewrite ?wrap32_id by lia; lia|].
    rewrite Bd3, Bt3.
    destruct D2 as [[W2 Es2]|Lt2]; [|left; lia].
    subst w2. destruct D1 as [[W1 Es1]|Lt1]; [|left; lia].
    subst w1. right. unfold cons_at. rewrite land_ones_mod by lia.
    rewrite BITSv_mod in Es1 by lia. rewrite Es1. fold e0.
    replace ((1 <=? code_op e0) && (code_op e0 <=? 15)) with true
      by (symmetry; apply andb_true_iff; split; apply Z.leb_le; lia).
    destruct (sub_idx_eq (ir_hold (w_r w)) (code_bits e0) (code_op e0) ltac:(lia) ltac:(lia) ltac:(lia)) as [I1 I2].
    rewrite I1 in Es2. rewrite I2, Es2. fold sub. lia.
Qed.

End RtBudS.
