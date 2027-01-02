(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                           (round B of the 1.4 top, TrArms route P,           s3): rt14 REPLACE; the proof meets
   the 1.4 HEAD arm of rt14 spec/zmodel/InflateArms (the window-size check before the wbits store).  Edits marked [14]. *)
(*                    (HNE-2, both builds; image-free; pc-inflate        item 1): InflateLxsFrame's LXN through the
   loop at the variants WITHOUT iv_16, gzio's ivar_ref among them (pc-inflate               (b)). Only HEAD reads
   iv_16 (InflateArms.arm_HEAD's zlib branch); every other arm lemma of InflateLxsFrame is generic in iv. At
   iv_16 = false the zlib branch stores wbits = len (if wbits was 0) BEFORE the size check; len = BITS(4) + 8 is
   8..23, so LXN's wbits clause holds on the BAD exit too. [head_lx_ref] is InflateLxsFrame.head_lx with that branch
   redone; [kp_dispatch_lx_ref] / [inf_loop_lxn_ref] are kp_dispatch_lx / inf_loop_lxn word for word over it. NEW. *)
From Stdlib Require Import ZArith Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.InflateFast
  ubsan_halts.ZlibSpec.zmodel.InflateArms ubsan_halts.ZlibSpec.zmodel.Inflate ubsan_halts.ZlibSpec.zmodel.HarnessFacts
  Core.ZlibSpec.zmodel.InflatePHead Core.ZlibSpec.zmodel.InflateCall Core.ZlibSpec.zmodel.InflateWbFrame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZlibSpec.zmodel.InflateHmBridge
  ubsan_halts.ZlibSpec.zmodel.InflateGarbBase.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZlibSpec.zmodel.InflateLxsFrame.
Local Open Scope Z_scope.

Lemma head_lx_ref : forall iv, iv_16 iv = false ->
  hp (fun s => LXN s /\ is_mode s = HEAD) LXN (arm_HEAD iv).
Proof.
  intros iv H16. unfold arm_HEAD.
  set (PH0 := fun s : inflate_state => LXN s /\ is_mode s = HEAD).
  assert (GB : forall msg Pre, (forall s, Pre s -> LXN s) -> hp Pre LXN (go_bad msg)).
  { intros msg Pre PL. unfold go_bad, set_msg, set_mode. apply (hp_bind Pre Pre LXN).
    - apply hp_kp; [apply kp_uc| intros s H; exact H].
    - intros _. apply hp_us. intros s Hs. pose proof (PL s Hs) as (Hw & Hb & Hf & Hd & HF). unfold LXN. cbl.
      refine (conj Hw (conj _ (conj _ (conj Hd _)))).
      + destruct Hb as [(H0 & _)|H]; [left; split; [exact H0| right; left; reflexivity]| right; exact H].
      + destruct Hf as [H|[(H0 & _)|H]]; [left; exact H| right; left; split; [exact H0| right; left; reflexivity]| right; right; exact H].
      + intros X. exfalso. mconst. lia.
    - exact PL. }
  apply hp_gs. intros s0 [L0 M0].
  apply hp_ifd; intros Ew.
  - (* raw: TYPEDO *)
    unfold set_mode. apply hp_us.
    intros t [[(Hw & Hb & Hf & Hd & HF) _] ->]. apply Z.eqb_eq in Ew. unfold LXN. cbl.
    assert (W8 : 8 <= is_wbits s0) by (destruct Hw as [[[X|X]|(_ & X)]|[X|[X|[X|X]]]]; first [rewrite Ew in X; discriminate X | exact X]).
    refine (conj Hw (conj (or_intror _) (conj _ (conj Hd _)))).
    + destruct Hb as [(H0 & _)|H]; [lia| exact H].
    + destruct Hf as [H|[(H0 & _)|H]]; [left; exact H| right; right; left; split; [exact H0| exact Ew]| right; right; exact H].
    + intros X. exfalso. mconst. lia.
  - apply Z.eqb_neq in Ew.
    set (P1 := fun t : inflate_state => LXN t /\ is_mode t = HEAD /\ t = s0).
    apply (hp_bind _ P1 LXN); [apply hp_kp; [apply kp_NEEDBITS_k| intros t [[H1 H2] H3]; split; [exact H1| split; [exact H2| exact H3]]]| |
                                intros t (H & _); exact H].
    intros _. unfold HOLD. apply hp_gr. intros r.
    apply hp_ifd; intros Eg.
    + (* gzip: wbits 15 if 0, the check, CRC2, INITBITS, FLAGS *)
      apply Bool.andb_true_iff in Eg as [Eg _]. apply Bool.negb_true_iff, Z.eqb_neq in Eg.
      assert (GZ : is_wrap s0 = 2 \/ is_wrap s0 = 3 \/ is_wrap s0 = 6 \/ is_wrap s0 = 7).
      { destruct L0 as (Hw & _). clear - Hw Eg.
        destruct Hw as [[[X|X]|(X & _)]|X]; [rewrite X in Eg; exfalso; apply Eg; reflexivity
                                         | rewrite X in Eg; exfalso; apply Eg; reflexivity
                                         | rewrite X in Eg; exfalso; apply Eg; reflexivity| exact X]. }
      set (P2 := fun t : inflate_state => LXN t /\ is_mode t = HEAD /\ is_wrap t = is_wrap s0 /\ 8 <= is_wbits t <= 23).
      apply (hp_bind _ P2 LXN); [| | intros t (H & _); exact H].
      * apply hp_ifd; intros E0.
        -- apply hp_us. intros t (Lt & Mt & ->). apply Z.eqb_eq in E0.
           destruct Lt as (Hw & Hb & Hf & Hd & HF). unfold P2, LXN. cbl.
           refine (conj (conj _ (conj (or_intror _) (conj Hf (conj Hd HF)))) (conj Mt (conj eq_refl _))).
           ++ destruct Hw as [[X|(X & _)]|X]; [left; left; exact X| left; right; split; [exact X| lia]| right; exact X].
           ++ lia.
           ++ lia.
        -- apply hp_kp; [apply kp_ret|]. intros t (Lt & Mt & ->). apply Z.eqb_neq in E0. unfold P2.
           refine (conj Lt (conj Mt (conj eq_refl _))). destruct Lt as (_ & Hb & _). destruct Hb as [(H0 & _)|H]; [lia| exact H].
      * intros _. apply (hp_bind _ P2 LXN); [apply hp_us; intros t Ht; exact Ht| |
                                            intros t (H & _); exact H].
        intros _. unfold CRC2. apply (hp_bind _ P2 LXN); [apply hp_us; intros t Ht; exact Ht| |
                                                         intros t (H & _); exact H].
        intros _. unfold INITBITS. apply (hp_bind _ P2 LXN); [apply hp_kp; [apply kp_ur| intros t Ht; exact Ht]| |
                                                             intros t (H & _); exact H].
        intros _. unfold set_mode. apply hp_us.
        intros t ((Hw & Hb & Hf & Hd & HF) & Mt & Wt & Bt). unfold LXN. cbl. rewrite Wt in *.
        refine (conj Hw (conj (or_intror Bt) (conj _ (conj Hd (fun _ => GZ))))).
        right; right; right. split; [exact GZ|].
        destruct Hf as [X|[(X & _)|[(X & Y)|(_ & X)]]]; [rewrite X; lia | rewrite X; lia | exfalso; rewrite Y in GZ; lia | exact X].
    + (* zlib at iv_16 = false: two header checks, wbits = len if 0, THEN the size check, flags 0, DICTID / TYPE *)
      assert (KP1 : forall t, P1 t -> LXN t) by (intros t (H & _); exact H).
      unfold BITS. apply hp_gr. intros r1.
      apply hp_ifd; intros Eb1; [apply GB; exact KP1|].
      apply hp_gr. intros r2.
      apply hp_ifd; intros Eb2; [apply GB; exact KP1|].
      unfold DROPBITS. apply (hp_bind _ P1 LXN); [apply hp_kp; [apply kp_ur| intros t Ht; exact Ht]| | exact KP1].
      intros _. apply hp_gr. intros r3. cbv zeta. rewrite H16.
      (* [14]                           (route P): zlib 1.4 checks the window size first and stores wbits := len
         only after it at every variant, so this branch is InflateLxsFrame.head_lx's iv_16 branch word for word *)
      apply hp_gs. intros s1 P1s1.
      pose proof (InflateGarbBase.BITSv_bound (ir_hold r3) 4 ltac:(lia)) as B4. change (2 ^ 4) with 16 in B4.
      set (len := BITSv (ir_hold r3) 4 + 8) in *.
      assert (KS : forall t, (P1 t /\ t = s1) -> LXN t) by (intros t ((H & _) & _); exact H).
      apply hp_ifd; intros Eb3; [apply GB; exact KS|].
      apply Bool.orb_false_iff in Eb3 as [Eb3 Eb4]. apply Z.ltb_ge in Eb3.
      set (P3 := fun t : inflate_state => LXN t /\ is_mode t = HEAD /\ 8 <= is_wbits t <= 23).
      assert (K3 : forall t, P3 t -> LXN t) by (intros t (H & _); exact H).
      apply (hp_bind _ P3 LXN); [| | exact K3].
      { apply hp_ifd; intros E0.
        - apply hp_us. intros t ((Lt & Mt & Et) & ->). apply Z.eqb_eq in E0.
          destruct Lt as (Hw & Hb & Hf & Hd & HF). unfold P3, LXN. cbl.
          refine (conj (conj _ (conj (or_intror _) (conj Hf (conj Hd HF)))) (conj Mt _)); [| lia| lia].
          destruct Hw as [[X|(X & _)]|X]; [left; left; exact X| left; right; split; [exact X| lia]| right; exact X].
        - apply hp_kp; [apply kp_ret|]. intros t ((Lt & Mt & _) & ->). apply Z.eqb_neq in E0. unfold P3.
          refine (conj Lt (conj Mt _)). destruct Lt as (_ & Hb & _). destruct Hb as [(H0 & _)|H]; [lia| exact H]. }
      intros _. unfold aux.
      apply (hp_bind _ P3 LXN); [apply hp_ifd; intros _; [apply hp_us; intros t Ht; exact Ht| apply hp_kp; [apply kp_ret| intros t Ht; exact Ht]]| | exact K3].
      intros _.
      set (P4 := fun t : inflate_state => P3 t /\ is_flags t = 0).
      assert (K4 : forall t, P4 t -> LXN t) by (intros t ((H & _) & _); exact H).
      apply (hp_bind _ P4 LXN); [| | exact K4].
      { apply hp_us. intros t ((Hw & Hb & Hf & Hd & HF) & Mt & Bt). unfold P4, P3, LXN. cbl.
        refine (conj (conj (conj Hw (conj Hb (conj (or_introl eq_refl) (conj Hd HF)))) (conj Mt Bt)) eq_refl). }
      intros _. unfold set_adler_check.
      apply (hp_bind _ P4 LXN); [apply (hp_bind _ P4 P4); [apply hp_us; intros t Ht; exact Ht| intros _; apply hp_kp; [apply kp_uc| intros t Ht; exact Ht]| intros t Ht; exact Ht]| | exact K4].
      intros _. unfold HOLD. apply hp_gr. intros r4.
      apply (hp_bind _ LXN LXN); [| | intros t Ht; exact Ht].
      { unfold set_mode. apply hp_us. intros t (((Hw & Hb & Hf & Hd & HF) & Mt & Bt) & Ft). unfold LXN. cbl.
        refine (conj Hw (conj (or_intror Bt) (conj (or_introl Ft) (conj Hd _)))).
        intros X. exfalso. destruct (negb (Z.land (ir_hold r4) 512 =? 0)); mconst; lia. }
      intros _. unfold INITBITS. apply hp_kp; [apply kp_ur| intros t Ht; exact Ht].
Qed.

Lemma kp_dispatch_lx_ref : forall iv flush, iv_16 iv = false -> kp LXN (dispatch iv flush).
Proof.
  intros iv flush H16.
  enough (G : hp LXN LXN (dispatch iv flush)) by (intros w Hw; exact (G w Hw)).
  unfold dispatch. apply hp_gs. intros s0 L0. cbv zeta.
  apply hp_ifd; intros E0.
  { apply Z.eqb_eq in E0. apply (hp_weaken (fun s => LXN s /\ is_mode s = HEAD) LXN); [intros t (L & ->); split; assumption|].
    apply head_lx_ref. exact H16. }
  apply hp_ifd; intros E.
  { (* FLAGS: its mode gives the gzip wrap (LXN's last clause) *)
    apply Z.eqb_eq in E. apply (hp_weaken LXG LXN).
    - intros t (L & ->). split; [apply lxp_of_lxn; [exact L| rewrite E; mconst; lia ..]|].
      destruct L as (_ & _ & _ & _ & HF). exact (HF E).
    - apply hp_kp; [eapply kp_FLAGS_lx; try exact H16| intros t [[L _] _]; exact L]. }
  repeat dsp_one H16.
  apply hp_arm_any. intros ?. apply kp_return.
Qed.

Lemma inf_loop_lxn_ref : forall iv flush w, iv_16 iv = false -> LXN (w_s w) -> LXN (w_s (snd (inf_loop iv flush w))).
Proof.
  intros iv flush w H16 Hw. unfold inf_loop.
  apply (iterZ_inv (fun w => LXN (w_s w)) (fun p => LXN (w_s (snd p)))); [| intros a Ha; exact Ha| exact Hw].
  intros a Ha. pose proof (kp_dispatch_lx_ref iv flush H16 a Ha) as X.
  destruct (dispatch iv flush a) as [u a'|a'|rc a']; exact X.
Qed.
