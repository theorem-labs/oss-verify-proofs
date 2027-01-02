(*              (C',           ): phi through the slow strategy. Its match step writes
   `lookahead := wrap32 (lookahead - (prev_length - 1))`, which is the plain difference only while
   prev_length <= lookahead + 1: efl's di_slow at the step's state. So the body runs under the run invariant
   (drunR 3 0 true, DeflInvSlow2's DRUN), which fill_window keeps (DeflInvFw.fw_run) and strip_run carries from one
   iteration to the next. Otherwise as the fast strategy: a step moves bytes from lookahead to strstart, a flush
   zeroes the span. Model level, image free. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSetters DeflateInvKeep DeflateInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflInvFbo DeflInvFw DeflInvFast DeflInvSlow2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdCpPrimU ZdCpLzU.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac ifs := repeat (cbv beta iota; match goal with |- context [if ?b then _ else _] =>
  lazymatch b with true => fail | false => fail | _ => destruct b end end).
Local Ltac setters := cbn [fst snd ds_strstart ds_block_start ds_lookahead ds_strm ds_match_length ds_prev_length
  ds_match_available ds_level ds_strategy set_lookahead set_strstart set_block_start set_match_length set_match_start
  set_ins_h set_match_available set_prev_length set_prev_match set_insert set_sym_next set_matches set_window
  set_high_water set_head set_prev] in *.
Local Ltac fin := unfold PFE, FLK, FWK in *; unfold phi, span, ain in *; setters; lia.

Lemma pl_insert_string : forall x c, ds_prev_length (fst (insert_string x c)) = ds_prev_length x.
Proof. intros x c. unfold insert_string. cbv zeta. destruct x; reflexivity. Qed.
Lemma pl_tally_dist : forall x d l, ds_prev_length (fst (tr_tally_dist x d l)) = ds_prev_length x.
Proof. intros x d l. rewrite (kp_prev_length _ _ (kp_tr_tally_dist x d l)). destruct x; reflexivity. Qed.

(** deflate_slow_insert with fuel = prev_length: strstart moves by prev_length, the rest kept *)
Lemma slow_insert_facts : forall n x mi, Z.of_nat n = ds_prev_length x ->
  ds_strstart (deflate_slow_insert n x mi) = ds_strstart x + ds_prev_length x
  /\ ds_block_start (deflate_slow_insert n x mi) = ds_block_start x
  /\ ds_lookahead (deflate_slow_insert n x mi) = ds_lookahead x /\ ain (deflate_slow_insert n x mi) = ain x.
Proof.
  induction n as [|n IH]; intros x mi E.
  - cbn. rewrite <- E. repeat split; lia.
  - cbn [deflate_slow_insert]. cbv zeta.
    remember (set_strstart x (ds_strstart x + 1)) as x1 eqn:E1.
    assert (F2 : PFE x1 (if ds_strstart x1 <=? mi then fst (insert_string x1 (ds_strstart x1)) else x1)
                 /\ ds_prev_length (if ds_strstart x1 <=? mi then fst (insert_string x1 (ds_strstart x1)) else x1)
                    = ds_prev_length x1)
      by (destruct (_ <=? _); [split; [apply PFE_insert_string | apply pl_insert_string] | split; [apply PFE_refl | reflexivity]]).
    remember (if ds_strstart x1 <=? mi then fst (insert_string x1 (ds_strstart x1)) else x1) as x2 eqn:E2. clear E2.
    remember (set_prev_length x2 (ds_prev_length x2 - 1)) as x3 eqn:E3.
    assert (F3 : ds_block_start x3 = ds_block_start x /\ ds_lookahead x3 = ds_lookahead x /\ ain x3 = ain x
                 /\ ds_strstart x3 = ds_strstart x + 1 /\ ds_prev_length x3 = ds_prev_length x - 1)
      by (subst x3 x1; destruct F2 as ((P1 & P2 & P3 & P4) & P5); unfold ain in *; setters; repeat split; lia).
    clear E3 E1 F2. destruct F3 as (Q2 & Q3 & Q4 & Q5 & Q6).
    destruct (negb _) eqn:Z0.
    + destruct (IH x3 mi ltac:(lia)) as (R1 & R2 & R3 & R4). rewrite R1, R2, R3, R4. repeat split; lia.
    + apply negb_false_iff, Z.eqb_eq in Z0. repeat split; lia.
Qed.

Section SLOW.
  Variables (ws hs PBL ILEN OCAP tot0 : Z).
  Hypothesis TS : DeflInvFbo.tfb_safe_stmt.
  Hypothesis TR : DeflInvFbo.tfb_room_stmt.
  Hypothesis HPBL : 512 <= PBL.
  Variable flush : Z.
  Hypothesis Hflush : 0 <= flush <= 5.
  Let DRUN := drunR 3 0 true ws hs PBL ILEN OCAP tot0.

  (** what the slow step reads off the run invariant *)
  Definition SLF (s : deflate_state) : Prop :=
    0 <= span s /\ 0 <= ds_lookahead s < 2 ^ 20
    /\ (MIN_MATCH <= ds_match_length s -> ds_match_length s <= ds_lookahead s + 1).

  Lemma dinv_slf : forall s, dcfg s -> dinvR 3 0 true s -> 4 <= ds_level s -> lz_strat s -> SLF s.
  Proof.
    intros s C I L Z. pose proof (di_bs _ _ _ _ I) as B. pose proof (di_look _ _ _ _ I) as K.
    pose proof (di_sl _ _ _ _ I) as SL. pose proof (di_str _ _ _ _ I) as ST.
    pose proof (cf_wbits _ C) as WB. pose proof (cf_wsize _ C) as WS.
    assert (W15 : ds_w_size s <= 2 ^ 15) by (rewrite WS; apply Z.pow_le_mono_r; lia).
    unfold SLF, span. split; [lia |]. split; [lia |].
    intros M. exact (proj2 (proj2 (di_slow _ _ _ _ I eq_refl L Z M))).
  Qed.

  Lemma drun_slf : forall s, DRUN s -> 4 <= ds_level s -> lz_strat s -> SLF s.
  Proof.
    intros s D L Z. destruct D as [[C I _ _ _ _ _ _ _ _] _ _]. exact (dinv_slf s C I L Z).
  Qed.

  Lemma slow_body_cp : forall s, DRUN s -> 4 <= ds_level s -> lz_strat s -> CP s (deflate_slow_body s flush).
  Proof.
    intros s D L Z. pose proof (drun_slf s D L Z) as SF. unfold deflate_slow_body.
    lazymatch goal with |- CP s (match ?e with pair _ _ => _ end) =>
      assert (FA : phi (fst e) = phi s /\ span (fst e) = span s /\ SLF (fst e));
      [ destruct (ds_lookahead s <? MIN_LOOKAHEAD) eqn:LM; cbv zeta;
        [ apply Z.ltb_lt in LM;
          destruct (DeflInvFw.fw_run 3 true ws hs ILEN s (DeflInvFast.drun_dwin ws hs PBL ILEN OCAP tot0 3 true s D) LM)
            as (DW & FZ & LL & LC & _ & _ & SP & _);
          assert (S1 : SLF (fill_window s))
            by (apply dinv_slf; [exact (DeflInvFw.dw_cfg _ _ _ _ _ _ DW) | exact (DeflInvFw.dw_inv _ _ _ _ _ _ DW) |
                  rewrite (DeflInvFw.fw_level _ _ FZ); exact L |
                  unfold lz_strat; rewrite (DeflInvFw.fw_strategy _ _ FZ); exact Z]);
          ifs; (cbn [fst]; unfold phi, span, ain; split; [lia | split; [exact SP | exact S1]])
        | cbn [fst]; split; [reflexivity | split; [reflexivity | exact SF]] ]
      | revert FA; destruct e as [s0 early]; cbv beta iota delta [fst]; intros (FA1 & FA2 & FA3) ]
    end.
    cbv beta iota. destruct early as [o|]; [unfold CP; cbn [fst]; unfold SLF in FA3; lia |].
    lazymatch goal with |- CP s (match ?e with pair _ _ => _ end) =>
      assert (FB : PFE s0 (fst e) /\ ds_match_length (fst e) = ds_match_length s0)
        by (destruct (_ <=? _); [split; [apply PFE_insert_string | apply ml_insert_string] | split; [apply PFE_refl | reflexivity]]);
      revert FB; destruct e as [s2 hh]; cbv beta iota delta [fst]; intros (FB & FBm)
    end.
    cbv beta iota zeta.
    lazymatch goal with |- context [set_match_length (set_prev_match (set_prev_length s2 (ds_match_length s2)) ?a) ?b] =>
      assert (FC : PFE s2 (set_match_length (set_prev_match (set_prev_length s2 (ds_match_length s2)) a) b)
                   /\ ds_prev_length (set_match_length (set_prev_match (set_prev_length s2 (ds_match_length s2)) a) b)
                      = ds_match_length s2)
        by (unfold PFE, ain; setters; repeat split);
      remember (set_match_length (set_prev_match (set_prev_length s2 (ds_match_length s2)) a) b) as s3 eqn:E3;
      clear E3
    end.
    destruct FC as (FC & FCp).
    lazymatch goal with |- context [if ?c then ?a else s3] =>
      assert (FD : PFE s3 (if c then a else s3) /\ ds_prev_length (if c then a else s3) = ds_prev_length s3)
        by (ifs; [ destruct (lm_shape s3 hh) as (v & EV); destruct (longest_match s3 hh) as [x ml];
                   cbn [fst] in EV; subst x; cbv beta iota zeta; ifs;
                   unfold PFE, ain; setters; repeat split
                 | split; [apply PFE_refl | reflexivity] ]);
      remember (if c then a else s3) as s4 eqn:E4; clear E4
    end.
    destruct FD as (FD & FDp).
    unfold PFE in FB, FC, FD.
    (* the three steps *)
    destruct ((MIN_MATCH <=? ds_prev_length s4) && (ds_match_length s4 <=? ds_prev_length s4)) eqn:MB.
    - apply andb_true_iff in MB as (MB1 & MB2). apply Z.leb_le in MB1. unfold MIN_MATCH in MB1.
      assert (PLs : ds_prev_length s4 = ds_match_length s0) by lia.
      destruct FA3 as (SA1 & SA2 & SA3).
      assert (LP : ds_prev_length s4 <= ds_lookahead s0 + 1) by (rewrite PLs; apply SA3; unfold MIN_MATCH; lia).
      cbv zeta.
      pose proof (PFE_tally_dist s4 (wrap32 (ds_strstart s4 - 1 - ds_prev_match s4)) (ds_prev_length s4 - MIN_MATCH)) as T.
      pose proof (pl_tally_dist s4 (wrap32 (ds_strstart s4 - 1 - ds_prev_match s4)) (ds_prev_length s4 - MIN_MATCH)) as TP.
      match goal with |- context [tr_tally_dist s4 ?a ?b] => destruct (tr_tally_dist s4 a b) as [t1 bf] end; cbn [fst] in T, TP; cbv beta iota zeta.
      unfold PFE in T.
      assert (WR : wrap32 (ds_lookahead t1 - (ds_prev_length t1 - 1)) = ds_lookahead t1 - (ds_prev_length t1 - 1))
        by (apply wrap32_id; unfold ain in *; lia).
      rewrite WR.
      remember (set_prev_length (set_lookahead t1 (ds_lookahead t1 - (ds_prev_length t1 - 1)))
                  (ds_prev_length (set_lookahead t1 (ds_lookahead t1 - (ds_prev_length t1 - 1))) - 2)) as t2 eqn:E2.
      assert (F2 : ds_strstart t2 = ds_strstart s4 /\ ds_block_start t2 = ds_block_start s4
                   /\ ds_lookahead t2 = ds_lookahead s4 - (ds_prev_length s4 - 1) /\ ain t2 = ain s4
                   /\ ds_prev_length t2 = ds_prev_length s4 - 2)
        by (subst t2; unfold ain in *; setters; lia).
      clear E2. destruct F2 as (G1 & G2 & G3 & G4 & G5).
      destruct (slow_insert_facts (Z.to_nat (ds_prev_length t2)) t2
                  (wrap32 (ds_strstart s4 + ds_lookahead s4 - MIN_MATCH)) ltac:(rewrite Z2Nat.id by lia; reflexivity))
        as (H1 & H2 & H3 & H4).
      revert H1 H2 H3 H4.
      generalize (deflate_slow_insert (Z.to_nat (ds_prev_length t2)) t2 (wrap32 (ds_strstart s4 + ds_lookahead s4 - MIN_MATCH))).
      intros t3 H1 H2 H3 H4.
      match goal with |- context [flush_block ?x 0] => remember x as t4 eqn:E4 end.
      assert (F4 : phi t4 = phi s4 /\ span t4 = span s4 + (ds_prev_length s4 - 1))
        by (subst t4; fin).
      clear E4.
      destruct bf; cbv beta iota.
      + pose proof (FLK_fb t4 0) as LF. destruct (flush_block t4 0) as [t5 r]. cbn [fst] in LF.
        pose proof (FLK_phi _ _ LF ltac:(unfold span, ain in *; lia)) as (L1 & L2).
        destruct r; unfold CP; cbn [fst]; unfold phi, span, ain in *; lia.
      + unfold CP; cbn [fst]. unfold phi, span, ain in *; lia.
    - destruct (negb (ds_match_available s4 =? 0)); cbv beta iota zeta.
      + pose proof (PFE_tally_lit s4 (arr_get (ds_window s4) (ds_strstart s4 - 1))) as T.
        match goal with |- context [tr_tally_lit s4 ?a] => destruct (tr_tally_lit s4 a) as [t1 bf] end; cbn [fst] in T; cbv beta iota zeta. unfold PFE in T.
        assert (FF : phi (if bf then flush_block_only t1 0 else t1) <= phi t1
                     /\ 0 <= span (if bf then flush_block_only t1 0 else t1)
                     /\ ds_lookahead (if bf then flush_block_only t1 0 else t1) = ds_lookahead t1)
          by (destruct bf; [ pose proof (FLK_fbo t1 0) as LF;
                             pose proof (FLK_phi _ _ LF ltac:(destruct FA3 as (SA1 & _); unfold span, ain in *; lia)) as (L1 & L2);
                             unfold FLK in LF; destruct LF as (LF1 & LF2 & LF3 & LF4);
                             split; [exact L1 | split; [lia | exact LF3]]
                           | unfold phi, span, ain in *; destruct FA3 as (SA1 & _); unfold span in SA1; split; [lia | split; [lia | reflexivity]] ]).
        remember (if bf then flush_block_only t1 0 else t1) as t2 eqn:E2. clear E2.
        destruct (cs_avail_out _ =? 0); unfold CP; cbn [fst]; unfold phi, span, ain in *; setters; lia.
      + unfold CP; cbn [fst]. destruct FA3 as (SA1 & _). unfold phi, span, ain in *; setters; lia.
  Qed.

  Lemma slow_loop_cp : forall n s, DRUN s -> 4 <= ds_level s -> lz_strat s -> CP s (deflate_slow_loop n s flush).
  Proof.
    induction n as [|n IH]; intros s D L Z.
    { unfold CP; cbn [fst deflate_slow_loop]. destruct (drun_slf s D L Z) as (S & _). lia. }
    cbn [deflate_slow_loop].
    pose proof (slow_body_cp s D L Z) as B.
    pose proof (proj2 (DeflInvSlow2.strip_run ws hs PBL ILEN OCAP tot0 TS TR HPBL flush s D L Z)) as P.
    destruct (deflate_slow_body s flush) as [s1 o]. unfold CP in B; cbn [fst] in B.
    destruct P as ((EL & ES) & P).
    destruct o as [| | b]; cbv beta iota.
    - destruct P as (D1 & _).
      destruct (IH s1 D1 ltac:(lia) ltac:(unfold lz_strat in *; rewrite ES; exact Z)) as (I1 & I2). unfold CP. lia.
    - unfold CP; cbn [fst]; lia.
    - unfold CP; cbn [fst]; lia.
  Qed.

  Theorem slow_cp : forall s, DRUN s -> 4 <= ds_level s -> lz_strat s -> CP s (deflate_slow s flush).
  Proof.
    intros s D L Z. unfold deflate_slow.
    pose proof (slow_loop_cp (lz_fuel s) s D L Z) as LP.
    destruct (deflate_slow_loop (lz_fuel s) s flush) as [s1 r]. unfold CP in LP; cbn [fst] in LP.
    destruct r as [b|]; cbv beta iota zeta; [unfold CP; cbn [fst]; lia |].
    lazymatch goal with |- CP s (deflate_tail (set_insert ?x ?v) flush) =>
      assert (P : PFE s1 x);
      [ destruct (negb _); [| apply PFE_refl];
        pose proof (PFE_tally_lit s1 (arr_get (ds_window s1) (ds_strstart s1 - 1))) as T;
        match goal with |- context [tr_tally_lit s1 ?a] => destruct (tr_tally_lit s1 a) as [t1 bf] end;
        cbn [fst] in T; eapply PFE_trans; [exact T |]; unfold PFE, ain; destruct t1; repeat split
      | destruct (PFE_phi _ _ P) as (P1 & P2);
        destruct (end_cp x v flush ltac:(lia)) as (E1 & E3); unfold CP; lia ]
    end.
  Qed.
End SLOW.
