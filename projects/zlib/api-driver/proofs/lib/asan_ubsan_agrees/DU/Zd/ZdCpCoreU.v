(*              (C',           ): phi through deflate_core (gzhead 0) and deflate_core_g (a header record), at a
   nonzero level. The front and the tail keep the four fields (ZdCpFrontU); the compress function is fast / slow /
   rle / huff (ZdCpLzU, ZdCpSlowU), from the drained BUSY state DeflInvCore's front invariants give (ZB); the blocks'
   epilogue writes pending bytes and, at a full flush with an empty lookahead, zeroes strstart and block_start. The
   record path follows ZdDeflInvG11U.DIGc_core_g: the blocks run on the record-free copy (set_gzhead t 0, bb_gz0).
   Level 0 (deflate_stored) is not walked: its span stays inside the window, which the top reads off DI. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSetters DeflateGz DeflateInvKeep DeflateInv
  RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr5 DeflateDeqCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflInvFbo DeflInvCore DeflInvMain.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeqEarlyU ZdCpPrimU ZdCpLzU ZdCpSlowU ZdCpFrontU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdHdrpApiU ZdDeflInvGU ZdDeflInvG3U ZdDeflInvG7U ZdDeflInvG10U
  ZdDeflInvG11U.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac ifs := repeat (cbv beta iota; match goal with |- context [if ?b then _ else _] =>
  lazymatch b with true => fail | false => fail | _ => destruct b end end).

Lemma pf5_phi : forall x y, pf5 y = pf5 x -> phi y = phi x /\ span y = span x /\ ds_level y = ds_level x.
Proof. intros x y E. destruct (pf5_PFE _ _ E) as (P & L). destruct (PFE_phi _ _ P). auto. Qed.

(** [DN x y]: from a nonnegative span, phi does not rise and the span stays nonnegative *)
Definition DN (x y : deflate_state) : Prop := 0 <= span x -> phi y <= phi x /\ 0 <= span y.
Lemma DN_trans : forall x y z, DN x y -> DN y z -> DN x z.
Proof. unfold DN. intros x y z A B S. destruct (A S) as (A1 & A2). destruct (B A2) as (B1 & B2). split; lia. Qed.
Lemma DN_pf5 : forall x y, pf5 y = pf5 x -> DN x y.
Proof. unfold DN. intros x y E S. destruct (pf5_phi _ _ E) as (A & B & _). lia. Qed.

Lemma p5_tr_align : forall x, pf5 (tr_align x) = pf5 x.
Proof.
  intros x. pose proof (kp_tr_align x) as K. unfold pf5.
  rewrite (kp_strstart _ _ K), (kp_block_start _ _ K), (kp_lookahead _ _ K), (kp_strm _ _ K), (kp_level _ _ K).
  reflexivity.
Qed.
Lemma p5_tr_stored_block : forall x a b c, pf5 (tr_stored_block x a b c) = pf5 x.
Proof.
  intros x a b c. pose proof (kp_tr_stored_block x a b c) as K. unfold pf5.
  rewrite (kp_strstart _ _ K), (kp_block_start _ _ K), (kp_lookahead _ _ K), (kp_strm _ _ K), (kp_level _ _ K).
  reflexivity.
Qed.
Lemma DN_reset : forall x, DN x (set_insert (set_block_start (set_strstart x 0) 0) 0).
Proof. unfold DN, phi, span, ain. intros x S. destruct x; cbn in *. split; lia. Qed.

(** the blocks' epilogue, innermost first *)
Local Ltac dngen T E := let H := fresh "N" in pose proof E as H; revert H; generalize T; intros ? ?.
Local Ltac dng1 := match goal with
  | |- context [set_insert (set_block_start (set_strstart ?x 0) 0) 0] => is_var x;
      dngen (set_insert (set_block_start (set_strstart x 0) 0) 0) (DN_reset x)
  | |- context [flush_pending ?x] => is_var x; dngen (flush_pending x) (DN_pf5 _ _ (p5_fp x))
  | |- context [tr_align ?x] => is_var x; dngen (tr_align x) (DN_pf5 _ _ (p5_tr_align x))
  | |- context [tr_stored_block ?x ?a ?b ?c] => is_var x;
      dngen (tr_stored_block x a b c) (DN_pf5 _ _ (p5_tr_stored_block x a b c))
  | |- context [clear_hash ?x] => is_var x;
      dngen (clear_hash x) (DN_pf5 _ _ (eq_refl : pf5 (clear_hash x) = pf5 x))
  | |- context [set_status ?x ?v] => is_var x;
      dngen (set_status x v) (DN_pf5 _ _ (eq_refl : pf5 (set_status x v) = pf5 x))
  | |- context [set_last_flush ?x ?v] => is_var x;
      dngen (set_last_flush x v) (DN_pf5 _ _ (eq_refl : pf5 (set_last_flush x v) = pf5 x))
  end.
Local Ltac dnchain := repeat match goal with
  | A : DN ?a ?b, B : DN ?b ?c |- _ => pose proof (DN_trans _ _ _ A B); clear A B
  end.
Local Ltac dnpcase := repeat (cbv beta iota; match goal with
  | |- context [if ?b then ?x else _] =>
      lazymatch b with true => fail | false => fail | _ =>
        lazymatch type of x with
        | deflate_state => destruct b
        | (_ * _)%type => destruct b
        end end
  end).

Lemma blocks_epi : forall s1 bs f,
  DN s1 (fst (let s := if block_state_eqb bs finish_started || block_state_eqb bs finish_done
                       then set_status s1 FINISH_STATE else s1 in
              if block_state_eqb bs need_more || block_state_eqb bs finish_started then
                let s := if Z.eqb (cs_avail_out (ds_strm s)) 0 then set_last_flush s (-1) else s in
                (s, Some Z_OK)
              else if block_state_eqb bs block_done then
                let s :=
                  if Z.eqb f Z_PARTIAL_FLUSH then tr_align s
                  else if negb (Z.eqb f Z_BLOCK) then
                    let s := tr_stored_block s None 0 0 in
                    if Z.eqb f Z_FULL_FLUSH then
                      let s := clear_hash s in
                      if Z.eqb (ds_lookahead s) 0 then
                        let s := set_strstart s 0 in
                        let s := set_block_start s 0 in
                        set_insert s 0
                      else s
                    else s
                  else s in
                let s := flush_pending s in
                if Z.eqb (cs_avail_out (ds_strm s)) 0 then (set_last_flush s (-1), Some Z_OK) else (s, None)
              else (s, None))).
Proof.
  intros s1 bs f. destruct bs; cbn [block_state_eqb orb]; cbv zeta; dnpcase; cbn [fst];
    repeat dng1; dnchain; first [assumption | unfold DN; intros; lia].
Qed.

Section CORE.
  Variables (ws hs PBL ILEN OCAP tot0 : Z).
  Hypothesis HPBL : 512 <= PBL.
  Variable flush : Z.
  Hypothesis Hflush : 0 <= flush < 16.
  Local Notation dc := (DeflInvCore.dcore ws hs PBL ILEN OCAP tot0).
  Local Notation ZBc := (DeflInvCore.ZB ws hs PBL ILEN OCAP tot0).

  Lemma zb_span : forall s, ZBc s -> 0 <= span s.
  Proof.
    intros s (D & _). pose proof (di_bs _ _ _ _ (DeflInvCore.co_inv _ _ _ _ _ _ _ D)) as B. unfold span. lia.
  Qed.

  Lemma cfunc_cp : forall s, ZBc s -> ds_status s = BUSY_STATE -> ds_level s <> 0 -> flush <= 5 ->
    CP s (run_compress_func s flush).
  Proof.
    intros s Z SB L0 F5. pose proof (zb_span s Z) as S0. pose proof Z as (D & P0 & PO0).
    unfold run_compress_func. rewrite (proj2 (Z.eqb_neq _ _) L0).
    destruct (Z.eqb_spec (ds_strategy s) Z_HUFFMAN_ONLY) as [Hh|Hh]; [apply huff_cp; exact S0 |].
    destruct (Z.eqb_spec (ds_strategy s) Z_RLE) as [Hr|Hr]; [apply rle_cp; exact S0 |].
    destruct (Z.leb_spec (ds_level s) 3) as [L3|L3]; [apply fast_cp; exact S0 |].
    pose proof (DeflInvCore.dcore_drun ws hs PBL ILEN OCAP tot0 s D P0 PO0 SB L0) as DR.
    exact (slow_cp ws hs PBL ILEN OCAP tot0 DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds HPBL flush s DR
             ltac:(lia) (conj Hh Hr)).
  Qed.

  Lemma blocks_cp : forall s, ZBc s -> ds_status s = BUSY_STATE -> ds_level s <> 0 -> flush <= 5 ->
    phi (fst (blocks_body s flush)) <= phi s.
  Proof.
    intros s Z SB L0 F5. pose proof (cfunc_cp s Z SB L0 F5) as (C1 & C2).
    unfold blocks_body. pose proof (blocks_epi (fst (run_compress_func s flush)) (snd (run_compress_func s flush)) flush) as E.
    destruct (run_compress_func s flush) as [s1 bs]. cbn [fst snd] in C1, C2, E |- *.
    destruct (E C2) as (E1 & _). lia.
  Qed.

  (** gzhead 0: deflate_core *)
  Theorem core_cp0 : forall s, dc s -> ds_level s <> 0 -> phi (fst (deflate_core s flush)) <= phi s.
  Proof.
    intros s D L0. rewrite deflate_core_front. unfold front_spec.
    pose proof (DeflInvCore.f1_inv ws hs PBL ILEN OCAP tot0 flush Hflush s D) as F1.
    pose proof (fun a c E => p5_f1 s flush a c E) as P1.
    destruct (f1_spec s flush) as [[s1 rc1]|].
    { cbn [fst]. destruct (pf5_phi _ _ (P1 s1 rc1 eq_refl)) as (A & _). lia. }
    destruct F1 as (F5 & A0 & _).
    destruct (DeflInvCore.f2_inv ws hs PBL ILEN OCAP tot0 HPBL flush Hflush s D F5 A0) as [_ P2].
    pose proof (p5_f2 s flush) as Q2.
    destruct (f2_spec s flush) as [s2 rc2 | s2 | s2]; cbn [ZdHdrpApiU.f2_st'] in Q2;
      destruct (pf5_phi _ _ Q2) as (Q2a & Q2b & Q2c).
    - cbn [fst]. lia.
    - destruct P2 as (Z2 & NF2 & A2 & _).
      destruct (DeflInvCore.f3_inv ws hs PBL ILEN OCAP tot0 HPBL s2 Z2 NF2) as (_ & _ & P3).
      pose proof (p5_f3 s2) as Q3.
      destruct (f3_spec s2) as [s3 [rc3|]]; cbn [fst] in Q3; destruct (pf5_phi _ _ Q3) as (Q3a & Q3b & Q3c).
      + cbn [fst]. lia.
      + destruct P3 as (Z3 & SB3 & _). unfold blocks_or_idle.
        destruct (blocks_cond s3 flush) eqn:BC.
        * pose proof (blocks_cp s3 Z3 SB3 ltac:(lia) F5) as B.
          destruct (blocks_body s3 flush) as [s4 [rc4|]]; cbn [fst] in B |- *; [lia |].
          destruct (pf5_phi _ _ (p5_tail s4 flush)) as (T & _). lia.
        * destruct (flush =? Z_NO_FLUSH); cbn [fst]; [lia |].
          destruct (pf5_phi _ _ (p5_tail s3 flush)) as (T & _). lia.
    - destruct P2 as (Z2 & SF2 & AI2 & A2 & _). pose proof (proj1 Z2) as D2.
      pose proof (di_finlook _ _ _ _ (DeflInvCore.co_inv _ _ _ _ _ _ _ D2) SF2) as [L2 SN2].
      unfold blocks_or_idle.
      replace (blocks_cond s2 flush) with false
        by (unfold blocks_cond; rewrite AI2, L2, SF2, !Z.eqb_refl; cbn [negb orb andb]; rewrite Bool.andb_false_r;
            reflexivity).
      destruct (flush =? Z_NO_FLUSH); cbn [fst]; [lia |].
      destruct (pf5_phi _ _ (p5_tail s2 flush)) as (T & _). lia.
  Qed.

  (** the front of deflate_core_g keeps the fields, whichever way it ends *)
  Lemma p5_front_g : forall gzh s,
    match front_spec_g gzh s flush with FrontRet a _ => pf5 a = pf5 s | FrontBlocks a => pf5 a = pf5 s
                                       | FrontIdle a => pf5 a = pf5 s end.
  Proof.
    intros gzh s. unfold front_spec_g.
    pose proof (fun a c E => p5_f1 s flush a c E) as P1.
    destruct (f1_spec s flush) as [[a c]|]; [exact (P1 a c eq_refl) |].
    pose proof (p5_f2 s flush) as Q2.
    destruct (f2_spec s flush) as [a c | a | a]; cbn [ZdHdrpApiU.f2_st'] in Q2; [exact Q2 | |].
    - pose proof (p5_f3g gzh a) as Q3. destruct (f3g_spec gzh a) as [b [rc|]]; cbn [fst] in Q3; [congruence |].
      unfold blocks_or_idle. destruct (blocks_cond b flush); [congruence |]. destruct (flush =? Z_NO_FLUSH); congruence.
    - unfold blocks_or_idle. destruct (blocks_cond a flush); [exact Q2 |]. destruct (flush =? Z_NO_FLUSH); exact Q2.
  Qed.

  (** a header record: the blocks run on the record-free copy *)
  Theorem core_cpG : forall gzh s, ZdDeflInvG3U.bytes (match gzh_extra gzh with Some l => l | None => [] end) ->
    ZdDeflInvG7U.DIGc ws hs PBL ILEN OCAP tot0 s -> ds_gzhead s <> 0 -> (ds_status s <> FINISH_STATE -> ds_wrap s = 2) ->
    ds_level s <> 0 -> phi (fst (deflate_core_g gzh s flush)) <= phi s.
  Proof.
    intros gzh s BY Hs G W L0. rewrite ZdDeqEarlyU.deflate_core_g_front.
    pose proof (ZdDeflInvG10U.DIGc_front ws hs PBL ILEN OCAP tot0 HPBL gzh s flush BY Hs G W) as R.
    pose proof (p5_front_g gzh s) as QF.
    destruct (ZdDeqEarlyU.front_spec_g gzh s flush) as [a rc | t | t]; cbn [ZdDeflInvG10U.FRG] in R;
      destruct (pf5_phi _ _ QF) as (QFa & QFb & QFc).
    - cbn [fst]. lia.
    - destruct R as ((Dt & _) & St & Pt & Pot & F5 & BC).
      assert (Ht4 : ZdDeflInvGU.hdr4 (ds_status t) = false) by (rewrite St; reflexivity).
      rewrite (ZdDeflInvG11U.hn_gz0 t Pt Ht4) in Dt.
      assert (Z0 : ZBc (set_gzhead t 0)) by (split; [exact Dt |]; destruct t; cbn in *; split; assumption).
      pose proof (blocks_cp (set_gzhead t 0) Z0 ltac:(destruct t; exact St) ltac:(destruct t; cbn in *; lia)
                    ltac:(lia)) as B.
      rewrite (ZdDeflInvG11U.bb_gz0 t flush BC) in B. cbn [fst] in B.
      assert (EG : forall x, phi (set_gzhead x 0) = phi x) by (intros x; unfold phi, span, ain; destruct x; reflexivity).
      rewrite !EG in B.
      destruct (blocks_body t flush) as [s2 [rc|]]; cbn [fst] in B |- *; [lia |].
      destruct (pf5_phi _ _ (p5_tail s2 flush)) as (T & _). lia.
    - destruct (pf5_phi _ _ (p5_tail t flush)) as (T & _). lia.
  Qed.
End CORE.
