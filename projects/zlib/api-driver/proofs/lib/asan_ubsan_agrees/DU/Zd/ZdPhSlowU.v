(*                   (zlib 1.4; the row "the boundary fact across deflate() at a level <> 0", part 3): deflate_slow.
   The same fact as part 2 (ZdPhFastU: PH3 and the lead's FWQ from one loop pass to the next), on
   spec/zmodel/DeflSlowModel's reading of the pass: fill_window, then slow_p1 = sdispatch o slow_front.
   - slow_front: INSERT_STRING at strstart when lookahead >= MIN_MATCH (insert = 0 there by FWQ), then the lazy
     match bookkeeping (prev_length := match_length, the search), which keeps every field read here;
   - sdispatch, the previous match wins: deflate_slow_insert puts strstart + 1 .. strstart + prev_length - 2 in, each
     only when it is <= max_insert = strstart + lookahead - MIN_MATCH: that test IS the third bound. lookahead drops
     by prev_length - 1 and strstart grows by the same, so strstart + lookahead stays. Two unsigned stores
     (max_insert, lookahead) are exact because prev_length <= lookahead + 1 and 1 <= strstart (the spine's di_slow);
   - sdispatch, a literal or the first byte held back: strstart + 1, lookahead - 1.
   The loop and deflate_slow take the model invariant of each pass from the spine (DeflInvSlow2.strip_run /
   sloop_run). deflate_slow's end: the held-back literal, insert := min(strstart, MIN_MATCH - 1) with lookahead = 0.
   Model-level, image free. A LEAF over the model; nothing that exists is edited. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate
  DeflateInvHash DeflateInvKeep OverlayFBS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import AdlerModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflateInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflInvTally DeflInvFw DeflFastModel DeflSlowModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflRoom DeflInvTfb DeflInvFbo.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflPendFw DeflPendFwPost.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflInvFast DeflInvSlow DeflInvSlow2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdPhFwU ZdPhFastU.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* ===================================================================== *)
(** ** deflate_slow_insert: strstart + 1 .. go in while they are <= max_insert *)

(** one step: strstart + 1; INSERT_STRING there when it is <= mi; prev_length - 1 *)
Lemma sistep_kx : forall s mi Ins E,
  SW s -> 0 <= ds_strstart s -> mi + MIN_MATCH <= E -> E <= 65536 -> 0 <= ds_insert s ->
  (ds_insert s <> 0 -> mi <= ds_strstart s) ->
  KX Ins (ds_strstart s + 1) (ds_strstart s + 1 - ds_insert s) E s ->
  exists Ins',
    KX Ins' (ds_strstart s + 2) (ds_strstart s + 2 - ds_insert s) E (sistep s mi)
    /\ SW (sistep s mi) /\ ds_strstart (sistep s mi) = ds_strstart s + 1
    /\ ds_prev_length (sistep s mi) = ds_prev_length s - 1
    /\ ds_lookahead (sistep s mi) = ds_lookahead s /\ ds_insert (sistep s mi) = ds_insert s.
Proof.
  intros s mi Ins E W S0 HM E16 I0 HI K.
  set (p := ds_strstart s + 1).
  set (s1 := set_strstart s p).
  assert (W1 : SW s1) by (apply (SW_by s); [reflexivity | exact W]).
  assert (K1 : KX Ins p (p - ds_insert s) E s1) by (apply (KX_by _ _ _ _ s); [exact K | reflexivity]).
  unfold sistep. cbv zeta. fold p. fold s1. change (ds_strstart s1) with p.
  replace (ds_strstart s + 2) with (p + 1) by (unfold p; lia).
  destruct (Z.leb_spec p mi) as [Le|Gt].
  - (* the position goes in: then insert = 0 *)
    assert (Z0 : ds_insert s = 0).
    { destruct (Z.eq_dec (ds_insert s) 0) as [e|n]; [exact e | exfalso; pose proof (HI n); unfold p in Le; lia]. }
    set (h := update_hash s1 (ds_ins_h s1) (arr_get (ds_window s1) (p + 2))).
    rewrite (insert_string_eq s1 p h eq_refl).
    assert (Hh : 0 <= h < ds_hash_size s1) by (apply ih_range; exact W1).
    unfold MIN_MATCH in HM.
    pose proof (ins_chain_kx s1 p h Ins p (p + 1) (p - ds_insert s) (p + 1 - ds_insert s) E E K1 W1 Hh
                  ltac:(unfold p; lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                  ltac:(unfold MIN_MATCH; lia)) as K2.
    exists (fun q => Ins q \/ q = p).
    split; [apply (KX_by _ _ _ _ (ins_chain s1 p h)); [exact K2 | reflexivity]|].
    split; [apply (SW_by (ins_chain s1 p h)); [reflexivity | apply SW_ins_chain; exact W1]|].
    split; [reflexivity|]. split; [reflexivity|]. split; reflexivity.
  - (* past max_insert: nothing goes in *)
    exists Ins.
    split; [apply (KX_by _ _ _ _ s1); [apply (KX_mono _ _ _ _ _ _ _ _ K1); lia | reflexivity]|].
    split; [apply (SW_by s1); [reflexivity | exact W1]|].
    split; [reflexivity|]. split; [reflexivity|]. split; reflexivity.
Qed.

Lemma slow_insert_kx : forall n s mi Ins E,
  Z.of_nat n = ds_prev_length s -> 1 <= ds_prev_length s ->
  SW s -> 0 <= ds_strstart s -> mi + MIN_MATCH <= E -> E <= 65536 -> 0 <= ds_insert s ->
  (ds_insert s <> 0 -> mi <= ds_strstart s) ->
  KX Ins (ds_strstart s + 1) (ds_strstart s + 1 - ds_insert s) E s ->
  exists Ins',
    KX Ins' (ds_strstart (deflate_slow_insert n s mi) + 1)
       (ds_strstart (deflate_slow_insert n s mi) + 1 - ds_insert (deflate_slow_insert n s mi)) E
       (deflate_slow_insert n s mi)
    /\ ds_strstart (deflate_slow_insert n s mi) = ds_strstart s + ds_prev_length s
    /\ ds_lookahead (deflate_slow_insert n s mi) = ds_lookahead s
    /\ ds_insert (deflate_slow_insert n s mi) = ds_insert s.
Proof.
  induction n as [|n IH]; intros s mi Ins E Hn Hpl W S0 HM E16 I0 HI K.
  { exfalso. cbn in Hn. lia. }
  destruct (sistep_kx s mi Ins E W S0 HM E16 I0 HI K) as (Ins1 & K1 & W1 & S1 & P1 & L1 & I1).
  rewrite deflate_slow_insert_step. cbv zeta.
  remember (sistep s mi) as s1 eqn:Es1.
  assert (K1' : KX Ins1 (ds_strstart s1 + 1) (ds_strstart s1 + 1 - ds_insert s1) E s1).
  { rewrite S1, I1. replace (ds_strstart s + 1 + 1) with (ds_strstart s + 2) by lia. exact K1. }
  destruct (Z.eqb_spec (ds_prev_length s1) 0) as [Z0|Z0]; cbn [negb].
  - exists Ins1. split; [exact K1'|]. split; [lia|]. split; [exact L1 | exact I1].
  - destruct (IH s1 mi Ins1 E ltac:(rewrite Nat2Z.inj_succ in Hn; lia) ltac:(lia) W1 ltac:(lia) HM E16
                ltac:(lia) ltac:(rewrite I1, S1; intros X; pose proof (HI X); lia) K1')
      as (Ins2 & K2 & S2 & L2 & I2).
    exists Ins2. split; [exact K2|]. split; [lia|]. split; [congruence | congruence].
Qed.

(* ===================================================================== *)
(** ** slow_front: INSERT_STRING at strstart, then the lazy match bookkeeping *)

(** the bookkeeping and the search keep every field read here; prev_length takes match_length *)
Lemma slow_front2_f : forall s hh,
  fq (DeflInvSlow2.slow_front2 s hh) = fq s /\ ds_prev_length (DeflInvSlow2.slow_front2 s hh) = ds_match_length s.
Proof.
  intros s hh. unfold DeflInvSlow2.slow_front2. cbv zeta.
  match goal with |- context [if ?c then _ else _] => destruct c end; [| split; reflexivity].
  match goal with |- context [longest_match ?x hh] =>
    destruct (longest_match_shape x hh) as (v & EV); destruct (longest_match x hh) as [sx ml] end.
  cbn [fst] in EV. subst sx.
  match goal with |- context [if ?c then _ else _] => destruct c end; split; reflexivity.
Qed.

Lemma slow_front_k : forall s Ins E,
  SW s -> 0 <= ds_strstart s -> 0 <= ds_insert s -> E = ds_strstart s + ds_lookahead s -> E <= 65536 ->
  KX Ins (ds_strstart s) (ds_strstart s - ds_insert s) E s -> FWQ s ->
  exists Ins4,
    KX Ins4 (ds_strstart s + 1) (ds_strstart s + 1 - ds_insert s) E (DeflInvSlow2.slow_front s)
    /\ SW (DeflInvSlow2.slow_front s)
    /\ ds_strstart (DeflInvSlow2.slow_front s) = ds_strstart s
    /\ ds_lookahead (DeflInvSlow2.slow_front s) = ds_lookahead s
    /\ ds_insert (DeflInvSlow2.slow_front s) = ds_insert s
    /\ ds_prev_length (DeflInvSlow2.slow_front s) = ds_match_length s.
Proof.
  intros s Ins E W S0 I0 EE E16 K Q. unfold DeflInvSlow2.slow_front.
  destruct (Z.leb_spec MIN_MATCH (ds_lookahead s)) as [L|L].
  - assert (Z0 : ds_insert s = 0) by (unfold FWQ, FWQ0 in Q; lia).
    set (h := update_hash s (ds_ins_h s) (arr_get (ds_window s) (ds_strstart s + 2))).
    pose proof (insert_string_eq s (ds_strstart s) h eq_refl) as IE.
    destruct (insert_string s (ds_strstart s)) as [s1 hh]. cbn [fst] in IE. subst s1.
    assert (Hh : 0 <= h < ds_hash_size s) by (apply ih_range; exact W).
    unfold MIN_MATCH in L.
    pose proof (ins_chain_kx s (ds_strstart s) h Ins (ds_strstart s) (ds_strstart s + 1)
                  (ds_strstart s - ds_insert s) (ds_strstart s + 1 - ds_insert s) E E K W Hh
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold MIN_MATCH; lia)) as K1.
    pose proof (SW_ins_chain s (ds_strstart s) h W) as W1.
    set (s1 := ins_chain s (ds_strstart s) h) in *.
    destruct (slow_front2_f s1 hh) as (F & PLe).
    destruct (fq_eqs _ _ F) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
    exists (fun q => Ins q \/ q = ds_strstart s).
    split; [apply (KX_by _ _ _ _ s1); [exact K1 | unfold khk; rewrite F1, F2, F3, F4; reflexivity]|].
    split; [exact (SW_fq _ _ F W1)|].
    split; [rewrite F5; reflexivity|]. split; [rewrite F6; reflexivity|]. split; [rewrite F7; reflexivity|].
    rewrite PLe. reflexivity.
  - destruct (slow_front2_f s NIL) as (F & PLe).
    destruct (fq_eqs _ _ F) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
    exists Ins. cbv beta iota.
    split; [apply (KX_by _ _ _ _ s); [apply (KX_mono _ _ _ _ _ _ _ _ K); lia | unfold khk; rewrite F1, F2, F3, F4; reflexivity]|].
    split; [exact (SW_fq _ _ F W)|].
    split; [exact F5|]. split; [exact F6|]. split; [exact F7 | exact PLe].
Qed.

(* ===================================================================== *)
(** ** sdispatch *)
Lemma sdispatch_k : forall s Ins E,
  SW s -> 0 <= ds_strstart s -> 0 <= ds_insert s -> 0 <= ds_lookahead s ->
  E = ds_strstart s + ds_lookahead s -> E <= 65536 ->
  (MIN_MATCH <= ds_prev_length s -> 1 <= ds_strstart s /\ ds_prev_length s <= ds_lookahead s + 1) ->
  KX Ins (ds_strstart s + 1) (ds_strstart s + 1 - ds_insert s) E s -> FWQ s ->
  PH3 (fst (sdispatch s)) /\ FWQ (fst (sdispatch s)).
Proof.
  intros s Ins E W S0 I0 L0 EE E16 SL K Q. unfold sdispatch.
  (* the two arms without a winning previous match: one byte forward, lookahead - 1 *)
  match goal with |- PH3 (fst (if ?c then ?A else ?B)) /\ _ => assert (REST : PH3 (fst B) /\ FWQ (fst B)) end.
  { destruct (negb (ds_match_available s =? 0)).
    - (* the held-back byte goes out as a literal *)
      match goal with |- context [tr_tally_lit s ?c] =>
        pose proof (fq_tally_lit s c) as FT; destruct (tr_tally_lit s c) as [t bf] end.
      cbn [fst] in FT.
      assert (FT' : fq (if bf then flush_block_only t 0 else t) = fq s)
        by (destruct bf; [rewrite fq_flush_block_only|]; exact FT).
      cbv beta iota zeta.
      set (t' := if bf then flush_block_only t 0 else t) in *.
      destruct (fq_eqs _ _ FT') as (T1 & T2 & T3 & T4 & T5 & T6 & T7 & T8 & T9).
      match goal with |- context [cs_avail_out (ds_strm ?x)] => set (r := x) end.
      assert (R1 : ds_strstart r = ds_strstart s + 1) by (unfold r; dsr; rewrite T5; reflexivity).
      assert (R2 : ds_lookahead r = ds_lookahead s - 1) by (unfold r; dsr; rewrite T6; reflexivity).
      assert (R3 : ds_insert r = ds_insert s) by (unfold r; dsr; exact T7).
      assert (Pr : PH3 r).
      { exists Ins. apply (KH_of_KX Ins _ _ _ s r K); [unfold khk, r; dsr; rewrite T1, T2, T3, T4; reflexivity
                                                     | rewrite R1; lia | rewrite R1, R3; lia | rewrite R1, R2; lia]. }
      assert (Qr : FWQ r) by (apply (FWQ_le s); [exact Q | rewrite R2; lia | exact R3]).
      destruct (cs_avail_out (ds_strm r) =? 0); cbn [fst]; split; assumption.
    - (* the first byte is held back *)
      cbv zeta. cbn [fst].
      match goal with |- PH3 ?x /\ _ => set (r := x) end.
      assert (R1 : ds_strstart r = ds_strstart s + 1) by reflexivity.
      assert (R2 : ds_lookahead r = ds_lookahead s - 1) by reflexivity.
      assert (R3 : ds_insert r = ds_insert s) by reflexivity.
      split.
      + exists Ins. apply (KH_of_KX Ins _ _ _ s r K); [reflexivity | rewrite R1; lia | rewrite R1, R3; lia
                                                     | rewrite R1, R2; lia].
      + apply (FWQ_le s); [exact Q | rewrite R2; lia | exact R3]. }
  destruct (Z.leb_spec MIN_MATCH (ds_prev_length s)) as [Hp|Hp];
    [destruct (Z.leb_spec (ds_match_length s) (ds_prev_length s)) as [Hq|Hq] |]; cbn [andb].
  - (* the previous match wins *)
    destruct (SL Hp) as (S1 & PL1). unfold MIN_MATCH in Hp.
    assert (P32 : 2 ^ 32 = 4294967296) by reflexivity.
    assert (Emi : wrap32 (ds_strstart s + ds_lookahead s - MIN_MATCH) = E - 3)
      by (unfold MIN_MATCH; rewrite wrap32_id by lia; lia).
    rewrite Emi.
    match goal with |- context [tr_tally_dist s ?d ?l] =>
      pose proof (fq_tally_dist s d l) as FT; pose proof (kp_prev_length _ _ (kp_tr_tally_dist s d l)) as PT;
      destruct (tr_tally_dist s d l) as [t bf] end.
    cbn [fst] in FT, PT.
    assert (PT' : ds_prev_length t = ds_prev_length s) by exact PT.
    destruct (fq_eqs _ _ FT) as (T1 & T2 & T3 & T4 & T5 & T6 & T7 & T8 & T9).
    pose proof (SW_fq s t FT W) as Wt.
    cbv zeta.
    match goal with |- context [deflate_slow_insert _ ?x (E - 3)] => set (b := x) end.
    assert (B1 : ds_prev_length b = ds_prev_length s - 2) by (unfold b; dsr; rewrite PT'; reflexivity).
    assert (B2 : ds_strstart b = ds_strstart s) by (unfold b; dsr; exact T5).
    assert (B3 : ds_lookahead b = ds_lookahead s - (ds_prev_length s - 1))
      by (unfold b; dsr; rewrite T6, PT'; rewrite wrap32_id by lia; reflexivity).
    assert (B4 : ds_insert b = ds_insert s) by (unfold b; dsr; exact T7).
    assert (Kb : KX Ins (ds_strstart b + 1) (ds_strstart b + 1 - ds_insert b) E b).
    { rewrite B2, B4. apply (KX_by _ _ _ _ s); [exact K|]. unfold khk, b. dsr. rewrite T1, T2, T3, T4. reflexivity. }
    assert (Wb : SW b) by (apply (SW_by t); [reflexivity | exact Wt]).
    destruct (slow_insert_kx (Z.to_nat (ds_prev_length b)) b (E - 3) Ins E
                ltac:(rewrite B1, Z2Nat.id by lia; reflexivity) ltac:(rewrite B1; lia) Wb ltac:(rewrite B2; exact S0)
                ltac:(unfold MIN_MATCH; lia) E16 ltac:(rewrite B4; exact I0)
                ltac:(rewrite B4, B2; intros X; unfold FWQ, FWQ0, MIN_MATCH in Q; lia) Kb)
      as (Ins' & Kc & Sc & Lc & Ic).
    set (c := deflate_slow_insert (Z.to_nat (ds_prev_length b)) b (E - 3)) in *.
    match goal with |- context [flush_block ?x 0] => set (r := x) end.
    assert (R1 : ds_strstart r = ds_strstart s + ds_prev_length s - 1) by (unfold r; dsr; rewrite Sc, B1, B2; lia).
    assert (R2 : ds_lookahead r = ds_lookahead s - (ds_prev_length s - 1)) by (unfold r; dsr; rewrite Lc; exact B3).
    assert (R3 : ds_insert r = ds_insert s) by (unfold r; dsr; rewrite Ic; exact B4).
    assert (Pr : PH3 r).
    { exists Ins'. apply (KH_of_KX Ins' _ _ _ c r Kc); [unfold khk, r; dsr; reflexivity | | | ].
      - rewrite R1, Sc, B1, B2. lia.
      - rewrite R1, R3, Sc, Ic, B1, B2, B4. lia.
      - rewrite R1, R2. lia. }
    assert (Qr : FWQ r) by (apply (FWQ_le s); [exact Q | rewrite R2; lia | exact R3]).
    pose proof (fq_after_tally r bf) as FA.
    split; [exact (PH3_fq _ _ FA Pr) | exact (FWQ_fq _ _ FA Qr)].
  - (* the current match is longer: as with no previous match *)
    exact REST.
  - exact REST.
Qed.

(** slow_p1, from a state with its sizes and ranges and the spine's fact on the previous match *)
Lemma slow_p1_k : forall ws hs s, fw_wf ws hs s -> (exists k, 0 <= k /\ ws = 2 ^ k) ->
  (MIN_MATCH <= ds_match_length s -> 1 <= ds_strstart s /\ ds_match_length s <= ds_lookahead s + 1) ->
  PH3 s -> FWQ s ->
  PH3 (fst (slow_p1 s)) /\ FWQ (fst (slow_p1 s)).
Proof.
  intros ws hs s HW POW SL (Ins & K) Q.
  pose proof (SW_of_wf ws hs s HW POW) as W.
  pose proof (wf_ins _ _ _ HW) as Vins. pose proof (wf_sl _ _ _ HW) as Vsl. pose proof (wf_wsr _ _ _ HW) as Lws.
  pose proof (wf_look _ _ _ HW) as Vlook.
  destruct (slow_front_k s Ins (ds_strstart s + ds_lookahead s) W ltac:(lia) ltac:(lia) eq_refl ltac:(lia) K Q)
    as (Ins4 & K4 & W4 & S4 & L4 & I4 & P4).
  rewrite DeflInvSlow2.slow_p1_front.
  set (s4 := DeflInvSlow2.slow_front s) in *.
  apply (sdispatch_k s4 Ins4 (ds_strstart s + ds_lookahead s) W4).
  - rewrite S4. lia.
  - rewrite I4. lia.
  - rewrite L4. lia.
  - rewrite S4, L4. reflexivity.
  - lia.
  - rewrite P4, S4, L4. exact SL.
  - rewrite S4, I4. exact K4.
  - apply (FWQ_le s); [exact Q | rewrite L4; lia | exact I4].
Qed.

(* ===================================================================== *)
(** ** one pass, the loop, deflate_slow: the model invariant of every loop state from the spine *)
Section SLOWK.
  Variables (ws hs PBL ILEN OCAP tot0 : Z).
  Hypothesis TS : tfb_safe_stmt.
  Hypothesis TR : tfb_room_stmt.
  Hypothesis HPBL : 512 <= PBL.
  Variable flush : Z.
  Hypothesis Hflush : 0 <= flush <= 5.

  Let DRUN rm hb fz := drunR rm hb fz ws hs PBL ILEN OCAP tot0.

  (** the spine's fact on the previous match, at a loop state *)
  Lemma drun_slf : forall s, DRUN 3 0 true s -> 4 <= ds_level s -> lz_strat s ->
    MIN_MATCH <= ds_match_length s -> 1 <= ds_strstart s /\ ds_match_length s <= ds_lookahead s + 1.
  Proof.
    intros s D Hlv Hst Hm. pose proof D as [[C I CL Ews Ehs Epbl Sst Swr Slz Sfl] P0 PO0].
    destruct (di_slow _ _ _ _ I eq_refl Hlv Hst Hm) as (A & _ & B). split; [exact A | exact B].
  Qed.

  Lemma strip_k : forall s, DRUN 3 0 true s -> 4 <= ds_level s -> lz_strat s -> PH3 s -> FWQ s ->
    PH3 (fst (deflate_slow_body s flush)) /\ FWQ (fst (deflate_slow_body s flush)).
  Proof.
    intros s D Hlv Hst P Q.
    destruct (ZdPhFastU.drun_wf ws hs PBL ILEN OCAP tot0 3 true s ltac:(lia) D) as (WF & POW & Hhm & Hih).
    rewrite deflate_slow_body_eq.
    destruct (Z.ltb_spec (ds_lookahead s) MIN_LOOKAHEAD) as [Hl|Hl].
    - (* fill_window first; the spine's invariant of the filled state *)
      pose proof (fill_window_ph3 ws hs s WF Hl Hhm Hih POW P) as P1.
      pose proof (fill_window_q ws hs s WF Hl Hhm Hih POW Q) as Q1.
      assert (Wd : dwin 3 true ws hs ILEN s) by (eapply DeflInvFast.drun_dwin; exact D).
      pose proof (fw_run _ _ _ _ _ _ Wd Hl) as FR. cbv zeta in FR. destruct FR as (W1 & Z1 & _).
      assert (D1 : DRUN 3 0 true (fill_window s))
        by (unfold DRUN in *; eapply DeflInvFast.dwin_drun; [exact D | exact W1 | exact Z1]).
      pose proof (dwin_fw_wf _ _ _ _ _ _ W1) as WF1.
      assert (Hlv1 : 4 <= ds_level (fill_window s)) by (rewrite (fw_level _ _ Z1); exact Hlv).
      assert (Hst1 : lz_strat (fill_window s)) by (unfold lz_strat; rewrite (fw_strategy _ _ Z1); exact Hst).
      pose proof (drun_slf (fill_window s) D1 Hlv1 Hst1) as SL1.
      cbv zeta.
      set (s1 := fill_window s) in *.
      destruct ((ds_lookahead s1 <? MIN_LOOKAHEAD) && (flush =? Z_NO_FLUSH)); [cbn [fst]; split; assumption|].
      destruct (Z.eqb_spec (ds_lookahead s1) 0) as [E0|E0]; [cbn [fst]; split; assumption|].
      exact (slow_p1_k ws hs s1 WF1 POW SL1 P1 Q1).
    - exact (slow_p1_k ws hs s WF POW (drun_slf s D Hlv Hst) P Q).
  Qed.

  Lemma sloop_k : forall n s, DRUN 3 0 true s -> 4 <= ds_level s -> lz_strat s ->
    DeflInvFast.lzm s < Z.of_nat n -> PH3 s -> FWQ s ->
    PH3 (fst (deflate_slow_loop n s flush)) /\ FWQ (fst (deflate_slow_loop n s flush)).
  Proof.
    induction n as [|n IH]; intros s D Hlv Hst HM P Q.
    { cbn [deflate_slow_loop fst]. split; assumption. }
    rewrite deflate_slow_loop_step.
    first [ pose proof (DeflInvSlow2.strip_run ws hs PBL ILEN OCAP tot0 TS TR HPBL flush Hflush s D Hlv Hst) as [_ TP]
          | pose proof (DeflInvSlow2.strip_run ws hs PBL ILEN OCAP tot0 TS TR HPBL flush s D Hlv Hst) as [_ TP] ].
    pose proof (strip_k s D Hlv Hst P Q) as [P1 Q1].
    destruct (deflate_slow_body s flush) as [s1 o]. cbn [fst] in P1, Q1.
    destruct TP as [[EL ES] TP].
    destruct o as [| |bs]; cbn [fst]; [| split; assumption | split; assumption].
    destruct TP as [D1 M1].
    apply (IH s1 D1); [rewrite EL; exact Hlv | unfold lz_strat; rewrite ES; exact Hst
                      | rewrite Nat2Z.inj_succ in HM; lia | exact P1 | exact Q1].
  Qed.

  (** deflate_slow keeps the three-bound fact and FWQ *)
  Theorem slow_k : forall s, DRUN 3 0 true s -> 4 <= ds_level s -> lz_strat s -> PH3 s -> FWQ s ->
    PH3 (fst (deflate_slow s flush)) /\ FWQ (fst (deflate_slow s flush)).
  Proof.
    intros s D Hlv Hst P Q. unfold deflate_slow.
    pose proof D as [[C I CL _ _ _ _ _ _ _] _ _].
    assert (HM : DeflInvFast.lzm s < Z.of_nat (lz_fuel s)).
    { unfold lz_fuel, DeflInvFast.lzm. pose proof (di_look _ _ _ _ I). pose proof (dc_ai _ _ _ _ CL).
      rewrite Z2Nat.id by lia. lia. }
    pose proof (sloop_k (lz_fuel s) s D Hlv Hst HM P Q) as [P1 Q1].
    first [ pose proof (DeflInvSlow2.sloop_run ws hs PBL ILEN OCAP tot0 TS TR HPBL flush Hflush (lz_fuel s) s D Hlv
                          Hst HM) as [_ LP]
          | pose proof (DeflInvSlow2.sloop_run ws hs PBL ILEN OCAP tot0 TS TR HPBL flush (lz_fuel s) s D Hlv Hst HM)
              as [_ LP] ].
    destruct (deflate_slow_loop (lz_fuel s) s flush) as [s1 r]. cbn [fst] in P1, Q1.
    destruct LP as (EL & ES & LP).
    destruct r as [bs|]; [cbn [fst]; split; assumption|].
    destruct LP as (D1 & L1 & NF).
    (* the loop broke with lookahead = 0: the held-back literal, insert := min(strstart, MIN_MATCH - 1), the tail *)
    cbv zeta.
    match goal with |- context [set_insert ?x _] => set (s2 := x) end.
    assert (F2 : fq s2 = fq s1).
    { unfold s2. destruct (negb (ds_match_available s1 =? 0)); [| reflexivity].
      match goal with |- context [tr_tally_lit s1 ?c] =>
        pose proof (fq_tally_lit s1 c) as FT; destruct (tr_tally_lit s1 c) as [t bf] end.
      cbn [fst] in FT. transitivity (fq t); [destruct t; reflexivity | exact FT]. }
    pose proof (PH3_fq _ _ F2 P1) as P1'. pose proof (FWQ_fq _ _ F2 Q1) as Q1'.
    destruct (fq_eqs _ _ F2) as (_ & _ & _ & _ & _ & L2 & _).
    assert (L1' : ds_lookahead s2 = 0) by (rewrite L2; exact L1).
    set (v := if ds_strstart s2 <? MIN_MATCH - 1 then ds_strstart s2 else MIN_MATCH - 1).
    assert (P2 : PH3 (set_insert s2 v)).
    { destruct P1' as (Ins & HC & HB & HE). exists Ins.
      assert (X0 : forall p, Ins p -> 0 <= p < ds_strstart s2) by exact (proj1 HC).
      unfold KH, KX. dsr. split; [exact HC | split; [| exact HE]].
      intros p Hp. pose proof (HE p Hp) as B3. pose proof (X0 p Hp) as B0. rewrite L1' in B3.
      unfold v. unfold MIN_MATCH in *. destruct (Z.ltb_spec (ds_strstart s2) (3 - 1)); lia. }
    assert (Q2 : FWQ (set_insert s2 v)).
    { unfold FWQ. left. dsr. rewrite L1'. unfold MIN_MATCH. lia. }
    pose proof (fq_deflate_tail (set_insert s2 v) flush) as FT.
    split; [exact (PH3_fq _ _ FT P2) | exact (FWQ_fq _ _ FT Q2)].
  Qed.
End SLOWK.
