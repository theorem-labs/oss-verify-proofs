(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * GzDA.AI_Lz: deflate_fast and deflate_slow use all their input unless the output fills

    [fast_ai] / [slow_ai]: on the kit's loop invariant at a call ([RefDeflSafeL2.FTI], [RefDeflSafeL5.STI]), the
    result is [AI_Gen.BAI]: it asks for more with the output full, or it used all its input.  Each loop exit is read
    off the body: fill_window leaves lookahead below MIN_LOOKAHEAD only with the input used up
    ([RefDeflSafeL2.DC_fill_window]), and a block flush asks for more only with the output full.  The kit's step
    lemmas carry the invariant and the measure between iterations. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.Deflate ubsan_halts.Z.DeflateSafe ubsan_halts.Z.FillWinModel ubsan_halts.Z.RefDeflateRel
  ubsan_halts.Z.RefDeflFast6 ubsan_halts.Z.RefDeflSlow2 ubsan_halts.Z.RefDeflSlow3 ubsan_halts.Z.RefDeflSlow6
  ubsan_halts.Z.RefDeflSafeF ubsan_halts.Z.RefDeflSafeI1 ubsan_halts.Z.RefDeflSafeI2 ubsan_halts.Z.RefDeflSafeL2
  ubsan_halts.Z.RefDeflSafeL5 ubsan_halts.Z.RefDeflSafeI6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.GzDA.AI_Gen.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section Lz.
  Variables (c0 : cstrm) (s0 : deflate_state) (flush : Z).
  Hypothesis HC0 : C0OK' c0.
  Let HC0w : C0OK c0 := c0'_ok _ HC0.

  (** the fill step's exits: both leave the input used up *)
  Lemma st_fill_ai : forall s, DC c0 s -> dmode s <> 0 -> ds_status s <> FINISH_STATE ->
    match snd (st_fill s flush) with
    | Some (LRet _) | Some LBreak => cs_avail_in (ds_strm (fst (st_fill s flush))) = 0
    | _ => True
    end.
  Proof.
    intros s HDC Hm Hst. unfold st_fill.
    destruct (Z.ltb_spec (ds_lookahead s) MIN_LOOKAHEAD) as [Hlt|Hge]; [| exact I].
    pose proof (DC_fill_window c0 s HC0w HDC Hm Hst Hlt) as FW. cbv zeta in FW |- *.
    destruct FW as (_ & _ & _ & _ & _ & _ & HX & _).
    set (X := fill_window s) in *. clearbody X.
    destruct (Z.ltb_spec (ds_lookahead X) MIN_LOOKAHEAD) as [L1|L1].
    - destruct (flush =? Z_NO_FLUSH); cbn [andb fst snd]; [exact (proj1 (HX L1))|].
      destruct (ds_lookahead X =? 0); cbn [fst snd]; [exact (proj1 (HX L1)) | exact I].
    - cbn [andb]. destruct (Z.eqb_spec (ds_lookahead X) 0) as [E0|E0]; cbn [fst snd]; [| exact I].
      exfalso. unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in L1. lia.
  Qed.

  (** ** deflate_fast *)

  Lemma fast_exit : forall s, FTI c0 s0 s ->
    match snd (st_body s flush) with
    | LBreak => cs_avail_in (ds_strm (fst (st_body s flush))) = 0
    | LRet _ => cs_avail_out (ds_strm (fst (st_body s flush))) = 0 \/ cs_avail_in (ds_strm (fst (st_body s flush))) = 0
    | LCont => True
    end.
  Proof.
    intros s HF. pose proof HF as (HDC & _ & _ & Hm & Hst & _).
    pose proof (st_fill_ai s HDC ltac:(rewrite Hm; lia) Hst) as FI.
    rewrite st_body_eq2. destruct (snd (st_fill s flush)) as [o|] eqn:Eo; cbn [fst snd].
    - destruct o as [| |bs]; [exact I | exact FI | right; exact FI].
    - unfold st_rest.
      match goal with |- context [st_bflush ?a ?b] => pose proof (ex_st_bflush a b) as B; destruct (st_bflush a b) as [r o] end.
      cbn [fst snd] in B |- *. destruct o; [exact I | destruct B | left; exact B].
  Qed.

  Lemma fast_loop_ai : forall fuel s, FTI c0 s0 s -> lz_meas s < Z.of_nat fuel ->
    match snd (deflate_fast_loop fuel s flush) with
    | None => cs_avail_in (ds_strm (fst (deflate_fast_loop fuel s flush))) = 0
    | Some _ => cs_avail_out (ds_strm (fst (deflate_fast_loop fuel s flush))) = 0
                \/ cs_avail_in (ds_strm (fst (deflate_fast_loop fuel s flush))) = 0
    end.
  Proof.
    induction fuel as [|f IH]; intros s HI Hmz.
    { exfalso. pose proof (FTI_facts c0 s0 s HI) as (D & _ & V & _). pose proof (sv_ain _ _ V). pose proof (df_look _ D).
      unfold lz_meas in Hmz. cbn [Z.of_nat] in Hmz. lia. }
    rewrite loop_step. pose proof (fast_step c0 s0 flush HC0 FB_CALL_ok s HI) as [_ HC]. pose proof (fast_exit s HI) as X.
    destruct (snd (st_body s flush)); cbn [fst snd].
    - destruct HC as [HI' Hm']. exact (IH _ HI' ltac:(lia)).
    - exact X.
    - exact X.
  Qed.

  Theorem fast_ai : FTI c0 s0 s0 -> BAI (deflate_fast s0 flush).
  Proof.
    intros HF. pose proof HF as (HDC & _). pose proof HDC as [[D X] V].
    assert (Hmz : 0 <= lz_meas s0) by (unfold lz_meas; pose proof (df_look _ D); pose proof (sv_ain _ _ V); lia).
    pose proof (fast_loop_ai (lz_fuel s0) s0 HF (lz_fuel_meas s0 Hmz)) as LP.
    pose proof (nm_fast_loop (lz_fuel s0) s0 flush) as NM.
    rewrite deflate_fast_eq. destruct (deflate_fast_loop (lz_fuel s0) s0 flush) as [L [bs|]]; cbn [fst snd] in LP, NM |- *.
    - rewrite (NM bs eq_refl). unfold BAI; cbn [fst snd]. destruct LP as [A|A]; [left; split; [reflexivity | exact A] | right; exact A].
    - unfold BAI. right. rewrite ai_tail. unfold tail_st. dsred. exact LP.
  Qed.

  (** ** deflate_slow *)

  Lemma ex_st_decide : forall s,
    match snd (st_decide s) with
    | LRet _ => cs_avail_out (ds_strm (fst (st_decide s))) = 0 | LBreak => False | LCont => True
    end.
  Proof.
    intros s. unfold st_decide. destruct (dist_cond s); [apply ex_st_bflush|].
    destruct (negb _).
    - unfold st_slit. destruct (tr_tally_lit _ _) as [s1 b1]. cbv zeta.
      match goal with |- context [cs_avail_out (ds_strm ?x) =? 0] => set (S3 := x); clearbody S3 end.
      destruct (Z.eqb_spec (cs_avail_out (ds_strm S3)) 0) as [A|A]; cbn [fst snd]; [exact A | exact I].
    - unfold st_avail. cbn [snd]. exact I.
  Qed.

  Lemma slow_exit : forall s, STI c0 s0 s ->
    match snd (st_sbody s flush) with
    | LBreak => cs_avail_in (ds_strm (fst (st_sbody s flush))) = 0
    | LRet _ => cs_avail_out (ds_strm (fst (st_sbody s flush))) = 0 \/ cs_avail_in (ds_strm (fst (st_sbody s flush))) = 0
    | LCont => True
    end.
  Proof.
    intros s HS. pose proof HS as (HDC & _ & _ & Hm & Hst & _).
    pose proof (st_fill_ai s HDC ltac:(rewrite Hm; lia) Hst) as FI.
    unfold st_sbody. destruct (snd (st_fill s flush)) as [o|] eqn:Eo; cbn [fst snd].
    - destruct o as [| |bs]; [exact I | exact FI | right; exact FI].
    - unfold st_srest.
      match goal with |- context [st_decide ?a] => pose proof (ex_st_decide a) as B; destruct (st_decide a) as [r o] end.
      cbn [fst snd] in B |- *. destruct o; [exact I | destruct B | left; exact B].
  Qed.

  Lemma slow_loop_ai : forall fuel s, STI c0 s0 s -> lz_meas s < Z.of_nat fuel ->
    match snd (deflate_slow_loop fuel s flush) with
    | None => cs_avail_in (ds_strm (fst (deflate_slow_loop fuel s flush))) = 0
    | Some _ => cs_avail_out (ds_strm (fst (deflate_slow_loop fuel s flush))) = 0
                \/ cs_avail_in (ds_strm (fst (deflate_slow_loop fuel s flush))) = 0
    end.
  Proof.
    induction fuel as [|f IH]; intros s HI Hmz.
    { exfalso. pose proof (STI_facts c0 s0 s HI) as (D & _ & V & _). pose proof (sv_ain _ _ V). pose proof (df_look _ D).
      unfold lz_meas in Hmz. cbn [Z.of_nat] in Hmz. lia. }
    rewrite sloop_step'. pose proof (sstep c0 s0 flush HC0 FB_CALL_ok s HI) as [_ HC]. pose proof (slow_exit s HI) as X.
    destruct (snd (st_sbody s flush)); cbn [fst snd].
    - destruct HC as [HI' Hm']. exact (IH _ HI' ltac:(lia)).
    - exact X.
    - exact X.
  Qed.

  Theorem slow_ai : STI c0 s0 s0 -> BAI (deflate_slow s0 flush).
  Proof.
    intros HS. pose proof HS as (HDC & _). pose proof HDC as [[D X] V].
    assert (Hmz : 0 <= lz_meas s0) by (unfold lz_meas; pose proof (df_look _ D); pose proof (sv_ain _ _ V); lia).
    pose proof (slow_loop_ai (lz_fuel s0) s0 HS (lz_fuel_meas s0 Hmz)) as LP.
    pose proof (nm_slow_loop (lz_fuel s0) s0 flush) as NM.
    rewrite deflate_slow_eq. destruct (deflate_slow_loop (lz_fuel s0) s0 flush) as [L [bs|]]; cbn [fst snd] in LP, NM |- *.
    - rewrite (NM bs eq_refl). unfold BAI; cbn [fst snd]. destruct LP as [A|A]; [left; split; [reflexivity | exact A] | right; exact A].
    - unfold BAI. right. cbv zeta. rewrite ai_tail. unfold tail_st. dsred.
      destruct (negb _); [unfold break1_st, slit1; cbv zeta; dsred|]; exact LP.
  Qed.
End Lz.
