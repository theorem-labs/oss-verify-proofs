(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * GzDA.AI_Hr: deflate_huff and deflate_rle use all their input unless the output fills

    [huff_ai] / [rle_ai]: on the kit's loop invariant at a call ([RefDeflSafeL3.HTI], [RefDeflSafeL4.RTI]), the
    result is [AI_Gen.BAI], as for fast and slow in [GzDA.AI_Lz]: both modes refill below MIN_LOOKAHEAD (huff at
    lookahead 0, rle at MAX_MATCH or less), so a fill exit has the input used up. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.Deflate ubsan_halts.Z.DeflateSafe ubsan_halts.Z.FillWinModel ubsan_halts.Z.RefDeflateRel
  ubsan_halts.Z.RefDeflSafeF ubsan_halts.Z.RefDeflSafeI1 ubsan_halts.Z.RefDeflSafeI2 ubsan_halts.Z.RefDeflSafeL2
  ubsan_halts.Z.RefDeflSafeL3 ubsan_halts.Z.RefDeflSafeL4 ubsan_halts.Z.RefDeflSafeI6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.GzDA.AI_Gen.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section Hr.
  Variables (c0 : cstrm) (s0 : deflate_state) (flush : Z).
  Hypothesis HC0 : C0OK' c0.
  Let HC0w : C0OK c0 := c0'_ok _ HC0.

  (** ** deflate_huff *)

  Lemma hf_fill_ai : forall s, DC c0 s -> dmode s <> 0 -> ds_status s <> FINISH_STATE ->
    match snd (hf_fill s flush) with
    | Some (LRet _) | Some LBreak => cs_avail_in (ds_strm (fst (hf_fill s flush))) = 0
    | _ => True
    end.
  Proof.
    intros s HDC Hm Hst. unfold hf_fill.
    destruct (Z.eqb_spec (ds_lookahead s) 0) as [H0|H0]; [| exact I].
    pose proof (DC_fill_window c0 s HC0w HDC Hm Hst ltac:(rewrite H0; unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH; lia)) as FW.
    cbv zeta in FW |- *. destruct FW as (_ & _ & _ & _ & _ & _ & HX & _).
    set (X := fill_window s) in *. clearbody X.
    destruct (Z.eqb_spec (ds_lookahead X) 0) as [L0|L0]; cbn [fst snd]; [| exact I].
    assert (L1 : ds_lookahead X < MIN_LOOKAHEAD) by (rewrite L0; unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH; lia).
    destruct (flush =? Z_NO_FLUSH); cbn [fst snd]; exact (proj1 (HX L1)).
  Qed.

  Lemma huff_exit : forall s, HTI c0 s0 s ->
    match snd (hf_body s flush) with
    | LBreak => cs_avail_in (ds_strm (fst (hf_body s flush))) = 0
    | LRet _ => cs_avail_out (ds_strm (fst (hf_body s flush))) = 0 \/ cs_avail_in (ds_strm (fst (hf_body s flush))) = 0
    | LCont => True
    end.
  Proof.
    intros s HF. pose proof HF as (HDC & _ & _ & Hm & Hst & _).
    pose proof (hf_fill_ai s HDC ltac:(rewrite Hm; lia) Hst) as FI.
    rewrite hf_body_eq3. destruct (snd (hf_fill s flush)) as [o|] eqn:Eo; cbn [fst snd].
    - destruct o as [| |bs]; [exact I | exact FI | right; exact FI].
    - match goal with |- context [st_bflush0 ?a ?b] => pose proof (ex_st_bflush0 a b) as B; destruct (st_bflush0 a b) as [r o] end.
      cbn [fst snd] in B |- *. destruct o; [exact I | destruct B | left; exact B].
  Qed.

  Lemma huff_loop_ai : forall fuel s, HTI c0 s0 s -> lz_meas s < Z.of_nat fuel ->
    match snd (deflate_huff_loop fuel s flush) with
    | None => cs_avail_in (ds_strm (fst (deflate_huff_loop fuel s flush))) = 0
    | Some _ => cs_avail_out (ds_strm (fst (deflate_huff_loop fuel s flush))) = 0
                \/ cs_avail_in (ds_strm (fst (deflate_huff_loop fuel s flush))) = 0
    end.
  Proof.
    induction fuel as [|f IH]; intros s HI Hmz.
    { exfalso. pose proof (HTI_facts c0 s0 s HI) as (D & _ & V & _). pose proof (sv_ain _ _ V). pose proof (df_look _ D).
      unfold lz_meas in Hmz. cbn [Z.of_nat] in Hmz. lia. }
    rewrite hloop_step. pose proof (huff_step c0 s0 flush HC0 FB_CALL_ok s HI) as [_ HC]. pose proof (huff_exit s HI) as X.
    destruct (snd (hf_body s flush)); cbn [fst snd].
    - destruct HC as [HI' Hm']. exact (IH _ HI' ltac:(lia)).
    - exact X.
    - exact X.
  Qed.

  Theorem huff_ai : HTI c0 s0 s0 -> BAI (deflate_huff s0 flush).
  Proof.
    intros HF. pose proof HF as (HDC & _). pose proof HDC as [[D X] V].
    assert (Hmz : 0 <= lz_meas s0) by (unfold lz_meas; pose proof (df_look _ D); pose proof (sv_ain _ _ V); lia).
    pose proof (huff_loop_ai (lz_fuel s0) s0 HF (lz_fuel_meas s0 Hmz)) as LP.
    pose proof (nm_huff_loop (lz_fuel s0) s0 flush) as NM.
    unfold deflate_huff. destruct (deflate_huff_loop (lz_fuel s0) s0 flush) as [L [bs|]]; cbn [fst snd] in LP, NM |- *.
    - rewrite (NM bs eq_refl). unfold BAI; cbn [fst snd]. destruct LP as [A|A]; [left; split; [reflexivity | exact A] | right; exact A].
    - unfold BAI. right. rewrite ai_tail. dsred. exact LP.
  Qed.

  (** ** deflate_rle *)

  Lemma rl_fill_ai : forall s, DC c0 s -> dmode s <> 0 -> ds_status s <> FINISH_STATE ->
    match snd (rl_fill s flush) with
    | Some (LRet _) | Some LBreak => cs_avail_in (ds_strm (fst (rl_fill s flush))) = 0
    | _ => True
    end.
  Proof.
    intros s HDC Hm Hst. unfold rl_fill.
    destruct (Z.leb_spec (ds_lookahead s) MAX_MATCH) as [Hle|Hgt]; [| exact I].
    pose proof (DC_fill_window c0 s HC0w HDC Hm Hst ltac:(unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *; lia)) as FW.
    cbv zeta in FW |- *. destruct FW as (_ & _ & _ & _ & _ & _ & HX & _).
    set (X := fill_window s) in *. clearbody X.
    destruct (Z.leb_spec (ds_lookahead X) MAX_MATCH) as [L1|L1].
    - assert (L2 : ds_lookahead X < MIN_LOOKAHEAD) by (unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *; lia).
      destruct (flush =? Z_NO_FLUSH); cbn [andb fst snd]; [exact (proj1 (HX L2))|].
      destruct (ds_lookahead X =? 0); cbn [fst snd]; [exact (proj1 (HX L2)) | exact I].
    - cbn [andb]. destruct (Z.eqb_spec (ds_lookahead X) 0) as [E0|E0]; cbn [fst snd]; [| exact I].
      exfalso. unfold MAX_MATCH in L1. lia.
  Qed.

  Lemma rle_exit : forall s, RTI c0 s0 s ->
    match snd (rl_body s flush) with
    | LBreak => cs_avail_in (ds_strm (fst (rl_body s flush))) = 0
    | LRet _ => cs_avail_out (ds_strm (fst (rl_body s flush))) = 0 \/ cs_avail_in (ds_strm (fst (rl_body s flush))) = 0
    | LCont => True
    end.
  Proof.
    intros s HF. pose proof HF as (HDC & _ & _ & Hm & Hst & _).
    pose proof (rl_fill_ai s HDC ltac:(rewrite Hm; lia) Hst) as FI.
    rewrite rl_body_eq3. destruct (snd (rl_fill s flush)) as [o|] eqn:Eo; cbn [fst snd].
    - destruct o as [| |bs]; [exact I | exact FI | right; exact FI].
    - match goal with |- context [st_bflush0 ?a ?b] => pose proof (ex_st_bflush0 a b) as B; destruct (st_bflush0 a b) as [r o] end.
      cbn [fst snd] in B |- *. destruct o; [exact I | destruct B | left; exact B].
  Qed.

  Lemma rle_loop_ai : forall fuel s, RTI c0 s0 s -> lz_meas s < Z.of_nat fuel ->
    match snd (deflate_rle_loop fuel s flush) with
    | None => cs_avail_in (ds_strm (fst (deflate_rle_loop fuel s flush))) = 0
    | Some _ => cs_avail_out (ds_strm (fst (deflate_rle_loop fuel s flush))) = 0
                \/ cs_avail_in (ds_strm (fst (deflate_rle_loop fuel s flush))) = 0
    end.
  Proof.
    induction fuel as [|f IH]; intros s HI Hmz.
    { exfalso. pose proof (RTI_facts c0 s0 s HI) as (D & _ & V & _). pose proof (sv_ain _ _ V). pose proof (df_look _ D).
      unfold lz_meas in Hmz. cbn [Z.of_nat] in Hmz. lia. }
    rewrite rloop_step. pose proof (rle_step c0 s0 flush HC0 FB_CALL_ok s HI) as [_ HC]. pose proof (rle_exit s HI) as X.
    destruct (snd (rl_body s flush)); cbn [fst snd].
    - destruct HC as [HI' Hm']. exact (IH _ HI' ltac:(lia)).
    - exact X.
    - exact X.
  Qed.

  Theorem rle_ai : RTI c0 s0 s0 -> BAI (deflate_rle s0 flush).
  Proof.
    intros HF. pose proof HF as (HDC & _). pose proof HDC as [[D X] V].
    assert (Hmz : 0 <= lz_meas s0) by (unfold lz_meas; pose proof (df_look _ D); pose proof (sv_ain _ _ V); lia).
    pose proof (rle_loop_ai (lz_fuel s0) s0 HF (lz_fuel_meas s0 Hmz)) as LP.
    pose proof (nm_rle_loop (lz_fuel s0) s0 flush) as NM.
    unfold deflate_rle. destruct (deflate_rle_loop (lz_fuel s0) s0 flush) as [L [bs|]]; cbn [fst snd] in LP, NM |- *.
    - rewrite (NM bs eq_refl). unfold BAI; cbn [fst snd]. destruct LP as [A|A]; [left; split; [reflexivity | exact A] | right; exact A].
    - unfold BAI. right. rewrite ai_tail. dsred. exact LP.
  Qed.
End Hr.
