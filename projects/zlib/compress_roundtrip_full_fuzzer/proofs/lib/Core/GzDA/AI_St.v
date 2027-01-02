(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * GzDA.AI_St: deflate_stored uses all its input unless the output fills

    [stored_ai]: on the kit's invariant [RefDeflSafeL0.SI] at a call, with gzio's sizes (w_size 32768,
    lit_bufsize 16384, so min_block = 32768) and avail_in below 2^31, the result is [AI_Gen.BAI].  The direct-copy
    loop ends ([loop_ai]) with its last block taking all the input, or broken: the output is short of a header, or
    the block would be under min_block.  After it the window takes what input it can.  If input is left, the window
    is full, so at least w_size bytes sit unsent after block_start, and the final stored block (at least min_block
    bytes plus its header) is more than the output had room for when the loop broke: the output fills.  If the
    loop broke because all the input (with the window's unsent bytes) was under min_block, it all fits the window. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.Deflate ubsan_halts.Z.DeflateSafe ubsan_halts.Z.FillWinModel ubsan_halts.Z.FlushBlockModel
  ubsan_halts.Z.TrSmallModel ubsan_halts.Z.SendModel ubsan_halts.Z.RefDeflateRel ubsan_halts.Z.RefDeflFastM
  ubsan_halts.Z.RefDeflSafeI1 ubsan_halts.Z.RefDeflSafeI2 ubsan_halts.Z.RefDeflSafeS ubsan_halts.Z.RefDeflStored2
  ubsan_halts.Z.RefDeflStored4 ubsan_halts.Z.RefDeflStored5 ubsan_halts.Z.RefDeflStored6 ubsan_halts.Z.RefDeflStored7
  ubsan_halts.Z.RefDeflSafeL0 ubsan_halts.Z.DeflateTaintBits ubsan_halts.Z.RefDeflProgress.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.GzDA.AI_Gen.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(** flush_pending empties the output when the pending bytes cover it *)
Lemma fp_full : forall X, 0 <= cs_avail_out (ds_strm X) -> 0 <= ds_pending X -> ds_pending X + 2 < 2 ^ 32 ->
  cs_avail_out (ds_strm X) <= ds_pending X -> cs_avail_out (ds_strm (flush_pending X)) = 0.
Proof.
  intros X A0 P0 P32 Hle.
  pose proof (flush_pending_shape X A0 P0 P32) as SH. cbv zeta in SH. destruct SH as (po & st & E & _ & _ & _ & Eao & _).
  pose proof (bi_flush_pending_le X) as BL.
  rewrite E. dsred. rewrite Eao. lia.
Qed.

(** a stored block adds its header and its bytes to pending *)
Lemma tsb_pending : forall X buf len last, 0 <= ds_bi_valid X <= 16 -> 0 <= ds_bi_buf X < 2 ^ 16 ->
  ds_pending (tr_stored_block X buf len last) = ds_pending X + sb_hdr X + len.
Proof.
  intros X buf len last Hbv Hbb. rewrite (tr_stored_block_eq X buf len last Hbv Hbb), tsb_tail_pending.
  pose proof (sb_hdr_eq' X Hbv) as E. lia.
Qed.

(** [RefDeflProgress.slide3_bs] with the returned room *)
Lemma slide3_bs2 : forall t have,
  let r := st_slide3 t have in
  (fst r = t /\ snd r = have /\ ((have <? cs_avail_in (ds_strm t)) && (ds_w_size t <=? ds_block_start t)) = false)
  \/ (snd r = wrap32 (have + ds_w_size t) /\ ds_block_start (fst r) = ds_block_start t - ds_w_size t
      /\ ((have <? cs_avail_in (ds_strm t)) && (ds_w_size t <=? ds_block_start t)) = true).
Proof.
  intros t have r. subst r. unfold st_slide3.
  destruct ((have <? cs_avail_in (ds_strm t)) && (ds_w_size t <=? ds_block_start t)) eqn:C.
  - right. cbv zeta. cbn [fst snd]. dsred. split; [| split; [| reflexivity]].
    + destruct (ds_matches t <? 2); dsred; reflexivity.
    + destruct (ds_matches t <? 2); dsred; destruct (ds_strstart t - ds_w_size t <? ds_insert t); dsred; reflexivity.
  - left. cbn [fst snd]. repeat split; reflexivity.
Qed.

Lemma hdr_le6 : forall X, 0 <= ds_bi_valid X <= 7 -> 5 <= sb_hdr X <= 6.
Proof.
  intros X H. destruct (sb_hdr_eq X ltac:(lia)) as [E _]. rewrite E. change (2 ^ 3) with 8.
  Z.to_euclidean_division_equations. lia.
Qed.

Section StoredAI.
  Variables (c0 : cstrm) (s0 : deflate_state) (flush : Z).
  Hypothesis HC0 : C0OK' c0.
  Let HC0w : C0OK c0 := c0'_ok _ HC0.
  Local Notation SI := (RefDeflSafeL0.SI c0 s0).

  (** a loop trip whose block is the last takes all the input *)
  Lemma trip_ai : forall t mb, SI t -> sb_broke t flush mb = false -> cs_avail_in (ds_strm t) < 2 ^ 31 ->
    sb_lastv t flush <> 0 -> cs_avail_in (ds_strm (st_trip t flush)) = 0.
  Proof.
    intros t mb HS Hb Hai31 Hlv. pose proof HS as (HDC & HK & Hm & Hst & Ho & Hp).
    pose proof (SI_facts c0 s0 HC0 t HS) as (D & X & V & Sw & Sl & Epbs & Hl0 & Hbs & Hsn & Hmt & Hstr & Ewsz & Hwr & Hpo & Hbv & Hbb & Hao & Hai & Hins & Hinsw & Hhw).
    unfold sb_broke in Hb. apply Bool.orb_false_iff in Hb. destruct Hb as [Hb _]. apply Z.ltb_ge in Hb.
    pose proof (sb_len_range t ltac:(clear - Hai; lia) Hb) as (Rl1 & Rl2 & Rl3).
    assert (Eleft : sb_left t = ds_strstart t - ds_block_start t) by (unfold sb_left; apply wrap32_id; clear - Hbs Hstr Sw; lia).
    assert (Elv : sb_len t = sb_left t + cs_avail_in (ds_strm t)).
    { unfold sb_lastv in Hlv.
      destruct ((flush =? Z_FINISH) && (sb_len t =? wrap32 (sb_left t + cs_avail_in (ds_strm t)))) eqn:C; [| exfalso; exact (Hlv eq_refl)].
      apply andb_prop in C as [_ C]. apply Z.eqb_eq in C. rewrite C. apply wrap32_id. rewrite Eleft. clear - Hbs Hstr Sw Hai Hai31; lia. }
    unfold st_trip.
    pose proof (emit_stage c0 s0 flush HC0 t HS Hb) as E. cbv zeta in E. destruct E as (HS3 & _ & ELZ3 & Ebs3 & Eao3 & Eai3 & _).
    pose proof (LZS_fields _ _ ELZ3) as (_ & Estr3 & _).
    set (t3 := st_emit1 t flush) in *. clearbody t3.
    unfold st_copy. rewrite Eleft in Elv |- *.
    destruct (Z.eqb_spec (ds_strstart t - ds_block_start t) 0) as [L0|L0]; cbn [negb fst snd].
    - destruct (Z.eq_dec (sb_len t) 0) as [N0|N0].
      + rewrite N0. unfold st_rdo. cbn [negb Z.eqb]. rewrite Eai3. clear - Elv N0 L0. lia.
      + pose proof (rdo_stage c0 s0 HC0 t3 (sb_len t) HS3 ltac:(rewrite Eai3; clear - Elv L0 N0 Rl1; lia)
                      ltac:(rewrite Eao3; exact Rl2)) as R. cbv zeta in R.
        destruct R as (_ & _ & _ & _ & _ & Eai5 & _). rewrite Eai5, Eai3. clear - Elv L0. lia.
    - set (l := lc_len (ds_strstart t - ds_block_start t) (sb_len t)).
      assert (El : l = ds_strstart t - ds_block_start t).
      { subst l. unfold lc_len. destruct (Z.ltb_spec (sb_len t) (ds_strstart t - ds_block_start t)); clear - Elv Hai H; lia. }
      pose proof (lcopy_stage c0 s0 HC0 t3 l HS3 ltac:(clear - El Hbs; lia) ltac:(rewrite Ebs3, Estr3; clear - El; lia)
                    ltac:(rewrite Eao3; clear - El Rl2 Elv Hai; lia)) as C. cbv zeta in C.
      destruct C as (HS4 & _ & _ & _ & Eao4 & Eai4 & _).
      set (t4 := st_lcopy t3 l) in *. clearbody t4.
      destruct (Z.eq_dec (sb_len t - l) 0) as [N0|N0].
      + rewrite N0. unfold st_rdo. cbn [negb Z.eqb]. rewrite Eai4, Eai3. clear - Elv El N0. lia.
      + pose proof (rdo_stage c0 s0 HC0 t4 (sb_len t - l) HS4 ltac:(rewrite Eai4, Eai3; clear - El Elv N0 Hai; lia)
                      ltac:(rewrite Eao4, Eao3; clear - El Rl2; lia)) as R. cbv zeta in R.
        destruct R as (_ & _ & _ & _ & _ & Eai5 & _). rewrite Eai5, Eai4, Eai3. clear - Elv El. lia.
  Qed.

  (** the direct-copy loop: it ends broken, or with its last block having taken all the input *)
  Lemma loop_ai : forall fuel t mb, SI t -> cs_avail_in (ds_strm t) < 2 ^ 31 -> cs_avail_out (ds_strm t) < Z.of_nat fuel ->
    SI (fst (deflate_stored_loop fuel t flush mb))
    /\ cs_avail_in (ds_strm (fst (deflate_stored_loop fuel t flush mb))) <= cs_avail_in (ds_strm t)
    /\ (snd (deflate_stored_loop fuel t flush mb) = 0 -> sb_broke (fst (deflate_stored_loop fuel t flush mb)) flush mb = true)
    /\ (snd (deflate_stored_loop fuel t flush mb) <> 0 -> cs_avail_in (ds_strm (fst (deflate_stored_loop fuel t flush mb))) = 0).
  Proof.
    induction fuel as [|f IH]; intros t mb HS Hai31 Hf.
    - exfalso. pose proof (SI_facts c0 s0 HC0 t HS) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hao & _).
      cbn [Z.of_nat] in Hf. lia.
    - rewrite sloop_S'. destruct (sb_broke t flush mb) eqn:Hb.
      + cbn [fst snd]. split; [exact HS|]. split; [lia|]. split; [intros _; exact Hb | intros H; exfalso; exact (H eq_refl)].
      + pose proof (trip_prog c0 s0 flush HC0 t mb HS Hb) as T. cbv zeta in T. destruct T as (HS1 & Hai1 & Hao1).
        destruct (Z.eqb_spec (sb_lastv t flush) 0) as [El|El].
        * destruct (IH (st_trip t flush) mb HS1 ltac:(lia) ltac:(rewrite Nat2Z.inj_succ in Hf; lia)) as (A & B & C & D).
          split; [exact A|]. split; [lia|]. split; [exact C | exact D].
        * cbn [fst snd]. split; [exact HS1|]. split; [lia|]. split; [intros H; exfalso; exact (El H) | intros _].
          exact (trip_ai t mb HS Hb Hai31 El).
  Qed.

  Theorem stored_ai : SI s0 -> ds_w_size s0 = 32768 -> ds_lit_bufsize s0 = 16384 -> cs_avail_in (ds_strm s0) < 2 ^ 31 ->
    BAI (deflate_stored s0 flush).
  Proof.
    intros HS Hw Hlb Hai31.
    pose proof (SI_facts c0 s0 HC0 s0 HS) as (D & X & V & Sw & Sl & Epbs & Hl0 & Hbs & Hsn & Hmt & Hstr & Ewsz & Hwr & Hpo & Hbv & Hbb & Hao & Hai & _).
    rewrite deflate_stored_eq. cbv zeta.
    assert (Emb : wrap32 (MIN (ds_pending_buf_size s0 - 5) (ds_w_size s0)) = 32768) by (rewrite Epbs, Hlb, Hw; reflexivity).
    rewrite Emb.
    set (fuel := Z.to_nat (cs_avail_out (ds_strm s0) + 1)).
    destruct (loop_ai fuel s0 32768 HS Hai31 ltac:(subst fuel; rewrite Z2Nat.id; lia)) as (HSL & HaiL & Hbrk & Hlast).
    set (sL := fst (deflate_stored_loop fuel s0 flush 32768)) in *.
    set (last := snd (deflate_stored_loop fuel s0 flush 32768)) in *.
    clearbody sL last.
    pose proof (SI_facts c0 s0 HC0 sL HSL) as (DL & XL & VL & SwL & SlL & EpbsL & Hl0L & HbsL & HsnL & HmtL & HstrL & EwszL & HwrL & HpoL & HbvL & HbbL & HaoL & HaiL' & _).
    pose proof HSL as (_ & HKL & _ & _ & _ & HpL). pose proof (KV_fields _ _ HKL) as (EwL & _ & ElbL & _).
    assert (Eused : wrap32 (cs_avail_in (ds_strm s0) - cs_avail_in (ds_strm sL)) = cs_avail_in (ds_strm s0) - cs_avail_in (ds_strm sL))
      by (apply wrap32_id; lia).
    rewrite Eused.
    pose proof (sv_inlen _ _ V) as Il. pose proof (sv_inlen _ _ VL) as IlL. pose proof (sv_nin _ _ V) as Ni.
    pose proof (wupd_stage c0 s0 HC0 sL (cs_avail_in (ds_strm s0) - cs_avail_in (ds_strm sL)) HSL ltac:(lia)) as W. cbv zeta in W.
    destruct W as (HSW & EstrmW & HbsW).
    set (u := cs_avail_in (ds_strm s0) - cs_avail_in (ds_strm sL)) in *.
    assert (Wid : u = 0 -> st_wupd sL u = sL) by (intros E0; rewrite E0; reflexivity).
    set (sW := st_wupd sL u) in *. clearbody sW.
    pose proof (hw_stage c0 s0 HC0 sW HSW) as (HS2 & Estrm2 & Estr2 & Ebs2 & Ewsz2 & Ews2 & _).
    set (s2 := hw_st sW) in *. clearbody s2.
    pose proof (SI_facts c0 s0 HC0 s2 HS2) as (D2 & X2 & V2 & Sw2 & Sl2 & Epbs2 & Hl02 & Hbs2 & _ & _ & Hstr2 & Ewsz2' & _ & _ & Hbv2 & _ & Hao2 & Hai2 & _).
    pose proof HS2 as (_ & HK2 & _ & _ & _ & _). pose proof (KV_fields _ _ HK2) as (Ew2 & _ & Elb2 & _).
    destruct (Z.eqb_spec last 0) as [El|El]; cbn [negb].
    2:{ unfold BAI; cbn [fst snd]. right. rewrite Estrm2, EstrmW. exact (Hlast El). }
    specialize (Hbrk El).
    match goal with |- context [if ?c then (s2, block_done) else _] => destruct c eqn:Hcond end.
    { unfold BAI; cbn [fst snd]. right. apply andb_prop in Hcond as [Hcond _]. apply andb_prop in Hcond as [_ Hcond].
      apply Z.eqb_eq in Hcond. exact Hcond. }
    clear Hcond.
    assert (Ehave : wrap32 (ds_window_size s2 - ds_strstart s2) = 2 * ds_w_size s2 - ds_strstart s2)
      by (rewrite Ewsz2'; apply wrap32_id; lia).
    rewrite Ehave.
    pose proof (slide3_stage c0 s0 HC0 s2 _ HS2 eq_refl) as SL3. cbv zeta in SL3. destruct SL3 as (HS3 & Estrm3 & Ehave3 & Ews3).
    pose proof (slide3_bs2 s2 (2 * ds_w_size s2 - ds_strstart s2)) as SB. cbv zeta in SB.
    destruct (st_slide3 s2 (2 * ds_w_size s2 - ds_strstart s2)) as [s3 have]. cbn [fst snd] in HS3, Estrm3, Ehave3, Ews3, SB |- *.
    pose proof (SI_facts c0 s0 HC0 s3 HS3) as (_ & _ & _ & Sw3 & _ & Epbs3 & _ & Hbs3 & _ & _ & Hstr3 & _ & _ & _ & Hbv3 & _ & Hao3 & Hai3 & _).
    assert (Hfm : 0 <= fmin have (cs_avail_in (ds_strm s3)) <= cs_avail_in (ds_strm s3)
                  /\ fmin have (cs_avail_in (ds_strm s3)) <= 2 * ds_w_size s3 - ds_strstart s3).
    { unfold fmin. rewrite Ehave3, Ews3.
      destruct (Z.ltb_spec (cs_avail_in (ds_strm s3)) (2 * ds_w_size s2 - ds_strstart s3)) as [l|l]; lia. }
    pose proof (fillw_stage c0 s0 HC0 s3 (fmin have (cs_avail_in (ds_strm s3))) HS3 (proj1 Hfm) (proj2 Hfm)) as FW. cbv zeta in FW.
    destruct FW as (HS4 & Estr4 & Ebs4 & Ews4 & Eai4 & Eao4 & Ebv4 & Epbs4).
    assert (Hn : fmin have (cs_avail_in (ds_strm s3)) = cs_avail_in (ds_strm s3)
                 \/ (fmin have (cs_avail_in (ds_strm s3)) = have /\ have < cs_avail_in (ds_strm s3))).
    { unfold fmin. destruct (Z.ltb_spec (cs_avail_in (ds_strm s3)) have) as [l|l]; [left; reflexivity|].
      destruct (Z.eq_dec have (cs_avail_in (ds_strm s3))) as [e|e]; [left; exact e | right; split; [reflexivity | lia]]. }
    set (n := fmin have (cs_avail_in (ds_strm s3))) in *. clearbody n.
    set (s4 := st_fillw s3 n) in *. clearbody s4.
    pose proof (hw_stage c0 s0 HC0 s4 HS4) as (HS5 & Estrm5 & Estr5 & Ebs5 & _ & Ews5 & _).
    set (s5 := hw_st s4) in *. clearbody s5.
    pose proof HS5 as (_ & HK5 & _ & _ & _ & Hp5). pose proof (KV_fields _ _ HK5) as (Ew5 & _ & Elb5 & _).
    pose proof (SI_facts c0 s0 HC0 s5 HS5) as (D5 & X5 & V5 & _ & _ & Epbs5 & _ & Hbs5 & _ & _ & Hstr5 & _ & _ & _ & Hbv5 & Hbb5 & Hao5 & Hai5 & _).
    (* where the streams agree *)
    assert (Eai5 : cs_avail_in (ds_strm s5) = cs_avail_in (ds_strm sL) - n) by (rewrite Estrm5, Eai4, Estrm3, Estrm2, EstrmW; reflexivity).
    assert (Eao5 : cs_avail_out (ds_strm s5) = cs_avail_out (ds_strm sL)) by (rewrite Estrm5, Eao4, Estrm3, Estrm2, EstrmW; reflexivity).
    assert (Eai3 : cs_avail_in (ds_strm s3) = cs_avail_in (ds_strm sL)) by (rewrite Estrm3, Estrm2, EstrmW; reflexivity).
    destruct Hn as [N1 | [N2 Hlt]].
    { (* all the remaining input went into the window *)
      pose proof (final_prog c0 s0 flush HC0 s5 HS5) as FN. cbv zeta in FN. destruct FN as (Eaif & _ & _ & _).
      unfold BAI. right. destruct (st_final s5 flush) as [sf bs]. cbn [fst snd] in Eaif |- *. rewrite Eaif, Eai5, N1, Eai3. lia. }
    (* the window is full with input left *)
    rewrite N2 in *. clear N2.
    assert (Ews := Ew5). rewrite <- Ew2 in Ew5. (* every w_size is s0's *)
    assert (Wv : ds_w_size s2 = 32768) by (rewrite Ew2; exact Hw).
    assert (Str5 : ds_strstart s5 = 2 * 32768) by (rewrite Estr5, Estr4, Ehave3, Wv; lia).
    assert (Bs3 : ds_block_start s3 <= 32768).
    { destruct SB as [(Es3 & Ehv & C) | (_ & Ebs3' & C)].
      - subst s3. apply andb_false_iff in C. destruct C as [C|C].
        + apply Z.ltb_ge in C. exfalso. rewrite Ehv in Hlt. lia.
        + apply Z.leb_gt in C. lia.
      - rewrite Ebs3'. lia. }
    assert (Bs5 : ds_block_start s5 = ds_block_start s3) by (rewrite Ebs5, Ebs4; reflexivity).
    (* when the loop broke, the output had room for less than min_block plus a header *)
    assert (AO : cs_avail_out (ds_strm sL) <= 32773).
    { pose proof (hdr_le6 sL ltac:(lia)) as Hh. unfold sb_broke in Hbrk. apply orb_true_iff in Hbrk.
      destruct Hbrk as [B|B]; [apply Z.ltb_lt in B; lia|].
      destruct (Z_lt_le_dec (cs_avail_out (ds_strm sL)) (sb_hdr sL)) as [A|A]; [lia|].
      unfold sb_brk in B. apply andb_prop in B as [B _]. apply Z.ltb_lt in B.
      pose proof (sb_len1_eq sL ltac:(lia)) as (E1 & R1 & _).
      assert (EleftL : sb_left sL = ds_strstart sL - ds_block_start sL) by (unfold sb_left; apply wrap32_id; lia).
      unfold sb_len in B. destruct (Z.ltb_spec (cs_avail_out (ds_strm sL) - sb_hdr sL) (sb_len1 sL)) as [C|C]; [lia|].
      (* the loop broke on a short input: then all of it fits the window, contradiction *)
      exfalso. rewrite E1 in B. destruct (Z.ltb_spec (sb_left sL + cs_avail_in (ds_strm sL)) 65535) as [C1|C1]; [| lia].
      rewrite EleftL in B. rewrite Eai3 in Hlt.
      destruct SB as [(Es3 & Ehv & C2) | (Ehv & _ & C2)].
      - subst s3. rewrite Ehv in Hlt. apply andb_false_iff in C2. destruct C2 as [C2|C2]; [apply Z.ltb_ge in C2; rewrite Eai3 in C2; lia|].
        apply Z.leb_gt in C2.
        destruct (Z.eq_dec u 0) as [U0|U0].
        + rewrite (Wid U0) in Estr2, Ebs2. rewrite Estr2, Wv in Hlt. lia.
        + pose proof (HbsW U0) as HbW. rewrite Estr2, Wv in Hlt. lia.
      - rewrite Ehv, Wv in Hlt. rewrite wrap32_id in Hlt by lia. lia. }
    (* the final block: at least min_block bytes and a header, more than the output's room *)
    pose proof (hdr_le6 s5 ltac:(lia)) as Hh5.
    pose proof (t_have_eq s5 ltac:(lia) ltac:(rewrite Epbs5, Elb5, Hlb; lia)) as (Eth & Rth & _).
    rewrite Epbs5, Elb5, Hlb in Eth.
    assert (Th : 65529 <= t_have s5 <= 65531).
    { rewrite Eth. destruct (sb_hdr_eq s5 ltac:(lia)) as [Eh _].
      rewrite <- Eh. destruct (Z.ltb_spec (16384 * 4 - sb_hdr s5) 65536); lia. }
    assert (Eleft5 : wrap32 (ds_strstart s5 - ds_block_start s5) = 2 * 32768 - ds_block_start s3)
      by (rewrite Str5, Bs5; apply wrap32_id; lia).
    unfold st_final. cbv zeta. rewrite Eleft5.
    assert (Cmb : (t_mb s5 <=? 2 * 32768 - ds_block_start s3) = true).
    { apply Z.leb_le. unfold t_mb. pose proof (MIN_le_r (t_have s5) (ds_w_size s5)) as M. lia. }
    rewrite Cmb. cbn [orb].
    assert (Ea : (cs_avail_in (ds_strm s5) =? 0) = false) by (apply Z.eqb_neq; rewrite Eai5, Eai3 in *; lia).
    rewrite Ea, andb_false_r. cbn [andb negb Z.eqb].
    set (len := MIN (2 * 32768 - ds_block_start s3) (t_have s5)).
    assert (Hlen : 32768 <= len <= 65531) by (subst len; unfold MIN; destruct (Z.ltb_spec (t_have s5) (2 * 32768 - ds_block_start s3)); lia).
    clearbody len.
    unfold BAI. cbn [fst snd]. left. split; [reflexivity|].
    pose proof (tsb_pending s5 (Some (ds_block_start s5)) len 0 ltac:(lia) Hbb5) as Ep.
    pose proof (k_tr_stored_block ds_strm true true keeps_strm eq_refl s5 (Some (ds_block_start s5)) len 0) as Es.
    set (T := tr_stored_block s5 (Some (ds_block_start s5)) len 0) in *. clearbody T.
    apply fp_full; dsred; rewrite ?Es, ?Ep; lia.
  Qed.
End StoredAI.
