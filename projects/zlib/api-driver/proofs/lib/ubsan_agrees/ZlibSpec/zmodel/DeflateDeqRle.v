(*           (          , piece (c) of S6.4 part 2,          ): DEQ for deflate_rle (Z_RLE), the efl-style twin of
   DeflateDeqFast.deflate_fast_rel, beside DeflateDeqHuff. The safety side is DeflInvRle.
   - The run scan reads window[strstart - 1 .. strstart + MAX_MATCH], past lookahead and so possibly past high_water,
     where DREL relates nothing. The match length is then clamped to lookahead. So the two runs either scan the same
     bytes to the same end, or both scans pass strstart + lookahead and both lengths clamp to lookahead
     (rle_cmpk_agree / rle_cmp_loop_agree, rscan_ml_rel).
   - A match sets match_length >= MIN_MATCH only between the scan and the tally, and RLE never sets match_start,
     so DREL's match_start conjunct is not available there. The tally does not read match_length, so the match step is
     computed on the match_length-0 state (rtally_out_sml / rtally_flag_sml), where DREL holds. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvHash DeflateSetters DeflateInvKeep
  DeflateInv OverlayFBS DeflRoom.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import TreeModel FillWinModel SendModel DeflFastModel
  DeflRleModel TreesTab LmatchModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import RefFlushBlk11 RefFlushPend1 RefDeflFastOk RefDeflHuffOk
  RefDeflRleOk.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import DeflInvTally DeflInvBits DeflInvTfb DeflInvLm DeflInvStep
  DeflInvFbo DeflInvFw DeflInvFast DeflInvHuff DeflInvRle.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import DeflateDeq DeflateDeqBits DeflateDeqTrees DeflateDeqSend
  DeflateDeqBT DeflateDeqFlush DeflateDeqBTrd DeflateDeqLz DeflateDeqLz2 DeflateDeqLm DeflateDeqFbo DeflateDeqFast
  DeflateDeqHuff.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_DeflateDeqRle () := KReplay.lz_vm "##9DI:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00I47Corelib7Numbers7BinNums1Z!sD/4Init5Logic2eq00C!tgs@set_match_length!t0t<set_strstart!t+t=set_lookaheadC!vW19Datatypes3fstI!sC;4bool!vzi5Trees=tr_tally_distK!xZ?2!sD=8positive03C56Stdlib6ZArith6BinInt1Z3sub!vrt?ds!y%~ate9MIN_MATCH!z+uds!x}-!vU<add!tIt;ds!{N+!xb@1!tIg6ZIface3arr!sug4Prog3blk!|4<6option00!#5ss5cstrm00K!#5M:1K!#76~te!wXi!t/$RleModel:r!~_%out".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* The run scan reads the same bytes up to a bound B                  *)
(* ------------------------------------------------------------------ *)

Lemma rle_cmpk_ge : forall k w prev scan, scan <= fst (rle_cmpk k w prev scan).
Proof. intros k w prev scan. pose proof (rle_cmpk_range k w prev scan). lia. Qed.

Lemma rle_cmp_loop_ge : forall fuel w prev scan strend, scan <= rle_cmp_loop fuel w prev scan strend.
Proof.
  induction fuel as [|f IH]; intros w prev scan strend; cbn [rle_cmp_loop]; [lia|].
  pose proof (rle_cmpk_ge 8 w prev scan) as G.
  destruct (rle_cmpk 8 w prev scan) as [sc ok]. cbn [fst] in G. cbv beta iota.
  destruct (ok && (sc <? strend)); [pose proof (IH w prev sc strend); lia | lia].
Qed.

Lemma rle_cmpk_agree : forall k w1 w2 prev scan B,
  (forall i, scan < i < B -> arr_get w2 i = arr_get w1 i) ->
  rle_cmpk k w2 prev scan = rle_cmpk k w1 prev scan
  \/ (B <= fst (rle_cmpk k w1 prev scan) /\ B <= fst (rle_cmpk k w2 prev scan)).
Proof.
  induction k as [|k IH]; intros w1 w2 prev scan B Ag; cbn [rle_cmpk]; [left; reflexivity|].
  destruct (Z_lt_le_dec (scan + 1) B) as [Hlt|Hge].
  - rewrite (Ag (scan + 1)) by lia.
    destruct (Z.eqb prev (arr_get w1 (scan + 1))); [|left; reflexivity].
    apply IH. intros i Hi. apply Ag. lia.
  - right. split.
    + destruct (Z.eqb prev (arr_get w1 (scan + 1))); cbn [fst]; [pose proof (rle_cmpk_ge k w1 prev (scan + 1)); lia | lia].
    + destruct (Z.eqb prev (arr_get w2 (scan + 1))); cbn [fst]; [pose proof (rle_cmpk_ge k w2 prev (scan + 1)); lia | lia].
Qed.

Lemma rle_cmp_loop_agree : forall fuel w1 w2 prev scan strend B,
  (forall i, scan < i < B -> arr_get w2 i = arr_get w1 i) ->
  rle_cmp_loop fuel w2 prev scan strend = rle_cmp_loop fuel w1 prev scan strend
  \/ (B <= rle_cmp_loop fuel w1 prev scan strend /\ B <= rle_cmp_loop fuel w2 prev scan strend).
Proof.
  induction fuel as [|f IH]; intros w1 w2 prev scan strend B Ag; cbn [rle_cmp_loop]; [left; reflexivity|].
  pose proof (rle_cmpk_ge 8 w1 prev scan) as G1. pose proof (rle_cmpk_ge 8 w2 prev scan) as G2.
  destruct (rle_cmpk_agree 8 w1 w2 prev scan B Ag) as [E|[B1 B2]].
  - rewrite E in *. destruct (rle_cmpk 8 w1 prev scan) as [sc ok]. cbn [fst] in G1. cbv beta iota.
    destruct (ok && (sc <? strend)); [|left; reflexivity].
    apply IH. intros i Hi. apply Ag. lia.
  - right. destruct (rle_cmpk 8 w1 prev scan) as [sc1 ok1]. destruct (rle_cmpk 8 w2 prev scan) as [sc2 ok2].
    cbn [fst] in B1, B2. cbv beta iota. split.
    + destruct (ok1 && (sc1 <? strend)); [pose proof (rle_cmp_loop_ge f w1 prev sc1 strend); lia | lia].
    + destruct (ok2 && (sc2 <? strend)); [pose proof (rle_cmp_loop_ge f w2 prev sc2 strend); lia | lia].
Qed.

(* The clamped run length is the same for DREL-related states. *)
Lemma rscan_ml_rel : forall s1 s2, DREL s1 s2 -> ds_strstart s1 + ds_lookahead s1 <= ds_high_water s1 ->
  ds_match_length (rscan (set_match_length s2 0)) = ds_match_length (rscan (set_match_length s1 0)).
Proof.
  intros s1 s2 DR Hhw.
  pose proof (DRELh_eq _ _ _ DR) as (Es & El & _).
  pose proof DR as DR'. unfold DREL, DRELh in DR'. destruct DR' as (_ & _ & _ & _ & _ & AW & _).
  unfold rscan. dsr. rewrite Es, El.
  destruct (Z.leb_spec MIN_MATCH (ds_lookahead s1)) as [A|A]; destruct (Z.ltb_spec 0 (ds_strstart s1)) as [B|B];
    cbn [andb]; try (lazymatch goal with |- context [rle_cmpk _ _ _ _] => fail | _ => dsr; reflexivity end).
  assert (Ep : arr_get (ds_window s2) (ds_strstart s1 - 1) = arr_get (ds_window s1) (ds_strstart s1 - 1)) by (apply AW; ulz; lia).
  rewrite Ep.
  set (pv := arr_get (ds_window s1) (ds_strstart s1 - 1)).
  assert (Ag : forall i, ds_strstart s1 - 1 < i < ds_strstart s1 + ds_lookahead s1 ->
                 arr_get (ds_window s2) i = arr_get (ds_window s1) i) by (intros i Hi; apply AW; lia).
  destruct (rle_cmpk_agree 3 (ds_window s1) (ds_window s2) pv (ds_strstart s1 - 1) (ds_strstart s1 + ds_lookahead s1) Ag)
    as [Ek|[B1 B2]].
  2: { exfalso. pose proof (rle_cmpk_range 3 (ds_window s1) pv (ds_strstart s1 - 1)) as R. unfold MIN_MATCH in A.
       cbn [Z.of_nat] in R. lia. }
  rewrite Ek.
  destruct (rle_cmpk 3 (ds_window s1) pv (ds_strstart s1 - 1)) as [sc ok] eqn:E3.
  destruct ok; [| dsr; reflexivity].
  pose proof (rle_cmpk_ok_fst 3 (ds_window s1) pv (ds_strstart s1 - 1)) as F. rewrite E3 in F. cbn [fst snd] in F.
  specialize (F eq_refl). cbn [Z.of_nat] in F.
  assert (Ag2 : forall i, sc < i < ds_strstart s1 + ds_lookahead s1 -> arr_get (ds_window s2) i = arr_get (ds_window s1) i)
    by (intros i Hi; apply Ag; lia).
  cbv zeta. dsr.
  destruct (rle_cmp_loop_agree 33 (ds_window s1) (ds_window s2) pv sc (ds_strstart s1 + MAX_MATCH)
              (ds_strstart s1 + ds_lookahead s1) Ag2) as [El2|[C1 C2]]; [rewrite El2|];
    repeat match goal with |- context [if ?a <? ?b then _ else _] => destruct (Z.ltb_spec a b) end;
    dsr; lia.
Qed.

(* ------------------------------------------------------------------ *)
(* The match step, computed on the match_length-0 state               *)
(* ------------------------------------------------------------------ *)

Lemma rtally_out_sml : forall x v,
  rtally_out (set_match_length x v) =
  set_strstart (set_lookahead (fst (tr_tally_dist (set_match_length x 0) 1 (v - MIN_MATCH))) (ds_lookahead x - v))
               (ds_strstart x + v).
Proof. ltac2:(KReplay.run1z (kr_t_DeflateDeqRle ()) [] "##E|p%1p'2g0000S10g001QS11Q!s1%oS12!s1%2IS13g003kS14g005IS15g006hS16!sI%7ES17g007eS18Q13f0f1O2S19g009=S1:g009[S1;O1g00:@S1<g00:]Q19O1S1=g00<>S1>O2O3O3Q!sD$=YS1?!sG$Q1=O2O2g00?7S1@g00?TS1A!sB2A1S1BO2Q14Q15Q!th$Q17Q!t^&Q!sB%:Q1;O1Q1<f1Q!t=-Q1?f0O1f1O2O2Q1@Q1A!s6,O3f1Q11g00AOS1CQ11!s%CC!s+'!sSG!s%;C!s%4!sA2!s2+!sn?g00B^S1Dg00CkS1EQ1DO1Q!s-:g00DM!s[%Ef!v^$!vj6g00F@frfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OsS1F!xH3p+027!xK2Q1FO1!s?$!xO,!s:1O2i207ds_slidpB0120i21!s7$trm!s7$1i22Bds_pending_buf_blk!sB$2i23;ds_head!s;+3i24;ds_prev!s;+4i25=ds_window!s=+5i26;ds_sel!s|,6i27=ds_high_water!s=$7i28;ds_bi_va!t}'8i299!s;%buf!s9$9i2:9ds_insert!s9$:i2;:ds_matches!s:$;i2<=!u_$atic_len!s=$<i2=:ds_opt!s:+=i2>:ds_sym_en!tG%>i2?;!s:&nex!t6%?i2@>ds_lit_bufsize!s>$@i2A8ds_depth!s8$Ai2B!vX&p_max!s;$Bi2C!s;+!tK'Ci2D7!s;&!s7$Di2E!u~$l_coun!tH%Ei2F>!s;%max_cod!tH%Fi2G=ds_d!s=1Gi2H=ds_!sT2Hi2I=!sl%tree_dl!s=$Ii2J!s=/fc!s=$Ji2K?ds_dyn_d!sV/Ki2L!s?1!sX&Li2M!s?'l!sX/Mi2N!s?1!sX&Ni2O=ds_nice!x,%!s=$Oi2P=ds_good!s=-Pi2Q!w[$trategy!s;$Qi2R8ds_leve!t<%Ri2SA!x}$x_lazy!sh-Si2TC!sA&chain_leng!w{&Ti2U>!{@'!s>-Ui2V<ds_lookahea!y8%Vi2W>!z3'_sta!zK&Wi2X!ts&!s;,Xi2YB!sS+availabl!w\%Yi2Z=!tE'!ty,Zi2[?!sY+!t]-[i2\!xz%ock!tG-\i2]!|f$ash_shif!s=%]i2^<!s='mas!};%^i2_!s<+bit!|C%_i2`!s<+!{E+`i2a8!}$%_!tQ%ai2b!zs&!v'%bi2c7!u:&!s7$ci2d>!~o,!sr+di2e9!s>+!s9$ei2f!s9$!tl,fi2g!s9%!ti+gi2h!s9%!sr+hi2i!{L$ast_flus!tk%ii2j9ds_metho!tm%ji2k:ds_gzinde!}D%ki2l9!s:$!u<+li2m7ds_wr!}B&mi2n:!#5s+!s:$ni2o>!#6/,ou!w-%oi2pC!#6G1!ty+pi2q>!sC1!s>$qi2r9!#4T%u!u_%r!#9|~!#9|Ni2s1dn0112s0101s112r12q12p12o12n12m12l12k12j12i12h12g12f12e12d12c12b12a12`12_12^12]12\12[12Z12Y12X12W12V12U12T12S12R12Q12P12O12N12M12L12K12J12I12H12G12F12E12D12C12B12A12@12?12>12=12<12;12:129128127126125124123122121120Q!#D3&GaQ13!ud$2O1!#BB81!#BB30!#BB21O!sh%!#BB&!s6+O3ei2t1!{x%ti2u1!z9%uo").
Qed.

Lemma rtally_flag_sml : forall x v,
  snd (rtally_core (set_match_length x v)) = snd (tr_tally_dist (set_match_length x 0) 1 (v - MIN_MATCH)).
Proof. intros x v. unfold rtally_core. destruct x; reflexivity. Qed.

Section RREL.
  Variables (ws hs PBL ILEN OCAP tot0 : Z).
  Hypothesis TS : tfb_safe_stmt.
  Hypothesis TR : tfb_room_stmt.
  Hypothesis HPBL : 512 <= PBL.
  Variable flush : Z.
  Hypothesis Hflush : 0 <= flush <= 5.

  Let DRUN rm hb fz := drunR rm hb fz ws hs PBL ILEN OCAP tot0.

  (* the DRUN fact after the match step (the first half of DeflInvRle.rtally_run's proof) *)
  Lemma rtally_drun : forall s2, DRUN 3 0 true s2 -> MIN_MATCH <= ds_match_length s2 -> ds_match_length s2 <= ds_lookahead s2 ->
    ~ lz_strat s2 -> DRUN (if snd (rtally_core s2) then 0 else 3) 0 true (rtally_out s2).
  Proof.
    intros s2 D Hml Hmll NLZ. pose proof D as [[C I CL Ews Ehs Epbl Sst Swr Slz Sfl] P0 PO0].
    pose proof (dcfg_sizes s2 C) as (Sw & Sh & Sl & Shl).
    pose proof (di_str _ _ _ _ I) as Istr. pose proof (di_sl _ _ _ _ I) as Isl. pose proof (di_ml _ _ _ _ I) as Iml. pose proof (di_ma _ _ _ _ I) as Ima.
    pose proof (dc_ai _ _ _ _ CL) as AI0.
    assert (KML : MIN_LOOKAHEAD = 262) by reflexivity. assert (KMM : MIN_MATCH = 3) by reflexivity. assert (KXM : MAX_MATCH = 258) by reflexivity.
    unfold rtally_out, rtally_core.
    pose proof (dinv_tally_dist 0 true s2 C I Slz P0 Sst 1 (ds_match_length s2 - MIN_MATCH) ltac:(lia) ltac:(lia)) as TD.
    pose proof (dcfg_tally_dist s2 1 (ds_match_length s2 - MIN_MATCH) C) as C3.
    destruct (tr_tally_dist s2 1 (ds_match_length s2 - MIN_MATCH)) as [s3 bflush]. cbn [fst snd] in *.
    destruct TD as (I3 & (syms & D0 & D3) & Hb & P1 & P2 & P3 & K3).
    pose proof (kp_sn_fields _ _ _ K3) as SF. destruct SF.
    pose proof (di_syms _ _ _ _ I) as (sy0 & Dy0 & COV0). rewrite (dsyms_unique _ _ _ Dy0 D0) in COV0. specialize (COV0 Slz).
    assert (ZC : zcovS (syms ++ [(1, ds_match_length s2 - MIN_MATCH)]) = zcovS syms + ds_match_length s2) by (rewrite zcovS_app1; cbn [Z.eqb]; lia).
    assert (Hrm : 0 <= (if bflush then 0 else 3)) by (destruct bflush; lia).
    assert (I6 : dinvR (if bflush then 0 else 3) 0 true
                   (set_match_length (set_strstart (set_lookahead s3 (ds_lookahead s2 - ds_match_length s2)) (ds_strstart s2 + ds_match_length s2)) 0)).
    { apply (dinv_set_match_length _ 0 true true); dsr; [| lia | intros _ _ B; exfalso; exact (NLZ ltac:(unfold lz_strat; rewrite <- sn_strategy; exact B)) | intros _ _ B; exfalso; exact (NLZ ltac:(unfold lz_strat; rewrite <- sn_strategy; exact B)) | intros _ B; exfalso; exact (NLZ ltac:(unfold lz_strat; rewrite <- sn_strategy; exact B))].
      apply (dinv_set_strstart _ 0 true 0); dsr; rewrite ?sn_strstart, ?sn_w_size, ?sn_block_start, ?sn_match_available, ?sn_level, ?sn_strategy; try lia.
      - apply dinv_set_lookahead; [exact I3 | lia | rewrite sn_strstart, sn_w_size; lia | rewrite sn_level; intros _ _ B; exfalso; exact (NLZ ltac:(unfold lz_strat; rewrite <- sn_strategy; exact B)) | rewrite sn_wrap; intros W; exfalso; lia | rewrite sn_level; intros L0; exfalso; exact (Slz L0) | rewrite sn_lookahead; lia].
      - intros _. eexists. split; [eapply dsyms_keep; [exact D3 | dsr; reflexivity ..]|]. rewrite ZC. lia.
      - intros _ _ B. exfalso. exact (NLZ ltac:(unfold lz_strat; rewrite <- sn_strategy; exact B)). }
    assert (C6 : dcfg (set_match_length (set_strstart (set_lookahead s3 (ds_lookahead s2 - ds_match_length s2)) (ds_strstart s2 + ds_match_length s2)) 0)).
    { apply dcfg_set_match_length, dcfg_set_strstart, dcfg_set_lookahead. exact C3. }
    eapply drun_relift; [exact D | exact I6 | exact C6 | dsr; assumption ..].
  Qed.

  (* the scan, then one match or one literal, then the tally flush: rbody_spec (DeflRleModel) *)
  Lemma rbody_rel : forall s1 s2, DREL s1 s2 -> HWI s1 -> DRUN 3 0 true s1 -> 1 <= ds_lookahead s1 -> ~ lz_strat s1 ->
    snd (rbody_spec s2) = snd (rbody_spec s1) /\ DREL (fst (rbody_spec s1)) (fst (rbody_spec s2))
    /\ HWI (fst (rbody_spec s1)).
  Proof.
    intros s1 s2 DR HW D Hlook NLZ. pose proof D as [[C I CL Ews Ehs Epbl Sst Swr Slz Sfl] P0 PO0].
    pose proof (drun_facts ws hs PBL ILEN OCAP tot0 HPBL 3 0 true s1 ltac:(lia) D)
      as (CF & Hs0 & Hl0 & Hsl & _ & _ & Hlv & Hwz & _ & _ & Hlb & Hsn & Hroom).
    pose proof (DRELh_eq _ _ _ DR) as (Es & El & _).
    destruct (rscan_shape s1 ltac:(lia)) as (v & E1 & Hv & Hvl & Hvs).
    destruct (rscan_shape s2 ltac:(lia)) as (v2 & E2 & _).
    assert (Ev : v2 = v).
    { pose proof (rscan_ml_rel s1 s2 DR (proj1 HW)) as M. rewrite E1, E2 in M. dsr in M. exact M. }
    subst v2.
    assert (I2 : dinvR 3 0 true (set_match_length s1 v)).
    { apply (dinv_set_match_length 3 0 true true s1 v I); [exact Hv | intros _ _ B; exfalso; exact (NLZ B)
        | intros _ _ B; exfalso; exact (NLZ B) | intros _ B; exfalso; exact (NLZ B)]. }
    assert (C2 : dcfg (set_match_length s1 v)) by (apply dcfg_set_match_length; exact C).
    assert (D2 : DRUN 3 0 true (set_match_length s1 v))
      by exact (drun_lzf _ _ _ _ _ _ _ _ _ _ _ _ _ _ D I2 C2 ltac:(constructor; dsr; reflexivity)).
    assert (DR0 : DREL (set_match_length s1 0) (set_match_length s2 0)).
    { apply set_match_length_relh; [exact DR|]. pose proof DR as DR'. unfold DREL, DRELh in DR'.
      destruct DR' as (_ & MS & _). intros [H|H]; [unfold MIN_MATCH in H; lia | apply MS; right; exact H]. }
    unfold rbody_spec, rdispatch. rewrite E1, E2. dsr.
    destruct (Z.leb_spec MIN_MATCH v) as [M|M].
    - (* a match of length v *)
      pose proof (rtally_drun (set_match_length s1 v) D2 ltac:(dsr; exact M) ltac:(dsr; exact Hvl)
                    ltac:(intros B; exfalso; exact (NLZ B))) as Dv.
      rewrite rtally_out_sml, rtally_flag_sml in Dv. dsr in Dv.
      rewrite !rtally_out_sml, !rtally_flag_sml. rewrite Es, El.
      assert (SR0 : SR (set_match_length s1 0)) by (unfold SR; dsr; lia).
      pose proof (tr_tally_dist_rel 0 (set_match_length s1 0) (set_match_length s2 0) 1 (v - MIN_MATCH) DR0 SR0) as [DRt Ebt].
      pose proof (tally_dist_frame (set_match_length s1 0) 1 (v - MIN_MATCH)) as F. cbv zeta in F.
      destruct (tr_tally_dist (set_match_length s1 0) 1 (v - MIN_MATCH)) as [t1 b1].
      destruct (tr_tally_dist (set_match_length s2 0) 1 (v - MIN_MATCH)) as [t2 b2].
      cbn [fst snd] in DRt, Ebt, F, Dv |- *. subst b2.
      destruct F as (Fs & Fl & Fh & Fv & Fw & _). dsr in Fs. dsr in Fl. dsr in Fh. dsr in Fv. dsr in Fw.
      assert (DRw : DREL (set_strstart (set_lookahead t1 (ds_lookahead s1 - v)) (ds_strstart s1 + v))
                         (set_strstart (set_lookahead t2 (ds_lookahead s1 - v)) (ds_strstart s1 + v))).
      { apply (set_strstart_relh 0 0); [apply set_lookahead_relh; exact DRt | dsr; lia]. }
      assert (HWw : HWI (set_strstart (set_lookahead t1 (ds_lookahead s1 - v)) (ds_strstart s1 + v))).
      { destruct HW as [HW1 HW2]. unfold HWI. dsr. rewrite Fh, Fv, Fw. split; [lia|].
        intros Hv0 Hm. specialize (HW2 Hv0 ltac:(lia)).
        replace (ds_strstart s1 + v + (ds_lookahead s1 - v)) with (ds_strstart s1 + ds_lookahead s1) by lia. exact HW2. }
      exact (after_tally_rel ws hs PBL ILEN OCAP tot0 TR HPBL _ _ b1 DRw HWw Dv).
    - (* a literal *)
      assert (DRv : DREL (set_match_length s1 v) (set_match_length s2 v)).
      { apply set_match_length_relh; [exact DR|]. pose proof DR as DR'. unfold DREL, DRELh in DR'.
        destruct DR' as (_ & MS & _). intros [H|H]; [lia | apply MS; right; exact H]. }
      assert (SRv : SR (set_match_length s1 v)) by (unfold SR; dsr; lia).
      assert (HWv : HWI (set_match_length s1 v)) by (unfold HWI in *; dsr; exact HW).
      destruct (lit_core_rel (set_match_length s1 v) (set_match_length s2 v) DRv SRv
                  ltac:(destruct HW as [HW1 _]; dsr; lia)) as [Eb DRl].
      destruct (lit_run ws hs PBL ILEN OCAP tot0 TS TR HPBL 0 true (set_match_length s1 v) ltac:(lia) D2
                  ltac:(dsr; exact Hlook) ltac:(intros B; exfalso; exact (NLZ B))) as [_ LP].
      pose proof (lit_core_HWI (set_match_length s1 v) HWv ltac:(dsr; exact Hlook)) as HWl.
      destruct (lit_core (set_match_length s1 v)) as [l1 c1]. destruct (lit_core (set_match_length s2 v)) as [l2 c2].
      cbn [fst snd] in Eb, DRl, HWl |- *. subst c2.
      destruct LP as (Dl & _ & _ & _ & _).
      exact (after_tally_rel ws hs PBL ILEN OCAP tot0 TR HPBL l1 l2 c1 DRl HWl Dl).
  Qed.

  (* one trip: the fill when lookahead <= MAX_MATCH, then rbody_spec *)
  Lemma rtrip_rel : forall s1 s2, DREL s1 s2 -> HWI s1 -> DRUN 3 0 true s1 -> ~ lz_strat s1 ->
    snd (deflate_rle_body s2 flush) = snd (deflate_rle_body s1 flush)
    /\ DREL (fst (deflate_rle_body s1 flush)) (fst (deflate_rle_body s2 flush))
    /\ HWI (fst (deflate_rle_body s1 flush)).
  Proof.
    intros s1 s2 DR HW D NLZ.
    pose proof (drun_facts ws hs PBL ILEN OCAP tot0 HPBL 3 0 true s1 ltac:(lia) D) as (CF & Hs0 & Hl0 & _).
    pose proof (DRELh_eq _ _ _ DR) as (_ & El & _).
    rewrite !deflate_rle_body_eq. rewrite El.
    destruct (Z.leb_spec (ds_lookahead s1) MAX_MATCH) as [Hl|Hl].
    - pose proof (drun_dwin _ _ _ _ _ _ _ _ _ D) as W.
      pose proof (dwin_fw_wf _ _ _ _ _ _ W) as WF.
      assert (HLA : ds_lookahead s1 < MIN_LOOKAHEAD) by (ulz; lia).
      destruct (fill_window_rel ws hs (hc_pow _ _ _ CF) s1 s2 DR (proj1 HW) WF HLA) as (DR1 & HW1 & _).
      destruct (fw_run _ _ _ _ _ _ W HLA) as (W1 & Z1 & _).
      pose proof (dwin_drun _ _ _ _ _ _ _ _ _ _ D W1 Z1) as D1.
      cbv zeta.
      pose proof (DRELh_eq _ _ _ DR1) as (_ & El1 & _). rewrite El1.
      destruct ((ds_lookahead (fill_window s1) <=? MAX_MATCH) && (flush =? Z_NO_FLUSH)).
      + cbn [fst snd]. split; [reflexivity | split; [exact DR1 | exact HW1]].
      + destruct (Z.eqb_spec (ds_lookahead (fill_window s1)) 0) as [E0|E0].
        * cbn [fst snd]. split; [reflexivity | split; [exact DR1 | exact HW1]].
        * pose proof (drun_facts ws hs PBL ILEN OCAP tot0 HPBL 3 0 true (fill_window s1) ltac:(lia) D1) as (_ & _ & Hl1 & _).
          apply rbody_rel; [exact DR1 | exact HW1 | exact D1 | lia |].
          unfold lz_strat. rewrite (fw_strategy _ _ Z1). exact NLZ.
    - apply rbody_rel; [exact DR | exact HW | exact D | ulz; lia | exact NLZ].
  Qed.

  Lemma rloop_rel : forall n s1 s2, DREL s1 s2 -> HWI s1 -> DRUN 3 0 true s1 -> ~ lz_strat s1 ->
    snd (deflate_rle_loop n s2 flush) = snd (deflate_rle_loop n s1 flush)
    /\ DREL (fst (deflate_rle_loop n s1 flush)) (fst (deflate_rle_loop n s2 flush))
    /\ HWI (fst (deflate_rle_loop n s1 flush)).
  Proof.
    induction n as [|n IH]; intros s1 s2 DR HW D NLZ.
    { cbn [deflate_rle_loop fst snd]. split; [reflexivity|]. split; [exact DR | exact HW]. }
    rewrite !deflate_rle_loop_step.
    pose proof (rtrip_rel s1 s2 DR HW D NLZ) as (Eb & DR1 & HW1).
    pose proof (proj2 (rtrip_run ws hs PBL ILEN OCAP tot0 TS TR HPBL flush s1 D NLZ)) as TP.
    destruct (deflate_rle_body s1 flush) as [t1 o1]. destruct (deflate_rle_body s2 flush) as [t2 o2].
    cbn [fst snd] in Eb, DR1, HW1. subst o2.
    unfold LZPOST in TP. cbv beta iota in TP. destruct TP as [[EL ES] TP].
    destruct o1 as [| |bs]; cbv beta iota.
    - destruct TP as [D1 _]. apply IH; [exact DR1 | exact HW1 | exact D1 | unfold lz_strat; rewrite ES; exact NLZ].
    - cbn [fst snd]. split; [reflexivity|]. split; [exact DR1 | exact HW1].
    - cbn [fst snd]. split; [reflexivity|]. split; [exact DR1 | exact HW1].
  Qed.

  Theorem deflate_rle_rel : forall s1 s2,
    DREL s1 s2 -> HWI s1 -> DRUN 3 0 true s1 -> ds_strategy s1 = Z_RLE ->
    snd (deflate_rle s2 flush) = snd (deflate_rle s1 flush)
    /\ DREL (fst (deflate_rle s1 flush)) (fst (deflate_rle s2 flush)) /\ HWI (fst (deflate_rle s1 flush)).
  Proof.
    intros s1 s2 DR HW D Hsg.
    assert (NLZ : ~ lz_strat s1) by (unfold lz_strat; rewrite Hsg; intros [_ A]; exact (A eq_refl)).
    pose proof D as [[C I CL _ _ _ _ _ _ _] _ _].
    assert (EF : lz_fuel s2 = lz_fuel s1).
    { unfold lz_fuel. pose proof (DRELh_eq _ _ _ DR) as (_ & El & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Esm & _).
      rewrite El, Esm. reflexivity. }
    unfold deflate_rle. rewrite EF.
    pose proof (rloop_rel (lz_fuel s1) s1 s2 DR HW D NLZ) as (Eb & DR1 & HW1).
    destruct (rloop_run ws hs PBL ILEN OCAP tot0 TS TR HPBL flush (lz_fuel s1) s1 D NLZ) as [_ LP].
    { unfold lz_fuel, DeflInvFast.lzm. pose proof (di_look _ _ _ _ I). pose proof (dc_ai _ _ _ _ CL).
      rewrite Z2Nat.id by lia. lia. }
    destruct (deflate_rle_loop (lz_fuel s1) s1 flush) as [t1 r1].
    destruct (deflate_rle_loop (lz_fuel s1) s2 flush) as [t2 r2].
    cbn [fst snd] in Eb, DR1, HW1. subst r2.
    destruct LP as (EL & ES & LP).
    destruct r1 as [bs|]; cbv beta iota zeta.
    - cbn [fst snd]. split; [reflexivity|]. split; [exact DR1 | exact HW1].
    - destruct LP as (D1 & Lz & NF).
      pose proof D1 as [[C1 I1 _ _ _ _ _ _ _ _] _ _].
      assert (Ii : dinvR 3 0 true (set_insert t1 0))
        by (apply dinv_set_insert; [exact I1 | pose proof (di_str _ _ _ _ I1); lia]).
      assert (Ci : dcfg (set_insert t1 0)) by (apply dcfg_set_insert; exact C1).
      assert (Di : DRUN 3 0 true (set_insert t1 0))
        by (eapply drun_lzf; [exact D1 | exact Ii | exact Ci | constructor; dsr; reflexivity]).
      exact (deflate_tail_rel ws hs PBL ILEN OCAP tot0 TR HPBL flush 3 (set_insert t1 0) (set_insert t2 0) ltac:(lia)
               (set_insert_relh 0 t1 t2 0 DR1) (set_insert_HWI t1 0 HW1) Di).
  Qed.
End RREL.
