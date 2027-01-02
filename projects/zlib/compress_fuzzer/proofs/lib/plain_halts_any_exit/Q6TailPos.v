(** * Q6TailPos — the POSITIVE tails: STREAM_END-arm selections (GAP7 F5).

    OWNER: q6-fixedtbl (2026-08-21).  Proves the wrapper hypotheses
    Hzltail / Hgztail at the ratified spellings AS AMENDED by my
    o_put = 0 finding (to q7-decode): each tail
    takes ONE added premise — the running check is a fixed point of the
    empty update — because inf_CHECK skips the update at wrote = 0 and
    compares the RAW h_check, while the check premise pins its
    nil-image.  The two nil-fixed-point DISCHARGE lemmas are exported
    here (adler under AdVal; crc under the word range) so the pump
    consumes them by name.

    The discriminating structure: the stream pinned to padding ++
    trailer, the value equations in the machine's spelling, and THE TIE
    (q_out = o_put + o_left) — which pins the machine's M_CHECK update
    span to the WHOLE output slice, making the value equations
    state-general (do not simplify it away).

    TRUST BOUNDARY: pure Gallina, image-independent. *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import
  Base Chunk Bits BwStream ZBitsIn ZBitsBridge Checksum ChecksumThy
  InflateFast Inflate.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require Import
  ZRepro ZReproQ6A ZReproL0C ZReproL0E ZReproQ6C GtAdlerChunk.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require W2Stream.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_Q6TailPos () := KReplay.lz_vm "#$7mI:9OSSVerify6Proofs4zlib?compress_fuzzer3libDplain_halts_any_exit4Spec8PngModel7Inflate5InfSt00I47Corelib7Numbers7BinNums1Z!sD/4Init5Logic2eq00C!tey6h_wrap!t+z5s_hdr!t'z4q_stK!vm?2!sD=8positive01!sKG!spH3!u_z7h_flags!ub@1!tKsZBitsIn5br_wf!x1}brC56Stdlib6ZArith6BinInt1Z3add!uLz7br_bits!tJ=mul!tJ~have!~J29Datatypes4list!~j4!sF-bool00C8!tmb9ZReproQ6A9br_stream!ujr4Bits:bytes!w6%!t,q5Chunk4be32!#6873and00!xS<2le!sB>t!#5kzq_ou!t'|o_p!t'|4q_ob!#:#zo_lef!u0{9upd_check!#7J|!t,~e8ob_sliceK!#3;@1C!{m76eq_ind!sB88!sB%_r!#?a9x00!#AHy7InfStep!}W>3eq!z-{:inf_LENGTH!~F|modeK!}AzMode0L!waz2NB!#EH|inf_nbC!{/<and!sD>negb!yF<4land!~@{zswap32!#>T~ol!u4{8qset_out!|z=su!#8&{q!#6y~7!uQ$s!#91z6!t,$z!u3~t_b!#M:z9zset_t!#?V|3q!v9|6z!u/~e9!v7%tal!#>P|!t,$!#8Oy7!#<+&1!u6z4qba!#4<r;!t&&Fast>MSG_DATA_CHECK!#6Uy;br_initbits!wP~!wP$2!wPz5q_re!{ns4Base<Z_STREAM_END!#?2y!#@8$!#]V}!#BD~!u2$M!#3$zw_wsize!yM{s_win!#JOA2I4!#>N%9micromega:ZM!s1';!#>c$!tc$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol!#`W>1Z03!t6K2!vP<3nat!sEC1!vBN!sR76VarMap1t!u#8!sD,2!sD@1I!sD?!x675Tauto8GFormula08I!vMC7!sQ'0C!su;5eKind!#]^<uni!t\?4kind!vD8!t|34K!t|L1!y]>5PExpr!w@8!sI22!sIE5!sIE1!u,D3Op2!{?/!v`8!sF=6option!t}G4!x4<8B!vZ&!sH6!{A-CZ!sT$Checker_soundK!#VR8q!uI?bool01!t:A=!t:0C!{S<4find!#L`;6modulo!sF<7mod_ad!#Y-83not!zXF7!#YM75False!#XG=6shift!#hPz5br_in!vU69SatDivModCZ_mod_nonneg!s,&!vG=div_mo!w0=3div!sC<=mod_pos_bou!wt>!sM$neg!sM25!u/$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#7YM!#9<K5!sOK7!~bI3!#l\dQ6TailPos>!#Yx$_align32I!y{y2BR00!#Bvy2NB01!v0n@hold32_of!#omzase2u8!s}tits:write!#pl$!y:nbytes4_!t'$32!t$n8u8_range!#`r;3app!#4K'5Lists4List9app_nil_r!#4iBdiv!#4i0!|sI5!#7wE5!#vujL0C=zr_!#b4%_be!t#n8z!#b'$4!#6L;8eqb_spec!#B|;7reflect00!#mj;sym!sB,!wo%7ListDef3mapI!#GP?!#Oxz5o_buf!#<H<of_nat!u-<seq!#XC}@MSG!#n4%!#XEx!t:&8inf_DONE!#B`9x!#[}{!#h7$ret!tH83a!#IH$!#D'?2!ztAref!#`Bz9inf!w^%".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

(* ==========================================================================
   0.  Byte ranges.
   ========================================================================== *)

Lemma u8_range : forall x, 0 <= u8 x < 256.
Proof. intro x. unfold u8. apply Z.mod_pos_bound. lia. Qed.

Lemma land255_range : forall x, 0 <= Z.land x 255 < 256.
Proof.
  intro x.
  replace 255 with (Z.ones 8) by reflexivity.
  rewrite Z.land_ones by lia.
  apply Z.mod_pos_bound. lia.
Qed.

(* ==========================================================================
   1.  The aligned pull: a byte-aligned reader holding at least 32 bits
       of stream reaches bits = 32 exactly, preserving stream and wf.
       (Alignment is FREE at both call sites: availability 32 or 64
       forces bits = 8k.)
   ========================================================================== *)

Lemma inf_nb_align_go : forall f b,
  br_wf b ->
  br_bits b mod 8 = 0 ->
  br_bits b <= 32 ->
  32 <= br_bits b + 8 * br_have b ->
  32 <= br_bits b + 8 * Z.of_nat f ->
  exists b', inf_nb_go f 32 b = NBOk b'
    /\ br_bits b' = 32
    /\ 8 * br_have b' = br_bits b + 8 * br_have b - 32
    /\ br_stream b' = br_stream b
    /\ br_wf b'.
Proof.
  induction f as [|k IH]; intros b Hwf Hmod Hle Hav Hfuel.
  - assert (Hb : br_bits b = 32) by (cbn in Hfuel; lia).
    exists b. cbn [inf_nb_go].
    rewrite Hb, Z.ltb_irrefl.
    split; [reflexivity|].
    split; [reflexivity|].
    split; [lia|].
    split; [reflexivity|].
    exact Hwf.
  - cbn [inf_nb_go].
    destruct (Z.ltb_spec (br_bits b) 32) as [Hlt|Hge].
    + assert (Hhpos : 0 < br_have b) by lia.
      assert (EP : br_pullbyte b
        = Some {| br_in := br_in b; br_have := br_have b - 1;
                  br_next := br_next b + 1;
                  br_hold := br_hold b
                     + Z.shiftl (br_in b (br_next b)) (br_bits b);
                  br_bits := br_bits b + 8 |}).
      { unfold br_pullbyte.
        rewrite (proj2 (Z.eqb_neq (br_have b) 0) ltac:(lia)). reflexivity. }
      set (b1 := {| br_in := br_in b; br_have := br_have b - 1;
                    br_next := br_next b + 1;
                    br_hold := br_hold b
                       + Z.shiftl (br_in b (br_next b)) (br_bits b);
                    br_bits := br_bits b + 8 |}) in *.
      assert (Hwf1 : br_wf b1)
        by (apply (br_wf_pullbyte b b1 Hwf ltac:(lia) EP)).
      assert (Hst1 : br_stream b1 = br_stream b)
        by (apply (br_stream_pullbyte b b1 Hwf EP)).
      assert (Hb24 : br_bits b <= 24)
        by (pose proof (Z_div_mod_eq_full (br_bits b) 8); lia).
      assert (Hmod1 : br_bits b1 mod 8 = 0).
      { unfold b1; cbn [br_bits].
        replace (br_bits b + 8) with (br_bits b + 1 * 8) by lia.
        rewrite Z.mod_add by lia. exact Hmod. }
      rewrite EP.
      destruct (IH b1 Hwf1 Hmod1
                  ltac:(unfold b1; cbn [br_bits]; lia)
                  ltac:(unfold b1; cbn [br_bits br_have]; lia)
                  ltac:(unfold b1; cbn [br_bits]; lia))
        as (b' & E & Hb' & Hh' & Hs' & Hwf').
      exists b'.
      split; [exact E|].
      split; [exact Hb'|].
      split; [unfold b1 in Hh'; cbn [br_bits br_have] in Hh'; lia|].
      split; [rewrite Hs'; exact Hst1|].
      exact Hwf'.
    + assert (Hb : br_bits b = 32) by lia.
      exists b.
      split; [reflexivity|].
      split; [exact Hb|].
      split; [lia|].
      split; [reflexivity|].
      exact Hwf.
Qed.

Lemma inf_nb_align32 : forall b,
  br_wf b ->
  br_bits b mod 8 = 0 ->
  br_bits b <= 32 ->
  32 <= br_bits b + 8 * br_have b ->
  exists b', inf_nb 32 b = NBOk b'
    /\ br_bits b' = 32
    /\ 8 * br_have b' = br_bits b + 8 * br_have b - 32
    /\ br_stream b' = br_stream b
    /\ br_wf b'.
Proof.
  intros b Hwf Hmod Hle Hav.
  unfold inf_nb.
  change (Z.to_nat 32) with 32%nat.
  apply inf_nb_align_go; auto.
  change (Z.of_nat 32) with 32.
  destruct Hwf as (Hb & _). lia.
Qed.

(* ==========================================================================
   2.  Stream algebra: four bytes as one 32-bit write; the pinned hold.
   ========================================================================== *)

Lemma bytes4_write32 : forall c0 c1 c2 c3,
  0 <= c0 < 256 -> 0 <= c1 < 256 -> 0 <= c2 < 256 -> 0 <= c3 < 256 ->
  bytes_bits [c0; c1; c2; c3]
  = write_bits 32 (c0 + 256 * c1 + 65536 * c2 + 16777216 * c3).
Proof.
  intros c0 c1 c2 c3 H0 H1 H2 H3.
  rewrite !bytes_bits_cons, bytes_bits_nil, app_nil_r.
  rewrite !byte_bits_write_bits.
  replace (c0 + 256 * c1 + 65536 * c2 + 16777216 * c3)
    with (c0 + (c1 + (c2 + c3 * 2 ^ Z.of_nat 8) * 2 ^ Z.of_nat 8)
               * 2 ^ Z.of_nat 8)
    by (change (2 ^ Z.of_nat 8) with 256; lia).
  change 32%nat with (8 + 24)%nat.
  rewrite (write_bits_split 8 24)
    by (change (2 ^ Z.of_nat 8) with 256; lia).
  change 24%nat with (8 + 16)%nat.
  rewrite (write_bits_split 8 16)
    by (change (2 ^ Z.of_nat 8) with 256; lia).
  change 16%nat with (8 + 8)%nat.
  rewrite (write_bits_split 8 8)
    by (change (2 ^ Z.of_nat 8) with 256; lia).
  rewrite <- ?app_assoc.
  reflexivity.
Qed.

Lemma bytes_bits_app : forall xs ys,
  bytes_bits (xs ++ ys) = bytes_bits xs ++ bytes_bits ys.
Proof.
  induction xs as [|x r IH]; intro ys; [reflexivity|].
  cbn [app]. rewrite !bytes_bits_cons, IH, app_assoc. reflexivity.
Qed.

Lemma app_skipn32 : forall (l1 l2 : list bool),
  length l1 = 32%nat -> skipn 32 (l1 ++ l2) = l2.
Proof.
  intros l1 l2 HL.
  rewrite skipn_app.
  replace (skipn 32 l1) with (@nil bool)
    by (rewrite <- HL; symmetry; apply skipn_all).
  replace (32 - length l1)%nat with 0%nat by lia.
  reflexivity.
Qed.

(** The wrapper's [br_stream] (ZReproQ6A) and the bridge's are the same
    function by delta; the bridge's [skipn] lemmas transport across. *)
Lemma br_stream_agree : forall b,
  br_stream b = ZBitsBridge.br_stream b.
Proof. reflexivity. Qed.

(** A reader parked at bits = 32 whose stream opens with a pinned
    32-bit write holds exactly that value. *)
Lemma hold32_of_stream : forall b v rest,
  br_wf b -> br_bits b = 32 ->
  br_stream b = write_bits 32 v ++ rest ->
  0 <= v < 4294967296 ->
  br_hold b = v.
Proof.
  intros b v rest Hwf Hb Hs Hv.
  pose proof (br_read_agree 32 b Hwf ltac:(lia)) as HR.
  change (Z.to_nat 32) with 32%nat in HR.
  rewrite Hs in HR.
  rewrite read_bits_write_bits in HR
    by (change (2 ^ Z.of_nat 32) with 4294967296; exact Hv).
  injection HR as HR1 _.
  unfold br_bits_of in HR1.
  destruct Hwf as (_ & Hh & _ & _).
  rewrite Hb in Hh.
  change (Z.shiftl 1 32) with 4294967296 in Hh.
  replace (Z.shiftl 1 32 - 1) with (Z.ones 32) in HR1 by reflexivity.
  rewrite Z.land_ones in HR1 by lia.
  rewrite Z.mod_small in HR1 by (change (2 ^ 32) with 4294967296; lia).
  lia.
Qed.

(** LE recomposition: [zr_le32]'s bytes reassemble to the value. *)
Lemma le32_assemble : forall v, 0 <= v < 4294967296 ->
  Z.land v 255 + 256 * Z.land (Z.shiftr v 8) 255
  + 65536 * Z.land (Z.shiftr v 16) 255
  + 16777216 * Z.land (Z.shiftr v 24) 255 = v.
Proof.
  intros v Hv.
  rewrite !Z.shiftr_div_pow2 by lia.
  replace 255 with (Z.ones 8) by reflexivity.
  rewrite !Z.land_ones by lia.
  change (2 ^ 8) with 256.
  replace (v / 2 ^ 16) with (v / 256 / 256)
    by (rewrite Z.div_div by lia; reflexivity).
  replace (v / 2 ^ 24) with (v / 256 / 256 / 256)
    by (rewrite !Z.div_div by lia; reflexivity).
  assert (Hd3 : v / 256 / 256 / 256 < 256).
  { apply Z.div_lt_upper_bound; [lia|].
    apply Z.div_lt_upper_bound; [lia|].
    apply Z.div_lt_upper_bound; lia. }
  assert (Hd3n : 0 <= v / 256 / 256 / 256)
    by (apply Z.div_pos; [apply Z.div_pos; [apply Z.div_pos|]|]; lia).
  rewrite (Z.mod_small (v / 256 / 256 / 256) 256) by lia.
  pose proof (Z_div_mod_eq_full v 256).
  pose proof (Z_div_mod_eq_full (v / 256) 256).
  pose proof (Z_div_mod_eq_full (v / 256 / 256) 256).
  pose proof (Z.mod_pos_bound v 256 ltac:(lia)).
  pose proof (Z.mod_pos_bound (v / 256) 256 ltac:(lia)).
  pose proof (Z.mod_pos_bound (v / 256 / 256) 256 ltac:(lia)).
  lia.
Qed.

(* ==========================================================================
   3.  The nil-fixed-point discharge lemmas (the amendment's premises).
   ========================================================================== *)

(** A canonical adler value is a fixed point of the empty update. *)
Lemma adler32_z_nil_fix : forall a,
  AdVal a -> adler32_z a false [] = a.
Proof.
  intros a [[Hlo Hhi] Hw].
  unfold adler32_z. cbv zeta.
  cbn [length].
  change (Z.of_nat 0) with 0.
  change (0 =? 1) with false. cbv beta iota.
  change (0 <? 16) with true. cbv beta iota.
  cbn [ad_run fold_left a_adler a_sum2].
  rewrite (proj2 (Z.leb_gt ADLER_BASE (Z.land a 65535)) (proj2 Hlo)).
  cbv iota.
  rewrite (Z.mod_small _ ADLER_BASE Hhi).
  assert (Ha16 : 0 <= Z.land a 65535 < 65536)
    by (rewrite land16_mod; apply Z.mod_pos_bound; lia).
  assert (Hs16 : 0 <= Z.land (Z.shiftr a 16) 65535) by lia.
  rewrite (lor_is_add16 _ _ Ha16 Hs16).
  rewrite !land16_mod.
  rewrite Z.shiftr_div_pow2 by lia.
  change (2 ^ 16) with 65536.
  rewrite (Z.mod_small (a / 65536) 65536)
    by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  pose proof (Z_div_mod_eq_full a 65536). lia.
Qed.

(** A word-ranged crc value is a fixed point of the empty update. *)
Lemma crc32_z_nil_fix : forall c,
  0 <= c < 4294967296 -> crc32_z c false 0 [] = c.
Proof.
  intros c Hc.
  unfold crc32_z, crc32_z_at. cbv beta iota zeta.
  cbn [length].
  change (Z.of_nat 0) with 0.
  change (NBRAID * WBYTES + WBYTES - 1 <=? 0) with false. cbv beta iota.
  cbn [crc_tail crc_bytes fold_left].
  rewrite u32_lnot_lxor.
  unfold u32. rewrite (Z.mod_small c 4294967296 Hc).
  rewrite Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_r.
  reflexivity.
Qed.

(* ==========================================================================
   4.  initbits: wf and stream shape.
   ========================================================================== *)

Lemma br_wf_initbits : forall b, br_wf b -> br_wf (br_initbits b).
Proof.
  intros b (Hb & Hh & Hv & Hr).
  unfold br_initbits, br_wf; cbn [br_bits br_hold br_have br_in].
  change (Z.shiftl 1 0) with 1.
  repeat split; try lia; apply Hr.
Qed.

Lemma br_stream_initbits : forall b,
  br_stream (br_initbits b) = bytes_bits (br_bytes b).
Proof. reflexivity. Qed.

(* ==========================================================================
   5.  The positive zlib CHECK arm.
   ========================================================================== *)

Lemma zr_zl_check_pos : forall q AD,
  h_wrap (s_hdr (q_st q)) = 5 ->
  h_flags (s_hdr (q_st q)) = 0 ->
  br_wf (q_br q) ->
  br_bits (q_br q) + 8 * br_have (q_br q) = 32 ->
  br_stream (q_br q) = bytes_bits (be32 AD) ->
  0 <= AD < 4294967296 ->
  q_out q = o_put (q_ob q) + o_left (q_ob q) ->
  upd_check (h_flags (s_hdr (q_st q))) (h_check (s_hdr (q_st q)))
            (ob_slice (q_ob q) 0 (o_put (q_ob q))) = AD ->
  upd_check (h_flags (s_hdr (q_st q))) (h_check (s_hdr (q_st q))) []
    = h_check (s_hdr (q_st q)) ->
  exists q'', inf_CHECK q = InfLeave q''
    /\ q_ret q'' = Z_STREAM_END
    /\ h_mode (s_hdr (q_st q'')) = M_DONE
    /\ w_wsize (s_win (q_st q'')) = w_wsize (s_win (q_st q)).
Proof.
  ltac2:(KReplay.run1z (kr_t_Q6TailPos ()) [] "#'iBp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3g0000S10g001OS11g001mS12Q!s1$2GS13g003eS14g005BS15f1O!s$$g006^S16g007<S17g007aS18g008FS19O1O1S1:O1S1;O3Q!sz'8kS1<Q14Q15f2!sp+:JS1=O3g00:hS1>g00<ES1?f3O1O1!sb+=aS1@g00>>S1AQ1?f4!se&?]S1BQ16Q18!s%'!tN&CO1S1DO1S1Eg00@:S1F!s_+O2O2!s[-!sL$GO1S1HO1S1I!u'$g00AYS1Jg00B9S1K!t=$BYS1LQ1?f5!tN&CnS1Mg00EMS1N!t'&3g00FgS1Og00GBS1PQ1=f5O2S1Qg00G^S1Rf5!u&1!s%kH!vv%S1S!s/%!s$,S1T!s95U!s93O1S1V!v<%!w@&H:S1Wf7O1Q!wG$IWS1Xg00K4S1Yf7O!u|%LPS1ZQ!s7'O2!xd-MnS1[Q!xg+8!t2%\!s]$OOS1]Q!s3&PnS1^Q1Yf8O1Q1=Q1X!s3&O1O3O3f7!s{'Q!sv/!x[&_O1Q1]Q1_O1S1`g00RNS1aQ1!sc$Q1`!wZ$RnS1b!sg$!sd':!sd%cO1!s=$!t+&f0!sr$!sH$;!sH%dO1S1eQ!to%;!to/;!to+:O3i201zpB0120f1Q1=f7O6!u'-=!s~$!t<$!so$:!so/:!so+9O3Q!tw,d!tk=<!tk%fO1S1gQ!uf-gO3!tT/8!tT3e!sS/e!v;$SJS1h!sI$;!x#%ShS1iQ10!s%$O!{w%TBS1jQ1KQ1jg00UcS1k!t0$O2S1lg00V@S1mg00WbS1nf>g00Y?S1oO2!xP$Z]S1p!sa%\9S1qQ1IQ1?f>O1O2!s{+]WS1rg00^5S1sQ1kg00^SS1tf!}g%!~4$uO2!tC$O1S1vQ!sM$!sf$1!s/$!xK'?!v<%wO1S1x!sV$g00_1S1yg00`PS1zf0!sI%{Q!s2%n010!s#$2000!w-,g00aoS1|!t2$0Q1rQ!tD'g00cOS1}Q1Wf?O1Q!{k%!tG&~O2S20!tw&!tK$clS21g00eJS22g00fiS23g00hGS24f?f0O2S25g00ifS26g00kGS27Q25O1S28!}7%lbS29Q28O1Q20O2O2O2S2:g00n@S2;Q15Q2:!}c'oaS2<Q1w!sR0=!xs$x!uT$w!zI+!u4$}!zI&!u7$!sY$Q20O3O3O2Q2=!v<-101Q!uV%>!#3<$!uY'11@S2?g012aS2@Q2>g014=S2AO2O1Q1mQ1nQ24!s>%5gS2B!wI$2Q!y:%!t01g017JS2C!uv$i211xi221bn0112100021112210122!x#01Q2C!s}$3!zv%!{5$18kS2Df0O1g01:HS2EO3S2F!{@'1;iS2Gg01=GS2H!yW&!y4$!sW$>eS2IO3S2J!sv+@CS2Kg01AbS2L!sT-S2MQ2KQ!s:%!v<'3!wC%i233q''!}Q$3O2!}Y%!tQ$PQ1=f;O2Q1Rf;Q1V!#7#&Q1@!}g$B!wc$uQ!#:b$=!t7%NO2S2OQ1E!xG%PQ!#;a$!sD&QO3f5!t$&=!t$%>!t$&1!u9%C?S2Rg01C_S2Sg01DKS2Tg01E7S2U!sI%E`S2V!s1%FIS2W!s1&jS2X!#<W$2S2Yg01GHS2Z!sC%H1S2[g01HPS2\!sH%]O3Q!sE$Q2\O2S2^O3g01HoS2_O2Q1aQ2S!wu%J!s0$g01I[S2`!sv%J9S2aQ11f2O2f!s7$WS2b!#4l$4g01K5S2c!s5$g01KSS2dg01L7S2e!s;'LbS2fg01MAS2gQ2gg01MaS2hg01NAS2iQ!sQ&Q2fQ!sG$Q!sB%eS2j!tR%OPS2k!s1%P3S2l!va$8!ux+mg01PVS2n!sI%Q9S2o!sI$EO2S2pQ!sW&9O2S2qO3!ut$Q\S2rQ!sN&IO2S2s!uE$RCS2tO7g01RcS2uQ2gO1Q!tr9Q!tm$Q!th$!sp'=O2S2vQ!tY'SES2w!sE-uO2Q2qO3Q2pO3O3Q2rQ2mO4Q2tO7O8g01Sh!t8,hO2S2xg01TJf0f2g01U<S2yQ1Kg01UVS2z!ze&Kg01V6f0f2O2Q2zO3dg01V!#:`$=f1O3O4S2{i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!|4$7i284__x!|B%8!{%%!|1+f1!|0$Ef0!#@I$I!#>i+!|M0f1O2!|=&f2O3pB1000pB1127!s+$8f0!|R&A!|R%|!}#&!s5&}f<O3i297__arith!tw$9i2:2H0!tg$:i2;1H!s1$;f1f0O2n201!#4J%!#4d$000!~9?<!#6L$!tt&!t\&!#=~$2~!#>V'2P!uu+g01WAS30f0!sZ$Q1=!#>:&Q!#=f$30!t5$E!~W&2Q11f0!sM/2y!yP'Q30!t%$EO2g01WaQ1=Q2OQ1E!#4R+<!#3P$<Q1V!sK$XBS3!wO+E!s}$S32O1S33f6!sZ&>!sZ%?!#4+%!~M%!~K'Q!~&&Q!}{,X[!{T9!{k@p!{2$v!{2'6S34Q2xQ2{!z,%!yy%!yp%Q32g01Y?!xn%S35f0!x8%!x2%!x,CO4O6Q2Qf0O6!s]$;!uu&30Q2~!wK,!vR$!vU&Q2QO2Q1PQ2QQ16Q17!s%'C!#8o%1S36!x_%!s[-1z!#7u+37!vc$Q37g01Y\S38!so$9O1!t&$!sb+!t<%N!x[&!s7&g01Z<S39!#BL%f0O2S3:!sw&:!so$SO1S3;!#:C$<1i!{u$<!s|%!#9N&>!tW%<Q1IO2f9!tv-!sE$!#A+$3=!sY%3=Q!uH<@!sP%!y,%Q3>Q!uC-!sr%!sH&?!uO3!|2%!sD&@!u[1Q!uV%A!uV'A!t,&AQ!uN%!uI/!ta4!~?%3B!sZ&B!ta/2|!v~4}!tI8B!tI'C!sm&C!tI2!vj,B!t>%D!vj%0!t]3!y,$S3E!sn&E!v@5!sH&F!v@9D!#3L&!tr4E!tr'G!t&&G!tr4!sq1E!sq<F!sq'H!sq&H!sq0!uc,F!tz%I!uc+!t,-G!sB%J!t08I!t0'K!t0&K!t00g01[YS3L!t5&I!sq%M!}9&!sn%M!s1+1EO2S3N!s?'!#88&K!s\%!#A}$S3P!t'$!#8e$000g01\JS3Q!sS&J!sS%R!t1%3!#9\&3OQ1@!#9y$g01\kS3SQ!sx&O2Q3PO!#9c'g01]HS3T!sE'Q1R!tj,U!uv-!tm'L!t@%V!sI&W!v#&W!t'&!s|,oS3XQ!sN&!s|$E!#>K$3Y!s|$!s7$!s|+M!s|%Z!s|&[!vC%3[!#Ks$!s|,^VS3\Q!sN&Q3!#Ek&3S!sn&N!sn%]!#9q-!sa&_<S3^Q!sA'!sa,!tQ'O!sa%_!sF&_!sa'Q3SQ!s<'!sV/PO1O1!s=+!vG'fP!ud$fP!#9R%!z1'R!sT%IO2fJ!sP&R!sP%S!#G&,!s%&2RQ2Sg01_bS3`Q2U!s:$!#F,$[!s%-\!u$%aO1S3bO1S3cO2S3d!sW03bO2S3eQ2^!#B=$TQ!#Gp&`NS3f!s1%a7S3g!tJ$!wD$h!sT$S3i!sp'V!s+$Y!tR,3cO1S3jO2S3kO3!sM33d!s:+3eQ!t3$Q3h!t_'aO2S3lO3!s$'Q2_!#38$!#HD2Q2`!sw$!s+/!#=1$f2Q!#HP$3O2S3mO4f4!sA'O4f!sY94!sY&4O2S3n!sY1S3oO4!#>-&Q2d!#=m8!s=934Q!#G;HqQ2r!#GA&n!s+$!#HV'7Q18!s+$!#\'$3pO1O2S3qO3!sH'8Q3pO1S3rO2S3sO3!#GH'S3t!tN,d!#@5T3s!#@5/S3u!su`!uV&q!uY4CO2S3v!#IY's!t>&!t;avg01a`S3wQ3!u7,x!wVL3w!tW,O8!s$%!#C%:!#Ik$!#Ic$i2=4__x!#F,$=i2>4__x4!s4$>Q!}~/35!#F]%1!#75'!z>%yf3!#7%+S3z!sM&3!#F,%{!#Jg+2!s]&3O!#Jg&S3|!#3G%!sq$}Q1Pf4Q1I!#8v0!s+2!#Jo'!s+$=!s+$>f0f6f5!#;>%V!#4O$A!s2+f;fIfQf>O8!#Jt&?2H5!u\$?i2@2H!uh%@!#En<i2A1r!sc$Ai2B2q!#FS$Bi2C2H3!s2$Ci2D2H2!s2$Di2E2H1!s2$E!s+$:!#FL$i2F6__sat!sf%Fi2G3_H!#NE$Gi2H3Hhv!s3$H!tY+0!tY3!#Gi$i2I3_!#M0%I!sSEJ2_!#MQ$J!#MQ>!#Gj$IO2g01bGQ!#FP%:f1f0Q3LQ3<!#8r%!#<5$<O2Q!#>2-3?!#6s%~!x-1Q3QQ3!#M<%!#=m+?!y^+Q3S!sb'O2Q3~!ye,Q3T!s@'Q!#=X12|!t;%40!#=%$40!#=L/Q3X!sI'Q!#=<13D!s`&1!uA%41!#=0/Q3\!sI'!#='/3F!#<w2Q3^!s<+!#<r4DO1O1S4!#P|$Q4!uJ-SQ!s<'!sV/E!#<r8!tx$3Q1RfE!#<u+I!vZ$A!#Cj'!vf'JO2O2S44O2f?!sf&!#Ea$fH!#=09Q!#='+!#;9'e!#;M5lO3S45!#<i2Q!#<F'!#=A'3eQ45O3S46!#;WZ4Q3mO4f2!#;M/!#:tF!#95D!#8`tmO3O3S47!#8X9!st@sQ3wQ47!#7\/!#7ZF!#7R$!#7J6zQ3{Q!#6R%IQ1@f3Q3y!{A,!#6GS!#I6$48Q3Of;f>fFO7!#6?$!#69$!#63B!#6-$!#6$$!#5z$!#5t$!#5n4!#5d$O5Q1ig01caS49Q4!#Rd$2Q1pQ!#o6'?!#j%%e=S4:!#hW1Q1Af0!#Ep$3S4;!s>-!|+$1F!#j-$S4<Q1}Q1@Q3=!sA+!t&'!#z\%I!#ve$!sg%JQ1KO1Q1L!t+%L!sR,3Q1>!s{%!s$%i2K2b!#hQ$KO2Q1iQ!u>;@O1O2Q!u9/!u#/!tp,?!~9'@!tgJ@!tg8!ta%Q!#sz0Q1j!tb$j!te,AO!#s5'Q1r!#r\&tQ1;Q!#rw-4=!#rw;!#T'$4>O1S4?!#^7$!#raBQ!#r\-!t%,}Q1WfBO!#rW&!t#&@O2S4A!#rW'Q21Q22Q23Q24fBf0O2S4BQ26Q27Q4BO1S4CQ1@Q29Q4CO1Q4A!v-%S4DQ!#r/$4DO1!sH$<Q4>!sH0EQ1[Q4?Q1]!s@%!#r&$!t_$!#r&&!tb$!sY$Q4A!#r&%4E!#r&1!u%%F!w^$!#r&%Q2?Q2@Q4FQ!#qs24FQ!#qn?Q2C!uN$!#q_6!#qQ/!#q5$!#pb&Q!#pG-AO!#pG/!y2$3O2f0!zi9B!ziJD!|[0B!|[NB!zr8!tY6C!tY'1!~W41!~W&!~T6!#YZ%!tt%F!tt0C!ttD1!tt+C!tt,!s[&!~A%!|`AEO1O2S4G!|c,!|K>!#Zk$4HO1S4I!|KeF!|K+!t#&JO2S4K!|K9F!|K%L!|K'LO1S4M!|K'MO1Q4K!|%'N!|K'N!|K,H!sH0O!|K$I!|K$H!|K+F!|K/!tb$!sY$Q4K!|K'O!|K3!u%$P!|K7P!|K5P!|KFL!|KaE!|K<!zj%4GQ4:f3!z^44!z^=4!z^/I!z^0F!z^D4!z^+F!z^,4!z^,!tQ-5!tQ=5!tQ'44!t8<5!t8+G!t8,5!tm'!{nCIO!#9P/!{k>!#a>$4QO1S4R!{keJ!{k+!t#&SO2S4T!{k9J!{k%U!{k'UO1S4V!{k'VO1Q4T!{I'W!{k'W!{k,Q!sH0X!{k$R!{k$Q!{k+J!{k/!tb$!sY$Q4T!{k'X!{k3!u%$Y!{k7Y!{k5Y!{kFU!{kaI!{k@!z'$7!z'=8!{V/R!{V0J!{VD8!zD+J!zD,8!s['!t:49!t:/O!s>&48!t1@9!t1+K!t1,!so&!{MCM!{ML!#f]$4ZO1S4[!{MeN!{M+!t#&\O2S4]!{M9N!{M%^!{M'^O1S4_!{M'_O1Q4]!{''`!{M'`!{M,Z!sH0a!{M$[!{M$Z!{M+N!{M/!tb$!sY$Q4]!{M'a!{M3!u%$b!{M7b!{M5b!{MF^!{MaM!{MC!y|';!y|/Z!{80M!{8D<!z,+N!z,,<!sx%!sR3=!sR+O!sR,!s;$!zWCQ!zWLR!yV%cO1S4d!zWeR!zW+!t#&eO2S4f!zW9R!zW%g!zW'gO1S4h!zW'hO1Q4f!z5'i!zW'i!zW,c!sH0j!zW$d!zW$!$C_+R!zW/!#o2$4fO2Q4f!zW'j!zW3!u%$k!zW7k!zW5k!zWFg!zWaQ!zW@!yE,?!yE+Q!yE,@O1Q1hQ1pQ4:fAO1!y@$!yU9f1!yHHV!xG%lO1S4m!xG$S4n!yK`V!yK+!t&&oO2S4p!yK+S4q!yN0V!yN%r!yN'rO1S4s!yN'sO1Q4p!y+'t!yN't!yN,l!sH&S4u!sK%v!yQ$m!yQ$l!yQ+V!yQ/!th&w!s_$Q4p!#[P$xO2Q4v!yW3!u5$y!yW7y!yW5y!yWFr!yWaU!yW9i2L1n!s3$Lg01fYfAQ1@!s%%g01h5S4zQ3SfRQ16Q1UO1S4{O2S4|O1S4}Q1BQ3;Q!sI/TO1S4~O2S50O1S5!#5^%BQ4~!sM+3;O2S52O1S53!sE+{Q4z!}Q$2O2S54Q1a!{9$f0f9!zy$!{H%g01iLS55!#y@0!s%g3jO1S56!xO$5!$S=$!s$NS58Q54O2S59!}C,!}N0!$-K$3i2M1l!w5$M!uM-!}h&S!sq%:!si6f0Q55Q58!wc+!vl&SQ4{O!vi$;!wS0SQ!wK%<O1S5=!wK4S!$+#$1S5>!wH1S!wH'?!#kY$012MS5@!tz0MQ1N!#8$%5AQ5@g01jkQ4}Q51Q53!x6&g01lES5BQ!yA$5CQ5BQ50O1!s-$2!s-$!sj$8!vF/5AQ59O3eQ5:fMO6Q1LfAO1f1O6g01mYQ1KQ59!y1'O3g01n6!s;%O2O6Q5CQ1!#mF&4}O!#m;$}!$-b%!tG$<O!$/;,5!$HU$Q5=!sI-3SfT!z`&D!sS/4zQ5DO1S5E!s[&E!s[,fU!sP1!|z$!tL%!s2$!sv&FO2g01nTS5GfV!w~$S5H!#kz%!#lU&=!s>&I!#o]&SfX!xQ%!#fO/S5JQ5GfW!xT&K!sl&W!sl,!s>$L!sl,Y!s9$!sl3MQ5GfX!tn&!#r6%fX!sl+!s>%!#q9'SfZ!$2O+!sl-PQ!$2S'Z!y,%Q!#p~$5R!w1'Q!#s?1!sT%\O!#og&!sy3SQ3QfZ!up$Q!$@_'4{!#yX$5TO1S5U!s<%f[!{w$!{#$3Sf[!vL&Q30!s2+!#sb,!s:&!$2F%!w2%V!x&,30f\!s<&!$29%5W!wE0Q3X!sH&!xM$!t_$2S5X!si$!s7$30f]!si&Y!vg%5YQ!#st1!sH&Q5T!uP&3Sf^!s|&!#sr-!s;'!sN,0f_!s9$f!$1W-!s:&!sG&`!s3,Qfa!xx&Z!vd-~!vd&[O1S5\!vd&b!vd'~Q3Sfb!yD&Q30!s2+!#~/'5]Q3T!s=&S5^!vj'!s4$_!vj0c!s<&`!vj&`!zC0S5aQ3X!sK+b!v_$~!vp&c!vp'~Q30fd!sJ&d!vp&d!vp0S5eQ3\!sK+fQ5[!vv,e!s<$!vv-S5gQ3^!s>&S5h!sT-0ff!s<$ff!sS,iQ3S!s=&S5!$,K$0fg!s6&k!w,&h!{~$!w&,3;!w&&lO1S5m!w&&i!w&&3;Q3Sfi!#3G&30!s2+!zh/!s:%!v|&!}@%n!v|0j!s<&o!v|&o!}S0Q3X!sH&Q1R!t_&2S5p!vv&3;Q30fk!si&q!vv&q!zh4!sH%Q5l!vp,l!s|&!zh0l!sN30fm!s9$fm!zh/!s:%!sG&n!s3,!$=h&p!~p+S5r!#~y+!sC%q!#3c$sQ!$#,-5s!$#,'0!s3,!x-,tQ3T!s>'S5uQ!$=m7r!t$%v!sL&w!vp&w!#4J/S5xQ3XQ!sL+yQ!$=c7s!sr%z!sL&{!vy&{!zq2|Q3\Q!sL+}!$=d5t!so%~!$#k2S60Q3^Q!s?&S61!$#q5u!sb$6!$#[%6!v-,63Q3SQ!s?&S64!s\0v!s\%5!sC&6!wA$!#:v,v!#:v,v!#:v%!sG,!#@%,fGO1!#?v'!#uP$O!#?h+!#YP$O!#?],w!#?]%6!$Mm%67Q!$o^$fP!tL,x!tL-y!tL44z!#SH&R!s2&!tm>K!tm/D!tm3=!tm3{!tm'8!tm&8!tm'U!tL,>!tL-?!tm7G!sG-G!tm@O!tm/H!tm3A!tm2p+01!w%&S69!tp&9!tp'Z!tO,I!tO-J!tp7R!sG-R!tp@S!tp/L!tp3E!tp6!w+&S6!$RG%6:!tp'_!tO,T!tO$5F!tC+p+01!$-N$!s0$!$-Q%!t`7W!t`/P!t`3I!t`6!vw&S6!#5z%6!$fh$O2p+01A!tN,I!tN+J!sG$faf1O1Q!#AN&fM!~3'fcf2O1Q!#BU&fU!s?+ef3O1Q!#C\&f]O2S6<!#5l%1!$0o=]Q2^!$0K-2^!$0B&!$E,$gQ11!#:%$6=!$E8%57O2S6>!$EZ+!sP-3;O2S6?!sP'6O2S6@O3Q3d!$Ec0!tU%!$1i+!t;/{O2Q!t,46=Q!so$!s:0?!$G1/l!$2h%!t6+!$2@+O!$2B83n!$202m!$E~E!$Cu?vg01oES6A!$eW%!v/%B!$BmI!$B;-!$2jV!$Fm'!$hv$6CQ6AQ!tLL!$D;AQ3wQ6C!srhm!tfs!$iJ'!sraq!tftq!sr2g01ol!st\!$8:$!s+/!$8F&6B!$8F%!$8V&!z<$4~O2Q6C!s>5{O2Q!$JM$S6D!tq+!tP?6DQ!{;+1VO2!$8p&!$IP'!$IXN!s+$!$8|61Rf3!#8c$3}Q1Rf4!#8p%QQ1Rf5!s3&PQ1=f6O2Q1Rf6!s:/7!#7a6f8!#7\$f9!#7W+f:!#7R+f;!#7J$!#S}%6E!#7J&B1!$Id:!s+;!$:[9!#8\%OO1!#90%!#9D&4zf^O1fDfEf@fAf<f=f8f9O<!$:n$i2N7__sat3!$hE$Ni2O!s7&!vq%Oi2P!s7&!w0%Pi2Q3H!v}&Qi2R3H!w8&R!$;W11!$Jd-S3H!we&S!s+$;!$I11!sS0T3H2!$Kl$T!s+$:!sS?U3H2!$L5$U!s+$E!sS?V3H2!#[W$V!s+$D!sS?W2r!$LE$Wi2X2q!$L]$Xi2Y3H2!s?%Yi2Z3H2!$L_$Zi2[3H2!$><$[i2\3H19!s3$\i2]3H1!$NC$]i2^2r!sY%^i2_2q!sr%_i2`3H1!$?O$`i2a3H1!w[%ai2b3H1!wW%bi2c3H1!wS%ci2d3H1!th%di2e2r!tM%ei2f2q!t3%fi2g3H1!t4%gi2h3H1!s@%hi2i3H1!sY%ii2j2H!u#%ji2k2H!t~%k!s+$!$@\%i2l2H!tq%li2m2H!tp%m!s+$?!s+$@!s+$Ci2n!yN&!tl%n!s+$P!s+$O!s+$N!s+$!$AK5O7!#MG&zfAO1Q54O3!$s~%5?!s>$!sD%yf0O1fT!#`p%0S6F!%4P&!#B0&38Q5!#PB$!s1$=!#M{'8Q5>Q16Q1G!#B1%38!#D?'6Q18Q3rO1!sA&6Fg020PfSfMO2Q5?g021iQ5;Q5=Q5>!s]&O4O6Q1z!#dP%!%50'y!s:&O1fSO3!#m;%UO!#m;&!#iE$!sQ$!$v/$4pO!#Lt%f0Q4pO3S6GeQ6GQ5HQ5JQ5KQ5MQ5NQ5PQ5RQ!#\O&3;O2Q!#TO'!#\9&!#TO$[!sD$!#\9&3!#TO3!s:%Q!#TD1\!#?;%!$kL%6!$kL,!#\-'!s^%!#T90]!s^&I!#6-$6I!#[{5!s^%!#T9,^!#6^%!#[{1!sN20f_!s9$!#[{2!t?%J!sJ&`!s6&K!yD$ZQ5]Q5^Q5aQ5bQ5eQ5fQ5gQ5hQ5iQ!#XV$!#XL,!#]<$U!#X61!#_x$i!#_#%!#X6$4!#_x3!s:%Q!#_m1j!#_&$6L!ve&L!#_m3!sH%Q!#_b1k!s^&!$n#%6M!#Wx5!#_b3l!#_b6l!#_b4m!#_b$!#Wx1!#_b,n!tL&N!v>$rQ5tQ5uQ5xQ5yQ5|Q5}Q60Q61Q63Q!#T%$!#Sj0fv!#;}$v!#LV%!{p%!{`$x!{`+x!{`'X!s4,3fp!sh&x!sh%y!#Kp$Q!#Kp0K!#V}'6OfS!#Ks&4!#Ur'PfU!#Ko0?!sW,QQ!#>H/!$Ui@W!s+$X!%F?$2S6RQ3dO3S6S!sM06R!$V846RQ3l!#L'71IO2S6TQ2]O3!#K%&T!#Js'S6UO3S6VO3S6W!$Vl6k!$Vu+45O!$kB[7!s626!$jw%7O2O4O4f2Q3n!$kL-!sM&3!sM&5O2S6XO4S6YO!$k:~!tJ$l!uf$pO2S6Z!$kE<8!$kE&!$kH'6[!#7h%3S6\Q3sO3S6]!$Vr'!$Y$~1!$m@06C!#G]$!#Igf!sw%Z!uu36[O2O!$k^<!sy@w!t~'mO3S6^Q2r!#N@+!#H>Zi2o4__x!#CJ$oi2p4__x!sT%pi2q4__x!s\%qQ!}F8!$k;'4!#7'%1Ef7O2S6_f6!#6v,!sJ%6!#ht$6`!s6&2Q1@f4!$kd$!#4+&@f6Q6_O!%7,0}f4!{1%af6!sz'!s+8!#HB7!s+$o!s+$p!s+$qf0f9f8!$5V$!#]e&!#ft%!s5-XQ1Y!s5-Z!s51W!s2&f>frfwfzO!$[i$9!#Ah,O!#B$&012[!s+$\!$\yAW!s+$X!s+$]!s+$`!s+$a!s+$b!s+$c!s+$^!s+$_!s+$d!s+$g!s+$!%9L$i!s+$j!s+$e!s+$!%;~$!#DQ$l!s+$!#D94!$^GL!#DR5i2r9heq_wrot!tA%r!#AV+wO3S6beQ6b!#DM%1=!s+$!$234!$2':l!#C%%!$gt%!s/$!$1mN!$rM$2O1S6c!$7y1YfGO2S6d!$1Q%6dO1S6eQ!$1Q$6eO1!$rn$O2S6f!$1P%6fO!$1P&!$3g$Y!#4x$g!sS/hQ1[f1Q1]Q6gO1S6i!$1Z%YO!$1Z,!s_$f3O2f3O3S6jO3O2Q6h!$0_1!#<y$!t3&kO2S6lO!$+:$!$1a-6l!$1a36lQ2B!#g1&!$1a8!$1EG!$IQ&!uS$S6mO!$1H'!#II$!xE%fV!xD@!wN$1!wn66cQ21Q!vO$Q1=Q6iQ!v#;!us%n!us,!uq'n!uq5n!uqK!uE5g023=!%WB%g023_S6o!{4&!s;$3Q1lO2Q1kf!$bP$S6pQ1KQ6oQ3{!uvB[!zf7sf!uA$!zS-\fJO2S6q!zS'qO1S6r!zS'rO1S6sf6!z%'!$9$&6t!zV2!%-4$6uO1S6v!sV,w!%\?+!sB%x!zZ&\!zZ/!sc&yf6O2S6zf6!$?e$S6{Q6w!z`8!sX&|O2S6}!wk5}!wk5}Q2BfJ!z^d\!z^1~!x?,f1!#:@+=O3S70!#Q2&!%_9'!vH$!#?k$1S7!$<9&[O!%_E,!sD$S7!#=R$1!#R7&6x!$5{$s2AD!t>$s!%G5&}Q1W!sh%Z!se+O2S73!#H6&f5Q73O3S74eS75Q74Q5G!$+\%S7!%Fy&[O2Q!$0j-]!#K\/!#GQ%77Q5Gf\!#k^$78!sa&\O2Q!$0_-^!$%B/!sa'9Q5G!#Oq&7:Q6<!#I3'Q6J!sS3;!$0F+_!v,%!$|\$S7=!sZ&7<!$0F7aO1O!$0F77>Q3Q!#P$&7?!#Rx+`!#Rx/`!#Rx&6K!#|Y,7@Q3T!#PU&7A!#Rw2a!s?&!%Bs%7B!#Rw/S7CQ3X!sK+D!#R}2b!s?&!%#3%7E!#|=07FQ3\!sK+G!#S'/c!#S'2S7HQ3^!s>&S7I!#S1/d!#S1$d!sS,JQ3S!s=&S7K!sM&e!s6&L!s6$Q!$+P&7MQ!$/y'g!#Re&~Q3S!$+a%O2Q5k!vR/NQ3T!$+}&7OQ!$/g1h!s?&!%;]$Q7P!yK0S7QQ3X!sK+RQ!$/\1i!s?&S!vR&S!vR2TQ3\!sK+U!$/\/j!#hk$!vR/VQ3^!s>&S7W!$/\/k!s<$fk!sS,XQ3S!s=&S7Y!sM&l!s6&!%:h$Q!#SA%S7[!#V9+n!#V9/n!#V9&6N!vR/\Q3T!#Sq&7]!#V82o!s?&^!vR&^!}Z0S7_Q3X!sK+`!#V>2p!s?&a!vR&a!vR2bQ3\!sK+c!#VD/q!#VD2S7dQ3^!s>&S7e!#VJ/r!#VJ$r!sS,fQ3S!s=&S7!#wV$0fs!s6&!%UR$Q!$'@'7i!$/D+65!#Ib'Q3SQ!$'F%O2Q6!#Ii,S7jQ3T!sC'S7k!$/08w!#3O$l!sL&m!vc&m!$/007nQ3XQ!sL+o!$/08x!sr%p!sL&!$3'%7!$3'0S7rQ3\Q!sL+s!$/05y!so%t!$/037uQ3^Q!s?&S7v!$/05z!sb%!$1A$Q7w!sb,xQ3SQ!s?&S7y!s\0{!#5x'S7zQ1!#ZA,!wT${Q1Rf{Q1VO2S7|!tA&!#::'}!tA%}O3fu!s\&}O2S7~Q1Rf~!s\%80!#Z;%!#Z$'!#Yt'!#Ya7!#Y^76RQ3kO3S81!s=&!#YW'!#Xn'3eO3Q6U!#X?&!#Xf36@Q!%0F,S8!#~=+!t:+!t++!s{,dO3Q6V!s]$8!#Y8/O!%EVI!%E376O2S83O4O4f6!%EhC3!s6&6X!sS/!sa1!#YY~!$#7%Q2rQ!#XkM!#~_I8Q1!%y6$2S84!%E9/!t/`!sr&q!srJ!%4jg3v!#\`3:O2S85!#YlZv!u:0!#zx\!#YX$!#YP$Q1!#Y?<2!#Y?+!z_$6f4!#Y?35!#KJ%!s3$6f2O3Q!#YK&Q1@f5Q86O!%EV%8!#qY'=f5!#Y2?!#Y8If0f9f^!#Y4-EO1O1S88!#Y7+!s8&9!#Y:+!s8&:f>fYf]fw!#Y3$!#Y%~!#Y%~!#Y%i!s+$r!#7u+72O!&'A'!#Xn$!s@%!#Ki&]!vc%;O1S8<!#L-%8<!#Ku%]O!xR$!%|_$3!#Q}'4B!si$!#S^$x!&'?,6xfPO4!#=i&x!sI+g024^g025:S8!tS$8=g025Y!t2+@Q1=g0276!$a8$O2i2t1k!t?$tg027VQ2\Q2\O2O4O3O3e!t15!#Pz-=!{1$!sO%6y!%j4+fZfP!#wD'71fZ!v9+6x!v9+f!#[;0!#SC']fKO2S8>!#SC%8>O1S8?!#SC%8?O1S8@f7O!#Rk$8A!#SC%8A!#SC'!w&%B!sJ'!#O+%!wF&CO2S8!%dR$1S8E!w3&!#Oa'!t_-6wQ6|O2S8!%5r%S8GO2f[!#yn+f[Q8G!uP'f\!sf$!#V<?^f1O2O1S8H!#SZ%!um/_fMO2S8I!um'IO1S8J!um'JO1S8K!$-w$O2S8L!um'L!#V21!#OC$8MO1S8N!sV'!uy&!sB&OO2S8!%-]&S8Q!#U#+8PQ2B!$y[&oO2S8RO1S8S!#U,X_!vV'T!#U0%8UO!#\h6KQ2z!vF$!v[<f1O1Q8QQ!tX=!t%42!x@'3!x@'!uX%DQ2BfK!#WY,!tq%!#vA,3!yW&WQ8V!~1,!sm&f^!sV%XO1S8Y!xa@!%@-$lO1S8Z!#d=&<!t[0!xm/`fNO2S8[!xm'[O1S8\!xm'\O1S8]!$4Z$O2S8^!xm'^!xm2`!tm%_O1S8`!sV'!xm&!sB&aO2Q2BfN!xT-!${[%!#e;%O2!$x+1Q!sG$2S8c!uR-!&6;'zf0O1Q1t!tS+!uT6af!z3$!#e|&8dO1S8!#e|&8eO1S8f!$6|$O2S8g!uT'g!uT2a!u8%hO1S8i!sV'!uT&!sB&j!uT%O!uT-!$vX%!%v|0!s%p!#u[%!s$ZS8l!u@$1S8m!#g5'24Q8kf0O2S8ng0282S8!zm$S8pg029^S8q!{9'!$x`,2I!sJ%r!$r248nO1S8s!$r521122Q!sr%8b!sf$S8tO1S8u!~SY`!uL&!~P&v!~P4!}M&!yB=^fLO2S8w!yB'wO1S8x!yB'xO1S8yf8!yB'z!yB'z!#8N+!}S${!sJ,|!y9&!}r&}O2S8~Q2B!$P[$!y<%90!sC$9!s'$2!~l,!su&93Q9!#=w,<Q8MO1S94!~`FkQ13Q8h!|m+Q8ZO2S95!|s4k!|s$96!se4t!#4,+!}`$S97O1!%L`/98!}DObfPO2S99!w$&99O1S9:!w$&9:O1S9;f<!v\&9<!w$&9<!w$+97O1S9=!sJ'!v}&!tj&>!}8%P!vz-!%QE$1Q!{O+9@!{O/9!&@M$9AQ!{J&9BQ!{E+9?!{E49C!{E59AO1S9D!{E?k!sf+E!{BYa!{B09F!#:l7!&G+%!y+?!#8^-!y/-O2S9G!y+&!xt0vQ!vN$9BQ!up4!uh:!uX=!u+==!{2I;!{,1H!u#64=!u#~20g02;>S9I!tx32Cg02;XS9JQ8tQ2E!tt$!#>`+!#49'Q9J!x~$R!x~$!sO$S9Kg02=8S9L!ss+Q9KO1S9MQ9MO!%>f,2D!s?$Q2EO3S9N!s?&2GQ!&D&&!s^&O!{X$2IO3S9P!sb'!y`$!sA&8TO3S9QO2S9RO!#@=$jQ9MO2Q9LQ9NQ9R!#6&%!to%S!s=$PQ9QQ2y!t>$IO2S9T!sK&8TO2S9UO4!s$%!x768u!v'7O2e!xc;g02=SS9V!xP&!#><-4=Q8mO2Q8pQ!#9b3!#9Z:!#9G;!t[194f\O6Q13!#6a%Wf]O6!#8~+8!$~K$9X!$CH$!#K6$Q13Q!#7`$Y!s;/!{2C9!$v'%1!s6'2!#A8;9!#4/$!#7@79X!#740!#716!sJ$!#5U&!#={/!%9J$9Z!#5R%!#5O+8R!#5O2!#5L5Z!%0w4!#5I,90!s`;!#5FG^!#5F0[!yJBm!vD$S9\!}s-!sZ-S9]eQ9]e!#M;>2zO!#yf&8~!#yf&9\!~z<!ta1kf\f\O2S9^g02>3S9_f\O1O6Q8E!y,,i2u3Hc!#Uo$u!#~,C8GO!#{I+8!%^O48F!#{IJ!#zu-e!$#MW!v<%!#}V66|O2S9!#BY&!u#,9`!u#49`!u#Xi2v2W!%wU$v!{=$31Q70O1Q!#{E$76Q77Q78Q79Q7:Q7;Q7=Q7>Q7?Q7@Q7AQ7CQ7DQ7FQ7GQ7HQ7IQ7JQ!#uw$!#um$7MQ7NQ7OQ7QQ7RQ7TQ7UQ7VQ7WQ7XQ!#ru$!#rk$7[Q7\Q7]Q7_Q7`Q7bQ7cQ7dQ7eQ7fQ!#os$!#oi$7iQ7jQ7kQ7nQ7oQ7rQ7sQ7uQ7vQ7xQ!#l4$!#kx'7{Q!#kd/}Q7}fWO2O3fuQ7~Q!#kK[!$DQ:!%t1\6!s64!#j$%!$D?16Y!#iW~!#iW385!$B+,\Q3q!&/c,!#gC`m!#hYO!#kL@q!#jAl!ua%85!#i'+6Z!#hx_6^!$CXa!s+$!#hvE3Q1@Q86f5!#hl32f!~Z$`Q!#hJ,Q6aO3!#hEc8Q88Q89f^Q8:f>!#gn+!#e>$!#gn~!#gn~!#gns1}Q72!w_%!#gu0!#9$?]!#dz01Q8|!$5:+!#Qx$a!#f8%^O1f1f8!$7u$Q8}O2S9b!#914!%Wz49b!#S:0!#91<!#=--!s-$!#K'&6y!uAV!#Qn$!#Ug$!#U_$8yf1!#QU&c!#QU&c!#QU$8{!sB'!uw&!uo/Q!&\B%!up,d!up5d!up5d!upWi2w5!$G7%012w!$9p/!#jf26yO3O3S9e!sI$!#j=6!u~+>!u~$?!ub$@!$#+%!#iS$9!%VY&9!#_$&9!#_$%8BQ!sC'!#n98Q9!%V]&8CO2S9h!v5%S9i!#j@=!tb+!$@8$!$@0$6sQ6y!tV'j!tV'j!tV%6v!sC+Q9eO2Q6|O!#eZ&9kO2f[fQ!#j},9k!#j}H!#jo/!vG+I!vG$J!uv$K!vG&!#iy$9l!to'm!to'm!vG&NQ!sC'!|N-MO!$>V&_!vL&l!vL'OO2S9!$EV&S9o!yK-n!#jk19pO1S9q!#Lu;!#j<_9oQ!t%N!#j<99h!#j<79rO!#^N&8WQ9r!#4H'!#ixC!#ip>!wn+[!wn$\!wE$]!wn&!#hz$9s!wn'!$Fb&9!$Fb%8`Q!sC'!wn-_!wn+`!wn&s!wn'!#il49u!uU%!#OZ<u!#Z2$v!#O],!#ilG!uP+d!uP$e!u#$f!uP&!#hv$9w!uP'x!uP'x!uP&iQ!sC'!uP-h!uP+a!uP&w!uP'!#ih49!%Zi%!#_V,z!#_V/y!#Q&${!#_V'|!#_V,y!#_V4}!#Q05{O1S9~!#Q3>u!#WI$:0O1S:1!#UTF!{]&!#gI;!#8Z8!vw&!#f\$:2!vw&:3!vw&:3!vw&{Q!sC'!#8h8Q:2!#8i-:4!#gI1:5!t0%6O1S:7!{y+93Q:7!{y+!#g9@!#ft4!wr$2S:8!y{,!#fKH!v&'!#fE$!#f=$9;!v&&!#ea$:!#x}&::!v&'!&}v$Q9=Q!sC'!y{,!#g|$^!sf&!v/$9!v/&!#fS5:;!y{3:<!y{/:;!y{$:=!y{':>!y{,:;!y{4:?!y{5:=O1S:@!y{?y!sf+A!#axL!#f#G!#eb'!wb/1vQ!u]$:>Q!u#4!tw:!tgW!#Cx?!#eJ'!tg/4=!tg~20Q!#eE6Q9JQ:0!#e@D9p!#e@,:BQ!#e;-:BO1S:CQ:C!#e;1:BO!#e;%:D!s?&!#e;-!s^%!&Jt$2IO3S:F!sb'KQ2LQ!sA&8TO3S:GO2S:H!#e;':C!#e;$:DQ:HQ!#e0$:FQ:GQ9TQ!#dr?:1!#drQQ!#dm'!#9=-4=Q9zO2Q9|Q!#6Z3!#6R9!#6?H!#dm'!#de29p!~p%I!#de2!#4|$J!#deN:J!#co0:7!#<1;:!&10%!sg1!#de$:IO!#deC!sJ$!#de69p!#3d$K!#de39p!#deD:K!#de?:5!#deA!#d9E:5O1S:L!#d99:MeQ:M!#d9J:4!#KX&:L!taI9^Q!#d''9i!$6W,6f5O6Q6z!x^G!#bi56{!#bJ$:!%~J$!#MM-:N!#MM3:N!#dK~!#dK19V!#dK>:O!u#5O!u#5O!#dKYx2WN!s5$xf0O1i2y1en10212212A01!yz%y1112Li2z2b!#W\$z!s+$A!$oC%EO1O1f2O6!uvA!s2$1Q2z!s]&!&A2$:P!s2&!u#-!$o}9sQ6pO1S:Q!$hA/XfFO2S:R!#~R%:RO1S:SQ!#~R$:S!th$!#?3%T!#?3&TO!$0m0X!tY%U!sS/V!#?F+:U!#?F'XO!$h8,X!uo&2f!#B^%S:WQ:V!wA2!$#J$!t1&XO2S:Y!xA5!&8~4:YQ2B!vC$!xAC!#or@X!t;&!#or$:Z!znHr!wm$!w|-1k!v&$=O2Q!wxN!sm$:QO2Q!v77!v'%[!v',!#5~':[!v,5[!v,K!uY2!xR'W!t6%fTO6i2{6H!$x@+!#c,$w!v+?!$w~14n!{&&DO1O1!s/&!v,D!&&:3DO2S:\!zw'\O1S:]!zw']!&&:-:!$;=&:^O1Q!&&&%:_Q4xO2Q:_!v$24oO2S:`!vv7!#pe4:`Q2B!%`+$!y}`V!y}/!#3i/|5Hsw!':N%|i2}5Hhol!#cH$}!&5^+SO1O2f=O6i2~4Hwfb!sh$~i303HstpB0130!%G3<!sS$;i313Hh!s3$31!sSE24Hb3!tx$32!%J:<!sT'32EN!sR$3!sRC!s+$!sx8!sO%!uq$yi344Hbl!zA$34i354Hmo!v5$35!#Bs?mQ1nf=!ws&S:a!&9H2=O1O2S:b!z|<!#W|,!'4N%:cO1S:!&9K@S:e!~A9!&3%1>O!#5I&!t&&fO2S:g!$7W&:hO!%$V0>!#AF$i!{m'iO1S:j!{m'jO1Q:g!{m'k!{m'k!#7g':c!sH0lQ1[Q:dQ1]!s@%!#7\$>!#7\-!te$!sY$Q:g!#7^&mQ:l!#4M2!u/$n!|U7!$}M4:nQ!&2{C!uQ%o!&2~6!w10!}&L=!#8%0p!#5N/3Q1fO1f:!#=,>k!$<N+!sr&!#81%!yk'!y\/!#G%/!vz$!$<v,:q!#Gz&!y<::qQ!xi$!w0=r!w07r!w05r!w0B!w$Q!vT2!vH3g02>Uf=O!sX;i364Hfix!}n$6i374Hval!s4$7pB0136!s+$7i384Htie!s4$8i393H!$|k$39i3:4Hpin!s4$:i3;3Hav!s3$;i3<3Hwf!s3$<i3=2H!s2%=i3>2Hw!s2$!#v9$si3?1q!s7$?o").
Qed.

(* ==========================================================================
   6.  The composed zlib positive tail — Hzltail's ratified spelling,
       AMENDED (the one added fixed-point premise, last).
   ========================================================================== *)

Lemma zr_zl_tail_pos : forall q remb AD,
  h_wrap (s_hdr (q_st q)) = 5 ->
  h_flags (s_hdr (q_st q)) = 0 ->
  h_mode (s_hdr (q_st q)) = M_TYPE ->
  h_last (s_hdr (q_st q)) <> 0 ->
  br_wf (q_br q) ->
  W2Stream.br_haligned (q_br q) ->
  q_out q = o_put (q_ob q) + o_left (q_ob q) ->
  br_stream (q_br q) = remb ++ bytes_bits (be32 AD) ->
  (length remb < 8)%nat ->
  0 <= AD < 4294967296 ->
  upd_check (h_flags (s_hdr (q_st q))) (h_check (s_hdr (q_st q)))
            (ob_slice (q_ob q) 0 (o_put (q_ob q))) = AD ->
  upd_check (h_flags (s_hdr (q_st q))) (h_check (s_hdr (q_st q))) []
    = h_check (s_hdr (q_st q)) ->
  exists n q'',
    inf_loop n zr_ic q = Some (InfLeave q'')
    /\ q_ret q'' = Z_STREAM_END
    /\ h_mode (s_hdr (q_st q'')) = M_DONE
    /\ w_wsize (s_win (q_st q'')) = w_wsize (s_win (q_st q)).
Proof.
  intros q remb AD Hw Hf Hmode Hlast Hwf Hal Htie Hpin Hremb HAD Hval Hfix.
  assert (Hfl : zr_cflush_ok zr_ic).
  { unfold zr_cflush_ok, zr_ic. cbn [n_flush].
    unfold Z_FINISH, Z_BLOCK, Z_TREES. split; lia. }
  set (q1 := qmode (qset_br q (br_bytebits (q_br q))) M_CHECK).
  assert (S1 : inf_step zr_ic q = InfCont q1).
  { unfold inf_step, q_mode. rewrite Hmode.
    unfold inf_TYPE.
    rewrite (zr_eqb_nB zr_ic Hfl), (zr_eqb_nT zr_ic Hfl). cbn [orb].
    unfold inf_TYPEDO. cbv zeta.
    rewrite (proj2 (Z.eqb_neq _ _) Hlast). reflexivity. }
  assert (Hm1 : h_mode (s_hdr (q_st q1)) = M_CHECK) by reflexivity.
  assert (Hk : 0 <= Z.land (br_bits (q_br q)) 7 <= br_bits (q_br q)).
  { destruct Hwf as (Hb & _).
    replace 7 with (Z.ones 3) by reflexivity.
    rewrite Z.land_ones by lia.
    change (2 ^ 3) with 8.
    pose proof (Z.mod_pos_bound (br_bits (q_br q)) 8 ltac:(lia)).
    pose proof (Z.mod_le (br_bits (q_br q)) 8 ltac:(lia) ltac:(lia)).
    lia. }
  assert (Hwf1 : br_wf (q_br q1)).
  { change (q_br q1) with (br_bytebits (q_br q)).
    unfold br_bytebits.
    apply br_wf_dropbits; [exact Hwf | exact Hk]. }
  (* transport: the drop is exactly the padding *)
  pose proof (br_stream_length (q_br q) Hwf) as HL0.
  assert (HLtr : length (bytes_bits (be32 AD)) = 32%nat).
  { unfold be32. rewrite bytes4_write32 by apply u8_range.
    apply write_bits_length. }
  assert (HLr : Z.of_nat (length remb) = Z.land (br_bits (q_br q)) 7).
  { rewrite Hpin, length_app, HLtr, Nat2Z.inj_add in HL0.
    change (Z.of_nat 32%nat) with 32 in HL0.
    replace (Z.land (br_bits (q_br q)) 7) with (br_bits (q_br q) mod 8)
      by (replace 7 with (Z.ones 3) by reflexivity;
          rewrite Z.land_ones by lia; reflexivity).
    pose proof (Z_div_mod_eq_full (br_bits (q_br q)) 8).
    pose proof (Z.mod_pos_bound (br_bits (q_br q)) 8 ltac:(lia)).
    lia. }
  assert (Hpin1 : br_stream (q_br q1) = bytes_bits (be32 AD)).
  { change (q_br q1) with (br_bytebits (q_br q)).
    rewrite br_stream_agree, (br_stream_bytebits _ Hwf),
            <- br_stream_agree, Hpin.
    replace (Z.to_nat (Z.land (br_bits (q_br q)) 7)) with (length remb)
      by (rewrite <- HLr, Nat2Z.id; reflexivity).
    rewrite skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
  assert (Hav1 : br_bits (q_br q1) + 8 * br_have (q_br q1) = 32).
  { pose proof (br_stream_length (q_br q1) Hwf1) as HL1.
    rewrite Hpin1, HLtr in HL1.
    change (Z.of_nat 32%nat) with 32 in HL1. lia. }
  destruct (zr_zl_check_pos q1 AD Hw Hf Hwf1 Hav1 Hpin1 HAD Htie Hval Hfix)
    as (q2 & E2 & R2 & M2 & W2).
  exists 2%nat, q2. split.
  - cbn [inf_loop]. rewrite S1. cbv iota.
    unfold inf_step, q_mode. rewrite Hm1.
    rewrite E2. reflexivity.
  - split; [exact R2|].
    split; [exact M2|].
    rewrite W2. reflexivity.
Qed.

(* ==========================================================================
   7.  The positive gzip CHECK arm (flags = 8: raw-hold crc compare,
       then the ACTIVE LENGTH arm reads ISIZE from the drained bytes).
   ========================================================================== *)

Lemma zr_gz_check_pos : forall q CRC ISIZE,
  h_wrap (s_hdr (q_st q)) = 6 ->
  h_flags (s_hdr (q_st q)) = 8 ->
  br_wf (q_br q) ->
  br_bits (q_br q) + 8 * br_have (q_br q) = 64 ->
  br_stream (q_br q) = bytes_bits (zr_le32 CRC ++ zr_le32 ISIZE) ->
  0 <= CRC < 4294967296 ->
  0 <= ISIZE < 4294967296 ->
  q_out q = o_put (q_ob q) + o_left (q_ob q) ->
  crc32_z (h_check (s_hdr (q_st q))) false 0
          (ob_slice (q_ob q) 0 (o_put (q_ob q))) = CRC ->
  crc32_z (h_check (s_hdr (q_st q))) false 0 [] = h_check (s_hdr (q_st q)) ->
  Z.land (h_total (s_hdr (q_st q)) + o_put (q_ob q)) 4294967295 = ISIZE ->
  exists q'', inf_CHECK q = InfLeave q''
    /\ q_ret q'' = Z_STREAM_END
    /\ h_mode (s_hdr (q_st q'')) = M_DONE
    /\ w_wsize (s_win (q_st q'')) = w_wsize (s_win (q_st q)).
Proof.
  intros q CRC ISIZE Hw Hf Hwf Hav Hpin HCRC HIS Htie Hval Hfix Htot.
  unfold inf_CHECK. cbv zeta.
  rewrite Hw.
  change (6 =? 0) with false. cbv beta iota.
  assert (Hmod : br_bits (q_br q) mod 8 = 0).
  { replace (br_bits (q_br q)) with (0 + (8 - br_have (q_br q)) * 8)
      by lia.
    rewrite Z.mod_add by lia. reflexivity. }
  assert (Hble : br_bits (q_br q) <= 32)
    by (destruct Hwf as (Hb & _); lia).
  destruct (inf_nb_align32 (q_br q) Hwf Hmod Hble ltac:(lia))
    as (b & EN & Hb32 & Hh4 & Hst & Hwfb).
  rewrite EN.
  (* stream lengths for the split *)
  assert (HLc : length (bytes_bits (zr_le32 CRC)) = 32%nat).
  { unfold zr_le32. rewrite bytes4_write32 by apply land255_range.
    apply write_bits_length. }
  assert (Hstb : br_stream b
    = bytes_bits (zr_le32 CRC) ++ bytes_bits (zr_le32 ISIZE))
    by (rewrite Hst, Hpin; apply bytes_bits_app).
  (* the CRC hold *)
  assert (Hhold : br_hold b = CRC).
  { assert (H4 : br_hold b
      = Z.land CRC 255 + 256 * Z.land (Z.shiftr CRC 8) 255
        + 65536 * Z.land (Z.shiftr CRC 16) 255
        + 16777216 * Z.land (Z.shiftr CRC 24) 255).
    { apply (hold32_of_stream b _ (bytes_bits (zr_le32 ISIZE))); auto.
      - rewrite Hstb. unfold zr_le32 at 1.
        rewrite bytes4_write32 by apply land255_range. reflexivity.
      - pose proof (land255_range CRC).
        pose proof (land255_range (Z.shiftr CRC 8)).
        pose proof (land255_range (Z.shiftr CRC 16)).
        pose proof (land255_range (Z.shiftr CRC 24)). lia. }
    rewrite H4. apply le32_assemble. exact HCRC. }
  (* the drained bytes carry ISIZE *)
  assert (HB : bytes_bits (br_bytes b) = bytes_bits (zr_le32 ISIZE)).
  { pose proof Hstb as HS.
    unfold br_stream, zwrite in HS. rewrite Hb32 in HS.
    change (Z.to_nat 32) with 32%nat in HS.
    pose proof (f_equal (skipn 32%nat) HS) as HSK.
    rewrite (app_skipn32 _ _ (write_bits_length _ _)) in HSK.
    rewrite (app_skipn32 _ _ HLc) in HSK.
    exact HSK. }
  cbv zeta.
  set (wrote := q_out q - o_left (q_ob q)) in *.
  assert (Hwrote : wrote = o_put (q_ob q)) by (unfold wrote; lia).
  rewrite Hf.
  change (Z.land 6 4) with 4.
  change (negb (4 =? 0)) with true.
  cbn [andb].
  change (8 =? 0) with false. cbv beta iota.
  rewrite Hhold.
  (* the LENGTH continuation, shared by both wrote-branches *)
  assert (HLEN : forall q5 : InfSt,
      h_wrap (s_hdr (q_st q5)) = 6 ->
      h_flags (s_hdr (q_st q5)) = 8 ->
      h_total (s_hdr (q_st q5)) = h_total (s_hdr (q_st q)) + wrote ->
      w_wsize (s_win (q_st q5)) = w_wsize (s_win (q_st q)) ->
      exists q'',
        inf_LENGTH (qmode (qset_br q5 (br_initbits b)) M_LENGTH)
          = InfLeave q''
        /\ q_ret q'' = Z_STREAM_END
        /\ h_mode (s_hdr (q_st q'')) = M_DONE
        /\ w_wsize (s_win (q_st q'')) = w_wsize (s_win (q_st q))).
  { intros q5 Hw5 Hf5 Ht5 Hws5.
    unfold inf_LENGTH. cbv zeta.
    match goal with |- context [if negb (?w =? 0) && negb (?f' =? 0)
                                then _ else _] =>
      replace w with (h_wrap (s_hdr (q_st q5))) by reflexivity;
      replace f' with (h_flags (s_hdr (q_st q5))) by reflexivity end.
    rewrite Hw5, Hf5.
    change (negb (6 =? 0) && negb (8 =? 0)) with true.
    cbv beta iota.
    (* the second read: 32 bits over the 4 drained bytes *)
    assert (Hwfi : br_wf (br_initbits b)) by (apply br_wf_initbits; auto).
    assert (Havi : br_bits (br_initbits b) + 8 * br_have (br_initbits b)
                   = 32)
      by (unfold br_initbits; cbn [br_bits br_have]; lia).
    destruct (inf_nb_align32 (br_initbits b) Hwfi
                ltac:(reflexivity)
                ltac:(unfold br_initbits; cbn [br_bits]; lia)
                ltac:(lia))
      as (b2 & EN2 & Hb232 & Hh20 & Hst2 & Hwfb2).
    match goal with |- context [inf_nb 32 ?r] =>
      replace r with (br_initbits b) by reflexivity end.
    rewrite EN2.
    assert (Hhold2 : br_hold b2 = ISIZE).
    { assert (H4 : br_hold b2
        = Z.land ISIZE 255 + 256 * Z.land (Z.shiftr ISIZE 8) 255
          + 65536 * Z.land (Z.shiftr ISIZE 16) 255
          + 16777216 * Z.land (Z.shiftr ISIZE 24) 255).
      { apply (hold32_of_stream b2 _ []); auto.
        - rewrite app_nil_r, Hst2, br_stream_initbits, HB.
          unfold zr_le32.
          rewrite bytes4_write32 by apply land255_range. reflexivity.
        - pose proof (land255_range ISIZE).
          pose proof (land255_range (Z.shiftr ISIZE 8)).
          pose proof (land255_range (Z.shiftr ISIZE 16)).
          pose proof (land255_range (Z.shiftr ISIZE 24)). lia. }
      rewrite H4. apply le32_assemble. exact HIS. }
    change (Z.land 6 4) with 4.
    change (negb (4 =? 0)) with true.
    cbn [andb].
    rewrite Hhold2.
    match goal with |- context [ISIZE =? Z.land ?t 4294967295] =>
      replace t with (h_total (s_hdr (q_st q5))) by reflexivity end.
    rewrite Ht5, Hwrote, Htot.
    rewrite Z.eqb_refl.
    cbn [negb]. cbv beta iota.
    unfold inf_DONE.
    eexists. split; [reflexivity|].
    split; [reflexivity|].
    split; [reflexivity|].
    exact Hws5. }
  destruct (Z.eqb_spec wrote 0) as [W0|WN].
  - (* no output: the update is skipped; fixed point closes the gate *)
    cbn [negb]. cbv beta iota.
    assert (Hck : h_check (s_hdr (q_st q)) = CRC).
    { rewrite <- Hval.
      replace (o_put (q_ob q)) with 0 by lia.
      unfold ob_slice. change (Z.to_nat 0) with O. cbn [seq map].
      exact (eq_sym Hfix). }
    match goal with |- context [CRC =? ?ck] =>
      replace ck with CRC by (rewrite <- Hck; reflexivity) end.
    rewrite Z.eqb_refl.
    cbn [negb andb]. cbv beta iota.
    match goal with |- context [qset_br ?X (br_initbits b)] =>
      destruct (HLEN X ltac:(exact Hw) ltac:(exact Hf)
                  ltac:(reflexivity) ltac:(reflexivity))
        as (q'' & EL & RL & ML & WL)
    end.
    exists q''. rewrite EL.
    split; [reflexivity|]. split; [exact RL|]. split; [exact ML|].
    exact WL.
  - (* output present: the tie makes the update span the whole slice *)
    cbn [negb]. cbv beta iota.
    replace (o_put (q_ob q) - wrote) with 0 by lia.
    rewrite Hwrote.
    match goal with |- context [CRC =? ?ck] =>
      replace ck with CRC by
        (rewrite <- Hval; unfold upd_check;
         change (8 =? 0) with false; cbv beta iota; reflexivity) end.
    rewrite Z.eqb_refl.
    cbn [negb andb]. cbv beta iota.
    match goal with |- context [qset_br ?X (br_initbits b)] =>
      destruct (HLEN X ltac:(exact Hw) ltac:(exact Hf)
                  ltac:(rewrite Hwrote; reflexivity) ltac:(reflexivity))
        as (q'' & EL & RL & ML & WL)
    end.
    exists q''. rewrite EL.
    split; [reflexivity|]. split; [exact RL|]. split; [exact ML|].
    exact WL.
Qed.

(* ==========================================================================
   8.  The composed gzip positive tail — Hgztail's ratified spelling,
       AMENDED (the one added fixed-point premise, after the crc one).
   ========================================================================== *)

Lemma zr_gz_tail_pos : forall q remb CRC ISIZE,
  h_wrap (s_hdr (q_st q)) = 6 ->
  h_flags (s_hdr (q_st q)) = 8 ->
  h_mode (s_hdr (q_st q)) = M_TYPE ->
  h_last (s_hdr (q_st q)) <> 0 ->
  br_wf (q_br q) ->
  W2Stream.br_haligned (q_br q) ->
  q_out q = o_put (q_ob q) + o_left (q_ob q) ->
  br_stream (q_br q) = remb ++ bytes_bits (zr_le32 CRC ++ zr_le32 ISIZE) ->
  (length remb < 8)%nat ->
  0 <= CRC < 4294967296 ->
  0 <= ISIZE < 4294967296 ->
  crc32_z (h_check (s_hdr (q_st q))) false 0
          (ob_slice (q_ob q) 0 (o_put (q_ob q))) = CRC ->
  crc32_z (h_check (s_hdr (q_st q))) false 0 [] = h_check (s_hdr (q_st q)) ->
  Z.land (h_total (s_hdr (q_st q)) + o_put (q_ob q)) 4294967295 = ISIZE ->
  exists n q'',
    inf_loop n zr_ic q = Some (InfLeave q'')
    /\ q_ret q'' = Z_STREAM_END
    /\ h_mode (s_hdr (q_st q'')) = M_DONE
    /\ w_wsize (s_win (q_st q'')) = w_wsize (s_win (q_st q)).
Proof.
  intros q remb CRC ISIZE Hw Hf Hmode Hlast Hwf Hal Htie Hpin Hremb
         HCRC HIS Hval Hfix Htot.
  assert (Hfl : zr_cflush_ok zr_ic).
  { unfold zr_cflush_ok, zr_ic. cbn [n_flush].
    unfold Z_FINISH, Z_BLOCK, Z_TREES. split; lia. }
  set (q1 := qmode (qset_br q (br_bytebits (q_br q))) M_CHECK).
  assert (S1 : inf_step zr_ic q = InfCont q1).
  { unfold inf_step, q_mode. rewrite Hmode.
    unfold inf_TYPE.
    rewrite (zr_eqb_nB zr_ic Hfl), (zr_eqb_nT zr_ic Hfl). cbn [orb].
    unfold inf_TYPEDO. cbv zeta.
    rewrite (proj2 (Z.eqb_neq _ _) Hlast). reflexivity. }
  assert (Hm1 : h_mode (s_hdr (q_st q1)) = M_CHECK) by reflexivity.
  assert (Hk : 0 <= Z.land (br_bits (q_br q)) 7 <= br_bits (q_br q)).
  { destruct Hwf as (Hb & _).
    replace 7 with (Z.ones 3) by reflexivity.
    rewrite Z.land_ones by lia.
    change (2 ^ 3) with 8.
    pose proof (Z.mod_pos_bound (br_bits (q_br q)) 8 ltac:(lia)).
    pose proof (Z.mod_le (br_bits (q_br q)) 8 ltac:(lia) ltac:(lia)).
    lia. }
  assert (Hwf1 : br_wf (q_br q1)).
  { change (q_br q1) with (br_bytebits (q_br q)).
    unfold br_bytebits.
    apply br_wf_dropbits; [exact Hwf | exact Hk]. }
  pose proof (br_stream_length (q_br q) Hwf) as HL0.
  assert (HLtr : length (bytes_bits (zr_le32 CRC ++ zr_le32 ISIZE))
                 = 64%nat).
  { rewrite bytes_bits_app, length_app.
    unfold zr_le32.
    rewrite !bytes4_write32 by apply land255_range.
    rewrite !write_bits_length. reflexivity. }
  assert (HLr : Z.of_nat (length remb) = Z.land (br_bits (q_br q)) 7).
  { rewrite Hpin, length_app, HLtr, Nat2Z.inj_add in HL0.
    change (Z.of_nat 64%nat) with 64 in HL0.
    replace (Z.land (br_bits (q_br q)) 7) with (br_bits (q_br q) mod 8)
      by (replace 7 with (Z.ones 3) by reflexivity;
          rewrite Z.land_ones by lia; reflexivity).
    pose proof (Z_div_mod_eq_full (br_bits (q_br q)) 8).
    pose proof (Z.mod_pos_bound (br_bits (q_br q)) 8 ltac:(lia)).
    lia. }
  assert (Hpin1 : br_stream (q_br q1)
                  = bytes_bits (zr_le32 CRC ++ zr_le32 ISIZE)).
  { change (q_br q1) with (br_bytebits (q_br q)).
    rewrite br_stream_agree, (br_stream_bytebits _ Hwf),
            <- br_stream_agree, Hpin.
    replace (Z.to_nat (Z.land (br_bits (q_br q)) 7)) with (length remb)
      by (rewrite <- HLr, Nat2Z.id; reflexivity).
    rewrite skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
  assert (Hav1 : br_bits (q_br q1) + 8 * br_have (q_br q1) = 64).
  { pose proof (br_stream_length (q_br q1) Hwf1) as HL1.
    rewrite Hpin1, HLtr in HL1.
    change (Z.of_nat 64%nat) with 64 in HL1. lia. }
  destruct (zr_gz_check_pos q1 CRC ISIZE Hw Hf Hwf1 Hav1 Hpin1 HCRC HIS
              Htie Hval Hfix Htot)
    as (q2 & E2 & R2 & M2 & W2).
  exists 2%nat, q2. split.
  - cbn [inf_loop]. rewrite S1. cbv iota.
    unfold inf_step, q_mode. rewrite Hm1.
    rewrite E2. reflexivity.
  - split; [exact R2|].
    split; [exact M2|].
    rewrite W2. reflexivity.
Qed.

Print Assumptions zr_zl_tail_pos.
Print Assumptions zr_gz_tail_pos.
Print Assumptions adler32_z_nil_fix.
Print Assumptions crc32_z_nil_fix.
