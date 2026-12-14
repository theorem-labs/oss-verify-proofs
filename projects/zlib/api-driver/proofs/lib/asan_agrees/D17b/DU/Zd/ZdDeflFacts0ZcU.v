(*              (Part D, C1,           ): the zc twin (HK_ZC = f_zcalloc, f_zcfree, header 0) of                      , written by                   for C1 (deflate_stmtU at srep_def_h HK_ZC). NEW. The original header follows. *)
(*              (Part D, the deflate top, step 2 F0a,           ): ZdDeflTopU.dfacts at gzhead 0 (dfacts0_of), every
   conjunct but the run state's SAFEG (F0b), from
   - MI, the model state's efl invariants: dwf, DI, HWI, PBL >= 2048, DADLER2 of the stream's adler;
   - BSL / IBV, two result-side facts that DI does not hold: block_start's signed 64-bit floor (dsk_legal r14d) and
     "no deflatePrime bits before the header is out" (r14e).
   MI, BSL and IBV are reachable-state facts: RDI's to give (                ). The pieces:
   - deq_deflate_null_any (       ) for the twins; deflate_DI for the result's DI (res_DI0);
   - post_m0: dsk_ranges4 / dsk_legal / dsk_sym / HDRP of the result from DI;
   - post_twin_scalars / twin_zpost0: the twin's scalar facts and zpost_ok through DREL's dcoreq;
   - model_bytes0: the model result's bytes in DREL's regions (ZdNormW's byte-normal twin needs only those).
   r16 rider (          , E15 M3): ZdRepU r16's dsk_legal drops di_live and takes the held-bits clause in all six header
   statuses; post_m0 gives the four later ones from DI's di_live (none of them). *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader DeflateState DeflateInvKeep DeflateInv
  DeflateGz RefDeflateRel DeflInvCore DeflInvMain DeflateDeq.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Deflate DeflateHdrpDef RefDeflatePost DeflateDeqLz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd Require ZdRepU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd Require ZdDeflPostU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require ZdDeqU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require ZdDeqDeflate2U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require ZdDeqDeflate3U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd Require ZdDeflTopU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_ZdDeflFacts0ZcU () := KReplay.lz_vm "#$-SI:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C!t-e:!t-&Inv2DII47Corelib4Init5Logic3and00I!t:p4dcfg!s{s5dinvR00K!u<+7Numbers7BinNums1Z02!sD=8positive01!sKG3!t6@!si-!vj$9Datatypes4bool01!x'q3zinC56Stdlib6ZArith6BinInt1Z2le!sB<3opp!sC=pow!v%G2C!{Pr>ds_block_start!zV82or00!s@9eq!s@/!wd60!u#s9ds!}L$us!t$s:INIT_STATE!t%tGZIP!t%&!yR=t!tEs;ds_bi_validC;!t&T4D17b2DU2Zd6ZdRepU;dsk_ranges4!swh9dsk_legal!suh7dsk_sym!#5Ee8GzHeader9gz_h!s0$!{3h>!wg&HdrpDef4HDRP!z,tds_matche!|3t=ds_last_flush!t+sB!u/'_available!{zwsym_next!w>wsym_end!t%s7ds_wrap!s~f6ZIface3arr!stf4Prog3blkI!#<u:6option!#?kg!v205cstrm00K!{Jt!s3%!#D+%!#?G2!#C3,!sA92eq!#?\r:di!~0n!#CQ0_lf!#B??3!t@q7di_liveC!vt8not!uWuma!u9uroom!#CU<add!u=ugz!u=usyms!#Ca9x!#C{3!#H%,list!sF?pro!#L:s5dsyms!#E%t8ds_level!x>=sub!#:#wtrstar!{YszcovS!yBrsy!#;y$!vA<mu!v^=6of_natC!#8q;length!~q86eq_in!|]r8cf_chec!#:T<!#PK$!z&g7!tE&Ad!xl-Check!#QpA2!ujq;cf_strategy!{3z!t&k!wp2t!#D7i!s}-6cfg_ok!s{q9cf_sym!#D,u>ds_lit_bufsiz!v&u_pb!#JIsCds_pending_buf_!u/j!#KU3good!#AS$!t+sAds_max_lazy!t0y=ds_nice!t+yC!u6&chain_!#6b%!t2r9ds_gzhea!{Zg!#S{-h_extra!t~s:!t~$index!#:M;4lan!uEp=!uE+_len!t$f!#VD17hstr!#4}h!u&+8gzh_name!s{o;gzh_commen!#?134Znat5Nat2Z9is_nonneg!wj<>pow_po!sN'!#FB74True00!sj<:pow!sf9!#<y+:comparison!sp>7!sL%eK!#GW@2I4!sg&9micromega:ZM!s1';!s|%!w&$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!spK2!v2<3nat!sEC1!u|N1!wDB!sr76VarMap1t03!sD@!sbA!xF7!sD,!x875Tauto8GFormula08I!vmC7!sQ'0C!su;5eKind!#FQ<uni!t\?4ki!#Wz$!t|D4K!t|L1!y_>5PExpr!z|F3Op2!spG!xp>!ur$!sF=!#];&2!utF7!wG<8B!sJ&C!zt@CZ!sT$Checker_sound!sXA=!sX0C!z+<4f!xo5!#5b$5False!zJH3!#<br;EXTRA!#piyNAME!t%y=COMMEN!#rrzHCRC!t%%!wZF5!|2I3!|2E6!sIE7!#aF=N!}eK5!#dJ8or!#dd:or!}4H!u67!#8`:!v,F!vwE!#:f%!sOL7!tCE4!sIE3".
Local Open Scope Z_scope.

(** a state that passes deflateStateCheck has one of the eight legal statuses *)
Lemma status_range_of_check : forall s, Deflate.deflateStateCheck s = false -> 0 <= ds_status s < 2^31.
Proof.
  intros s H. unfold Deflate.deflateStateCheck in H. cbv zeta in H.
  apply negb_false_iff in H. repeat rewrite orb_true_iff in H.
  unfold INIT_STATE, GZIP_STATE, EXTRA_STATE, NAME_STATE, COMMENT_STATE, HCRC_STATE, BUSY_STATE, FINISH_STATE in H.
  repeat destruct H as [H|H]; apply Z.eqb_eq in H; lia.
Qed.

(** gzhead 0, no header state: deflate_gm is deflate_core on the call's stream (ZdDeqDeflate2U), so deflate_DI gives
    the result's DI *)
Lemma res_DI0 : forall gzh ds zc f, ds_gzhead ds = 0 ->
  ds_status ds <> EXTRA_STATE -> ds_status ds <> NAME_STATE -> ds_status ds <> COMMENT_STATE -> ds_status ds <> HCRC_STATE ->
  512 <= ds_lit_bufsize ds * 4 -> dwf ds -> DI ds -> zcall_ok zc -> 0 <= f < 16 ->
  DADLER2 (ds_wrap ds) (zs_adler (zc_strm zc)) ->
  DI (fst (deflate_gm gzh ds zc f)).
Proof.
  intros gzh ds zc f G N1 N2 N3 N4 HP DW DI0 ZC HF AD.
  rewrite (ZdDeqDeflate2U.deflate_gm_m gzh ds zc f G N1 N2 N3 N4), ZdDeqDeflate2U.deflate_m_fst.
  destruct (deflate_DI ds zc f HP DW DI0 ZC HF AD) as (_ & D1 & _). exact D1.
Qed.

(** the twin's zpost_ok: deflate_DI gives the model's (deflate_okG), and the twin facts across the call give the twin
    the same stream (DREL's dcoreq) and the same return code (zret_of_cs carries it) *)
Lemma twin_zpost0 : forall gzh ds ds' zc f, ds_gzhead ds = 0 ->
  ds_status ds <> EXTRA_STATE -> ds_status ds <> NAME_STATE -> ds_status ds <> COMMENT_STATE -> ds_status ds <> HCRC_STATE ->
  512 <= ds_lit_bufsize ds * 4 -> dwf ds -> DI ds -> zcall_ok zc -> 0 <= f < 16 ->
  DADLER2 (ds_wrap ds) (zs_adler (zc_strm zc)) ->
  snd (deflate_gm gzh ds zc f) = snd (deflate_gm gzh ds' zc f) ->
  ZdDeqU.DEQs (fst (deflate_gm gzh ds zc f)) (fst (deflate_gm gzh ds' zc f)) ->
  RefDeflatePost.zpost_ok zc (ds_strm (fst (deflate_core_g gzh (set_strm ds' (cstrm_of_call zc)) f)))
                             (snd (deflate_core_g gzh (set_strm ds' (cstrm_of_call zc)) f)).
Proof.
  intros gzh ds ds' zc f G N1 N2 N3 N4 HP DW DI0 ZC HF AD ER ED.
  destruct (deflate_DI ds zc f HP DW DI0 ZC HF AD) as (OK & _).
  unfold deflate_okG in OK. cbv zeta in OK. destruct OK as (_ & _ & _ & _ & ZP).
  rewrite (ZdDeqDeflate2U.deflate_gm_m gzh ds zc f G N1 N2 N3 N4) in ER, ED.
  unfold Deflate.deflate_m, deflate_gm in ER, ED. cbv zeta in ER, ED.
  destruct (Deflate.deflate_core (set_strm ds (cstrm_of_call zc)) f) as [s1 rc].
  destruct (deflate_core_g gzh (set_strm ds' (cstrm_of_call zc)) f) as [X rcv].
  cbn [fst snd] in ER, ED, ZP |- *.
  unfold zret_of_cs in ER. injection ER as _ _ _ ERC. subst rcv.
  destruct ED as (DR & _). pose proof DR as (CORE & _). unfold dcoreq in CORE. injection CORE; intros.
  repeat match goal with H : ds_strm X = _ |- _ => rewrite H; clear H end.
  exact ZP.
Qed.

(** the scalar result facts of a TWIN: DREL makes every scalar of X the model state's (dcoreq), and DI bounds them *)
Lemma post_twin_scalars : forall s1 X, DREL s1 X -> DI s1 -> ZdRepU.dsk_ranges X /\ ZdDeflPostU.dinv_m X.
Proof.
  intros s1 X DR [C I].
  assert (E : ds_pending (zin s1) = ds_pending s1 /\ ds_pending_out (zin s1) = ds_pending_out s1
              /\ ds_bi_valid (zin s1) = ds_bi_valid s1 /\ ds_bi_buf (zin s1) = ds_bi_buf s1
              /\ ds_strstart (zin s1) = ds_strstart s1 /\ ds_lookahead (zin s1) = ds_lookahead s1
              /\ ds_high_water (zin s1) = ds_high_water s1 /\ ds_insert (zin s1) = ds_insert s1
              /\ ds_lit_bufsize (zin s1) = ds_lit_bufsize s1 /\ ds_w_size (zin s1) = ds_w_size s1)
    by (destruct s1; repeat split).
  destruct E as (Ep & Epo & Ebv & Ebb & Ess & Ela & Ehw & Ein & Elb & Ews).
  pose proof (di_pend _ _ _ _ I) as P0. pose proof (di_pout _ _ _ _ I) as PO. pose proof (di_pop _ _ _ _ I) as POP.
  pose proof (di_bv _ _ _ _ I) as BV. pose proof (di_bb _ _ _ _ I) as BB. pose proof (di_str _ _ _ _ I) as S0.
  pose proof (di_look _ _ _ _ I) as L0. pose proof (di_sl _ _ _ _ I) as SL. pose proof (di_hw _ _ _ _ I) as HW.
  pose proof (di_ins _ _ _ _ I) as IN.
  rewrite ?Ep, ?Epo, ?Ebv, ?Ebb, ?Ess, ?Ela, ?Ehw, ?Ein, ?Elb, ?Ews in P0, PO, POP, BV, BB, S0, L0, SL, HW, IN.
  pose proof (status_range_of_check _ (cf_check _ C)) as ST.
  pose proof (cf_wbits _ C) as WB. pose proof (cf_wsize _ C) as WS. pose proof (cf_wsz _ C) as WZ.
  pose proof (cf_hbits _ C) as HB. pose proof (cf_lbs _ C) as LB. pose proof (cf_pbs _ C) as PBZ.
  pose proof (cf_wrap _ C) as WR. pose proof (cf_level _ C) as LV.
  assert (WS15 : ds_w_size s1 <= 2^15) by (rewrite WS; apply Z.pow_le_mono_r; lia).
  assert (LB15 : ds_lit_bufsize s1 <= 2^15) by (rewrite LB; apply Z.pow_le_mono_r; lia).
  unfold ZdRepU.dsk_ranges, ZdDeflPostU.dinv_m.
  pose proof DR as (CORE & _). unfold dcoreq in CORE. injection CORE; intros.
  repeat match goal with H : ?a = _ |- _ => match a with context [X] => (try rewrite H); clear H end end.
  repeat split; lia.
Qed.

(** a state with DI has byte cells in the regions DREL relates (window below high_water, the pending bytes, the
    symbol buffer): what ZdNormW.DEQs_normw needs of the model result *)
Lemma model_bytes0 : forall s1, DI s1 ->
  (forall i, 0 <= i < ds_high_water s1 -> 0 <= arr_get (ds_window s1) i < 256)
  /\ (forall i, ds_pending_out s1 <= i < ds_pending_out s1 + ds_pending s1 -> 0 <= arr_get (ds_pending_buf s1) i < 256)
  /\ (forall i, ds_lit_bufsize s1 <= i < ds_lit_bufsize s1 + ds_sym_next s1 -> 0 <= arr_get (ds_pending_buf s1) i < 256).
Proof.
  intros s1 [C I].
  assert (E : ds_window (zin s1) = ds_window s1 /\ ds_pending_buf (zin s1) = ds_pending_buf s1
              /\ ds_high_water (zin s1) = ds_high_water s1 /\ ds_pending_out (zin s1) = ds_pending_out s1
              /\ ds_pending (zin s1) = ds_pending s1 /\ ds_bi_valid (zin s1) = ds_bi_valid s1
              /\ ds_lit_bufsize (zin s1) = ds_lit_bufsize s1 /\ ds_sym_next (zin s1) = ds_sym_next s1
              /\ ds_sym_end (zin s1) = ds_sym_end s1 /\ ds_w_size (zin s1) = ds_w_size s1)
    by (destruct s1; repeat split).
  destruct E as (Ew & Ep & Eh & Epo & Epn & Ebv & Elb & Esn & Ese & Ews).
  pose proof (di_cty _ _ _ _ I) as CT. pose proof (ct_win _ CT) as UW. pose proof (ct_pb _ CT) as UP.
  pose proof (di_hw _ _ _ _ I) as HW. pose proof (di_pop _ _ _ _ I) as POP. pose proof (di_bv _ _ _ _ I) as BV.
  pose proof (di_pout _ _ _ _ I) as PO. pose proof (di_pend _ _ _ _ I) as P0. pose proof (di_room _ _ _ _ I) as RM.
  destruct (di_syms _ _ _ _ I) as (syms & SY & _). pose proof (sy_next _ _ SY) as SN.
  rewrite Ew in UW. rewrite Ep in UP. rewrite Eh, Ews in HW. rewrite Epo, Epn, Ebv, Elb in POP. rewrite Ebv in BV.
  rewrite Epo in PO. rewrite Epn in P0. rewrite Esn, Ese in RM. rewrite Esn in SN.
  pose proof (cf_wl _ C) as WL. pose proof (cf_bl _ C) as BL. pose proof (cf_symend _ C) as SE.
  pose proof (cf_lbs _ C) as LB. pose proof (cf_hbits _ C) as HB.
  assert (LB0 : 0 < ds_lit_bufsize s1) by (rewrite LB; apply Z.pow_pos_nonneg; lia).
  split; [intros i Hi; apply UW; lia|].
  split; [intros i Hi; apply UP; lia| intros i Hi; apply UP; lia].
Qed.

(** the twin's result is the twin's deflate_core_g *)
Lemma gm_fst : forall gzh s zc f, fst (deflate_gm gzh s zc f) = fst (deflate_core_g gzh (set_strm s (cstrm_of_call zc)) f).
Proof. intros gzh s zc f. unfold deflate_gm. cbv zeta. destruct (deflate_core_g gzh _ f); reflexivity. Qed.

Lemma post_m0 : forall s1, DI s1 -> -2^63 <= ds_block_start s1 ->
  (ds_status s1 = INIT_STATE \/ ds_status s1 = GZIP_STATE -> ds_bi_valid s1 < 8) ->
  ZdRepU.dsk_ranges4 s1 /\ ZdRepU.dsk_legal s1 /\ ZdRepU.dsk_sym s1 /\ (forall gzh, DeflateHdrpDef.HDRP gzh s1).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdDeflFacts0ZcU ()) [] "#'5Bp%1p%2p%3p%4p%5p%6p'2p'3g0000S10g001Pf0O1g002aS11g003<S12f1!s:$4QS13g005gS14g006ES15g006jS16O1O1S17g007OS18g007mS19g008MS1:f1O1O4S1;g009_S1<g00:;S1=g00:XS1>Q!sy$;5S1?Q!st'@Q14Q15!s%1!sB&A!s,%BO1S1CO1S1DO2S1EO1S1Fg00;ZS1Gf2O1O2S1Hg00=9S1Ig00=SS1Jg00=mS1Kg00>KS1Lf3!uW$?eS1MO3Q1JQ1KQ!s=+A@S1NO3O2g00B[S1Og00C7S1Pf4O1!tq$?!s%'!tk&QO1S1RO1S1SO2pB1!v~$TQ!vp$DSS1U!s`%1g00EdS1V!s5,G3S1Wf4!tF$H@S1Xg00IXS1Yf0f5O2i203gzhpB1120O2O2!t,'!s+%f0Q12f3O1Q13Q17Q18Q19Q1:f4O1O4Q1<Q1FQ1Gf5O1O2Q1I!u`,6O1Q!ur1!s8$!um$Q1OQ1Pf7O1Q!uF,Q1!t:$0O1Q1;Q1HQ!uV$!se%g00JoS1Z!tH'1Q1Z!s/$3!sI/LJS1[!sI-[!sI2Q1L!sD-L!sg5MhS1\!sI-\!sI5OKS1]!sI-]!sI5PgS1^!sI-^!sI'!sF&RBS1_!sF-_!sF%!wC%!s$%i213INI!w\$1i222BS!s2$2i231!s=%3i241C!s1$4f7!t$%SZS1`!u_$!s%A`!s+'!sSG!s%;`!s%4!sA2!s2+!sn?g00ThS1ag00V4S1bQ1aO1Q!s-:g00VV!s^$2g00WnS1cfrfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0Os!|04Q1cfs!tl~!tlLOs!}a0Q1cft!th~!thL!tf$!#3:/Q1cfu!tk~!tkLOsO1S1d!#4n/d!#4j/Q1cfv!t{~!t{LOsS1e!#6F/g00YNS1f!u/'Z!zK$eO1S1gO1!s6$!s3$h!#5p/[Q!sD%[!sD&iO3S1j!#690!sG$L!sG&kO3S1l!sG-\!sG&\!sG&mO3S1n!sG-]!sG&]!sG&oO3S1p!sG-^!sG&^!sG&qO3S1r!sD'_!sD&_!sD&sO3S1tO2S1uO2S1vO2S1wO2S1xO2g00YiS1y!s_$hO2Q1fQ1jQ1xQ!s:&i!s:&lQ1w!s:'k!s:&nQ1v!s:'m!s:&pQ1u!s:'o!s:&rQ1t!s:'qO2!s1'sO2O4!s$,pB0121!s+$2!s+$3!s+$4i257ds_slid!s7$5i26!s7$trm!s7$6i27Bds_pending_buf_blk!sB$7i28;ds_head!s;+8i29;ds_prev!s;+9i2:=ds_window!s=+:i2;;ds_sel!s|,;i2<=ds_high_water!s=$<i2=;ds_bi_va!t}'=i2>9!s;%buf!s9$>i2?9ds_insert!s9$?i2@:ds_matches!s:$@i2A=!u_$atic_len!s=$Ai2B:ds_opt!s:+Bi2C:ds_sym_en!tG%Ci2D;!s:&nex!t6%Di2E>ds_lit_bufsize!s>$Ei2F8ds_depth!s8$Fi2G!vX&p_max!s;$Gi2H!s;+!tK'Hi2I7!s;&!s7$Ii2J!u~$l_coun!tH%Ji2K>!s;%max_cod!tH%Ki2L=ds_d!s=1Li2M=ds_!sT2Mi2N=!sl%tree_dl!s=$Ni2O!s=/fc!s=$Oi2P?ds_dyn_d!sV/Pi2Q!s?1!sX&Qi2R!s?'l!sX/Ri2S!s?1!sX&Si2T=ds_nice!x,%!s=$Ti2U=ds_good!s=-Ui2V!w[$trategy!s;$Vi2W8ds_leve!t<%Wi2XA!x}$x_lazy!sh-Xi2YC!sA&chain_leng!w{&Yi2Z>!{@'!s>-Zi2[<ds_lookahea!y8%[i2\>!z3'_sta!zK&\i2]!ts&!s;,]i2^B!sS+availabl!w\%^i2_=!tE'!ty,_i2`?!sY+!t]-`i2a!xz%ock!tG-ai2b!|f$ash_shif!s=%bi2c<!s='mas!};%ci2d!s<+bit!|C%di2e!s<+!{E+ei2f8!}$%_!tQ%fi2g!zs&!v'%gi2h7!u:&!s7$hi2i>!~o,!sr+ii2j9!s>+!s9$ji2k!s9$!tl,ki2l!s9%!ti+li2m!s9%!sr+mi2n!{L$ast_flus!tk%ni2o9ds_metho!tm%oi2p:ds_gzinde!}D%pi2q9!s:$!u<+qi2r7ds_wr!}B&ri2s:!#5s+!s:$si2t>!#6/,ou!w-%ti2uC!#6G1!ty+ui2v>!sC1!s>$vi2w9!#4T%u!u_%w!#EB~!#EBNi2x1dn0112x0101s112w12v12u12t12s12r12q12p12o12n12m12l12k12j12i12h12g12f12e12d12c12b12a12`12_12^12]12\12[12Z12Y12X12W12V12U12T12S12R12Q12P12O12N12M12L12K12J12I12H12G12F12E12D12C12B12A12@12?12>12=12<12;12:129128127126125!uZ+4!#>U,ZQ1:f7!#O\&7!#O91[!sD-[!sD4L!sD-L!sD4\!sD-\!sD4]!sD-]!sD4^!sD-^!sD'!#@8'!sA+_!sA%!#OC-!uQ38!uQ'8!uQ7!sD&[!sD4L!sD-L!sD4\!sD-\!sD4]!sD-]!sD4^!sD-^!sD'!uQ-!sA&_!sA%!uO2Uf9O1!s0$V!s0+W!s0%XQ1Yf0f:O2!#Vm-f0!v+0:!v+':!v+7;!v+';!v+7!sD&L!sD4\!sD-\!sD4]!sD-]!sD4^!sD-^!sD'!v+-!sA&_!sA%!xU8!u1$<!u1'<!u17!sD&L!sD4\!sD-\!sD4]!sD-]!sD4^!sD-^!sD'!u1-!sA&_!sA%!x52=!x5+!s0'W!s0%!x5&>!x5;!ud$>!ud'>!ud7?!ud'?!ud7!sD&\!sD4]!sD-]!sD4^!sD-^!sD'!ud-!sA&_!sA%!wm6!ti$@!ti'@!ti7!sD&\!sD4]!sD-]!sD4^!sD-^!sD'!ti-!sA&_!sA%!wM0A!wM+!s0'W!s0%!wM&B!wM;!uD$B!uD'B!uD7C!uD'C!uD7!sD&]!sD4^!sD-^!sD'!uD-!sA&_!sA%!w,4!tI$D!tI'D!tI7!sD&]!sD4^!sD-^!sD'!tI-!sA&_!sA%!ve-E!ve+!s0'W!s0%!ve&F!ve;!t|$F!t|'F!t|7G!t|'G!t|7!sD&^!sD'!t|-!sA&_!sA%!vE2!t%$H!t%'H!t%7!sD&^!sD'!t%-!sA&_!sA%!u}+I!u}+!s0'W!s0%!u}&J!u};!t\$J!t\'J!t\7K!t\'K!t\4!sA&_!sA%!u]0!sa$L!sa'L!sa4!sA&_!sA'!u=$M!u=+!s0'W!s0%!u=&N!u=;!t<$N!t<'N!t<4O!t<'OO1O3g00ZC!#im/PO1fKO5!tA$<!s=$Z!s=&O1S1zO2!s=$zQ1@O2O2g00[\!sf0QO1fL!sf'g00]0S1{!#lW-|!#6>%Q!s5%}!sx&}!#nw&!sP,~O1S!uW%g00]N!t50RO1fM!t5$g00^dS2!#5:0R!sh$22!s{-5Q1!s<$!s@%3O3!vv%!s_+!sS0!sV%QO1S24O1S25!s^'6!s^>!t6+~!t6'O1S27!sX$!sU9!t;/6!s[,!s_%8O3O1!#3b+!uX2S!sK%9Q!uA79Q!tw79Q!t[49Q!t5,!z8&T!z8+!s0'W!s0%!z8&U!z84!th2UO1O1!te7!sE%V!u/%:!tq8:!tq5:!tq2!su2W!su%;!su8;!su5;!su+!uf&X!uf+!s0'W!s0%!uf&Y!ufCY!uf%6!uf:Z!to%<!tY5<!tY0!s]2[!s]%=!s]5=!s]&!u6&\!u6+!s0'W!s0%!u6&]!u6C]!u6%!t52!sB%^!sB%!t>$g00_=!};0_O1fZO5!#iX,\!s=&O1S2>Q18!#4''2>!{]$6!#5t$g00`Q!sq0`O1f[O5!#3:$agS2?!#78%`!tP$17O2!#52%!s7$!si$bD!si0aO1f\O5!u60a!sd%N!#5[1b!s=%@O3!#gx'cX!ss0bO1f]O5g00dnS2@g00eHS2Ag00eh!sn$KO2S2BO1S2CQ2C!#46$fHS2Df0Q1:fc!xE$!vl'g00g^S2E!s@'1!v9$O!#5y%i7S2Fg00iTS2GQ1:fd!sI%!s2,O2Q2?g00k0S2Hf!sC$\!sC-!#j7&O2i2y4sym!#T}$yO2Q2@Q!to'Q!tj'd!tj0Q!te%d!te1Q2FQ!t[%e!t[-e!t[+Q!tV0e!tV3!tN%!z`&d!z`+!s0'W!s0%!z`&e!z`5!t~0f!t~7f!t~;g!t~-g!t~:g!t~3!t=&1!sC'!t=4g!t=;h!t=-h!t=02!t=+h!t=1!v5&h!v5+!s0'W!s0%!v5&i!v55Df3Q1:fi!tp7j!tp;k!tp-k!tp05!tp+k!tp1g00lDf5!s@&f!#?&,]!sT+g00mZS2IQ17g00n7S2Jg00nWS2KQ2Bf5O2!sx$3g00o7S2L!se$ZQ1:fl!t_%K!uj$<Q18f0O2S2MQ1<f0Q1@O2S2NO2i2z1z!y_$zfKQ1ZflO1faO6!s]+!s:&!#?#%!s2$!#?}%Q!t=&[Q1:fm!t=2|!t=%O!t=%2!s3$P!zq&!t8$[fmO1f^!t8,|!s:&!t8&!s2$!s_$!t8,LQ1:fn!t8'!wa'f0Q23O3S2QO!#p/$zfHQ1LfnO1f[O6!#6l-fn!#;{+!sz/o!sz76O3S2R!sz+EQ1LfoO1f\!sz2o!#:7+!sz/p!sz77O3S2S!sz+BQ1LfpO1f]!sz2p!#8{,!sz-q!sz78O3S2T!sz1q!vz&!sz/q!#9['!sz0r!x$+!sw&!#7o3t!sH%!#7o'!t7&@Q1LfrO1f_O6!t4,rO!#8Y5s!sh2!tO'\!sC-K!#;$'f0!|p$S2U!s6,!#:u&S2V!y\+CQ1\fs!wX&!#;e,fs!}Z&!s82!#;a+!tN']!uU-K!~-$?f0!#;N-uO1O1S2W!tB/]ftO1fYO6!sW%!s7&!s\/t!~_'!t4$2W!t'+Q1]fv!sR&f!#7h&zf0Q1^fuO1fV!s{/u!s{,!tV$!u+1v!w}32IQ17Q2JQ!~y%A!~y'!t2&:!tJ&!{y$!v6&!t[%!s_2@!s_'!t='!x0$w!t=0Q1Lfx!xW0f!y764Q1_fwO1fW!y7/w!y73!sp%!#>e-oSfxftO2Q1Jg010jS2Xg011JS2YfxO1g012gS2ZO3g013Gfyfu!#E?%<Q18g014aS2[fy!#3R&!s2%!xn$QO1S2\O2O2g016=fzfv!s1$7Tfz!t#$8if{fw!tI$!tl$^f{!vA%2Fg01:AS2]!s8$!yc'2!wi$!tX$;`f|fx!sa'g01=5S2^f|!sf&]!s0%\!vy$11!t~/>YS2_f}!t~+!s2$!$<o&5!$<u,!#Mr%S2`!s/'aO!#Js&!su,@7S2b!su-!s2$Q!sQ8AYS2c!sQ-c!sQ=C7S2d!sQ-d!ts/!s%1!tm'!s$'S2e!#7m$!#<;+!sc%!#<6'!vm&Q2df~O1!#>q+!tV+Uf~O!#=`&!s0'W!s0%!#=`$p+01@!#=c1!y',Q2_!sG%!w%+!s5&!ub6Q2bp+01A!v^,!s5&!sR8c!sR1c!sR?d!sR1!s5'Q!v=5!s@'!v@7p+01B!vC8!u71B!u71B!u7?B!u71B!u7?B!u71B!u7<B!u7>C!u71!xR%!s?&!xU%!s3/W!s3+!x[,D!#C@3!uv2D!uv1D!uv?E!uv1E!uv?E!uv1E!uv<E!uv>F!uv6!ta1F!ta1F!ta?F!ta1F!ta<F!ta>G!ta/!wW,G!wW/G!wW/G!wW1H!wW>!u9$H!uH1H!uH?I!uH1I!uH<I!uH>J!uH1XQ1f!$>#-p+01KO1!#]$0A!#4c+fO3!sU7!#EC$g!sA86O3S2h!sA87O3S2i!s>58!#iR&S2jO2S2k!#;_'p+01LO!#;b$S2l!#LF+2j!u|+g01D[S2m!sR+!v%$S2n!sT%S2o!sW$gQ1bQ2AQ1KO1p-0g01F5S2p!#Nl$!w@&g01GKS2qp+01M!wE+!s5'g01HfS2rg01IDS2s!#N8$!$Q}4!s%2C!#8X0!v{,t!uk%!x:'q!u7/i2{1xi2|1ln10112{00021012|00S2u!uQ'v!uQ$hg01J^S2wg01L8S2x!uK$!sw+O2S2y!sX'zQ2iQ!sP$MMS2{!sP5|!sP'}O2S2~O2S30O2Q2k!xA3LO1Q2fO3S31!sA83O3S32!sA86!ym5L!y7&!s;5!y4&S33O2S34!y20M!y2&!#qc,!s='!ti%5fEf0O1i2}1HpB012}!$R6$I!sV5!t~$6!sA8!t~6M!t~7M!t~07O2S38!s_3N!t:+9!sA86O3S3:!sA8!t=3N!t=+S3;O2S3<!v;0O!v;9O!tO+=g01NeS3>!#Fv%YO2S3?O1S3@!#48&JQ!s7%AO2S3Bg01OJS3CQ1@Q1DO2S3DQ1OQ18!#ST$3E!s]&1DO2!s?'E!#4-&S3F!s/'G!sN'!s\$Hg01P2S3Ig01PNS3J!t,%f1O3pB0000i2~2Ha!x,$~S3KQ3HQ3I!si'!t-+pB1!sF$Lf1Q1yg01Q2g01QX!t7'O2Q3EeS3MO1S3NQ3F!v1$Kg01R9S3Og01RYS3Pg01SES3Qg01T1S3R!sI%TZS3S!s1%UC!s_${!#F|%S3Tg01UdS3U!sF%VMS3VQ!s%1g01VlS3!#gk$3XO1S3YO1S3ZO1S3[O1S3\O2S3]O3S3^Q!sp$!s_$W!t0%_O3g01WKS3`O2S3aQ3OQ3PQ!s/@g01X7S3bQ3PO1O!x^$cO3O3O3Q2A!s;$g01XWS3d!u,%Y5S3eQ1KO1f1g01YSS3fQ1Kf2O2O4S3gg01Z1S3h!sI$g01ZOS3ig01[3S3j!s;'[^S3kg01\=S3lQ3lg01\]S3mg01]=S3nQ!sQ&Q3kQ!sG$Q!sB%aS3o!tU%^LS3p!w#$5!w#+qg01^oS3rg01_VS3sQ1KQ2!{]$tO4g01`9S3uO7S3vg01`YS3wQ3lO1Q3i!t?7!s=<!tm8Q!th$Q3qQ3rQ!tI&fO2S3xO4Q3uO7Q!t<+!sf@!uK%6O2S3y!sq,!{h%z!sq&S3{O8Q!u4Ag01a;S3|!u9b8O2S3}!tF+~O6S40!tIBQ!tDd7O2S41!tD'42O6S43!tD~!tD%6O2S44!tD+5O6S46!tD[vO6S4!xc-{O8!s$'S48O8g01a_!sa,mO2S49g01bAf0f2Q1yQ2XQ19!#>6$2Xg01c3f0f2O2Q19O3dg01c_!y1$8f1O3O4S4:i304__ffpB2130i318__varmap!s8$1i325__wit!s5$2i334__x1pB0133i344__x2!s4$4!t$$!#Y%&!#8W$!s3&2Q!#Cu$!s3&!#]A,!s9%3Q28O3g01d>S4;!#7q%4!#9i%f4!#:=$!s?,=!s?&5!#<,$!s?,>!s?&6!tK%!s?,?!s?+!#Y>-!s+9S4@!#8D+33!s+$4f0!#;%%UO1!#;J%UO1f5fLfRfSfTfUO8i357__arith!vK$5i366__sat6!s6$6i37!s6%5!s6$7!s<'84cstr!s4$8!#?0<O!#=Y&4A!sA8!#=Y2O!#=Y+4BO2S4C!s]3P!sx+D!sA87O3S4E!s>58O3S4FO2S4GQ!#>T-Q!#>T8Q!t5+HQ!#>O'[O2S4IO1S4J!#>O+4IO1O2S4KQ3DQ3GQ3KQ3LQ!#<@,!#:3<QQ3R!sG$!#;&'XO2S4LO3Q3`O2S4M!sP&!s/+!sb+4MQ!#:^&!#:d0Q3gQ!#:4%!~%;45!}e+48O8Q49Q4:!|Z%!|N%!|E%!|=%!|59!{%$!z1?W!z1+W!z1$NfTfUfVfWO8!y~%!y^%!yj/!ybCQ!xM+N!s>5!xM$OO2S4P!s^3R!s^+Q!s>5!s^$R!y$0S!y$9S!sm+S!y$,]O2S4TO1S4U!y$-T!y$%V!y$C!xn5YO2S4W!xn+X!x\'!s/w!#AA,4Y!ya/!ygU2!ygd7!ygCY!yg+Y!yg$PfVfWfXfYO8S4Z!yjM!x@3!xo$[Q4UQ!wvD!w1Y!xT6ZO2S4\!xT+]!sY']!s}F]Q!ws7!wyT3~!wyd!vX$^!w|8Q!wXMn20010!s#$211000!s'$i392H0!tF$9!sL=!sF01!sFL0!sF1Q1fQ2oQ30Q2jQ1IQ32Q33!#\C,mp!#S`&8O3O1f0Q36!~`,WO2S4_O1!~]-_O1O2!yb5p-0!~Z7S!s+$TQ4\O3S4`!y:'!s~$a!y:+b!}f,S4c!xW,d!sS$!#Ko&Q!#Kj$1O2S4dO4S4e!xvDv!#D#B!#G,D!#F1D!#E5D!#Dq+g01d[S4f!sM7f3O6S4g!#E7+h!zyCi3:4__p!#D&$:!wI&2QQ4^!#BH,!#_j%f2!#C;2j!s?&3!#C;2!#_y%f4!#C;2lf6!#C&<m!|84:S4n!$8%-!z'%S!z'+!#4X+f5fPfQfRfSO7!#5DK37!{7$:Q3;!t23O!{7/4AQ3@Q3B!zsB4b!z|34`Q3_!zc&!#9H0o!zb+!zCE!#?w-h!#4;G!x8+RQ!vt9p!vt5U!vt3!#G3$!#G1&!vtM4BQ1IQ4EQ4F!t23Q!vt0NQ4JQ!#DG6!~i94`Q!#D&,q!w;'!s//!w$,O3S4r!w&O2!w&\S!w&:s!w&5W!w&3!#D+$!#D&&7S4t!w,MO!v]U!#Aq&Q4r!#;U,!#5]E~!v<\T!v<8Q!u_M!#:zE!#;B[Q1fQ2vQ2~Q2g!#:R+UO2S4uO1S4v!#:U,u!#F4$w!w6<!#9n34df1!#9s&O4S4x!w,D!#[YE!$PW%2S4!#[^$t!#WO'z!#Xhv!t4&!#[A&O6!t3}!#[0,{!t6~Q!#Zz,|!t6\4z!sa-!#<a-}!|,IQ4nf0!#sj0Q2p!%Ab$!#Ac'q!#NF%!#s`-RO1Q2rQ2sf7O1Q!#rt7!#6d&!#rj4!#Oy+f5fNfOfPfQ!#8$H!|8$zQ2}Q2hQ4vQ!{n?!#:z,!{YD4|!vd,!vYLpf0Q2wQ2x!vN$!uk+O2!uV^2i!uMCr!uMO{!uMVs!uM&{!uMm!%4<&!yk$!#UN0KO!$8e&!s>4g01e?O3S4~!sC9f[O3S50!sC9h6O3S51!s@6iT!#}P'5!s'$3Q!#};-52Q!#|t&Q11Q4~Q!#zX&!sD$0Q!#z5&Q51Q!#yo&!sv%O2e!$&4'KO2S54!$~d$0Q1XQ54pB1!s2$f!$%n,=Q1>Q!%P#%BO1S55O2S56O1S57Q2[!u+&O2S58Q1O!s8,Q56O2S59O2S5:!sv,57Q1!s[/;Q1O!s8,!s[&<O2S5=!s[0!$'`$!s[&>!t8$c!s[1?O2S5@!t5-\!sX-A!t5$\!sX1BO2S5CO2S5DO2S5E!$+^+JQ2XQ2Y!sU'2ZO3S5F!v4-8Q1Z!t,-!#vx$!s8'!#n=$5HO2S5I!s[-|!uq1!#a3$!uq+20O2S5!w\$L!sX'FQ1G!sX-M!zZ8MO3Q53O2S5N!%B[$p!$%$&!%Rj+5OO2S5PO2S5QO2S5RO2S5S!uG1]!t8-TQ1<Q2?Q2!s;'!sE/Q2^!sQ-UO2S5V!$0~-L!$0~&S5WO2S5XO2Q1fQ5:Q5E!s/$8Q5!#}<-!w]+18O3S5Y!s>5!$H3'5Z!x~'[!u\&O2fF!sW0!$'r&S5[!#@9+VO2S5\O1S5]!#@9+5\!u8%^!#4z0CQ1@Q!{M%_Q!#|k'55!#|k'56!vv,`!s/'a!#|-%!#|V$55!#|V+!|p$~S5b!#|P/!sk,!vJ$~S5cQ3NQ5`f4Q3MO1S5d!#6R+1K!#I&&!#Z:Lg01joS5e!#AxU!#vB$8O2S5fg01kSS5gQ3y!#>M&5hQ!#S^94O6S5i!#wc-!#Uc~!#UcL!uf@g01l:S5j!s1&]S5k!u|$zg01m@S5lQ1B!z;%mO2Q!v$1n!#@_'5o!#^=H!#:c$S5p!xI,11Q2Mf!#@+'f2Q28!#Ud-5q!s?&3!#VW15!%Is%f4!#VW15s!s?&5!#VW15t!|N%f5!z<-!#V_25u!zW,!#_q&!#Nk%5vf0!~y$!}5$UO!$JV$!#Rg+!s?,fJ!#r|+!#<p$i3;!#ra$!s6%;!#=$4i3<!sH%!s6%<!sN-8S5wi3=2MA!v_$=!#e\-!~U,!#3-+xQ5w!sP,!#Lj8Q1IQ5YQ5Z!#:W+L!#8k%fFQ5[Q5]Q!~{25_Q5aQ5bQ!}d'Q!}]cQ!}X:5i!}[By!zI$!#|y$\O2S5!zT'!}5~!}5wQ3yg01m^Q5m!|e+z!|e,{!|eO!|b/f2!$`q%\O2O2Q5qQ5rQ5sQ5tQ1Of5!#7#0!{i4|!{i;!{f%18!{P,!{fK!{\;!{R7}!{L-5xQ!s6/!{29O4Q1fQ5=Q5D!s/$;Q5<!{F-!#BW,!#;z&!{FV!{C34d!{CZ!#9uF|!#6k3~Q4gO7S6!z|,5n!#Y[O11Q2Of1O2S6!#DT%f1!#<t-!#Yl&!xR&!#5:+0O2!s5,fVO3!x@T62!x@1!s6/!#4LE1!#4Le!x+l4g!#4IM0O2!x/'63O7S64!x+,z!x+Rf1Q2PO2S65Q1Of1!#Az1!x+2|!wx,!x+e6!x+26!}FJ@Q5C!s/$>Q5?!}F3!#L0$!}FWQ5pQ!#<y'c!ze+a!#490!s?'f<!#49]67!uq27!#<EPc!#<E~!#<E~K!$UZ$!#<B3!#:0e!$VZ$!#9ZFc!#9Z7!xGi8!xG28!{:JAQ5B!#9Q3\!{1\1!$-I7!#zm&!#ze%[O2S69O3Q4aO3S6:!#oC$6;!s^&!s/B!#oU-O3O3S6<!$$rN!yFB3rQ5f!#5:'=!y?,o!$%GO2UQ!#HG6!$<+0\!xh'8!#sw+S6>!xkS!xh1!wrS!v\s!#>/%!$nw&S6?!vl+@!vl\V!vl8Q!vJ_!#=>F\!#5E]Q!#5BZ!z3/{!z3T|!vEr!yiW!ujV@!uj\V!uju!#6/:!#g|&fQ5SQ5X!s/$FQ5RfA!s1$IQ5Q!s/$GQ5!$Cg,TO2S6AO1S6B!#]D+6A!|'%C!#zg<!#Cgj5hQ4g!#;9-h!#H5SMf!#qD%18!#H2?Zp!$G@%1@O2!s5,fR!#C+/!wN58Q6BQ!v&~!v&+!#FkI!$V&'6D!vW-6D!#F`UN!vW$!%$F$!vW=8!vK,!vWQ!zM&LQ5P!s/$JQ5K!vkt!#Nb-~!uzP!#NX$1|!#NXDP!#NX0PO1fQ!yL~!yL9!#L=,63!u_Q5!xT%20!#L3EP!#L3,!u_H!xT&MQ5O!uj;!ugY!{s@5j!s+$!#dn%Q5l!$pv$3!#Ty26E!vT,E!vTC!|$$<Q1Ff0!#3Y%F!y33f0!#p7%PO1p+01JO2!xvB5Np+01E!#p_2!#a|&!%-]'~O1O1S6F!s,%G!#xU$31Q34O!$pS3MO1Q6GO3S6HQ35O2f0Q6Hg01n!$U^0N!sM&!s;42fO3S6If0!%52%!$Q5'35Q38!t>%6I!s7$9Q3<!tO5O!t$7O!t$+J!ta%Jg01n_!sJ0P!s_7P!s_&!t^6=Q4C!tM5!sW$3!vA%4DQ4G!sI5Q!t77Q!t7&!%et/!s?+3O3!$7#:Q!#JW'!$WI44M!$:E16K!{Lk3!$2p16L!#d9B!$dZW!$2p0S6M!$1cx3!$2s16N!t6~!$2s,6O!t6\6L!sa,g01o9!v|\sQ1KQ6G!#U>'!s[H!$my&O7!#hu'6P!#4tF2QQ4iQ4jQ4kQ4l!|&+f5!{z-f5!{r&!#hd4!s+%S6Q!#5Q2!|;$!$@q06!#5V@!~-14HQ4P!}c5RO!$|S+4QQ4R!sI5S!~-7S!~-;S!sw'!$X5=!}t&XQ6K!$Aq-!#<wDO!#9I+!wSIRQ!vh:!$Zx$!$Zv&!vhQSQ4[!vE5TO!$h35!s;$8!$2w4U!vr7U!vr;U!t%'!#J\'_O2S6RO1S6S!#J\,R!#J\$T!w<@]!s/I!#YF4U!wpON!wpSS!wp;[!wp$XfYfZf[O6S6V!wsM!vb38O3Q6SQ!v@A!$_+-69!$I\&6U!ziQM!uwST!uw2Q!u_M!$IM~f!$]iA!sF=Q!#BV6MO!%3-4!&O{$eO1i3>2HS!s~$>!#S^/VQ5W!s/$TQ5U!#Fj>1!#bG+g01o]S6WQ6:!$Nw,a!%'i,\O1S6XO2S6Y!xT&O2S6Z!#b3&!s/A!|-3!#W}+!$^f2!s602!s6'!s+%fQ1Kf3O2f3!$LK+!s2/!ux$!#H|_fQ5g!$L^&5Q24!#3%$[!#;R'!#=3A!#;qCg020IS6\!s7$!#`s$7O2S6]Q6[O3!t5J!$$;~!$$;75h!#=m&O!$haIi3?4__x!s4%?!z&,!#XM$!$1O+!%W9%f3O2O3Q4<Q4=Q4>Q4?!sP&!$#x=!s+2!#]L'!s+$?f0Q3A!|D&P!$<['PO1f4fHfM!$FJ$O9!#3:@!|JE!|S1Q6W!#kt9VQ6X!yb%^O3!sJ']Q4a!{s$!}#'g020l!s-%1U!y3'!sK$!sY&6^!t-3!}C%]!|d&!}L'_!t^'!s/A!}LC!}BD5O2f6!}B-!s2-O4f!sn94!sh06!sh1!~-3!#K\`qQ3rQ!|{&yQ5y!|pL!s}A!~}$25O2S6`!t0+g022>!t8&6?O3Q6]!t=i!$V9$!u<%6]!tL&6FO2!t,hg022aS6a!t8&6]O3Q5gQ6`!t&K|!v_[1~O2S6b!$['~!$['%!t3%!#O6'!t3~!#O3+!t3~!#Sn+!t3/!s]@a!zW&4y!xM%3q!sh'8!s$1!#}]K?i3@4__x!s4%@i3A4__x5!s4$Ai3B4__x!$+A$BQ!#6+4!#8K$2Q2I!$9E&!#OR,IQ2Ff!%eM4!sG&3!#9$%!s:&<Q2?f4!%k+$7!#9M'7!$Cv0!s<&8!$Cs0!s<&9!$Cp0!s<&:!$Cm0!t7&8f9O2!&Jm%!#:3F!#:?=!s+$@!s+$A!s+$B!#:Q%^!#:Q'!#:['2^!#:e3!$PV%PO1fBfCfHfI!#:s'>!#:s@O4f0!$Z9,Up!$Oy&!%[?&!s3'W!s3'5W!$X8%i3C2HG!sm$Ci3D3_H!$we$Di3E2TN!s2$Ef1f0O2!#Gk,1!#Fd$!#G%$2}i3F3_!%#%%F!sS+1!sS;G2_H!sR$G!sR=i3H2PB!tf$Hi3I2SE!s2$Ii3J2T!s>%Ji3K2ST!s2$Ki3L2CK!s2$Li3M2G!%%K$Mi3N2SN!s2$Ni3O2RM!s2$O!s+-=!sP'P2L4!s2$Pi3Q2L!#hK$Qi3R2L!#e@$Ri3S2L!|N%Si3T2LF!s2$Ti3U1!t#%U!t9%!uU%i3V2SY!s2$V!vbC!s+$y!sL7!$eL$i3W1e!t'$W!t~%!u81013P!s+$Q!t7G3R!sLHS!x:?2!sL$213!wH%Ui3X2E!$Jm$Xi3Y3Ese!s3$Y!yTEZ3Esn!sS$Z!sSE[3Ema!sS$[!sSE\3Est!sS$\!sSE]3Elf!sS$]!sSE^2Em!sR$^!{'?_1!zv%_!s]$!&qx5!t721!t75`2s!}I%`o").
Qed.

(** F0a's assembly: every conjunct of ZdDeflTopU.dfacts but SAFEG, at gzhead 0 and no header state, from
    - the model state's efl invariant and call facts (dwf, DI, HWI, PBL >= 2048, zcall_ok, flush, DADLER2);
    - two result-side reachable-state facts (BSL: block_start's 64-bit floor; IBV: no held bits at INIT / GZIP).
    w-r2: the twin's result bytes are no longer needed (the result's twin is byte-normal, ZdNormW); dfacts asks for
    the model result's bytes in DREL's regions instead, which DI gives (model_bytes0). *)
Theorem dfacts0_nosafe : forall gzh ds ds' zc f, ds_gzhead ds = 0 ->
  ds_status ds <> EXTRA_STATE -> ds_status ds <> NAME_STATE -> ds_status ds <> COMMENT_STATE -> ds_status ds <> HCRC_STATE ->
  ZdDeqU.DEQs ds ds' -> dwf ds -> DI ds -> DeflateDeqLz.HWI ds -> 512 <= ds_lit_bufsize ds * 4 ->
  zcall_ok zc -> 0 <= f < 16 -> DADLER2 (ds_wrap ds) (zs_adler (zc_strm zc)) ->
  (* BSL / IBV *)
  -2^63 <= ds_block_start (fst (deflate_gm gzh ds zc f)) ->
  (ds_status (fst (deflate_gm gzh ds zc f)) = INIT_STATE \/ ds_status (fst (deflate_gm gzh ds zc f)) = GZIP_STATE ->
     ds_bi_valid (fst (deflate_gm gzh ds zc f)) < 8) ->
  snd (deflate_gm gzh ds zc f) = snd (deflate_gm gzh ds' zc f)
  /\ ZdDeqU.DEQs (fst (deflate_gm gzh ds zc f)) (fst (deflate_gm gzh ds' zc f))
  /\ RefDeflatePost.zpost_ok zc (ds_strm (fst (deflate_core_g gzh (set_strm ds' (cstrm_of_call zc)) f)))
                                (snd (deflate_core_g gzh (set_strm ds' (cstrm_of_call zc)) f))
  /\ ZdRepU.dsk_ranges (fst (deflate_core_g gzh (set_strm ds' (cstrm_of_call zc)) f))
  /\ (forall i, 0 <= i < ds_high_water (fst (deflate_gm gzh ds zc f)) ->
        0 <= arr_get (ds_window (fst (deflate_gm gzh ds zc f))) i < 256)
  /\ (forall i, ds_pending_out (fst (deflate_gm gzh ds zc f)) <= i <
                ds_pending_out (fst (deflate_gm gzh ds zc f)) + ds_pending (fst (deflate_gm gzh ds zc f)) ->
        0 <= arr_get (ds_pending_buf (fst (deflate_gm gzh ds zc f))) i < 256)
  /\ (forall i, ds_lit_bufsize (fst (deflate_gm gzh ds zc f)) <= i <
                ds_lit_bufsize (fst (deflate_gm gzh ds zc f)) + ds_sym_next (fst (deflate_gm gzh ds zc f)) ->
        0 <= arr_get (ds_pending_buf (fst (deflate_gm gzh ds zc f))) i < 256)
  /\ ZdDeflPostU.dinv_m (fst (deflate_core_g gzh (set_strm ds' (cstrm_of_call zc)) f))
  /\ ZdRepU.dsk_ranges4 (fst (deflate_gm gzh ds zc f))
  /\ ZdRepU.dsk_legal (fst (deflate_gm gzh ds zc f))
  /\ ZdRepU.dsk_sym (fst (deflate_gm gzh ds zc f))
  /\ DeflateHdrpDef.HDRP gzh (fst (deflate_gm gzh ds zc f)).
Proof.
  intros gzh ds ds' zc f G N1 N2 N3 N4 DQ DW DI0 HW HP ZC HF AD BSL IBV.
  assert (DK : DOK ds zc f) by (split; [exact DW|]; split; [exact ZC|]; split; [lia| exact (conj AD DI0)]).
  destruct (ZdDeqDeflate3U.deq_deflate_null_any gzh ds ds' zc f DQ HW HP DK G N1 N2 N3 N4) as (ER & ED).
  pose proof (res_DI0 gzh ds zc f G N1 N2 N3 N4 HP DW DI0 ZC HF AD) as D1.
  pose proof (twin_zpost0 gzh ds ds' zc f G N1 N2 N3 N4 HP DW DI0 ZC HF AD ER ED) as ZP.
  pose proof ED as (DR1 & _). rewrite (gm_fst gzh ds' zc f) in DR1.
  destruct (post_twin_scalars _ _ DR1 D1) as (RG & IV).
  destruct (post_m0 _ D1 BSL IBV) as (R4 & LG & SY & HG).
  destruct (model_bytes0 _ D1) as (BW & BP & BS).
  split; [exact ER|]. split; [exact ED|]. split; [exact ZP|]. split; [exact RG|].
  split; [exact BW|]. split; [exact BP|]. split; [exact BS|].
  split; [exact IV|]. split; [exact R4|]. split; [exact LG|]. split; [exact SY| exact (HG gzh)].
Qed.

(** F0a's bridge: ZdDeflTopU.dfacts at gzhead 0 for a call deflate_stmtU admits, from the twin's representation
    (srep_at: the stream's field ranges), the model state's invariants (MI: dwf, DI, HWI, PBL >= 2048, DADLER2 of
    the stream's adler), the two result-side facts (BSL / IBV) and the run state's SAFEG (F0b). The non-header
    statuses come from HDRP at gzhead 0. *)
Theorem dfacts0_of : forall (SAFEG : gz_header -> deflate_state -> Z -> Prop) (m : word -> option byte) L HA pv
    (z : zstrm) ds ds' S p gh gzh (inb : list Z) out_cap flush,
  ZdDeqU.DEQs ds ds' -> (ZdRepU.srep_at_hz AddrU.f_zcalloc AddrU.f_zcfree 0) m L HA pv z ds' S p gh ->
  Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^32 -> 0 <= out_cap < 2^32 -> Z_NO_FLUSH <= flush <= Z_TREES ->
  DeflateHdrpDef.HDRP gzh ds -> ds_gzhead ds = 0 ->
  (* MI *)
  dwf ds -> DI ds -> DeflateDeqLz.HWI ds -> 512 <= ds_lit_bufsize ds * 4 -> DADLER2 (ds_wrap ds) (zs_adler z) ->
  (* BSL / IBV *)
  -2^63 <= ds_block_start (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) ->
  (ds_status (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) = INIT_STATE
   \/ ds_status (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) = GZIP_STATE ->
     ds_bi_valid (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) < 8) ->
  (* F0b *)
  SAFEG gzh (set_strm (set_gzhead ds' gh) (cstrm_of_call (mkZCall inb out_cap z))) flush ->
  ZdDeflTopU.dfacts SAFEG gzh ds ds' gh (mkZCall inb out_cap z) flush.
Proof.
  intros SAFEG m L HA pv z ds ds' S p gh gzh inb out_cap flush DQ SA BYR IL OC FL HD G DW DI0 HW HP AD BSL IBV HS.
  destruct HD as (_ & HR & _).
  assert (NS : forall st, (st = EXTRA_STATE \/ st = NAME_STATE \/ st = COMMENT_STATE \/ st = HCRC_STATE) ->
                 ds_status ds <> st).
  { intros st Hst E. subst st. exact (HR Hst G). }
  destruct SA as (ZS & _).
  destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & TI & TO & ADR & DT & _).
  assert (ZC : zcall_ok (mkZCall inb out_cap z)).
  { unfold zcall_ok. cbn [zc_strm zc_avail_out zc_input]. split; [repeat split; lia|].
    split; [exact OC|]. split; [exact IL| exact BYR]. }
  unfold ZdDeflTopU.dfacts. split; [exact HS|].
  exact (dfacts0_nosafe gzh ds ds' (mkZCall inb out_cap z) flush G
           (NS _ (or_introl eq_refl)) (NS _ (or_intror (or_introl eq_refl)))
           (NS _ (or_intror (or_intror (or_introl eq_refl)))) (NS _ (or_intror (or_intror (or_intror eq_refl))))
           DQ DW DI0 HW HP ZC ltac:(unfold Z_NO_FLUSH, Z_TREES in FL; lia) AD BSL IBV).
Qed.
