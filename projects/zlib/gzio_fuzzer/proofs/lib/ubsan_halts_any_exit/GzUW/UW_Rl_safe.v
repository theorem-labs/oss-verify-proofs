(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import FillWinModel SendModel FlushBlockModel ZIface DeflateState Trees
  DeflateLz DeflateBlk Deflate DeflateSafe RefDeflateRel RefDeflSafeG RefDeflSafeF RefDeflSafeI1 RefDeflSafeI2 RefDeflSafeI4
  RefDeflSafeI6 RefDeflSafeFB RefFlushBlk13 RefDeflFast1 RefDeflFast6 RefDeflSafeL2 RefDeflSafeL3 RefDeflSafeL4
  RefDeflSafeLF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzDA Require Import DA_Model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzUW Require Import UW_DA_Stmt UW_Hf_safe UW_Rl_model UW_Rl_fe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_UW_Rl_safe () := KReplay.lz_vm "##``I99OSSVerify6Proofs4zlib;gzio_fuzzer3libDubsan_halts_any_exit1Z<DeflateState=d!s3%_state00C!t&a=RefDeflSafeL43RTII47Corelib4Init5Logic2eq00!s@29Datatypes6option00!u_b:!u_&Blk8loop_out00C!tE;3snd!uu`4GzDA8DA_Model7rl_fillK!u]C2!w:p;rfill_stage!t#b;!y?'afe!uD'!w{<4prod!xC4!x]%3and!w??fst!s^,7Numbers7BinNums1Z!zTd<!v@-F7lz_measC56Stdlib6ZArith6BinInt1Z2l!vWc!|p0<ds_lookahead!t#o9MAX_MATCH!~ocFillWin!zu$5fw_wf!w9e!tx0ds_w_siz!vwthash!t#$I!{Qm3DOK!uvd9!sw&Lz;!}F$window!}Gn8lz_keepsK!|H?2!sD=8positive03!#4QC1K!#70u2!u0@1I!wGlblock!#;#&!u@w3K!tzx1C!#6K7not!u;w1!#5g=t!sB<3ad!#5'o;ds_strstar!tC>mul!{?G2!yZb!#<H-FB8fb_entry!#@I=4bool!#3Ca!#?,08rl_tally!#@%qscan!yv86eq_i!#A@dUW:UW_Rl_safe9rlfill_eq!#@zo<r!v8$!#@{s!w:i!sz16rl_run!#G59x!#HHq5RTREL!|2G!~U=3eqb!~9tym_next!s~o:!s~&en!#48o?ds_match_length!t&o@set!t'o!xk19rtrip_end!#5ViateRel3dwf!#NRc!tx/I12SV!{_d5ZProg3blk!vcnI22KV!zcspending!tuo15dmod!#G}o9ds_status!s|o<FINISH_STATE!wop5OUTLE!#Xbn5cstrm!#Lqp7!#@f$m!szb>!sz&Overlay4nsym!tuo>ds_lit_bufsize!#8j<sub!~hqDX!#3boLF3DXX!#<DpF3BND!sw`4GzUW8!#AN$fe8!#7N$fe".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Lemma rlfill_eq : forall s flush, DeflateSafe.rl_fill s flush = rl_fill s flush.
Proof. intros s flush. reflexivity. Qed.

Lemma rlrun_eq : forall s, DeflateSafe.rl_run s = rl_scan s.
Proof. intros s. reflexivity. Qed.

Lemma rltally_eq : forall s, DeflateSafe.rl_tally s = rl_tally s.
Proof. intros s. reflexivity. Qed.

Lemma trip_inv_smlv : forall s v, trip_inv s -> 0 <= v <= 258 -> trip_inv (set_match_length s v).
Proof.
  intros s v [H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17] Hv.
  constructor; dsred; try assumption; unfold MAX_MATCH in *; lia.
Qed.

Section RSAFE.
Variables (c0 : cstrm) (s0 : deflate_state) (flush : Z).
Hypothesis HC0 : C0OK' c0.
Hypothesis HFB : FB_CALL.
Hypothesis WS0 : ds_w_size s0 = 32768.
Hypothesis HS0 : ds_hash_size s0 = 32768.

Lemma rsf_sizes : forall s, RTI c0 s0 s -> ds_w_size s = 32768 /\ ds_hash_size s = 32768.
Proof.
  intros s (_ & HK & _). destruct (KV_fields _ _ HK) as (Ews & Ehs & _). rewrite Ews, Ehs. split; assumption.
Qed.

Lemma rsf_trip : forall s, RTI c0 s0 s -> rle_trip_ok 32768 32768 s flush.
Proof.
  intros s HI.
  pose proof (RTI_facts c0 s0 s HI) as (D & XX & V & Sw & Sh & Sl & Hma & Hn & Hsn & Hse & Hstr & Hlook & Hsl & Hext).
  destruct (rsf_sizes s HI) as [Ews Ehs].
  destruct (RefDeflSafeL4.rle_step c0 s0 flush HC0 HFB s HI) as [HT _].
  unfold rl_trip_ok in HT. destruct HT as (_ & Hfw & Htl).
  pose proof (rfill_stage c0 s0 flush HC0 s HI) as FS. cbv zeta in FS.
  destruct FS as (HF1 & _ & _ & Ews1 & Hnone & _ & _ & _ & Hss1).
  rewrite (rlfill_eq s flush) in Htl, HF1, Ews1, Hnone, Hss1.
  rewrite Ews in Ews1, Hss1.
  assert (R0 : 0 <= ds_lookahead s <= 2 * 32768) by (clear - Hlook Hsl Hstr Ews; lia).
  assert (FW0 : ds_lookahead s <= MAX_MATCH -> fw_wf 32768 32768 s).
  { intros H0. destruct (Hfw H0) as (W & _). rewrite Ews, Ehs in W. exact W. }
  clear Hfw D XX V Sw Sh Sl Hma Hn Hsn Hse Hstr Hlook Hsl Hext.
  unfold rle_trip_ok. split; [exact R0|]. split; [exact FW0|]. clear R0 FW0.
  destruct (rl_fill s flush) as [X1 o]. cbn [fst snd] in HF1, Ews1, Hnone, Hss1, Htl |- *.
  pose proof (RTI_facts c0 s0 X1 HF1) as (D1 & XX1 & V1 & _ & _ & _ & _ & Hn1 & Hsn1 & _ & Hstr1 & Hlook1 & Hsl1 & _).
  pose proof HF1 as (_ & _ & _ & Hm1 & _).
  split; [clear - Hlook1 Hsl1 Hstr1 Ews1; lia|].
  intros EN. cbv zeta.
  pose proof (Hnone EN) as Hl1.
  rewrite (rlrun_eq X1) in Htl.
  destruct (Htl EN) as [_ TOK]. unfold rl_tally_ok in TOK.
  destruct TOK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HFB2).
  rewrite (rltally_eq (rl_scan X1)) in HFB2.
  pose proof (rtally_stage c0 s0 X1 HF1 Hl1) as TS. cbv zeta in TS.
  destruct TS as (_ & _ & Hml2 & Hml2' & (v & Erun)).
  rewrite (rlrun_eq X1) in Hml2, Hml2', Erun.
  assert (Hv : 0 <= v <= ds_lookahead X1 /\ v <= 258).
  { pose proof Hml2 as A. pose proof Hml2' as B. rewrite Erun in A, B.
    change (ds_match_length (set_match_length X1 v)) with v in A, B. unfold MAX_MATCH in B. clear - A B. lia. }
  pose proof (RefDeflSafeL2.cfg_ranges X1 D1 XX1 ltac:(rewrite Hm1; clear; lia)) as (_ & _ & Glz & _).
  assert (TI1 : trip_inv X1).
  { apply (trip_inv_intro X1 D1 (dx_insh _ XX1) ltac:(pose proof (dx_ml _ XX1) as R; unfold MAX_MATCH in R; exact R)
             ltac:(clear - Glz; lia) ltac:(clear - Hsn1 Hn1; lia) ltac:(clear - Hsn1 Hn1; lia));
      intros i; [apply (dx_tfc _ XX1 DeflateState.TL i) | apply (dx_tfc _ XX1 DeflateState.TD i)]. }
  split; [exact TI1|].
  split; [clear - Hl1 Hlook1 Hsl1 Hstr1 Ews1; lia|].
  split; [intros _ _; exact Hss1|].
  split; [rewrite Erun; apply (trip_inv_smlv X1 v TI1); clear - Hv; lia|].
  split.
  { rewrite Erun. change (ds_match_length (set_match_length X1 v)) with v.
    change (ds_lookahead (set_match_length X1 v)) with (ds_lookahead X1).
    change (ds_strstart (set_match_length X1 v)) with (ds_strstart X1).
    intros _. clear - Hv Hsl1 Ews1. lia. }
  intros B. exact (fblk_flush_ok _ _ (HFB2 B)).
Qed.

Lemma rsf_loop : forall fuel s, RTI c0 s0 s -> lz_meas s < Z.of_nat fuel -> rle_loop_ok 32768 32768 fuel s flush.
Proof.
  induction fuel as [|f IH]; intros s HI Hmz.
  { exfalso. pose proof (RTI_facts c0 s0 s HI) as (D & _ & V & _). pose proof (sv_ain _ _ V) as A. pose proof (df_look _ D) as B.
    unfold lz_meas in Hmz. cbn [Z.of_nat] in Hmz. clear - Hmz A B. lia. }
  rewrite (rle_loop_ok_S 32768 32768 f s flush). split; [exact (rsf_trip s HI)|].
  destruct (RefDeflSafeL4.rle_step c0 s0 flush HC0 HFB s HI) as [_ HC]. rewrite <- (DeflateSafe.rl_body_eq s flush) in HC.
  destruct (snd (deflate_rle_body s flush)); [|exact I|exact I].
  destruct HC as [HI' Hm']. apply IH; [exact HI'| clear - Hmz Hm'; lia].
Qed.

Lemma rsf_tail : forall s, RTI c0 s0 s -> ds_lookahead s = 0 -> hr_tail_ok 32768 s flush.
Proof.
  intros s HI Hl0.
  pose proof (RTI_facts c0 s0 s HI) as (D & XX & V & Sw & Sh & Sl & Hma & Hn & Hsn & Hse & Hstr & Hlook & Hsl & Hext).
  destruct (rsf_sizes s HI) as [Ews Ehs].
  destruct (RefDeflSafeL4.rle_tail c0 s0 flush HC0 HFB s HI Hl0) as [T _]. unfold tail0_ok in T. cbv zeta in T.
  destruct T as (_ & T1 & T0).
  unfold hr_tail_ok. split; [clear - Hstr Hsl Hlook Ews; lia|]. split; [clear - Hsn Hn Sl; lia|]. split.
  - intros HF4. exact (fblk_flush_ok _ _ (T1 HF4)).
  - intros NF NS. exact (fblk_flush_ok _ _ (T0 NF NS)).
Qed.

(** [UW_DA_Stmt.rbs_ok]: block_start in range at each trip's start and after its fill, from
    RTI's [0 <= strstart - block_start <= 258 * nsym] *)
Lemma rbs_rng_RTI : forall s, RTI c0 s0 s -> bs_rng s.
Proof.
  intros s HI.
  pose proof (RTI_facts c0 s0 s HI) as (_ & _ & _ & Sw & _ & Sl & _ & Hn & _ & _ & Hstr & Hlook & Hsl & Hext).
  unfold bs_rng. clear - Sw Sl Hn Hstr Hlook Hsl Hext. lia.
Qed.

Lemma rbs_of_RTI : forall fuel s, RTI c0 s0 s -> rbs_ok fuel s flush.
Proof.
  induction fuel as [|f IH]; intros s HI; [exact I|].
  cbn [rbs_ok]. split; [exact (rbs_rng_RTI s HI)|]. split.
  - pose proof (rfill_stage c0 s0 flush HC0 s HI) as FS. cbv zeta in FS. destruct FS as (HF1 & _).
    rewrite (rlfill_eq s flush) in HF1. exact (rbs_rng_RTI _ HF1).
  - destruct (RefDeflSafeL4.rle_step c0 s0 flush HC0 HFB s HI) as [_ HC]. rewrite <- (DeflateSafe.rl_body_eq s flush) in HC.
    destruct (snd (deflate_rle_body s flush)); [|exact I|exact I].
    destruct HC as [HI' _]. apply IH. exact HI'.
Qed.

(** [UW_Rl_fe.rfe_ok]: _tr_flush_block's entry facts, from [RefDeflSafeL4.rtrip_end]'s [fb_entry]
    conjunct at each trip's tally and from [RefDeflSafeLF.DC_fb_entry] at the tail (after insert = 0, as L4's
    [rle_tail]) *)
Lemma rfe_trip_RTI : forall s, RTI c0 s0 s -> rtrip_fe s flush.
Proof.
  ltac2:(KReplay.run1z (kr_t_UW_Rl_safe ()) [] "#%xvp%1p%2p%3p%4p%5p'2g0000S10g001LS11p,2c0p,2s0f0O3g002]S12g0037S13g003YS14O1g004nS15Q10Q13Q!s9&5KS16f1p,5flushO2!si$6^S17!sI$!s5$7@!t3,!sP'p,3HC0f2f1O6g008YS18f2!sn,g009lS19!t=-O2S1:g00:LS1;Q!u0/g00:gS1<!sS-f0O3S1=O3S1>Q1;Q!uI$;DS1?g00;bS1@Q1=O1Q1@f3O1O3Q1;g00=6S1Ag00=RS1Bf3!uY$>kS1CO2!sG%@AS1Dg00AUS1Ef!uz%BkS1Ff4O1f4!sn'DDS1Gg00EUS1Hf4O1!sO$FjS1If4Q!s9&2O2O2pB1!wV$J!ts%Q1?Q1E!ti&E!ti+!s@$!uO%Q!wI0!u]%KQ!w5+Q!u6$H>S1Lg00H\S1MO1Q1BQ!v<11O3O1S1N!tO,O!t53Kg00IAS1PQ14g00IcO2S1QO3!tt'Ng00K8S1RO3!sj%!uq%KVS1S!t~=!tq$!sy&Lmf0!xE%T!s}&Sf1g00NBO3S1U!s|%i202bspB112!t0&OYS1V!ty1!sy+P2O2S1WO!x%%QGS1Xg00QcS1Yg00R@S1Z!v{&C!yz$SXS1[Q!vJ$T5S1\Q1MO1O1S1]!wE'2S1^!wq%!s$/i211rpB2121Q!zK2!w01Q18f3!{=,S1_O3S1`!xD,?Q1@Q1`!zI1Q!x~3`!x~JQ!t-%a!y#0Q1LQ!xu8Q18f4!tk/b!y,%c!y,'!t93aQ!xp/cQ!xk0Q!xf>Q1bO3Q!xV%!xG&!xA+Q!x<2aQ!x/%Q1XQ1YQ1Z!uu&!};$!wR4g00TZS1d!uP%g00V2S1eg00VRS1fg00WfS1g!un36!un/O3O1!vI%RO2f0!x<B5!s_0!x62!sS36!v|/hO3S1i!xX%6!x8+AQ1Bf6!uW+;Q1DQ1Ef7O1Q1Ff7O1f7!sP&GQ1Hf7O1O1Q1If7!s4'!#3N,!yK1!t9$E!t9-!wc<!th$j!yKM7!uM/kO3S1lO1S1m!yN;j!yN0m!yNO!t+$n!yQJj!yQ5i!vx+[Q!~4%6!vR'!s$/!x51l!wk%7!wk17!wk48!wk%8O1f8!wk/8!wk'8!s4'!wk<!t9$E!t9-!uE-n!wXM8!wX/o!}}%p!wU;n!wU0p!wUOo!}}Ln!wR5l!wR47!wR5Q!~&'Q1eQ1fQ!}s78!}s>!}B<9!s[1Q1@f9!xO1:!xO4;!xO%;O1f;!xO/;!xO';!s4'!xO<!tU3:!wp/qO3S1rO!xq$:!}^E!sU$s!y+M;!t:/tO3S1uO1S1v!y/;s!y/0v!y/O!t+$w!y2Js!y25rO!y23:!y27!wq';!wq4<!wq%<O1f<!wq/<!wq'<!s4'!wq<u!wO%;!wO7w!w<M<!w</x!}B%y!w9;w!w90y!w9Ox!}BLw!w65u!w64;!w63!}@G<!}@>!wo$=!wo4>!wo%>O1f>!wo/>!wo'>!s4'!|bL>!w8/zO3S1{!x9%>!|bE!sU$|!xLM?!t:/}O3S1~O1S20!xO;|!xO/20!xOO}O3S21!xRJ|!xR5{!xR4>!xR5!vv/~!vT%?!vT621!vAM@!vA-2!y-$S23!v>:21!v>03!v>N22!{gK21!v;5~!v;4?!v;1!{eG@!#:#C!zl6A!#:#2EfA!zfE8fB!vu/4O3S25!wZMC!sc/6O3S27O1S28!w];5!w]08!w]O!t+$9!w`J5!w`5!u1024!sD%!wp0B!wp3!u219!v5MD!v5/:!zi%;!v2;9!v20;!v2O:!ziL9!v/427!uw4C!uw/!zgGD!zgA!z1;E!s]/!vtMF!vt/<O3S2=O1!#5w:!vG1!sT$>!#;[/!t/6G!t//?!vM%!wSM?!wSL>!wS5=!wS4F!wS/g00Y9S2@Q1:Q2?Q1:Q1>i221ppB0122fAQ16!u51Ag00YUS2B!s=/O6!#Q=>2AO3O3Q!t4%18fH!s_,!s8$O!t;&2Q16!sC/S2CQ2B!s8/O6!vF>C!xbM6fI!yx22S2D!v|%f0fGO1Q2Dg00Zl!#Sb<6fJ!sj/S2Ef2f0O5g00\FS2Fg00]ZS2GQ2E!#>i$!#aT$eO!#`'%^lS2H!yH$?!s7%_FS2I!t45L!t41J!|K+f1O3f0!#7/%;!ug-f0O2S2KQ1Af0Q1BQ2J!xa%!s7&LQ1\g00`YS2LQ1\!s%4M!}#$!s$0S2MO2S2NO2S2OO2i233adv!w}$3!#5#+e!wX'e!#es%a>S2PQ1Yg00a[S2Q!uS5K!uS1RO1Q1LQ2L!#]p&2S!zb$c3S2TQ2R!wo%U!uj0Rg00dJS2VQ2G!sI$S2WO1S2X!ug$Q2X!uy$R!uy';!s;'CO2Q!wG,2Q10!sg$JO1S2Yg00efS2ZQ2Jf0O2O3i241!ug%4!|H%S2[O2O2!#_<+!x;-Q2IQ!wo-Q2FQ2YO!wu'2OO2!vY=!sS$W!{%$!u_$2[!#617!xB$!#5m,!tL2!w/4N!w/1\!tk1GQ2\!sv%!yg-!yX/\!v]&2N!uk%!u4&!tDCO!tD1]!tD4]O1S2^O1S2_!tJ<!sJ$`!tM4!vY7_O3Q!z0$Q2Q!s_$Q2SO2Q2T!s3$!#8d$!yO,Q2VQ!tK%a!yB&aQ!t7&!y=&a!y=;!u`4P!u`1bO1Q2ZQ2b!yT%!yO/!x=9b!x=-!#46&!vw>Q!t=1c!vw4c!x=@c!x=0!t3;R!t31d!t34d!t3&1!#4361!#3w$1!t?$d!#40+1Q2MO2!{a<!vz6S!tV1eO1S2f!|0%!xZ+e!xZ/e!xZ:fO1S2g!xZ&g!tg$e!~v1g!x_LT!tc1hO1S2i!xb$h!xbKh!xb72IQ2h!w01i!w'$3!w'74!vr%4!#;&7U!#;&2!sS'!wG-!st05!sG%5!st8V!st95!st$!x;MW!vV1jO1S2k!x;2j!x;/j!x;:kO1S2l!x;&l!x;$j!x;1l!x;LX!tc1m!}t&m!x8Km!}t8!vz07!vM%7!tw$m!v^,8!v^RZ!ty1nO1S2o!v^2n!v^/n!v^:oO1S2p!v^&p!te$n!v^1p!v^L[!tc1qO1S2r!va$q!va7g00gC!#|T-3HC0Q2q!{]1rO1O3S2sf:fCfAf6f2f1O;!#Ab$hZS2tQ2sO1!s6%imS2u!sx$Q2s!vm,9!s%'?Q1?O2!s'&!s<+9g00k?S2vQ13Q2vO1O2!s0AO2S2wg00lHS2x!tM%2x!u:$O!#Rp,?g00mXS2y!to&R!sA1noS2z!sA&]!sA&V!sD'10BS2{!sD$g011XS2|!#IH$;g0131S2}!#Ec$!u\,g014DS2~g015XS3!sA$1Q30Q2q!tc+XQ1@!t@&@!s>%!~\/R!xk$sO1S3!#7[$Q31!#JN'!sU&O!#7X,?g016lS32!s[&3Q1YQ32!sP$!{V'!z1+!#Q4$Q!tL&!z^%q!z^&!sI0T!vn&T!u//!t<&8?S34!t<&5Q34!sI/AQ33g019ZS36Q35Q1]!yy%1:7S37!#:R2!zy4\!zy038!~$%S39O1!#N^,dQ2s!~<$!wO%;IS3:!wk'<\S3;!s3$!{F'!s$=Q1;Q2tQ39!xA$Q!zr'39!v|+2wQ2x!sG%!yq7Q2y!sd&!yl/Q2z!s<&!yg2Q2{!sr&!y]'Q!yX'!tB/~Q3!s7$!yN$!uz$!yN-!t#%@!s>%!yN439O1S3<!yN&<!yN,38!yN4Q32!sV&=!yI&38!yI>!tG%!yI$!sN$!yI6!uR%T!u&/!t7%4!t7&>!s1$8!yD/=Q36Q3>!y?&Q!y:F]!y:1?!y:%!y7239!y7'Q3:!vk&;!s-$O!y'D!#9H3!t2'!#IU't!tsD^!#=611!x_+!y{&!sgC_!u\1@!{p'A!zZ3A!zZ?A!zZ8A!zZ;A!zZ9A!zZ3A!zZ&@!zZ2A!zZ&@!zZ8AO1S3B!zZ&B!zZ-@!zZ9!sV$C!zZ'@!zZ?A!zZ,@!zZ:A!zZ&@!zZ5!t7$D!s1$@!zZ/C!zZ$D!zZN`!w|1E!w|'F!z]3A!z]0A!z]&A!z]G!#4W,F!x{3F!x{?F!x{8F!x{;F!x{9F!x{3F!x{&E!x{2F!x{&E!x{8FO1S3G!x{&G!x{-E!x{9!sV$H!x{'E!x{?F!x{,E!x{:F!x{&E!x{5!t7$I!s1$E!x{/H!x{$I!x{Na!x{1J!#4W8F!xx0F!xx&F!xxC!#4U6!#W+2!#3qIb!#4Z5!yn1!shCc!u`1K!{]'L!zM?L!zM8L!zM;L!zM9L!zM3L!zM&K!zM2L!zM&K!zM8LO1S3M!zM&M!zM-K!zM9!sV$N!zM'K!zM?L!zM,K!zM:L!zM&K!zM5!t7$O!s1$K!zM/N!zM$O!zMNd!wk1P!wk'Q!zP3L!zP0L!zP&L!zPE!#48-Q!xi?Q!xi8Q!xi;Q!xi9Q!xi3Q!xi&P!xi2Q!xi&P!xi8QO1S3R!xi&R!xi-P!xi9!sV$S!xi'P!xi?Q!xi,P!xi:Q!xi&P!xi5!t7$T!s1$P!xi/S!xi$T!xiNe!xi1U!#488Q!xf0Q!xf&Q!xfA!#466U!#460!#3MKf!#Ak7!y\;!stCg!uk1V!{V'W!z;8W!z;;W!z;9W!z;3W!z;&V!z;2W!z;&V!z;8WO1S3!#j;%3X!z;-V!z;9!sV$Y!z;'V!z;?W!z;,V!z;:W!z;&V!z;5!t7$Z!s1$V!z;/Y!z;$Z!z;Nh!wN1[!wN'\!z>3W!z>0W!z>&W!z>C!#3_-\!xJ8\!xJ;\!xJ9\!xJ3\!xJ&[!xJ2\!xJ&[!xJ8\O1S3]!xJ&]!xJ-[!xJ9!sV$^!xJ'[!xJ?\!xJ,[!xJ:\!xJ&[!xJ5!t7$_!s1$[!xJ/^!xJ$_!xJNi!xJ1`!#3_8\!xG0\!xG&\!xG?!#3]6`!#3]3!~gIj!#NJ8!y=3!smCk!ub1a!{-'b!yt;b!yt9b!yt3b!yt&a!yt2b!yt&a!yt8bO1S3c!yt&c!yt-a!yt9!sV$d!yt'a!yt?b!yt,a!yt:b!yt&a!yt5!t7$e!s1$a!yt/d!yt$e!ytNl!w81f!w8'g!yw3b!yw0b!yw&b!ywA!#3$-g!x2;g!x29g!x23g!x2&f!x22g!x2&f!x28gO1S3h!x2&h!x2-f!x29!sV$i!x2'f!x2?g!x2,f!x2:g!x2&f!x25!t7$j!s1$f!x2/i!x2$j!x2Nm!x21k!#3$8g!x/0g!x/&g!x/=!~~7k!~~8!~7En!~~9!x}6!spCo!uc1l!zo'm!y\9m!y\3m!y\&l!y\2m!y\&l!y\8mO1S3n!y\&n!y\-l!y\9!sV$o!y\'l!y\?m!y\,l!y\:m!y\&l!y\5!t7$p!s1$l!y\/o!y\$p!y\Np!vw1q!vw'r!y_3m!y_0m!y_&m!y_?!~P2r!wr9r!wr3r!wr&!#lF1!s>$1@!s>%!wr5rO1S3s!wr&s!wr-q!wr9!sV$t!wr'!#lA>!tG%!wr%!#lA9!uR%T!u&/!wr+!t7$u!s1$!#l</t!wr$u!wrNq!wr1v!~P9r!wo0r!wo&r!wo;!~N7v!~N2!}_Nr!#K08!xe4!snCs!ub1w!zV'x!yD3x!yD&w!yD2x!yD&w!yD8xO1S3y!yD&y!yD-w!yD9!sV$z!yD'w!yD?x!yD,w!yD:x!yD&w!yD5!t7${!s1$w!yD/z!yD${!yDNt!v`1|!v`'}!yG3x!yG0x!yG&x!yG=!}s-}!wU3}!wU&|!wU2}!wU&|!wU8}O1S3~!wU&~!wU-|!wU9}O1S40!wU'|!wU?}!wU,|!wU:}!wU&|!wU5!t7$1!s1$!sD,AQ40Q36Q41!wUNu!wU042!}s9}!wR0}!wR&}!wR9!}q6!s~'!}q'!|}Kv!}m6!xH1!shCw!uV1!sk&S44!y#%!s7$!y#-!s>$1@!s>%!y#444O1S4!$0v$Q45!y#,!sU%!y#4!sV%6!y#&43!y#>!tG%!y#$!sN$!y#6!sI$2T!u&/!y#'!t7%7!s1$3!y#/6!y#$7!y#Nx!vO1!#}$&4!#}$244!y&/!vn%;!s-$!y&9!wz-4!#{1%4!#{114!#{1%4!#{1749O1S4:!wC&:!wC-!#{18!sV%;!wC'!#{1>4!#{1+4!#{194!#{1%4!#{14!t7%<!s1$!#{1-4;!wC$<!wCNy!wC1=!}D84!#{1/!vk%;!s-$!w>7!}B5=!#G]3!|YIz!tk1>!#<5'30Q4>!x91!srC{!sr1!#|^%S4@!xp&?!xp8@O1S4A!xp&A!xp-?!xp9!sV$B!xp'?!xp?@!xp,?!xp:@!xp&?!xp5!t7$C!s1$?!xp/B!xp$C!xpN|!v71D!v7'E!xs3@!xs0@!xs&@!xs9!|p+E!v~&D!v~8EO1S4F!v~&F!v~-D!v~9!sV$G!v~'D!v~?E!v~,D!v~:E!v~&D!v~5!t7$H!s1$D!v~/G!v~$H!v~N}!v~1I!|p9E!v{0E!v{&E!v{5!|n7I!|n2!{wH~!tf1!#y2'!wt$J!wt7!sxBp+01!$gX/S4!#wM&4LO1S4!#uS%4!#uS,4!#uS8!sV%!#uS&4!#uS>4!#uS+4!#uS94!#uS%4!#uS4!t7%O!s1$!#uS-4N!xV$!#uSMp+01!$iq/S4!#uV&4!#uV24!#uV/4!#uV%4!#uV5!wI34QO1S4!#sQ%4!#sQ,4!#sQ8!sV%!#sQ&4!#sQ>4!#sQ+4!#sQ94!#sQ%4!#sQ4!t7%T!s1$!#sQ-4S!vg$T!vgQB!vg1!#sT84!#sT/4!#sT%4!#sT3!|@7!#sF2!{LQC!tm1!#rV%O1S4W!w`&W!w`-!#pv8!t5F!$iL/S4X!ye'YO1S4Z!xB'X!xB?Y!xB,X!xB:Y!xB&X!xB5!t7$[!s1$X!xB/Z!xB$[!xBQ!$k3/S4!$\-%S4]!xE3Y!xE0Y!xE&Y!xE5!{N/]O1S4!#o@&4\!v2?]!v2,\!v2:]!v2&\!v25!t7$_!s1$\!v2/^!v2$_!v2QF!v21!#oC84]!v/0]!v/&]!v/1!{L7!#o57!z:IG!th1a!#8l+!w$%!#lL>!t,FH!t,1!$]d%S4c!wb,b!wb:c!wb&b!wb5cO1S4d!s1$!sD,A!t~$cO1!wg$d!wgQ!$le/S4e!tv'f!wj3c!wj0c!wj&c!wj3!zF/f!ub,e!ub:f!ub&e!ub5fO1S4g!s1$e!ub2f!ub&g!ubQ!$n]04h!zK9f!u_0f!u_&f!u_/!zI7h!zI7!yBI!$lb04i!zI/2QQ4i!v[9!t$F!$p904j!xL'k!w=&j!w=5kO1S4l!s1$j!w=2k!w=&l!w=QM!tS1!$[a%S4n!w@3k!w@0k!w@&k!w@1!yT/n!u=&m!u=5nO1S4o!s1$m!u=2n!u=&o!u=Q!$mG04p!yT9n!u:0n!u:&n!u:,!yR7p!yR8!xPH!$mg04q!yR+2TQ4!#hr4!sxF!$l#04r!wu'sO1S4t!vp$r!vp2s!vp&t!vpQ!$kz04u!t8'v!vs3s!vs0s!vs&!$V^,!xj1vO1S4w!s1$u!tx2v!tx&w!txQ!$lg04x!xj9v!tu0v!tu&v!#AT+!xh5x!#:_7!wnH!$ls04y!xh+34Q!s4$!un-!suF!$l,/!wP'z!vM%34Q!s1$!vRPU!sw7{!vR3z!vR0z!vR&z!#E$/!x%%{!tZ,{!tZS!$kq/S4|!x-9{!tZ0{!tZ&{!tZ%!x+7|!x+2!w2KW!v97}!uV,}!uVSX!sw7~!uV3~!uV0~!uV&~!uV';!uY0!t;=Y!t;650!t&/50!t&%50O1!vX8!s}7Z!s}5!vw+!tfH[!sg:!tc&!shF\!uP71!uB&1O1O2f1i254_H14pB0125i262FE!s2$6f1f0O2n20010!s#$12!s/&i271H!sK$7i284_H1!$ln$8!sY'11!sY3!sT'94_H1!$}w$9!t/+!sT<:4_H11!s4$:!sTE;4_H1!s4%;!sTE<3_H9!s3$<!sSE=3_H8!s3$=!uZE>3_H7!s3$>!t$E?3_H6!s3$?!sSE@3_H5!s3$@!sSEA3_H!xE%A!sSEB3_H!x3%B!sSEC3_H!x2%C!sSED3_H!x1%D!sSEE3_H!s3%E!sSEF2_!zD%F!sR=i2G2TEpB212G!sR%i2H5Hadv!u7%Hi2I4H!%4Z&I!{Z21!tC5J2TR!s2$J!sRC!s+$3!sL%i2K1x!tn+!sQ$12K!sQ+!yj=i2L2TS!u6$Li2M3Hl1!s3$Mi2N5Hnone!s5$Ni2O3HF!sB%!%;u$C!s+$N!veC!w`I!wYI!wSC!sL-O!wy?P2F!ui%Pi2Q2EN!sX$Qg01=m!%wC-ei2R2HI!sD$Ri2S1s!s1$So").
Qed.

Lemma rfe_tail_RTI : forall s, RTI c0 s0 s -> rtail_fe1 s flush.
Proof.
  intros s HI. pose proof HI as (HDC & HK & Hp & Hm & Hst & Ho).
  pose proof (RTI_facts c0 s0 s HI) as (D & X & V & Sw & Sh & Sl & Hma & Hn & Hsn & Hse & Hstr & Hlook & Hsl & Hext).
  destruct (DD_set_insert s 0 D X ltac:(clear - Hstr; lia) ltac:(clear - Sw; lia)) as [Dst Xst].
  assert (Vst : SV c0 (set_insert s 0)) by (apply (SV_strm c0 s (set_insert s 0) eq_refl V)).
  assert (DCst : DC c0 (set_insert s 0)) by (exact (conj (conj Dst Xst) Vst)).
  assert (Hpst : ds_pending (set_insert s 0) = 0) by (exact Hp).
  assert (Hmst : dmode (set_insert s 0) = 2) by (exact Hm).
  split; [intros _ | intros _ _];
    apply (DC_fb_entry c0 (set_insert s 0) _ (c0'_ok _ HC0) DCst Hpst ltac:(rewrite Hmst; lia)); lia.
Qed.

Lemma rfe_of_RTI : forall fuel s, RTI c0 s0 s -> rfe_ok fuel s flush.
Proof.
  induction fuel as [|f IH]; intros s HI; [exact I|].
  cbn [rfe_ok]. split; [exact (rfe_trip_RTI s HI)|].
  destruct (RefDeflSafeL4.rle_step c0 s0 flush HC0 HFB s HI) as [_ HC]. rewrite <- (DeflateSafe.rl_body_eq s flush) in HC.
  destruct (snd (deflate_rle_body s flush)).
  - destruct HC as [HI' _]. apply IH. exact HI'.
  - destruct HC as [HI' _]. exact (rfe_tail_RTI _ HI').
  - exact I.
Qed.
End RSAFE.

Theorem rle_safe_intro : forall c0 s flush, BFPRE c0 s flush -> dmode s = 2 ->
  ds_w_size s = 32768 -> ds_hash_size s = 32768 -> rle_safe s flush.
Proof.
  intros c0 s flush (HC0 & HDC & Hp & Hst & Hfl) Hm WS HS.
  assert (HF : RTI c0 s s).
  { split; [exact HDC|]. split; [reflexivity|]. split; [exact Hp|]. split; [exact Hm|]. split; [exact Hst | apply OUTLE_refl]. }
  pose proof HDC as [[D X] V].
  assert (Hmz : 0 <= lz_meas s).
  { unfold lz_meas. pose proof (df_look _ D) as A. pose proof (sv_ain _ _ V) as B. clear - A B. lia. }
  pose proof (lz_fuel_meas s Hmz) as Hfuel.
  unfold rle_safe. rewrite WS, HS.
  split; [exact (dwf_DWF s D (SV_aout c0 s (c0'_ok _ HC0) V))|].
  split; [exact (rsf_loop c0 s flush HC0 FB_CALL_ok WS HS (lz_fuel s) s HF Hfuel)|].
  destruct (RefDeflSafeL4.rle_loop c0 s flush HC0 FB_CALL_ok (lz_fuel s) s HF Hfuel) as [_ HR].
  destruct (snd (deflate_rle_loop (lz_fuel s) s flush)); [exact I|].
  destruct HR as [HF' Hl']. exact (rsf_tail c0 s flush HC0 FB_CALL_ok WS HS _ HF' Hl').
Qed.

(** [UW_DA_Stmt.deflate_rle_stmtg]'s [rbs_ok] premise from the same precondition *)
Theorem rbs_ok_intro : forall c0 s flush, BFPRE c0 s flush -> dmode s = 2 -> rbs_ok (lz_fuel s) s flush.
Proof.
  intros c0 s flush (HC0 & HDC & Hp & Hst & Hfl) Hm.
  assert (HF : RTI c0 s s).
  { split; [exact HDC|]. split; [reflexivity|]. split; [exact Hp|]. split; [exact Hm|]. split; [exact Hst | apply OUTLE_refl]. }
  exact (rbs_of_RTI c0 s flush HC0 FB_CALL_ok (lz_fuel s) s HF).
Qed.

(** [UW_DA_Stmt.deflate_rle_stmtg]'s [rle_fe] premise (_tr_flush_block's entry facts) from the same precondition
    *)
Theorem rle_fe_intro : forall c0 s flush, BFPRE c0 s flush -> dmode s = 2 -> rle_fe s flush.
Proof.
  intros c0 s flush (HC0 & HDC & Hp & Hst & Hfl) Hm.
  assert (HF : RTI c0 s s).
  { split; [exact HDC|]. split; [reflexivity|]. split; [exact Hp|]. split; [exact Hm|]. split; [exact Hst | apply OUTLE_refl]. }
  exact (rfe_of_RTI c0 s flush HC0 FB_CALL_ok (lz_fuel s) s HF).
Qed.
