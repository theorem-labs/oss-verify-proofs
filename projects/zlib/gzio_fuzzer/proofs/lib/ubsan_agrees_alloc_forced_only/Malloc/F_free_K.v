(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Malloc/F_free_K.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep SFModel Arr ITree Nodes Decode.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocRep F_malloc_free MallocTree MallocBlocks MallocFacts_B.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import STree Malloc MallocCtrl Monad Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocKit_B MallocKit_B2 MallocModel_B MallocKit_B3 MallocFacts_Bpres.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_free_K () := KReplay.lz_vm "##S$I99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only4Spec6M!s>$6mstate00C!t&u4aptrI47Corelib7Numbers7BinNums1N00!sD>Z!tbl!t]&7CeilWinAceil_window_holds!t6y;!t6-!t0q9!s,%Rep8ticks_okC!vg+4Init5Logic8eq_ind_r!yOv7cellval!x2/!tI$9Datatypes4bool00C!sF<andbC56Stdlib6NArith6BinNat1N3eqb!sa<3fst!zpxaddK!zR?3!sD=8positive02!sKG3!t6@2!v6,Z!v6+Int1Z!v6AsndK!x[~1!u'@1!wYv9cell_read!t'v:get_sha!}Xm!t+/3wr8!xxG1I!}s72eq!|J>3orb!y9=su!|f=8eqb_spec!}n<7reflect00!t0=add!sC<!t0+K!~xA1C4!sh&9micromega;ZifyClass!tV$w_iff!t7<4of_N!skB5mkrel!#5u77iff_sym!t-34Znat3N2Z7inj_iffK!wf;1!sa<9is_nonneg!u4<2le!v?=list02I!uR5:ZM!u],!sw$!zk$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!t5K4!sO67EnvRing3Pol!sp8!u|;1!wDB1I!sFA!w876VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!vpC7!sQ'0C!su;5eKind!u|=uni!t\?4kind!wX8!t|34K!t|L1!xp>5PExpr!{DF3Op2!spG4!sIE!y[>!v=$!sF=6option!t}8!t323!vbF3!x5<8B!sJ&!sH6!|&-CZ!sT$Checker_sound!sXA=!sX0C!zr<4find!#7$73not!#8sA2!urF7!#</75False00C:!#HJn8F_free_K<WithCeiling0=!#@4'_wr8!u%F5!zcI3!sMI5!uw83and!#=Z=2lt!#K]z<!#K]&_wr8!wF~!wF+6hdr_st".
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Section WithCeiling0. Context {CE__ : Ceiling}.
Lemma cell_read_wr8 st p v rid o :
  ticks_ok st -> 0 <= v < 256 ->
  cell_read (get_shadow (wr8 p v st) rid) o =
  if (N.eqb rid (fst p) && Z.eqb o (snd p))%bool then Known v else cell_read (get_shadow st rid) o.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros TK Hv. destruct (N.eqb_spec rid (fst p)) as [->|NE]; cbn [andb].
  - destruct (Z.eqb_spec o (snd p)) as [->|NEo]; [apply cell_read_wr8_same; assumption| apply cell_read_wr8_other; exact NEo].
  - rewrite get_shadow_wr8_other by exact NE. reflexivity.
Qed.

Definition PROT (st : mstate) (LB : list block) (rid : N) (o : Z) : Prop :=
  (exists b gh, (s_groups st) !! b = Some gh /\ fst b = rid /\ snd b - IB <= o < snd b + 12)
  \/ (exists b g i, hosts st b g /\ fst b = rid /\ 0 <= i <= m_last_idx (get_meta_rec st g) /\ o = sstart_of (get_meta_rec st g) i - IB)
  \/ (exists blk, In blk LB /\ fst (blk_slot blk) = rid
        /\ snd (blk_slot blk) + (blk_addr blk - conc st (blk_slot blk)) - IB <= o < snd (blk_slot blk) + (blk_addr blk - conc st (blk_slot blk))).

Section KSH.
Variables (st st' : mstate) (LB : list block).
Hypothesis ER : s_regions st' = s_regions st.
Hypothesis EA : s_areas st' = s_areas st.
Hypothesis EG : s_groups st' = s_groups st.
Hypothesis ESL : s_slots st' = s_slots st.
Hypothesis EC : s_ctx st' = s_ctx st.
Hypothesis EM : forall q, get_meta_rec st' q = get_meta_rec st q.
Hypothesis TK' : ticks_ok st'.
Hypothesis SHP : forall rid o, PROT st LB rid o -> cell_read (get_shadow st' rid) o = cell_read (get_shadow st rid) o.

Lemma hosts_sh b q : hosts st' b q <-> hosts st b q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold hosts. rewrite EG. tauto. Qed.
Lemma is_gm_sh q : is_gm st' q <-> is_gm st q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold is_gm. split; intros [b H]; exists b; apply hosts_sh; exact H. Qed.
Lemma conc_sh q : conc st' q = conc st q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold conc, get_region. rewrite ER. reflexivity. Qed.

Lemma hdr_known_sh p b1 i1 rid :
  fst p = rid -> (forall k, 1 <= k <= 3 -> PROT st LB rid (snd p - k)) ->
  hdr_known st p b1 i1 -> hdr_known st' p b1 i1.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros <- HP (v3 & lo & hi & H3 & I3 & H2 & H1 & E). exists v3, lo, hi.
  rewrite !SHP by (apply HP; lia). auto 10.
Qed.

Lemma KINV_shadow c : KINV st LB c -> KINV st' LB c.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros K. pose proof (ki_gmetas _ _ _ K) as CG. pose proof (ki_slts _ _ _ K) as CS.
  assert (GMO : forall b g, hosts st b g -> gmeta_ok st' g b).
  { intros b g HB. pose proof (CG b g HB) as GO. constructor; rewrite ?EM, ?ER, ?ESL; try (destruct GO; assumption).
    - unfold meta_slot. rewrite EA. exact (go_slot _ _ _ GO).
    - intros ML. destruct (go_nest _ _ _ GO ML) as (g1 & i1 & b1 & SL & HB1 & FB & EQB & I1 & NF1 & LT & HK).
      exists g1, i1, b1. rewrite ?EM. split; [exact SL|]. split; [apply hosts_sh; exact HB1|]. split; [exact FB|]. split; [exact EQB|].
      split; [exact I1|]. split; [exact NF1|]. split; [exact LT|].
      eapply hdr_known_sh; [reflexivity| | exact HK].
      intros k Hk. left. destruct HB as [ai Hai]. exists b, (mkGhdr (Some g) ai). split; [exact Hai|]. split; [reflexivity|]. unfold IB. lia. }
  constructor.
  - apply (links_ext st st' EA); [intros q; rewrite EM; auto| exact (ki_links _ _ _ K)].
  - apply (heads_lx st st' EG); [intros q; rewrite EM; auto| intros sc; unfold active, ctx; rewrite EC; reflexivity| unfold ctx; rewrite EC; reflexivity| intros q _; rewrite EM; auto| exact (ki_heads _ _ _ K)].
  - apply (homog_lx st st' EG); [intros q; rewrite EM; auto| intros q _; rewrite EM; auto| exact (ki_links _ _ _ K)| exact (ki_hom _ _ _ K)].
  - intros b g HB. apply GMO. apply hosts_sh. exact HB.
  - intros b gh Hb. rewrite EG in Hb. destruct (ki_grps _ _ _ K b gh Hb) as (g & Hg & Hai). exists g. rewrite EM. auto.
  - intros b1 b2 g H1 H2. apply (ki_ginj _ _ _ K b1 b2 g); apply hosts_sh; assumption.
  - intros s g i Hs. rewrite ESL in Hs. rewrite EM. destruct (CS s g i Hs) as (GM & E & I). split; [apply is_gm_sh; exact GM| auto].
  - intros b g i HB Hi. rewrite ESL, EM. apply hosts_sh in HB. rewrite EM in Hi. exact (ki_sltt _ _ _ K b g i HB Hi).
  - intros b gh o Hb Ho. rewrite EG in Hb. rewrite SHP; [exact (ki_unk _ _ _ K b gh o Hb Ho)|].
    left. exists b, gh. split; [exact Hb|]. split; [reflexivity|]. unfold IB. lia.
  - intros g b i HB Hi. apply hosts_sh in HB. rewrite EM in Hi |- *. rewrite SHP; [exact (ki_h0 _ _ _ K g b i HB Hi)|].
    right; left. exists b, g, i. auto.
  - apply Forall_forall. intros blk Hin. pose proof (proj1 (Forall_forall _ _) (ki_blks _ _ _ K) blk Hin) as BK.
    destruct BK as [(g & i & b & SL & HB & FB & I & NFR & (off & O0 & OA & OS & OK & HK)) NG SZ].
    assert (Hin' : In blk LB) by (first [exact Hin | apply (proj1 (list_elem_of_In _ _)); exact Hin]).
    constructor; [| rewrite EG; exact NG| exact SZ].
    exists g, i, b. rewrite ESL, EM, conc_sh. split; [exact SL|]. split; [apply hosts_sh; exact HB|]. split; [exact FB|]. split; [exact I|]. split; [exact NFR|].
    exists off. split; [exact O0|]. split; [exact OA|]. split; [exact OS|]. split.
    + rewrite SHP; [exact OK|]. right; right. exists blk. split; [exact Hin'|]. split; [reflexivity|]. rewrite OA. unfold UNIT, IB in *. lia.
    + eapply hdr_known_sh; [reflexivity| | exact HK]. intros k Hk. right; right. exists blk. split; [exact Hin'|]. split; [reflexivity|].
      cbn [aadd snd]. rewrite OA. unfold UNIT, IB in *. lia.
  - exact (ki_nodup _ _ _ K).
  - pose proof (ki_cx _ _ _ K) as X. unfold kctx, bounces, unmap_seq, ctx in *. rewrite EC. exact X.
  - intros sc Hsc. unfold usage, ctx. rewrite EC. exact (ki_usage _ _ _ K sc Hsc).
  - intros rid off Hb. unfold ctx in Hb. rewrite EC in Hb. rewrite ER. exact (ki_bk _ _ _ K rid off Hb).
  - exact TK'.
Qed.
End KSH.

Definition hdr_st (st : mstate) (pf : aptr) : mstate := wr16 (aadd pf (-2)) 0 (wr8 (aadd pf (-3)) 255 st).

Lemma hdr_st_tables st pf :
  s_regions (hdr_st st pf) = s_regions st /\ s_areas (hdr_st st pf) = s_areas st /\ s_groups (hdr_st st pf) = s_groups st
  /\ s_slots (hdr_st st pf) = s_slots st /\ s_reserved (hdr_st st pf) = s_reserved st /\ s_ctx (hdr_st st pf) = s_ctx st
  /\ s_tick (hdr_st st pf) = s_tick st /\ (forall q, get_meta_rec (hdr_st st pf) q = get_meta_rec st q)
  /\ s_metas (hdr_st st pf) = s_metas st /\ s_next_rid (hdr_st st pf) = s_next_rid st.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). repeat split; reflexivity. Qed.

Lemma ticks_ok_hdr_st st pf : ticks_ok st -> ticks_ok (hdr_st st pf).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros TK. unfold hdr_st, wr16. repeat apply ticks_ok_wr8. exact TK. Qed.

Lemma hdr_st_cell_read st pf rid o : ticks_ok st ->
  cell_read (get_shadow (hdr_st st pf) rid) o =
    if (N.eqb rid (fst pf) && ((o =? snd pf - 1) || (o =? snd pf - 2) || (o =? snd pf - 3)))%bool
    then Known (if o =? snd pf - 3 then 255 else 0)
    else cell_read (get_shadow st rid) o.
Proof. ltac2:(KReplay.run1z (kr_t_F_free_K ()) [] "#$g%p%1p%2p%3p%4p'2g0000g001Lg002dS10g003BS11g003`p,4CE__O1g005H!s4/6jf4!s/$8KS12g008iS13g00:FS14Q!s1%fS15g00;DS16f3g00;aS17Q10Q!t-$<>S18Q18f4g00=VS19g00>4S1:g00>YS1;O1O1S1<O2S1=g00?>S1>Q!s=$2S1?O3O2g00?\S1@f2g00@9S1A!t,%Q!sE%O2S1Bg00@VS1Cg00B3S1D!u-$BQS1Eg00CnS1Fg00ELS1GQ1=Q1DQ1G!td$Q!t_$FcS1HQ!tZ'IO2S1JQ1>Q1H!s%7!sM$!s$/S1Kf5O3S1LO3S1Mf3O2f!te$Nn010!s#$20000!vQ%GHS1OQ13f0Q!vd$Q15Q16f4Q!vU'f5O3O2S1Pg00GbS1QQ1QQ1@!v|$H?S1RQ!ux'!tD%SQ!vP+O2!sO$Q1RQ!s=&:!uM+TO2!sG7!un,U!vj%V!sL%C!tl$1Q1VQ1KQ1D!uA1O1Q1EQ1Ff6f4O2f3O2!sF1S1WO3i201cpB0120Q12!ua$!ug-3!ug+Q1=O3!th%2!uR+!s;&O2S1X!t\$D!tB'Q1L!w%,Y!w%4Q!v|$!vz:Q!zL%5Q!z0%Z!vY,S1[!tS'3!tS-[!tS'\!tS'f0!tA3WO3!u\HJ!u\7!s;$!w7&KO1S1]!vx&5!u[,^!v{3_!u^4!tm+!uo<Z!uU7Z!tL-!uR6!u`<g00H\!uS-f4O3S1`!}c$I>S1a!tl$0f3Q1`O3!v#&`O2S1bO2Q1P!tt$!sK'5!sm,6O3O!x03f1Q1@f6g00IaS1cQ1c!{g,8O3S1d!x<&e!x</fO2S1g!uQ,!su3Q1eO2S1h!sH?cQ1dQ1I!xo%iO2Q!wc+9f7O2f6O2S1j!vQ?!s40!t01!~5'6!}C$d!}{3!s=+!}n-!s:+!}a&kO2S1l!}d0k!}d9S1mQ!tx3O3f1!wH&6!wH,7O3O3S1ng00J>S1of6Q1fO2!wt'1!s6%3Q!vz%@f7Q!wY29O3!wV$!uG1!x]+1f8!sX3:!sX5!xr0f1!wi3@f:!sh0<O3S1p!sk$!x>5!sS'p!x9&!x4,=f;O2f:O2S1q!x4U!x/':!w\$p!z;/rO2S1s!sC0!x5-!s:+!x5&t!x00t!#6n:q!x,:1f9!vp3;!vp6S1uQ1of:Q!tl%v!wW,!s9$3Q1sO2S1wQ1@f;Q!#9\-=O3!x;/S1x!x>0<!sS0>!sS03S1y!x9'!w\1QQ1Q!|w%>!sf0@O3S1z!vN0!sG%z!vN+{!vN0{!#:>?Af?O2f>O2S1|!#6D2}!va-=!tS0?!u;3~Q1of>!w&$z!#3t$20O2S21!u},>Q20O!z,$!s0$2S22O2S2!s8$?!wd0A!wd&O2S24!vi0@!sN0B!sN'3S25!vd=g00J`S26Q1@fB!u=0DO3S27!vj$S28O2S29!vp%!sM$27!vp'2:!vp/2:!#3J92;!vs&EfCO2fBO2S2<!vs22=!vs-A!uE0C!uE->Q1ofBQ!tc%?!uw,!s9$3Q29O2S2@Q1@fC!uH0EO3!y1&S2A!vY0D!sN0F!sN'3S2B!vY=Q26f1!v1%F!sf0HO3S2C!v>+D!v>0D!v>;E!v>&IfGO2fFO2S2F!}k3S2G!v>+E!tB0G!u&-Hg00K@S2I!sP$0fG!#7G+!ti$J!#5x%1g00KgS2KfGO1Q2KQ2JO1S2LO3S2Mg00LES2N!s_%!sp%!sL%!sa$O1!s?$0g00Lj!s9%Q2Kf1!sI$f0O1!t2&0f1f0O3g00MG!s1$2O3i211ypB0121i221x!s1$2S2OfGQ!t[%g00MhS2P!s|&GO1O2Q2JQ2LQ!s;&LO2O<f@O4S2QQ!t|$NBS2RfH!sc$NeS2SQ1DQ2KfHO1O2S2TQ2R!u~,JO3S2UO1S2VQ!sP'Q2U!sQ%Wp-!uj%1g00OAS2Xg00OaS2Yg00PMS2Zg00Q9S2[!sI%QbS2\!s1%RKS2]g00RjS2^!st%_g00SIS2`!sH%T2!t%$9!#8=&2aQ!sc$Q2^O2S2bO3!vL$TSS2cO2g00U?S2dQ2YO1O3S2eg00U_S2f!s8$g00V?!s~%V]Q11f2O2f1g00W;S2g!wm$O4S2hg00WYS2i!s8$g00X7S2jg00X[S2k!s;'YFS2lg00YeS2mQ2mg00ZES2ng00ZeS2oQ!sQ&Q2lQ!sG$Q!sB$[IS2p!tR%\4S2q!uU$;O2S2rg00\WS2sg00]>S2t!u]$!sG%:!uv+ug00]aS2v!s>$!{%$O4g00^DS2wO7S2xg00^dS2yQ2mO1Q2j!tW7Q!tn9Q!ti$Q2rQ!tT$_FS2z!s7$!s+%uQ!tE&!#3`%{!s6'!#<|'2|O3O4Q!tX%}Q!tS&g00_i!t>7f4O6S2~O8S30O8g00`M!sM,nO2S31g00`of0f2!{1$4Q26O2!|9$4g00aaf0f2O2Q26O3dg00bM!t^$Df1O3O4S32i234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!|r$6i274__x2!s4$7i284__p!sB%8!{[+!#3f%0Q1Rf!wX'S3!#39%f1!#>m$f2!#:h$34!#;2/35f4pB1000S36!s/%pB1126!s+$7!s+$8f0!#6S?!v0&@fJ!#58/LO3S3!#9l$S38O2S39!#6W-39!#6W93:!#6W%MfKO2fJO2S3;!#6W2Q37fJf4f@O5i297__arith!va$9i2:5cstr0!s5$:i2;4cstr!s4$;S3<i2<2e4!s5$<i2=2e!#LU$=f0!y?$blS3=Q2HO1S3>Q2QQ2MQ!#4W$Q2TQ2VQ!#3v,Q2eQ!~9&Q2hQ!}g&!{Y]Q2{!z{'3?!z{'Q30O8Q31Q32!y[%!yO%!yF%!y>%!y6%!y-<cf!|A'Q!xT\g00cES3@O2S3AQ!x:$3:Q!w`5S3B!wc%8f@O5!wX%!wO%!wG%!s+$=i2>1n!t~$>f0O1i2?1bi2@1ri2A1en10212?12@01021112A1112>!sb$?!s+$@i2B2e!|#%Bf0O1Q3=Q2>O1S3CQ2?Q2@Q!#>r'2BQ2Gf1Q2H!x=&3<!tT%!sd/>Q1ofFQ1cQ2CQ1IO2S3DO2S3E!#?\+FQ3D!#C{$!s0$2S3FO2S3GQ1@fG!#A4/IO3!#PY&3H!#@H/H!sN0J!sN'3S3IQ3B!#>k'I!sM0K!sM-JQ1ofJQ!|`%K!t#,!s9$3!w_$S3LQ1@fK!}E0MO3!#@p&3M!ta0L!sN0N!sN'3S3N!y$;3A!#B$$!~'&f1!~&;O!~&&QfOO2fNO2S3P!yH5Q!un+M!tZ0O!tZ-RQ!#AV'O!#>V+PO3S3S!#AV&Q2KfO!#A'$3SO1S3TO3S3UQ!#AL>2OfO!s^+P!sk,O2Q3SQ3T!s;&3TO2O<fHO4S3VQ3UQ2RfPO1!#?s'fPO1O2S3W!#@E/RO3S3XO1S3Y!#@E+3X!sQ%Z!#3M}!#=Q$!#;u'!vb$!#3`'[!#3`lRf!t+'S3\!#3cW3A!#96%!#TV&UfSO2fRO2S3]!#8E3!y1+!xH$^fRf4fH!#3m6S3_!s/$<!#8&+Q3=Q3RO1S3`Q!x203WQ3YQ!wV~!#@M3I!wV0a!#88q!#30%b!wV[!#83$c!sB+!wN6!wA$8!wA9!#6Z$i2C2n!#@9$Cf0O1!#7z,0!#7z:!#7t03JO1S3dQ3KQ3LQ!#4c'3NQ3Qf1Q3R!x4&!xX&!#7t/`!}m$!uU+O2S3e!uh8!u]/!#4H3ei2D2n!#9[$D!u;;0!u;7!ui3!#:e=E2n0!sZ$E!sZK!#;~+!t0IF2e!wO%F!vy'1~O1S3f!#6Q+?!#4b+@O3S3g!#6Q-?!#6Q%gO1S3hO3S3i!#6QB?!s^+P!sk,O2Q3gQ3h!#6Q&hO2O<f8O4S3jQ3iQ2Rf@!#6Q-@!x#%k!#6Q/BO3S3lO1S3m!#6Q,l!sQ%n!}yYg00ceS3o!#6md!#KD,3pO6S3q!#6jq!#I2-rg00dIS3s!~D%!#CbZ3@Q29O2Q2:O2Q2;Q!#[,33tO3Q27fBf4f8!~P<F!zUSG2e!{_%G!zU+uO1Q1vQ1wQ!#bU+!#b1'!u%$2!#fp5!#`9'!#fp+!#a51!s41Q!#aC&~Q!z703kQ3mQ!y[0XQ2YQ2ZQ2[!s5$`!s+$aQ2_O3Q2bO3Q2cO2Q!#UF'!#9+M3pQ!#S$A!zN;}O6!sa,~O8S3u!ypY3rQ35Q!yU'!#Oo&!yZE!w>'BQ1cQ27!#kP;!sF+!w^+!yq5v!wa22=!z&M!yN&fQ21Q23Q!#e5'!#dn+4!#mg0!t<43t!xw$2>!#JQ5!|??f1O2Q2DO2Q2EQ!#a,2S3w!s|%HQ3EQ3GQ!#Iy'3I!}=B6O2S3x!#Mt;S3y!t$$3J!#;[5!#=f:x!t{$3O!#:~5S3z!#<7-!#AEh!#E5,!sH;?!z~2{!z~Z\!#5s%1Q34O3S3|!#Ws+}!#A0Ux!#E`'!#A$:4!#R28S3~!s/$!#EC/!#E;p!#DS-!vM[bQ!v5Z3@O2S40!#D?E!#UI=!t]$!#D9W!#D17!zx0!wF&!#D11!#Cy9!u?/!#Cy4!si$!#Csy!sT$!#Bc%!#\ID!#9r1!#hC$]!s%'^O1O1S4!s'$2O2S43!#:=,!sR$41O2S44O3!#:E_!#9{9xO6S45!~HO!sH:!#AW,uO8S46O8!{EZ3!#:i'Q3|!~x&2Q1Rf!#x,/!sK,!sH%3!#dN%4!#dN$47!sS8f6!#;c-S48!#;rJ!#878!|_%9!#87<4:!#cj+8f<f@O7!|f:F!zAV!#<#%C!#;<<!#M2$FQ1]!#:}3Q!#:}+!{$R!z]'43O3Q44!zU_2x!#AtY3?!#At,46O8S4;!z-]|!yd,!y%M!#AU&JQ1cQ3!#AU-!xu3Q3y!xuQ!xG&>!#?_<!#AH&!t;64:!#?CC]!{/,49!#?>:S4<!so%R!#T3&]!#p@%!sh3!#A#$4=!t]$!#719F!#<<J!#6,<42O1S4>O1O2S4?!#5}3>O2S4@!#5}w3[!#Hz-!#=pC!sH:!#6f,4;O8S4A!#5z[\!#5U21!#rz%!#[z$4B!#661T!#61847!s<54Q1Rf5!#6i>5!#6i%6!$7g4!#6f'!|T3!#6r,C!|oK!yz1!#6j$D!#@KC!|p&fDfHO9!|t;i2H2n!#s6$H!#@YOG!#@Y<!u+%3PQ!|F,!{RR!#6W'?O3Q4@!{/`[!#6WZa!#6W-!z`_4B!#6T,!xcK3!xc'!#3T%!xS_!ww/!#b#&3P!#4r'3P!t9'D!#ar@I2n4!sr$I!#D}OH!#=bOD!sTP!#>fP!#bpy!#;O05Q26Q!$HK7!s?$h!s?;!$H1&!$GyV!sg$lO2Q!$Fh7!#9o$Af!#]+&nO1!#:h&j!#:h+!sq'3@!u4:3@!u4:3@!u4b3@!u4D!wSZB!t|3!$SU,_!tkI1bQ!$Fl'2!#wu/4O3S4E!$L&2!sJ$4E!$CK/!s:+!#zO$4F!#\O'4Q11Q4F!$CM:!$R[24GO3eQ1Yg00dfS4Hf5Q1JQ1Kf3f2f0!#5x&!#5v+!$6B$Q!$68+fXS4I!#EY8!#g>?!#rF$DO2S4Jg00g<S4K!s<'KO2S4L!#gN%!snA4Lg00gcS4M!$4X,:!s%:;!$\Z2O1S4NO2S4O!t;&O7!#7::g00hJS4P!#jr%1KO2g00heS4QQ1KQ4NO2O2f!$/y$9O7O6Q1NQ4HQ1L!$^b$f3f2g00iAS4R!$aN%!w2+0O5S4S!w3CQ!w-W4JQ4KQ4J!vkIJQ4MQ!v'FQ!u~,DO2Q4QQ1D!uy2S4T!u|%!$\S$GQ1?!sV$MO3!$Z%&!v=$M!s?%f3f2Q!v8+!vT+Q4SO5Q!sq'!}?%EQ1Fg00jff5!$^m&!st%GO3ei2J2TK!~@$Ji2K<CEIL_RANGE_!#u\$Ki2L1o!sG$Li2M3rid!s3$Mi2N2pf!s2$Ni2O2st!s2$Oo").
Qed.

Lemma hdr_st_cell_read_other st pf rid o : ticks_ok st ->
  (rid <> fst pf \/ o < snd pf - 3 \/ snd pf <= o) ->
  cell_read (get_shadow (hdr_st st pf) rid) o = cell_read (get_shadow st rid) o.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros TK H. rewrite hdr_st_cell_read by exact TK.
  destruct (N.eqb_spec rid (fst pf)); cbn [andb]; [| reflexivity].
  destruct (Z.eqb_spec o (snd pf - 1)); [lia|]. destruct (Z.eqb_spec o (snd pf - 2)); [lia|]. destruct (Z.eqb_spec o (snd pf - 3)); [lia|].
  reflexivity.
Qed.

Lemma hdr_st_known_back st pf rid o v : ticks_ok st ->
  (forall k, 1 <= k <= 3 -> exists w, cell_read (get_shadow st (fst pf)) (snd pf - k) = Known w) ->
  cell_read (get_shadow (hdr_st st pf) rid) o = Known v -> exists w, cell_read (get_shadow st rid) o = Known w.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros TK HK H. rewrite hdr_st_cell_read in H by exact TK.
  destruct (N.eqb_spec rid (fst pf)); cbn [andb] in H; [| exists v; exact H].
  destruct (Z.eqb_spec o (snd pf - 1)); [subst; apply (HK 1); lia|].
  destruct (Z.eqb_spec o (snd pf - 2)); [subst; apply (HK 2); lia|].
  destruct (Z.eqb_spec o (snd pf - 3)); [subst; apply (HK 3); lia|].
  cbn [orb] in H. exists v; exact H.
Qed.

Lemma ZINV_hdr_st st pf Zs : ZINV st Zs -> ZINV (hdr_st st pf) Zs.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). apply ZINV_ext; reflexivity. Qed.

Lemma KINV_hdr_st st LB LB' c (pf : aptr) (blk : block) r :
  CINV st LB -> In blk LB -> KINV st LB' c ->
  (forall b', In b' LB' -> In b' LB /\ blk_slot b' <> blk_slot blk) ->
  fst pf = fst (blk_slot blk) -> (s_regions st) !! (fst pf) = Some r -> r_base r + snd pf = blk_addr blk -> snd pf mod 16 = 0 ->
  KINV (hdr_st st pf) LB' c.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros C Hin K HLB Hfst Hr Hpo PM.
  pose proof (ci_ticks _ _ C) as TK.
  pose proof (proj1 (List.Forall_forall _ _) (ci_bclr _ _ C) blk Hin) as BC.
  pose proof (bk_size _ _ (proj1 (List.Forall_forall _ _) (ci_blks _ _ C) blk Hin)) as SZ.
  destruct BC as [(r0 & Hr0 & Kr0 & A16 & AEND & AL & UNK) HD BB].
  rewrite <- Hfst, Hr in Hr0. assert (r0 = r) by congruence. subst r0.
  destruct (hdr_st_tables st pf) as (ER & EA & EG & ESL & ERS & EC & ET & EM & _).
  apply (KINV_shadow st (hdr_st st pf) LB' ER EA EG ESL EC EM (ticks_ok_hdr_st st pf TK)); [| exact K].
  intros rid o HP. apply hdr_st_cell_read_other; [exact TK|].
  destruct (N.eq_dec rid (fst pf)) as [->|NE]; [right| left; exact NE].
  pose proof (ki_gmetas _ _ _ K) as CG.
  destruct HP as [HP|[HP|HP]].
  - destruct HP as (b & gh & Hb & Fb & Ho).
    specialize (HD b gh Hb ltac:(rewrite Fb, Hfst; reflexivity)).
    rewrite (conc_region' st b r) in HD by (rewrite Fb; exact Hr). unfold IB in *. lia.
  - destruct HP as (b & g & i & HB & Fb & Hi & ->).
    pose proof (CG b g HB) as GO. destruct (go_region _ _ _ GO) as (rb & Hrb & _ & B0 & B16 & _). pose proof (go_stride _ _ _ GO) as [S16 SM].
    pose proof (go_mem _ _ _ GO) as MEM. unfold sstart_of. rewrite MEM. cbn [default id].
    assert (SIM : (get_stride (get_meta_rec st g) * i) mod 16 = 0).
    { unfold UNIT in SM. rewrite Z.mul_mod, SM, Z.mul_0_l by lia. reflexivity. }
    set (si := get_stride (get_meta_rec st g) * i) in *. clearbody si.
    unfold UNIT, IB in *. Z.div_mod_to_equations. lia.
  - destruct HP as (blk' & Hin' & Fb' & Ho). destruct (HLB blk' Hin') as [HinL NEs].
    specialize (BB blk' HinL NEs ltac:(rewrite Fb', Hfst; reflexivity)).
    pose proof (proj1 (List.Forall_forall _ _) (ci_bclr _ _ C) blk' HinL) as BC'.
    pose proof (bk_size _ _ (proj1 (List.Forall_forall _ _) (ci_blks _ _ C) blk' HinL)) as SZ'.
    destruct BC' as [(r1 & Hr1 & _ & A16' & _ & _ & _) _ _]. rewrite Fb', Hr in Hr1. assert (r1 = r) by congruence. subst r1.
    rewrite (conc_region' st (blk_slot blk') r) in Ho by (rewrite Fb'; exact Hr).
    unfold IB in *. lia.
Qed.

Lemma In_filter_iff {A} (P : A -> Prop) `{forall x, Decision (P x)} (l : list A) x :
  In x (filter P l) <-> In x l /\ P x.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  rewrite <- list_elem_of_In, list_elem_of_filter.
  pose proof (list_elem_of_In l x) as E. tauto.
Qed.

Lemma NoDup_list_filter {A} (P : A -> Prop) `{forall x, Decision (P x)} (l : list A) :
  List.NoDup l -> List.NoDup (filter P l).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  induction l as [|x l IH]; intros ND; [constructor|].
  rewrite filter_cons. inversion ND; subst. destruct (decide (P x)); [| apply IH; assumption].
  constructor; [| apply IH; assumption]. intros Hin. apply In_filter_iff in Hin. tauto.
Qed.

Lemma map_filter_slot (f : aptr -> bool) (LB : list block) :
  map blk_slot (filter (fun b => f (blk_slot b)) LB) = filter f (map blk_slot LB).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  induction LB as [|b LB IH]; [reflexivity|]. cbn [map]. rewrite !filter_cons.
  destruct (decide (f (blk_slot b))); cbn [map]; rewrite IH; reflexivity.
Qed.

Lemma KINV_filter_slot st LB c (f : aptr -> bool) : KINV st LB c -> KINV st (filter (fun b => f (blk_slot b)) LB) c.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros K. pose proof (ki_blks _ _ _ K) as BL. pose proof (ki_nodup _ _ _ K) as ND. destruct K; constructor; auto.
  - apply List.Forall_forall. intros blk Hin. apply In_filter_iff in Hin. destruct Hin as [Hin _].
    exact (proj1 (List.Forall_forall _ _) BL blk Hin).
  - rewrite map_filter_slot. apply NoDup_list_filter. exact ND.
Qed.

Lemma LPRE_intro st LB c g p i (blk : block) :
  ci_slots st -> hosts st p g -> (s_slots st) !! (blk_slot blk) = Some (g, i) ->
  ~ slot_free (get_meta_rec st g) i -> (s_groups st) !! (blk_slot blk) = None -> c <= m_sizeclass (get_meta_rec st g) ->
  LPRE st (filter (fun b => negb (aptr_eqb (blk_slot b) (blk_slot blk))) LB) c g p i.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros CS HB SL NF NG HC. destruct (CS _ _ _ SL) as (GM & E & I).
  constructor; auto.
  - rewrite <- E. exact NG.
  - apply List.Forall_forall. intros b' Hin. apply In_filter_iff in Hin. destruct Hin as [_ Hb'].
    rewrite <- E. intros EQ. rewrite EQ, aptr_eqb_refl in Hb'. exact Hb'.
Qed.

Section DROP.
Variables (st : mstate) (rid : N).
Let st' := drop_region rid st.
Hypothesis PTR : ptrs_in (fun x => x <> rid) st.
End DROP.

Lemma ci_mptrs_frame st st2 : ci_mptrs st -> amc (ctx st2) = amc (ctx st) -> s_areas st2 = s_areas st -> s_regions st2 = s_regions st ->
  ci_mptrs st2.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros (M1 & M2 & M3 & M4 & M5) EC EA ER.
  assert (NG : forall p, ng_ptr st p -> ng_ptr st2 p) by (intros [q|]; cbn; [rewrite ER|]; auto).
  unfold amc in EC. inversion EC.
  unfold ci_mptrs. rewrite H0, H1, H2, H3, EA. repeat split; auto. intros a ar Ha. apply NG. exact (M5 a ar Ha).
Qed.
End WithCeiling0.
