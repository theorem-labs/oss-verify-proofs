(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import RunCtx.  (* a worker (A1) tool *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import TgtO_zlib_uncompress3_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import
  WsegFast PropExec CatExec CatSim SeqExec StoreOk Frame StreamSim SymExec SymExec2 SymExec2Sound SymRun SymDrive
  RefMemcpyLib AgentLib.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import SymAux RefPrintfLib.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW Require U8Wseg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_U8PrintfBufBase () := KReplay.lz_vm "##K:C99OSSVerify6Proofs4zlibGzlib_uncompress3_fuzzer3libNubsan_agrees_alloc_forced_only4UnpW?U8PrintfBufBase>regs_ok_by_idx!tE~!tE05pf_srI47Corelib4Init9Datatypes3nat00C!sE15Peano2ltK!s]@2!sEA1!tC25Logic2eq00I45stdpp9bitvector;definitions2bv00!t&,7Numbers7BinNums1N!tH/!sD38positive!sKI3C8!wNt8PropExec4getr!vz,5Lists7ListDef3nth!tpG1!y@~!y@09allregs32K!weD1!we>Z!sD/!xh-4Tru!uEy8SymExec23SX26edenotI!t5~3SX24expr00K!t5~!t5,1!zdv7SeqExec9getr_zeroC!w|78eq_ind_rC!y'@7Z_to_bvC56Stdlib6ZArith6BinInt1Z6of_nat!t223Nat3sub!ye@2K!#3O:!yc~!yc%2evC:!#7O~!#7O,Entry7ev_junkC4!vf&9micromega;ZifyClasses;rew_iff_rev!#6e73and00I!#7~8e00!wn<2le!sB>t!tfB9and_morph!sOB5mkrelI!xe?!tr44Znat5Nat2Z6inj_!tx5!sH4!#:`<4list01I!tu5:ZM!u$,!s}$!xd$!vl4!sr30K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula05!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203K!uOA!smJ5!v]<8B!u'&C!yN@CZ!sT$Checker_sou!w:?bool!#A#-!sF81!t@A=!t@0C!z&<4find!}RB7!#3c%!~f<3add!~>Eapp!}V>8inj_succ!sJ>9is_nonneg!|i@2!zMF8!yzE!#FM<6option!t78!sk23!tZF3".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Existing Instance PropExec.fx0.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Import SX2. Import SX2S.

Abbreviation RSEGS := TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments.

(* [comment removed for export] *)
Definition PF_FR : Z := 1056.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Record pfH {RCa1 : RunCtx}  (mem : word -> option byte) (sp : word) (w can : Z) : Prop := PFH {
  Psp16  : bv_unsigned sp mod 16 = 0;
  PspLo  : 0x75420 <= bv_unsigned sp;
  PspHi  : bv_unsigned sp <= 0x7fffffffffff;
  Pstk   : stk_ok (run_segments RSEGS rc_inp rc_sp rc_mb) mem sp PF_FR;
  Pimg   : forall i, 0x10000 <= i < 0x23000 -> mem (Z_to_bv 64 i) = None;
  Pflags : rdn (run_segments RSEGS rc_inp rc_sp rc_mb) mem (Z_to_bv 64 0x240b8) 4 = Some (word_to_le_bytes 4 (Z_to_bv 64 5));
  Pwend  : rdn (run_segments RSEGS rc_inp rc_sp rc_mb) mem (Z_to_bv 64 0x240d8) 8 = Some (word_to_le_bytes 8 (Z_to_bv 64 0x94dd0));
  Pwpos  : rdn (run_segments RSEGS rc_inp rc_sp rc_mb) mem (Z_to_bv 64 0x240e0) 8 = Some (word_to_le_bytes 8 (Z_to_bv 64 w));
  Pw     : 0x949d0 <= w <= 0x94dce;
  Pbsz   : rdn (run_segments RSEGS rc_inp rc_sp rc_mb) mem (Z_to_bv 64 0x24118) 8 = Some (word_to_le_bytes 8 (Z_to_bv 64 1024));
  Plock  : rdn (run_segments RSEGS rc_inp rc_sp rc_mb) mem (Z_to_bv 64 0x24144) 4 = Some (word_to_le_bytes 4 (Z_to_bv 64 4294967295));
  Plbf   : rdn (run_segments RSEGS rc_inp rc_sp rc_mb) mem (Z_to_bv 64 0x24148) 4 = Some (word_to_le_bytes 4 (Z_to_bv 64 4294967295));
  Pcan   : rdn (run_segments RSEGS rc_inp rc_sp rc_mb) mem (Z_to_bv 64 0x94568) 8 = Some (word_to_le_bytes 8 (Z_to_bv 64 can));
  Pcan64 : 0 <= can < 2 ^ 64 }.
Arguments PFH {RCa1}.  (* a worker (A1) tool *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition pf_vals (regs : bvmap 5 word) (sp : word) (w can : Z) : list word :=
  [sp; Z_to_bv 64 w; Z_to_bv 64 can] ++ junk_vals regs.

Definition pfE (regs : bvmap 5 word) (sp : word) (w can : Z) : env :=
  Env (vals_ev (pf_vals regs sp w can)) (blobs_ev []).

Definition pf_sr : list expr :=
  Eval cbv in (map (fun i => match i with
                          | 0 => ELit 0 | 1 => ELit 0x14c78 | 2 => EVar 0 | 11 => ELit 0
                          | _ => EVar (3 + i) end)%nat (seq 0 32)).

Definition pf_kn : list kentry :=
  [KAlign (EVar 0) 16; KRange (EVar 0) 0x75420 0x7fffffffffff;
   KWr (SA (EVar 0) (-1056)) 1056;
   KImg 0x10000 0x23000;
   KWord (SA (ELit 0) 0x240b8) 4 (ELit 5);
   KWord (SA (ELit 0) 0x240d8) 8 (ELit 0x94dd0);
   KWord (SA (ELit 0) 0x240e0) 8 (EVar 1);
   KRange (EVar 1) 0x949d0 0x94dce;
   KWord (SA (ELit 0) 0x24118) 8 (ELit 1024);
   KWord (SA (ELit 0) 0x24144) 4 (ELit 4294967295);
   KWord (SA (ELit 0) 0x24148) 4 (ELit 4294967295);
   KWord (SA (ELit 0) 0x94568) 8 (EVar 2);
   KWr (SA (ELit 0) 0x23000) 0x72000;
   KWr (SA (EVar 1) 0) 2].

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition allregs32 : list reg :=
  [0; 1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.

Lemma nth_allregs32 : forall n, (n < 32)%nat -> nth n allregs32 0%bv = Z_to_bv 5 (Z.of_nat n).
Proof.
  intros n Hn.
  destruct n as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|n]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]; [ .. | lia]; apply bv_eq; reflexivity.
Qed.

Lemma regs_ok_by_idx : forall E sr R,
  (forall i, (i < 32)%nat -> getr R (nth i allregs32 0%bv) = edenot E (nth i sr (ELit 0))) ->
  regs_ok E sr R.
Proof.
  intros E sr R H r. unfold sr_get. destruct (bv_eqb r 0) eqn:Hr0.
  - assert (r = 0%bv) by (apply bv_eq; unfold bv_eqb in Hr0; lia). subst r. cbn [edenot].
    reflexivity.
  - pose proof (H (ridx r) (ridx_range r)) as Hx. rewrite nth_allregs32 in Hx by apply ridx_range.
    rewrite ridx_roundtrip in Hx. exact Hx.
Qed.

Section Entry.
Context {RCa1 : RunCtx}.  (* a worker (A1) tool *)
  Variables (regs : bvmap 5 word) (mem : word -> option byte) (sp : word) (w can : Z).
  Hypothesis PH : pfH mem sp w can.
  Hypothesis R1 : getr regs 1 = Z_to_bv 64 0x14c78.
  Hypothesis R2 : getr regs 2 = sp.
  Hypothesis R11 : getr regs 11 = Z_to_bv 64 0.

  Let E := pfE regs sp w can.

  Lemma ev_junk : forall i, (3 <= i < 35)%nat -> ev E i = getr regs (Z_to_bv 5 (Z.of_nat (i - 3))).
  Proof.
    intros i Hi. unfold E, pfE, pf_vals. cbn [ev]. unfold vals_ev.
    replace i with (length [sp; Z_to_bv 64 w; Z_to_bv 64 can] + (i - 3))%nat at 1 by (cbn; lia).
    rewrite app_nth2_plus. unfold junk_vals.
    rewrite (nth_map_seq (fun i => getr regs (Z_to_bv 5 (Z.of_nat i)))) by lia. reflexivity.
  Qed.

  Lemma ev0 : ev E 0 = sp. Proof. reflexivity. Qed.
  Lemma ev1 : ev E 1 = Z_to_bv 64 w. Proof. reflexivity. Qed.
  Lemma ev2 : ev E 2 = Z_to_bv 64 can. Proof. reflexivity. Qed.

  Lemma pf_regs_ok : regs_ok E pf_sr regs.
  Proof.
    ltac2:(KReplay.run1z (kr_t_U8PrintfBufBase ()) [] "#&FGp%1p%2p%3p%4p%5p%6p'2g0000p,1Eg001gS10p,4regsg003US11g0044S12f0g004LS13Q!s%~3g004kS14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<O1S1=O1S1>O1S1?O1S1@O1S1AO1S1BO1S1CO1S1DO1S1EO1S1FO1S1GO1S1HO1S1IO1S1JO1S1KO1S1LO1S1MO1S1NO1S1OO1S1PO1S1QO1S1RO1S1SO2S1TQ11Q1Tg005JS1Ug005dS1Vg006GS1Wg006eS1XQ!s%1g007JS1Y!uU%ZO1S1[O1S1\O1S1]O1!s>%^g007oS1_!wR,9PS1`Q1VQ!t%$9lS1a!sx$!sp&bO1S1cO1S1df1g00:QS1eg00<CS1fQ1cg00<fS1gg00=DS1hO3S1iO4O2g00=`S1jp,1EQ1`g00?GS1kf1Q10g00@nS1lQ1gO1O4O2O3i202HipB1120f1Q12Q14Q1S!sn$BU!t}&O1Q1UQ1^Q!u7+Q1`Q1d!sR$eQ!tG%Q!tB+Q1k!s@$0Q!t90epB0120!w,$!t8%3f0O1!t<$!t-;3f1O1!t2<!sD&!t62!uC&0!t1%Q14!t2&p,2R!u?<!sN'!t8;!sE&!uIE!uL&O1S1m!uQA!u6&O1S1n!tG<n!uUA5!uP+!t6<5!t&<5!uFImO1S1o!uBCnO1S1p!t:<p!u>A6!z2'D:S1q!t20g00DXS1r!{[%E>S1sg00E^S1tQ19Q16O2O1O2O2S1u!s_$!tq3!|=&F5S1vQ1a!|q+wQ1hO3O2f0O3i211b!us$1g00FSS1x!sl$u!tc$FmS1y!uD%9!s7$HPS1zQ19g00JFS1{g00K1S1|g00KLS1}!uG$9O2S1~!uU$9!#5h,SO1S20O1S21O1S22O2S23O2Q!sd%fS24Q1wQ1v!~l$!t|+25O1S26O2S27g00LBS28Q26Q!uI&aQ1[O1S29!sS%:O2S2;O2S2<g00L^S2=Q1~Q23Q27Q2;g00MGS2>Q11g00MlS2?Q1}Q1sQ24g00NJS2@!u9$wQ1xQ2?Q1wO2S2AQ19!tB$!s:$!t[%BO<Q!so$!sM$2!sj$8g00NlS2C!sV&2BQ22Q2:!s_'!tl$DO<O6g00ONS2Eg00OnS2FO1g00PZS2GQ!s3&Q:S2HQ2?!s3%XS2I!s3'R6S2Jg00RZS2K!s;'SES2Lg00SdS2MQ2Mg00TDS2Ng00TdS2OQ!sQ&Q2LQ!sG$Q!sB$UHS2PQ2?g00V3S2Q!uj,Rg00VVS2SQ!s<%!ul%TO4g00W=S2UO7Q!s}9Q!sx$Q2Tg00W]S2V!sh'!uu$WO4Q2UO7O7g00XD!sg,NO2S2Xg00Xff0f2Q1xg00YXS2Yg00Z8S2Z!}=%!s6%Xf0f2O2Q2ZO3dg00[D!u1$gf1O3O4S2[i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4Q2<f0i257__arith!s<$5!}g$6!~[;6!~S<6!#3gHoO1S2\!#3gBpO1S2]!t:;2]!#3g@7!t,&!#3b0Q1rQ1cQ1sQ1tQ1:!#3S-2^!#3S;!}'$ZO1!#3F,!#3A$Q!#3<$2^O2Q!#37&:O2Q1z!t'${Q1|Q!~{&!xs$_!ti$:Q!~c%`!~c$Q!~^,a!~^/aO1S2bO2S2cQ28Q2b!y_&dO2S2eQ2=Q2_Q2`Q2cQ2d!}I-!~5&Q!~0+2A!tA$b!}D'!sz$f!}}7Q2C!sQ&2f!}x&!}m%Q2E!}V$Q!}^&Q!}Y&Q!}T&Q2J!{x9!|7@RQ!|t,!tc$g!|2&!s^BgQ2VQ!|_-Q2XQ2[!{W%!{K%!{B'ef0!{7G7!{7<7!{7H2\O1S2h!{7B2]O1S2i!{7<i!{7A8!{7F;!{70j!{7Ab!{7>j!{7-;!{7&;!{71;O2S2k!ti$;!{7&l!{73[O1S2mO2S2n!yu$m!{&&oO2S2p!{&$kQ2lQ2nQ2o!{&C;Q2m!{&'!sz$q!{&<!sQ$2q!{&~!{&7!tc$r!{&Ir!{&Lp!{&I8!{&<8!{&IhO1S2s!{&CiO1S2t!{&<t!{&A9!{&F<!{&0!#Ch<Q26!z}<u!z}-<!z}&<!z}1<O2S2v!td$<!z}&w!#765ZO1S2xO1S2yO2S2z!yx$y!{,&{O2S2|!{,$vQ2wQ2zQ2{!{,C<Q2y!{,'!sz$}!{,<!sQ$2}!{,~!{,7!tc$~!{,I~!{,L|!{,I9!{,<9!{,IsO1S30!{,CtO1S3!#Od;3!#PrA:!{,F=!{,/32!{,>b!{,;32!{,-=!{,&=!{,1=O2S33!td$=!{,%34!{,3XQ1bO1S35O1S36O2S37Q28Q36!{,%38O2S39Q2=Q33Q34Q37Q38!{,C=Q3!#J7&!sz%:!{,<!sQ$3:!{,~!{,6!tc%;!{,H3;!{,K39!{,I:!{,<:!{,H30O1S3<!{,B31O1S3=!{,<=!{,A;!{,F>!{,0>!{,>m!{,<>!{,->!{,&>!{,1>O2S3!yM%>!{,&@!#745!{,$AO1S3BO2S3C!{,$B!{,&DO2S3E!{,$?Q3@Q3CQ3D!{,C>Q3B!{,'!sz$F!{,<!sQ$3F!{,~!{,7!tc$G!{,IG!{,LE!{,I;!{,<;!{,I<O1S3H!{,C=O1S3I!{,<I!{,A<!{,F?!{,0J!{,>y!{,<J!{,-?!{,&?!{,1?O2S3K!td$?!{,&L!#74425O1S3MO1S3NO2S3O!{,$N!{,&PO2S3Q!{,$KQ3LQ3OQ3P!{,C?Q3N!{,'!sz$R!{,<!sQ$3R!{,~!{,7!tc$S!{,IS!{,LQ!{,I<!{,<<!{,IHO1S3T!{,CIO1S3U!{,<U!{,A=!{,F@!{,0V!{,=3!#GB;3V!{,-@!{,&@!{,1@O2S3W!td$@!{,&X!#744!{,%YO1S3ZO2S3[!{,$Z!{,&\O2S3]!{,$WQ3XQ3[Q3\!{,C@Q3Z!{,'!sz$^!{,<!sQ$3^!{,~!{,7!tc$_!{,I_!{,L]!{,I!#>#;1=!{,ITO1S3`!{,CUO1S3a!{,<a!{,A>!t,$p,3R1!#q2;>!u?<>!u?I`O1S3b!u?CaO1S3c!u?<c!u?A?!}FFB!}F0d!}F>N!}F<d!}F-B!}F&B!}F1BO2S3e!td$B!}F&f!}F6!uf$gO1S3hO2S3i!}F$h!}F&jO2S3k!}F$eQ3fQ3iQ3j!}FCBQ3h!}F'!sz$l!}F<!sQ$3l!}F~!}F7!tc$m!}FIm!}FLk!}FI?!{,<?!{,IbO1S3n!{,CcO1S3o!{,<o!{,A@!{,FC!{,0p!{,>Z!{,<p!{,-C!{,&C!{,1CO2S3q!td$C!{,&r!{,3\O1S3sO2S3t!z}$s!z}&uO2S3v!z}$qQ3rQ3tQ3u!z}CCQ3s!z}'!sz$w!z}<!sQ$3w!z}~!z}7!tc$x!z}Ix!z}Lv!z}I@!z}<@!z}InO1S3y!z}CoO1S3z!z}<z!z}AA!z}FD!z}0{!z}=!#HM%aO1S3|!#it<3{!{2-D!{2&D!{21DO2S3}!tq$D!{2&~!{2229O1S40O2S41Q28Q40!{2%42O2S43!{2$}Q3~Q41Q42!{2CDQ40!{2&!sz%4!{2<!sQ$44!{2~!{26!tc%5!{2H45!{2K43!{2IA!{2<A!{2IyO1S46!{2CzO1S4!#s4;47!{2AB!{2FE!{2/48!#71=h!z};48!z}-E!z}&E!z}1EO2S49!td$E!z}%4:O!#Q_4xO1O1S4;O2S4<!{&$;!{&&=O2S4>Q2=Q49Q4:Q4<Q4=!{&CEQ4;!{&'!sz$?!{&<!sQ$4?!{&~!{&7!tc$@!{&I@!{&L>!{&IB!{&<B!{&H46O1S4A!{&B47O1S4!t:<4B!{&AC!{&FF!{&0C!{&>s!{&<C!{&-F!{&&F!{&1FO2S4D!td$F!{&&EO!#G<4!{&&!sT$G!{&$F!{&&HO2S4I!{&$DQ4EQ4GQ4H!{&CFQ4F!{&'!sz$J!{&<!sQ$4J!{&~!{&7!tc$K!{&IK!{&LI!{&IC!{&<C!{&IAO1S4L!{&CBO1S4M!{&<M!{&AD!{&FG!{&0N!{&=40!{&<N!{&-G!{&&G!{&1GO2S4O!td$G!{&&P!#7-435!{&%QO2S4R!{&$Q!{&&SO2S4T!{&$OQ4PQ4RQ4S!{&CGQ4Q!{&'!sz$U!{&<!sQ$4U!{&~!{&7!tc$V!{&IV!{&LT!{&ID!{&<D!{&ILO1S4W!{&CMO1S4X!{&<X!{&AE!{&FH!{&0Y!{&>;!{&<Y!{&-H!{&&H!{&1HO2S4Z!td$H!{&&[!#7-4!{&'\O2S4]!{&$\!{&&^O2S4_!{&$ZQ4[Q4]Q4^!{&CHQ4\!{&'!sz$`!{&<!sQ$4`!{&~!{&7!tc$a!{&Ia!{&L_!{&IE!{&<E!{&IWO1S4!#_HB4XO1S4!#_H;4!#_HAF!{&FI!{&0!#_H=4F!{&<!#_H-I!{&&I!{&1IO2S4!#_H$I!{&&f!#7-5A!{&%gO2S4h!{&$g!{&&iO2S4j!{&$eQ4fQ4hQ4i!{&CIQ4g!{&'!sz$k!{&<!sQ$4k!{&~!{&7!tc$l!{&Il!{&Lj!{&IF!{&<F!{&IbO1S4!$YJB4cO1S4!$YF;4!$YFAG!{&FJ!{&0o!{&>Q!{&<o!{&-J!{&&J!{&1JO2S4p!td$J!{&&q!#7-5!{&&rO2S4!yu$4r!{&&tO2S4u!{&$pQ4qQ4sQ4t!{&CJQ4r!{&'!sz$v!{&<!sQ$4v!{&~!{&7!tc$w!{&Iw!{&Lu!{&IG!{&<G!{&ImO1S4x!{&CnO1S4y!{&<y!{&AH!{&FK!{&0z!{&>\!{&<z!{&-K!{&&K!{&1KO2S4{!td$K!{&&|!#7-5M!{&%}O2S4~!{&$}!{&%50O2S51!{&${Q4|Q4~Q50!{&CKQ4}!{&'}O2S52!{&<!sQ$52!{&~!{&7!tc$3!{&H53!{&K51!{&IH!{&<H!{&IxO1S54!{&CyO1S5!$hJ;55!{&AI!{&FL!{&/56!{&>g!{&;56!{&-L!{&&L!{&1LO2S57!td$L!{&%58!#7-5!{&%59O2S5:Q28Q59!{&&;O2S5<Q2=Q57Q58Q5:Q5;!{&CLQ59!{&&!sz%=!{&<!sQ$5=!{&~!{&6!tc%>!{&I>!{&L<!{&I!$8k;1I!{&H54O1S5?!{&B55O1S5!#pf;5@!{&AJ!{&FM!{&0A!{&>r!{&<A!{&-M!{&&M!{&1MO2S5B!td$M!{&&C!#7-5!$bI$5DO2S5E!{&$D!{&&FO2S5G!{&$BQ5CQ5EQ5F!{&CMQ5D!{&'!sz$H!{&<!sQ$5H!{&~!{&7!tc$I!{&II!{&LG!{&IJ!{&<J!{&I?O1S5J!{&C@O1S5K!{&<K!{&AK!{&FN!{&0L!{&>}!{&<L!{&-N!{&&N!{&1NO2S5M!td$N!{&&N!#7-5!{&&OO2S5P!{&$O!{&&QO2S5R!{&$MQ5NQ5PQ5Q!{&CNQ5O!{&'!sz$S!{&<!sQ$5S!{&~!{&7!tc$T!{&IT!{&LR!{&I!yn<1K!{&IJO1S5U!{&CKO1S5V!{&<V!{&AL!{&FO!{&0W!{&=59!{&<W!{&-O!{&&O!{&1!ws$X!td$O!{&&Y!#7-5|!{&%ZO2S5[!{&$!$A}%5\O2S5]!{&$XQ5YQ5[Q5!$A}COQ5!$A}&!sz%!$A}<!sQ$5!$A}~!$A}5!tc%!$A}H5!$A}K5!$A}IL!{&<L!{&IUO1S5!$A}B5VO1S5!$A};5!$A}AM!{&FP!{&0b!{&>D!{&<b!{&-P!{&&P!{&1PO2S5c!td$P!{&&d!#7-5!{&&eO2S5f!{&$e!{&&gO2S5h!{&$cQ5dQ5fQ5g!{&CPQ5e!{&'!sz$i!{&<!sQ$5i!{&~!{&7!tc$j!{&Ij!{&Lh!{&I!#v:;1M!{&I`O1S5k!{&CaO1S5l!{&<l!{&AN!{&FQ!{&0m!{&>O!{&<m!{&-Q!{&&Q!{&1QO2S5n!td$Q!{&&o!#7-5g!{&%pO2S5q!{&$p!{&&rO2S5s!{&$nQ5oQ5qQ5r!{&CQQ5p!{&'!sz$t!{&<!sQ$5t!{&~!{&7!tc$u!{&Iu!{&Ls!{&IN!{&<N!{&IkO1S5v!{&ClO1S5w!{&<w!{&AO!{&FR!{&0x!{&>!$Ge;5x!{&-R!{&&R!{&1RO2S5y!td$R!{&&z!#7-5!{&&{O2S5|!{&${!{&&}O2S5~!{&$yQ5zQ5|Q5}!{&CRQ5{!{&'{O2S60!{&<!sQ$60!{&~!{&7!tc$1!{&H61!{&L~!{&IO!{&<O!{&IvO1S62!{&CwO1S63!t:;63!{&AP!{&FS!{&/64!{&>e!{&;64!{&-S!{&&S!{&1SO2S65!td$S!{&%66!{&3]O1S67O2S68Q28Q67!z}%69O2S6:Q2=Q65Q66Q68Q69!z}CSQ67!z}&!sz%;!z}<!sQ$6;!z}~!z}6!tc%<!z}I<!z}K6:!z}IP!z}<P!z}H62O1S6=!z}B63O1S6!$a';6>!z}AQ!z}E20!z}0?!z}>p!z}<?!z},20!z}%20!z}020O2S6@Q12Q20!z}&A!#7%41\O1O1S6BO2S6C!{&$!$zB%6DO2S6E!{&$@Q6AQ6CQ6!$zBB20Q6!$zB&!sz%!$zB;!sQ%6!$zB~!$zB5!tc%!$zBH6!$zBK6!$zBIQ!{&<Q!{&I=O1S6!$zBB6>O1S6!#hU;6!$zBAR!{&F1!{&0!$zB=5{!{&<!$zB,21!{&&1!{&11O2S6K!{&$1!{&&!$zB6!%Uo$6MO2S6N!{&$M!{&&OO2S6P!{&$KQ6LQ6NQ6O!{&C1Q6M!{&'!sz$Q!{&<!sQ$6Q!{&~!{&7!tc$R!{&IR!{&LP!{&IR!{&<R!{&@!{#%H!%c6%g00[c!s;'IO1S6S!z5%28g00\JS6TQ!s%~TQ1s!%e6$v!%Q;$2!s0~!s0~!s0~!s0I!#>R$U!|,96S!zA$Tf0!sX,i261x!y,$6S6VQ!s%~V!xR&O1S6WO1S6XO1S6YO1S6ZO1S6[O1S6\O1S6]O1S6^O1S6_O1S6`O1S6aO1S6bO1S6cO1S6dO1S6eO1S6fO1S6gO1S6hO1S6iO1S6jO1S6kO1S6lO1S6mO1S6nO1S6oO1S6pO1S6qO1S6rO1S6sO1S6tO1S6uO1g00\gS6v!#85%2?!vb$3Q1sQ1sQ6Vg00]LS6wQ6IQ6uQ!sO=Q6wQ6>Q6t!sJC3Q6s!sJB5wQ6r!sJClQ6q!sJCaQ6p!sJCVQ6o!sJCKQ6n!sJC@Q6m!sJC5Q6l!sJB4yQ6k!sJCnQ6j!sJCcQ6i!sJCXQ6h!sJCMQ6g!sJCBQ6f!sJC7Q6e!sJB3zQ6d!sJCoQ6c!sJCcQ6b!sJCaQ6a!sJCUQ6`!sJCIQ6_!sJC=Q6^!sJC1Q6]!sJB2tQ6\!sJCiQ6[!sJC]Q6Z!sJB1pQ6Y!sJCnQ6X!sJC!%y>$6W!sNAf1!#;X'x!sD$!#69$2O<!s$a!#Qa'O<f0O4Q6Ug00^0f2O1Q24Q1gQ1sf2O1O2p-0!th$!#As0g00^UQ2?f1O2!#Aw&g00_3S6x!#A|UQ!uR$gO2Q2Sg00_W!s6$YO2S6y!#AY%g00`:S6zQ2MO1Q!t4Vg00`\S6{Q2?Q!s+~!s+~!s+$y!vL'!#=P&S6|O3Q!s'~!s'c2VQ!#WD+!x/&g00a?!wr7f3O6O8O8!#G6:i274__x1pB0127i284__p!s4%8!zi'4Q1gf0O2Q28Q!#EYU!s%Of!#F%~!#F%~!#F%~!#F%Tf3pB1000!s++127!s+$8f0!#SW<!s%~3f4O1!s$aS6}!#UA;}!#NQ3Q1sf4O1f1f2O4!#OV$i294cstr!s4$9i2:3Hi!#Oq$:!#N~$i2;1i!s1$;f0O1i2<1nn0112<0102011112<!sF$<f0O1!sA~!sA~!sA~!sA~!sA~!sA~!sA~!sA~!sA~!sA'f0O!#9Z$0!s+$;O4o").
Qed.

  Lemma wseg_data : wseg_ok (run_segments RSEGS rc_inp rc_sp rc_mb) (Z_to_bv 64 0x23000) 466944 = true.
  Proof.  (* [comment removed for export] *)
    exact U8Wseg.data_window_wseg.
  Qed.

  Lemma data_store_ok : forall m a n,
    0x23000 <= a -> a + Z.of_nat n <= 0x95000 -> store_ok (run_segments RSEGS rc_inp rc_sp rc_mb) m (Z_to_bv 64 a) n = true.
  Proof.
    intros m a n Ha Hn.
    eapply (store_ok_window (run_segments RSEGS rc_inp rc_sp rc_mb) m (Z_to_bv 64 0x23000) (Z_to_bv 64 a) 466944 n 0x23000 0x95000);
      [ apply u64_lit; lia | vm_cast_no_check (@eq_refl Z 0x95000%Z) | cbn; lia | apply wseg_data
      | rewrite u64_lit by lia; lia | rewrite u64_lit by lia; lia ].
  Qed.

  Lemma pf_know_ok : know_ok (run_segments RSEGS rc_inp rc_sp rc_mb) E mem pf_kn.
  Proof.
    destruct PH. pose proof (u64_range sp) as Hsp.
    assert (Z0 : bv_unsigned (Z_to_bv 64 0) = 0) by reflexivity.
    unfold pf_kn. repeat (apply Forall_cons); [ .. | apply Forall_nil ].
    - apply kalign_intro; [lia|]. cbn [edenot]. rewrite ev0. assumption.
    - apply krange_intro. cbn [edenot]. rewrite ev0. lia.
    - apply (kwr_of_stk_ok (run_segments RSEGS rc_inp rc_sp rc_mb) E mem (EVar 0) sp 1056); [apply ev0 | exact Pstk0 | unfold PF_FR; lia].
    - apply kimg_intro; [lia | lia | exact Pimg0].
    - eapply (kword_intro (run_segments RSEGS rc_inp rc_sp rc_mb) E mem (ELit 0) (Z_to_bv 64 0)); [reflexivity | reflexivity | lia | lia | rewrite Z0; lia | rewrite Z0; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | rewrite Z0; exact Pflags0].
    - eapply (kword_intro (run_segments RSEGS rc_inp rc_sp rc_mb) E mem (ELit 0) (Z_to_bv 64 0)); [reflexivity | reflexivity | lia | lia | rewrite Z0; lia | rewrite Z0; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | rewrite Z0; exact Pwend0].
    - eapply (kword_intro (run_segments RSEGS rc_inp rc_sp rc_mb) E mem (ELit 0) (Z_to_bv 64 0)); [reflexivity | apply ev1 | lia | lia | rewrite Z0; lia | rewrite Z0; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | rewrite Z0; exact Pwpos0].
    - apply krange_intro. cbn [edenot]. rewrite ev1, u64_lit by lia. lia.
    - eapply (kword_intro (run_segments RSEGS rc_inp rc_sp rc_mb) E mem (ELit 0) (Z_to_bv 64 0)); [reflexivity | reflexivity | lia | lia | rewrite Z0; lia | rewrite Z0; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | rewrite Z0; exact Pbsz0].
    - eapply (kword_intro (run_segments RSEGS rc_inp rc_sp rc_mb) E mem (ELit 0) (Z_to_bv 64 0)); [reflexivity | reflexivity | lia | lia | rewrite Z0; lia | rewrite Z0; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | rewrite Z0; exact Plock0].
    - eapply (kword_intro (run_segments RSEGS rc_inp rc_sp rc_mb) E mem (ELit 0) (Z_to_bv 64 0)); [reflexivity | reflexivity | lia | lia | rewrite Z0; lia | rewrite Z0; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | rewrite Z0; exact Plbf0].
    - eapply (kword_intro (run_segments RSEGS rc_inp rc_sp rc_mb) E mem (ELit 0) (Z_to_bv 64 0)); [reflexivity | apply ev2 | lia | lia | rewrite Z0; lia | rewrite Z0; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | rewrite Z0; exact Pcan0].
    - cbn [kentry_ok]. unfold flat, estart. cbn [a_base a_off edenot]. rewrite u64_lit by lia.
      split; [lia|]. intros d m Hd Hm. apply data_store_ok; lia.
    - cbn [kentry_ok]. unfold flat, estart. cbn [a_base a_off edenot]. rewrite ev1, u64_lit by lia.
      split; [lia|]. intros d m Hd Hm. apply data_store_ok; lia.
  Qed.
End Entry.
