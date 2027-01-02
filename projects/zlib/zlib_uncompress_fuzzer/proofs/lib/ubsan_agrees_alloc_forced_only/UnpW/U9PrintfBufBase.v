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
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import RunCtx. (* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import TgtO_zlib_uncompress_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import
  WsegFast PropExec CatExec CatSim SeqExec StoreOk Frame StreamSim SymExec SymExec2 SymExec2Sound SymRun SymDrive
  RefMemcpyLib AgentLib.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import LiaFast.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import SymAux RefPrintfLib.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW Require U9Wseg.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_U9PrintfBufBase () := KReplay.lz_vm "##KLC99OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libNubsan_agrees_alloc_forced_only4UnpW?U9PrintfBufBase>regs_ok_by_idx!tD~!tD/5pf_srI47Corelib4Init9Datatypes3nat00C!sE15Peano2ltK!s]@2!sEA1!tC25Logic2eq00I45stdpp9bitvector;definitions2bv00!t&,7Numbers7BinNums1N!tH/!sD38positive!sKI3C8!wMs8PropExec4getr!vy,5Lists7ListDef3nth!toG1!y>~!y>/9allregs32K!wcD1!wc>Z!sD/!xf-4Tru!uDx8SymExec23SX26edenotI!t4~SX24expr00K!t4~!t4+1!z_u7SeqExec9getr_zeroC!wx78eq_ind_rC!y#@7Z_to_bvC56Stdlib6ZArith6BinInt1Z6of_nat!t223Nat3sub!ya@2K!#3I:!y_~!y_$2evC:!#7G~!#7G+Entry7ev_junkI!|J=0C4!w$&9micromega;ZifyClasses;rew_iff_rev!sm83and00!sA3!#8:%e00!x0<2le!sB>t!tfB9and_morph!sOB5mkrelI!y#?!tr44Znat5Nat2Z6inj_!tx5!sH4!#:t<4list01I!tu5:ZM!u$,!s}$!y#$!vl4!sr30K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula05!sh6=Ring!t}+7!sQ'!yU7!su%5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203K!uOA!smJ5!v]<8B!u'&C!yN@CZ!sT$Checker_sou!w:?bool!#A;-!sF81!t@A=!t@0C!z&<4find!}RB7!#3c%!~f<3add!~>Eapp!}V>8inj_succ!sJ>9is_nonneg!|i@2!zMF8!yzE!#Fa<6option!t78!sk23!tZF3".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Existing Instance PropExec.fx0.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Import SX2. Import SX2S.

Abbreviation RSEGS := TgtO_zlib_uncompress_fuzzer_ubsan.M.loaded_segments.

(* [comment removed for export] *)
Definition PF_FR : Z := 1056.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Record pfH {RCa1 : RunCtx}  (mem : word -> option byte) (sp : word) (w can : Z) : Prop := PFH {
  Psp16  : bv_unsigned sp mod 16 = 0;
  PspLo  : 0x75430 <= bv_unsigned sp;
  PspHi  : bv_unsigned sp <= 0x7fffffffffff;
  Pstk   : stk_ok (run_segments RSEGS rc_inp rc_sp rc_mb) mem sp PF_FR;
  Pimg   : forall i, 0x10000 <= i < 0x23000 -> mem (Z_to_bv 64 i) = None;
  Pflags : rdn (run_segments RSEGS rc_inp rc_sp rc_mb) mem (Z_to_bv 64 0x24000) 4 = Some (word_to_le_bytes 4 (Z_to_bv 64 5));
  Pwend  : rdn (run_segments RSEGS rc_inp rc_sp rc_mb) mem (Z_to_bv 64 0x24020) 8 = Some (word_to_le_bytes 8 (Z_to_bv 64 0x94d20));
  Pwpos  : rdn (run_segments RSEGS rc_inp rc_sp rc_mb) mem (Z_to_bv 64 0x24028) 8 = Some (word_to_le_bytes 8 (Z_to_bv 64 w));
  Pw     : 0x94920 <= w <= 0x94d1e;
  Pbsz   : rdn (run_segments RSEGS rc_inp rc_sp rc_mb) mem (Z_to_bv 64 0x24060) 8 = Some (word_to_le_bytes 8 (Z_to_bv 64 1024));
  Plock  : rdn (run_segments RSEGS rc_inp rc_sp rc_mb) mem (Z_to_bv 64 0x2408c) 4 = Some (word_to_le_bytes 4 (Z_to_bv 64 4294967295));
  Plbf   : rdn (run_segments RSEGS rc_inp rc_sp rc_mb) mem (Z_to_bv 64 0x24090) 4 = Some (word_to_le_bytes 4 (Z_to_bv 64 4294967295));
  Pcan   : rdn (run_segments RSEGS rc_inp rc_sp rc_mb) mem (Z_to_bv 64 0x944b8) 8 = Some (word_to_le_bytes 8 (Z_to_bv 64 can));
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
                          | 0 => ELit 0 | 1 => ELit 0x14c6c | 2 => EVar 0 | 11 => ELit 0
                          | _ => EVar (3 + i) end)%nat (seq 0 32)).

Definition pf_kn : list kentry :=
  [KAlign (EVar 0) 16; KRange (EVar 0) 0x75430 0x7fffffffffff;
   KWr (SA (EVar 0) (-1056)) 1056;
   KImg 0x10000 0x23000;
   KWord (SA (ELit 0) 0x24000) 4 (ELit 5);
   KWord (SA (ELit 0) 0x24020) 8 (ELit 0x94d20);
   KWord (SA (ELit 0) 0x24028) 8 (EVar 1);
   KRange (EVar 1) 0x94920 0x94d1e;
   KWord (SA (ELit 0) 0x24060) 8 (ELit 1024);
   KWord (SA (ELit 0) 0x2408c) 4 (ELit 4294967295);
   KWord (SA (ELit 0) 0x24090) 4 (ELit 4294967295);
   KWord (SA (ELit 0) 0x944b8) 8 (EVar 2);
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
  Hypothesis R1 : getr regs 1 = Z_to_bv 64 0x14c6c.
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
    ltac2:(KReplay.run1z (kr_t_U9PrintfBufBase ()) [] "#&JGp%1p%2p%3p%4p%5p%6p'2g0000p,1Eg001fS10p,4regsg003SS11g0042S12f0g004JS13Q!s%~3g004iS14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<O1S1=O1S1>O1S1?O1S1@O1S1AO1S1BO1S1CO1S1DO1S1EO1S1FO1S1GO1S1HO1S1IO1S1JO1S1KO1S1LO1S1MO1S1NO1S1OO1S1PO1S1QO1S1RO1S1SO2S1TQ11Q1Tg005HS1Ug005bS1Vg006ES1Wg006cS1XQ!s%1g007HS1Y!uU%ZO1S1[O1S1\O1S1]O1!s>%^g007mS1_!wR,9MS1`Q1VQ!t%$9iS1a!sx$!sp&bO1S1cO1S1df1g00:NS1eg00<?S1fQ1cg00<bS1gg00=@S1hO3S1iO4O2g00=\S1jp,1EQ1`g00?BS1kf1Q10g00@hS1lQ1gO1O4O2O3i202HipB1120f1Q12Q14Q1S!sn$BN!t}&O1Q1UQ1^Q!u7+Q1`Q1d!sR$eQ!tG%Q!tB+Q1k!s@$0Q!t90epB0120!w,$!t8%3f0O1!t<$!t-;3f1O1!t2<!sD&!t62!uC&0!t1%Q14!t2&p,2R!u?<!sN'!t8;!sE&!uIE!uL&O1S1m!uQA!u6&O1S1n!tG<n!uUA5!uP+!t6<5!t&<5!uFImO1S1o!uBCnO1S1p!t:<p!u>A6!z2'D2S1q!t20g00DPS1r!{[%E6S1sg00EVS1tQ19Q16O2O1O2O2S1u!s_$!tq3!|=&EmS1vQ1a!|q+wQ1hO3O2f0O3i211b!us$1g00FKS1x!sl$u!tc$FeS1y!uD%9!s7$HGS1z!tL$hg00J<S1{g00JXS1|g00KCS1}g00K^S1~!uR$9O2S2!u`%9!#5s,SO1S21O1S22O1S23O2S2!vY$}g00L8S25Q1wQ1v!~w$!u/+26O1S27O2S28g00LTS29Q27Q!uT&aQ1[O1S2:!sS%;O2S2<O2S2=g00M0S2>Q20Q24Q28Q2<g00MYS2?Q11g00N>S2@Q1~Q1sQ25g00N\S2A!u9$wQ1xQ2@Q1wO2S2BQ1!tB%!s:$!t[%CO<Q!so$!sM$2!sj$9g00O>S2D!sV&2CQ23Q2;!s_'!tl$EO<O6g00O`S2Fg00P@S2GO1g00PlS2HQ!s3&QLS2IQ2@!s3%jS2J!s3'RHS2Kg00RlS2L!s;'SWS2Mg00T6S2NQ2Ng00TVS2Og00U6S2PQ!sQ&Q2MQ!sG$Q!sB%ZS2QQ2@g00VES2R!uj,Sg00VhS2TQ!s<%!ul%UO4g00WOS2VO7Q!s}9Q!sx$Q2Ug00WoS2W!sh'!uu$XO4Q2VO7O7g00XV!sg,OO2S2Yg00Y8f0f2Q1xg00YjS2Zg00ZJS2[!}H%!s6%jf0f2O2Q2[O3dg00[V!u1$gf1O3O4S2\i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4Q2=f0i257__arith!s<$5O4i267liafas!sO%6O2O6!~w;6!~o<6!#4'HoO1S2]!#4'BpO1S2^!t:;2^!#4'@7!t,&!#3~0Q1rQ1cQ1sQ1tQ1:!#3o-2_!#3o;!}<$ZO1!#3b,!#3]$Q!#3X$2_O2Q!#3S&:O2Q1z!t'$hQ1{Q1|Q1}Q!#3:%:O2S2`!to$:Q!~z%a!~z$Q!~u,a!~u/bO1S2cO2S2dQ29Q2c!yv&eO2S2fQ2>Q2`Q2aQ2dQ2e!}`-!~L&Q!~G+2B!tA$c!}['!sz$g!~<7Q2D!sQ&2g!~7&!~+%Q2F!}m$Q!}u&Q!}p&Q!}k&Q2K!|79!|N@SQ!}3,!tc$h!|I&!s^BhQ2WQ!|v-Q2YQ2\!{n%!{b%!{Y'ff0!{N'!{CE7!{C<7!{CH2]O1S2i!{CB2^O1S2j!{C<j!{CA8!{CF;!{C0k!{CAb!{C>k!{C-;!{C&;!{C7!zW$l!to$;!{C&m!{C3[O1S2nO2S2o!z%$n!{6&pO2S2q!{6$lQ2mQ2oQ2p!{6C;Q2n!{6'!sz$r!{6<!sQ$2r!{6~!{67!tc$s!{6Is!{6Lq!{6O8!{6<8!{6IiO1S2t!{6CjO1S2u!{6<u!{6A9!{6F<!{60v!{6=27!{1<v!{1-<!{1&<!{17<O2S2w!tj$<!{1&x!#7N5ZO1S2yO1S2zO2S2{!z+$z!{9&|O2S2}!{9$wQ2xQ2{Q2|!{9C<Q2z!{9'!sz$~!{9<!sQ$2~!{9~!{97zO2S30!{9H30!{9L}!{9O9!{9<9!{9ItO1S3!#QZAQ2uO1S32!t:;32!{9A:!{9F=!{9/33!{9>c!{9;33!{9-=!{9&=!{97=O2S34!tj$=!{9%35!{93XQ1bO1S36O1S37O2S38Q29Q37!{9%39O2S3:Q2>Q34Q35Q38Q39!{9C=Q3!#Jr&!sz%;!{9<!sQ$3;!{9~!{96!tc%<!{9I<!{9K3:!{9O:!{9<:!{9H31O1S3=!{9B32O1S3>!{9<>!{9A;!{9F>!{90?!{9>n!{9<?!{9->!{9&>!{97>O2S3!yY%>!{9&A!#7L5!{9$BO1S3CO2S3D!{9$C!{9&EO2S3F!{9$@Q3AQ3DQ3E!{9C>Q3C!{9'!sz$G!{9<!sQ$3G!{9~!{97!tc$H!{9IH!{9LF!{9O;!{9<;!{9I=O1S3I!{9C>O1S3J!{9<J!{9A<!{9F?!{90K!{9>z!{9<K!{9-?!{9&?!{97?O2S3L!tj$?!{9&M!#7L426O1S3NO1S3OO2S3P!{9$O!{9&QO2S3R!{9$LQ3MQ3PQ3Q!{9C?Q3O!{9'!sz$S!{9<!sQ$3S!{9~!{97!tc$T!{9IT!{9LR!{9O<!{9<<!{9IIO1S3U!{9CJO1S3V!{9<V!{9A=!{9F@!{90W!{9=3!#Gr;3W!{9-@!{9&@!{97@O2S3X!tj$@!{9&Y!#7L4!{9%ZO1S3[O2S3\!{9$[!{9&]O2S3^!{9$XQ3YQ3\Q3]!{9C@Q3[!{9'!sz$_!{9<!sQ$3_!{9~!{97!tc$`!{9I`!{9L^!{9O=!{9<=!{9IUO1S3a!{9CVO1S3b!{9<b!{9A>!t,$p,3R1!#rJ;!#@d;1>!u?IaO1S3c!u?CbO1S3d!u?<d!u?A?!}RFB!}R0e!}R>O!}R<e!}R-B!}R&B!}R7BO2S3f!tj$B!}R&g!}R6!ul$hO1S3iO2S3j!}R$i!}R&kO2S3l!}R$fQ3gQ3jQ3k!}RCBQ3i!}R'!sz$m!}R<!sQ$3m!}R~!}R7!tc$n!}RIn!}RLl!}RO?!{9<?!{9IcO1S3!#x3B3dO1S3!#x3;3!#x3A@!{9FC!{90q!{9>[!{9<q!{9-C!{9&C!{97CO2S3r!tj$C!{9&s!{93\O1S3tO2S3u!{1$t!{1&vO2S3w!{1$rQ3sQ3uQ3v!{1CCQ3t!{1'!sz$x!{1<!sQ$3x!{1~!{17!tc$y!{1Iy!{1Lw!{1O@!{1<@!{1IoO1S3z!{1CpO1S3{!{1<{!{1AA!{1FD!{10|!{1=!#Hw%bO1S3}!#j|<3|!{>-D!{>&D!{>7DO2S3~!tw$D!{>%40!{>22:O1S41O2S42Q29Q41!{>%4!sT$4!{>$~Q40Q42Q43!{>CDQ41!{>&!sz%5!{><!sQ$45!{>~!{>6!tc%6!{>H46!{>K44!{>OA!{><A!{>IzO1S47!{>C{O1S4!#l8;48!{>AB!{>FE!{>/49!#7I=i!{1;49!{1-E!{1&E!{17EO2S4:!tj$E!{1&;O!#RC4yO1O1S4<O2S4=!{6$<!{6&>O2S4?Q2>Q4:Q4;Q4=Q4>!{6CEQ4<!{6'!sz$@!{6<!sQ$4@!{6~!{67!tc$A!{6IA!{6L?!{6OB!{6<B!{6H47O1S4B!{6B48O1S4C!{6<C!{6AC!{6FF!{60D!{6>t!{6<D!{6-F!{6&F!{67FO2S4E!tj$F!{6&FO!#Gl4!{6&GO2S4H!{6$G!{6&IO2S4J!{6$EQ4FQ4HQ4I!{6CFQ4G!{6'!sz$K!{6<!sQ$4K!{6~!{67!tc$L!{6IL!{6LJ!{6O!yz<1C!{6IBO1S4M!{6CCO1S4N!{6<N!{6AD!{6FG!{60O!{6=4!#?Q;4O!{6-G!{6&G!{67!x#$P!tj$G!{6&Q!#7F436!{6%RO2S4S!{6$R!{6&TO2S4U!{6$PQ4QQ4SQ4T!{6CGQ4R!{6'!sz$V!{6<!sQ$4V!{6~!{67!tc$W!{6IW!{6LU!{6OD!{6<D!{6IMO1S4X!{6CNO1S4Y!{6<Y!{6AE!{6FH!{60Z!{6><!{6<Z!{6-H!{6&H!{67HO2S4[!tj$H!{6&\!#7F4!{6']O2S4^!{6$]!{6&_O2S4`!{6$[Q4\Q4^Q4_!{6CHQ4]!{6'!sz$a!{6<!sQ$4a!{6~!{67!tc$b!{6Ib!{6L`!{6OE!{6<E!{6IXO1S4!#`DB4YO1S4!#`D;4!#`DAF!{6FI!{60!#`D=4G!{6<!#`D-I!{6&I!{67IO2S4!#`D$I!{6&g!#7F5B!{6%hO2S4i!{6$h!{6&jO2S4k!{6$fQ4gQ4iQ4j!{6CIQ4h!{6'!sz$l!{6<!sQ$4l!{6~!{67!tc$m!{6Im!{6Lk!{6OF!{6<F!{6IcO1S4n!{6CdO1S4o!{6<o!{6AG!{6FJ!{60p!{6>R!{6<p!{6-J!{6&J!{67JO2S4q!tj$J!{6&r!#7F5!{6&sO2S4t!{6$s!{6&uO2S4v!{6$qQ4rQ4tQ4u!{6CJQ4s!{6'!sz$w!{6<!sQ$4w!{6~!{67!tc$x!{6Ix!{6Lv!{6OG!{6<G!{6InO1S4y!{6CoO1S4z!{6<z!{6AH!{6FK!{60{!{6>]!{6<{!{6-K!{6&K!{67KO2S4|!tj$K!{6&}!#7F5N!{6%~O2S50!{6$~!{6%51O2S52!{6$|Q4}Q50Q51!{6CKQ4~!{6'!sz$3!{6<!sQ$53!{6~!{67!tc$4!{6H54!{6K52!{6OH!{6<H!{6IyO1S55!{6CzO1S5!$]};56!{6AI!{6FL!{6/57!{6>h!{6;57!{6-L!{6&L!{67LO2S58!tj$L!{6%59!#7F5!{6%5:O2S5;Q29Q5:!{6&<O2S5=Q2>Q58Q59Q5;Q5<!{6CLQ5:!{6&!sz%>!{6<!sQ$5>!{6~!{66!tc%?!{6I?!{6L=!{6OI!{6<I!{6H55O1S5@!{6B56O1S5!#ib;5A!{6AJ!{6FM!{60B!{6>s!{6<B!{6-M!{6&M!{67MO2S5C!tj$M!{6&D!#7F5Z!{6%EO2S5F!{6$E!{6&GO2S5H!{6$CQ5DQ5FQ5G!{6CMQ5E!{6'!sz$I!{6<!sQ$5I!{6~!{67!tc$J!{6IJ!{6LH!{6O!$Bg;1J!{6I@O1S5K!{6CAO1S5L!{6<L!{6AK!{6FN!{60M!{6>~!{6<M!{6-N!{6&N!{67NO2S5N!tj$N!{6&O!#7F5!{6&PO2S5Q!{6$P!{6&RO2S5S!{6$NQ5OQ5QQ5R!{6CNQ5P!{6'!sz$T!{6<!sQ$5T!{6~!{67!tc$U!{6IU!{6LS!{6OK!{6<K!{6IKO1S5V!{6CLO1S5W!{6<W!{6AL!{6FO!{60X!{6=5:!{6<X!{6-O!{6&O!{67OO2S5Y!tj$O!{6&Z!#7F5}!{6%[O2S5\!{6$!$Cu%5]O2S5^!{6$YQ5ZQ5\Q5!$CuCOQ5!$Cu&!sz%!$Cu<!sQ$5!$Cu~!$Cu5!tc%!$CuH5!$CuK5!$CuO!#62;1L!{6IVO1S5!$CuB5WO1S5!$Cu;5!$CuAM!{6FP!{60c!{6>E!{6<c!{6-P!{6&P!{67PO2S5d!tj$P!{6&e!#7F5!{6&fO2S5g!{6$f!{6&hO2S5i!{6$dQ5eQ5gQ5h!{6CPQ5f!{6'!sz$j!{6<!sQ$5j!{6~!{67!tc$k!{6Ik!{6Li!{6OM!{6<M!{6IaO1S5l!{6CbO1S5m!{6<m!{6AN!{6FQ!{60n!{6>P!{6<n!{6-Q!{6&Q!{67QO2S5o!tj$Q!{6&p!#7F5h!{6%qO2S5r!{6$q!{6&sO2S5t!{6$oQ5pQ5rQ5s!{6CQQ5q!{6'!sz$u!{6<!sQ$5u!{6~!{67!tc$v!{6Iv!{6Lt!{6O!$#j;1N!{6IlO1S5w!{6CmO1S5x!{6<x!{6AO!{6FR!{60y!{6>!$Ii;5y!{6-R!{6&R!{67RO2S5z!tj$R!{6&{!#7F5!{6&|O2S5}!{6$|!{6&~O2S60!{6$zQ5{Q5}Q5~!{6CRQ5|!{6'|O2S61!{6<!sQ$61!{6~!{67!tc$2!{6H62!{6K60!{6OO!{6<O!{6IwO1S63!{6CxO1S6!%Q,;64!{6AP!{6FS!{6/65!{6>f!{6;65!{6-S!{6&S!{67SO2S66!tj$S!{6%67!{63]O1S68O2S69Q29Q68!{1%6:O2S6;Q2>Q66Q67Q69Q6:!{1CSQ68!{1&!sz%<!{1<!sQ$6<!{1~!{16!tc%=!{1I=!{1L;!{1OP!{1<P!{1H63O1S6>!{1B64O1S6!$[@;6?!{1AQ!{1E21!{10@!{1>q!{1<@!{1,21!{1%21!{1621O2S6AQ12Q21!{1&B!#7A41\O1O1S6CO2S6D!{6$!$}6%6EO2S6F!{6$AQ6BQ6DQ6!$}6B21Q6!$}6&!sz%!$}6;!sQ%6!$}6~!$}65!tc%!$}6H6!$}6K6!$}6OQ!{6<Q!{6I>O1S6!$}6B6?O1S6!#aM;6!$}6AR!{6F2!{60!$}6=5|!{6<!$}6,22!{6&2!{67!t2$L!{6$2!{6&!$}66!%Y^$6NO2S6O!{6$N!{6&PO2S6Q!{6$LQ6MQ6OQ6P!{6C2Q6N!{6'!sz$R!{6<!sQ$6R!{6~!{67!tc$S!{6IS!{6LQ!{6OR!{6<R!{6@!{3%I!%g6%g00\5!s;'JO1S6T!zA%29g00\\S6UQ!s%~UQ1s!%i6$v!%Tq$2!s0~!s0~!s0~!s0I!#>p$V!|396T!zG$Uf0!sX,i271x!y,$7S6WQ!s%~W!xR&O1S6XO1S6YO1S6ZO1S6[O1S6\O1S6]O1S6^O1S6_O1S6`O1S6aO1S6bO1S6cO1S6dO1S6eO1S6fO1S6gO1S6hO1S6iO1S6jO1S6kO1S6lO1S6mO1S6nO1S6oO1S6pO1S6qO1S6rO1S6sO1S6tO1S6uO1S6vO1g00]9S6w!#8A%2@!vb$3Q1sQ1sQ6Wg00]^S6xQ6JQ6vQ!sO=Q6xQ6?Q6u!sJC4Q6t!sJB5xQ6s!sJCmQ6r!sJCbQ6q!sJCWQ6p!sJCLQ6o!sJCAQ6n!sJC6Q6m!sJB4zQ6l!sJCoQ6k!sJCdQ6j!sJCYQ6i!sJCNQ6h!sJCCQ6g!sJC8Q6f!sJB3{Q6e!sJCpQ6d!sJCdQ6c!sJCbQ6b!sJCVQ6a!sJCJQ6`!sJC>Q6_!sJC2Q6^!sJB2uQ6]!sJCjQ6\!sJC^Q6[!sJB1pQ6Z!sJCnQ6Y!sJC!%}>$6X!sNAf1!#;X'x!sD$!#69$2O<!s$a!#R#'O<f0O4Q6Vg00^Bf2O1Q25Q1gQ1sf2O1O2p-0!th$!#Ay0g00^gQ2@f1O2!#A}&g00_ES6y!#B&UR!uR$gO2Q2Tg00_i!s6$YO2S6z!#A_%g00`LS6{Q2NO1Q!t4Vg00`nS6|Q2@Q!s+~!s+~!s+$z!vL'!#=P&S6}O3Q!s'~!s'c2WQ!#Wb+!x/&g00aQ!wr7f3O6O8O8!#G<:i284__x1pB0128i294__p!s4%9!zi'5Q1gf0O2Q29Q!#EYU!s%Of!#F%~!#F%~!#F%~!#F%Tf3pB1000!s++128!s+$9f0!#Sc<!s%~3f4O1!s$aS6~!#UM;~!#NQ3Q1sf4O1f1f2!#OT%5i2:4cstr!s4$:i2;3Hi!#Ow$;!#N~$i2<1i!s1$<f0O1i2=1nn0112=0102011112=!sF$=f0O1!sA~!sA~!sA~!sA~!sA~!sA~!sA~!sA~!sA~!sA'f0O!#9Z$0!s+$<O4o").
Qed.

  Lemma wseg_data : wseg_ok (run_segments RSEGS rc_inp rc_sp rc_mb) (Z_to_bv 64 0x23000) 466944 = true.
  Proof.  (* [comment removed for export] *)
    exact U9Wseg.data_window_wseg.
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
