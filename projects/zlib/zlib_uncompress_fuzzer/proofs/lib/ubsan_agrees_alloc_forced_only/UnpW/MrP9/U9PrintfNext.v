(* reloc-zl14c *)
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
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import TgtO_zlib_uncompress_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import
  WsegFast PropExec CatExec CatSim SeqExec StoreOk Frame StreamSim SymExec SymExec2 SymExec2Sound SymRun SymDrive
  RefMemcpyLib AgentLib.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import SymAux RefPrintfLib LibTail.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW Require U9PrintfBufBase. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Spec.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.MrP9 Require Import U9SoDefs.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_U9PrintfNext () := KReplay.lz_vm "#$BaC99OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libNubsan_agrees_alloc_forced_only4UnpW?U9PrintfBufBase>regs_ok_by_idxC:!tDx4MrP9<!tI'Next5pf_srI47Corelib4Init9Datatypes3nat00C!sE15Peano2ltK!s]@2!sEA1!tC25Logic2eq00I45stdpp9bitvector;definitions2bv00!t&,7Numbers7BinNums1N!tH/!sD38positive!sKI3C8!wOs8PropExec4getr!vy,5Lists7ListDef3nth!toG1!z^~!z^/9allregs32K!wcD1!wc>Z!sD/!xf-4Tru!uDx8SymExec23SX26edenotI!t4~SX24expr00K!t4~!t4+1!z_u7SeqExec9getr_zeroC!wx78eq_ind_rC!y#@7Z_to_bvC56Stdlib6ZArith6BinInt1Z6of_nat!t223Nat3sub!ya@2K!#3I:!y_~!y_$2evC;!#7I~!#7I-Entry7ev_junkI!|L=0C4!w&&9micromega;ZifyClasses;rew_iff_rev!sm83and00!sA3!#8<%e00!x2<2le!sB>t!tfB9and_morph!sOB5mkrelI!y%?!tr44Znat5Nat2Z6inj_!tx5!sH4!#:v<4list01I!tu5:ZM!u$,!s}$!y%$!vl4!sr30K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula05!sh6=Ring!t}+7!sQ'!yU7!su%5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203K!uOA!smJ5!v]<8B!u'&C!yN@CZ!sT$Checker_sou!w:?bool!#A=-!sF81!t@A=!t@0C!z&<4find!}RB7!#3c%!~f<3add!~>Eapp!}V>8inj_succ!sJ>9is_nonneg!|i@2!zMF8!yzE!#Fc<6option!t78!sk23!tZF3I!#>#s6RunCtx!s,&00C4ELinuxProcessSemantics5Riscv7Prelude5bvmapI!umC0I!#L1~!#L1-4pfH2!#:;=6modulo!#@5@4BvWf!#N4~!#N4/7pf_case!#OM~!#OM0dirsAC!w{;3fs!#G;~3SX29sym_state00!t9~3SX28sideco!#@Z5!#5v,prod!tX~!tX%7scripts00!xX~!xX14re!xW?snd!uj~3SX26kentry!ui~!ui4carAK!xXA1K!{E~!{E11!#DmA2!#P#~!#P#'!t4~!t4-3K!#9&?5Instr5aluop01!sRN:!zc~!zc$s!zc&K!t6~!t6-!z=~!z=$5saddr!#YpA3K!~X~!~X-5!t6~!t6/6!t6~!t6/7!t6~!t6/4!t6~!t6/!zK~!zK$!#<n+1!#KfA2!~qG;branch_!sx'!sXR!#5_~!#=z/!#\b~!vu%ym_exec!#Hv:?!s<23Run<run_segments!#=$t5WorldQTgtO_!sk9_!sg$1M?loaded!tZ,!#L={rc_inp!t-|5rc_s!t,~rc_mb!#KP~!#KP3fuel!t?~!t?18pf_stops!#u9~!#u93kn!wwvSymAux;log_covered!uJ~!uJ1:pf_regions!#3|~SX25s_log!v\|9same_reg!u>~!u>$6s!t4%!u?t<RefMemcpyLib<callee_saved!w`~!w`$carry!#\nC!#s$u8SymDrive5krea!u^v=!u^'Sound4SX2S9scs_denot!|s~!|s13pfE!#[|@;bv_unsigned!|1yRun6stk_ok!#6-~!#6-0PF_FR!$%/}3rdn!#@RJ>Riscv!sE+@word_to_le_bytes!#h=<pow!|&,!$&;06Forall02!zx~!zx,8sc!zw&!#4&w!x#%Lib7bt_and3!v1=eqb!tR~fLib:mod4_shift!#\r;4neg!tV~!tV$9!v&&_0!xrC1!#eZ~!#eZ4B!#a?~!#a?3B!#_j~!#_j3B!vi~!vi6C!vi~!vi5C!vi~!vi5C!vi~!vi6D!vi~!vi5D!vi~!vi5D".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Existing Instance PropExec.fx0.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Import SX2. Import SX2S.

Abbreviation RSEGS := TgtO_zlib_uncompress_fuzzer_ubsan.M.loaded_segments.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition PF_FR : Z := 1200.   (* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Record pfH2 {RCa1 : RunCtx}  (mem : word -> option byte) (sp : word) (w can : Z) : Prop := PFH2 {
  Psp16  : bv_unsigned sp mod 16 = 0;
  PspLo  : 4294967296 + 1200 <= bv_unsigned sp;
  PspHi  : bv_unsigned sp <= 0x7fffffffffff;
  Pstk   : stk_ok (run_segments RSEGS rc_inp rc_sp rc_mb) mem sp PF_FR;
  Pimg1  : forall i, 0x10000 <= i < 0x22ed0 -> mem (Z_to_bv 64 i) = None;
  Pimg2  : forall i, 0x22ed8 <= i < 0x23000 -> mem (Z_to_bv 64 i) = None;
  Pgot   : rdn (run_segments RSEGS rc_inp rc_sp rc_mb) mem (Z_to_bv 64 0x22ed0) 8 = Some (word_to_le_bytes 8 (Z_to_bv 64 0x944b8));
  Pflags : rdn (run_segments RSEGS rc_inp rc_sp rc_mb) mem (Z_to_bv 64 0x24000) 4 = Some (word_to_le_bytes 4 (Z_to_bv 64 5));
  Pwend  : rdn (run_segments RSEGS rc_inp rc_sp rc_mb) mem (Z_to_bv 64 0x24020) 8 = Some (word_to_le_bytes 8 (Z_to_bv 64 0x94d20));
  Pwpos  : rdn (run_segments RSEGS rc_inp rc_sp rc_mb) mem (Z_to_bv 64 0x24028) 8 = Some (word_to_le_bytes 8 (Z_to_bv 64 w));
  Pw     : 0x94920 <= w <= 0x94d1e;
  Pbsz   : rdn (run_segments RSEGS rc_inp rc_sp rc_mb) mem (Z_to_bv 64 0x24060) 8 = Some (word_to_le_bytes 8 (Z_to_bv 64 1024));
  Plock  : rdn (run_segments RSEGS rc_inp rc_sp rc_mb) mem (Z_to_bv 64 0x2408c) 4 = Some (word_to_le_bytes 4 (Z_to_bv 64 4294967295));
  Plbf   : rdn (run_segments RSEGS rc_inp rc_sp rc_mb) mem (Z_to_bv 64 0x24090) 4 = Some (word_to_le_bytes 4 (Z_to_bv 64 4294967295));
  Pcan   : rdn (run_segments RSEGS rc_inp rc_sp rc_mb) mem (Z_to_bv 64 0x944b8) 8 = Some (word_to_le_bytes 8 (Z_to_bv 64 can));
  Pcan64 : 0 <= can < 2 ^ 64 }.
Arguments PFH2 {RCa1}.  (* a worker (A1) tool *)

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
                          | 0 => ELit 0 | 1 => ELit 0x14ca4 | 2 => EVar 0 | 11 => ELit 0
                          | _ => EVar (3 + i) end)%nat (seq 0 32)).

Definition pf_kn : list kentry :=
  [KAlign (EVar 0) 16; KRange (EVar 0) (4294967296 + 1200) 0x7fffffffffff;
   KWr (SA (EVar 0) (-1200)) 1200;
   KImg 0x10000 0x22ed0; KImg 0x22ed8 0x23000;
   KWord (SA (ELit 0) 0x22ed0) 8 (ELit 0x944b8);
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

Section Entry.
Context {RCa1 : RunCtx}.  (* a worker (A1) tool *)
  Variables (regs : bvmap 5 word) (mem : word -> option byte) (sp : word) (w can : Z).
  Hypothesis PH : pfH2 mem sp w can.
  Hypothesis R1 : getr regs 1 = Z_to_bv 64 0x14ca4.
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
    ltac2:(KReplay.run1z (kr_t_U9PrintfNext ()) [] "#&JGp%1p%2p%3p%4p%5p%6p'2g0000p,1Eg001fS10p,4regsg003US11g0044S12f0g004LS13Q!s%~3g004kS14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<O1S1=O1S1>O1S1?O1S1@O1S1AO1S1BO1S1CO1S1DO1S1EO1S1FO1S1GO1S1HO1S1IO1S1JO1S1KO1S1LO1S1MO1S1NO1S1OO1S1PO1S1QO1S1RO1S1SO2S1TQ11Q1Tg005JS1Ug005dS1Vg006GS1Wg006eS1XQ!s%1g007JS1Y!uU%ZO1S1[O1S1\O1S1]O1!s>%^g007oS1_!wR,9OS1`Q1VQ!t%$9kS1a!sx$!sp&bO1S1cO1S1df1g00:PS1eg00<AS1fQ1cg00<dS1gg00=BS1hO3S1iO4O2g00=^S1jp,1EQ1`g00?DS1kf1Q10g00@jS1lQ1gO1O4O2O3i202HipB1120f1Q12Q14Q1S!sn$BP!t}&O1Q1UQ1^Q!u7+Q1`Q1d!sR$eQ!tG%Q!tB+Q1k!s@$0Q!t90epB0120!w,$!t8%3f0O1!t<$!t-;3f1O1!t2<!sD&!t62!uC&0!t1%Q14!t2&p,2R!u?<!sN'!t8;!sE&!uIE!uL&O1S1m!uQA!u6&O1S1n!tG<n!uUA5!uP+!t6<5!t&<5!uFImO1S1o!uBCnO1S1p!t:<p!u>A6!z2'D4S1q!t20g00DRS1r!{[%E8S1sg00EXS1tQ19Q16O2O1O2O2S1u!s_$!tq3!|=&EoS1vQ1a!|q+wQ1hO3O2f0O3i211b!us$1g00FMS1x!sl$u!tc$FgS1y!uD%9!s7$HIS1z!tL$hg00J@S1{g00J\S1|g00KGS1}g00KbS1~!uR$9O2S2!u`%9!#5s,SO1S21O1S22O1S23O2S2!vY$}g00L<S25Q1wQ1v!~w$!u/+26O1S27O2S28g00LXS29Q27Q!uT&aQ1[O1S2:!sS%;O2S2<O2S2=g00M4S2>Q20Q24Q28Q2<g00M]S2?Q11g00NBS2@Q1~Q1sQ25g00N`S2A!u9$wQ1xQ2@Q1wO2S2BQ1!tB%!s:$!t[%CO<Q!so$!sM$2!sj$9g00OBS2D!sV&2CQ23Q2;!s_'!tl$EO<O6g00OdS2Fg00PDS2GO1g00Q0S2HQ!s3'PS2IQ2@!s3%nS2J!s3'RLS2Kg00S0S2L!s;'S[S2Mg00T:S2NQ2Ng00TZS2Og00U:S2PQ!sQ&Q2MQ!sG$Q!sB%^S2QQ2@g00VIS2R!uj,Sg00VlS2TQ!s<%!ul%UO4g00WSS2VO7Q!s}9Q!sx$Q2Ug00X3S2W!sh'!uu$XO4Q2VO7O7g00XZ!sg,OO2S2Yg00Y<f0f2Q1xg00YnS2Zg00ZNS2[!}H%!s6%nf0f2O2Q2[O3dg00[Z!u1$gf1O3O4S2\i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4Q2=f0i257__arith!s<$5O4i267liafas!sO%6O2O6!~w;6!~o<6!#4'HoO1S2]!#4'BpO1S2^!t:;2^!#4'@7!t,&!#3~0Q1rQ1cQ1sQ1tQ1:!#3o-2_!#3o;!}<$ZO1!#3b,!#3]$Q!#3X$2_O2Q!#3S&:O2Q1z!t'$hQ1{Q1|Q1}Q!#3:%:O2S2`!to$:Q!~z%a!~z$Q!~u,a!~u/bO1S2cO2S2dQ29Q2c!yv&eO2S2fQ2>Q2`Q2aQ2dQ2e!}`-!~L&Q!~G+2B!tA$c!}['!sz$g!~<7Q2D!sQ&2g!~7&!~+%Q2F!}m$Q!}u&Q!}p&Q!}k&Q2K!|79!|N@SQ!}3,!tc$h!|I&!s^BhQ2WQ!|v-Q2YQ2\!{n%!{b%!{Y'ff0!{N'!{CE7!{C<7!{CH2]O1S2i!{CB2^O1S2j!{C<j!{CA8!{CF;!{C0k!{CAb!{C>k!{C-;!{C&;!{C7!zW$l!to$;!{C&m!{C3[O1S2nO2S2o!z%$n!{6&pO2S2q!{6$lQ2mQ2oQ2p!{6C;Q2n!{6'!sz$r!{6<!sQ$2r!{6~!{67!tc$s!{6Is!{6Lq!{6O8!{6<8!{6IiO1S2t!{6CjO1S2u!{6<u!{6A9!{6F<!{60v!{6=27!{1<v!{1-<!{1&<!{17<O2S2w!tj$<!{1&x!#7N5ZO1S2yO1S2zO2S2{!z+$z!{9&|O2S2}!{9$wQ2xQ2{Q2|!{9C<Q2z!{9'!sz$~!{9<!sQ$2~!{9~!{97zO2S30!{9H30!{9L}!{9O9!{9<9!{9ItO1S3!#QZAQ2uO1S32!t:;32!{9A:!{9F=!{9/33!{9>c!{9;33!{9-=!{9&=!{97=O2S34!tj$=!{9%35!{93XQ1bO1S36O1S37O2S38Q29Q37!{9%39O2S3:Q2>Q34Q35Q38Q39!{9C=Q3!#Jr&!sz%;!{9<!sQ$3;!{9~!{96!tc%<!{9I<!{9K3:!{9O:!{9<:!{9H31O1S3=!{9B32O1S3>!{9<>!{9A;!{9F>!{90?!{9>n!{9<?!{9->!{9&>!{97>O2S3!yY%>!{9&A!#7L5!{9$BO1S3CO2S3D!{9$C!{9&EO2S3F!{9$@Q3AQ3DQ3E!{9C>Q3C!{9'!sz$G!{9<!sQ$3G!{9~!{97!tc$H!{9IH!{9LF!{9O;!{9<;!{9I=O1S3I!{9C>O1S3J!{9<J!{9A<!{9F?!{90K!{9>z!{9<K!{9-?!{9&?!{97?O2S3L!tj$?!{9&M!#7L426O1S3NO1S3OO2S3P!{9$O!{9&QO2S3R!{9$LQ3MQ3PQ3Q!{9C?Q3O!{9'!sz$S!{9<!sQ$3S!{9~!{97!tc$T!{9IT!{9LR!{9O<!{9<<!{9IIO1S3U!{9CJO1S3V!{9<V!{9A=!{9F@!{90W!{9=3!#Gr;3W!{9-@!{9&@!{97@O2S3X!tj$@!{9&Y!#7L4!{9%ZO1S3[O2S3\!{9$[!{9&]O2S3^!{9$XQ3YQ3\Q3]!{9C@Q3[!{9'!sz$_!{9<!sQ$3_!{9~!{97!tc$`!{9I`!{9L^!{9O=!{9<=!{9IUO1S3a!{9CVO1S3b!{9<b!{9A>!t,$p,3R1!#rJ;!#@d;1>!u?IaO1S3c!u?CbO1S3d!u?<d!u?A?!}RFB!}R0e!}R>O!}R<e!}R-B!}R&B!}R7BO2S3f!tj$B!}R&g!}R6!ul$hO1S3iO2S3j!}R$i!}R&kO2S3l!}R$fQ3gQ3jQ3k!}RCBQ3i!}R'!sz$m!}R<!sQ$3m!}R~!}R7!tc$n!}RIn!}RLl!}RO?!{9<?!{9IcO1S3!#x3B3dO1S3!#x3;3!#x3A@!{9FC!{90q!{9>[!{9<q!{9-C!{9&C!{97CO2S3r!tj$C!{9&s!{93\O1S3tO2S3u!{1$t!{1&vO2S3w!{1$rQ3sQ3uQ3v!{1CCQ3t!{1'!sz$x!{1<!sQ$3x!{1~!{17!tc$y!{1Iy!{1Lw!{1O@!{1<@!{1IoO1S3z!{1CpO1S3{!{1<{!{1AA!{1FD!{10|!{1=!#Hw%bO1S3}!#j|<3|!{>-D!{>&D!{>7DO2S3~!tw$D!{>%40!{>22:O1S41O2S42Q29Q41!{>%4!sT$4!{>$~Q40Q42Q43!{>CDQ41!{>&!sz%5!{><!sQ$45!{>~!{>6!tc%6!{>H46!{>K44!{>OA!{><A!{>IzO1S47!{>C{O1S4!#l8;48!{>AB!{>FE!{>/49!#7I=i!{1;49!{1-E!{1&E!{17EO2S4:!tj$E!{1&;O!#RC4yO1O1S4<O2S4=!{6$<!{6&>O2S4?Q2>Q4:Q4;Q4=Q4>!{6CEQ4<!{6'!sz$@!{6<!sQ$4@!{6~!{67!tc$A!{6IA!{6L?!{6OB!{6<B!{6H47O1S4B!{6B48O1S4C!{6<C!{6AC!{6FF!{60D!{6>t!{6<D!{6-F!{6&F!{67FO2S4E!tj$F!{6&FO!#Gl4!{6&GO2S4H!{6$G!{6&IO2S4J!{6$EQ4FQ4HQ4I!{6CFQ4G!{6'!sz$K!{6<!sQ$4K!{6~!{67!tc$L!{6IL!{6LJ!{6O!yz<1C!{6IBO1S4M!{6CCO1S4N!{6<N!{6AD!{6FG!{60O!{6=4!#?Q;4O!{6-G!{6&G!{67!x#$P!tj$G!{6&Q!#7F436!{6%RO2S4S!{6$R!{6&TO2S4U!{6$PQ4QQ4SQ4T!{6CGQ4R!{6'!sz$V!{6<!sQ$4V!{6~!{67!tc$W!{6IW!{6LU!{6OD!{6<D!{6IMO1S4X!{6CNO1S4Y!{6<Y!{6AE!{6FH!{60Z!{6><!{6<Z!{6-H!{6&H!{67HO2S4[!tj$H!{6&\!#7F4!{6']O2S4^!{6$]!{6&_O2S4`!{6$[Q4\Q4^Q4_!{6CHQ4]!{6'!sz$a!{6<!sQ$4a!{6~!{67!tc$b!{6Ib!{6L`!{6OE!{6<E!{6IXO1S4!#`DB4YO1S4!#`D;4!#`DAF!{6FI!{60!#`D=4G!{6<!#`D-I!{6&I!{67IO2S4!#`D$I!{6&g!#7F5B!{6%hO2S4i!{6$h!{6&jO2S4k!{6$fQ4gQ4iQ4j!{6CIQ4h!{6'!sz$l!{6<!sQ$4l!{6~!{67!tc$m!{6Im!{6Lk!{6OF!{6<F!{6IcO1S4n!{6CdO1S4o!{6<o!{6AG!{6FJ!{60p!{6>R!{6<p!{6-J!{6&J!{67JO2S4q!tj$J!{6&r!#7F5!{6&sO2S4t!{6$s!{6&uO2S4v!{6$qQ4rQ4tQ4u!{6CJQ4s!{6'!sz$w!{6<!sQ$4w!{6~!{67!tc$x!{6Ix!{6Lv!{6OG!{6<G!{6InO1S4y!{6CoO1S4z!{6<z!{6AH!{6FK!{60{!{6>]!{6<{!{6-K!{6&K!{67KO2S4|!tj$K!{6&}!#7F5N!{6%~O2S50!{6$~!{6%51O2S52!{6$|Q4}Q50Q51!{6CKQ4~!{6'!sz$3!{6<!sQ$53!{6~!{67!tc$4!{6H54!{6K52!{6OH!{6<H!{6IyO1S55!{6CzO1S5!$]};56!{6AI!{6FL!{6/57!{6>h!{6;57!{6-L!{6&L!{67LO2S58!tj$L!{6%59!#7F5!{6%5:O2S5;Q29Q5:!{6&<O2S5=Q2>Q58Q59Q5;Q5<!{6CLQ5:!{6&!sz%>!{6<!sQ$5>!{6~!{66!tc%?!{6I?!{6L=!{6OI!{6<I!{6H55O1S5@!{6B56O1S5!#ib;5A!{6AJ!{6FM!{60B!{6>s!{6<B!{6-M!{6&M!{67MO2S5C!tj$M!{6&D!#7F5Z!{6%EO2S5F!{6$E!{6&GO2S5H!{6$CQ5DQ5FQ5G!{6CMQ5E!{6'!sz$I!{6<!sQ$5I!{6~!{67!tc$J!{6IJ!{6LH!{6O!$Bg;1J!{6I@O1S5K!{6CAO1S5L!{6<L!{6AK!{6FN!{60M!{6>~!{6<M!{6-N!{6&N!{67NO2S5N!tj$N!{6&O!#7F5!{6&PO2S5Q!{6$P!{6&RO2S5S!{6$NQ5OQ5QQ5R!{6CNQ5P!{6'!sz$T!{6<!sQ$5T!{6~!{67!tc$U!{6IU!{6LS!{6OK!{6<K!{6IKO1S5V!{6CLO1S5W!{6<W!{6AL!{6FO!{60X!{6=5:!{6<X!{6-O!{6&O!{67OO2S5Y!tj$O!{6&Z!#7F5}!{6%[O2S5\!{6$!$Cu%5]O2S5^!{6$YQ5ZQ5\Q5!$CuCOQ5!$Cu&!sz%!$Cu<!sQ$5!$Cu~!$Cu5!tc%!$CuH5!$CuK5!$CuO!#62;1L!{6IVO1S5!$CuB5WO1S5!$Cu;5!$CuAM!{6FP!{60c!{6>E!{6<c!{6-P!{6&P!{67PO2S5d!tj$P!{6&e!#7F5!{6&fO2S5g!{6$f!{6&hO2S5i!{6$dQ5eQ5gQ5h!{6CPQ5f!{6'!sz$j!{6<!sQ$5j!{6~!{67!tc$k!{6Ik!{6Li!{6OM!{6<M!{6IaO1S5l!{6CbO1S5m!{6<m!{6AN!{6FQ!{60n!{6>P!{6<n!{6-Q!{6&Q!{67QO2S5o!tj$Q!{6&p!#7F5h!{6%qO2S5r!{6$q!{6&sO2S5t!{6$oQ5pQ5rQ5s!{6CQQ5q!{6'!sz$u!{6<!sQ$5u!{6~!{67!tc$v!{6Iv!{6Lt!{6O!$#j;1N!{6IlO1S5w!{6CmO1S5x!{6<x!{6AO!{6FR!{60y!{6>!$Ii;5y!{6-R!{6&R!{67RO2S5z!tj$R!{6&{!#7F5!{6&|O2S5}!{6$|!{6&~O2S60!{6$zQ5{Q5}Q5~!{6CRQ5|!{6'|O2S61!{6<!sQ$61!{6~!{67!tc$2!{6H62!{6K60!{6OO!{6<O!{6IwO1S63!{6CxO1S6!%Q,;64!{6AP!{6FS!{6/65!{6>f!{6;65!{6-S!{6&S!{67SO2S66!tj$S!{6%67!{63]O1S68O2S69Q29Q68!{1%6:O2S6;Q2>Q66Q67Q69Q6:!{1CSQ68!{1&!sz%<!{1<!sQ$6<!{1~!{16!tc%=!{1I=!{1L;!{1OP!{1<P!{1H63O1S6>!{1B64O1S6!$[@;6?!{1AQ!{1E21!{10@!{1>q!{1<@!{1,21!{1%21!{1621O2S6AQ12Q21!{1&B!#7A41\O1O1S6CO2S6D!{6$!$}6%6EO2S6F!{6$AQ6BQ6DQ6!$}6B21Q6!$}6&!sz%!$}6;!sQ%6!$}6~!$}65!tc%!$}6H6!$}6K6!$}6OQ!{6<Q!{6I>O1S6!$}6B6?O1S6!#aM;6!$}6AR!{6F2!{60!$}6=5|!{6<!$}6,22!{6&2!{67!t2$L!{6$2!{6&!$}66!%Y^$6NO2S6O!{6$N!{6&PO2S6Q!{6$LQ6MQ6OQ6P!{6C2Q6N!{6'!sz$R!{6<!sQ$6R!{6~!{67!tc$S!{6IS!{6LQ!{6OR!{6<R!{6@!{3%I!%g6%g00\9!s;'JO1S6T!zA%29g00\`S6UQ!s%~UQ1s!%i6$v!%Tq$2!s0~!s0~!s0~!s0I!#>p$V!|396T!zG$Uf0!sX,i271x!y,$7S6WQ!s%~W!xR&O1S6XO1S6YO1S6ZO1S6[O1S6\O1S6]O1S6^O1S6_O1S6`O1S6aO1S6bO1S6cO1S6dO1S6eO1S6fO1S6gO1S6hO1S6iO1S6jO1S6kO1S6lO1S6mO1S6nO1S6oO1S6pO1S6qO1S6rO1S6sO1S6tO1S6uO1S6vO1g00]=S6w!#8A%2@!vb$3Q1sQ1sQ6Wg00]bS6xQ6JQ6vQ!sO=Q6xQ6?Q6u!sJC4Q6t!sJB5xQ6s!sJCmQ6r!sJCbQ6q!sJCWQ6p!sJCLQ6o!sJCAQ6n!sJC6Q6m!sJB4zQ6l!sJCoQ6k!sJCdQ6j!sJCYQ6i!sJCNQ6h!sJCCQ6g!sJC8Q6f!sJB3{Q6e!sJCpQ6d!sJCdQ6c!sJCbQ6b!sJCVQ6a!sJCJQ6`!sJC>Q6_!sJC2Q6^!sJB2uQ6]!sJCjQ6\!sJC^Q6[!sJB1pQ6Z!sJCnQ6Y!sJC!%}>$6X!sNAf1!#;X'x!sD$!#69$2O<!s$a!#R#'O<f0O4Q6Vg00^Ff2O1Q25Q1gQ1sf2O1O2p-0!th$!#Ay0g00^kQ2@f1O2!#A}&g00_IS6y!#B&UR!uR$gO2Q2Tg00_m!s6$YO2S6z!#A_%g00`PS6{Q2NO1Q!t4Vg00a2S6|Q2@Q!s+~!s+~!s+$z!vL'!#=P&S6}O3Q!s'~!s'c2WQ!#Wb+!x/&g00aU!wr7f3O6O8O8!#G<:i284__x1pB0128i294__p!s4%9!zi'5Q1gf0O2Q29Q!#EYU!s%Of!#F%~!#F%~!#F%~!#F%Tf3pB1000!s++128!s+$9f0!#Sc<!s%~3f4O1!s$aS6~!#UM;~!#NQ3Q1sf4O1f1f2!#OT%5i2:4cstr!s4$:i2;3Hi!#Ow$;!#N~$i2<1i!s1$<f0O1i2=1nn0112=0102011112=!sF$=f0O1!sA~!sA~!sA~!sA~!sA~!sA~!sA~!sA~!sA~!sA'f0O!#9Z$0!s+$<O4o").
Qed.

  Lemma wseg_data : wseg_ok (run_segments RSEGS rc_inp rc_sp rc_mb) (Z_to_bv 64 0x23000) 466944 = true.
  Proof. exact U9PrintfBufBase.wseg_data. Qed.  (* [comment removed for export] *)

  Lemma data_store_ok : forall m a n,
    0x23000 <= a -> a + Z.of_nat n <= 0x95000 -> store_ok (run_segments RSEGS rc_inp rc_sp rc_mb) m (Z_to_bv 64 a) n = true.
  Proof.
    exact U9PrintfBufBase.data_store_ok.  (* [comment removed for export] *)
  Qed.

  Lemma pf_know_ok : know_ok (run_segments RSEGS rc_inp rc_sp rc_mb) E mem pf_kn.
  Proof.
    destruct PH. pose proof (u64_range sp) as Hsp.
    assert (Z0 : bv_unsigned (Z_to_bv 64 0) = 0) by reflexivity.
    unfold pf_kn. repeat (apply Forall_cons); [ .. | apply Forall_nil ].
    - apply kalign_intro; [lia|]. cbn [edenot]. rewrite ev0. assumption.
    - apply krange_intro. cbn [edenot]. rewrite ev0. lia.
    - apply (kwr_of_stk_ok (run_segments RSEGS rc_inp rc_sp rc_mb) E mem (EVar 0) sp 1200); [apply ev0 | exact Pstk0 | unfold PF_FR; lia].
    - apply kimg_intro; [lia | lia | exact Pimg3].
    - apply kimg_intro; [lia | lia | exact Pimg4].
    - eapply (kword_intro (run_segments RSEGS rc_inp rc_sp rc_mb) E mem (ELit 0) (Z_to_bv 64 0)); [reflexivity | reflexivity | lia | lia | rewrite Z0; lia | rewrite Z0; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | rewrite Z0; exact Pgot0].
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

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Definition pf_stops : list Z := [0x14ca4].
Definition pf_fuel : nat := 3000.

(* [comment removed for export] *)
Definition pf_regions : list sregion :=
  [(SA (EVar 0) (-1056), 1056); (SA (ELit 0) 0x24000, 4); (SA (ELit 0) 0x24028, 8); (SA (EVar 1) 0, 2)].

(* [comment removed for export] *)
Definition pf_post {RCa1 : RunCtx}  (regs : bvmap 5 word) (mem rom : word -> option byte) (sp : word) (w : Z) : Prop :=
  exists regs' mem',
    msteps (run_segments RSEGS rc_inp rc_sp rc_mb) (mkst regs (Z_to_bv 64 0x14d50) mem rom) (mkst regs' (Z_to_bv 64 0x14ca4) mem' rom)
    /\ keeps_cs regs regs'
    /\ frame_mod mem mem' [(Z_to_bv 64 (bv_unsigned sp - 1056), 1056); (Z_to_bv 64 0x24000, 4);
                          (Z_to_bv 64 0x24028, 8); (Z_to_bv 64 w, 2)]
    /\ rdn (run_segments RSEGS rc_inp rc_sp rc_mb) mem' (Z_to_bv 64 w) 2 = Some [Z_to_bv 8 0x30; Z_to_bv 8 0x0a]
    /\ rdn (run_segments RSEGS rc_inp rc_sp rc_mb) mem' (Z_to_bv 64 0x24028) 8 = Some (word_to_le_bytes 8 (Z_to_bv 64 (w + 2)))
    /\ rdn (run_segments RSEGS rc_inp rc_sp rc_mb) mem' (Z_to_bv 64 0x24000) 4 = Some (word_to_le_bytes 4 (Z_to_bv 64 5)).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section Package.
Context {RCa1 : RunCtx}.  (* a worker (A1) tool *)
  Variables (regs : bvmap 5 word) (mem rom : word -> option byte) (sp : word) (w can : Z).
  Hypothesis PH : pfH2 mem sp w can.
  Hypothesis R1 : getr regs 1 = Z_to_bv 64 0x14ca4.
  Hypothesis R2 : getr regs 2 = sp.
  Hypothesis R11 : getr regs 11 = Z_to_bv 64 0.

  Let E := pfE regs sp w can.

  Lemma adenot_lit0 : forall k, 0 <= k < 2 ^ 64 -> adenot E (SA (ELit 0) k) = Z_to_bv 64 k.
  Proof.
    intros k Hk. unfold adenot. cbn [a_base a_off edenot]. unfold v_addi.
    rewrite u64_lit by lia. f_equal; lia.
  Qed.

  Lemma adenot_var1 : forall k, adenot E (SA (EVar 1) k) = Z_to_bv 64 (w + k).
  Proof.
    intros k. destruct PH. unfold adenot. cbn [a_base a_off edenot].
    change (ev E 1) with (Z_to_bv 64 w). unfold v_addi. rewrite u64_lit by lia. reflexivity.
  Qed.

  Lemma pf_case : forall dirs ss' scs scr' kn' hs',
    sym_exec (run_segments RSEGS rc_inp rc_sp rc_mb) pf_fuel true pf_stops (SCR dirs [] []) (SS 0x14d50 pf_sr [] pf_kn 40) [] = (ss', scs, scr') ->
    s_pc ss' = 0x14ca4 ->
    log_covered pf_regions (s_log ss') = true ->
    same_regs pf_sr (s_regs ss') callee_saved = true ->
    carry (s_log ss') pf_kn [] = (kn', [], hs') ->
    kread (run_segments RSEGS rc_inp rc_sp rc_mb) kn' (ELit 0) 0x24028 8 = Some (EAlu ALU_ADD (EVar 1) (ELit 2)) ->
    kread (run_segments RSEGS rc_inp rc_sp rc_mb) kn' (ELit 0) 0x24000 4 = Some (ELit 5) ->
    kread (run_segments RSEGS rc_inp rc_sp rc_mb) kn' (EVar 1) 0 1 = Some (ELit 48) ->
    kread (run_segments RSEGS rc_inp rc_sp rc_mb) kn' (EVar 1) 1 1 = Some (ELit 10) ->
    scs_denot (run_segments RSEGS rc_inp rc_sp rc_mb) mem E scs ->
    pf_post regs mem rom sp w.
  Proof.
    intros dirs ss' scs scr' kn' hs' Hrun Hpc Hcov Hsame Hcarry K1 K2 K3 K4 Hsc.
    pose proof (pf_regs_ok regs sp w can R1 R2 R11) as HR.
    pose proof (pf_know_ok regs mem sp w can PH) as HK.
    fold E in HR, HK.
    destruct (run_sound (run_segments RSEGS rc_inp rc_sp rc_mb) pf_fuel pf_stops (SCR dirs [] []) 0x14d50 pf_sr pf_kn 40 ss' scs scr' E mem rom regs
                Hrun HR HK Hsc) as (R' & HR' & Hlf & Hms).
    rewrite Hpc in Hms.
    assert (HK' : know_ok (run_segments RSEGS rc_inp rc_sp rc_mb) E (mem_denot E mem (s_log ss')) kn').
    { eapply carry_after; [exact Hcarry | exact Hlf | exact HK | constructor]. }
    destruct PH. pose proof (u64_range sp) as Hsp.
    assert (Z0 : bv_unsigned (Z_to_bv 64 0) = 0) by reflexivity.
    assert (Hw1 : ev E 1 = Z_to_bv 64 w) by reflexivity.
    exists R', (mem_denot E mem (s_log ss')).
    split; [exact Hms|]. split; [|split; [|split; [|split]]].
    - eapply (keeps_cs_of_same E); eassumption.
    - replace [(Z_to_bv 64 (bv_unsigned sp - 1056), 1056); (Z_to_bv 64 0x24000, 4);
               (Z_to_bv 64 0x24028, 8); (Z_to_bv 64 w, 2)]
        with (map (rdenot E) pf_regions).
      2:{ unfold pf_regions, rdenot, estart. cbn [map fst snd a_base a_off edenot].
          change (ev E 0) with sp. rewrite Hw1, Z0, (u64_lit w) by lia.
          repeat (f_equal; [try (f_equal; lia)..]). all: f_equal; lia. }
      apply log_covered_frame; [exact Hcov | | exact Hlf].
      intros r Hr. unfold pf_regions in Hr. cbn [In] in Hr.
      unfold flat, estart.
      destruct Hr as [<-|[<-|[<-|[<-|[]]]]]; cbn [fst snd a_base a_off edenot];
        try change (ev E 0) with sp; rewrite ?Hw1, ?Z0, ?(u64_lit w) by lia; lia.
    - pose proof (kread_rdn (run_segments RSEGS rc_inp rc_sp rc_mb) E _ kn' (EVar 1) 0 1 _ HK' K3 ltac:(lia) ltac:(lia)) as B0.
      pose proof (kread_rdn (run_segments RSEGS rc_inp rc_sp rc_mb) E _ kn' (EVar 1) 1 1 _ HK' K4 ltac:(lia) ltac:(lia)) as B1.
      rewrite adenot_var1 in B0, B1.
      apply rdn_2.
      + rewrite u64_lit by lia. lia.
      + rewrite Z.add_0_r in B0. apply B0.
        unfold flat, estart. cbn [a_base a_off edenot]. rewrite Hw1, (u64_lit w) by lia. lia.
      + rewrite u64_lit by lia. apply B1.
        unfold flat, estart. cbn [a_base a_off edenot]. rewrite Hw1, (u64_lit w) by lia. lia.
    - pose proof (kread_rdn (run_segments RSEGS rc_inp rc_sp rc_mb) E _ kn' (ELit 0) 0x24028 8 _ HK' K1 ltac:(lia) ltac:(lia)) as B.
      rewrite adenot_lit0 in B by lia. cbn [edenot] in B. rewrite Hw1, alu_add_Z in B.
      apply B. unfold flat, estart. cbn [a_base a_off edenot]. rewrite Z0. lia.
    - pose proof (kread_rdn (run_segments RSEGS rc_inp rc_sp rc_mb) E _ kn' (ELit 0) 0x24000 4 _ HK' K2 ltac:(lia) ltac:(lia)) as B.
      rewrite adenot_lit0 in B by lia. cbn [edenot] in B.
      apply B. unfold flat, estart. cbn [a_base a_off edenot]. rewrite Z0. lia.
  Qed.
End Package.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
Ltac sc_bool :=
  match goal with
  | Hw4 : ?w mod 4 = ?r |- _ =>
      first [ rewrite (mod4_shift w _ r Hw4); reflexivity
            | rewrite Hw4; reflexivity ]
  end.

Ltac sc_pf :=
  cbn [sc_denot edenot ev pfE vals_ev pf_vals nth app];
  first
    [ rewrite lin_neg1_val, u64_lit by lia; first [ apply bt_geu_Z; lia | apply bt_geu_Z_false; lia ]
    | apply bt_and3; [lia | cbv beta iota; sc_bool]
    | apply bt_and3_0; [lia | cbv beta iota; sc_bool] ].

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition pf_run {RCa1 : RunCtx}  (dirs : list bool) :=
  sym_exec (run_segments RSEGS rc_inp rc_sp rc_mb) pf_fuel true pf_stops (SCR dirs [] []) (SS 0x14d50 pf_sr [] pf_kn 40) [].

(* [comment removed for export] *)
Definition dirsA : list bool := [false; false; false; true; false].   (* [comment removed for export] *)
Definition dirsB : list bool := [true; true; true; true; true].    (* [comment removed for export] *)

Definition dirsC : list bool := [true; true; true; true; false].    (* [comment removed for export] *)
Definition dirsD : list bool := [true; true; true; false; false].  (* [comment removed for export] *)

Definition resA {RCa1 : RunCtx}  := Eval vm_compute in (pf_run dirsA).
Definition carA {RCa1 : RunCtx}  := Eval vm_compute in (carry (s_log (fst (fst resA))) pf_kn []).
Definition resB {RCa1 : RunCtx}  := Eval vm_compute in (pf_run dirsB).
Definition carB {RCa1 : RunCtx}  := Eval vm_compute in (carry (s_log (fst (fst resB))) pf_kn []).
Definition resC {RCa1 : RunCtx}  := Eval vm_compute in (pf_run dirsC).
Definition carC {RCa1 : RunCtx}  := Eval vm_compute in (carry (s_log (fst (fst resC))) pf_kn []).
Definition resD {RCa1 : RunCtx}  := Eval vm_compute in (pf_run dirsD).
Definition carD {RCa1 : RunCtx}  := Eval vm_compute in (carry (s_log (fst (fst resD))) pf_kn []).

(* [comment removed for export] *)
Ltac run_case dirs res car :=
  lazymatch goal with
  | PH : pfH2 ?mem ?sp ?w ?can, R1 : getr ?regs 1 = _, R2 : getr _ 2 = _, R11 : getr _ 11 = _ |- pf_post _ _ ?rom _ _ =>
      eapply (pf_case regs mem rom sp w can PH R1 R2 R11 dirs
                (fst (fst res)) (snd (fst res)) (snd res) (fst (fst car)) (snd car));
      [ vm_compute; reflexivity
      | reflexivity
      | vm_compute; reflexivity
      | vm_compute; reflexivity
      | vm_compute; reflexivity
      | vm_compute; reflexivity
      | vm_compute; reflexivity
      | vm_compute; reflexivity
      | vm_compute; reflexivity
      | let v := eval vm_compute in (snd (fst res)) in
        change (snd (fst res)) with v;
        destruct PH; split_scs; sc_pf ]
  end.

Lemma pf_caseA {RCa1 : RunCtx}  : forall regs mem rom sp w can,
  pfH2 mem sp w can -> w mod 4 = 0 ->
  getr regs 1 = Z_to_bv 64 0x14ca4 -> getr regs 2 = sp -> getr regs 11 = Z_to_bv 64 0 ->
  pf_post regs mem rom sp w.
Proof. ltac2:(KReplay.run1z (kr_t_U9PrintfNext ()) [] "#%%@p%1p%2p%3p%4p%5p%6p'2g00b9g00c[g006GS10g009kS11g006eS12g007JS13O1O1S14O1S15g005dS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2Q1=g00dGS1>Q!ss&8!sa%?O1S1@pB1000S1AQ1A!sR%NBS1BQ1Bg00diS1Cf6f4f2f1f0O!tc$JS1D!sE%fYS1Ef2g00EoS1FQ!t\%GO2g00<dS1HO3Q1D!s|%7oS1If7g00<AS1JQ15Q1F!u=$g00=BS1Kg00g9S1L!sA-O2dO3!su$DRS1MQ1<!s@$!ux%1!s/1!s5/!s2+!vi$NO1S1OO1!um%P!s/%!s$1S1QO2!t|'Q1If8Q!tr,!w4,RQ1KQ!tp&R!tk&f5!s^/9!s^-1!tN&SO1S1T!sa-T!sa&Q!uI&HO2O3g00g\f;f:f9f8f7f6f5!w>'g00iMS1Ug00k<S1Vg00kYS1Wg00Q0S1Xg00mDS1YO1Q!sC$nnS1ZQ1WQ1XQ1YO1O2S1[g00oNS1\g0117S1]f;O1O3S1^O3S1_g012eS1`!s\-Q!sA%aQ1`Q1[Q1\Q!s[,bQ1VQ1Xg013BS1cO1!s[,VQ1Z!s4$!s<-O2S1d!sV$0YnS1eO1g014jS1f!sw%O3S1g!t6$d!sY$eO1Q!sB'S1hg00FMS1i!t$$[Q1\O2S1jg016XS1k!tk'k!u2-g0178S1lQ1Qg018cS1mg00?DS1ng00@jS1oQ1HO1Q1mQ1nQ1oQ1QO1S1p!s7%g019CS1qg004kS1r!sO,!s9$LS1sQ!s%3r!y9%t!s,%u!s,%v!s`-!sL$vO1S1w!tG0!y@%3!zG'x!sW1sQ1wO1S1yO1S1z!su3zO1S1{!s<3{O1S1|O1S1}!s?1!s:$~O1S20!tO-RO1S2!si/tO1S22!s7&!s/'g01:iS23g01<OS24!sz'!un%25Q21O3S26!t#-!w#,!s]$=;S27Q26Q1xO3S28!uz1!|q%29!s<1N!s<%:!v34!s%8~!vc&2;O1S2<O1S2=O1S2>O1S2?O1S2@O1S2AO1S2B!sy0!s:%CO1S2D!s?1!s:$EO1S2F!s?1!s:$GO1S2H!s?1!s:$IO1S2J!s?1!s:$KO1S2L!s?1!s:$MO1S2N!s?1!s:$OO1S2P!s?1!s:$QO1S2R!s?1!s:$SO1S2T!s?1!s:$U!yA22UO1S2V!s<3VO1S2W!s<3WO1S2XO1g00OdS2YQ1n!}s%!s$_Q1mg01=gS2Zg01?OS2[g01A7S2\!yZ,F!#;H6!s%;1!#9~$2]O1S2^!x~%_O1S2`!s2%aO1S2bO1S2cO!#8S02dO2S2eQ1u!z='4O1S2fO1S2gO3S2hQ1mQ2ZQ2[Q!tm;!#:'&!t'%S2i!t-/jO2S2kQ1yQ26!uq$!ss,2!#;;,S2lQ!|i&Q2:!sO21q!s?$g01B^S2m!tI11Q1:O1S2n!uN-2S2oQ1y!#3r,1!#;z,!#;}1!|G$p!v63qO1S2r!s4's!t`9Q!t[02Q!tS'S2t!tV'u!tV&2dO1S2vO3S2w!sqD2pO1S2x!uD,y!v_$9!tTI!uH%z!tW%{O1S2|!sl%}!v2-2!v5-!s%q!#5+%~O1S30O1S31O1S32O1S33!w+1!s$CS34!s/'5!uqF!t,-2S36!xo034O1S37!ss%8O3S39!viG32!tO':!s~';!s~02^O1S3<!sJ%=O3S3>!s~E!z?$!v5%?!uf-2S3@!wh1!sU-!s2,!{-4!w1%AO1S3BO1S3C!t\%DO1!s$7S3EO3S3F!tu-!}U%3Q24Q25!y}$S3GO3S3H!sK-!|_/2Q!|%'O3S3I!sL'!{?/y!sU'H!sK%J!sB-}!sB2K!sB&!wZ+!vc/!v2?!v%/!v8-!v&%LO1S3MO1S3NO1S3!#G4&3!#G44!yq'!uf0!#4N$HO2S3Q!#4I'!tU32!{X-3RO1S3SO1S3TO1S3U!s<%V!t,,!vG4!v4+!uyT!xm-!uG>!#3,@!sj$3S!s\'S3W!s1&2S3X!ui+3VO3S3Y!te'Y!t%-!yN%5O3S3Z!uZv2!t}42Q!x5'!uiW!vR'!#4D$[O1S3\!sh-2S3]!zW0!vcH2Q!sp%!~f$_O!vf$`!sv'a!#7]N!t['S3b!sf'c!t^T!#3W&S3d!sk'e!|N:!#;M,!#9a'!s$0S3f!vuI3^!s]-2S3g!veU!}w'!|S%h!tM%!#?/%S3j!t$'k!v/UBO1S3lO1S3m!ss%nO1S3oO2S3p!#5N+!sd'1oQ2mQ3UO1S3q!#4L$r!}w,Z!t@-o!vu32q!vW,!#>n,!{n4!#5X'38!t$,!{y4!#7G/!{7?!#5>$t!wH1u!tk-!#A-:!s2k1Q37O1S3v!uq%w!tX-!s$XS3xO3S3y!xLH!un&S3z!s/$2S3{!uq1!s%P2!sPK!u\?S3|!sC=!s$/S3}O3S3~!|qH!#G{,O2S40!#8`>!s2M!#8A'!s$HS41O3S42!w`HCO1S4!#;`$44O1S45!u0%6!zY42!s/-!s21!#B7%47!tP,8!ta39O3S4:!#3kM8O1S4;!si/<!th%=!~m$2O3S4!#CK>3!#I[$2S4?!#6X<!yc'!t~3!t?%@O1S4AO3S4B!xkHl!se-2S4C!#5\/S4D!skA!#D8'2S4E!#5I73o!so%FO3S4G!taD3N!t\/H!#6D:!wB02Q1!#?P%S4IO1S4J!sh&3S4KO3S4L!ylHM!sj'M!tM'N!tME1!tJ+!sb%O!tE%PO3S4Q!#6eG2Q4;O1S4RO1S4S!ut/T!tM$TO3S4U!u8G4R!tR%V!si,W!si$RO3S4X!#8CI19O1S4Y!uK,O2S4Z!sn$!uL$[!tYH!sf2\!sf$NO3S4]!sf;2t!sR%^!sR$LO3S4_!sR<{!sR%`!sR$JO3S4a!sR;3:!sR%b!sR$g!#=r<3d!sO%!#AQH3b!sT%dQ!#BgA3`!sO%eQ1yQ!}Q%f!sR<z!sR%gQ1yQ3sO3S4h!sR;!zf$2S4i!tO$vO3S4j!sR<4!sR%!#@s'!#C7<!s%%43O1S4!~{/!s$-S4m!ue,!tn'!#<D'!#9l'!#7t'!#6B'!#5S'!#4K'!#3g'!~z+!}d+!|N+!{d+!{&+!zC+!yd+!yA+!xv/!xa&H!wb/!xL%2F!s:0!x2%D!s:+!wg+!wD+!vy/!vd?!#7I,!v\;!tH/!#DV=lO1S4n!#3U$o!#EgFOO1S4pO1S4!#D\$2S4rQ!#FRP1!#gI%!s$&2S4s!shH4J!sT%t!sTE4OO2S4u!tgT2]!tg1v!}[Ij!sT%w!}2$!ve>2!}[&x!wV$2!ua>V!sO%y!yq5!sx2!~%&z!z-5!tr2_!sO%{!zC2!sO5m!sO%|!sO$B!vVF!#L\$!vQ'}!s^$0!s^@!#VY$O2S4~!w#$}!v$>I!sO$5!#D^@!s5+PO1S5!x1,!s$-S5!w6?q!t4%3!x0C1!#85$54!t]$qQ2=O1S5!#`k=4p!sW%6!sW'<O1S57!sW:3qO2S58!sR';O1S5!#8C:4nO2S5:!{JI8!tT%;!t$'@O1S5<!sW>9!sW%=!sW'?O1S5>!yM>T!sW%?!sW'>O1S5@!zx>!zO%5A!sW$pO3Q2YQ2ZO!#n\c!s$~!s$~Q1mQ1cg01C<!vD+1F!#A^$5BO2S5C!sI+DdS5D!sL02!{o4!#KN-1!sG1!s%72!#OY/S5E!s3/FO!|`8!tJ%3|O1S5GO3S5H!tp+FLS5I!#36:!ta%!#M1$!t1'JO1O2Q1FQ5JO1S5KO2S5L!su+H4S5M!sD$EO1S5N!uj7!up21Q!#Fe,!t3&!#_a,S5PO2S5Q!t1%Q!t+%!sv/!sS1RQ!#`d;2Q4<!t71!sY%SO2S5T!u9+I\S5U!v0$!#t0%5PO2Q!#C2&5V!tW'UQ!#t{$2gO3S5W!s=-!#vZ;!#t^/5X!s}%1!#bg7!y%2!vF%7O1S5!#Gq,S5Z!uC3[O1O3S5\!t]-!#dj'!s:'D!#uf&!tBA2Q!t:/!t73]!sh'!#@t0!t`5^!tG,!v:?!sq+2b!t;5_!vI/2!{-$`!#6D&!t#>!#9o32a!sx'a!t/1bO2!#z7+3vO1S5cO1S5d!u3J1Q!sx3e!sx%!sh<4@!uJ%!#?C&1cQ!}?&!z5'S!|v%!vC3!s%-45O1!s$62!sv,3QQ1RO2Q2YQ1c!#7X2S5f!#556!$+$32X!uQ1gO5!t0$Yg01KDS5hg01LnS5ig01MNS5jQ28!#;0'4S5k!sT%Q5hg00ZNS5lg01N@S5mQ23Q27Q3GQ1xO3!sZ/n!sZ+Q5iQ!sP+25!sP4o!sP'!s/-2Y!$50$3S5pO3S5qO3S5rO3S5sO3S5tO4g01O2S5u!sQ$eO1Q!$&P%!s6'O3O4O2Q1DQ1jg01P[g01RCS5vg01S<S5wg01UHS5xf;O1g01VhS5y!s2&XGS5zf;!tm%{g01YfQ!uj$[WQ5uQ1U!t;5Q1l!#6%<2Q!#A_6g001fS5|!#<|&g01]IS5}Q!wf$!ux'7Q!$7&8Q1_Q1aO4Q1bO4O3dQ1iQ1BQ1QO2!s1$eQ5lO2S5~!uy$eg01_8g01`]g01bQQ1_O1S60O2Q5lO3dQ!sN-d6Q5|g01eY!sL$g01g?O3!sN&!$8u%!$9?'O2S61!th$!$9R,k!$:@2!{6'W!#5+36!|l0!$'_4!s?&o!sS$s!s:0uQ!#S-%!s:-!$%3/!s:&!#j_$!#6=,UQ!#~0$!#js&!s:&;!s:$=!s:0@!s:$E!s:0Q!#uF/!s?-X!s?;!#s24!s?&a!t}5!#r#5!s?&e!tZ$f!s:0g!sS;k!s?;p!sl$r!s:0!vh$3x!s:0{!s:$}!s:/!#gp$4!sv0!#ez$4!u90!#dL+!s:-?Q!#<p%!s:-C!ts:!#bY$4F!s:0H!s:$K!s:0N!s:$P!s:0!#_L'!s:-!#^u'!s:-!#^A'!s:-!#]m'!s:-!#]U'!s:-!#]='!s:-!#\}/!s:&!x:;!#\S0!s:&e!v@6!#[~'!s:-!#[f'!s:-!x]$!#Zd&!s:&r!tK;s!s?;t!s?;u!s?;v!s?;!#TO/!s:&!#T:/!s:&!#S}/!s:&!#Sh/!s:&!#SS/!s:&!#S>/!s:&!#Rr/!s:&!#RX/!s:%!#RC$5!tZ0!#QI0!s:&4!sN$!#3C/!#Po$!#Pg&!s:&8!s:$!x?0!#P?5!s?&;!sS$<!s:0!|B$!#O]&!s:&!|B$!#O@&!s:&!#O'+!s:&!#Ks%Q!#J2&Q!#ID&Q!#HB+!#GC%Q!#F{+\Q!#>z6!s$~!s$F!#;:'4!#<F'!#=Y%61g01hkQ60Q5}!#<c-!#9nCg!s{-1h!#;p+>Q1nO1g01jPS62Q1nQ26O2S63!#>r%!sF+k2S64Q5{Q1g!#C`'2jQ1yO5Q63!su1Q!sp&gO2S65!sp0Q!sk5dQ1uO5Q65!sk83VO2S66!sk:25Q1H!#9e&O5Q66!tX9:O2S67!sk>!$AK$!sp/7!sp$Cf;f9!$S-$g01lSQ5vQ5wQ5xf<O1Q5y!s,%zf<O1O4f:g01nBS68f;!$Sd$O4Q5tO4f4!tG$BQ1Eg01ooS69Q1<fGO2Q5BO2Q1HO3g00L<S6:g00\`S6;!#GYA!s%%!#S/=5KO2Q!t6%HO2O2Q6:!s5&IO2Q5GO2g020Y!uG,N!uG%!s,$zfN!uG$LfJg0229O4!$Z&$KGS6<Q6:Q5Nf0O2g00LXS6=f0Q5P!t3$1DQ1@fO!$Vr$f1O2S6>O1g00`PS6?Q1?O1S6@O3!$[W$i201ipB1120Q1BQ!t%&Rf0O2Q!s|%S!s|-PQ6>O1Q!se,!s`'!xB%X!t+&AO1S6Bg023hS6C!uV,Q!uV%!s,$zfQ!uV$!tw&!#Ry&O4Q62Q6Ag025GS6DQ1y!sG&4@O2S6EO2!$Z_&6BQ!t'/R!t'%!s,$zfR!t'$P!sb&2dO2Q1u!t''Q6DQ1u!sB'f!sy$!s{9S!s{%!s,$zfS!s{$Q!u$'X!u$0Q!t{/5[!s{>T!s{%!s,$zfT!s{$R!t\'j!s{<fO!sz+!wm&]fP!yl$fPQ5^!wm'!t;2V!t;%!s,$zfV!t;$T!tt'_!u8>`!u8>W!s{%!s,$zfW!s{$U!s_'b!w2=5c!s{%S6F!s~8X!s~%!s,$zfX!s~$V!sb'e!s~+!sc9Y!sc%!s,$zfY!sc$WQ6E!vm;S!vm21HfT!{\%Tg026OQ1!#[H$;O1!sP%g026lS6GQ1Yg027MS6H!tL,[!tL%!s,$zf[O1O4S6IfYQ68fZfWfVfUO4S6JO3S6KQ5kQ5sg029;S6LQ5jfVQ1RQ5ip-!}=$2Yg00PDS6M!#98$6M!}x$^kQ1B!~1%Ng00QnS6OQ1B!sB$_IS6Pg00S0S6Q!s;'S[S6Rg00T:S6SQ6Sg00TZS6Tg00RLQ!sN&Q6RQ!sD$Q!s?$U:S6U!sB;^S6V!#46$VIS6WQ1BQ5]O2g00VlS6Xg00_mQ1BQ13O2S6YO4g00WSS6ZO7g00a!s~8f3O6O7S6[Q6?Q6SO1Q!tN9Q!tI$Q!tD%1HO2S6\Q!tB$a2S6]!sB$Y!sE'RO2O3O4Q6ZO7O8g00XZ!sz,TO2S6^g00Y<f0f2!#Q%,0Znf0f2!#QC&g00[Z!t=%f1O3O4S6_i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__p!s4%5!x\&!~++0O2!xL%`!zN%Q6;f1!uB%2!#6n,4!s+$5f0Q6:fW!~Y$fWf6O3S6ai267__arith!tN$6g00D4S6b!#;B$Q6;Q1H!#Zg$1GO2!s<$!uq%2:bS6cf0!vy&dQ5iO3i271z!t{$7!#Tz&iO2S6e!sr%!zu$!sq&S6fg02;?S6g!{4%1HfSO4O6!t/%Q6cQ6f!t'$!t$$eO6Q6HQ!|1%JQ5kO4eQ!|j$Q6KQ5nQ5rQ6LQ5mfV!#>Z'5l!|-+Q!|%/Q6NQ!{p&Q6P!yR9!ytK\Q6XQ!yd3!$ZO&!yi-Q6^Q6_!xs%!xg%!x^%!xV%!xN1!x=1!ss+!xB6Q6a!w}%Q!wx3!s\'!w}4<iS6hQ6dO1S6i!zu$!wv&5~!wk,!sd0S6jQ!wk%!#BR&!wp2h!ws$j!ws$!w=$!wu5n!wu1oQ5qg02=G!ww%!#4w,!wo~6XQ6Y!wW_f1!wJHH!w5+Q6i!z{$!w$&!{m$fV!vs&kfS!va3k!va+!{X$5!va0oO4eS6l!vd1pQ!s82!#JS%Q6lg02?0!s?%O2O6!s$'i286Pcan65!td$8i295Pcan0!s5$9i2:5Plbf!s5%:i2;6Plock!s6%;i2<5Pbsz!s5%<i2=3Pw!s3%=i2>6Pwpos!s6%>i2?6Pwend!s6%?i2@7Pflag!sG&@i2A5Pgot!s5%Ai2B5Pimg!wC%Bi2C!s5$!v\%Ci2D5Pst!tW&Di2E6PspHi!s6%Ei2F6PspLo!s6%Fi2G5Psp17!s5$Gf?f>f=f<!$vG33!$za%@i2H!sW$6i2I5!sp$i2J5!t1$i2K4Pstki2L!t`$1i2M!s/$2i2N4Pgoti2O6!uQ%i2P5!uk$i2Q5!v+$i2R2Pwi2S4Pbszi2T5!vo$i2U4Plbfi2V4Pcani2W!w^%4n5000001!s'%1@112H12I12J12K12L12M12N12O12P12Q12R12S12T12U12V12WOKi2X3R1!#9,$Xi2Y2R2!s2$Yi2Z2R!s>%Zi2[3Hw!w4%[i2\2PH!s2$\i2]3can!s3$]i2^1w!s1$^i2_2sp!s2$_i2`3rom!s3$`i2a3me!s3%ai2b4regs!s4$bi2c4RCa!tA%co").
Qed.

Lemma pf_caseB {RCa1 : RunCtx}  : forall regs mem rom sp w can,
  pfH2 mem sp w can -> w mod 4 = 2 ->
  getr regs 1 = Z_to_bv 64 0x14ca4 -> getr regs 2 = sp -> getr regs 11 = Z_to_bv 64 0 ->
  pf_post regs mem rom sp w.
Proof. ltac2:(KReplay.run1z (kr_t_U9PrintfNext ()) [] "#%$tp%1p%2p%3p%4p%5p%6p'2g00b9g00c[g006GS10g009kS11g006eS12g007JS13O1O1S14O1S15g005dS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2Q1=g00dGS1>Q!ss&8!sa%?O1S1@pB1000S1AQ1A!sR%NBS1BQ1Bg00diS1Cf6f4f2f1f0O!tc$JS1D!sE%fYS1Ef2g00EoS1FQ!t\%GO2Q1F!ts/HO3Q1D!t+%7oS1If7g00<AS1JQ15!sS$3O1g00=BS1Kg00g9S1L!sA-O2dO3O2g00DRS1MQ1<!t0'2Q11!s/1!s5/!s2+!vq$NO1S1OO1!tc%P!s/%!s$1S1QO2!t|'Q1If8Q!tr&HQ1KQ!tc&H!t^&f5!sQ/9Q!uE,1!tA&RO1S1S!sa-S!sa&Q!u<$g00<dS1TO2O3g00g\f;f:f9f8f7f6f5!w>'g02?QS1Ug00k<S1Vg00kYS1Wg00Q0S1Xg00mDS1YO1Q!sC$nnS1ZQ1WQ1XQ1YO1O2S1[g00oNS1\g02A@S1]f;O1O3S1^O3S1_g012eS1`!s\-Q!sA%aQ1`Q1[Q1\Q!s[,bQ1VQ1Xg013BS1cO1!s[,VQ1Z!s4$!s<-O2S1d!sV$0YnS1eO1g02BnS1f!sw%O3S1g!t6$d!sY$eO1Q!sB'S1hg00FMS1i!t$$[Q1\O2S1jg016XS1k!tk'k!u2-g0178S1lQ1Qg018cS1mg00?DS1ng00@jS1oQ1TO1Q1mQ1nQ1oQ1QO1S1p!s7%g019CS1qg004kS1r!sO,!s9$LS1sQ!s%3r!yV%t!s,%u!s,%v!s`-!sL$vO1S1w!tG0!yE%3!z?'x!sW1sQ1wO1S1yO1S1z!su3zO1S1{!s<3{O1S1|O1S1}!s?1!s:$~O1S20!tO-HO1S2!si/tO1S22!s7&!s/'g01:iS23g01<OS24!sz'!un%25Q21O3S26!t#-!w#,!s]$=;S27Q26Q1xO3S28!uz1!#32$29!s<1N!s<%:!v34!s%8~!vc&2;O1S2<O1S2=O1S2>O1S2?O1S2@O1S2AO1S2B!sy0!s:%CO1S2D!s?1!s:$EO1S2F!s?1!s:$GO1S2H!s?1!s:$IO1S2J!s?1!s:$KO1S2L!s?1!s:$MO1S2N!s?1!s:$OO1S2P!s?1!s:$QO1S2R!s?1!s:$SO1S2T!s?1!s:$U!yA22UO1S2V!s<3VO1S2W!s<3WO1S2XO1g00OdS2YQ1n!}s%!s$_Q1mg01=gS2Zg01?OS2[g01A7S2\!yZ,F!#;H6!s%;1!#9~$2]O1S2^!x~%_O1S2`!s2%aO1S2bO1S2cO!#8K02dO2S2eQ1u!z='4O1S2fO1S2gO3S2hQ1mQ2ZQ2[Q!tm;!#9{&!t'%S2i!t-/jO2S2kQ1yQ26!uq$!ss,2!#;3,S2lQ!|i&Q2:!sO21q!s?$g01B^S2m!tI11Q1:O1S2n!uN-2S2oQ1y!#3r,1!#;r,!#;u1!|G$p!v63qO1S2r!s4's!t`9Q!t[02Q!tS'S2t!tV'u!tV&2dO1S2vO3S2w!sqD2pO1S2x!uD,y!v_$9!tTI!uH%z!tW%{O1S2|!sl%}!v2-2!v5-!s%q!#5+%~O1S30O1S31O1S32O1S33!w+1!s$CS34!s/'5!uqF!t,-2S36!xo034O1S37!ss%8O3S39!viG32!tO':!s~';!s~02^O1S3<!sJ%=O3S3>!s~E!z?$!v5%?!uf-2S3@!wh1!sU-!s2,!{-4!w1%AO1S3BO1S3C!t\%DO1!s$7S3EO3S3F!tu-!}U%3Q24Q25!y}$S3GO3S3H!sK-!|_/2Q!|%'O3S3I!sL'!{?/y!sU'T!sK%J!sB-}!sB2K!sB&!wZ+!vc/!v2?!v%/!v8-!v&%LO1S3MO1S3NO1S3!#G+&3!#G+4!yq'!uf0!#4N$TO2S3Q!#4I'!tU32!{X-3RO1S3SO1S3TO1S3U!s<%V!t,,!vG4!v4+!uyT!xm-!uG>!#3,@!sj$3S!s\'S3W!s1&2S3X!ui+3VO3S3Y!te'Y!t%-!yN%5O3S3Z!uZv2!t}42Q!x5'!uiW!vR'!#4D$[O1S3\!sh-2S3]!zW0!vcH2Q!sp%!~f$_O!vf$`!sv'a!#7]N!t['S3b!sf'c!t^T!#3W&S3d!sk'e!|N:!#;M,!#9a'!s$0S3f!vuI3^!s]-2S3g!veU!}w'!|S%h!tM%!#?/%S3j!t$'k!v/UBO1S3lO1S3m!ss%nO1S3oO2S3p!#5N+!sd'1oQ2mQ3UO1S3q!#4L$r!}w,Z!t@-o!vu32q!vW,!#>n,!{n4!#5X'38!t$,!{y4!#7G/!{7?!#5>$t!wH1u!tk-!#A-:!s2k1Q37O1S3v!uq%w!tX-!s$XS3xO3S3y!xLH!un&S3z!s/$2S3{!uq1!s%P2!sPK!u\?S3|!sC=!s$/S3}O3S3~!|qH!#G{,O2S40!#8`>!s2M!#8A'!s$HS41O3S42!w`HCO1S4!#;`$44O1S45!u0%6!zY42!s/-!s21!#B7%47!tP,8!ta39O3S4:!#3kM8O1S4;!si/<!th%=!~m$2O3S4!#CK>3!#I[$2S4?!#6X<!yc'!t~3!t?%@O1S4AO3S4B!xkHl!se-2S4C!#5\/S4D!skA!#D8'2S4E!#5I73o!so%FO3S4G!taD3N!t\/H!#6D:!wB02Q1R!uu'IO1S4J!sh&3S4KO3S4L!ylHM!sj'M!tM'N!tME1!tJ+!sb%O!tE%PO3S4Q!#6eG2Q4;O1S4RO1S4S!ut/T!tM$TO3S4U!u8G4!tX$S4V!si,W!si$RO3S4X!#8CI19O1S4Y!uK,O2S4Z!sn$!uL$[!tYH!sf2\!sf$NO3S4]!sf;2t!sR%^!sR$LO3S4_!sR<{!sR%`!sR$JO3S4a!sR;3:!sR%b!sR$g!#=r<3d!sO%!#AQH3b!sT%dQ!#BgA3`!sO%eQ1yQ!}Q%f!sR<z!sR%gQ1yQ3sO3S4h!sR;!zf$2S4i!tO$vO3S4j!sR<4!sR%!#@s'!#C7<!s%%43O1S4!~{/!s$-S4m!ue,!tn'!#<D'!#9l'!#7t'!#6B'!#5S'!#4K'!#3g'!~z+!}d+!|N+!{d+!{&+!zC+!yd+!yA+!xv/!xa&H!wb/!xL%2F!s:0!x2%D!s:+!wg+!wD+!vy/!vd?!#7I,!v\;!tH/!#DV=lO1S4n!#3U$o!#EgFOO1S4pO1S4!#D\$2S4rQ!#FRP1!#gI%!s$&2S4s!shH4J!sT%t!sTE4OO2S4u!tgT2]!tg1v!}[Ij!sT%w!}2$!ve>2!}[&x!wV$2!ua>V!sO%y!yq5!sx2!~%&z!z-5!tr2_!sO%{!zC2!sO5m!sO%|!sO$B!vVF!#L\$!vQ'}!s^$0!s^@!#VY$O2S4~!w#$}!v$>I!sO$5!#D^@!s5+PO1S5!x1,!s$-S5!w6?q!t4%3!x0C1!#85$54!t]$qQ2=O1S5!#`k=4p!sW%6!sW'<O1S57!sW:3qO2S58!sR';O1S5!#8C:4nO2S5:!{JI8!tT%;!t$'@O1S5<!sW>9!sW%=!sW'?O1S5>!yM>T!sW%?!sW'>O1S5@!zx>!zO%5A!sW$pO3Q2YQ2ZO!#n\c!s$~!s$~Q1mQ1cg01C<!vD+1F!#A^$5BO2S5C!sI+DdS5D!sL02!{o4!#KN-1!sG1!s%72!#OY/S5E!s3/FO!|`8!tJ%3|O1S5GO3S5H!tp+FLS5I!#36:!ta%!#M1$!t1'JO1!$,Y$5JO1S5KO2S5L!su+H4S5M!sD$EO1S5N!uj7!up21Q!#Fe,!t3&!#_a,S5PO2S5Q!t1%Q!t+%!sv/!sS1RQ!#`d;2Q4<!t71!sY%SO2S5T!u9+I\S5U!v0$!#t0%5PO2Q!#C2&5V!tW'UQ!#t{$2gO3S5W!s=-!#vZ;!#t^/5X!s}%1!#bg7!y%2!vF%7O1S5!#Gq,S5Z!uC3[O1O3S5\!t]-!#dj'!s:'D!#uf&!tBA2Q!t:/!t73]!sh'!#@t0!t`5^!tG,!v:?!sq+2b!t;5_!vI/2!{-$`!#6D&!t#>!#9o32a!sx'a!t/1bO2!#z7+3vO1S5cO1S5d!u3J1Q!sx3e!sx%!sh<4@!uJ%!#?C&1cQ!}?&!z5'S!$7Q+!s%:45O1!s$62!sv,3QQ1HO2Q2YQ1c!#7X2S5f!#556!$+$32X!uQ1gO5!t0$Yg01KDS5hg00ZNS5ig01MNS5jQ28!#;0'4S5k!sT%Q5hQ!sJ$N@S5lQ23Q27Q3GQ1xO3!sU/m!sU/Q!sP+25!sP4n!sP'!s/-2Y!$5'$3S5oO3S5pO3S5qO3S5rO3S5sO4g01O2S5t!sQ$eO1Q!$&K%!s6'O3O4O2Q1DQ1jg01P[g01RCS5ug01S<S5vg01UHS5wf;O1g01VhS5x!s2&XGS5yf;!tm%zg01Yf!uj%[WQ5tQ1U!t;5Q1l!#5|<2Q!#AZ6g001fS5{!#<w&g01]IS5|Q!wa$!ux'7Q!$6}8Q1_Q1aO4Q1bO4O3dQ1iQ1BQ1QO2!s1$eQ5iO2S5}!uy$eg01_8g01`]g01bQQ1_O1S5~O2Q5iO3dQ!sN-d6Q5{g01eY!sL$g01g?O3!sN&!$8p%!$9:'O2S60!th$!$9M,k!$:;2!{1'W!#5#36!|g0!$'Z4!s?&o!sS$s!s:0uQ!#S%%!s:-!$%-/!s:&!#jZ$!#68,UQ!#~'$!#jn&!s:&;!s:$=!s:0@!s:$E!s:0Q!#uA/!s?-X!s?;!#s,4!s?&a!t}5!#qz5!s?&e!tZ$f!s:0g!sS;k!s?;p!sl$r!s:0!vh$3x!s:0{!s:$}!s:/!#gk$4!sv0!#eu$4!u90!#dG+!s:-?Q!#<k%!s:-C!ts:!#bT$4F!s:0H!s:$K!s:0N!s:$P!s:0!#_G'!s:-!#^p'!s:-!#^<'!s:-!#]h'!s:-!#]P'!s:-!#]8'!s:-!#\x/!s:&!x:;!#\N0!s:&e!v@6!#[y'!s:-!#[a'!s:-!x]$!#Z_&!s:&r!tK;s!s?;t!s?;u!s?;v!s?;!#TJ/!s:&!#T5/!s:&!#Sx/!s:&!#Sc/!s:&!#SN/!s:&!#S9/!s:&!#Rm/!s:&!#RS/!s:%!#R>$5!tZ0!#QD0!s:&4!sN$!#3C/!#Pj$!#Pb&!s:&8!s:$!x?0!#P:5!s?&;!sS$<!s:0!|B$!#OX&!s:&!|B$!#O;&!s:&!#N~+!s:&!#Kn%Q!#J,&Q!#I?&Q!#H=+!#G>%Q!#Fv+\Q!#>u6!s$~!s$F!#;:'4!#<F'!#=Y%60g01hkQ5~Q5|!#<c-!#9nCg!s{-1h!#;p+>Q1nO1g01jPS61Q1nQ26O2S62!#>r%!sF+k2S63Q5zQ1g!#C['2jQ1yO5Q62!su1Q!sp&gO2S64!sp0Q!sk5dQ1uO5Q64!sk83VO2S65!sk:25Q1T!#9e&O5Q65!tX9:O2S66!sk>!$AF$!sp/6!sp$Cf;f9!$S%$g01lSQ5uQ5vQ5wf<O1Q5x!s,%yf<O1O4f:g01nBS67f;!$S_$O4Q5sO4f4!tG$BQ1Eg01ooS68Q1<fGO2Q5BO2Q1TO3g00L<S69g00\`S6:!#GTA!s%%!#S&=5KO2Q!t6%HO2O2Q69!s5&IO2Q5GO2g020Y!uG,N!uG%!s,$yfN!uG$LfJg0229O4!$Y}$KGS6;Q69Q5Nf0O2g00LXS6<f0Q5PO!yJ'@fO!$Vr$f1O2S6=O1g00`PS6>Q1?O1S6?O3!$[R$i201ipB1120Q1BQ!t%&Rf0O2Q!s|%S!s|-PQ6=O1Q!se,!s`'!xB%X!t+&@O1S6Ag023hS6B!uV,Q!uV%!s,$yfQ!uV$!tw&!#Rt&O4Q61Q6@g025GS6!#=-$!sG$4@O2S6DO2!$ZR&6AQ!t'/R!t'%!s,$yfR!t'$P!sb&2dO2Q1u!t''Q6CQ1u!sB'f!sy$!s{9S!s{%!s,$yfS!s{$Q!u$'X!u$0Q!t{/5[!s{>T!s{%!s,$yfT!s{$R!t\'j!s{<fO!sz+!wm&]fP!yl$fPQ5^!wm'!t;2V!t;%!s,$yfV!t;$T!tt'_!u8>`!u8>W!s{%!s,$yfW!s{$U!s_'b!w2=5c!s{%S6E!s~8X!s~%!s,$yfX!s~$V!sb'e!s~+!sc9Y!sc%!s,$yfY!sc$WQ6D!vm;S!vm21TfT!{\%Tg026OQ1H!~`$;O1!sP%g026lS6FQ1Yg027MS6G!tL,[!tL%!s,$yf[O1O4S6HfYQ67fZfWfVfUO4S6IO3S6JQ5kQ5rg029;S6KQ5jfVQ1HQ5ip-!}=$2Yg00PDS6L!#98$6L!}x$^kQ1B!~1%Mg00QnS6NQ1B!sB$_IS6Og00S0S6P!s;'S[S6Qg00T:S6RQ6Rg00TZS6Sg00RLQ!sN&Q6QQ!sD$Q!s?$U:S6T!sB;^S6U!#46$VIS6VQ1BQ5]O2g00VlS6Wg00_mQ1BQ13O2S6XO4g00WSS6YO7g00aU!s~7f3O6O7S6ZQ6>Q6RO1Q!tN9Q!tI$Q!tD%1TO2S6[Q!tB$a2S6\!sB$X!sE'HO2O3O4Q6YO7O8g00XZ!sz,SO2S6]g00Y<f0f2!#Q%,0Znf0f2!#QC&g00[Z!t=%f1O3O4S6^i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__p!s4%5!x\&!~++0O2!xL%_!zN%Q6:f1!uB%2!#6n,4!s+$5f0Q69fW!~Y$fWf6O3S6`i267__arith!tN$6g00D4S6a!#;B$Q6:!{=$HO2Q!$l&$B!uq'2:bS6bf0!vy&c!ux$i271z!t{$7!vD$EQ6:!zj$!sf&S6dg02;?S6e!{%%1HfSO4O6!s|%Q6bQ6d!sx$!su$eO6Q6GQ!{~%IQ5kO4eQ!|_$Q6JQ5mQ5qQ6KQ5lfV!#>O'!{{-Q!{v/Q6MQ!{e&Q6O!yG9!yiK[Q6WQ!yY3!$Z?&!y^-Q6]Q6^!xh%!x\%!xS%!xK%!xC1!x21!ss+!x76Q6`!wr%Q!wm3!s\'!wr4<iS6fQ6c!v>$O!tN%7S6g!wk0!sd0S6hQ!wk%!#BG&!wp2f!ws$h!ws$!s}&!wu3m!wu1nQ5pg02=G!ww%!wo~!wo2X!wW_f1!wJHHQ!vl'fV!v_&ifS!vM3i!vM15!vM0nO4eS6j!vP1oQ!s82!#J4%Q6jg02?0!s?%O2O6!s$'i286Pcan65!uF$8i295Pcan0!s5$9i2:5Plbf!s5%:i2;6Plock!s6%;i2<5Pbsz!s5%<i2=3Pw!s3%=i2>6Pwpos!s6%>i2?6Pwend!s6%?i2@7Pflag!sG&@i2A5Pgot!s5%Ai2B5Pimg!w/%Bi2C!s5$!wD%Ci2D5Pst!tW&Di2E6PspHi!s6%Ei2F6PspLo!s6%Fi2G5Psp17!s5$Gf?f>f=f<!$u{33!$z=%@i2H!sW$6i2I5!sp$i2J5!t1$i2K4Pstki2L!t`$1i2M!s/$2i2N4Pgoti2O6!uQ%i2P5!uk$i2Q5!v+$i2R2Pwi2S4Pbszi2T5!vo$i2U4Plbfi2V4Pcani2W!w^%4n5000001!s'%1@112H12I12J12K12L12M12N12O12P12Q12R12S12T12U12V12WOKi2X3R1!#8f$Xi2Y2R2!s2$Yi2Z2R!s>%Zi2[3Hw!w4%[i2\2PH!s2$\i2]3can!s3$]i2^1w!s1$^i2_2sp!s2$_i2`3rom!s3$`i2a3me!s3%ai2b4regs!s4$bi2c4RCa!tA%co").
Qed.

Lemma pf_caseC {RCa1 : RunCtx}  : forall regs mem rom sp w can,
  pfH2 mem sp w can -> w mod 4 = 1 ->
  getr regs 1 = Z_to_bv 64 0x14ca4 -> getr regs 2 = sp -> getr regs 11 = Z_to_bv 64 0 ->
  pf_post regs mem rom sp w.
Proof. ltac2:(KReplay.run1z (kr_t_U9PrintfNext ()) [] "#%%Gp%1p%2p%3p%4p%5p%6p'2g00b9g00c[g006GS10g009kS11g006eS12g007JS13O1O1S14O1S15g005dS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2Q1=g00dGS1>Q!ss&8!sa%?O1S1@pB1000S1AQ1A!sR%NBS1BQ1Bg00diS1Cf6f4f2f1f0O!tc$JS1D!sE%fYS1Ef2g00EoS1FQ!t\%GO2Q1F!tp%3Q1D!s|%7oS1Hf7g00<AS1IQ15!sK'g00=BS1Jg00g9S1K!sA-O2dO3O2g00DRS1LQ1<!s@$!ux%1!s/1!s5/!s2+!vi$MO1S1NO1!um%O!s/%!s$1S1PO2!t|'Q1Hf8Q!tr,!w4,QQ1JQ!tp&Q!tk&f5!s^/9!s^-1!tN&RO1S1S!sa-S!sa&Q!uI$g00<dS1TO2O3g00g\f;f:f9f8f7f6f5!wC'g02D\S1Ug00k<S1Vg00kYS1Wg00Q0S1Xg00mDS1YO1Q!sC$nnS1ZQ1WQ1XQ1YO1O2S1[g00oNS1\g02FKS1]f;O1O3S1^O3S1_g012eS1`!s\-Q!sA%aQ1`Q1[Q1\Q!s[,bQ1VQ1Xg013BS1cO1!s[,VQ1Z!s4$!s<-O2S1d!sV$0YnS1eO1g02H9S1f!sw%O3S1g!t6$d!sY$eO1Q!sB'S1hg00FMS1i!t$$[Q1\O2S1jg016XS1k!tk'k!u2-g0178S1lQ1Pg018cS1mg00?DS1ng00@jS1oQ1TO1Q1mQ1nQ1oQ1PO1S1p!s7%g019CS1qg004kS1r!sO,!s9$LS1sQ!s%3r!y>%t!s,%u!s,%v!s`-!sL$vO1S1w!tG0!yE%3!zL'x!sW1sQ1wO1S1yO1S1z!su3zO1S1{!s<3{O1S1|O1S1}!s?1!s:$~O1S20!tO-QO1S2!si/tO1S22!s7&!s/'g01:iS23g01<OS24!sz'!un%25Q21O3S26!t#-!w#,!s]$=;S27Q26Q1xO3S28!uz1!|v%29!s<1M!s<%:!v34!s%8~!vc&2;O1S2<O1S2=O1S2>O1S2?O1S2@O1S2AO1S2B!sy0!s:%CO1S2D!s?1!s:$EO1S2F!s?1!s:$GO1S2H!s?1!s:$IO1S2J!s?1!s:$KO1S2L!s?1!s:$MO1S2N!s?1!s:$OO1S2P!s?1!s:$!x#$R!s?1!s:$SO1S2T!s?1!s:$U!yA22UO1S2V!s<3VO1S2W!s<3WO1S2XO1g00OdS2YQ1n!}s%!s$_Q1mg01=gS2Zg01?OS2[g01A7S2\!yZ,F!#;M6!s%;1!#:'$2]O1S2^!x~%_O1S2`!s2%aO1S2bO1S2cO!#8X02dO2S2eQ1u!z='4O1S2fO1S2gO3S2hQ1mQ2ZQ2[Q!tm;!#:0&!t'%S2i!t-/jO2S2kQ1yQ26!uq$!ss,2!#;@,S2lQ!|i&Q2:!sO21q!s?$g01B^S2m!tI11Q1:O1S2n!uN-2S2oQ1y!#3r,1!#<#,!#<&1!|G$p!v63qO1S2r!s4's!t`9Q!t[02Q!tS'S2t!tV'u!tV&2dO1S2vO3S2w!sqD2pO1S2x!uD,y!v_$9!tTI!uH%z!tW%{O1S2|!sl%}!v2-2!v5-!s%q!#5+%~O1S30O1S31O1S32O1S33!w+1!s$CS34!s/'5!uqF!t,-2S36!xo034O1S37!ss%8O3S39!viG32!tO':!s~';!s~02^O1S3<!sJ%=O3S3>!s~E!z?$!v5%?!uf-2S3@!wh1!sU-!s2,!{-4!w1%AO1S3BO1S3C!t\%DO1!s$7S3EO3S3F!tu-!}U%3Q24Q25!y}$S3GO3S3H!sK-!|_/2Q!|%'O3S3I!sL'!{?/y!sU'T!sK%J!sB-}!sB2K!sB&!wZ+!vc/!v2?!v%/!v8-!v&%LO1S3MO1S3NO1S3!#G0%S3P!v24!yq'!uf0!#4N$TO2S3Q!#4I'!tU32!{X-3RO1S3SO1S3TO1S3U!s<%V!t,,!vG4!v4+!uyT!xm-!uG>!#3,@!sj$3S!s\'S3W!s1&2S3X!ui+3VO3S3Y!te'Y!t%-!yN%5O3S3Z!uZv2!t}42Q3!#L?7!uiI!vR'!#4D$[O1S3\!sh-2S3]!zW0!vcH2Q!sp%!~f$_O!vf$`!sv'a!#7]N!t['S3b!sf'c!t^T!#3W&S3d!sk'e!|N:!#;M,!#9a'!s$0S3f!vuI3^!s]-2S3g!veU!}w'!|S%h!tM%!#?/%S3j!t$'k!v/UBO1S3lO1S3m!ss%nO1S3oO2S3p!#5N+!sd'1oQ2mQ3UO1S3q!#4L$r!}w,Z!t@-o!vu32q!vW,!#>n,!{n4!#5X'38!t$,!{y4!#7G/!{7?!#5>$t!wH1u!tk-!#A-:!s2k1Q37O1S3v!uq%w!tX-!s$XS3xO3S3y!xLH!un&S3z!s/$2S3{!uq1!s%P2!sPK!u\?S3|!sC=!s$/S3}O3S3~!|qH!#G{,O2S40!#8`>!s2M!#8A'!s$HS41O3S42!w`HCO1S4!#;`$44O1S45!u0%6!zY42!s/-!s21!#B7%47!tP,8!ta39O3S4:!#3kM8O1S4;!si/<!th%=!~m$2O3S4!#CK>3!#I[$2S4?!#6X<!yc'!t~3!t?%@O1S4AO3S4B!xkHl!se-2S4C!#5\/S4D!skA!#D8'2S4E!#5I73o!so%FO3S4G!taD3N!t\/H!#6D:!wB02Q1R!uu'IO1S4J!sh&3S4KO3S4L!ylHM!sj'M!tM'N!tME1!tJ+!sb%O!tE%PO3S4Q!#6eG2Q4;O1S4RO1S4S!ut/T!tM$TO3S4U!u8G4!tX$S4V!si,W!si$RO3S4X!#8CI19O1S4Y!uK,O2S4Z!sn$!uL$[!tYH!sf2\!sf$NO3S4]!sf;2t!sR%^!sR$LO3S4_!sR<{!sR%`!sR$JO3S4a!sR;3:!sR%b!sR$g!#=r<3d!sO%!#AQH3b!sT%dQ!#BgA3`!sO%eQ1yQ!}Q%f!sR<z!sR%gQ1yQ3sO3S4h!sR;!zf$2S4i!tO$vO3S4j!sR<4!sR%!#@s'!#C7<!s%%43O1S4!~{/!s$-S4m!ue,!tn'!#<D'!#9l'!#7t'!#6B'!#5S'!#4K'!#3g'!~z+!}d+!|N+!{d+!{&+!zC+!yd+!yA+!xv/!xa&H!wb/!xL%2F!s:0!x2%D!s:+!wg+!wD+!vy/!vd?!#7I,!v\;!tH/!#DV=lO1S4n!#3U$o!#EgFNO1S4pO1S4!#D\$2S4rQ!#FRP1!#gI%!s$&2S4s!shH4J!sT%t!sTE4OO2S4u!tgT2]!tg1v!}[Ij!sT%w!}2$!ve>2!}[&x!wV$2!ua>V!sO%y!yq5!sx2!~%&z!z-5!tr2_!sO%{!zC2!sO5m!sO%|!sO$B!vVF!#L\$!vQ'}!s^$0!s^@!#VY$O2S4~!w#$}!v$>I!sO$5!#D^@!s5+OO1S5!x1,!s$-S5!w6?q!t4%3!x0C1!#85$54!t]$qQ2=O1S5!#`k=4p!sW%6!sW'<O1S57!sW:3qO2S58!sR';O1S5!#8C:4nO2S5:!{JI8!tT%;!t$'@O1S5<!sW>9!sW%=!sW'?O1S5>!yM>T!sW%?!sW'>O1S5@!zx>!zO%5A!sW$pO3Q2YQ2ZO!#n\c!s$~!s$~Q1mQ1cg01C<!vD+1F!#A^$5BO2S5C!sI+DdS5D!sL02!{o4!#KN-1!sG1!s%72!#OY/S5E!s3/FO!|`8!tJ%3|O1S5GO3S5H!tp+FLS5I!#36:!ta%!#M1$!t1'JO1!$,^$5JO1S5KO2S5L!su+H4S5M!sD$EO1S5N!uj7!up21Q!#Fe,!t3&!#_a,S5PO2S5Q!t1%Q!t+%!sv/!sS1RQ!#`d;2Q4<!t71!sY%SO2S5T!u9+I\S5U!v0$!#t0%5PO2Q!#C2&5V!tW'UQ!#t{$2gO3S5W!s=-!#vZ;!#t^/5X!s}%1!#bg7!y%2!vF%7O1S5!#Gq,S5Z!uC3[O1O3S5\!t]-!#dj'!s:'D!#uf&!tBA2Q!t:/!t73]!sh'!#@t0!t`5^!tG,!v:?!sq+2b!t;5_!vI/2!{-$`!#6D&!t#>!#9o32a!sx'a!t/1bO2!#z7+3vO1S5cO1S5d!u3J1Q!sx3e!sx%!sh<4@!uJ%!#?C&1cQ!}?&!z5'S!$7V%2!s%<45O1!s$62!sv,3QQ1QO2Q2YQ1c!#7X2S5f!#556!$+$32X!uQ1gO5!t0$Yg01KDS5hg01LnS5ig01MNS5jQ28!#;0'4S5k!sT%Q5hg00ZNS5lg01N@S5mQ23Q27Q3GQ1xO3!sZ/n!sZ+Q5lQ!sP+25!sP4o!sP'!s/-2Y!$50$3S5pO3S5qO3S5rO3S5sO3S5tO4g01O2S5u!sQ$eO1Q!$&P%!s6'O3O4O2Q1DQ1jg01P[g01RCS5vg01S<S5wg01UHS5xf;O1g01VhS5y!s2&XGS5zf;!tm%{g01YfQ!uj$[WQ5uQ1U!t;5Q1l!#6%<2Q!#A_6g001fS5|!#<|&g01]IS5}Q!wf$!ux'7Q!$7&8Q1_Q1aO4Q1bO4O3dQ1iQ1BQ1PO2!s1$eQ5lO2S5~!uy$eg01_8g01`]g01bQQ1_O1S60O2Q5lO3dQ!sN-d6Q5|g01eY!sL$g01g?O3!sN&!$8u%!$9?'O2S61!th$!$9R,k!$:@2!{6'W!#5+36!|l0!$'_4!s?&o!sS$s!s:0uQ!#S-%!s:-!$%3/!s:&!#j_$!#6=,UQ!#~0$!#js&!s:&;!s:$=!s:0@!s:$E!s:0Q!#uF/!s?-X!s?;!#s24!s?&a!t}5!#r#5!s?&e!tZ$f!s:0g!sS;k!s?;p!sl$r!s:0!vh$3x!s:0{!s:$}!s:/!#gp$4!sv0!#ez$4!u90!#dL+!s:-?Q!#<p%!s:-C!ts:!#bY$4F!s:0H!s:$K!s:0N!s:$P!s:0!#_L'!s:-!#^u'!s:-!#^A'!s:-!#]m'!s:-!#]U'!s:-!#]='!s:-!#\}/!s:&!x:;!#\S0!s:&e!v@6!#[~'!s:-!#[f'!s:-!x]$!#Zd&!s:&r!tK;s!s?;t!s?;u!s?;v!s?;!#TO/!s:&!#T:/!s:&!#S}/!s:&!#Sh/!s:&!#SS/!s:&!#S>/!s:&!#Rr/!s:&!#RX/!s:%!#RC$5!tZ0!#QI0!s:&4!sN$!#3C/!#Po$!#Pg&!s:&8!s:$!x?0!#P?5!s?&;!sS$<!s:0!|B$!#O]&!s:&!|B$!#O@&!s:&!#O'+!s:&!#Ks%Q!#J2&Q!#ID&Q!#HB+!#GC%Q!#F{+\Q!#>z6!s$~!s$F!#;:'4!#<F'!#=Y%61g01hkQ60Q5}!#<c-!#9nCg!s{-1h!#;p+>Q1nO1g01jPS62Q1nQ26O2S63!#>r%!sF+k2S64Q5{Q1g!#C`'2jQ1yO5Q63!su1Q!sp&gO2S65!sp0Q!sk5dQ1uO5Q65!sk83VO2S66!sk:25Q1T!#9e&O5Q66!tX9:O2S67!sk>!$AK$!sp/7!sp$Cf;f9!$S-$g01lSQ5vQ5wQ5xf<O1Q5y!s,%zf<O1O4f:g01nBS68f;!$Sd$O4Q5tO4f4!tG$BQ1Eg01ooS69Q1<fGO2Q5BO2Q1TO3g00L<S6:g00\`S6;!#GYA!s%%!#S/=5KO2Q!t6%HO2O2Q6:!s5&IO2Q5GO2g020Y!uG,N!uG%!s,$zfN!uG$LfJg0229O4!$Z/$KGS6<Q6:Q5Nf0O2g00LXS6=f0Q5P!t3$1DQ1@fO!$Vw$f1O2S6>O1g00`PS6?Q1?O1S6@O3!$[\$i201ipB1120Q1BQ!t%&Rf0O2Q!s|%S!s|-PQ6>O1Q!se,!s`'!xB%X!t+&AO1S6Bg023hS6C!uV,Q!uV%!s,$zfQ!uV$!tw&!#Ry&O4Q62Q6Ag025GS6DQ1y!sG&4@O2S6EO2!$Zd&6BQ!t'/R!t'%!s,$zfR!t'$P!sb&2dO2Q1u!t''Q6DQ1u!sB'f!sy$!s{9S!s{%!s,$zfS!s{$Q!u$'X!u$0Q!t{/5[!s{>T!s{%!s,$zfT!s{$R!t\'j!s{<fO!sz+!wm&]fP!yl$fPQ5^!wm'!t;2V!t;%!s,$zfV!t;$T!tt'_!u8>`!u8>W!s{%!s,$zfW!s{$U!s_'b!w2=5c!s{%S6F!s~8X!s~%!s,$zfX!s~$V!sb'e!s~+!sc9Y!sc%!s,$zfY!sc$WQ6E!vm;S!vm21TfT!{\%Tg026OQ1Q!~`$;O1!sP%g026lS6GQ1Yg027MS6H!tL,[!tL%!s,$zf[O1O4S6IfYQ68fZfWfVfUO4S6JO3S6KQ5kQ5sg029;S6LQ5jfVQ1QQ5ip-!}=$2Yg00PDS6M!#98$6M!}x$^kQ1B!~1%Ng00QnS6OQ1B!sB$_IS6Pg00S0S6Q!s;'S[S6Rg00T:S6SQ6Sg00TZS6Tg00RLQ!sN&Q6RQ!sD$Q!s?$U:S6U!sB;^S6V!#46$VIS6WQ1BQ5]O2g00VlS6Xg00_mQ1BQ13O2S6YO4g00WSS6ZO7g00a!s~8f3O6O7S6[Q6?Q6SO1Q!tN9Q!tI$Q!tD%1TO2S6\Q!tB$a2S6]!sB$Y!sE'QO2O3O4Q6ZO7O8g00XZ!sz,!sb$^g00Y<f0f2!#Q%,0Znf0f2!#QC&g00[Z!t=%f1O3O4S6_i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__p!s4%5!x\&!~++0O2!xL%`!zN%Q6;f1!uB%2!#6n,4!s+$5f0Q6:fW!~Y$fWf6O3S6ai267__arith!tN$6g00D4S6b!#;B$Q!#:t%3O!s~%Q!$l9$B!uv'2:bS6cf0!v~&dQ5iO3i271z!u$$7!#U#&iO2!st%!zw$!sn&S6eg02;?S6f!{6%!t8&fSO4O6!t1%Q6cQ6e!t,$!t&$eO6Q6HQ!|8%JQ5kO4eQ!|q$Q6KQ5nQ5rQ6LQ5mfV!u/+5l!|5+Q!|0/Q6NQ!{w&Q6P!yY9!y{K\Q6XQ!yk3!$ZV&!yp-Q6^Q6_!xz%!xn%!xe%!x]%!xU1!xD1!ss+!xI6Q6a!x+%Q!x#8!sa'!x+4<iS6gQ6d!vC$O!tS%7S6h!{H$!wu'!sd0S6iQ!wu%!t'1!wz1g!w}$i!w}$!t&&!x#3n!x#1oQ5qg02=G!x%%!wy~!wy2Y!wa_f1!wTH!vI&!vv'fV!vi&jfS!vR3j!vR15!vR0oO4eS6k!vU1pQ!s82!#JU%Q6kg02?0!s?%O2O6!s$'i286Pcan65!uK$8i295Pcan0!s5$9i2:5Plbf!s5%:i2;6Plock!s6%;i2<5Pbsz!s5%<i2=3Pw!s3%=i2>6Pwpos!s6%>i2?6Pwend!s6%?i2@7Pflag!sG&@i2A5Pgot!s5%Ai2B5Pimg!w4%Bi2C!s5$!wI%Ci2D5Pst!tW&Di2E6PspHi!s6%Ei2F6PspLo!s6%Fi2G5Psp17!s5$Gf?f>f=f<!$vI33!$zh%@i2H!sW$6i2I5!sp$i2J5!t1$i2K4Pstki2L!t`$1i2M!s/$2i2N4Pgoti2O6!uQ%i2P5!uk$i2Q5!v+$i2R2Pwi2S4Pbszi2T5!vo$i2U4Plbfi2V4Pcani2W!w^%4n5000001!s'%1@112H12I12J12K12L12M12N12O12P12Q12R12S12T12U12V12WOKi2X3R1!#9/$Xi2Y2R2!s2$Yi2Z2R!s>%Zi2[3Hw!w4%[i2\2PH!s2$\i2]3can!s3$]i2^1w!s1$^i2_2sp!s2$_i2`3rom!s3$`i2a3me!s3%ai2b4regs!s4$bi2c4RCa!tA%co").
Qed.

Lemma pf_caseD {RCa1 : RunCtx}  : forall regs mem rom sp w can,
  pfH2 mem sp w can -> w mod 4 = 3 ->
  getr regs 1 = Z_to_bv 64 0x14ca4 -> getr regs 2 = sp -> getr regs 11 = Z_to_bv 64 0 ->
  pf_post regs mem rom sp w.
Proof. ltac2:(KReplay.run1z (kr_t_U9PrintfNext ()) [] "#%%Cp%1p%2p%3p%4p%5p%6p'2g00b9g00c[g006GS10g009kS11g006eS12g007JS13O1O1S14O1S15g005dS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2Q1=g00dGS1>Q!ss&8!sa%?O1S1@pB1000S1AQ1A!sR%NBS1BQ1Bg00diS1Cf6f4f2f1f0O!tc$JS1D!sE%fYS1Ef2g00EoS1FQ!t\%GO2Q1FQ11!ts+HO3Q1D!t+%7oS1If7g00<AS1JQ15!sS$3O1g00=BS1Kg00g9S1L!sA-O2dO3O2g00DRS1MQ1<!s@$!v$%1!s/1!s5/!s2+!vq$NO1S1OO1!tc%P!s/%!s$1S1QO2!t|'Q1If8Q!tr,!w<,RQ1KQ!tp&R!tk&f5!s^/9!s^-1!tN&SO1S1T!sa-T!sa&Q!uI$g00<dS1UO2O3g00g\f;f:f9f8f7f6f5!wK'g02IgS1Vg00k<S1Wg00kYS1Xg00Q0S1Yg00mDS1ZO1Q!sC$nnS1[Q1XQ1YQ1ZO1O2S1\g00oNS1]g02KVS1^f;O1O3S1_O3S1`g012eS1a!s\-Q!sA%bQ1aQ1\Q1]Q!s[,cQ1WQ1Yg013BS1dO1!s[,WQ1[!s4$!s<-O2S1e!sV$0YnS1fO1g02MDS1g!sw%O3S1h!t6$e!sY$fO1Q!sB'S1ig00FMS1j!t$$\Q1]O2S1kg016XS1l!tk'l!u2-g0178S1mQ1Qg018cS1ng00?DS1og00@jS1pQ1UO1Q1nQ1oQ1pQ1QO1S1q!s7%g019CS1rg004kS1s!sO,!s9$LS1tQ!s%3s!y>%u!s,%v!s,%w!s`-!sL$wO1S1x!tG0HO1S1y!sM1tQ1xO1S1zO1S1{!sk3{O1S1|!s<3|O1S1}O1S1~!s?1}O1S20O1S2!tE/RO1S22!sP-uO1S23!s7&!s/'g01:iS24g01<OS25!sz'!ud%26Q22O3S27!t#-!vu,!s]$=;S28Q27Q1yO3S29!sP-!~H&1S2:!s<1N!s<%;!v34!s%720!~#&2<O1S2=O1S2>O1S2?O1S2@O1S2AO1S2BO1S2C!sy0!s:%DO1S2E!s?1!s:$FO1S2G!s?1!s:$HO1S2I!s?1!s:$JO1S2K!s?1!s:$LO1S2M!s?1!s:$NO1S2O!s?1!s:$PO1S2Q!s?1!s:$!x#$S!s?1!s:$TO1S2U!s?1!s:$V!yA22VO1S2W!s<3WO1S2X!s<3XO1S2YO1g00OdS2ZQ1o!}i%!s$_Q1ng01=gS2[g01?OS2\g01A7S2]!yZ,F!#;K6!s%;1!#:%$2^O1S2_!x~%`O1S2a!s2%bO1S2cO1S2dO!#8N02eO2S2fQ1v!z='4O1S2gO1S2hO3S2iQ1nQ2[Q2\Q!tm;!#9~&!t'%S2j!t-/kO2S2lQ1zQ27!uq$!ss,26!#;6+S2mQ!|i&Q2;!sO21r!s?$g01B^S2n!tI11Q1:O1S2o!uN-2S2pQ1z!uI'1!#;c,1!#;x3;O1S2q!v63rO1S2s!s4't!t`9Q!t[02Q!tS'S2u!tV'v!tV&2eO1S2wO3S2x!sqD2qO1S2y!uD,z!v_$:!tTI!uH%{!tW%|O1S2}!sl%~!v2-2!v5-!s%q!#5+$30O1S3!s0$2O1S33O1S34!w+1!s$CS35!s/'6!uqF!t,-2S37!xo035O1S3!#D8$39O3S3:!viG33!tO';!s~'<!s~02_O1S3=!sJ%>O3S3?!s~E!z?$!v5%@!uf-2S3A!wh1!sU-!s2,!{-4!w1%BO1S3CO1S3D!t\%EO1!s$7S3FO3S3G!tu-!}U%4Q25Q26!y}$S3HO3S3I!sK-!|_/2Q!|%'O3S3J!sL'!{?/z!sU'U!sK%K!sB-~!sB2L!sB&!wZ+!vc/!v2?!v%/!v8-!v&%MO1S3NO1S3OO1S3!#F~%S3Q!v24!yq'!uf0!#4N$UO2S3R!#4I'!tU32!{X/SO1S3TO1S3UO1S3V!s<%W!t,,!vG4!v4+!uyT!xm/!uG=!#3,@!sj$3T!s\'S3X!s1&2S3Y!ui+3WO3S3Z!te'Z!t%-!yN%6O3S3[!uZv2!t}42Q3!#L57!uiI!vR'!#4D$\O1S3]!sh-2S3^!zW0!vcH2Q!sp%!~f$`O!t%$a!sv'b!#7]N!t['S3c!sf'd!t^T!#3W&S3e!sk'f!|N:!#;M,!#9a'!s$0S3g!vuI3_!s]-2S3h!veU!}w'!|S%i!tM%!#?/%S3k!t$'l!v/UCO1S3mO1S3n!ss%oO1S3pO2S3q!#5N+!sd'1pQ2nQ3VO1S3r!#4L$s!}w,[!t@-p!vu32r!vW,!#>n,!{n4!#5X'39!t$,!{y4!#7G/!{7?!#5>$u!wH1v!tk-!#A-:!s2k1Q38O1S3w!uq%x!tX-!s$XS3yO3S3z!xLH!un&S3{!s/$2S3|!uq1!s%P2!sPK!u\?S3}!sC=!s$/S3~O3S40!|qH!#G{,O2S41!#8`>!s2M!#8A'!s$HS42O3S4!}-IDO1S44!s]%5O1S46!u0%7!zY42!s/-!s21!#B7%48!tP,9!ta3:O3S4;!#3kM8O1S4<!si/=!th%>!~m$3O3S4!#CK>3!#I[$2S4@!#6X<!yc'!t~3!t?%AO1S4BO3S4C!xkHm!se-2S4D!#5\/S4E!skA!#D8'2S4F!#5I73p!so%GO3S4H!taD3O!t\/I!#6D:!wB02Q1S!uu'JO1S4K!sh&3S4LO3S4M!ylHN!sj'N!tM'O!tME1!tJ+!sb%P!tE%QO3S4R!#6eG2Q4<O1S4SO1S4T!ut/U!tM$UO3S4V!u8G4!tX$S4W!si,X!si$SO3S4Y!#8CI19O1S4Z!uK,O2S4[!sn$!uL$\!tYH!sf2]!sf$OO3S4^!sf;2u!sR%_!sR$MO3S4`!sR<|!sR%a!sR$KO3S4b!sR;3;!sR%c!sR$h!#=r<3e!sO%!#AQH3c!sT%eQ!#BgA3a!sO%fQ1zQ!}Q%g!sR<{!sR%hQ1zQ3tO3S4i!sR;!zf$2S4j!tO$wO3S4k!sR<5!sR%!#@s'!#C7<!s%%44O1S4!~{/!s$-S4n!ue,!tn'!#<D'!#9l'!#7t'!#6B'!#5S'!#4K'!#3g'!~z+!}d+!|N+!{d+!{&+!zC+!yd+!yA+!xv/!xa&I!wb/!xL%2G!s:0!x2%E!s:+!wg+!wD+!vy/!vd?!#7I,!v\;!tH/!#DV=mO1S4o!#3U$p!#EgFOO1S4qO1S4!#D\$2S4sQ!#FRP1!#gI%!s$&2S4t!shH4K!sT%u!sTE4PO2S4v!tgT2^!tg1w!}[Ik!sT%x!}2$!ve>2!}[&y!wV$3!ua>W!sO%z!yq5!sx2!~%&{!z-5!tr2`!sO%|!zC2!sO5n!sO%}!sO$C!vVF!#L\$!vQ'~!s^$!w6A!#VY$O2S50!w#$~!v$>J!sO%!#D^@!s5+PO1S52!x3-!s$+S5!w6?r!t4%4!x0C1:!sO%5!t]$rQ2>O1S5!#`k=4q!sW%7!sW'=O1S58!sW:3rO2S59!sR'<O1S5!#8C:4oO2S5;!{JI8!tT%<!t$'AO1S5=!sW>9!sW%>!sW'@O1S5?!yM>U!sW%@!sW'?O1S5A!zx>!zO%5B!sW$qO3Q2ZQ2[O!#n\c!s$~!s$~Q1nQ1dg01C<!vD+1F!#A^$5CO2S5D!sI+DdS5E!sL02!{o4!#KN-1!sG1!s%72!#OY/S5F!s3/GO1!s$9Q1FQ3}O1S5HO3S5I!tp+FLS5J!#36:!ta%!#M1$!t1'KO1!$,\$5KO1S5LO2S5M!su+H4S5N!sD$FO1S5O!uj7!up21Q!#Fe,!t3&!#_a,S5QO2S5R!t1%Q!t+%!sv/!sS1SQ!#`d;2Q4=!t71!sY%TO2S5U!u9+I\S5V!v0$!#t0%5QO2Q!#C2&5W!tW'VQ!#t{$2hO3S5X!s=-!#vZ;!#t^/5Y!s}%1!#bg7!y%2!vF%8O1S5!#Gq,S5[!uC3\O1O3S5]!t]-!#dj'!s:'E!#uf&!tBA2Q!t:/!t73^!sh'!#@t0!t`5_!tG,!v:?!sq+2c!t;5`!vI/2!{-$a!#6D&!t#>!#9o32b!sx'b!t/1cO2!#z7+3wO1S5dO1S5e!u3J1Q!sx3f!sx%!sh<4A!uJ%!#?C&1dQ!}?&!z5'T!$7T%2!s%<46O1!s$62!sv,3RQ1RO2Q2ZQ1d!#7X2S5g!#556!$+$4Y!uQ1hO5!t0$Zg01KDS5ig01LnS5jg01MNS5kQ29!#;0'4S5l!sT%Q5iQ!sJ$N@S5mQ24Q28Q3HQ1yO3!sU/n!sU+g00ZNS5oQ!sU+26!sU4p!sU'!s/-2Z!$4~$3S5qO3S5rO3S5sO3S5tO3S5uO4g01O2S5v!sQ$fO1Q!$&P%!s6'O3O4O2Q1DQ1kg01P[g01RCS5wg01S<S5xg01UHS5yf;O1g01VhS5z!s2&XGS5{f;!tm%|g01YfQ5og01[WQ5vQ1V!t;5Q1m!#6%<2Q!#A_6g001fS5}!#<|&g01]IS5~Q!wf$!ux'7Q!$6x8Q1`Q1bO4Q1cO4O3dQ1jQ1BQ1QO2!s1$fQ5oO2S60!uy$fg01_8g01`]g01bQQ1`O1S61O2Q5oO3dQ!sN-d6Q5}g01eY!sL$g01g?O3!sN&!$8k%!$95'O2S62!th$!$9H,l!$:62!{6'X!#5+37!|l0!$'_4!s?&p!sS$t!s:0vQ!#S-%!s:-!$%3/!s:&!#j_$!#6=,VQ!#~0$!#js&!s:&<!s:$>!s:0A!s:$F!s:0R!#uF/!s?-Y!s?;!#s24!s?&b!t}5!#r#5!s?&f!tZ$g!s:0h!sS;l!s?;q!sl$s!s:0!vh$3y!s:0|!s:$~!s:/!#gp$42!s:0!vh$4!u90!#dL+!s:-@Q!#<p%!s:-D!ts:!#bY$4G!s:0I!s:$L!s:0O!s:$Q!s:0!#_L'!s:-!#^u'!s:-!#^A'!s:-!#]m'!s:-!#]U'!s:-!#]='!s:-!#\}/!s:&!x:;!#\S0!s:&f!v@6!#[~'!s:-!#[f'!s:-!x]$!#Zd&!s:&s!tK;t!s?;u!s?;v!s?;w!s?;!#TO/!s:&!#T:/!s:&!#S}/!s:&!#Sh/!s:&!#SS/!s:&!#S>/!s:&!#Rr/!s:%!#RX0!s:&!{1$5!tZ0!#QI0!s:&5!sN$!#3C/!#Po$!#Pg&!s:&9!s:$!x?0!#P?5!s?&<!sS$=!s:0!|B$!#O]&!s:&!|B$!#O@&!s:&!#O'+!s:&!#Ks%Q!#J2&Q!#ID&Q!#HB+!#GC%Q!#F{+]Q!#>z6!s$~!s$F!#;:'4!#<F'!#=Y%62g01hkQ61Q5~!#<c-!#9nCh!s{-1i!#;p+>Q1oO1g01jPS63Q1oQ27O2S6!#>r&!sF+k2S65Q5|Q1h!#C`'2kQ1zO5Q6!su2Q!sp&hO2S66!sp0Q!sk5eQ1vO5Q66!sk83WO2S67!sk:26Q1U!#9e&O5Q67!tX9;O2S68!sk>!$AK$!sp/8!sp$Cf;f9!$R|$g01lSQ5wQ5xQ5yf<O1Q5z!s,%{f<O1O4f:g01nBS69f;!$SZ$O4Q5uO4f4!tG$BQ1Eg01ooS6:Q1<fGO2Q5CO2Q1UO3g00L<S6;g00\`S6<!#GYA!s%%!#S/=5LO2Q!t6%HO2O2Q6;!s5&IO2Q5HO2g020Y!uG,N!uG%!s,${fN!uG$LfJg0229O4!$Z,$KGS6=Q6;Q5Of0O2g00LXS6>f0Q5Q!t3$1DQ1@fO!$Vm$f1O2S6?O1g00`PS6@Q1?O1S6AO3!$[Z$i201ipB1120Q1BQ!t%&Sf0O2Q!s|%T!s|-PQ6?O1Q!se,!s`'!xB%Y!t+&BO1S6Cg023hS6D!uV,Q!uV%!s,${fQ!uV$!tw&!#Ry&O4Q63Q6Bg025GS6EQ1z!sG&4AO2S6FO2!$ZZ&6CQ!t'/R!t'%!s,${fR!t'$P!sb&2eO2Q1v!t''Q6EQ1v!sB'g!sy$!s{9S!s{%!s,${fS!s{$Q!u$'Y!u$0Q!t{/5\!s{>T!s{%!s,${fT!s{$R!t\'k!s{<fO!sz+!wm&^fP!yl$fPQ5_!wm'!t;2V!t;%!s,${fV!t;$T!tt'`!u8>a!u8>W!s{%!s,${fW!s{$U!s_'c!w2=5d!s{%S6G!s~8X!s~%!s,${fX!s~$V!sb'f!s~+!sc9Y!sc%!s,${fY!sc$WQ6F!vm;S!vm21UfT!{\%Tg026OQ1R!~`$;O1!sP%g026lS6HQ1Zg027MS6I!tL,[!tL%!s,${f[O1O4S6JfYQ69fZfWfVfUO4S6KO3S6LQ5lQ5tg029;S6MQ5kfVQ1RQ5jp-!}=$2Zg00PDS6N!#98$6N!}x$^kQ1B!~1%Og00QnS6PQ1B!sB$_IS6Qg00S0S6R!s;'S[S6Sg00T:S6TQ6Tg00TZS6Ug00RLQ!sN&Q6SQ!sD$Q!s?$U:S6V!sB;^S6W!#46$VIS6XQ1BQ5^O2g00VlS6Yg00_mQ1BQ13O2S6ZO4g00WSS6[O7g00aU!s~7f3O6O7S6\Q6@Q6TO1Q!tN9Q!tI$Q!tD%1UO2S6]Q!tB$a2S6^!sB$Z!sE'RO2O3O4Q6[O7O8g00XZ!sz,!sb$_g00Y<f0f2!#Q%,0Znf0f2!#QC&g00[Z!t=%f1O3O4S6`i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__p!s4%5!x\&!~++0O2!xL%a!zN%Q6<f1!uB%2!#6n,4!s+$5f0Q6;fW!~Y$fWf6O3S6bi267__arith!tN$6g00D4S6c!#;B$Q6<Q1H!#Zg$!$l2$B!uq'2:bS6df0!vy&eQ5jO3i271z!t{$7!#Tz&jO2S6f!sr%!zu$!sq&S6gg02;?S6h!{4%1HfSO4O6!t/%Q6dQ6g!t'$!t$$eO6Q6IQ!|1%KQ5lO4eQ!|j$Q6LQ5nQ5sQ6MQ5mfV!#>Z'!|--Q!|%/Q6OQ!{p&Q6Q!yR9!ytK]Q6YQ!yd3!$ZO&!yi-Q6_Q6`!xs%!xg%!x^%!xV%!xN1!x=1!ss+!xB6Q6b!w}%Q!wx3!s\'!w}4<iS6iQ6eO1S6j!vy$!wv&!wk/!sd0S6kQ!wk%!#BR&!wp2i!ws$k!ws$!w=$!wu5n!wu1pQ5rg02=G!ww%5o!wo~!wo0Z!wW_f1!wJHH!w5+Q6j!~w$!w$'0Q1EfV!vs&lfS!va3l!va+oO3eO5!va0pO4eS6m!vd1qQ!s82!#JS%Q6mg02?0!s?%O2O6!s$'i286Pcan65!td$8i295Pcan0!s5$9i2:5Plbf!s5%:i2;6Plock!s6%;i2<5Pbsz!s5%<i2=3Pw!s3%=i2>6Pwpos!s6%>i2?6Pwend!s6%?i2@7Pflag!sG&@i2A5Pgot!s5%Ai2B5Pimg!wC%Bi2C!s5$!v\%Ci2D5Pst!tW&Di2E6PspHi!s6%Ei2F6PspLo!s6%Fi2G5Psp17!s5$Gf?f>f=f<!$v=33!$zd%@i2H!sW$6i2I5!sp$i2J5!t1$i2K4Pstki2L!t`$1i2M!s/$2i2N4Pgoti2O6!uQ%i2P5!uk$i2Q5!v+$i2R2Pwi2S4Pbszi2T5!vo$i2U4Plbfi2V4Pcani2W!w^%4n5000001!s'%1@112H12I12J12K12L12M12N12O12P12Q12R12S12T12U12V12WOKi2X3R1!#9,$Xi2Y2R2!s2$Yi2Z2R!s>%Zi2[3Hw!w4%[i2\2PH!s2$\i2]3can!s3$]i2^1w!s1$^i2_2sp!s2$_i2`3rom!s3$`i2a3me!s3%ai2b4regs!s4$bi2c4RCa!tA%co").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Theorem printf0_buffered2 {RCa1 : RunCtx}  : forall regs mem rom (sp : word) (w can : Z),
  pfH2 mem sp w can ->
  getr regs 1 = Z_to_bv 64 0x14ca4 -> getr regs 2 = sp -> getr regs 11 = Z_to_bv 64 0 ->
  exists regs' mem',
    msteps (run_segments RSEGS rc_inp rc_sp rc_mb) (mkst regs (Z_to_bv 64 0x14d50) mem rom) (mkst regs' (Z_to_bv 64 0x14ca4) mem' rom)
    /\ keeps_cs regs regs'
    /\ frame_mod mem mem' [(Z_to_bv 64 (bv_unsigned sp - 1056), 1056); (Z_to_bv 64 0x24000, 4);
                          (Z_to_bv 64 0x24028, 8); (Z_to_bv 64 w, 2)]
    /\ rdn (run_segments RSEGS rc_inp rc_sp rc_mb) mem' (Z_to_bv 64 w) 2 = Some [Z_to_bv 8 0x30; Z_to_bv 8 0x0a]
    /\ rdn (run_segments RSEGS rc_inp rc_sp rc_mb) mem' (Z_to_bv 64 0x24028) 8 = Some (word_to_le_bytes 8 (Z_to_bv 64 (w + 2)))
    /\ rdn (run_segments RSEGS rc_inp rc_sp rc_mb) mem' (Z_to_bv 64 0x24000) 4 = Some (word_to_le_bytes 4 (Z_to_bv 64 5)).
Proof.
  intros regs mem rom sp w can PH R1 R2 R11.
  destruct (mod4_cases w) as [H0|[H1|[H2|H3]]].
  - exact (pf_caseA regs mem rom sp w can PH H0 R1 R2 R11).
  - exact (pf_caseC regs mem rom sp w can PH H1 R1 R2 R11).
  - exact (pf_caseB regs mem rom sp w can PH H2 R1 R2 R11).
  - exact (pf_caseD regs mem rom sp w can PH H3 R1 R2 R11).
Qed.


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma zero_lines_snoc : forall k, Spec.zero_lines (S k) = Spec.zero_lines k ++ [Z_to_bv 8 48; Z_to_bv 8 10].
Proof.
  induction k as [|k IH]; [reflexivity|].
  change (Spec.zero_lines (S (S k))) with (Z_to_bv 8 48 :: Z_to_bv 8 10 :: Spec.zero_lines (S k)).
  rewrite IH at 1. reflexivity.
Qed.

Theorem printf0_next {RCa1 : RunCtx}  : printf0_next_stmt.
Proof.
  intros regs mem rom sp can k PP SO Hk R1 R2 R11.
  destruct PP as [P16 Plo Phi Pstk Pimg Pgot Pcan Pcan64]. unfold PF1_FR in *.
  destruct SO as [Sk F1 F2 F3 F4 F5 F6 F7 F8 F9 F10 F11 F12 F13 FB].
  pose proof (u64_range sp) as Hsp.
  set (w := 0x94920 + 2 * Z.of_nat k) in *.
  assert (Hw : 0x94920 <= w <= 0x94d1e) by (subst w; lia).
  assert (PH : pfH2 mem sp w can).
  { constructor; try assumption; try lia.
    - intros i Hi. apply Pimg. lia.
    - intros i Hi. apply Pimg. lia. }
  destruct (printf0_buffered2 regs mem rom sp w can PH R1 R2 R11) as (regs' & mem' & Hms & Hcs & Hfm & Hb & Hwp & Hfl).
  exists regs', mem'. split; [exact Hms|]. split; [exact Hcs|].
  (* [comment removed for export] *)
  assert (OUT : forall a : word, outside a (so_regions sp) ->
                  outside a [(Z_to_bv 64 (bv_unsigned sp - 1056), 1056); (Z_to_bv 64 0x24000, 4);
                             (Z_to_bv 64 0x24028, 8); (Z_to_bv 64 w, 2)]).
  { intros a Ha. unfold so_regions, PF1_FR in Ha. cbn [outside] in Ha |- *. unfold in_rng in *.
    rewrite !u64_lit in Ha by lia. rewrite !u64_lit by lia. lia. }
  split; [eapply frame_mod_weaken; [exact OUT | exact Hfm]|].
  (* [comment removed for export] *)
  assert (KEEP : forall a n bs, rdn (run_segments RSEGS rc_inp rc_sp rc_mb) mem (Z_to_bv 64 a) n = Some bs ->
                   0x24000 <= a -> a + Z.of_nat n <= 0x94d20 ->
                   (a + Z.of_nat n <= 0x24000 \/ 0x24004 <= a) -> (a + Z.of_nat n <= 0x24028 \/ 0x24030 <= a) ->
                   (a + Z.of_nat n <= w \/ w + 2 <= a) ->
                   rdn (run_segments RSEGS rc_inp rc_sp rc_mb) mem' (Z_to_bv 64 a) n = Some bs).
  { intros a n bs Hr A1 A2 A3 A4 A5. rewrite <- Hr. apply (frame_mod_rdn (run_segments RSEGS rc_inp rc_sp rc_mb) mem mem' _ n (Z_to_bv 64 a) Hfm).
    - intros i Hi. rewrite u64_lit by lia. cbn [outside]. unfold in_rng. rewrite !u64_lit by lia. lia.
    - rewrite u64_lit by lia. lia. }
  constructor.
  - lia.
  - exact Hfl.
  - apply KEEP; [exact F2 | cbn; lia ..].
  - apply KEEP; [exact F3 | cbn; lia ..].
  - apply KEEP; [exact F4 | cbn; lia ..].
  - rewrite Hwp. do 3 f_equal. subst w. lia.
  - apply KEEP; [exact F6 | cbn; lia ..].
  - apply KEEP; [exact F7 | cbn; lia ..].
  - apply KEEP; [exact F8 | cbn; lia ..].
  - apply KEEP; [exact F9 | cbn; lia ..].
  - apply KEEP; [exact F10 | cbn; lia ..].
  - apply KEEP; [exact F11 | cbn; lia ..].
  - apply KEEP; [exact F12 | cbn; lia ..].
  - apply KEEP; [exact F13 | cbn; lia ..].
  - rewrite zero_lines_snoc, length_app. cbn [length].
    apply rdn_app_Z; [ | | lia | rewrite zero_lines_length; lia].
    + apply KEEP; [exact FB | lia | rewrite zero_lines_length; lia ..].
    + rewrite zero_lines_length. replace (0x94920 + Z.of_nat (2 * k)) with w by (subst w; lia). exact Hb.
Qed.

Theorem printf0_next_rz {RCa1 : RunCtx}  : printf0_next_rz_stmt.
Proof. exact (printf0_next_rz_of printf0_next). Qed.
