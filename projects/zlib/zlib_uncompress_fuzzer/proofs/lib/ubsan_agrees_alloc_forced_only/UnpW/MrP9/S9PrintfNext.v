(* reloc-zl14c *)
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
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import SrcO_zlib_zlib_uncompress_fuzzer_repro.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import
  WsegFast PropExec CatExec CatSim SeqExec StoreOk Frame StreamSim SymExec SymExec2 SymExec2Sound SymRun SymDrive
  RefMemcpyLib AgentLib.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import SymAux RefPrintfLib LibTail.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW Require S9PrintfBufBase. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Spec.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.MrP9 Require Import S9SoDefs.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_S9PrintfNext () := KReplay.lz_vm "#$BfC99OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libNubsan_agrees_alloc_forced_only4UnpW?S9PrintfBufBase>regs_ok_by_idxC:!tDx4MrP9<!tI'Next5pf_srI47Corelib4Init9Datatypes3nat00C!sE15Peano2ltK!s]@2!sEA1!tC25Logic2eq00I45stdpp9bitvector;definitions2bv00!t&,7Numbers7BinNums1N!tH/!sD38positive!sKI3C8!wOs8PropExec4getr!vy,5Lists7ListDef3nth!toG1!z^~!z^/9allregs32K!wcD1!wc>Z!sD/!xf-4Tru!uDx8SymExec23SX26edenotI!t4~SX24expr00K!t4~!t4+1!z_u7SeqExec9getr_zeroC!wx78eq_ind_rC!y#@7Z_to_bvC56Stdlib6ZArith6BinInt1Z6of_nat!t223Nat3sub!ya@2K!#3I:!y_~!y_$2evC;!#7I~!#7I-Entry7ev_junkI!|L=0C4!w&&9micromega;ZifyClasses;rew_iff_rev!sm83and00!sA3!#8<%e00!x2<2le!sB>t!tfB9and_morph!sOB5mkrelI!y%?!tr44Znat5Nat2Z6inj_!tx5!sH4!#:v<4list01I!tu5:ZM!u$,!s}$!y%$!vl4!sr30K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula05!sh6=Ring!t}+7!sQ'!yU7!su%5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203K!uOA!smJ5!v]<8B!u'&C!yN@CZ!sT$Checker_sou!w:?bool!#A=-!sF81!t@A=!t@0C!z&<4find!}RB7!#3c%!~f<3add!~>Eapp!}V>8inj_succ!sJ>9is_nonneg!|i@2!zMF8!yzE!#Fc<6option!t78!sk23!tZF3I!#>#s6RunCtx!s,&00C4ELinuxProcessSemantics5Riscv7Prelude5bvmapI!umC0I!#L1~!#L1-4pfH2!#:;=6modulo!#@5@4BvWf!#N4~!#N4/7pf_case!#OM~!#OM0dirsAC!w{;3fs!#G;~3SX29sym_state00!t9~3SX28sideco!#@Z5!#5v,prod!tX~!tX%7scripts00!xX~!xX14re!xW?snd!uj~3SX26kentry!ui~!ui4carAK!xXA1K!{E~!{E11!#DmA2!#P#~!#P#'!t4~!t4-3K!#9&?5Instr5aluop01!sRN:!zc~!zc$s!zc&K!t6~!t6-!z=~!z=$5saddr!#YpA3K!~X~!~X-5!t6~!t6/6!t6~!t6/7!t6~!t6/4!t6~!t6/!zK~!zK$!#<n+1!#KfA2!~qG;branch_!sx'!sXR!#5_~!#=z/!#\b~!vu%ym_exec!#Hv:?!s<23Run<run_segments!#=$t5WorldVSrcO_!sk$!sp9_repro1M?loaded!t_,!#LB{rc_inp!t-|5rc_s!t,~rc_mb!#KU~!#KU3fuel!t?~!t?18pf_stops!#u>~!#u>3kn!wwvSymAux;log_covered!uJ~!uJ1:pf_regions!#4%~SX25s_log!v\|9same_reg!u>~!u>$6s!t4%!u?t<RefMemcpyLib<callee_saved!w`~!w`$carry!#\sC!#s,u8SymDrive5krea!u^v=!u^'Sound4SX2S9scs_denot!|s~!|s13pfE!#\%@;bv_unsigned!|1yRun6stk_ok!#6-~!#6-0PF_FR!$%4}3rdn!#@WJ>Riscv!sE+@word_to_le_bytes!#hB<pow!|&,!$&@06Forall02!zx~!zx,8sc!zw&!#4&w!x#%Lib7bt_and3!v1=eqb!tR~fLib:mod4_shift!#\w;4neg!tV~!tV$9!v&&_0!xrC1!#e_~!#e_4B!#aD~!#aD3B!#_o~!#_o3B!vi~!vi6C!vi~!vi5C!vi~!vi5C!vi~!vi6D!vi~!vi5D!vi~!vi5D".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Existing Instance PropExec.fx0.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Import SX2. Import SX2S.

Abbreviation RSEGS := SrcO_zlib_zlib_uncompress_fuzzer_repro.M.loaded_segments.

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
  Pimg1  : forall i, 0x10000 <= i < 0x21c30 -> mem (Z_to_bv 64 i) = None;
  Pimg2  : forall i, 0x21c38 <= i < 0x22000 -> mem (Z_to_bv 64 i) = None;
  Pgot   : rdn (run_segments RSEGS rc_inp rc_sp rc_mb) mem (Z_to_bv 64 0x21c30) 8 = Some (word_to_le_bytes 8 (Z_to_bv 64 0x93218));
  Pflags : rdn (run_segments RSEGS rc_inp rc_sp rc_mb) mem (Z_to_bv 64 0x22d60) 4 = Some (word_to_le_bytes 4 (Z_to_bv 64 5));
  Pwend  : rdn (run_segments RSEGS rc_inp rc_sp rc_mb) mem (Z_to_bv 64 0x22d80) 8 = Some (word_to_le_bytes 8 (Z_to_bv 64 0x93a80));
  Pwpos  : rdn (run_segments RSEGS rc_inp rc_sp rc_mb) mem (Z_to_bv 64 0x22d88) 8 = Some (word_to_le_bytes 8 (Z_to_bv 64 w));
  Pw     : 0x93680 <= w <= 0x93a7e;
  Pbsz   : rdn (run_segments RSEGS rc_inp rc_sp rc_mb) mem (Z_to_bv 64 0x22dc0) 8 = Some (word_to_le_bytes 8 (Z_to_bv 64 1024));
  Plock  : rdn (run_segments RSEGS rc_inp rc_sp rc_mb) mem (Z_to_bv 64 0x22dec) 4 = Some (word_to_le_bytes 4 (Z_to_bv 64 4294967295));
  Plbf   : rdn (run_segments RSEGS rc_inp rc_sp rc_mb) mem (Z_to_bv 64 0x22df0) 4 = Some (word_to_le_bytes 4 (Z_to_bv 64 4294967295));
  Pcan   : rdn (run_segments RSEGS rc_inp rc_sp rc_mb) mem (Z_to_bv 64 0x93218) 8 = Some (word_to_le_bytes 8 (Z_to_bv 64 can));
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
                          | 0 => ELit 0 | 1 => ELit 0x14c78 | 2 => EVar 0 | 11 => ELit 0
                          | _ => EVar (3 + i) end)%nat (seq 0 32)).

Definition pf_kn : list kentry :=
  [KAlign (EVar 0) 16; KRange (EVar 0) (4294967296 + 1200) 0x7fffffffffff;
   KWr (SA (EVar 0) (-1200)) 1200;
   KImg 0x10000 0x21c30; KImg 0x21c38 0x22000;
   KWord (SA (ELit 0) 0x21c30) 8 (ELit 0x93218);
   KWord (SA (ELit 0) 0x22d60) 4 (ELit 5);
   KWord (SA (ELit 0) 0x22d80) 8 (ELit 0x93a80);
   KWord (SA (ELit 0) 0x22d88) 8 (EVar 1);
   KRange (EVar 1) 0x93680 0x93a7e;
   KWord (SA (ELit 0) 0x22dc0) 8 (ELit 1024);
   KWord (SA (ELit 0) 0x22dec) 4 (ELit 4294967295);
   KWord (SA (ELit 0) 0x22df0) 4 (ELit 4294967295);
   KWord (SA (ELit 0) 0x93218) 8 (EVar 2);
   KWr (SA (ELit 0) 0x22000) 0x72000;
   KWr (SA (EVar 1) 0) 2].

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section Entry.
Context {RCa1 : RunCtx}.  (* a worker (A1) tool *)
  Variables (regs : bvmap 5 word) (mem : word -> option byte) (sp : word) (w can : Z).
  Hypothesis PH : pfH2 mem sp w can.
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
    ltac2:(KReplay.run1z (kr_t_S9PrintfNext ()) [] "#&JGp%1p%2p%3p%4p%5p%6p'2g0000p,1Eg001fS10p,4regsg003US11g0044S12f0g004LS13Q!s%~3g004kS14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<O1S1=O1S1>O1S1?O1S1@O1S1AO1S1BO1S1CO1S1DO1S1EO1S1FO1S1GO1S1HO1S1IO1S1JO1S1KO1S1LO1S1MO1S1NO1S1OO1S1PO1S1QO1S1RO1S1SO2S1TQ11Q1Tg005JS1Ug005dS1Vg006GS1Wg006eS1XQ!s%1g007JS1Y!uU%ZO1S1[O1S1\O1S1]O1!s>%^g007oS1_!wR,9OS1`Q1VQ!t%$9kS1a!sx$!sp&bO1S1cO1S1df1g00:PS1eg00<AS1fQ1cg00<dS1gg00=BS1hO3S1iO4O2g00=^S1jp,1EQ1`g00?DS1kf1Q10g00@jS1lQ1gO1O4O2O3i202HipB1120f1Q12Q14Q1S!sn$BP!t}&O1Q1UQ1^Q!u7+Q1`Q1d!sR$eQ!tG%Q!tB+Q1k!s@$0Q!t90epB0120!w,$!t8%3f0O1!t<$!t-;3f1O1!t2<!sD&!t62!uC&0!t1%Q14!t2&p,2R!u?<!sN'!t8;!sE&!uIE!uL&O1S1m!uQA!u6&O1S1n!tG<n!uUA5!uP+!t6<5!t&<5!uFImO1S1o!uBCnO1S1p!t:<p!u>A6!z2'D4S1q!t20g00DRS1r!{[%E8S1sg00EXS1tQ19Q16O2O1O2O2S1u!s_$!tq3!|=&EoS1vQ1a!|q+wQ1hO3O2f0O3i211b!us$1g00FMS1x!sl$u!tc$FgS1y!uD%9!s7$HIS1z!tL$hg00J@S1{g00J\S1|g00KGS1}g00KbS1~!uR$9O2S2!u`%9!#5s,SO1S21O1S22O1S23O2S2!vY$}g00L<S25Q1wQ1v!~w$!u/+26O1S27O2S28g00LXS29Q27Q!uT&aQ1[O1S2:!sS%;O2S2<O2S2=g00M4S2>Q20Q24Q28Q2<g00M]S2?Q11g00NBS2@Q1~Q1sQ25g00N`S2A!u9$wQ1xQ2@Q1wO2S2BQ1!tB%!s:$!t[%CO<Q!so$!sM$2!sj$9g00OBS2D!sV&2CQ23Q2;!s_'!tl$EO<O6g00OdS2Fg00PDS2GO1g00Q0S2HQ!s3'PS2IQ2@!s3%nS2J!s3'RLS2Kg00S0S2L!s;'S[S2Mg00T:S2NQ2Ng00TZS2Og00U:S2PQ!sQ&Q2MQ!sG$Q!sB%^S2QQ2@g00VIS2R!uj,Sg00VlS2TQ!s<%!ul%UO4g00WSS2VO7Q!s}9Q!sx$Q2Ug00X3S2W!sh'!uu$XO4Q2VO7O7g00XZ!sg,OO2S2Yg00Y<f0f2Q1xg00YnS2Zg00ZNS2[!}H%!s6%nf0f2O2Q2[O3dg00[Z!u1$gf1O3O4S2\i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4Q2=f0i257__arith!s<$5O4i267liafas!sO%6O2O6!~w;6!~o<6!#4'HoO1S2]!#4'BpO1S2^!t:;2^!#4'@7!t,&!#3~0Q1rQ1cQ1sQ1tQ1:!#3o-2_!#3o;!}<$ZO1!#3b,!#3]$Q!#3X$2_O2Q!#3S&:O2Q1z!t'$hQ1{Q1|Q1}Q!#3:%:O2S2`!to$:Q!~z%a!~z$Q!~u,a!~u/bO1S2cO2S2dQ29Q2c!yv&eO2S2fQ2>Q2`Q2aQ2dQ2e!}`-!~L&Q!~G+2B!tA$c!}['!sz$g!~<7Q2D!sQ&2g!~7&!~+%Q2F!}m$Q!}u&Q!}p&Q!}k&Q2K!|79!|N@SQ!}3,!tc$h!|I&!s^BhQ2WQ!|v-Q2YQ2\!{n%!{b%!{Y'ff0!{N'!{CE7!{C<7!{CH2]O1S2i!{CB2^O1S2j!{C<j!{CA8!{CF;!{C0k!{CAb!{C>k!{C-;!{C&;!{C7!zW$l!to$;!{C&m!{C3[O1S2nO2S2o!z%$n!{6&pO2S2q!{6$lQ2mQ2oQ2p!{6C;Q2n!{6'!sz$r!{6<!sQ$2r!{6~!{67!tc$s!{6Is!{6Lq!{6O8!{6<8!{6IiO1S2t!{6CjO1S2u!{6<u!{6A9!{6F<!{60v!{6=27!{1<v!{1-<!{1&<!{17<O2S2w!tj$<!{1&x!#7N5ZO1S2yO1S2zO2S2{!z+$z!{9&|O2S2}!{9$wQ2xQ2{Q2|!{9C<Q2z!{9'!sz$~!{9<!sQ$2~!{9~!{97zO2S30!{9H30!{9L}!{9O9!{9<9!{9ItO1S3!#QZAQ2uO1S32!t:;32!{9A:!{9F=!{9/33!{9>c!{9;33!{9-=!{9&=!{97=O2S34!tj$=!{9%35!{93XQ1bO1S36O1S37O2S38Q29Q37!{9%39O2S3:Q2>Q34Q35Q38Q39!{9C=Q3!#Jr&!sz%;!{9<!sQ$3;!{9~!{96!tc%<!{9I<!{9K3:!{9O:!{9<:!{9H31O1S3=!{9B32O1S3>!{9<>!{9A;!{9F>!{90?!{9>n!{9<?!{9->!{9&>!{97>O2S3!yY%>!{9&A!#7L5!{9$BO1S3CO2S3D!{9$C!{9&EO2S3F!{9$@Q3AQ3DQ3E!{9C>Q3C!{9'!sz$G!{9<!sQ$3G!{9~!{97!tc$H!{9IH!{9LF!{9O;!{9<;!{9I=O1S3I!{9C>O1S3J!{9<J!{9A<!{9F?!{90K!{9>z!{9<K!{9-?!{9&?!{97?O2S3L!tj$?!{9&M!#7L426O1S3NO1S3OO2S3P!{9$O!{9&QO2S3R!{9$LQ3MQ3PQ3Q!{9C?Q3O!{9'!sz$S!{9<!sQ$3S!{9~!{97!tc$T!{9IT!{9LR!{9O<!{9<<!{9IIO1S3U!{9CJO1S3V!{9<V!{9A=!{9F@!{90W!{9=3!#Gr;3W!{9-@!{9&@!{97@O2S3X!tj$@!{9&Y!#7L4!{9%ZO1S3[O2S3\!{9$[!{9&]O2S3^!{9$XQ3YQ3\Q3]!{9C@Q3[!{9'!sz$_!{9<!sQ$3_!{9~!{97!tc$`!{9I`!{9L^!{9O=!{9<=!{9IUO1S3a!{9CVO1S3b!{9<b!{9A>!t,$p,3R1!#rJ;!#@d;1>!u?IaO1S3c!u?CbO1S3d!u?<d!u?A?!}RFB!}R0e!}R>O!}R<e!}R-B!}R&B!}R7BO2S3f!tj$B!}R&g!}R6!ul$hO1S3iO2S3j!}R$i!}R&kO2S3l!}R$fQ3gQ3jQ3k!}RCBQ3i!}R'!sz$m!}R<!sQ$3m!}R~!}R7!tc$n!}RIn!}RLl!}RO?!{9<?!{9IcO1S3!#x3B3dO1S3!#x3;3!#x3A@!{9FC!{90q!{9>[!{9<q!{9-C!{9&C!{97CO2S3r!tj$C!{9&s!{93\O1S3tO2S3u!{1$t!{1&vO2S3w!{1$rQ3sQ3uQ3v!{1CCQ3t!{1'!sz$x!{1<!sQ$3x!{1~!{17!tc$y!{1Iy!{1Lw!{1O@!{1<@!{1IoO1S3z!{1CpO1S3{!{1<{!{1AA!{1FD!{10|!{1=!#Hw%bO1S3}!#j|<3|!{>-D!{>&D!{>7DO2S3~!tw$D!{>%40!{>22:O1S41O2S42Q29Q41!{>%4!sT$4!{>$~Q40Q42Q43!{>CDQ41!{>&!sz%5!{><!sQ$45!{>~!{>6!tc%6!{>H46!{>K44!{>OA!{><A!{>IzO1S47!{>C{O1S4!#l8;48!{>AB!{>FE!{>/49!#7I=i!{1;49!{1-E!{1&E!{17EO2S4:!tj$E!{1&;O!#RC4yO1O1S4<O2S4=!{6$<!{6&>O2S4?Q2>Q4:Q4;Q4=Q4>!{6CEQ4<!{6'!sz$@!{6<!sQ$4@!{6~!{67!tc$A!{6IA!{6L?!{6OB!{6<B!{6H47O1S4B!{6B48O1S4C!{6<C!{6AC!{6FF!{60D!{6>t!{6<D!{6-F!{6&F!{67FO2S4E!tj$F!{6&FO!#Gl4!{6&GO2S4H!{6$G!{6&IO2S4J!{6$EQ4FQ4HQ4I!{6CFQ4G!{6'!sz$K!{6<!sQ$4K!{6~!{67!tc$L!{6IL!{6LJ!{6O!yz<1C!{6IBO1S4M!{6CCO1S4N!{6<N!{6AD!{6FG!{60O!{6=4!#?Q;4O!{6-G!{6&G!{67!x#$P!tj$G!{6&Q!#7F436!{6%RO2S4S!{6$R!{6&TO2S4U!{6$PQ4QQ4SQ4T!{6CGQ4R!{6'!sz$V!{6<!sQ$4V!{6~!{67!tc$W!{6IW!{6LU!{6OD!{6<D!{6IMO1S4X!{6CNO1S4Y!{6<Y!{6AE!{6FH!{60Z!{6><!{6<Z!{6-H!{6&H!{67HO2S4[!tj$H!{6&\!#7F4!{6']O2S4^!{6$]!{6&_O2S4`!{6$[Q4\Q4^Q4_!{6CHQ4]!{6'!sz$a!{6<!sQ$4a!{6~!{67!tc$b!{6Ib!{6L`!{6OE!{6<E!{6IXO1S4!#`DB4YO1S4!#`D;4!#`DAF!{6FI!{60!#`D=4G!{6<!#`D-I!{6&I!{67IO2S4!#`D$I!{6&g!#7F5B!{6%hO2S4i!{6$h!{6&jO2S4k!{6$fQ4gQ4iQ4j!{6CIQ4h!{6'!sz$l!{6<!sQ$4l!{6~!{67!tc$m!{6Im!{6Lk!{6OF!{6<F!{6IcO1S4n!{6CdO1S4o!{6<o!{6AG!{6FJ!{60p!{6>R!{6<p!{6-J!{6&J!{67JO2S4q!tj$J!{6&r!#7F5!{6&sO2S4t!{6$s!{6&uO2S4v!{6$qQ4rQ4tQ4u!{6CJQ4s!{6'!sz$w!{6<!sQ$4w!{6~!{67!tc$x!{6Ix!{6Lv!{6OG!{6<G!{6InO1S4y!{6CoO1S4z!{6<z!{6AH!{6FK!{60{!{6>]!{6<{!{6-K!{6&K!{67KO2S4|!tj$K!{6&}!#7F5N!{6%~O2S50!{6$~!{6%51O2S52!{6$|Q4}Q50Q51!{6CKQ4~!{6'!sz$3!{6<!sQ$53!{6~!{67!tc$4!{6H54!{6K52!{6OH!{6<H!{6IyO1S55!{6CzO1S5!$]};56!{6AI!{6FL!{6/57!{6>h!{6;57!{6-L!{6&L!{67LO2S58!tj$L!{6%59!#7F5!{6%5:O2S5;Q29Q5:!{6&<O2S5=Q2>Q58Q59Q5;Q5<!{6CLQ5:!{6&!sz%>!{6<!sQ$5>!{6~!{66!tc%?!{6I?!{6L=!{6OI!{6<I!{6H55O1S5@!{6B56O1S5!#ib;5A!{6AJ!{6FM!{60B!{6>s!{6<B!{6-M!{6&M!{67MO2S5C!tj$M!{6&D!#7F5Z!{6%EO2S5F!{6$E!{6&GO2S5H!{6$CQ5DQ5FQ5G!{6CMQ5E!{6'!sz$I!{6<!sQ$5I!{6~!{67!tc$J!{6IJ!{6LH!{6O!$Bg;1J!{6I@O1S5K!{6CAO1S5L!{6<L!{6AK!{6FN!{60M!{6>~!{6<M!{6-N!{6&N!{67NO2S5N!tj$N!{6&O!#7F5!{6&PO2S5Q!{6$P!{6&RO2S5S!{6$NQ5OQ5QQ5R!{6CNQ5P!{6'!sz$T!{6<!sQ$5T!{6~!{67!tc$U!{6IU!{6LS!{6OK!{6<K!{6IKO1S5V!{6CLO1S5W!{6<W!{6AL!{6FO!{60X!{6=5:!{6<X!{6-O!{6&O!{67OO2S5Y!tj$O!{6&Z!#7F5}!{6%[O2S5\!{6$!$Cu%5]O2S5^!{6$YQ5ZQ5\Q5!$CuCOQ5!$Cu&!sz%!$Cu<!sQ$5!$Cu~!$Cu5!tc%!$CuH5!$CuK5!$CuO!#62;1L!{6IVO1S5!$CuB5WO1S5!$Cu;5!$CuAM!{6FP!{60c!{6>E!{6<c!{6-P!{6&P!{67PO2S5d!tj$P!{6&e!#7F5!{6&fO2S5g!{6$f!{6&hO2S5i!{6$dQ5eQ5gQ5h!{6CPQ5f!{6'!sz$j!{6<!sQ$5j!{6~!{67!tc$k!{6Ik!{6Li!{6OM!{6<M!{6IaO1S5l!{6CbO1S5m!{6<m!{6AN!{6FQ!{60n!{6>P!{6<n!{6-Q!{6&Q!{67QO2S5o!tj$Q!{6&p!#7F5h!{6%qO2S5r!{6$q!{6&sO2S5t!{6$oQ5pQ5rQ5s!{6CQQ5q!{6'!sz$u!{6<!sQ$5u!{6~!{67!tc$v!{6Iv!{6Lt!{6O!$#j;1N!{6IlO1S5w!{6CmO1S5x!{6<x!{6AO!{6FR!{60y!{6>!$Ii;5y!{6-R!{6&R!{67RO2S5z!tj$R!{6&{!#7F5!{6&|O2S5}!{6$|!{6&~O2S60!{6$zQ5{Q5}Q5~!{6CRQ5|!{6'|O2S61!{6<!sQ$61!{6~!{67!tc$2!{6H62!{6K60!{6OO!{6<O!{6IwO1S63!{6CxO1S6!%Q,;64!{6AP!{6FS!{6/65!{6>f!{6;65!{6-S!{6&S!{67SO2S66!tj$S!{6%67!{63]O1S68O2S69Q29Q68!{1%6:O2S6;Q2>Q66Q67Q69Q6:!{1CSQ68!{1&!sz%<!{1<!sQ$6<!{1~!{16!tc%=!{1I=!{1L;!{1OP!{1<P!{1H63O1S6>!{1B64O1S6!$[@;6?!{1AQ!{1E21!{10@!{1>q!{1<@!{1,21!{1%21!{1621O2S6AQ12Q21!{1&B!#7A41\O1O1S6CO2S6D!{6$!$}6%6EO2S6F!{6$AQ6BQ6DQ6!$}6B21Q6!$}6&!sz%!$}6;!sQ%6!$}6~!$}65!tc%!$}6H6!$}6K6!$}6OQ!{6<Q!{6I>O1S6!$}6B6?O1S6!#aM;6!$}6AR!{6F2!{60!$}6=5|!{6<!$}6,22!{6&2!{67!t2$L!{6$2!{6&!$}66!%Y^$6NO2S6O!{6$N!{6&PO2S6Q!{6$LQ6MQ6OQ6P!{6C2Q6N!{6'!sz$R!{6<!sQ$6R!{6~!{67!tc$S!{6IS!{6LQ!{6OR!{6<R!{6@!{3%I!%g6%g00\9!s;'JO1S6T!zA%29g00\`S6UQ!s%~UQ1s!%i6$v!%Tq$2!s0~!s0~!s0~!s0I!#>p$V!|396T!zG$Uf0!sX,i271x!y,$7S6WQ!s%~W!xR&O1S6XO1S6YO1S6ZO1S6[O1S6\O1S6]O1S6^O1S6_O1S6`O1S6aO1S6bO1S6cO1S6dO1S6eO1S6fO1S6gO1S6hO1S6iO1S6jO1S6kO1S6lO1S6mO1S6nO1S6oO1S6pO1S6qO1S6rO1S6sO1S6tO1S6uO1S6vO1g00]=S6w!#8A%2@!vb$3Q1sQ1sQ6Wg00]bS6xQ6JQ6vQ!sO=Q6xQ6?Q6u!sJC4Q6t!sJB5xQ6s!sJCmQ6r!sJCbQ6q!sJCWQ6p!sJCLQ6o!sJCAQ6n!sJC6Q6m!sJB4zQ6l!sJCoQ6k!sJCdQ6j!sJCYQ6i!sJCNQ6h!sJCCQ6g!sJC8Q6f!sJB3{Q6e!sJCpQ6d!sJCdQ6c!sJCbQ6b!sJCVQ6a!sJCJQ6`!sJC>Q6_!sJC2Q6^!sJB2uQ6]!sJCjQ6\!sJC^Q6[!sJB1pQ6Z!sJCnQ6Y!sJC!%}>$6X!sNAf1!#;X'x!sD$!#69$2O<!s$a!#R#'O<f0O4Q6Vg00^Ff2O1Q25Q1gQ1sf2O1O2p-0!th$!#Ay0g00^kQ2@f1O2!#A}&g00_IS6y!#B&UR!uR$gO2Q2Tg00_m!s6$YO2S6z!#A_%g00`PS6{Q2NO1Q!t4Vg00a2S6|Q2@Q!s+~!s+~!s+$z!vL'!#=P&S6}O3Q!s'~!s'c2WQ!#Wb+!x/&g00aU!wr7f3O6O8O8!#G<:i284__x1pB0128i294__p!s4%9!zi'5Q1gf0O2Q29Q!#EYU!s%Of!#F%~!#F%~!#F%~!#F%Tf3pB1000!s++128!s+$9f0!#Sc<!s%~3f4O1!s$aS6~!#UM;~!#NQ3Q1sf4O1f1f2!#OT%5i2:4cstr!s4$:i2;3Hi!#Ow$;!#N~$i2<1i!s1$<f0O1i2=1nn0112=0102011112=!sF$=f0O1!sA~!sA~!sA~!sA~!sA~!sA~!sA~!sA~!sA~!sA'f0O!#9Z$0!s+$<O4o").
Qed.

  Lemma wseg_data : wseg_ok (run_segments RSEGS rc_inp rc_sp rc_mb) (Z_to_bv 64 0x22000) 466944 = true.
  Proof. exact S9PrintfBufBase.wseg_data. Qed.  (* [comment removed for export] *)

  Lemma data_store_ok : forall m a n,
    0x22000 <= a -> a + Z.of_nat n <= 0x94000 -> store_ok (run_segments RSEGS rc_inp rc_sp rc_mb) m (Z_to_bv 64 a) n = true.
  Proof.
    exact S9PrintfBufBase.data_store_ok.  (* [comment removed for export] *)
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

Definition pf_stops : list Z := [0x14c78].
Definition pf_fuel : nat := 3000.

(* [comment removed for export] *)
Definition pf_regions : list sregion :=
  [(SA (EVar 0) (-1056), 1056); (SA (ELit 0) 0x22d60, 4); (SA (ELit 0) 0x22d88, 8); (SA (EVar 1) 0, 2)].

(* [comment removed for export] *)
Definition pf_post {RCa1 : RunCtx}  (regs : bvmap 5 word) (mem rom : word -> option byte) (sp : word) (w : Z) : Prop :=
  exists regs' mem',
    msteps (run_segments RSEGS rc_inp rc_sp rc_mb) (mkst regs (Z_to_bv 64 0x14d24) mem rom) (mkst regs' (Z_to_bv 64 0x14c78) mem' rom)
    /\ keeps_cs regs regs'
    /\ frame_mod mem mem' [(Z_to_bv 64 (bv_unsigned sp - 1056), 1056); (Z_to_bv 64 0x22d60, 4);
                          (Z_to_bv 64 0x22d88, 8); (Z_to_bv 64 w, 2)]
    /\ rdn (run_segments RSEGS rc_inp rc_sp rc_mb) mem' (Z_to_bv 64 w) 2 = Some [Z_to_bv 8 0x30; Z_to_bv 8 0x0a]
    /\ rdn (run_segments RSEGS rc_inp rc_sp rc_mb) mem' (Z_to_bv 64 0x22d88) 8 = Some (word_to_le_bytes 8 (Z_to_bv 64 (w + 2)))
    /\ rdn (run_segments RSEGS rc_inp rc_sp rc_mb) mem' (Z_to_bv 64 0x22d60) 4 = Some (word_to_le_bytes 4 (Z_to_bv 64 5)).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section Package.
Context {RCa1 : RunCtx}.  (* a worker (A1) tool *)
  Variables (regs : bvmap 5 word) (mem rom : word -> option byte) (sp : word) (w can : Z).
  Hypothesis PH : pfH2 mem sp w can.
  Hypothesis R1 : getr regs 1 = Z_to_bv 64 0x14c78.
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
    sym_exec (run_segments RSEGS rc_inp rc_sp rc_mb) pf_fuel true pf_stops (SCR dirs [] []) (SS 0x14d24 pf_sr [] pf_kn 40) [] = (ss', scs, scr') ->
    s_pc ss' = 0x14c78 ->
    log_covered pf_regions (s_log ss') = true ->
    same_regs pf_sr (s_regs ss') callee_saved = true ->
    carry (s_log ss') pf_kn [] = (kn', [], hs') ->
    kread (run_segments RSEGS rc_inp rc_sp rc_mb) kn' (ELit 0) 0x22d88 8 = Some (EAlu ALU_ADD (EVar 1) (ELit 2)) ->
    kread (run_segments RSEGS rc_inp rc_sp rc_mb) kn' (ELit 0) 0x22d60 4 = Some (ELit 5) ->
    kread (run_segments RSEGS rc_inp rc_sp rc_mb) kn' (EVar 1) 0 1 = Some (ELit 48) ->
    kread (run_segments RSEGS rc_inp rc_sp rc_mb) kn' (EVar 1) 1 1 = Some (ELit 10) ->
    scs_denot (run_segments RSEGS rc_inp rc_sp rc_mb) mem E scs ->
    pf_post regs mem rom sp w.
  Proof.
    intros dirs ss' scs scr' kn' hs' Hrun Hpc Hcov Hsame Hcarry K1 K2 K3 K4 Hsc.
    pose proof (pf_regs_ok regs sp w can R1 R2 R11) as HR.
    pose proof (pf_know_ok regs mem sp w can PH) as HK.
    fold E in HR, HK.
    destruct (run_sound (run_segments RSEGS rc_inp rc_sp rc_mb) pf_fuel pf_stops (SCR dirs [] []) 0x14d24 pf_sr pf_kn 40 ss' scs scr' E mem rom regs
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
    - replace [(Z_to_bv 64 (bv_unsigned sp - 1056), 1056); (Z_to_bv 64 0x22d60, 4);
               (Z_to_bv 64 0x22d88, 8); (Z_to_bv 64 w, 2)]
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
    - pose proof (kread_rdn (run_segments RSEGS rc_inp rc_sp rc_mb) E _ kn' (ELit 0) 0x22d88 8 _ HK' K1 ltac:(lia) ltac:(lia)) as B.
      rewrite adenot_lit0 in B by lia. cbn [edenot] in B. rewrite Hw1, alu_add_Z in B.
      apply B. unfold flat, estart. cbn [a_base a_off edenot]. rewrite Z0. lia.
    - pose proof (kread_rdn (run_segments RSEGS rc_inp rc_sp rc_mb) E _ kn' (ELit 0) 0x22d60 4 _ HK' K2 ltac:(lia) ltac:(lia)) as B.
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
  sym_exec (run_segments RSEGS rc_inp rc_sp rc_mb) pf_fuel true pf_stops (SCR dirs [] []) (SS 0x14d24 pf_sr [] pf_kn 40) [].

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
  getr regs 1 = Z_to_bv 64 0x14c78 -> getr regs 2 = sp -> getr regs 11 = Z_to_bv 64 0 ->
  pf_post regs mem rom sp w.
Proof. ltac2:(KReplay.run1z (kr_t_S9PrintfNext ()) [] "#%%]p%1p%2p%3p%4p%5p%6p'2g00b9g00c[g006GS10g009kS11g006eS12g007JS13O1O1S14O1S15g005dS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2Q1=g00dGS1>Q!ss&8!sa%?O1S1@pB1000S1AQ1A!sR%NBS1BQ1Bg00diS1Cf6f4f2f1f0O!tc$JS1D!sE%fYS1Ef2g00EoS1FQ!t\%GO2g00<dS1HO3Q1D!s|%7oS1If7g00<AS1JQ15Q1F!u=$g00=BS1Kg00g9S1L!sA-O2dO3!su$DRS1MQ1<!s@$!u{+1!s%-!s;2!s2%!vi$NO1S1OO1!um%P!s/%!s$1S1QO2!t|'Q1If8Q!tr,!w4,RQ1KQ!tp&R!tk&f5!s^/9!s^-1!tN&SO1S1T!sa-T!sa&Q!uI&HO2O3g00g\f;f:f9f8f7f6f5!w>'g00iMS1Ug00k<S1Vg00kYS1Wg00Q0S1Xg00mDS1YO1Q!sC$nnS1ZQ1WQ1XQ1YO1O2S1[g00oNS1\g0117S1]f;O1O3S1^O3S1_g012eS1`!s\-Q!sA%aQ1`Q1[Q1\Q!s[,bQ1VQ1Xg013BS1cO1!s[,VQ1Z!s4$!s<-O2S1d!sV$0YnS1eO1g014jS1f!sw%O3S1g!t6$d!sY$eO1Q!sB'S1hg00FMS1i!t$$[Q1\O2S1jg016XS1k!tk'k!u2-g0178S1lQ1Qg018cS1mg00?DS1ng00@jS1oQ1HO1Q1mQ1nQ1oQ1QO1S1p!s7%g019CS1qg004kS1r!sO,!s9$LS1sQ!s%3r!y9%t!s,%u!s,%v!s`-!sL$vO1S1w!tG0!y@%3!zG'x!sW1sQ1wO1S1yO1S1z!su3zO1S1{!s<3{O1S1|O1S1}!s?1!s:$~O1S20!tO-RO1S2!si/tO1S22!s7&!s/'g01:iS23g01<OS24!sz'!un%25Q21O3S26!t#-!w#,!s]$=;S27Q26Q1xO3S28!uz1!|q%29!s<1N!s<%:!v34!s%8~!vc&2;O1S2<O1S2=O1S2>O1S2?O1S2@O1S2AO1S2B!sy0!s:%CO1S2D!s?1!s:$EO1S2F!s?1!s:$GO1S2H!s?1!s:$IO1S2J!s?1!s:$KO1S2L!s?1!s:$MO1S2N!s?1!s:$OO1S2P!s?1!s:$QO1S2R!s?1!s:$SO1S2T!s?1!s:$U!yA22UO1S2V!s<3VO1S2W!s<3WO1S2XO1g00OdS2YQ1n!}s%!s$_Q1mg01=gS2Zg01?OS2[g01A7S2\!yZ,F!#;E3!#83'1!s548O1S2]O1S2^O1S2_!y&'`O!#8E42aO2S2bQ1u!z/'4O1S2cO1S2dO3S2eQ1mQ2ZQ2[Q!t_;!#9r02`O1S2f!t-'g!t;/hO2S2iQ1yQ26!up$!t$,2!#;:,S2jQ!|h&Q2:!sO21q!s?$g01B^S2k!v14:O1S2l!u[-2S2mQ1y!#3q,1!vT4!s2+!|F$n!vC3oO1S2p!s4'q!t`9Q!t[02Q!tS'S2r!tV's!tV&2aO1S2tO3S2u!sqD2nO1S2v!uD,w!v_$9!tTI!uH%x!tW%yO1S2z!sl%{!v2-!#?01!s%n!#5'%|O1S2}O1S2~O1S30O1S3!w&0!s$ES32!s/'3!uqF!t,-2S34!xo032O1S35!ss%6O3S37!viG30!tO'8!s~'9!yo1!vf%7O1S3:O1S3;O1S3<!sZ%=O3S3>!t6E!sm$!vE%?O!u;0@!wx1!sU-!w6,!s8;!wN%3AO1S3B!s2%CO1S3DO1!s$9S3EO3S3F!u#-!}o%3Q24Q25!z?$S3GO3S3H!sK-!|y/2Q!|C'O3S3I!sL'!{Y/w!sU'H!sK%J!sB-{!sB2K!sB&!wt+!vm/!v<?!vK5!s8'!zW$3LO1S3MO1S3!#<\$3O!v4:!z5'!uh0!#4j$HO2S3P!#4e'!tW2!w?%QO1S3RO1S3S!t6%T!sx,!v<4!v%+!unT1!xr63OO1S3U!uL@!#3N@!sp$3Q!s\'S3V!s1&2S3W!un+3TO3S3X!tw'X!t%-!yU%5O3S3Y!ulv!tw1!ur0NO1S3Z!ur8!uvJ!sq'2}O1S3[O1S3\!sh-2S3]!zk0!vpH2Q!sp%^O1S3_O!vs$`!sv'a!#83N!t['S3b!sf'c!t^T!#3u&S3d!sk'e!|b:!#;{,!#:7'!s$0S3f!vuI3^!s]-2S3g!u,Q!#4n$S3hO1S3i!si%j!siN!y+%S3kO1S3lO2S3m!#5;+!sT'1oQ2kQ3SO1S3n!#49$o!}o,Y!t0-m!vN32o!v0,p!t[,!{T4!#5E'3!#AN+!{_5!#74/!zh@1Q!#5'$qO1S3r!w%1sQ!#:R5!#A=1!s2k1Q35O1S3!#O{$3uO1!s$aS3vO3S3w!{6H!un&S3x!s/$2S3y!uq1!s%P2!sPK!u\?S3z!sC=!s$/S3{O3S3|!|RHC!s`-2S3}!#8`<!s2O!#8/'!s$HS3~O3S40!w`G11Q3MO1S4!sb'42O1S4!#Ir$44!z^42!s/-!s21!#B;$!t`:45O3S46!t`J2]!se02S47!~i$2O3S48!sk>3k!sW'9!#6,B!u62!sA'3;O1S4:!u'%!s2$!uM<S4=O1S4>O3S4?!tc?U!tc'@!#5e/S4A!yiG4!tC/2S4B!#5l73l!sy%CO3S4D!#4JG2Q3qO1S4E!t-1F!#6t:!vW02Q1S!u}'GO1S4H!sh&3S4IO3S4J!xZG!tJ'S4K!tM'L!tME1!tJ+!sb%M!tE%NO3S4O!tED!#T3&!t=%P!t=$TO3S4Q!u$G2^!tB%R!s,%S!sl%T!sl$RO3S4U!#8fJ9O1S4VO1S4W!t_/X!sq$PO3S4Y!vaH!~y/2S4Z!sf$!v&$[!sf;2r!sR%\!sR$LO3S4]!sR<y!sR%^!sR$JO3S4_!sR;38!sR%`!sR$d!#>0<3d!sO%aQ!#>^F3b!sT%bQ!#BfA3`!sO%cQ1yQ!}O%d!sR<x!sR%eQ1yQ3pO3S4f!sR;!z\$2S4g!tO$tO3S4h!sR<2!sR%iQ!#4/;!#:<'h!x%-!s$+S4j!uX,!#[9&!#<U'!#9}'!#8,'!#6T'!#5p'!#4<'!#3g'!~p+!}M+!|7+!{]+!zx+!z6+!yW+!y4+!xi/!xT&H!wU/!x?%2F!s:0!w}%D!s:+!wZ+!w7+!vl/!vW?!#:M$i!vT6!t>-!#De=NO1S4k!#34$l!#G;FOO1S4mO1S4!#\v$2S4oQ!#ICP1!#g^%!s$&2S4p!shH4H!sT%q!sTE4MO2S4r!tgT3:!tg1s!}DIh!sT%t!|s$!veD4:O1S4u!t2'v!wc$2!un>R!sO%w!yt5!#4G1!}w&x!z15!u#2_!sO%y!zF2!sO5Z!sO%z!sO$B!vcF!#Z^$!uR'{!s^$0!s^@!#Vm$O2S4|!w4$}!v$>G!sO%}!{w7!{}4!#yB$S4~!xB-!s$&S5!tb>!{@$2S51!x=D:!sO%2!t]$qQ2=O1S5!#a6=4m!sW%4!sW'<O1S55!sW:3nO2S56!sR';O1S57!{W;kO2S58!{WI!#:2$59!t$'@O1S5:!sW>9!sW%;!sW'?O1S5<!yM>!zp%5=!sW'>O1S5>!v7>u!sW%?!sW$pO3Q2YQ2ZO!#n~c!s$~!s$~Q1mQ1cg01C<!vD+1F!#AW$5@O2S5A!sI+DdS5B!sL0!{u;2!s/1!s%=2!#Om/S5!#O$,S5!#ej;Q1FQ3zO1S5EO3S5F!tp+FLS5G!#36:!ta%!#M@-S5HO1O2Q1FQ5HO1S5IO2S5J!su+H4S5K!sD$CO1S5L!uj=!s8-!#E$,!t3&M!s3/NO2S5O!t1%Q!t+%!sd/!sS1P!#3~6!s%'4S!t71!sY%QO2S5R!u9+I\S5S!v0$!#t`%5NO2Q!#C$&5T!tW'SQ!#uS$2dO3S5U!s=-!#v|;!#u%/5V!s}%!#6%8!uT'!s+/4;!sc,W!u@7XO1O3S5Y!tZ-!#di'!s:'B!#v-&!t?A1Q!#PX=5Z!sh'1!s%42Q!tj9[!tQ,!vA?!tV+2fO1S5\!sm3]!vS/2!{8$^!#6N&!t&>!|y-5\O1S5_!s}1`O2!#zg+3tO1S5aO1S5b!u+J1Q!sx3c!sx%!sh<4=!u@%!#?C&1cQ!}?&!z5'Q!|v%12!s%<43!v=1!s$&2!sv,3PQ1RO2Q2YQ1c!#7X2S5d!#556!$+J32X!uQ1eO5!t0$Yg01KDS5fg01LnS5gg01MNS5hQ28!#;0'4S5i!sT%Q5fg00ZNS5jg01N@S5kQ23Q27Q3GQ1xO3!sZ/l!sZ+Q5gQ!sP+25!sP4m!sP'!s/-2Y!$5R$3S5nO3S5oO3S5pO3S5qO3S5rO4g01O2S5s!sQ$eO1Q!$&r%!s6'O3O4O2Q1DQ1jg01P[g01RCS5tg01S<S5ug01UMS5vf;O1g01VmS5w!s2&XLS5xf;!tm%yg01YkQ!uj$[\Q5sQ1U!t;5Q1l!zl1!s/-!#AZ4g001fS5z!#<w&g01]NS5{Q!wa$!us'7Q!$7G8Q1_Q1aO4Q1bO4O3dQ1iQ1BQ1!z-$iQ1eQ5jO2S5|!ut$eg01_=g01`bg01bVQ1_O1S5}O2Q5jO3dQ!sN-d;Q5zg01e^!sL$g01gDO3!sN&!$9:%!$9\'O2S5~!th$!$9o,k!$:]2!{1'U!#5&36!|g0!$'}4!s?&!#Mu$q!s:0sQ!#Rw%!s:-!$%Q/!s:&!#jv$3!s:/!#~N$3!tK0!#}b$3=!s:0@!s:$E!s:0P!#uC/!s?-W!s?;!#rz4!s?&a!t}5!#qo5!s?&!#V3$f!s:0g!sS;j!s?;!vh$!#n~&!s:&!vh$3v!s:0y!s:${!s:0}!s:$~!s:/!#f+$45!s:0!#dg'!s:-!v|$4>!s:0@!ts:!#bM$4C!s:0F!s:$I!s:0L!s:$N!s:0!#_C'!s:-!#^i'!s:-!#^2'!s:-!#]^'!s:-!#]F'!s:-!#]-'!s:-!#\n/!s:&a!uW;!#\D/!s:&c!v@6!#[o'!s:-!#[W'!s:-!|[$!#Zb&!s:&o!tK;p!s?;q!s?;r!s?;s!s?;!#TW/!s:&!#T5/!s:&!#Sx/!s:&!#Sc/!s:&!#SN/!s:&!#S9/!s:&!#Rm/!s:&!#RS/!s:&!{1$5!sN0!#QD0!s:&2!sN$!#3C/!#Pj$5!{Y0!#PR$!#PJ&!s:&8!v;:!#O}$5!#58/!#O`$!#OX&!s:&=!s:$!y$0!#N~,!s:&!#Kn%Q!#J,&Q!#I?&Q!#H=+!#G>%Q!#Fv+YQ!#>u6!s$~!s$F!#;:'4!#<A'!#=T%5~g01i0Q5}Q5{!#<^-!#9nCg!s{-1h!#;p+>Q1nO1g01jUS60Q1nQ26O2S61!#>m%!sF+k7S62Q5yQ1g!#C['2hQ1yO5Q61!su1Q!sp&dO2S63!sp0Q!sk5aQ1uO5Q63!sk83TO2S64!sk:25Q1H!#9e&O5Q64!tX9:O2S65!sk>!$Ai$!sp/5!sp$Cf;f9!$SK$g01lXQ5tQ5uQ5vf<O1Q5w!s,%xf<O1O4f:g01nGS66f;!$T%$O4Q5rO4f4!tG$BQ1Eg0204S67Q1<fGO2Q5@O2Q1HO3g00L<S68g00\`S69!#GTA!s%%!#S&=5IO2Q!t6%HO2O2Q68!s5&IO2Q5EO2g020^!uG,N!uG%!s,$xfN!uG$LfJg022>O4!$ZG$KGS6:Q68Q5Lf0O2g00LXS6;f0Q5N!t3$1DQ1@fO!$W7$f1O2S6<O1g00`PS6=Q1?O1S6>O3!$[t$i201ipB1120Q1BQ!t%&Pf0O2Q!s|%Q!s|-PQ6<O1Q!se,!s`'!xB%X!t+&!s'$@g023mS6A!uV,Q!uV%!s,$xfQ!uV$!tw&!#Rt&O4Q60Q6?g025LS6BQ1y!sG&4=O2S6CO2!$Z|&6@Q!t'/R!t'%!s,$xfR!t'$P!sb&2aO2Q1u!t''Q6BQ1u!sB'c!sy$!s{9S!s{%!s,$xfS!s{$Q!u$'V!u$0Q!t{/5X!s{>T!s{%!s,$xfT!s{$R!t\'h!s{<fO!sz+!wm&ZfP!yl$fPQ5[!wm'!t;2V!t;%!s,$xfV!t;$T!tt']!u8>^!u8>W!s{%!s,$xfW!s{$U!s_'`!w2=5a!s{%S6D!s~8X!s~%!s,$xfX!s~$V!sb'c!s~+!sc9Y!sc%!s,$xfY!sc$WQ6C!vm;S!vm21HfT!{\%Tg026TQ1R!~`$;O1!sP%g0271S6EQ1Yg027RS6F!tL,[!tL%!s,$xf[O1O4S6GfYQ66fZfWfVfUO4S6HO3S6IQ5iQ5qg029@S6JQ5hfVQ1RQ5gp-!}=$2Yg00PDS6K!#98$6K!}x$^kQ1B!~1%Lg00QnS6MQ1B!sB$_IS6Ng00S0S6O!s;'S[S6Pg00T:S6QQ6Qg00TZS6Rg00RLQ!sN&Q6PQ!sD$Q!s?$U:S6S!sB;^S6T!#46$VIS6UQ1BQ5ZO2g00VlS6Vg00_mQ1BQ13O2S6WO4g00WSS6XO7g00aU!s~7f3O6O7S6YQ6=Q6QO1Q!tN9Q!tI$Q!tD%1HO2S6ZQ!tB$a2S6[!sB$W!sE'RO2O3O4Q6XO7O8g00XZ!sz,RO2S6\g00Y<f0f2!#Q%,0Znf0f2!#QC&g00[Z!t=%f1O3O4S6]i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__p!s4%5!x\&!~++0O2!xL%^!zN%Q69f1!uB%2!#6n,4!s+$5f0Q68fW!~Y$fWf6O3S6_i267__arith!tN$6g00D4S6`!#;B$Q69Q1H!#Zb$1GO2!s<$!uq%2:gS6af0!vy&bQ5gO3i271z!t{$7!#Tz&gO2S6c!sr%!zu$!sq&S6dg02;DS6e!{4%1HfSO4O6!t/%Q6aQ6d!t'$!t$$eO6Q6FQ!|1%HQ5iO4eQ!|j$Q6IQ5lQ5pQ6JQ5kfV!#>Z'5j!|-+Q!|%/Q6LQ!{p&Q6N!yR9!ytKZQ6VQ!yd3!$Zm&!yi-Q6\Q6]!xs%!xg%!x^%!xV%!xN1!x=1!ss+!xB6Q6_!w}%Q!wx3!s\'!w}4<nS6fQ6bO1S6g!zu$!wv&5|!wk,!sd0S6hQ!wk%!#BR&!wp2f!ws$h!ws$!w=$!wu5l!wu1mQ5og02=L!ww%!#4w,!wo~6VQ6W!wW_f1!wJHH!w5+Q6g!z{$!w$&!{m$fV!vs&ifS!va3i!va+!{X$5!va0mO4eS6j!vd1nQ!s82!#JS%Q6jg02?5!s?%O2O6!s$'i286Pcan65!td$8i295Pcan0!s5$9i2:5Plbf!s5%:i2;6Plock!s6%;i2<5Pbsz!s5%<i2=3Pw!s3%=i2>6Pwpos!s6%>i2?6Pwend!s6%?i2@7Pflag!sG&@i2A5Pgot!s5%Ai2B5Pimg!wC%Bi2C!s5$!v\%Ci2D5Pst!tW&Di2E6PspHi!s6%Ei2F6PspLo!s6%Fi2G5Psp17!s5$Gf?f>f=f<!$vd33!$z~%@i2H!sW$6i2I5!sp$i2J5!t1$i2K4Pstki2L!t`$1i2M!s/$2i2N4Pgoti2O6!uQ%i2P5!uk$i2Q5!v+$i2R2Pwi2S4Pbszi2T5!vo$i2U4Plbfi2V4Pcani2W!w^%4n5000001!s'%1@112H12I12J12K12L12M12N12O12P12Q12R12S12T12U12V12WOKi2X3R1!#9,$Xi2Y2R2!s2$Yi2Z2R!s>%Zi2[3Hw!w4%[i2\2PH!s2$\i2]3can!s3$]i2^1w!s1$^i2_2sp!s2$_i2`3rom!s3$`i2a3me!s3%ai2b4regs!s4$bi2c4RCa!tA%co").
Qed.

Lemma pf_caseB {RCa1 : RunCtx}  : forall regs mem rom sp w can,
  pfH2 mem sp w can -> w mod 4 = 2 ->
  getr regs 1 = Z_to_bv 64 0x14c78 -> getr regs 2 = sp -> getr regs 11 = Z_to_bv 64 0 ->
  pf_post regs mem rom sp w.
Proof. ltac2:(KReplay.run1z (kr_t_S9PrintfNext ()) [] "#%%9p%1p%2p%3p%4p%5p%6p'2g00b9g00c[g006GS10g009kS11g006eS12g007JS13O1O1S14O1S15g005dS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2Q1=g00dGS1>Q!ss&8!sa%?O1S1@pB1000S1AQ1A!sR%NBS1BQ1Bg00diS1Cf6f4f2f1f0O!tc$JS1D!sE%fYS1Ef2g00EoS1FQ!t\%GO2Q1F!ts/HO3Q1D!t+%7oS1If7g00<AS1JQ15!sS$3O1g00=BS1Kg00g9S1L!sA-O2dO3O2g00DRS1MQ1<!t0'!s%%1!s%-!s;2!s2%!vq$NO1S1OO1!tc%P!s/%!s$1S1QO2!t|'Q1If8Q!tr&HQ1KQ!tc&H!t^&f5!sQ/9Q!uE,1!tA&RO1S1S!sa-S!sa&Q!u<$g00<dS1TO2O3g00g\f;f:f9f8f7f6f5!w>'g02?VS1Ug00k<S1Vg00kYS1Wg00Q0S1Xg00mDS1YO1Q!sC$nnS1ZQ1WQ1XQ1YO1O2S1[g00oNS1\g02AES1]f;O1O3S1^O3S1_g012eS1`!s\-Q!sA%aQ1`Q1[Q1\Q!s[,bQ1VQ1Xg013BS1cO1!s[,VQ1Z!s4$!s<-O2S1d!sV$0YnS1eO1g02C3S1f!sw%O3S1g!t6$d!sY$eO1Q!sB'S1hg00FMS1i!t$$[Q1\O2S1jg016XS1k!tk'k!u2-g0178S1lQ1Qg018cS1mg00?DS1ng00@jS1oQ1TO1Q1mQ1nQ1oQ1QO1S1p!s7%g019CS1qg004kS1r!sO,!s9$LS1sQ!s%3r!yV%t!s,%u!s,%v!s`-!sL$vO1S1w!tG0!yE%3!z?'x!sW1sQ1wO1S1yO1S1z!su3zO1S1{!s<3{O1S1|O1S1}!s?1!s:$~O1S20!tO-HO1S2!si/tO1S22!s7&!s/'g01:iS23g01<OS24!sz'!un%25Q21O3S26!t#-!w#,!s]$=;S27Q26Q1xO3S28!uz1!#32$29!s<1N!s<%:!v34!s%8~!vc&2;O1S2<O1S2=O1S2>O1S2?O1S2@O1S2AO1S2B!sy0!s:%CO1S2D!s?1!s:$EO1S2F!s?1!s:$GO1S2H!s?1!s:$IO1S2J!s?1!s:$KO1S2L!s?1!s:$MO1S2N!s?1!s:$OO1S2P!s?1!s:$QO1S2R!s?1!s:$SO1S2T!s?1!s:$U!yA22UO1S2V!s<3VO1S2W!s<3WO1S2XO1g00OdS2YQ1n!}s%!s$_Q1mg01=gS2Zg01?OS2[g01A7S2\!yZ,F!#;E3!#8''1!s548O1S2]O1S2^O1S2_!y&'`O!#8=42aO2S2bQ1u!z/'4O1S2cO1S2dO3S2eQ1mQ2ZQ2[Q!t_;!#9j02`O1S2f!t-'g!t;/hO2S2iQ1yQ26!up$!t$,2!#;2,S2jQ!|h&Q2:!sO21q!s?$g01B^S2k!v14:O1S2l!u[-2S2mQ1y!#3q,1!vT4!s2+!|F$n!vC3oO1S2p!s4'q!t`9Q!t[02Q!tS'S2r!tV's!tV&2aO1S2tO3S2u!sqD2nO1S2v!uD,w!v_$9!tTI!uH%x!tW%yO1S2z!sl%{!v2-!#?$1!s%n!#5'%|O1S2}O1S2~O1S30O1S3!w&0!s$ES32!s/'3!uqF!t,-2S34!xo032O1S35!ss%6O3S37!viG30!tO'8!s~'9!yo1!vf%7O1S3:O1S3;O1S3<!sZ%=O3S3>!t6E!sm$!vE%?O!u;0@!wx1!sU-!w6,!s8;!wN%3AO1S3B!s2%CO1S3DO1!s$9S3EO3S3F!u#-!}o%3Q24Q25!z?$S3GO3S3H!sK-!|y/2Q!|C'O3S3I!sL'!{Y/w!sU'T!sK%J!sB-{!sB2K!sB&!wt+!vm/!v<?!vK5!s8'!zW$3LO1S3MO1S3!#<\$3O!v4:!z5'!uh0!#4j$TO2S3P!#4e'!tW2!w?%QO1S3RO1S3S!t6%T!sx,!v<4!v%+!unT1!xr63OO1S3U!uL@!#3N@!sp$3Q!s\'S3V!s1&2S3W!un+3TO3S3X!tw'X!t%-!yU%5O3S3Y!ulv!tw1!ur0NO1S3Z!ur8!uvJ!sq'2}O1S3[O1S3\!sh-2S3]!zk0!vpH2Q!sp%^O1S3_O!vs$`!sv'a!#83N!t['S3b!sf'c!t^T!#3u&S3d!sk'e!|b:!#;{,!#:7'!s$0S3f!vuI3^!s]-2S3g!u,Q!#4n$S3hO1S3i!si%j!siN!y+%S3kO1S3lO2S3m!#5;+!sT'1oQ2kQ3SO1S3n!#49$o!}o,Y!t0-m!vN32o!v0,p!t[,!{T4!#5E'3!#AN+!{_5!#74/!zh@1Q!#5'$qO1S3r!w%1sQ!#:R5!#A=1!s2k1Q35O1S3!#O{$3uO1!s$aS3vO3S3w!{6H!un&S3x!s/$2S3y!uq1!s%P2!sPK!u\?S3z!sC=!s$/S3{O3S3|!|RHC!s`-2S3}!#8`<!s2O!#8/'!s$HS3~O3S40!w`G11Q3MO1S4!sb'42O1S4!#Ir$44!z^42!s/-!s21!#B;$!t`:45O3S46!t`J2]!se02S47!~i$2O3S48!sk>3k!sW'9!#6,B!u62!sA'3;O1S4:!u'%!s2$!uM<S4=O1S4>O3S4?!tc?U!tc'@!#5e/S4A!yiG4!tC/2S4B!#5l73l!sy%CO3S4D!#4JG2Q3qO1S4E!t-1F!#6t:!vW02Q1R!u}'GO1S4H!sh&3S4IO3S4J!xZG!tJ'S4K!tM'L!tME1!tJ+!sb%M!tE%NO3S4O!tED!#T3&!t=%P!t=$TO3S4Q!u$G2^!tB%!tO$S4S!sl%T!sl$RO3S4U!#8fJ9O1S4VO1S4W!t_/X!sq$PO3S4Y!vaH!~y/2S4Z!sf$!v&$[!sf;2r!sR%\!sR$LO3S4]!sR<y!sR%^!sR$JO3S4_!sR;38!sR%`!sR$d!#>0<3d!sO%aQ!#>^F3b!sT%bQ!#BfA3`!sO%cQ1yQ!}O%d!sR<x!sR%eQ1yQ3pO3S4f!sR;!z\$2S4g!tO$tO3S4h!sR<2!sR%iQ!#4/;!#:<'h!x%-!s$+S4j!uX,!#[9&!#<U'!#9}'!#8,'!#6T'!#5p'!#4<'!#3g'!~p+!}M+!|7+!{]+!zx+!z6+!yW+!y4+!xi/!xT&H!wU/!x?%2F!s:0!w}%D!s:+!wZ+!w7+!vl/!vW?!#:M$i!vT6!t>-!#De=NO1S4k!#34$l!#G;FOO1S4mO1S4!#\v$2S4oQ!#ICP1!#g^%!s$&2S4p!shH4H!sT%q!sTE4MO2S4r!tgT3:!tg1s!}DIh!sT%t!|s$!veD4:O1S4u!t2'v!wc$2!un>R!sO%w!yt5!#4G1!}w&x!z15!u#2_!sO%y!zF2!sO5Z!sO%z!sO$B!vcF!#Z^$!uR'{!s^$0!s^@!#Vm$O2S4|!w4$}!v$>G!sO%}!{w7!{}4!#y:$S4~!xB-!s$&S5!tb>!{@$2S51!x=D:!sO%2!t]$qQ2=O1S5!#a6=4m!sW%4!sW'<O1S55!sW:3nO2S56!sR';O1S57!{W;kO2S58!{WI!#:2$59!t$'@O1S5:!sW>9!sW%;!sW'?O1S5<!yM>!zp%5=!sW'>O1S5>!v7>u!sW%?!sW$pO3Q2YQ2ZO!#n~c!s$~!s$~Q1mQ1cg01C<!vD+1F!#AW$5@O2S5A!sI+DdS5B!sL0!{u;2!s/1!s%=2!#Om/S5!#O$,S5!#ej;Q1FQ3zO1S5EO3S5F!tp+FLS5G!#36:!ta%!#M@-S5HO1!$,{$5HO1S5IO2S5J!su+H4S5K!sD$CO1S5L!uj=!s8-!#E$,!t3&M!s3/NO2S5O!t1%Q!t+%!sd/!sS1P!#3~6!s%'4S!t71!sY%QO2S5R!u9+I\S5S!v0$!#t`%5NO2Q!#C$&5T!tW'SQ!#uS$2dO3S5U!s=-!#v|;!#u%/5V!s}%!#6%8!uT'!s+/4;!sc,W!u@7XO1O3S5Y!tZ-!#di'!s:'B!#v-&!t?A1Q!#PX=5Z!sh'1!s%42Q!tj9[!tQ,!vA?!tV+2fO1S5\!sm3]!vS/2!{8$^!#6N&!t&>!|y-5\O1S5_!s}1`O2!#zg+3tO1S5aO1S5b!u+J1Q!sx3c!sx%!sh<4=!u@%!#?C&1cQ!}?&!z5'Q!$7s+!s%:43!v=1!s$&2!sv,3PQ1HO2Q2YQ1c!#7X2S5d!#556!$+J32X!uQ1eO5!t0$Yg01KDS5fg00ZNS5gg01MNS5hQ28!#;0'4S5i!sT%Q5fQ!sJ$N@S5jQ23Q27Q3GQ1xO3!sU/k!sU/Q!sP+25!sP4l!sP'!s/-2Y!$5M$3S5mO3S5nO3S5oO3S5pO3S5qO4g01O2S5r!sQ$eO1Q!$&m%!s6'O3O4O2Q1DQ1jg01P[g01RCS5sg01S<S5tg01UMS5uf;O1g01VmS5v!s2&XLS5wf;!tm%xg01Yk!uj%[\Q5rQ1U!t;5Q1l!zg1!s/-!#AU4g001fS5y!#<r&g01]NS5zQ!w\$!us'7Q!$7B8Q1_Q1aO4Q1bO4O3dQ1iQ1BQ1!z%$iQ1eQ5gO2S5{!ut$eg01_=g01`bg01bVQ1_O1S5|O2Q5gO3dQ!sN-d;Q5yg01e^!sL$g01gDO3!sN&!$95%!$9W'O2S5}!th$!$9j,k!$:X2!{+'U!#4}36!|b0!$'x4!s?&!#Mp$q!s:0sQ!#Rr%!s:-!$%L/!s:&!#jq$3!s:/!#~I$3!tK0!#}]$3=!s:0@!s:$E!s:0P!#u>/!s?-W!s?;!#ru4!s?&a!t}5!#qj5!s?&!#V-$f!s:0g!sS;j!s?;!vh$!#ny&!s:&!vh$3v!s:0y!s:${!s:0}!s:$~!s:/!#f#$45!s:0!#db'!s:-!v|$4>!s:0@!ts:!#bH$4C!s:0F!s:$I!s:0L!s:$N!s:0!#_>'!s:-!#^d'!s:-!#^,'!s:-!#]Y'!s:-!#]A'!s:-!#]%'!s:-!#\i/!s:&a!uW;!#\?/!s:&c!v@6!#[j'!s:-!#[R'!s:-!|[$!#Z]&!s:&o!tK;p!s?;q!s?;r!s?;s!s?;!#TR/!s:&!#T0/!s:&!#Ss/!s:&!#S^/!s:&!#SI/!s:&!#S4/!s:&!#Rh/!s:&!#RN/!s:&!{1$5!sN0!#Q?0!s:&2!sN$!#3C/!#Pe$5!{Y0!#PM$!#PE&!s:&8!v;:!#Ox$5!#58/!#O[$!#OS&!s:&=!s:$!y$0!#Ny,!s:&!#Ki%Q!#J$&Q!#I:&Q!#H8+!#G9%Q!#Fq+YQ!#>p6!s$~!s$F!#;:'4!#<A'!#=T%5}g01i0Q5|Q5z!#<^-!#9nCg!s{-1h!#;p+>Q1nO1g01jUS5~Q1nQ26O2S60!#>m%!sF+k7S61Q5xQ1g!#CV'2hQ1yO5Q60!su1Q!sp&dO2S62!sp0Q!sk5aQ1uO5Q62!sk83TO2S63!sk:25Q1T!#9e&O5Q63!tX9:O2S64!sk>!$Ad$!sp/!vA%Cf;f9!$SF$g01lXQ5sQ5tQ5uf<O1Q5v!s,%wf<O1O4f:g01nGS65f;!$S|$O4Q5qO4f4!tG$BQ1Eg0204S66Q1<fGO2Q5@O2Q1TO3g00L<S67g00\`S68!#GOA!s%%!#R}=5IO2Q!t6%HO2O2Q67!s5&IO2Q5EO2g020^!uG,N!uG%!s,$wfN!uG$LfJg022>O4!$ZB$KGS69Q67Q5Lf0O2g00LXS6:f0Q5NO!xX'@fO!$W7$f1O2S6;O1g00`PS6<Q1?O1S6=O3!$[o$i201ipB1120Q1BQ!t%&Pf0O2Q!s|%Q!s|-PQ6;O1Q!se,!s`'!xB%X!t+&>O1S6?g023mS6@!uV,Q!uV%!s,$wfQ!uV$!tw&!#Ro&O4Q5~Q6>g025LS6AQ1y!sG&4=O2S6BO2!$Zo&6?Q!t'/R!t'%!s,$wfR!t'$P!sb&2aO2Q1u!t''Q6AQ1u!sB'c!sy$!s{9S!s{%!s,$wfS!s{$Q!u$'V!u$0Q!t{/5X!s{>T!s{%!s,$wfT!s{$R!t\'h!s{<fO!sz+!wm&ZfP!yl$fPQ5[!wm'!t;2V!t;%!s,$wfV!t;$T!tt']!u8>^!u8>W!s{%!s,$wfW!s{$U!s_'`!w2=5a!s{%S6C!s~8X!s~%!s,$wfX!s~$V!sb'c!s~'!sc:Y!sc%!s,$wfY!sc$WQ6B!vm;S!vm21TfT!{\%Tg026TQ1H!~`$;O1!sP%g0271S6DQ1Yg027RS6E!tL,[!tL%!s,$wf[O1O4S6FfYQ65fZfWfVfUO4S6GO3S6HQ5iQ5pg029@S6IQ5hfVQ1HQ5gp-!}=$2Yg00PDS6J!#98$6J!}x$^kQ1B!~1%Kg00QnS6LQ1B!sB$_IS6Mg00S0S6N!s;'S[S6Og00T:S6PQ6Pg00TZS6Qg00RLQ!sN&Q6OQ!sD$Q!s?$U:S6R!sB;^S6S!#46$VIS6TQ1BQ5ZO2g00VlS6Ug00_mQ1BQ13O2S6VO4g00WSS6WO7g00aU!s~7f3O6O7S6XQ6<Q6PO1Q!tN9Q!tI$Q!tD%1TO2S6YQ!tB$a2S6Z!sB$V!sE'HO2O3O4Q6WO7O8g00XZ!sz,QO2S6[g00Y<f0f2!#Q%,0Znf0f2!#QC&g00[!t#$1Tf1O3O4S6\i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__p!s4%5!x\&!~++0O2!xL%]!zN%Q68f1!uB%2!#6n,4!s+$5f0Q67fW!~Y$fWf6O3S6^i267__arith!tN$6g00D4S6_!#;B$Q68!{=$HO2Q!$lG$B!uq'2:gS6`f0!vy&a!ux$i271z!t{$7!vD$EQ68!zj$!sf&S6bg02;DS6c!{%%1HfSO4O6!s|%Q6`Q6b!sx$!su$eO6Q6EQ!{~%GQ5iO4eQ!|_$Q6HQ5kQ5oQ6IQ5jfV!#>O'!{{-Q!{v/Q6KQ!{e&Q6M!yG9!yiKYQ6UQ!yY3!$Z]&!y^-Q6[Q6\!xh%!x\%!xS%!xK%!xC1!x21!ss+!x76Q6^!wr%Q!wm3!s\'!wr4<nS6dQ6a!v>$O!tN%7S6e!wk0!sd0S6fQ!wk%!#BG&!wp2d!ws$f!ws$!s}&!wu3k!wu1lQ5ng02=L!ww%!wo~!wo2V!wW_f1!wJHHQ!vl'fV!v_&gfS!vM3g!vM15!vM0lO4eS6h!vP1mQ!s82!#J4%Q6hg02?5!s?%O2O6!s$'i286Pcan65!uF$8i295Pcan0!s5$9i2:5Plbf!s5%:i2;6Plock!s6%;i2<5Pbsz!s5%<i2=3Pw!s3%=i2>6Pwpos!s6%>i2?6Pwend!s6%?i2@7Pflag!sG&@i2A5Pgot!s5%Ai2B5Pimg!w/%Bi2C!s5$!wD%Ci2D5Pst!tW&Di2E6PspHi!s6%Ei2F6PspLo!s6%Fi2G5Psp17!s5$Gf?f>f=f<!$v@33!$zZ%@i2H!sW$6i2I5!sp$i2J5!t1$i2K4Pstki2L!t`$1i2M!s/$2i2N4Pgoti2O6!uQ%i2P5!uk$i2Q5!v+$i2R2Pwi2S4Pbszi2T5!vo$i2U4Plbfi2V4Pcani2W!w^%4n5000001!s'%1@112H12I12J12K12L12M12N12O12P12Q12R12S12T12U12V12WOKi2X3R1!#8f$Xi2Y2R2!s2$Yi2Z2R!s>%Zi2[3Hw!w4%[i2\2PH!s2$\i2]3can!s3$]i2^1w!s1$^i2_2sp!s2$_i2`3rom!s3$`i2a3me!s3%ai2b4regs!s4$bi2c4RCa!tA%co").
Qed.

Lemma pf_caseC {RCa1 : RunCtx}  : forall regs mem rom sp w can,
  pfH2 mem sp w can -> w mod 4 = 1 ->
  getr regs 1 = Z_to_bv 64 0x14c78 -> getr regs 2 = sp -> getr regs 11 = Z_to_bv 64 0 ->
  pf_post regs mem rom sp w.
Proof. ltac2:(KReplay.run1z (kr_t_S9PrintfNext ()) [] "#%%dp%1p%2p%3p%4p%5p%6p'2g00b9g00c[g006GS10g009kS11g006eS12g007JS13O1O1S14O1S15g005dS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2Q1=g00dGS1>Q!ss&8!sa%?O1S1@pB1000S1AQ1A!sR%NBS1BQ1Bg00diS1Cf6f4f2f1f0O!tc$JS1D!sE%fYS1Ef2g00EoS1FQ!t\%GO2Q1F!tp%3Q1D!s|%7oS1Hf7g00<AS1IQ15!sK'g00=BS1Jg00g9S1K!sA-O2dO3O2g00DRS1LQ1<!s@$!u{+1!s%-!s;2!s2%!vi$MO1S1NO1!um%O!s/%!s$1S1PO2!t|'Q1Hf8Q!tr,!w4,QQ1JQ!tp&Q!tk&f5!s^/9!s^-1!tN&RO1S1S!sa-S!sa&Q!uI$g00<dS1TO2O3g00g\f;f:f9f8f7f6f5!wC'g02DaS1Ug00k<S1Vg00kYS1Wg00Q0S1Xg00mDS1YO1Q!sC$nnS1ZQ1WQ1XQ1YO1O2S1[g00oNS1\g02FPS1]f;O1O3S1^O3S1_g012eS1`!s\-Q!sA%aQ1`Q1[Q1\Q!s[,bQ1VQ1Xg013BS1cO1!s[,VQ1Z!s4$!s<-O2S1d!sV$0YnS1eO1g02H>S1f!sw%O3S1g!t6$d!sY$eO1Q!sB'S1hg00FMS1i!t$$[Q1\O2S1jg016XS1k!tk'k!u2-g0178S1lQ1Pg018cS1mg00?DS1ng00@jS1oQ1TO1Q1mQ1nQ1oQ1PO1S1p!s7%g019CS1qg004kS1r!sO,!s9$LS1sQ!s%3r!y>%t!s,%u!s,%v!s`-!sL$vO1S1w!tG0!yE%3!zL'x!sW1sQ1wO1S1yO1S1z!su3zO1S1{!s<3{O1S1|O1S1}!s?1!s:$~O1S20!tO-QO1S2!si/tO1S22!s7&!s/'g01:iS23g01<OS24!sz'!un%25Q21O3S26!t#-!w#,!s]$=;S27Q26Q1xO3S28!uz1!|v%29!s<1M!s<%:!v34!s%8~!vc&2;O1S2<O1S2=O1S2>O1S2?O1S2@O1S2AO1S2B!sy0!s:%CO1S2D!s?1!s:$EO1S2F!s?1!s:$GO1S2H!s?1!s:$IO1S2J!s?1!s:$KO1S2L!s?1!s:$MO1S2N!s?1!s:$OO1S2P!s?1!s:$!x#$R!s?1!s:$SO1S2T!s?1!s:$U!yA22UO1S2V!s<3VO1S2W!s<3WO1S2XO1g00OdS2YQ1n!}s%!s$_Q1mg01=gS2Zg01?OS2[g01A7S2\!yZ,F!#;J3!#88'1!s548O1S2]O1S2^O1S2_!y&'`O!#8J42aO2S2bQ1u!z/'4O1S2cO1S2dO3S2eQ1mQ2ZQ2[Q!t_;!#9w02`O1S2f!t-'g!t;/hO2S2iQ1yQ26!up$!t$,2!#;?,S2jQ!|h&Q2:!sO21q!s?$g01B^S2k!v14:O1S2l!u[-2S2mQ1y!#3q,1!vT4!s2+!|F$n!vC3oO1S2p!s4'q!t`9Q!t[02Q!tS'S2r!tV's!tV&2aO1S2tO3S2u!sqD2nO1S2v!uD,w!v_$9!tTI!uH%x!tW%yO1S2z!sl%{!v2-!#?51!s%n!#5'%|O1S2}O1S2~O1S30O1S3!w&0!s$ES32!s/'3!uqF!t,-2S34!xo032O1S35!ss%6O3S37!viG30!tO'8!s~'9!yo1!vf%7O1S3:O1S3;O1S3<!sZ%=O3S3>!t6E!sm$!vE%?O!u;0@!wx1!sU-!w6,!s8;!wN%3AO1S3B!s2%CO1S3DO1!s$9S3EO3S3F!u#-!}o%3Q24Q25!z?$S3GO3S3H!sK-!|y/2Q!|C'O3S3I!sL'!{Y/w!sU'T!sK%J!sB-{!sB2K!sB&!wt+!vm/!v<?!vK5!s8'!zW$3LO1S3MO1S3N!uq%O!v4:!z5'!uh0!#4j$TO2S3P!#4e'!tW2!w?%QO1S3RO1S3S!t6%T!sx,!v<4!v%+!unT1!xr63OO1S3U!uL@!#3N@!sp$3Q!s\'S3V!s1&2S3W!un+3TO3S3X!tw'X!t%-!yU%5O3S3Y!ulv!tw1!ur0NO1S3Z!ur8!uvJ!sq'2}O1S3[O1S3\!sh-2S3]!zk0!vpH2Q!sp%^O1S3_O!vs$`!sv'a!#83N!t['S3b!sf'c!t^T!#3u&S3d!sk'e!|b:!#;{,!#:7'!s$0S3f!vuI3^!s]-2S3g!u,Q!#4n$S3hO1S3i!si%j!siN!y+%S3kO1S3lO2S3m!#5;+!sT'1oQ2kQ3SO1S3n!#49$o!}o,Y!t0-m!vN32o!v0,p!t[,!{T4!#5E'3!#AN+!{_5!#74/!zh@1Q!#5'$qO1S3r!w%1sQ!#:R5!#A=1!s2k1Q35O1S3!#O{$3uO1!s$aS3vO3S3w!{6H!un&S3x!s/$2S3y!uq1!s%P2!sPK!u\?S3z!sC=!s$/S3{O3S3|!|RHC!s`-2S3}!#8`<!s2O!#8/'!s$HS3~O3S40!w`G11Q3MO1S4!sb'42O1S4!#Ir$44!z^42!s/-!s21!#B;$!t`:45O3S46!t`J2]!se02S47!~i$2O3S48!sk>3k!sW'9!#6,B!u62!sA'3;O1S4:!u'%!s2$!uM<S4=O1S4>O3S4?!tc?U!tc'@!#5e/S4A!yiG4!tC/2S4B!#5l73l!sy%CO3S4D!#4JG2Q3qO1S4E!t-1F!#6t:!vW02Q1R!u}'GO1S4H!sh&3S4IO3S4J!xZG!tJ'S4K!tM'L!tME1!tJ+!sb%M!tE%NO3S4O!tED!#T3&!t=%P!t=$TO3S4Q!u$G2^!tB%!tO$S4S!sl%T!sl$RO3S4U!#8fJ9O1S4VO1S4W!t_/X!sq$PO3S4Y!vaH!~y/2S4Z!sf$!v&$[!sf;2r!sR%\!sR$LO3S4]!sR<y!sR%^!sR$JO3S4_!sR;38!sR%`!sR$d!#>0<3d!sO%aQ!#>^F3b!sT%bQ!#BfA3`!sO%cQ1yQ!}O%d!sR<x!sR%eQ1yQ3pO3S4f!sR;!z\$2S4g!tO$tO3S4h!sR<2!sR%iQ!#4/;!#:<'h!x%-!s$+S4j!uX,!#[9&!#<U'!#9}'!#8,'!#6T'!#5p'!#4<'!#3g'!~p+!}M+!|7+!{]+!zx+!z6+!yW+!y4+!xi/!xT&H!wU/!x?%2F!s:0!w}%D!s:+!wZ+!w7+!vl/!vW?!#:M$i!vT6!t>-!#De=NO1S4k!#34$l!#G;F!sW$mO1S4!#\v$2S4oQ!#ICP1!#g^%!s$&2S4p!shH4H!sT%q!sTE4MO2S4r!tgT3:!tg1s!}DIh!sT%t!|s$!veD4:O1S4u!t2'v!wc$2!un>R!sO%w!yt5!#4G1!}w&x!z15!u#2_!sO%y!zF2!sO5Z!sO%z!sO$B!vcF!#Z^$!uR'{!s^$0!s^@!#Vm$O2S4|!w4$}!v$>G!sO%}!{w7!{}4!#yG$S4~!xB-!s$&S5!tb>!{@$2S51!x=D:!sO%2!t]$qQ2=O1S5!#a6=4m!sW%4!sW'<O1S55!sW:3nO2S56!sR';O1S57!{W;kO2S58!{WI!#:2$59!t$'@O1S5:!sW>9!sW%;!sW'?O1S5<!yM>!zp%5=!sW'>O1S5>!v7>u!sW%?!sW$pO3Q2YQ2ZO!#n~c!s$~!s$~Q1mQ1cg01C<!vD+1F!#AW$5@O2S5A!sI+DdS5B!sL0!{u;2!s/1!s%=2!#Om/S5!#O$,S5!#ej;Q1FQ3zO1S5EO3S5F!tp+FLS5G!#36:!ta%!#M@-S5HO1!$-$$5HO1S5IO2S5J!su+H4S5K!sD$CO1S5L!uj=!s8-!#E$,!t3&!#9y,S5NO2S5O!t1%Q!t+%!sd/!sS1P!#3~6!s%'4S!t71!sY%QO2S5R!u9+I\S5S!v0$!#t`%5NO2Q!#C$&5T!tW'SQ!#uS$2dO3S5U!s=-!#v|;!#u%/5V!s}%!#6%8!uT'!s+/4;!sc,W!u@7XO1O3S5Y!tZ-!#di'!s:'B!#v-&!t?A1Q!#PX=5Z!sh'1!s%42Q!tj9[!tQ,!vA?!tV+2fO1S5\!sm3]!vS/2!{8$^!#6N&!t&>!|y-5\O1S5_!s}1`O2!#zg+3tO1S5aO1S5b!u+J1Q!sx3c!sx%!sh<4=!u@%!#?C&1cQ!}?&!z5'Q!$7x%2!s%<43!v=1!s$&2!sv,3PQ1QO2Q2YQ1c!#7X2S5d!#556!$+J32X!uQ1eO5!t0$Yg01KDS5fg01LnS5gg01MNS5hQ28!#;0'4S5i!sT%Q5fg00ZNS5jg01N@S5kQ23Q27Q3GQ1xO3!sZ/l!sZ+Q5jQ!sP+25!sP4m!sP'!s/-2Y!$5R$3S5nO3S5oO3S5pO3S5qO3S5rO4g01O2S5s!sQ$eO1Q!$&r%!s6'O3O4O2Q1DQ1jg01P[g01RCS5tg01S<S5ug01UMS5vf;O1g01VmS5w!s2&XLS5xf;!tm%yg01YkQ!uj$[\Q5sQ1U!t;5Q1l!zl1!s/-!#AZ4g001fS5z!#<w&g01]NS5{Q!wa$!us'7Q!$7G8Q1_Q1aO4Q1bO4O3dQ1iQ1BQ1PO2!s1$eQ5jO2S5|!ut$eg01_=g01`bg01bVQ1_O1S5}O2Q5jO3dQ!sN-d;Q5zg01e^!sL$g01gDO3!sN&!$9:%!$9\'O2S5~!th$!$9o,k!$:]2!{1'U!#5&36!|g0!$'}4!s?&!#Mu$q!s:0sQ!#Rw%!s:-!$%Q/!s:&!#jv$3!s:/!#~N$3!tK0!#}b$3=!s:0@!s:$E!s:0P!#uC/!s?-W!s?;!#rz4!s?&a!t}5!#qo5!s?&!#V3$f!s:0g!sS;j!s?;!vh$!#n~&!s:&!vh$3v!s:0y!s:${!s:0}!s:$~!s:/!#f+$45!s:0!#dg'!s:-!v|$4>!s:0@!ts:!#bM$4C!s:0F!s:$I!s:0L!s:$N!s:0!#_C'!s:-!#^i'!s:-!#^2'!s:-!#]^'!s:-!#]F'!s:-!#]-'!s:-!#\n/!s:&a!uW;!#\D/!s:&c!v@6!#[o'!s:-!#[W'!s:-!|[$!#Zb&!s:&o!tK;p!s?;q!s?;r!s?;s!s?;!#TW/!s:&!#T5/!s:&!#Sx/!s:&!#Sc/!s:&!#SN/!s:&!#S9/!s:&!#Rm/!s:&!#RS/!s:&!{1$5!sN0!#QD0!s:&2!sN$!#3C/!#Pj$5!{Y0!#PR$!#PJ&!s:&8!v;:!#O}$5!#58/!#O`$!#OX&!s:&=!s:$!y$0!#N~,!s:&!#Kn%Q!#J,&Q!#I?&Q!#H=+!#G>%Q!#Fv+YQ!#>u6!s$~!s$F!#;:'4!#<A'!#=T%5~g01i0Q5}Q5{!#<^-!#9nCg!s{-1h!#;p+>Q1nO1g01jUS60Q1nQ26O2S61!#>m%!sF+k7S62Q5yQ1g!#C['2hQ1yO5Q61!su1Q!sp&dO2S63!sp0Q!sk5aQ1uO5Q63!sk83TO2S64!sk:25Q1T!#9e&O5Q64!tX9:O2S65!sk>!$Ai$!sp/5!sp$Cf;f9!$SK$g01lXQ5tQ5uQ5vf<O1Q5w!s,%xf<O1O4f:g01nGS66f;!$T%$O4Q5rO4f4!tG$BQ1Eg0204S67Q1<fGO2Q5@O2Q1TO3g00L<S68g00\`S69!#GTA!s%%!#S&=5IO2Q!t6%HO2O2Q68!s5&IO2Q5EO2g020^!uG,N!uG%!s,$xfN!uG$LfJg022>O4!$ZL$KGS6:Q68Q5Lf0O2g00LXS6;f0Q5N!t3$1DQ1@fO!$W<$f1O2S6<O1g00`PS6=Q1?O1S6>O3!$[y$i201ipB1120Q1BQ!t%&Pf0O2Q!s|%Q!s|-PQ6<O1Q!se,!s`'!xB%X!t+&!s'$@g023mS6A!uV,Q!uV%!s,$xfQ!uV$!tw&!#Rt&O4Q60Q6?g025LS6BQ1y!sG&4=O2S6CO2!$[%&6@Q!t'/R!t'%!s,$xfR!t'$P!sb&2aO2Q1u!t''Q6BQ1u!sB'c!sy$!s{9S!s{%!s,$xfS!s{$Q!u$'V!u$0Q!t{/5X!s{>T!s{%!s,$xfT!s{$R!t\'h!s{<fO!sz+!wm&ZfP!yl$fPQ5[!wm'!t;2V!t;%!s,$xfV!t;$T!tt']!u8>^!u8>W!s{%!s,$xfW!s{$U!s_'`!w2=5a!s{%S6D!s~8X!s~%!s,$xfX!s~$V!sb'c!s~+!sc9Y!sc%!s,$xfY!sc$WQ6C!vm;S!vm21TfT!{\%Tg026TQ1Q!~`$;O1!sP%g0271S6EQ1Yg027RS6F!tL,[!tL%!s,$xf[O1O4S6GfYQ66fZfWfVfUO4S6HO3S6IQ5iQ5qg029@S6JQ5hfVQ1QQ5gp-!}=$2Yg00PDS6K!#98$6K!}x$^kQ1B!~1%Lg00QnS6MQ1B!sB$_IS6Ng00S0S6O!s;'S[S6Pg00T:S6QQ6Qg00TZS6Rg00RLQ!sN&Q6PQ!sD$Q!s?$U:S6S!sB;^S6T!#46$VIS6UQ1BQ5ZO2g00VlS6Vg00_mQ1BQ13O2S6WO4g00WSS6XO7g00aU!s~7f3O6O7S6YQ6=Q6QO1Q!tN9Q!tI$Q!tD%1TO2S6ZQ!tB$a2S6[!sB$W!sE'QO2O3O4Q6XO7O8g00XZ!sz,RO2S6\g00Y<f0f2!#Q%,0Znf0f2!#QC&g00[Z!t=%f1O3O4S6]i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__p!s4%5!x\&!~++0O2!xL%^!zN%Q69f1!uB%2!#6n,4!s+$5f0Q68fW!~Y$fWf6O3S6_i267__arith!tN$6g00D4S6`!#;B$Q!#:t%3O!s~%Q!$lV$B!uv'2:gS6af0!v~&bQ5gO3i271z!u$$7!#U#&gO2!st%!zw$!sn&S6cg02;DS6d!{6%!t8&fSO4O6!t1%Q6aQ6c!t,$!t&$eO6Q6FQ!|8%HQ5iO4eQ!|q$Q6IQ5lQ5pQ6JQ5kfV!u/+5j!|5+Q!|0/Q6LQ!{w&Q6N!yY9!y{KZQ6VQ!yk3!$Zt&!yp-Q6\Q6]!xz%!xn%!xe%!x]%!xU1!xD1!ss+!xI6Q6_!x+%Q!x#8!sa'!x+4<nS6eQ6b!vC$O!tS%7S6f!{H$!wu'!sd0S6gQ!wu%!t'1!wz1!w}%g!w}$!t&&!x#3l!x#1mQ5og02=L!x%%!wy~!wy2W!wa_f1!wTH!vI&!vv'fV!vi&hfS!vR3h!vR15!vR0mO4eS6i!vU1nQ!s82!#JU%Q6ig02?5!s?%O2O6!s$'i286Pcan65!uK$8i295Pcan0!s5$9i2:5Plbf!s5%:i2;6Plock!s6%;i2<5Pbsz!s5%<i2=3Pw!s3%=i2>6Pwpos!s6%>i2?6Pwend!s6%?i2@7Pflag!sG&@i2A5Pgot!s5%Ai2B5Pimg!w4%Bi2C!s5$!wI%Ci2D5Pst!tW&Di2E6PspHi!s6%Ei2F6PspLo!s6%Fi2G5Psp17!s5$Gf?f>f=f<!$vf33!${,%@i2H!sW$6i2I5!sp$i2J5!t1$i2K4Pstki2L!t`$1i2M!s/$2i2N4Pgoti2O6!uQ%i2P5!uk$i2Q5!v+$i2R2Pwi2S4Pbszi2T5!vo$i2U4Plbfi2V4Pcani2W!w^%4n5000001!s'%1@112H12I12J12K12L12M12N12O12P12Q12R12S12T12U12V12WOKi2X3R1!#9/$Xi2Y2R2!s2$Yi2Z2R!s>%Zi2[3Hw!w4%[i2\2PH!s2$\i2]3can!s3$]i2^1w!s1$^i2_2sp!s2$_i2`3rom!s3$`i2a3me!s3%ai2b4regs!s4$bi2c4RCa!tA%co").
Qed.

Lemma pf_caseD {RCa1 : RunCtx}  : forall regs mem rom sp w can,
  pfH2 mem sp w can -> w mod 4 = 3 ->
  getr regs 1 = Z_to_bv 64 0x14c78 -> getr regs 2 = sp -> getr regs 11 = Z_to_bv 64 0 ->
  pf_post regs mem rom sp w.
Proof. ltac2:(KReplay.run1z (kr_t_S9PrintfNext ()) [] "#%%`p%1p%2p%3p%4p%5p%6p'2g00b9g00c[g006GS10g009kS11g006eS12g007JS13O1O1S14O1S15g005dS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2Q1=g00dGS1>Q!ss&8!sa%?O1S1@pB1000S1AQ1A!sR%NBS1BQ1Bg00diS1Cf6f4f2f1f0O!tc$JS1D!sE%fYS1Ef2g00EoS1FQ!t\%GO2Q1FQ11!ts+HO3Q1D!t+%7oS1If7g00<AS1JQ15!sS$3O1g00=BS1Kg00g9S1L!sA-O2dO3O2g00DRS1MQ1<!s@$!v'+1!s%-!s;2!s2%!vq$NO1S1OO1!tc%P!s/%!s$1S1QO2!t|'Q1If8Q!tr,!w<,RQ1KQ!tp&R!tk&f5!s^/9!s^-1!tN&SO1S1T!sa-T!sa&Q!uI$g00<dS1UO2O3g00g\f;f:f9f8f7f6f5!wK'g02IlS1Vg00k<S1Wg00kYS1Xg00Q0S1Yg00mDS1ZO1Q!sC$nnS1[Q1XQ1YQ1ZO1O2S1\g00oNS1]g02K[S1^f;O1O3S1_O3S1`g012eS1a!s\-Q!sA%bQ1aQ1\Q1]Q!s[,cQ1WQ1Yg013BS1dO1!s[,WQ1[!s4$!s<-O2S1e!sV$0YnS1fO1g02MIS1g!sw%O3S1h!t6$e!sY$fO1Q!sB'S1ig00FMS1j!t$$\Q1]O2S1kg016XS1l!tk'l!u2-g0178S1mQ1Qg018cS1ng00?DS1og00@jS1pQ1UO1Q1nQ1oQ1pQ1QO1S1q!s7%g019CS1rg004kS1s!sO,!s9$LS1tQ!s%3s!y>%u!s,%v!s,%w!s`-!sL$wO1S1x!tG0HO1S1y!sM1tQ1xO1S1zO1S1{!sk3{O1S1|!s<3|O1S1}O1S1~!s?1}O1S20O1S2!tE/RO1S22!sP-uO1S23!s7&!s/'g01:iS24g01<OS25!sz'!ud%26Q22O3S27!t#-!vu,!s]$=;S28Q27Q1yO3S29!sP-!~H&1S2:!s<1N!s<%;!v34!s%720!~#&2<O1S2=O1S2>O1S2?O1S2@O1S2AO1S2BO1S2C!sy0!s:%DO1S2E!s?1!s:$FO1S2G!s?1!s:$HO1S2I!s?1!s:$JO1S2K!s?1!s:$LO1S2M!s?1!s:$NO1S2O!s?1!s:$PO1S2Q!s?1!s:$!x#$S!s?1!s:$TO1S2U!s?1!s:$V!yA22VO1S2W!s<3WO1S2X!s<3XO1S2YO1g00OdS2ZQ1o!}i%!s$_Q1ng01=gS2[g01?OS2\g01A7S2]!yZ,F!#;H3!#8-'1!s548O1S2^O1S2_O1S2`!y&'aO!#8@42bO2S2cQ1v!z/'4O1S2dO1S2eO3S2fQ1nQ2[Q2\Q!t_;!#9m02aO1S2g!t-'h!t;/iO2S2jQ1zQ27!up$!t$,26!#;5+S2kQ!|h&Q2;!sO21r!s?$g01B^S2l!v14:O1S2m!u[-2S2nQ1z!uV'1!vK11!sd1;O1S2o!vC3pO1S2q!s4'r!t`9Q!t[02Q!tS'S2s!tV't!tV&2bO1S2uO3S2v!sqD2oO1S2w!uD,x!v_$:!tTI!uH%y!tW%zO1S2{!sl%|!v2-!#?'1!s%n!#5'%}O1S2~O1S30O1S31O1S32!w+1!s$CS33!s/'4!uqF!t,-2S35!xo033O1S36!ss%7O3S38!viG3!tX+9!s~':!yo1!vf%7O1S3;O1S3<O1S3=!sZ%>O3S3?!t6E!sm$!vE%@!uv-2S3A!wx1!sU-!w6,!s8;!wN%3BO1S3C!s2%DO1S3EO1!s$9S3FO3S3G!u#-!}o%4Q25Q26!z?$S3HO3S3I!sK-!|y/2Q!|C'O3S3J!sL'!{Y/x!sU'U!sK%K!sB-|!sB2L!sB&!wt+!vm/!v<?!vK5!s8'!zW$3MO1S3NO1S3O!uq%P!v4:!z5'!uh0!#4j$UO2S3Q!#4e'!tW2!w?%RO1S3SO1S3T!t6%U!sx,!v<4!v%+!unT1!xr63PO1S3V!uL@!#3N@!sp$3R!s\'S3W!s1&2S3X!un+3UO3S3Y!tw'Y!t%-!yU%6O3S3Z!ulv!tw1!ur0OO1S3[!ur8!uvJ!sq'!#4r$\O1S3]!sh-2S3^!zk0!vpH2Q!sp%_O1S3`O!vs$a!sv'b!#83N!t['S3c!sf'd!t^T!#3u&S3e!sk'f!|b:!#;{,!#:7'!s$0S3g!vuI3_!s]-2S3h!u,Q!#4n$S3iO1S3j!si%k!siN!y+%S3lO1S3mO2S3n!#5;+!sT'1pQ2lQ3TO1S3o!#49$p!}o,Z!t0-n!vN32p!v0,q!t[,!{T4!#5E'3!#AN+!{_5!#74/!zh@1Q!#5'$rO1S3s!w%1tQ!#:R5!#A=1!s2k1Q36O1S3!#Oq$3vO1!s$aS3wO3S3x!{6H!un&S3y!s/$2S3z!uq1!s%P2!sPK!u\?S3{!sC=!s$/S3|O3S3}!|RHD!s`-2S3~!#8`<!s2O!#8/'!s$HS40O3S41!w`G11Q3NO1S4!#C&%S43O1S44!u5$45!z^42!s/-!s21!#B;$!t`;6O3S47!t`J2^!se02S48!~i$3O3S49!sk>3l!sW':!#6,B!u62!sA'3<O1S4;!u'%!s2$!uM<S4>O1S4?O3S4@!tc?V!tc'A!#5e/S4B!yiG4!#Hk-2S4C!#5l73m!sy%DO3S4E!#4JG2Q3rO1S4F!t-1G!#6t:!vW02Q1S!u}'HO1S4I!sh&3S4JO3S4K!xZG!tJ'S4L!tM'M!tME1!tJ+!sb%N!tE%OO3S4P!tED!#T3&!t=%Q!t=$UO3S4R!u$G2_!tB%!tO$S4T!sl%U!sl$SO3S4V!#8fJ9O1S4WO1S4X!t_/Y!sq$QO3S4Z!vaH!~y/2S4[!sf$!v&$\!sf;2s!sR%]!sR$MO3S4^!sR<z!sR%_!sR$KO3S4`!sR;39!sR%a!sR$e!#>0<3e!sO%bQ!#>^F3c!sT%cQ!#BfA3a!sO%dQ1zQ!}O%e!sR<y!sR%fQ1zQ3qO3S4g!sR;!z\$2S4h!tO$uO3S4i!sR<!#Y,$4jQ!#4/;!#:<'i!x%-!s$+S4k!uX,!#[9&!#<U'!#9}'!#8,'!#6T'!#5p'!#4<'!#3g'!~p+!}M+!|7+!{]+!zx+!z6+!yW+!y4+!xi/!xT&I!wU/!x?%2G!s:0!w}%E!s:+!wZ+!w7+!vl/!vW?!#:M$j!vT6!t>-!#De=OO1S4l!#34$m!#G;F!sW$nO1S4!#\v$2S4pQ!#ICP1!#g^%!s$&2S4q!shH4I!sT%r!sTE4NO2S4s!tgT3;!tg1t!}DIi!sT%u!|s$!veD4;O1S4v!t2'w!wc$3!un>S!sO%x!yt5!#4G1!}w&y!z15!u#2`!sO%z!zF2!sO5[!sO%{!sO$C!vcF!#Z^$!uR'|!s^$!wCA!#Vm$O2S4}!w4$~!v$>H!sO%~!{w7!{}4!#y=$S50!xB-!s$&S5!y~?o!t4$52!x=D:!sO%3!t]$rQ2>O1S5!#a6=4n!sW%5!sW'=O1S56!sW:3oO2S57!sR'<O1S58!{W;lO2S59!{WI8!tT%:!t$'AO1S5;!sW>!#:c$5<!sW'@O1S5=!yM>!zp%5>!sW'?O1S5?!v7>v!sW%@!sW$qO3Q2ZQ2[O!#n~c!s$~!s$~Q1nQ1dg01C<!vD+1F!#AW$5AO2S5B!sI+DdS5C!sL0!{u;2!s/1!s%=2!#Om/S5!#O$,S5!#ej;Q1FQ3{O1S5FO3S5G!tp+FLS5H!#36:!ta%!#M@-S5IO1!$,~$5IO1S5JO2S5K!su+H4S5L!sD$DO1S5M!uj=!s8-!#E$,!t3&!#9y,S5OO2S5P!t1%Q!t+%!sd/!sS1Q!#3~6!s%'4T!t71!sY%RO2S5S!u9+I\S5T!v0$!#t`%5OO!#3t$?O3S5U!tW'TQ!#uS$2eO3S5V!s=-!#v|;!#u%/5W!s}%!#6%8!uT'!s+/4<!sc,X!u@7YO1O3S5Z!tZ-!#di'!s:'C!#v-&!t?A1Q!#PX=5[!sh'1!s%42Q!tj9\!tQ,!vA?!tV+2gO1S5]!sm3^!vS/2!{8$_!#6N&!t&>!|y-5]O1S5`!s}1aO2!#zg+3uO1S5bO1S5c!u+J1Q!sx3d!sx%!sh<4>!u@%!#?C&1dQ!}?&!z5'R!$7v%2!s%<44!v=1!s$&2!sv,3QQ1RO2Q2ZQ1d!#7X2S5e!#556!$+J4Y!uQ1fO5!t0$Zg01KDS5gg01LnS5hg01MNS5iQ29!#;0'4S5j!sT%Q5gQ!sJ$N@S5kQ24Q28Q3HQ1yO3!sU/l!sU+g00ZNS5mQ!sU+26!sU4n!sU'!s/-2Z!$5H$3S5oO3S5pO3S5qO3S5rO3S5sO4g01O2S5t!sQ$fO1Q!$&r%!s6'O3O4O2Q1DQ1kg01P[g01RCS5ug01S<S5vg01UMS5wf;O1g01VmS5x!s2&XLS5yf;!tm%zg01YkQ5mg01[\Q5tQ1V!t;5Q1m!zl1!s/-!#AZ4g001fS5{!#<w&g01]NS5|Q!wa$!us'7Q!$7=8Q1`Q1bO4Q1cO4O3dQ1jQ1BQ1QO2!s1$fQ5mO2S5}!ut$fg01_=g01`bg01bVQ1`O1S5~O2Q5mO3dQ!sN-d;Q5{g01e^!sL$g01gDO3!sN&!$90%!$9R'O2S60!th$!$9e,l!$:S2!{1'V!#5&37!|g0!$'}4!s?&!#Mu$r!s:0tQ!#Rw%!s:-!$%Q/!s:&!#jv$4!s:/!#~N$3!tK0!#}b$3>!s:0A!s:$F!s:0Q!#uC/!s?-X!s?;!#rz4!s?&b!t}5!#qo5!s?&!#V3$g!s:0h!sS;k!s?;!vh$!#n~&!s:&!vh$3w!s:0z!s:$|!s:0~Q1zQ40!s:/!#f+$46!s:0!#dg'!s:-!v|$4?!s:0A!ts:!#bM$4D!s:0G!s:$J!s:0M!s:$O!s:0!#_C'!s:-!#^i'!s:-!#^2'!s:-!#]^'!s:-!#]F'!s:-!#]-'!s:-!#\n/!s:&b!uW;!#\D/!s:&d!v@6!#[o'!s:-!#[W'!s:-!|[$!#Zb&!s:&p!tK;q!s?;r!s?;s!s?;t!s?;!#TW/!s:&!#T5/!s:&!#Sx/!s:&!#Sc/!s:&!#SN/!s:&!#S9/!s:&!#Rm/!s:&!#RS/!s:&!{1$5!sN0!#QD0!s:&3!sN$!#3C/!#Pj$5!{Y0!#PR$!#PJ&!s:&9!v;:!#O}$5!#58/!#O`$!#OX&!s:&>!s:$!y$0!#N~,!s:&!#Kn%Q!#J,&Q!#I?&Q!#H=+!#G>%Q!#Fv+ZQ!#>u6!s$~!s$F!#;:'4!#<A'!#=T%60g01i0Q5~Q5|!#<^-!#9nCh!s{-1i!#;p+>Q1oO1g01jUS61Q1oQ27O2S62!#>m%!sF+k7S63Q5zQ1h!#C['2iQ1zO5Q62!su1Q!sp&eO2S64!sp0Q!sk5bQ1vO5Q64!sk83UO2S65!sk:26Q1U!#9e&O5Q65!tX9;O2S66!sk>!$Ai$!sp/6!sp$Cf;f9!$SA$g01lXQ5uQ5vQ5wf<O1Q5x!s,%yf<O1O4f:g01nGS67f;!$Sw$O4Q5sO4f4!tG$BQ1Eg0204S68Q1<fGO2Q5AO2Q1UO3g00L<S69g00\`S6:!#GTA!s%%!#S&=5JO2Q!t6%HO2O2Q69!s5&IO2Q5FO2g020^!uG,N!uG%!s,$yfN!uG$LfJg022>O4!$ZJ$KGS6;Q69Q5Mf0O2g00LXS6<f0Q5OO!yJ'@fO!$W2$f1O2S6=O1g00`PS6>Q1?O1S6?O3!$[w$i201ipB1120Q1BQ!t%&Qf0O2Q!s|%R!s|-PQ6=O1Q!se,!s`'!xB%Y!t+&@O1S6Ag023mS6B!uV,Q!uV%!s,$yfQ!uV$!tw&!#Rt&O4Q61Q6@g025LS6CQ1z!sG&4>O2S6DO2!$Zw&6AQ!t'/R!t'%!s,$yfR!t'$P!sb&2bO2Q1v!t''Q6CQ1v!sB'd!sy$!s{9S!s{%!s,$yfS!s{$Q!u$'W!u$0Q!t{/5Y!s{>T!s{%!s,$yfT!s{$R!t\'i!s{<fO!sz+!wm&[fP!yl$fPQ5\!wm'!t;2V!t;%!s,$yfV!t;$T!tt'^!u8>_!u8>W!s{%!s,$yfW!s{$U!s_'a!w2=5b!s{%S6E!s~8X!s~%!s,$yfX!s~$V!sb'd!s~+!sc9Y!sc%!s,$yfY!sc$WQ6D!vm;S!vm21UfT!{\%Tg026TQ1R!~`$;O1!sP%g0271S6FQ1Zg027RS6G!tL,[!tL%!s,$yf[O1O4S6HfYQ67fZfWfVfUO4S6IO3S6JQ5jQ5rg029@S6KQ5ifVQ1RQ5hp-!}=$2Zg00PDS6L!#98$6L!}x$^kQ1B!~1%Mg00QnS6NQ1B!sB$_IS6Og00S0S6P!s;'S[S6Qg00T:S6RQ6Rg00TZS6Sg00RLQ!sN&Q6QQ!sD$Q!s?$U:S6T!sB;^S6U!#46$VIS6VQ1BQ5[O2g00VlS6Wg00_mQ1BQ13O2S6XO4g00WSS6YO7g00aU!s~7f3O6O7S6ZQ6>Q6RO1Q!tN9Q!tI$Q!tD%1UO2S6[Q!tB$a2S6\!sB$X!sE'RO2O3O4Q6YO7O8g00XZ!sz,SO2S6]g00Y<f0f2!#Q%,0Znf0f2!#QC&g00[Z!t=%f1O3O4S6^i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__p!s4%5!x\&!~++0O2!xL%_!zN%Q6:f1!uB%2!#6n,4!s+$5f0Q69fW!~Y$fWf6O3S6`i267__arith!tN$6g00D4S6a!#;B$Q6:Q1H!#Zb$!$lO$B!uq'2:gS6bf0!vy&cQ5hO3i271z!t{$7!#Tz&hO2S6d!sr%!zu$!sq&S6eg02;DS6f!{4%1HfSO4O6!t/%Q6bQ6e!t'$!t$$eO6Q6GQ!|1%IQ5jO4eQ!|j$Q6JQ5lQ5qQ6KQ5kfV!#>Z'!|--Q!|%/Q6MQ!{p&Q6O!yR9!ytK[Q6WQ!yd3!$Zm&!yi-Q6]Q6^!xs%!xg%!x^%!xV%!xN1!x=1!ss+!xB6Q6`!w}%Q!wx3!s\'!w}4<nS6gQ6cO1S6h!vy$!wv&!wk/!sd0S6iQ!wk%!#BR&!wp2g!ws$i!ws$!w=$!wu5l!wu1nQ5pg02=L!ww%5m!wo~!wo0X!wW_f1!wJHH!w5+Q6h!~w$!w$&5}Q1EfV!vs&jfS!va3j!va+mO3eO5!va0nO4eS6k!vd1oQ!s82!#JS%Q6kg02?5!s?%O2O6!s$'i286Pcan65!td$8i295Pcan0!s5$9i2:5Plbf!s5%:i2;6Plock!s6%;i2<5Pbsz!s5%<i2=3Pw!s3%=i2>6Pwpos!s6%>i2?6Pwend!s6%?i2@7Pflag!sG&@i2A5Pgot!s5%Ai2B5Pimg!wC%Bi2C!s5$!v\%Ci2D5Pst!tW&Di2E6PspHi!s6%Ei2F6PspLo!s6%Fi2G5Psp17!s5$Gf?f>f=f<!$vZ33!${%%@i2H!sW$6i2I5!sp$i2J5!t1$i2K4Pstki2L!t`$1i2M!s/$2i2N4Pgoti2O6!uQ%i2P5!uk$i2Q5!v+$i2R2Pwi2S4Pbszi2T5!vo$i2U4Plbfi2V4Pcani2W!w^%4n5000001!s'%1@112H12I12J12K12L12M12N12O12P12Q12R12S12T12U12V12WOKi2X3R1!#9,$Xi2Y2R2!s2$Yi2Z2R!s>%Zi2[3Hw!w4%[i2\2PH!s2$\i2]3can!s3$]i2^1w!s1$^i2_2sp!s2$_i2`3rom!s3$`i2a3me!s3%ai2b4regs!s4$bi2c4RCa!tA%co").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Theorem printf0_buffered2 {RCa1 : RunCtx}  : forall regs mem rom (sp : word) (w can : Z),
  pfH2 mem sp w can ->
  getr regs 1 = Z_to_bv 64 0x14c78 -> getr regs 2 = sp -> getr regs 11 = Z_to_bv 64 0 ->
  exists regs' mem',
    msteps (run_segments RSEGS rc_inp rc_sp rc_mb) (mkst regs (Z_to_bv 64 0x14d24) mem rom) (mkst regs' (Z_to_bv 64 0x14c78) mem' rom)
    /\ keeps_cs regs regs'
    /\ frame_mod mem mem' [(Z_to_bv 64 (bv_unsigned sp - 1056), 1056); (Z_to_bv 64 0x22d60, 4);
                          (Z_to_bv 64 0x22d88, 8); (Z_to_bv 64 w, 2)]
    /\ rdn (run_segments RSEGS rc_inp rc_sp rc_mb) mem' (Z_to_bv 64 w) 2 = Some [Z_to_bv 8 0x30; Z_to_bv 8 0x0a]
    /\ rdn (run_segments RSEGS rc_inp rc_sp rc_mb) mem' (Z_to_bv 64 0x22d88) 8 = Some (word_to_le_bytes 8 (Z_to_bv 64 (w + 2)))
    /\ rdn (run_segments RSEGS rc_inp rc_sp rc_mb) mem' (Z_to_bv 64 0x22d60) 4 = Some (word_to_le_bytes 4 (Z_to_bv 64 5)).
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
  set (w := 0x93680 + 2 * Z.of_nat k) in *.
  assert (Hw : 0x93680 <= w <= 0x93a7e) by (subst w; lia).
  assert (PH : pfH2 mem sp w can).
  { constructor; try assumption; try lia.
    - intros i Hi. apply Pimg. lia.
    - intros i Hi. apply Pimg. lia. }
  destruct (printf0_buffered2 regs mem rom sp w can PH R1 R2 R11) as (regs' & mem' & Hms & Hcs & Hfm & Hb & Hwp & Hfl).
  exists regs', mem'. split; [exact Hms|]. split; [exact Hcs|].
  (* [comment removed for export] *)
  assert (OUT : forall a : word, outside a (so_regions sp) ->
                  outside a [(Z_to_bv 64 (bv_unsigned sp - 1056), 1056); (Z_to_bv 64 0x22d60, 4);
                             (Z_to_bv 64 0x22d88, 8); (Z_to_bv 64 w, 2)]).
  { intros a Ha. unfold so_regions, PF1_FR in Ha. cbn [outside] in Ha |- *. unfold in_rng in *.
    rewrite !u64_lit in Ha by lia. rewrite !u64_lit by lia. lia. }
  split; [eapply frame_mod_weaken; [exact OUT | exact Hfm]|].
  (* [comment removed for export] *)
  assert (KEEP : forall a n bs, rdn (run_segments RSEGS rc_inp rc_sp rc_mb) mem (Z_to_bv 64 a) n = Some bs ->
                   0x22d60 <= a -> a + Z.of_nat n <= 0x93a80 ->
                   (a + Z.of_nat n <= 0x22d60 \/ 0x22d64 <= a) -> (a + Z.of_nat n <= 0x22d88 \/ 0x22d90 <= a) ->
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
    + rewrite zero_lines_length. replace (0x93680 + Z.of_nat (2 * k)) with w by (subst w; lia). exact Hb.
Qed.

Theorem printf0_next_rz {RCa1 : RunCtx}  : printf0_next_rz_stmt.
Proof. exact (printf0_next_rz_of printf0_next). Qed.
