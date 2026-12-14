(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Arr Bytes ZBridge Tac InitMem.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW Require Import AImg RtCells ABase I_asan_memset I_asan_memcpy.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_U2ACall () := KReplay.lz_vm "##e8I47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libMasan_agrees_alloc_forced_only4LibA5ExecF9footprintI45stdpp9bitvector;definitions2bv00K!tu=N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1!v~,4Init9Datatypes6option00!sH<4list!sF45Logic3and00C56Stdlib6ZArith6BinInt1Z2le!vP>Z01!s`>t!sB<3pow!s}@2!sa=add!yct3Lib3Mem7mem_invC:!zlsUnpW5AsanW4AImg5asegs!u>x5Frame3stk!vb=sub!}Gy6Shadow5KHIGH!uUx4Step8rw_cellsK!{YA2I!w$xCells4cell00K!t0~!t0$1C!#5'?7Z_to_bv!v$B1!tv~!tv%4!}L|8bytes_at!#4o72eq!#5Q=3nat00C!#6:;length!|8<6to_nat!v[~!v[%5!uQ9or!#<$z!}_&7app_blk!t3~ow:unpoisoned!w/=modulo!tV~ow4KEND!zd|5wr_at!u7uSpec9AsanEmbed4shad!#B'~3rng!#C3~9evtF_mono!#<S~=I_!sQ$memcpy@!s2-_postC;!tIw3U1A7U2ACall7CANSEC1=a!tE-z!z;x6MState2MS!#?6~mkRK!#EXB2!tOt6Common8PropExec7seg_rom!yR~!yR?specC!#7P68eq_ind_r!#=C@;bv_unsigned!xz~e<!t3'_litC4!#6r%9micromega;ZifyClasses7rew_iff!#7A<of_na!#IC=max!t2B5mkrel!vX87iff_sym!t,34Znat5Nat2Z7inj_iffK!#>=:1!tMEapp!sK68ZifyInst@!uZ%_!#>,$_eq!t]>9is_nonneg!v1<8max!yC$I!tB5:ZM!tr,!s]$!xk$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#Pw<uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE2K!v>A!t8J5!t8E7!wo<8B!uq&C!z@@CZ!sT$Checker_sou!xL?bool!#Y8-!sF81!t@A=!t@0C!{<<4findK!sq@!|M02!vsD5Psatz06!sOK!x5=3nat!sEC1!u2N1!~Y@3!sD@!{@F3I!#\z9?!s<2>Riscv!sE+=machine_state!#\-92ex!#Kju!#:j,6ret_pc!#@j}5munch!{]=prod!{]?!sF$1!to~5wmono".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(* [comment removed for export] *)
Tactic Notation "callq" uconstr(SPEC) :=
  lazymatch goal with
  | |- evtF ?segs _ _ (MS _ _ _ _ _ ?m _) => eapply evtF_cut; [ eapply SPEC | post_call segs m ]
  end.
(* [comment removed for export] *)
Tactic Notation "callqd" uconstr(SPEC) "dropping" ne_hyp_list(Hs) :=
  lazymatch goal with
  | |- evtF ?segs _ _ (MS _ _ _ _ _ ?m _) => eapply evtF_cut; [ eapply SPEC | clear Hs; post_call segs m ]
  end.

Section CANSEC1. Context {rc : runConstT}.

(* [comment removed for export] *)
Definition amemset_postz (ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (SPV D c n : Z) (lo : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra (Z_to_bv 64 SPV) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(SPV - 2208, SPV); (D, D + n)] m m'
    /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo SPV
    /\ rw_cells asegs m' D [CB (Z.to_nat n) (repeat (Z_to_bv 8 (c mod 256)) (Z.to_nat n))].

Lemma asan_memset_callz :
  forall (RLO2 RHI2 : Z) (RNG : footprint) (ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (SPV D c n lo : Z) (junk : list byte),
  0 <= SPV < 2^64 -> 0 <= D -> D + n < 2^64 -> 0 <= n -> 0 <= c < 2^64 ->
  mem_inv asegs m ->
  stk asegs m lo SPV -> lo <= SPV - 2208 -> KHIGH <= lo ->
  rt_got m -> rt_got_ric m -> rt_shbase m -> rt_inited m -> rt_layout m -> rt_real_mem m ->
  rw_cells asegs m D [CB (Z.to_nat n) junk] ->
  (D + n <= lo \/ SPV <= D) ->
  app_blk D (D + n) ->
  unpoisoned m D (D + n) ->
  n <= 2^40 ->
  (RLO2 <= D /\ D + n <= RHI2 /\ RLO2 mod 64 = 0 /\ RHI2 mod 64 = 0 /\ 0 <= RLO2 /\ RHI2 <= KEND) ->
  wr_at asegs m (shad RLO2) (shad RHI2 - shad RLO2) ->
  rng_aimg RNG -> rng RNG lo (SPV - lo) -> rng RNG D n ->
  rng RNG (shad RLO2) (shad RHI2 - shad RLO2) ->
  evtF asegs RNG (amemset_postz ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc SPV D c n lo m)
       (MS (mkR ra (Z_to_bv 64 SPV) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 c) (Z_to_bv 64 n) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 0x5d378) fc None m (seg_rom asegs)).
Proof.
  intros until junk. intros RS D0 DN N0 C0. intros.
  eapply evtF_mono; [eapply (asan_memset_spec RNG _ (Z_to_bv 64 SPV) _ _ _ _ _ _ _ (Z_to_bv 64 D) (Z_to_bv 64 c) (Z_to_bv 64 n));
                     rewrite ?unsigned_lit by lia; eassumption|].
  cbv beta. unfold asan_memset_post, amemset_postz. rewrite !unsigned_lit by lia. intros ms' PO. exact PO.
Qed.

(* [comment removed for export] *)
Definition amemcpy_postz (ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (SPV D S n : Z) (src : list byte) (lo : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra (Z_to_bv 64 SPV) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(SPV - 2224, SPV); (D, D + n)] m m'
    /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo SPV
    /\ rw_cells asegs m' D [CB (Z.to_nat n) src]
    /\ bytes_at asegs m' S src.

Lemma asan_memcpy_callz :
  forall (RLO1 RHI1 RLO2 RHI2 : Z) (RNG : footprint) (ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (SPV D S n lo : Z) (src junk : list byte),
  0 <= SPV < 2^64 -> 0 <= D -> D + n < 2^64 -> 0 <= S -> S + n < 2^64 -> 0 <= n ->
  mem_inv asegs m ->
  stk asegs m lo SPV -> lo <= SPV - 2224 -> KHIGH <= lo ->
  rt_got m -> rt_got_ric m -> rt_shbase m -> rt_inited m -> rt_layout m -> rt_real_mem m ->
  bytes_at asegs m S src -> length src = Z.to_nat n ->
  rw_cells asegs m D [CB (Z.to_nat n) junk] ->
  (S + n <= D \/ D + n <= S) ->
  (S + n <= SPV - 2224 \/ SPV <= S) ->
  (D + n <= lo \/ SPV <= D) ->
  app_blk S (S + n) -> app_blk D (D + n) ->
  unpoisoned m S (S + n) -> unpoisoned m D (D + n) ->
  n <= 2^40 ->
  (RLO1 <= S /\ S + n <= RHI1 /\ RLO1 mod 64 = 0 /\ RHI1 mod 64 = 0 /\ 0 <= RLO1 /\ RHI1 <= KEND) ->
  (RLO2 <= D /\ D + n <= RHI2 /\ RLO2 mod 64 = 0 /\ RHI2 mod 64 = 0 /\ 0 <= RLO2 /\ RHI2 <= KEND) ->
  wr_at asegs m (shad RLO1) (shad RHI1 - shad RLO1) -> wr_at asegs m (shad RLO2) (shad RHI2 - shad RLO2) ->
  rng_aimg RNG -> rng RNG lo (SPV - lo) -> rng RNG S n -> rng RNG D n ->
  rng RNG (shad RLO1) (shad RHI1 - shad RLO1) -> rng RNG (shad RLO2) (shad RHI2 - shad RLO2) ->
  evtF asegs RNG (amemcpy_postz ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc SPV D S n src lo m)
       (MS (mkR ra (Z_to_bv 64 SPV) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 S) (Z_to_bv 64 n) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 0x5cedc) fc None m (seg_rom asegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_U2ACall ()) [] "#$Wzp%1p%2p%3p'2g0000S10Q!s%'g000Ng0024S11g002WS12g0035S13Q!s%1g003ZS14O1O1O1S15!s,%6O1S17O1S18O1S19Q!s%pg004?Q!tb$4kS1:!tY$!tQ$S1;O1Q19O2Q11Q12Q16O1!s8$g005P!s;'5O1S1<O1S1=O1pB1!uw$>Q!uz-!u}%62S1?Q1=O1S1@Q1@g006RS1Ag006mS1Bg007IS1Cf6O2S1Dg007gS1Ef6g008CS1Fg008`S1G!tp/HQ1GQ!v;%IO2S1JO2O2Q1DQ1Eg009>S1Kf7f5O2Q1JO2Q1BQ1Cf7O2Q1EQ1Kf8!s2%!sA,8O2g009[S1Lg00;<S1Mf=!s:$<cS1NQ1Mf>f9f=O4Q1Bf:g00>BS1Of>Q!tf&!s%+:Q!vj&:!vA$!s$3S1P!ty%Bg00>_f;!t3$@BS1QQ1MfA!sv1:!y@2!t,'!s%2!sA+!v<&RO1S1S!s2%T!tR5!s$/g00AeS1Ug00BES1Vg00CgS1Wg00EIS1XQ18!ta7:!tp::!s+1;O1S1Y!tPA!s$&2O1Q1UQ1VQ1WQ!tF9!ul5!s22!s+%!ut$ZO1S1[!tD|!uj2Z!su%S1\!t<?S1]!t?G3!t<::Q!t,3S1^O1S1_O1S1`!s?-!t3C!ss%_!ss0!sZF!t1-S1aO2!yT$EoS1bQ1VO1O3!s$-4Q!{7%B!sl4!tQ/!y]8!w|$S1c!tm0!s$2!ty7:!t#4^!sW,S1d!s/$!u]$!t~+!tt'CQ1]!utC!s%D:!s%O4O!uT>O1S1e!sGA!uA<D!u/'!uf$!uK%g00FO!uM$<!sD$4!sd%S1f!uk'f!sp-!sr,EQ1a!w0:!s%}!uoE!s$C!{17C!ug%g!s?'g!ug0!ui,F!#7#9:!s24:Q!zaU3!t%4!#3X:!s8%S!su,S1h!t:<!}r@:!s+=!sxB!y$/g00H1S1iQ1MfGfDfA!s9$ISS1jg00ImS1kg00JLS1lQ1=fBO2g00JlS1mfDO1O3!v}&IfG!zQ+KLS1nQ1mfEO1fBO2!{3/g00LnS1oQ1BQ1KfGfFO2fH!#=E%KfH!s6$G!#<8$!sK'HfGO2Q1OfJQ!#<S'fJfH!sL1!s7$!sP%BfKfJO2!ty$MHS1pfJ!sH%I!sY%pfLQ1KfL!sK+NmS1qfO!s='KO2O3Q1qfPfNQ1KfNfL!s8%BfMQ1FQ!#@4%!xE+;!v{%S1rO1O2S1sO2Q1AQ1BftfO!s2'Q1KfOfNO2f!sE'j!#A~$PUS1tftQ1IO2Q1CO3!sC+Q1tfs!s>,S1u!sq'Cft!u_%sg00Q5S1vO2!s$,!tK&sfQ!tK/QfOO2fr!s9&u!t40r!tL2!t1$!tv$BfrQ!t+1g00RWS1wQ1MfTg00T6S1xfvO1Q1OQ1xfuO1Q!s7%O2O4Q!sO%U!s@+!sJ$t!sJ%u!sJ%g00U[S1yft!#7CE7!{@9!#7}N:!}@-!#A}A!s$&3Q1yfufRQ1OfVfR!x|%yfvfUfT!s1%wfWfU!s1%xQ1xf|!ub+{!ub%|!ub$!sG$y!s=+!sG$z!sG%{!sG%g00W;Q1Mfzg00XaS1zfy!~Z%f[O2S1{fxfwfsfrflfkfjfifhfgfffefdfcf^f]!sS&ZO2S1|!s3&YO2S1}!s3&XO2S1~fVfWf\OHg00Z\S20fy!t#Cf[fZfYfX!s`-\TS21g00^3S22fyQ!tl&vfuftfsfrQ1|Q1}Q1~fqfpfofnfm!t+8bfaf`f_OOf^!#5>6:!#52,:!s;4!s5%!#EdD2f]g00_RS23Q19O1S24f\g00`4S25Q1MO1O7g00a]fz!uAe!vO$\fWfVfUf~f}f|f{fNg00cXS26Q10f[!}2$NQ1Mf]fXf0O4i201zpB0120fMg00d6S27!v'${O2S28g00d`S29f[g00fI!}u$kQ!#7?$VO2S2:Q1mfX!zn%!#3d%g0S2;Q2:O1S2<g00gPS2=Q1CfXO2O3S2>g00gm!sn$0!sw%O1Q2;!sf%O1!s?$kg00hR!#34%2;f1!sI$f0!t7+kf1f0!zy$ho!s1$2O3i211y!uC$1i221x!s1$2Q2:Q!tV$iRS2?!sv$<O2!u,&!s5$!tk$0O2!sV%S2@fXO1g00il!tp$k!#Q9&mQ10f0!s|';Q2@g00jQfXfXQ!t$$!uX$<O<fCO4S2AQ!ua$k>!vN&WO2S2BO1S2C!#5E$!sj$BO1O2S2Dg00kcQ1C!|T$2EQ1oQ1AQ1E!s9&!v%'=!sI+FfZO3!#6x'ZQ1C!sL,FQ1CO3O2O2S2G!s[&[O2S2H!uB'bg00lES2IO1Q1?Q2I!uh$m1S2JQ10f!tb$Kg00mOS2L!w^$g00mmS2Mg00nQS2N!s;'o<S2Og00o[S2PQ2Pg010;S2Qg010[Q!sN&Q2OQ!sD$Q!s?$1?S2R!sB;cS2S!y`$12NS2T!t}$CO2S2Ug0131S2Vg013XS2W!sA$4O2S2XO4g014;S2YO7S2ZQ!t,9Q!t$$Q2Xg014[S2[g015BS2\!s<$!t9%HO2S2]Q18O3S2^O4Q2YO7O7S2_Q23Q2PO1Q2_O8g015e!t2,QO2S2`g016Gf0f2Q2?g0179S2ag017YS2b!wd%!s6$89f0f2O2Q2bO3dg018e!u\%f1O3O4S2ci234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!zZ$6!sr$!#<A&0O2Q1Ef0Q!#X#&!s?'!xQ$dQ1Ef1!sB&!#Yp$pB1126f0f`fYO2i277__arith!t9$7i283z22!s3$8i293H!s3&9i2:4cstr!s4$:i2;2H0!s2$;O2S2eO6Q!#44-BfXQ1Of0Q1PO2S2f!}5&0fLQ28Q2eO6fKfJfIfHfGfFfE!sc&Y!sc$i!#4q$0fWO4!s]&DQ!#4g%}O2S2gQ29fYQ!}:$Q2CQ2DQ2EQ2GQ!{h,0Q1UQ2Ig019Dg01:0S2h!z5%:YS2i!s1%;BS2jQ!s%$g01;aS2kO1O1S2lO1O2Q!sX$Q!sS$Q2lO2!s1'kO2O3O3g01<@O2Q1b!|o$O3S2m!||,1<lS2n!t6%=JS2o!ya$f1Q!}9%!}s$pO4Q!}6&Q2M!{99!{P@UQ2VQ!|8&!#P:%2S2q!{=&!{8,!t&Ug01=hS2r!|_%Q2qO3Q2[Q!|A+!t&DZ!|^0S2sO8O8Q2`Q2c!{]%!{Q%!{H%!{@%i2<4__x!yA%<!x5&!{'$Q1Kf1!|b$!#_q,!va$t!{Y,3!{r%3!{V3!s+/126!s+$<S2uf0f]f^fTfUfVO5!{f%!{_%!{X%!{P%!{J,v!{J+X!tj$jQ1kQ2BQ1m!#:X$!zi&C!zi'~O2S2wQ29fX!zi@!yU%!yP'Q2K!y&aX!y&$!#5J$]Q12Q1r!#UN%!w~1s!wUC!tk$Bf0Q1sO2S2x!wQ$AQ2tQ1Ef2!w+9!#3b$]f?fTO3!vqEy!vq+Z!t<$Q!~X&!#Q[&nQ1mQ2gO1fVO!#O]/!w2%!wU0!sb&[!sb/f0!sa;fBQ2wQ!tO%!wu%|O2S2zQ29fZ!#3`A!~E,Q!~@$Q2pf1Q!~@&!~1o3!~1+{!~1fQ!~+,{!~+<!}]F!}U&!|O&_fTfWfX!|OG|!x\+!#86$!#Sp&0Q2gO2S2}Q28!~<&KQ28!s<$f0!y|%!x]4!sc'Zf0O2S2~!sb1f0O2fZ!sa4Z!sa2YO2S30!#<4$!tY%fY!s_1fAQ2zQ!u1%!yF'gQ!~j-!uA-2}Q1O!ye'XQ18f\O2S31O2S32!#;P$33!t9%3!uO$S34!uR=2~Q!sT-!uB5[!sQ,30Q2f!sQ$f0!u30@!#<\&!u3:!v--2}fXO2Q!t`?1Kf[!u,%5!sR$!th%[!th?!sY$YO2!sV&f0!sU/f?!tm5!w2'!vz-pf0Q2}!s['S3!#7+0pfZQ2~!sy+>!u`<!s^4[Q35!s^+=!tQ@qf]!tS%!#83%S37!ss0qf]!tU%!#8S&<!tU=!s`5!tW$!s`';!tW:!sU$2!#Ld$0f:!sL,!tu-AQ1Bp+01@!{8%A!xF&~O2!#Z;-!sH$!#[d9~!#ZV5!sV$!x,%~!#ZY,S38!}Q:!tU,Z!tU,~!tU$!sZ/f9!zT@AQ1Bf}!u@1|!u@1f}!u=:|!#\m6}!u:%|!u:09!u:>f}f[!tL+35!tL$!sW/f8!wr3f7f6f5!{m0yf{!#G2%!#S$$!sa&4!{a,!x/-yf{!#5d$!y~+:!td0yf{fZf0!sl+3!y}=!s_5[!s_-2!u041f0Oy!u0-g01>KS3;g01?RS3<!#~N%!s/~!s/A>!s%$!xR$3;f?Q21Q22p+01K!#6j%lO2S3=p+01Jp+01If>f=f<p+01Ep+01D!sM&kO2S3>f;f:f9f8!ww%!#YD%z!#]I%!#ZA$4f3f2f1OOfog01?lS3?!t=$O1fnQ24f0Q!#[''O3S3@Q1Ag01AOS3AQ1Ug01C!#>n%O2S3Bg01CPS3C!s9%Q1Of@Q1PO2f@O4Q1UQ3BQ!sC+!#98$3>O2S3DQ1KQ3D!#9L/i!zy%E!#d=$bQ3BO1S3FO3O3fmf0!{Z$g01D0S3GQ1M!s:%S3H!v]$LQ1M!#7k$I!s6$N!s6$fh!tW%A!#A~%0Q3D!#Bc/3EO1fgO!#B$,S3JO4!#Nk%0!tn0jO2S3KO2fgO4S3LO!#fj,i2=2m'!zC$=O2i2>2t!#?6$>O2i2?2t!#?J$?O2i2@2t!#C3$@O2i2A2t!z{%AO2i2B2a7!s4$BO2i2C2a!sl%CO2i2D2a!sl%DO2i2E2a!sl%EO2i2F2a!sl%FO2i2G3a2!t[%GO2i2H3a1!s5%HO2i2I2t!~G%IO2i2J2t!#T/$JO2i2K2t!#[q$KO2Q!|'~!|'X@!|',L!wY&mO!|:%!|,$!|$,F!|,$Q3=!{v2~!{x6!{v,pQ!{q%LO1fo!{q4Q1AQ!{i$!{:01Ofm!{W%m!{W4flQ1Kflfj!{7$!{/&n!{/&Q!{&%!s5,!zu0i!su%!zu+fl!#Iu/jO1fh!zs/!zp,fkfhO4!zZ/!zT'!zN'!zH'!zB'!z<'!z6'!z0'!z&'!y|'!yv'!yo'!yh'!yb'!y\'!yV'S3M!#MV$i2L3ms'pB112L!sD$!#F6/3;!z$~!z$S3@!xV<l!xV%lO4S3N!xY3@Q1Kf@Q!#4k%!#4c1Q!#4R$!#4H2!sp$O!xT/@Q3JO4Q!#3b0!x-~!x-@Q!x-'!x#6X!x#~!x#i!wh4kQ1Kfkf@!wgD!wY1k!}/0@!#8|2!wt~!wtmY!wt~!wt~fkfi!wt`i!wt6!#5}&@fg!#5}~!#5}L!x#9!wt~!wtU!#Er3JQ3>p+01Ip+01H!#<f+Dp+01CQ3K!#<f1!#E\4s!#<f,n!#<f%JO1fm!#<fLk!#76$k!#<f4jQ1Kfjfh!yS/l!#<f0l!#<f8g!su%!yg,j!yg0hO1ff!yg:iff!yg~!ygNf0i2M2PO!s6$M!s+$L!#M^+!#T32!#Nl%3;Q1zfzQ31!wm$tfs!#}M7_f^Q1{!#}y$fWfXf]f0OIQ20!xO&uft!#~/7`f_f]f\f[fZfXfYf^f1OI!{]/S3PeQ3PeO7pB0!s<$!s+~!s+zi2N2N0!w7$Ni2O2SN!s2$Oi2P2S!s>%Pi2Q2D!s>%Qi2R2D!s>%Ri2S2RS!s2$Si2T4junk!s4$Ti2U3src!s3$Ui2V2lo!s2$Vi2W1n!s1$Wi2X1!sc%Xi2Y1D!s1$Yi2Z3SPV!s3$Zi2[1m!s1$[i2\2f!sw%\i2]1F!s1$]!s+$>!s+$?!s+$@!s+$Ai2^3s1!#JC$^i2_3s1!u'%_i2`2s9!s2$`i2a2s8!s2$ai2b2s!#L6$bi2c2s!#L4$ci2d2s!#L2$di2e2s!#L0$ei2f2s!#L-$fi2g2s!{2%g!s+$B!s+$C!s+$!uO%E!s+$Fi2h2s!te%hi2i2s!td%i!s+$I!s+$J!s+$Ki2j2tp!s2$ji2k2g!s2%ki2l2ra!s2$li2m3RNG!s3$mi2n4RHI!tU%ni2o4RL!|o&oi2p4RHI!tG%pi2q4RLO!s4%qo").
Qed.

End CANSEC1.
