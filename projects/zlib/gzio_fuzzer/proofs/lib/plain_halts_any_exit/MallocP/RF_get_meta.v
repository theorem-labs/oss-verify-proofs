(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/MallocP/RF_get_meta.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names, addresses and numbers changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Lib Require Import Tac Image ZBridge SysStep SFModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.World Require Import Src_zlib_gzio_fuzzer_repro.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Malloc Require Import F_malloc_free F_malloc_fast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.MallocP Require Import RMallocRep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Spec Require Import STree Malloc MallocCtrl.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_RF_get_meta () := KReplay.lz_vm "##|tC99OSSVerify6Proofs4zlib;gzio_fuzzer3libDplain_halts_any_exit6Malloc7CeilWinAceil_window_holds!t+o;!t+-I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I!sK+4Init9Datatypes6option00I!uQ=Z!sD/!sf$5Logic3and00C56Stdlib6ZArith6BinInt1Z2le!vN>Z01!s`>t!s`@2!s`<3pow!tz82eq!ty>6shiftrC!u\8not!t>=sub!sC=mul!sy88eq_ind_r!{1aCommon8PropExec6v_srli!|,g9!s,%Rep2wzC!{~@;bv_unsignedK!|PD1!ssADZ_to_bv_obligation_!sYB7!sY&K!xd;1!|[A3Sem5alu64K!sN@5Instr5aluop07!}WI4zext!xRp8alu!xTe3Lib8StepFast;sf_evt_step!s|d5Image5psegsC:!ss^7!z@%P;RF_get_meta<WithCeiling0>r!s='_post!u0eFrame3mkRK!#6&B2!xAp7seg_rom!z=Hinstr09!udd6MState2MSK!{0Itree02!sSO1!vfD!}P<?!s<2>!t,$!sE+:fetch_word!#:v;4bool!#=G-!sF82!tPZ8is_ecall!tN=prod00I!xCM!tz>!sr$!#4vA7DecodeC:d!s-$_any!#3&l8sf_congTK!vNY>machine_result01I!snY=!sn'state00!uXd4Exec3evt!}4N5!sRG;branch_con!x%E!|F&6bv_eqb!w}u!#;IE2w0!#<V@6bv_add!#;?Is!#;?b!u>0<sf_!vn&pc!~1B!#E+<3eqb!#Bm76!#Bm$!t~d7ZBridgeBinr64!#AL'_lit!t&l6zr!sv$!u[;>pow_pos_nonneg!#G274True!#G4=:pow!sf&!w3=lis!}~$!sj&9micromega:ZM!s1';!t#%!uf$!#Jb3!sr30K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKin!#9l=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE2K!v>A!t8J5!t8E7!wo<8B!uq&C!z`@CZ!sT$Checker_sound!sXA=!sX0C!zT<4find!#Q#<eqb_eq!#Ofraddi!#7m@9bv_!#4E$!#8=En!sKFnot!#9TF1!#F1j6ret_pc!#>8dStep@!#P~&lit_self!#93<ad!x<=7add_0!#T}q9b_addsex!#@&N4!#AHh8evt_done!#YB9x!#F+3!s@,!#<o<7eqb_n!{\uslli!#ZyAl!#U3M3!tnp!#T`$lli!x4N8!t|N1!#^h?3!#\n;trans!u`uaddi!}RiD!#Av'!}['add!#HIS6C!#:&;negb!#HgLltu!~{=lt!#a<<4la!#E2mA!#E+-_!t%$!xP75proj1!#:<'4Bool!s'$=negb_true_if!#5E<6ltb_ge!sg6>!sg$fals!shFlt!tl89F!se%!#;g=?!}m%_mul_pow2!#DK?!#3y<4ones!tr=modulo!sF<9land_!si$!|7`!#e'2;wz!#J<'!#?$59SatDivModCZ_mod!#HZ%!s,&!t|=mod_small!#7$<div_mo!w==3div!sC<=mod_pos_bou!#G'=:comparison!#W{=!sL/2K!#Km<!#>wd9LiaTuning9zify_done!#LFA!z,7!#LF:3!#FLC5Psatz06!sOK!#Gf<3nat!sEC1!t5K4!#H-=3Pol!spM5!sOK7!vvN!wJO1!~}@!wh7!#Mb2!sJG7!#K~H!#N&E!#M[E5!#BY75False!#Pp7!sf24".
Open Scope bv_scope.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Malloc Require Import CeilWin.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Lib Require Import StoreFast.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.

Module DJ.
  Import Ltac2.
  Ltac2 prune_reld () : unit :=
    let bad := SF2.bad_heads () in
    let gv := SF2.vars_of [] (Control.goal ()) in
    SF2.prune_with (fun ty => if SF2.plain_arith false ty then SF2.clean bad ty else SF2.meets (SF2.vars_of [] ty) gv).
  Ltac2 prune_reld1 () : unit := Control.enter prune_reld.
End DJ.
Local Ltac dj_prune := ltac2:(DJ.prune_reld1 ()).
Local Ltac dj_one := first [ Zify.zify; xlia zchecker | sf_unhide; dj_prune; Zify.zify; xlia zchecker | tlia ].
Local Ltac tslia ::= first [ exact I | repeat lazymatch goal with |- _ /\ _ => split end; first [ exact I | dj_one ] ].

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Lib.ZBridge.flia ::= first [ assumption | OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Lib.ZBridge.slim; lia | lia ].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Lib.ZBridge.mlia ::= Z.div_mod_to_equations; lia.
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Lib.Step.slia ::= first [ exact I | lia | split; [lia|exact I] ].
Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Lemma land_pow2_testbit a i : 0 <= a -> 0 <= i -> Z.land a (2 ^ i) = 0 <-> Z.testbit a i = false.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Ha Hi. split.
  - intros H. destruct (Z.testbit a i) eqn:E; [|reflexivity]. exfalso.
    assert (T : Z.testbit (Z.land a (2 ^ i)) i = true) by (rewrite Z.land_spec, E, Z.pow2_bits_true by lia; reflexivity).
    rewrite H, Z.bits_0 in T. discriminate.
  - intros H. apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec, Z.bits_0.
    destruct (Z.eq_dec n i) as [->|NE]; [rewrite H; reflexivity|].
    rewrite (Z.pow2_bits_false i n) by lia. apply andb_false_r.
Qed.

Lemma sllw1_word' i : 0 <= i < 32 -> Z_to_bv 64 (bv_swrap 32 (Z.shiftl 1 (i mod 32))) = wz (sxv (2 ^ i)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros Hi. rewrite Z.mod_small by lia. rewrite Z.shiftl_1_l. unfold wz, sxv. rewrite Z_to_bv_mod64. reflexivity. Qed.

Definition rget_meta_post (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 a6 a7 gw : word) (off16 : Z)
   (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists a2 a3 a4 a5,
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 gw (wz off16) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m (seg_rom psegs).

Lemma rget_meta_tail : forall (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 gw : word) F fc m
   (off16 mword maplen : Z),
  0 <= off16 < 65536 -> 0 <= mword < 2^64 -> 0 <= maplen < 2^40 -> Z.shiftr mword 12 = maplen ->
  (maplen <> 0 -> off16 <= maplen * 256 - 1) ->
  evt psegs (rget_meta_post ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 a6 a7 gw off16 F fc m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 gw (wz off16) (wz mword) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x24c1c) fc None m (seg_rom psegs)).
Proof. ltac2:(KReplay.run1z (kr_t_RF_get_meta ()) [] "#&60p%1p%2p%3p%4p%5p%6p%7p'2g0000p,4CE__O1g001N!s4/2fS10g003IS11g003gS12Q!s%1g004LS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%vg0051Q!tn$5]S1;!te$!t]&<O1S1=Q1:O2Q10Q11Q!ta%>O1S1?!sc%6BS1@!sD'5O1O1O1pB1000g006dS1AQ!s%$g007BS1Bg007]S1Cg0089S1Df2O2S1Eg008WS1Ff2g0093S1GQ!vJ4!s%18!tr%H!tA%!s$'S1IO1S1JO1S1KO2O2Q1BQ1EQ!t$'QS1LQ!t'&!u\&M!s6$!w,$NO2S1O!s]2Q1LQ!sK&!tK+<!sa%PO1S1QO1S1RO2S1SO2O!t4$nS1T!uj%:HS1Uf4!sd-;!tG+VO1S1WO1S1XO2f3O3g00:hS1YQ!sd$f4Q1DO3O1Q1Cf7g00;AS1Zg00;^S1[f5!sz$HO1S1\O2!s3$3O1O2O2!wE+<;S1]!wm%<Yg00=mS1^f6!z[$?>S1_!w{$!tU$`g00?hS1aQ1`Q1Xg00@KS1b!s4%O2O3S1c!v6%:!tl$:f0g00A>S1dQ19Q1UQ1_!s/$^f7O1O2S1e!s_%2S1fO3i201bpB012!s]$dS1g!sp$!sc46O1O2!s`+h!vm$B>S1ig00BfS1jQ!u8+CRS1k!to$9Q1cO3S1lO3S1mg00D=!sM&Q!u+$6!u%%Q1mQ1hQ1:e!w1$ESS1ng00FiS1og00H6S1pfXfWfVfUfTfSfRfQfPfJfIfHfGfFfEfDfCfBfAf@f?f>f=fLfKf<f8f;f:f9ONS1qg00IcS1r!so6<Q1^f8O1!vC&fOfNfM!si$!t1>OOf;!vF'!yZ/!s%%!{z2!s;/;Q14!|&1!z4%s!s922S1tf:g00JnS1uQ1:O1S1vf9g00KPS1wQ1oO1Q1aQ1>!tP$!t22!tM8;!sD1!s>+!{S$x!tZ,y!tm5z!s95{Q1b!tL${!zG%|g00LeS1}Q1j!tg$=Q1X!sJ$=!tp$z!{m$3!sA7y!sA'cO4S1~!s:$4O1S!zU$MQS21g00N\S2!{O$!s+@g00OI!vM%23g00P6S24Q1:f=O2S25Q23O4Q!s8%MO2S26!s8/RO2S27!su'3!s<&EO2S28!sN$S29!sS+VO2S2!tP2!sY'IO2S2;!sY&<!s;%!y}&O2!sS3AO2!sP&=O4!t,+XO2S2>!u]7!s^'K!s^+?!s8&PO2S2@!sN3C!sN+A!t++TO2S2B!s~9GO2S2C!sY&D!s;&OO2S2E!sQ3?!t%&O4S2F!s,%GQ1v!wi=!s_'LO2S2H!t2&I!s;&QO2S2J!sQ3D!u5+KO4S2L!s=&UO2S2M!t+9HO2S2N!s\&O!wE'f!wA5@O2S2P!sO&Q!wD-WO2S2R!u8?J!te+S!s8&<!t-5B!sK+T!t%+SO2S2U!s{9FO2S2V!sY&W!s;&NO2S2X!sQ3>!t%+Y!w?%ZO4O4!#4D5!~f/sO1S2[O1S2\O1S2]!~++2^O2S2_f:Q1vf9Q!#3f%O7Q1gQ1@Q1?O1S2`!tI$?Q1|O2S2aO2Q1TQ2`g00PXS2bQ1oQ1tO2Q2aO3dQ1gg00QZS2cg00R:S2dO2S2e!sZ$!s9$ZS2fQ1|O1Q2d!sW%Q1@g00SZg00T:S2gQ1AO2S2hO1S2iQ24Q2hg00TfS2jQ!sD$Q1~Q20O4O2S2k!t^&ig00UFS2l!t&&kO3dg00V7S2mQ!#B;&WJS2ng00XRS2oQ21!zp=!s+%YQ2X!#30%UQ2WO4Q!y4,!xn&Q1^f9!~>%T!y`-YO2S2p!sR'LQ!zr,OQ2@Q!z4%O4S2q!|GC!#4Y$S2rQ27Q29O4S2sQ!#40+!#3m%f0O2S2tQ!#3S&!#3I1?Q25Q!~g%BQ2FO4S2u!yO$<Q2_f;Q1vf:!xm,O2i211tpB0121Q1iQ!#>$$7O1Q1lO3Q1ff0O5Q1]Q1Af7!#B:$YYS2v!xz$pfY!#<^3!#<D>MfLf=f9f<f;f:ONS2w!w`-!v=5!us6!#@I'f0!#@<%O2!v$/!ua?3i221z!ua$2!uH&6Q1AQ!uC%!tZ[!wU%x!tUN!tP'n!vb$q!s|'!#6V4!yb2!tB-6O2S2yO2!yt&!zj$!~}$S2zf;Q!~F4!#?-92!#?=6!s5+x!#>Q2!s$1S2!#>_&2!#>_$2|g00ZcS2}g00[O!#>F3X!#>\-D!s<'D!s<+1!tJ$V!t&%!#>b$PO1S30Q1bQ2~Q30!t5$31O4S32Q20!ww$!uf$c!~S%\AS33Q19Q2y!y?'DO2S34O3S35!#CU6!s+$2[!tB$36!uQ+37O2S38!sX6!#6Q,39O2S3:n010!s#$20000S3;!#6b7!#6Z'2|O2S3<!#6Z&Q!#6U$2_O2Q3<O3dQ!#6@&Q2fQ2!#6;/!#5y&Q!#5t'!u}$O4O2S3=!#5t&Q2l!s^%3=!#5o$\nS3>!y[$nQ!#5b/!{LO!v/$?!{L8f0!#3]731y!{P$3!we%Q!w`'g00^AO3g00^fS3@!s;$_g00_KS3AQ2~Q19Q31O3O3Q!sD'!wN&20O2S3BO3!w9-101Q3;g00`6S3CQ35Q2^Q37Q39!y7$~Q31Q1!vJ%!u9$D!s4'9O2O9O4!sX$c!v|$c!~%$3E!wE&!t~%3?Q34O3f0O!u>%!sA-!v7%9O2!sH-!#5n&\f[fZ!#5t/!#K:>PfOf@f<!#K@%N!#:ME=Q2J!#:M%:Q2<!#:''ZO2S3F!sL'r!#:W+<!#:W$9!#:W,\O2S3G!t+73Q2E!#:&$3HQ2BQ2D!#9_/?Q2UQ2A!#:v$!#:sB@!so&IQ2MQ2OO4Q!#;s+I!yy0:O2S3JO2Q2K!tt-[O2S3K!t':!#=I$S3LQ2P!#=L57!#=@%!zf$?!zF%f1Q38Q!}m3f>Q1vf=!#8|041KpB1124f1!xg68!xg&S3Mg00aMS3NO3!yt&1D!}D%!s1$!#Sl%3!}]$OO3S3PdS3QQ3P!#9|$Q3O!sO$!#Am%amS3R!#TH&!t8$;O2O2S3S!z^%TQ3N!#9;&f1Q1Df0!#Sp$2cQ!s_+!vf$!#5S$U!sV$g00bJS3V!t>$S!t>+Q3Rf0!sO&W!t#/0f;g00bf!s,$dB!s,$eRS3XQ1MQ1RO2S3YQ1F!uU$MO2S3ZQ1C!s4$RO2!s?'S!#Xc&!s+%S3[!sK'!sY$\g00f:S3]g00fVS3^!t&%f1!tT$000i252Ha!t`$5S3_Q3\Q3]!si'!t'/!sF$`Q!tl&NO2S3aQ!ta,!s7$b!td'OO2S3c!tg1d!t&&!tR&N!tR,!tL'e!tL1!sk$f!tO1g!#AV$g:S3hg00gZS3iO1g00hFS3jQ!s3'fS3kQ1Af1O2S3lg00iDS3mQ1A!sE$ibS3ng00jFS3o!s;'k1S3pg00kPS3qQ3qg00l0S3rg00lPS3sQ!sQ&Q3pQ!sG$Q!sB$m4S3t!sB;XS3u!u#%nCS3v!zu'S3wg00nfS3xg00oMS3y!sA$3O2S3zO4g0100S3{O7S3|Q!t,9Q!t$$Q3zg010PS3}g0117S3~!s<$!t9%MO2S4!#cE$QO1O3O4Q3{O7O7S41Q1uQ3qO1Q!uP9Q!tGEQ3}Q!t=%40Q19O3S42!t0-3O8g011Z!sj,rO2S44g012<f0f2!#8_$Q3N!#<D%cg012nf0f2O2!|5$dg013Z!vS%f!u5$S45i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1!yy$9S46!su$B!yy%!~K$47Q1Ff0!{S$!#dK%!sB$1!|r$f1!zF$O2S48!zH-9S49f0f@f=O2i2:7__arith!tB$:i2;7__sat17!s7$;i2<!s7&8!s7$<i2=!s7&9!s7$=i2>!s7%20!s7$>!tA%:!#3|,f;!yR%4;!v;$Q!#hL%B!sG,1!uF%<!sF&TQ1Af2f1O3S4=!};&4>!s>&1f0O3S4?!sd,2!|;$4@!sd$S4A!sX%Q4A!sX&3f2O3S4B!#eY&149!t@%f1n20!#88&12!s-%0i2?1m!w<$?i2@1n!s1$@!u+&4>!vd$?!s+$@f0f=!xQ&S4C!t=&=Q1DO3S4DQ!#ff%14YS4Ef`g015m!{:$WO1S4FQ1aQ4!#3|$b!s/%O!tw$GO2S4H!#fU,g016US4IQ19f0g017:S4JQ19g017_O2S4KO3S4Lg018DS4MfaO!#4O$120!#9;%1_Q19f`O2S4N!#8,%1:Q!sx$Q2xQ!st$!#FN,!#i&%S4OO3S4PQ!sz0!#M5$:f`!tn+!so%f0Q!sV%QQ!tR3g!sK$Mf`!#go$!t6$4NO2g019SS4R!s?$6g01:jS4SQ4N!v&$g01;GS4TQ4NO1O6!#Cw$f`Q3A!vL$9Q4GO3S4UO3S4Vg01;hS4Wf`Q4F!s@$!#h0'!u]%4VQ4KO3!tU&!#h?$!#M}&pfaf`f_f^f]!#B{'!#gG&!#g76UfTfEfA!#C%$ONS4X!#@t<!s+%WQ2:!#Bq$3KQ3L!#@O'!x,$Y!#@I37!#@I$4Z!#C&+A!#C&$S!#A4,aO2S4[!#A49B!si&\Q2pQ2I!s[+]O2S4]!sO&3IQ2>Q2OO4S4^O4O4S4_!#C:BM!t#&`Q3FQ2rO4S4a!t&&^O2S4b!sX4!#Ec$S4c!#CX/?O2S4dO2Q2<!uJ-!zb$e!tI:U!so&fQ28Q2?O4Q!#Ey'3HQ2RQ2D!u;%g!s,%hfDQ38fCQ1vfB!#RM;!#j11H!#R&34i!#R&%4i!}X%jg01=?!#Qd3\!#Qz-!|U%!#i],!|c%3!zt&k!#QY%!tr$!|>%!tv2O7S4l!#P+/4jO2S4m!#P+138O2Q4mO3dS4n!#P//4j!#P/&S4o!#P28!tV$O4O2S4p!#P2-!sa$4p!sa$qQ!#^y&!#P33!s+;D!wS$!{U$GQ3HO4Q!xB+4f!{:,B!{:%?!xn-bO2S4r!sR'aQ!ye+4c!{/$<O4S4s!xM%t!ziC!}%%S4u!}+'S4vQ!|}+!|l,!zN$@O2S4w!|r,!|h24\Q2V!|W%4]Q4^O4S4x!tV%yfEf0fDQ1vfC!#RE-!#^w%!#4-$!#4l$aQ4UO3!#48'aO1f0O5g01=kS4zQ1oQ2og01?:S4{!ti$:Q!s/>1TQ2of4Q21Q1rfffefdfcfb!#4|'JQ1^fFO1f3f2f1f0!#Q+1!#593OOfIQ4MffO1fHQ1vfG!#Lb0A2a5!uK$AO2i2B2a4!s4$BO2i2C2a!#8>$CO2i2D2a!uu%DO2i2E3ms'!s5$EQ4lg01?TS4|!uVJ!z,FSQ3F!z,%4YQ4Z!yc+cO2S4}!x/'u!z7,E!z7$3L!z7-eO2S4~!y_:>!y_%50Q4]Q3IO4S51!y7,4\Q3G!y1$!x~$52!zVCp!su&3Q4bQ4cO4S54Q!{\,`!zV0C!#cM$r!tz-dO2S55!t':!}/%S56Q2;!}253K!|~$S57O4S58O4O4fHQ4MfeO1fGQ1vfF!#]2,!yo%!ym3]fI!vc&!yo+!ym@fJOO!t3=!#>e%A!|>&B!s-&C!s-&DS59Q4dQ!yF>!y=K<!w@'!w='!w:7^fD!#4D$!w7%!w,256!#5$&S5:Q4eQ57O!#X65!y42!x=/BO2S5;O2!yF&Q!z^+!sT&uQ2N!#>`$!#4W-3FQ2SO4S5<!y{%fGQ4MfdO1fFQ1vfE!wz4!wx3\fH!uR&Q5;!w{&!wy@fIOO!t4=!w{;fX!wo6!wfKO!|w'!|t'!vc7^fC!wf%!v]2!#8$$!v>%!wU4:!#9v6!wU$AO2S5=!#9|+!y$+!sT&`Q2C!xz$!yJ$s!wD&FQ4MfcO1fEQ1vfD!wD4!wB3[fG!u0&Q5=fZ!wD$!wB@fHOO!t4=!wD3fW!w<,!w3+4yfEQ4MfbO1!#::3!tu&!ts3ZfF!#=,%Q4w!~2$0!tsAfGOO!t4=!tu'fVQ1g!td&1r!#H:5E!#F_%Q4d!zSC!#HP$OO!#Al<O2!wk%O4!z@&59O2eO4!#eV%4XQ4lO3eOBi2F3sfEpB212F!s+$4i2G1H!s1$G!s7%!s+-G!uC$4!#Q-&MQ2dO3Q!#`99Q3T!sF$!sZ$!#_p4U!sc&!#_X4W!s]/0f;Q!#SQ,4;!s]%!#SG14<!s=&YQ4=!$=?&S5>!s7$?O!#b}&4@!sM$S5?!#S#%5?!sH$B!$=r+1?n!#Rx>!td$3i2H1x!s1$H!tX&5!#Rs$3!s+$HQ4C!s~$DO1!#R`'@O!|}&>O2S5@Q1_Q1`Q!$:7%GQ15O1S5AQ!$::$5AO2O3S5B!$::1!si%g01AcS5C!#cR%4dO2!sX%2S5D!#Q%1!#Px$!sR+5@!sR-EO2Q1ig01BCS5FQ5@Q!$9o'5BO3S5GO3S5Hg01BoQ5@Q!t]$!#Pa&5HQ5E!#PR/4X!#IA$3:!#K5B!$6dF!s>2!#t&+5I!#Kd35J!s95K!#Kw%5K!vi%LQ1}Q5F!$6<5!sd$!$6W8!t:$2O3Q5BO4S5M!#vS&!#5o$!#P63!#H{24!vG$D!#OG+4eQ!#NW$fD!#Vj,!ua-2\O1S5N!u?+2S5O!~=4!#M$/5LO2S5P!#M$2:O2Q5P!#v-25L!#v-@!uX$O4O2S5Q!#Lz-!s^$5Q!su$!#Lw9!#KQ4!#K/2t!#Ju,!#JV%5RfEQ5O!#JW<1iQ5FQ4dQ5GO3Q5D!$&L,?Q!$$&'1p!#7n5!#6<>VfUfFfB!#si$!#sW-!u<E!#<#+Q5Cf0!|[&!#MJ/!uS%!uP:!$$m0!#Y,'!ycJ!tG+?!tG$S5SO2S5T!yx9!yQ4!}?R2!s>:;!s%C3!}E3!}K'U!s3/V!sF5W!s95X!}~'!$H}$5Yg01DEg01E1S5Z!}j7W!~,=V!sA,4F!s8$UO1S5[!#b]%5[!t2%\O4S5]!~KW!#`g%SQ5Sg01E]S5^!#b&+5_!wn6S5`!~k6;Q!~c,S5aO2S5b!~fBYO2S5c!~f25OO2Q5c!~f4Y!~fB]!~f+d!~f0YO1Q5d!~f9!~'%b!~'AZQ5T!#cE+5\O3O3S5eQ5_g01F;Q1:Q5e!ve,!#:T%TO2Q!vh-!sT&YQ5T!w}$\O3g01GoQ5S!sM-6O5!|t,!w+$!vb4!$1nH!$/1,1!|F2!s>+<O1S5f!zw/g!{23!s$3S5h!{B'h!z6%iQ2}g01IJ!zz7g!{=1GQ5fO1S5j!sI&5j!sD'2~Q!#?/$!s/$!t$%kO4S5l!{8&!v&$!$22%1J<S5mg01JZS5n!w3$_!#eB&3O1S5oQ!$1^52Q!$2',5pO2S5q!$1^15r!znBiO2S5s!zn3bO2Q5s!zn4i!znBl!zn+t!zn0iO1Q5tO3dQ!$1Y7!#8=O4SQ5Cf@!vr$!zL/S5u!#8M7!#^O<!$1i&5o!$19%5bQ!$1R'5k!$1R,5bQ!$1G55rQ3CQ5oQ5aQ37Q5p!$1B%5kQ!$17'5p!$17%5oQ2cQ!$1,'5mQ!xV&u!#b^&3O1!$160!sJ+!uo/B!uo2S5vO2S5w!#V-&!sl+!#=%&!#Y&4!#LE>YfXfIfE!#LK%!#=%,!#\:4!#[p<!ty&C!ty4x!#\0-55Q!#[='!$-r,!{%3!#ZE5i2I2K2pB112I!$-s'!vL8A!y=4!#Tf&!|d$y!#x6$!#Ll$!#5;%wO2S5z!#Lw+!}M$KGS5{f0!$\8+E!uG%|O2O1S5}!$,j/g01KdS5~Q5vQ!#lK/!s%~!s%Z!#>I&S60O1S6!#6#?!s$iS62O2S63g01LBQ5vO1S64!#Pg'5mQ5{Q63!w/,D!w}%O1S65!$2A%1M]S6!sX15~Q5xQ62O2Q5|O2S67O1S68!#}]'2c!sL&!y,%D!y,2!s`%!tB+F!#3X%69!#Rb%1000!sm&67!#Qs$6:!tO,69O1S6!$#;$!#Qx'N8Q67!}C$4Q6:!#S125{!$#R%6!#S:&Cf1f!$e5'S6=Q1Cf0!$%y$!sX'!$#F$6>!tP&!#SE&6?Q1Cf2f3!$es+1NY!#SFD!#SA/6=!#SA-f0!vK,E!vK7S6@!vN,G!{s$6Af1O3S6BQ1CQ6AQ6@O!#}8%Q4EfhQ!$#0/Q4LQ4Mfi!#~_9hO2S6CQ!#~_+P!sT1!#~9&h!sw-Q!sw4!#~+&hO!#~++6CO2Q4R!s:$6Q4SQ6C!$:f$4TQ6C!#}u,hQ4UO3S6DQ4Wfh!#}b96D!#pP'h!#}b4ifhfg!#ot/[!#o_=]f\fMfI!#hv%NS6E!#6m/!s+53LQ4b!#c,%}Q4u!#k\'gO2S6F!sX13!#nX&S6G!#cH+I!v8$4ZO!#lA+iO2S6H!tC73Q3G!si&IQ4[Q4\O4S6JQ!#nk'50Q4e!#nT$6!$@k$!#n=@4]!su&LQ4rQ4`O4S6M!tU&fO2S6N!t#'3!#9U5G!#>A46OO2Q4c!uD-!y_$P!uD:K!tM&QQ26Q4f!#k'-56Q4Y!#j}$6RO!#p]$6SfLQ38fKQ1vfJ!#F;'4jQ!#|3'!sI$!zE%!sM2O7S6TQ4nQ4oQ!#zgU3HQ4Y!xZ%55Q56O4Q!uM+6Q!x?,J!x?%f!uy-jO2S6!$`7&6MQ!vt/4[!#rT$6V!wuG!z'%S6W!z-'S6XQ!z#+!yn,!wk-H!wk6Y!z1,!z#26IQ2X!yn$Q4~Q!yZ%O4S6ZfMf0fLQ1vfK!#L@5!#zv-i!#zv0i!#zv$Q!#zq&Q!#zlTnfmflfkfj!~-+RQ1^fN!#s{,!#XE4!~C0OOfQQ4MfnO1fPQ1vfO!#hi4!#s{:!s-&EQ6TQ!#zHm4ZQ4r!yf%6FQ6G!yD+kO2S6!#oS&6W!yp,M!yp%u!yp-mO2!y@:e!#4E%~Q50O4S6\!xX,6IQ55!xR$!z1G[!tr&NQ5!s-$!{-+L!z'6K!z'4O2Q4`!u$-lO2S6]!t::!|n%S6^Q2J!|q54}!|e$S6_!u0%fPQ4MfmO1fOQ1vfN!#Mw,!yN%!yL3efQ!vf&!yN+!yL@fROO!t3=!#zKC6`Q6O!#zKe4c!wLG^fL!y6%!w4%!w&26^!#4d&S6aQ6PQ!vc%!xk3!y=2!xO5J!#3T5bO2!yd&Q6!$/O06WQ2@!#;^$!#4S-4rQ4ZO4S6c!x7&OQ4MflO1fNQ1vfM!x74!x53dfP!ug&Q6b!x8&!x6@fQOO!t4=!#z`;`!#z`\3I!}:3!vx7^fK!w{%!v]2!#7|$!v>%!wj4a!#9o6!wj-I!wj6d!#:2+6!$s906LQ2E!yL$Q6NQ!#9}$O4fNQ4MfkO1fMQ1vfL!wY4!wW3cfO!uE&Q6dfb!wY$!wW@fPOO!t4=!#zu3_!#zu56ZfMQ4MfjO1!#:93!tu&!ts3bfN!#=;%Q6Y!~\$0!tsAfOOO!t4=!#zu'^!#zu/!#EM4M!#Cr%Q6O!zhC!#Ec$OO!#@V<!#zu36`!#zu-6EQ6TO3eOB!#zn,I!#zi,I!s+'012I!#LK&y!#y~-!#T,/}!#y~/Q63Q!#P>,65!s^%!#Ou'68!#Me%!s4%9!#NR,!s:'7!$Mu$6!#]o&6;!#OL,g01O9!#Nw,e!#Nw26!$OB&F!#NM$!#Nn&fQ1F!#N1$!sO'>!t6&g!#Ne&gQ1Ff3!#OK+g01O[!#NeC?!s+$!$Nu&6f!$Nu-Q6BQ1FQ6@Q6AO2g01P;!#[?+!xs3`!$;{?\f[fLfH!$0?%!$esFr!#I6&!#I3&Q!#H~5^fH!#3i$!#3S$!#HY16QQ4e!#HH'!#H7$!#3w3!#K#0!#3w4F!#q:$6h!#>713!$0f$!#Lw16GQ2H!$<I$!$<?-4b!$<3%O4O4fKQ5qfJQ1vfI!||/!z]&6h!wS$F!#S%$f0!#VF;I!#Rv$i!#3M%2f0Q1[fF!%=I%!#~>%6jg01PZ!u=$Q3YQ3[Q3_Q3`Q3aQ3dQ3eQ3gQ3hQ3iO1Q!$_F'1QCS6k!$Zt%!$_<$!$[sAwQ3x!$]+%!tH$!$[m$Q44Q45!}H$6!s+$!$X~$8!$a7%5AO2f!$X^$:!s+$;!s+$<!s+$=!s+$>!#Rs$!v+&Q6j!v,<!xx$O2!~C'!sU$1[fGQ1\!#a]/6lg01QaQ1N!sk$!w2$!#_b-J!sL%m!vu,g01R?S6nQ6l!$c:$6og01R_!s6$N!vtKQ!vo\1N!voE3b!vgK6oQ6i!vF+6m!z+&6n!vO&I!vO4p!ul&qf0!v3,fJg01SBS6r!%Im%!s7$T\S6s!so&H!so4t!so$!xk&6tO2Q3f!s4'!tM'J!s\2!$`+%!#5&$!#5B%!w8;1A!w;43l!w6,n!w69!$dM_!wg%KO2S6u!$dJ'!$eQ'43O8!wy;!vg$9!#8L%!$c&'!%I-$!$bi0f0fPfMO2!xNAi2J!$b@%1!s7$J!x_+nQ!w@&fJ!xf,q!{`'fL!#3G,6pg01UMQ!xb$Q6s!s/%!wz,p!wz8K!wz]g01V0!sm&N!sm7Q!%J1&Q1O!$ah$6v!$7R$1A!s^&O!z#4w!s@%Q1Og01VQS6xQ6w!td&!v-$!s3%S6yO2!#=2,V!s@&Q1gg01WUg01X;O2Q3ceO3!$g_'Q6yO2!vw$y!sy&g01Xag01Y=!t`&P!u@7S6zeQ6zp-0p-0Q!#>7%!%P0'1ZRS6{Q3ig01[2S6|g01[^S6}!sD%\GS6~!s1%]0S70Q!s%4g01]OS7!#i}$72O1S73O1S74O1S75O1S76O1S77O2S78Q!s~']nS79!s1%^WS7:Q1A!vg-7;Q!tD$Q76O2O3Q!sQ$Q!sL,!#<l$!sI&4O2S7<O3O3O3Q6|!t1%!sC'!st$=!s:&!sm&!t'+5!t'%<!s`'7=!sf+g01_8S7>!s1&aS7?!vP$!#o_$2!s%L!sSP!sV%I!#n'B!s$F2S7@!u\'!wn%7O1S7A!sA%BO3!v0'>!s+$!sR+AO2S7C!sE3!uq+2!s%~!s%oJ!vAF!s$NS7D!sKE!zQ$78!vy57<O3!vh4!#u$O2!sV~!sV%!#uz~!#uz&!}h,3O2S7E!}h%!}2,g01`JS7F!z:9!wI$2Q7=!zz<2!~+$!~H0!#37'!v,R!sV~!sV$60!vMF!s$`S7G!vN%B!z;5!sA'C!wF'g01a6S7H!#K%$!#K/%6{Q3i!#5l%!w[,=Q7EO3Q!sR%!#A+&!$,&$!#I;'abS7I!sT$!s+$!%%g$3O2f2!s2&5O2O4f1!sF04O2f5!#F&&O4O4!#AvZ!#F\E!%%K$<O2S7J!#As%g01b@S7K!sc7f7O6!#B;,!t^;!s=8g01bdS7L!tzU42g01cHS7MQ3w!#Ci&6!tT,!sb>g01coS7N!s1%dRS7OQ!#Di%!#Df$\O2S7PO3!#MP&!#<g+QO3S7RQ7MQ!se$Q!s`%42!vS'V!#;y$J!%'z+8!v7D!u\?7JQ3}!t''2!tU+S!#K>&!t&_!s|&4O2Q7MQ3z!szJ!%-A-!z9P!yT:8O6!uzBSQ3}Q!#I>6!{J]7R!ud'!tIARQ3}Q!%0,,O8!s$,!#J`@i2K4__x!#I:$Ki2L4__x!#]h$Li2M4__x!$n=$Mi2N4__x!$nY$Ni2O4__p!%/_$Oi2P4__p!sl%P!#Ez7!%/`+3O2f5O2Q6vg01e5S7T!#^B+!#Hd'2!#G&2!#Ha&f6!se%!#^x+Ff5f3!#]q$1A!s2$!#H<+f4O2S7UQ1Ff4!%19+f;Q1Ff6Q!%oN,CQ1D!tI&6!#J/27V!#I$$7V!#Ka5!s+>129!s+$!%?i$L!s+$M!s+$N!s+$O!s+$Pf0!tz&T!#J7%!#M/&R!tW4W!#J%$7X!#LK$6xQ!s9&Q7XQ1UfSQ1XO2fTfRf2f3f9fNfOfQO!#OJ$:!u_3Q!t-4Y!u_&Y!u_&ei2Q2H!#Ox$Qi2R2H!#U}$R!s+$G!#P[:!#PP1pfKO2!#O%:!yC0!#T-2!#9Q$!#9E%f1!#9[%2!#Ww$!#9OA!|?@!#5l,!#3f%;!u{+ZQ7PO3S7[Q7QO3Q3}!#3{L!#8pV7ZQ!#8k0S7\!#:DXQ!s_/!#V|Bxg01eR!tO$[!#9G&!%%v+!#8eL!#52\Z!vs'!#6p94!#=F/!sK:5O6!#5?H!#57$!#4]$!#4U6F!{{&1!{{2!#jT&1Af2Q1DO3Q!#4^0f3!s<3Cf3Q1ZQ1[f4Q!%yW8Q1BQ7Uf5O2f7!#3FK!#34+7TQ1FfOQ1SO2fOfQf5fAfJfLO!%>=$:!}M@I!s+5!#[b%!#on;n0112001!$J9$f0O1!sJ-0OBOB!#d-+?!#J@$!#`e'?!#_U;46Q49f0fDfA!#]3BO3O6!#qi/4!ty-!$mT5!u#:4!u#'Q1Uf7!#6%$2O6Q1e!u#-7!#aVp43!#`]]O!#`]8<f9!vPOi2S3Hml!t1$Si2T3MW!#=i$Ti2U2ML!s2$Ui2V2MW!s2$Vi2W3O16!s3$Wi2X6maple!%BB$Xi2Y5mword!s5$Yi2Z5off!sT&Z!s+$?i2[2fc!s2$[i2\1F!s1$\i2]2gw!s2$]i2^2t!s[%^i2_2t!#??$_i2`2t!tn%`i2a2t!#?s$ai2b3s1!#?V$bi2c3s1!#t2$ci2d2s!~>%di2e2s!vl%ei2f2s7!s2$fi2g2s!t<%gi2h2s!t<%hi2i2s!t<%ii2j2s!t<%ji2k2s!#@]$ki2l2a!sn%li2m2a!sn%!%ET$A!s+$B!s+$Ci2n2s!tq%ni2o2s!tp%oi2p2t!st%pi2q2t!sJ%qi2r2t!sJ%ri2s2tp!s2$si2t2g!s2%ti2u2s!s2%ui2v2r!%SS$vi2w<CEIL_RANGE__!xZ$wo").
Qed.

Lemma rget_meta_walk : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
   (P G B A : Z) (b3 off16 avail freed last_idx freeable sc maplen secret: Z) (prev next : word),
  let idx := Z.land b3 31 in
  let mword := last_idx + 32 * freeable + 64 * sc + 4096 * maplen in
  bv_unsigned a0 = P -> P mod 16 = 0 -> 16 * off16 + 16 <= P -> P + 16 <= 2^64 ->
  B = P - 16 * off16 - 16 -> A = G - G mod 4096 -> 0 <= G -> G + 40 <= 2^64 ->
  ov_read_bytes psegs m (wa (P - 4)) 1 = Some [b8 0] ->
  ov_read_bytes psegs m (wa (P - 3)) 1 = Some [b8 b3] ->
  ov_read_bytes psegs m (wa (P - 2)) 2 = Some (le2 (wz off16)) ->
  ov_read_bytes psegs m (wa B) 8 = Some (le8 (wz G)) ->
  rw_cells psegs m G [C8 prev; C8 next; C8 (wz B); C4 (wz avail); C4 (wz freed); C8 (wz mword)] ->
  ov_read_bytes psegs m (wa A) 8 = Some (le8 (wz secret)) ->
  ov_read_bytes psegs m (wa RCTX) 8 = Some (le8 (wz secret)) ->
  (sc < 48 -> ov_read_bytes psegs m (wa (RSIZE_CLASSES + 2 * sc)) 2 = Some (le2 (wz (size_class sc)))) ->
  0 <= b3 < 256 -> 0 <= off16 < 65536 -> 0 <= avail < 2^32 -> 0 <= freed < 2^32 -> 0 <= secret < 2^64 ->
  0 <= last_idx < 32 -> 0 <= freeable < 2 -> 0 <= sc < 64 -> 0 <= maplen < 2^40 ->
  idx <= last_idx -> Z.testbit avail idx = false -> Z.testbit freed idx = false ->
  (sc < 48 -> size_class sc * idx <= off16 < size_class sc * (idx + 1)) ->
  (48 <= sc -> sc = 63) ->
  (maplen <> 0 -> off16 <= maplen * 256 - 1) ->
  evt psegs (rget_meta_post ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 a6 a7 (wz G) off16 F fc m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x24b28) fc None m (seg_rom psegs)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros until next. intros idx mword HP AL PLO PHI HB HA GLO GHI R4 R3 R2 RG MM RA RC RS B3 O16 AV FR SE LI FB SC ML
    Hidx Hav Hfr Hsc Hsc63 Hml.
  assert (MWR : 0 <= mword < 2^64) by (subst mword; lia).
  assert (IDX : 0 <= idx < 32). { subst idx. change 31 with (Z.ones 5). rewrite Z.land_ones by lia. pose proof (Z.mod_pos_bound b3 (2^5)). lia. }
  st1. st1. if_cases K; zify_cond K. 2:{ exfalso. change 15 with (2^4 - 1) in K. rewrite zb_land_mask in K by lia. lia. }
  st1. st1. st1. st1. if_cases K2; zify_cond K2. 2:{ exfalso. lia. }
  st1. rewrite Z.shiftl_mul_pow2 by lia. change (2^4) with 16.
  st1.

  assert (RG' : ov_read_bytes psegs m (Z_to_bv 64 (P - off16 * 16 + -16)) 8 = Some (le8 (wz G))).
  { replace (P - off16 * 16 + -16) with B by lia. exact RG. }
  st1.
  set (gw := wz G) in *. assert (HG : bv_unsigned gw = G) by (subst gw; apply wz_unsigned; lia).
  rewrite <- HG in MM. clearbody gw.
  assert (GW : gw = wz G) by (rewrite <- HG; symmetry; apply Z_to_bv_bv_unsigned).
  st1. st1. st1. fold idx. st1. if_cases K3; zify_cond K3. 2:{ exfalso. rewrite wz_unsigned in K3 by lia. lia. }

  assert (MW1 : Z.land mword 31 = last_idx).
  { change 31 with (Z.ones 5). rewrite Z.land_ones by lia. subst mword. change (2^5) with 32.
    replace (last_idx + 32 * freeable + 64 * sc + 4096 * maplen) with (last_idx + (freeable + 2 * sc + 128 * maplen) * 32) by lia.
    rewrite Z.mod_add by lia. apply Z.mod_small. lia. }
  st1. st1. rewrite MW1. st1. if_cases K4; zify_cond K4. 2:{ exfalso. lia. }

  st1. rewrite sx32_wz_sxv by lia. st1. st1.
  rewrite sllw1_word' by lia.
  assert (P2 : 0 <= 2 ^ idx < 2^32) by (split; [apply Z.pow_nonneg; lia| apply Z.pow_lt_mono_r; lia]).
  pose proof (sxv_range avail) as SXA. pose proof (sxv_range (2 ^ idx)) as SXI.
  assert (LA : Z.land avail (2 ^ idx) = 0) by (apply (proj2 (land_pow2_testbit avail idx ltac:(lia) ltac:(lia))); exact Hav).
  assert (LF : Z.land freed (2 ^ idx) = 0) by (apply (proj2 (land_pow2_testbit freed idx ltac:(lia) ltac:(lia))); exact Hfr).
  st1. rewrite sxv_land, LA, (sxv_small 0) by lia. st1. if_cases K5; zify_cond K5. 2:{ exfalso. apply K5. reflexivity. }

  pose proof (sxv_range freed) as SXF.
  st1. rewrite sx32_wz_sxv by lia. st1. rewrite sxv_land, LF, (sxv_small 0) by lia. st1. if_cases K6; zify_cond K6. 2:{ exfalso. apply K6. reflexivity. }

  st1. st1. st1. rewrite land_pgmask by lia. rewrite HG, <- HA. st1. unfold RCTX in RC. st1. st1.
  if_cases K7; zify_cond K7. 2:{ exfalso. rewrite ?wz_unsigned in K7 by lia. lia. }

  assert (MW2 : Z.shiftr (bv_unsigned (Z_to_bv 64 (Z.shiftl mword 52))) 58 = sc).
  { rewrite unsigned_lit_wrap, Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia. subst mword.
    replace ((last_idx + 32 * freeable + 64 * sc + 4096 * maplen) * 2 ^ 52)
      with ((last_idx + 32 * freeable + 64 * sc) * 2^52 + maplen * 2^64) by lia.
    rewrite Z.mod_add by lia. rewrite Z.mod_small by lia.
    replace ((last_idx + 32 * freeable + 64 * sc) * 2 ^ 52) with ((last_idx + 32 * freeable) * 2^52 + sc * 2^58) by lia.
    rewrite Z.div_add by lia. rewrite Z.div_small by lia. lia. }
  st1. st1. rewrite MW2. st1. st1. if_cases K8; zify_cond K8.
  -   specialize (Hsc63 ltac:(rewrite ?wz_unsigned in K8 by lia; lia)).
    st1. st1. if_cases K9; zify_cond K9. 2:{ exfalso. rewrite ?wz_unsigned in K9 by lia. lia. }
    rewrite GW. eapply rget_meta_tail; eauto.
    subst mword. rewrite Z.shiftr_div_pow2 by lia. change (2^12) with 4096.
    replace (last_idx + 32 * freeable + 64 * sc + 4096 * maplen) with ((last_idx + 32 * freeable + 64 * sc) + maplen * 4096) by lia.
    rewrite Z.div_add, Z.div_small by lia. lia.
  - specialize (RS ltac:(rewrite ?wz_unsigned in K8 by lia; lia)). specialize (Hsc ltac:(rewrite ?wz_unsigned in K8 by lia; lia)).
    st1. st1. st1. st1. rewrite (Z.shiftl_mul_pow2 sc 1) by lia. change (2^1) with 2.
    assert (RS' : ov_read_bytes psegs m (Z_to_bv 64 (80582 + sc * 2)) 2 = Some (le2 (wz (size_class sc)))).
    { replace (Z_to_bv 64 (80582 + sc * 2)) with (wa (RSIZE_CLASSES + 2 * sc)) by (unfold wa, RSIZE_CLASSES; f_equal; lia). exact RS. }
    clear RS. pose proof (size_class_range sc ltac:(lia)) as SZ. st1.
    try rewrite (Z.mod_small (size_class sc)) by lia. fold idx.
    st1. st1. if_cases K10; zify_cond K10. 2:{ exfalso. rewrite ?wz_unsigned, ?unsigned_lit in K10 by nia. nia. }
    st1. st1. st1. if_cases K11; zify_cond K11. { exfalso. rewrite ?wz_unsigned, ?unsigned_lit in K11 by nia. nia. }
    st1. rewrite GW. eapply rget_meta_tail; eauto.
    subst mword. rewrite Z.shiftr_div_pow2 by lia. change (2^12) with 4096.
    replace (last_idx + 32 * freeable + 64 * sc + 4096 * maplen) with ((last_idx + 32 * freeable + 64 * sc) + maplen * 4096) by lia.
    rewrite Z.div_add, Z.div_small by lia. lia.
Qed.

Lemma rget_meta_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    st (p : aptr) r g gh ar (b3 lo hi : Z),
  let sh := get_shadow st (fst p) in
  let po := snd p in
  let off16 := lo + 256 * hi in
  let idx := Z.land b3 31 in
  let base := aadd p (- (UNIT * off16) - UNIT) in
  let mr := get_meta_rec st g in
  rmrep st m -> mem_inv psegs m ->
  (s_regions st) !! (fst p) = Some r -> r_kind r = RKGroup ->
  bv_unsigned a0 = r_base r + po -> po mod 16 = 0 ->
  16 <= po -> 16 * off16 + 16 <= po -> po + 16 <= round_up_pg (r_len r) ->
  cell_read sh (po - 4) = Known 0 -> cell_read sh (po - 3) = Known b3 ->
  cell_read sh (po - 2) = Known lo -> cell_read sh (po - 1) = Known hi ->
  (s_groups st) !! base = Some gh -> g_meta gh = Some g -> meta_slot st g -> 0 <= snd g ->
  m_mem mr = Some base ->
  (s_areas st) !! (area_of g) = Some ar -> a_check ar = c_secret (ctx st) -> c_init_done (ctx st) <> 0 ->
  0 <= m_avail mr < 2^32 -> 0 <= m_freed mr < 2^32 -> 0 <= c_secret (ctx st) < 2^64 ->
  0 <= m_last_idx mr < 32 -> 0 <= m_freeable mr < 2 -> 0 <= m_sizeclass mr < 64 -> 0 <= m_maplen mr < 2^40 ->
  idx <= m_last_idx mr -> Z.testbit (m_avail mr) idx = false -> Z.testbit (m_freed mr) idx = false ->
  (m_sizeclass mr < 48 -> size_class (m_sizeclass mr) * idx <= off16 < size_class (m_sizeclass mr) * (idx + 1)) ->
  (48 <= m_sizeclass mr -> m_sizeclass mr = 63) ->
  (m_maplen mr <> 0 -> off16 <= m_maplen mr * 256 - 1) ->
  evt psegs (rget_meta_post ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 a6 a7 (wz (conc st g)) off16 F fc m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 rget_meta_entry) fc None m (seg_rom psegs)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros until hi. intros sh po off16 idx base mr MR MI Hr Hk HP AL P16 PLO PHI C4 C3 C2 C1 Hgh Hg MS G0 Hmem Har Hchk INIT
         AV FR SE LI FB SC ML Hidx Hav Hfr Hsc Hsc63 Hml.
  pose proof MR as (WF & CX & GL & AR & GR & SH).
  destruct WF as (Hres & WR & DISJ & WA & WG).
  destruct (WR (fst p) r Hr) as (B0 & BAL & L0 & BC & _). unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Spec.Malloc.MCEIL in BC; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.

  destruct (rmrep_shadow_read st m (fst p) r (po - 4) 0 MR Hr Hk ltac:(lia) C4) as [R4 _].
  destruct (rmrep_shadow_read st m (fst p) r (po - 3) b3 MR Hr Hk ltac:(lia) C3) as [R3 B3].
  destruct (rmrep_shadow_read2 st m (fst p) r (po - 2) lo hi MR Hr Hk ltac:(lia) ltac:(lia) C2 ltac:(replace (po - 2 + 1) with (po - 1) by lia; exact C1)) as (R2 & LO & HI).
  rewrite <- le2_lohi in R2 by lia.

  destruct (rmrep_group_read st m base gh MR Hgh) as [RG _]. rewrite Hg in RG. cbn [pw oconc] in RG.

  pose proof (rmrep_meta_chunk st m g MR MS) as MM. fold mr in MM. unfold meta_cells in MM. rewrite Hmem in MM. cbn [pw oconc] in MM.

  pose proof (rmrep_area_check_read st m (area_of g) ar MR Har) as RA. rewrite Hchk in RA.
  pose proof (rmrep_ctx_secret_read st m MR) as RC. rewrite (rsec_init _ _ INIT) in RC.

  rewrite <- (wz_mod64 (c_secret (ctx st) + bv_unsigned rr_secret)) in RA, RC.

  destruct (WG base gh Hgh) as (rb & Hrb & _ & Bb0 & _). cbn [base aadd fst] in Hrb. rewrite Hr in Hrb. inversion Hrb; subst rb.
  assert (HB : conc st base = (r_base r + po) - 16 * off16 - 16).
  { unfold base. rewrite conc_aadd by (rewrite Hr; eauto). rewrite (conc_region' st p r Hr). unfold po, UNIT. lia. }
  destruct MS as (a & ara & k & Ha & Hkk & Eg).
  destruct (WA a ara Ha) as (rg & Hrg & A0 & A1 & AAL & ANG & _).
  assert (HG : conc st g = r_base rg + snd a + (AREA_HDR + META_SIZE * k)).
  { rewrite Eg, conc_aadd by (rewrite Hrg; eauto). rewrite (conc_region' st a rg Hrg). reflexivity. }
  destruct (WR (fst a) rg Hrg) as (RB0 & RBAL & RL0 & RBC & _). unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Spec.Malloc.MCEIL in RBC; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.
  assert (Hm : (r_base rg + snd a + (AREA_HDR + META_SIZE * k)) mod 4096 = AREA_HDR + META_SIZE * k).
  { unfold AREA_HDR, META_SIZE, NSLOTS in *.
    replace (r_base rg + snd a + (24 + 40 * k)) with ((24 + 40 * k) + (snd a / 4096 + r_base rg / 4096) * 4096) by (Z.div_mod_to_equations; nia).
    rewrite Z.mod_add by lia. apply Z.mod_small. lia. }
  assert (HA : conc st (area_of g) = conc st g - conc st g mod 4096).
  { rewrite HG, Hm. unfold area_of. rewrite Eg. unfold aadd. cbn [fst snd]. rewrite (conc_region st (fst a) _ rg Hrg).
    replace ((snd a + (AREA_HDR + META_SIZE * k)) mod 4096) with (AREA_HDR + META_SIZE * k); [lia|].
    unfold AREA_HDR, META_SIZE, NSLOTS in *.
    replace (snd a + (24 + 40 * k)) with ((24 + 40 * k) + (snd a / 4096) * 4096) by (Z.div_mod_to_equations; nia).
    rewrite Z.mod_add by lia. symmetry. apply Z.mod_small. lia. }
  unfold rget_meta_entry.
  eapply (rget_meta_walk ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
            (r_base r + po) (conc st g) (conc st base) (conc st (area_of g)) b3 off16 (m_avail mr) (m_freed mr)
            (m_last_idx mr) (m_freeable mr) (m_sizeclass mr) (m_maplen mr) ((c_secret (ctx st) + bv_unsigned rr_secret) mod 2^64)
            (pw st (m_prev mr)) (pw st (m_next mr))); try eassumption; try lia; try apply rsec_range.
  - replace (r_base r + po - 4) with (r_base r + (po - 4)) by lia. exact R4.
  - replace (r_base r + po - 3) with (r_base r + (po - 3)) by lia. exact R3.
  - replace (r_base r + po - 2) with (r_base r + (po - 2)) by lia. exact R2.
  - intros Hlt. apply rsize_classes_read; [exact MI | lia].
Qed.

Definition runlock_post (ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
   (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (wz 0) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                      F (ret_pc ra) fc None m (seg_rom psegs).

Lemma runlock_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m,
  bv_unsigned a0 = RMLOCK ->
  rw_cells psegs m (bv_unsigned a0) [C4 (wz 0)] ->
  evt psegs (runlock_post ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 runlock_entry) fc None m (seg_rom psegs)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros until m. intros HA LK. unfold runlock_entry.
  step. rewrite sx32_wz by lia. step. if_cases K; zify_cond K.
  { exfalso. rewrite wz_unsigned in K by lia. lia. }
  step. apply evt_done. reflexivity.
Qed.
End WithCeiling0.
