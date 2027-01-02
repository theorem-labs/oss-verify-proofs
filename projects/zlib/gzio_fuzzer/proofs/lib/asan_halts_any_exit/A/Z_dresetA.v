(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Zg_dend2.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 59 of its 78 lines of code are new or changed and 324 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz Deflate RefDeflateInitLib FillWinModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_clx D_libiface L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require Import ZG_dview ZG_drep ZA_kit Z_dimgA ZG_dkit ZA_env Z_trees_iface Z_adler32 ZG_dinit_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_Z_dresetA () := KReplay.lz_vm "##u3I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I99OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit3Lib5Fcsr05fcsr000I!tA+4Init9Datatypes6option00C!t>b3Mem7mem_inv!src6ImageA5asegs!ssc4Step8rw_cellsC56Stdlib6ZArith6BinInt1Z3add!yC>Z03!tW_1A9Z_dresetA9rkA_saved!uQc5Frame3stk!w8dMState<unsigned_lit!vI<>pow_pos_nonneg!vT@2!sl<2lt!s`@1!s`>e!x5=pow!{S25Logic4True00!s_<:pow!uG&I!te?!#3X,!|Y24list02I4!t0&9micromega:ZM!s1';!tE%!wi$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!vRB1I!sFA!vF76VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!w5C7!sQ'0C!su;5eKind!u|=uni!t\?4kind!wX8!t|34K!t|L!su77EnvRing5PExpr!w@8!sI22!sIE1!tbD3Op2!t;G7K!v`A!zF=!#;M&2!vbF5!t~I5!x\<8B!sq&!sH6!|Q-CZ!sT$Checker_soundK!#5162eq!|Q?bool!#4e>!sF$1I!t$;0!ttA=!tt0!sR6!|]&4f!{H5!t3%3and00C!#CR?;bv_!#::&!sPA7Z_to_b!#?jc8StepFast;sf_evt_stepI!#Cl9?!s<2>Riscv!sE+=machine_state!#Bl3!w2'x!#Bdd!#=^%2MS!#?BimkR!tbj6ret_pcC!#FVg3fc!xP`6Common8PropExec7seg_rom!#Cj_P6Z_drep5dl_A!#F6_1A6Shadow3SHB!tbh4dl_S!#A3;6shiftrK!#MfC1!}3AD!}3&_obligation_1K!#M1?5Instr5instr06!sRHmsize04K!#N1G4tree02!sSO!#8uD1C!~gY:fetch_word!#76A2!t0Z8is_ecall!#8^<prod00I!w\M!#92=!sr$1!#R[ADecodeC:d!s-$_any!#7Ck?sf_install_loa!#8jA6bv_add!#TZH4sext!svA:bv_extrac!#L9>N!yEM6BvBase@le_bytes_to!yC&!x{X>!#9n&result01!xcA3Sem4core00K!sOJ1!vjI9bvmap_set!xhpload8_direct!#X~cCells4cell00K!ssn1!uil=sf_addr_ztobv!#7s<of_natC!#?K68eq_trans!#<'n9b_add!|=$!uab4StepD!#W''!#9D&!}j$!uD67f_equal!sC86eq_sym!vE<9add_assoc!wgl6!wg$!x_m7sf_refl!x9<ind_r!x9o6!w3$i!#5M@9bv_!#HY&!w?:ind!w?<7add_0_rC!#3jC5alu64!#>RGaluop!|za!v&38alu!v+$!#@OM8!xjl8sf_congT!#GWdrame;stk_releaseC!#54g:cells_size!#O\5;ZifyClasses;rew_iff_rev!sQB5mkre!{V:!sh%fl!siB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#BJ;3na!#ZV8!#V-51!#@JEn!#@oEnot!|hE2w1!#7Rg@!#7I&lit_self!|:N4!tPd!}\$evt_done!#Xi9x!#IE3!#Vt,1!tQh3evtC;!so]!#m3-2RK1W3rkR".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Notation wz := (Z_to_bv 64).
Ltac ck3 := zstep; zstep; zstep.
Ltac sl := zstep; if_false.
Ltac brF := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit, ?signed_wz in K by lia; [exfalso; lia | clear K].
Ltac brT := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit, ?signed_wz in K by lia; [clear K | exfalso; lia].

Definition ZA_DRESETKEEP : Z := 0x8da94.
Definition ZA_DRESET : Z := 0x8c9e8.

Definition ZA_RK_STACK : Z := 64 + RT_STACK.
(* 1.4's deflateReset frame is 48 bytes (0x8ca48 add sp,sp,-48; 1.3.1: 32),
   and deflateResetKeep's needs ZA_RK_STACK below it: 48 + 64 = 112. *)
Definition ZA_DR_STACK : Z := 112 + RT_STACK.

Lemma state_check_cases : forall d, deflateStateCheck d = false ->
  let st := ds_status d in st = 42 \/ st = 57 \/ st = 69 \/ st = 73 \/ st = 91 \/ st = 103 \/ st = 113 \/ st = 666.
Proof.
  intros d H. unfold deflateStateCheck in H. apply negb_false_iff in H. cbv zeta.
  unfold INIT_STATE, GZIP_STATE, EXTRA_STATE, NAME_STATE, COMMENT_STATE, HCRC_STATE, BUSY_STATE, FINISH_STATE in H.
  repeat (apply orb_true_iff in H; destruct H as [H|H]); apply Z.eqb_eq in H; lia.
Qed.

Definition zs_rawA (As ni ai ti no ao to : Z) (p1 p2 : list byte) (msg : word) (dt : word) (p3 : list byte) (adl resv : word) : list cell :=
  zs_pub ni ai ti no ao to p1 p2 ++ [C8 msg; C8 (wz As); C8 (wz ZA_ZCALLOC); C8 (wz ZA_ZCFREE); C8 (wz 0); C4 dt; CB 4 p3; C8 adl; C8 resv].

Definition rkA_saved (s4 s3 s2 s1 s0 ra : word) : list cell := [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Definition rk_W (L : dlay) (lo sp : Z) : list (Z * Z) := [(lo, sp); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + DS_SIZE)].

Section RK.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Section W.
Variables (Σ : rts RT) (L : dlay) (s : deflate_state) (lo sp : Z).
Variables (ni ai ti no ao to : Z) (p1 p2 : list byte) (msg dt : word) (p3 : list byte) (adl resv : word).
Variables (gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (me : mem).
Let S := dl_S L.
Hypothesis LO : lo + 208 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp.
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Hypothesis LV : forall c, In c (dchunks L) -> In c (rt_live RT Σ).
Hypothesis AM : forall m', munch (rk_W L lo sp) me m' -> wmono asegs me m' -> ART RT Σ m'.

Hypothesis CHK : deflateStateCheck s = false.
Hypothesis WR : 0 <= ds_wrap s <= 1.



Let W2 := [(lo, sp + -48); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212)].

Definition rkR (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) : bvmap 5 word :=
  mkR x1 (wz (sp + -48)) gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 (wz SHB) (wz S) (wz (Z.shiftr (S + 56) 3 + SHB)) s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31.


(** the pure epilogue from the merge point 0x8de4c; deflateResetKeep inlines
    _tr_init at 1.4, so the walk that reaches 0x8de4c carries it (and returns a0 = x10) *)
Lemma rk_w3 : forall (x1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 ra : word) F (fc : fcsr0) (m4 : mem),
  mem_inv asegs m4 -> rw_cells asegs m4 (sp + -48) (rkA_saved s4 s3 s2 s1 s0 ra) -> stk asegs m4 lo (sp + -48) ->
  evt asegs (fun ms => exists (a1 a2 a3 a4 a5 a6 a7 : word),
      ms = MS (mkR ra (wz sp) gp tp x5 x6 x7 s0 s1 x10 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31) F (ret_pc ra) fc None m4 (seg_rom asegs)
      /\ stk asegs m4 lo sp)
    (MS (rkR x1 x5 x6 x7 (wz (dl_As L)) x9 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31) F (wz 0x8ddec) fc None m4 (seg_rom asegs)).
Proof using LO LOS SPH.
  ltac2:(KReplay.run1z (kr_t_Z_dresetA ()) [] "#%b#p%1p%2p%3p%4p%5p%6p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%Ug002;Q!tM$2gS1;!tD$!t<&<O1S1=Q1:O2g003L!sU%4ZS1>Q10Q11Q15!sP%?O1pB1!uG$@g005<g006HS1Af0!sb$7UQ1Af1g008cS1Bp,2spg009@S1C!ug1;!tL+DO1S1EO1S1FO1S1GO1S1HO2S1Ig009^p,2s4p,2s3p,2s2p,2s1p,2s0f4O6O4g00;0S1JQ1Af2p,2loQ1I!s=$<:Q!si$=NS1Kg00>6S1L!um/MQ1L!tW$!s%%<O1!s>%NO1S1OO2S1Pg00>TS1Qg00?0S1RQ1MO2S1Sg00?NS1TQ1RQ1OO2Q1QQ1Rg00?jS1UQ1M!s<$S1VO2!vN%!vT'WQ!s[&!sn$Xg00@GS1Yg00@cS1Z!s`%f1O3pB0000i202HapB0120S1[Q1XQ1Y!si'!t'/!sF$\Q1KQ!uM&!yD$]O2Q1S!sV']!tv'Q!tq&]O2S1^!tq1!t1'!tY%]!tY,!tS%!tP1^!tP1g00AGS1_Q1_g00AeS1`g00BES1ag00C1g00C]S1b!sF%DFS1c!s1&oS1dQ1dg00ENS1e!wN%fO2Q!sS$Q!sN$Q1dQ!sA$2!s6'eO2O3O3g00Em!z=$FYS1gQ1aO1!s<$G9S1h!s5$g00GY!t:%H7S1iQ1_f2O2!zh$HUQ1_O1O4S1jg00I3S1k!s8$g00IQS1lg00J5S1m!s;'J`S1ng00K?S1oQ1og00K_S1pg00L?S1qQ!sQ&Q1nQ!sG$Q!sB%cS1r!tR%MNS1s!s1%N1S1t!uD$3O2S1ug00NTS1v!s9$LQ!~^%wO2!uG$O7S1xg00O^S1y!sH$!sN%!yc$z!}_$NO1O3!{f$PAS1{O7g00PaS1|Q1oO1Q1l!tl7Q!u'9Q!t~$Q!t[,2!s%g;!s%:!sA>!s%5!}y&}!}j%!s$wS1~O2Q1xQ!we&!#3>%2S20O4Q1{O7Q!vs`sQ1_Q20!v|:;Q1D!t\02!tI$2O3!ta$u!tQ2g00QC!xH\R!u_&!ta$1u!s='HO2S23O3S24!t=+!st?24g00QgQ!zY&zQ19O3!s`&O7O8O8O8g00RN!sj,pO2S25g00S0f0f2g00SbS26g00T<S27g00T\S28!~;$U<S29Q!s;$UVf0f2O2Q28O3dg00VB!u?%f!{c$S2:i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5!t$$_Q1TQ1Bf0Q1wO2Q1VO2!s8$~!tU$!sB%3Q21O2f2!t|$VaS2;!#5~&Bf3!vm&<!#7&$2<Q1^O2!#6y0!#6I,4!s+$5f0p,2lop,2spp,3SPHp,3LOSp,2LOO5i267__arith!u=$6i277__sat32!s7$7i28!s7&3!s7$8i29!s7&4!s7$9i2:!s7&5!s7$:O2Q29!#4J$W<S2=Q19g00WfS2>Q19Q1IO2S2?O2S2@Q1IO3g00XLS2AQ1Ag00YaS2Bg00ZhS2C!#?c%!s/Z;Q29Q2Bf7g00[BS2Dg00\LS2Ef?Q!tZ$!v5$O2S2Fp,2gpp,2tpfOfNfMp,2s0p,2s1fKf6f5f4f3f2f1!vn$!#?&$3!#?>'5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$1fCfBfAf@OOf>g00]VS2Gf?!}'$^dS2Hf=O1!}?$:O1S2If<g00_nS2JQ1AO1O7O3Q!#@-$<!x<,O4S2KO2i2;2a7!y~$;O2i2<2a6!s4$<O2i2=2a5!s4$=O2i2>2a4!s4$>O2i2?2a3!s4$?O2i2@2a!zl%@O2i2A2a!{0%AO2i2B2ms!s4$BQ2EfHQ2?!vM-GfFfE!vm%g00aBp,1L!#5<$LfD!uo'f?f>f=f<!sN+bMS2MO2S2N!s9+cVS2O!sd,P!s?%Q1Bg00d`Q1BQ!sE'!#5B0!#7h+2!#Bm&3!s5&2MO2O2S2Q!wlI;f:f9f8OOf6!tK'L!#9j0!#9X12!s275!#6t0R!s3/S!sB/O2S2TQ2Hf5O1Q2If4Q!x_&g00e@S2UQ11Q17O1S2V!#E?,!#;S4!#;b4!sA8!s%%<!tX%WO1S2X!tj/Y!tj0!s9$Z!s95[g00ecS2\Q2VQ2[O2O3S2]g00fVS2^g00gBS2_Q28Q2UQ1=!u-$3O1Q2\!s4&!s{$!s\$`!sI'M!sD-Y!sD%Q!ut&EO1S2a!s@$XO1S2bQ2\Q2aQ2b!sj%cO5S2d!t4$4O1S2eQ!~D$gnS2f!~b$!s+?g00h[!}'&gg00iHS2hQ1:f8O2S2iQ2gO4Q!s8%>O2S2j!s8/EO2S2k!su'g!s<%!yt$O2!sN$S2lO4S2m!s@+gpO2S2n!tV1!s_&Q2P!s]+o!t0&BO2S2p!t043s11!sR+qO4O4S2r!sY&7O2S2s!uf7!se&f<O2S2t!sd&u!s;&DO2S2v!uB69!t7+w!uo+GO2S2x!t+8!|u$!sY+y!sW&@O2S2z!tW3:!sN+{O4S2|!u?%}Q2I!w{=!sb'=O2S2~!se%30!v`'LO2S31!ta68!t9'32!u<'p,2tpO2S33!wU:Q!sZ+!un'AO2S35!tY3;!sN+6O4S37!t/'Q2?O2S38!u=>Q2N!sc+9!su&CO2S3!vu53s10!sR+;!wQ+FO2S3<!wQ<6!sY+=!sW&!tb$>!u:39O2S3?!sQ&@O4S3AO4S3B!wY$3C!#5d5!#3f&2SO1S3DO1S3E!#3+'2S3F!#5,6O7S3GQ26Q!#Uk$2VO1S3HO1S3IQ2hQ3HQ2]O2S3J!#?#$3Ig00ijS3KQ1AQ2TO2Q3JO3dQ26!#CJ$jlS3!xb$MQ!#C]&kLS3NQ2]O1Q3L!sR&1>g00lLS3Og00llS3PQ1_O2S3QO1S3R!tI$Qg00mXS3SQ!sD$Q2dQ2eO4O2S3T!t\&Rg00n8S3U!t,&T!#Df$niS3V!to$!u[%f4g010BS3WQ19Q2?g010gS3XQ2a!s7$cO3O3S3YQ1d!s%4f!#6i/3ZQ1hQ1?O1g011RQ19g012;!s-&Yf0O1O4i2C2b!#=3$CS3[f7Q1:g013YS3\Q3Og014aS3]Q1@O2S3^Q3SQ!s4$g015JS3_g0163S3`Q1=!y%$`f0!}5=!s+$3@Q3>!#5_$3<Q2lO4S3aQ!#5,+oQ3:Q!#4F%3b!yx&IO2S3c!sn10Q2kQ!#3^,HO2S3d!sJ'yQ35Q!|b%eO4S3fO4!~yC!#7E$S3gQ31Q!~I$!~<+34Q2pQ2uO4S3hO4Q!}N239Q2vQ!|g%!#50&3=Q2zQ2{O4S3iO4S3jO4S3kO4O5f7Q!xM&T!|$&2eO2S3lO3Q2Hf6!{^$O5f5O4O2i2D1x!wg$DQ3\Q2BQ3GO2S3mg016cS3nQ1Af4Q1IQ1`g018<S3og019IS3pp,2s4O1Q1`Q3oQ!s6%3!s622!s621!s620!s6-f7O1Q1gQ3oO1O3!s$,S3q!zN7!s%p3!#?343r!s95s!s95t!s95uf7Q3Yf2!#3T%3oO1!}~$!u['O2O2g01:VS3vQ3YQ!#b#%Q1CQ15O1S3wO2S3xQ1BQ1Ig01;mS3yQ3uO1!s^$<MS3z!xs$Y!#E\'Q1IQ2bO2S3{O2S3|!s?&3xO2Q!sS52@!#@1$2Q3|g01<kS3}Q2?Q2a!~a$g01>AS3~!s{'O6g01?[S40Q1_!zV$>Q19O1S41Q3{!u5,BQ1H!t#&S42g01@8S43Q1_Q42Q3{g01@TS44!sT&!sQ$3O4O6!t-$A7S45!sA%3wQ1HQ3u!v^$_Q3wO2O5O5O:g01BGS46Q3mO1O;Q2AQ1AQ2BQ!#NJkQ2D!}|=!~02z!~0%47!#3%%!um$8!#4'$!s8%MO2S49!#45$4:Q!#B<9!|F%!#;S%4;!sb&6O2Q2qO4S4<O4Q!#;]+!sg6f0O2S4=!tH-!|y%2S4>Q2wO4S4?!sP&OO2S4@!sf'!#A:&4O2S4A!s|-p!t[&BO4O4!#52D!sk$!#C}&!tP,!te$CQ32O4S4DQ!#@\9!#3M$!uu'E!st&5O2S4F!sQ,3:!sG&G!t_%h!s>$FO2S4H!td>!#42$!t''I!t'&KO2S4JQ3;O4S4K!s;&NO2S4L!sf&!#?z'3O2S4M!tV-5!sr&N!v9%O4f>Q!#S6$Q!#S1%2If<Q!#R|-2KO2!#Rb&!#R\&!#RV&!#RP&!#RJ&!#RD&!#R>&!#R8$S4OQ3Cf6Q!#@J8Q2UQ!#ND>!#N>-!#ND:8O1S4PO1S4QO1S4RO1S4S!#5234T!s95UQ!#N-$4UO2O3S4VQ2^Q!#M|25O1S4W!#Ma+!so$!sU$X!#N#5!tH$!#N#%!#Mw$17O1S4Y!#Mw%4Y!sb%ZO5S4[Q2e!}n-!#Hs930Q!zJ+\Q33Q37O4S4]Q38Q3BO4S4^O4S4_!#Sd7!#Dn/4`!#Dn94aQ26Q!#D^'4VO2S4b!#D^&Q!#DY$3FO2Q4bO3dQ!#DI&Q3NQ4V!#DD-!#D#&Q!#Cz'!u\$O!}_$c!#Cz&Q3U!s^%4c!su$!#Cp0!#>D&?Q!#Cf'4ZO3O3S4dQ3ZQ3[!}Z$!v:$\Q!#B\,Q3_Q!#BR'4X!#BR13bQ2iQ3fO4S4eQ2IQ!#?\13FQ!#?Q8!#?L/4aO2S4fQ!#?G,3qQ3t!ta%4d!#<'8!#>p%!#:X$vQ4d!#<%/6O1S4gO2S4h!#;X%3yQ3tO1!#;J'4d!#;w/4YO2S4iO2S4j!s?&4h!sS82@!z1%2Q4jQ!#;r'4ZO3Q!#;m$!sD$6Q!#;h'41Q4i!#;`1!sh%S4kQ!#;[%kQ4iQ!#;V,4Y!#;V&Q!#;Q&4gQ1HQ3t!#;Q%4g!#;Q&Q46Q4f!#;L,4OQ!z{$!z\9!#3$B;!#3$EG!~M%l!s,%m!~g5n!s95o!~z'o!}g%p!~z7;!#Xm$4q!#Z$-!st$!sZ$r!#3#6m!#3#3FO1S4s!#3#&s!sb%tO5S4u!#3#0!s+%rQ!#W12uQ!#;u%Q2xQ2|O4S4vO4S4wQ2IQ!~|%x!#P|8;Q3DO1S4yO!#3+,z!#3+:{!#3+0pO2S4|!#3+14`O2Q4|!#3+3p!#3+Au!#3+'}!#3+/pO1Q4}!#3+It!#3+$~!#3++1!#3+Br!#3+'!~s%!#6~5g!#6~'50Q33Q3hO4S51Q38Q3jO4S52!#3N/4`!#3NG{O2S53!#3N2s!u'%4~!#3N<1!#3N,~!#3N/FO1S54O2S55!#3N,s!#3N-~!#3N0sO2S56O2S57!s?&55!sS82@!zX%2Q57!#3N,t!#3N+s!#3N356!#3N2!sh$S58!#3N%58Q56!#3N/s!#3N354Q1HQ3s!#3N%54!#3N-53!#3N1xf6Q!z~9!#?PE!#3?-!#3N04P!~s$59!#3-35:!s95;!#3A%5;!~%$5<!#3A62Q4qO1!#3>-!sq$!sW$=!#3>5!tJ$!#3>,w!#36%!$#i$S5>O5S5?!#36/!~^%!s2&]!#TK24IQ3:!#TK$3<Q3AO4S5@O4S5!s0$B!#?47!#3-/5C!#3-95D!#3-/5<O2S5E!#3-2zO2Q5E!#3-25<!#3-@!uY$O!{J$F!#3--!s^$5F!#3-H5>O3O3S5G!#3-+2!#3-A5=!#?47!s800!#7,'3dQ3eO4S5HO4S5IQ2IQ!#3'2z!#3'F5DO2S5J!#3'2r!u$%5G!#3'<2!#3'+5G!#3'/7O1S5KO2S5L!#3',r!#3',5G!#3'/1wO2S5MO2S5!#s\%Q5L!sS82@!zM%2Q5N!#3'+5>!#3''!sD$!#3'1M!#3'1!sh%S5O!#3'&OQ5M!#3'-1w!#3'4KQ1HQ3r!#3'&K!#3'/J!#3'0!{B$!z{9!#?SE!#3'<18!~]%P!~p5Q!s95R!#3'&R!}v%S!#?F84qO1S5T!#3-/Q!#3-&U!#3-6P!#3-/!#L$$!s/$!sZ%VO5S5W!#?>6!s+%m!#UC+4;Q2p!#bR%Q2sQ4vO4S5X!{4$AO4S5Y!#i9;!vV4!#wV-O1S5ZO1S5[!s8+2S5\!#3T:]!#3T0SO2S5^!#3T15CO2Q5^!#3T3S!#3TAW!#3T'_!#3T/SO1Q5_!#3TIV!#3T$`!#3T+3!#3TBU!#3T'!~|%!s2&1!#7K5!#dp,3iO4S5aO4S5b!#3T/5C!#3TG]O2S5c!#3T2Z!u$%5`!#3T<3!#3T,`!#3T-2XO1S5dO2S5e!#3T,Z!#3T-`!#?Y0WO2S5fO2S5g!#3T&e!sS82@!zs%2Q5g!#3T,V!#?Y+W!#3T4f!#?Y2!sh$S5h!#3T&hQ5f!#?Y/W!#3T4dQ1HQ3Z!#3T&d!#3T/c!#3T1Yf6Q!z{9!#X'H!#K~&5!#WG,S5iO!#383j!#38&j!~$%k!#3852W!#30/i!#30&l!#303M!#?3-R!#?3&!#4;%mO5S5n!#3'/!~V%!zZ0\!#^W+4E!#mn&!#lt$5@O4O4!#?&7!~T1o!~T;p!~T1kO2S5q!~T3\O2Q5q!~T4k!~TBn!~T+r!~T0kO1Q5r!~TJmO3S5sO3S5t!~W,4!~WCl!#rg7!#rH-4;!#rH+Q2iQ!#?&$uQ2IQ!~T3\!~THpO2S5v!~T21e!t}%5t!~T=4!~T-tQ1I!~?,!$H|%!}j&t!#>m0RO2S5wO2S5x!vP$!sK42@!z#%2Q5x!~7-m!#>e+R!~75w!#>e2!sh$S5y!~7'yQ5w!#>e/R!~741H!s%$e!~7&1H!~70vO1O;g01CXS5z!#x>$D6S5{!#yd$EIS5|Q2a!#Tf,GO1S5}!|I&5}!|I%~O2S60O2!xK$9Q1:f0Q2FO3i2E1b!w_$ES61Q!t0$!vV060!v1$61!u;/5}O3!sm$_!uu,RO2S62!s\&5}O2S63O3g01F1Q1_Q62Q1_!tI%!t-%f0O2S64!tT&F1z!tT$FS65!tT$_!s}%65!v4$!#hi$!se'F!s[$eQ62g01FMS66!sS$O1O6Q63f0O6i2G1HpB212!#D60!uD&!x>%!s3$6g01Fng01GVS67!|Z1~O3O3S68g01HB!x~'~O3O6!tX&68Q2FQ1:eO3!#pJ~!#pJ;4NQ!#p/&4L!#o}$69Q2nQ4<O4Q!$0T'!#nl'PO2S6!si+yQ4AQ!#ln$!#nQ4!#mv-4EQ!#mQ-2v!#ky$6;!s_$!#mF1!#m''LO2S6<!#m'$6=Q!#p4'3=Q4MQ!#oq$S6>O4O4f?Q2Gf@O1Q2Hf>!#6u$=!#la/!$@_$=!$@_/6?!#lub!t`&!#4u$!u;/!#YH$!ut+!$#4%O4S6@Q38Q5a!u+$7Q!#8w$!#5=$f5!#<PA;!#<M3!#<e9!#aI$O1S6A!#<^36B!s95C!#<q%6C!~K$6Dg01IWQ67!#HW5!sf$!$;y&!sA2A!sA&5~O4S6E!#<W0!vB-6@Q4H!u{,!#H:5;Q5!#~?-2S6F!vG7O7!#<=/6DO2S6G!#<=2oO2Q6G!#<=26D!#<=@!u6$O4O2S6H!#<=-!s^$6HO3dg01JCS6IQ!}/%!#:6$!#zND{!#zH&Q2x!}&$!#Ka0v!#;k&3?!s^03g!#T6+!$/B'y!yq,!#xdC!$0V%S6J!#a/&!#@w0:Q30!}G%=!sa04IQ2k!#YH%!$0?&3=!#AO+!x4$8Q!wh%7!wh%6!}3-2i2H1t!|?$H!#5H$f0O5g01KUQ1Af5!$d3&!$,^/!$-Fo8!$-F96Kf2f3Q1PQ1WQ1[Q1\Q!$SB%!$_{$Q!$_t%Q1jQ!$_J%!$Y2]1uQ!$X^&!$Z15!sf@u!$X=+20Q23!$WM+8Q25Q2:!$V5$!$V%$!$Ux$!w6$!$N>$!$Uh221O2f1O2Q1Tf1Q1Bf2!#>r$2!$U#9sp!#65&LOO3!$Th&I!$T5$49!s7$Ii2J!s7%50!s7$JO8!#6s%!xO'!#BD%g01LgQ6K!~7%O4g01N8!#>K$!#A?+!#Bm$!$2::u!#4q4LO1S6MO2S6NO3S6O!sw/!#?-%N!$e[$!#?'$!w/$_f!$gL$D!s9-Q1_g01OH!s9%f1f0O3O1i2K1y!sR$K!sX%!v5'sp!#BT$!#9J$2Q6NQ63g01Of!w;'!s%/B!tB/!s1:B!tt'6!tY%PL!td+PoQ1B!ta$2!$8:$L1m!s]$Li2M1n!s1$M!|X$I!#D:&IO2Q6MQ5}g01QSg01R8S6P!ta,3y!w0$!tY86P!sl&3yf0O1!#HO'6LQ5}!#PT&}O2O<OBO<!|U4!|R3i!vn$O2!|Y,!{ZAg01RW!{\'4!$`s%!#Ef$!|L'!{b@Q!xY'f0!vt$Bf0!{N$!sj&!{M%!{G&O!sf%6!{2%!{#&4Q6O!#Dz$Q6N!tb$!{6$8!{6$f0O!|l%Ff1!si$f0O6!sH&7!#?M-!#G:%5{f;Q!#H9$5mO2!#Gp,g01S>S6QQ19f0g01ScS6!$B^%THO2S6SO3Q2Gf<O!$oB$12E!td&2=Q19f;O2S6T!ud':Q!sp$Q64Q!sl$!#<L,!#X=%S6U!sw3F!ts%f;!tc+!sl%f0Q!sS5E!#Gx&Gf;O1!#G|+!s5$!s<'3e!tG&6TO2g01Tm!s=$6Q1BQ6T!$fA$66Q6T!s;$3W!u?$Q5sO3S6VQ3}f;!#MS&!#GS+!uN%VQ!v/';O1!#Gb~!#GbA!#<F'2k!#<F%WQ!$8|0RO2S6X!#=y'!#Gz$!$RV&!#Gz'TO2!#=d+!$7[/x!s~&Y!#H0S3d!sa&Z!#H096!#p1%!tQ%SO2S6[!#=q+!$5v/<!sq&\!#>&'CQ2GfD!#H;$B!#>-$A!#H;5A!{l/!#H8bS6]!wPB30!$9J&!uL&JO2S6^!#B@5x!#W,'t!v61N!#B@'6!$RE'yQ2kQ6J!#B@>4B!#B/8<Q47!wF:3d!wF%4J!u4'=Q2vQ3g!w''S6_f;!#B2%:!w&%9!#J=;!#wy-R!#;`2`!#IS&`!#IS$ag01VC!#I5&R!#I5+4Q!#IP0!$_12!#3F%3!#[j$6b!#IU%!tw$!#3#$!t{7O7S6c!#Ht0aO2S6d!#Ht16FO2Q6d!#Ht3a!#HtAb!#Ht'e!#Ht/aO1Q6eO3dQ!#HoR3!#QX'!we$!yU33d!$P~&6fQ2~!xx4!yX&49!yX,!xx&S6g!y[>G!y[82xQ!$@$$!y[7c!y[%!zk+3=!zk/S6hO4S6if<f0Q2H!#7D$If:!#Hi-!|k$H!#6Y%!#7+$<Q5sO3Q!#9l,!#H}%Vo!wn$]Q6cg01X=S6jQ!#6kf!wXE6;Q6^!~9/QO2S6k!wb54L!#MS'!sh2Z!~9,[!w_,6<Q!#5-&!#MSBc!y$&!wj649Q!#7J$!wj64@!#Wg%lQ6X!s=&3=Q4JQ6W!~J'fBQ2GfC!|N%!~>$If@!#RA-!v>F!#9p&!v4-!$K-$!tZ+?!up04A!up<!#9N4!uT3!uC3M!uCM!#8l'@!#8lffGQ!zCZ!z:L4G!xj+6:!z069!$O;$6mO!$[;$!w]/Y!z3,X!wA-!xj,!z396Z!y}8!zk+!y}7L!y}&n!xp$!w`'6^Q!#_K$!w`$AQ2G!#=G$H!#^j$If?!y}O4G!y},!v%,!up14?!ub1A!ub<!y}6!uT2!uC24M!uCM!y}+?!y}_fF!yuR!ylMB!#C&&Q4@!yl56<!yl&oO4Q!$lt+!v4%\!yl,!$ro'y!xY/!yl:Y!#4k8!zL%S6p!yo99!yo&qQ!#fw'3=Q3c!#fw'O4f@Q2G!~J%H!$S>$If>!yoPB!#hU+!v+,!us14?!ue04A!ue<!yo%!uF1!u524M!u5M!ya+>!yaWfE!yYI!yPMN!#J7&!#ky&!#4>0J!yP&rO!#l/,!u{&W!yP,!s{+y!x:'S6s!yS>\!#4A8!z3%S6t!w30!#ks03d!#ks%O!#kpD!uv9!#nR$!uI14?Q6:Q!u&9!xp&!tc&!#m9J!#l}DfD!x;@!x2M7!#Mm&Q!$b+%!~\1^!x2&uO!$a_36;!#E8+!$a,,!w&&S6v!x2>W!#Km8!xm'w!x2/4KQ!$^z/!#E]&S6xO!$^bD!uy9!$d`$!uL14?Q4@Q!u,9!x5&!tf&!tGHO!$`'>fC!x,7!#E\LJ!#UA&Q6<!#J65c!#J6'yQ2j!u@1G!w|,!vt'2y!vt'S6z!w|>;!w|9!x_'{!#7]76^!#Pn%!#KL&3=!#QF+S6|!vi$=Q2G!{q%H!#N|$If;!x2=!uL/4?Q4LQ!u,9!w|&!tf&!t9H!#6a';!#wF0}!x83fB!x0-!x#-6if<Q2G!y#%!#LX6!uC4!#Ny,4?Q49Q!#NZ+6hO4!suB!u#+:!#8b6fAg01XW!tm&6cQ6c!sW+9!#aQ/26!sH%O2f1!#5v$!s$0Bi2N3sfEpB212Ni2O3STK!s3$O!$$&$i2P2FR!s2$POB!sM%OB!s$,i2Q4EU48!s@$Qg01Y2!#^gwEf>Q!%?|/NfMfLp!%?|+J!%?|e!%=1%OO!ydE!yP5!#=6:!s-&!#}p5Dg01Z;!%>o$fDQ2L!%>\2!%<o&f7OBf5Q!%;c$4!t]%3!t]/e!sy$O!s+$Pi2R2MI!s2$Ri2S2m!#gl$Si2T2fc!s2$Ti2U1F!s1$Ui2V2r!%X_$Vi2W3x3!%@x$Wi2X3x3!#kq$Xi2Y3x29!s3$Yi2Z3x28!s3$Zi2[3x1!%BP$[i2\3x1!%BO$\i2]3x1!%BN$]i2^3x1!tY%^i2_3x1!#fk$_i2`3x1!v4%`i2a3x1!tP%ai2b3x1!tP%bi2c2x!tO%ci2d2x!tA%di2e2x!t@%ei2f2x!t?%fi2g2!%KE%go").
Qed.
End W.
End RK.
