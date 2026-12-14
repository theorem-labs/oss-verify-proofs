(*                        (                    ,                C3; api r2         , ASan pin         , lps         ):
   D17b/DUA/Tr2/AsanW/F_aalloc_s.v =           's relabel_a1 + repath_a1 of the 11-15         D17b/AsanW/F_aalloc_s.v (0 replay
   lines), with two names the relabel left as 11-15 literals: ALSAN_TLSOFF = the r2 .got slot of __lsan::DisabledInThisThread
   (AddrA.a__ZN6__lsan20DisabledInThisThreadEv_1, datum 0x10 as in 11-15), and ALSAN_CNT = the thread's disable counter at
   ATP + 0x10 (the code adds tp to that datum). Other code addresses are AddrA function/datum names. Same lemma names. *)
(* reloc14 ee2bed8bbad799dcf96aaed8352ab9a5 *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (dslasan) *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import AImg AProto ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import AKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_F_aalloc_s () := KReplay.lz_vm "##{dC99OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4LibA5ExecF9footprintI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I!sK+4Init9Datatypes6option00!vdV3Lib4Step8rw_cellsC<!wQUD17b3DUA3Tr25AsanW4AImg5aseg!swj5ABase:ACANPOISONK!v,;4list02I!v'Y5Cells4cell00K!sje4C!zQ@7Z_to_bv!zT>Z!z//!ub81!|Ma3rngC!t015Logic8eq_ind_r!yoZ8PropExec7v_auipcC56Stdlib6ZArith6BinInt1Z6shiftl!vJA9bv_signedK!~ED1!sqAD!w=&_obligation_!|o3!uz%2eq00!u-<3addK!s];!tRB;bv_un!uG%!}p_F!sk'_!uK'add_r!tKA6!sM%!#4SH4sext!wbEconcat!{0@1!y`db!y`&!{X[!vP$<sf_evtF_stepI!uz:?!s<2>!v2$!sE+=machine_state!#6{[6MState2MS!sgZ5Frame3mkR!tPa6ret_pcK!#9\B2!x1dseg_romK!z:@5Instr5instr02K!zfItree!sSQ1!ufD1C!y6Y:fetch_word!#=P;4bool!#?y-!sF82!tPZ8is_ecall!tN=prod00I!wPM0I!~=?!u@>!t8$1!#3vADecodeC:d!s-$_any!z'[!~E$ast8sf_congTK!vbY>!~D'result!yF4!#8<$4True!#<ub=!#4@'_acc!#7@H9bvmap_set!vGZ3Mem3sxb!y9<3nat!xF>!sE$2!sEA!|P[=memory_accessI!x/i0!#8=Z!tT%_report!#8=W!#9w-lift!ta&F!v=ZCinterp_eff!vA&es!yLA3Sem4exec!#6yM6!sRHmsiz!#6K>!#4w$1K!tmEcore!sO=!wkQ!#?Tc6v_addiI!u,J0!#6g<list00!{o[ov_read_bytes!#Bg@:bv_extrac!#Bh>N!}KM6BvBase@le!tM%_to_word!uBZ@range_meets_vvar!#7?i3!snj!#@mZ!#OZ$6c!wi%!#73\Asext!x0'!w8$!#J:^@!#U+&!yV%at!uT`7cell!skc5csize!v@^2wa!#PV<of_n!to\!vQ$D!#Me6!#3Ob9b_add!#M]$!~aY!#>V&!#85$!#9s_9stepF_gen!#3$+5Lists7ListDef6Forall!{sX!#@`,6acc_in!t|a=rng_acc_litZ'!#B]73and01!y'<2le!#X,75proj!s]=3leb!z#=leb_le!v_C!#DAa4evtF!#=CM>!#;7esltu!#?,D2w!#Xc=b2z!vt>tb!ttZ7ZBridgeBinr64!#Y2'_lit!sxb6zr_litI4!u'&9micromega:ZM!s1';!u@%!t+$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula05!sh6=Ring!t]+7!sQ'0C!su;5eKin!#Q4=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203K!uOA!smJ5!t_E7!w$<8B!uN&C!yQ@CZ!sT$Checker_sound!sXA=!sX0C!ye<4f!xP5!#5k,!}[=2lt!}Z=pow!|`b:!#3O$_b2z!spZ!#],&w0!~?$!#4@C5alu64!#6'Galuop05!#6'b8alu!u\$!#7HM:!#emEnd!sKEno!v1F2w1!wCa;!#aJ$_fol!#hq_@!#B%&lit_self!z9<7add_0!#n0[!yK+1_lit!w^N4!#=?`9evtF_done!#v=jKit7sxb_lit".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Section CANSEC1. Context {rc : runConstT}.
Definition rz2log_post (res : Z) (ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (lo : Z) (m : amem) : machine_state -> Prop :=
  fun ms' => exists a1 a2 a3 a4 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 res) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - 16, bv_unsigned sp)]%Z m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp).

Lemma rz2log16_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (lo : Z),
  stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 16 ->
  mem_inv asegs m ->
  a0 = Z_to_bv 64 16 ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) ->
  evtF asegs RNG (rz2log_post 0 ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrA.f__ZN6__asanL10RZSize2LogEj) fc None m (seg_rom asegs)).
Proof.
  intros until lo. intros ST CEIL LO MI -> RIMG RSTK. atop_facts.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl asegs m) as WM.
  word_range sp SPR.
  carve_frame 16%nat ST.
  do 2 step.                                   (* [comment removed for export] *)
  zstep. step. zstep. step. if_lit.           (* [comment removed for export] *)
  step. zstep. step. if_lit.                  (* [comment removed for export] *)
  zstep. zstep. step. if_lit.                 (* [comment removed for export] *)
  zstep. step. step. step. zstep. zstep. zstep. zstep. zstep.   (* [comment removed for export] *)
  lstep. zstep. step. step. if_lit.           (* [comment removed for export] *)
  step. zstep. step. if_lit.                  (* [comment removed for export] *)
  do 4 step.                                  (* [comment removed for export] *)
  release_frame FR ST (bv_unsigned sp). finish.
Qed.

Lemma rz2log2048_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (lo : Z),
  stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 16 ->
  mem_inv asegs m ->
  a0 = Z_to_bv 64 2048 ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) ->
  evtF asegs RNG (rz2log_post 7 ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrA.f__ZN6__asanL10RZSize2LogEj) fc None m (seg_rom asegs)).
Proof.
  intros until lo. intros ST CEIL LO MI -> RIMG RSTK. atop_facts.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl asegs m) as WM.
  word_range sp SPR.
  carve_frame 16%nat ST.
  do 2 step.                                   (* [comment removed for export] *)
  zstep. step. zstep. step. if_lit.           (* [comment removed for export] *)
  step. zstep. step. if_lit.                  (* [comment removed for export] *)
  zstep. zstep. step. if_lit.                 (* [comment removed for export] *)
  zstep. step. step. step. zstep. zstep. zstep. zstep. zstep.   (* [comment removed for export] *)
  lstep. zstep. step. step. if_lit.           (* [comment removed for export] *)
  step. zstep. step. if_lit.                  (* [comment removed for export] *)
  do 4 step.                                  (* [comment removed for export] *)
  release_frame FR ST (bv_unsigned sp). finish.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition ARSSLIM : Z := AddrA.d__ZN11__sanitizerL18rss_limit_exceededE.
Lemma rss_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem),
  rw_cells asegs m ARSSLIM [C1 (Z_to_bv 8 0)] ->
  rng_aimg RNG ->
  evtF asegs RNG (fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                      F (ret_pc ra) fc None m (seg_rom asegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrA.f__ZN11__sanitizer18IsRssLimitExceededEv) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros C RIMG. unfold ARSSLIM in *.
  step. lstep. zstep. step. apply evtF_done. reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma can_poison_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem),
  rw_cells asegs m ACANPOISON [C1 (Z_to_bv 8 1)] ->
  rng_aimg RNG ->
  evtF asegs RNG (fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 1) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                      F (ret_pc ra) fc None m (seg_rom asegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrA.f__ZN6__asan15CanPoisonMemoryEv) fc None m (seg_rom asegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_F_aalloc_s ()) [] "#$R,p%1p%2p%3p%4p%5p'2g0000g0018S1!s-$[S11g0029S12Q!s%1g002^S13O1O1S14O1S15!s2%6O1S17O1S18O1S19Q!s%|g003CQ!tq$3oS1:!th$!t`&;O1S1<Q19O2S1=Q10Q11Q!tj%>O1S1?!sf%4TS1@!sD'5O1S1AO1S1BO1pB1000S1Cg0056g006;S1Df0g007Lg008cS1Eg009CS1Fg00:Gg00;KS1GQ1Ag00<1S1H!t]%2S1IO1S1Jg00<OS1KQ1FO1O3S1LO4g00<ofSQ1HQ!w'4!s%17!uP%MO1!s$3S1N!sfF!s%+:!s+4!s>+!v\&OO1S1P!t75!s$9S1QO3g00>1S1R!vv%>OQ1GQ18!te-!t>+:!tD-:!s+7;!t#,S!s1,T!s1,U!tJ/VO2S1Wg00?Wg00@7S1X!x<$!t/%!xv$YO1S1ZO1S1[g00@_S1\Q1[!tj$:!s%4!uy&]!t0,^O1S1_g00ABS1`!s`$_O2O3S1aO2!sl$P!xT%bO2S1c!ux%B5S1dQ19f0!v$R!s8/:Q1OO!w20O1S1e!s93!s=%fO2S1gO3i201bpB0120S1hQ!wY$!tR%g00BOS1iQ1bQ1VO2O2Q1hg00BlS1j!sL$gO2!t}'iQ1bg00CFS1k!s7$WO2O2O2S1lg00D0Q1VQ1bO2O6Q!u_$Q1lQ1gO3e!s5'c!s5%g00ECS1m!sj%g00EhS1nQ1>!t_%FS!s1$[!wz$PO1S1oQ1a!tS$og00G;S1pO2O5O3O3S1qg00GYQ1WQ1a!tI/qQ1gQ19e!zF$HaS1rQ1DfUg00IlS1s!sM$s!}s$K3S1tg00L4S1ufUfTfSfRfQfPfOfNfM!ws-!}q&vfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7OOf6g00M5S1wfUO1f5g00N:Q19O1S1xf4g00N\S1yQ1DO1O7O3i213ms'!wt$1S1zQ1u!t`3fL!tOMf6OOf5Q1Wf4Q1xf3Q!t9&Q1\!w+$H!z51!~[2!s++^!ym/{!z$5|Q1`!sv$|!{m%}g00Od!t3$<!t3$!}#$~!sL$!s7%{O1O2O3!w|$S20!s:$4O1S21Q!wT$PPS22Q19Q!s+@g00Q=!vl%23g00QjS24Q19f6O2Q23O4Q!s5%FO2S25!s8/NO2S26!sr'3!s<&>!s]&S27!sP+RO2S28!tJ1!sV'B!t51JO2!sH3:!sH&O4S29!sO+TO2S2:!uL7!s^'D!tX+;!s8&L!t'5<!sK+<O4S2=!s=&PO2S2>!s~9@!sY+?!s8&HO2S2@!sN38!sN+AO4S2B!u8%CQ1x!wX=!sb'E!sb+D!s8&M!u25=!sK+EO4S2F!s=&QO2S2G!s~9A!sY+H!s8&IO2S2I!sN39!sN+JO4S2KO4S2L!sB&SO2S2M!u4?C!sd+N!s8%Q1gO2S2O!sO3;!sO+P!xG+OO2S2Q!t#9?!sV+R!s8&GO2S2S!sN37!sN+TO4S2UO4!wC%Vf5!#903!}X%UO1S2W!}G+2S2X!~N2O7S2YQ1jQ1@Q1?O1S2Z!t<$?Q1}O2S2[O2Q1dQ2Zg00RLS2\Q1DQ1WO2Q2[O3dQ1jg00SNS2]g00SnS2^O2S2_!sZ$]g00TNS2`Q1}O1Q2^!sW%Q1@g00UNS2ag00UnS2bg00VZS2cO2S2dO1S2eQ24Q2dg00W8S2fQ2bQ2cQ20Q21O4O2S2g!tf&eg00WXS2h!t2&gO3dg00XIS2iQ!#D&&YRS2jQ1sQ1t!zc=!s+%TQ2S!}p&QQ2RO4Q!y',!xe&fKO2Q2PO4S2k!xN+UO2S2lQ2LO4S2m!{tC!#3x$S2nQ26Q!#3Y$8Q29O4S2oQ!~^3!~F'0O2S2pQ2<O4Q2>Q!}1%O4S2qf6Q2Xf5Q1xf4!xG,O2i221tpB0122!#;?$f0O5g00ZZS2rg00[6S2sQ1DfUQ1zQ2Y!#6`$\BS2tQ1<!v]$!#7O$!#7G-2!#8b62!s>:SO1O1S2u!#8b,2v!#8u32w!#8C$S2xg00]2Q1IO1S2yQ2VO5!{C6:Q!{;1z!{;6{Q1EQ2a!xo%^1S2|O2S2}Q2f!vs$|!#BJ6!#;5-!s%%!#Aw82~O2S30g00^PS31g00^oS32O1O4S33Q1Kg00_NS34O1O3S35!|n'9O1S36Q1xO2S37Q1Rg00`SS38g00a[S39Q1s!t/$3:g00bbS3;!uI'g00cmS3<Q1Dg00e8S3=!u8&21O2S3>g00e_g00fKg00g7S3?Q2x!x-6!wE$2O3!sA$o!s8$uO1S3@!sI$oQ3@!wP$3AO5S3Bg00gWS3CQ2Vf5Q!#3D%O5O3f3O3O2S3DQ3:Q1dQ3:f0Q2jQ!u:&g00h@S3E!}''!yf'2xQ2y!{?'!|5/!{]8O!{S53FO5f6Q2z!{U4Q35!ta%GO3i231m!{_$3Q!#K/&iGS3HQ1gQ1X!u^$AO2S3IO!t;$!u7$Q38Q39Q2ag00jNS3JQ1CO2S3KO1S3L!u^$@g00k7S3MQ1BO1S3N!sZ$LO1S3Og00kWS3PQ1Df4f0Q31Q!y%'Q!v8$LQ3EQ3KQ2fQ!t&$Q3C!v701nQ1A!#Fi$l\S3R!s1%mES3S!#P7$mcS3Tf0O1O4O3!#4wBAQ2@!#4w%>Q2?O4!w#$=!#4_'VO2S3UQ2oO4S3V!#4_B!#5j5kO4S3WQ2l!sS1D!w}$EO4Q2GQ2K!w}%O5S3Xf7Q!#IR$2XQ3>O3f!{p$5f5O4!}b$!}R,f1!v\,Q1KQ!|W'YO3O2Q2]Q!w4$ncS3ZQ1D!w2-3g00okS3[!w[&\g0113S3]!s6&^n010!s#$20000S3_i241xi252bsn10112400021112501Q39Q3K!{B&a!w|':f1!{P-Q!{K+3JQ1=f1f4i261ci276c_regsi287c_f!s1%94c_pci2:6c_fcsri2;!sM$svn0112600015012712812912:12;!t%+3!sKC9f1f2!sKC?f1f1!sKB36f1f0!sK>f0!}1,f2O3O2i2<<access_valuei2=2m'n200112<00012112612=i2>6resulti2?4acc!wB&>!sK'<12?S3`Q3]Q!#5k,aQ3[!s6/bi2@1r!sa%@00031!sj&0Q3GO3!#R7$!#R4-Q1iQ1fQ3I!#R/$!~V/!~>&Q3NQ3OQ!}h>!{-$2z!z{-S3cQ!zY&3_!y[7`Q3aQ3b!twG@Q3NO1S3dQ24Q3Ng012;Q1JO1O2Q3d!t~;!#6y%!t}'3c!#5b%!|9%Q!|4$Q3!|5-Q3\Q!{s3!u0Wi2A1o!u5$A!w-&2y!vv,!|37!#5G,f0Q!#7tC!v>0j!s{82{!#8H'eO2!#6D'Q3R!s+$SQ1AQ3TQ1EQ1BQ1IQ1KQ1BO1O3!#6F$g013?Q1IO1O6Q!#7d$3!vJ/4g014L!s=%2~Q1LQ32Q1J!sF'Q30f2!#=v&FO1Q24Q1FQ1JO2S3f!#E{$!sA&g015Y!sg%O2Q3fO3eQ1jQ2|!t:+!#FQ$!s6+g016^!xl%!sQ%19g017aQ1iQ2~g018_!s^&O1S3!#G8%19!u4$gO3eO<O6!{_-!#Z:$gO2!{g&g019?!{v+6!#7C%1g!va$o!v[$AO3!v@$:PS3h!sA$o!s;%6!zI'DQ3eO3eg01;ZS3iQ1DQ2Y!t&$<_S3j!s6$!#>y,!#Vg=!#Dz02w!#BT33k!#VK%3k!#@1$lQ3BQ21!vc$!#K|&3lO2S3m!#K|&Q!#Kw$2XO2Q3mO3dQ!#Kb&Q2`Q3l!#K]-!#K;&Q!#K6'!t,$O4O2S3n!#K6&Q2h!s^%3nO3dO>O6g01=gQ2}g01>HS3ofUO1Q33!#:W&g01?MfUQ1NQ1QQ2~!yP+!#\$%f!u7%c!#\8+!s6$]Q3?O2S3pg01@Yg01A4S3qQ1NQ!#ET$rQ3q!xw%!#\q,3s!xX$NQ1QO2S3tO2S3ug01APS3v!#NR&1AkS3w!sp'Q3?O3S3xQ3r!#i?$Q3rQ3x!s2%g01BHS3y!sS,pQ3xdO4Q!su'Q3wQ3sQ3t!sp+zQ3u!sp'uQ3z!s2'y!sN,pQ3zdO4O4O:g01BhQ34Q!vV%O2S3{O6!#7[&v!{Y%CIS3|Q1DfVQ!#`0+!#O3+!#@M-!#?x8!#T\$vO2S3}!#@'3f7Q1wfVO1f6Q1xf5!#Jd,3~!#4+%1S4!t?%q!#4]8O4!#4S%!#Mf'!tv6!#FoC3}!#Fo44!te$!#a[%!tD3!tk&!t1-!#Z#-LQ!#Ww2N!t1$P!#CP%!#V?&42f5Q!#M[643Q1tQ!sE$!#V^5!#O`1T!}a-44!s3+2S45!t$66!|,'Q37Q1RQ3:Q!#L[+Q3<Q1DQ3=Q3>g01DLQ1\Q11!#a?$47Q1pQ1`Q!s/$!#L9&47!tk'!#k\$48!sI&48!sI2!#l#&!si'!#4/'!#tD$49!#M6,<!t9&!#RY+!s%F!sh$!v$+:O!#4v24;!t0<!sT$2O3O5S4<Q3CQ!wa/!#N5,4=!#N58!#<V+!yM$45!#<F4!#Gu'O2!yU&3!#<H:!wk,!tC%>!#5Z$3:Q4=Q4>O3eQ!#8@$43O2Q!#8;$!yb9!#g|6!#8A,4;!vC5?!#8;%4?O2O3S4@Q4<!#8;24@O2S4A!#8;2zO2Q4A!#8;24@!#8;@!t,$O4O2S4B!#8;-!s^$4B!#8;%Q3{!#P`&1E8S4Cg01F?S4DQ1v!#E&'!#r&+g01FdS4Eg01GAS4F!x\$!#7U&!|+%!#@o'S4H!#F'0pO2S4I!sz+Q4Cf0!t5%4!#F]84EQ4F!#>#%4IO2S4J!#>5&vO2S4K!tB'LQ!t:%2cQ1p!s+$d!sl2f0Q!sU'!t<$i2B1z!tA$B!s_'!u=%!sd8Q1pf0!sd-!s_'j!u=$GO2Q4Kg01G^S4M!so'g01I0S4N!t#+1Kg01J6S4OO1Q3MQ4O!sK$JbS4PQ2c!s3$K@S4Q!s3+^S4Rg01LBS4S!s;'LmS4Tg01MLS4UQ4Ug01MlS4Vg01NLS4WQ!sQ&Q4TQ!sG$Q!sB$O0S4XQ2cg01O[S4Y!vI%O2S4Zg01P>S4[Q!s<&!#<l'4\O4g01PeS4]O7S4^Q!t,9Q!t$$Q4\g01QES4_g01QlS4`!s<$!s{$48O2S4aQ18O3S4bO4Q4]O7O7g01RO!sz,VO2S4cg01S1f0f2Q3p!#={'Scf0f2!#=+%dg01TO!u:%f1O3O4S4di2C4__ffpB212Ci2D8__varmap!s8$Di2E5__wit!s5$Eg01TnS4eQ3q!{+0S4fg01UIS4g!x9-UeS4hQ4!#9%$7!sN%iO2O2f0i2F7__arith!t$$FO2O2O6Q4JQ4MQ1pQ4N!t/$KQ!xh/Q!xc&Q!x^&Q4R!vz9!w9@ZQ4[Q4Z!vn&!sSE_Q!wC-Q4cQ4d!vM%!vA%!v8%Q!v3,pO2Q4g!u;$!ud&!uY0!}~&L!{{$eQ4CQ4I!}R$g01VB!s3'O6Q4Dg01WLO6g01XQg01Y9S4jQ!#3m$3S4kg01Ye!s6&!t$-kQ4G!#z|$Q!#zw$VQ40!#8[9!#HP9!$#Q72!#Ht81Z!#7W+l!#7j4m!s95n!#7}&n!#7}$og01ZnQ4j!#c15!sf$!#;o9l!sA1!s\+~O2!{E%pQ!#AN/!#bJC4!#4I&S4q!#Bd3f6!#gU5!#@s0r!#<Y5!#:I-oO2S4s!#:I145O2Q4s!#:I3o!#:IAp!#:I't!#:I/oO1Q4t!su$!#od%Q!#o_1!#GRDp!#GG64r!#GC3O2!#mp%!z3$f0O5Q2r!#:,%3HfU!#e>%!#h5%!x&%o!#C8%S4uO2S4vO2S4wQ!#;#&g01[ZS4xQ18f0g01\?S4y!#<3$\dS4zO2S4{O3!#H|%!#;H2v!sn+Q!si$Q3HfVQ4vO2Q!sl$f0!yG%!sc42c!#;k$fUO2S4|!#:o+!sm%!xg$f0!sm'!#<9%}!sq3B!tV%fU!tU2f0Q!sS5!u'+wfUO1Q!#>t-!sM2j!sM,O2!sx&U!sx$g01]I!s>$!z['4|O2g01^S!s<'iQ4|!w8$g01_`Q4|!s=%!uS3!sO&4vO2O2!t|+U!#Vu%!sT-4w!sD34zg01`A!#V<&fU!#V;+4uO3S4~O3S50Q3hfUQ1o!s;$!tQ250Q!xD'!v&%!#4k+W!#M]8!s+;JQ2I!#hv%GQ2HO4!{E$F!#ii'WO2Q3WO4S51!#ifB!#jY8S52Q3U!sS1nQ3}!#wi/!|@$8Q1wfWO1f7Q1xf6!#Nq4S53!}HK4q!}H4S5!}K8Q!$138!#7c'!$=g3S55!#76%55!}N$56g01aF!#Lk6M!#6p0!#C'&`!s4-!sF$!xf$57!#6}%5!#Se>58!#5z/56O2S59!#5z2rO2Q59!#5z256!#5z@!tP$O4O2S5:!#5z-!s^$5:!#5z>!y5/!x`84q!x`6f0!x[5!#5y'!|{%!|1$VQ4~O3Q!#4x,!#6:%g01b2!{]%53Q!v:%1sQ3~O2O5ODi2G3sfEpB212GO!#?a$GO:Q2yg01c:!#G],!#AnX!#F+CQ4_Q!#Ez%aQ11Q1]O1O3!#ATG4fQ!#DL+Q!#DG+]!yJ$!#A^06O:!uT'Q!#[<$T!~e2!$:X6Q1v!$:YRwfTO1!#WA3!#YJ-1u!$;g^f5OOf4Q1Wf3Q1xf2!#[t-ei2H4RIMG!t;$Hi2I1C!s1$I!#TA$i2J2fc!s2$Ji2K1F!s1$Ki2L2t6!s2$Li2M2t5!s2$Mi2N2t!#\q$Ni2O2t!u;%Oi2P3s11!s3$Pi2Q3s10!s3$Qi2R2s9!s2$Ri2S2s8!s2$Si2T2s7!s2$Ti2U2s!t<%Ui2V2s!t<%Vi2W2s!t<%Wi2X2s!t<%Xi2Y2s!{Y%Yi2Z2a!sn%Zi2[2a!sn%[i2\2a!sn%\i2]2a!sn%]i2^2a!sn%^i2_2a!sn%_i2`2a!u7%`i2a2a!u6%ai2b2s!s>%bi2c2s!s>%ci2d2t!sb%di2e2t!sJ%ei2f2t!sJ%fi2g2tp!s2$gi2h2g!s2%hi2i2s!s2%ii2j2ra!s2$ji2k3RN!wq%ko").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition ALSAN_TLSOFF : Z := AddrA.a__ZN6__lsan20DisabledInThisThreadEv_1.   (* .got slot: TLS offset 0x10 of the counter *)
Definition ALSAN_CNT : Z := addr! (ATP + 0x10).       (* the thread's lsan disable counter (tp + that offset) *)
Lemma lsan_disabled_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem),
  tp = Z_to_bv 64 ATP ->
  rw_cells asegs m ALSAN_TLSOFF [C8 (Z_to_bv 64 0x10)] ->                       (* [comment removed for export] *)
  rw_cells asegs m ALSAN_CNT [C4 (Z_to_bv 64 0)] ->
  rng_aimg RNG ->
  evtF asegs RNG (fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                      F (ret_pc ra) fc None m (seg_rom asegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrA.f__ZN6__lsan20DisabledInThisThreadEv) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros -> C1 C2 RIMG. unfold ALSAN_TLSOFF, ALSAN_CNT, ATP in *.
  step. step. zstep. lstep. zstep. step. apply evtF_done. reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition AMHOOKS : Z := AddrA.d__ZN11__sanitizerL7MFHooksE.
Lemma run_malloc_hooks_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (lo : Z),
  stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 32 ->
  mem_inv asegs m ->
  rw_cells asegs m AMHOOKS [C8 (Z_to_bv 64 0)] ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) ->
  evtF asegs RNG (fun ms' => exists a0' a2' m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0' a1 a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom asegs)
      /\ munch [(bv_unsigned sp - 32, bv_unsigned sp)]%Z m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ stk asegs m' lo (bv_unsigned sp))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrA.f__ZN11__sanitizer14RunMallocHooksEPvm) fc None m (seg_rom asegs)).
Proof.
  intros until lo. intros ST CEIL LO MI HK RIMG RSTK. unfold AMHOOKS in *.
  pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl asegs m) as WM.
  word_range sp SPR.
  carve_frame 32%nat ST.
  do 5 step.                                   (* [comment removed for export] *)
  do 2 step.                                   (* [comment removed for export] *)
  step. step.                                  (* [comment removed for export] *)
  step. zstep. step. step. if_lit.            (* [comment removed for export] *)
  do 6 step.                                   (* [comment removed for export] *)
  release_frame FR ST (bv_unsigned sp). finish.
Qed.
End CANSEC1.
(* [comment removed for export] *)
