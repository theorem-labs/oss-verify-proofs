(*                          for        (                 ; api r2          PLAIN, pin            , lps         ):
   D17b/DP/Tr2/Sp/P_tr_R.v = the 11-15 D17b/DP/Sp/P_tr_R.v (the walk of target_run's repeat initialisation and dsl_begin) over
   the r2 vocabulary (     same module base name, same lemma names), split out of the proved segment proof
                                              with no proof change.
   r2 changes against 11-15: the r2 offsets (target_run+0x1a0 .. +0x39c, the zalloc blocks at +0x210 / +0x270 / +0x2cc / +0x32c,
   the loop test at +0x384); the r2 frame (Tr2/PSpFrame: frame 1328, band A @80 = const_cells k af rep with two flags, rep @216,
   V @520); the r2 registers (Tr2/PSpFrame.plregs SPF (pk_cfg k) (pk_cfg_len k): s6 cfg, s8 statics, s10 cfg_len, x27 in the
   place of the 11-15 x26; the zalloc sizes in s2 = 0x2010 and s1 = 0x4010 / 0x8010); tramp_alloc_count / tramp_alloc_raw_malloc
   for the 11-15           *.  tr_R3 also walks dsl_unreached's entry for an empty payload (target_run+0x3c00: li s3,16 ;
   beqz a0 -> target_run+0x3c84, the 11-15 P_tr_U0.tr_U0_entry step), so tr_R3_post's pc is
   (if 0 <? pk_pay_len k then P_LOOP_HEAD else P_TD_HEAD) and its s3 is (if 0 <? pk_pay_len k then x19 else 16).
   memset_specZ comes from the 11-15 D17b/DP/Sp/P_libwrap.v (r2-valid text, md5                                 , imported
   as in 11-15;         no local copy,    ).  rheap_pres_of_stack_munch: 11-15 l.161-174, unchanged.
   Section hypothesis of R3: MALLOC : rmalloc_stmt (11-15 P_tr_R.v:224). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import F_memset F_allocinj StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Sp Require Import P_libwrap.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslPrimD DslZlibD.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_P_tr_R () := KReplay.lz_vm "#%<mI4ELinuxProcessSemantics?!s<2>Riscv!sE+=machine_state00I47Corelib7Numbers7BinNums1Z00I;9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4D17b2DP3Tr28PSpFrame6pconst!t>/4Init9Datatypes4li!sF$9!t@U3Lib5Cells4cell00I45stdpp9bitvector;definitions2bv00K!un=N02!sD=8positive!sKI3!uf<6option00C!x7:5!x#$7Prelude5bvmap!tAG1C56Stdlib6ZArith6BinInt1Z2le!um>Z02!s`<3add!sC=pow!u]25Logic2eq00!s]<6modulo!t`@1!s~83and!t#>2ltC<!zva2Sp6P_tr_R9!zw%_ok!x8<3nat00C!xW<lengthK!se@2!sEA1C!{}Z4Step8rw_cellsC:!v5]5DPImg5psegsC!~uk;!v{%!tk%!~X`:!sj$_size!u\e<PDSL_STATICS!ucl=statics!wRk:PAEF_BLOCKK!#6T@2K!#6Te2C!#6T?7Z_to_bv!tYB!{0\3Mem7mem_inv!sjW7DslSpec7Vm!uK$3VAT!#3,mfresh_vmc!~f,5Lists7ListDef6repeat!{L\!yY$5munch!#<2<prod!#:z-!sF81!tRbwmono!#4?[Exec3ev!v#\6MState2M!}Om6plr!#5+n6pk_cfg!svl:!sv%_len!#3<^:RMallocRep4RATP!tnl4P_Z1K!#@wB2!x`[8PropExec7seg_rom!u/l5pk_c0!xfppay!xfppay!xf$!szk7pk_seed!#:tlP_REPEAT_HEAD!s}lAcfg_!#61$s_range!#?[m!t%,!s{l?cfg_terse!t|%!#G78or0!z,m9!tA+!syl@cfg_step_max_val!t$l<!t$/!#Ji<mu!tAm:!tA$cale2!#;8`:munch_refl!sobwmono!so%!#?ak>v_region_split!#NH9x00!#D3f5!uwa3mkRC!to75proj1!#MZ;3app!#PW<of_n!#B8X6Common;Startup_kit<!#MC&_appI4!tB&9micromega:ZM!s1';!tW%!t:$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#Dn<uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE2!sIE!tbE3Op20!#@4<!uq%1!vX<8B!uJ&C!y%@CZ!sT$Checker_soundK!}H9q!#X+3!t\-bool!#I?>!sF$1!tZA=!tZ0C!z?<4find!}L88eq_ind_r!#CA[StepFast;sf_evt_stepK!#`+C1!#Py@D!#Py%_obligation_1K!#_,?5Instr5instr07!sRHmsize04K!#`,G4tree02!sSO!#GXD1C!#fbX<write_to_mem!#Sv^2wa!se_3le8!u9Z:fetch_word!{kB2!t0Z8is_ecallI!yOM!#f&BDecodeC:d!s-$_any!|Gd@sf_install_store!|%A6bv_add!#gzH4sext!v]K6BvBase=!}2$le_bytes!t[A;bv_unsignedK!wlY>!#nm&result01!wtA3Sem4core00K!sOJ1!wih!wa$8_direct!#BGf1!#JElZCAP_4010!syr201!#kK<4lan!#Psl7!t?$8!u8s8!v3o;P_FMT_SHORT!s{l8!tv$CMP!zdd=sf_addr_ztobv!#>,;trans!#ZHc9b_addsex!#`u[4StepD!#3D&_!#>0&add!v$d6!v$$!~Ve7sf!#Oz_!uY$>!#K5'bound!vMa!#j=%!#4<$_cbytes!#ET74True!#s\aA!u0+!t=%okC!#5N_5csize!sja7cell_!#k+]!sl$6!vX%!xFjwrit!uMb8!uM$up!y5\3TacA!wm%lb_of!z'a!st-u!st-!z#76eq_sym!#8u;9add_assoc!t[_5dfact!#LP5;ZifyClasses7rew_iff!sMB5mkrel!#5v8if!~P&!siA6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!sKB9and_morph!u1Ceq!vB$!wv24Znat5Nat2Z9is_nonneg!#W[E8!#TEH3!sqF6!sJF3!y[\Mem:!$'-$_le8!zJ_?!#6{%tx_introK!sr^4ib!#Yf$!zK63and!$/F9!#8+$0!{&87f_equal!|}`ib!#8<]3Tac9!vC+!sl_@!#6b'frame_h!ss_B!ss2li!#I>g4!tb_6wds_okI!wr_wdesc!#f{\!sj-1!uA_>!#jb$!#W@$w!#9q[!#gm$;!#jf$!#<H_!#F&'6v_addiC!#P>C2w0!#RN@9bv_!#F-$!tc[!$$k%6w0_lit!taE5alu64!#]eGaluop!#RL]!vM'8alu!vO$!#_WM!#6O[!#H:'8sf_congT!vxb;lit_add!~=$!u7M3!u7d:sf!#Mr$MR!v'l!#L1hbtg!#Nd\Exec7evt_cut!#RS^2Sp9P_libwrap<memset_postZ!s|tspecZ!#mhD7!#?VE5!#@mH5!#ry?!x4\6ExElim:ex_elim_15!#3}bret_pc!#vg<to!#vgZ!#8U'call!#AS+!#:x^!#AS$0!#<N_ibs!#@Xa8!uG'!#:p`!#?d+transport!z>F!$<xa=disjoint_from!u|_F!u55_li!$@;a;!#>q$!#]$_!sp%<!#?c%eaken!#G=73not!#GV8iff!#Qx6!#M$,7inj!#Pg99SatDivModCZ_mod!#MP%!s,&!|w<>pow_pos!sNC:pow!sJC7div_mo!$T,=div!sC<=mod!tX$!#U9$!sM@neg!sM25!#R0$PreOmega1Z;div_0_r_ext!sL>mod!sL+!xgZ9LiaTuning9zify_done!#7,?!#Q:F7!#N,75False!#48\!zb%7outside!sla6sub_fp!}/b!#H,$!}/$!$`n=N0!#G6A5bv_eq!#[^;i!#m7m<vzero_recast!$3$<!$7oW!$O`2:!t:%tai!$9bl5zjunk!$Ob;firstn!sE;5skipn!#FMM6!y6[!#Dg'?!#z5,load!xwA:bv_extract!$`==N!$%#L!#z'%@!#y~&_to_wor!#{>I9bvmap_set!u~hload!#xI&!yvg6h!#hM[!sq35hzero!$%XZ!#lF'!#Q>Dlow3!$A\[!$+Z%4C3!y[%7tactics<!#]B%_hel!#5%[4Step=wa_of!#sL&!sq`D!#o]3!#n-]!#mA$!so%!{/%4'!zRd=!$#v&_goal!$4ZM!#dmi4!$Vc_F_allocinjI!s/'!s8%_coun!#N}$!tv[!#U[&!#LV$_even!#>45!$C$:2!#OTC5Psatz!#hy7!sO82!tLN1!~ng7mv_progK!srf3vmc!tdi;!td&_len!#5Lgmv_pc!spg9mv_op_off!stg<mv!#h'%e!#v{X!#8x3mv_cfg!sqg:!sq%!wIk:mv!$Xq'!suf8mv!$WP%!z,j!$VH'!y;jbudget!uaksteps!~Nkn!#X0Y!vU7n_liberr!vUkn_skip!stg=mv_saw!tnn:mv_last_rc!xFkn_chk!vZmfail!stkfailed!wPk!#=G$ba!}gi<mv_out_!#G=k>!sw&writt!#5Gh9mv_diges!#Iyhmv_rng!z6karena!#3Vjliv!xDh4mv!#}HX!tc7bi!#9_ln!ssk:mv_scratch!#V#k6P_IHDR".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(* ===================================================================== *)
(** ** The run inputs and V after the repeat initialisation (11-15 P_tr_R.v l.33-63, r2 frame) *)
(* ===================================================================== *)

(** V as the repeat initialisation leaves it (before dsl_begin's allocations): a function of the band's inputs [k], alloc_base *)
Definition fresh_vmc (k : pconst) (an : Z) : vmc :=
  VMC (pk_pay k) (pk_pay_len k) 0 0 0 (pk_cfg k) (pk_cfg_len k) (cfg_repeats (pk_c0 k)) (cfg_terse (pk_c0 k)) (cfg_step_max (pk_c0 k))
      0 0 0 0 0 0 3 0 0 0 an 0 0 P_FNV_BASIS (pk_seed k) 0 0 (repeat hzero 16) 0 0 (repeat (Z_to_bv 8 0) 64).

(** the standing facts on the band's inputs every R segment needs *)
Definition pconst_ok (k : pconst) : Prop :=
  0 <= pk_c0 k < 256 /\ 0 < pk_cfg k /\ pk_cfg k + pk_cfg_len k < 2^64 /\ 0 <= pk_cfg_len k /\ 0 <= pk_pay k < 2^64 /\ 0 <= pk_pay_len k < 2^64
  /\ 0 <= pk_seed k < 2^64.

Lemma fresh_vmc_wf : forall k an, pconst_ok k -> 0 <= an < 2^31 -> vmc_wf (fresh_vmc k an).
Proof.
  intros k an (C0 & CF & CL & CL0 & PY & PL & SD) AN.
  pose proof (cfg_repeats_range (pk_c0 k) C0). pose proof (cfg_terse_range (pk_c0 k) C0). pose proof (cfg_step_max_val (pk_c0 k) C0) as [_ SM].
  unfold fresh_vmc. split; cbn; unfold zu64, zu32, zi31; try lia.
  all: try (unfold P_FNV_BASIS; lia).
  all: try reflexivity.
  all: try apply repeat_length.
  all: repeat (constructor; [unfold hzero, h_wf, zi31, zu64; lia|]); try constructor.
Qed.

(** any 648-byte chunk re-read as [16 bytes; 632 bytes] for the memset *)
Lemma v_region_split : forall m A cs, rw_cells psegs m A cs -> cells_size cs = 648%nat ->
  exists j0 j1, rw_cells psegs m A [CB 16 j0; CB 632 j1].
Proof.
  intros m A cs H S.
  assert (L : length (cells_bytes cs) = 648%nat) by (rewrite cells_bytes_length; [exact S| destruct H as [[W _] _]; exact W]).
  exists (firstn 16 (cells_bytes cs)), (skipn 16 (cells_bytes cs)).
  eapply rw_cells_recast; [exact H| cbn; rewrite length_firstn, length_skipn; repeat split; lia| | cbn; rewrite S; reflexivity].
  cbn [cells_bytes cbytes app]. rewrite app_nil_r. apply firstn_skipn.
Qed.

(* ===================================================================== *)
(** ** tr_Rpre: target_run+0x1a0 (the repeat head) -> target_run+0x210 (the first inlined zalloc) *)
(* ===================================================================== *)
Lemma tr_Rpre : forall (Q : machine_state -> Prop) (SPF rep an af rp0 : Z) (k : pconst) (vold : list cell) (armed far scin scout scdict scwin : Z)
    (pad1 pad2 ihdr : list byte) (bits : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SPF -> SPF + 1328 <= 2^64 -> SPF mod 16 = 0 -> 0 <= rep < 2^64 -> 0 <= an < 2^31 -> pconst_ok k ->
  length pad1 = 3%nat -> length pad2 = 3%nat -> length ihdr = 48%nat -> 0 <= armed < 256 -> 0 <= far < 256 ->
  0 <= scin < 2^64 -> 0 <= scout < 2^64 -> 0 <= scdict < 2^64 -> 0 <= scwin < 2^64 ->
  rw_cells psegs m (SPF + 80) (const_cells k af rp0) -> rw_cells psegs m (SPF + 520) vold -> cells_size vold = 648%nat ->
  rw_cells psegs m PDSL_STATICS (statics_cells armed far pad1 pad2 scin scout scdict scwin ihdr) ->
  rw_cells psegs m (PAEF_BLOCK + 4) [C4 bits; C4 (Z_to_bv 64 an)] -> mem_inv psegs m ->
  (forall (m' : word -> option byte) (y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
     VAT psegs m' (SPF + 520) (fresh_vmc k an) ->
     rw_cells psegs m' (SPF + 80) (const_cells k af rep) ->
     rw_cells psegs m' PDSL_STATICS (statics_cells armed far pad1 pad2 scin scout scdict scwin (repeat (Z_to_bv 8 0) 48)) ->
     rw_cells psegs m' (PAEF_BLOCK + 4) [C4 bits; C4 (Z_to_bv 64 an)] ->
     munch [(SPF + 216, SPF + 224); (SPF + 520, SPF + 1168); (PDSL_STATICS + 40, PDSL_STATICS + 88)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (plregs SPF (pk_cfg k) (pk_cfg_len k) (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x210))) x3 (Z_to_bv 64 RATP) y5 y6 y7 x8
                          (Z_to_bv 64 0x4010) y10 y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 0x2010) x19 x27 y28 y29 y30 y31)
           F (Z_to_bv 64 P_Z1) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF (pk_cfg k) (pk_cfg_len k) x1 x3 (Z_to_bv 64 RATP) x5 x6 x7 x8 (Z_to_bv 64 0x4010) (Z_to_bv 64 rep)
                       x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 0x2010) x19 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_REPEAT_HEAD) fc None m (seg_rom psegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_P_tr_R ()) [] "#Bt}p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op%Pp%Qp%Rp%Sp%Tp%Up%Vp%Wp%Xp%Yp%Zp%[p%\p%]p%^p%_p%`p%ap'2p'3p'4g0000S10p-0pB1000g0017S11Q!s%-g001Ug002gS12g003GS13O!sI0!s%'2g004LS14g004oS15g005MS16Q!s%$g0062S17O1O1S18O1S19O1S1:O1S1;O1S1<Q!s%&4Q15Q!s^'Q!sM%=O1S1>O1S1?O1S1@O1S1AQ1Ag006WS1BQ1;O1!u>%S1Cg0079Q!tQ$7eS1D!sn$!tI&EO1S1FQ1AO2!t9'!s~$GO1S1HQ!s|$!s%Vg008JS1Ig008fS1J!u7-!s%>D!s+'!s/+!tt&KO1S1LO1S1MO1S1NO1!s$=S1OfVO2Q!tK$9DS1PfWQ!tP3!t2+6Q!uy%QO1S1RO1S1S!so,T!s,%UO2g009aS1V!so'!tf&!t#%!wJ$XO2S1Y!sP$:>S1Z!yE%:XS1[fX!sM$!w{$\!sH$;8S1]O3g00;VS1^Q1IQ1]f!si$_g00<1S1`fXQ1YO2O2S1aQ1^Q1_Q!s;%VQ!tF&D!s%-!t_&bO1S1c!s2%dO2S1eO2!t@$<MS1ffVO1Q1Zg00=aS1gg00>@S1hQ1;fOO2S1ig00>`S1jQ!s%$g00??S1k!su%lO1S1mO3S1nQ1nQ1ZQ1gQ1iQ!sT'!s%~!s%HmO1S1o!x',pO!y/4q!s93!s$CS1r!s95sO3!wV0!yq+?!sF%tO1S1u!x$%vQ1vQ1a!s%+g00?^S1wg00@dS1xfTQ1Pfe!sk-!zB$yO1S1zO1S1{!x+$AlS1|f`fbfaO3O4Q1wQ1xfUQ1Pff!{B1D!}v$O1S1}!t~'~O2f`O4!wx%g00CAS20faO1!w&U!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%:s!#=|32!s1-2!s1,3!sO54!s955!s956!s957!s958!s93!sA,9!sA;!s$3S2:!s1,;!s1,<O1!s$AS2=!s95>O1!s$AS2?!sIC!s$~!s$~!s$~!s$~O!wY$@!sKE!s$~!s$~!s$~!s$~!s$~!s$&S2A!sIEBO3!#JX%Wg00DJS2Cg00EYS2Dfaf`f[fZf_f^f]f\fYO9!#K-'XQ1Pg00G0Q1JQ18O1S2EO2S2Fg00H=S2GQ13g00H]S2HfYO1Q!s8$Q2Hg00IbS2IQ1@fgO2O1g00JHS2JQ13O1O3O3O4g00JhS2KQ1xfYO2Q1C!#VgRKlS2LQ1xf?Q1Pf{Q1~O2g00M4S2MfvfyO2!u@+@Q1Pf|Q1{O2Q1|fwfyf{!#Mg,AQ2CQ2Dfvfufpfoftfsfrfqg00NHS2NQ1;Q2IQ1:Q1]O2S2OQ1sO3S2P!vJ-BQ2F!uv+fn!v'-!sa$@f|O2O1Q!uy3NgS2QQ2Gg00OkS2R!#\5$O2S2Sg00PKS2T!#\H&Pp+01@!#O\,!#X\%S2UO2!sE6!s%+bO1S2V!sQ%W!s,%XO1S2Y!v?$2GQ2SQ!t55~!s{>D!s/-!y,$ZO1S2[O1S2\!t/%]!s,%^!s,%_!t89Q2C!t%$yO1S2`O2S2a!s<-!t</EO1S2!u>$cO1S2dO1S2eO1S2fO2S2gO4Q2JQ2SO1S2hO3S2iO3O3fnfCO3g00PkS2jQ1xfofDO3Q!z2%E!yC$QoS2kQ1xp+01Dg00S0S2lg00T2S2mp+01Cg00UBS2nf}!{,$VRS2of}O1!xE%!tx4!#\O-!vK/DQ2b!v'%!#WF,S2qO1S2rO1S2!#?q,S2tO2S2ufm!t3%g00W!u_$vfEfDfCfi!tK7!t9+tO1S2wO!~c/2S2xfBfAf@f?f>f=f<f;!sj=t!sb3yfaf`f:f9f8f7OJfp!tf+Y2O2fog00Z@S2zQ1AO1S2{fFg00ZbS2|Q1xO1O7O3!#bs$!s+Gi203y31pB1120i213y30!s3$1i223y29!s3$2i233y28!s3$3i243y17!s3$4i253y16!s3$5i263y15!s3$6i273y14!s3$7i283y13!s3$8i293y12!s3$9i2:3y1!tP%:i2;3y1!tP%;i2<2y!t5%<i2=2y!t4%=i2>2y!t3%>i2?2m'!s2$?f@Q1ffgO1Q1^Q!#`~&g00[kS2}fhO1O2Q1`Q!s2%Q!#\'$!sN$`Q1]Q2n!sI'!s8%P!s8&Q2o!s?'Y!sD&I!sV$o!sV-!t;,]:S2~!t;-!s2$!#bB%!sQ2^JS30!sQ,!s2%!sQ/!sN&_^S31!sN-1!sN-!s$,Q!|i$foQ2lQ2mfnQ2nfi!u5%iO1fZfYQ2vfXfWfVfUQ2x!#6$%mO2fTfSfRfQfPfOfNQ2yfMfLfKfJfIfHOJf\!z?+`oO2S32f[Q2{f]Q!z0-f0!v8-}fj!w3-j!w39k!w34k!t|%k!w39k!w33Q2~!s;'`!s2&!w-6Q30!sL,!s2%!w%3Q31!sI-1!sI-!v|-!u1/l!u14l!u1%l!u19l!u17l!u1-l!u1<l!u1-l!u19!sI,1!sI-!y,2s!y,&rQ2nfm!t|%mO1f^f]Q2vf\f[!y8%!y,'qO2!yB'!y5%Q2y!y8'fMfLOJf`Q32f_Q2{fa!xx3!vG'n!vG4o!tI%o!vG9o!vG7o!vG-o!vG<o!vG-o!vG9!sI,1!sI-!xP3!tu$p!tu%p!tu9p!tu7p!tu-p!tu<p!tu-p!tu9!sI,1!sI-!x<0w!x<&vQ2nfq!tz%qO1fbfaQ2vf`!#E7$!x<,uO2!xQ'!xD%Q2y!xG'fQfPOJfdQ32fcQ2{fe!x<6!v3$r!t7%r!v39s!v37s!v3-s!v3<s!v3-s!v39!sI,1!sI-!x$-!tU't!tU7t!tU-t!tU<t!tU-t!tU9!sI,1!sI-!w`-{!w`&zQ2nfu!vO%uO1fffeQ2vfdfc!wk%!w`'yO2!wu'!wh%Q2y!wk'fUfTOJfhQ32fgQ2{fi!w`3!uk'v!uk7w!uk-w!uk<w!uk-w!uk9!sI,1!sI-!ss42~fx!tA-x!tA<x!tA-x!tA9!sI,1!sI-!w+'!#GN$!w/%~Q2nfy!w/%yO1fjfiQ2vfhfg!w:%!w/'}O2!wD'!w7%Q2y!w:'fYfXOJflQ32fkQ2{fm!#:y;~fz!uZ-z!uZ<{!uZ-{!uZ9!sI,1!sI-!sq5|!sq-|!sq9!sI,1!sI/!#H;+!vK%p+01CQ!#H+$Q!#H#$fnfmQ2vflfk!vY%!vN&p+01BO2!vf'!vY%Q!#Er%!zm&OJfpQ32foQ2{fq!vQ;30f~!u8-~!u88!x@$!u;,!s5&!sO&g00bFQ2}p+01AO1fE!sb,JQ17O1g00caS33!sJ,O1S34O2Q1IQ34Q2E!sm&e6!sI&BO1fF!s9$fOS35Q!$#0&fiS3!sJ-O1S37Q1]O3!sH%Q37!tB'O3!se$h<!sT&CO1fG!tg&!ss&iVS38!sE,O1S39g00jlS3:!#J$%2wO1S3;O1S3<!$#Z$g00kIS3=!s^/!y-$!#{U$IQ3<Q39!uQ&9!#Q866Q3;!#Jr/1S3>!yq-!u?%!tg'D!sG%?Q3:Q!tR'Q!tM+D!tM8?!tM&?Q!t#%!z#,K!z#,JQ2np+01E!z&$!s0&fuftQ2v!#UH$fp!z,0IO2fofnfm!zK,y!z>/OJfwQ32fvQ2{fx!z,3!uL1FO1O1!uI9F!uI8!s_'G!v,%@!uX&@!uX&g00l]!#Tl8MQ!#Ui,MQ!#U?>M!#U?-MQ!#TX&iO3O3S3Af{O2Q2QQ3Af{f{O3g00mfQ1xf|O2Q!#SZ$|f|!s>$nof}!sn&O!s{$!v_$fWfVO5g010HS3B!$4I%!s/+1w!#69'!s`%Q!t]%!#\H%10bS3CQ1qf1!s;'Q3CQ2Af0O2!#YA+S3DO3S3EO4i2@2j1pB012@O2i2A2j0!s4$AO2Q!tM>A!tM&R!tM%3EO4!sk'!se%!ye,RQ2lg011gS3Ff|!yA,QO2f{Q2vfzfyfxfw!y^0PO2fvfu!#\F&fpQ2yfo!#T/&!up'!#VH02d!|8'!xo&H!{>%!#Tc'7O1O2S3I!s9&!{A%LO1!sK,!t#9!s/,9O1S3J!t+%K!}R/L!t92!~,41!$6p1!s2'2[O1S3M!sr/N!s,%OO!~^2PO2S3Q!t3-!#Y04!#YH:!tQ5D!sV:D!s}@!sG/!#ZV<!sY0yO1S3RO1S3S!uG1!s$~!vM$TO2S3U!xZ'o!xZ+!#4L+OOf~!wz7!v'5!s8$2pO1S3V!t0,WO1S3X!s2%Y!tI+2S3Zf}Q2{!}]%!#591!|[7C!z7&T!|[5!sT6D!sT&U!~X-Q!~S%2O2Q3DO3!sf'!};,VQ2lQ3F!}q%!|t+U!#3z$@Q2vf~f}f|f{!}<0TO2!}T'!}D%Q2yfs!|;0UQ!|u&!|e2P!|e4UQ!|4&3QQ!w^2!sS$!~F%fofnOO!v4%3Zp+01B!vi&D!vi5!v2+F!t2&W!v254!v2+g012iS3[!s],G!s]&X!s]$S3\g013DS3]Q13!sk05!#6<0^!#6Y/1!sC1_!#jE$^!t5,H!t5&Y!t5&`!t&06!se1aO4S3b!sc1Q3`g013aS3cQ20Q3a!z#%!tT02!sm1dO4S3eO2!#aX$!t]0GQ3\Q3^!#kO&!v#'!s<$!t-%^!t-&3_O4O2S3f!t]/3`Q!v?%3aQ3d!z'%!$I=$14AS3g!t41Q3_O5f0O4Q3fQ1^Q3bQ3e!zV,[!zV,F!z6,Z!zV%EQ2v!xh$p+01Cp+01Bp!{#%!zb-Y!{&&!{#'fzfyQ2yfx!z;0Z!ze:U!ze4Z!ze=!sS$!{q'fs!ze%H!ze&G!ze&I!ze3!vX'J!t/&[!zb58!x&/!w^/KQ1P!s]&\!~{&!wh$!sc/9!sc0!y/55!t'31Q2Jg015US3hO1Q12Q3hO1g016AS3iQ11f1O2S3jg016_S3kQ11!sE$7=S3lg017aS3m!s;'8LS3ng018kS3oQ3og019KS3pg019kS3qQ11g01:VS3r!s1%;9S3sQ11Q17O2S3tg01;\S3u!s9$!#m14=O1S3v!#6r+wO1S3xO2O3S3yg01<?S3zQ!t'$!s+'tQ!st&~!sM%{!s6'\!s6%|!~i$<fS3}O7g01=FQ!uF&Q3pO2S3~g01=hf0f2g01>ZS40g01?4S41g01?TS42O2S43Q1ZQ!s9$@4f0!}6$42O3dg01@`!t>$]f!w8$S44i2B4__ffpB212Bi2C8__varmap!s8$Ci2D5__wit!s5$Di2E4__x!#Bv$ES45!su$Z!#E[$f0Q3xO2S46!y3%f0!#3]$47!uX$S48O!#ki$ES49f0p+01^O1i2F7__arith!t2$F!sv+p+01]!sy$!z',]!z'+1qO1S4:O2O3g01A?S4;!s]%!sP&^!sP%4:O2!s>$!zx'Nf0!zD0!{I2i2G1z!uU$Gf!tS'^!uN&<f0O6!sp,MQ4<!sq07!sq1g01A]S4=!sU&`!#3U%K!#3%+_O2S4>!}:%!#3X$Ip+01Hp+01Gp!#4%$!#3X,^O2S4?p+01Ep!#4+5p!#3t$Q2yf}!#3@/_!#3j%S4@!#3m2ZO1O2S4A!sV3L!sV%B!#3s5!sY&C!#5&&fx!#3v$M!#3v%L!#3v%N!#3v&g01BjS4DQ1G!#DL6!#C24!#D$4!#CS:KO1S4EO1S4!#N7$1S4GO1S4HO1S4I!s9'JO1!s$AS4Kg01CMS4LQ1GQ4K!}F$4Mg01D@S4Ng01DlS4OQ4DQ1FQ1WQ4L!s/$JQ!t'$2O3!sA'JQ1QO1S4P!sI-G!sI-5Q!t~%QQ2UQ4LQ!s/$!t=%RO4S4SQ2E!#K^$EXS4TQ1AQ!s+@g01FE!#wS$4Ug01G2S4VQ1AfxO2Q4UO4Q!s5$!y7$O2S4W!s;2GO2S4X!sx'U!s?%Q4B!sd&!sQ/JO2S4Y!tQ1!sW&f}!sV&S4Z!sW,EO2S4[!sQ3|!sQ+\!t-1KO2S4]!u_7!sa'~!sa+^!tw&2!}O$_!u633U!sP+`!t1/IO2S4a!t'8Q3I!sZ+b!sX,CO2S4c!tW3z!sQ+dO4!u<$2{!wn=U!su,@!s_+e!s;,FO2S4f!t^4Q!sR+g!u:'Q2vO2S4h!u894@!xb4DO2S4i!u53{!t$+j!wI,Q4>O2S4k!u8>Q2y!s`+l!s\'?O2!tW4C!yU6HO2S4m!u0:A!u04BO2S4n!u03!tN,o!w?%O4!#4&$!#4n%!#=>'DQ!#Lh/4p!#4I&g01GTS4qp+01Ng01HXS4r!#9,+_Q1{O2S4sQ3cQ2:O1S4tO2S4uO1g01IWS4vQ4?O1O3S4w!#B0+S4xQ40Q1BQ1HO1S4y!t~$HQ4MO2S4zO2Q1ZQ4yg01JWS4{Q1xQ3ZO2Q4zO3dQ40!#=F$KYS4|O2S4}!#=Y'L9S4~Q4MO1Q4|!sR&1BQ2Rg01M9S50!$3&$51O1S52Q4VQ51Q2TQ!s?$Q4SQ2EO4O2S53!tR%52g01MeS54!s{%53!#>X$NVS55Q1!#^8'!v='OhS56Q1@Q4>g01PMS57Q4Q!s7$RO3O3S58Q1pg01Q8S59!s1%R5S5:!sI$?O2O2Q4wQ1Cg01R_S5;!u1%SgS5<Q!|l$5=!t~$<!sJ%TPS5>!|Y=!s+%oQ4n!yE&m!za4!#:g,`!#:g%!zL-!#3f'^Q4fQ4Z!zb1L!{2,!s+%eQ4_Q4`O4S5?Q!#5S+bQ4iQ!|K%!~ZE!#6q$S5@Q4XQ!~&%!}w:!u22H!u2-Q4[Q!#6/-!#>T+`O2S5A!u/3lQ!~$,!t,1!#=\$[!{}$5!#86-a!tc?!#>m$!s\&!~='Q4cQ!#5X&!}?%NQ!yD%3Z!s^'EO2S5DO3!}]&{!#N3$O2i2H1xpB012HQ5;Q10Q4xO2S5Eg01U9S5F!#C6&Q4s!#a|'VKS5GQ4C!$<B'5G!v#,\O2O1S5H!sA2!#I36!#[o7DQ!#?+&!s$:!t,$I!t,2g01WP!sA%J!sA5Xc!sA%K!sA-yO1S5L!s7-xO1S5M!u,@!#5$$;!t]5N!s]3!#h;'Z!sK'!sH46!sHD3!sHC2~!sE'!se70!sC?1!sC=g01Z6S5O!tL,!#D_&!$oB$5P!{x$!s]7T!v,%Q!sA,4A!y<8[!sO%R!y<C!w8%!#cr1O2S5SO1S5T!tQ5[e!t$%U!sA5]8!sA%V!sA5^M!sA%W!sA,3QO!$DL0!s$$S5X!s3,!s$=S5YQ2:Q5RQ58Q4?fh!#:5&3O1!~/$3Q5R!#3\$0Q1gQ1pO2S5Zg01__S5[Q58!#;O'2UO2S5\Q4ug01`nS5]Q1AQ58!vO'PQ!#84%>O2!#FC$!#WW&5\O2g01aLS5^Q4>Q4QQ4RO3g01bWS5_!t,,O6g01ciS5`!s:'Q1{Q2:!tk$1!sI%5O5O<g01e1S5aQ5EO1O;g01f:S5b!#3&-5YfhO5!#xF+4s!#pu$1PQ!#=d%0Q5!#>R$2!#xJ'1gFS5c!sm&OQ!#>H-`!#>H$5dQ4t!wj%e!ym$>O1S5ffdg01hXS5gg01i4S5h!sk+5d!x:,5B!zC8]!sw%i!sA'!#3['!#3I'!#37'!#3/'!#3#'!~Q=[!~QD[!~QD[!~QA[!~Q?[!~Q?!sC:!~L+[O1Q!~?3!~,-5!#8C,HQ!{sKj!{s$Hg01jCS5kQ5fO1fi!{z6HO2S5l!#AZ$!sA&g01kGS5mQ!sl$O2Q5lO3e!|F&5kQ5H!uH$:O7!$Jf$Q!#E'$OQ5eg01lMS5n!t>$!#}c$1mRS5o!y;&!yz'a!yz&p!w34op+01\!vQ34?!s4,!yJj\!yJD\!yJD\!yJA\!yJ?\!yJ?\!yJB\!yJA!tS&n!sq6i!yYLq!yY$i!zB$AO1S5rfj!yW6iO2S5s!yW0Q5mQ!se$O2Q5s!yR1iO1O2Q5gO;!#\?$!yS&P!#41%5p!#3|%Q5nQ5rO1O3Q5pg01n^S5t!s|%Q5r!#\U%oeS5u!yi&b!yi&vQ3cQ2?O1S5wQ4tQ3cQ1hQ1;!sw$!v9&!zA$O2O1S5x!v=%f2Q43O6!#6A%1PQ5v!tW%2g0213S5y!t5&c!t5&zQ!t,Ab!t,%{!t,%S5|f3!t0,P!t0$z!t0$Q5|!#7>%g022AS5}!#a<+d!sQ${!sN$S5~!#aG-d!$Zh$!s@$60g022]S61!s@'Q4t!vA%23@S6!wb%1Q60!sc+!#Yr$!x4%!$&1-3P!#De6!#Bg'!%3D5S63O4O2S64Q1B!$W#$65Q4;!#<S$Q1gQ35!uk,!tN%g!vc%66!u6&7Q3cf0!y0$3P!#:\$63Q67O2S68O2i2I1npB012Ig024BS69!sx3f!sx&:!sx&;!w_<eO2S6<!}o'S6=O2S6>!wG$!s{,6!$2i&!$#;$S6?O2Q6=!wo&S6@g024iS6A!vU&1IQ11f!$'/$H!s4%Q11g025NQ1If1f0O2O1i2J1y!sJ$J!sP%S6BQ6>!tB-!sj,6?O1S6CO2S6D!s>0=O1S6E!yD$5lS6F!tP'!s%/P!t\0!s19P!sS&40!tx%6R!u'+75Q1P!u'&4O2i2K1m!s]$K!wK%S6GQ6;Q6DQ!tM_6GQ6:Q6!#A&&6:!{5$Q6Cg027YS6H!yX$!s{'3c!x@$!ss9g!sj&!y\'!v|'IQ2:Q6?!t0'?O2O<S6JOBQ6=Q6E!s>'EO!|0+=Q6EO3eOBQ1YQ1Y!sH&!y3%!#ke$YQ1YO3eS6KO<f2O4Q6@Q!zN&]!zq$!#3J+66!tB%2S6LQ!yB=6B!sV$]!t;']O2S6MQ67!sj'CO2!w0d6Q66!uf'6!w0'Q6JOBO<f4O4Q6L!u=$!#Dt&!|e%h!|e&NO2S6O!|-&6NQ5wO2S6P!{t&QO2Q1^Q!sG/!|L&VO1S6RO1S6S!#ES'S6Tg028>S6UQ6OQ6Q!s_1!{Q-SO1S6VO2S6W!#5w&8gS6X!s]$OQ40p-0Q6O!wb$!s1%Q6OO3eO3!w4A6PQ6W!vpdNQ6N!vp'!v>$YQ5wQ6VQ!zxN6IQ2?Q6S!sn'SO2S6ZO<S6[!zA+6KO<O6f8O4Q!vX$9MS6\!#528hO2S6!$hF$6^O2S6_O!ux%]Q3cQ6_O1S6`O2p-!#K+$JQ!#yf-Q3jQ!#yR'2:2S6a!#w,+nQ3o!s%$pQ3l!s=9q!uc$!#x#$O!ws$:VS6bQ3tO4Q3}O7S6cQ2zQ3o!t/$;=S6d!sp7g02;aS6e!sB7f3O6S6f!tRG63O2S6gQ6b!#z'9{O2O3S6h!sV'?!s6%i!t|&O7O8Q3~Q44!#xr$!#xf$!#x]$!x+$Ei2L4__p!#xc$LS6j!vv&1IQ1Of0O2S6kQ35f!#:n&1PQ1Pf!tH%!t=$S6lO2!$+@&!#xp$!s+$LS6m!$PW%!#;%,k!}B&n!sb&o!|s$9O1S6p!#<#%!sM$p+01DO3!#yK$i2M4cstr!s4$Mi2N3HB0!s3$Ni2O4dHa!s4%Oi2P4dHl!s4%P!#=J+!#<8%pO1S6q!#=61;O2S6rO2e!zL&4vQ6<O1!xj$<ES6s!s5%6!st&6>!sd%6rO2S6teQ62Q6tO1S6ueQ6ug02=LS6vQ67!#=S;fO2!#=P+wp+01gg02>XS6xQ4VQ!#SA%S6y!s4'YO2S6zQ2z!yC%!s-'64O5S6{f4f3g02?[S6|!#8P&7!#@2'!sq%}!$Eh%!#}3%Q67Q6wO2S6~!sO,Y!yQ$70Q1^g02@6S71Q1^Q71!up'~!up&8O2S72O2S73O2S74O2f2Q6|Q70Q74Q5]!t2-p!#Ct$6}!s1$S75!#Ar+PQ2U!s<&6O2S77g02@RS78Q!#4v,f0!sI$i2Q1t!z`$QS79!t$$}f2O6Q!#E>$77Q75Q!#Dg$g!s}&3O4O6!td$1Q73Q5g!s2'2Q5gf0!#c}&g02@oS7:!sa%67Q6~Q6{O4eO7g02B1S7;!vK%!sG&{!sY$C7S7<!#Ot%W!#8B%4tO2S7=!x[3gO2S7!%H`$7?!#:+$6{!#:7'3xO2S7@!#LF%!$#o$A!$61/7Af0f9!#Ea:p+01i!sl&BQ3cQ2AO1S7C!#H3-i!}%%7D!tq&E!#DR'7E!#F1+7B!}|%012I!#>I&PQ7=!{+,7?!zp$7FO2S7G!#EB2N!~/$Q7F!#E5&7H!#:^@7G!sa-CO2S7!sK07FO1S7J!#>sd7=Q7I!#;nh6Y!#?X,Q7FQ7J!#;:%!tw$!|l%!s=$!#B\-6K!#@'%7H!#BB+!wL+]!w,$D!#5e$7KO2S7!#BEG6MQ7E!sb'!v]$M!vHdDQ7D!uG'D!#B=/S7NO<f6O4Q7!#B@6j!yy&OO2S7P!yR'O!#B@$7Q!y#&R!#B@$!sG/!#B0-7SQ6UQ7PQ7R!sJ1VO2S7T!z/%6X!sH$P!#An%7P!#An'!s=$!#AnE7QQ7T!vIdOQ7O!vI'!ul$U!#An&!#A&3:O4Q7SQ!#@}:j!#8\$S7!u]$W!#@z-7W!}Q$!#@t?Q!#?f8!#?CA!#?+$yQ!$;#;DQ2ZO1S7!$Jf$7!#||%S7!s;$[O2S7\O3S7]Q6bQ!#?T'!tCG6i!#@9&pO2S7^O3S7_Q6bQ3y!#@B'!#@@@!sr$!#5Y&46Q!t]%`!#3T$f0!zI&a!|`&b!#5D+b!tB&cQ46!#@A%12E!$:&$mO1!#?R$!#?J$!#?C$!#?;$!#?327@Q7CO2Q7=!t%,=Q6qO2Q7@O2!#?0/7>!x0$6s!s0%6!sl0!#iL$7!%7_$!sv,7G!sn'!#\M1WQ4rQ7=O1Q7?O3!tV$AO4Q!#:$'XQ7EQ6^!#8B$!#9['i!$<v$7d!#9[+1qfF!#9[0ef1f=!#9[>j!sl&f!$<B%!}P$!#9F$g!u},g!#9F,f!#9F7EQ6`O2S7h!#96-7K!s<$!#3,%i!}vBh!sY$M!s@/6`O1S7j!#8{eEQ7MQ7NQ6`Q7j!~?'j!#8''!s=$!#8'35O4Q7i!#8',g!#8'/O!zI&kO2S7l!#8'Jg!sb'CO2S7m!#4`h7U!#7{/nO<f7O4Q7l!#7{/6nO2S7o!wd&6n!#7n%p!wg&q!#7n%!sG-!#7n/rQ6UQ7oQ7q!sJ1VO2S7s!#7n+oQ7o!#7n&o!#7n+oQ7o!#7nFpQ7s!#=ncnQ6n!#Qn&!ul$t!#7n;;O4Q7r!#7n;k!#IL&S7u!#7k/uO1S7v!#7nx|!#6~M!#6e%{!#6eS48Q!#6E&7cQ47!#6:2n!#6:Md!#3F$!#E[0!#6:$d!#6:16]!#6:&!s0$!#6:-d!#6:&e!#6:&!sv&7h!sn'!#6:1XQ4rQ7EO1Q6^O3Q7dQ7e!#6:-YQ7g!x@3iO2S7w!#;>$!sK$j!#6T$!#h'>!$,m26Q7XO1S7y!sm%zO1S7{O1!s$7S7|!$0?$7}!#7Q%2Hp!$&#%!s6'!v%$!$#E-S7~f2fo!#7a87}!vy$S80!}9&4tO2S81!wB+8!#bL+Q7}!#7W7g!#Iw,xO2O1S82O2S83!#7g/kQ82!#7g&84!}oA83!sY$m!s@/8!t#$5!#7gegQ7mQ7nQ82Q85!~8&!t#$!#7g$!s=$!#7g36O4Q84!#7g+!vA+]Q6oO2S86!#7\I81!#5C&!#cufnQ6nQ7t!#cm08O4Q86!#HS5l!#A0$87O2S88!xP'7!#7c$89!wc&:!#7c$!sG/!#7c-8;Q6UQ88Q8:!sJ1VO2S8<!#7c'88Q88!#7c%88!#7c'!s=$!#7cE89Q8<!v>c87Q87!xQ'7O2!#7`;<O4Q8;!#7`;l!#7`'8=!#7`-8=O1S8>!#bIEQ!#bD9!#ab+!#Hu^!s+%uQ11Q7|O2!s1&2EO2S8?O3S8@Q7^O3S8A!#8\06f!#a5D!s+$L!uW&6k!#3B0pO2S8BQ6lO2f!#`q7!#`n4o!#aO+!#[D$7}!#``$op+01H!#``&!#8xA80Q!#E,0!#8p$}!#H+2w!#H+'w!#8p1}!#8p&~!#8p&!sv&83!sn'!#8p1YQ4rQ7gO1Q7xO3Q7}Q7~O4g02DDS8C!#8u%ZQ81Q7Vp+01kQ6{Q3P!#7A$g02ESS8D!yk$:p+01d!$$>,3CQ1mp!$Zb$!s9&!sQ/c!sQ7]!sQ+5{!s/'x!s/'r!s/'f!s]-sp!$A=$!$944!$%E'8Ef3fqQ43!ur2ZQ4rQ81O1Q7VO3Q3PQ8EO4Q5u!#3F$Q4tQ7vf<!$#D187!$#D%Q!$#?'m!#42%F!s\&8>f=!#~p18F!#~p$8>!#3|%Q!#~k-nQ!#~`0n!#~`,8G!#`r%n!#~[+Q!#~V'8!$pE&n!#~V+64Q!#}]B2!#iA$S8H!t3&I!#}]78IO2S8J!#;g4!sn+!#Q/%8K!sn&L!#f~;oO2S8!$|J$2O1S8NO2S8O!#_718K!|S%8N!#<F'P!#6RAO!sa-CO2S8Q!#<Q/NO1S8R!#:5d8LQ8Q!skdKQ8K!#7b&K!#\Z/Q8NQ8R!sB'R!#=Q+NQ8R!#=Q32O4Q8P!#=Q,IO!#N:,8H!#z[&8S!#=YJI!s_'!#=Ye8HQ8H!uA'H!#zP68S!#=a422!yb&TO2S8U!y'&8T!#=a%V!x~&W!#=a%!sG-!#=a/XQ6UQ8UQ8W!sJ1VO2S8Y!#=a+!sK$!#=a%U!#=a+UQ8U!#=aFVQ8Y!vFdTQ8T!vF'T!#=a=BO4Q8X!#=a:22!#_3%8ZO2S8[!#=d/[!#8{$jQ!#tF525!w8&\!#:Y,!#t;%25p+01N!#:YI1PQ8LQ!#sl28LO2S8]!#:\/!~a$2Q6s!s0%!#:\&8O!s_%8]O2S8^eQ62Q8^O1S8_eQ8_Q6vQ8I!#3b:20!#sb,8`!#56$!#s%$Q!#r|'!{H$!sA%2UO2S8a!#r|18IQ8`O2S8b!sO,!#r|$8c!#rq%!#rw-8b!u$&JO2S8dO2S8eO2S8f!#rw&8cQ8f!#rw+8I!#rw'8a!#?L%g!t8+76O2S8hQ!#rg'79!t_$a!#rO,8hQ8g!#8[$!u;$!#rO28e!#rO+8d!#rO/Q7:!s\%8!u/$!#rJ%Q7;!ul%!vP'O4!vN$!v3,!}M%!vN%iQ8iO3S8j!sG6!}P$kQ8kO3S8l!vF&71O2S8mO2S8nO!%Gl'!s_01~O2S8oQ8oO3S8p!t$6_O2S8qQ8qO3S8rQ!su%sO2S8t!sx&!w^+!sB%uO2S8v!tK&wO!wQ%jQ8!#X?&8i!s:&lQ8m!s:'k!s:%!u'$Q5gQ5gO4S8x!vY$6|Q8tQ8w!s/$pQ8s!s['o!so&r!so-qO2Q!s^-vQ71!wX'u!wd-mQ5g!sN&S8y!t=&z!#wA%FXS8{!uu&!%@D08iQ8k!%@[48oQ8q!%@G'Q2Gg02G[S8|g02H_S8}Q6yQ!#|94!so%8|Q8}!#|b%!wU%~!#|p&_O2!sZ?!#}02!sQ6JQ8|!#Br&S90O3S91eQ91g02IcS9!uW4!xe%3!%CH,23!%CH>23!${9$!sQ+!%CH/93p+01b!s'$!#5K+3!#B;,94Q8Z!s;%6{Q90f1f0fUQ43O<Q2QQ!sg&!#D^%bQ4rQ94O1Q8ZO3O3g02JnS95!#GL%c!s'$!$SV-24!t9,O1S96!#4f23!#7_%97fUO6!%E%$!sl&!t@$cQ96Q97!xD$!s8%d!t-&8\!s|&!sy34!#5a%3Q1C!zS$Cf0O2S98!|g$Cf0!so&e!tw06!tw/!sy35!sy'O3Q4;Q1Ag02L8S99g02M@S9:g02MeS9;Q4QQ4DQ4QQ7[!$x7%7[O2O3S9<O2S9=O2Q1A!tW$Af0!t/%!#o/$9>O3i2R1bpB012RS9?!t8%!sJ&1]O2S9@!sc+Q99f0Q!sv$9>O3!s[%!sX1PQ1]!sH$O2Q9!$>E$AQ9>!%3#,!$Zi%9@O2S9A!sR&S9BQ5_!sb+6!t>'B!t7$e!tM+Q9@!tN,eQ!uz$NMS9CO6g02OSS9Dg02P;S9EQ9:Q!$mX'9<!zX%Fg02PgS9GQ9:Q4Q!s>%!t<+FQ9>Q1AeO3Q!%&&&29!$k7<!$i95p+01RO!$sg2ZO2S9H!s;2`O2S9I!$k^=28!$mj4!sc'cO2S9J!tQ<W!sY&S9K!s;,^O2S9L!sT6V!sT+M!t41dO2S9N!ueBX!sd+O!$o$'9P!sF,bO2S9Q!s_'!${6,\O2S9R!sx6T!sx+S!#<5$S9T!${<JYO2S9U!se&V!s>,_O2S9WQ4gO4S9X!$o}F28!$o}0S9Y!su,!|#$Z!tN6!$~L'9[O!$pP428O2S9!uo$!%#d1l!sP37!tG%!tm72o!#4s$1!tj-^!w~/aO2S9_!uX?2n!si3!sd,!~w$`!uR6S!t<+aO4S9bO4S9c!$qE&fQ!${?$eQ2{f2!$x&&Q!%0Z8!%0W76!s%<7Z!#i/,9d!s3,!s9'e!s95fQ!%00$9f!#5`$gg02R1S9hQ9E!%/h+4EO1S9i!%/h+!sq$!%03,]!sA-d!sA&9<O4S9j!%/e$!vF&!z`5!y|/!yQ'Q9>O2S9kQ!y4%S9lQ9]Q!vc%S9m!vf%!zB&!$qJ4XO1S9nO1S9!&\#'O2S9!w=6O7Q40Q!$~Y'9gO2S9q!#R;$4yQ!$~T$4pO2Q9qO3dQ!$~D&Q4~Q9g!$~?-!$~#4!uo$O4O2S9r!sx%52Q54!s^%9rO3dg02R]S9sQ!&5M$!$vq$!vH+!s+;9aQ9`!zI%9_!zt9!}N%9!#5m2S9tQ!#4U'9OQ9WQ9K!#4x0eO2S9u!t>1V!#4]&Q!#6H+bQ9Z!wc+vO4S9w!#4$A!#7~%S9xQ9I!#3f%y!#3fG9!#3f2z!sK%!#>w${Q!#74-!~v,9!#;u$|!t-1!y^$!t:8!#33$4!#33/}O4Q!#79+!s\8n!s\3Q9RQ9SO4S9~O!$|r'gQ!z<%fQ2{f3!%I+,!#]P$Q!#<A$f0O5!#<?-!{O'9!#37XD!s84!sJ43!&3O,S:0!~|4:1!s952!#37%:2O2O3S:3Q!#32-!%;l-!sd$!#3&,!%<R,!t:$!sA&4QQ3x!#Bn%!%H=%:4O4S:5!#3@;9!x6/!xH'!yP58!sv%2S:6O2Q9^!|A%9b!w_,!#3L4DQ!#3</:7!#3<C:3O2S:8!#3<19pO2Q:8!#3<2:3!#3<@!uk$O4O2S:9!#3<-!s^$:9O3dQ!#37:!}95!|o/9zQ9k!|:&S::Q!|$6{Q!{X'!zz1!uz%!zz=DQ9EQ9\!#Dt+:4O3O3S:;Q:6Q!$zB$:;!#FW3\O2!wf&Q:6Q9GQ9\Q4Q!sc$Q5_!x--6O!#gU$!#FW$:Q!#I@-!#9o$!s/$!yP%<O2S:!#I@19@!#HS&S:>!sq'!#H}2!s[$!sP,!#H}5:!#H}$:>!#H}&@!#H}-9A!sG&S:?!#Hr%:!#Hr-:?!t+$!#Hr0!tC+e!uO$CO6!vm'!#Hc,:!#Hc$:@Q!#H^'!s9$6S:!u8':@!uG%eO3S:B!#3K+:!y26!xk8!#6u7x!#6u%!y,1S:C!y0?!#4H2!%j@$O1S:D!#3@&D!wq%EQ!#?L12bO1S:F!#3,%:F!#?G7!xV$Q:<O4S:G!#3$/!{a0!#;10!#?<%@O2S:H!#;<&9uQ9v!%8;$!uI,!#?<5DQ9nO1S:I!#5[+JO2S:K!{}7!~y1EO2S:LO2S:M!~|0:7O2Q:L!~|4E!~|'S:N!#3#9G!#3#'O!#3#/EO1Q:O!sa$PQ!#?;SSQ9R!#:^%!#;7'!#<{6:!%PW&:Q!#?>+:RQ!#>s'9VQ9{Q9O!#?>0fO2S:S!tA1x!#?>+!#MR'bQ9L!#4S'T!%<wC!#A?%S:UQ9_!%<wK2:!%SD&:!#O9&Q9k!#AB/!#?-+:O2S:WO!%<z4!s|7xO2S:XO!#KXA5!#9P$Y!v_+Q!#QY9!#?K/!s\&Z!u$+!#B_&O4S:[!z}%hQ!zS%gQ2{f4!#7R5:@Q9@!#?N$!#550:J!&%+%Q!#XP3!#;b-!{j/\O2S:]!#6-+0Q1AQ:]O2!%>o%:KQ5DO3S:^g02SgS:_!t4+!#5j'^Q:]!#VH2;!xZ6!yx2:H!yx&S:`Q:SQ!yA'!u~A!#Aj3D!#A[,!#Mr4!$8O1!#A|37zO1!s$AS:a!s95b!#5\&b!#5\$cg02U2S:d!%Vn,7O1!#Ab,a!#A},5!tZ$QO1S:eO1S:!&~g-!#D'1DQ4H!tb7gQ4LQ:fQ:g!tO%hO2S:i!#6H5:`!zE&:]O2S:j!w,0S:k!w0%!y;51!#Eh@6Q4E!tX%l!tm5!tu,mO2S:n!{47S:o!#6d0cO2S:p!#B_1:KO2Q:p!#6a3c!#B_Ai!#6^'q!#6^/cO1Q:q!#Nu$U^S:r!#6Z8!vS,^O2!zW6!|&,7Q:f!s2$h!#=u$s!}p9!t5,!w8'!sPB:oO2!#8OT[Q9Z!#3_%J!#458!#5<$;!#8O't!#4n+!#8%'9x!}R$V!}R%uQ9!#7e0:U!#8B+!#Pt'b!#Q?+S:v!#8BD!#:F,!#8?J;!#8?'w!#8?-O!#8?6;O2S:x!#8?F;!#8?%y!#8?B6!#7a$z!#8?,N!u'?!#8?$!s\&!%Zx&!#;`+O4S:|!yf%i!x{&hQ2{f5!#8?6^Q:]f0O5g02VjS:}Q!y&;:uQ:jQ!wG'!t/+!$J+$!t-:JQ:sQ:ng02X4S:~Q:JQ:mQ:fQ:!%E{$1Q!}}$;0O5O4!tR$Y=S;1Q1xg02ZBS;2Q:]Q:Wp!#Mz$vp+01!&F'$yp+01YQ:VQ3IQ:ZQ:Q!%i-%:Yp+01X!tc$!{m%:XQ1]Q7[f4OF!w]%:og02[XS;3!sC+!t65dp!#o{&b!tE'p+01^p+01]p+01\p+01[p+01Z!t^I!t,$Vp+01Up+01Tp!tr+f4fSQ!$?SW!$?1F!$y-'UO2O3Q6bg02\nQ!${:+WO2Q1@O3S;4!${7&;5!$@S+!$@uBg02]QS;6!toV!tN%]O2S;7!$aF/!s^Byg02^5S;8Q!u%+O7O8!$A/B!t<$I!$ah%UO!$6b%;!$3M$Of1O2S;:!$1N-f!#Q9$S;;O2Q1`Q;;!$0w%!&c@1!$Ru&2;p+01S!xM$!$,R&!xD3g02^\S;<!uS&!xN&!v]W!vR%7\!$U`H\Q!vM1!vI;!uv,7[!ul%7[!ul&f!$|S$F!zjY!yj-!txA]Q6b!tx-!xCF;!$=0+f1!wy&=!#wB$;!%;$$!wq;O2!wl9Q!wgm;7!wgH;7!wgT!|H%?Q!&]w$!{3%@!wm,S;AfAfIOYQ10Q!#6J%xp!#QK$vp+01b!#6J+ZQ:wQ3IQ:{Q:t!#4j&zp+01Yp+01ip!#?A$y!#6J%5f0OGg02_:S;BQ1A!s%LC!sSR!$/x$0f@!&0l$Q:]!#<y+K!$7Q$6Q2v!&o>$p!$,L$!&0>/2K!x~&CO2f;!&o-&f6f5!up&j!sT3!&0l62FO1O2!sP3!&0l9!sS%!vU$f4f3f2f1OOp+029g02`DS;DQ:]O1S;Ep+028Q2{f0!#<&,3Q1^Q2Q!$+`2;CQ1PQ;C!$#{$4Q2hO3fEf0!sV&jQ1x!s5-KQ1xf0O2S;F!$Il$f0Q;C!$JX'g02aJS;GQ7[O1S;HQ!&{//[!ye$uO2S;IO2S;JQ;HO3!$mT/;KO4!#[E$O2S;L!}A$?i2S2t6!s2$Si2T2t5!s2$Ti2U2t!&=_$Ui2V2t!#O{$Vi2W2a7!s2$Wi2X2a!sb%Xi2Y2a!sb%Yi2Z2a!sb%Zi2[2a!sb%[i2\3a2'!s3$\i2]3a1!s3%]i2^2t!#?g$^i2_2t!%4V$_i2`2t!$?i$`!&7]'2=f1!&53$!zUO;L!zX,A!zX6L!zX%7Q2v!&vr$p!$1V$!zX1L!zX&MO2f<!zZ/!zX&k!sT3!zX8G!zX4L!zX=G!zX'jf5!zZ%!zX%:Q!zK%9Q2{f1!zKFM!zK$M!zK0Ff1!zK/!s5,!zK$1O2S;N!zK&!sh$!yZ,!wU,NfB!&SG'0fC!vz6N!vz%9Q2v!&zr$p+025!vz3N!#b}%!&{7&!v{%!vw&m!sQ3!vw8I!vw4N!vw=I!vw'l!#3c$f4!vw%<!vw&;!#j=2!vw:!t7%O!y0&O!w+$O!w+0If4!w+/!s5,!w+$4O2S;P!w+&4Q;O!w+/!t@>P!t@&Q!t@$Q!t@0Jf5!t@/!s5,!t@$5O2S;R!t@&5Q;Q!t@+!xD,RfF!xD$!tL;R!tL&S!tL$S!tL0Lf7!tL/Mf8!tL/8O2S;T!tL&!%i@%2S!su$!tV,!sc+Nf9!sc/9O2S;U!sc&9!sc&T!sc/!u9,VfJ!u9%!so$Pf;!so/<O2S;V!so&<!so&W!so0!sR+=O2S;W!sR&=!sR&X!sR,!tA,ZfN!tA%!s^$?O2S;X!s^&!zP'[!s^-4!#Nu&!|?2\O2S;Yp+02GQ2v!&v0$p+02C!|B3\!|B'!&|\'fGfF!|B%2;!sQ3!|B8W!|B4\!|B=W!|B&2:!'-Y%B!|B%J!|B&IQ2{fA!#jZ,10!v;,^f0O3i2a3ms!#8F$a!$[@$!$f6}!%HMB!%HB%y!%GnK!s+$!$e_/!%GY';=O!$eTB!u|$!|G&Z!#Fk%[Q3PO2S;\!sC$p+027!#KN'62!%'g12!&Ab$S;!#Ia%!$Qr,;]O2O2O1S;^eQ;^g02ajS;_Q1x!#8X3ZQ;[!}b&S;`fXfC!tg%2Gg02c5S;aQ!%Ez'!t=%b!$Gb;64O5Q2JQ;a!#?K$cf;f7!$NS/;ZQ;ZO3S;dQ!$Lk-!$QQ';\!u8'ZO2O2S;eO2S;fO2S;gO2S;hO2!$K[%;dQ;!#W,&;Z!$Lp';g!$Ko+;f!s2-e!$Pa05gO4g02d8S;i!ug%;`Q;cO3eO9g02e;S;jQ1x!v-,;cO5g02f@S;k!vf6!wX%_!vA&lQ1PQ;l!xD&m!v~+nfYfD!sR+1{O2S;oQ!%iu2!|l$!%|_3;!'BD+!%mai2!&#XC2!&#XC2!&#X@2!&#X>2!&#X>!sC;!%ma&2Z!%maK!sq:!xF$!$JQ$!%mpH;pfmf<f8!#4OA!#Py9!$sT\!%UA+SO2O3S;q!#YcM!%=F%h!#5+'g02gQ!sW7O5S;r!%,9F1^!$ql,a!%[C$;sQ46!#4-$7`Q7aO2!}`$!%,L/2`!%,L&!si0;oQ5wO2Q;l!sf%;mQ;oO2S;t!si&e!sU3!$s-$;pO1O1S;u!sb'!sW,g02h5S;vQ;nQ;oQ;uO3eO:!#<k%D!s9$pO4Q!~$>`!~$&w!tA$w!~$&x!~$+yfZfE!sR+1~O2S;z!yw&!%<]$}!#N/0{fff=f9!yR~!yR3|!y<T!%3/-!xyR48!xn/!%37$!xn4a!xn9z!%3#$;w!xn&xQ;zO2S;|!xn9z!xn'{!xn%}!sb'!sW-;vQ;yQ;zQ;}!xi/E!s9${!xiAa!xi&~!t<$~!xi%<0!xi'<1f[fFQ!%1h02QO!%1h,!#3e'_!#3}$!%1r,<2fff>f:!#@vf!yCn!%#n$!yC,6f!xq&!#A:R!wp+8BQ;=!%#k$!xv'!#AB@b!#G2$7[!%#h+2bp+02;!#A9'!t',0Q;~!yD%<0!sT$S<3!yD8!%#<'<!$]C$<4O2!sb%!sW-;vQ<1Q7}Q<4!yD/!xS$<2O4g02iAQ1xf\fG!ty%;c!%#-'!$~V-2[O!$~V42U!%#%62Z!sQ7T!%#%+!#:D,Y!#:\9X!s>:W!s>:V!tA2sp+02S!%#e?<5f3ffQ43!v4+GQ3PQ<5!v4$jTS<6!|T9c!$d5-c!$d5?c!$d5-c!$d51<7p+02Rf]fHf_g02k^S<8!sn;!}o$<9Q1PQ<9!#Q=-S<:Q<7f]fH!#4d$g02liS<;Q!#ec%!sf$!&#D$S<<f0O2Q1`f0!s?,YO2S<=!#?T%1^Q!sa41~O2S<>!sa6_O2S<?!sa62a!sT,2g!sG&71O2S<@O2O2Q69Q1!+0A$hQ1;!x0&S<AQ!+,f$ZQ11Q3cQ<AO1S<BQ1JQ:lO1S<CO3S<DQ6A!%r-&ZQ1gO!sR$!s[$O1!s?$gg02mB!sn+f!~y$!%&#$!t+%gf1f0O3g02m_!%|E%!#`M$!%~E&<EQ<AQ<B!#HV%<BO2Q1sQ<C!s7'CO2S<FO<p+026O4Q<D!uK6XO2S<GQ1m!uK0GO1S<HQ5PO3S<I!uC@<EQ<GQ<!$}L&<HO2Q1mQ5P!s7&5PO2S<J!tU%8O4Q<I!tU6ZO2S<K!tU3KO1S<L!tU&M!tUDKQ<L!tU'L!tU+!tJ':O4Q<M!${Q'p!~:%S<N!${<-<NO1O2!sK0[O2S<O!sK0O!sK4]O2S<P!sK0PO!%o;$nBS<Qp+02kQ1\!#66$1]!s6$!s3'!&kx$<R!s4'[p+02m!&nh$!#v,/Q<Q!#h,'<SQ;?!sX'u!sq+;IO2S<T!s\/S<Ug02o3S<!+:$$!xa$W!#o`&WO2S<X!so'XO2Q;@!sd1Y!sC'!sQ$ZQ71g02o[S<[!su%f1!zX$000i2b2Ha!z^$bS<\Q!sS$!sd'!#sP0bS<]Q!t_&dO2S<^Q!tT,d!}P$!s1$e!ux1S<_!s|&!tL&d!tL,!tF'`!tF1e!tF3ag030?S<b!vj,c!~w$!$y6$uQ1]O3S<dO!&p|']Q1PQ3:Q1ug030`S<e!sa,fO2!w;$!'_Q&S<gg031=S<h!sK,i!uE'!wo$^Q<TQ1`Q;I!'X\%!s`'jg031dS<k!s`,l!s`$!tb$!${O$!s4$;!%1+%;I!$HD$!sh+mg032KS<n!sh,oQ<d!u?&<f!uR$!sS'pg0331S<q!sS,r!sS,!t&%!sS+sQ5gg033WS<t!sV,ueS<vQ<uQ<bp+03!&t'$!vk-\!vk&wO1S<x!s<%p+038!vp'\Q<e!s7&!{U$!{d%!s5+!tN'Q<h!s=,!vk'!|D$yQ!#wz+!sa$9!s?&z!sO%<z!|W0Q<k!sK,!so$!tq$2S<{!v}'\!so&:!so&|!w2%<|!w20Q<n!sK,Q<w!w%'!uD$;!t,&!v^+Q<q!s>-!sT+!t7%<!s<$!s0$!sV+5gQ<t!sC,S<}eQ<}p-0!%~n&!#F>3g034cQ11Q!&}T$2O2f!#|y'O4S<~!$#KC!#FQ9!&&384O6S=0!s[:g035AS=1!t6O!#Mg@{Q6bQ!&~q%!+IF%2S=2!#MwG=2Q;8!$1I22_O2O3!#bN+6!u_;5O6S=3O7O7!#IsB!ufoyQ6bQ!uVP7]!uC/!#J^Fi2c4__x!#x>$c!#Jl$i2d4__p!s:%d!z-01^f!%0Z'IQ47f1!|P$f1!$24$!vo$2O2g035eS=!'2-%f3!~4%!s]';=f!s6$`f2Q;!'JQ$!sQ'!#Kq8c!#Kw$!s+$df0!#CK2J!ss%J!#CK0!#DQ13>Q2UO2!sS,!s<+Y!u&%O1fJ!s8$fIO5!#L_+!sl2=!#Fb$=5fI!so%IQ1PQ=5!#Fk$!tL,ei2e3H1!#Sv$ei2f3H1!$,-$fi2g2H9!s2$gi2h2H8!s2$hi2i2H7!s2$ii2j2H6!s2$ji2k2H!t`%ki2l2H!x;%li2m2H!#NY$mi2n2H!$0Z$ni2o2H!tG%oi2p2H!tF%pi2q7__sat3!sg%qi2r!s7&!t+%ri2s!s7&!tI%si2t!s7&!tf%ti2u!s7&!u'%ui2v!s7&!uH%vi2w5cstr!tO%wi2x!s5$!tR%x!s+$Mi2y2L!s8%y!s+1!#=Z'HQ11g036BS=!#LO3<<Q<=!#L;4<>Q<?!#L#'f0O2Q=!#M39e!x4&7!x'$7!#v//!z?1Heg037HS=8Q<:Q<7O2ef@O6O6Q2QQ!#M2&HO3g038MS=9!#pm%Sf^fIf_f=!%0g,2SfI!sO$9WS=:Q14f0O1Q14f1!#K^$1ZQ14f2O1!#Il$!#8m%5:f3!|=$!s/$1O2O3S=;!|<&!sI+2!}?$!s/$0O2!sc&4f3O1!sA$!#=X&=<Q=!#=-$4f4O1!t$$!sB&g03:5f2!tJ%f0n20010!s#$12!s-%0i2z2b!~t%zi2{2b!$+H${!s+$IS==Q!uM4=<!vd$z!s+${!s+$IS=>f0Q1@Q:]Q;!&G2&:\O!%K;&!$hO$!$WQ$!s1$;EO2O3dO4i2|1H!yA$!%B6$A!si%!vs$:YS=?!s9&1!'PC+2h!#wy5gO2S=!s0$RQ2v!'a$$p+02N!#wy2g!y>&AO2!'od-fQ!#w|%F!sT3!$L6$=B!#x#2b!#:J$C!sV3!$Nk$=D!#x,5!sY&Ep+02E!'py&OOS=Fp+02U!#``$TQ2{fL!$%N-!wS$Rg03;5fK!t7&f!#R|$=Gp!+&I$3<KS=H!#VN%KQ=GQ!'F#3!sP$!#dp/=I!sF,2A!$4`&OQ2A!$4J1=J!'F6/fL!ue+!tT%K!t63E!se1L!+1O'L!}U$K!#\0%=L!#oQ$Q=JO4!#Ba'!t5+!u>$=IO4S=M!s9+1P!uT$!sf%I!sf-S=NO2!t5+=K!ux&=LQ!u5%!t+&3g!t%-Q=JO5Q6|Q=MQ=Nf5Q45Q!';_%2g!#e1+Z!#3n+f!#_:$!tT%!';B$Q=?Q11Q=!%OF$!tN$Mf0!tb$!x%$Gf;!ul&4:O2f0O!#71$|Q=Ne!#v:%!+68$KQ=Gg03<fg03>5S=Og03?DS=PQ1;Q1p!x/%3O1Q!s@%cS=Q!s@3!x2,3O3S=R!w~$!$`x'hQ!z%&Q:]!z&5Q!'8n;!$\?1!$`R-!$\c4!s%':eO1S=SO1O1S=T!$\X,=UO!$\k2=V!s95!$z\$GQ=W!#5x$Xg03@AS=YQ4OQ42!${F5!sl$!sR$Z!${I5!tE$!${I+1JQ=TO1S=!%?A&=!%?A$=\O5S=]!$oO;!$Xr74VQ1AfMO!%3y-fSO2S=^!s8/XO2S=!%+r3=D!$WN+!s8$p+02R!$X_2!%4^+2F!sV&S=!$^:%fWO2S=a!sQ6E!sQ+b!$\#$j!u7?!'5E'=c!$[~'!s@%ZO2S=d!sV'!%;3%fUO2S=e!sl3O!sl+fO!''dG!s\$!%?D&S=g!u5,NO2S=h!$\f@=B!w=1VO2S=!'6n3P!t,+!'6n-=@!$\f@!#|`$!#7^%k!$\c4=E!x%2fYO2S=l!tx:C!tx1TO2S=!'0L2fN!tx+n!$&:&S=o!}m%!#9b%J!}O63WO1S=pO1S=qO1S=!+jQ+2S=s!#9P6S=t!$fU/=!z]$uO!$fU1]O2Q=u!$fU2=X!$fU@!|P$O4O2S=vO!$fU,!s^$=vO3dg03@mS=w!'5H,fL!$f,%=@!$||+=\O3O3S=xQ1pQ1<g03B>Q1@g03Bg!s-%CEf0O1O4i2}2bspB012}S=yQ=kQ!$_c$!'56,Q5>g03DES=z!~v$AQ=Zf0!z]=!s+$=nQ=m!x$%!xJ,!$c~6h!%FX;2S!~/>G!xa+{Q=_Q=`!}b7=g!}J2[!sx,bQ=iQ!{@%O4S=|!}$B!#4D/p+02OO2S=}!$f^Lh!'5p1=aQ=!%>'$=~!sU/!sR$O2S>0O2S>1!t#1l!t#9!%%;&!tM8!#B#$cO!%8D,>2O4Q!#4J+!s\8n!s\3Q=eQ=fO4S>3!|s&5p+02V!$mE&]Q!'6/%2U!'6/$M!#@/$01!'6&'=tO2S>4g03E5S>5!#AN1{O2S>6!#s8+=E!#sF7!%u7-!$3Jjb!~T%!$1|56!sHD3!sH==kO1S>7!sY40!sV'!sv71!sC>!$3>'b!$3>@=!'9b72fO2O1S>8!$32IQ26Q=kQ=xf!&$|$!&yq/>!$&<$5[Q=x!x2+=[O2S>9Q1PQ>6Q3cQ!$m8$!%5w%=!#Jv+!#LC%=@O2S>:!#?/$!$C:&>9O2Q5^Q=@Q4QQ=\!%6&'!t-%O6Q5`!s5'Q1{Q2!&jy&!tL%;O5O5O:Q5aQ>4O1O;!#CS/!#8d%!#8,6!#CS<!$|d7!%L3@}O1O1S>!+cB,S>!+c+%S>!+bz=S>?!#CK%>!&dA$>@Q4NQ!'Tt7!sw$!sJ$A!#Ca5!tJ$!sD$B!#CF&~!%9?&!'`Y$>CO4S>D!#C>%!#;w:DQ!#;_/>E!vX'Q4qfL!%]Z%!#Kf$1k!sI%FO1Q4v!{e$O3S>G!#</,>H!#<//>!xo$I!#</1=sO2Q>I!#</2>@!#</@!uA$O4O2S>J!#</-!s^$>JO3dQ!'JL/!#<&7>CO3O3S>KQ1pQ59!s+$!zj%k!zb$>GQ1C!#;h4!#9h&!#9>,=~Q!#7f@!#Aa$c!vR%LO2Q!#7>&!#6`&p!#6^,=s!#6^20!#6^3>HO2S>MQ5F!#O8'!#3G1=OQ!#M2-EO!%UN$1S>N!sQ7Q!sQ6!sN,9@O1S>O!s7&!s/G2H!s[&!$-5&!s/,O!s/X!snG!t:j3CQ2@g03FFS>QQ2NQ2RQ2SQ11O2g03GQQ1qO3S>RO1!$/e'!tI53CQ23Q=R!$-m8S>SO3S>T!#7,0S>U!s73VO3S>WO3S>XO3S>YO3S>Z!sE,[!s,%\Q1kQ>NQ>KQ=kf0!#7j5N!#7j$ZQ5[!sL$KQ>F!#7S%>K!#7S+>:!#39$!#7H&=K!#7H->C!#7H,!sN$!#7H+1~!s%$k!#7H%!sD$5O5O<Q5aQ>MO1O;Q5b!zl+>\f0!'AD-!t7$1I!#XP/>!'7^%!$rn%Q5cQ1xfM!%jk/h!#Y\$>]!#4D+O1S>^Q5GQ>LO1S>_f=Q5gQ5h!sc%>]!wg&!|8;F!|8,`!sQ7Q!sQ6Q!wO'a!wO$`Q5kQ>_O1f1!wQ6`O2S>b!#a6%!'70+!sb$O2Q>b!'70/>`!t1$!'=\-fMQ>^Q5n!t1$O3O2Q5oQ1xfN!v2&!&YF%>c!u`BG!u`,d!u`BG!u`4e!u`$d!sX,!#5:$d!sx'ff2!ur6dO2S>g!ur5e!ur&g!ur1!st$!'9|0fN!xn&>c!xa/!v,$fO1O3Q>cQ5t!sy%Q>fO3!&8u$!v9%!&[k%>h!yy$BO1S>i!sm'Q!&%$6!uM&!%aW$!zL$!'9{5!su%!tY&!&9b+2k!t<&jQ!t4If!t4/S>k!':&3>j!t7,Q>kO!&:=42l!sQ$~!#=;-lO!&:M+2l!tb&m!sH/n!&$x%l!s`/!&:Z/>nQ>m!&:PKo!t3&o!t3/p!&:U7>pO2S>qO!&:U<n!ss&r!ss/s!vf?i!sJ%t!vi,uO2S>v!&:_1>r!$,:$>u!vg&S>w!&3P@>v!sa-!sC-]O1S>xO2S>y!s>/>uO1S>z!&7Kd>sQ>y!skdrQ>r!#7E%>rO2!zP+>x!'/rQ1kQ1]Q6MO<S>{OBQ>uQ>z!t$'z!#o@'!s=$!&;U7>w!&;U+>pO2!|Y-o!$,I%S>|!&;UI>p!s_&>x!w0foQ>o!uA'o!vC1>{!&;Z'>|!&;Z43!+#6%>}O2S>~!y~&>}Q>iO2S?0!yy%?1O2Q1^Q!sG/!#]J-3RO1S?!,1F%S?3!#;E'S?4Q6UQ>~Q?1!sd1!u:,?3O1S?5O2S?6!&<+'>~Q>~!&<+%>~!wd$!s1%Q>~!&<+E?0Q?6!vud}Q>}!vu'}O2S?7Q>iQ?5!'7+RBQ?3!sn&?3O2O<S?8!'7%6?4!&<p7!#3#%lO1O2S?9!w&%:O2S?;!$?p-?;O1S?<!&S^~!$lNJ!$19${Q;7O3S?=!$l\QS?>!$l_71!%4'%!zo$??!$7v$?@O!'5=8?A!&?u33!&2'$S?B!#6B$!&?u-33p+02LO!&?uK>s!&?u3>sO2S?C!&?u/>!+aw$6s!s0%!&?u&>v!s_%?CO2S?DeQ62Q?DO1S?EeQ?EQ6vQ>p!#8}>j!#<e/?F!#:`$6xQ!&6\'!#g{1!+5n+O1S?GO2S?H!$mt7S?I!&@g0>pQ>oO!&@Z0>pQ?FO2S?J!#<+'?GO2O3S?KQ!&@Z4?J!ue%>qO2S?LO2S?MO2S?N!&@Z&?KQ?N!&@Z+>p!&@Z'>o!&@Z$?O!#=>+PQ1~!s<&PO2S?Q!&@e/!t~$!&@e,?QQ?O!#>k%o!s`&!&@e-?M!$o&+?L!&@e6o!uf$JQ?I!&@e'!uw$!uo&I!&ii&fU!#55%!#>3+?R!x'6!sA&SO1S?TO1S?U!#71$?I!#7<+{O2S?!'iS2!#d]%!#Dn&!sC1p+02mO!#b]tk!y}'!sH46!sHD3!sH:?!'l[2!#bU%!uP9!#bU%!sC:!#bU'k!$nmL!v`=oO2S?W!$npL?Xf0f@!&}{=3!&XY%?Y!$kJ$!s>/~O2S?Z!yE/[!#Cs'?[!#ER+?!%G9%!#ED0?R!#3$+?U!~g%\O2S?]!#Dc2}!#5G$?\!#Dc&?^!#</A]!sa,>xO2S?_!#=J/\O1S?`!#@Id?RQ?_!#=?h?7!#A-2Q?\Q?`!#<h&`!#Cj'!s=$!'8Z7?^!#Cj+!wQ+!v%$?Z!#9f%aO2S?b!#CmI?[!sb&!vb%c!vMdZQ?Z!uG'Z!#Cp4S?d!&q-%?b!#Cs5!&L~%?eO2S?f!y\'e!#Cs%g!y1&h!#Cs$!sG/!#CY/iQ6UQ?fQ?h!sJ15O2S?j!#CI'?fQ?f!#CI%?f!#CI'!s=$!#CIFgQ?j!vNdeQ?e!vN'!ul$k!#CI%!#B`4:O4Q?i!#B`>n!#<b+S?l!#BZ/lO1S?mO!'#tv!$z%$!#A|'!$zlF?=Q7^O3!$z41!'$#J;sQ1PQ47!{W&n!#4@+n!&n;%aO!'$:035!'$:L?V!#5]$?R!s~,R!#B%$?VO!&nH0?S!#As&!s0$6!sl0!#_V$?X!#_V%!sv'?]!sn'!#Yw-UQ4rQ?RO1Q?UO3Q?VQ?X!#=L'VQ?[Q?:!#7:$?I!$s~2a!#8v'2HQ?WO!$st0?of1f?!#8N5!&~]$?e!#8+-p!uj,p!&~bB?[Q?<O2S?q!#7t-?a!s<$!}a&r!|RBq!sY$!#Kb/?<O1S?s!#7ae[Q?cQ?dQ?<Q?!&WZ&?s!#6d+<Q?s!'7;7?r!#6d,!#SP/?e!#SP&?t!#6aJp!s_&!#SPf!#36$?k!#SH57O4Q?t!#6S/?BO2S?u!w`'B!#6F%!#ZQ$S?w!#6F%!sG-!#6F/xQ6UQ?uQ?w!sJ15O2S?y!#6F+uQ?u!#6F&u!#6F+uQ?u!#6FFvQ?!#Y}c?BQ?!$n@&?BO2!#6C;;O4Q?x!#6C>o!#6C-z!#6C/zO1S?{!&~W~!&~W@!$}8$!#6h+!&~$\8BQ?@!&}uK36Q1~O2!#QK,!$}3%36p+02OO!&}uK!#Dm0!&}u8?9!#6S'9!&}u9?o!#6S&!sv&?q!&}u5fVQ4rQ?[O1Q?:!&}r$?oO4Q8CQ1xfWQ?p!xm6m!xm'S?|!#?y$?I!$}~8k!#Ho,!$}S'e!$}~7j!sQ7d!$}~7i!#Im0>0!s4/=@!s4+>8!sv-sp+02c!$}[??}f2f?!&~B0fW!v?$pO1Q?|!&~?$?}!#lH$?B!#j}-?mf;!#ke1?B!#9-+!#ke,34!#CI%~!sf0{!'#+-!yo$?!#jl,Q?{O!#k<435Q!#k+/35!t%%@0!#:P,@1!#S?$!sC$!s>+!#k+/@1Q@0!#k+J38!t3&2!t3/3!#k+7@3O2S@4!#k+<37!ss&5!ss/6Q!#Y,<32!sJ%7!#Y0'@8O2S@9!#MG1@5!}C%@8!#<Y&@:!#6e@@9!sa,>xO2S@;!sK/@8O1S@<!#:@d@6Q@;!skd5Q@!'<t&@5!#Je4Q@8Q@<!sG'<!#=i'!s=$!#j;7@:!#=i+@3!#=i-@2!#=i&@=!#=iI@3!s_&!#=if@2Q@2!uA'2!#j;;@=!#MF59!yv&>O2S@!$|t$PQ@>!#=~$@@!y0&A!#=~$!sG/!#=~-@BQ6UQ@?Q@A!sJ15O2S@C!#=~'@?Q@?!#=~%@?!#=~'!s=$!#=~E@@Q@C!vKd>Q@>!vK'!ul$D!#>%;AO4Q@B!#>%=35!#8:'@EO2S@F!#>+-@!%l^$?>Q!#f$6<!w@&G!#f$5<p+02U!#f$L@6!#f$3@6O2S@H!#;^/!~s$2Q6s!s0%!#;^&@9!s_%@HO2S@IeQ62Q@IO1S@JeQ@JQ6vQ@3!#3y>3O!#f$-@K!#5\$!#e;2@3Q@2!#e;1@3Q@KO2S@L!#6;'!#e;%@M!#e;5@L!tx&4O2S@NO2S@OO2S@P!#e;&@MQ@P!#e;+@3!#e;'@!w%%S@Q!t8,PO2S@R!#e0/!ts$!#e0,@RQ@Q!#8o%8!#e05@O!#e0+@N!#e0538!sz$L!#e0-!ul$!vC'!&~o639!%8S$@SQ@SO3S@T!sG6!}P$UQ@UO3S@V!&}Q$@!'1Q%!sT+!{U$O3S@X!sh6_O2S@YQ@YO3S@Z!sh&[O2S@\Q!&~6&@TQ@W!|>'S!s:&V!&}E+@U!&}E/!s`$!s/$XQ@[Q@D!s2$Z!sV-Y!sV,!&}E$Q8{!t^&!$oK0@SQ@U!$p/4@>Q@Y!$p/'Q90O3S@]eQ@]Q!&{S93:!%>D,3:!%>D>3!$6#$S@^!sT,!%>G/@_p+02if_!yj$^!#=+-`Q@E!sY%?I!&{N&F!&{N'!s_&Q4qf_Q4rQ@`O1Q@E!u:%!&{F%2jf`!$5]-3;!#G\$!#A]+1S@a!}766!#45+bfF!$qd-jQ4qf`Q@aQ@b!t:$4qfa!t2&@G!t$/!s}67!~6+3Q1CQ!&{G/fb!tx0=!tx4!sv68!sv,!&Gs,3?!$Tf<!$R>5fd!$\@0jO2S@c!s8/oO2S@d!$Tz=3>!$WZ<i!$WZ=]!$T-&@!+pU%fnO2S@f!sQ6\!sQ+gO!$bcDh!sT+h!$X?1qO2S@!$`h'!$bc&lO2S@j!sl3f!sl+k!#40$S@l!$bfGi!s_+m!u8,eO2S@n!$XnK3>!+g`2!t%$mO2S@o!t?3g!t?+p!tv%q!sw/!st$O2S@rO2S@s!tI1!$HP539!}7%t!$Y8?!sL'u!tJ+v!tt+pO2S@w!uZ?2n!si-!+{'0fkO2S@y!uZ3e!t6+zO4S@{!$J0+lQ!$NB$k!%{n/!$nIk2eO1S@|O!#{R+@}!s3,!s9'~!s94A0!$Qo%A0O2O3SA1Q!$n7=!sg$!sM$2!$R85!t@$!$n7/@|O1SA3!$Qw%A3!sb%4O5SA!&jb0!zr/@qQ!xnA30!w],A6O2Q!xC$@wQ!w6'SA7!w9%!zi&!&^r0=qO1SA!-:Z+2SA9!w`5O7SA:Q!$RT-A!sQ$;O!$RT0>EO2QA;!$RT2A1!$RT@A!&jm'A!#KN%!$RT$!s^$A<O3dQ!$gX01!$P`%@r!$RT+A!&iE$A=Q1pQ=yQA6Q!$g-6Q!$g%'A2!$g%C@zQ@y!{O%!|',!~Y7?!#6M<j!#6M=^!|0'A>Q@dQ@e!#6$6@m!#5h1r!sx,bQ@oQ!#3I$O4SA?!#5CA!#8t/p!$_5$SA@!#59L?!#591@fQ@h!tJ%A!#4o2?O2SABO2SAC!t#1!#4o6:!z:%D!#4o@!sL$!vR+EO4Q!#8h+!s\8n!s\3Q@jQ@kO4SAFO!$g%,m!yg&>E!$WI'l!$WI$2!$WI3A:O2SAGQ!$f|$!#Am&>!#~?$A!+u\,@u!$#c63;O!$'Es!~^$1O!$'E=!sH>3!sH=@tO1SA!+vx,A6O1SA!+vn2!$'A$!#43$!$'A<39!$'A@@x!vM8=O2O1SAK!$fpK7QA6QA=f=Q4!$Ne2AJ!#_O$[QA=!w~+A3O2SALQ1PQAHQ3cQ2!#P3$!$VC$A=!{g+!$_+%@rO2SAM!#7h$!$VN&AL!$VN$@rQ4QQA!&ut'!t-&!$VN&!s5$Q1{Q2!'j\&!sD$!$fm'AG!$fm/3?Q!#7d&!#7=6!$fmK!s8$!$f2?AN!#;A&N!#:6$O!$f2%>AQ!$eT'?G!#:[%!#QX%APO4SAQ!#:[%!#9^:DQ!#9V0R!u?'Q4qf1!#Gj/>!#KB$AS!'v;$AT!$e\$A6O1O3SAU!#:--V!#:-0OO2SAW!#:-1A9O2QAW!#:-3O!#:-AQ!#:-'X!#:-/OO1QAX!$e\4!#:-7PO3O3SAY!$e\2A6!yN$AU!$e\>!#7q-AAQ!#6A@!#>B$!#6A%ZO2Q!#5q&!#5;&!#59-A9!#592!$e\4AVO2SA[!$e\%1QAS!}O&A!,&d2!$YF2\!$Yq'A\!$YI&A]Q1pQA\QAYQA6fD!}N6!%UF$!$`T$AY!x|+?GO2SA^QAT!}D'Y!}D,AM!zF%!}9+^!}90P!}9-!sN$!}9,?GQ1~Q1p!#uC&G!$`a-A[!$`a,!uq$A]fD!$`a-AS!#gm'ASQ!#p\$A]!{E%!#aG%!$`a%2!{D0?!{D&_!{D$O1SA`Q5GQAZO1SAafF!$`\+2QA_!#6s,D!#6S4!w=2]!w=,b!w=+c!w=$bQ5kQAaO1fE!w?6bO2SAdO!$]N2!sb$O2QAd!$]N/A!$w{$!$`B/2QA`Q5n!t1$!$`B,3!uk&!-E]$SAe!u83!#>6$;!#9&8!uU2^!uU,f!uU+g!uU$f!#9|,0!sx-SAhfF!ug6fO2SAi!ug5!,&p$QAi!ug1f!#8Y$!$`7/3!xD&Ae!x7&!uu$hO1O3QAeQ5t!st%QAh!$`2/3A!v%&jQ>iQ6q!#b-8!u;%!$uO$!#<~%!$_}3Aj!tG%!#s9,B!t&&k!t&E=!t&/SAl!$_s3Ak!#dz$AlO!#sX5C!sL$~!#7H%mO!#sc,C!#XQ$!s@%!$_a%!s;$Q6q!#sV0An!sY+!#9B$!#s`IF!u]&o!t3&!$_a8ApO2SA!$_a=3E!sn&r!sn&s!vO?@!#6W$!$_\+AuO2SA!$_\2Ar!#eA$A!$_\'A!$_\AAv!sa,!sC-6pO1SAxO2SA!$_\/AuO1SA!$_\eAsQA!$+]cArQA!$_\&Ar!xe$QA!$_WSpQ6!#7,&6pO2O<SA{OBQAuQA!$__&A!$__+!s=$!#tJ7A!$__,A!$35/A!$P&$O2SA!$__JAp!s_&A!#tJeAoQA!$__&Ao!vF+A!#tE+A!$_Z6G!z`&}O2SA!$^S&A!$_Z%B!$_Z%B!$_Z%!sG/!#tE-B2Q6UQA~QB1!sJ15O2SB3!#tE'A~QA!$_0&A!$_0+!s=$!#tEEB0QB3!vFd}QA!$_0&!ul$B4!#tE;8O4QB2!#tE8!}j%C!}j$B5O1O1SB6O2SB7!#tH-B7O1SB8!$^G~!$^GR7^O3SB9!$^GRB:!$^G:??!#rO$B;O!$^=8B<!#w;4J!z6%B=!#4{$!#w;/Jp+02c!#w;LA!$^=4AsO2SB>!#w;/A!$^='A!$^=-A!$^=%B>O2SB?eQ62QB?O1SB@eQB@Q6vQAp!#7^>A!#;//BA!#97$6xQ?HQ!&Ll564O5SBB!#wY0!~i$!s_%?GO2SBC!#wf1ApQBAO2SBD!sO+3!'LM$BE!#wf5BD!uK%AqO2SBFO2SB!s}$H!#wf&BEQBH!#wf+A!$]{+BC!x=&I!#;S+PQ?G!s<&JO2SBK!#wq/ApQBC!#wq,BKQBI!#=,%F!s`&!#wq-BG!#wq+BF!#wq6F!sz$DQBB!#wq'!uw$!sB%BB!$GU':!#3p%6!u^$L!wd6B!}X%MO1SBNO1SBO!#5M$BB!#5X+{O2SBP!#Dh3o!sf+!#V07DO!#YWtB!y^'!sH46!sHD3!sHC!#G1$!uG1B!tZ51!um=!#Y[+B!$]vK!v`>!zV$Q!$]vLBR!#x8$!$]v<H!x;&S!$]v1H!#3u%T!y@&U!#B0'BU!#Cb+BSO!$Lk5B!+7N,BO!~C%VO2SBW!#Bx2!+AG$QBV!#Bx&BX!#:pAW!sa,AxO2SBY!sK/BVO1SBZ!#>[dBLQBY!#<$hB4!#?@,QBVQB!$[K&!tw$!#4_$!s=$!$]l7BX!#Aw+!wL+]!w,$T!#3h%[O2SB\!#AzIBU!sb&!v]%]!vHdTQB!+3m&BT!#A}/SB^!$]g%B\!#B$5I!yy&_O2SB`!yR'_!#B$%a!y#&b!#B$$!sG/!#B$/cQ6UQB`QBb!sJ15O2SBd!#B$'B`QB`!#B$%B`!#B$'!s=$!#B$FaQBd!vId_QB_!vI'!ul$e!$]g?Bc!#B$>E!#<4+SBf!#Az/fO1SBgO!$]g|!#AD'!$]gFB9!$]gg!{R%h!#46+h!#3C$!$]g4L!$]gLBP!#5N$BL!s~,!+9a%BPO!$N:0B!+9S'BM!$N:0BP!#\\%BR!#\\%!sv'BW!sn'!#WO-:Q4rQBLO1QBOO3QBPQBR!#=8';QBUQB6!#7'$BB!$]g138!#8g'2HQB!,]p1SBif1!#8?7!$]g$B!#]y$SBj!ue,j!$]bBBUQB8O2SBk!#7e-B[!s<$!}\&!+kIABk!sY$]!#7R/8O1SBm!#7ReUQB]QB^QB8QB!$73&!t#$!#6Z%8QBm!$]b7Bl!#6Z,j!#6Z/_!#QS&Bn!#6WJj!s_&!#QSf!#31$Be!#QK07O4QBn!#6I/B=O2SB!+m%&B=!#6<%!+mn%B!+mn%!sG/!#6</rQ6UQBoQBq!sJ15O2SB!+mn+BoQB!+mn&B!+mn+!s=$!#6<FpQB!+mncB=QB=!xL'=!$]]ABr!#69>F!#69-t!#69/tO1SBu!$]]~!$]]F!#6^+!$]]_B;!$]]L!-WT%!#Pk+!$]]&M!$#v$!$]]K!#DY0!$]]8B5!#6I'5!$]]9Bi!#6I&!sv&Bk!$]]6;Q4rQBUO1QB6!$]]$Bi!$]]'<QBj!xm6D!xm'SBv!#?o$BB!$]]73B!#HV,!$]2&3<!$]]63A!sQ7;!$]]63@!#IT0A!,iI/@r!s4+A!&&h-sp+03:!$]]?Bwf2!$Bv$!v?-<!v?$jO1QBv!$]]$Bw!#is$B=!#hb%Bg!$]X3B=!#i@3K!#C5%x!s\'u!$]N3Bx!#<%%!#e@&!#ho/LQ!#hd0L!#hd,By!#R]%L!#hd6B!tR'L!#hdP!-^k$SBz!t3&{!#hd7B{O2SB|!#hd=N!sn&!#S=&~!#X+>IO1O2SC0!#X/'C!s6$2!#Lj1B!#Lj%C!#tK&SC!#6DAC2!sa,AxO2SC4!sK/C1O1SC!+rNeB~QC4!skd}QB!#al&B}!#J5/QC1QC!$]X&C!+sN+!s=$!#gk7C3!#=>,{!#=>/z!#=>&C!+sVJB{!s_&!#=>gzQB!#j-&BzO!#gk5C!+s^53P!yg%C7O2SC!+rq&C7!#=S$C!+s^%C!+s^%!sG/!#=S-C;Q6UQC8QC:!sJ15O2SC!+s^+C8QC!+s^&C!+s^+!s=$!#=SEC9QC!+s^cC7QC!$0$&!ul%=!$]2?C;!#=V>L!#7g'C>O2SC?!#=Y-C?!#9,$:Q!#du6S!w@&@!#du5Sp+02l!#duLB~!#du3B!t'$A!#;3/!~i$2Q6s!s0%!#;3&C!s_&CAO2SCBeQ62QCBO1SCCeQCCQ6vQB{!#3o>JO!#du-CD!#5H$!#dW2B{!#5c'?GO2SCE!#dW1B{QCDO2SCF!sO+!#dW%CG!#dW5CF!#f|%|O2SCHO2SCIO2SCJ!#dW&CGQCJ!#dW+B{!#dW'CE!#O'$CK!t8+BJO2SCL!#dL/B{QCE!#dL,CLQCK!#8m%O!#dL5CI!#dL+CH!#dL6O!sz$F!#dL-!ul$!vP'!$]?7P!$]?$CMQCMO3SCN!sG6!}]$OQCOO3SCP!$\U$C!,c<%!sT+!{b$O3SCR!sh6_O2SCSQCSO3SCT!sh&!tF$V!$]?'CNQCQ!|K'M!s:&P!$\g+CO!$]?/!s`$!s/$RQCUQC=!s2$T!sV-S!$]?9PQ!$\$1CMQCO!$\?4C7QCS!$]?1CWeQCW!$]?;Q!$]?-Q!$]??!%xS$SCX!sT,!$]?/CYp+03@fD!yj$X!#=&$CZQC>!sT%BB!$]:4!sZ&Q4qfDQ4rQCZO1QC>O!$]:-3AfE!$26/R!#@/+O1SC[!}:6M!#48+\!$]5/3AQ4qfEQC[QC\O!$]5%F!t,&C@!s{&!sx6N!~4+!$]05G!tn0T!tn/!sq6O!sq,!$]'-V!$Jh<!s+%j!-CT+X!$JS>U!$M3;3@O2SC]!$I97p+034!$Ib&C!-C|$!sG43!sG+_O!$MQ/5?!-AN,!-C|$Z!~J&!$M975@!s{,<O2SC`!$M'LU!-Cx5^!u^,!#IG+!}f$aO!&>{?!wY%P!#DK$b!$L}@!sL$!vt-m!tz?!#mJ$!t#&c!tz+c!-Et%O4O4SCdp+03CQARp+03B!$EC]1!&,2@!$Z`&3JO1SCeO1SCfO1SCg!|2%h!zL$!s$$SCi!s3,!s$9SCj!$F;%Cj!#:/$k!&,G;!st$!-[=/2cO!+'M,!tI$!$ZU/!u-+!tp%!+%D%SCm!$G2%Cm!tB%nO4SCo!$G2%!vg'!y=&!+Qt3=pO1SC!s'$!0-W+2SCr!w>'!$GB4!-wD$SC!$4Y$rO1SCtO2SCu!$GJ$CcO1O3SCv!$GJ,CwQ!$GJ-CkO2SCxO!$GJ1RO2QCx!$GJ2Ck!$GJ@!ua$O4O2SCyO!$GJ,!s^$Cy!$GJ<Ca!$GJ+Cn!#7P$z!$GJ2Cc!{?$Cv!$GJ>!s+<\!{=$UO!-PuA3V!#4G<AO2SC{!|^8p+035!#3~'|Q4XQC^O!$ZW55@!$ZW+!-Q8-!~}'!&LRDn!$ZM03=O2SC!&BPL3V!#4H2fQ4e!#4H6VO2SC~!#4HFQ!zg$D0!#4H@Q!#4H1!-QYD!t#'1!tz+!#7Y+O4p+03D!$L/&R!$L/&3C!$L/:CwO2SD2!$L/'Cs!#YV1!#}J%!#6@$!#YM,Cb!%~I+D3Q1rQ>OQCzQCc!$K~6>OO2SD4O2SD5!$L+%Cz!}f+CmO2SD6QCu!$L+%Cz!wd+!{N'aO2!#3H$!$L4&D6!$L4$CaQ4Q!|/$!$L4%!sv%!$L4'UQCmQ1~Q1!$<r&!sD$!$L4'D2!$L4/CsQD3!$L40C!-H5+C!-H5&D3!#47$!#PI%!$L47V!#46$D7QC!+sX$D8Q5GQD1O1SD9!$L40D7!w=9Q!w=3D0!w=-:!w=&5kQD9O1fEQD!/B&$!$H}+!sJ$O2QD4!&&60OO1SD;O2SD<!$Kl2D8Q5n!sw$!$Kl5!/'m$SD=!t~9R!t~3!{x/!sC'!u5'>!u5'!$'40!sM&SD?fF!uG6>!uG/D<!$K99D=!w<&!uB$?O1O3QD=Q5t!sg%QD?!$K90!/,^%D@Q>iQC!->+8!tn&SO!#P5,!$K93D@!tG%!#`w,!/,S%DA!t&ET!t&/SDB!$K93DA!t,$QDBO!#aH5Z!sL$~!sI$SD!,ux-3Z!#FZ$!s@%D!#Od%Z!sS&!#aS/D!$7G&Z!#=I%!#aSI!-zX$SDE!t3&F!#aS7DFO2SDG!#aS=!/&M$SDH!sn&I!vO?W!#5c$J!vR,KO2SDL!#aS1DHQ2`O2QDK!vU&SDM!#ZD@DL!sa,!sC-2`O1SDNO2SDO!s>/DKO1SDP!#^?dDIQDO!skdHQD!'>[&DH!xe$QDN!$K9RrQ2!%fn&2`O2O<SDQOBQDKQD!'?O&!uh$!yM&KQDP!#bL7DM!#bL+DFO!#bL,DE!t$%2SDR!#bLIDF!s_&DN!w3fEQD!&vO&DE!vF+DQ!#bL'DR!#bL5!/&X$SDSO2SDT!y|&DS!#bL$DU!yw&V!#W]$!sG/!#bL-DWQ6UQDTQDV!sJ15O2SDX!#bL'DTQDT!#bL%DTO!#bL&!s=$!#bLEDUQDX!vFdSQD!-:Y&!ul%Y!$K9?DW!%@X9!}j$!/&>$DZO1O1SD[O2SD\!#bO-D\O1SD]!$K9~!$K9R!'4m%`O2SD^O3SD_!$KDRD`!$KD=!t#%!$0F&!$KD2Db!#eM4a!zA&c!#5-$!#eM/ap+03:!#eMLDI!#eM3DIO2SDd!#eM/DJO!#eM%!s0$!#eM&D!%A_%DdO2SDeeQ62QDeO1SDfeQDfQ6vQDF!#7i>X!#;:0g!#9B$!'q:'CmO2!s1&!%&q1Ce!yX%!#Rc%SD!}5$j!$Kv8Dk!#fE0D!#et&]!#EU%l!#fE1DFQDgO2SDm!sO+DiO2O3SDn!#fE5Dm!u}&GO2SDoO2SDpO2SDq!#fE&DnQDq!#fE+DF!#fE'Dl!#fE$Dr!#<8+PQCm!s<&sO2SDt!#fP/DFQDl!#fP,DtQDr!#=j%]!s`&!#fP-Dp!#fP+Do!#fP6]!sz$mQDk!#fP'!uw$!sB&k!$Kv0DS!#=2%u!x>6Y!~=%vO1SDwO1SDx!#62$Dk!#6=+{O2SDy!#Dr3o!sf+!$H<7!'\[-!$Kvj!-jN%!#F256!sHD3!sHC!#G;$!uG9!#G;%!sC;1!sC>!$L2'Y!$L2=Dw!v`6]O2SDz!$KvLD{!$KvB!'w|%D|!$Kv1_!#4O%}!y@&~!#Bm'D~!#DG+D|O!$;#5Du!#36+D!,qG$E0O2SE1!#C]2S!#5U$E0!#C]&E2!#;U@E1!sa,DNO2SE3!sK/E0O1SE4!#?@euQE3!#<ehDY!#?},QE0QE4!#<y%!tw$!#4_$!s=$!$Kv7E2!#B\,~!#B\/}!#9o$E5O2SE!#~,JD~!sb&!v]%7!u[d}QD!$$g&D}!#Bb/SE8!$Kv%E!#~36!'t5%E9O2SE:!y+&E9!#Be$E!+Qq$SE<!#Be$!sG/!#Be-E=Q6UQE:QE<!sJ1!v3$>!#Be'E:QE:!#Be%E:!#Be'!s=$!#BeEE;QE>!vIcE9QE9!xj'!ul$?!$Kv?E=!#Be>\!#<f+SE@!#B_-E@O1SEAO!$Kv|!#Av'!$KvFD_!$Kvg!{R%B!#3F'EB!$Kv:c!$KvLDy!#5N$Du!#56+u!#B,$DyO!$<S0Dv!#Aw'v!$<S0Dy!#\F&!-%n$!sv,E1!sn'!$Kv3DuO1QDxO3QDyQD{!$Kv,D~QD[!#7'$Dk!$Kv2O!#8y'2HQDzO!$Kv0EC!$Kv?E9!#7u$ED!ve,D!$KvBD~QD]O2SEE!#7e-E5!s<$!}\&F!|MBE!sY$7!s@/D]O1SEG!#7Re~QE7QE8QD]QEG!|n'G!#6Z'!s=$!$Kv7EF!#6Z+!v1+]!vG&!#R8%EH!#6WIED!s_&!#R8f!#31$E?!#R007O4QEH!#6I/DcO2SEI!wq'c!#6<%J!w^&K!#6<%!sG-!#6</LQ6UQEIQEK!sJ15O2SEM!#6<+IQEI!#6<&I!#6<+IQEI!#6<FJQE!-NycDcQDc!#9_&c!$KvAEL!#69>]!#69-!'o2/ENO1SEO!$Kv~!$KvF!#6^+!$Kv_Da!$KvL!'x`$!#QE,!$Kv&dp+03=!$KvL!#DY0!$Kv8DZ!#6I'Z!$Kv9E!0'B%!sv+EE!$Kv;D~O1QD[!$Kv$EC!$Kv,ED!xm6!/1_%O1SE!#?o%Dk!$Kv8Y!#Hh,!$KK'S!$Kv7X!sQ7R!$Kv7!+$}1C~!s40a!#MR7T!t,2sp+03Q!$L,?EQ!$L,:EDO1QEP!$L,$EQ!#jg$Dc!#iV%EA!$L,3Dc!#j43b!#CD%R!s\'O!$L,3ER!#ic$EOO!#ic5cQ!#iX0c!#iX,ES!#Rl%c!#iX6ES!sY+!#iXO!'U,%ET!t3&U!#iX7EUO2SEV!#iX=e!sn&W!sn&X!#Xm>`!#3l$!#Pr'SEZO2SE[!#Ly1EW!#Ly%Z!#<B'!$n@AE[!sa,!#IB$!$aE/EZO1SE^!#:%eXQE!$o<cEWQE!%rz&EW!#JD/QEZQE^!sB'^!#=M'!s=$!#h_7E\!#=M,!$qy/ET!#=M'_!#=MJU!s_&!#=MgTQE!$qs&ET!#h_6E_!#Lx5!'[0%E`O2SEa!y'&E`!#=b%b!x~&c!#=b%!sG-!#=b/dQ6UQEaQEc!sJ15O2SEe!#=b+aQEa!#=b&a!#=b+aQEa!#=bFbQEe!vFd`QE!#nZ&!ul%f!$L,?Ed!#=e>c!#7v+gO2SEh!#=h/!0ZX$D`Q!#e^6!&~M%Ei!#e^5jp+03C!#e^LEX!#e^3EXO2SEj!#;B/!~i$2Q6s!s0%!#;B&E!+XZ$QEjO2SEkeQ62QEkO1SEleQElQ6vQEU!#3o>aO!#e^-Em!#5H$!#df2!{U$!sA%CmO2SEn!#df1EUQE!s?$o!sO+!#df%Ep!#df5Eo!u,&VO2SEqO2SErO2SEs!#df&EpQEs!#df+EU!#df'E!&R`$SEt!t8,sO2SEu!#d[/EUQEn!#d[,EuQEt!#8m%f!#d[5Er!#d[+Eq!#d[6f!sz$o!#d[-!ul$!vP'!$L,7!-y]%EvQEvO3SEw!sG6!}]$xQExO3SEy!$KC$EzO!$L,0!{b$O3SE{!sh6_O2SE|QE|O3SE}!sh&~O2SF0!$L,'EwQE!$Xr&Ev!s:&y!$KU+Ex!$L,/!s`$!sJ${QE~QEf!s2$}!sV-|!$L,9gQ!$Jn1EvQEx!$K,4E`QE|!$L,1F1eQF1!$L,;h!$L,-h!$L,?!'7G%F!sT-!$L,/F3p+03W!$L,$F!#?#%F4QEg!sT%Dk!$L,4!sZ&!$L,'F4O1QEgO!$L,/X!$L,1i!#@/+O1SF5!}:6d!#48'F6!$L,0X!$L,$F5QF6O!$L,1Ei!s{&!sx6!'3>+!$L,Ck!tn/!sq6!'2{+!$L,/m!$<H<!s+$9aQ!,uq%Q!,xV3!t-&!tN%l!$>d<WO2SF7!$:z7p+03K!$>d&F8Q!,uv63J!sz+!$>|49K!,A|+!,{_'bQ9`!,Ow'!$>|8!,XV&p!#II$SF9!$>nLl!$>n19R!,k>83lO2SF:!$>nFgO1O2SF;!$>n@!sL&<!w&,9W!t}?!xh%!s\&=!t}+HQ!,{k&O4SF>p!$2L$rp+03Y!$L;XD!$L;D!#x7$SF!15b,SF!11<CSFA!$K{%FAO2O3SFB!$K{;!st$!$K{/16Q1LO1!$L$-!tN$!$L$+Di!$Kf%!#;+%FCO4SF!'RH&!v:'!xk&!%kr,!$KV/FE!vY'!$KV4!';v%F!#|3$sO1SFGO2SFH!$KV$F<O1O3SF!09t,SFJQ!$KV-FBO2SFKO!$KV0CrO2QFK!$KV2FB!$KV@F!'RX'FLO!$KV,!s^$FL!$KV<F!,eZ,F!'RX$FM!$KV2F<!{{$FI!$KVV9S!,un&!{<-!}57m!#3p<XO2SF!,Jm8p+03L!#3p'OQ9LQF8!#3X09P!,y<,b!~5,!#3J;!-+Z+3TO2SFP!#3JLm!#3J2Z!,_Z83mO2SFQ!#3JFh!zK%R!#3J@!sL&S!#3J,I!t}?!#3J$!s\&!-04&!#6^-!$K=$[!$Qn&r!$K='Z!$K=:FJO2SFU!$K='FF!#XA1!#|i%gO!#|/1F;!s4+!'T-=5GQF=O1Q!'RG+!zm%VQ1sQ>OQFMQF<fDQ!$KS'FM!}c+DiO2SFWQF!%Pk$AQF!0&Z'!$KS&F:O2!#35$!$KS&FW!$KS$F:Q4Q!|+$!$KS%!sv%!$KS'lQDiQ1~Q1!&lQ&!sD$!$KS'FU!$KS/FFQFV!$KS0F!$<-&PQ!#3W$20QF!'}u$!$KS?m!#43%XQFG!#@M$Y!vD$SO1SFZ!$KS0FX!wS9h!wS4R!wSKT!wS6[!wS&5kQFZ!$L+8!sJ$!$Ic,!$Kq2FYQ5n!sd$!$Kq5!'Il%F\!uD9iO!$'?80!sC5!uSA!|3/!s^'!ub3]!ub'G!}@0!sU&SF^!$LY6!s\$!$LYDF\!xB&!v&$^O1O3QF\Q5t!sg%QF^!$LY0!'Mq%F_Q>iQFG!#Pa9!tn$!':v/!$LY3F_!tG%!#aK+4!'F?%F`!t&Ek!t&/SFa!$LY3F`!t,$QFaO!#at44!#Vl$~!sI$SFbO!#b#+4!'2%$!s@&c!#P8$!s;$QFG!#b#0Fc!sY+!#><$!#b#H4!&g^%Fd!t3&e!#b#7FeO2SFf!#b#<4!'A9%Fg!sn&h!vO?n!#7#$i!vR,jO2SFk!#b#1FgQ<CO2QFj!vU&SF!%D;AFk!sa,!sC-<CO1SFmO2SFn!s>/FjO1SFo!#^kdFhQFn!skdgQF!/aL&Fg!xe$QFm!$LYRsQ<CQ<FO<SFpOBQFjQF!%nI&!u`$!yE&jQFo!#bp7F!%F7,FeO!#bp,Fd!wU$O2SFq!#bpIFe!s_&F!%H[eFdQFd!uA'd!v>+Fp!#bp'Fq!#bp44!&n}%FrO2SFs!#9h&r!#bp$Ft!yo&!+_@%!sG/!#bp-FvQ6UQFsQFu!sJ15O2SFw!#bp'FsQFs!#bp%F!'%&$!s1%QFs!#bpEFtQFw!vFdrQF!$aX&!ul%x!$LQ?Fv!#bp9op+04!#J4%!//8$FzO2SF{!#bs-F{O1SF|!$LQ~!$LQX<CO2SF}O3SF~!$LQRG0!$LQ=!t#$G1O!$LQ8G2!#eq34!&u3%G3!#4~$!#eq-48p+03Q!#eqLFh!#eq3FhO2SG4!#eq/F!/zS$6s!s0%!#eq&Fk!s_%G4O2SG5eQ62QG5O1SG6eQG6Q6vQFe!#7a>o!#;2/G7!#9:$6xQDjQ4!'P-62\O1SG8O1SG!'Va$G:O1SG;O2SG<!$LO8G=!#fg0Fe!#:K'DiO2SG>!#fg1FeQG7O2SG?!sO+G;O2O3SG@!#fg5G?!u{%FfO2SGAO2SGBO2SGC!#fg&G@QGC!#fg+Fe!#fg'G>!#fg$GD!#<-+PQDi!s<&EO2SGF!#fr/FeQG>!#fr,GFQG!$c;%!uF$!#fr2GB!#fr+GA!#fr544!sz$?QG=!#fr'!uw$!uo&=!$LO0Fr!#=$$GG!~;60!~;$GHO1SGIO1SGJ!#60$G=!#6;+{O2SG!$KW&G!&=c2p+04!$I'/!$L;h4!%Fb'!sH46!sHD3!sHC2~!us+!#G]9!sC<1!sC>!$L;&40!%qGK!sq:!x9$O2SGL!$LOLGM!$LOA4!-d[$SGN!$LO04!'3,$SGO!y@&P!#Bc'GP!#D=+GNO!$;X5G!#G@,GJ!~s%QO2SGR!#CS2r!#5S$GQ!#CS&G!-}zAGR!sa,FmO2SGT!sK/GQO1SGU!#?>dGGQGT!#<chFx!#?{,QGQQGU!#<w%!tw$!#4_$!s=$!$LO7GS!#BZ+!wL+]!w,$O!#9m%VO2SGW!#B]IGP!sb&!v]%!$dkcGOQG!/^F&GO!#B`/SGY!$LO%GW!#Bc5!'0`%GZO2SG[!yR'Z!#Bc$G\!y#&!+zC%!sG/!#Bc-G^Q6UQG[QG]!sJ15O2SG_!#Bc'G[QG[!#Bc%G[!#Bc'!s=$!#BcEG\QG!'V:cGZQG!%w3&!ul%`!$LO?G^!#Bc>!&~j,SGa!#B]-GaO1SGbO!$LO|!#At'!$LOFF~!$LOg!{R%c!#46+c!$LO94:!$LOLGK!#5N$GG!s~,G!#B'$GKO!$=+0GH!#Au&!s0$6!sl0!#]B$G!/7z%!sv+GR!sn'!$LO3GGO1QGJO3QGKQGM!$LO,GPQFz!#7'$G=!$LO2f!#8g'2HQGLO!$LO0Gd!$LO?GZ!#7u%e!ue,e!$LOBGPQF|O2SGf!#7e-GV!s<$!}\&g!|MBf!sY$X!s@/F|O1SGh!#7Re!t$$GYQF|QG!,[J&!t#$!#DY%|QGh!$LO7Gg!#6Z,!#R6/GZ!#R6&Gi!#6WJe!w$'!#R6e!#31$G`!#R-07O4QGi!#6I/G3O2SGj!w['3!#6<%!#Y,$SGl!#6<%!sG-!#6</mQ6UQGjQGl!sJ15O2SGn!#6<+jQGj!#6<&j!#6<+jQGj!#6<FkQG!#XYcG3QG!'zy&G3!$LOAGm!#69>4!#69-o!#69/oO1SGp!$LO~!$LOF!#6^+!$LO_G1!$LOK4!'/H%!#QC+!$LO%4;p+03T!$LOL!#DY0!$LO8Fy!#6I&!s0$!$LO6Gd!#6I&!sv&Gf!$LO;GPO1QFz!$LO$Gd!$LO,Ge!xm62!xm'SGq!#?o$G=!$LO740!#HV,!$K|'j!$LO7o!sQ7i!$LO7n!#IT0FQ!s40:!#Ip63!'QX2sp+03h!$LO?Gr!$LO:GeO1QGq!$LO$Gr!#j]$G3!#iL%Gb!$LO3G3!#j&3!'F-%Gs!s\'p!$LO3Gs!#iY$GpO!#iY5:Q!#iN0:!#iN,G!$:`%!s;$!#iN3Gt!sY+!#iNO!'5q$SGu!t3&v!#iN7GvO2SGw!#iN=!'D_%Gx!sn&y!#Xk=4!,8e$Gz!#Xn+{O2SG|!#Ly1Gx!#Ly%!'SE&SG}!#6SA|!sa,!#IB$~!sK/G{O1SH0!#:%eyQG~!skdxQGx!#7c&x!#JD/QG{QH!+Mi$1Q!u#$!xT&{QH0!#h]7G}!#=M,v!#=M/u!#=M&H1!#=MJv!s_&!#=MguQGu!u]'u!#h]6H1!#Lx5!&t^%H!u/$3!y'&H2!#=b$H4!x~%H5!#=b$!sG/!#=b-H6Q6UQH3QH5!sJ15O2SH7!#=b'H3QH3!#=b%H3!#=b'!s=$!#=bEH4QH!$ulcH2QH!'S/&!ul%8!$LO?H6!#=e>:!#7v'H9O2SH:!#=h-H!sD$QG0Q!#e\6!&jj%H;!#e\5Ap+03Z!#e\LGy!#e\3GyO2SH<!#Je0z!#Je'z!#;B,G|!s_%H<O2SH=eQ62QH=O1SH>eQH>Q6vQGv!#3o>!'CZ+2O1SH?!#5H$!#df2!{U$!sA%D!yt$@!#df1GvQH?O2SHA!sO+!#df%HB!#df5HA!#gc%wO2SHCO2SHDO2SHE!#df&HBQHE!#df+Gv!#df'H!%uk$SHF!t8,EO2SHG!#d[/GvQH@!#d[,HGQHF!#8m%=!#d[5HD!#d[+HC!#d[6=!sz$A!#d[-!ul$!vP'!$LO64!,C6$SHHQHHO3SHI!sG6!}]$JQHJO3SHK!$Ke$HLO!$LO0!{b$O3SHM!sh6_O2SHNQHNO3SHO!sh&PO2SHQ!$LO'HIQH!,\C&HH!s:&K!$Kw+HJ!$LO/!s`$!s/$MQHPQH8!s2$O!sV-N!$LO84>Q!$K81HHQHJ!$KO4H2QHN!$LO1HReQHR!$LO:4?!$LO,4?!$LO>4!&{5%HS!sT,!$LO/HTp+03n!$LO$HS!#=&$HUQH9!sT%G=!$LO4!sZ&!$LO'HUO1QH9O!$LO/o!$LO04@!#@/+O1SHV!}:6;!#48+W!$LO0o!$LO$HVQHWO!$LO1H;!s{&!sx6!&wh+!$LOB4B!tn/!sq6!&wW+!$LO-4D!$=O5!s+6!$>d+1j!$;'&!s8'20O2SHX!s;25O2SHY!$=z=4C!$@7<nO2SHZ!tQ;3b!$@7&H[!t?,4O2SH\!sT6a!$M6=!uU5n!t&+]!'A$0p!/D0$SH^!s\'!/G_+22O2SH_!su6l!su+`!tP%SHa!'OsFp!/m>$!sb&!t8,3jO2SHc!$B$K4C!'Ov6p!/Sx$SHd!tE6m!tE+e!u#%f!s}/!sz$O2SHgO2SH!tO2!$BV54>O1O2SHi!$BV?!sL'!ys'SHk!tz/6O2SHl!uc?!#pJ$!sl&m!uc4!s=$n!uc6k!t?+oO4SH!'FC%p+041QFEp+040!'P,x1zO1SHq!#35$!+xg%SH!2a~4Ht!s95u!$O[%Hu!#=1$v!'P0>!sg$!sM$w!$O|5!t@$!%tY/HqO1SH!/;l&H!&0l$HyO5SHz!'P0/!{//HfQ!xzB!#w%&!'>>$2SH{O2Q!xT$HlQ!w>1!z}&!%L?1pO1SH!'SU+2SH}!we5O7SH~Q!$P--HvO2SI!#Jw%!$P-'FEO2QI0!$P-2Hv!$P-@!ux$O4O2SI1O!$P-,!s^$I1!'P2<Hg!$P-+HyO3O3SI2Q!'P2$H{Q!'P2@Hw!'P2CHoQH!%rF%H!,85>4D!#6s<oO2SI3!|s8p+03!%~+&SI4QHYQH[!#6N6Hb!#6348O2SI5!sM'bQHdQ!#3`$O4SI6!#5cA!#9N%SI7!tX,kO2SI8!#5YLD!#5Y1H\QH]!tM%9!#512DO2SI:O2SI!/,21!#516?!zF$I<!#51@!sL&!$\O&SI>O4Q!#9<+!s_8n!s_-?!u-+_QH`O4SI@!v\%O5p+04!//j&F!'PD'41!'PD:H~O2SIA!'PD04C!#~D$IB!#\h+HjO1SIC!#\y44!&Ov/!$'ai!~r&O!$'a<!sH6H{O1SID!sY3!$'P$>!#Lw%IE!sW-iO1SI!$SS3!$'G$>!tO9!$'G'>!$'G@HmO1SIG!vN6!&TD$!'PEJ5QH{QI2!'PE6ID!#_i$[QI!#Ga&CQHxO2SIHQ1PQI!0f>$!&WS$!$TL$I!/fa3HgO2SII!#7}$!sD'IH!$TO$HgQ4QQHy!$TO&!t-&!$TO&!s5$Q1{Q2!&L~&!tL%J!'PH+IA!'PH$!/Gh&Hg!/Gh/G;!#9L%!#Pb%IKO2SILO2SIMQ1!/8[$BQ1CO1SINQ41QINg03H[SIOQ1xf2f0Q1oO4SI!/cR$CQ4q!s;$59Q1o!uX$Gg03I[SI!2+~&!#9m'!$e-$2SI!%v@$2SIS!,[p$z!t>&Tn!,bA&20100!t/-!#H5/D!#KV$IU!w3$1O1SIVO2O1g03JCSIWQIRO1SIXO3SIYO2SIZ!,^D&SI[!v7&!#4J-CQI!-Xa$!sD&<QIW!{A&\Q1<Q1ZQ!v%'Q!u|&!#521!vj$2SI]!v:$!u-/I]f0!u[$!uS4IZO3i2~1l!ti$~Q4;Q41Q42Q41!t@/f!u}0I]Q!uN%^!sy;!u_%g03KCSI_!u5$C!$fr34!'C#$SI`QIVO2SIaO1SIbO2!sP%!v;1G;O2SIcO2SIdO2QI\!s%$_!yC$<Q1C!,gq%Ie!sc$O1!s,'IbQI!$IP$AQIe!sL'f!sE&O2SIgQ5}!sD$dQIbg03K`SIhQIaQIc!#WV%!s2%Ic!#i-/!'EO&!u1%iO2QIa!#W5%C!s>&3O4SIj!s\&!sh%!|=%!u>%kO4O6O3O4O8!s>$<QI\O2O!#OA%!u{%IbQI\O3SIl!s6&d!s6$!,`?%CQIYQ1C!wp'V!/u0&Im!wu,3!w90!'E@%In!u-$O1SIoQIW!|23@!|2'p!$[z$O3i301opB0130Q40!zB$ZO2QI^!,aA,!zT%!tr$1oO4g03LkSIq!s;&!,1[&!#7/'!#7#'!$\#=!#6G'ICQ>Y!#5z0SIrQ21Q>PQ1oQId!&/w7PO2SIsO2SIt!#3Z&!$[}%!sc$O2QI!1B/,1!$Q{&gQ1oQ5kQ>PO1SIuO3eSIv!y='!yg$Ih!x?$a!y8'c!s5&Ik!x]'!yJ%j!xR+<O6!#4M-QIQ!~<$!}i%wg03N=SIx!s:%6!#7T+II!~v&SIy!#73'!s8$6!~q61QIy!~\2!s9$Iw!~]9!sL%IlO2SIz!/U~%!sy5M!sy5M!sy<!sn%!#Fk4IKO3SI{O3SI|!#9Z+IK!/x2&INg03OISI}!tD&|!xF$wO5SI~Q!tl/!s5$QINe!#We-E!#Av%!#Dv-I9Q!#CC:IRO2Q!#B^&!#A}&SJ0p+042Q!#Jo$1Q!/d'E6!#Ob96!$x2>!2t{%J!#O2-J!#[w$J3!s6'!32+3!s?'5!#O[%J5O2O3SJ6Q4Ng03PXSJ7!#O?5!t#$!sO$8!#O{5!tR$!sD$9QIKO4SJ:!#OB%!v''!zI&!$w{,!#N;/J;!vJ'QIY!#N<,J<!#N</J6O2SJ=!#N<1H}O2QJ=!#N<2J6!#N<@!tr$O4O2SJ>!#N<-!s^$J>!$wD4!#GA&I:QI{O3!yp$S!#6;%!$v~RH`QH_!#HV%^!#K4>E!#Mx;40O2SJ?!#Io7p+03!+/x&SJ@QHlQI!#]H7I7!#Mx49!#KG+b!#LL+!&C`CH!&C`2lO2SJA!#MoLE!#Mo2YQHb!ui,!#G'+EO2SJBO!$wL9Ip!#MW@!'XI$J!1xe,!#P]+!s\8n!s\-!,n`&!#Q,-!#Vg$3!#4]&}!#MO'2!$w::J<O2SJEf0Q5aQJE!$t8,2QIU!#KJ8?!#Jq2I<!s4+!$pD@I?!s]0=O1!#;M4JFfE!$uS-I!&zh+!#Es%0QJ!2Ug%!#xs%!$uS%3QIoQ2HQIpO1SJGfG!$u6+3QIn!uC9@!#M68!#Rf$!sC1!uRAJ!'gn/JC!uR8H!#=y%5kQJGO1fFQ!#=`3!sJ$!#=`1IuO2SJI!$u`0!ue$5n!so$!$u`,4!{&&!'`[%JJ!un9A!un?A!unN!zY/!s{:!{T%!sC'!v45K!v4&!-aK&!#C@+!0~A%O1SJLfG!vK6K!vK/JI!$v+14!#D[%JJ!#DN%!vN$LO1O3QJJQ5t!sg%QJL!$v+/4!'[e%JMQ>iQIV!#z>/!ts5!'K@'!s+%!$v13JM!tL%!$3,,!'Hg%JN!t/HC!t/1SJO!$v63JN!t2$QJ!%Y+64IQIiO!$3[,!'C;$!#Ib$JP!#I]%I!#I]+!$3[+J!sY,!#R:$!$3[2o!$3[8!'#=$SJQ!t3&R!$3[7JRO2SJS!$3[=!'$~%JT!sn&U!vIB!~w&SJV!vL,WO2SJX!$3`1JTQ1JQ2WO1SJYO2QJW!vW&SJZ!$+Y@JX!si-!sC,JYO1SJ[O2SJ\!s>0!t1$]!$0TdJUQJ\!skdTQJ!%Vj&JT!xr$QJ[!,AER1QJ!1XK&JYO2O<SJ^OBQJWQJ!1WN&!uh$!yZ&WQJ]!$4a7JZ!$4a+J!+z+&!|B%Q!t$%2SJ!%Z2JJR!s_'[!w3fQQJ!&rL&JQ!vF+J^!$4a'J!%Z254!'6~$SJ`O2SJ!%YE&J!%Z2%J!%Z2%J!%Z2%!sG/!$4a-JdQ6UQJaQJc!sJ15O2SJ!%Z2+JaQJ!%Z2&J!%Z2+!s=$!$4aEJbQJ!%Z2cJ`QJ!%Z2&!ul%f!$v@?J!%Z20!}w5!-8M%SJ!&h{$JhO2SJi!$4i-JiO1SJj!$vE~!$vEX!zo$3SJk!$vBRJl!$vB=J!yI$mO!$vB8Jn!$7d4!'-V%Jo!sb$Q2E!$7d,Pp+03i!$7dL!#6o%oO1SJp!#7c1UO2SJq!$7l+IWQJVO!,h}$QDSJr!s5%!$7q&JX!sd%JqO2SJseQ62QJsO1SJteQJtQ6vQJR!#8,AG!#;P2u!#9c$6xQG<Q4!$vT1DQG!+52'SJvO2SJw!$vF8Jx!$8^0JR!#:f'G;O2SJy!$8^1JRQJuO2SJz!sO+Jv!xm%{!$8^5Jz!ur&SO2SJ|O2SJ}O2SJ~!$8^&J{QJ~!$8^+JR!w}%1PQJy!s1$SK0!#<I+PQG;!s<&1O2SK2Q!1U432E!#<D%QSK3!t}$y!$8|,K2QK0!#>6%L!ss&!$8|-J}!$8|+J|!$8|6L!sz$zQJx!$8|'!v2$!sB&x!$`G,!#4l$IVO2SK4!xF9!/vc$2SK!'sY$K6!#6K$Jx!#6V+{O2SK7!#E18H!#EN7p+04JO!#r4t!t{&!#r4=!sH6K5!#G>5~!u3=!#HX%!sC;1!sC>!#r:'H!$v[L!v`=LO2SK8!$v[LK9f0fG!#DM:p+04N!x;&:!$v[1!'C#%K;!yB&<!#C6'K<!#Dm+K:O!$ed5K4!#3@+K6!~z$K=O2SK!1wb2J`!#5l$K!1wU'K?!#;n@K>!sa-[O2SK@!sK/K=O1SKA!#?YdK4QK@!#<~hJf!#@>,QK=QKA!#=:%!tw$!#4t$!s=$!$v[7K?!#Bu+!wL+]!w,$;!#:-$KBO2SKC!#BxIK<!sb'!v]$!1xgcK;QK;!uG';!#B{/SKE!$v[%KC!#B~5!'Jj%KFO2SKG!yR'F!#B~$KH!y#&I!#B~$!sG/!#B~-KJQ6UQKGQKI!sJ15O2SKK!#B~'KGQKG!#B~%KG!#B~'!s=$!#B~EKHQKK!vIdFQKF!vI'!ul$L!$v[?KJ!#B~AK!#<p-SKM!#Bx-KMO1SKNO!$v`|!#B:'!$v`FJkQ8?!$v`d!{W%O!#4;+O!#=2$!$v`4R!$v`LK!1>}$QK4!s~,4QJpO2QK7O2!#B3/K!$%1$Jr!s0%6!sl0!#^O$K!+Uu%!sv+K>!sn'!$g=3K4O1QK6O3QK7QK9!#=?'<QK<QJh!#70$Jx!$v`14>!#8l'2HQK8O!$v`0KPf1!#8D7!$v`$KF!#7z%Q!ue,Q!$v`BK<QJjO2SK!%/G/KB!s<$!}a&!%/?AKR!sY$!2/J/JjO1SKT!#7We<QKDQKEQJjQK!#S[&!t#$!#Ds%jQKT!$v`7K!%-<,!v1+!#6_$F!#RV&KU!#6\JQ!s_'!#RVe!#36$KL!#RN07O4QKU!#6N/JoO2SKV!w[&Jo!#6A%!'~[$SKX!#6A%!sG-!#6A/YQ6UQKVQKX!sJ15O2SKZ!#6A+VQKV!#6A&V!#6A+VQKV!#6AFWQKZ!#<AcoQJ!%O>&Jo!$v`AKY!#6>AL!#6>0!10X/K[O1SK\!$ve~!$veF!#6c+!$ve_Jm!$veL!'U#$!#Qf,!$ve&S!#qu$!$veK!#Dc0Jp!$ve3IWQJg!#6N&!s0$!$ve6KP!#6N&!sv&KR!$ve6<Q4rQK<O1QJh!$ve$KP!$ve'=QKQ!xr9!'#_'O1SK]!#?~$Jx!$vj8H!#He,!$v?&4B!$vj64G!sQ7A!$vj64F!#Ic0J!'i3/I!$vj/Hg!s{0sp!$@z$!$v`=K^f2fG!$v`1=!vI$QO1QK]!$v`$K^!#k9$Jo!#i{%KN!$v`3Jo!#jY3!'Pg%K_!s\'\!$v`3K_!#j'$K!,jK&!#j'/R!#j'1R!#j',K`!#Rs%R!#j'6K`!sY+!#j'O!'DK%Ka!t3&b!#j'7KbO2SKc!#j'=!'P9$SKd!sn&e!#X|AO!#3l&f!z/'SKgO2SKh!#M'1Kd!#M'%g!#<G'!%1VAKh!sa-[O2SKj!sK/KgO1SKk!#:-eeQK!,gjcKdQK!%]e&Kd!#JN/QKgQK!-D+&!u#$!xY&gQKk!#i&7K!1nN,Kb!#=R/a!#=R'!1nKJKb!s_'!#=RfaQKa!uA'a!#i&6Kl!#M&5!'>q%KmO2SKn!#6;&m!#=g%o!x~&p!#=g%!sG-!#=g/qQ6UQKnQKp!sJ15O2SKr!#=g+nQKn!#=g&n!#=g+nQKn!#=gFoQKr!vFdmQK!$lT&!ul%s!$ve?Kq!#=jAR!#7v-tO2SK!1ng/Ku!#9f$lQ!#f+6!'=?%Kv!#f+5Yp+042!#f+LKeQ!#e|2KeO2SKw!#Jo0f!#Jo'f!#;G,Kh!s_%KwO2SKxeQ62QKxO1SKyeQKyQ6vQKb!#3yAP!#@m-O1SKz!#5W$!#e72Kb!#5r'G;O2SK{!#e71KbQKzO2SK|!sO+!#e7%K}!#e75K!$xv%KcO2SK~O2SL0O2SL1!#e7&K}QL1!#e7+Kb!#e7'K{!#dy$L!$PL&UQK1O2SL3!#e++K3!t_${!#dq,L3QL2!#8|%U!#dq5L0!#dq+K~!#dq6U!sz$|!#dq-!ul$!vP'!$vo7V!$vo$L4QL4O3SL5!sG6YO2SL6QL6O3SL7!$v,$L8O!$vo0!{l$O3SL9!sh6_O2SL:QL:O3SL;!sh&<O2SL=!$vo'L5QL!$Hx$1QL4!s:&7!$v?+L6!$vo/!s`$!s/$9QL<QKs!s2$;!sV-:!$vo9VQ!$uX1L4QL6!$uo4KmQL:!$vo1L>eQL>!$vo;W!$vo-W!$vo?!'KK%L?!sT,!$vo/L!#B7$fEQ1PQL?!#=9$LAQKt!sT%Jx!$vo&G!$vo'!sZ&Q4q!$vS$LAO1QKtO!$vo-4G!$uh'!tG%X!#@>+O1SLB!}?9S!#4B,LCfG!$vt,4GQ4qfFQLBQLCO!$vt%!$v3&KvQ!$/Q+!s}5T!~>-!$vy5H!tx0Z!tx/!sv9U!sv/!$F?-\!$=7<!$;#5p+02!-~r0p+02HO2SLD!s;2MO2SLE!$=T>[!$@7<FO2SLF!tQ;4:!$@7&LG!t?,LO2SLH!sT69!t/+!-xh5`!$@\'=}!s@'!$vV,JO2SLI!u|6!$=m&SLJ!t$%SLK!$@}8={!tY,BO2SLL!$@oL[!$v;:KO2SLMQ!/,q$SLN!sb/!s_$O2SLOO2SLP!t41!$o|9!$1=%SLQ!$AA@V!sL%!/,H'LSO4Q=!u@@!#o_$!s_&T!u@4IO2SLU!w$6!$BM&SLVO4SLWO!$Ao'IQ!$It$H!$upr!2$h+SLX!s1'!s9,Y!s95Z!$M'%LZO2O3SL[!$u`>!sg$!sM$\!$MG5!t@$!$u`/7zO1SL!1'|&L!1'|$L^O5SL_!$u`/!z9/LNQ!xbB6!xb3`O2Q!x7'!w-1!zJ&!//[46Q2qO1SLaO1SLbO1SLc!v5+2SLd!we5O7SLeQ!$NZ-L!zc$!-4^$!$NZ+J;O2QLf!$NZ2L[!$NZ@!v0$O4O2SL!-aw%!$NZ$!s^$Lg!$up<LO!$V'+L^!#9Y$h!$up%L`Q!$up@L\!$upCLVQL!&Sh%!|6,!~J7\!#5e<GO2SL!,C&8p+04;!|8+jQLEQLG!#5@7{!$Nv4PO2SL!3;o'bQ!#3X'O4SL!,UJB!#8@%SL!,UC+4CO2SL!,UCL4\!#561LH!/18%SLo!#5%2\O2SLpO2SLq!t#1!#5%9W!zK'r!#5%@!'\T$Ls!vc+t!#8[/!s_8n!s_-!,U_&QLIQLJO4SLvO!$uu,J!y~&J;!$OL'I!$uu:LeO2SLw!$uu1[!#}^$L!1|+'GQLRO1SLy!#\`5!/|4/!$&gi!$C&'!tO-`O1SLz!s7-Q!$&V:!/DH$1SL{!t/40!sF0|!sF41!sF-!sC3!$&\'V!$&\@LTO1SL}!vI6!0$B$!$upJ4QL`QLh!$up6Lz!#^y$[QLh!wz+L]O2SL~Q1PQLxQ3cQ!1Fy$!$up%L!1#3'!$up&LOO2SM0!#85$!$^=&L~!$up$LOQ4QQL^!$up'!t-%!$up'[QL]Q1{Q2!'Dl&!sD$!$um'Lw!$um0LO!$um/Jv!#9Y%!#O`%M1O2SM2O2SM3Q!$um$!$et+!$uQ<Q!$uL+6!}:2M!1Im%SM5!$g8>!$uD3!'gU%M!/2b$2O1SM7!w|$IWQM4O1SM8O3SM9O2SM:!$u?'M;!$u?5[QM!#3o$!sD&<QIW!{,%M<!$u?F\!v<%2SM=!$u?3M=!$u?:!td+!$u:IM=Q!uI%>!st@RQ!$u5<!3o/$SM?QM7O2SM@O1SMAO!$u55[!uI$SMBO2SMCO2QM<QM<!$u5%!$u%3MAQMCQ!$tf'MCQMAQIhQM@QMB!#UH%!s2%MB!#g//!'$Y$~!t]&DO2QM@!#U#%[!s>&3O4SME!s\&!sh%!{-%!tj%F!$ta3M<!$ta2MAQM<O3SMG!s6&C!s6$!$ta'M9!$ta+!$tW<!'oN%MH!t|$O1SMI!$tW,!{='!-G0%SMJ!$tW&p!$tR-M:O2QM>!$tR5MC!yR%!$tM&M?!#4F%!#5s'!#5\'!$Zl=!#4|'!#8P'2H!#7#$>!#4{3SMKQ22!$t]%MCfD!$Z;4!sH$!$Z;'!$sx'!x^&h!wV$@!xO'B!s5&MF!wt'!xa%E!$sx>L`!~]'LQIx!s5%!$ss,M0!}R&SMM!#56'!s8$!$ss8M!$rx4MMQML!#3a>MGO2SMN!$ss:M3!sy53!sy<!sn%!#Dn4M1O3SMOO3SMP!#7]+M1!$ss+Q!$sn&M!wW%LO5SMQQ!tg/!s5$!$sn2!+=t&!#Bt-LoQ!#AA:M4O2Q!#@W&!#?v&SMRp+04JQ!#Hm$I!$snUDQ!$r~;MS!#Ly%M!0NV$MTQ4NQJ7QJ8QJ9QM1O4SMU!#K}%!tX'!xq&!$J$,!#Jf/MV!tw'QM9!#Jg,MW!#Jg/MTO2SMX!#Jg1LdO2QMX!#Jg2MT!#Jg@!tr$O4O2SMY!#Jg-!s^$MY!$rC<LpQMO!$rC$M5!#3u%!$rCRLJQLI!#JK%}!#G_>]!#JK<HO2SM!%Q2;4!&sd&SM[Q=hQLj!#JK6Lm!#JK4!#Up,b!#Hw+!$rCC!#Lk&!tO+DO2SM\!#JBL]!#JB2EQ={!ui,!#CV+]O2SM]O!$rC9MJ!#I}@X!z0%^!vp,Lk!tk?!#Iz$!s\&_!tk+!#MX+!#SJ$K!y4'd!#Iu'J!$rC:MWO2SM`!$rC$M`!$rC/M6!#H+8W!#GD8!#H%$!sC1!$m6@L!,k-/Ls!$9=-Lr!#9R9a!$rb0M6!#{4'!#C9%0QM!45+&1!$rb0MIQ2HQMJO1SMb!$rb0MH!ub9X!ub?X!ubNM_!sl/M^!ub/!sz&3!#>%0!uv:c!#<J%5kQMb!$s-8!sJ$!$oa,!$r{2MIQ5n!sd$!$r{5!+#s%Md!v/9!'n;>!sC2!$r{L!s{:!|4%!sC1!vM5Y!vM@e!vM&!s^,6!s^3SMf!$sG6!sa$O!$sGCMd!#C>%!vr$!/=G$MdQ5t!sg%QM!/=G04!'o/%MgQ>iQM7!#vs9!ts'!0f\'!s+%!$sG3Mg!tL%!$/l,!'i=%Mh!t/H[!t/1SMi!$sG3Mh!t2$QMiO!$0B5aQMDO!$0B,!+#0$!#HH%j!#HC%a!#HC+!$0B+Mj!sY+!#Ol$!$0BI!0OR%Mk!t3&l!$0B7MlO2SMm!$0B=!'OG$SMn!sn&o!vIB!4@Z%SMp!vL,qO2SMr!$0B1Mn!#?F,!#?C%SMsO2QMq!va&SM!-d1AMr!ss-!sC,MsO1SMuO2SMv!s>0qO1SMw!$,@dMoQMv!skdnQM!2A$&Mn!x|$QMu!$sQR2QM!&zu&MsO2O<SMxOBQMqQMw!s>'wO!yd+qQMw!$1M7Mt!$1M+M!0iZ%!|L&k!t$%2SMy!$1MIMl!s_'u!w3fkQM!$3h&Mk!vF+Mx!$1M'My!$1M5!'UF%MzO2SM{!#;D&z!$1M$M!&/O$SM}!#~T$!sG/!$1M-M~Q6UQM{QM}!sJ15O2SN0!$1M'M{QM{!$1M%M{O!$1M&!s=$!$1MEM|QN0!vFdzQM!'E8&!ul$N1!$sQ?M~!$1M9!~%'!#>_%SN!#|4$N3O2SN4!$1P-N4O1SN5!$sQ~!$sQX!zo$3SN6!$sQRN7!$sQ=MsO2SN8O!$sQ8N9!$4K4!'G,%N:!sb$!$4K0hp+04A!$4KLMo!$4K3MoO2SN;!$4K/M!4{R$Jr!s0%!$4K&Mr!s_%N;O2SN<eQ62QN<O1SN=eQN=Q6vQMl!#8&A_!#;M1N>!#9`$6xQJwQ4!$sD&2^O1SN?O2SN@!$s58NA!$4|0Ml!#:T'JvO2SNB!$4|1MlQN>O2SNC!sO+N!/j]$ND!$4|5NC!uc%MmO2SNEO2SNFO2SNG!$4|&NDQNG!$4|+Ml!$4|'NB!$4|$NH!#<7+PQJv!s<&IO2SNJ!$5//MlQNB!$5/,NJQNH!#=i%d!s`&!$5/-NF!$5/+NE!$5/6d!sz$CQNA!$5/'!uw$!uo&A!$rz0Mz!#=1$NK!w|9`!}}'L!}}%M!#5t$NA!#6#+{O2SNN!#E08`!#EM7p+04b!s>/!#o9i`!#E~'!sH+NL!#Gp53!sV=!#HW-!u39!#HW%!sC;1!sC>!#oD'`!$rzL!v`=dO2SNO!$rzLNP!$rzB!3k0%NQ!$rz1!'jd%NR!yB&!-'k+NS!#DH+NQO!$a~5NK!~v,N!4+G$NTO2SNU!#CY2z!#5=$NT!#CG&NV!#;?@NU!sa-uO2SNW!sK/NTO1SNX!#?&dNKQNW!#<OhN1!#?g,QNTQNX!#<c%NX!#BF'!s=$!$rz7NV!#BF+!wL+]!w,$R!#9W%!vW$Z!#BIINS!sb'!v]$[!vHdRQN!2oJ&NR!#BL/SN\!$rz%NZ!#BO5!'j-%N]O2SN^!yR']!#BO$N!&ij$SN`!#BO$!sG/!#BO-NaQ6UQN^QN`!sJ15O2SNb!#BO'N!si$!#BO$N^!#BO'!s=$!#BOEN_QNb!vId]QN!%<]&!ul%c!$rz?Na!#BOAc!#<N-SNd!#BI/dO1SNeO!$rz|!#Ac'!$rzFN6!$rzg!{W%f!#4;+f!$rz:j!$rzLN!&y+%N!/sc+NK!#Ar$NNO!$cR0NL!#Ad&!s0$6!sl0!#^g$N!$cR&!sv'NU!sn'!$rz3NKO1QNMO3QNNQNP!$rz,NSQN3!#70$NA!$rz2V!#ZX-NOO!$rz0Ng!$rz?N]!#7z%!,`d+Nh!$rzBNSQN!|a$i!#7j-NY!s<$!}a&j!|RBi!sY$[!#7W/5O1SN!$]NeNSQN[QN\QN5QN!#Od&N!$\N+!s=$!$rz7Nj!#6_,h!#6_/]!#R#&N!$\NJNh!s_'!#R#e!#36$Nc!#Qw07O4QN!$\F0N:O2SNm!w[':!#6A%!&io$SNo!#6A%!sG-!#6A/pQ6UQNmQNo!sJ1!x^$q!#6A+mQNm!#6A&m!#6A+mQNm!#6AFnQNq!v1d:QN!4#I&N:!$rzANp!#6>Ad!#6>0r!#6>/rO1SNs!$rz~!$rzF!#6c+!$rz_N8!$rzL!'mx%!#Q7+!$rz&kp+04D!$rzL!#Dc0!$rz8N2!#6N'2!$rz9Ng!#6N&!sv&Ni!$rz;NSO1QN3!$rz$Ng!$rz,Nh!xr9!0BD'O1SNt!#?~$NA!$rz8`!#He,!$rO'Z!$rz7_!sQ7Y!$rz7^!#Ic0M]!s4/Lp!s40O!s{0sp!$>#$!$rz=Nu!$rz:NhO1QNt!$rz$Nu!#jl$N:!#iV%Ne!$rz3N:!#j43!0+q%Nv!s\'s!$rz3Nv!#i^$NsO!#i^5j!#i^1j!#i^,Nw!#Rs%j!#i^6Nw!sY+!#i^O!'^b%Nx!t3&y!#i^7NyO2SNz!#i^=!'l_%N{!sn&|!#XZA!{'&SN}!#X]+~O2SO0!#M'1N{!#M'%~!#<G&O!&g'AO0!sa-uO2!|5$!#<R,~O1!&3&$!#6{b|Q!skf{QN{!#7h&{!#JN/QN~QO!&{b&!u#$!xY&~QO3!#hS7O1!#=R,y!#=R/x!#=R&O4!#=RJy!s_'!#=RfxQN!&m@&Nx!#hS6O4!#M&5!'cU%O5O2S!|T+O5!#=g$O!&it$SO!$h%%!sG/!#=g-O9Q6UQO6QO8!sJ1!s|$:!#=g'O6QO6!#=g%O6!#=g'!s=$!#=gEO7QO:!vFcO5QO!&<t&!ul%;!$rz?O9!#=jAj!#7v,O<O2SO!3R%/O=!#9A$7Q!#eU55!/m6%O>!#eU451p+04J!#eULN|!#eU3N|O2SO?!#;G0}!#;G'}!#;G,O0!s_%O?O2SO@eQ62QO@O1SOAeQOAQ6vQNy!#3yAhO!#eU0OB!#5W$!#d|2N!#7u&m!#d|$O!-Bt2NyQOBO2SO!'OA&m!#d|&O!-Bt6O!-Bt%NzO2SOFO2SOGO2SO!-Bt'OEQO!-Bt,Ny!#d|'OC!#df$OI!t8,IO2SO!#dq0NyQO!-Bi-OJQO!-Bi%!u;$!#dq2O!-Bi,O!-Bi64m!sz$D!#dq-!ul$!vP'!$rz7!3Mw$SOKQOKO3SOL!sG6!}g$MQOMO3SON!$r8$OOO!$rz0!{l$O3SOP!sh6_O2SOQQOQO3SOR!sh&SO2SOT!$rz'OLQO!'EU&OK!s:&N!$rJ+OM!$rz/!s`$!s/$PQOSQO;!s2$R!sV-Q!$rz9nQ!$qc1OKQOM!$qz4O5QOQ!$rz1OUeQOU!$rz;o!$rz-o!$rz?!'oD%OV!sT,!$rz/OWp+04^!$rz$OV!#=9$OXQO<!sT%NA!$rz4!sZ&Q!$rz&OXO1QO!$JX$!$rz'_!$rz050!#@>+O1SOY!}?9k!#4B-Z!$rz0_Q4qfFQOYQOZO!$rz1O>Q!$/++!s}5l!~>-!$rzB52!tx/!sv9m!sv/!$EK,54!$=n<!$;^5p!1PD$!$lM1`O2SO[!s;%@n!$=~=53!$@a<^O2SO\!tD;4!$nL'O]!tG,dO2SO^!sT6!2ec+!$A-4A>!$A-4gO2SO!++f,!s?+bO2SO`Q!/<H$O4SO!&j7J2!$>m&SO!su,4ZO2SO!&j7L53!$rz:cO2SO!//-&SOe!sb/!s_$O2SOfO2SOg!t41!$m>9n!#FA%Oh!$Ax@!'tr$O!/=\'OjO4QA@!u@?!#o_$!s_&k!u@4aO2SOl!v_6[!t2+mO4SO!0wT%p!$5X$Vp+04`!$rzoG!6J0%SO!2{7+!s$&SO!6dV4Oq!$Lz%Oq!#;u$r!$ru>!sg$!sM$s!$ru5!t@$!$ru/G9O1SOt!$`B%Ot!sb%uO5SOv!$ru/!zO/OeQ!x]B8!x]3wO2Q!x2'!w%'SOx!w+%!zH&!&iZ0LbO1SOy!v$+2SOz!wS5O7SO{Q!$O#-OrO2SO|O!$O#0MVO2QO|!$O#2Or!$O#@!u{$O4O2SO}O!$O#,!s^$O}!$rh<Of!$Tx+Ou!#9G$~!$rh%OwQ!$rh@Os!$rhCOmQOl!{H%!{|,!~874!#5`<_O2SP0!|a8p+04!+7]&Q@nQO]!#586O!&iW5!~6-bQ!#3@'O4SP1!#5$A!#8$&!tO+[O2SP2!#4sL4!#4s1O^QA>!tJ%3!#4f24O2SP!s'$!&At1!#4f9!/pi%SP6!#4f@!|o$SP7!#3Z&P8O4QO!3@:D!s_'!%,6&Q!#8[%SP:O!$r_,b!yu&MV!$Oh'a!$r_:O{O2SP;!$r_05!3Q]$SP<!#[X+OiO1SP=!#\E45!'I'-!$&L[OwO1SP>!s7-h!$&;=!#38&P?!$&>:!01F%SP@!sk40!sF0A!sF41!sF-!sC3!$&D'n!$&D@OkO1SPB!vL6!sX$SPC!$reK3QOwQO~!$re6P!1SD$5[QO~!x$+OtO2SPDQ1PQP<Q3cQ23O1SPE!$rh'O!5hz'!$rh&OfO2SPF!#8$$!$nC&PD!$rh$OfQ4QQOu!$rh&!t1&!$rh&!s5$Q1{Q2!#YG't!$rh-P;!/:y/54Q!#7w&!#7P6!&V;K!#;}&!&U]&!s$9SPG!#;^%P!/:Y$PH!+Nl%!$aZ$!#;$$N?!#:x%!#Pz%PIO4SPJ!#:x%!#9v:DQ!#9n/PK!uD'Q!$p/25!+6W%PLQPEO2SPMO1Q4v!{Z$O3SPN!#:F,PO!#:F/PHO2SPP!#:F1OzO2QPP!#:F2PH!#:F@!uI$O4O2SPQ!#:F-!s^$PQO!+N&;!#:F-PIO3O3SPR!+N&2Ow!yS$PN!$be>!#8--P3Q!#6VA8!#6V2SO2Q!#6'&!#5J&!#5H-Oz!#5H2!$^24POO2SPT!+Ic'P!#4F&!#31'!~r+!$Wi=!~:+!#5i'2HQ!#4=,2H!#4p$>W!~25SPUQ2!sr$PRQOw!+Ip-PR!yI+N?O2SPVQPM!}n&PR!}n,PF!zk%!}c+V!}c/PI!}c-!sN$!}c,N?Q1~!}c,!sD$!+Ih'PT!+Ih/PLQPU!+Ih0P!-^H+PL!#pF%P!%C2%!#aM%!+Ih65!+@2%PW!{i$O1SPXQ5GQPSO1SPY!+Ih0PW!#7z8o!#7:8!#7w$!sC1!$\k@P9!sl/P7!w|/!#9`1!z9&!sH/P6!xF<Z!xF&5kQPY!+Jc8!sJ$!+Jc=PXQ5n!sd$!+Jc45!+;N%P[!v?85!+&+>!sC2!$`+K!s{;2o!sC5!v]4!sF$!sH96!sH4!vq9\!vq'G!~t2!s`,SP]!+Kw6!sa$!+KwDP[!zQ&!w>$]O1O3QP[Q5t!sg%QP]!$`P/5!+'0%P^Q>iQPE!#dI/!ts5!#8m%!s+'!$`P3P^!tL%!#uB+5!'}>%P_!t/H2!t/1SP`!$`P3P_!t2$QP!4T`&!#up-58!sL$~!#:9%aO!#u{+5!+;:$!s@&b!#c}$!s;$QPE!#u{0Pb!sY+!#<3$O!'aYG5!'i|$SPc!t3&d!#u{7PdO2SPe!#u{<5!/tl%Pf!sn&g!vTB5!#9H&!#i1'SPiO2SPj!#u{1Pf!2%H$P!$d+&SPk!#nl@Pj!sa-!sC-XO1SPlO2SPm!s>/PiO1SPn!#rgdPgQP!4VrcPfQPf!#8i%Pf!xj$QPl!$`IR3Q1!$Di&1XO2O<SPoOBQPiQP!$aN&!uh$!yR&iQPn!#vt7Pk!#vt+PdO!#vt,Pc!t$%2SPp!#vtIPd!s_&Pl!w3fcQP!'$3&Pc!vF+Po!#vt'Pp!#vt45!'i@%PqO2SPr!#<6&q!#vt$P!-jo$SPt!#k{$!sG/!#vt-PuQ6UQPrQPt!sJ15O2SPv!#vt'PrQPr!#vt%P!3c+$!s1%QPr!#vtEPsQP!$g1cPqQPq!vF'!ul$w!$`I?Pu!'bW8!}o+8!}o'xO1O1SPyO2SP!0JI/PzO1SP{!$`I~!$`IX!zo$3SP|!$`IRP}!$`I=1XO2SP~O!$`I8Q0!#yr4!'[#%Q!t`%!'eZ/5?p+04X!#yrLPg!'eZ3PgO2SQ!'yv0P!,4d$6s!s0%!#yr&Pj!s_%Q2O2SQ3eQ62QQ3O1SQ4eQQ4Q6vQPd!#7pA6!#;F1Q5!#9N$6xQN!-IS$!0uE4!6@t-Q6O2!$`Z8Q7!#z\0Pd!#:S'N?O2SQ8!#z\1PdQQ5O2SQ9!sO+Q6!xb$Q:!#z\5Q!094%PeO2SQ;O2SQ<O2SQ=!#z\&Q:QQ=!#z\+Pd!'fI'Q8!'fI$Q>!#<6+PQN!/D#%Q!tl$@!'fT/PdQQ8!#zg,Q@QQ>!#=h%;!s`&!#zg-Q<!#zg+Q;!#zg55;!sz$9QQ7!#zg'!uw$!uo&7!+L10Pq!#=0$QA!x59!0HD%SQBO1SQCO1SQD!#60$Q7!#6;+{O2SQE!#Ea87O!#E~6p+059O!#]7bQ!'Hf2!#F>+!0JM'!sH43!sHC!#I'$!u-9!#I'%!sC;1!sC>!#]:&57!$`XK!v[>!zV$F!$`XLQG!+L1A5=!x6&H!$`X05!'~m%QI!y@&J!#Bf'QJ!#DE+QHO!$O\5QA!#3,+QD!~g%KO2SQ!-692Pq!#5L$Q!-69'Q!-69AQL!sa,PlO2SQ!5Ct/QKO1SQO!#?9dQAQQN!#<^hPw!#?v,QQKQQ!$'9&QO!#BU'!s=$!$`X7Q!-58,!wL+]!w,$I!#9f$QPO2SQQ!#BXIQJ!sb&!v]%R!vHdIQQI!uG'I!#B[/SQS!$`X%QQ!#B^5!'~7%QTO2SQ!4Mw&QT!#B^$Q!4Nd%Q!0D9%!sG/!#B^-QXQ6UQQUQQW!sJ15O2SQY!#B^'Q!sK$!#B^$QU!#B^'!s=$!#B^EQVQQ!/DRcQTQQ!&J_&!ul%Z!$`X?QX!#B^A:!#<]-SQ!&E</Q[O1SQ\O!$`X|!#Ar'!$`XFP|!0u@h!{W$]!#4;+]!+L695A!$`XLQE!#5S$QA!s~,A!#B%$QEO!#As0QB!#As&!s0$6!sl0!#_h$Q!&n}%!sv+QL!sn'!+L63QAO1QQDO3QQEQQG!$vq,QJQPy!#70$Q7!$`X2m!#Zb-QFO!$`X0Q^!+L6?QT!#7z%_!ue,_!$`XBQJQP{O2SQ`!#7j-QP!s<$!}a&a!|RB`!sY$R!s@/P{O1SQb!#7WeJQQRQQSQP{QQb!|s'!1Wo&1!s=%!$`X7Qa!#6_,_!#6_/T!#R6&Qc!#6\J_!w$'!#R6e!#36$QZ!#R-07O4QQc!#6N/Q!~]$d!w['1!#6A%!'#&$SQf!#6A%!sG-!#6A/gQ6UQQdQQf!sJ15O2SQh!#6A+dQQd!#6A&d!#6A+dQQd!#6AFeQQh!v1d1QQ!5bM%!ul$!$`X?Qg!#6>A;!#6>0!'#f/QiO1SQj!$`X~!$`XF!#6c+!$`X_P~!$`XK5!+&%%!#QF+!$`X%5Bp+04[!$`XL!#Dc0!+L;8Px!#6N&!s0$!$`X6Q!6\g&!sv'Q`!+L;;QJO1QPy!$`X$Q^!+L;,Q_!xr9!0;x'O1SQk!#?~$Q7!$`X757!#He,!$`,&51!$`X656!sQ70!$`X655!#Ic0P4!s4/O!+]I+P!3Q&+!$`S%o!$`S?Ql!+L1:Q_O1QQk!$`S$Ql!#jo$Q1!#iY%Q\!$`S3Q1!#j73!0,&%Qm!s\'j!$`S3Qm!#ia$Q!&fG&!#ia/AQ!#iV0A!#iV,Q!0$G%!s;$!#iV3Qn!sY+!#iVO!'i3%Qo!t3&!0$G8QpO2SQ!0$G=5!'f@%Qr!sn&s!#XdA!'~2&Q!0$L+QuO2SQ!0$L2Qr!#L~%!0$L'Q!0$LAQv!sa,!#IG$x!sK/QuO1SQy!#:%esQQx!skdrQQ!,/n&Qr!#JI/QQuQQy!sB'y!#=M'!s=$!#h]7Q!0#S,Qp!#=M/o!#=M'z!#=MJp!s_&!#=MgoQQ!&gp&Qo!#h]6Qz!#L}5!'hs%Q{O2SQ|!#66&{!#=b%}!x~&~!#=b%!sG-!#=b-R0Q6UQQ|QQ~!sJ15O2SR1!#=b+|QQ|!#=b&|!#=b+|QQ|!#=bF}QR1!vFd{QQ!$fR&!ul$R2!$`S?R0!#=eAA!#7q,R3O2SR!%I}/R!&%x$P}Q!#e_6!'N&%R5!#e_5Hp+04a!#e_LQ!/|b4QsO2SR6!#Jj0!/|b'Q!/|b-Q!/|b%R6O2SR7eQ62QR7O1SR8eQR8Q6vQQp!#3yA?!#@h-O1SR9!#5W$!#du2Qp!#5r'N?O2SR:!#du1QpQR9O2SR;!sO+!#du%R<!#du5R;!#gk%qO2SR=O2SR>O2SR?!#du&R<QR?!#du+Q!/|I+R:!#d_$R@!t8,!ta$A!#dj/QpQR:!#dj,RAQR!%~N%!u;$!#dj2R>!#dj+R=!#dj6D!sz$;!#dj-!ul$!vP'!$`S65E!$`S$RBQRBO3SRC!sG6YO2SRDQRDO3SRE!$_i$RFO!$`S0!{l$O3SRG!sh6_O2SRHQRHO3SRI!sh&JO2SRK!$`S'RCQR!'+&&RB!s:&E!$_{+RD!$`S/!s`$!s/$GQRJQR!sV%I!sV-H!$`S85EQ!$_<1RBQRD!$_S4Q{QRH!$`S1RLeQRL!$`S:5F!$`S,5F!$`S>5!']G%RM!sT,!$`S/RNp+055!+L@$RM!#=9$ROQR3!sT%Q7!+L@4!sZ&Q!+L@&ROO1QR3O!$`S-56!+L@05G!#@>+O1SRP!}?9!'[<,SRQ!+LE/56!$al$RPQRQO3!+LE0R5!t$&!s}9!'[2-!+LJB5I!tx/!sv9D!sv/O3!&7R+!4O'15P!$B<%5P!~c%RO2SRSO!4?s55PO2SRT!&5m'RU!s|'!4O62!sf$!sP,!&6<1Q1]!sH$O2QR!,1s$AQRTO!+1R,9A!sG&SRV!4O6%!s6$!4@J&RV!t+$!4O60!tC+!4O6>R!6_M$RW!4O6+!s9$!t$+WQRT!4AL15L!$RQ<!$Oy5p+03!$_k338O2SR!+Oz%C!%}a>5K!$UD;5!$Qo,!tA34jO2SRY!$Qh$RZQC!4j<54iO2SR!$TQ$O4!+OcE36!$Rb&R\!$U}33?O2SR!/DU'!+NQ,:O2SR^!/6~%O4SR_!$d7I3!$Sz'R`!ul,!v$$!$V?JK!$d493;O2SRaQC|!ta%b!sb/!s_$O2SRcO2SR!2Q61!$Ft85!'bP&Re!$VL?!sN$2SR!0{K'Rg!td/>O2SR!&X=D!sl'i!uM49O2SRjQC_O4SR!0|N%p+059QPKp+058Q!4cAh:lO1SR!4Dd'SRm!s1,n!s1'!s9,o!$O?%Ro!#3\$p!4c0;!sd$!4Vk6JQ!t=$2O3QRRO4SRq!$cS/!yk/RbQ!w|;RTO2SRrQ!w=$RhQ!vB1!yP&!/D83LaO1SRsO1SR!+P}+2SRu!vq5!4Vu1RpO2SR!2^f%!$Oy'PKO2QRv!$Oy2Rp!$Oy@!ui$O4O2SR!%pZ%!$Oy$!s^$RwO!4bp=!s+;C_QRj!yZ%R!&V=>5L!#45<7!#45=kO2SRx!{Q&yQC}QRZ!#3r6R!&dW+!/Py+bQ!}X+O4SRz!#3=A!#6N%SR!&d@+53!#33NL!#331C`QR\!tJ%|!~~3LO2SR}O2SR~!t#1l!4H8,!~_7G!yQ$S0!~_'S1O4QR]!tl?!~R%!s_&!tl+!#6Q%SS3!{%,:Q!zR%9Q!4gH9RWQRT!4Vt,99QRc!4fE0!$Y&,!5z6&O1SS4!#>W%S4!}y$S5O2SS6O2SS7Q!&O'2OQ1xf3!+Ee%!uA$!&G2$!&O74R!/9l$2SS8!&NxA!&Go/5!'s_%S9Q3cQ29O1SS:O2!&Nx$RTO1SS;O3SS<O2SS=!#@1'S>!&Nx45KQS!0l[$!sD&<QS;!&Np83!yD2!v%$2SS?!u^3QS?!&Np:!t\+!&NpG3QS?Q!uA%@!st@!&Np0!$T|0!'v;%SAQS:O2SSBO1SSCO2!sP%!v%24O2SSDO2SSEO2QS;QS;!&Np/2!&Np$2O1QSCQSEQ40Q!+Dg$2O1!#a8%AQSEQSCQIhQSBQSD!#Ou%!s2%SD!#a\/!7@:$~!ti&FO2QSB!#OT%K!s>&3O4SSG!s\&!sh%!#L8$!tv%H!&N|3S;!&N|02!ty$!vd$I!s6&E!s6$!&N|'S!vX$!&N|44!vg0!'r5%SJ!t|$O1SSK!sm%!&N`2S=O2QS@!&N`3!tG$!&N`,2QS!$iH3!$3n$!0-T%!sC3!$3n$!sC1!$Us@Ri!sl/R!,F_/!sz&3!#@Q0!sH66!sH:5GQReO1Q>VO!$3d6SLQ29!&P&%SEfE!&6v4!sH$!&P&4!yp%Ih!x\$!&US&!xh%SBQSH!xz'!yg%G!&P&/S8QIx!#3^$!&Oj,!$c|$RcO2!~L&SS!&Or%!~^'!&Or62QS!&Or2!s9$!#4[@SIO2SS!&Or92QS7!sy57!sy<S!&Or,Rc!#L$+S5O3SSOO3SSPQ5^QRcQ4Q!s<$!&Or12QS!wG%8O5SSQQ!tg/!s5$!&Or15M!#=%&!#<^,R|Q!#;-4RrQ!#:[&!#9z&SSR!#9}<!&OjJ!sD,!#Eh7!#Ek,7!$lB'SS!7[n,SS!3,k,!s$9SSU!#Ei%S!7=w$SV!&P^%!%&A4!st$!#Ei+!#F+-!tD$2O3QS5O4SSW!#Ei%!u|'!#D~2DQ!#Dn/SX!vC'QS<!$mm,SY!#Dr/SVO2SSZ!#Dr1RuO2QSZ!#Dr2SV!#Dr@!tr$O4O2SS[!#Dr-!s^$S[!$mm4!+>E&R}QS!&Q6%S8!#6/%!&Q6RC^QR!2z?%R]!#Bh>M!#ED<8!#ED=!+yD&QRhQRy!#E>7!&tU+!/ap+b!#Cp+!&P~C!#GT&!t^+4!#E8NM!#E82}QR`!uV,!#E5+MO2SS\!ua3!}&$!t,8!#E2$H!ym%]!vU,C!#E/E!s\&!&QQ&!#HC-!#E+$;!xq'u!$qg&5:!$qg:SYO2SS_!&Ps$S_!$n`,3QS9!#;38G!#;3>G!#;3MS!sl0S0!#;3=!+#%'!#;3;!sH3!#_;4!sH,!#;G:`fF!$qF-S9!#x\'!#F8%0QS!&+j%!#r@%!$qF%4QSKQ2H!#FJ%afH!$q%+4QS!+Bk85!'y9>!sC2!vfB^!vf0]!vf>H!vfDH!vfDH!vfDb!#?/%5kQSaO1!&O%6!sJ$!&Rg;!vn$5n!sd$SSc!$qd,!6XA%5!'ym%S!&Rj85I!vz?I!vzN!}0/!s{:!~'%I!vv:!w@'I!w@DI!w@DI!w@De!w@&!zB$!w;5e!w;1!$ql15!#Ge%Sd!#GX%QScO3QSdQ5t!sb%QSa!$qg0!'wA%SfQ>iQS:!#u]+ScO2SSgO1SSh!$qO3Sf!t/%!$->,!+4m%Si!so&Sh!$py3Si!s\$QShO!$->5QQSFO!$->,!7{z%!#Ko$!&RK%!s;$!#Kj%!$->+Sj!si,4O!%gkK5!'Zw%Sk!t3&!&RK8SlO2SS!&RK=5!0:v%Sn!sn&o!uX$SSp!$,e1S!&Qr-DQ2!7tS+Sq!v5/SS!29UASp!sx-!sC,SqO1SSsO2SSt!s>0hO1SS!%d=eSoQSt!skdnQS!$oO&Sn!xP$QSs!$pTR9QS!$jY&SqO2O<SSvOBQShQS!,Qj&!uh$!y8&hQSuO3eSSw!$-x4S!2;\,S!&Qz/Sk!t'%2SSx!$-xISl!s_'!2>$eSkQS!&%<&Sk!vI+Sv!$-x'Sx!$-x5!'d#%SyO2SSz!#;G&y!$-x$S{!yz&|!#|#$!sG/!$-x-S}Q6UQSzQS|!sJ15O2SS~!$-x'SzQSz!$-x%S!13\$!s1%QSz!$-xES{QS!,Z/cSyQS!$4[&!ul$T0!$pW?S}Q6\QSgO1ST!$-O&!}i$T!$o~~!$o~W!z>$3ST3!$o~RT4!$o~=SqO2ST5O!$o~8T6!$1E4!/v3%T7!sb$!%jr0Xp+051!$1ELS!&QI4SoO2ST8!$1E+S;O2ST9QJr!#Br$T:!$1F'Sp!s`%T8O2ST;eQ62QT;O1ST<eQT<Q6vQSlQSh!#81$!/b;'S4O!/b;,HrO1ST=!$oE:T>!$1N0Sl!#9&'S4O2ST?!$1N1!t@$O2ST!#KA&TQT=!x%%A!$1N5T@!u:%SmO2STBO2STCO2STD!$1N&TAQTD!$1N+S!&Py+T?!%j{$TE!#:e+PQS!8Ar$STFO2STG!%k-/SlQT?!$1Y,TGQTE!#<?%T!s`&!$1Y-TC!$1Y+TB!$1Y6T!sz$@QT>!$1Y'!w9-T>!&:`,!#3<$S:O2STHQSc!#4O$T>!#4Z+{O2STI!#Bs8P!#B/7p+05R!s>/!&PUh5P!#CG;6!sHD3!sHC!#FV$P!#FV>!sC;1!sC>!$o7'P!$o7L!vt=TO2STJ!$o7LTKf0fH!&Pi=5V!xO&L!$o71!'of%TM!y2&N!#A`'TN!#Bf+TLO!$^;5TH!|{&!6>d2SyQ!#B%1T!6>dATO!sa-sO2STQQ!#AafTHQTQ!#:vhT0!#>6,!#@p%!#@V24O4QT!6>5,!vm+]!vN$M!#8@%RO2ST!6>8JTN!sb'!v6$!->@cTMQTM!#=<%TM!#@\/STU!$nX%T!6>>55!'g'%TVO2STW!xs'V!#@_$T!+gJ$ST!xx$^Q!sG/!#@_-TZQ6UQTWQTY!sJ15O2ST[!#@_'TWQTW!#@_%TW!#@_'!s=$!#@_ETXQT!&SUcTVQTV!vI'!ul$\!$nX?TZQT1QT!$mr|!#?f'!$mrFT3!&OLg!zq%!$mr+T]!&OL95Z!$mrLTI!#46$TH!s~,H!#?u$TIO2O2eQT9Q!#?T,!sZ%!#\&$T!+Gm%!sd+TO!s\'!$Zr3TH!#T,&TIQTK!#;X'=QTN!#;M%VQT>!$m`15F!#V^-TJO!$m`0T^f1!#6m7!$m`$TV!#6K%!$m`+T!$m`CTN!#6K%!$m`/TR!#6C-!$m`AT`!sY$T!#68hNQTTQTU!#5@95O4QT!$m9,T!$m9/TV!#Np&T!2s1JT_!s_'!#Npe!}o%T\!#Nh07O4QT!2rv0T7O2STc!w4'!0n=%T!1;;$STe!#4z%!sG-!#4z/fQ6UQTcQTe!sJ15O2STg!#4z+cQTc!#4z&c!#4z+cQTc!#4zFdQTg!v1d7QT!0n=&T7!$m9ATf!#4w$!$lS~!$lSD!#5D+!$lS_T5!$lSL!8D^%!#Ms+!$lS&[p+054!$lSL!#B#0!&N,/!#5/3!$lA'T!$lA&!sd'T!$lA7=Q4rQTN!#5/&7}QT!$lA+>QT_!#5/%WQT>!$kx8P!#EN,!$kM'J!$kx7O!sQ7I!$kx7N!#FL0S\!s4/R}!s40c!s{0sp+05H!$k}?Thf2fH!$k}1>!v$$_!v$'3PQTh!#e,$!~%$!#d/%!$k}2T7!#de3!+3N%T!#de,!$k}2T!#de?Z!#de1Z!#de,T!#de&Z!#de6Tj!si,!#deN!'Xc%T!#de%T!#de8TlO2ST!#de>!'`\%T!#de%T!#de%T!#de2Tn!#IK3!-v]ATp!sa-sO2STr!#:9hoQT!+:fcTnQT!#d-&Tn!#G,/!#;992O4QTq!#;9,!#c'/T!#c''Ts!#;9Jl!s_'!#;9fkQT!#c'&T!#c'7Ts!#IJ5!'FJ%TtO2ST!2w+&Tt!#;N%!2wq%Tw!#;N%!sG-!#;N/xQ6UQTuQTw!sJ15O2ST!2wq+TuQT!2wq&Tu!#;N+uQT!2wqFTvQT!1r:cTtQTt!vF'!ul$z!$j}?Tx!#IJ%T4Q!#_x6!0C]%T{!#_x5ap+05!0C]MT!#_x4ToO2ST|!#9-4T!#_e&|O2ST}!#_e$}O1ST~eQT~Q6vQT!#[R&]Q!#_/2T!#_/&]!#_/$U0!#_/1T!#_/%U!#57&]!#_/&U2!#_/5U1!t\&mO2SU3O2SU!s}$5!#_/&U2QU5!#_/+T!#_/+U!+|]$SU6!t8,FO2SU7!#^|/TlQU0!#^|,U7QU6!#6V%]!#^|5U4!#^|+U3!#^|6]!sz$1!#^|-!vP0!$iW7^!$iW$U8QU8O3SU9!sG6YO2SU:QU:O3SU!+>>%U!05'%!sT+!zF$O3SU=!sh6_O2SU>QU>O3SU?!sh&@O2SUA!$iW'U9QU!2nb&U8!s:&!+>P,U:!$iW/!s`$!s/$=QU@QTz!s2$?!sV->!$iW9^Q!$h@1U8QU:!$hW4TtQU>!$iW1UBeQUB!$iW;_!$iW-_!$iW?!'O{%UC!sT,!$iW/UDp+05NfF!yj$C!#:k$UE!#AA%_QT>!$iW&H!$iW'!sZ&Q!$h/&UE!#?0%!$iW-O!$g]1`!#=p+O1SUFQScfH!$i6-OQ4qfGQ!s@$O!$i6%!&Iu&T{Q!#~Q-!$hp3I!t90b!t9/!st+!$Q8&!#BV'cO2SUG!$QE96Q1DQ!4Dd%U!$,I$1SUI!$QM%UI!~2%JO2SUKO2SULQ!$QM72f0Q1p!$B^/!$QM%!&%R&3UO2O2SUM!'yBN5!'Q`%U!&}F$=O1SU!#EH$!t%%3TO2SUPO3SUQO2SUR!$QK'US!$QK5cQUKO2O2Q!sD%!'x$D!sc/d!v+%2Q!t>%T!u<7!tO,!'x:<5!'S<%UUQUOO2SUVO1SUWO!'x:45c!tA$SUXO2SUY!tI$QUP!'x::UWQUY!'x:+UYQUWQIhQUVQUX!#6Z%!s2%UX!#Es/c!tj$~!t]&ZO2QUV!#69%c!s>&3O4SU[!#6Z&!sh$!~u&!tj$\!$P<3UP!'x:2UW!vX&]!s6&Y!s6$!$P<'UQQ!'x:D5!'Nx%U^!t|$O1SU_!sm%!$P<2URO2QUT!'wv5UY!zi%!'wv&U!,YA85^!#ls>!sC1!$4KL!s{:!#pV$!sC1!$4K4^!$4KC^!$4KC!sH3!u1>!s/6!#P<&SaQ!4$#3U`O!#NV3O3SUaQ2=Q>OQ1pQUY!&1`$!$5F0!sH$!&$4'5Z!sE$gQ1pQD;!s8$!{6%!{E%h!z=$V!{6'X!s5&U\!z['!{H%[!$Qu/!|c'!#4:%UGO2!~i&SUb!$Qh%!~{&!'z\8Ub!#551!s9$!#4{@U]O2SUc!$Qh81QUL!sy5L!sy<!sn%!$D`$UG!$Qh+UJO3SUdO3SUeQ5^QUGQ4Q!s<$!$Qh11QUe!wI$MO5SUfQ!tg/!s5$!$Qh2e!$I#<!s+$F8!$H}'3QO2SUg!$pD1VO2SU!$iu?d!$KW<O!$KW<!8T:'SUi!t<,UO2SUj!sT6!8UF+!$w3F!4SS'Uk!$LB'!/b\+bQF9!s[6!4W/&SUlO!$L]F!s_+P!s_+!+B-+5K!$LjNd!$Lj1FP!t56!4RA'UnO!$M,5dO2SUo!$M,R_O1O2SUp!x',!/rn9!#5V/!s\&q!t~'!tr+RO2SUrQFO!#HU&SUsp+05RQ!$U#$Q!,uxX!$XA'!$w-=!sG':eO1SU!$VJ%SUuO1SU!3lE-U!9g}0!s$6SUx!$XO%U!-EY$Uy!/oA;!st$!/oA/4FO!/o<,!tI$2O3QUJO4SU!-FE&!v4'!xs&!#CO0RsO1SU!7Sq+2SU|!v['QUQ!$X\,U}Q!$X\-UyO2SU~O!$X\0SXO2QU~!$X\2Uy!$X\@U!-EG'V!-FA%!$X\$!s^$V0!+&l<UoQUdO3!#4U$!#>O%!$X\RFOQUr!{r&7!|H?e!#4'<P!#4'=!,r9'UhQUi!#3[6U!+&f43Y!sx,bQFPQ!}?%!#3/C!#6R25L!~zOe!~z2UjQUk!~_7eO2SV1!~_S!0@V$V!v_-F!6=LD!s\'3!#4_'9Q!#64&!$Xf$S!x{&SX!$Xf'R!$Xf:U}O2SV4!$Xf$V4!+&[/U!']J4~!#40'!#C]:_!#C]MUq!sl/Up!#C?=!'dK'!sH46!sH:!#C?4!sH,!#BG9V5!+'_0U!#mz+!#MV%0QV!&=L%!#`%%!+'_'U_Q5GQ3UO1SV6!+'_0U^!vf9!'^}>!sC2!vfAV3!sl/V!#G#>`!vfD`!vfD`!vfD7!#F/%5kQV6O1!&G?6!sJ$!&KI;!vn%n!sd$SV8!++R45!'_Y%V!$`J9a!vz?a!vzN!}0/!s{:!~'%a!vv:!w@'a!w@Da!w@Da!w@D:!w@&!zB$!w;5:!w;1!++~9V9!#P&%QV8O3QV9Q5t!sb%QV6!$Xf0!'],%V;Q>iQUO!$Xf+V8O2SV<O1SV=!$Xf3V;!t/%!#s#,!'r&%V>!so&V=!$Xf3V>!s\$QV!,X'&!#T2/iQUZO!#s#,!09Q%UOO2SV?!#T<%i!#T<+!#s#+V?!si,IO!%_~L!'@c%V@!t3&A!#s#7VAO2SVB!#s#=!4Eh%VC!sn&D!uX$SVE!#s#1V!-NW$!uv,SV!0gJAVE!sa,!sC-HxO1SVGO2SV!#l//V=O1SVI!#p:dVDQVH!skdCQV!5U[&VC!x9$QVG!$XOR=QHxQIJO<SVJOBQV=QV!&'}&V!4^7%11!s=%O3eSVK!#tB4V!0iI,V!%|Z&!{-%@!-SY%SV!86<JVA!s_&V!0kmeV@QV@!uD'@!vA+V!7U~+V!86655!'IL%VMO2SVN!yw&VM!#tB$V!$D[$SV!{%$^Q!sG/!#tB-VQQ6UQVNQVP!sJ15O2SVR!#tB'VNQVN!#tB%VNO!#tB&!s=$!#tBEVOQV!&1ccVMQV!$B1&!ul%S!$XG?VQQ6\Q!#4l$T!xh'!}J$U!$XG~!$XGV!-kp%VV!$XGRVW!$XG=HxO2SVXO!$XG8VY!#wM36!0$u%VZ!#4R$!%bf-6!$nK%!#wMKVD!%bf3VDO2SV[!%bf/3UO1O2SV\Q6s!#BX%]!#we'VE!se%V[O2SV!7X^$V^O1SV_eQV_Q6vQVAQV=!#7o$!$XL'UIO!1;a76QU!-qH,SV`O2SVa!$Xc8Vb!#xZ0VA!#9#'UIO2SVc!#xZ1!tW$O2SV!&IS&lQV`!xE%e!#xZ5Vd!uQ&BO2SVfO2SVgO2SVh!#xZ&VeQVh!#xZ+VA!%c3'V!/XN$SVi!#:b+PQU!7YP$SVjO2SVk!%c>/VAQVc!#xe,VkQVi!#<<%l!s`&!#xe-V!6/c,Vf!#xe6l!sz$dQVb!#xe'!wP-Vb!+&^0VM!#;\%lQV8!#4k$Vb!#4v+{O2SVm!#Bp8h!#B+7p+05!3qF-!$Xcjh!#CD;6!sHD3!sHC!#FS$h!#FS>!sC;1!sC>!$Xc'h!$XcL!vt=lO2SVn!$XcLVo!+&N-!&Ht6!7q}$SVp!$Xc1!'UO%Vq!y2&r!#A]'Vr!#Bc+VpO!$I>5Vl!|{&s!#B=2M!#B=3!+F_AVs!sa,!#B,$uQ!#AuglQVu!#;:hVS!#>R,!#A4%!#@r24O4QV!+E7,!vm+!#@r$q!#8\%vO2SVw!#@uJ!#Jg$q!v6&!%|rcVqQV!$tw&Vq!#@x/SVy!$Xc%Vw!#@{5!'Ll%VzO2SV!+DS&V!+E@%V!+E@%V!+E@%!sG/!#@{/~Q6UQV{QV}!sJ15O2SW!+E@+V{QV!+E@&V!+E@+!s=$!#@{F|QW!+E@cVzQV!+E@&!ul$W1!$Xc?V~QVTQVUQ!$Xcz!#@&'!$XcFVV!&GWg!zq$W2!~>+W2!&GW962!$XcLVm!#46$Vl!#3v+l!#@9$VmO2O2eQV\Q!#?k,!sZ%!#\#%!4-2&!sd'Vs!s\'!&7u3Vl!#T&'mQVo!$m=,Vr!#;M%nQVb!$Xc2!+_x/VnO!$Xc0W3!+$w-!&GE3Vz!#6K$W!,wZ+W4!$XcBVr!#6K$W5!#6K-Vv!#6C,W!1G+AW5!sY$x!#68hr!sp$y!#5@95O4QW6!#5@+!ub+!#5@$z!#O4&W7!#5=IW4!s_&!#O4g!}o$W1!#O+07O4QW7!#5//VZO2SW!2G5&V!/{D%W!2Gz%W!2Gz%!sG/!#4z-W;Q6UQW8QW:!sJ15O2SW!2Gz+W8QW!2Gz&W!2Gz+!s=$!#4zEW9QW!2GzcVZQV!/{D&VZ!$XcAW;!#4w$!$Xc~!$XcD!#5D+!$Xc_VX!$XcK6!7qz%!#N7+!$Xc%63p+05L!$XcL!#B#0!&F8/!#5/3!$Xc'W3!#5/&!sd&W5!+#X;Vr!#5/&7}QW3!+#X,W4!#5/%oQVb!$Xc8h!#EN,!$X8'b!$Xc7g!sQ7a!$Xc7f!#FL0V1!s4/Uo!s40G!s{0sp+05`!$Xc?W=!+#7:W4!v$'3PQW=!#e&$!~%$!#d+%!$Xc2VZ!#db26!'q7%W!#db,!$Xc2W!#db>62!#db062!#db,W!#db%!s;$!#db3W?!si,!#dbM6!'8K%W!#db%W!#db8WAO2SW!#db=6!'<y%W!#db%W!#db%W!#db2W!#db3W!#dbAWE!sa,VGO2SWG!#:9gWDQWG!skdCQW!#dB&WC!#G,/!#;992O4QW!#cG,W!#cG/W!#cG'W!1MjJWA!s_&!#;9fW@QW!#cG&W!#cG7WH!#IJ46!':]%WIO2SWJ!x\&WI!#;N%!-?J$SW!/_'%!sG/!#;N/MQ6UQWJQWL!sJ15O2SWN!#;N+JQWJ!#;N&J!#;N+JQWJ!#;NFKQW!&pacWIQW!#i,&!ul%O!$Xc?WM!#IJ%VWQ!#`<6!/w/%WP!#`<59p+05R!#`<LW!#`<4WDO2SWQ!#9-4W!#_|%WQO2SWReQ62QWRO1SWSeQWSQ6vQW!#[R%65Q!#_/2WA!#3L'U!u{$T!#_/1W!#_/%WU!sO+!#_/%WV!#_/5WU!t\&BO2SWWO2SWXO2SWY!#_/&WVQWY!#_/+W!#_/+W!33_%WZ!t8,jO2SW[!#^|/WAQWT!#^|,W[QWZ!#6V%5!#^|5WX!#^|+WW!#^|565!sz$U!#^|-!vP0!$Xc666!$Xc$W\QW\O3SW]!sG6!|A$^QW^O3SW_!$Wy$W!+Uf%!sT+!zF$O3SWa!sh6_O2SWbQWbO3SWc!sh&dO2SWe!$Xc'W]QW!-d@&W\!s:&_!$X3+W^!$Xc/!s`$!s/$aQWdQWO!s2$c!sV-b!$Xc86!6%l3W\QW^!$Wc4WIQWb!$Xc1WfeQWf!$Xc:67!$Xc,67!$Xc>6!'G,%Wg!sT,!$Xc/Whp+05f!'|i$Wg!#:k%i!#AA$67QVb!'|i4!sZ&Q!'|i&Wi!#?0%!$Xc-g!'|i068!#=p+O1SWjQV8!'|H/5gQ4qfFQ!s@$O!'|H1WPQ!#~N-!'|&@6:!t9/!st+!$FS%6<!$6l<!s+$!/er,3hO2SWk!$@51!yl$!/WS>6;!$9N<f!$9N=!'|t&SWmQJ!sG7YO!$FFN!&:i'Wn!$:+'!/Xv+bQHcQJ!/9A&Wo!$F-J!46:'Wp!tg,b!$:2M6;!$:21I8!t56!44m'Wq!to%r!$:P16;O2SWsO2SWt!tB1!$:SA6!7PC$W!,`N&SWvO4Q!/k|9!#hG-!s_'wO!$F72iO2SWxQI!tw$yO!$:f'iQ!$BZ$h!/eau6R!#rl,W!7_N3SW!8p|3SW|!$Ep%W|!#:1$}!'z}>!sg$!sM$~!$F95!t@$!'z}+6S!$ae%!6qT%X0O5SX1!&>H/!yz/WrQ!w}5!w8/31!w8,X2O2Q!wl'!v~'SX3!w%%!yq&!%_V,!$F|/X4!wH5O7SX5!$F{/W}O2SX!+AK$!$F{+U|O2QX6!$F{2W}!$F{@!un$O4O2SX7O!$F{,!s^$X7!'zh<Ws!$U++X0O3O3SX8Q!'zh$X2Q!'zh@W~!'zhCI4QW!&>2$!{V-!}Y7<!#4o<g!#4o=!+'e&QWlQWm!#4T6Wp!#49'!/?7+bQI8Q!~F%O4SX9!#49A!#7725c!#4+N<!#4+1JAQWn!tG%:!#3i2<O2SX;O2SX!#9'1!#3iB!0;E$X!/di'X>!#6z/!s_8n!s_-!/di+!#7J$SX!/di-5j!$MC&|!$GF'i!'z9:X5O2SX!/di16;!#u-$X!'vZ,WuO1SX!/di568!#zKt6!'K7'SX!/d93!#zN&!sK'SXE!#zQ<!sK,F!#zT9!#3L$O1SX!/cn2!#zW$!sF,!,KF,X!s7$!%WS3!#zN&66!#zN@WwO1SXJ!vk6!$rs$X!46PL8QX2QX8!'zX6X!$nL$5[QX8!xG+6SO2SXLQ1PQX!/e1$8O1O!'zU&X!:$W3WsO2SXM!#7`$!$oV&X!46P%WsQ4QQX0!'op&!t-&!'op&!s5$Q1{Q28Q6Z!'zM+XA!'zM/6<Q!#7T&!#756!$ZhK!#;T'!&4-<!$to$SX!9nj,SX!:-N2!s$4SX!#;?$GQX!&_E$XQ!$ZS;!st$!&3|8!tD$!#;[+V`!#;[%!#Oi%XRO4SX!:Kr%Q!#:^:!s%'2rO1SXTO1SX!6<l'SXVO2SXW!vb'Q!$s`26!'g1%XX!xh$>O1SXYO2SXZ!'{s$X2O1O3SX[!#;Q-\!#;Q/XQO2SX]!#;Q1X4O2QX]!#;Q2XQ!#;QA!:B%'X^!#;Q-!s^$X^!'{s<!#;Q/!&aC$X_Q!'{s1X!#7n$X[!$[l>!#9F-X:Q!#7q4!#?]4!#7+%`O2Q!#7`&!#7#&!#6}-X4!#6}2!$WE4X\O2SXa!'{n'X!1A~&!#4;'!#3|'!$O,=!#3P'!#7F'2HQX!%PQ/!#5z,!#6P'!$r-G!s/+!$r7,!sJD!5ub=V6Q!5t02!s$1SXb!s=9cQ2>Q>OQX_QX2!'}f-X_!{D+V`O2SXdQXZ!#5#&_!#5#+XM!|y%!#4t'd!#4t/R!#4t,!sN$!#4t+V`Q1~Q2!4qP&!sD$!'}f'Xa!'}f/XXQXc!'}f0XX!#fq'!}0&0QX!,'5%!#`|%!'}f66!'i@%XeQXY!#8f$fQ5GQX`O1SXg!'}f0X!47k86!'XH>!sC2!$V#@X!+7m/X=!yt/!#<b1!'Z'2!$Ua36!'Zo<8!sH4!x~;h!x~&5kQXg!'~F8!sJ$!'~F=XfQ5n!sd$!'~F46!'Xy%Xi!vw98!vw?8!vwN!s{&n!s{>!#De$8!vs:!w='8!w=D8!w=D8!w=Dj!w='G!#5k/!tk&SXk!$^L6!s\$!'~eDXi!{P&!w]$kO1O3QXiQ5t!sg%QXk!$Z</6!'Vi%XlQ>iQXYQ!'&[8!tn$!4R_%!s+%!$ZO3Xl!tG%!#tk,!'l0%Xm!t&E:!t&/SXn!$Zx3Xm!t,$QXnO!#u<5@!sL$~!sI$SXoO!#uG,!0H,%!s@%p!#eo%@!sS&!#uG/Xp!sY+!#?6$!#uGI!';;%Xq!t3&r!#uG7XrO2SXs!#uG=!4@s%Xt!sn&u!vO?=O1O2SXv!vR,wO2SXx!#us1XtQ=[O2QXw!vU&SX!,[JAXx!sa,!sC-=[O1SXzO2SX{!s>/XwO1SX|!#s-dXuQX{!skdtQX!%J8&Xt!xe$QXz!$[WR>Q=[Q>;O<SX}OBQXwQX|!s{'!+SR%11!s=%!'<o7Xy!#w3+X!$A`/Xq!6A@%SX~!#w3IX!~5%qQX!4AQeXqQX!$AZ&Xq!v>+X}!#w3'X~!#w35!'DM%Y0O2SY!t~%PQY0!#w3$Y!yo&Y3!#m`$!sG/!#w3-Y4Q6UQY1QY3!sJ15O2SY5!#w3'Y1QY1!#w3%Y1O!#w3&!s=$!#w3EY2QY5!vFcY0QY!0gb&!ul%6!$[T?Y!5te9!}b%!/n/$Y7O1O1SY8O2SY9!'<m-Y9O1SY:!'~I~!'~IX!6a5%Y;!$\$RY<!$\$==[O2SY!7bY9SY>!#zj4!/gu%Y!sb%!#zj0Gp+05`!#zjLXu!#zj3XuO2SY@!$\$/X!2V5'X!2V5-Xx!s_%Y@O2SYAeQ62QYAO1SYBeQYBQ6vQXr!#7^>>!#;//YC!#97$6xQVaQ4!$\C,Uu!yD%D!&5n:YE!#|$0Xr!#:,'V`O2SYF!#|$1XrQYCO2SYG!sO+Y!8Wk$YH!#|$5YG!u`%XsO2SYIO2SYJO2SYK!#|$&YHQYK!#|$+Xr!#|$'Y!2pt$SYL!#;h+PQV`!s<&MO2SYN!#|3/XrQYF!#|3,YNQYL!#=B%C!s`&!#|3-YJ!#|3+YI!#|36C!sz$GQYE!#|3'!uw$!uo&E!'~50Y0!#<b$YO!wy6!0GT$YPO1SYQO1SYR!#5j$YE!#5u+{O2SYS!#EK8?!#D_7p+06!3p<-!#a-j?!#Ew;6!sHD3!sHC!#I-$!uG9!#I-%!sC1Y!$[i3!#`o'?!$\?K!v`>!{7$T!$\?LYU!'~5A6E!x;&V!$\?06!'Q;%YW!y@&!#QG+YX!#Cw+YVO!$Lr5Y!${<,YR!~X%!sk$Z!#C51Y0!#58$YY!#C5&Y[!#;5AZ!sa,XzO2SY!/pK/YYO1SY!/pKeYOQY\!#<EhY6!#?],QYYQY!,Y{&Y!/oZ+!s=$!'~57Y[!#B<+!wL+]!uy$W!#9R%^O2SY!/o]JYX!sb&!v]%`!u[dWQY!2MK&YW!#BB/SYa!$\v%Y!/oc56!'I7%YbO2SY!&#r&Yb!#BE%!&$_%Y!&$_%!sG/!#BE/fQ6UQYcQYe!sJ15O2SY!&$_+YcQY!&$_&Y!&$_+!s=$!#BEFdQY!&$_cYbQY!'t@&!ul%h!$\v?Yf!#BE>B!#<I+SY!'np/YiO1SYjO!&7<|!#AY'!$]WFY;!$]Wg!{R%k!#46+k!$]W:I!$]WLY!4L1%Y!/T^+YO!#Ah$YSO!'n`0YP!#AZ&!s0$6!sl0!#`2$Y!+^r&!sv'YZ!sn'!'~03YOO1QYRO3QYSQYU!$rC,YXQY8!#7'$YE!$]i165!#ZL-YTO!$]i0Yl!'~0?Yb!#7u%m!ue,m!$]iBYXQY:O2SYn!#7e-Y^!s<$!}\&o!|MBn!sY$`!#7R/:O1SYp!#7ReXQY`QYaQY:QY!4hN&!t#$!#6Z%:QYp!'~07Yo!#6Z,m!#6Z/b!#Qp&Y!1vPJYm!w$'!#Qpe!#31$Yh!#Qh07O4QY!1vH0Y?O2SY!+P>&Y?!#6<%!+Q'%Y!+Q'%!sG/!#6</uQ6UQYrQYt!sJ15O2SY!+Q'+YrQY!+Q'&Y!+Q'+!s=$!#6<FsQY!+Q'cY?QY!:^{&Y?!$^8AYu!#69>C!#69-w!#69/wO1SYx!'~'~!'~'F!#6^+!$^q_Y=!$^qL!4gQ$!#Q$,!$^q&J!$/9$!$^qK!#DY0!'~'8Y7!#6I'7!'~'9Y!,?E%!sv+Yn!'~';YXO1QY!$_'%Yl!'~',Ym!xm6!4gq'SYy!#?o$YE!$_G76?!#HV,!$^t&69!$_G66>!sQ78!$_G66=!#IT0X;!s4/W!-RP+X!4=a267!$_B?Yz!'}~:YmO1QYy!$_B$Yz!#j0$Y?!#hw%Yj!$_B3Y?!#iU3!'o~%Y{!s\'x!$_B3Y{!#i+$YxO!#i+5IQ!#hy0I!#hy,Y|!#R]%I!#hy6Y|!sY+!#hyO!'Is%Y}!t3&~!#hy7Y~O2SZ0!#hy=!'G?%Z1!sn%Z2!#XA>!'Yi$Z3!#XD'Z4O2SZ5!#Lj1Z!#\^$QZ4!#<3&Z!$rvAZ5!sa,XzO2SZ!3-%/Z4O1SZ8!#9rdZ2QZ!1E2cZ1QZ!+6^&Z1!#J5/QZ4QZ!/D8&Z8!#=>'!s=$!#h07Z!$tP,Y~!#=>/}!#=>&Z9!#=>J~!s_&!#=>g}QY!3>W&Y}!#h06Z9!#Li5!'J?%Z:O2SZ;!y'&Z!,v7%Z!$sx$SZ=!#=S$!sG/!#=S-Z>Q6UQZ;QZ=!sJ15O2SZ?!#=S'Z;QZ;!#=S%Z;!#=S'!s=$!#=SEZ<QZ?!x}d:QZ!,v7&!ul%@!$`=?Z>!#=V>I!#7g'ZAO2SZB!#=Y-Z!+H#$Y<Q!#e26!'+\%ZC!#e25Pp+05!0:KMZ2!#e23Z!w_$D!#;3/!~i$2Q6s!s0%!#;3&Z5!s_%ZDO2SZEeQ62QZEO1SZFeQZFQ6vQY~!#3o>GO!#e2-ZG!#5H$!#dW2Y~!#5c'V`O2SZH!#dW1Y~QZGO2SZI!sO+!#dW%ZJ!#dW5ZI!u,&0O2SZKO2SZLO2SZM!#dW&ZJQZM!#dW+Y~!#dW'ZH!#dA$ZN!t8,MO2SZO!#dL/Y~QZH!#dL,ZOQZN!#8m%L!#dL5ZL!#dL+ZK!#dL6L!sz$I!#dL-!ul$!vP'!$aY7!<1'$SZPQZPO3SZQ!sG6!}]$RQZRO3SZS!$`o$ZTO!$aY0!{b$O3SZU!sh6_O2SZVQZVO3SZW!sh&XO2SZY!$aY'ZQQZ!+UE&ZP!s:&S!$a%+ZR!$aY/!s`$!s/$UQZXQZ@!s2$W!sV-V!$aY9MQ!$`B1ZPQZR!$`Y4Z:QZV!$aY1ZZeQZZ!$aY;N!$aY-N!$aY?!'<O%Z[!sT,!$aY/Z\p+06=!'}o$Z[!#=&%]QZA!sT%YE!'}o4!sZ&Q!'}o&Z]O1QZAO!$aY-6>!'}o06O!#@/+O1SZ^!}:6!4Gu'SZ_!'}j/6>!$bm$Z^QZ_O!'}j1ZC!s{&!sx6K!~4+!'}eB6Q!tn/!sq6!4L`'O!&<4+!sF%1PQXVQ2!9><E!$Cr,Z`O2SZa!&8]'40Q1AQZaO!%v&&XWQ5DO3SZbQ:_!t/+!'{i&ZbQZa!'{i16T!$S_<!s+$!/Rw,4@O2SZ!5c:14EO2SZ!5u3>6S!$V:%SZe!$V=46>O2SZf!$Rg7p+06!$TE&SZgQM!1LC561!sz+O4SZh!$d4C4>!sx+i!$Vy'!/G:+bQLLQM!9_K$Zj!&'<K4!$TO&SZk!tj,:!$W-NS!$W-%SZ!'R{'L!1Hw54!$VB'Zm!vh,!#LJ+SO2SZn!$Z22!$FS6N!#GN$!&'k,!$W`6!sL&!&'Y,!/YF9!s\'n!s\-!&'Y34AO2SZr!/#T%O4SZsO4p+06AQXWp+06@!&'Y@!'\_-!$dZ4D!s2@!s++!+zF,!s$=SZ!1K64Z!1K6&Z!1K6$ZvQ!9Dq<Z!1K5%Q4DQ!9Da5!u7'!4B<-!t5'wQ!9D\$Zw!t5%xO2SZy!$dj/!s+%Zh!wB&ZaO2SZzQ!zq'ZsO4SZ{!vx%!#3[4!v?0!tX'!<<o:SZ|O2SZ}!we5O7SZ!1K'0ZvO2S[!1K'2XWO2Q[!1K'3Z!1K'A!ui$O4O2S[!$0f$!$P:%!s^$[1O3dQ!9D@:!v7,bO2!v40!v1%!#6-+!9D@&ZxO3O3S[2!u]7O!9D@,!vt'!sPBZ~!9D@ULjQZ!&-#%!|t,!#336T!#6R&[3!#6R5?O2S[4!}\8p+06!&&F'ZdQZg!}=$[5!9De2Z!&:J+!/2c+bQLnQ!#3~$S[6!#5tC!#8{%S[!1Kz+6;!#5jNT!#5j&[8!u&'M\QZi!#5O6TO2S[9!#5OF!$ZN$!#5L?!sI$S[:!#5L,!5u1D!s\'!/Y=&!#9A+O4S[<!z:%B!yO&A!'~7:ZbQZaf0O5Q!9Dg=[5QZzQ!wI'!t&+!#q5$!t%:JQ[2QZ}Q:~QXVQZ|Q:fQZ!-3j&Z|O2!9D_$Q;1Q1xQ1!9#U&!8v<&ZaQ[9!yt$!95?$4Hp+04Gp+04F!xG$!<03-6R!-Cy$Ep+04Dp+04Cp+04Bp!1sW%4@p!1i:$y!zO$Q[8Q3IQ[;Q[3!7|c%[:p+06!sk$>p+04=p+04<p+04;OO!vg%;DQZaO1S[=!ul83S[>!uo$a!ya%Z~g03RKQZaQZ!wu$>!u?&!u:+!t}$6:Q2xQZo!u0A!tf$!u5&2QZlQ3IQZqQZe!u5&Zpp+061!u02p+04!uN$!{q$@f!xx$Cp+06Qf=!#ai$f2!=-v-!sF$!#sw-!w#+Q!#cJ$!#bj,4ep+05hOVQ10Q[!+%Y$!x'-!s`+UO2S[?!tO$!uw&Ip!x=/6<!uw$n!v40!v%9!uw&4!}k0!<Ii96!#wd$!sP2L!sP%!8&F2!sS%p!%Ig%!w5&!vk,!xp%CQ!xh%BQ!9WR1[@Q!8{\,6Wf0!#GZ%a!&O^%[=QZag03SlS[AQZ`!#m}3!9@7l!$@$$Z`O2S[B!#}KG[B!9@BSZ`O2Q1`QZ!'1@$!9E',6MO3!=\`%A!}y$=!&Xk%!s4$1!80a+6X!yA6WO2S[C!w&&!yA$Kp+04J!yK'6>Q2xQ!yc$!~m2!yK4!yA&6!xo0W!#8-'D!yD3R!#6J$E!sV3!#;=%F!yJ6!sY&!{&$5p!}f6OOS[!|a$!$$6%DQ2{f6!#39-!#Mp&!&cw26VO2S[I!+6>;16Q1!'zv-[J!$lX%[JO2O3S[KO2S[LO2S[!1U7&!&Tk16!+6C36!+6C4[!$9P$2S[N!&cyA6!#Q_/!'A=%[OQ3cQ2;O1S[!'&n$IW!sz$S[QO3S[RO2S[S!&cv'[T!&cv46VQ[!}j%!sD&<!sj$9O1S[U!+6K8!xa3!v1$2S[V!uf3Q[V!+6K:!td+!+6KG6Q[VQ!uI%W!st@!&e%05!vR0!'K,%[XQ[PO2S[YO1S[ZO2!sP%!v12JO2S[[O2S[\O2Q[UQ[U!&e%/5!&e%$5O1Q[ZQ[\Q!+6K'!1]=%!#4E$\Q[ZQIhQ[YQ[[!#`Q%!s2%[[!#r%/V!tv$~!ti&]O2Q[Y!#`0%V!s>&3O4S[^!s\&!sh%!#>%$!tv%_!&e53[U!&e505!ty$UO3S[`!s6&\!s6$!&e5'[RQ!&e577!vg0!'[G%[a!t|$O1S[b!yJ$I!$eZ$!&e:1[SO2Q[W!&e:3!tL$!+6P,5Q[!33H86!4Wu3!sC%!$Cu$!sC1!$e}L!s{:!#4#$!sC1!$e}4Q!~t$!sH76!sH:!u+,8!sH:!$qo>!$q]<!$r%d!tn31!uw/>S!#{\4!s$CS[cQ2;!+93%[\!'tk6!sH$!+934!|X%Ih!{D$!%LC&!{P%[YQ[_!{b'!|O%^!/b7>[9!#6W&dQIx!s5%!&fa3[IO2!#5T%S[e!$s@%!#5f%!&fa65Q[e!#5:1!s9$[d!#7c>[`O2S[f!&fa85Q[M!sy5M!sy<!sn%!#RL$[I!$|0+[KO3S[gO3S[hQ5^Q[IQ4Q!s<$!&fa15Q[h!w_$dO5S[iQ!tg/!s5$!&fa16XQ!#<Q%QZap!#<R3Q!+8hJ!#WM7!#[20!7V|$S[j!#<f-kO1!s$AS[l!#Zc%[l!#=1$m!+8^;!st$!%'`8!tD$2O3Q[KO4S[n!#Z;5!s+5ZiQM\!#^O1IO2S[!6VO2Q[F!#U,5!1PF3!#U&,!+`?'[p!#T^,!sG-!4p2&!sy$Zz!tr7UQLL!sk&q!&\]34KO2S[!%:C'bQLFQ[7!sv&!#U]@L!1Se$S[sQZf!#US@[!&^I'!#Sv+U!#Xb&S[t!#UO,[C!#UB:[!<Lz5[G!vo54JO2S[u!tX:E!#Xt-!+\'%!#Sm$!#Ej'!&dW0XTO1S[!&f[+2S[w!{h'Q[R!#Kf-x!#^s/[mO2S[y!#^s1ZaO2Q[y!#^s2[m!#^s@!zI$!#^s$z!#^s-!s^$[z!%0/46!~}'CQ[g!+>5$[N!#=q%!&dWRZkQZd!vT%!vv,!#Zw6X!%D>;6C!{L>!+gM&Q[oQ[p!{17[s!zx5!<Jm,bQLiQ!y]%!zuD!}a'[4!#]GLX!%D;1MZQ[qO!#]D5XO2S[{!{$<IO!#]5?S!yu%|!v],!}P,!s\8n!s\-!<[k&!}x/!{?%F!xy&Za!%46&6E!%46:[xO2S[~!&dU$[~!%/7,6Q[!#A{4~p!#N_&!#Bx:R!#BxM[!%CF/[G!#BZ=!0ZJ'!sH46!sH:!#BZ4!sH3!#BZ~!#BZSR!#BZ^\0fI!%3~-[!$SM+!#P;%0Q\0!uu%!#VY%!%3~%7Q[bQ2HQ[IO1S\1fK!%3a+7Q[a!tz3!xo%S!xo?S!xoO!'TI/[|!xo>S!xoDS!xoDS!xo~!xodS!xo`2!#HK%5kQ\1O1fJ!#HM4!sJ$!+BO;!xw$5n!sd$!%5j,!%J^&!'WM%\3!u33!y$%T!y$?T!y$N!#5?-!s{:!#6:$T!x|:!yF'T!yFDT!yFDT!yF~!yFdT!yF`4!yF&2HQ[CO1S\5fK!yI64!yI1!%7d18!#Uw%\3!#Uj%!yW$5O1O3Q\3Q5t!sg%Q\5!%7d0!']9$S\6Q>iQ[P!$<K/2HQ[!4R7%!%7U5\6!t8%!$L~,!0:>%\7!ss9!vQ$!{$$O2S\!%;+'S\9!%7S3\7!t'$Q\9O!$MM5\Q[]O!$MM,!='0%[PO2S\:!#ZT%\!#ZT+!$MM+\:!si,JO!'_NK6!'K?%\;!t3&<!$MM7\<O2S\=!$MM=!'Y`%\>!sn&?!vB<\O2S\@!vB,AO2S\B!$MH1\>Q1JQClO1S\CO2Q\A!vM&S\D!$FA@\B!si-!sC,\!z?$EO2S\F!s>0AO1S\!&'Se\?Q\F!skd>Q\!%I~&\>!xh$Q\E!%7KR;Q\!&/M&\CO2O<S\HOBQ\AQ\!4VL&\!4VL+!s=$!$NI7\D!$NI+\!1Hz/\;!t$%2S\I!$NII\<!s_'E!w3f;Q\!1Ht&\;!vF+\H!$NI'\I!$NI5!/{`%\JO2S\K!z+&\J!$NI$\!,y_$S\MO2Q1^Q!sG/!$NI-\NQ6UQ\KQ\M!sJ15O2S\O!$NI'\KQ\K!$NI%\!3{r$!s1%Q\K!$NIE\LQ\!50Fc\JQ\!<$}&!ul%P!%7S?\N!/-q7p+06_O2S\QO1S\RO1S\SO2S\T!$NJ-\TO1S\U!%7Q~!%7QX!zh$3S\!&lSS\!&lS>\CO2S\!&lS:\!&3=5!'S?%\Z!sb$!'dz/6cp+06<!$QEL\?!'dz3\?O2S\!&lS,IWQ\!=^C$Jr!s0%!$QE&\B!s_%\[O2S\\eQ62Q\\O1S\]eQ\]Q6vQ\<!#7g;]O2S\!'NF'S\_!#9>$!&lt'[JO!&lt-!y,$`!%7R:\a!$Qy0\<!#:7'[!zo$b!$Qy1\<Q\!zJ$c!sO+\!%ci$\d!$Qy5\c!ua&=O2S\eO2S\fO2S\g!$Qy&\dQ\g!$Qy+\<!'f9'\!0~F$S\h!#;r+PQ[!:]z$S\iO2S\j!'fD/\<Q\b!$R+,\jQ\h!#=L%_!s`&!$R+-\!9u6,\e!$R+6_!sz$cQ\a!$R+'!uw$!sB&a!$y@'?!#44%!#<l$k!wz3^O2S\lO1O1S\m!#5a$\a!#5l+{O2S\!2-D4op+06!<g+3\!+g/,!%7@i!<i}C6!<i}C6!<i}@6!<i}>6!<i}>6!<i}A6[!%7TL!vj5!6N&M\of0fK!#CV:p+06!<hk%\!&l`16!'q|%\q!y5&!&Q_+\!%T@,\!&l`7\k!~g,\m!~P%sO2S\t!#C92J!#5-$\!/MT&S\u!#;%At!sa-!|b$!04A/\sO1S\w!#>lekQ\v!#<9h\P!#?Q,Q\sQ\!03P&\w!#B0+sQ\w!%7G7\u!#B0,!%R]/\q!#9H%xO2S\!03SJ\r!sb'!v]$z!u[dqQ\!%Rc&\q!#B6/S\{!%7G%\!03Y56!4dl%\|O2S\}!yR'|!#B9%!+_p$S]0!#B9%!sG-!#B9-]1Q6UQ\}Q]0!sJ15O2S]2!#B9+}Q\}!#B9&}!#B9+}Q\}!#B9F~Q]!yke|Q\!%XI&!ul$]3!%7G?]1!#B9;aO!%$/&]!,hJ/]4O1S]5O!%7B|\!&msN\V!+GXg!{M$]!0N4+]6Q!+GX86e!%7BL\!<4^$Q\!%8B+\k!#AY$\nO2!#AK0l!#AK'l!%#w0\n!#cN&!&n,&!sv'\t!sn'!#WB-?Q4rQ\kO1Q\mO3Q\nQ\!&n,+@Q\rQ\S!#6~$\a!%7B2!0t&+\R!%7=/]7f1!#857!%7=$\|!#7k$]8!v`,8!%7=B\rQ\UO2S]!7o1/\x!s<$!}R&!7o%A]9!sY$z!#7H/UO1S];!#7HerQ\zQ\{Q\UQ]!#O?&];!#6P+UQ];!%7=7]!7mq,!v1+!#6P$|!#QZ&]<!#6MI]8!s_'!#QZf|Q\|Q]3!#QR07O4Q]<!#6?/\ZO2S]=!w['!&nO%]!1yT$S]?!#62$!sG/!#62/@Q6UQ]=Q]?!sJ15O2S]A!#62']=Q]=!#62%]=!#62'!s=$!#62E]>Q]A!v1dZQ\!&nO&\!&nOB]@!#6/;b!#6/+!$x]/]BO1S]C!%78~!%78F\!&o'h\!&o'M!'T?$!#Pg,!%78&fp+06?!%78L!#DJ0!/oo8\Q!#6?'Q!%789]!%|P%!sv+]9!%786@Q4rQ\rO1Q\S!%78$]7!%78'AQ]8!xh3`!xh%S]D!#?[$\a!%738!:'M66U!%737!:'M66!:'M/\8!#I%-[{!s40!934/[I!sq0sp!$jD$!%7-=]Ef2fK!%7-1AQ4rQ]8O1Q]D!%7-$]!<'a%!~|$Q[PQ]5!%7-3\Z!#i-3!+,V%]F!s\'C!%7-3]F!#h_$]CO!#h_5e!#h_1e!#h_,]!<'a%!s;$!#h_3]G!si,!#h_N!'W1%]H!t3&!<'a8]IO2S]!<'a=6!'Xj%]K!sn&L!#Wv;eO2S]!<'a+]NO2S]!+k{2]K!|k%]!<'a']!+k{A]O!sa-EO2S]!<'a/]NO1S]R!#9^d]LQ]!+l3c]KQ]!<'a&]K!#Io/Q]NQ]!0;=&!u#$!xO&NQ]!<'a8]!+lR,]!<'a/]H!#=&'!+lOJ]I!s_'!#=&e]HQ]!5m^&]H!#g^6]!+lI56!/y2%]TO2S]!-[6&]!-[{%]!-[{%]!-[{%!sG/!#=?/XQ6UQ]UQ]W!sJ15O2S]Y!#=?+!sK$!#=?%!-[{+!s=$!#=?FVQ]!-[{c]TQ]!%,\&!ul%Z!%7%?]X!#=B;hO2S][!#7[$\O2S]]!#=H/!<OV$\WQ!#d`6!'`r%]^!#d`5lp+06E!#d`L]L!#d`3]LO2S]_!#:z/!~g$2QJr!s0%!#:z&]!<'g%]_O2S]`eQ62Q]`O1S]aeQ]aQ6vQ]I!#3h;fO2S]!0'D'S]c!#5?$!#d&2!{Q$!sA%[JO2S]d!#d&1]IQ]cO2S]e!sO+!#d&%]f!#d&5]e!u'&!ss$gO2S]!wT$i!#d&&]fQ]i!#d&+]I!#d&']d!#cl$]j!t8,!{S$k!#cw/]IQ]d!#cw,]kQ]!+Zm%!u;$!#cw2]h!#cw+]g!#cw6h!sz$e!#cw-!ul$!vP'!%6}7i!%6}$]lQ]lO3S]m!sG6!}Y$nQ]nO3S]o!%6;$]pO!%6}0!{^$O3S]q!sh6!xi$rQ]rO3S]s!sh&tO2S]u!%6}']mQ]!%\E&]l!s:&o!%6M+]n!%6}/!s`$!s/$qQ]tQ]Z!s2$s!sV-r!%6}9iQ!%5f1]lQ]n!%5}4]TQ]r!%6}1]veQ]v!%6};j!%6}-j!%6}?!534%]w!sT,!%6}/]xp+06Y!9{&$]w!#<y%yQ]\!sT%\a!%6}&K!%6}'!sZ&Q!+If&]yO1Q]!30X$!%6}'ZfJ!$[?/k!#?~+O1S]z!}83!zz$!:P=$]|fK!%6{-ZQ4qfJQ]zQ]|O!%6{%K!t'&]^Q!$,K+!sv/jO2S]!0/E$!%6y5L!tj0m!tj/!so3kO2S]!7yG$!+L,/!-5Y1<C!$fc%<!#t{$^0O2S^1O!%785<CO2S^!:C/&RS^!s|+!-5Y2!sf$!sP,!%8D21]!sH$O2Q^!/Ib$AQ^!&Kf+!-5Y$!sG%S^4!-5Y%!s6$!%7l&^4!t+$!-5Y0!tC+!-5Y>^!&gg$^5!-5Y+!s9$!t$+5Q^2!%8n17!&ghB!$F,0p+04!;U5'!s8+\O2S^6!s;2aO2S^!+0[>6o!$K&<ZO2S^8!tQ;6!+::'^9!t?,`O2S^:!sT6!+<X&O4!$S`=O!%%A%^;!$Kf4cO2S^!&VD'bQO!%:F54X!tb+=!t9%S^>!$L/AP!sX'?!t{,VO2S^!7xq$S^A!$LBGo!$LB0S^BQ!/g`+!tp-Y!sG+CO!$L`5oO2S^DO2S^E!tB1l!sP3!6Aw$!t`8!#uT$jO1O2S^!9oj'^G!vm/bO2S^H!uN?!#rV$!sl&I!z-4]O2S^J!uX6!<,Q'^KO4S^LO4S^M!$MS&]Q!$UE$\Q!;~ce!-5|+!s$'S^!=RL3S^O!$]a%^O!#4/$P!-6+/!;~:-^!&b$,1!-6+1!8Z?$3Q^0O4S^Q!$]a/!y{5!yL/^B!vv&^2O2S^RQ!xi%S^SQ^EQ!v:%S^T!v=%!yj&!$v4,!$X{/^U!v\5!-5z1^PO2S^!2C]$!$Xw+[wO2Q^V!$Xw2^P!$Xw@^!7ru'^!7so%!$Xw$!s^$^WO!-5zU^KQ^J!yc%^H!z99!|a$70!#4I2S^X!}Z,[O2S^!>1X8p+06!+J,'^ZQ^7Q^9!#4#6^?!#3n4dO2S^!>2#'bQP0!wv+\O4S^]!#3VA!#7&%S^^!t[,!{y$gO4S^_!#3SF70!#3S2`Q9{Q^;!#38570!#:e$!6P|1!#353nO2S^!6_B@6!8_;&!tB%cO4Q^<!t{?!#3$$!s\/QO\Q^=O4S^dO4S^e!~U'^Q!zw%]!%76:^5Q^2!;~e/70Q!{z'!{[7Q!''Ug2!1s>,S^f!#3B4g!s95h!#3U&h!#3U$i!''U>!sg$!sM$j!$jY5!t@$!&nx+2Y!#Aa%2Y!sZ%kO5S^l!#3q;!#3G$!xf85SO2S^mQ^G!|u%^LO!$]W'!#3k4!v&%sO1S^!-ED+2S^o!#3s6S^p!#3v0iO2S^q!#3v1^UO2Q^!<2z3^i!#3vAl!#3v'r!#3v/iO1Q^r!''K4!%TD&^D!#Bb,k!#Bb$s!''K%5SQ!''K@^j!''K'!~>5!}j/^`Q^R!}?&S^tQ^aQ!{K%O5!{M%!t[&U!$aQ']!$aQ$3!$aQ3^pO2S^u!&~`%!#K{&!<nO$S^v!#ep+^!&|P4p+06lO2O1S^!62y'!$4>i!0Hh'!sH46!sHD3!sHC!$4>$j!se:0!sC?1!sC>!$4>'j!$4>@^I!sb/^b!$4/KQ2<Q5SQ^sf!$Ki$!&~M/5TO2O2Q5[Q^s!x4+2YO2S^xQ1PQ^!=oD$<O1O!&~M&^!>`M+!${|%^DO!<Z+$!#Kl'^xO2Q5^Q^!~y$^k!&pT'!0BS%!&pT&oQ2YQ1{Q2!+y&&!sD$!&~R'^uO1O;Q:AQ!<%t,71!{T6!{5%!#3T1^mQ!#8W&^d!{\%y!#7y'op!#7y3Q:EQ!<$K=^XQ!#=J'^ZQ:H!#=/,^\!$n'$!t/,!#4U2DQ!#4M+S^zO2S^{!tQ5O7Q!<#z1^o!<#z':NQ!<#'U^=QO!$oN%!#;X+!#=O61!#@A4|!#>E+\O2S^!1zI8p+06P!#<i'~Q9{Q^Z!#@A7^!#@A4eO2S_!#K3'bQ^:!#4Q&_1!$qwC!#Bj%S_2!tX,XO!%PML71!$r+1^RQ^?!#@861!#Kx-!s+%!yw$!t&8!#?x$l!#?B,O4Q!#Bv+!sY8n!sY3!#CC+O4S_3!yn%_Q!yL%^Q!<#1R^zQ!%gs5u!%gQ12u!%gQ'^{!%gQ$_4Q:_!se+!#Ua&_4Q2u!#Ua22!wl6^|Q!yM+^~!|D$!y2$S_5QZzQ!xS'!uWA!%`tZ!#B<9C!#AP3!s$3S_!?g'4_7!#As%_7O2O3S_8!%`j=!sf$!%`j6!#C\0!>XJ&!t5/9!%`j%_9!t5%:O2S_;!#4E5_5!yY'uO2S_<!vk0S_=!vn%:n!yG7S_>!#A?/_8O2S_?!#A?2{O2Q_?!#A?2_8!#A?@!t|$O4O2S_@!#A?-!s^$_@!%_}>!uJ+_4O2!y46!zZ,!%_}&_:O3O3S_A!{~9!t5,!v/'!sPB_>!%_}U^CQP0!#3I%[!~@9!#3w$2!#]I<!1gv3!#6],!:HB'_B!|Q$!<=I$_C!%_z2_2!#6`4fO2S_!4?c'bQ^7!#5:%S_E!#6`C!#91%S_F!t[,Y!#6`N2!#6`5!70;672!#6`Tm!#6`0_0!t]?!#6`$!sY/!#9b+O4S_G!yy%`!y6&_Q!;}R9_4Q2u!%_dB_CQ_<Q!v~'!t&+!$AW$!t%:JQ_AQ:nQ:~Q^z!;}H%_:Q!;}=&Q!>yn&f4Q2C!:ZX/!$/~-jO2O1S_!'80&!$0%'dO2S_I!sW6i!$0W6c!$0W-][O1S_!'E06g!t;%K!sR-bO1S_L!s7-MO1!$0W:S_M!tG-sp!$8r$!sT,S_N!%WB$!:[2&5Q2C!u96!98d66!98d+!v'+_!'H',]{O1S_!$vH&!uT+!uB+_L!u+=PO4S_Q!tb+!?d-$!$6@$_!16Y&!uN2!98w/S_RO4S_S!$8s&!uW,!xI$_M!:^H'4!t'1!4{<&_N!#6\$T!v6/!y$%_PQ_RO!:]`2!s~&Q_NO5f>O4Q_TQ1^Q_QQ_S!%[#'74!#5?E;Q^:!|L%_0!~V?!0_J<6^O2S_U!}b8p!%g?$!t/%:HQ_B!~8%!#Zi0_F!#5<4!'U{,bQ^H!#3k%!#56C!#7\%S_VQ^!4;-L73!#5+4_2!#5+63!#5+Tn!#5+1D!t]?!#5+$!sY/!#8-+O!#Y&%a!#>B%`!%]c3f!?#D%f7!|g9!$\#$_W!|j3gO2S_X!sW6l!}@7f!#3S/~O1S_Y!s7-}O1S_Z!},'!}H/!$<m9!|''8!|'0!t[5n!t[7h!~u,!uM'!u@+!#W7'!tn+!tf0!t]:!~N8f!$>}/!2@z&!$/+$ZQ11!u-$PO3!%pZ%;2Q2u!yL,7O2S_[p+06b!%e+$6^!;~r'6V!zH07!%dO&_\!%dO172O1O2S_]!sV3!%QV$_^!%dO4!sY'_p+06Up+06ep+06dQ2aQ1]Q<Cf:OFp+078!#30D_FQ^!0ZR%R!#AI3_^!~v6b!#A74^@!~i+!sh1p!$DG%4!#w=&_!'ps7UQ^!<yp&!#37%Rx!sB'b!|i-U!#5+&!#3;G^<!#5X%U!#38@_\!~~-!sd,7!u+,!sN&[!#3&F__!vR,R!#mS8Q_!-[6&Q_0Q_V!~d/e!~d&dQ2{f:!#Vo,;3!xM+Q2uQ!z60!1<@$jp+04i!zE'p+04fp+04ep+04dp+04cp+04b!z^+!zI%_]Q!yz+!yh,4ap+04`p+04_p+04^!y|,f!$3Q%!%py}!$yY$u!}B'S_`QD^O3S_a!$_8G_a!<2KTPQ3P!6a'$_bO2Q1`Q_!1UK$!<7?-!sT'2a!sI%2!84U$O2e!v+~F}!ukHF}!ukT<C!u=%<C!u`3!uDC!$cWE_aQF}!$cW$!tc+!ta=IQ1PQ_b!ta&Y!w;/!sA$2a!$11$_c!sD$eQ;Af1fN!<6|'!#7=-8!$~4%!#7:%_!#7:+W!#6b/8!%z~87!&P4$!sP2!%z~9!sS%!|^$p!$Ug&e!#7-+;f0OGQ!<7k~!<7k4!v%/H!tj$73!<7k-6o!;%~+2aO2S_d!<7a66g!uy0H!vK:C!vK4H!vK=C!vK'ff!<7a-76Q;DQ2uO1S_ep+075Q!<7\H2aQ_cO!;W&%_ffK!<7W0!s5+!<7M,2a!#>B+;GQ<CO1S_g!:|Z%;JQ_gO3!#I{0hO!<72+_ipB012?!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$!<64+7:!<64V_i!xy,A!xy6I!xy%4!<64-70Q2xQ_d!<5w66h!xD0I!xn:D!xn4I!xn=D!xn'g!<5w/77Q!xf%6Q!<5w9_ffL!<5V0!s5+!<5L,2aQ!wt,!vm,K!<5L7!v:/!<@z$76!<5L-72!v:&!<5:56!<@e/7!<@e97!<@e37!<@e<7!<@e&6i!<5:/79!v:&8Q!<5:9_ffO!<4d0!s5+!<4Z,!v:1!s`+P!<4+0!s5+!<3z,!s`-!vr,O!<3z+_ffR!<3L0S!<3L&!<3B,!sl/!sO+T!<38&!<3-,!sO+!t;,S!<2|/V!<2|&!<2r,!s[,1^Q!<2^,!s>&!sq,W!<2T%!<2J,!sJ'!&5}-!y3/YO2S_jp+07D!<2@-7@!y6&!<2-578!xd0Y!y6:T!y64Y!y6=T!y6&77!<2-/7G!y6&FQ!<2-<7[!&5P,2z!>d}$_kQ65Q!<-5$_ff]fB!#Pl%!<,j-2!%8j6!s-'_k!<,g/_lf:f6!$PP/2aQ2aO3S_mQ8vO!<,3&!s4$!#yA&aO2Q8yO!<+b$Q;iQ2CQ_fQ_lO3eO9Q!<+V$!tk&_lO5!;sb%_ff^f!,qG%7!%Oh%_!4=A87!2l_930!sC5!%WBK!s{;!ws%!sC1!%WB37!2og2!%WB37!2p15!sH&8!sH:!%WB|2HQ_j!t6>!%WG9!u|+!%WGW_ofq!<4O$!;gq27LO2S_p!;km1_pO1S_qQ<CO3S_!-oe$!;gq=_pQ_!%0[&_qO2!6'\,p+06lO4Q_r!tJ6NO2S_s!;i=1_sO1S_tQ5PO3S_u!tJDsQ_!'`|&_tO2S_v!;i@06nO4Q_u!tM6PO2S_w!tM3wO1S_x!tM&y!tMDwQ_!&Ie&_xO!;jd170O4S_zQ_y!$bT'p+07OO2S_!6#|/_{O1S_|O!;jE/7QO2S_}O1S_~!sQ-}O1S`0O2S`1!sT0SO2S`2O1S`3!sT,`!#X,$`4Q<Qp+07a!;_Q%I!;jt$7aO2Q!;ji07c!;ji7WQ<YQ<\Q<]Q<^Q<_Q<`Q<a!$x[%1!{6$3hg03U7g03UcS`5!;QM$VLS`6!sJ$lO2Q!s<$Q!s7&j!9w>&!s6&kO2O3O3g03W!?^~%3hO1O3S`7!#MS'!;_~D!#Me?=2Q3zQ_`!#MZ%S`8!$|4+!$|VC!<$SP=0!#O@F!s+%=2QD^O3QF}O3S`9Q!<-_5!<gZD!s+$!;]-%!w^,!zj$f1Q3PO3S`:Q!<g]$35f4!$i:'f3!#:9$<CO2S`;!<gt$1~!#@m%!;\U/!$}u0c!$}{3p+07!$t~$!$mh$2aO2Q2C!s=$f`p+07@!;[x&i31!;X]$47pB2131i32!s7&8!s7$2i33!s7&9!s7$3i34!s7%50!s7$4i35!s7&1!s7$!t%%w!s+$!;Y7%!s+$!;Y1/Q!<&S-_nQ>i!tw'1IQ_cQ_nO2S`<O!<'&6_!%66&_oO1O1S`=!sb'!sW-;vQ_fQ_nQ`=O!<'&,CQ_nQ_o!<1H'_ff_!<AY&7\!$>G$`>!#8L2!#;J$!2b#3_jO1S`!2tO&!$>Li7W!#;o;6!sHD3!sHC!#>~$!2dA>!sC<1!sC>!$>L&7W!%KdK!sq:p+07[O2S`@!%KqL`Afkf<f8!#9U5MO2S`B!#<H1`BO1S`C!#<H$`D!#9UB`BQ`!%ch&`C!#<H3mO4Q`!<$6,_{!#:l-_|!#:d$`E!#:dC{Q_!%Ci&_|!#:d26oO4Q`E!t5-}!t5/`0!t5&F!t5D}Q`!'p`&`0!#;s31O4Q`FQ6\Q_!'EU+_x!#;[1RO2S`G!#<'-`GO1S`H!sN2TO2S`I!sN0IO1S`JO2!#;R%b!#;R1b!#;R4d!#;RW!#:NO!#9y~!#9yA!#9`$!%Fa-!#9`^!#9S3!#9A'{!#9AZ!?$j$!>+f$!#9A,hfap+07A!#9A&!#96$!#9'$!#8x$!#8m$!#8bY`>!%H1$!#8b,`>O2S`K!#8b7`>!#8b%`!@A6$`L!#8b'K!#8b1`>Q`L!#8b-D!s9$A!#8b-`f!'X+27M!#LJ-`@O!'X+0`Mfkf=f9!}V-s!#3|-_t!#3t%N!#GrH_v!#3l1nO4Q`NQ!#FF%!t3'`!<4u/`!<4m%`O!#5%CGQ`!%-X&`HO2S`P!~f22O4Q`OQ_~Q`1Q`3Q`4!~70UO2S`QO1S`R!~:-!80&$`S!~:&c!~:2c!~:5e!~:U!%BET!#D1@t!#Ed/!~DZ!?&JC!#E?,3t!#r[$`T!#EB%UQ6bQ8@!~`3!%COM!xI$f0!#}q$!~\%!%9D+f!7q1%`V!#E4%W!%AS%!<GO?8B!~L'fb!%/^-!~Bk80!~:/7}O2S`XO!<Gz?`M!~:%Y!~:+X!~:27}Q`Y!~:/!}}$`M!~:/afF!$,L77!7DF-!$'>&7QO!%CL57V!sQ7PO!'SY57U!#@s9T!s>:S!s>:!/1S%!$8&9`ZfYf>f:!|/B!<O%m`TQ6bQ`T!#wrG!{I%!?4P'!<UFT!4Tx$!{+$[Q`!:P$+`[!{:$f0!{6/12Ef0Q2C!<UU72C!7G<$!z;-2!{|$\!z;8!$1^'`!7|_$`]!z;+\!z;22CQ`]!z;/!y~$`ZO4Q!<K|97!-Sz-7!-Sz?7!&/a$!sQ,!%/`/`^p+07NfbfGfdQ<8Q_fQ`^fbfG!vd&!<+E07`!%4q$`_!<J^17`!$_+$``!#I9%!sa71~O2S`a!sa6_O2S`b!sa&!<Js2`G!#;W-`H!#;W%c!#:JH`P!#;W0!#:?$c!t,-I!#;Q/J!#;Q%d!t,DIQ`!&$C&`J!#G634O4Q`d!#Jx5VO2S`e!#]O1`eO1S`f!tJ&g!tJDeQ`!1@L&`f!tJ46O4Q`gQ`RQ`S!#<l/WO2S`h!#G}/!14_%!sK-!x6$!'v|/`!6Z>$!#=3$g!#=31g!#=34i!#=37SQ<U!#=9:Q<cQ<gQ<iQ<jQ<lQ<mQ<oQ<pQ<rQ<sQ!<An,83!<>V%!<AX+84Q!<AX084!tO&!t^%!s5+O!<AX/!s=&Q!<AM385!<?-$`j!zg$Q`j!uF0!<AM$!sK&Q!<AB386!sd&!%ej%`k!<AB5!sK&!<AB18!<DB%!<AB2!s>'!<AB08!<Ch$!s0$O!<AB2!sC&S`leQ`l!<::$!#`~,!#881!<A#[!<@d;Q=3!<>9~!<>9%!#9B$!<>9'S`m!#axC!<@l5fO2O!/$4&!<@l>6O6!sG$!<@kq!u'I`U!tp/!#CoK!#OO&B012di364__p!&se$6!y'3!<@B%f3Q!%EB%IQ`[!<@G2f!#Ot%!<@B'!#|7,!sZ&V!<@D+`W!sS0!<@DEpB1136f0Q71!#9718!,3:$!<@#18!:HM%!#91%!sX32U!sX8Y!sX'fJQ2CfI!&vX%!<@W02a!<@J+_c!t0&71O2e!sS$!s+%!@E7$g!s+$!@Cn$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$pp!#G79i37!#dH%!sC%7i38!s7&!sN%!<?;$!#GYA!<>d1!<={5`_Q``!#>v4`aQ`!,;5+!<>_&_f!<>13Q=!#>o%O2ef?!<>+&!#?:&GO3Q!<>#&7OfcfHfdf<!%FR,7OfHO3Q==Q!<;0&2uQ_!;$9&2tO!$JZ&!$vu$!$kr$!s1$_eO!<;0$!u`$!%QO$A!sd%O3S`n!'1F%2u!s+$!#~:&d!$$b5cO2S`o!u#$Q2v!@y:$p+07J!$$b%!<:j,fP!$$b%B!#bm%!#@M$c!$$b9^O!$$b2c!$$b<!sS$p+07A!A+Y'Op+07Qf0p+07PQ2{fK!$-q-!xE$RQ!<:<'JQ!$^b<7[O2O1S`p!#K?2UO2S`q!sW6!%h;67!%h;+!#i1+!#K-,X!t3%r!sA6W!sA%s!sA6V!#Kd@t!tS-sQ2PO!$9G-`uO3O4S`v!}g$!u}$K!#N`8\!uF7V!uF,!v8'!v'+!tq/!v'/!up+!u^+`s!u4=w!$Ti'K!#J10!-WI$2Q`u!%,A$1!$^S/!x:$`tO4S`x!s9+!sf0t!sf-S`yO2!uu/!xt%`wQ!v>%!t+&!$^V$!t%&Q`u!<=8$`xQ`yf3f9Q`y!8dg$`!'#2&_eQ2uQ[AQ2tQ!'=c~!~J'S`z!#OyHz!$HmS!#3Q$`Q2t!$Hm2!'=c%`np+06hfL!<Fb$Q_d!<FE0!A7$'8!w/&!+R6%7!%nx%`{!}20!yT'g03Wag03Xm!#pN%_O1!#p;%_O!<dZ$!s%$!#37$_O!@xA%!sM%!#qI&_!#PM$|!#q}+!s8&}!#rY+!s8&~!sy,!s%+5P!s2+p!#jU$!s4$3T!#qO%!tW,>R!s/&=ROOSa0!#pu7g03Z7Q!sC=[G!sC>\Q!sC>]_!sC>_0!sC>`;!sC3!$2d&g03aJ!sC>bY!s}>cf!sC>e6!sC>fD!sC>g!u{?h]!sC>im!uA>k!u{?lM!s}>m\!sC>ni!s}=407!sC>1E!s}=42W!sC>3h!sC>5;!sC>6I!sC>7T!sC>8a!sC-!%{M:!s$G!t%&3CQ2@Q>Qg049!w}&!$dd+!vD-;6!va><B!sC33CQ23g04=O!s@&!t{64e!<Lh%LQ`{Qa0!s722M!~U$!~k$O2O4ef7!#5'4{O2Sa!vE3!#4L+!vb6p!$3V$!s>,!$$d``~!t26Q`}!s<8|!s<7!#6p'!sC7!#7''!sC81!sC>!$$@'_!$$@L!sq4`o!zB7>!2s~/!/$~'!;Wf'!2+\4CO2Sa!zq]4Sa3eQa3e!xo+a1Q1|!y6+ap+07c!yi$f1f6f4f3f<OG!#HC$i393STCpB2139Q_e!'E6+i3:2WM!s?$:i3;2MU!s2$;i3<3ST!#lu$<i3=8ALLOCINJ!s8$=i3>2BD!s2$>i3?1V!s1$?i3@3dC!t6%@i3A9diet_hull!s9$AfQf=O6i3B4POSTpB013Bi3C3MI0!s3$C!=+@$n2011!'=_$12!s/&!sS'D3WMc!s3$D!sSA2|i3E3MU!sS%E!sS'1!sS<F1E!sQ$F!sQA3Bi3G3x46!s3$Gi3H3x45!s3$Hi3I3x44!s3$Ii3J3x4!#To$Ji3K3x42!s3$Ki3L3x41!s3$Li3M3x4!t%%Mi3N3x39!s3$Ni3O3x38!s3$Oi3P3x37!s3$Pi3Q3x3!tP%Qi3R3x3!tP%Ri3S3x3!tP%Si3T3x3!tP%Ti3U3x3!tP%UOC!uA%pB012aO6i3V3HPS!wl$Vi3W3ST!sP%W!s+$<!v121!v1/2139OBi3X3sfE!s5$XOB!s-'!s0'i3Y4Heqm!s4$Yi3Z2m!sa%Z!z:%!z4'[3dW!yn%[i3\3dS!yc%\i3]4dHPQ!s4$]!yd%i3^3dHd!s3$^i3_3dH!y~%_i3`3dHa!s3$`!tp%!s+$=!s+$>!sy%!sq/!sj%!sc%!s\%i3a2CH!s2$ai3b2MI!s2$bi3c2H!uK%c!uS'Q[=!|`,!vI$!=n4$|!v}%Q10Q!'gw,[!>Np&af0O1!'\q+V!<iK+pB112aeO6!t0'!s+$Yi3d2m!}J%!ul%!vU&!s+$[p!uLF!s+$!v&T!s+$!vl%b!s+$c!xG+Y!s+$!x30!s+$!t\~!t\7!s-$!vD&!s+$!v>~!v>I!s-$X!th6!vJ~!vJI!x$0!vF~!vFV!yd~!ydU!vF~!vF[!v>~!v>T!v6~!v6O!v8~!v8V!t\&?Q;E!#8`+!s9$!tc/!t9&i3e2V!#;L$ep!tE,@i3f4dC!#;2%f!s+$!#Ap%!#=K+!#AaD!s+$!#AZC!sL$!#ASC!sL$!#ANC!s+$Ui3g3x2!ty%gi3h3x2!#@&$hi3i3x2!#@&$ii3j3x2!#@&$ji3k3x2!#?X$ki3l3x2!#AT$li3m3x2!t/%mi3n3x1!#AG$ni3o3x1!s@%oi3p2x!#Am$pi3q2x!t4%qi3r2!=2#$3ri3s2x!sV%!<dQ$H!#A<2!#7\2!#@M+!s+$!yzqei3t2V!#=d$t!shL!}@7!A5-$!wk%t!s+$e!#C6<i3u2VR!s^$u!sR$!s+$2@!y?2!sX$12H!xq02A!sL=i3v1!{+%v!s+$!v?&!#@m'1N!#l@$f!A2j,MO2fwQ2v!A>2&!+%z-1LO2Sa4!AF6+fmflQ2yf!>-A/1M!#l@81HO!#l@11!0k2&Qa2!#l@1!sS%fjfi!AYC$OOfzQ3ZfyQ2{f{!#l8-e!uE2!AZf$M!tB,!sw,!AS{$!uQ0!uD8!tE-JfzQ32!tE7i3w3RG!|;%wi3x2_H!s2$x!wV7!}I'!#OE$y3RG!#tH$yi3z3RG!z0%zi3{2SD!sl${i3|2PL!s2$|!sx+0!sx5!#M>$}2PY!sR$}!tL?!sR%~3CL!}%%~!sSD402C!tS$40!sRE12CF!sR$1!sRE22C!s2$42!vMD431K!sQ$!w2%b!s+$=!s+$9i442VS!sD$!#3d$?!s+$>i453SC!s9$45i463SC!sd$46i473SC2!s3$7i483SC1!s3$8i492FR!s2$9i4:2A!s2%:i4;2L!sd%;i4<2L!sc%<i4=2L!sb%=i4>3KO!tu%>i4?2AN!s2$?i4@2R!so%@i4A4SP16!s4$Ai4B3SPB!s3$Bi4C3SP!v0%Ci4D3x3!t$%Di4E3x3!s@%Ei4F3x29!s3$Fi4G3x28!s3$Gi4H3x27!s3$Hi4I3x1!sM%Ii4J3x1!s@%Ji4K3x!tP&Ki4L3x15!s3$Li4M3x1!vP%Mi4N3x1!uj%Ni4O3x1!uk%Oi4P3x1!tj%Pi4Q2x!tO%Qi4R2x!t4%Ri4S2x!t3%Si4T2x!t2%Ti4U2x!s|%Ui4V2!ACv$4Vi4W2fc!s2$Wi4X1!y\%!%-6$Ki4Y4bits!s:$Yi4Z4ihdr!s4$Zi4[4pad!tj%[i4\4pad!s{%\i4]5scwin!s5$]i4^6scdict!s6$^i4_5scou!s5%_i4`4sc!sS&`i4a3fa!t3%ai4b5armed!s5$bi4c4vol!s4%ci4d1k!s1$di4e3rp!wp%ei4f2af!s2$fi4g2a!t$%gi4h3rep!s3$hi4i3SP!ud%ii4j1Q!s1$jo").
Qed.

(* ===================================================================== *)
(** ** The four inlined dsl_zalloc blocks (11-15 P_tr_R.v l.131-698, r2 offsets and registers) *)
(* ===================================================================== *)

(** the D-state after a granted allocation of [t] bytes at model pointer [p] (DslPrimD.dsl_zalloc's update) *)
Definition zgrant {T H : Type} (d : dstate bptr T H) (p : bptr) (t : Z) : dstate bptr T H :=
  sd_arena_calls (sd_live (sd_arena d ((p, t) :: d_arena d)) (d_live d + t)) (N.succ (d_arena_calls d)).

Lemma set_arena_wf : forall v a l, vmc_wf v -> zu64 a -> zu64 l -> vmc_wf (set_arena v a l).
Proof. intros v a l WF ZA ZL. destruct WF; split; cbn; assumption. Qed.

(** the fresh zeroed block as header cells + payload chunk *)
Lemma zero_block_split : forall m A n, 0 <= n ->
  rw_cells psegs m A [CB (Z.to_nat (16 + n)) (repeat (Z_to_bv 8 (0 mod 256)) (Z.to_nat (16 + n)))] ->
  rw_cells psegs m A [CB 8 (repeat (Z_to_bv 8 0) 8); CB 8 (repeat (Z_to_bv 8 0) 8)]
  /\ rw_cells psegs m (A + 16) [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))].
Proof.
  intros m A n N0 H0.
  assert (R : rw_cells psegs m A ([CB 8 (repeat (Z_to_bv 8 0) 8); CB 8 (repeat (Z_to_bv 8 0) 8)] ++ [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))])).
  { eapply rw_cells_recast; [exact H0| | |].
    - cbn. repeat split; try reflexivity. apply repeat_length.
    - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. change (0 mod 256) with 0.
      rewrite <- !repeat_app. f_equal. lia.
    - cbn [cells_size csize app]. lia. }
  apply (proj1 (rw_cells_app psegs m A _ _)) in R. destruct R as [R1 R2]. split; [exact R1|].
  cbn [cells_size csize Nat.add] in R2. replace (A + Z.of_nat 16) with (A + 16) in R2 by lia. exact R2.
Qed.

Section ZHelp.
  Context {rc : runConstT}.

(** writes confined to the stack window [lo, SP) preserve every client address of the allocator interface (11-15 P_tr_R.v
    l.161-174, unchanged) *)
Lemma rheap_pres_of_stack_munch : forall s0 LB SP lo0 W m m',
  RHEAP s0 LB m -> munch W m m' -> wmono psegs m m' ->
  Forall (fun iv : Z * Z => lo0 <= fst iv /\ snd iv <= SP) W -> ATOP <= lo0 -> AddrP.img_hi <= lo0 ->
  rheap_pres LB SP m m'.
Proof.
  intros s0 LB SP lo0 W m m' HP MU WM FW CE GT a Ha HC. split; [| intros W0; apply WM; exact W0].
  apply MU. unfold wa. rewrite unsigned_lit by lia.
  assert (OUT : forall x, (x < lo0 \/ SP <= x) -> outside W x).
  { intros x Hx. clear MU. induction W as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
    split; [lia| apply IH; exact F2]. }
  apply OUT. destruct HC as [HC|[HC|HC]]; [lia| lia|].
  destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb) as (_ & _ & _ & R4 & _). lia.
Qed.

Lemma rheap_pres_refl' : forall LB SP m, rheap_pres LB SP m m.
Proof. intros LB SP m a _ _. split; [reflexivity| intros W; exact W]. Qed.

(** what dsl_begin's blocks write besides fresh heap: V's arena/live fields (V+176 .. V+192) and sc_in..sc_win *)
Definition vwin_al (vA : Z) (a : Z) : Prop := vA + 176 <= a < vA + 192.
Definition r3_win (SPF : Z) (a : Z) : Prop := vwin_al (SPF + 520) a \/ PDSL_STATICS + 8 <= a < PDSL_STATICS + 40.

(** the granted path of an inlined zalloc: malloc ([rheap_pres]), then memset of the NEW block + stores inside [r3_win] *)
Lemma zinl_pres_grant : forall s0 s1 LB SPF lo0 A n p (W : list (Z * Z)) m m0 m2 m',
  RHEAP s0 LB m -> rpres LB SPF (r3_win SPF) m m0 -> rheap_pres LB SPF m0 m2 ->
  munch ((A, A + n) :: W) m2 m' -> wmono psegs m2 m' ->
  Forall (fun iv : Z * Z => forall a, fst iv <= a < snd iv -> r3_win SPF a) W ->
  RHEAP s1 ((p, A, n) :: LB) m' -> ATOP <= lo0 -> AddrP.img_hi <= lo0 -> lo0 <= SPF ->
  rpres LB SPF (r3_win SPF) m m'.
Proof.
  intros s0 s1 LB SPF lo0 A n p W m m0 m2 m' HP P0 PR MU WM FW HP' CE GT LO. intros a Ha HC NV.
  destruct (P0 a Ha HC NV) as [E0 W0]. destruct (PR a Ha HC) as [E1 W1].
  assert (OUTW : outside W a).
  { clear MU. induction W as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
    split; [| apply IH; exact F2]. intros In1. apply NV. apply F1. exact In1. }
  assert (OUT : outside ((A, A + n) :: W) a).
  { cbn. split; [| exact OUTW]. pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP' (or_introl eq_refl)) as BR. cbn in BR.
    destruct BR as (B1 & B2 & B3 & B4 & B5).
    destruct HC as [HC|[HC|HC]].
    - lia.
    - destruct HC as [HC _]. lia.
    - destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb) as (_ & _ & _ & R4 & _).
      pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP') as ND. cbn in ND. apply List.NoDup_cons_iff in ND. destruct ND as [NI ND'].
      assert (NE : blk_id (p, A, n) <> blk_id b).
      { intros E. apply NI. apply in_map_iff. exists b. split; [symmetry; exact E| exact Hb]. }
      pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP' (or_introl eq_refl) (or_intror Hb) NE) as DJ.
      cbn in DJ. lia. }
  split.
  - rewrite <- E0, <- E1. apply MU. rewrite wa_unsigned by lia. exact OUT.
  - intros Wv. apply WM. apply W1. apply W0. exact Wv.
Qed.

End ZHelp.

Lemma blk_cells_size : forall a b n bs, 0 <= n -> Z.of_nat (cells_size [C8 a; C8 b; CB (Z.to_nat n) bs]) = 16 + n.
Proof. intros a b n bs N0. unfold cells_size. cbn [csize fold_right]. rewrite !Nat2Z.inj_add, Z2Nat.id by lia. cbn. lia. Qed.

Lemma Lz_BUF : DSL_BUF_MAX DslZlib.Lz = 65536%N. Proof. reflexivity. Qed.
Lemma Lz_LIVE : DSL_LIVE_MAX DslZlib.Lz = 4194304%N. Proof. reflexivity. Qed.
Lemma Lz_HDR : DSL_ARENA_HDR DslZlib.Lz = 16%N. Proof. reflexivity. Qed.

Section R3.
  Context {rc : runConstT}.
  Hypothesis MALLOC : rmalloc_stmt.

  (** the block an inlined zalloc leaves: header (next = old arena, size = total) + zeroed payload *)
  Definition BC (arena total : Z) : list cell :=
    [C8 (Z_to_bv 64 arena); C8 (Z_to_bv 64 total); CB (Z.to_nat (total - 16)) (repeat (Z_to_bv 8 0) (Z.to_nat (total - 16)))].

  (** what each inlined zalloc hands on (at the head of the next block): s0 = p = A + 16, s1 = the size register it used or keeps,
      a0 = the new live, V's arena/live updated, the new heap block, the band / statics / errno / auxv facts re-established *)
  Definition zinl_post (SPF lo B total pc : Z) (x9v : Z) (x3 x18 x19 x27 : word) (F : bvmap 5 word) (fc : bv 32)
      (v : vmc) (d : DS) (st : PState) (LB : list block) (k : pconst) (af rep : Z) (stc' : list cell) (m : word -> option byte)
      (r : bool * DS) (st' : PState) (ms' : machine_state) : Prop :=
    exists (p : bptr) (A : Z) (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : word -> option byte) (errv' : word),
      r = (true, zgrant d p total)
      /\ ms' = MS (plregs SPF (pk_cfg k) (pk_cfg_len k) y1 x3 (Z_to_bv 64 RATP) y5 y6 y7 (Z_to_bv 64 (A + 16)) (Z_to_bv 64 x9v) (Z_to_bv 64 (mv_live v + total))
                          y11 y12 y13 y14 y15 y16 y17 x18 x19 x27 y28 y29 y30 y31)
                  F (Z_to_bv 64 pc) fc None m' (seg_rom psegs)
      /\ VAT psegs m' (SPF + 520) (set_arena v A (mv_live v + total)) /\ rblock_range A total
      /\ RHEAP st' ((p, A, total) :: LB) m'
      /\ rw_cells psegs m' A (BC (mv_arena v) total)
      /\ rw_cells psegs m' (SPF + 80) (const_cells k af rep)
      /\ rw_cells psegs m' PDSL_STATICS stc'
      /\ mem_inv psegs m' /\ stk psegs m' lo SPF /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' B /\ ps_so st' = ps_so st
      /\ rpres LB SPF (r3_win SPF) m m'.

  (** Z1: sc_in's block, target_run+0x210 -> +0x270: n = 8192 (total 0x2010 = s2), cap word @112 *)
  Lemma tr_Z1 : forall (SPF lo B af rep : Z) (k : pconst) (v : vmc) (d : DS) (st : PState) (LB : list block) (stc : list cell)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32) (errv : word)
      (x1 x3 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x27 x28 x29 x30 x31 : word),
    VAT psegs m (SPF + 520) v -> vmc_wf v -> mv_live v = d_live d -> 0 <= mv_live v -> mv_live v + 8208 <= 4194304 ->
    rw_cells psegs m (SPF + 80) (const_cells k af rep) -> rw_cells psegs m PDSL_STATICS stc -> cells_size stc = 88%nat ->
    RHEAP st LB m -> rauxv_ok m B -> SPF + 1328 <= B -> B <= 2^47 -> stk psegs m lo SPF -> ATOP <= lo -> AddrP.img_hi <= lo ->
    lo <= SPF - RMALLOC_STACK -> SPF mod 16 = 0 ->
    rw_cells psegs m RERRNO [C4 errv] -> mem_inv psegs m -> frm0 fc ->
    implM psegs (DslPrimD.dsl_zalloc raw_malloc DslZlib.Lz (Z.to_N 8192) d) st
          (zinl_post SPF lo B 8208 P_Z2 0x4010 x3 (Z_to_bv 64 8208) x19 x27 F fc v d st LB k af rep stc m)
          (MS (plregs SPF (pk_cfg k) (pk_cfg_len k) x1 x3 (Z_to_bv 64 RATP) x5 x6 x7 x8 (Z_to_bv 64 0x4010) x10 x11 x12 x13 x14 x15 x16 x17
                      (Z_to_bv 64 0x2010) x19 x27 x28 x29 x30 x31)
              F (Z_to_bv 64 P_Z1) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V WF LIVE L0 LCAP BD STC STS HP AUX BB B47 ST CEIL GT LO SP16 ERR MI FRM.
    unfold plregs, P_VH_OFF, P_VH_END, P_FNV_PRIME, P_FNV_BASIS, P_Z1, P_Z2, RMALLOC_STACK in *. unfold RERRNO, PDSL_STATICS in *.
    assert (HPE : PAEF_EXT = AddrP.d_allocinj_ext) by reflexivity. assert (HPB : PAEF_BLOCK = AddrP.d_allocinj_armed) by reflexivity. assert (HPS : PDSL_STATICS = AddrP.d_dsl_alloc_armed) by reflexivity. assert (HRE : RERRNO = ltac:(let v := eval vm_compute in RERRNO in exact v)) by reflexivity.   (* 11-15: the call transports see the values *)
    pose proof (wf_live v WF) as R1. pose proof (wf_arena v WF) as R2. unfold zu64 in R1, R2.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : SPF <= 2^64) by (destruct ST as (? & ? & _); lia).
    unfold DslPrimD.dsl_zalloc. rewrite Lz_BUF, Lz_LIVE, Lz_HDR.
    apply implM_getD.
    destruct (N.ltb_spec 65536 (Z.to_N 8192)) as [NBIG|NOK]; [exfalso; clear -NBIG; lia|].
    vat_open V.
    unfold const_cells in BD. cbn [pk_c0 pk_cfg pk_cfg_len pk_pay pk_pay_len pk_seed] in BD.
    unfold P_IHDR, PDSL_STATICS, ZCAP_4010, ZCAP_2010, ZCAP_80, ZCAP_8010, ZCAP_CMP in BD.
    (* ld live,704 ; ld cap,112 ; add ; li s0,0 ; ld cmp,248 ; bltu (not taken) *)
    apply implM_prefix.
    zstep. zstep. zstep. zstep. zstep.
    destruct (N.ltb_spec 4194304 (Z.to_N (d_live d) + (16 + Z.to_N 8192))) as [LBIG|LOK].
    { exfalso. apply N2Z.inj_lt in LBIG. rewrite N2Z.inj_add, N2Z.inj_add, !Z2N.id in LBIG by lia. cbn in LBIG. lia. }
    zstep. br_f Br. clear Br.
    (* mv a0,s2 ; jal tramp_alloc_raw_malloc ; [there] j malloc *)
    zstep. zstep. zstep. apply evt_done.
    replace (Z.of_N (16 + Z.to_N 8192)) with 8208 by lia.
    eapply implMD_bind with (Q1 := fun p s' ms' =>
        rmalloc_post (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x230))) (Z_to_bv 64 SPF) x3 (Z_to_bv 64 RATP) (Z_to_bv 64 0) (Z_to_bv 64 0x4010) (Z_to_bv 64 8208) x19
                     (Z_to_bv 64 (SPF + 712)) (Z_to_bv 64 1) (Z_to_bv 64 (pk_cfg k)) (Z_to_bv 64 (SPF + 1096)) (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 1469598103934665603)
                     (Z_to_bv 64 (pk_cfg_len k)) x27 F fc st LB 8208 lo B _ (fst p) s' ms' /\ snd p = d).
    { eapply implMD_liftP.
      - unfold rmalloc_stmt in MALLOC.
        eapply (MALLOC _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ st LB 8208 lo B errv);
          rewrite ?(unsigned_lit SPF) by lia.
        + exact HP.
        + exact AUX.
        + lia.
        + exact ST.
        + exact CEIL.
        + unfold RMALLOC_STACK. lia.
        + rewrite (unsigned_lit RATP) by (unfold RATP; lia). unfold RATP. replace (RTP + -164) with RERRNO by reflexivity. exact ERR.
        + exact MI.
        + reflexivity.
        + reflexivity.
        + lia.
      - intros a s' ms' PO. apply evt_done. split; [exact PO| reflexivity]. }
    cbv beta. intros r d' s' ms' [PO E]. cbn [fst snd] in PO, E. subst d'.
    destruct r as [p|]; [| apply implMD_unr].
    destruct PO as (t0 & t1 & t2 & ra0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3 & t4 & t5 & t6 & m2 & errv2 & -> & MI2 & ST2 & ERR2 & AUX2 & HPR & FAE & SOE & RR).
    destruct RR as (A & junkb & -> & BR & HEAP2 & BLK & _).
    pose proof BR as (BA1 & BA2 & BA3 & BA4 & BA5).
    rewrite ?(unsigned_lit SPF) in ST2, HPR by lia. rewrite (unsigned_lit RATP) in ERR2 by (unfold RATP; lia). unfold RATP in ERR2.
    replace (RTP + -164) with RERRNO in ERR2 by reflexivity.
    replace (ret_pc (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x230)))) with (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x230)))
      by (symmetry; apply ret_pc_even; [lia| reflexivity]).
    (* everything at/above SPF and the image statics ride through malloc *)
    assert (V2 : rw_cells psegs m2 (SPF + 520) (vcells v)) by (eapply rheap_pres_rw_cells; [exact HPR| vat_close; exact V| left; lia]).
    lazymatch type of BD with rw_cells _ _ _ ?cs =>
      assert (BD2 : rw_cells psegs m2 (SPF + 80) cs) by (eapply rheap_pres_rw_cells; [exact HPR| exact BD| left; lia]) end.
    assert (STC2 : rw_cells psegs m2 PDSL_STATICS stc).
    { eapply rheap_pres_rw_cells; [exact HPR| exact STC|]. right; left. rewrite STS. unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; unfold PDSL_STATICS; lia. }
    clear V BD STC ST MI ERR.
    pose proof (munch_refl [(A, A + 8208); (SPF + 520 + 176, SPF + 520 + 192)] m2) as MU2. pose proof (wmono_refl psegs m2) as WM2.
    apply implM_modify_ret.
    (* beqz a0 (not taken: A > 0) ; mv s0,a0 ; li a1,0 ; mv a2,s2 ; jal memset *)
    zstep. br_f Br. clear Br. zstep. zstep. zstep. zstep.
    vat_open V2.
    assert (HPS2 : PDSL_STATICS = AddrP.d_dsl_alloc_armed) by reflexivity. assert (HRE2 : RERRNO = ltac:(let v := eval vm_compute in RERRNO in exact v)) by reflexivity.   (* 11-15: values for the call transport *)
    call (memset_specZ A 0 8208); [lia| lia| lia| lia| exact BLK| exact MI2|].
    change (Z.to_nat 8208) with (Z.to_nat (16 + 8192)) in POST.
    apply zero_block_split in POST; [| lia]. destruct POST as [BH BP].
    (* ld arena,696 ; sd s2,8(s0) ; sd a0,0(s0) ; ld live,704 ; add ; sd s0,696 ; sd a0,704 ; addi s0,16 ; j *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    (* the post *)
    apply evt_done. unfold zinl_post, plregs, P_VH_OFF, P_VH_END, P_FNV_PRIME, P_FNV_BASIS, P_Z2, PDSL_STATICS, RERRNO. do 19 eexists.
    split; [reflexivity|]. split; [reflexivity|].
    split; [vat_close; eassumption|]. split; [exact BR|].
    split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HEAP2| exact MU2| exact WM2|].
             constructor; [right; right; exists (p, A, 8208); split; [left; reflexivity| cbn; lia]|].
             constructor; [left; cbn; lia| constructor]. }
    split. { unfold BC. change (8208 - 16) with 8192.
             apply (proj2 (rw_cells_app psegs _ A [C8 (Z_to_bv 64 (mv_arena v)); C8 (Z_to_bv 64 8208)] [CB (Z.to_nat 8192) (repeat (Z_to_bv 8 0) (Z.to_nat 8192))])).
             split; [exact BH|]. cbn [cells_size csize Nat.add]. replace (A + Z.of_nat 16) with (A + 16) by lia. exact BP. }
    split. { unfold const_cells. cbn [pk_c0 pk_cfg pk_cfg_len pk_pay pk_pay_len pk_seed]. unfold P_IHDR, PDSL_STATICS, ZCAP_4010, ZCAP_2010, ZCAP_80, ZCAP_8010, ZCAP_CMP.
             assumption. }
    split; [assumption|]. split; [assumption|]. split; [exact ST2|]. split; [exact ERR2|].
    split; [eapply rauxv_ok_frame; [exact AUX2| exact MU2| exact WM2|]; constructor; [cbn; unfold RAUXV_CELL; lia| constructor; [cbn; unfold RAUXV_CELL; lia| constructor]]|].
    split; [exact SOE|].
    eapply (zinl_pres_grant st s' LB SPF lo A 8208 p [(SPF + 520 + 176, SPF + 520 + 192)] m m m2);
      [exact HP| apply rpres_refl| | exact MU2| exact WM2| | | exact CEIL| exact GT| lia].
    - eapply rheap_pres_trans; [apply rheap_pres_refl'| eapply rheap_pres_weaken; [exact HPR| lia| intros b Hb; exact Hb]].
    - constructor; [| constructor]. cbn. intros a Ha. left. unfold vwin_al. lia.
    - eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HEAP2| exact MU2| exact WM2|].
      constructor; [right; right; exists (p, A, 8208); split; [left; reflexivity| cbn; lia]|].
      constructor; [left; cbn; lia| constructor].
  Qed.

  (** the shared middle of Z2 .. Z4 after the size test: malloc of [total] (in s1), memset, header, V's arena/live *)
  (** Z2: sc_out's block, target_run+0x270 -> +0x2cc: n = 16384 (total 0x4010 = s1), cap word @104; stores the previous p (s0) to sc_in first *)
  Lemma tr_Z2 : forall (SPF lo B af rep : Z) (k : pconst) (v : vmc) (d : DS) (st : PState) (LB : list block)
      (armed far p1v scin scout scdict scwin : Z) (pad1 pad2 ihdr : list byte)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32) (errv : word)
      (x1 x3 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31 : word),
    VAT psegs m (SPF + 520) v -> vmc_wf v -> mv_live v = d_live d -> 0 <= mv_live v -> mv_live v + 16400 <= 4194304 -> 0 <= p1v < 2^64 ->
    length pad1 = 3%nat -> length pad2 = 3%nat -> length ihdr = 48%nat ->
    rw_cells psegs m (SPF + 80) (const_cells k af rep) ->
    rw_cells psegs m PDSL_STATICS (statics_cells armed far pad1 pad2 scin scout scdict scwin ihdr) ->
    RHEAP st LB m -> rauxv_ok m B -> SPF + 1328 <= B -> B <= 2^47 -> stk psegs m lo SPF -> ATOP <= lo -> AddrP.img_hi <= lo ->
    lo <= SPF - RMALLOC_STACK -> SPF mod 16 = 0 ->
    rw_cells psegs m RERRNO [C4 errv] -> mem_inv psegs m -> frm0 fc ->
    implM psegs (DslPrimD.dsl_zalloc raw_malloc DslZlib.Lz (Z.to_N 16384) d) st
          (zinl_post SPF lo B 16400 P_Z3 0x4010 x3 x18 x19 x27 F fc v d st LB k af rep
                     (statics_cells armed far pad1 pad2 p1v scout scdict scwin ihdr) m)
          (MS (plregs SPF (pk_cfg k) (pk_cfg_len k) x1 x3 (Z_to_bv 64 RATP) x5 x6 x7 (Z_to_bv 64 p1v) (Z_to_bv 64 0x4010) (Z_to_bv 64 (mv_live v))
                      x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31)
              F (Z_to_bv 64 P_Z2) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V WF LIVE L0 LCAP P1R L1 L2 L3 BD STC HP AUX BB B47 ST CEIL GT LO SP16 ERR MI FRM.
    assert (HPS : PDSL_STATICS = AddrP.d_dsl_alloc_armed) by reflexivity. assert (HPE : PAEF_EXT = AddrP.d_allocinj_ext) by reflexivity. assert (HPB : PAEF_BLOCK = AddrP.d_allocinj_armed) by reflexivity.
    unfold plregs, P_VH_OFF, P_VH_END, P_FNV_PRIME, P_FNV_BASIS, P_Z2, P_Z3, RMALLOC_STACK in *. unfold RERRNO, PDSL_STATICS in *. unfold statics_cells in STC.
    pose proof (wf_live v WF) as R1. pose proof (wf_arena v WF) as R2. unfold zu64 in R1, R2.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : SPF <= 2^64) by (destruct ST as (? & ? & _); lia).
    pose proof (munch_refl [(PDSL_STATICS + 8, PDSL_STATICS + 16)] m) as MU. pose proof (wmono_refl psegs m) as WM. unfold PDSL_STATICS in MU.
    unfold DslPrimD.dsl_zalloc. rewrite Lz_BUF, Lz_LIVE, Lz_HDR.
    apply implM_getD.
    destruct (N.ltb_spec 65536 (Z.to_N 16384)) as [NBIG|NOK]; [exfalso; clear -NBIG; lia|].
    vat_open V.
    unfold const_cells in BD. cbn [pk_c0 pk_cfg pk_cfg_len pk_pay pk_pay_len pk_seed] in BD.
    unfold P_IHDR, PDSL_STATICS, ZCAP_4010, ZCAP_2010, ZCAP_80, ZCAP_8010, ZCAP_CMP in BD.
    (* ld cap,104 ; add ; sd s0 -> sc_in (8(s8)) ; ld cmp,248 ; bltu (not taken) *)
    apply implM_prefix.
    zstep. zstep. zstep. zstep.
    destruct (N.ltb_spec 4194304 (Z.to_N (d_live d) + (16 + Z.to_N 16384))) as [LBIG|LOK].
    { exfalso. apply N2Z.inj_lt in LBIG. rewrite N2Z.inj_add, N2Z.inj_add, !Z2N.id in LBIG by lia. cbn in LBIG. lia. }
    zstep. br_f Br. clear Br.
    (* mv a0,s1 ; jal tramp_alloc_raw_malloc ; [there] j malloc *)
    zstep. zstep. zstep. apply evt_done.
    replace (Z.of_N (16 + Z.to_N 16384)) with 16400 by lia.
    eapply implMD_bind with (Q1 := fun p s' ms' =>
        rmalloc_post (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x28c))) (Z_to_bv 64 SPF) x3 (Z_to_bv 64 RATP) (Z_to_bv 64 p1v) (Z_to_bv 64 0x4010) x18 x19
                     (Z_to_bv 64 (SPF + 712)) (Z_to_bv 64 1) (Z_to_bv 64 (pk_cfg k)) (Z_to_bv 64 (SPF + 1096)) (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 1469598103934665603)
                     (Z_to_bv 64 (pk_cfg_len k)) x27 F fc st LB 16400 lo B _ (fst p) s' ms' /\ snd p = d).
    { eapply implMD_liftP.
      - unfold rmalloc_stmt in MALLOC.
        eapply (MALLOC _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ st LB 16400 lo B errv);
          rewrite ?(unsigned_lit SPF) by lia.
        + eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|]. constructor; [right; left; unfold RLIBC, RCTX, RSSP_GUARD, RGOT_SSP; cbn; lia| constructor].
        + eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|]. constructor; [cbn; unfold RAUXV_CELL; lia| constructor].
        + lia.
        + eassumption.
        + exact CEIL.
        + unfold RMALLOC_STACK. lia.
        + rewrite (unsigned_lit RATP) by (unfold RATP; lia). unfold RATP. replace (RTP + -164) with RERRNO by reflexivity. eassumption.
        + eassumption.
        + reflexivity.
        + reflexivity.
        + lia.
      - intros a s' ms' PO. apply evt_done. split; [exact PO| reflexivity]. }
    cbv beta. intros r d' s' ms' [PO E]. cbn [fst snd] in PO, E. subst d'.
    destruct r as [p|]; [| apply implMD_unr].
    destruct PO as (t0 & t1 & t2 & ra0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3 & t4 & t5 & t6 & m2 & errv2 & -> & MI2 & ST2 & ERR2 & AUX2 & HPR & FAE & SOE & RR).
    destruct RR as (A & junkb & -> & BR & HEAP2 & BLK & _).
    pose proof BR as (BA1 & BA2 & BA3 & BA4 & BA5).
    rewrite ?(unsigned_lit SPF) in ST2, HPR by lia. rewrite (unsigned_lit RATP) in ERR2 by (unfold RATP; lia). unfold RATP in ERR2.
    replace (RTP + -164) with RERRNO in ERR2 by reflexivity.
    lazymatch type of MU with munch _ m ?mx =>
      assert (P0 : rpres LB SPF (r3_win SPF) m mx)
        by (eapply (rpres_of_munch st LB SPF lo); [exact HP| exact MU| exact WM| constructor; [left; cbn; intros a Ha; right; unfold PDSL_STATICS; lia| constructor]| exact CEIL| exact GT]);
      assert (HP0 : RHEAP st LB mx)
        by (eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|]; constructor; [right; left; unfold RLIBC, RCTX, RSSP_GUARD, RGOT_SSP; cbn; lia| constructor])
    end.
    replace (ret_pc (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x28c)))) with (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x28c)))
      by (symmetry; apply ret_pc_even; [lia| reflexivity]).
    assert (V2 : rw_cells psegs m2 (SPF + 520) (vcells v)) by (eapply rheap_pres_rw_cells; [exact HPR| vat_close; eassumption| left; lia]).
    lazymatch type of BD with rw_cells _ _ _ ?cs =>
      assert (BD2 : rw_cells psegs m2 (SPF + 80) cs) by (eapply rheap_pres_rw_cells; [exact HPR| exact BD| left; lia]) end.
    lazymatch type of STC with rw_cells _ _ _ ?cs =>
      assert (STC2 : rw_cells psegs m2 PDSL_STATICS cs) by (eapply rheap_pres_rw_cells; [exact HPR| exact STC| right; left; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; unfold PDSL_STATICS; lia]) end.
    clear BD STC.
    pose proof (munch_refl [(A, A + 16400); (SPF + 520 + 176, SPF + 520 + 192)] m2) as MU2. pose proof (wmono_refl psegs m2) as WM2.
    apply implM_modify_ret.
    (* beqz a0 (not taken: A > 0) ; mv s0,a0 ; li a1,0 ; mv a2,s1 ; jal memset *)
    zstep. br_f Br. clear Br. zstep. zstep. zstep. zstep.
    vat_open V2.
    assert (HPS2 : PDSL_STATICS = AddrP.d_dsl_alloc_armed) by reflexivity. assert (HRE2 : RERRNO = ltac:(let v := eval vm_compute in RERRNO in exact v)) by reflexivity.   (* 11-15: values for the call transport *)
    call (memset_specZ A 0 16400); [lia| lia| lia| lia| exact BLK| exact MI2|].
    change (Z.to_nat 16400) with (Z.to_nat (16 + 16384)) in POST.
    apply zero_block_split in POST; [| lia]. destruct POST as [BH BP].
    (* ld arena ; sd s1,8(s0) ; sd a0,0(s0) ; ld live ; add ; sd arena ; sd live ; addi s0,16 ; j *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    apply evt_done. unfold zinl_post, plregs, P_VH_OFF, P_VH_END, P_FNV_PRIME, P_FNV_BASIS, P_Z3, PDSL_STATICS, RERRNO. do 19 eexists.
    split; [reflexivity|]. split; [reflexivity|].
    split; [vat_close; eassumption|]. split; [exact BR|].
    split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HEAP2| exact MU2| exact WM2|].
             constructor; [right; right; exists (p, A, 16400); split; [left; reflexivity| cbn; lia]|].
             constructor; [left; cbn; lia| constructor]. }
    split. { unfold BC. change (16400 - 16) with 16384.
             apply (proj2 (rw_cells_app psegs _ A [C8 (Z_to_bv 64 (mv_arena v)); C8 (Z_to_bv 64 16400)] [CB (Z.to_nat 16384) (repeat (Z_to_bv 8 0) (Z.to_nat 16384))])).
             split; [exact BH|]. cbn [cells_size csize Nat.add]. replace (A + Z.of_nat 16) with (A + 16) by lia. exact BP. }
    split. { unfold const_cells. cbn [pk_c0 pk_cfg pk_cfg_len pk_pay pk_pay_len pk_seed]. unfold P_IHDR, PDSL_STATICS, ZCAP_4010, ZCAP_2010, ZCAP_80, ZCAP_8010, ZCAP_CMP.
             assumption. }
    split; [assumption|]. split; [assumption|]. split; [exact ST2|]. split; [exact ERR2|].
    split; [eapply rauxv_ok_frame; [exact AUX2| exact MU2| exact WM2|]; constructor; [cbn; unfold RAUXV_CELL; lia| constructor; [cbn; unfold RAUXV_CELL; lia| constructor]]|].
    split; [exact SOE|].
    eapply (zinl_pres_grant st s' LB SPF lo A 16400 p [(SPF + 520 + 176, SPF + 520 + 192)] m m0 m2);
      [exact HP| exact P0| | exact MU2| exact WM2| | | exact CEIL| exact GT| lia].
    - eapply rheap_pres_weaken; [exact HPR| lia| intros b Hb; exact Hb].
    - constructor; [| constructor]. cbn. intros a Ha. left. unfold vwin_al. lia.
    - eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HEAP2| exact MU2| exact WM2|].
      constructor; [right; right; exists (p, A, 16400); split; [left; reflexivity| cbn; lia]|].
      constructor; [left; cbn; lia| constructor].
  Qed.

  (** Z3: sc_dict's block, target_run+0x2cc -> +0x32c: n = 32768 (total 0x8010 -> s1 from @136), cap word @232; stores the previous p to sc_out first *)
  Lemma tr_Z3 : forall (SPF lo B af rep : Z) (k : pconst) (v : vmc) (d : DS) (st : PState) (LB : list block)
      (armed far p2v scin scout scdict scwin : Z) (pad1 pad2 ihdr : list byte)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32) (errv : word)
      (x1 x3 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31 : word),
    VAT psegs m (SPF + 520) v -> vmc_wf v -> mv_live v = d_live d -> 0 <= mv_live v -> mv_live v + 32784 <= 4194304 -> 0 <= p2v < 2^64 ->
    length pad1 = 3%nat -> length pad2 = 3%nat -> length ihdr = 48%nat ->
    rw_cells psegs m (SPF + 80) (const_cells k af rep) ->
    rw_cells psegs m PDSL_STATICS (statics_cells armed far pad1 pad2 scin scout scdict scwin ihdr) ->
    RHEAP st LB m -> rauxv_ok m B -> SPF + 1328 <= B -> B <= 2^47 -> stk psegs m lo SPF -> ATOP <= lo -> AddrP.img_hi <= lo ->
    lo <= SPF - RMALLOC_STACK -> SPF mod 16 = 0 ->
    rw_cells psegs m RERRNO [C4 errv] -> mem_inv psegs m -> frm0 fc ->
    implM psegs (DslPrimD.dsl_zalloc raw_malloc DslZlib.Lz (Z.to_N 32768) d) st
          (zinl_post SPF lo B 32784 P_Z4 0x8010 x3 x18 x19 x27 F fc v d st LB k af rep
                     (statics_cells armed far pad1 pad2 scin p2v scdict scwin ihdr) m)
          (MS (plregs SPF (pk_cfg k) (pk_cfg_len k) x1 x3 (Z_to_bv 64 RATP) x5 x6 x7 (Z_to_bv 64 p2v) (Z_to_bv 64 0x4010) (Z_to_bv 64 (mv_live v))
                      x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31)
              F (Z_to_bv 64 P_Z3) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V WF LIVE L0 LCAP P1R L1 L2 L3 BD STC HP AUX BB B47 ST CEIL GT LO SP16 ERR MI FRM.
    unfold plregs, P_VH_OFF, P_VH_END, P_FNV_PRIME, P_FNV_BASIS, P_Z3, P_Z4, RMALLOC_STACK in *. unfold RERRNO, PDSL_STATICS in *. unfold statics_cells in STC.
    pose proof (wf_live v WF) as R1. pose proof (wf_arena v WF) as R2. unfold zu64 in R1, R2.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : SPF <= 2^64) by (destruct ST as (? & ? & _); lia).
    pose proof (munch_refl [(PDSL_STATICS + 16, PDSL_STATICS + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM. unfold PDSL_STATICS in MU.
    unfold DslPrimD.dsl_zalloc. rewrite Lz_BUF, Lz_LIVE, Lz_HDR.
    apply implM_getD.
    destruct (N.ltb_spec 65536 (Z.to_N 32768)) as [NBIG|NOK]; [exfalso; clear -NBIG; lia|].
    vat_open V.
    unfold const_cells in BD. cbn [pk_c0 pk_cfg pk_cfg_len pk_pay pk_pay_len pk_seed] in BD.
    unfold P_IHDR, PDSL_STATICS, ZCAP_4010, ZCAP_2010, ZCAP_80, ZCAP_8010, ZCAP_CMP in BD.
    (* ld cap,232 ; add ; sd s0 -> sc_out (16(s8)) ; ld s1,136 ; ld cmp,248 ; bltu (not taken) *)
    apply implM_prefix.
    zstep. zstep. zstep. zstep. zstep.
    destruct (N.ltb_spec 4194304 (Z.to_N (d_live d) + (16 + Z.to_N 32768))) as [LBIG|LOK].
    { exfalso. apply N2Z.inj_lt in LBIG. rewrite N2Z.inj_add, N2Z.inj_add, !Z2N.id in LBIG by lia. cbn in LBIG. lia. }
    zstep. br_f Br. clear Br.
    (* mv a0,s1 ; jal tramp_alloc_raw_malloc ; [there] j malloc *)
    zstep. zstep. zstep. apply evt_done.
    replace (Z.of_N (16 + Z.to_N 32768)) with 32784 by lia.
    eapply implMD_bind with (Q1 := fun p s' ms' =>
        rmalloc_post (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x2ec))) (Z_to_bv 64 SPF) x3 (Z_to_bv 64 RATP) (Z_to_bv 64 p2v) (Z_to_bv 64 0x8010) x18 x19
                     (Z_to_bv 64 (SPF + 712)) (Z_to_bv 64 1) (Z_to_bv 64 (pk_cfg k)) (Z_to_bv 64 (SPF + 1096)) (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 1469598103934665603)
                     (Z_to_bv 64 (pk_cfg_len k)) x27 F fc st LB 32784 lo B _ (fst p) s' ms' /\ snd p = d).
    { eapply implMD_liftP.
      - unfold rmalloc_stmt in MALLOC.
        eapply (MALLOC _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ st LB 32784 lo B errv);
          rewrite ?(unsigned_lit SPF) by lia.
        + eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|]. constructor; [right; left; unfold RLIBC, RCTX, RSSP_GUARD, RGOT_SSP; cbn; lia| constructor].
        + eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|]. constructor; [cbn; unfold RAUXV_CELL; lia| constructor].
        + lia.
        + eassumption.
        + exact CEIL.
        + unfold RMALLOC_STACK. lia.
        + rewrite (unsigned_lit RATP) by (unfold RATP; lia). unfold RATP. replace (RTP + -164) with RERRNO by reflexivity. eassumption.
        + eassumption.
        + reflexivity.
        + reflexivity.
        + lia.
      - intros a s' ms' PO. apply evt_done. split; [exact PO| reflexivity]. }
    cbv beta. intros r d' s' ms' [PO E]. cbn [fst snd] in PO, E. subst d'.
    destruct r as [p|]; [| apply implMD_unr].
    destruct PO as (t0 & t1 & t2 & ra0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3 & t4 & t5 & t6 & m2 & errv2 & -> & MI2 & ST2 & ERR2 & AUX2 & HPR & FAE & SOE & RR).
    destruct RR as (A & junkb & -> & BR & HEAP2 & BLK & _).
    pose proof BR as (BA1 & BA2 & BA3 & BA4 & BA5).
    rewrite ?(unsigned_lit SPF) in ST2, HPR by lia. rewrite (unsigned_lit RATP) in ERR2 by (unfold RATP; lia). unfold RATP in ERR2.
    replace (RTP + -164) with RERRNO in ERR2 by reflexivity.
    lazymatch type of MU with munch _ m ?mx =>
      assert (P0 : rpres LB SPF (r3_win SPF) m mx)
        by (eapply (rpres_of_munch st LB SPF lo); [exact HP| exact MU| exact WM| constructor; [left; cbn; intros a Ha; right; unfold PDSL_STATICS; lia| constructor]| exact CEIL| exact GT]);
      assert (HP0 : RHEAP st LB mx)
        by (eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|]; constructor; [right; left; unfold RLIBC, RCTX, RSSP_GUARD, RGOT_SSP; cbn; lia| constructor])
    end.
    replace (ret_pc (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x2ec)))) with (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x2ec)))
      by (symmetry; apply ret_pc_even; [lia| reflexivity]).
    assert (V2 : rw_cells psegs m2 (SPF + 520) (vcells v)) by (eapply rheap_pres_rw_cells; [exact HPR| vat_close; eassumption| left; lia]).
    lazymatch type of BD with rw_cells _ _ _ ?cs =>
      assert (BD2 : rw_cells psegs m2 (SPF + 80) cs) by (eapply rheap_pres_rw_cells; [exact HPR| exact BD| left; lia]) end.
    lazymatch type of STC with rw_cells _ _ _ ?cs =>
      assert (STC2 : rw_cells psegs m2 PDSL_STATICS cs) by (eapply rheap_pres_rw_cells; [exact HPR| exact STC| right; left; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; unfold PDSL_STATICS; lia]) end.
    clear BD STC.
    pose proof (munch_refl [(A, A + 32784); (SPF + 520 + 176, SPF + 520 + 192)] m2) as MU2. pose proof (wmono_refl psegs m2) as WM2.
    apply implM_modify_ret.
    (* beqz a0 (not taken: A > 0) ; mv s0,a0 ; li a1,0 ; mv a2,s1 ; jal memset *)
    zstep. br_f Br. clear Br. zstep. zstep. zstep. zstep.
    vat_open V2.
    assert (HPS2 : PDSL_STATICS = AddrP.d_dsl_alloc_armed) by reflexivity. assert (HRE2 : RERRNO = ltac:(let v := eval vm_compute in RERRNO in exact v)) by reflexivity.   (* 11-15: values for the call transport *)
    call (memset_specZ A 0 32784); [lia| lia| lia| lia| exact BLK| exact MI2|].
    change (Z.to_nat 32784) with (Z.to_nat (16 + 32768)) in POST.
    apply zero_block_split in POST; [| lia]. destruct POST as [BH BP].
    (* ld arena ; sd s1,8(s0) ; sd a0,0(s0) ; ld live ; add ; sd arena ; sd live ; addi s0,16 ; j *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    apply evt_done. unfold zinl_post, plregs, P_VH_OFF, P_VH_END, P_FNV_PRIME, P_FNV_BASIS, P_Z4, PDSL_STATICS, RERRNO. do 19 eexists.
    split; [reflexivity|]. split; [reflexivity|].
    split; [vat_close; eassumption|]. split; [exact BR|].
    split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HEAP2| exact MU2| exact WM2|].
             constructor; [right; right; exists (p, A, 32784); split; [left; reflexivity| cbn; lia]|].
             constructor; [left; cbn; lia| constructor]. }
    split. { unfold BC. change (32784 - 16) with 32768.
             apply (proj2 (rw_cells_app psegs _ A [C8 (Z_to_bv 64 (mv_arena v)); C8 (Z_to_bv 64 32784)] [CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))])).
             split; [exact BH|]. cbn [cells_size csize Nat.add]. replace (A + Z.of_nat 16) with (A + 16) by lia. exact BP. }
    split. { unfold const_cells. cbn [pk_c0 pk_cfg pk_cfg_len pk_pay pk_pay_len pk_seed]. unfold P_IHDR, PDSL_STATICS, ZCAP_4010, ZCAP_2010, ZCAP_80, ZCAP_8010, ZCAP_CMP.
             assumption. }
    split; [assumption|]. split; [assumption|]. split; [exact ST2|]. split; [exact ERR2|].
    split; [eapply rauxv_ok_frame; [exact AUX2| exact MU2| exact WM2|]; constructor; [cbn; unfold RAUXV_CELL; lia| constructor; [cbn; unfold RAUXV_CELL; lia| constructor]]|].
    split; [exact SOE|].
    eapply (zinl_pres_grant st s' LB SPF lo A 32784 p [(SPF + 520 + 176, SPF + 520 + 192)] m m0 m2);
      [exact HP| exact P0| | exact MU2| exact WM2| | | exact CEIL| exact GT| lia].
    - eapply rheap_pres_weaken; [exact HPR| lia| intros b Hb; exact Hb].
    - constructor; [| constructor]. cbn. intros a Ha. left. unfold vwin_al. lia.
    - eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HEAP2| exact MU2| exact WM2|].
      constructor; [right; right; exists (p, A, 32784); split; [left; reflexivity| cbn; lia]|].
      constructor; [left; cbn; lia| constructor].
  Qed.

  (** Z4: sc_win's block, target_run+0x32c -> +0x384: n = 32768 (total 0x8010 = s1), cap word @232; stores the previous p to sc_dict first *)
  Lemma tr_Z4 : forall (SPF lo B af rep : Z) (k : pconst) (v : vmc) (d : DS) (st : PState) (LB : list block)
      (armed far p3v scin scout scdict scwin : Z) (pad1 pad2 ihdr : list byte)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32) (errv : word)
      (x1 x3 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31 : word),
    VAT psegs m (SPF + 520) v -> vmc_wf v -> mv_live v = d_live d -> 0 <= mv_live v -> mv_live v + 32784 <= 4194304 -> 0 <= p3v < 2^64 ->
    length pad1 = 3%nat -> length pad2 = 3%nat -> length ihdr = 48%nat ->
    rw_cells psegs m (SPF + 80) (const_cells k af rep) ->
    rw_cells psegs m PDSL_STATICS (statics_cells armed far pad1 pad2 scin scout scdict scwin ihdr) ->
    RHEAP st LB m -> rauxv_ok m B -> SPF + 1328 <= B -> B <= 2^47 -> stk psegs m lo SPF -> ATOP <= lo -> AddrP.img_hi <= lo ->
    lo <= SPF - RMALLOC_STACK -> SPF mod 16 = 0 ->
    rw_cells psegs m RERRNO [C4 errv] -> mem_inv psegs m -> frm0 fc ->
    implM psegs (DslPrimD.dsl_zalloc raw_malloc DslZlib.Lz (Z.to_N 32768) d) st
          (zinl_post SPF lo B 32784 P_LH0 0x8010 x3 x18 x19 x27 F fc v d st LB k af rep
                     (statics_cells armed far pad1 pad2 scin scout p3v scwin ihdr) m)
          (MS (plregs SPF (pk_cfg k) (pk_cfg_len k) x1 x3 (Z_to_bv 64 RATP) x5 x6 x7 (Z_to_bv 64 p3v) (Z_to_bv 64 0x8010) (Z_to_bv 64 (mv_live v))
                      x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31)
              F (Z_to_bv 64 P_Z4) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V WF LIVE L0 LCAP P1R L1 L2 L3 BD STC HP AUX BB B47 ST CEIL GT LO SP16 ERR MI FRM.
    unfold plregs, P_VH_OFF, P_VH_END, P_FNV_PRIME, P_FNV_BASIS, P_Z4, P_LH0, RMALLOC_STACK in *. unfold RERRNO, PDSL_STATICS in *. unfold statics_cells in STC.
    pose proof (wf_live v WF) as R1. pose proof (wf_arena v WF) as R2. unfold zu64 in R1, R2.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : SPF <= 2^64) by (destruct ST as (? & ? & _); lia).
    pose proof (munch_refl [(PDSL_STATICS + 24, PDSL_STATICS + 32)] m) as MU. pose proof (wmono_refl psegs m) as WM. unfold PDSL_STATICS in MU.
    unfold DslPrimD.dsl_zalloc. rewrite Lz_BUF, Lz_LIVE, Lz_HDR.
    apply implM_getD.
    destruct (N.ltb_spec 65536 (Z.to_N 32768)) as [NBIG|NOK]; [exfalso; clear -NBIG; lia|].
    vat_open V.
    unfold const_cells in BD. cbn [pk_c0 pk_cfg pk_cfg_len pk_pay pk_pay_len pk_seed] in BD.
    unfold P_IHDR, PDSL_STATICS, ZCAP_4010, ZCAP_2010, ZCAP_80, ZCAP_8010, ZCAP_CMP in BD.
    (* ld cap,232 ; add a0 ; sd s0 -> sc_dict (24(s8)) ; ld cmp,248 ; bltu (not taken) *)
    apply implM_prefix.
    zstep. zstep. zstep. zstep.
    destruct (N.ltb_spec 4194304 (Z.to_N (d_live d) + (16 + Z.to_N 32768))) as [LBIG|LOK].
    { exfalso. apply N2Z.inj_lt in LBIG. rewrite N2Z.inj_add, N2Z.inj_add, !Z2N.id in LBIG by lia. cbn in LBIG. lia. }
    zstep. br_f Br. clear Br.
    (* mv a0,s1 ; jal tramp_alloc_raw_malloc ; [there] j malloc *)
    zstep. zstep. zstep. apply evt_done.
    replace (Z.of_N (16 + Z.to_N 32768)) with 32784 by lia.
    eapply implMD_bind with (Q1 := fun p s' ms' =>
        rmalloc_post (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x348))) (Z_to_bv 64 SPF) x3 (Z_to_bv 64 RATP) (Z_to_bv 64 p3v) (Z_to_bv 64 0x8010) x18 x19
                     (Z_to_bv 64 (SPF + 712)) (Z_to_bv 64 1) (Z_to_bv 64 (pk_cfg k)) (Z_to_bv 64 (SPF + 1096)) (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 1469598103934665603)
                     (Z_to_bv 64 (pk_cfg_len k)) x27 F fc st LB 32784 lo B _ (fst p) s' ms' /\ snd p = d).
    { eapply implMD_liftP.
      - unfold rmalloc_stmt in MALLOC.
        eapply (MALLOC _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ st LB 32784 lo B errv);
          rewrite ?(unsigned_lit SPF) by lia.
        + eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|]. constructor; [right; left; unfold RLIBC, RCTX, RSSP_GUARD, RGOT_SSP; cbn; lia| constructor].
        + eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|]. constructor; [cbn; unfold RAUXV_CELL; lia| constructor].
        + lia.
        + eassumption.
        + exact CEIL.
        + unfold RMALLOC_STACK. lia.
        + rewrite (unsigned_lit RATP) by (unfold RATP; lia). unfold RATP. replace (RTP + -164) with RERRNO by reflexivity. eassumption.
        + eassumption.
        + reflexivity.
        + reflexivity.
        + lia.
      - intros a s' ms' PO. apply evt_done. split; [exact PO| reflexivity]. }
    cbv beta. intros r d' s' ms' [PO E]. cbn [fst snd] in PO, E. subst d'.
    destruct r as [p|]; [| apply implMD_unr].
    destruct PO as (t0 & t1 & t2 & ra0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3 & t4 & t5 & t6 & m2 & errv2 & -> & MI2 & ST2 & ERR2 & AUX2 & HPR & FAE & SOE & RR).
    destruct RR as (A & junkb & -> & BR & HEAP2 & BLK & _).
    pose proof BR as (BA1 & BA2 & BA3 & BA4 & BA5).
    rewrite ?(unsigned_lit SPF) in ST2, HPR by lia. rewrite (unsigned_lit RATP) in ERR2 by (unfold RATP; lia). unfold RATP in ERR2.
    replace (RTP + -164) with RERRNO in ERR2 by reflexivity.
    lazymatch type of MU with munch _ m ?mx =>
      assert (P0 : rpres LB SPF (r3_win SPF) m mx)
        by (eapply (rpres_of_munch st LB SPF lo); [exact HP| exact MU| exact WM| constructor; [left; cbn; intros a Ha; right; unfold PDSL_STATICS; lia| constructor]| exact CEIL| exact GT]);
      assert (HP0 : RHEAP st LB mx)
        by (eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|]; constructor; [right; left; unfold RLIBC, RCTX, RSSP_GUARD, RGOT_SSP; cbn; lia| constructor])
    end.
    replace (ret_pc (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x348)))) with (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x348)))
      by (symmetry; apply ret_pc_even; [lia| reflexivity]).
    assert (V2 : rw_cells psegs m2 (SPF + 520) (vcells v)) by (eapply rheap_pres_rw_cells; [exact HPR| vat_close; eassumption| left; lia]).
    lazymatch type of BD with rw_cells _ _ _ ?cs =>
      assert (BD2 : rw_cells psegs m2 (SPF + 80) cs) by (eapply rheap_pres_rw_cells; [exact HPR| exact BD| left; lia]) end.
    lazymatch type of STC with rw_cells _ _ _ ?cs =>
      assert (STC2 : rw_cells psegs m2 PDSL_STATICS cs) by (eapply rheap_pres_rw_cells; [exact HPR| exact STC| right; left; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; unfold PDSL_STATICS; lia]) end.
    clear BD STC.
    pose proof (munch_refl [(A, A + 32784); (SPF + 520 + 176, SPF + 520 + 192)] m2) as MU2. pose proof (wmono_refl psegs m2) as WM2.
    apply implM_modify_ret.
    (* beqz a0 (not taken: A > 0) ; mv s0,a0 ; li a1,0 ; mv a2,s1 ; jal memset *)
    zstep. br_f Br. clear Br. zstep. zstep. zstep. zstep.
    vat_open V2.
    assert (HPS2 : PDSL_STATICS = AddrP.d_dsl_alloc_armed) by reflexivity. assert (HRE2 : RERRNO = ltac:(let v := eval vm_compute in RERRNO in exact v)) by reflexivity.   (* 11-15: values for the call transport *)
    call (memset_specZ A 0 32784); [lia| lia| lia| lia| exact BLK| exact MI2|].
    change (Z.to_nat 32784) with (Z.to_nat (16 + 32768)) in POST.
    apply zero_block_split in POST; [| lia]. destruct POST as [BH BP].
    (* ld arena ; sd s1,8(s0) ; sd a0,0(s0) ; ld live ; add ; sd arena ; sd live ; addi s0,16 ; j *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    apply evt_done. unfold zinl_post, plregs, P_VH_OFF, P_VH_END, P_FNV_PRIME, P_FNV_BASIS, P_LH0, PDSL_STATICS, RERRNO. do 19 eexists.
    split; [reflexivity|]. split; [reflexivity|].
    split; [vat_close; eassumption|]. split; [exact BR|].
    split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HEAP2| exact MU2| exact WM2|].
             constructor; [right; right; exists (p, A, 32784); split; [left; reflexivity| cbn; lia]|].
             constructor; [left; cbn; lia| constructor]. }
    split. { unfold BC. change (32784 - 16) with 32768.
             apply (proj2 (rw_cells_app psegs _ A [C8 (Z_to_bv 64 (mv_arena v)); C8 (Z_to_bv 64 32784)] [CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))])).
             split; [exact BH|]. cbn [cells_size csize Nat.add]. replace (A + Z.of_nat 16) with (A + 16) by lia. exact BP. }
    split. { unfold const_cells. cbn [pk_c0 pk_cfg pk_cfg_len pk_pay pk_pay_len pk_seed]. unfold P_IHDR, PDSL_STATICS, ZCAP_4010, ZCAP_2010, ZCAP_80, ZCAP_8010, ZCAP_CMP.
             assumption. }
    split; [assumption|]. split; [assumption|]. split; [exact ST2|]. split; [exact ERR2|].
    split; [eapply rauxv_ok_frame; [exact AUX2| exact MU2| exact WM2|]; constructor; [cbn; unfold RAUXV_CELL; lia| constructor; [cbn; unfold RAUXV_CELL; lia| constructor]]|].
    split; [exact SOE|].
    eapply (zinl_pres_grant st s' LB SPF lo A 32784 p [(SPF + 520 + 176, SPF + 520 + 192)] m m0 m2);
      [exact HP| exact P0| | exact MU2| exact WM2| | | exact CEIL| exact GT| lia].
    - eapply rheap_pres_weaken; [exact HPR| lia| intros b Hb; exact Hb].
    - constructor; [| constructor]. cbn. intros a Ha. left. unfold vwin_al. lia.
    - eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HEAP2| exact MU2| exact WM2|].
      constructor; [right; right; exists (p, A, 32784); split; [left; reflexivity| cbn; lia]|].
      constructor; [left; cbn; lia| constructor].
  Qed.

  (* ------------------------------------------------------------------- *)
  (** ** tr_R3: the four blocks + sc_win + the first loop test (+ dsl_unreached's entry for an empty payload), against z_beginD *)
  (* ------------------------------------------------------------------- *)
  Definition zt_begun : DslZlib.zt :=
    {| DslZlib.zt_in_ok := true; DslZlib.zt_out_ok := true; DslZlib.zt_dict_ok := true; DslZlib.zt_win_ok := true;
       DslZlib.zt_win := arr_make (Z.of_N DslZlib.SC_WIN) 0; DslZlib.zt_ihdr := 0; DslZlib.zt_next_hid := 1;
       DslZlib.zt_heads := []; DslZlib.zt_ibufs := [] |}.

  Definition begun_d (d : DS) (p1 p2 p3 p4 : bptr) : DS :=
    sd_t (zgrant (zgrant (zgrant (zgrant d p1 8208) p2 16400) p3 32784) p4 32784) zt_begun.

  Definition tr_R3_post (SPF lo B : Z) (x3 x19 x27 : word) (F : bvmap 5 word) (fc : bv 32) (k : pconst) (an af rep : Z) (d : DS)
      (st : PState) (LB : list block) (armed far : Z) (pad1 pad2 : list byte) (bits : word) (m : word -> option byte)
      (r : unit * DS) (st' : PState) (ms' : machine_state) : Prop :=
    exists (p1 p2 p3 p4 : bptr) (A1 A2 A3 A4 : Z) (y1 y5 y6 y7 y13 y14 y15 y16 y17 y18 y28 y29 y30 y31 : word) (m' : word -> option byte) (errv' : word),
      snd r = begun_d d p1 p2 p3 p4
      /\ ms' = MS (plregs SPF (pk_cfg k) (pk_cfg_len k) y1 x3 (Z_to_bv 64 RATP) y5 y6 y7 (Z_to_bv 64 (A4 + 16)) (Z_to_bv 64 0x8010)
                          (Z_to_bv 64 (Z.b2z (0 <? pk_pay_len k))) (Z_to_bv 64 (pk_pay_len k)) (Z_to_bv 64 0) y13 y14 y15 y16 y17 y18
                          (if 0 <? pk_pay_len k then x19 else Z_to_bv 64 16) x27 y28 y29 y30 y31)
                  F (Z_to_bv 64 (if 0 <? pk_pay_len k then P_LOOP_HEAD else P_TD_HEAD)) fc None m' (seg_rom psegs)
      /\ VAT psegs m' (SPF + 520) (set_arena (fresh_vmc k an) A4 90176)
      /\ rblock_range A1 8208 /\ rblock_range A2 16400 /\ rblock_range A3 32784 /\ rblock_range A4 32784
      /\ RHEAP st' ((p4, A4, 32784) :: (p3, A3, 32784) :: (p2, A2, 16400) :: (p1, A1, 8208) :: LB) m'
      /\ rw_cells psegs m' A1 (BC 0 8208) /\ rw_cells psegs m' A2 (BC A1 16400) /\ rw_cells psegs m' A3 (BC A2 32784) /\ rw_cells psegs m' A4 (BC A3 32784)
      /\ rw_cells psegs m' (SPF + 80) (const_cells k af rep)
      /\ rw_cells psegs m' PDSL_STATICS (statics_cells armed far pad1 pad2 (A1 + 16) (A2 + 16) (A3 + 16) (A4 + 16) (repeat (Z_to_bv 8 0) 48))
      /\ rw_cells psegs m' (PAEF_BLOCK + 4) [C4 bits; C4 (Z_to_bv 64 an)]
      /\ mem_inv psegs m' /\ stk psegs m' lo SPF /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' B /\ ps_so st' = ps_so st
      /\ rpres LB SPF (r3_win SPF) m m'.

  Local Ltac rideb ZP H blk := eapply rpres_rw_cells; [exact ZP| exact H| right; right; exists blk; split; [cbn [In]; repeat (first [left; reflexivity| right])| unfold BC; rewrite blk_cells_size by lia; cbn; lia]
                                                      | unfold BC; rewrite blk_cells_size by lia; unfold r3_win, vwin_al, PDSL_STATICS; intros; lia].
  Local Ltac ridea ZP H := eapply rpres_rw_cells; [exact ZP| exact H| right; left; unfold PAEF_BLOCK, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia
                                                  | unfold r3_win, vwin_al, PAEF_BLOCK, PDSL_STATICS; cbn; intros; lia].

  Lemma tr_R3 : forall (SPF lo B an af rep : Z) (k : pconst) (d : DS) (st : PState) (LB : list block)
      (armed far scin scout scdict scwin : Z) (pad1 pad2 : list byte) (bits : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32) (errv : word)
      (x1 x3 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x27 x28 x29 x30 x31 : word),
    let v := fresh_vmc k an in
    AddrP.img_hi + RMALLOC_STACK <= SPF -> SPF + 1328 <= B -> B <= 2^47 -> SPF mod 16 = 0 -> pconst_ok k -> 0 <= an < 2^31 ->
    d_live d = 0 -> d_arena d = [] ->
    length pad1 = 3%nat -> length pad2 = 3%nat -> 0 <= armed < 256 -> 0 <= far < 256 ->
    0 <= scin < 2^64 -> 0 <= scout < 2^64 -> 0 <= scdict < 2^64 -> 0 <= scwin < 2^64 ->
    VAT psegs m (SPF + 520) v -> rw_cells psegs m (SPF + 80) (const_cells k af rep) ->
    rw_cells psegs m PDSL_STATICS (statics_cells armed far pad1 pad2 scin scout scdict scwin (repeat (Z_to_bv 8 0) 48)) ->
    rw_cells psegs m (PAEF_BLOCK + 4) [C4 bits; C4 (Z_to_bv 64 an)] ->
    RHEAP st LB m -> rauxv_ok m B -> stk psegs m lo SPF -> ATOP <= lo -> AddrP.img_hi <= lo -> lo <= SPF - RMALLOC_STACK ->
    rw_cells psegs m RERRNO [C4 errv] -> mem_inv psegs m -> frm0 fc ->
    implM psegs (z_beginD raw_malloc d) st
          (tr_R3_post SPF lo B x3 x19 x27 F fc k an af rep d st LB armed far pad1 pad2 bits m)
          (MS (plregs SPF (pk_cfg k) (pk_cfg_len k) x1 x3 (Z_to_bv 64 RATP) x5 x6 x7 x8 (Z_to_bv 64 0x4010) x10 x11 x12 x13 x14 x15 x16 x17
                      (Z_to_bv 64 0x2010) x19 x27 x28 x29 x30 x31)
              F (Z_to_bv 64 P_Z1) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. cbv zeta. intros SP0 BB B47 SP16 KOK AN DL DA L1 L2 AR FR SC1 SC2 SC3 SC4 V BD STC ALLOCINJ HP AUX ST CEIL GT LO ERR MI FRM.
    pose proof LO as LO'. unfold RMALLOC_STACK in LO', SP0.
    pose proof (fresh_vmc_wf k an KOK AN) as WF.
    unfold z_beginD.
    (* ---- block 1 ---- *)
    eapply implMD_bind.
    { eapply (tr_Z1 SPF lo B af rep k (fresh_vmc k an) d st LB _ m F fc errv);
        [exact V| exact WF| cbn; lia| cbn; lia| cbn; lia| exact BD| exact STC| reflexivity| exact HP| exact AUX| exact BB| exact B47| exact ST| exact CEIL| exact GT| exact LO
        | exact SP16| exact ERR| exact MI| exact FRM]. }
    cbv beta. intros a1 d1 st1 ms1 PO.
    destruct PO as (p1 & A1 & u11 & u15 & u16 & u17 & v11 & v12 & v13 & v14 & v15 & v16 & v17 & v18 & v19 & v1a & v1b & m1 & errv1 & E & -> & V1 & BR1 & HP1 & BLK1 & BD1 & STC1 & MI1 & ST1 & ERR1 & AUX1 & SOE1 & ZP1).
    injection E as Ed Ea. subst a1 d1.
    change (rw_cells psegs m1 A1 (BC 0 8208)) in BLK1. change (VAT psegs m1 (SPF + 520) (set_arena (fresh_vmc k an) A1 8208)) in V1.
    assert (AEF1 : rw_cells psegs m1 (PAEF_BLOCK + 4) [C4 bits; C4 (Z_to_bv 64 an)]) by (ridea ZP1 ALLOCINJ).
    pose proof BR1 as (B1a & B1b & B1c & B1d & B1e).
    assert (WF1 : vmc_wf (set_arena (fresh_vmc k an) A1 8208)) by (apply set_arena_wf; [exact WF| unfold zu64; lia| unfold zu64; lia]).
    clear V BD STC ALLOCINJ HP AUX ST ERR MI.
    (* ---- block 2 ---- *)
    eapply implMD_bind.
    { eapply (tr_Z2 SPF lo B af rep k (set_arena (fresh_vmc k an) A1 8208) _ st1 ((p1, A1, 8208) :: LB) armed far (A1 + 16) scin scout scdict scwin pad1 pad2 _ m1 F fc errv1);
        [exact V1| exact WF1| cbn; lia| cbn; lia| cbn; lia| lia| exact L1| exact L2| apply repeat_length| exact BD1| exact STC1| exact HP1| exact AUX1| exact BB| exact B47
        | exact ST1| exact CEIL| exact GT| exact LO| exact SP16| exact ERR1| exact MI1| exact FRM]. }
    cbv beta. intros a2 d2 st2 ms2 PO.
    destruct PO as (p2 & A2 & u21 & u25 & u26 & u27 & v21 & v22 & v23 & v24 & v25 & v26 & v27 & v28 & v29 & v2a & v2b & m2 & errv2 & E & -> & V2 & BR2 & HP2 & BLK2 & BD2 & STC2 & MI2 & ST2 & ERR2 & AUX2 & SOE2 & ZP2).
    injection E as Ed Ea. subst a2 d2.
    change (rw_cells psegs m2 A2 (BC A1 16400)) in BLK2. change (VAT psegs m2 (SPF + 520) (set_arena (fresh_vmc k an) A2 24608)) in V2.
    assert (AEF2 : rw_cells psegs m2 (PAEF_BLOCK + 4) [C4 bits; C4 (Z_to_bv 64 an)]) by (ridea ZP2 AEF1).
    assert (BLK1' : rw_cells psegs m2 A1 (BC 0 8208)) by (rideb ZP2 BLK1 (p1, A1, 8208)). clear BLK1. rename BLK1' into BLK1.
    pose proof BR2 as (B2a & B2b & B2c & B2d & B2e).
    assert (WF2 : vmc_wf (set_arena (fresh_vmc k an) A2 24608)) by (apply set_arena_wf; [exact WF| unfold zu64; lia| unfold zu64; lia]).
    clear V1 WF1 BD1 STC1 AEF1 HP1 AUX1 ST1 ERR1 MI1.
    (* ---- block 3 ---- *)
    eapply implMD_bind.
    { eapply (tr_Z3 SPF lo B af rep k (set_arena (fresh_vmc k an) A2 24608) _ st2 ((p2, A2, 16400) :: (p1, A1, 8208) :: LB) armed far (A2 + 16) (A1 + 16) scout scdict scwin pad1 pad2 _ m2 F fc errv2);
        [exact V2| exact WF2| cbn; lia| cbn; lia| cbn; lia| lia| exact L1| exact L2| apply repeat_length| exact BD2| exact STC2| exact HP2| exact AUX2| exact BB| exact B47
        | exact ST2| exact CEIL| exact GT| exact LO| exact SP16| exact ERR2| exact MI2| exact FRM]. }
    cbv beta. intros a3 d3 st3 ms3 PO.
    destruct PO as (p3 & A3 & u31 & u35 & u36 & u37 & v31 & v32 & v33 & v34 & v35 & v36 & v37 & v38 & v39 & v3a & v3b & m3 & errv3 & E & -> & V3 & BR3 & HP3 & BLK3 & BD3 & STC3 & MI3 & ST3 & ERR3 & AUX3 & SOE3 & ZP3).
    injection E as Ed Ea. subst a3 d3.
    change (rw_cells psegs m3 A3 (BC A2 32784)) in BLK3. change (VAT psegs m3 (SPF + 520) (set_arena (fresh_vmc k an) A3 57392)) in V3.
    assert (AEF3 : rw_cells psegs m3 (PAEF_BLOCK + 4) [C4 bits; C4 (Z_to_bv 64 an)]) by (ridea ZP3 AEF2).
    assert (BLK1' : rw_cells psegs m3 A1 (BC 0 8208)) by (rideb ZP3 BLK1 (p1, A1, 8208)). clear BLK1. rename BLK1' into BLK1.
    assert (BLK2' : rw_cells psegs m3 A2 (BC A1 16400)) by (rideb ZP3 BLK2 (p2, A2, 16400)). clear BLK2. rename BLK2' into BLK2.
    pose proof BR3 as (B3a & B3b & B3c & B3d & B3e).
    assert (WF3 : vmc_wf (set_arena (fresh_vmc k an) A3 57392)) by (apply set_arena_wf; [exact WF| unfold zu64; lia| unfold zu64; lia]).
    clear V2 WF2 BD2 STC2 AEF2 HP2 AUX2 ST2 ERR2 MI2.
    (* ---- block 4 ---- *)
    eapply implMD_bind.
    { eapply (tr_Z4 SPF lo B af rep k (set_arena (fresh_vmc k an) A3 57392) _ st3 ((p3, A3, 32784) :: (p2, A2, 16400) :: (p1, A1, 8208) :: LB) armed far (A3 + 16) (A1 + 16) (A2 + 16) scdict scwin pad1 pad2 _ m3 F fc errv3);
        [exact V3| exact WF3| cbn; lia| cbn; lia| cbn; lia| lia| exact L1| exact L2| apply repeat_length| exact BD3| exact STC3| exact HP3| exact AUX3| exact BB| exact B47
        | exact ST3| exact CEIL| exact GT| exact LO| exact SP16| exact ERR3| exact MI3| exact FRM]. }
    cbv beta. intros a4 d4 st4 ms4 PO.
    destruct PO as (p4 & A4 & u41 & u45 & u46 & u47 & v41 & v42 & v43 & v44 & v45 & v46 & v47 & v48 & v49 & v4a & v4b & m4 & errv4 & E & -> & V4 & BR4 & HP4 & BLK4 & BD4 & STC4 & MI4 & ST4 & ERR4 & AUX4 & SOE4 & ZP4).
    injection E as Ed Ea. subst a4 d4.
    change (rw_cells psegs m4 A4 (BC A3 32784)) in BLK4. change (VAT psegs m4 (SPF + 520) (set_arena (fresh_vmc k an) A4 90176)) in V4.
    assert (AEF4 : rw_cells psegs m4 (PAEF_BLOCK + 4) [C4 bits; C4 (Z_to_bv 64 an)]) by (ridea ZP4 AEF3).
    assert (BLK1' : rw_cells psegs m4 A1 (BC 0 8208)) by (rideb ZP4 BLK1 (p1, A1, 8208)). clear BLK1. rename BLK1' into BLK1.
    assert (BLK2' : rw_cells psegs m4 A2 (BC A1 16400)) by (rideb ZP4 BLK2 (p2, A2, 16400)). clear BLK2. rename BLK2' into BLK2.
    assert (BLK3' : rw_cells psegs m4 A3 (BC A2 32784)) by (rideb ZP4 BLK3 (p3, A3, 32784)). clear BLK3. rename BLK3' into BLK3.
    pose proof BR4 as (B4a & B4b & B4c & B4d & B4e).
    clear V3 WF3 BD3 STC3 AEF3 HP3 AUX3 ST3 ERR3 MI3.
    (* the model's [tput]: no machine code *)
    cbv beta. unfold tput, DslPrimD.modify. apply implMD_modify.
    unfold fresh_vmc in V4. vat_open V4.
    unfold plregs, P_VH_OFF, P_VH_END, statics_cells in *. unfold PDSL_STATICS, PAEF_BLOCK, RERRNO, P_LOOP_HEAD, P_UNREACHED, P_TD_HEAD, P_LH0 in *.
    (* ld a1,528 ; ld a2,536 ; sd s0,32(s8) *)
    assert (KEEP : True -> rw_cells psegs m4 A1 (BC 0 8208) /\ rw_cells psegs m4 A2 (BC A1 16400) /\ rw_cells psegs m4 A3 (BC A2 32784) /\ rw_cells psegs m4 A4 (BC A3 32784))
      by (intros _; exact (conj BLK1 (conj BLK2 (conj BLK3 BLK4)))).
    clear BLK1 BLK2 BLK3 BLK4. pose proof (munch_refl [(PDSL_STATICS + 32, PDSL_STATICS + 40)] m4) as MU. pose proof (wmono_refl psegs m4) as WM. unfold PDSL_STATICS in MU.
    zstep. zstep. zstep.
    name_mem m4'.
    destruct (KEEP I) as (BLK1 & BLK2 & BLK3 & BLK4). clear KEEP.
    assert (BLK1' : rw_cells psegs m4' A1 (BC 0 8208)) by (eapply rw_cells_transport; [exact BLK1| exact MU| exact WM| unfold BC; rewrite blk_cells_size by lia; cbn; lia]).
    clear BLK1. rename BLK1' into BLK1.
    assert (BLK2' : rw_cells psegs m4' A2 (BC A1 16400)) by (eapply rw_cells_transport; [exact BLK2| exact MU| exact WM| unfold BC; rewrite blk_cells_size by lia; cbn; lia]).
    clear BLK2. rename BLK2' into BLK2.
    assert (BLK3' : rw_cells psegs m4' A3 (BC A2 32784)) by (eapply rw_cells_transport; [exact BLK3| exact MU| exact WM| unfold BC; rewrite blk_cells_size by lia; cbn; lia]).
    clear BLK3. rename BLK3' into BLK3.
    assert (BLK4' : rw_cells psegs m4' A4 (BC A3 32784)) by (eapply rw_cells_transport; [exact BLK4| exact MU| exact WM| unfold BC; rewrite blk_cells_size by lia; cbn; lia]).
    clear BLK4. rename BLK4' into BLK4.
    assert (HP4' : RHEAP st4 ((p4, A4, 32784) :: (p3, A3, 32784) :: (p2, A2, 16400) :: (p1, A1, 8208) :: LB) m4').
    { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP4| exact MU| exact WM|]. constructor; [| constructor].
      right; left. unfold RLIBC, RCTX, RSSP_GUARD, RGOT_SSP. cbn. lia. }
    assert (AUX4' : rauxv_ok m4' B) by (eapply rauxv_ok_frame; [exact AUX4| exact MU| exact WM|]; constructor; [cbn; unfold RAUXV_CELL; lia| constructor]).
    assert (ST4' : stk psegs m4' lo SPF) by (first [exact ST4| eapply stk_transport_disjoint; [exact ST4| exact MU| exact WM| cbn; lia]]). clear ST4.
    assert (ZP4' : rpres LB SPF (r3_win SPF) m m4').
    { eapply rpres_trans; [exact ZP1|].
      eapply rpres_trans; [eapply rpres_weaken; [exact ZP2| apply Z.le_refl| intros b Hb; right; exact Hb| intros a Xa; exact Xa]|].
      eapply rpres_trans; [eapply rpres_weaken; [exact ZP3| apply Z.le_refl| intros b Hb; right; right; exact Hb| intros a Xa; exact Xa]|].
      eapply rpres_trans; [eapply rpres_weaken; [exact ZP4| apply Z.le_refl| intros b Hb; right; right; right; exact Hb| intros a Xa; exact Xa]|].
      eapply rpres_weaken; [eapply (rpres_of_munch st4 ((p4, A4, 32784) :: (p3, A3, 32784) :: (p2, A2, 16400) :: (p1, A1, 8208) :: LB) SPF lo); [exact HP4| exact MU| exact WM| | exact CEIL| exact GT]
                           | apply Z.le_refl| intros b Hb; right; right; right; right; exact Hb| intros a Xa; exact Xa].
      constructor; [left; unfold r3_win, vwin_al, PDSL_STATICS; cbn; intros a Ha; right; lia| constructor]. }
    clear HP4 AUX4 ZP4 MU WM.
    pose proof KOK as (C0 & CF & CL & CL0 & PY & PL & SD).
    (* sltu a0,a2,a1 (a2 = pc = 0, a1 = prog_len) *)
    zstep.
    assert (POSTTAC : forall (pcv : Z) (a0w y19 : word) (y1 y5 y6 y7 y13 y14 y15 y16 y17 y18 y28 y29 y30 y31 : word) mst,
      pcv = (if 0 <? pk_pay_len k then (addr! (AddrP.f_target_run + 0x39c)) else (addr! (AddrP.f_target_run + 0x3c84))) ->
      a0w = Z_to_bv 64 (Z.b2z (0 <? pk_pay_len k)) ->
      y19 = (if 0 <? pk_pay_len k then x19 else Z_to_bv 64 16) ->
      mst = MS (mkR y1 (Z_to_bv 64 SPF) x3 (Z_to_bv 64 RATP) y5 y6 y7 (Z_to_bv 64 (A4 + 16)) (Z_to_bv 64 32784)
                    a0w (Z_to_bv 64 (pk_pay_len k)) (Z_to_bv 64 0) y13 y14 y15 y16 y17 y18
                    y19 (Z_to_bv 64 (SPF + 712)) (Z_to_bv 64 1) (Z_to_bv 64 (pk_cfg k)) (Z_to_bv 64 (SPF + 1096)) (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 1469598103934665603)
                    (Z_to_bv 64 (pk_cfg_len k)) x27 y28 y29 y30 y31) F (Z_to_bv 64 pcv) fc None m4' (seg_rom psegs) ->
      tr_R3_post SPF lo B x3 x19 x27 F fc k an af rep d st LB armed far pad1 pad2 bits m
                 (tt, sd_t (zgrant (zgrant (zgrant (zgrant d p1 8208) p2 16400) p3 32784) p4 32784) zt_begun) st4 mst).
    { intros pcv a0w y19 y1 y5 y6 y7 y13 y14 y15 y16 y17 y18 y28 y29 y30 y31 mst Epc Ea0 E19 ->.
      unfold tr_R3_post, begun_d, plregs, P_VH_OFF, P_VH_END, P_LOOP_HEAD, P_TD_HEAD, P_FNV_PRIME, P_FNV_BASIS, PDSL_STATICS, PAEF_BLOCK, RERRNO.
      exists p1, p2, p3, p4, A1, A2, A3, A4. do 16 eexists.
      split; [reflexivity|]. split; [subst pcv a0w y19; reflexivity|]. split; [unfold fresh_vmc; vat_close; exact V4|].
      split; [exact BR1|]. split; [exact BR2|]. split; [exact BR3|]. split; [exact BR4|]. split; [exact HP4'|].
      split; [exact BLK1|]. split; [exact BLK2|]. split; [exact BLK3|]. split; [exact BLK4|].
      split; [exact BD4|]. split; [unfold statics_cells; exact STC4|]. split; [exact AEF4|].
      split; [exact MI4|]. split; [exact ST4'|]. split; [exact ERR4|]. split; [exact AUX4'|].
      split; [rewrite SOE4, SOE3, SOE2, SOE1; reflexivity|]. exact ZP4'. }
    destruct (Z.ltb_spec 0 (pk_pay_len k)) as [PLp|PL0].
    - (* bltu a2,a1 -> the loop head *)
      try (replace (0 <? pk_pay_len k) with true by (symmetry; apply Z.ltb_lt; exact PLp)). cbn [Z.b2z].
      zstep. try (br_t Br; clear Br). apply evt_done.
      eapply (POSTTAC (addr! (AddrP.f_target_run + 0x39c)) (Z_to_bv 64 1) x19);
        first [reflexivity| rewrite (proj2 (Z.ltb_lt _ _) PLp); reflexivity| (match goal with |- ?g => idtac "UNSOLVED-PLp" g end; fail)].
    - (* bltu not taken ; j dsl_unreached's entry ; li s3,16 ; beqz a0 -> the teardown *)
      try (replace (0 <? pk_pay_len k) with false by (symmetry; apply Z.ltb_ge; exact PL0)). cbn [Z.b2z].
      zstep. try (br_f Br; clear Br). zstep. zstep. zstep. try (br_t Br; clear Br). apply evt_done.
      eapply (POSTTAC (addr! (AddrP.f_target_run + 0x3c84)) (Z_to_bv 64 0) (Z_to_bv 64 16));
        first [reflexivity| rewrite (proj2 (Z.ltb_ge _ _) PL0); reflexivity| (match goal with |- ?g => idtac "UNSOLVED-PL0" g end; fail)].
  Qed.
End R3.
