(*                        (row AU_A04,              ;         R1, R3,    ,    ,    ,     ,     ): THE AU_A04 ROW PROOF, module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A04_proof. COMPLETE (Qed throughout; Print Assumptions = the 13
   kernel primitives). Top theorem AU_A04_proof : D17b.DUAU.Tr2.Seg.AU_A04.AU_A04_stmt (RA-1 ed.2, at the AU instance),
   pinned by `Proof using` (           ). Section hypotheses (           's     list): Z4, LRF, LRV, GSF, ACIF, ACIB, WSITE,
   HSITE, DPAR, DPEND, NSITE, RSITE, NMSG, ERRL, ACCT, MPSd, REFILE, HEAPFK (             ; AU_A07 / A17 / A20 / A24's text),
   FKSHW (         's text; deflatePending ED.3 / dpend4A ED.2 take the band's shadow writability), BK4, BKK4. The main path: want_def, the hset, the u16 reads, deflateParams (        's dpar4A), deflatePending (dpend4A),
   dsl_note (note4A), dsl_report for a non-empty output (report4A), note_msg (msg4A), the cursor clears (         's
   Sp/A4_curA.cur_closeA, three times), the skip and the accounting exit. The core is cut into Section lemmas (tail4_msg,
   tail4_m14, tail4_note, tail4_pend, tail4_m7, tail4_some, skip4; statements printed at the cut by                ) so that
   every sentence stays under the     limit.
   ARM 4 (OP_DEF_PARAMS) of the r2 ASan+UBSan target_run; symbol plus offset only.
   Route: the core dparams_AU4 is the AU P FORM ArmBudPA.arm_stmtAxTP 4 (bud_pre last: the deflateParams site's two model
   guards need dsk_blk, which only bud_pre's dblk gives, through BlkSiteA.want_def_site_blk_preA; 11-15 Both A4A.params_AP is
   arm_stmtAxP 4 for the same reason), lifted by ArmBudPA.arm_stmtAxB_ofTP at BudKeepC.PSd with BK4 / BKK4 / MPSd (the keep
   rule of                   ). Machine pieces:                 (evtF form); the reads by the placed AU site proof
   Sites/dsl_u8_specA_r2_proof through Pf/AU_A05_lib.u8_contA (         ); the op word's store and the hn word's store closed
   by Sp/A_hnslotA (         ) as in          's AU_A05_proof and             's AU_A13_proof; the tail by
   Sites/acct_post_r2.acct_post_clamp_r2A_stmt (the accounting tail at target_run+0x35e4). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState DeflateApi2 Api14.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import Strings.String.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem MState Step.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_minvA A_ksiteS A_hnslotA LibRepAP AKitDefs LibRepDefA A_refileA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require LibRepDef_r2_proof.   (* set_nth_nth_same, full name *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_model Printf_pieces Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen ZArmsD DslRunD DslZlibDA DslZlibD BudDef BlkDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_A04.   (* the row statement, RA-1 ed.2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require want_def_siteA_r2 deflateParams_siteO_r2 deflatePending_siteO_r2
  note_siteA_r2 report_siteGP_r2 acct_post_r2 acct_tailK_r2 hset_siteA_r2 deflate_push_siteA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_notemsgS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmBudA ArmBudPA BlkSiteA StackA ShadowWrA ASpFrame LayoutA LibRepFullA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA A_hsiteA A_zallocA AFpZoneA ArmKit25A ArmKitM1A ArmKitM2A
  A_ksiteA A_tr_T1 A_cstrWA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA ImplAKit CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require AddrAUo.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A21_libF AU_A21_lib AU_A05_lib AU_A02_proof AU_A04_walkF AU_A04_dp AU_A04_tl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A16_proof.   (* report_line_lenSD, nm_line_lenSD *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdHdrpApiU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_refileS A4_curA A_fkbandA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmBandA ASpKit ASpKitB ArmTopKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require acct_tailK_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require InitMem PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require ASpPure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require BudKeepC BlkKeepC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiBlkDefU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require A_deffU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_AU_A04_proof () := KReplay.lz_vm "#$M^I;9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b4DUAU3Tr28ArmStmtA5actxA00I47Corelib7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3!tw,4Init9Datatypes6option00C!vAr8actx_okA!tI25Logic2eq!tAu5ac_s1!s|xpC56Stdlib6ZArith6BinInt1Z2le!sB<3add!xP>Z!x'I1!t-=pow!v}83and00!u&>tC!s]8not!v]wfr!s|s6presFA!s}s9pscratch!zt;x!~R/!|Y24list00C9!tbZ3Lib4Step8rw_cellsC:!uUd6DAUImg5psegs!vMlSpFrame6A_SCR1K!v0A2I!v0_5Cells4cell00K!spk5!u&<3nat!}N/!sE7!uhC1!w/y2!s}y3!s}y4!s}s;A_TR_LOCALS!t&j7ShadowA9s!s-$_of!u's<fkband!~-&!u+q4shz!#<3j9!sz%WrA3shw!|vl1!#5d_3Mem2waC4ELinuxProcessSemantics?!s<2>Riscv!sE+5wviewK!#A0B2!#9;r=!#A0&_site!t+s:!t+$siteA!#=v;6modulo!#?a?!w`a8RunConst4ATOP!#>rvlo!s|s;ARM_STACK_A!u$wabC4!wW&5Lists4List2In!#>p<prod!#>p]4Spec8AsanCtrl4apt!#BGtac_buf!xPxbC<!s|h5AsanW5ABase6al_top!t~s4ac_L!t}v4ablk!s~v7al_fake!t%p;AFake_iface6FAKESZI!x0wblock!#P,xf!w3yb_addr!t%zsizeK!w-}1!t&ykind02!z>|8fk_fsiz!#<Ns7A_V_OFF!s~s8A_V_SIZE!y<v:AMALLOC_PC!#4Rwl_U!#F9jLayoutA8amem_rng!w,s3V!#=st;atraces!#]d5!#=b+:comparison!#`e-!sL>2!sLH3!#ZH76eq_ind!#WL75False!#WO3!sC%4True!to4!sB/1!t?89!s{$_ind!#EL;7!u+%e!#E/h7ATOP_lo!{7j2Pf<AU_A04_proof;nshz_scr4_4!ug88!w$%_r!uE\6Common7RunDraw:atop_rang!#ag<>pow_pos_nonneg!sN<:pow!sJ'!#EJ&9micromega9SatDivModCZ_mod!sP&!s{C7div_mo!xO=3mul!sC=div!sC<=mod!uN$bou!yX>!sM$neg!sM25!uL$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!{V82eq01I!v^5:ZM!s1';!tp%!xe$00K!sRM3!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol!#]+-!#OV5!t_L2!u\N2!s{K5!sOK7!tLN1!sR66VarMap1t!ug8!sD,!sbA2I!sD?!xv75Tauto8GFormula08I!ugC7!sQ'0C!su;5eK!#834!#PM,uni!t\?4kind!u`8!t|37!sJF4K!uHL1!zi>5PExpr!sI8!st13Op2!#e@>!us$!t8F2!sIE3!sIE5!v@F5!uJI3!sqF!sJG6!yN<8B!sJ&!sH6!|[-CZ!sT$Checker_sou!z'?bool!#@h=!sF%1!t@A=!t@0!sR6!|s&4f!#@k:2or!#q9=3nat!#PGk!#e='nshz!#r4dA!#r4&_cb_spli!#w&2!u=-app!sC,!#\;$7ListDef6firstn!sE;5skipnC!#f>d8!tt:!#E:%proj!#z7<6of_nat!tUf:!vQ%size!#Bgb;Startup_kit<!wS+appC=!#E9w2LF?!t5+!#zN%!t8|;aclient_stk!|f6;ZifyClasses7rew_iff!sMB5mkrel!xl87iff_sym!xn34Znat5Nat2Z7inj!t3$!sI=9i!#Ff&!#66H5!#7LD7!#Tds!vu&A!#KMjSp7A_tr_T1A!zA/_joi!}la3Tac!z,,forget!}V=eq_dec!#6F16Specif7sum!#8;7!$,2,!~Y=7add_0_r!#7'q3SHB!|L{MA=!#xN'_div!}\}B!}\+!t>%stk!#Mg<sub!{XE4!v3}8nshz_val!#MS9x!#B|3!#=9+!#vSs8ab3!#e;$!t#wsize!#^xu9in!#UG$s!t'p=AMalloc!#d8$3aci!#rTtlib_w!xM<1!|1}A!|12fk!$#%c5wr_!#?sa3Mem8bytes_at!#By;repeatC!$C=?7Z_to_bv!#ZVBdiv!#ZV1!#@4|!uO'!#@4&!#En:6length!#{,6=!ur%_!sH&!tz|<!x:$!tw'!#aRx>!v-+keep!#aU3Peano2lt!#@i=6inj_lt!#cBz!uz%!tk8!#Hl+2!#CfA9and_morph!sOB6eq!#D]$!t868iff_refl!#D{Dapp".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
Local Notation wz z := (Z_to_bv 64 z).

Module W4 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A04_walkF.
Module L5 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A05_lib.
Module LF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.
Module HS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.
Module IK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.
Module EX := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.
Module K25 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.
Module HN := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.
Module NS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.
Module WD := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_def_siteA_r2.
Module AP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.
Module MA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.
Module ZA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.
Module DSt := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.
Module SF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.

(* ===================================================================== *)
(** ** image-free helpers (    copies, each with its source)               *)
(* ===================================================================== *)
(** the entry: op-table word 4 *)
Lemma AU4_ENTRY_arm : W4.AU4_ENTRY = A_ARM_ENTRY 4.
Proof. vm_compute. reflexivity. Qed.

(** the note's D-state step keeps the slots, the tables and the program, and adds the line to the out count
    (note_siteA_r2.vnote_dA; AU_A20_rih vnote_dA_out_bytes20A's count,    ) *)
Lemma vnote_keep4 : forall l (d : DS),
  DSt.d_h (NS.vnote_dA true l d) = DSt.d_h d /\ DSt.d_t (NS.vnote_dA true l d) = DSt.d_t d
  /\ DSt.d_prog (NS.vnote_dA true l d) = DSt.d_prog d
  /\ DSt.d_out_bytes (NS.vnote_dA true l d) = DSt.d_out_bytes d + zlength l.
Proof.
  intros l d. unfold NS.vnote_dA. destruct d; cbn -[Z.ltb Z.add zlength].
  destruct d_terse; [repeat split; reflexivity|].
  match goal with |- context [if ?c then _ else _] => destruct c end; repeat split; reflexivity.
Qed.

(** want_def's free traces are listed traces of the run's layout (            's AU_A13_proof d2w_free_inA) *)
Lemma d2w_free_in4 {rc : runConstT} : forall L, atraces_okA L ->
  Forall (fun r => In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; r]
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L))
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AKitDefs.D2W_FREE_RAS.
Proof.
  intros L H. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AKitDefs.D2W_FREE_RAS.
  repeat apply Forall_cons; try apply Forall_nil; cbv beta; apply (atraces_inA L _ H); unfold ATRACES_A;
    repeat (first [left; reflexivity| right]).
Qed.

(** a site's stack room from the arm's (AU_A13_proof stk_room_subA, from          's AU_A16_proof l.354) *)
Lemma stk_room_sub4 {rc : runConstT} : forall (m : word -> option byte) sp STK STK', 0 < STK' <= STK -> STK <= sp -> sp <= 2^60 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 psegs m sp STK ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.stk_shw psegs m sp STK ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 psegs m sp STK'
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.stk_shw psegs m sp STK'.
Proof.
  intros m sp STK STK' H1 H2 H3 Z0 W0.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.stk_shw in *.
  split; [eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs); [| | | | | exact Z0]
         | eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shw_sub psegs); [| | | | | exact W0]]; lia.
Qed.

(** V lies in the arm's fake frame, below ATOP (AU_A13_proof Vtop_A, from AU_A16_proof l.384) *)
Lemma Vtop4 {rc : runConstT} : forall F, actx_okA F -> V_A F + A_V_SIZE <= ATOP.
Proof.
  intros F AOK. pose proof AOK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & FKA & (cf & INF & VSZ) & _).
  pose proof (FKA _ INF) as BK.
  cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in BK.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK.
  pose proof (@ATOP_lo rc) as AL. unfold V_A in *. lia.
Qed.

(** bytes and writability kept pointwise (AU_A13_proof bytes_at_keepA / wr_at_keepA) *)
Lemma bytes_at_keep4 : forall (m m' : word -> option byte) A bs,
  (forall i, (i < length bs)%nat -> m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (A + Z.of_nat i)) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (A + Z.of_nat i))) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m A bs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m' A bs.
Proof.
  intros m m' A bs K (H0 & H1 & H). split; [exact H0|]. split; [exact H1|]. intros i Hi.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mrd in *. rewrite (K i Hi). exact (H i Hi).
Qed.
Lemma wr_at_keep4 : forall (m m' : word -> option byte) A n,
  (forall i, 0 <= i < n -> wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (A + i)) <> None ->
                           wview psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (A + i)) <> None) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at psegs m A n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at psegs m' A n.
Proof.
  intros m m' A n K (H0 & H1 & H). split; [exact H0|]. split; [exact H1|]. intros i Hi. apply K; [exact Hi| exact (H i Hi)].
Qed.

(** the scratch run SCR4 (32 bytes at s1 + 504, s1 32-aligned) has four shadow bytes; its first word one (AU_A13_proof) *)
Lemma nshz_scr4_4 : forall s1, s1 mod 32 = 0 -> 0 <= s1 -> nshz (s1 + 504) 32 = 4%nat /\ nshz (s1 + 504) 8 = 1%nat.
Proof.
  intros s1 S32 S0. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  replace ((s1 + 504 + 32 - 1) / 8 - (s1 + 504) / 8 + 1) with 4 by (clear - S32 S0; Z.div_mod_to_equations; lia).
  replace ((s1 + 504 + 8 - 1) / 8 - (s1 + 504) / 8 + 1) with 1 by (clear - S32 S0; Z.div_mod_to_equations; lia).
  split; reflexivity.
Qed.

(** the model's choice reads in u8 terms (AU_A05_lib.u5_choiceA's proof, at any nonzero bound) *)
Lemma choiceDA_u8_4 : forall (n : N) (d : DS), n <> 0%N ->
  HS.choiceDA n d = ((Z.to_N (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d)) mod n)%N,
                     snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d)).
Proof.
  intros n d NZ. unfold HS.choiceDA. destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d) as [a d1].
  cbn [fst snd]. destruct (n =? 0)%N eqn:E; [apply N.eqb_eq in E; contradiction| reflexivity].
Qed.

(** the u16 read at SC_OUT: two u8 mod 16385 (AU_A05_lib.u5_boundedA's proof at the cap SC_OUT) *)
Lemma u4_boundedA : forall (d : DS), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.boundedDA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.SC_OUT d =
  ((Z.to_N (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d)
            + 256 * fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d))))
     mod 16385)%N,
   snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d)))).
Proof.
  intros d. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.boundedDA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.u16DA.
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d) as [a d1]. cbn [fst snd].
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d1) as [b d2]. cbn [fst snd]. reflexivity.
Qed.

(** deflatePending's two cells hold the model's values on every path when the arm stored 0 first (my UBSan U_A04 core's
    pend_cells4, 11-15 D17b/DP/Sp/P_dquery.v l.106 pend_cells11) *)
Lemma pend_cells4A : forall ds rcv p b, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateApi2.deflatePending14_m ds = (rcv, p, b) ->
  (if rcv =? Z_STREAM_ERROR then Z_to_bv 64 0 else Z_to_bv 64 p) = Z_to_bv 64 p
  /\ (if rcv =? Z_STREAM_ERROR then Z_to_bv 64 0 else Z_to_bv 64 b) = Z_to_bv 64 b.
Proof.
  intros ds rcv p b E. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateApi2.deflatePending14_m in E.
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.deflateStateCheck ds); [injection E as <- <- <-; split; reflexivity|].
  match type of E with context [if ?c then _ else _] => destruct c end; injection E as <- <- <-; split; reflexivity.
Qed.

(** a u64 or-ed with a u64 is a u64 *)
Lemma lor_u64_4 : forall a b, 0 <= a < 2^64 -> 0 <= b < 2^64 -> 0 <= Z.lor a b < 2^64.
Proof.
  intros a b Ha Hb. split; [apply Z.lor_nonneg; lia|].
  destruct (Z.eq_dec (Z.lor a b) 0) as [E|NE]; [rewrite E; lia|].
  apply Z.log2_lt_pow2; [pose proof (Z.lor_nonneg a b) as H; lia|].
  rewrite Z.log2_lor by lia. apply Z.max_lub_lt.
  - destruct (Z.eq_dec a 0) as [->|NA]; [cbn; lia| apply Z.log2_lt_pow2; lia].
  - destruct (Z.eq_dec b 0) as [->|NB]; [cbn; lia| apply Z.log2_lt_pow2; lia].
Qed.

(** a granule's shadow byte inside a zero-shadow 112-byte run (AU_A13_proof.shz0_at96A at any granule) *)
Lemma shz0_at4 : forall (m : mem) pv (k : nat), pv mod 8 = 0 -> 0 <= pv -> (k < 14)%nat ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m pv 112 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro psegs m (shadow_of (pv + 8 * Z.of_nat k)) [Z_to_bv 8 0].
Proof.
  intros m pv k P8 P0 K Z. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 in Z.
  assert (N14 : nshz pv 112 = 14%nat).
  { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    replace ((pv + 112 - 1) / 8 - pv / 8 + 1) with 14 by (clear - P8 P0; Z.div_mod_to_equations; lia). reflexivity. }
  rewrite N14 in Z.
  replace 14%nat with (k + (1 + (13 - k)))%nat in Z by lia.
  rewrite !repeat_app in Z. cbn [repeat] in Z.
  pose proof (proj2 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_app _ _ _ _ _) Z)) as ZR.
  pose proof (proj1 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_app _ _ _ _ _) ZR)) as ZM.
  rewrite repeat_length in ZM.
  replace (shadow_of (pv + 8 * Z.of_nat k)) with (shadow_of pv + Z.of_nat k); [exact ZM|].
  rewrite !MA.shadow_of_div. clear - P8 P0. Z.div_mod_to_equations. lia.
Qed.

(** the two levels (b mod 11 - 1, b mod 5) of a byte *)
Lemma lvl_of_u8_4 : forall b, 0 <= b < 256 -> -1 + Z.of_N (Z.to_N b mod 11) = b mod 11 - 1.
Proof. intros b H. rewrite N2Z.inj_mod, Z2N.id by lia. lia. Qed.
Lemma st_of_u8_4 : forall b, 0 <= b < 256 -> Z.of_N (Z.to_N b mod 5) = b mod 5.
Proof. intros b H. rewrite N2Z.inj_mod, Z2N.id by lia. reflexivity. Qed.

(* ===================================================================== *)
(** ** the D-state's DEF_USED set (the twin of          's LibRepDefA.minvc_hn_clearA for dsl.c's [hn | DEF_USED]; the
       table agreement by DU A_deffU.dho_set_used, as the DU LibRepDef2_r2_proof.LR_DEF_HN_SET_ok) *)
(* ===================================================================== *)
Section HnSet4.
  Context {rc : runConstT}.
  Variable srep_defA : mem -> (N -> option (aptrA * Z * Z)) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_infA : mem -> (N -> option (aptrA * Z * Z)) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trepA : mem -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> list (aptrA * Z * Z) -> (Z -> option Z) -> Prop.
  Variable tfpA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> list (aptrA * Z * Z) -> (Z -> option Z) -> Z -> Prop.
  #[local] Abbreviation LIB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepA srep_defA srep_infA trepA tfpA).

  Definition def_e_set4 (z : zstrm) (ds : deflate_state) (n : Z) : handle zobj :=
    {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := Z.lor n DEF_USED |}.

  Theorem lr_def_hn_set4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.rep_lawsA srep_defA srep_infA trepA tfpA ->
    forall (m : mem) (d : DS) ps LA LBL (slot : N) z ds n,
      LIB m d ps LA LBL -> (slot < 16)%N ->
      nthN slot (DSt.d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := n |} ->
      LIB m (DSt.sd_h d (set_nthN slot (DSt.d_h d) (def_e_set4 z ds n))) ps LA LBL.
  Proof.
    intros RL m d ps LA LBL slot z ds n [HA LX] SLT NTH. exists HA.
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    pose proof NTH as NTHn. rewrite nthN_nth in NTHn.
    pose proof LX as (STC & (TR & SR) & LBLR & PERM & STA & L4 & H16 & PS16 & WA & ZI & BTA).
    set (e' := def_e_set4 z ds n).
    set (i := N.to_nat slot) in *.
    assert (HIN : In (nth i (DSt.d_h d) h_empty) (DSt.d_h d)) by (apply nth_In; lia).
    rewrite set_nthN_set_nth. fold i.
    rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.LibRepDef_r2_proof.set_nth_nth_same ps i 0) by lia.
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.LU_SAME_A_ok srep_defA srep_infA trepA tfpA RL
             m m d ps LA LBL HA i e' (nth i ps 0) LX SLT').
    - rewrite NTHn. apply Permutation_refl.
    - intros a _ _. split; [reflexivity| exact (fun H => H)].
    - pose proof (SR i SLT') as SRi. rewrite NTHn in SRi.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.slot_repA in SRi |- *.
      subst e'. unfold def_e_set4. cbn [h_kind h_p h_n] in SRi |- *. exact SRi.
    - intros _ a FS TF. apply (STA i a SLT'); [rewrite NTHn; reflexivity| exact FS| exact TF].
    - intros _ j Hj Nij Pj. intros E. apply (WA j i Hj SLT' Nij Pj); [rewrite NTHn; discriminate| exact E].
    - subst e'. unfold def_e_set4.
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_refileA.zt_slot_ok_refileA d (nth i (DSt.d_h d) h_empty) z ds z ds
               (Z.lor n DEF_USED) ZI HIN); [rewrite NTHn; reflexivity| reflexivity|].
      rewrite NTHn. cbn [h_n]. intros D. exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.A_deffU.dho_set_used _ n ds D).
    - subst e'. unfold def_e_set4, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bytes_tfp_newA. cbn [h_p]. exact I.
  Qed.

  Theorem minvc_hn_set4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.rep_lawsA srep_defA srep_infA trepA tfpA ->
    forall (hp : option zobj -> Z -> Prop) (AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface)
           (glob_shzA : mem -> Prop) (F : actxA) (RNG : EX.footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc) (slot : N) z ds n,
      MemInvAc LIB hp AI glob_shzA F RNG d s m c -> (slot < 16)%N ->
      nthN slot (DSt.d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := n |} ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflate_push_siteA_r2.MemInvAcR LIB hp AI glob_shzA
        (DSt.sd_h d (set_nthN slot (DSt.d_h d) (def_e_set4 z ds n))) F RNG d s m c.
  Proof.
    intros RL hp AI glob_shzA F RNG d s m c slot z ds n (LA & LBL & errv & H) SLT NTH.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflate_push_siteA_r2.MemInvAcR, MemInvAc.
    exists LA, LBL, errv.
    destruct H as (V & REL & WF & CH & SCR & HP & LR & REST).
    split; [exact V|]. split; [exact REL|]. split; [exact WF|]. split; [exact CH|]. split; [exact SCR|]. split; [exact HP|].
    split; [exact (lr_def_hn_set4 RL m d (pws c) LA LBL slot z ds n LR SLT NTH)| exact REST].
  Qed.
End HnSet4.

(* ===================================================================== *)
(** ** arm 4's frame facts: the slot words it reads, the locals band (pend.i at F + 128, bits.i at F + 144) and its
       shadow bytes (shadow_of F + 16 / + 18), the scratch across the stores                                     *)
(* ===================================================================== *)
Module A2P := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_proof.
Module BA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmBandA.

(** four CB bytes as one C4 cell (A_cstrWA.rw_cells_CB8_C8A's proof, 4 bytes) *)
Lemma rw_cells_CB4_C4_4 : forall (m : mem) A bs, rw_cells psegs m A [CB 4 bs] -> rw_cells psegs m A [C4 (le_bytes_to_word bs)].
Proof.
  intros m A bs H. pose proof H as [[Hwf _] _]. cbn in Hwf. destruct Hwf as [HL _].
  eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.InitMem.rw_cells_recast; [exact H| cbn; split; exact I| | reflexivity].
  cbn [cells_bytes cbytes]. rewrite !app_nil_r.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.le4, le_bytes_to_word.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.bytes_le_to_Z_bound bs) as HR.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.bytes_le_to_Z_nonneg bs) as H0. rewrite HL in HR.
  change (2 ^ (8 * Z.of_nat 4)) with (2^32) in HR.
  rewrite Z_to_bv_unsigned, bv_wrap_small by (unfold bv_modulus; lia). rewrite <- HL.
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.Z_to_le_bytes_to_Z.
Qed.

(** the skip's two shadow stores inside au4_s3's four (a munch footprint widened) *)
Lemma sub_fp_2_4 : forall a b c d e f g h, sub_fp [(a, b); (c, d)] [(a, b); (e, f); (c, d); (g, h)].
Proof. intros a b c d e f g h x Hx. cbn [outside] in *. tauto. Qed.

Section Help4.
  Context {rc : runConstT}.

  (** the slot words s1 + 200 (bits.i's address) and s1 + 208 (pend.i's), slot run 2's fourth and fifth (AU_A05_lib.slot88A) *)
  Lemma slot200_208_4 : forall F (m : mem), pslotsA F m ->
    rw_cells psegs m (ac_s1 F + 200) [C8 (wz (ac_fr F + 144))] /\ rw_cells psegs m (ac_s1 F + 208) [C8 (wz (ac_fr F + 128))].
  Proof.
    intros F m (sl & SC & _ & R2 & _ & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitB.rw_cells_skipB m _ _ 3 R2) as K3.
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitB.rw_cells_takeB _ _ _ 1) in K3.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitB.rw_cells_skipB m _ _ 4 R2) as K4.
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitB.rw_cells_takeB _ _ _ 1) in K4.
    unfold SF.A_SLOT_RUN2 in K3, K4.
    match type of K3 with rw_cells _ _ ?A _ => replace A with (ac_s1 F + 200) in K3 by (cbn; lia) end.
    match type of K4 with rw_cells _ _ ?A _ => replace A with (ac_s1 F + 208) in K4 by (cbn; lia) end.
    cbn [SF.wcells SF.slotsA_run2 map firstn skipn] in K3, K4.
    unfold slots_ctxA in SC. cbv zeta in SC. decompose [and] SC.
    match goal with H : SF.ta_bits sl = _ |- _ => rewrite H in K3 end.
    match goal with H : SF.ta_pend sl = _ |- _ => rewrite H in K4 end.
    split; [exact K3| exact K4].
  Qed.

  (** the slot words s1 + 392 (the shadow offset) and s1 + 424 (sc_out's base), slot run 4's fourth and eighth *)
  Lemma slot392_424_4 : forall F (m : mem), pslotsA F m ->
    rw_cells psegs m (ac_s1 F + 392) [C8 (wz SHB)] /\ rw_cells psegs m (ac_s1 F + 424) [C8 (wz SF.A_SCO_BASE)].
  Proof.
    intros F m (sl & SC & _ & _ & _ & R4).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitB.rw_cells_skipB m _ _ 3 R4) as K3.
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitB.rw_cells_takeB _ _ _ 1) in K3.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitB.rw_cells_skipB m _ _ 7 R4) as K7.
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitB.rw_cells_takeB _ _ _ 1) in K7.
    unfold SF.A_SLOT_RUN4 in K3, K7.
    match type of K3 with rw_cells _ _ ?A _ => replace A with (ac_s1 F + 392) in K3 by (cbn; lia) end.
    match type of K7 with rw_cells _ _ ?A _ => replace A with (ac_s1 F + 424) in K7 by (cbn; lia) end.
    cbn [SF.wcells SF.slotsA_run4 map firstn skipn] in K3, K7.
    unfold slots_ctxA in SC. cbv zeta in SC. decompose [and] SC.
    match goal with H : SF.ta_shoff sl = _ |- _ => rewrite H in K3 end.
    match goal with H : SF.ta_sco sl = _ |- _ => rewrite H in K7 end.
    split; [exact K3| exact K7].
  Qed.

  (** the slot word s1 + 368 (F + 160, s5's reload), slot run 4's first *)
  Lemma slot368_4 : forall F (m : mem), pslotsA F m -> rw_cells psegs m (ac_s1 F + 368) [C8 (wz (ac_fr F + 160))].
  Proof.
    intros F m (sl & SC & _ & _ & _ & R4).
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitB.rw_cells_takeB _ _ _ 1) in R4.
    unfold SF.A_SLOT_RUN4 in R4.
    cbn [SF.wcells SF.slotsA_run4 map firstn skipn] in R4.
    unfold slots_ctxA in SC. cbv zeta in SC. decompose [and] SC.
    match goal with H : SF.ta_dlen223 sl = _ |- _ => rewrite H in R4 end.
    exact R4.
  Qed.

  (** the locals band split at pend.i (F + 128) and bits.i (F + 144) (AU_A02_proof.band_splitA's way), and joined back *)
  Lemma band_split4 : forall (m : mem) A j, rw_cells psegs m A [CB 448 j] ->
    exists j0 j1 j2 j3 j4, rw_cells psegs m A [CB 96 j0] /\ rw_cells psegs m (A + 96) [CB 4 j1]
      /\ rw_cells psegs m (A + 100) [CB 12 j2] /\ rw_cells psegs m (A + 112) [CB 4 j3] /\ rw_cells psegs m (A + 116) [CB 332 j4].
  Proof.
    intros m A j H.
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Tac.rw_cells_split_CB psegs m A [] 448 j [] [96; 4; 12; 4; 332]%nat) in H; [| reflexivity].
    cbn [app OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Tac.mk_CB_cells] in H.
    apply A2P.rw_cells_consA in H as [H0 H]. apply A2P.rw_cells_consA in H as [H1 H].
    apply A2P.rw_cells_consA in H as [H2 H]. apply A2P.rw_cells_consA in H as [H3 H4].
    do 5 eexists.
    split; [exact H0|].
    split; [eapply A2P.rw_cells_eqaddrA; [exact H1| cbn [cells_size csize]; lia]|].
    split; [eapply A2P.rw_cells_eqaddrA; [exact H2| cbn [cells_size csize]; lia]|].
    split; [eapply A2P.rw_cells_eqaddrA; [exact H3| cbn [cells_size csize]; lia]|].
    eapply A2P.rw_cells_eqaddrA; [exact H4| cbn [cells_size csize]; lia].
  Qed.

  Lemma band_join4 : forall (m : mem) A j0 c1 j2 c3 j4, csize c1 = 4%nat -> csize c3 = 4%nat ->
    rw_cells psegs m A [CB 96 j0] -> rw_cells psegs m (A + 96) [c1] -> rw_cells psegs m (A + 100) [CB 12 j2] ->
    rw_cells psegs m (A + 112) [c3] -> rw_cells psegs m (A + 116) [CB 332 j4] ->
    exists j, rw_cells psegs m A [CB 448 j].
  Proof.
    intros m A j0 c1 j2 c3 j4 S1 S3 H0 H1 H2 H3 H4.
    assert (J : rw_cells psegs m A [CB 96 j0; c1; CB 12 j2; c3; CB 332 j4]).
    { apply A2P.rw_cells_joinA; [exact H0|].
      apply A2P.rw_cells_joinA; [eapply A2P.rw_cells_eqaddrA; [exact H1| cbn [cells_size csize]; lia]|].
      apply A2P.rw_cells_joinA; [eapply A2P.rw_cells_eqaddrA; [exact H2| cbn [cells_size csize]; rewrite S1; cbn; lia]|].
      apply A2P.rw_cells_joinA; [eapply A2P.rw_cells_eqaddrA; [exact H3| cbn [cells_size csize]; rewrite S1; cbn; lia]|].
      eapply A2P.rw_cells_eqaddrA; [exact H4| cbn [cells_size csize]; rewrite S1, S3; cbn; lia]. }
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Tac.rw_cells_forget psegs m A _ J) as (junk & J').
    cbn [cells_size csize] in J'. rewrite S1, S3 in J'. cbn in J'. exists junk. exact J'.
  Qed.

  (** the shadow band split at pend.i's shadow byte (+ 16 = band index 12) and bits.i's (+ 18 = index 14), and joined back
      (AU_A02_proof.band_sh_zeroA's way) *)
  #[local] Abbreviation FK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells.
  Lemma fk_split4 : FK = firstn 12 FK ++ [C1 (Z_to_bv 8 248)] ++ firstn 1 (skipn 13 FK) ++ [C1 (Z_to_bv 8 248)] ++ skipn 15 FK.
  Proof. reflexivity. Qed.
  Lemma shband_split4 : forall (m : mem) B, rw_cells psegs m (B + 4) FK ->
    rw_cells psegs m (B + 4) (firstn 12 FK) /\ rw_cells psegs m (B + 16) [C1 (Z_to_bv 8 248)]
    /\ rw_cells psegs m (B + 17) (firstn 1 (skipn 13 FK)) /\ rw_cells psegs m (B + 18) [C1 (Z_to_bv 8 248)]
    /\ rw_cells psegs m (B + 19) (skipn 15 FK).
  Proof.
    intros m B H. rewrite fk_split4 in H.
    apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.rw_cells_app psegs m _ _ _)) in H as [H0 H].
    apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.rw_cells_app psegs m _ _ _)) in H as [H1 H].
    apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.rw_cells_app psegs m _ _ _)) in H as [H2 H].
    apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.rw_cells_app psegs m _ _ _)) in H as [H3 H4].
    change (cells_size (firstn 12 FK)) with 12%nat in *.
    change (cells_size [C1 (Z_to_bv 8 248)]) with 1%nat in *.
    change (cells_size (firstn 1 (skipn 13 FK))) with 1%nat in *.
    split; [exact H0|].
    split; [eapply A2P.rw_cells_eqaddrA; [exact H1| cbn; lia]|].
    split; [eapply A2P.rw_cells_eqaddrA; [exact H2| cbn; lia]|].
    split; [eapply A2P.rw_cells_eqaddrA; [exact H3| cbn; lia]|].
    eapply A2P.rw_cells_eqaddrA; [exact H4| cbn; lia].
  Qed.
  Lemma shband_join4 : forall (m : mem) B,
    rw_cells psegs m (B + 4) (firstn 12 FK) -> rw_cells psegs m (B + 16) [C1 (Z_to_bv 8 248)]
    -> rw_cells psegs m (B + 17) (firstn 1 (skipn 13 FK)) -> rw_cells psegs m (B + 18) [C1 (Z_to_bv 8 248)]
    -> rw_cells psegs m (B + 19) (skipn 15 FK) -> rw_cells psegs m (B + 4) FK.
  Proof.
    intros m B H0 H1 H2 H3 H4. rewrite fk_split4.
    apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.rw_cells_app psegs m _ _ _)).
    change (cells_size (firstn 12 FK)) with 12%nat.
    split; [exact H0|].
    apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.rw_cells_app psegs m _ _ _)).
    change (cells_size [C1 (Z_to_bv 8 248)]) with 1%nat.
    split; [eapply A2P.rw_cells_eqaddrA; [exact H1| cbn; lia]|].
    apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.rw_cells_app psegs m _ _ _)).
    change (cells_size (firstn 1 (skipn 13 FK))) with 1%nat.
    split; [eapply A2P.rw_cells_eqaddrA; [exact H2| cbn; lia]|].
    apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.rw_cells_app psegs m _ _ _)).
    change (cells_size [C1 (Z_to_bv 8 248)]) with 1%nat.
    split; [eapply A2P.rw_cells_eqaddrA; [exact H3| cbn; lia]|].
    eapply A2P.rw_cells_eqaddrA; [exact H4| cbn; lia].
  Qed.

  (** the arm's three parking words in SCR1 (s1 + 152 / 160 / 168: avail_out's shadow address, next_out's shadow address,
      next_out's address) and SCR2 (s1 + 232: avail_out's address), split out of the scratch runs, and joined back *)
  Lemma scr_words4 : forall F (m : mem), A2P.scrkA F m ->
    exists j0 w152 w160 w168 w232, rw_cells psegs m (ac_s1 F + 112) [CB 40 j0] /\ rw_cells psegs m (ac_s1 F + 152) [C8 w152]
      /\ rw_cells psegs m (ac_s1 F + 160) [C8 w160] /\ rw_cells psegs m (ac_s1 F + 168) [C8 w168]
      /\ rw_cells psegs m (ac_s1 F + 232) [C8 w232].
  Proof.
    intros F m ((j1 & H) & (j2 & H2) & _).
    unfold SF.A_SCR1, SF.A_SCR2 in H, H2.
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Tac.rw_cells_split_CB psegs m _ [] 64 j1 [] [40; 8; 8; 8]%nat) in H; [| reflexivity].
    cbn [app OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Tac.mk_CB_cells] in H.
    apply A2P.rw_cells_consA in H as [H0 H]. apply A2P.rw_cells_consA in H as [H1 H]. apply A2P.rw_cells_consA in H as [H3 H4].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_cstrWA.rw_cells_CB8_C8A in H1, H3, H4, H2.
    do 5 eexists. split; [exact H0|].
    split; [eapply A2P.rw_cells_eqaddrA; [exact H1| cbn [cells_size csize]; lia]|].
    split; [eapply A2P.rw_cells_eqaddrA; [exact H3| cbn [cells_size csize]; lia]|].
    split; [eapply A2P.rw_cells_eqaddrA; [exact H4| cbn [cells_size csize]; lia]| exact H2].
  Qed.
  Lemma scr_join4 : forall F (m : mem) j0 c1 c2 c3 c4, csize c1 = 8%nat -> csize c2 = 8%nat -> csize c3 = 8%nat -> csize c4 = 8%nat ->
    rw_cells psegs m (ac_s1 F + 112) [CB 40 j0] -> rw_cells psegs m (ac_s1 F + 152) [c1]
    -> rw_cells psegs m (ac_s1 F + 160) [c2] -> rw_cells psegs m (ac_s1 F + 168) [c3] -> rw_cells psegs m (ac_s1 F + 232) [c4] ->
    (exists j, rw_cells psegs m (ac_s1 F + SF.A_SCR1) [CB 64 j]) /\ (exists j, rw_cells psegs m (ac_s1 F + SF.A_SCR2) [CB 8 j]).
  Proof.
    intros F m j0 c1 c2 c3 c4 S1 S2 S3 S4 H0 H1 H2 H3 H4. unfold SF.A_SCR1, SF.A_SCR2.
    split.
    - assert (J : rw_cells psegs m (ac_s1 F + 112) [CB 40 j0; c1; c2; c3]).
      { apply A2P.rw_cells_joinA; [exact H0|].
        apply A2P.rw_cells_joinA; [eapply A2P.rw_cells_eqaddrA; [exact H1| cbn [cells_size csize]; lia]|].
        apply A2P.rw_cells_joinA; [eapply A2P.rw_cells_eqaddrA; [exact H2| cbn [cells_size csize]; rewrite S1; cbn; lia]|].
        eapply A2P.rw_cells_eqaddrA; [exact H3| cbn [cells_size csize]; rewrite S1, S2; cbn; lia]. }
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Tac.rw_cells_forget psegs m _ _ J) as (junk & J').
      cbn [cells_size csize] in J'. rewrite S1, S2, S3 in J'. cbn in J'. exists junk. exact J'.
    - destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Tac.rw_cells_forget psegs m _ _ H4) as (junk & J').
      cbn [cells_size] in J'. rewrite S4 in J'. cbn in J'. exists junk. exact J'.
  Qed.

  (** the scratch words through writes INTO SCR1 / SCR2 (the walk's parked words): SCR3 / SCR4 and the scratch shadow off
      the writes, SCR1 / SCR2 from their new words (AU_A02_proof.scrkA_munchA's proof,    , with SCR1 / SCR2 rebuilt) *)
  Lemma scrkA_wr4 : forall F (m m' : mem) W j0 c1 c2 c3 c4, A2P.scrkA F m -> munch W m m' -> wmono psegs m m' ->
    0 <= ac_s1 F -> ac_s1 F mod 8 = 0 -> disjoint_from W (ac_s1 F + 360) 176 -> disjoint_from W (shadow_of (ac_s1 F)) 68 ->
    csize c1 = 8%nat -> csize c2 = 8%nat -> csize c3 = 8%nat -> csize c4 = 8%nat ->
    rw_cells psegs m' (ac_s1 F + 112) [CB 40 j0] -> rw_cells psegs m' (ac_s1 F + 152) [c1]
    -> rw_cells psegs m' (ac_s1 F + 160) [c2] -> rw_cells psegs m' (ac_s1 F + 168) [c3] -> rw_cells psegs m' (ac_s1 F + 232) [c4] ->
    A2P.scrkA F m'.
  Proof.
    intros F m m' W j0 c1 c2 c3 c4 ((j1 & R1) & (j2 & R2) & (j3 & R3) & (j4 & R4) & Z1 & W1 & Z2 & W2 & Z3 & W3 & Z4 & W4) MU WM S0 S8 DJ DS
      E1 E2 E3 E4 P0 P1 P2 P3 P4.
    destruct (scr_join4 F m' j0 c1 c2 c3 c4 E1 E2 E3 E4 P0 P1 P2 P3 P4) as (R1' & R2').
    unfold A2P.scrkA, SF.A_SCR1, SF.A_SCR2, SF.A_SCR3, SF.A_SCR4 in *.
    split; [exact R1'|]. split; [exact R2'|].
    split; [exists j3; eapply rw_cells_transport; [exact R3| exact MU| exact WM|
            eapply HS.disjoint_from_subA; [exact DJ| | |]; cbn [cells_size csize]; lia]|].
    split; [exists j4; eapply rw_cells_transport; [exact R4| exact MU| exact WM|
            eapply HS.disjoint_from_subA; [exact DJ| | |]; cbn [cells_size csize]; lia]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.shz0_munchA; [exact Z1| exact MU|
            apply A2P.sh_disjA with (n := 68); [lia| exact S8| lia| reflexivity| lia| lia| exact DS]]|].
    split; [eapply A2P.shw_wmonoA; [exact W1| exact WM]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.shz0_munchA; [exact Z2| exact MU|
            apply A2P.sh_disjA with (n := 68); [lia| exact S8| lia| reflexivity| lia| lia| exact DS]]|].
    split; [eapply A2P.shw_wmonoA; [exact W2| exact WM]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.shz0_munchA; [exact Z3| exact MU|
            apply A2P.sh_disjA with (n := 68); [lia| exact S8| lia| reflexivity| lia| lia| exact DS]]|].
    split; [eapply A2P.shw_wmonoA; [exact W3| exact WM]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.shz0_munchA; [exact Z4| exact MU|
            apply A2P.sh_disjA with (n := 68); [lia| exact S8| lia| reflexivity| lia| lia| exact DS]]|].
    eapply A2P.shw_wmonoA; [exact W4| exact WM].
  Qed.

  (** pscratchA from its parts: the scratch words and their shadow (AU_A02_proof.scrkA), the locals band, the shadow band *)
  Lemma pscratchA_of4 : forall F (m : mem), A2P.scrkA F m -> (exists j, rw_cells psegs m (ac_fr F + 32) [CB 448 j]) ->
    rw_cells psegs m (shadow_of (ac_fr F) + 4) FK -> pscratchA F m.
  Proof.
    intros F m (R1 & R2 & R3 & R4 & Z1 & W1 & Z2 & W2 & Z3 & W3 & Z4 & W4) B SB.
    unfold pscratchA. unfold SF.A_TR_LOCALS.
    split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|]. split; [exact B|]. split; [exact SB|].
    split; [exact Z1|]. split; [exact W1|]. split; [exact Z2|]. split; [exact W2|].
    split; [exact Z3|]. split; [exact W3|]. split; [exact Z4| exact W4].
  Qed.

  (** the slots ride through a band write (L5.pslotsA_store's way; the slot area lies far above both bands) *)
  Lemma pslotsA_band4 : forall F (m m' : mem) W, actx_siteA F -> ac_s1 F = ac_sp F ->
    munch W m m' -> wmono psegs m m' -> BA.bandA F W -> pslotsA F m -> pslotsA F m'.
  Proof.
    intros F m m' W AOK ES1 MU WM BW (sl & SC & R1 & R2 & R3 & R4).
    pose proof (SF.slotsA_runs_size sl) as (Z1 & Z2 & Z3 & Z4).
    pose proof (BA.shbA_bounds F AOK) as (KL & SH60 & IH & FR1128 & ALO & LOS & SPAB & AB47).
    pose proof (@ATOP_lo rc) as AL.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKit.shadow_band (ac_fr F) ltac:(lia)) as (_ & SBd).
    exists sl. split; [exact SC|]. unfold slots_cellsA in *.
    unfold SF.A_SLOT_RUN1, SF.A_SLOT_RUN2, SF.A_SLOT_RUN3, SF.A_SLOT_RUN4 in *.
    split; [| split; [| split]]; (eapply rw_cells_transport; [eassumption| exact MU| exact WM|]);
      rewrite ?Z1, ?Z2, ?Z3, ?Z4; apply (BA.band_disjoint F W _ _ BW);
      clear - ES1 SH60 FR1128 ALO LOS SPAB AL SBd; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in *; lia.
  Qed.
End Help4.

(* ===================================================================== *)
(** ** the hn word's frame facts (            's AU_A13_proof Section FrameHn,     verbatim; names suffixed 4)        *)
(* ===================================================================== *)
Section FrameHn4.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.

  #[local] Ltac slot_lia :=
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN2,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN4 in *; lia.

  Lemma pslotsA_presFA_hn4 : forall F (W : Z -> Prop) m m', ac_s1 F = ac_sp F -> ac_s1 F + 536 <= 2^47 ->
    (forall a, ac_s1 F <= a < ac_s1 F + 480 -> ~ W a) ->
    presFA AI F W m m' -> pslotsA F m -> pslotsA F m'.
  Proof.
    intros F W m m' S1 TOP NW P (s & SC & R1 & R2 & R3 & R4).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_runs_size s) as (Z1 & Z2 & Z3 & Z4).
    exists s. split; [exact SC|].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN2,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN4 in *.
    split; [|split; [|split]].
    - eapply LF.rw_cells_presFA; [exact P| |exact R1]. intros a Ha. rewrite Z1 in Ha.
      apply LF.aclient_stk; [slot_lia| apply NW; slot_lia].
    - eapply LF.rw_cells_presFA; [exact P| |exact R2]. intros a Ha. rewrite Z2 in Ha.
      apply LF.aclient_stk; [slot_lia| apply NW; slot_lia].
    - eapply LF.rw_cells_presFA; [exact P| |exact R3]. intros a Ha. rewrite Z3 in Ha.
      apply LF.aclient_stk; [slot_lia| apply NW; slot_lia].
    - eapply LF.rw_cells_presFA; [exact P| |exact R4]. intros a Ha. rewrite Z4 in Ha.
      apply LF.aclient_stk; [slot_lia| apply NW; slot_lia].
  Qed.

  #[local] Ltac scr_lia :=
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS, A_V_OFF, A_V_SIZE in *; lia.

  (** the scratch through a window that misses the real frame but the hn word [s1 + 504, s1 + 512) (AU_A13_proof
      pscratchA_presFA_hn, verbatim) *)
  Lemma pscratchA_presFA_hn4 : forall F (W : Z -> Prop) m m', actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= 2^47 ->
    (forall a, ac_s1 F <= a < ac_s1 F + 504 -> ~ W a) -> (forall a, ac_s1 F + 512 <= a < ac_s1 F + 536 -> ~ W a) ->
    (forall a, ac_fr F + 32 <= a < ac_fr F + 480 -> ~ W a) ->
    presFA AI F W m m' -> pscratchA F m ->
    (exists w, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m' (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4) [C8 w]) ->
    m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (shadow_of (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4)))
      = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (shadow_of (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4))) ->
    (wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (shadow_of (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4))) <> None ->
     wview psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (shadow_of (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4))) <> None) ->
    pscratchA F m'.
  Proof.
    ltac2:(KReplay.run1z (kr_t_AU_A04_proof ()) [] "#6Utp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp'2p'3p'4g0000g001HS10p-0pB1!s7&fS11g002IS12g002gS13Q!s%1g003LS14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;g0041Q11Q12Q!sM%<O1S1=O1S1>!tE%S1?Q1?g004Sp,2rcf3O2g005lS1@Q10g006FS1Af4O1g007\S1Bf4O1O3g0092S1Cg009NS1DQ1Af5!sK$9kS1E!u#/:IS1FQ1FQ17O1!s$,S1G!t:$:nS1HQ!sY&!uO&I!s6$F!s%-!sB,JO1S1K!s2%LO1S1MO2S1NO2!t~%;KS1OQ1CQ1Af7O1f0!t3$;fS1Pf0Q!tw%7O1Q!tr-!t81F!t8+QO1S1RO1S1SO1S1T!u0,UO2O2!t#$<BS1Vf7f!s?$!vr%i201apB1120Q10Q!t\&!tG$8!tG39!sx'WO1S1XO2f0O2Q!ty-!sX$G!t=%Q1Vf8!t8/!t35g00<[S1Yf9!t8&!y&$Z!s~3!sF,!yw2R!wh1[!tG,9!tG5g00>1!yM$p,2AIf9f8f7f6O6g00?HS1\f:f8O2Q1Og00@bS1]g00A<S1^Q!zC%_Q1_g00A\S1`g00BgS1af:!up&<!yd$D7S1b!w0$ENS1cg00EnS1dg00G8S1eg00HBS1fQ!s%~!s%~!s%%g00HaS1g!w:%hO1S1iO1S1jO1S1kO1S1lO1S1mO1S1nO1S1oO1S1pO1S1qO1S1rO1S1sO1S1tO1S1uO1S1vO1S1w!x</O1S1x!s71O1S1y!s93!s$SS1z!|s&I@S1{Q1dO1O3S1|O4i211jpB0121!xu$Q1]Q!xc$Q1`Q!xY4I`S1}O2Q1cQ1dQ1eQ1n!zt%!sz,~O4!suLK7S2!se$!s[OLNS!sN%!tR+y!tR222!suFY!su&MeS23!su0f!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%^z!#7wD!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$%S24!#=h25!#=h1`Q1af9!#Gt$OAS26Q1Yf;O1!#GY%5O1S27O2g00PZS28O4!#F`$R7S29!sa'Q1Af;O1Q1bO2S2:!s_$9O1S2;!sU'SKS2<!sU%2:Q!s>&Q!sh6}O2S2=!sh$6O1S2>!sP&!sc'=Q!s9+!sc420O2S2?Q!s[4?!s[?1O2S2@Q1ZO4!sX,!s6%!#J/$!s$5Q1]Q1;!s%$!#B5/=!sv+A!#A<$g00T`S2Bf0O1!wK/CO4i221w!wP$!sw$@Q1>f:g00UjS2DQ26Q2A!x0%EO1f;Q2EO1O3Q1V!sQ%g00VnS2FQ1af<Q!sW%!tR%>!tR+G!xr$3g00WkS2H!#KM$2IO3O1!sn+Q!si7?!si+J!si%Q!s\%!#L}$Q1\f?f<O2!#M4'!s++f0!#DP2<!td-!y4%KQ1|!#E'?=!tT-!x}%L!#FUB!sY/!xs%M!sYE2JQ!#F]A!s}%Y!s}%3O2Q!|K9!uZ$!|F%>!|F$27O2Q!|9&!z0&<Q2K!{],<!s959!vL4!uq$N!{32<Q!s9/!s[4!us%O!s[5O!s[42G!{Y/!s6+!{Y=!v=4>!tG&@!t|&!w9C!sV/!#KsF!sV01O2!wuC!sV%Y!sV%!wu==!wu,?!wu;!zB0!zu$P!x+2=Q!s9/!s[&2L!w@2!s91!sL'M!sL5M!sL5J!wf/!s6+!wd;!#4?0!vY'A!~$+QQ2C!v+&!#3v+>!~U&2Q!#3q$RO1f?Q2R!#3q/!#3%%@!#3%/B!t#+S!#3%/!s\AC!s\+T!#3_9Cf@!#3_H@!tW-!|9%U!yfCA!tT/!|7$V!sYE2T!z5C!s}%Y!s}%!z5=@!z5,B!z5;!uK0!z5$W!z52@Q!s9/!s[&2U!yg2!s91!t%4!us%X!s[5X!s[42S!zD/!s6+!zD;!v;4B!tE&D!~RJ!sV0!~RF!sV%Y!sV%!wC=A!wC,C!wC;!y5/!wC%Y!wC2AQ!s9/!s[5!zE$Z!vu2AQ!s9/!s[&2V!sL5V!sL5T!wC/!s6+!wA9!~_1!vf'E!}$+[!~_7B!~_'[!~_%\O1fCQ2\!~_7D!~%0F!t#+]!~_@!s\1G!s\+^!~_:GfD!~_ID!tW/!{7$_!ysCEQ2^!ygCE!yg&G!ygAD!yg,F!yg;!tp/!yg%`!yg2DQ!s9/!s[5!yg$a!yA2DQ!s9/!s[&2_!sL5_!sL5]!yg/!s6+O!~&IF!ti&H!}RJ!sV%Y!sV%!vi=E!vi,G!vi;E!yV-!vi%b!vi2EQ!s9/!s[5!vi$c!vC2EQ!s9/!s[4!ym%d!s[5d!s[42^!vx/!s6+O!}_D!vs'I!|$+e!}_7F!}_'e!}_%fO1fGQ2f!}_7H!}%0J!t#+g!}_@!s\1K!s\+h!}_:KfH!}_IHQ2g!yACI!yA&K!yAAH!yA,J!yA;H!un-!yA%i!yA2HQ!s9/!s[5!yA$j!xd2HQ!s9/!s[4!yA%k!s[5k!s[42g!yA/!s6+!}9HJ!vF&L!vFAI!vF,K!vF;I!xX-!vF%l!vF2IQ!s9/!s[5!vF$m!ui2IQ!s9/!s[4!vF%n!s[5n!s[42h!vF/!s6+!|_C!vA%AfM!{$+o!|_7J!|_'o!|_%pO1fKQ2p!|_7L!|%0N!t#+q!|_@!s\1O!s\+r!|_:OfL!|_IL!xs&N!xsAL!xs,N!xs;L!uJ-!xs%s!xs2LQ!s9/!s[5!xs$t!x>2LQ!s9/!s[4!xs%u!s[5u!s[42q!xs/!s6+!|98!ul$M!ul,O!ul;M!wZ-!ul%v!ul2MQ!s9/!s[5!ul$w!u72MQ!s9/!s[4!ul%x!s[5x!s[42r!ul/!s6+!{_AN!t:&Q!z$+y!{_7N!{_'y!{_%zO1fOQ2z!{_7P!{%0R!t#+{!{_@!s\1S!s\+|!{_:SfP!{_;!uO$O!xA,Q!xA;P!tr-!xA%}!xA2PQ!s9/!s[5!xA$~!wd2PQ!s9/!s[4!xA$30!s[4!s9/!s[&2{!xA/!s6+!{,5!sW%Q!v\-!uF$31!uF2QQ!s9/!s[5}O2S32!ti2QQ!s9/!s[4!uF%3!s[53!s[42|!uF/!s6+!z_?R!t8&U!y$'34!z_7R!yU&3!$3_$35O1fSQ35!z_7T!z%0V!t#+6!z_@!s\1W!s\+7!z_:WfT!z_:!v+%S!uO-1bO2!wp2T!tm-!sE19!sE4!w|$8!wG2TQ!s9/!s[4!w|%9!s[59!s[436!w|/!s6+!zB4!sE$U!v?-!u-6!sE0!u-$:!tQ2UQ!s9/!s[4!u-%;!s[5;!s[437!u-/!s6+!z&=V!t6&Y!xK+<!z&7V!z&'<!z&%=O1fWQ3=!z&7X!yL0Z!t#+>!z&@!s\1[!s\+?!z&:[fX!z&;!ur$W!uO-!w[6X!tm-!w[%@!v~2XQ!s9/!s[4!w[%A!s[5A!s[43>!w[/!s6+O!#4}5Y!uv-!te%B!t02YQ!s9/!s[4!te%C!s[5C!s[43?!te/!s6+!y@;Z!t4&]!wa+D!y@7Z!y@'D!y@%EO1f[Q3E!y@7\!xb0^!t#+F!y@@!s\1_!s\+G!y@:_f\!#4D?[!uO-1}O!#8Y2\!tm-!sE19!sE3!wC%H!sg4!s9/!s[&3F!wC/!s6+!#3c4]!u^-!tM6!sE/!tM%I!tM2]Q!s9/!s[&3!#o;/!s6+!xh9^!t2&a!w1+J!xh7^!xh'J!xh%KO1f_Q3K!xh7`!x20b!t#+L!xh@!s\1c!s\+M!xh:cf`!#3&?_!uO-!vz6`!tm/!vz$!#sl2`Q3!#sl2`Q3L!vz/!s6+!~I3a!u=/!t+$!#t=2aQ3!#t=2aQ3M!t+/!s6+!w~7b!t0&e!vG+P!w~7b!w~'P!w~%QO1fcQ3Q!w~7d!wH0f!t#+R!w~@!s\1g!s\+S!w~:gfd!}h@c!uO/0!}h4d!tm/0!xE4dQ3R!vb/!s6+!}/1e!t}/!sl5eQ3!#la/!s6+!wN5f!sp&i!uo+T!wN7f!wN'T!wN%UO1fgQ3U!wN7h!vp0j!t#+V!wN@!s\1k!s\+W!wN:kfh!|N@g!uO/!vA5hQ3V!vA/!s6+!{m/iQ3W!sK/!s6,!vd2j!t;&m!u,+X!vd7j!vd'X!vd%YO1fkQ3Y!vd7l!v-0n!t#+Z!vd@!s\1o!s\&!va:ofl!{1@kQ3X!uu/lQ3Z!uu8m!t>&p!t>&!ur2!sS1n!sS&q!uI+!#o<-!vH&n!vH'!#o:$3\O1foQ3!#o:7p!uj0r!uj7!sYAs!tX+]!vH:sfp!vH1f0!uG,pQ3]!u8$!u2&q!t'0t!t^-S3^O1frQ3^!u>7s!s^0u!u>G!sY1v!x]=g00XM!$^-$vfrO3g00Yk!s6&!{X%1!$^<%[FS3_Q1BfwO1Q1ZO2g00[fS3`O3!sM$!$Yj%\DS3a!sg$O!$YM1!}g%1S3bO1S3cO2S3dg00]OS3efwO!#]u&CQ1DQ!s8%g00^eS3fO2!tF&!sI/!tX'!$^y$`AS3g!sI0!s5%Q!$^M$!u=&Q3_Q1Y!u8+Q!u3&g00aWS3hg00anS3iQ3ig00bNQ10O2!s'$S3jg00cZS3k!tg&e1S3l!t?$!uu+B!sA&fGS3mg00gaS3n!sI$!td%g00i6S3o!v<$g00jNS3pQ!sI'S3q!up$qg00kiS3rO2!tk'mIS3sQ3hQ3sf0g00neS3tfx!tJ$!su+10;S3uf1O1!sm$!s0$g011VS3vf!tQ$O3S3w!xe%i231bpB112!u4%]Q1!$^{&!t5$g0131S3xg014MS3y!$:A$Yfx!sz$5iS3zf0!tN%!tW'!xo&17Kg018cS3{O2S3|Q!sP&2S3}O2i241c!~/$!#6N%3hQ1^Q1!t,$c!z#$1:<S3~!s4%!yW-!$d&'!s/+3!$dB0!s5+6O1S40O1S4!z-$!s$=Q1{!tH$O3O3S42g01;ZS43!wX,44!xK%!ts3Q3~!sb,S45Q!sO&g01=2S46g01>JS47!z#$3{!zt,!$bD4!s%8!ub2F!sA1!#Y0$48O1S49O1S4:!u]A!s$'S4;Q!tb%!|U/!tt/!|P'g01?^S4<!v$+!#O\+!s$7Q1\fxfuO2f0!|u-Bfy!|u2!}L$dQ3efz!~L4zO1Q!~G'z!~G4z!~G&Q3g!sD0!s5%!~B8z!tK33hQ3jQ3k!t9%lfz!}q1!s<$mQ3n!s?$!t1&!|k&Q!}]%!s?$S4=!vU$=Q!}X+Q!}S,Q3tf{!{~%w!#8e'!|s;Q3xQ!|i,{O1Q!|d/!sm&}O2!|>:42Q!zk%!tf&>!zk445Q!s<'46Q47!u[%!zN,!y#%z!y#4z!y#-!sD%!xz%z!xzG!xU-{!xU4{!xU-{!xU4{!xU-{!xU1{!xU:{!xU<!t9$l!ve&!xU+{!xU+{!xU;!s?$S4?!v'$?!xU<|!xUY|!xU2|!xUL!tf&@!xU8@!xU/{!xU7{!xU4{!xU-{!xU-{!xUCQ1\f|fy!~O%!x['}!x[4~!x[-~!x[4~!x[-~!x[1~!x[:~!x[<!t9$l!sn$!x[-~!x[+~!x[;!s?$S4A!v1$A!x[;p+01@!x^X!s`&!xa/!ss-!xdF!to&B!xd8B!xd/~!xd7~!xd4~!xd-~!xd-~!xdE!xJ,!uM+!xM%!uI'!xP0!sJ'!xS&!sJ3!s8+!xY7!sA+!x\7!tK+l!vi,!xb'!sB+mQ3n!sE'!xh7!sB+S4!v8%C!xk?A!xk\A!xk5A!xkK!tr-D!xn8D!xn-!up+!xq2!wb6!sS2!wb/!xz$!vV-!x{=\!uA$f}!~d'!y-+B!y-1B!y-7C!y-1C!y-4C!y-=C!y-?C!y-+C!y-4C!y-/C!y->!sB$S4E!vJ$E!y-?D!y-\D!y-5D!y-O!tr&F!y-8F!y-2C!y-:C!y-7C!y-1C!y-1C!y-C!xW1D!xW1D!xW4D!xW=D!xW?D!xW+D!xW4D!xW/D!xW>!#l]$4G!us$G!xW?E!xW\E!xW5E!xWO!tr&H!xW8H!xW2D!xW:D!xW7D!xW1D!xW1D!xW?!~]&Ep!~?$!~`,!wF%F!xc1F!xc4G!xc=G!xc?G!xc+G!xc4G!xc/G!xc>!sB$S4I!v#$I!xc?H!xc\H!xc5H!xcO!tr&J!xc8J!xc2G!xc:G!xc7G!xc1G!xc1G!xcA!x1-H!x1=H!x1?H!x1+H!x14H!x1/H!x1>!sB$S4K!uM$K!x1?I!x1\I!x15I!x1O!tr&L!x18L!x12H!x1:H!x17H!x11H!x11H!x1=!}l&Ip!}K$!#I4&!sk$J!x==K!x=?K!x=+K!x=4K!x=/K!x=>!%?i$4M!uY$M!x=?L!x=\L!x=5L!x=O!tr&N!x=8N!x=2K!x=:K!x=7K!x=1K!x=1K!x=?!wr4L!wr?L!wr+L!wr4L!wr/L!wr>!sB$S4O!u6$O!wr?M!wr\M!wr5M!wrO!tr&P!wr8P!wr2L!wr:L!wr7L!wr1L!wr1L!wr;!}/&Mp!|x$!#^f0!uh$N!w~?O!w~+O!w~4O!w~/O!w~>!sB$S4Q!uB$Q!w~?P!w~\P!w~5P!w~O!tr&R!w~8R!w~2O!w~:O!w~7O!w~1O!w~1O!w~=!wP1P!wP+P!wP4P!wP/P!wP>!$$@$4S!tl$S!wP?Q!wP\Q!wP5Q!wPO!tr&T!wP8T!wP2P!wP:P!wP7P!wP1P!wP1P!wP9!|N&Qp!|9$2f0!w\0R!w\+R!w\4S!w\/S!w\>!sB$S4U!tx$U!w\?T!w\\T!w\5T!w\O!tr&V!w\8V!w\2S!w\:S!w\7S!w\1S!w\1S!w\;!w/-T!w//T!w/>!$+W$4W!tK$W!w/?U!w/\U!w/5U!w/O!tr&X!w/8X!w/2T!w/:T!w/7T!w/1T!w/1T!w/7!{c&Up!{G$!#N&&!w;$V!w;/V!w;>W!uG%Y!tW$Y!w;?X!w;\X!w;5X!w;O!tr&Z!w;8Z!w;2W!w;:W!w;7W!w;1W!w;1W!w;9!vd6!$0l$4[!t$$[!vd?Y!vd\Y!vd5Y!vdO!tr&\!vd8\!vd2X!vd:X!vd7X!vd1X!vd1X!vd5!zw&!uM$V!#7\$!vp3Z!t|%]!t4$]!vp?\!vp\\!vp5\!vpO!$30$4^!vp8^!vp2[!vp:[!vp7[!vp1[!vp1[!vp7!v86]!v8\]!v85]!v8O\!v8%_!v88_!v82\!v8:\!v87\!v81\!v81\!v83!z$&]p!yi$!z$$!vD3_!vD\`!vD5`!vDO_!vD%`!vD8`!vD2_!vD:_!vD7_!vD1_!vD1_!vD5!ueGa!ue5a!ueO`!ue%a!ue8a!ue2`!ue:`!ue7`!ue1`!ue1`!ue1!y%&ap+01^!#;|$!uqDc!uq5c!uqOc!uq%b!uq8b!uq2c!uq:c!uq7c!uq1c!uq1c!uq3!u`De!u`5e!u`2!v_&ep+01bO2f1!sw@g!sw5g!sw+!s]31!s]+h!s]%1!s]-h!s2$1CQ!$8J$!#@b%!tZ$ip+01f!#Iv'!su'3!su+j!su%3!su-j!su14O1O2f=!s`&5!s`+l!s`%5O1O3S4cf1O2!#:L+uQ4cO1S4d!wW$dQ3v!s7$!#:J$@g01A:S4eg01A`S4fg01BFS4gO3g01BlS4hQ4eQ4f!s+$ep-0f0g01CHS4ig01CeS4jQ4in0112400030!s#$i251e!wP$5g01DAQ4gf0O6Q!s[$D]Q4if0O2i261HpB2126i271x!sW$7!$CT%!ta$E<S4kQ3`Q4;O2Q4gO3O1d!v-$!s9%S4leQ4lg01E]!ue$O1!z8$!$9aI!s%DF!s%:!sA>FQ!%xo+!s$,S4m!s1,n!sF5!s$KS4oQ!$E8'O2S4pg01FkQ1Ap+01oO1g01HNS4q!{V$B!s;&!s3$!#ZR%f0!#ZJ+i281z!w<$8fd!sj,!z8%6g01HlS4r!vw+OQ4p!wC$!$Fa8!s%_!vl=4mO1S4s!v9E!s$B2S4tO2S4ug01J?S4vQ1IQ1MO2S4wQ1PQ3`Q1IO2S4x!yv&1MO2!s?'NO!$LV%S4y!s/'z!sN'!s\${Q4jg01JgS4|!t$%f1O3pB!{t%92Ha!w-$9S4}Q!sS$!sd'!t%+pB1!sF$~g01KKS5!x-&22O!#_D%!sW&!s;'!s8,ZO2S51!s4&3_!sI&4!s^&O!$Na/Q50!#3;$23!s~2!s;'O2Q!ss0!s>$5!sS&S5!sv2g01L<S53!sN&!tC'!$NQ&0Q1Z!z%$S54O1S55!s<'!s|,Dg01L]S56Q1Zg01M:S57!tD2O2Q52O2O3!tB+MWS58!sL2!ws'!tu$9!#9{%!u;/6!u;+:!sT%5:!v@0g01N>S5;!sU2Q1P!u<&2S5<!s~$!s7%!s~'7!s~+=!vm%5=!sT$!s~/eS5>!sU2Q5!$Rz$0Q!ug+8O!#dx,!sc+OKS5?!sH3!sc+!tU+9!t~+!s5'!sj'!t/,!sJ,!s_-:!s;-53!yU&;!t7+!wz+!s>$<!wz$Q!wu$!s~$!s<,!wp%!z?+!s:,!tV,8!sB2Q!wo3!sD$=!vo+@!wo&@!wo0Q5;!sP2Q!w_3!sD$>!sn+A!w_&A!w_0Q5>!sP2!wZ1!sA$?!wZ5Q5?!sC3!wU0!sA$!$7h'!s5+!wU0!sJ2!s_-A!s;,f5g01P1S5BQ4eQ!#;Q$!w,&59eS5CO1S5D!v`+f0O2S5E!&1V%!sN$S5Ff=Q!sO%G!sO,8O2S5HQ1Pf8!sO+IfCQ!t70I!t7$4xeS5JO1S5KQ4yp-0!s%%!#C'&!s%2cg01PKS5Lg01Q7S5Mg01QcS5N!$R=$RLS5O!s1%S5!s-&V!$O<$2S5Pg01T4S5Q!sq$mO2S5RO3S5SQ!sf$Q!sa$Q5PQ!sH&hO2S5TO3S5U!sH:fQ1g!t&%VO3S5W!s>'gO2S5XO3S5YO3S5ZO3g01T]S5[Q!ty'UIS5\!s1%V2S5!#El$!xY$!s^$^!t@'!sw%nO2S5_!s:'R!sC1kO2S5`!s:1jO2S5a!s4'iO2S5bO3O3S5cO3O3!t_$V[S5d!wc%eQ1cQ5LQ5eQ1{Q5LO!$Tg$5fQ1^!s5$g01WGS5g!t1$!s+,g01WeS5hQ10O1f4g01XCS5iQ10f6O2S5jO4f2!sW'!sL&7Q!sG%7O2S5kO4O4f1!sI'!s?$5O2S5lf3!sX'O4S5mO!t'$aS5n!s:$g01Y?S5og01YcS5p!s;'ZNS5qg01ZmS5rQ5rg01[MS5sQ5oQ!sL&Q5qQ!sB$Q5sg01[mS5t!sB:\QS5u!sB:]5S5v!uy%]`S5w!x/'S5xg01^CS5yQ!s<%!#8%$z!u8$^jS5{O7O6S5|Q2HQ5rO1Q!t29Q!t,'_JS5}!t,$3!{2+~Q5yg01_mS60!sL%`PS61!vc$xQ!sU,QO1S62O2O3S63!s>'!$X7%2S64O3S65O4Q!tc$8S66!tc,!vO;a3S67!u#9!u>>!v&&4oO2S68g01aWS69!t`'5O2S6:!tV&S6;g01b>S6<!sv7f9O6S6=O7S6>!t|EbbS6?!te8!u;^;O2S6@Q!u6+49O2S6A!u6&Q!u-::O6S6BO7!tH^!#G8SF!s%R3Q3bO1S6C!#FrE!s$@S6DO2S6EQ69Q!v8D;O6S6FO7O7!x?B!vBA!{q$!yi'JO2S6G!vV9!uU/S6HO2S6IO3S6J!xA$~!zF+K!t]f6:!~e'cO2S6LO3!v1$G!t3+M!t3a4Q5yQ5z!su+N!su`!v[&4O2S6O!t$$!v+,P!#4_GQ5z!uW$O!s^+QO8!s$/g01cF!sf,sO2S6Rg01chf0f2Q5Bg01dZS6Sg01e:S6TO2S6UQ1@Q!s9%Zf0f2O2Q6TO3dg01fF!v|$`f1O3O4S6Vi2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<i2=4__x1pB012=i2>4__x!#[/$>i2?4__x3!s4$?i2@4__x!$v4$@i2A4__x5!s4$Ai2B4__x6!s4$Bi2C4__x7!s4$Ci2D4__p!t0%Di2E4__p!t0%Ei2F4__p!t0%F!#A6A54Q4i!#P0%6W!#DA$f2!#GW'f7O2f3O2S6X!#D;&S6Y!#_'&of!xD$Zf8O2S6[g01feS6\!#_J'!sd$:O!#_F&6D!s7$;O2O2S6]Q1CQ1Df7Q!|=%^!ss%_!s=+3cO2!t$%`!tf&7!#NX$6a!s6&6f7O3S6b!#DR%7O2S6c!#OS-!s+D12=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!$Gj+Yp+02F!#]g$O!#;J$d!#XA-!up$d!#6fJ!#Yb>S6eO2Q4tf5!tD/e!s0+!tB'f4!#Hg%FO1!#Xs$2FO1f:fFfIfsfwf{!#I+$Ai2G7__arith!zw$Gi2H7__sat51!s7$Hi2I2H!s2%Ii2J2H6!s2$Ji2K2r0!s2$Ki2L2q!s2%Li2M2H9!s2$Mi2N2H8!s2$Ni2O2H7!s2$O!sh'P2H5!s2$Pi2Q1r!s1$Qi2R1q!s1$Ri2S2H4!s2$Si2T2H3!s2$Ti2U2H2!s2$U!th'V2H!tP%Vi2W!u9%4!tI%Wi2X!s7&!tf%Xi2Y!u[&!sY%Y!s+$!#`f%!#g]$1@g01g?S6fg01g^S6!%,]%!#]5'UO2S6h!#Ld%jO3Q1@Q6fQ6gQ6hQ2>O2!#I@'3!{e&!sF'!sn'20!sn+i!sn8i!sn2!#el$21p+01n!$:4&!sz22!sz&!sw7!sK+3!sK'!t-3!%]1/!sP$!s[,5!%+B'!%f|'!t_&5!tG%2p+01Z!se05!se,7!se/g01i2!sJ&6!sJ,8!%'F&6j!&Q=/!|R$!&6-'6kg01jFS6l!sH$!&S9+g01jcS6mQ1=Q1nf!w@&!s^'!sP-xg01kBS6n!sP9O3S6oQ1gQ1nf0Q6UQ5BQ1^!sC$g01k`Q6k!sD%O3O2O:!ue,6Q6jQ6o!uV$llS6p!sA,7!u\,9!u\+qQ!u:4Q!u5+2!tc1S6r!u8/Q!u3+!sN4sO3!%57$!tK+8!tK,:!tK+t!tE93!su3uO4S6v!ss26tg01mGS6wg01mgS6xQ6uO1!#5D$!tt7!s}4yO4S6z!#W}'!t}/7Q6qQ6rO4!v]26qQ6wQ6xQ6!%eL$2Q6sO4O2S6{!tm/6t!vu&6uQ6yO3O4!t2%g01o5!t11Q6sO5f0O4Q6{Q1OQ6vQ6z!{<&;!zP%2!%]P&!v\$!vg,<!{6'!vd85!yh2!uA-;!sj$!sm'!&>c&!uP&!ss86!ss2!w,>!sQ34g020NS6|p,!&c2&p+02>!tI$!u=$!ta5>!taF7!ta7S6}!td9!sT2S6~p+024Q1!xf%C!tM0!&?V'70!tP?8!tP871!&fl/71!si4!te-!si2S7!%6/$2O2O2g0228S73!vV1@!to$f1Q!#my+4ug023^S74!#6g5A!#74-S75!#77'1!uR$75O1S76Q27O3S77g024ES78Q6f!v9$@Q6fO!u8$!sX$O1!t,$fg024j!sk+f1!sI$!#xX%!sZ$f1f0O3g025G!s1$2O3i2Z1ypB012Z!#ta$S79Q75Q76Q5BQ10Q76O2Q1jQ27!s7&27O2S7:O<f>O4S7;Q!tn$5jS7<!uY0B!uY1=O1S7>!#dL%6wQ7=!w^%?Q4wQ4zQ4}Q4~Q!#m@'E!#cu&7@Q!#mC-E!#lC4!s>$!$bL&!#l@0S7A!#m;+F!sy+BQ!#m>-F!#m>9!$^<&S7C!s|3DQ!#m<'!tG'S7EQ!#m%1!sg$!#h,-!s}0O2Q7C!#gv+S7FQ!#lu'!tI,GQ!#lm7I!sG+H!{<$Q7H!uu0S7IQ!#lk'!sS,JQ!#lc7J!sG+KO2Q1CQ7K!#h&/S7LQ!#la'!sS,M!#ld5!$\R/!sd'NQ!#lb'!sF'S7O!#le5!$XD'!s5+!sk,P!t3,!sM'S7Q!se0M!s>+R!tc$!#ln&!$TC&S7S!#lq2OO!#lq6O!wj,!yx+!s:'S7T!w|/U!#lw+!sH,V!#lz8P!sG+WO2S7X!x#$W!x#2Y!#m$+!sV,Z!#m'8Q!sG+[!x#&[!x#2\!#m-+!sS,]!#m15R!sD+^!x&0_!#m7+!sI,`!#m:5S!sD+a!s8,!sn,b!t9,!sP,c!sh0T!s>+d!ti$DQ5FQ5GQ5IQ!#kvG!s%%!#h%$[!#hp0oO2S7eQ5YO3Q5dO2S7f!sP4_!sY1lO2S7g!s:'!#ih'V!#jR$7h!#iP$!st&i!st&!s/,f!#iR-O3O3S7j!#iV&!#iK-!#hU%4O2S7k!#i536!sE&9O2S7l!#i50lf3!si08O2S7mf7!#i@+O4O4S7nQ!#i=%!#ZB;!s=:!#gZHQ!#ZY$!#\n%3Q6:O3!#fb+7o!#[hB!#b~V68!#]m07pQ6FO7S7q!t<x0!s+-4!#`s&UO2S7rO3S7s!s9&2>O2S7tO3S7u!#`j/!#]YA~g026OS7v!t2&7u!#b#+4:O1S7wO2S7x!vv,!#c@C!#hTm!#hI-1KO2S7y!w=+z!#e::<O6S7{!#hLY!#fF$!t5-|!t5;=O6S7}O7O7S7~!#bifQO2S80Q69g0276S8!#oJ$!wS%IO2S82Q12Q!$k=$S8!wV'!#f7fO!t5'GO2S84O3S85Q69Q80!t3m!#mV%8O2S86Q6IO3S87!#dn/!u@gGQ!#hF&86!x1'88!t$a:!#hF089!#i=e!uk5!zkXO!#l508:!~LCQ7vQ!yQ+O7!#h~0S8;!s/%Q6RQ6VpB212:!s+$;!s+$<!#g_$!#gW$!#gO$!#gG$!#g?$!#g7$!#g/&[4__x8!s4$[i2\4__x9!s4$\!#gC$!#g;$!#g3G!s%%!#g,'!#Ak+f9O2f4O2S8<!#>''8=!#g,+5!#ff$S8>!#O9-f4!#\V+S8?f3!#NZ$3Q1DQ8?Q7w!#N'$Q!#gX-:O2f=O!#gX,:O2f>!sM$1Cf:!${<%CQ1Df5!|U$f;!s7+;!#gp$8@f6!s:-3cO2f<O2S8A!uN&;!#gm$8B!s6'f9!#a,%Cf:!sv%Pf;!t9$!#J20!s+AS8C!sA8!#h2N[!s+$\!#h>C!$\f%bO1O2S8D!#h>28DQ!#gR2!sX$g!s0+e!s0+!#g\-A!s<&fJ!#C4%YO1f:fHfIf\f~p+01Cp+01Gp+01Kp+01O!#CY$F!zu$G!#dw,I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!sJ-P!s+$Q!s+$R!s+$S!s+$T!s+$U!sz-!|=%W!s+$X!s+$!#f?%i2]4cst!#go$]i2^2N!#f_$^!s+$6!zY'!uO$@O1!#b7$Pf!%&%$S8EO2!v4$8!#U81Q7;Q77Q7>Q!#Q~17@Q7AQ7BQ7DQ7EQ7FQ7GQ7IQ7JQ7LQ7MQ7NQ7OQ7PQ!#L1$!#Kw$7SQ7UQ7VQ7YQ7ZQ7\Q7]Q7_Q7`Q7bQ!#GT$!#GB9!}Z'!#EJ$!#E?2iQ10f2O2f1!$-e,8F!#DGB!#AccOQ7rO3S8GQ7tO3S8H!#AMOQ!#AH'8HQ7xO3S8I!#65'S8J!#7^`!#<e1XO2!#:S$!tmP85!t_-K!#7\H!wq'!#5d,!#D}%8L!#5g%M!z?-DQ8MQ7wO2S8NO2O2S8O!sb+f1!u/$S8Pf2!sW%2!s<&GO2S8Q!#4T/!#3s'f0fJ!~/-IO!#pL$!}Z~!}ZG!s+$]!s+$!}L2!#\@&@O!ue%!v;0!sA-!'II%eO2O7g027Y!#`28O5!$T=$!#;Q$0f0O;!#e[-6}Q6~O4g0292p+02<Q70Q7!%fo$dQ2!%]3%!#aR'8RQ72fzf0!#^n&1O2O8!sw,!se$!#hE$!sQ$!#eR%:V!sF&=!u;1!#e6$!#lk,2Bf|!t?/!#c889!#ng2f0O5!#qm5>!#ba0!#hv06x!tH3}!tHE:!tH3!'P-$!#h9-i2_4junk!w6$_O2!tf6?!#an0!tfC~!tfE;!tfE!t^%!#lD%B!tU$!#lD$!tg-A!tg,D!tgEp!%U>%!tjB=!tjE!#3$%!$F?&27!~Y%Sg02;gf1Q3`O2g02<GS8T!#Br'!#@J$UQ1VQ8UO1O2Q!sC+!#_w$S8V!sC$VO1!|k$@Q1>p+02FQ2!&hy'!ue'!&bI'8WO1S8Xf3O2O1S8YO1p+02GQ8!&#|6!sA+!%z/9!sF%!t<5!&b^'8ZO1S8[!#E%$!$r=$!%zE-!%62+f3!uI&]Q!$[%$3`Q10Q8S!uP0I!t:6L!t:+^O1S8_f1!uP%`!uP%JQ8`!uP:!sA$!uP>J!t<6!&\P'8aO1S8bf2O2!uM6i2`2HipB112`i2a1i!z\$a!#a|,`O!$U,&!x|%!um&!t:/!&ef'8cO1S8d!#9^&!v+/f0O1!u_'!s4'O3S8e!uF:!#mW%!uj@!$fv%!uH1!u7$8g02<gS8f!tS,HQ2DQ8dO1S8g!tW%IQ8g!w8:!sA$!tL>!xN$8_!tM4p+01Fp+01EO4Q1DQ8d!|A'=B!tK$O!$5S$`f4f0f3O!$5S$5!$j#$VQ8]!th%@Q8\!w-&1DQ57Q8Z!#=9%hg02=cS8iO2S8j!#=g+3`Q1Df!$J6$8k!wy%8kQ1HQ1IQ2;O2S8l!#=,$0128Q53!{j1!#>F$m!$&_%!$\#&2>!{R&nO1S8o!s<&!xe0!s_%p!tu$6Q2>!t{$p!sn$!#i<$!s3+!$W$-!s;&!yn'!uP$qQ!#i0/!|D/!t3%r!sO&s!uT&s!t#&!s}';Q!sI&Q1P!u1&2S8t!s}$!s7%_!|,1!s}%u!s}&vO!#Ko$vQ!$WF2!sI&Q8n!ux&5!$%t,N!so+w!sL%!$WJ0!s<'!sb+!tS/O!sb+x!sL&x!$WG-!s<'!s\2PO!$/T/0f5!$V2/!wA&8qeS8y!#6o$!#7u'!sA%!#Ji/!#J]-!$eh$2;O2Q!$eZ'!s4$!wn%8!&6T'S8z!tu&!$dw$!$eG$2;!$eG+!#@y$!$e>/8!&7;-129f1Q5JO1Q8zf4!s0%4y!$W|=!#j~6pO2S8{!#jh3!$UR'\!s+$]Q!#dT&8|Q7gO3S8}!sH'a!s/'b!s/'W!s]&8|!#k9$8~!#ji&!#kA,!t^37e!se'S!tJ08|Q5`O3S90!s='TQ!sw,!sq&!#kw+!#kp7!#kf$j!#kJ3kO4O4!#MbY7pQ6=!#fNE!$NCVz!#av0!sS@80Q7vQ7tO!#h0J!s=;t!twU7t!#`l/O6S91!#n9H7s!#n9,1!sr&6OO3S92Q80!#nG,!w#}!#P>O!#m?%7O2S9!#l<L!x$A!#f@$:O!#f@H!#e`b!w2%4Q84!#fb%!#i{h!#eh$:!#ehf!$O9%!#W-0!$W8X!$vjDS94O2O3Q5~O3S95!xyH95Q7vQ!#mr$82Q1!#v/,!#g41!#g,f!s+$D!#7v<OQ6Zf7O2!s0$cQ1Pf7!#:Y'n!$O$+96!#?\'f5!#;s$97!#?T'f3O2f9!#?B,!#?%&f4O2S98Q1Pf4!#F6&!#Wa$9!#ei$99!tK%!s:&3c!#gV%9:!s:&8!%mX$!#f\$@Q10f9f:!#ek&!#BM$!sM%94!tR%S9!#;p%9;Q!#BJ&1!#f#I!#;],!$N|Mf0Q4tf9!#di%Z!#di-!#b2%ZO!$ME&ZO1fDf:f7f8f?fCp+01Hp+01Lp+02Tp+02UO@!xR$Gi2b6__sat!$K5$bi2c!s6%!$M@$ci2d!s6%!$LZ$d!s<'e!s<%!$M&$e!sb%!s+$!#Z2$!yd%!#ZJ-!#ZD:6!w'2Q8h!w+%!xC$<!w+&<!w+&e!sT08j!sL%=!sL&=!sL+8[g02?6S9>Q8ZO1S9?O6g02@^S9@!#ZP0J!#IX$1D!#HE'9AQ7wQ8\!#e\1!$;i,8p!$+r$9B!$;Z19BO1S9C!$;Z$9DQ!$;U>79Q9BQ9C!#Zr%9CO!$:b&7:O<fHO4S9EQ9DQ!$:R$8r!tB&FO1S9GQ!$:C'!s7%!{M$I!$:F8!$2R'9JQ!$:F-O!$9K07[!$9919K!$:7+!$2E'9LQ!$:7-P!$:79!$1>'9MO2S9N!t#1O!$::+!$2P'9P!$::2!sj$!$::3!t$'O2Q9M!$5<,9Q!$::+!tL,R!$::8!$2='9SO2S9T!yU$S!s~&!sw'U!$:=+!sV,V!$:=8!$2v'9W!#3p$9W!$5<09X!$:=+!sS,Y!$:=5U!sD+Z!$5<-9[!$:@+!sI,\!$:@5V!sD+]!s8,!sn,^!t9,!sP,_!sh0W!s>+`!ti$!$:C&X!s>+a!$:C2YO!$:C6Y!ws,!$6A'!s:'S9b!x,/c!$:C+!sH,d!$:C8Z!sG+e!~Y&e!x&2f!$:@+!sS,g!$:@8[!sG+h!x&&h!x&2i!$:@+!sS,j!$:@5\!sD+k!x&0l!$:@+!sI,m!$:@5]!sD+n!s8,!sn,o!t9,!sP,p!sh0^!s>+q!ti$!$:@;!#|v?!#L`'Y!$94$9r!s:&9r!#L2-S9s!#L5=!s7%jf8Q7m!$8f;kf8!#s7,9tO4O4S9u!$8_~!$8_+5!#I3b6;Q6BO7S9v!#ErC!#K|Vy!$,j09wO6S9x!#K/|!$5#+9y!$:M$9z!t<D!$7ny3Q1JO1S9{O2S9|!tf+}Q!$7[a!sr-~Q!$7@%:0!#Jy`J!$4P/S:1!vSD!$u;C!$tfb~!$3F/S:2!|#L!#LH15~Q7rO3Q7t!#RJ,!#Jby[!#Jh%B!$2S+i2f4__p!#pX$f!#4lG!$2a68O2S:3f3O2S:4!#Ja-6Zf9O2S:!#:m%f8Q3`O3!#K[+:!#Ex+f9!$1B%:7!$2T/9!$2C$!s7&6D!s7$?O2O2S:8Q1CQ99f5O2Q9:!#J|&!#eA$:9!#K4'8O3Q1C!'wu%Df:!#a'+!#JyW!#K#T!$1q$!$1k/!s+$f!$1q1!%W]%lO1O2S::!%LL/:;Q1CQ::Q6eO2S:<Q1PfM!#W0$:=Q4tf5fM!sm/e!s0+!$1|3!#LE+c!$1z'Lffp!%w?&Up!%fk%2^OE!z%$!$#A~!$#AY!$1d&JO1Q9AO2e!#Jq0!#IU$9GQ!#I/19JQ9KQ9LQ9OQ9PQ9QQ9RQ9UQ9VQ9XQ9YQ9[Q9\Q9^Q!#C=$!#C'$9aQ9cQ9dQ9fQ9gQ9iQ9jQ9lQ9mQ9oQ!#>c$!#>QeM!#cb&!%=P&7eO3S:>Q5ZO3!#f2,!%<^&!#f0'7eQ!%;q&Q!%;l%:?!s|&:?!#dG7!#>DD!%6]CQ!#=/D!#<>D!#;JD!#96D!%/aD!#8af!%,iP8H!#7v~!#7v9!#7nV2Q!#7Z,:5Q:6Q:7Q!#6Z'6!#6Z$!#6M'8!$AH$!#ZX,9!$CQ,:@!#6Q~!#6QI:;Q:<Q!#5lM!#5b&!#5v+!#5l~!#5l~!w]$9AO2eS:AQ!%^9,!#z;$!&9e-!$9o%21!#uW&!#vs,!#zy-D!sg/UO2S:B!sV-!#zk/!sQ'!#zn':C!y,&DQ!#zv-:D!#c$&3_!s3,!#zv-!s;&Q!#zk5!t3'!#zn':E!t3&F!s-&G!#Qn$:G!#=z/Q5;Q!sI&Q!#zk5!s}'!#zn':H!su&I!s-&J!#Qw$:J!#zv3!sI&!#zv3!sz'!#zy':K!sr&L!w4/!sm%?Q!s<'!#{%2!sm'!#{+':M!sm&N!sW%:N!#{4-!s<'!sg5!#{7&S:O!sI%!sN'!#W''!#[x&!#W$2!#[u/7^!#Vq-!#[V':P!%X+6!sE'!#Vk/7aO2S:QQ1PQ7a!#V\/!#VY+!#[]&!#VV/7d!wK%7dQ!%Wc8!#[E&!#V>5!#Zw&Q!%Wc6U!s^4!uW+!#Zg&!s5,!w4/!sJ3!s_-!#[0':!$nM$DQ5Ff=Q8yO1S:SQ1OQ!%Vu&!zf%S:TQ!#>WI5`O3!#|_3TQ5W!#>C&!sX'!$i8+!sa+b!sa,TQ5VO3S:U!s[%[Q7h!#W9$:V!}U$!#>w'!#W/=!#V]&f1Q5mO4!#VZ~!#so+!#:a$!%PP&6G!#qx%!#VpcQ!#O#C!#|T-S:WO7S:X!#P[C!#A19!#{lJu!#{l6:O3S:YQ6O!umN!#R4E!#X_'!#R1K!#Y</:Z!#@t`Q!#@5:3!#4-'f5O2f2!#tZ61O2S:[!$J9$!|a'\Q!#uP,Q9!#ur$!#:+'f6!%E[$!sr,!t;$4!#PR%]Q:]!#@?Xf0f4f!#4y&[O1f3f:f9f1f@p+01QO!%>o$G!#=x,!#>P$!#>z-!#>t:!#>h$!#r_I!#9?6!$BK&!#8S,3`O3e!$9~+p+02EO6!#Mj~!#Mj]!x;$!$X82iQ10!xp%^!#42C!{8?!$k=%!|c'S:_!{pI8I!s^0!{gC!u:$C!$US%!#{g&S:`Q!%4d+Df!#=E&a!wk%7w!sN&!z@/f0!#F5+p+02]O2S:!#x~$!#Te~!#Te\DQ9A!$Ww$:c!uD$e!x;5!#9K$!x6,!#N-A7vQ7x!#4f&!w=:!$<&%!tG%df!$a6$GS:e!wP$!$Vh&8c!#B9%f!%8>/:f!s_&gO2O2p+02D!$aA3!#zc-u!#>7%h!#zc1:hO1S:i!#zc$:j!#zcB:hQ:i!#zc%:iO!#zc/JO4S:kQ:j!#zc&w!tB&lO1S:mQ!#zc':!#\>%n!#z`8!#xs':oQ!#z`-Q!#yt&:Q!#5M-S:p!#zX+!#D&+qQ!#zX-R!#zX09WO2S:r!sm1s!#zF+!#xP':t!#zF2TO!#zF6!#x3':uO2!t,$!#q}':v!#zI+!sM,w!#zI8!#x:':xO2S:yQ1PQ:x!#Eg/S:z!#zI+!sV,{!#Em/9]!#u3%]!#u30:|!#z7+!#x^':}!#z75!#DZ+~!#u3-;0!#z7+!sI+;1!#z75!#y5';2!s8,!sn,3!t9,!sP,4!sh0!#xh';5Q!#J2-!#x2';6!#J52[O!#z76!#wm';7O2Q9h!wd-;8!#J8+!sM,9!#z$8!#wt';:O2S;;Q1PQ;!&$50S;<!#JP+!sV,=!wd1n!wd&n!wd1;>!#JV+!#x@';?!#JY5!#xF';@!wd0A!#J_+!sI,B!#Jb5_!sD+C!s8,!sn,D!t9,!sP,E!sh0`!s>+FQ1!#bF8Q!#Ao+!$lu8!s+/!%3#%3!#<#%3O2!%uT$!#IE-!s2'!#<>B!$kQ,!#<`:!#wGU6A!$DE1!#IKY!#`;E!%lbC5O6!#G8,8K!#FaW!$<s08OQ8]!#oq'Q1OQ98f5!#oP'1Df3!$id$4!#9~$4!s9&!$i\%!#6K-!s++!#Eg6Df0Q1PfOQ27O2fO!$li'eO1fIfKfNO!$8w$!$lm~!$lmg!{7$!$lm8!sA$!$lm+i2g2H!&A9$g!s+$7!$Zb'g02BKS;GQ57Q;GQ:cQ1E!%yW%!#BB$57Q9A!#>B$;HO2!sE,S;IQ!#>h'26Q:fO1S;JQ1DQ8df5O2S;K!tg$Q;KQ1DQ;Jf0!wq'0128!$\5+;HQ8iO2S;L!sw+f0Q!sd0!#?\$!tu,g!tu6:f!tu&M!tu1N!tD6!$]8-1DQ;M!tP&OQ!$]:-DQ;OQ!sf8!#JV+!sm/57Q8!#\y%;P!sx&!+2G$!sB%!#]f&iO2!v?%R!uY&R!t:$Q!uZ08N!uZ3;P!uO/!td1h!tW$A!td/!$ky&HQ8L!$kjAHO!$kjCD!$kj2S;SO1!$F&$!$mY18f5!v?,p!#MP%!t]+GQ:B!t]BG!t]EC!$mI56!tZ1!v30K!v32IQ8L!tH6I!tHEE!%Ws1;T!uo-!#<i&K!uo%F!uo/HQ:CQ;S!tg2L!tg2!|O%L!%Z0>F!%Z04S;UO!%]@9!sT2S;V!t|+=!t|&L!$o%%!t|/IQ1DQ:E!tV?E!%^m7;T!uX2M!uX2L!uXEG!u&3!&hY%!uX9!sT4X!uX+!#?t&M!uX%H!uX/K!uX$HQ!vY$;V!u+2N!u+2M!yG3!u%2H!tS1!tx9H!zt4!tw'E!tw&N!$lp%!tw/LQ:K!tI&;WQ;X!{C4O!tz&!#N,'LQ1!%nT&!t-&L!t-&O!$oQ%O6!sU,:M!sU,!s~0P!s~&!$m|3O!'ol%8!',#$;!$u5?!sS':a!x3$!$nV1!tm$p+01!%5^&P!tp%KO6!sr6!+Gm&:O!sr0!sP>!#[''QO!#V<$!u$%Z!'sz2!un/Q!vn+!$qX$OQ;!$x4%P!s0$!vt'p+01L!t,,!wr$!vw%!s^%NQ;Z!s=%O!s0$!v}2R!yy2P!#7O+!#4<$P!#4<-!yA'p+01N!tC&R!t+%M!yD/O!ui,R!ui&!s{0O!s{1!t`0S!t`%2<!sr&R!ya&!tI-T!t&&S!tI%NO6!sU,Q!tI,S!tI+Z!t22T!t2&9!s[&S!t25V!sk&T!v[&O6!sU,R!t2,T!t2<U!u>2T!#x&%0O2S;[Q2>!t</[!su&U!xQ&!uH/S!t<,UO!+$e-!t</V!uH2UQ!t24!#VC&V!t2%Q!uH/T!t2,V!t2<W!uH2V!#AK%}O2S;\!t<2e!su&W!t<%R!uH/U!t<,!+Dq&!t<5X!uH2WQ!t24j!sk&X!t2%S!uH/V!t2,X!t2<Y!uH2X!uH&bO2S;]Q2;!t</o!su&!}=&T!uH/W!t<,!+B}0!t</Z!uH2YQ!t232!$%/&!}i&U!uH/X!t2,Z!t2<[O!~-1Z!#BW/1yfUO!#Ac6S!t#&[!tF%V!~'/Y!tF,[O!~'0!sx%TO!#A%<\!t]&!%2{3\!#dy$2!+xg2!v%,F!tB&\!ta%WO6!sm6[!tj,]O!su6!t[0]!t[;]!#fV%}!t[<K!t3,p!yh$6!uJ:!sN&!+B9'!t[<^!t[;^!t[&bO2!,5F/!t[,P!t3,p!z/$6!uJ:!sN&_O!su6!t[0_!t[&!#Jf&8P!#e@+!%?X$Q1Vp+02a!,]t$S;^!#R>,!#</+2W!tA,p!zf$6!s{,!t^+`O!#PC%!#fL-!sA-!,`U+!s9$!,`X5!u2/`!u21f!%xc,:a!sn-b!sn5!u-,Y!tN,p!{N$!u-/!s@$aO1!t~6a!{w&!t6$!v31!ts0!sN$0Q:`!tA,[!si,p!{M$6!vC0a!v$&!$k'$!$1n1bO!%$t-!#O7$!$1k6c!sN/S;_Q!$1h-;_!s=$!$+f$!s3+!$+\-!s;&!$1h>d!t01!%--%;a!vH$Q;!#p3$!$+w-!sI&!$1e>e!sz1b!s-&cO2Q1CQ;c!$,=3!sI&!$1b;f!sw1d!sT%!$,I0!s<'!$1_:g!sj1e!sT%;e!$,N-!s<'!sd5h!ww5!#fM%!sH'i!sH0!x<0!sF$j!sF&S;f!x41!#Vp$!x4&!s3'!x40!s;%!x47!t$$k!t$+g!uS&h!x+&!&::$!x+0!sI%!x+7!sr$l!sr+!&:-$S;j!w|&j!w|5i!w82!w|&!so$m!so+k!wt8k!wt9!sb$n!sb+l!wl&l!wl0l!wl3!s\$o!wG0!wd%;G!x4'!sL&30!sL0!#xK$!#Xp0!x%+!sc51!sc>S;m!xF1m!xF/m!xF7m!xF8!tE52!tE@n!wo&o!xc&o!t9&!xc-!sI%!xc3!t753!t7@!%:5$S;q!y$&q!y$5p!xD2!#\t$!t424!t4@!%:D%!yE2r!t#2!u585!t#@!%;X$Q;s!yb0!s<&!sy;6!yED!#r4,3!&pH+!#r1/38O!#r153!&p9&!$=O,!s:-!y@/!sB1!#r773!&pH&S;t!xw&tQ1!$=[6!sP+!$m373!&p{&S;u!xV&u!$=m8!sP+!#r:43!&qS'!$=m5!sC,!#r133!&q,'!s5+!ws/!sJ3!s_-=!s;-!#q}$:SQ:TfE!$=p$;v!vP+f!&qi$f@!{4&wO2S;xfM!sO&y!sO,!&1<$f!$EI$O2S;z!$$'/!&%,E!s%%!%=37qO2S;{!$V26!%;p:TO3!%;d,!%<Y1!$?s4!t5%rO2S;|!$?C+!%>D-!$?~'!ti'8~!tr1sO2S;}!sX-!t117g!s~+!%=X-!u$,VO3S;!%>_/!$XW%Q!%=lB!#vN04!#vN%:O2S<0!&m#,7mf6!&&8-f!sl2kf5!sa&;O2S<1O4!$q='7lf;!&&s0!$A[~10!&jX,5O1S<2O2S<3!$An5!sN+48O1S<!%4x$86!$A~d7}!#xiC!%?Tg!$AxIg02BhS<5Q1!%hn1!s+$<3!%ht$<6!%ht$<7Q7xO3!%9%,!#7|$<8O3!$Bg6GO3Q6A!vSe9y!$D5Ay!vS~!vS5Q<6!ud74O3Q7y!%B8~!%B8'!$sS'!#}l:>O6S<9!v#~!v#&7!v#,92Q9|!$H@N!$%o889!$%E~!%A~+!}<A:Q7vQ!%E^k6!$J$0<:!su+!%qV`~O3S<;!%CZ34!s@$!$Lv$<<!ugH<<!%sY+<;!s/'!~u%GQ6OO3Q<8!#oM$!v0&!$f;4!$f=q\i2h5__x1!#V_$hi2i!s5$!&kE$!%a;$!$fa&!#>CI!$MI'!%B}&1Zf;O2f6!$MI/f<Q1Pf:!#?W%!$M;+!#En$:@!#EW2!$MH'7O2S<=f<!$N?6;O2S<>Q1Pf;!t#41Df;!#F^$1DQ<=f=!sg7<O2fA!s\1Q1Df=!#N+-!sd$>!$Nr3:!$Nr$<?!$0b/!t\+!%EQ%!sQ$!%_4$!#\Y'!&'`$S<!,]S$Df<!vM$=O2S<A!#F^$<A!tE$!sG$;Gf>!&n8$!$$h21!$P6:!s+G!&+9Zh!s+$!%g_$!$j,%!$2O$!$bI$!vv&=O2f7f=fDf!#b|%3DO1f6f>fnfEQ8ifLf<f4fCf3fJf2fQfjfmp+02:O!$2u$Gi2j3H1!$Ql$j!$2$,Pi2k3H1!$Gt$ki2l3H1!%Ee$li2m2r!&jk$mi2n2q!s2%ni2o3H1!%FR$oi2p3H1!$40$pi2q3H1!%F\$q!sk'r3H1!&kq$ri2s2r!&mI$si2t2q!s2%ti2u3H1!%zd$ui2v3H1!t:%vi2w3H1!sM%w!tr%!s+$!$4w$!$Ssqi2x3TO!s]%xi2y3NWs!s3$yi2z4NWs!tc%zi2{2P!tb%{i2|2P!s>%|i2}2P!u<%}i2~2P!um%~i302Z!sV$30i312W!s2%1i322Z!sb$32i332W!s2%3i342Z!sn$34i352W!s2%5i362Z!sz$36i372W!s2%7i382HC!s2$8i393HSH!s3$9i3:3HSW!s3$:i3;3N3!t1%;i3<3P4!uT$3<i3=3P4b!s3$=i3>4P4b'!s4$>i3?2J!t5%?i3@3J4!s?%@!#cr%!$0?-!}D$;LQ!%JQ,1DQ;LQ;I!|p%eQ8[Q9?O6Q26Q9AO1Q9>!s-$O6Q6wQ6g!$Pg&O1g02CKS<B!s8%Q:AQ:eQ:deO4O6O>O3i3A2NZpB013Af0O1i3B1si3C1nn200113B0102111251113!v;%!#7d$!#em$aQ!%sr4D!%r\5!,bi'<C!&2u$O1S<D!ul&Q<!+EI%!#~L3!sA$!#~l=E!t96!,^o&O1!%si9!#3r,aQ8f!#lw5D!u/11bO2S<E!,|9A!s_7}O2S<F!#o8/S<G!sbH20O2S<H!sb2I!sb;<C!&s>,S<JO2S<K!t7?Y!t7+3O2S<L!,R6/S<M!sb$!sY'C!w''!s\$!,eZ+S<NQ28O4S<OQ!+}c&!sV+!uB%!,ef'<!,wh$S<QQ!,&=&!sQ%!s?+R!sj@!vj$SQ2>O4S<T!sj3!s?'U!sj?!vr%!,li$S<W!sj3!s?'X!sj@!v=$YQ!+}E+!sd&!s9%O2S<ZO2S<[O2S<\O2S<]O2S<^O2S<_O2S<`O2S<aO2S<!v4$cO2S<dO!&+<6EQ!z30!sH8!{]0!w-%e!#uZ0!&sY$!s[-G!s[,I!s[+f!s[$g02DnS<g!t63H!sY,!,]X'<h!t6-f1Q!&oj2!%W\$!sd$!tD2!,ac'<i!#{\,z!&y}0p+02!#A1$OQ1CQ<h!#sQ/<h!$9>3z!&7b$!$:50O2O2Q!&m|2L!u>$!$]O2!$\3$:mQ!$[h1:oQ:pQ:qQ:sQ:tQ:vQ:wQ:zQ:{Q:|Q:}Q;0Q;1Q;3Q!$VG$!$V5$;6Q;8Q;9Q;<Q;=Q;>Q;?Q;AQ;BQ;DQ!$R3$!$Qy<!#FbD!&^D,!&]0D!&\+D!&[8~!&[2+!%hE,62O1S<jO1S<kO1S<lO1S<mO2S<nO3S<oQ!&@pX<o!%mr&;O2S<pO!#O<5!&P%l!s+$!#L/%!s+$!&OqT8=Q!&O9,f4Q!u{%q!&O1/<q!uF$!{3$!&Lq~!&Lq1!'o{%n!#[=$r!%A~/<s!}L$r!%A~$<t!&Lw-e!&Lw'e!%33'e!%Ay7e!&Lw,e!%35'hp!&Lk-1Sp+01Wp+01[p+02`OFS<u!wq$!$TZ~!$TZ_!uG$L!&Lo%8EO2S<v!u}$E!#3|~!#3|_!zQ'!$^q1!&LL~6OQ!~L%w!~L[wQ<pO3S<x!~D5!te:!&\FI!&j1&O7S<y!#31HS<z!vb'!~+'0!~+&{!$ZJ/<{!~+,1!$0N%!s2$Pf2!$0N%S<|!~85S<}!&K9,e!&K9$S<~!tY$!{q~!{qaA!{q/!uy$8r!uY$=0eO2!&9#%!&Jb,!#?8%{i3D2j1pB013D!$3g$n2011000010121127000Q8fQ<GQ<d!#Au8!#HI-!#AuE}O2S=1!$:-0!$>`$!#Au=!s[$!$9l$Q!#ApD!sT$3!t1-!#ApT!si$4!$QE-!'<o1=5p!#As0=3!#As/=3!$T34!#As4S=6!#Av~!#Av~!#Av~!#Av~!#AvM1FQ62O!&&^+=7O2S=8O3S=9!#6LY=9!%^~/!#Ag~!#Agn!up%:!#Ag/=!#fO&!#Ag~12FQ!#?o~!#?o_!#?V~!#?V~!#?V~6OQ!|0%;!|0[;!#{a$=<!|35!#>eK==!uq'!#>e+!{&%>!#>e/=>!{&,!#>M7=?Q!#>;~!#>;_!#=s@|i3E2j2pB013E!#=s'0!#=s7IQ<c!#=s8H!#=sO20O2S=@!#=s30!#=s>!s[%A!#=sI!sT%B!#=s^!si%CQ!#=Y4B!#=Y0BQ!#=5~!#=5~!#=5~!#=5~!#=5R13Q!+ss%!#=:'DO2S=EO3S=F!#40ZF!#=:~!#=:|!up$G!#=:0G!#=:~!#=:~!#=:~!#=:~!#=:~!#=:n!|0$!&{&Z=H!#=:%I!#=:^J!uq'!#=:,!{&$K!#=:0K!#=:BL!#=:~!#=:~}i3F2j3pB013F!#=:AKQ<b!#;e%<Jf2f1O4!s>$MQ<a!#=R8!#su-!#=R;Yp!#=R&3O!-G^0p+01h!#=O5Y!#=O'!sX'!#=L;Y!#=L'3O2S=M!t--!#=LJY!#=L'3O!$kf,24!#o0?=M!#=`0M!#T;224!#o0:g02EHS=NQ1OQ<v!$e;%K!$gF%=O!'7O%]Q3jQ3jQ!+U{%jf0!+wt$2!,'z$!tT$g02EbS=Pf0O!#\k,1DQ!s9%g02G;f0O!%360!vG$Q!t2'sQ3s!t2'!+aM'!t2-!uc$3u!t04!s9%Q3v!t-%S=R!|M$!uC%Lf!'`r'!tA%S=SO2S=T!&-K$g02HTg02J!/Hj,!%:h&Vg02KP!v'%O!+ZR0!&//'!#eo$M!$g~/N!tM%!uH<N!vT,!uE'!~a+!u2%!v=,O!#``$!uA&0O1O1!$6&%2Q26!&ra$O2O2i3G2a'!|j$GO2O2S=UO2S=VO2Q=NQ=QQ=Vg02LgQ=TQ=UQ<gQ3sQ=S!+Y\%UO!+Y\%2L!#kh$U!#[=$WQ8f!+Zg%=W!u4&L!wV3Q=WO1S=X!#4v0XQ3v!s@$!#4{%=OO2S=YfQQ8f!vZ'!t@'!%>w0!tV3!sf$S=ZQ=O!#EW~!#EW~!$UV2!%lk+aQ5X!$Rs'S=[!sP&=[!$R}C9t!'VS35!&Da27kf3Q5j!$R8~!$R8%6G!$KZ,!$Qbh!t>A8Q!&jb/6B!$GLD!$Fl`xO3S=\!#?&/S=]!#?,M\!#IL2<l!#I=&^O2S=_O3S=`!#m=+=a!uGD!&Dsr!&A0+=bQ6F!&D`_!sr-cQ7!$L5d!vd%!va&[O2S=d!#M=<3Q9{!#M@-O1S=eO2O3S=f!tk$4!yO'!taf!$ZK$6O2S=gQ6I!+<I1!t0f80!'T$'=g!s}J!$OLD!#tgH!{g+64!$N==!&5P}!#6ZC!$Mm'4Q1DQ:3f5!$L/34of6!&hR$!#9q&Df!'tn%=h!#PR0hQ=^!#:Q%!&F+-3!&FC$!s7&6D!s7$=!#=6$!$$o$[Q=eO2S=i!'Q@&8@f8O2S=jQ8AQ8B!sa%f8!tT%Pf9Q1Df8f:!#>-&!#Qd5!s+A!#R&T!$&y2<sQ!$&F&!$&29!$%~&!$'<%fJ!$&o+!$&9&fi!$&11OC!xj$!#Ke~!#KeYZ!u[$C!#R|~!#R|~!#R|<!#8y,!~K:!#:HN6OQ=d!~K0!#RAHk!u6'!#RA+!|q%l!#DI0l!|q,!sQ+!$sv%=m!'L^2[!|-2!#Rh,n!$$K$!zO+!'L^~!'L^j!#F['1Z!%^o2!sA,!uj&eO2O4Q=YeO4O4!$pJ$!w1$!#Sa/i3H2P5pB013Hi3I2j!s2%I!$$pAOQ<`!#QJ3Fp+02Ep+02D!|7$Q<NQ!%4V$<!xF/!$HF+!/'7+S=o!#Q;0o!#Q;%28!#P|/MA!tA1!#R[%!#KM$Q!#KM'H!#3y$Q!#KM$pQ!#Tk/!y@%qQ=^f1fM!%x;<!$&40UO!#8@&r!%xJ1=rO1S=s!%xJ$=t!%xJB=rQ=s!%xJ%=sO!%xJ/FO4S=uQ=t!%xJ&m!tB&vO1S=wQ1!%xJ&!s7%xO2S=y!%xM8!+%&'=!+w''!s>'!%wi-7!-hj1S={!%xU+!+%V'=|!sj'!s>'O!&t/6!&t_'=}!s|3~!%xd+!&uq'>0!%xd2!sg$!%xd3!s}'O2Q=}!%s{,>1!%xa+!tI+>2!%xa8!%{U'>3O2S>4Q1PQ>3!s~&!sw'5!%xa+!sV,6!%s{0M!#=5$9M!%s{0>7!%xa+!%|,'>8!%xa5!%{\'>9!%s{->:!%xa+!sI,;!sg,9W!sD&TO!%si+><Q:uQ10Q:x!t3$!%x'&!%z4'>=!%x'2WO!%x'6W!w',:R!w'/>!%x$+!%zH'>?!%x$8!%yy'>!+tC%>!+tC0S>A!%w}+!sS,B!w$1b!w$&b!w$2C!%w}+!%zr'>D!%w}5!%zx'>E!w$0F!%w}+!sI,G!w$-h!sD&[!w$/HQ;7Q10Q;:Q1!&3{I!&3q-!#Hn?OQ69Q=\!#Q='!&2xDf0Q=!'C-$!&2B%!y%$aO1O!$bX$!&2:~!&2:\!#6{'=qO2eQ!#[?%pO1S>I!s:&!#7-/!#5[$=wQ!#551=zQ={Q=|Q=~Q>0Q>1Q>2Q>5Q>6Q>7Q>8Q>:Q>;Q!{|2>=Q>>Q>?Q>AQ>BQ>CQ>DQ>FQ>GQ!xLH!#B2V!xf@!#PT$!#mc+!#XrG=`Q69Q<;!#Xg+!#B5E!u6'CQ=i!#>n$CQ1DQ=mQ=^O!#A[$f!#AX9f0Q3zfjO1!yz,fe!#AZ~!#AZ`!uN%q!uN$S>J!#>20!#>K%!'4<$CQ!sE%>IQ3v!zD$!s?%!z@N50!t-,!#;l'>!$qQ-Q>K!s1+2>O2S>L!#6+,D!#:U3!%vn$!#;}0!#<x+!#;z+N!#<x/!'2m'>4!#<^/>OQ53Q!s{&!%J$0!#:|1PQ!%D`->P!$x-&3_!s3,!%;G+8!s;'!%J$6!#;B1Q!un&!%xk%>R!uX0Q5;Q!sI&!%J$6!#;M1S!sr&T!vr%>T!%>N3!sI&!%J$3!#;x&!so&U!sL%!%>R0!s<'!%J$2!sb$!&8&'>V!sL%>V!sb,7Q!s<'!s\2!&UO'2!%C#,!s@$!#<3&!#A22XO!#=,,;4O2Q;!wA2!sN-!%Ba2;5!w'%;5!#<^/!#@]+!#;w&!'5`8!#;T+!'5`%>W!%BO4!sP0!#@f5!&7^&!%BO2!sC1!&:@4!&7E'>X!s8,!w%/!sM3Y!se0!&7H'>ZQ!#A8-^!w-5!s>$_!w-0EO2Q;C!%Fi5!&6o'!w-1F!w-&F!w-5!s\$`!w-;!sD$a!tz+!+G~%>[!%FW8!sP+!#@l5b!w-:!sC1!&9b4c!tK+\!s8,!w-0!sM2]!se0d!s>+^Q!#;p1;vQ;xfLQ5JO1S>_!&u4K!s%%!%Dl98{O3S>`!%El3_!%E7,aO3S>aO!&]r1!%FR':>!s['`Q5V!sM&!&]Y$S>b!tH&>b!%D9J!%C;&!%Cv,!,1V-f:Q5l!%D/4!s+$<0f:!sP-4!s2-!#q<'kf:!#q7%O!&^l~!&^l;!+=\%0O2S>cO!+H?1!#hUC!t_a!'63$!t_817O2S>dO3S>eQ=g!%E[e{Q:W!%>[~!#kA,7y!#rX$>f!%Aj5!uV&RO2O3!&`>Q!#EJU!%>A$>f!#mnf!'9o%t!sr36QO8S>g!wa]pQ7}!#w0E!#tgO7zQ<9!#t:<!+I|<?O6!#s}c=g!&dk9!srV!'``%!#t&&S>h!suC!'`cD!+Fp,!&ey+!#qS}!$B`$h!s+$!'$1Z!s%%!,+i6:O2S>i!&f7/!sM+8Q1DQ>if7!%@}52!#Ft&!%?|-!&P`$S>j!#GH'f;!&HE$!sf,!#I`$jO2Q!#IU&f6!#I:11!#sI&8O2S>kf@!#ry1<O2fBO!#ry,<O2fC!t\$!u/%<!%@O$>lQ!#ib$<Q6H!#t<&!s7&3c!+FB%>lQ8B!tM/!s+\!$F%Z!%?^$!':2D!,e`%sO1O2S>m!+D}2>m!+D}&!vu&CO2f6f=f!sf-f<!#s~%j!#s~/!&BS&jO1fCf;fBf2fIfKfQfmp!'_7%1Xp+0!,gY$`O!#Pz$Gi3J!,'&%!%:j$J!#Q?,!s2%!%>g$!%=Q$!,65$!+D#$!$H]$v!sJ-!%?3$!#Rk~!#Rk1!t|&!#Rq1!#D-&=q!#Ld+S>neQ>n!&e2g=_!#]OAQ!&e2$!#TA$o!&e2'>pQ>oe!s&$!#[<~!#[<\!#4/,!#`h=!#:;f=b!#9t:3O6!#:S<=c!s];4!#:S2!#=^D!#b^'!#8:G!%Q+3!#4{-0!#tD&!#4{&0!&w:%!#XY&=m!#\Y5!%Kf,!#3$,!,y^%j!#3$$q!#3$3q!#3$$!sS+fdO!%G?$!#]3~!#]3WS>r!uu'qO2S>seQ>s!&mv0!u<%!+vP'>t!#ue/>t!|R&u!#L&$vp+02A!$#o2!&w-~!&w-P=kQ!#|M/c!#|M~!#|MbO!$Fl$!&[X&10Q>!$KQ&I!&1f37e!&ZN,!&WI&>J!%w8257!#6s&S>!%X~1!xc'26Q>tO1S>x!$Jl/>xf!&[e9>wQ8i!sh-!,Ix%!$${&!ta2u!ta6>t!#@v&1!&Y4=!#}5'H!$Ie$!$&p/27O2S>y!u%1yQ1EQ<kO1S>z!sw/!tb%5!,$0-!#_N$iO2S>{Q9>!t8/O!$$w,>{!t8&|!$$s/>|Q!t0'!t{&8X!to$!+B~:f2f!%Mr$>}!%Mr$JQ>}O!%Mr8!sA$!+BcDf3!%M]E!uv&!',s$7Q8W!uo,Q9>Q8W!ue%!u,4H!%N~%!s]&c!vN/~!uA&?0!uA%IQ?0!uA:!sA$!+@lB!t5,^!t5-?!%P4G!wC&[!wC$!t,8!+CeBI!+Ce8!vW%p+01DQ8j!%U+$!sc5!+Cq$j!t0A!sK$>~O1S?2!&RD8!+FG$8e!tC,FQ>~!wg$c!wg%!w^,?2!w<+!v<%!si&_!%sN$NmS?3!tG&Kf!,8W$gQ8!'?k$S?4O1!$Z'%!t5$MQ?1!t5$^!t5$!s`+JQ?1!sa'^!#b@$1!&FL'8b!t9%P4S?!,>U&Lf0g02Q>S?6Q1=g02Q]Q1<Q3`O2S?7!$-D/!/~w&!s}%!&SM/O!xw'a!xw/8!tp$a!tp%!t?'KQ?8Q!t;$Q?7Q?4!&H<,!%Vr-!/|V'?9!#3I$!uY+M!v;+!sS+!/z='?!%$t$S?;!vM1T!tn&?9!tn/<Q9>Q?9!v`1LQ?<!t-&!sT&!v`-26Q?:!t^&!uG'Nf0!uF,!td/PO!&Q:+!vN2Y!t^':!t^/=!t^$:!vN1MQ?=!vN-;!vN:PO!%4v%?>!vN2O!vN5Q!sS+?!vN&@!vN1^!tn'>!tn/A!tn$>!vN1NQ?A!vN'>!vN7?!vN2P!vN;RO!&R@+!vN2c!t^'?!t^/B!t^$?!vN1OQ?B!vN-@!vN:!t;$bO2S?C!vN2Q!vN5S!sS+D!%Lu$?E!vN1h!tn'C!tn/F!tn$C!vN1PQ?F!vN'C!%@E$!vN1D!vN2R!vN;TO!&SF+!vN2m!t^'D!t^/G!t^$D!vN1QQ?G!vN-E!vN2Y!t8&!tc%!$gX'SQ>yQ28!tB-2!#Y<$!'/o-!tI-H!#=A+T!#=A&!sr'RQ1DQ?HQ!0%M+!$;XDVO!$;X-?I!$;X1?IO1S?J!$;X$?K!$;XB?IQ?J!$;X%?JO!$;X/SO4Q?KQ!,D21W!tN1LO!$:%&6wQ?!-k:%!$;[6!#uT'!#|r%!s;'!#|r$;;!#Y:-g02RCS?!00R$!vY$!'-W'?!'SP&!sl$?N!#\,,Q!#zU-!#u1&!|a%!#~Y9\!tb2!s;'!$<P7!',d'?O!sv2!tw&A!tF'21O2S?P!tw0P!tw6!sW$!/s5&!tw7?M!&?z,!tS0!$,Y%!&/o'?Q!t<0Q!t<2!sl2`!sl9!tQ:!ty10O2S?R!t<0R!uR;a!#8V/!t#5!t[+!st-!s;+!s{3!s>$b!sS&!tt>!/pJ&S?S!tt0S!tt;cO!#6|-!t#=b!#5b'T!t#0T!t#;d!#4U'!zB63!wU,c!zj/!$,H5!#y5'?UQ1!$,H,?!$&Z$!$,H$!s3+!#|}-!s;&!$,H;e!t$+!$&i$S?WO2Q1PQ?W!u'0Q5;Q!sI&!$,H;f!sr+X!sr&Y!vB%?Y!#}?3!sI&!$,H8g!so+!+?H$!#}C1!s<'!$,H7h!sb+[!sL%?[!#}=-!s<'!s\2i!wG01!&PJ1!sI$j!|A>!&PB6!s[$k!}d;\!x61\!x6/\!x67\!x68!t=2l!t=;]!wW&^!xK&^!xK5]!xK8!t/2m!t/;!&\W$S?`!x`&`!x`5_!x`5!t+2n!t+;a!xu8a!xu5!sw2o!sw;!&\^%?b!y20b!y2/!sq1!&V6$!xm;1!~,+Ap!&U}&b!~,8!sF$2!sF&S?c!xu1c!xu/c!xu7c!xu8!t$+3!t$+!&^L$S?!+>-%?e!x`5d!x`8!sr+4!sr+!'5&%?g!xK&g!xK5f!xK5!so+5!so+h!x68h!x65!sb+6!sb+!&\[%?i!wy0i!wy/!s\+7!wG0!wd28O!#8<,!wd69!sF&S?j!wd1j!wd/j!wd7j!wdA:!t$+!&^<$S?l!wd&l!wd5k!wdA!1%h'?!&\4$S?!'Gw%?n!wd5m!wd><!so+o!wd8o!wd>=!sb+!&[?%?p!wd0p!wd8>!wG01!$=5+3?!#G`'!w\+!s>$@O1!wQ0!s<,!wX,!s:3!w_/!sB1!wf4!sD$A!sD&S?q!w[&q!w[4!sP1!wb4!sD$B!sn+r!wW&r!$=e8!sP+!w^1!sA$C!sA'!$=e5!sC,!wZ0!sA$D!#B%'!s5'!wV/!sJ3!s_-E!s;-!|;/F!#CG-!|;6!&,3'?s!|;1s!wa-!s3+!|;0s!wS9!t$'!%M}'?!#eO$S?u!w^&u!w^4!sI&!|;<!%N<'?v!sr&w!wb&w!|;5v!w[6!so'!%Ml'?x!wf7!s<'!|;8!%O;'?y!sL%?y!|;0y!w\0!s\'L!wG0!wd2!,$U&!wd;!0]F'?z!wd1z!wd/z!wd7z!wdAO!t$+{!vp&|!wd&|!wd5{!wdAP!sr+}!sr&~!wd&~!wd5}!wd>!0XM'@0!wd7!s<'!wd8R!sb+!{o&@!|I0@1!wd8S!wG0!#4y-!'{:+!$K0/3UO!$e<53!$LV&!#4y-!s:,!#4y4!'{`+!$eE53!$b^'@!#n$$Q@!#c?%!#4y3!$M@'!$K`63!$bQ'@3!wW%@3!#4y9!$Mn+!$K`23!$MI'!#4y6X!s^4!tK+!$MK'!s5+!#4y4!sJ,!s_-!#Vf+!&k`,[!wU5!s>$\O!&k`6\!wU1!s:2!wU0!sB0!&k`8!$M;'@!'V4$Q@4!wU5!sP0!&k`8!#V~'@5!wU&5Q!&k`8^!wU8!sA$_!wU:!sC1!&k`4!#V0'!s5+!wU0!sJ2!s_-a!wU/!$K~2Q;yQ;zfUQ!,&k&!vY$fP!vF$f!$XQ&f]!sF2X!sF%X!sF'e!sF2!,6T$f!,'u&fm!sF2!&{f$f!&{e&fu!sF2p!sF%!,0k&p+01C!,&c,!$MwN!s%5!&kw@vO2!&kt+!s9%tO2!$Ms&}Q!$N0+!&k|:w!sU,!$NJ&!$O0'!&kb+_!t4,`Q!&kk7S@6!&nz9u!t0+!u4+;}!sv+;|!tM38}!&nw4S@7!t+&!s/,6!$Os-!$OwG<0!,p%-f4!%AK1@!&ll%=O2O4!$OU-!s+/!sH$?O2f@!sp-!s2/5!&my>!tU%1!+_z-!sc03!tA<@!tA29!s>&<O2O4f6!uA:>!uA%!$Q^~!$Q^%86!$Q^<1!zd$!,'SO!t\b>d!$Q[<3Q40O!ta%!&i|~!&i|,!tG&SO2S@8!$<v&!s^@@8!&m?~!&m?4!vN57tQ>cO3Q@8!vAe!$;F9BO6!v\B!vV$<jO2S@9!&pH~!&pH5!&sp3>d!$Uv$@:Q=_!&h5%!vS,:YQ@9!yc~!yc4FQ<!#]4$@!$sl&!w,;C!'o_/!vMy@:!&pn/@;O!%O;~!%O;&!%Fa+!uq:D!uqG!%OS]!y/%c!&o,$93O3S@<!%JS0!slA4!%<9+@<!%Kj%>z!#zB$!{NJ!%O@s>d!vsBE!$Fl>!t/AE!t/HF!$ZkH9w!{;D!x1E<3!%NF'!,zI'!s}f=g!%NF'<3!s}g80!$]38!wMW!&w0%!zbU!&vo2:!&voK!$]9~!$]9%ii3K5__x1!&'b$Ki3L!s5$!%m]$Li3M!s5$4!s5$Mi3N!s5$!%A:$Ni3O!s5$6!s5$O!sw$!$^25i3P4__p!s[%P!#IRb!$^-'5!#Pc'f@O2S@=!&x7/!sM+;Q1DQ@=f:!sC-!#KK'?!#KK$!$1m$!$^],!1\P$!$^R$>!&wA$!sc-fDQ;w!&y241Df?!#NE$!#n~1!sq+9!$^I$!tV5AO2fG!$`,1A!#O9%!sc'8!$^u%!sc14o!to$JO!/Fp,1DfCf:O2!$E9$@>!,|n,DQ@>!$E9+!$R8-CO2fMO!$R8,CO2f!%k1%!v1$CQ3`O3S@?!t4%fC!$`5$@O2!s7+3cO2fDO2Q@?!t\+f?!we%@f!&yJ$!1TB$@!&yI&B!wJ%!&yIo!s+A!$a/`ipB113K!s+$L!s+$M!s+$N!s+$OpB!$aS8!sD$P!$UW03mO1Q3zp!-_r$O2S@A!$UZ2@A!$a\+Pf!'G-&!yI$lO2f<fCfWflfsfX!sy,fB!$al$!t,%!$al'!#XN&mO1!$a^$WQ8iftfAfHf6f]f3frf2fyp!,B6&Up!-c`%2Op+02[p+02_p+02cO!$QD$Gi3Q!$b/%8pB213Q!$QU,!$b/-qi3R3H2!&wc$Ri3S3H26!s3$Si3T3H3!s@%Ti3U3H3!s@%Ui3V3H4!s@%Vi3W2r7!s2$Wi3X2q!s2%Xi3Y3H4!&ve$Yi3Z3H4!&xA$Zi3[3H4!$co$[!sk'\3H40!s3$\i3]2r!t9%]i3^2q!s2%^i3_3H39!s3$_i3`3H3!uS%`i3a3H3!tG%a!tr'b3H35!s3$bi3c2r!s2%ci3d2q!s2%di3e3H3!tr%ei3f3H3!tr%fi3g3H!&yO%g!s+$Ti3h3H3!tr%hi3i2r!s_%ii3j2q!s2%ji3k3H2!tr%ki3l3H2!tr%li3m3H2!tr%m!s+$Si3n3H2!tZ%ni3o2r!tL%oi3p2q!s2%pi3q3H2!t,%qi3r3H2!s@%ri3s3H2!tr%!&{<$Ri3t3H2!tr%!$gL$!t9$2n!s+$!'%Z$o!s+$!-w0$!'$_%!s+$!$h&~!$h&]i3u!{0&!um%ui3v!s7&!v3%vi3w!s7&!vi%wi3x!s7&!yP%xi3y!s7&!wF%y!s+$!tk%!$Z,/i3z2P!s[%z!s+$!vi%!{Q%!'$X%!s+$!tI%!t>%!sV%!t$%!xh%:i3{2S!sJ%{!t$$9Q26Q=qO1S@BQ9>!s1$!&~`'!%>7%O1S@CQ<B!s6%Q>rQ>pO4!$W@'@B!$W5/@BQ@C!#79$eO!#?;$!%Xk%p+01dO;Q8fQ<QQ<_g02S4S@D!%X?A26Q<PO1S@E!$Db/!&x_$2S@F!&&[$!%X],26Q<EO1S@Gf0O2S@H!$aj'@GQ6wg02T^S@I!sr$!sx/E!sx&JO3O2!#9P&Q4hQ6fQ!sU6e!sU&KO3O2Q6f!tL-fO1S@L!$[W/@L!-`o&!#:M%013Cf0Q@Kg02U>S@M!t%&!sv$6!ss-eO1S@N!w'1NQ6wQ@K!ts+!,O42!%Zg$Q<fQ2;f2!$ET9=v!$E:-=x!$E2$@O!%YdCvQ=x!%Yd&xO!$E2/GO4S@PQ@O!$E52KO1Q<mO!$IQ$S@QO1S@R!#:6$!uB$Q!#:m$S!,+v~!,+vSQ!#D}7!,Cr9!s+0k!#d/2!s2+!,D>,7!#cH2mO4S@T!%4W~1!,Cy'!uA$>eQ64O3S@U!#VD'S@V!#RiC>!#S3p9}Q!/:]>9~Q!/7j$S@W!tGC!,?X~!,?X+!,?'V5~!&o/$@X!w1+!#Nmu!#Mb/S@Y!{1B!,>`,!/29,@ZQ6[Q!/1Q$6^f3O2S@[Q6`Q!/1%'7f6O3S@\Q1Cf7Q1Df8!~;$!#HUQ!#G}N!#GG/S@]!,,R'!&yJ,cO!,<;PI!,,I9AS@!#<g$!$qN~!$qNEi3|5cst!/0p$3|!s;$!%TP4!uG$IO1Q<f!%Sx3!#71$@RQ!#6W~!#6Wk!/O|+Q!#5\~!#fb$~Q5yQ!#5N/_!#5Nd!#4OD!,;F~!,;FZ<w!#4A~!#4A1`!#4ABY!#4'%6_!#3y%!/=p&Q1Df7!#3n~!#3n5a!#3nQ!#3d&!#3x+!#3n@!+sC~!+sCO!#3e:3`!#3^Z5!$:P+2P!#D+%S@c!#W7,Q@c!$YY-!$7$,2R!sW+!$L`%@e!xc1!$`{+!%_^'@f!y>'!s>'!$`~$9T!s_/S@gQ53Q!s~&!$<L42S!tI+hQ!$<L-@!$,n&Q3_!s3'S@i!$3?0!s>&!$<O:2T!t'+!$Js$S@!+[Z%@k!$-T&!sr&;Q!sI&!$<O:2U!sr+!$K-$S@m!#[I%m!$3G3!sI&!$<O72V!so+!+#[%@o!$<R2n!se2!tV/W!se+!+#1%@qQ@!$JP/@!$JP72X!#J2'!$<U1!%t:+@r!%`b2ZO!%zn6!$8l&O2Q>!+tQ-@s!%`t+!%_x'@t!%zn8!$h['@!$Ej%@u!$7x/S@v!%a4+!sS,w!$7~/>X!wK%>X!wK0S@x!%a$+!%_^'@y!%a'5!$9O+z!wM-S@{!%a1+!sI,|!sg,?O!sD&^!%vi,@}!t#,!$9`+~Q!$<I,!+on+A0!wL'Bp!+on-A1!%a$2aO!%{76a!wL-[!wL-A2!%a:+!%`>'A3!%{78!%_U&SA!$<F%A!$<F0SA5!%aR+!sS,!&#90>\!wL&\!wL1A7!%aF+!%_|'A8!%aI5!$es'A!&#9/A:!%aO+!sI,;!%aR5!$eZ'A<!s8,!sn,=!t9,!sP,>!sh0!$eP'A?Q1!$<U6!%aN0Q1!s%>!$:=9;{!$8/'!%aE/!s/%U!+#4'!%aB/!$8X&!%aB+bQ!,?~$!%aB+A@!tB&!s/9!$8_0SAA!%a[Dmf9!#SYB!sO%l!sO0!+#09!,q0/!sV-O4O4SAB!%ac~!%ac@13Q<!#\l$!/&~2AC!#QNC!,@m~Q10Q@X!$4,6d!%_R%SAD!$,cK!s=;!#F+D!#SG'!t1+!%^\F!&x+D!/#|D!%[cq!uyX!,o5$!&RJ3!%\W0SAEO!#~E|!#IG0A!-z,Q3Q!-yt,AGQ!,C|-<q!#BP'f:!/bQ%AH!#z]+!#Ee$q!%[a-5!#8%+I!sM'OQ>kf=!#zK1;!,nJ$!#zK+;!#z$$O2Q!&O6+!tp$:f;O3Q<?!su%!s+ASAJ!sG>!#y-Z!#KK0AK!%O+1!0A-%uO1O2SAL!'S:/AMQ1CQAL!'S:$ANQ4tf6f!s`0e!s0+!%Z~3lO!#L$&l!%[0%!%[-$Rfop+01Zp+01^p+01bp+02gOFSA!#KR$GpB!%Z~~!%Z~|!#Lf8!#=`&<!$og%3`O3!#YQ~!#YQd!|u$!%YOS!,GWJ<xQ!,GWNSAPQ10Q!,GH,f!#ll,!,G=3SAQQ:!#Rh~!#Rhg1D!#p^$O2SAR!,G3l<p!$<T'!%a#?2;O2!%`|'AS!x^$OQ1CQ<i!'i+0i!'UP'p!,Fz?9F!#r]-9H!#r]$AT!-BLCFQ9H!-BL&H!#r]0IO4SAUQAT!#r]2M!#r]/AVO!%8l,AVO1O2!&ZL~!&ZLK<zQ<}f0fK!u,&eO1fJO3SA!yB%!z\~!z\a!$5O$!#vg&!#xz+8p!#H[$XeO!%Z0/f0O>!sb$!#}2$!#}8,`!#}8%RQ<^g02U`SAY!#}8A@EQ6wQ@F!%O3$!#|w&!#|e2Q@J!#zM;!&V1%<eQ2;!zn3!&T&-!ye+J!ye1ZO1SA[!yh-Z!#;R$\Q7<!-Jk$A]!sD&9CO2SA^!%?r8!&>u'A_!sU&!s>+!#\9$7X!#>;0`Q>NQ>!-HU,!&>{'Aa!#W_2QO!#W_6!#]T&O2Q>!%vb,SAb!#W_+!#]x'Ac!#S9%9NQ1PQ9M!#Rw1d!#WE+!&>2'Ae!&O00S!#Rw$9S!#Rw1f!#WE+!&=z'Ag!#R6+:u!#Re/h!#W3+!&=`'Ai!sU-x!sD&U!#RS-jQ9ZQ10Q9]!}6$!#Vg&!$nP'Ak!#Vg2XO!#Vg6X!vT-@!vT/l!#Vg+!&R&'Am!#Vg/!&R&$PQ9b!v\2n!#VU+!#\n'Ao!v\1e!v\&e!v\2p!#VU+!#\U'Aq!v,,;7!v\0r!#VC+!#\6'As!sU-:!sD&!&<e,SAtQ9k!v\$n!#4l8@YQ@]!#DZ1b!#DZ$k!{w%u!#DZ0vQ1CQAu!#DZ%w!#iZ-b!#DX'b!#vJ7bO!#vJ&b!#iZ%ep+01Pp+01Tp!%x]%2]OASAxpB!#=p~!#=pe!u>$HO1Q<e!&K;9A[QA\QA]Q!#3A1A_Q!~c+AaQAbQAcQAdQAeQAfQAgQAhQAiQ!{_2AkQAlQAmQAnQAoQApQAqQArQAsQ!xSE`Q@af0QAvQ!wxL!wn'!x&,!wxAy!v:$!#nT~!#nTe!wqY!#nT-O!#i/&A!%%M%!t$%Az!#nT:Q!sW+{!#kt/!s+%!#Ie%53Q!sE&!#ms+@dQ!#ma/!#n;$O2Q@e!#mV1d!#mV4@i!#h\%i!#m94h!#m94!#mh$CQ@k!#lt4j!#lt4!#m0&!#l_1l!#l_4!#ls&@n!sP+@o!uT$q!#7t&!zG$!#6w+|!#;J2Y!#;J7!#6l+}O2Q;!&~',SA~!#;M+!sM+B0!#7w/!&M7$PQ>!/j}1B1!#;U+!#7;'B!$|t0!#lX$CQ@!+iD0SB3!#;U+!#7H'B4!#7H+>Y!#7w-B5!#;U+!#lK'B6!sU-Z!sD&!-W,-B7Q@zQ!#l$%!#;U,!#kV'B8!#;U2`!#;U7!#ko'B9O2Q;F!v_-B:!#;X+!sM,;!v_1[!v_&[!v_2!,`?,!#k}'B!,`?0!#kk$CQA4!v_2!,`?,!#kk'B!,`?,>]!v_0@!#;X+!#k^'BA!sU-^!sD&d!v_/BQA9Q10QA<!#6'2!#j?,QAFQ!#Y:3k!#;^$tO1O2SBC!#;^/BDQ1CQBC!#;^$BE!#Y:0k!#6f'k!#Y:7k!#6f'k!#Y:1n!#~:&!1%'$ap+02fOFSB!/S?,!#Y:~!#Y:~!#Y:=e!#Y:;!#<J~!#<JVAPQAQf0!#;m+p!~-$2SB!#;R$!#WD~!#WDee!#YU+eQ!#Uy/!,ux,ARO!#Uq%C!&-k8!#N%1L!#N%/BHO!#Th,B!1\u$7<!,v'$BI!sA&:iO2SBJ!#M{8!#M9'BKQ!#M{-!-oi1:!2lq1SBLQ@fQ!$'D$!}@%!#LR'BM!#9_2S!#5~->9O2Q9S!#5l-N!#9M+!#L\'BO!#5l%:rQ1PQ9!#9E2P!#9E+!#La'BQ!#5d/:x!#5d$:x!#5d1R!#9E+!&cC'BS!#55+9_!#5d/T!#9E+!%=L'BU!sU-!$-c&W!#5d-VQ:~Q10Q;!%;'/!#;~,W!#9E2!$&'/>EO2Q9!#?w,SBX!#93+!#<0+Y!#Me0!,2t%9h!vM2Z!#93+!#<0+[!vM0;:!vM%;:!vM2!0$Y,!#<=+!0$Y,9p!vM0^!#93+!$%P'B_!sU-q!sD&!$%P-B`Q;!sD$;CQ!#[SGd!#[S%Ba!},$!#[S~!#[SjJ!#[S/mO2O2SBb!#[S7!#[M0\!#[M%TQ<]Q!$YZGSO1SBc!$X10!&m9%Bd!$YZ7FO1SBef0O2SBf!#[s'BeQ6w!$X~6!-Ii%Bg!$YUG=!%Su%Bh!$YU3=2O1SBi!$YU/Bi!$YU8BhQ!$YP'!sq$!$YP,=1O1SBj!$YP/BjQ6wQBhO!$YPA=2Q2>!$YP2!$XG;=7!$5;%SBkO1SBl!#7%,!#U0$Bm!$XG~!$XGt!$HnD!$VEf!$UF~!$UF~!$UF%=8O3SBn!$H'~!$H'0Bo!x0B!$U0'!$T~'!$Tr/=7O!#Rr1!s+D!$H&\BpQ!$Sm~!$SmLp!$SdG=2!$G+9BlQ!}t~!}tm!$SdO!$Rk~!$Rk~!$Rkd=;!}f~!}f3q!$Rka!}g~!}g6rQ!$Qf~!$Qfk!}`H!#a~-M!#=9%SB!%%e-QBs!#a~:O!#=j-!#a{1!~a/BKQ!#Ld/!$R<-!t?%t!#bG11!$Q<-!sI%u!#bY/B!%jE&Q3_!s3'SBv!#bd0!s>&!$Q<?!t'%!/_P$SBx!#I{$Bx!uI0Q5;Q!sI&!$Q<?!sr%!%i`$SBz!v`%Bz!#cF3!sI&!$Q<<!so%!%hJ%B|!#c[1!s?&!$Q<<!se%!%h=%B~QB}!se,7Q!s?&Q!$Q<5!x;+Q10Q@rQ@sQ@tQ@vQ@wQ@xQ@yQ@{Q@|Q@}Q!$MR$!$M@$A1QA2QA3QA5QA6QA7QA8QA:QA;QA=Q!$ID$!$I29fK!''a$C0!$I9J!$GJ,!$EvD!$DZ~!$DZIBnQ5yQ!$DA~!$DA'!#BB'!t1+!$DA/!$AD~!$AD1C1!x:I!$A-0=:Q!$@u3=:O2Q!$@b'!$?M~!$?M%C2f0QAMQ!$>rhN!$>r<!w9$!#99:!#d[~!#d[~!#d[%=!#3M%!$>o;!#D\~!#D\O!zH$!$>o{=<!$>oPC3Q!$>o3!#7;,!$>o2C4!$>o~!$>ol!x}&SC5!-^|mt!$>oB8q!$>g'C!,uG,=4!'fN04!#>&%!$>g9!$=^-!#AO%SC7O!#ge,C7!$=O~!$=OO==Q=?Q!$==~!$==e!$<uMX!#`N%UQ<\Q!$<pCBcQ6wQBd!$<p0!#_{3Bg!$<pB=1Q2>!$<pK!#]m+C8O1SC9!y1-8O1O2SC:!#rv~!#rvKBoQBpQ!$47~!$47r=1!$/D9C9Q!vs~!vsPqQBrQ!$32~!$32k!vlH!#Ox-L!#Jk&C!,R{$!sn&C;!#Ox:N!#OxI!#=}-!#Ox-Q!#KK/!#Ou'Bt!#Oc0!&yc'3_!s3,!#O`/!#P_&!#O`,Bv!#OC%v!tl0Q5;!#P7+!#OC,!#Or$CQBx!#N~4!00g257!#O:'!#Ni1!#OP23_!#N}'B{!sP+B|!u\$!#Mi$|QA~QB0QB1QB2QB3QB4QB5QB6Q!$071B8QB:QB;QB<QB=QB>QB?QB@QBAQ!$,$CC0Q4yQC1QC2f0QBDQ!$+MhN!$+M<!zH$!#Fm~!#Fm~!#FmB!&Ef,!#4]~!#4]eC3QC4Q!$+7~!$+7k!vt'!#Da$!#CI/!-;c,C5O!$+7F!#4p%SC<!#CA/<O1O2QBIQ!$'m1!#]I-BMQBNQBOQBPQBQQBRQBSQBTQBUQ!$$:1BWQBXQBYQBZQB[QB\QB]QB^QB_Q!#}=C!#CA$!#}'~!#}'e!#|cGT!#C;%WQ<[!#|cHVO1SC!#{n1!&eH%C>!#|c7HO1SC?f0O2SC@!#Cf'C?!#|c9!/FW%CA!#|cH!-%4%CB!#|c4AO1SCC!#|c/CC!#|c8CB!#|c+!sq$!#|c-@O1SCD!#|c/CD!zQ$B!#|cCA!#|c;!#3h$!$4i5=D!#Ez'EO1SCF!{j-E!#Ez$G!#|c~!#|c~!#|c~!#|c~!#|c~!+lH$CH!#q{~!#q{0CI!#|caDO!#qz~!#qz0CJ!#|c~!#|ctA!#r%9!~N%CFQ!}t~!}tg!#|c~!#|c~!#|c~!#|c6!}f~!}f4K!#|cb!}g~!}g5L!#|c~!#|cm!}`Y!%OK2=DO2SC!+/J%!#S{%M!%OK>!sW%!'1s$SC!'0P2!#|i'!sH&!#|W:!sk$!+0E0C!&Ve&Q3_!s3'SCQ!#Su0!s>&!#|W@!t'$!'/@$SCS!#T:$C!$AQ$!#T:-!sI&!#|W@!sr$!',=$SCU!vB%CU!#TW3!sI&!#|W=!so$!#EA&W!#Tl1!s?&!#|W=!se$!''V%CYQCX!#|W-!s?&Q!#|W6D!#|W~!#|W6!%FcM!#|P~!#|PvCH!#|P~!#|P/!#B/'!t1+!#|P~!#|P?Z!#|PWG!#|P5G!#|P~!#|P6[Q!%;5~!%;5~!%;5H=!/<<$!#{D<!#C=~!#C=O!y<$!#{D|!/[fPSC\Q!#{D4D!#{D<]!#{D~!#{Dm!/B;%C^!#]a6C!#z+0!'ON$O!#z+@!#]F$!#U=1N!#U=0_!#]~/!2j>%!#z;~!#z;DJQ=L!#z;~!#z;~!#z;5P!#]~%XQ<Z!#z;DC=!wO$>!#z;0!#]S3CA!#z;C@!#z;;!'z>$!$Y06!y-,`O1SCa!y1-`!#[E$b!#hg~!#hgFIQCJ!#z;~!#z;t@!+Sa?CaQ!vs~!vsJKQCL!#z;~!#z;m!vlY!%-G2!#Ha$!%uu/Cc!%-G>!sW%d!#KN/!#AB%!#z>'C!%u<2CN!#M;0!#Mm$O2QCO!#M01!#N/&!#M0,CQ!#Lk%Q!tC0Q5;!#M_+!#Lk,!#MB$CQCS!#LN4!#MB&!#LN,!#Lb&!#L91!#Lx23_!#LM'C!+UL+CW!uT$YQ!#z#~!#z#/!%$%$CZQC[Q!$~?~!$~?~!$~?H!#ml%!#xs<!#3=~!#3=Q\QC]!#xs~!#xsm!vt&!#B85A!#xs,^O!#xs@!$Dx$!%St5!#<$,e!#B0/e!#B03!#y&~!#y&9JQ=L!#y&~!#y&~!#y&/LO;Q4qQ6fQ1j!#vo%!'m_'!-Pm41UO2SCfO1SCg!#w`'f0O3SChO4!'oy+DQCg!#wB&4!#w@&!#xE%!xW/F!sz+!2D+$SC!tS$!tP+EQCgQCh!'nS$3!0z`$Q1jfC!'oV-!tu$CiO1!#yB+1jO3SCk!'o^$!tB%Cf!t0$!t,$!tu'F!uW0H!t[&O1SCl!u4+!tH2D!'rX-!tm$6wQ1jO1SCm!,Zp$!u3/lQ!tS$!sW/lQCmO4g02WGp!#F,'!sP%!25-$XmSCnf0!#{e%CkO2SCo!#{{'Co!s+$nf2f0!#{9,1j!#{9+1jO3O6QCnf1Q1jO2Q6pQ1!++|226Q8pO1SCpQ6wf!#}1$1SCq!+$`&CqO!++v:Cq!++vF26Q8r!27=$3!t+%!+&O1f5!tH&!~u174QCnf3!u0%1P!sf&!&k^$Cr!%`k+Cn!w@$Pg02YEf3!sN'!%`f$!tC'!%`j-1O4QCr!,;a%7<!30V$!#3\%f5O!%2g%6gQ8!/}+$SCs!#3~/s!#3~35!0EI/Z!#A-'!s;+!%2n-7!4Xx1!&7g+S!sd2!s;'!sd%:y!s\13!%1y1!%3@2!'HX/9ZO2Q:x!#AQ0!%1}0!%/s0]!w;%9]!%/s/!%3?+!'H$79!'dM%9!'dM4!%2D'!s\&!%Uw'4!#A^1!sO%!'G_4;!1lh,!sV+A}Q10Q>WQ1!%3,,!'G292!'G2/9kO2Q;:!v/2!%1_/!v/1n!v/&n!v/5!%1f/!v/1!/8Z%9!/8Z4!%1~'!u^3E!v/3!sO$!'F94;!/PO&!'F&-B9!v/$[Q!#\Zl6Q!#fLC!$%LA!-x?-SCt!su+!'6{:QQCtO7SCu!#fFD!u^$E!$17$!~x%!/4x,2O2SCw!$2D$!1\{%Cx!|S/!#]]$f0Q6wfMO1fG!+Dw~!+DwR!#=a0i3}3Hi!&R_$}!s9$!&}H%2!-gD&!-gJ%f1O6g02Ygp!#9K0m!xl$!1O5+CmO!,@E$[J!#8c+!1]|,8m!-gb'Cy!#8[$HQCy!#8[9!sA$!+;vB1DQCp!+>@7f4!%r<6OQ!x+'CmO2SCzO2QCxg02[eQCwQCz!sF+10f!+=t$7Q27O1SC{!uQ$\N!sN$wQ5Bp-0QCwO2Q1@!s1%QCwO3eO3Q78Q!#ks%P!sn/!s4$!+;[$]4!yw$f0O2O!-{j$!2JV%f2f2!#9_$f2O2QCmQC{g02]R!%s~&!s%$6wQ6w!t%0!s1,6f!#:G+0O!/XT&7!#:M,O<O6!#:Q$x!#bZ/!#Fv~!#FvD!#3PWCu!~Y+Cu!~8G!+F?$:[QCv!#hH0f0!5H3&!}b~!}bN!#H?-!}U1!}O-0O6!+VC$!&t:%6QC!#F?$<Ze!'Lb&!s$3!1lW%!}~$CO!1AO$3{pB013!#t`$_!,L{10!,L{+!tU$!&uY$?!s+$>!s^$=i3~2_H!s2$~!sd'1!sd-!s/%!u;%!s^$!wX%~!s+$1!t>?013!sL$3;!,{J1!s~30i403AL!s3$40i414IMG!s4%1i422B!x&$42i433VS!||$43i443INF!s3$4!t/?0126i452cf!sR$5!sR7!u%/i465VLOC!s5$46!uX7!t%173FKA!sS$7!sSE83FKR!sS$8!sSE94TOP'!sT$9!sTE:3INB!sS$:!sSE;4FR32!sT$;!sTE<4AB47!sT$<!sTE=3AA!tW%=!sSE>3ALS!sS$>!sSE?3ALO!sS$?!sSE@3A!uX&@!sS?!{?%013:!s+$9!s+$!29%$2!yB21!yB1!s^&!v6$36!sR7!t_/!sL$5!sLH4!t~2!sL93!sLH2!sLH1!sLH0!sLHz!sLHH!sL'1!sL>2~!sLH}!sLH|!sLH{!sLCi4A1PpB014Ai4B3NW!#3^$!$+U$!3SF$!2b,$xi4C2S1!sD$Ci4D3AOK!s3$Di4E2m!~6%Ei4F1m!s1$Fi4G1W!s1$Gi4H1!#52$Ho").
Qed.

  (** the scratch words and their shadow (AU_A02_proof.scrkA) through a window that misses the real frame (the scrkA part
      of AU_A21_libF.pscratchA_presFA's proof) *)
  Lemma scrkA_presFA4 : forall F (W : Z -> Prop) m m', actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= 2^47 ->
    (forall a, ac_s1 F <= a < ac_s1 F + 536 -> ~ W a) -> presFA AI F W m m' -> A2P.scrkA F m -> A2P.scrkA F m'.
  Proof.
    intros F W m m' AOK S1 TOP NWs P ((j1 & P1) & (j2 & P2) & (j3 & P3) & (j4 & P4) & Z1 & W1 & Z2 & W2 & Z3 & W3 & Z4 & W4).
    pose proof (actx_okA_site F AOK) as (A32 & ALO & ALS & AAB & AB47 & _).
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_lo rc) as AL0. unfold ARM_STACK_A in ALS.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro in *.
    split; [exists j1; eapply LF.rw_cells_presFA; [exact P| |exact P1]; intros a Ha;
            change (Z.of_nat _) with 64 in Ha; apply LF.aclient_stk; [scr_lia| apply NWs; scr_lia]|].
    split; [exists j2; eapply LF.rw_cells_presFA; [exact P| |exact P2]; intros a Ha;
            change (Z.of_nat _) with 8 in Ha; apply LF.aclient_stk; [scr_lia| apply NWs; scr_lia]|].
    split; [exists j3; eapply LF.rw_cells_presFA; [exact P| |exact P3]; intros a Ha;
            change (Z.of_nat _) with 8 in Ha; apply LF.aclient_stk; [scr_lia| apply NWs; scr_lia]|].
    split; [exists j4; eapply LF.rw_cells_presFA; [exact P| |exact P4]; intros a Ha;
            change (Z.of_nat _) with 32 in Ha; apply LF.aclient_stk; [scr_lia| apply NWs; scr_lia]|].
    split; [eapply LF.bytes_at_presFA; [exact P| |exact Z1]; intros a Ha; rewrite repeat_length in Ha;
            apply (LF.aclient_shadow_stk AI F W (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1) 64 a); [scr_lia| scr_lia| scr_lia| scr_lia| lia| intros x Hx; apply NWs; scr_lia| exact Ha]|].
    split; [eapply LF.wr_at_presFA; [exact P| |exact W1]; intros a Ha;
            apply (LF.aclient_shadow_stk AI F W (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1) 64 a); [scr_lia| scr_lia| scr_lia| scr_lia| lia| intros x Hx; apply NWs; scr_lia| exact Ha]|].
    split; [eapply LF.bytes_at_presFA; [exact P| |exact Z2]; intros a Ha; rewrite repeat_length in Ha;
            apply (LF.aclient_shadow_stk AI F W (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2) 8 a); [scr_lia| scr_lia| scr_lia| scr_lia| lia| intros x Hx; apply NWs; scr_lia| exact Ha]|].
    split; [eapply LF.wr_at_presFA; [exact P| |exact W2]; intros a Ha;
            apply (LF.aclient_shadow_stk AI F W (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2) 8 a); [scr_lia| scr_lia| scr_lia| scr_lia| lia| intros x Hx; apply NWs; scr_lia| exact Ha]|].
    split; [eapply LF.bytes_at_presFA; [exact P| |exact Z3]; intros a Ha; rewrite repeat_length in Ha;
            apply (LF.aclient_shadow_stk AI F W (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3) 8 a); [scr_lia| scr_lia| scr_lia| scr_lia| lia| intros x Hx; apply NWs; scr_lia| exact Ha]|].
    split; [eapply LF.wr_at_presFA; [exact P| |exact W3]; intros a Ha;
            apply (LF.aclient_shadow_stk AI F W (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3) 8 a); [scr_lia| scr_lia| scr_lia| scr_lia| lia| intros x Hx; apply NWs; scr_lia| exact Ha]|].
    split; [eapply LF.bytes_at_presFA; [exact P| |exact Z4]; intros a Ha; rewrite repeat_length in Ha;
            apply (LF.aclient_shadow_stk AI F W (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4) 32 a); [scr_lia| scr_lia| scr_lia| scr_lia| lia| intros x Hx; apply NWs; scr_lia| exact Ha]|].
    eapply LF.wr_at_presFA; [exact P| |exact W4]; intros a Ha;
      apply (LF.aclient_shadow_stk AI F W (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4) 32 a); [scr_lia| scr_lia| scr_lia| scr_lia| lia| intros x Hx; apply NWs; scr_lia| exact Ha].
  Qed.

  (** a cell of target_run's locals band or of its shadow band through a presFA whose window misses the locals band
      (the band parts of pscratchA_presFA_hn4's proof) *)
  Lemma band_presFA4 : forall F (W : Z -> Prop) m m' A cs, actx_okA F ->
    (forall a, ac_fr F + 32 <= a < ac_fr F + 480 -> ~ W a) -> presFA AI F W m m' ->
    ((ac_fr F + 32 <= A /\ A + Z.of_nat (cells_size cs) <= ac_fr F + 480)
     \/ (shadow_of (ac_fr F) + 4 <= A /\ A + Z.of_nat (cells_size cs) <= shadow_of (ac_fr F) + 60)) ->
    rw_cells psegs m A cs -> rw_cells psegs m' A cs.
  Proof.
    intros F W m m' A cs AOK NWf P HA H.
    pose proof (actx_okA_site F AOK) as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP' & FKR & FKA & (cf & INF & VSZ) & _).
    pose proof (FKA _ INF) as BK.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in BK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in BK.
    assert (IMG0' : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi) by (unfold Z.le; vm_compute; discriminate).
    assert (FR0 : 0 <= ac_fr F) by lia.
    eapply LF.rw_cells_presFA; [exact P| |exact H]. intros a Ha.
    destruct HA as [[H1 H2]|[H1 H2]].
    - right; right; left. eexists. split; [exact INF|].
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size].
      split; [scr_lia| apply NWf; lia].
    - apply (LF.aclient_shadow_fk AI F W _ (ac_fr F + 32) 448 a INF);
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size];
        first [ scr_lia | (intros x Hx; apply NWf; lia) | (rewrite MA.nshz_val by lia; rewrite !MA.shadow_of_div in *; lia) ].
  Qed.

  (** the slot runs through a munch that misses them (AU_A02_proof.pslotsA_munchA, the runs' own spans) *)
  Lemma pslotsA_munch4 : forall F (m m' : mem) W, pslotsA F m -> munch W m m' -> wmono psegs m m' ->
    disjoint_from W (ac_s1 F) 112 -> disjoint_from W (ac_s1 F + 176) 56 -> disjoint_from W (ac_s1 F + 240) 120 ->
    disjoint_from W (ac_s1 F + 368) 112 -> pslotsA F m'.
  Proof.
    intros F m m' W (sl & SC & R1 & R2 & R3 & R4) MU WM D1 D2 D3 D4.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_runs_size sl) as (Z1 & Z2 & Z3 & Z4).
    exists sl. split; [exact SC|]. unfold slots_cellsA in *.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN2,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN4 in *.
    rewrite Z.add_0_r in *.
    split; [| split; [| split]]; (eapply rw_cells_transport; [eassumption| exact MU| exact WM|]);
      rewrite ?Z1, ?Z2, ?Z3, ?Z4; assumption.
  Qed.

  (** the hn word's shadow byte through a stretch that keeps presFA over V's window (AU_A13_proof hn_sh_eqA) *)
  Lemma hn_sh_eq4 : forall F (m m' : word -> option byte) hn, actx_okA F -> presFA AI F (winVA F) m m' -> ac_sp F <= hn -> hn + 8 <= 2^47 ->
    m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (shadow_of hn)) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (shadow_of hn))
    /\ (wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (shadow_of hn)) <> None ->
        wview psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (shadow_of hn)) <> None).
  Proof.
    intros F m m' hn AOK PR H1 H2.
    pose proof (Vtop4 F AOK) as VB. pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_lo rc) as AL.
    pose proof AOK as (A32 & ALO & ALS & _). unfold ARM_STACK_A in ALS.
    apply PR; [rewrite MA.shadow_of_div; unfold SHB; clear - H1 H2 ALO ALS AL; Z.div_mod_to_equations; lia|].
    right; right; right; right. exists hn. split; [left; lia|]. split; [unfold winVA; lia| reflexivity].
  Qed.
End FrameHn4.

(* ===================================================================== *)
(** ** ARM 4 at the AU instance                                           *)
(* ===================================================================== *)
#[local] Abbreviation LIBA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepA
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA).
#[local] Abbreviation HPA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.hpA.

Section Arm4A.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MD PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zser_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable exit_kitA : mem -> Prop.

  (** the arm family's equation (the r2 op 4, dsl.c l.897-930) *)
  Hypothesis Z4 : zstepD 4%N = ZArmsGen.op_def_params_r2 (amallocD RESV) afreeD psa_so set_so_psa.
  (** the laws the accounting tail and the closes take (acct_post_r2) *)
  Hypothesis LRF : AP.lr_frame_lawA LIBA.
  Hypothesis LRV : AP.lr_vm_lawA LIBA.
  Hypothesis GSF : AP.gs_frame_lawA AI glob_shzA.
  Hypothesis ACIF : AP.aci_file_factA AI.
  Hypothesis ACIB : AP.aci_buf_factA AI.
  (** the AU sites at the instance *)
  Hypothesis WSITE : WD.want_def_siteA_r2_stmt3 RESV LIBA HPA AI glob_shzA.
  Hypothesis HSITE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.hset_siteA_r2.hset_siteA_r2_stmt LIBA HPA AI glob_shzA.
  Hypothesis DPAR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflateParams_siteO_r2.deflateParams_siteO_r2_stmt LIBA HPA AI glob_shzA.
  Hypothesis DPEND : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflatePending_siteO_r2.deflatePending_siteO_r2_stmt LIBA HPA AI glob_shzA.
  Hypothesis NSITE : NS.note_siteA_r2_stmt LIBA HPA AI glob_shzA.
  Hypothesis RSITE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.report_siteGP_r2.report_siteGP_r2_stmt LIBA HPA AI glob_shzA.
  Hypothesis NMSG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_notemsgS.note_msg_siteAo_stmt LIBA HPA AI glob_shzA.
  (** the deflate texts strm->msg may point at (        's msg4A takes it; the composition closes it by
      Sp.ErrMsgsTopA.errmsgs_topA) *)
  Hypothesis ERRL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ErrMsgsA.errmsgs_lawA glob_shzA.
  Hypothesis ACCT : AP.acct_post_clamp_r2A_stmt LIBA HPA AI glob_shzA.
  (** the budget keep at PSd (                  ) and its MemInvA side *)
  Hypothesis MPSd : forall F RNG d s m, MemInvA LIBA HPA AI glob_shzA F RNG d s m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.BudKeepC.PSd d.
  (** the re-file of a deflate stream at the instance (11-15 Both A4A's REFILE, A_refileS;          's Sp/A4_curA.cur_closeA
      takes it) *)
  Hypothesis REFILE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_refileS.refile_defA_stmt
                        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA
                        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA HPA AI glob_shzA.
  #[local] Abbreviation CURC := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A4_curA.cur_closeA AI glob_shzA REFILE GSF).
  (** the tops' allocator law HEAPFK (                  ;        for this row       ): word for word AU_A07_proof's (the
      conclusion of AsanLawsAI.heapfkI): a live heap block lies apart from the fake region. The note before dsl_report
      writes the whole fake region (note_siteA_r2.noteWA), so without it the stream's cursor cells and sc_out's output bytes
      would not survive that note *)
  Hypothesis HEAPFK : forall L RNG st LB m p A n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m ->
    In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A n) LB ->
    A + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L
    \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ <= A.
  (**          's FKSHW, word for word (Sp/A1_callA,              ;         's Sp/A_fkbandA takes it; the AU top closes it by
      Sp/A_fkshwI.fkshw_I): the fake region's shadow is writable. deflatePending ED.3 /         's dpend4A ED.2 take the
      locals band's shadow writability, given by A_fkbandA.fkband_actxA *)
  Hypothesis FKSHW : forall L RNG st LB m,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs m
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L))
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ).

  (** a heap block of the arm's lists lies off every window of a note: the stack below sp and its shadow, the fake region
      (HEAPFK) and its shadow (AU_A20_rih.note_outside_heap20A's proof,    , as a disjointness) *)
  Lemma blk_note4 : forall F RNG (d : DS) s (m : mem) c LA LBL errv sp b A n,
    actx_siteA F -> sp <= ac_sp F -> MA.MemInvAo LIBA HPA AI glob_shzA F RNG d s m c LA LBL errv ->
    In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b <= A -> A + n <= ab3_addr b + ab3_size b -> 0 <= n ->
    disjoint_from (NS.noteWA F sp) A n.
  Proof.
    intros F RNG d s m c LA LBL errv sp [[p B] k] A n AOK SPS MO Hb H1 H2 H3.
    pose proof MO as (_ & _ & _ & _ & _ & HP & _).
    pose proof (HEAPFK _ _ _ _ _ p B k HP (MA.In_LBa_l _ _ _ _ Hb)) as HFK.
    pose proof (MA.blkA_range AI _ _ _ F LA LBL m _ HP Hb) as (BK & _ & BT).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP)
      as (_ & _ & _ & _ & _ & _ & FKL1 & FKL2).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & _ & _ & _ & VIM & _).
    destruct VFK as (cf & INF & VSZ).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_zone AI _ _ _ _ _ HP) as (_ & ZF).
    pose proof (ZF cf (ac_fr F) _ (MA.In_LBa_fk _ _ _ _ INF)) as (ZF1 & ZF2 & _).
    pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
    unfold ab3_addr, ab3_size in H1, H2, BK, BT. cbn [fst snd] in H1, H2, BK, BT.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK.
    unfold NS.noteWA. cbn [disjoint_from]. rewrite !MA.shadow_of_div.
    clear - H1 H2 H3 HFK BK BT FKL1 FKL2 ZF1 ZF2 VSZ ALO ALS AAB AB47 SPS AR VIM.
    unfold SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ, V_A, A_V_OFF, A_V_SIZE,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI, ARM_STACK_A in *.
    Z.div_mod_to_equations. repeat split; try exact I; lia.
  Qed.

  (** a K_DEF slot's stream (112 bytes, 16 into its library block) lies off every window of a note *)
  Lemma strm_note4 : forall F RNG (d : DS) s (m : mem) c LA LBL errv (slot : N) z ds hn sp A n,
    actx_siteA F -> sp <= ac_sp F -> MA.MemInvAo LIBA HPA AI glob_shzA F RNG d s m c LA LBL errv -> (slot < 16)%N ->
    nthN slot (DSt.d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} ->
    nthN slot (pws c) 0 <= A -> A + n <= nthN slot (pws c) 0 + 112 -> 0 <= n ->
    disjoint_from (NS.noteWA F sp) A n.
  Proof.
    intros F RNG d s m c LA LBL errv slot z ds hn sp A n AOKs SPS MO SLT NTH H1 H2 H3.
    pose proof MO as (_ & _ & _ & _ & _ & HP & LR & _).
    destruct LR as (HA & LX). pose proof LX as (_ & (_ & SLR) & _).
    pose proof (SLR (N.to_nat slot) ltac:(lia)) as SL.
    rewrite <- !nthN_nth, NTH in SL.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.slot_repA in SL. cbn [h_kind h_p h_n] in SL.
    destruct SL as (_ & _ & ILA & _).
    destruct ILA as ([[ps As] ns] & INsblk & EPV & SBSZ).
    unfold ab3_addr, ab3_size in EPV, SBSZ. cbn [fst snd] in EPV, SBSZ.
    assert (INs : In (ps, As, ns) (ac_lb F ++ LA ++ LBL)).
    { apply in_or_app; right; apply in_or_app; left.
      apply MA.In_lib_arenaA. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.pay_arenaA_sub. exact INsblk. }
    eapply (blk_note4 F RNG d s m c LA LBL errv sp (ps, As, ns) A n AOKs SPS MO INs); unfold ab3_addr, ab3_size; cbn [fst snd];
      clear - H1 H2 H3 EPV SBSZ; lia.
  Qed.

  (** the real frame at / above sp lies off every window of a note (AU_A20_rih.ihdr_keep20A's proof,    , at the stack) *)
  Lemma stk_note4 : forall F sp A n, actx_siteA F -> sp <= ac_sp F -> 0 <= n -> ac_sp F <= A -> A + n <= 2^47 ->
    disjoint_from (NS.noteWA F sp) A n.
  Proof.
    intros F sp A n AOK SPS H0 H1 H2.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RVA & VIM & VAB & _).
    pose proof (BA.shbA_bounds F AOK) as (KL & SH60 & IH & FR1128 & ALO2 & LOS2 & SPAB2 & AB472).
    pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
    assert (IMB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI < 2147450880) by (vm_compute; reflexivity).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in FKR.
    unfold NS.noteWA. cbn [disjoint_from]. rewrite !MA.shadow_of_div.
    unfold SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ, ARM_STACK_A, V_A, A_V_OFF in *.
    clear - ALO ALS AAB AB47 AR FKR SPS H0 H1 H2 IMB ALO2 LOS2 SPAB2 AB472 FR1128. Z.div_mod_to_equations. repeat split; try exact I; lia.
  Qed.

  (** sc_out's word in the image lies off every window of a note (below the fake region and V, apart from stdout's FILE
      and buffer) *)
  Lemma sco_note4 : forall F sp, actx_siteA F -> sp <= ac_sp F -> disjoint_from (NS.noteWA F sp) AddrAU.d_sc_out 8.
  Proof.
    intros F sp AOK SPS.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RVA & VIM & VAB & _).
    pose proof (BA.shbA_bounds F AOK) as (KL & SH60 & IH & FR1128 & ALO2 & LOS2 & SPAB2 & AB472).
    pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in FKR.
    let v := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in
      change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI with v in FKR.
    let v := eval vm_compute in AddrAU.img_hi in change AddrAU.img_hi with v in IH.
    unfold NS.noteWA. cbn [disjoint_from]. rewrite !MA.shadow_of_div.
    unfold SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ, ARM_STACK_A, V_A, A_V_OFF in *.
    clear - ALO ALS AAB AB47 AR FKR SPS IH ALO2 LOS2 SPAB2 AB472 FR1128. Z.div_mod_to_equations. repeat split; try exact I; lia.
  Qed.

  (** a K_DEF slot's stream: in a payload block of the library arena (16 bytes in), 8-aligned, apart from the shadow
      region, its four cursor cells, its 112 bytes' zero shadow and footprint (AU_A13_proof's extraction at its TAIL,
                  ) *)
  Lemma strm4 : forall F RNG (d : DS) s (m : mem) c LA LBL errv (slot : N) z ds hn,
    actx_siteA F ->
    MA.MemInvAo LIBA HPA AI glob_shzA F RNG d s m c LA LBL errv -> (slot < 16)%N ->
    nthN slot (DSt.d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} ->
    let pv := nthN slot (pws c) 0 in
    0 < pv /\ pv mod 8 = 0 /\ ((AddrAU.img_hi <= pv /\ pv + 112 <= 2147446784) \/ (17594333495296 + 16 <= pv /\ pv + 112 <= ATOP))
    /\ (exists ni ai no ao : word, rw_cells psegs m pv [C8 ni] /\ rw_cells psegs m (pv + 8) [C4 ai]
                                   /\ rw_cells psegs m (pv + 24) [C8 no] /\ rw_cells psegs m (pv + 32) [C4 ao])
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m pv 112
    /\ EX.rng RNG pv 112
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG pv 112
    (* the stream's block apart from target_run's fake frame (V, the locals band) *)
    /\ (pv + 112 <= ac_fr F \/ ac_fr F + 1128 <= pv) /\ V_A F + A_V_SIZE <= ac_fr F + 1128.
  Proof.
    intros F RNG d s m c LA LBL errv slot z ds hn AOKs MO SLT NTH pv.
    pose proof MO as (_ & _ & _ & _ & _ & HP & LR & _).
    destruct LR as (HA & LX). pose proof LX as (_ & (_ & SLR) & _).
    pose proof (SLR (N.to_nat slot) ltac:(lia)) as SL.
    rewrite <- !nthN_nth, NTH in SL. fold pv in SL.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.slot_repA in SL. cbn [h_kind h_p h_n] in SL.
    destruct SL as (_ & _ & ILA & SREP).
    destruct ILA as ([[ps As] ns] & INsblk & EPV & SBSZ).
    unfold ab3_addr, ab3_size in EPV, SBSZ. cbn [fst snd] in EPV, SBSZ.
    assert (INs : In (ps, As, ns) (ac_lb F ++ LA ++ LBL)).
    { apply in_or_app; right; apply in_or_app; left.
      apply MA.In_lib_arenaA. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.pay_arenaA_sub. exact INsblk. }
    pose proof (MA.blkA_range AI _ _ _ F LA LBL m _ HP INs) as (SB & _ & SB3).
    unfold ab3_addr, ab3_size in SB, SB3. cbn [fst snd] in SB, SB3.
    assert (INB : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap ps) As ns)
                     (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F)).
    { change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap ps) As ns) with (to_ablock (ps, As, ns)).
      apply in_or_app; left; apply in_map; exact INs. }
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA_hz,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA0_hz in SREP.
    destruct SREP as (dsq & _ & (Sq & pq & ghq & AT) & _).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA_at_hz in AT.
    destruct AT as (ZS & EPS & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (SHS & _)).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.zsrepA in ZS.
    destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & CUR & _ & _ & _ & _ & PV0 & PV8 & PVH).
    rewrite EPS in SHS.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in SB.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_factsK AI _ _ _ _ _ ps As ns pv 112 HP INB
                ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & _ & RQ & RQS).
    split; [exact PV0|]. split; [exact PV8|]. split; [lia|].
    split.
    { destruct CUR as (ni & ai & no & ao & rs & C0 & C8' & C24 & C32 & _). exists ni, ai, no, ao.
      rewrite ?Z.add_0_r in C0. split; [exact C0|]. split; [exact C8'|]. split; [exact C24| exact C32]. }
    split; [exact SHS|]. split; [exact RQ|]. split; [exact RQS|].
    pose proof AOKs as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (cf & INF & VSZ) & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                  (MA.In_LBa_l _ _ _ _ INs) (MA.In_LBa_fk _ _ _ _ INF) ltac:(discriminate)) as DJ.
    cbn [to_ablock fst snd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in DJ.
    unfold A_V_OFF, A_V_SIZE in VSZ. unfold V_A, A_V_OFF, A_V_SIZE.
    split; lia.
  Qed.

  (** FIRST for a K_DEF slot (hset_siteA_r2), at the instance (AU_A13_proof first_defA,    ) *)
  Lemma first_def4 : forall m (d : DS) ps LA LBL (slot : N),
    LIBA m d ps LA LBL -> (slot < 16)%N -> h_p (nthN slot (DSt.d_h d) h_empty) <> None ->
    forall j, (j < slot)%N -> h_kind (nthN j (DSt.d_h d) h_empty) = K_DEF -> nthN j ps 0 <> nthN slot ps 0.
  Proof.
    intros m d ps LA LBL slot [HA LX] SLT HPS j Hj Kj.
    pose proof LX as (_ & (_ & SLR) & _ & _ & _ & _ & _ & _ & SWA & _ & _).
    rewrite !nthN_nth in *.
    apply (SWA (N.to_nat j) (N.to_nat slot)); [lia| lia| lia| | exact HPS].
    pose proof (SLR (N.to_nat j) ltac:(lia)) as (KJ & _).
    intros E. rewrite E in KJ. cbn in KJ. rewrite Kj in KJ. unfold K_DEF in KJ. discriminate KJ.
  Qed.

  (** an exit through the accounting tail target_run+0x35e4 (the rc clamp: s4 = rcz any u64, s6 = 4): the arm's post, by
      ACCT (AU_A13_proof acct_exitA13 at 4) *)
  Lemma acct_exit4 : forall F RNG RNG4 (d d4 : DS) m m4 s4 c4 rcz rcv
      (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 : word) FR fc,
    0 <= rcz < 2^64 -> rcv = Z.min rcz 2 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG4 ->
    AP.acct_preA LIBA HPA AI glob_shzA F RNG4 4%N d d4 m m4 s4 c4 rcv fc ->
    EX.evtF psegs RNG4
      (fun ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG4
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.accountD (Z.of_N 4) rcv d4) s4
                    (fun r s' RNG' ms'' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
                       /\ arm_postA LIBA HPA AI glob_shzA F 4%N d m (wz (ac_gp F)) (wz RATP_A) s0 r s' RNG' ms'') ms')
      (MS (arm_regsA F ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz rcz) (wz (Z.of_N 4)) s9 t3 t4 t5 t6)
          FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.A_TAIL_CLAMP) fc None m4 (seg_rom psegs)).
  Proof.
    intros until fc. intros RCZ -> FPK PRE.
    eapply EX.evtF_mono;
      [exact (ACCT LRF LRV GSF ACIF ACIB F RNG4 4%N d d4 m m4 s4 c4 rcz
                ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 FR fc RCZ PRE)|].
    intros ms' G. unfold AP.acct_goalA in G.
    apply (HS.implMDA_run RNG4 _
             (fun d0 => (tt, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA (Z.of_N 4) (Z.min rcz 2) d0)));
      [intros s0'; reflexivity|].
    apply EX.evtF_done. split; [exact FPK| exact G].
  Qed.

  (**      cut (                     ): a tail of dparams_AU4 as one Section lemma, its statement the context and goal
      printed at the cut (cut down to what the tail and the goal name), so the core's Qed does not re-check it *)
  Lemma tail4_msg :
    forall (F : actxA),
    forall (RNG : ExecF.footprint),
    forall (d : dstate AsanCtrl.aptr zt zobj),
    forall (s : PStateA),
    forall (s0 : bv 64),
    forall (fc : bv 32),
    forall (m : forall _ : bv 64, option (bv 8)),
    forall (AOK : actx_okA F),
    forall (ES1 : eq (ac_s1 F) (ac_sp F)),
    forall (S1T : Z.le (Z.add (ac_s1 F) 536) (ABase.al_top (ac_L F))),
    forall (c : vmc),
    forall (ROOM0 : arm_room d),
    forall (NOK : Z.lt (d_n_ok d) (d_budget d)),
    forall (NLE : Z.lt (d_n_liberr d) (d_budget d)),
    forall (NSK : Z.lt (d_n_skip d) (d_budget d)),
    forall (LOS : Z.le (Z.add (ac_lo F) 131072) (ac_sp F)),
    forall (SMF3x : FrameOccA.sm_free (ac_L F) (ac_fk F) 3),
    forall (SMF0 : FrameOccA.sm_free (ac_L F) (ac_fk F) 0),
    forall (AOKs : actx_siteA F),
    forall (AL : Z.le 140735332483072 ATOP),
    forall (AH : Z.le ATOP 140737479966720),
    forall (V : VAT psegs m (V_A F) c),
    forall (S1T47 : Z.le (Z.add (ac_s1 F) 536) (Z.pow 2 47)),
    forall (m1 : forall _ : bv 64, option (bv 8)),
    forall (C1 : rw_cells psegs m1 (Z.add (ac_s1 F) 360) (cons (C8 (Z_to_bv 64 (Z.of_N 4))) nil)),
    forall (slot : N),
    forall (hnv : Z),
    forall (d2 : dstate AsanCtrl.aptr zt zobj),
    forall (RNG2 : ExecF.footprint),
    forall (FPLE2 : AFpZone.fpk (ac_L F) RNG RNG2),
    forall (pv : Z),
    forall (SLT : N.lt slot 16),
    forall (b1 : Z),
    forall (S1 : eq (fst (A_hsiteS.u8DA (L5.u5_dsA d2 1))) b1),
    forall (S1L4 : Z.le 0 (ac_s1 F)),
    forall (S18_4 : eq (Z.modulo (ac_s1 F) 8) 0),
    forall (NWs : forall (a : Z) (_ : and (Z.le (ac_s1 F) a) (Z.lt a (Z.add (ac_s1 F) 536))), not (winVA F a)),
    forall (NWv : forall (a : Z) (_ : and (Z.le (Z.add (ac_fr F) 32) a) (Z.lt a (Z.add (ac_fr F) 480))), not (winVA F a)),
    forall (cf : Z),
    forall (FSZ : Z.le 1128 (BA.AF.fk_fsize cf)),
    forall (FBK : or (and (Z.le 6533120 (ac_fr F)) (Z.le (Z.add (ac_fr F) (BA.AF.fk_fsize cf)) 2147446784)) (and (Z.le 17594333495296 (ac_fr F)) (Z.le (Z.add (ac_fr F) (BA.AF.fk_fsize cf)) ATOP))),
    forall (KL5 : Z.lt 2147446784 (Z.add (shadow_of (ac_fr F)) 4)),
    forall (SH60 : Z.le (Z.add (shadow_of (ac_fr F)) 60) 17594333495296),
    forall (FR1128 : Z.le (Z.add (ac_fr F) 1128) ATOP),
    forall (ALO' : Z.le (Z.add ATOP 4096) (ac_lo F)),
    forall (LOS' : Z.le (Z.add (ac_lo F) 131072) (ac_sp F)),
    forall (SHF : eq (shadow_of (ac_fr F)) (Z.add (Z.div (ac_fr F) 8) SHB)),
    forall (jb0 jb2 jb4 : list (bv 8)),
    forall (FRB : and (Z.le 0 (ac_fr F)) (Z.le (Z.add (ac_fr F) 2048) ATOP)),
    forall (SHF0 : Z.le 0 (shadow_of (ac_fr F))),
    forall (SEPB : or (Z.le (Z.add (shadow_of (ac_fr F)) 60) (Z.add (ac_fr F) 32)) (Z.le (Z.add (ac_fr F) 480) (Z.add (shadow_of (ac_fr F)) 4))),
    forall (SHS1 : Z.le (Z.add (shadow_of (ac_fr F)) 24) (ac_s1 F)),
    forall (FRS1 : Z.le (Z.add (ac_fr F) 480) (ac_s1 F)),
    forall (IMG0 : Z.le 0 6533120),
    forall (WSBAND : BA.bandA F (cons (pair (Z.add (shadow_of (ac_fr F)) 16) (Z.add (shadow_of (ac_fr F)) 17)) (cons (pair (Z.add (shadow_of (ac_fr F)) 18) (Z.add (shadow_of (ac_fr F)) 19)) nil))),
    forall (PV0 : Z.lt 0 pv),
    forall (PV8 : eq (Z.modulo pv 8) 0),
    forall (PVB : or (and (Z.le 6533120 pv) (Z.le (Z.add pv 112) 2147446784)) (and (Z.le (Z.add 17594333495296 16) pv) (Z.le (Z.add pv 112) ATOP))),
    forall (PVFR : or (Z.le (Z.add pv 112) (ac_fr F)) (Z.le (Z.add (ac_fr F) 1128) pv)),
    forall (ds' : deflate_state),
    forall (zr : ZRet),
    forall (pend pbits : Z),
    forall (PVH : Z.le (Z.add pv 112) (Z.pow 2 47)),
    forall (PVS1 : Z.le (Z.add pv 112) (ac_s1 F)),
    forall (PVSH32 : or (Z.le (Z.add (Z.add (Z.shiftr (Z.add pv 32) 3) SHB) 1) (Z.add pv 24)) (Z.le (Z.add pv 40) (Z.add (Z.shiftr (Z.add pv 32) 3) SHB))),
    forall (RCR : and (Z.le (Z.opp (Z.pow 2 31)) (zr_rc zr)) (Z.lt (zr_rc zr) (Z.pow 2 31))),
    forall (SP16 : eq (Z.modulo (ac_sp F) 16) 0),
    forall (SPN : Z.le (Z.add (Z.sub (ac_sp F) ARM_STACK_A) NS.NOTE_STACK_A) (ac_sp F)),
    forall (RNG3 : ExecF.footprint),
    forall (FPLE3 : AFpZone.fpk (ac_L F) RNG2 RNG3),
    forall (m14 : forall _ : bv 64, option (bv 8)),
    forall (FP3 : fpA F RNG3),
    forall (PVLO : Z.le (Z.add pv 112) (ac_lo F)),
    forall (PSL14 : pslotsA F m14),
    forall (WVA : forall (x : Z) (_ : winVA F x), BA.winArmShA F x),
    forall (WCU : forall (W : list (prod Z Z)) (x : Z) (_ : Forall (fun iv : prod Z Z => or (Z.le (snd iv) (ac_sp F)) (or (and (Z.le (Z.add (ac_s1 F) 112) (fst iv)) (Z.le (snd iv) (Z.add (ac_s1 F) 176))) (and (Z.le (Z.add (ac_s1 F) 232) (fst iv)) (Z.le (snd iv) (Z.add (ac_s1 F) 240))))) W) (_ : or (winVA F x) (ex (fun iv : prod Z Z => and (In iv W) (and (Z.le (ac_sp F) (fst iv)) (and (Z.le (fst iv) x) (Z.lt x (snd iv))))))), BA.winArmShA F x),
    forall (PRA14 : presFA AI F (BA.winArmShA F) m m14),
    forall (S1M8 : eq (Z.modulo (ac_s1 F) 8) 0),
    forall (S1Z : Z.le 0 (ac_s1 F)),
    forall (SHS1x : and (Z.le (Z.add (shadow_of (ac_s1 F)) 68) (ac_lo F)) (and (or (Z.le (Z.add pv 112) (shadow_of (ac_s1 F))) (Z.le (Z.add (shadow_of (ac_s1 F)) 68) pv)) (and (Z.le (Z.add (shadow_of (ac_s1 F)) 68) (ac_s1 F)) (or (Z.le (Z.add (ac_fr F) 1128) (shadow_of (ac_s1 F))) (Z.le (Z.add (shadow_of (ac_s1 F)) 68) (Z.add (ac_fr F) 32)))))),
    forall (SK14 : A2P.scrkA F m14),
    forall (BA0_14 : rw_cells psegs m14 (Z.add (ac_fr F) 32) (cons (CB 96 jb0) nil)),
    forall (BA2_14 : rw_cells psegs m14 (Z.add (Z.add (ac_fr F) 32) 100) (cons (CB 12 jb2) nil)),
    forall (BA4_14 : rw_cells psegs m14 (Z.add (Z.add (ac_fr F) 32) 116) (cons (CB 332 jb4) nil)),
    forall (SB0_14 : rw_cells psegs m14 (Z.add (shadow_of (ac_fr F)) 4) (firstn 12 SF.fkband_cells)),
    forall (SB17_14 : rw_cells psegs m14 (Z.add (shadow_of (ac_fr F)) 17) (firstn 1 (skipn 13 SF.fkband_cells))),
    forall (SB19_14 : rw_cells psegs m14 (Z.add (shadow_of (ac_fr F)) 19) (skipn 15 SF.fkband_cells)),
    forall (SH16_14 : rw_cells psegs m14 (Z.add (shadow_of (ac_fr F)) 16) (cons (Cells.C1 (Z_to_bv 8 4)) nil)),
    forall (SH18_14 : rw_cells psegs m14 (Z.add (shadow_of (ac_fr F)) 18) (cons (Cells.C1 (Z_to_bv 8 4)) nil)),
    forall (PP14 : rw_cells psegs m14 (Z.add (ac_fr F) 128) (cons (C4 (Z_to_bv 64 pend)) nil)),
    forall (PB14 : rw_cells psegs m14 (Z.add (ac_fr F) 144) (cons (C4 (Z_to_bv 64 pbits)) nil)),
    forall (C360_14 : rw_cells psegs m14 (Z.add (ac_s1 F) 360) (cons (C8 (Z_to_bv 64 (Z.of_N 4))) nil)),
    let PRM : MD PStateA AsanCtrl.aptr zt zobj Z := bindD (ZArmsGen.note_msg psa_so set_so_psa (zr_strm zr)) (fun _ : unit => ret (ZArmsD.rc_okZ (zr_rc zr))) in
    let KQ : forall (_ : prod Z (dstate AsanCtrl.aptr zt zobj)) (_ : PStateA) (_ : ExecF.footprint) (_ : machine_state), Prop := fun (r : prod Z (dstate AsanCtrl.aptr zt zobj)) (s' : PStateA) (RNG' : ExecF.footprint) (ms' : machine_state) => ImplA.implMDA RNG' (accountD (Z.of_N 4) (fst r) (snd r)) s' (fun (r0 : prod unit (dstate AsanCtrl.aptr zt zobj)) (s'0 : PStateA) (RNG'0 : ExecF.footprint) (ms'0 : machine_state) => and (AFpZone.fpk (ac_L F) RNG RNG'0) (arm_postA (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA) LibRepA.hpA AI glob_shzA F 4 d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP_A) s0 r0 s'0 RNG'0 ms'0)) ms' in
    forall (dk : dstate AsanCtrl.aptr zt zobj) (sk : PStateA) (mk : forall _ : bv 64, option (bv 8)) (ck : vmc) (RNGk : EX.footprint) (FRk : bvmap 5 (bv 64)) (fck : bv 32) (jk : Z) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x21 x28 x29 x30 x31 : bv 64) (_ : frm0 fck) (_ : MemInvAc (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA) LibRepA.hpA AI glob_shzA F RNGk dk sk mk ck) (_ : AFpZone.fpk (ac_L F) RNG3 RNGk) (_ : K25.mf (Z.add 7 jk) d dk) (_ : and (Z.le 0 jk) (Z.le jk 1)) (_ : dinv dk) (_ : eq (nthN slot (DSt.d_h dk) h_empty) {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hnv DEF_USED |}) (_ : eq (nthN slot (pws ck) 0) pv) (_ : presFA AI F (winVA F) m14 mk), EX.evtF psegs RNGk (fun ms' : machine_state => ImplA.implMDA RNGk (PRM dk) sk KQ ms') (MS (mkR x1 (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP_A) x5 x6 x7 s0 (Z_to_bv 64 (ac_s1 F)) x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 pv) (Z_to_bv 64 (zr_rc zr)) (Z_to_bv 64 (Z.add pv 24)) x21 (Z_to_bv 64 (Z.add pv 32)) (Z_to_bv 64 (shadow_of (ac_fr F))) (Z_to_bv 64 (Z.add (Z.shiftr (Z.add pv 24) 3) SHB)) (Z_to_bv 64 (Z.add (Z.shiftr (Z.add pv 32) 3) SHB)) (Z_to_bv 64 (V_A F)) (Z_to_bv 64 (Z.add (V_A F) 576)) x28 x29 x30 x31) FRk (Z_to_bv 64 W4.AU4_MSG) fck None mk (seg_rom psegs)).
  Proof.
    intros F RNG d s s0 fc m AOK ES1 S1T c ROOM0 NOK NLE NSK LOS SMF3x SMF0 AOKs AL AH V S1T47 m1 C1 slot hnv d2 RNG2 FPLE2 pv SLT b1 S1 S1L4 S18_4 NWs NWv cf FSZ FBK KL5 SH60 FR1128 ALO' LOS' SHF jb0 jb2 jb4 FRB SHF0 SEPB SHS1 FRS1 IMG0 WSBAND PV0 PV8 PVB PVFR ds' zr pend pbits PVH PVS1 PVSH32 RCR SP16 SPN RNG3 FPLE3 m14 FP3 PVLO PSL14 WVA WCU PRA14 S1M8 S1Z SHS1x SK14 BA0_14 BA2_14 BA4_14 SB0_14 SB17_14 SB19_14 SH16_14 SH18_14 PP14 PB14 C360_14 PRM KQ.
          intros dk sk mk ck RNGk FRk fck jk x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x21 x28 x29 x30 x31
                 FRMk MCk FPKk MFk JK DIk NTHk PWSk PRk.
          destruct (proj1 (MA.MemInvAc_iff LIBA HPA AI glob_shzA F RNGk dk sk mk ck) MCk) as (LAk & LBLk & errvk & MOk).
          pose proof (AFpZoneA.fpA_fpk_minvc AI LIBA HPA glob_shzA F RNG3 RNGk RNGk dk sk mk ck AOKs MCk FPKk FP3) as FPk.
          assert (OBk : DSt.d_out_bytes dk + 239 * 2 < 2^63).
          { pose proof (K25.mf_out_bytes _ _ _ MFk) as OBk. pose proof ROOM0 as (RM1 & RM2 & RM3).
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX in RM3.
            clear - OBk RM3 JK. lia. }
          (* ==== +0xdbc: note_msg(V, s) (        's msg4A) ==== *)
          eapply proj1.
          eapply W4.au4_s10 with (F := FRk) (fc := fck) (S1 := ac_s1 F) (vA := V_A F) (pv := pv);
            first [exact S1L4 | exact S1T47 | exact S18_4 | idtac].
          apply EX.evtF_done. cbv beta. subst PRM.
          apply HS.implMDA_bindD_cps.
          eapply IK.implMDA_mono.
          { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A04_tl.msg4A;
              first [ exact NMSG | exact ERRL | exact AOKs | exact FPk | exact MOk | exact SMF0 | exact SMF3x | exact SPN | exact SP16
                    | exact SLT | exact NTHk | exact PWSk | exact FRMk | (clear - OBk; lia) | (clear; lia) ]. }
          cbv beta. intros [um dm] sm RNGm msm (FPLEm & POm).
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_nsiteSo.note_postAo in POm.
          destruct POm as (mw0 & mw1 & mw2 & me0 & me1 & me2 & me3 & me4 & me5 & me6 & me7 & mw3 & mw4 & mw5 & mw6 & FRm & fcm & mm & -> & FRMm
                           & EDm & MOm & PRm & MUm & WMm & KPm).
          cbn [snd] in EDm. subst dm.
          cbn [snd] in MOm |- *.
          (* ---- the model after note_msg: dm = the note's step of dk ---- *)
          set (Lm := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_notemsgS.nm_lineA (zr_strm zr)) in *.
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A16_proof.nm_line_lenSD (zr_strm zr)) as LLm. fold Lm in LLm.
          destruct (vnote_keep4 Lm dk) as (KHm & KTm & KPRm & KOm).
          set (dm := NS.vnote_dA true Lm dk) in *.
          match type of MOm with MA.MemInvAo _ _ _ _ _ _ _ _ _ ?cc _ _ _ => set (cm := cc) in * end.
          assert (NTHm : nthN slot (DSt.d_h dm) h_empty
                         = {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hnv DEF_USED |}) by (rewrite KHm; exact NTHk).
          assert (PWSm : nthN slot (pws cm) 0 = pv) by (subst cm; exact PWSk).
          assert (LL0 : 0 <= zlength Lm) by (unfold zlength; clear; lia).
          assert (DIm : dinv dm)
            by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_lib.vnote_dA_dinv; [exact LLm| clear - OBk; lia| exact DIk]).
          assert (PCk : DSt.d_pc dk <= DSt.d_fe dk) by exact (K25.mf_pcfe _ _ _ MFk).
          assert (MFm : K25.mf (7 + jk + 1) d dm).
          { eapply K25.mf_trans; [exact MFk| | clear - JK; lia| clear; lia].
            exact (L5.mf_of_mfA _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_lib.vnote_dA_mf Lm dk LLm PCk)). }
          assert (MCm : MemInvAc LIBA HPA AI glob_shzA F RNGm dm sm mm cm)
            by (apply (proj2 (MA.MemInvAc_iff LIBA HPA AI glob_shzA F RNGm dm sm mm cm)); exists LAk, LBLk, errvk; exact MOm).
          pose proof (AFpZoneA.fpA_fpk_minvc AI LIBA HPA glob_shzA F RNGk RNGm RNGm dm sm mm cm AOKs MCm FPLEm FPk) as FPm.
          pose proof FPm as (FSTKm & _ & _ & _ & _ & _ & _ & FFRm & FFRSm).
          pose proof MOm as (_ & _ & _ & _ & _ & HPm & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MIm & STKm & _).
          destruct (strm4 F RNGm dm sm mm cm LAk LBLk errvk slot (zr_strm zr) ds' (Z.lor hnv DEF_USED) AOKs MOm SLT NTHm)
            as (_ & _ & _ & CURm & SHSm & RPVm & RPVSm & _ & _).
          rewrite PWSm in CURm, SHSm, RPVm, RPVSm.
          destruct CURm as (nim & aim & nom & aom & CNm & CAm & COm & CVm).
          assert (PSLm : pslotsA F mm).
          { eapply (LF.pslotsA_presFA AI F (winVA F) mk mm ES1 S1T47 NWs PRm).
            exact (LF.pslotsA_presFA AI F (winVA F) m14 mk ES1 S1T47 NWs PRk PSL14). }
          pose proof (slot368_4 F mm PSLm) as C368m.
          pose proof (shz0_at4 mm pv 3 PV8 ltac:(clear - PV0; lia) ltac:(clear; lia) SHSm) as SHZ24m.
          replace (pv + 8 * Z.of_nat 3) with (pv + 24) in SHZ24m by (clear; lia).
          pose proof (shz0_at4 mm pv 4 PV8 ltac:(clear - PV0; lia) ltac:(clear; lia) SHSm) as SHZ32m.
          replace (pv + 8 * Z.of_nat 4) with (pv + 32) in SHZ32m by (clear; lia).
          assert (RS368m : EX.rng RNGm (ac_s1 F + 368) 8) by (eapply EX.rng_sub; [exact FSTKm| clear - ES1 LOS S1T; lia| clear - ES1 LOS S1T; lia]).
          assert (RP24m : EX.rng RNGm (pv + 24) 8) by (eapply EX.rng_sub; [exact RPVm| clear; lia| clear; lia]).
          assert (RP32m : EX.rng RNGm (pv + 32) 4) by (eapply EX.rng_sub; [exact RPVm| clear; lia| clear; lia]).
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in RPVSm.
          assert (RSV24m : EX.rng RNGm (Z.shiftr (pv + 24) 3 + SHB) 1)
            by (eapply EX.rng_sub; [exact RPVSm| |]; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; unfold SHB;
                clear - PV0 PV8; Z.div_mod_to_equations; lia).
          assert (RSV32m : EX.rng RNGm (Z.shiftr (pv + 32) 3 + SHB) 1)
            by (eapply EX.rng_sub; [exact RPVSm| |]; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; unfold SHB;
                clear - PV0 PV8; Z.div_mod_to_equations; lia).
          (* ==== target_run+0xdc8: back from note_msg: the shadow checks, next_out := 0, avail_out := 0, s5 back from s1 + 368,
                  s4 := (rc != 0) ==== *)
          apply ZA.implMDA_prefix.
          eapply W4.au4_s11 with (F := FRm) (fc := fcm) (S1 := ac_s1 F) (vA := V_A F) (pv := pv) (rcv := zr_rc zr) (F160 := ac_fr F + 160);
            first [ exact MIm | exact COm | exact CVm | exact C368m | exact SHZ24m | exact SHZ32m | exact RS368m | exact RP24m
                  | exact RP32m | exact RSV24m | exact RSV32m | exact RCR | (left; exact PVS1) | (clear - FRB AH; lia)
                  | exact S1L4 | exact S1T47 | exact S18_4 | exact PVSH32 | exact PV0 | exact PVH | exact PV8 | idtac ].
          intros m17 y10 MU17 WM17 MI17 CO17 CV17 C368_17.
          set (W17 := [(pv + 24, pv + 32); (pv + 32, pv + 36)]) in MU17.
          (* ---- the invariant after the cursor clear (         's cur_closeA, the third time) ---- *)
          assert (CN17 : rw_cells psegs m17 pv [C8 nim]).
          { eapply rw_cells_transport; [exact CNm| exact MU17| exact WM17|]. subst W17. cbn [disjoint_from cells_size csize Nat.add].
            clear. repeat split; try exact I; lia. }
          assert (CA17 : rw_cells psegs m17 (pv + 8) [C4 aim]).
          { eapply rw_cells_transport; [exact CAm| exact MU17| exact WM17|]. subst W17. cbn [disjoint_from cells_size csize Nat.add].
            clear. repeat split; try exact I; lia. }
          assert (STK17 : stk psegs m17 (ac_lo F) (ac_sp F)).
          { eapply stk_transport_disjoint; [exact STKm| exact MU17| exact WM17|]. subst W17. cbn [disjoint_from].
            clear - PVLO. repeat split; try exact I; lia. }
          destruct (CURC F RNGm dm sm mm m17 cm LAk LBLk errvk slot (zr_strm zr) ds' (Z.lor hnv DEF_USED) pv (ac_sp F) W17 AOKs MOm DIm SLT NTHm PWSm
                      ltac:(clear - LOS; lia) ltac:(clear; lia) MU17 WM17 MI17) as (MC17 & PR17).
          { subst W17. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.cur_ivlA.
            constructor; [cbn [fst snd]; split; [clear; lia| left; intros a Ha; right; right; left; clear - Ha; lia]|].
            constructor; [cbn [fst snd]; split; [clear; lia| left; intros a Ha; right; right; right; clear - Ha; lia]| constructor]. }
          { exists nim, aim, (wz 0), (wz 0). unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.zs_curwA.
            rewrite ?Z.add_0_r.
            split; [exact CN17|]. split; [exact CA17|]. split; [exact CO17| exact CV17]. }
          { exact STK17. }
          (* ---- the frame at m17: the op word, the band's shadow bytes, the footprint ---- *)
          assert (S1Cm : forall A cs, rw_cells psegs m14 A cs -> ac_s1 F <= A -> A + Z.of_nat (cells_size cs) <= ac_s1 F + 536 ->
                           rw_cells psegs m17 A cs).
          { intros A cs R H1 H2.
            eapply rw_cells_transport; [| exact MU17| exact WM17| subst W17; cbn [disjoint_from]; clear - H1 PVS1; repeat split; try exact I; lia].
            eapply LF.rw_cells_presFA; [exact PRm| |].
            { intros a Ha. apply LF.aclient_stk; [clear - Ha H1 H2 ES1 S1T47; lia| apply NWs; clear - Ha H1 H2; lia]. }
            eapply LF.rw_cells_presFA; [exact PRk| |exact R].
            intros a Ha. apply LF.aclient_stk; [clear - Ha H1 H2 ES1 S1T47; lia| apply NWs; clear - Ha H1 H2; lia]. }
          pose proof (S1Cm _ _ C360_14 ltac:(clear; lia) ltac:(cbn [cells_size csize Nat.add]; clear - S1T47; lia)) as C360_17.
          assert (DJ17 : forall A n, (A + n <= pv \/ pv + 112 <= A) -> disjoint_from W17 A n).
          { intros A n H. subst W17. cbn [disjoint_from]. clear - H. repeat split; try exact I; lia. }
          assert (PVBND : forall A n, ((ac_fr F + 32 <= A /\ A + n <= ac_fr F + 480) \/ (shadow_of (ac_fr F) + 4 <= A /\ A + n <= shadow_of (ac_fr F) + 60))
                            -> A + n <= pv \/ pv + 112 <= A).
          { intros A n H. clear - H PVB KL5 SH60 PVFR. lia. }
          assert (BANDm : forall A cs, ((ac_fr F + 32 <= A /\ A + Z.of_nat (cells_size cs) <= ac_fr F + 480)
                             \/ (shadow_of (ac_fr F) + 4 <= A /\ A + Z.of_nat (cells_size cs) <= shadow_of (ac_fr F) + 60)) ->
                             rw_cells psegs m14 A cs -> rw_cells psegs m17 A cs).
          { intros A cs HA R.
            eapply rw_cells_transport; [| exact MU17| exact WM17| apply DJ17; exact (PVBND _ _ HA)].
            eapply (band_presFA4 AI F (winVA F) mk mm); [exact AOK| exact NWv| exact PRm| exact HA|].
            eapply (band_presFA4 AI F (winVA F) m14 mk); [exact AOK| exact NWv| exact PRk| exact HA| exact R]. }
          assert (SH16_17 : rw_cells psegs m17 (shadow_of (ac_fr F) + 16) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 (Z_to_bv 8 4)])
            by (apply BANDm; [right; cbn [cells_size csize]; clear; lia| exact SH16_14]).
          assert (SH18_17 : rw_cells psegs m17 (shadow_of (ac_fr F) + 18) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 (Z_to_bv 8 4)])
            by (apply BANDm; [right; cbn [cells_size csize]; clear; lia| exact SH18_14]).
          assert (RS360m : EX.rng RNGm (ac_s1 F + 360) 8) by (eapply EX.rng_sub; [exact FSTKm| clear - ES1 LOS S1T; lia| clear - ES1 LOS S1T; lia]).
          assert (RSH16m : EX.rng RNGm (shadow_of (ac_fr F) + 16) 1) by (eapply EX.rng_sub; [exact FFRSm| clear; lia| clear; lia]).
          assert (RSH18m : EX.rng RNGm (shadow_of (ac_fr F) + 18) 1) by (eapply EX.rng_sub; [exact FFRSm| clear; lia| clear; lia]).
          (* ==== target_run+0xdf0: the two locals' shadow back to 0xf8 ; s8 := 1 ; s6 := the op word ; the accounting tail ==== *)
          eapply W4.au4_skip with (F := FRm) (fc := fcm) (S1 := ac_s1 F) (vA := V_A F) (SH := shadow_of (ac_fr F));
            first [ exact MI17 | exact C360_17 | exact SH16_17 | exact SH18_17 | exact RS360m | exact RSH16m | exact RSH18m
                  | exact SHF0 | (left; exact SHS1) | (clear - SHF0 SHS1 ES1 S1T47; lia)
                  | exact S1L4 | exact S1T47 | exact S18_4 | idtac ].
          intros m18 y10' MU18 WM18 MI18 SH16_18 SH18_18 C360_18.
          apply EX.evtF_done. cbv beta iota.
          apply HS.implMDA_retD'. cbv beta. subst KQ. cbv beta. cbn [fst snd].
          replace (wz W4.AU_TAIL_CLAMP) with (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.A_TAIL_CLAMP)
            by (apply bv_eq; vm_compute; reflexivity).
          (* ---- the arm's frame at m18: the invariant, the slots, the scratch (words, band, shadow band), the window ---- *)
          assert (MC18 : MemInvAc LIBA HPA AI glob_shzA F RNGm dm sm m18 cm)
            by (eapply (BA.minvc_bandA LIBA HPA AI glob_shzA LRF GSF); [exact MC17| exact AOKs| exact MU18| exact WM18| exact WSBAND| exact MI18]).
          assert (PSL18 : pslotsA F m18).
          { eapply (pslotsA_band4 F m17 m18 _ AOKs ES1 MU18 WM18 WSBAND).
            eapply (pslotsA_munch4 F mm m17 W17 PSLm MU17 WM17); subst W17; cbn [disjoint_from]; clear - PVS1; repeat split; try exact I; lia. }
          pose proof (scrkA_presFA4 AI F (winVA F) m14 mk AOK ES1 S1T47 NWs PRk SK14) as SKk.
          pose proof (scrkA_presFA4 AI F (winVA F) mk mm AOK ES1 S1T47 NWs PRm SKk) as SKm.
          assert (SK17 : A2P.scrkA F m17).
          { eapply (A2P.scrkA_munchA F mm m17 W17 SKm MU17 WM17 S1Z S1M8); subst W17; cbn [disjoint_from]; clear - PVS1 SHS1x;
              repeat split; try exact I; lia. }
          assert (SK18 : A2P.scrkA F m18).
          { eapply (A2P.scrkA_munchA F m17 m18 _ SK17 MU18 WM18 S1Z S1M8); cbn [disjoint_from].
            - clear - SEPB SHS1 FRS1 SHF0. repeat split; try exact I; lia.
            - rewrite (MA.shadow_of_div (ac_s1 F)). rewrite SHF. unfold SHB.
              clear - FBK FSZ FRB FR1128 ALO' LOS' ES1 AL S1T47 IMG0. Z.div_mod_to_equations. repeat split; try exact I; lia. }
          assert (BAND18 : forall A cs, ((ac_fr F + 32 <= A /\ A + Z.of_nat (cells_size cs) <= ac_fr F + 480)
                              \/ (shadow_of (ac_fr F) + 4 <= A /\ A + Z.of_nat (cells_size cs) <= shadow_of (ac_fr F) + 60)) ->
                              disjoint_from [(shadow_of (ac_fr F) + 16, shadow_of (ac_fr F) + 17); (shadow_of (ac_fr F) + 18, shadow_of (ac_fr F) + 19)]
                                A (Z.of_nat (cells_size cs)) ->
                              rw_cells psegs m14 A cs -> rw_cells psegs m18 A cs).
          { intros A cs HA D R. eapply rw_cells_transport; [exact (BANDm A cs HA R)| exact MU18| exact WM18| exact D]. }
          assert (BAND18J : exists j, rw_cells psegs m18 (ac_fr F + 32) [CB 448 j]).
          { eapply (band_join4 m18 (ac_fr F + 32) jb0 (C4 (wz pend)) jb2 (C4 (wz pbits)) jb4); [reflexivity| reflexivity| | | | |].
            - apply BAND18; [left; cbn [cells_size csize]; clear; lia| cbn [disjoint_from cells_size csize Nat.add];
                             clear - SEPB; repeat split; try exact I; lia| exact BA0_14].
            - replace (ac_fr F + 32 + 96) with (ac_fr F + 128) by (clear; lia).
              apply BAND18; [left; cbn [cells_size csize]; clear; lia| cbn [disjoint_from cells_size csize Nat.add];
                             clear - SEPB; repeat split; try exact I; lia| exact PP14].
            - apply BAND18; [left; cbn [cells_size csize]; clear; lia| cbn [disjoint_from cells_size csize Nat.add];
                             clear - SEPB; repeat split; try exact I; lia| exact BA2_14].
            - replace (ac_fr F + 32 + 112) with (ac_fr F + 144) by (clear; lia).
              apply BAND18; [left; cbn [cells_size csize]; clear; lia| cbn [disjoint_from cells_size csize Nat.add];
                             clear - SEPB; repeat split; try exact I; lia| exact PB14].
            - apply BAND18; [left; cbn [cells_size csize]; clear; lia| cbn [disjoint_from cells_size csize Nat.add];
                             clear - SEPB; repeat split; try exact I; lia| exact BA4_14]. }
          assert (E248 : Z_to_bv 8 (-8) = Z_to_bv 8 248) by (apply bv_eq; vm_compute; reflexivity).
          rewrite E248 in SH16_18, SH18_18.
          assert (SHB18 : rw_cells psegs m18 (shadow_of (ac_fr F) + 4) SF.fkband_cells).
          { apply shband_join4; [| exact SH16_18| | exact SH18_18|].
            - apply BAND18; [right; change (cells_size (firstn 12 SF.fkband_cells)) with 12%nat; clear; lia|
                             change (cells_size (firstn 12 SF.fkband_cells)) with 12%nat; cbn [disjoint_from]; clear; repeat split; try exact I; lia|
                             exact SB0_14].
            - apply BAND18; [right; change (cells_size (firstn 1 (skipn 13 SF.fkband_cells))) with 1%nat; clear; lia|
                             change (cells_size (firstn 1 (skipn 13 SF.fkband_cells))) with 1%nat; cbn [disjoint_from]; clear; repeat split; try exact I; lia|
                             exact SB17_14].
            - apply BAND18; [right; change (cells_size (skipn 15 SF.fkband_cells)) with 41%nat; clear; lia|
                             change (cells_size (skipn 15 SF.fkband_cells)) with 41%nat; cbn [disjoint_from]; clear; repeat split; try exact I; lia|
                             exact SB19_14]. }
          pose proof (pscratchA_of4 F m18 SK18 BAND18J SHB18) as PSC18.
          assert (PRA18 : presFA AI F (winArmA F) m m18).
          { apply (BA.presFA_band_closeA AI F m m18 AOKs).
            eapply (LF.presFA_trans AI); [exact PRA14|].
            eapply (LF.presFA_trans AI); [exact (LF.presFA_widen AI F _ _ m14 mk WVA PRk)|].
            eapply (LF.presFA_trans AI); [exact (LF.presFA_widen AI F _ _ mk mm WVA PRm)|].
            eapply (LF.presFA_trans AI).
            { eapply (LF.presFA_widen AI F); [| exact PR17]. intros x. apply WCU. subst W17.
              repeat (apply Forall_cons; [cbn [fst snd]; clear - PVS1 PVLO ALO' LOS' ES1; lia|]); apply Forall_nil. }
            exact (BA.presFA_bandA AI F RNGm sm LAk LBLk mm m17 m18 _ HPm AOKs MU18 WM18 WSBAND). }
          assert (FPK18 : AFpZone.fpk (ac_L F) RNG RNGm).
          { eapply AFpZone.fpk_trans; [exact FPLE2|]. eapply AFpZone.fpk_trans; [exact FPLE3|].
            eapply AFpZone.fpk_trans; [exact FPKk| exact FPLEm]. }
          (* ==== the accounting tail +0x35e4 (s4 = rc != 0): the arm's post, by ACCT ==== *)
          assert (RCOK : forall r, ZArmsD.rc_okZ r = Z.min (if r =? 0 then 0 else 1) 2).
          { intros r. unfold ZArmsD.rc_okZ. replace (r =? Z_OK) with (r =? 0) by reflexivity. destruct (r =? 0); reflexivity. }
          eapply (acct_exit4 F RNG RNGm d dm m m18 sm cm (if zr_rc zr =? 0 then 0 else 1) (ZArmsD.rc_okZ (zr_rc zr)));
            [destruct (zr_rc zr =? 0); clear; lia| exact (RCOK (zr_rc zr))| exact FPK18|].
          unfold AP.acct_preA.
          refine (conj AOK (conj ES1 (conj S1T (conj FPm (conj NOK (conj NLE (conj NSK (conj _ (conj _ (conj MC18 (conj PSL18 (conj PSC18
                    (conj PRA18 (conj DIm (conj _ FRMm))))))))))))))); [rewrite RCOK; destruct (zr_rc zr =? 0); clear; lia| cbn; clear; lia|].
          eapply (K25.mf_arm_frame (7 + jk + 1)); [exact MFm|
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX;
            clear - JK; lia].
  Qed.

  (**      cut (                     ): a tail of dparams_AU4 as one Section lemma, its statement the context and goal
      printed at the cut (cut down to what the tail and the goal name), so the core's Qed does not re-check it *)
  Lemma tail4_m14 :
    forall (F : actxA),
    forall (RNG : ExecF.footprint),
    forall (d : dstate AsanCtrl.aptr zt zobj),
    forall (s : PStateA),
    forall (s0 : bv 64),
    forall (fc : bv 32),
    forall (m : forall _ : bv 64, option (bv 8)),
    forall (AOK : actx_okA F),
    forall (ES1 : eq (ac_s1 F) (ac_sp F)),
    forall (S1T : Z.le (Z.add (ac_s1 F) 536) (ABase.al_top (ac_L F))),
    forall (c : vmc),
    forall (ROOM0 : arm_room d),
    forall (NOK : Z.lt (d_n_ok d) (d_budget d)),
    forall (NLE : Z.lt (d_n_liberr d) (d_budget d)),
    forall (NSK : Z.lt (d_n_skip d) (d_budget d)),
    forall (A32 : eq (Z.modulo (ac_sp F) 32) 0),
    forall (LOS : Z.le (Z.add (ac_lo F) 131072) (ac_sp F)),
    forall (SMF3x : FrameOccA.sm_free (ac_L F) (ac_fk F) 3),
    forall (SMF0 : FrameOccA.sm_free (ac_L F) (ac_fk F) 0),
    forall (AOKs : actx_siteA F),
    forall (AL : Z.le 140735332483072 ATOP),
    forall (AH : Z.le ATOP 140737479966720),
    forall (V : VAT psegs m (V_A F) c),
    forall (S1T47 : Z.le (Z.add (ac_s1 F) 536) (Z.pow 2 47)),
    forall (m1 : forall _ : bv 64, option (bv 8)),
    forall (C1 : rw_cells psegs m1 (Z.add (ac_s1 F) 360) (cons (C8 (Z_to_bv 64 (Z.of_N 4))) nil)),
    forall (PR01 : presFA AI F (fun a : Z => or (winVA F a) (and (not (eq (Z.add (ac_s1 F) 360) 0)) (and (Z.le (Z.add (ac_s1 F) 360) a) (Z.lt a (Z.add (Z.add (ac_s1 F) 360) 8))))) m m1),
    forall (slot : N),
    forall (hnv : Z),
    forall (d2 : dstate AsanCtrl.aptr zt zobj),
    forall (st2 : PStateA),
    forall (RNG2 : ExecF.footprint),
    forall (FPLE2 : AFpZone.fpk (ac_L F) RNG RNG2),
    forall (pv : Z),
    forall (SLT : N.lt slot 16),
    forall (b0 : Z),
    forall (b1 : Z),
    forall (S1 : eq (fst (A_hsiteS.u8DA (L5.u5_dsA d2 1))) b1),
    forall (SEP : Z.le (Z.add (Z.add (ac_fr F) 480) 648) (ac_s1 F)),
    forall (S1L4 : Z.le 0 (ac_s1 F)),
    forall (S18_4 : eq (Z.modulo (ac_s1 F) 8) 0),
    forall (m5 : forall _ : bv 64, option (bv 8)),
    forall (NWs : forall (a : Z) (_ : and (Z.le (ac_s1 F) a) (Z.lt a (Z.add (ac_s1 F) 536))), not (winVA F a)),
    forall (NWv : forall (a : Z) (_ : and (Z.le (Z.add (ac_fr F) 32) a) (Z.lt a (Z.add (ac_fr F) 480))), not (winVA F a)),
    forall (PR15 : presFA AI F (WD.hnWinA F (Z.add (ac_s1 F) 504)) m1 m5),
    forall (C360_5 : rw_cells psegs m5 (Z.add (ac_s1 F) 360) (cons (C8 (Z_to_bv 64 (Z.of_N 4))) nil)),
    forall (LA5 LBL5 : list (prod (prod AsanCtrl.aptr Z) Z)),
    forall (HP5 : AMalloc_iface.AHEAP AI (ac_L F) RNG2 (psa_m st2) (app (map to_ablock (app (ac_lb F) (app LA5 LBL5))) (ac_fk F)) m5),
    forall (cf : Z),
    forall (FSZ : Z.le 1128 (BA.AF.fk_fsize cf)),
    forall (FBK : or (and (Z.le 6533120 (ac_fr F)) (Z.le (Z.add (ac_fr F) (BA.AF.fk_fsize cf)) 2147446784)) (and (Z.le 17594333495296 (ac_fr F)) (Z.le (Z.add (ac_fr F) (BA.AF.fk_fsize cf)) ATOP))),
    forall (KL5 : Z.lt 2147446784 (Z.add (shadow_of (ac_fr F)) 4)),
    forall (SH60 : Z.le (Z.add (shadow_of (ac_fr F)) 60) 17594333495296),
    forall (FR1128 : Z.le (Z.add (ac_fr F) 1128) ATOP),
    forall (ALO' : Z.le (Z.add ATOP 4096) (ac_lo F)),
    forall (LOS' : Z.le (Z.add (ac_lo F) 131072) (ac_sp F)),
    forall (SHF : eq (shadow_of (ac_fr F)) (Z.add (Z.div (ac_fr F) 8) SHB)),
    forall (jb0 jb2 jb4 : list (bv 8)),
    forall (BA0 : rw_cells psegs m5 (Z.add (ac_fr F) 32) (cons (CB 96 jb0) nil)),
    forall (BA2 : rw_cells psegs m5 (Z.add (Z.add (ac_fr F) 32) 100) (cons (CB 12 jb2) nil)),
    forall (BA4 : rw_cells psegs m5 (Z.add (Z.add (ac_fr F) 32) 116) (cons (CB 332 jb4) nil)),
    forall (SB0 : rw_cells psegs m5 (Z.add (shadow_of (ac_fr F)) 4) (firstn 12 ASpFrame.fkband_cells)),
    forall (SB17 : rw_cells psegs m5 (Z.add (shadow_of (ac_fr F)) 17) (firstn 1 (skipn 13 ASpFrame.fkband_cells))),
    forall (SB19 : rw_cells psegs m5 (Z.add (shadow_of (ac_fr F)) 19) (skipn 15 ASpFrame.fkband_cells)),
    forall (FRB : and (Z.le 0 (ac_fr F)) (Z.le (Z.add (ac_fr F) 2048) ATOP)),
    forall (SHF0 : Z.le 0 (shadow_of (ac_fr F))),
    forall (SEPB : or (Z.le (Z.add (shadow_of (ac_fr F)) 60) (Z.add (ac_fr F) 32)) (Z.le (Z.add (ac_fr F) 480) (Z.add (shadow_of (ac_fr F)) 4))),
    forall (SHS1 : Z.le (Z.add (shadow_of (ac_fr F)) 24) (ac_s1 F)),
    forall (IS1 : Z.le 6533120 (ac_s1 F)),
    forall (FRS1 : Z.le (Z.add (ac_fr F) 480) (ac_s1 F)),
    forall (IMG0 : Z.le 0 6533120),
    forall (W3BAND : BA.bandA F (cons (pair (Z.add (shadow_of (ac_fr F)) 16) (Z.add (shadow_of (ac_fr F)) 17)) (cons (pair (Z.add (ac_fr F) 128) (Z.add (Z.add (ac_fr F) 128) 4)) (cons (pair (Z.add (shadow_of (ac_fr F)) 18) (Z.add (shadow_of (ac_fr F)) 19)) (cons (pair (Z.add (ac_fr F) 144) (Z.add (Z.add (ac_fr F) 144) 4)) nil))))),
    forall (WSBAND : BA.bandA F (cons (pair (Z.add (shadow_of (ac_fr F)) 16) (Z.add (shadow_of (ac_fr F)) 17)) (cons (pair (Z.add (shadow_of (ac_fr F)) 18) (Z.add (shadow_of (ac_fr F)) 19)) nil))),
    forall (PV0 : Z.lt 0 pv),
    forall (PV8 : eq (Z.modulo pv 8) 0),
    forall (PVB : or (and (Z.le 6533120 pv) (Z.le (Z.add pv 112) 2147446784)) (and (Z.le (Z.add 17594333495296 16) pv) (Z.le (Z.add pv 112) ATOP))),
    forall (PVFR : or (Z.le (Z.add pv 112) (ac_fr F)) (Z.le (Z.add (ac_fr F) 1128) pv)),
    forall (m6 : forall _ : bv 64, option (bv 8)),
    forall (MU6 : munch (cons (pair (Z.add (shadow_of (ac_fr F)) 16) (Z.add (shadow_of (ac_fr F)) 17)) (cons (pair (Z.add (ac_fr F) 128) (Z.add (Z.add (ac_fr F) 128) 4)) (cons (pair (Z.add (shadow_of (ac_fr F)) 18) (Z.add (shadow_of (ac_fr F)) 19)) (cons (pair (Z.add (ac_fr F) 144) (Z.add (Z.add (ac_fr F) 144) 4)) nil)))) m5 m6),
    forall (WM6 : wmono psegs m5 m6),
    forall (ds' : deflate_state),
    forall (zr : ZRet),
    forall (c0 c1 : Z),
    let oc : Z := Z.modulo (Z.add c0 (Z.mul 256 c1)) 16385 in
    forall (pend pbits : Z),
    forall (m7 : forall _ : bv 64, option (bv 8)),
    forall (PR67 : presFA AI F (winVA F) m6 m7),
    forall (SK7 : A2P.scrkA F m7),
    forall (sj0 : list (bv 8)),
    forall (w152 w232 : bv 64),
    forall (SWJ0 : rw_cells psegs m7 (Z.add (ac_s1 F) 112) (cons (CB 40 sj0) nil)),
    forall (SW152 : rw_cells psegs m7 (Z.add (ac_s1 F) 152) (cons (C8 w152) nil)),
    forall (SW232 : rw_cells psegs m7 (Z.add (ac_s1 F) 232) (cons (C8 w232) nil)),
    forall (A2' : Z),
    forall (SOR7 : and (Z.le 0 (Z.add A2' 16)) (Z.lt (Z.add A2' 16) (Z.pow 2 64))),
    forall (PVH : Z.le (Z.add pv 112) (Z.pow 2 47)),
    forall (PVS1 : Z.le (Z.add pv 112) (ac_s1 F)),
    forall (PVSH32 : or (Z.le (Z.add (Z.add (Z.shiftr (Z.add pv 32) 3) SHB) 1) (Z.add pv 24)) (Z.le (Z.add pv 40) (Z.add (Z.shiftr (Z.add pv 32) 3) SHB))),
    forall (m8 : forall _ : bv 64, option (bv 8)),
    let W8 : list (prod Z Z) := cons (pair pv (Z.add pv 8)) (cons (pair (Z.add pv 8) (Z.add pv 12)) (cons (pair (Z.add (ac_s1 F) 160) (Z.add (ac_s1 F) 168)) (cons (pair (Z.add (ac_s1 F) 168) (Z.add (ac_s1 F) 176)) (cons (pair (Z.add pv 24) (Z.add pv 32)) nil)))) in
    forall (MU8 : munch W8 m7 m8),
    forall (WM8 : wmono psegs m7 m8),
    forall (SW160_8 : rw_cells psegs m8 (Z.add (ac_s1 F) 160) (cons (C8 (Z_to_bv 64 (Z.add (Z.shiftr (Z.add pv 24) 3) SHB))) nil)),
    forall (SW168_8 : rw_cells psegs m8 (Z.add (ac_s1 F) 168) (cons (C8 (Z_to_bv 64 (Z.add pv 24))) nil)),
    forall (PR78 : presFA AI F (fun a : Z => or (winVA F a) (ex (fun iv : prod Z Z => and (In iv W8) (and (Z.le (ac_sp F) (fst iv)) (and (Z.le (fst iv) a) (Z.lt a (snd iv))))))) m7 m8),
    let W10 : list (prod Z Z) := cons (pair (Z.add (V_A F) 16) (Z.add (V_A F) 24)) (cons (pair (Z.sub (ac_sp F) 16) (ac_sp F)) nil) in
    forall (m10 : forall _ : bv 64, option (bv 8)),
    forall (LA8 LBL8 : list (prod (prod AsanCtrl.aptr Z) Z)),
    forall (HP8 : AMalloc_iface.AHEAP AI (ac_L F) RNG2 (psa_m st2) (app (map to_ablock (app (ac_lb F) (app LA8 LBL8))) (ac_fk F)) m8),
    forall (OCR : and (Z.le 0 oc) (Z.le oc 16384)),
    forall (MU810 : munch W10 m8 m10),
    forall (WM810 : wmono psegs m8 m10),
    forall (HW10 : Forall (ArmTopKitA.VSw F) W10),
    forall (DJW10 : forall (A n : Z) (_ : or (Z.le (Z.add A n) (V_A F)) (Z.le (Z.add (V_A F) A_V_SIZE) A)) (_ : or (Z.le (Z.add A n) (Z.sub (ac_sp F) 16)) (Z.le (ac_sp F) A)), disjoint_from W10 A n),
    forall (m11 : forall _ : bv 64, option (bv 8)),
    let W11 : list (prod Z Z) := cons (pair (Z.add (ac_s1 F) 232) (Z.add (ac_s1 F) 240)) (cons (pair (Z.add (ac_s1 F) 152) (Z.add (ac_s1 F) 160)) (cons (pair (Z.add pv 32) (Z.add pv 36)) nil)) in
    forall (MU11 : munch W11 m10 m11),
    forall (WM11 : wmono psegs m10 m11),
    forall (SW232_11 : rw_cells psegs m11 (Z.add (ac_s1 F) 232) (cons (C8 (Z_to_bv 64 (Z.add pv 32))) nil)),
    forall (SW152_11 : rw_cells psegs m11 (Z.add (ac_s1 F) 152) (cons (C8 (Z_to_bv 64 (Z.add (Z.shiftr (Z.add pv 32) 3) SHB))) nil)),
    forall (PR1011 : presFA AI F (fun a : Z => or (winVA F a) (ex (fun iv : prod Z Z => and (In iv W11) (and (Z.le (ac_sp F) (fst iv)) (and (Z.le (fst iv) a) (Z.lt a (snd iv))))))) m10 m11),
    forall (m12 : forall _ : bv 64, option (bv 8)),
    forall (RCR : and (Z.le (Z.opp (Z.pow 2 31)) (zr_rc zr)) (Z.lt (zr_rc zr) (Z.pow 2 31))),
    forall (OLEN : Z.le (zlength (zr_output zr)) oc),
    forall (OBY : Forall (fun b : Z => and (Z.le 0 b) (Z.lt b 256)) (zr_output zr)),
    forall (PR1112 : presFA AI F (winVA F) m11 m12),
    forall (BANDC : forall (A : Z) (cs : list cell) (_ : or (and (Z.le (Z.add (ac_fr F) 32) A) (Z.le (Z.add A (Z.of_nat (cells_size cs))) (Z.add (ac_fr F) 480))) (and (Z.le (Z.add (shadow_of (ac_fr F)) 4) A) (Z.le (Z.add A (Z.of_nat (cells_size cs))) (Z.add (shadow_of (ac_fr F)) 60)))) (_ : rw_cells psegs m6 A cs), rw_cells psegs m12 A cs),
    forall (SH16_12 : rw_cells psegs m12 (Z.add (shadow_of (ac_fr F)) 16) (cons (Cells.C1 (Z_to_bv 8 4)) nil)),
    forall (SH18_12 : rw_cells psegs m12 (Z.add (shadow_of (ac_fr F)) 18) (cons (Cells.C1 (Z_to_bv 8 4)) nil)),
    forall (m13 : forall _ : bv 64, option (bv 8)),
    forall (PP13 : rw_cells psegs m13 (Z.add (ac_fr F) 128) (cons (C4 (Z_to_bv 64 pend)) nil)),
    forall (PB13 : rw_cells psegs m13 (Z.add (ac_fr F) 144) (cons (C4 (Z_to_bv 64 pbits)) nil)),
    forall (PR1213 : presFA AI F (fun a : Z => or (and (Z.le (Z.add (ac_fr F) 128) a) (Z.lt a (Z.add (Z.add (ac_fr F) 128) 4))) (and (Z.le (Z.add (ac_fr F) 144) a) (Z.lt a (Z.add (Z.add (ac_fr F) 144) 4)))) m12 m13),
    let W13 : list (prod Z Z) := cons (pair (Z.add (ac_fr F) 128) (Z.add (Z.add (ac_fr F) 128) 4)) (cons (pair (Z.add (ac_fr F) 144) (Z.add (Z.add (ac_fr F) 144) 4)) (cons (pair (ac_lo F) (ac_sp F)) nil)) in
    forall (MU13 : munch W13 m12 m13),
    forall (WM13 : wmono psegs m12 m13),
    forall (SP16 : eq (Z.modulo (ac_sp F) 16) 0),
    forall (SPN : Z.le (Z.add (Z.sub (ac_sp F) ARM_STACK_A) NS.NOTE_STACK_A) (ac_sp F)),
    forall (st3 : PStateA),
    forall (RNG3 : ExecF.footprint),
    forall (FPLE3 : AFpZone.fpk (ac_L F) RNG2 RNG3),
    forall (nw0 nw1 nw2 ne0 ne1 ne2 ne3 ne4 ne5 ne6 ne7 nw3 nw4 nw5 nw6 : bv 64),
    forall (FR3 : bvmap 5 (bv 64)),
    forall (fc3 : bv 32),
    forall (m14 : forall _ : bv 64, option (bv 8)),
    forall (FRM14 : frm0 fc3),
    forall (d13 : dstate AsanCtrl.aptr zt zobj),
    forall (c13 : vmc),
    forall (MC14 : MemInvAc (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA) LibRepA.hpA AI glob_shzA F RNG3 d13 st3 m14 c13),
    forall (PR1314 : presFA AI F (winVA F) m13 m14),
    forall (NTH13 : eq (nthN slot (DSt.d_h d13) h_empty) {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hnv DEF_USED |}),
    forall (PWS13 : eq (nthN slot (pws c13) 0) pv),
    forall (OB13 : Z.lt (Z.add (DSt.d_out_bytes d13) (Z.mul 239 2)) (Z.pow 2 63)),
    forall (DI13 : dinv d13),
    forall (MF013 : K25.mf (Z.add 6 1) d d13),
    forall (FP3 : fpA F RNG3),
    forall (PVLO : Z.le (Z.add pv 112) (ac_lo F)),
    forall (CV14 : rw_cells psegs m14 (Z.add pv 32) (cons (C4 (Z_to_bv 64 (Z.sub oc (zlength (zr_output zr))))) nil)),
    forall (S1C14 : forall (A : Z) (cs : list cell) (_ : rw_cells psegs m11 A cs) (_ : Z.le (ac_s1 F) A) (_ : Z.le (Z.add A (Z.of_nat (cells_size cs))) (Z.add (ac_s1 F) 536)), rw_cells psegs m14 A cs),
    forall (W811 : forall (A : Z) (cs : list cell) (_ : rw_cells psegs m8 A cs) (_ : Z.le (Z.add (ac_s1 F) 160) A) (_ : Z.le (Z.add A (Z.of_nat (cells_size cs))) (Z.add (ac_s1 F) 232)), rw_cells psegs m11 A cs),
    forall (SW152_14 : rw_cells psegs m14 (Z.add (ac_s1 F) 152) (cons (C8 (Z_to_bv 64 (Z.add (Z.shiftr (Z.add pv 32) 3) SHB))) nil)),
    forall (SW232_14 : rw_cells psegs m14 (Z.add (ac_s1 F) 232) (cons (C8 (Z_to_bv 64 (Z.add pv 32))) nil)),
    forall (SW160_14 : rw_cells psegs m14 (Z.add (ac_s1 F) 160) (cons (C8 (Z_to_bv 64 (Z.add (Z.shiftr (Z.add pv 24) 3) SHB))) nil)),
    forall (SW168_14 : rw_cells psegs m14 (Z.add (ac_s1 F) 168) (cons (C8 (Z_to_bv 64 (Z.add pv 24))) nil)),
    forall (PSL14 : pslotsA F m14),
    forall (S424_14 : rw_cells psegs m14 (Z.add (ac_s1 F) 424) (cons (C8 (Z_to_bv 64 SF.A_SCO_BASE)) nil)),
    forall (SO14 : rw_cells psegs m14 AddrAU.d_sc_out (cons (C8 (Z_to_bv 64 (Z.add A2' 16))) nil)),
    forall (OLEN' : and (Z.le 0 (zlength (zr_output zr))) (Z.le (zlength (zr_output zr)) 16384)),
    forall (OUT14 : bytes_at psegs m14 (Z.add A2' 16) (to_bytes (zr_output zr))),
    forall (SHZ32_14 : u8ro psegs m14 (shadow_of (Z.add pv 32)) (cons (Z_to_bv 8 0) nil)),
    forall (RS152_3 : EX.rng RNG3 (Z.add (ac_s1 F) 152) 8),
    forall (RS232_3 : EX.rng RNG3 (Z.add (ac_s1 F) 232) 8),
    forall (RS160_3 : EX.rng RNG3 (Z.add (ac_s1 F) 160) 8),
    forall (RS168_3 : EX.rng RNG3 (Z.add (ac_s1 F) 168) 8),
    forall (RS424_3 : EX.rng RNG3 (Z.add (ac_s1 F) 424) 8),
    forall (RP32_3 : EX.rng RNG3 (Z.add pv 32) 4),
    forall (RSCO3 : EX.rng RNG3 AddrAU.d_sc_out 8),
    forall (RSV32_3 : EX.rng RNG3 (Z.add (Z.shiftr (Z.add pv 32) 3) SHB) 1),
    ImplA.implMDA RNG3 (bindD match zr_output zr with | nil => ret tt | cons z0 l => zreport psa_so set_so_psa (DslBytes.s "  out") (zr_rc zr) (cons z0 l) end (fun _ : unit => bindD (ZArmsGen.note_msg psa_so set_so_psa (zr_strm zr)) (fun _ : unit => ret (ZArmsD.rc_okZ (zr_rc zr)))) d13) st3 (fun (r : prod Z (dstate AsanCtrl.aptr zt zobj)) (s' : PStateA) (RNG' : ExecF.footprint) (ms' : machine_state) => ImplA.implMDA RNG' (accountD (Z.of_N 4) (fst r) (snd r)) s' (fun (r0 : prod unit (dstate AsanCtrl.aptr zt zobj)) (s'0 : PStateA) (RNG'0 : ExecF.footprint) (ms'0 : machine_state) => and (AFpZone.fpk (ac_L F) RNG RNG'0) (arm_postA (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA) LibRepA.hpA AI glob_shzA F 4 d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP_A) s0 r0 s'0 RNG'0 ms'0)) ms') (MS (mkR (Z_to_bv 64 W4.AU4_RET_NOTE) (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP_A) nw0 nw1 nw2 s0 (Z_to_bv 64 (ac_s1 F)) ne0 ne1 ne2 ne3 ne4 ne5 ne6 ne7 (Z_to_bv 64 pv) (Z_to_bv 64 (zr_rc zr)) (Z_to_bv 64 (Z.add (ac_fr F) 128)) (Z_to_bv 64 (Z.modulo (Z.add c0 (Z.mul 256 c1)) 16385)) (Z_to_bv 64 (Z.sub (Z.modulo b0 11) 1)) (Z_to_bv 64 (shadow_of (ac_fr F))) (Z_to_bv 64 (Z.modulo b1 5)) (Z_to_bv 64 (Z.add (ac_fr F) 144)) (Z_to_bv 64 (V_A F)) (Z_to_bv 64 (Z.add (V_A F) 576)) nw3 nw4 nw5 nw6) FR3 (ret_pc (Z_to_bv 64 W4.AU4_RET_NOTE)) fc3 None m14 (seg_rom psegs)).
  Proof.
    intros F RNG d s s0 fc m AOK ES1 S1T c ROOM0 NOK NLE NSK A32 LOS SMF3x SMF0 AOKs AL AH V S1T47 m1 C1 PR01 slot hnv d2 st2 RNG2 FPLE2 pv SLT b0 b1 S1 SEP S1L4 S18_4 m5 NWs NWv PR15 C360_5 LA5 LBL5 HP5 cf FSZ FBK KL5 SH60 FR1128 ALO' LOS' SHF jb0 jb2 jb4 BA0 BA2 BA4 SB0 SB17 SB19 FRB SHF0 SEPB SHS1 IS1 FRS1 IMG0 W3BAND WSBAND PV0 PV8 PVB PVFR m6 MU6 WM6 ds' zr c0 c1 oc pend pbits m7 PR67 SK7 sj0 w152 w232 SWJ0 SW152 SW232 A2' SOR7 PVH PVS1 PVSH32 m8 W8 MU8 WM8 SW160_8 SW168_8 PR78 W10 m10 LA8 LBL8 HP8 OCR MU810 WM810 HW10 DJW10 m11 W11 MU11 WM11 SW232_11 SW152_11 PR1011 m12 RCR OLEN OBY PR1112 BANDC SH16_12 SH18_12 m13 PP13 PB13 PR1213 W13 MU13 WM13 SP16 SPN st3 RNG3 FPLE3 nw0 nw1 nw2 ne0 ne1 ne2 ne3 ne4 ne5 ne6 ne7 nw3 nw4 nw5 nw6 FR3 fc3 m14 FRM14 d13 c13 MC14 PR1314 NTH13 PWS13 OB13 DI13 MF013 FP3 PVLO CV14 S1C14 W811 SW152_14 SW232_14 SW160_14 SW168_14 PSL14 S424_14 SO14 OLEN' OUT14 SHZ32_14 RS152_3 RS232_3 RS160_3 RS168_3 RS424_3 RP32_3 RSCO3 RSV32_3.
        (* ---- the arm's frame at m14, for the exit: the presFA chain from the entry, the scratch words, the band parts, the
                op word at s1 + 360 ---- *)
        assert (WVA : forall x, winVA F x -> BA.winArmShA F x) by (intros x X; left; left; exact X).
        assert (WCU : forall (W : list (Z * Z)) x,
                   Forall (fun iv : Z * Z => snd iv <= ac_sp F \/ (ac_s1 F + 112 <= fst iv /\ snd iv <= ac_s1 F + 176)
                                             \/ (ac_s1 F + 232 <= fst iv /\ snd iv <= ac_s1 F + 240)) W ->
                   (winVA F x \/ exists iv, In iv W /\ ac_sp F <= fst iv /\ fst iv <= x < snd iv) -> BA.winArmShA F x).
        { intros W x FW [X|(iv & IN & H1 & H2)]; [left; left; exact X|].
          rewrite Forall_forall in FW. destruct (FW iv IN) as [Y|[Y|Y]].
          - exfalso; clear - Y H1 H2; lia.
          - left; right; left. unfold SF.A_SCR1. clear - Y H2; lia.
          - left; right; right; left. unfold SF.A_SCR2. clear - Y H2; lia. }
        assert (PRA5 : presFA AI F (BA.winArmShA F) m m5).
        { eapply (LF.presFA_trans AI).
          - eapply (LF.presFA_widen AI F); [| exact PR01].
            intros x [X|[_ X]]; [left; left; exact X| left; right; right; right; left; unfold SF.A_SCR3; clear - X; lia].
          - eapply (LF.presFA_widen AI F); [| exact PR15].
            intros x [X|[_ X]]; [left; left; exact X| left; right; right; right; right; left; unfold SF.A_SCR4; clear - X; lia]. }
        assert (PR810 : presFA AI F (winVA F) m8 m10).
        { apply (MA.presF_armA AI F RNG2 st2 LA8 LBL8 m8 m10 W10 [] HP8 AOKs MU810 WM810
                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.VS_warm F _ HW10)). intros iv []. }
        assert (PRA14 : presFA AI F (BA.winArmShA F) m m14).
        { eapply (LF.presFA_trans AI); [exact PRA5|].
          eapply (LF.presFA_trans AI); [exact (BA.presFA_bandA AI F RNG2 st2 LA5 LBL5 m5 m5 m6 _ HP5 AOKs MU6 WM6 W3BAND)|].
          eapply (LF.presFA_trans AI); [exact (LF.presFA_widen AI F _ _ m6 m7 WVA PR67)|].
          eapply (LF.presFA_trans AI).
          { eapply (LF.presFA_widen AI F); [| exact PR78]. intros x. apply WCU. subst W8.
            repeat (apply Forall_cons; [cbn [fst snd]; clear - PVS1 PVLO ALO' LOS' ES1; lia|]); apply Forall_nil. }
          eapply (LF.presFA_trans AI); [exact (LF.presFA_widen AI F _ _ m8 m10 WVA PR810)|].
          eapply (LF.presFA_trans AI).
          { eapply (LF.presFA_widen AI F); [| exact PR1011]. intros x. apply WCU. subst W11.
            repeat (apply Forall_cons; [cbn [fst snd]; clear - PVS1 PVLO ALO' LOS' ES1; lia|]); apply Forall_nil. }
          eapply (LF.presFA_trans AI); [exact (LF.presFA_widen AI F _ _ m11 m12 WVA PR1112)|].
          eapply (LF.presFA_trans AI); [| exact (LF.presFA_widen AI F _ _ m13 m14 WVA PR1314)].
          eapply (LF.presFA_widen AI F); [| exact PR1213].
          intros x [X|X]; left; right; right; right; right; right; unfold SF.A_TR_LOCALS; clear - X; lia. }
        (* the scratch words (scrkA) from m7 to m14 *)
        assert (S1M8 : ac_s1 F mod 8 = 0) by (rewrite ES1; clear - A32; Z.div_mod_to_equations; lia).
        assert (S1Z : 0 <= ac_s1 F) by (clear - IS1 IMG0; lia).
        assert (SHS1x : shadow_of (ac_s1 F) + 68 <= ac_lo F /\ (pv + 112 <= shadow_of (ac_s1 F) \/ shadow_of (ac_s1 F) + 68 <= pv)
                        /\ shadow_of (ac_s1 F) + 68 <= ac_s1 F
                        /\ (ac_fr F + 1128 <= shadow_of (ac_s1 F) \/ shadow_of (ac_s1 F) + 68 <= ac_fr F + 32)).
        { pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
          rewrite (MA.shadow_of_div (ac_s1 F)). unfold SHB.
          clear - PVB FBK FSZ FRB FR1128 ALO' LOS' ES1 AL AR S1T47 IMG0. Z.div_mod_to_equations. lia. }
        assert (SWJ0_8 : rw_cells psegs m8 (ac_s1 F + 112) [CB 40 sj0]).
        { eapply rw_cells_transport; [exact SWJ0| exact MU8| exact WM8|]. subst W8. cbn [disjoint_from cells_size csize Nat.add].
          clear - PVS1. repeat split; try exact I; lia. }
        assert (SW152_8 : rw_cells psegs m8 (ac_s1 F + 152) [C8 w152]).
        { eapply rw_cells_transport; [exact SW152| exact MU8| exact WM8|]. subst W8. cbn [disjoint_from cells_size csize Nat.add].
          clear - PVS1. repeat split; try exact I; lia. }
        assert (SW232_8 : rw_cells psegs m8 (ac_s1 F + 232) [C8 w232]).
        { eapply rw_cells_transport; [exact SW232| exact MU8| exact WM8|]. subst W8. cbn [disjoint_from cells_size csize Nat.add].
          clear - PVS1. repeat split; try exact I; lia. }
        assert (SK8 : A2P.scrkA F m8).
        { eapply (scrkA_wr4 F m7 m8 W8 sj0 (C8 w152) (C8 (wz (Z.shiftr (pv + 24) 3 + SHB))) (C8 (wz (pv + 24))) (C8 w232)); [exact SK7| exact MU8| exact WM8| exact S1Z| exact S1M8| | | reflexivity| reflexivity| reflexivity| reflexivity
                                          | exact SWJ0_8| exact SW152_8| exact SW160_8| exact SW168_8| exact SW232_8];
            subst W8; cbn [disjoint_from]; clear - PVS1 SHS1x; repeat split; try exact I; lia. }
        assert (SK10 : A2P.scrkA F m10).
        { eapply (A2P.scrkA_munchA F m8 m10 W10 SK8 MU810 WM810 S1Z S1M8); subst W10; cbn [disjoint_from];
            clear - SEP ES1 SHS1x FR1128 ALO' LOS'; unfold V_A, A_V_OFF, A_V_SIZE in *; repeat split; try exact I; lia. }
        assert (SWJ0_11 : rw_cells psegs m11 (ac_s1 F + 112) [CB 40 sj0]).
        { eapply rw_cells_transport; [| exact MU11| exact WM11| subst W11; cbn [disjoint_from cells_size csize Nat.add]; clear - PVS1; repeat split; try exact I; lia].
          eapply rw_cells_transport; [exact SWJ0_8| exact MU810| exact WM810| apply DJW10; cbn [cells_size csize Nat.add]; clear - SEP ES1;
            unfold V_A, A_V_OFF, A_V_SIZE in *; lia]. }
        pose proof (W811 _ _ SW160_8 ltac:(clear; lia) ltac:(cbn [cells_size csize Nat.add]; clear; lia)) as SW160_11.
        pose proof (W811 _ _ SW168_8 ltac:(clear; lia) ltac:(cbn [cells_size csize Nat.add]; clear; lia)) as SW168_11.
        assert (SK11 : A2P.scrkA F m11).
        { eapply (scrkA_wr4 F m10 m11 W11 sj0 (C8 (wz (Z.shiftr (pv + 32) 3 + SHB))) (C8 (wz (Z.shiftr (pv + 24) 3 + SHB))) (C8 (wz (pv + 24)))
                    (C8 (wz (pv + 32)))); [exact SK10| exact MU11| exact WM11| exact S1Z| exact S1M8| | | reflexivity| reflexivity| reflexivity| reflexivity
                                            | exact SWJ0_11| exact SW152_11| exact SW160_11| exact SW168_11| exact SW232_11];
            subst W11; cbn [disjoint_from]; clear - PVS1 SHS1x; repeat split; try exact I; lia. }
        pose proof (scrkA_presFA4 AI F (winVA F) m11 m12 AOK ES1 S1T47 NWs PR1112 SK11) as SK12.
        assert (SK13 : A2P.scrkA F m13).
        { eapply (A2P.scrkA_munchA F m12 m13 W13 SK12 MU13 WM13 S1Z S1M8); subst W13; cbn [disjoint_from];
            clear - SHS1x ES1 FRS1; repeat split; try exact I; lia. }
        pose proof (scrkA_presFA4 AI F (winVA F) m13 m14 AOK ES1 S1T47 NWs PR1314 SK13) as SK14.
        (* the band parts and the shadow-band parts from m5 to m14 *)
        assert (B514 : forall A cs, ((ac_fr F + 32 <= A /\ A + Z.of_nat (cells_size cs) <= ac_fr F + 480)
                          \/ (shadow_of (ac_fr F) + 4 <= A /\ A + Z.of_nat (cells_size cs) <= shadow_of (ac_fr F) + 60)) ->
                          disjoint_from [(shadow_of (ac_fr F) + 16, shadow_of (ac_fr F) + 17); (ac_fr F + 128, ac_fr F + 128 + 4);
                                         (shadow_of (ac_fr F) + 18, shadow_of (ac_fr F) + 19); (ac_fr F + 144, ac_fr F + 144 + 4)]
                                        A (Z.of_nat (cells_size cs)) ->
                          disjoint_from W13 A (Z.of_nat (cells_size cs)) ->
                          rw_cells psegs m5 A cs -> rw_cells psegs m14 A cs).
        { intros A cs HA D6 D13 R.
          eapply (band_presFA4 AI F (winVA F) m13 m14); [exact AOK| exact NWv| exact PR1314| exact HA|].
          eapply rw_cells_transport; [| exact MU13| exact WM13| exact D13].
          apply (BANDC A cs HA). eapply rw_cells_transport; [exact R| exact MU6| exact WM6| exact D6]. }
        assert (BA0_14 : rw_cells psegs m14 (ac_fr F + 32) [CB 96 jb0]).
        { apply B514; [left; cbn [cells_size csize]; clear; lia| | | exact BA0]; try subst W13; cbn [disjoint_from cells_size csize Nat.add];
            clear - SEPB FR1128 ALO' AL; repeat split; try exact I; lia. }
        assert (BA2_14 : rw_cells psegs m14 (ac_fr F + 32 + 100) [CB 12 jb2]).
        { apply B514; [left; cbn [cells_size csize]; clear; lia| | | exact BA2]; try subst W13; cbn [disjoint_from cells_size csize Nat.add];
            clear - SEPB FR1128 ALO' AL; repeat split; try exact I; lia. }
        assert (BA4_14 : rw_cells psegs m14 (ac_fr F + 32 + 116) [CB 332 jb4]).
        { apply B514; [left; cbn [cells_size csize]; clear; lia| | | exact BA4]; try subst W13; cbn [disjoint_from cells_size csize Nat.add];
            clear - SEPB FR1128 ALO' AL; repeat split; try exact I; lia. }
        assert (SB0_14 : rw_cells psegs m14 (shadow_of (ac_fr F) + 4) (firstn 12 SF.fkband_cells)).
        { apply B514; [right; change (cells_size (firstn 12 SF.fkband_cells)) with 12%nat; clear; lia| | | exact SB0];
            try subst W13; change (cells_size (firstn 12 SF.fkband_cells)) with 12%nat; cbn [disjoint_from];
            clear - SEPB FR1128 ALO' AL SH60; repeat split; try exact I; lia. }
        assert (SB17_14 : rw_cells psegs m14 (shadow_of (ac_fr F) + 17) (firstn 1 (skipn 13 SF.fkband_cells))).
        { apply B514; [right; change (cells_size (firstn 1 (skipn 13 SF.fkband_cells))) with 1%nat; clear; lia| | | exact SB17];
            try subst W13; change (cells_size (firstn 1 (skipn 13 SF.fkband_cells))) with 1%nat; cbn [disjoint_from];
            clear - SEPB FR1128 ALO' AL SH60; repeat split; try exact I; lia. }
        assert (SB19_14 : rw_cells psegs m14 (shadow_of (ac_fr F) + 19) (skipn 15 SF.fkband_cells)).
        { apply B514; [right; change (cells_size (skipn 15 SF.fkband_cells)) with 41%nat; clear; lia| | | exact SB19];
            try subst W13; change (cells_size (skipn 15 SF.fkband_cells)) with 41%nat; cbn [disjoint_from];
            clear - SEPB FR1128 ALO' AL SH60; repeat split; try exact I; lia. }
        assert (SH16_14 : rw_cells psegs m14 (shadow_of (ac_fr F) + 16) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 (Z_to_bv 8 4)]).
        { eapply (band_presFA4 AI F (winVA F) m13 m14); [exact AOK| exact NWv| exact PR1314| right; cbn [cells_size csize]; clear; lia|].
          eapply rw_cells_transport; [exact SH16_12| exact MU13| exact WM13|]. subst W13. cbn [disjoint_from cells_size csize Nat.add].
          clear - SEPB FR1128 ALO' AL SH60; repeat split; try exact I; lia. }
        assert (SH18_14 : rw_cells psegs m14 (shadow_of (ac_fr F) + 18) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 (Z_to_bv 8 4)]).
        { eapply (band_presFA4 AI F (winVA F) m13 m14); [exact AOK| exact NWv| exact PR1314| right; cbn [cells_size csize]; clear; lia|].
          eapply rw_cells_transport; [exact SH18_12| exact MU13| exact WM13|]. subst W13. cbn [disjoint_from cells_size csize Nat.add].
          clear - SEPB FR1128 ALO' AL SH60; repeat split; try exact I; lia. }
        assert (PP14 : rw_cells psegs m14 (ac_fr F + 128) [C4 (wz pend)])
          by (eapply (band_presFA4 AI F (winVA F) m13 m14); [exact AOK| exact NWv| exact PR1314| left; cbn [cells_size csize]; clear; lia| exact PP13]).
        assert (PB14 : rw_cells psegs m14 (ac_fr F + 144) [C4 (wz pbits)])
          by (eapply (band_presFA4 AI F (winVA F) m13 m14); [exact AOK| exact NWv| exact PR1314| left; cbn [cells_size csize]; clear; lia| exact PB13]).
        (* the op word at s1 + 360 (want_def's hn store kept it) *)
        assert (C360_14 : rw_cells psegs m14 (ac_s1 F + 360) [C8 (wz (Z.of_N 4))]).
        { apply S1C14; [| clear; lia| cbn [cells_size csize]; clear - S1T47; lia].
          eapply rw_cells_transport; [| exact MU11| exact WM11| subst W11; cbn [disjoint_from cells_size csize Nat.add]; clear - PVS1; repeat split; try exact I; lia].
          eapply rw_cells_transport; [| exact MU810| exact WM810| apply DJW10; cbn [cells_size csize Nat.add]; clear - SEP ES1; unfold V_A, A_V_OFF, A_V_SIZE in *; lia].
          eapply rw_cells_transport; [| exact MU8| exact WM8| subst W8; cbn [disjoint_from cells_size csize Nat.add]; clear - PVS1; repeat split; try exact I; lia].
          eapply LF.rw_cells_presFA; [exact PR67| |].
          - intros a Ha. cbn [cells_size csize] in Ha. apply LF.aclient_stk; [clear - Ha ES1 S1T47; lia| apply NWs; clear - Ha; lia].
          - eapply rw_cells_transport; [exact C360_5| exact MU6| exact WM6|]. cbn [disjoint_from cells_size csize Nat.add].
            clear - SEPB SHS1 FRS1 SHF0. repeat split; try exact I; lia. }
        (* ==== THE TAIL from the note_msg call +0xdbc (both report branches): note_msg, the cursor clear, the skip, the
                accounting exit ==== *)
        match goal with |- ImplA.implMDA _ ((_ ;;; ?PR) _) _ ?KK _ => set (PRM := PR); set (KQ := KK) end.
        assert (TAIL : forall (dk : DS) (sk : PStateA) (mk : mem) (ck : vmc) (RNGk : EX.footprint) (FRk : bvmap 5 word) (fck : bv 32) (jk : Z)
                         (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x21 x28 x29 x30 x31 : word),
          frm0 fck -> MemInvAc LIBA HPA AI glob_shzA F RNGk dk sk mk ck -> AFpZone.fpk (ac_L F) RNG3 RNGk ->
          K25.mf (7 + jk) d dk -> 0 <= jk <= 1 -> dinv dk ->
          nthN slot (DSt.d_h dk) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hnv DEF_USED |} ->
          nthN slot (pws ck) 0 = pv -> presFA AI F (winVA F) m14 mk ->
          EX.evtF psegs RNGk (fun ms' => ImplA.implMDA RNGk (PRM dk) sk KQ ms')
            (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 s0 (wz (ac_s1 F)) x10 x11 x12 x13 x14 x15 x16 x17
                     (wz pv) (wz (zr_rc zr)) (wz (pv + 24)) x21 (wz (pv + 32)) (wz (shadow_of (ac_fr F)))
                     (wz (Z.shiftr (pv + 24) 3 + SHB)) (wz (Z.shiftr (pv + 32) 3 + SHB)) (wz (V_A F)) (wz (V_A F + 576)) x28 x29 x30 x31)
                FRk (wz W4.AU4_MSG) fck None mk (seg_rom psegs))).
        { (* CUT1-BEGIN *)
          exact (tail4_msg F RNG d s s0 fc m AOK ES1 S1T c ROOM0 NOK NLE NSK LOS SMF3x SMF0 AOKs AL AH V S1T47 m1 C1 slot hnv d2 RNG2 FPLE2 pv SLT b1 S1 S1L4 S18_4 NWs NWv cf FSZ FBK KL5 SH60 FR1128 ALO' LOS' SHF jb0 jb2 jb4 FRB SHF0 SEPB SHS1 FRS1 IMG0 WSBAND PV0 PV8 PVB PVFR ds' zr pend pbits PVH PVS1 PVSH32 RCR SP16 SPN RNG3 FPLE3 m14 FP3 PVLO PSL14 WVA WCU PRA14 S1M8 S1Z SHS1x SK14 BA0_14 BA2_14 BA4_14 SB0_14 SB17_14 SB19_14 SH16_14 SH18_14 PP14 PB14 C360_14).
          (* CUT1-END *) }
        apply ZA.implMDA_prefix.
        eapply W4.au4_s9 with (F := FR3) (fc := fc3) (S1 := ac_s1 F) (vA := V_A F) (pv := pv) (oc := oc)
                              (ao := oc - zlength (zr_output zr)) (sout := A2' + 16) (rcw := wz (zr_rc zr));
          first [ exact CV14 | exact SW152_14 | exact SW232_14 | exact SW168_14 | exact SW160_14 | exact S424_14 | exact SO14
                | exact SHZ32_14 | exact RS152_3 | exact RS232_3 | exact RS168_3 | exact RS160_3 | exact RP32_3 | exact RS424_3
                | exact RSCO3 | exact RSV32_3
                | (clear - OLEN' OLEN; unfold zlength in *; lia) | (clear - OCR; lia) | exact S1Z | exact PV0 | exact PVH | exact PV8 | exact SOR7 | idtac ].
        * (* no output: avail_out = oc, so the model's output is empty, and the tail *)
          intros GE.
          assert (EO : zr_output zr = []).
          { destruct (zr_output zr) as [|ob0 obs] eqn:EO; [reflexivity|]. exfalso. unfold zlength in GE. cbn [length] in GE. clear - GE; lia. }
          rewrite EO.
          eapply EX.evtF_cut.
          { eapply (TAIL d13 st3 m14 c13 RNG3 FR3 fc3 0);
              [exact FRM14| exact MC14| exact (AFpZone.fpk_refl _ _)| exact MF013| clear; lia| exact DI13| exact NTH13| exact PWS13|
               intros a _ _; split; [reflexivity| exact (fun X => X)]]. }
          intros ms' H. apply EX.evtF_done. apply HS.implMDA_bindD_cps. apply HS.implMDA_retD'. cbv beta.
          apply EX.evtF_done. cbn [snd]. exact H.
        * (* output: dsl_report(V, "  out", rc, sc_out, |out|) (        's report4A), then the tail *)
          intros LT.
          assert (ONE : exists ob0 obs, zr_output zr = ob0 :: obs).
          { destruct (zr_output zr) as [|ob0 obs] eqn:EO; [exfalso; unfold zlength in LT; cbn [length] in LT; clear - LT; lia| eauto]. }
          destruct ONE as (ob0 & obs & EO).
          replace (oc - (oc - zlength (zr_output zr))) with (zlength (zr_output zr)) by (clear; lia).
          rewrite EO in OUT14, OBY, OLEN' |- *.
          unfold W4.AU4_OUT.
          apply EX.evtF_done. cbv beta iota.
          apply HS.implMDA_bindD_cps.
          eapply IK.implMDA_mono.
          { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A04_tl.report4A;
              first [ exact RSITE | exact AOKs | exact FP3 | exact MC14 | exact SMF0 | exact SMF3x | exact SPN | exact SP16 | exact RCR
                    | exact SO14 | exact OUT14 | exact OBY | exact SOR7 | exact FRM14 | discriminate
                    | (rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2^64);
                       apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A04_tl.mod64_mod32_4)
                    | (clear - OLEN'; unfold zlength in OLEN'; lia) | (clear - OB13; lia) | (clear; lia) ]. }
          cbv beta. intros [ur dr] sr RNGr msr (FPLEr & POr).
          unfold NS.note_postA in POr.
          destruct POr as (rw0 & rw1 & rw2 & re0 & re1 & re2 & re3 & re4 & re5 & re6 & re7 & rw3 & rw4 & rw5 & rw6 & FRr & fcr & mr & -> & FRMr
                           & EDr & MCr & PRr & MUr & WMr & KPr).
          cbn [snd] in EDr. subst dr. cbn [snd] in MCr |- *.
          set (Lr := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.report_line (DslBytes.s "  out") (zr_rc zr) (ob0 :: obs)) in *.
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A16_proof.report_line_lenSD (DslBytes.s "  out") (zr_rc zr) (ob0 :: obs)
                        ltac:(apply Nat.leb_le; vm_compute; reflexivity)) as LLr.
          fold Lr in LLr.
          destruct (vnote_keep4 Lr d13) as (KHr & KTr & KPRr & KOr).
          set (d14 := NS.vnote_dA true Lr d13) in *.
          match type of MCr with MemInvAc _ _ _ _ _ _ _ _ _ ?cc => set (c14 := cc) in * end.
          assert (PC13 : DSt.d_pc d13 <= DSt.d_fe d13) by exact (K25.mf_pcfe _ _ _ MF013).
          assert (MF014 : K25.mf (7 + 1) d d14).
          { eapply K25.mf_trans; [exact MF013| | clear; lia| clear; lia].
            exact (L5.mf_of_mfA _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_lib.vnote_dA_mf Lr d13 (proj2 LLr) PC13)). }
          rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even by (unfold W4.AU4_MSG; cbn; lia).
          apply ZA.implMDA_prefix.
          eapply (TAIL d14 sr mr c14 RNGr FRr fcr 1);
            [exact FRMr| exact MCr| exact FPLEr| exact MF014| clear; lia
            | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_lib.vnote_dA_dinv; [exact (proj2 LLr)| clear - OB13; lia| exact DI13]
            | rewrite KHr; exact NTH13| subst c14; exact PWS13| exact PRr].
  Qed.

  (**      cut (                     ): a tail of dparams_AU4 as one Section lemma, its statement the context and goal
      printed at the cut (cut down to what the tail and the goal name), so the core's Qed does not re-check it *)
  Lemma tail4_note :
    forall (F : actxA),
    forall (RNG : ExecF.footprint),
    forall (d : dstate AsanCtrl.aptr zt zobj),
    forall (s : PStateA),
    forall (s0 : bv 64),
    forall (fc : bv 32),
    forall (m : forall _ : bv 64, option (bv 8)),
    forall (AOK : actx_okA F),
    forall (ES1 : eq (ac_s1 F) (ac_sp F)),
    forall (S1T : Z.le (Z.add (ac_s1 F) 536) (ABase.al_top (ac_L F))),
    forall (c : vmc),
    forall (ROOM0 : arm_room d),
    forall (NOK : Z.lt (d_n_ok d) (d_budget d)),
    forall (NLE : Z.lt (d_n_liberr d) (d_budget d)),
    forall (NSK : Z.lt (d_n_skip d) (d_budget d)),
    forall (A32 : eq (Z.modulo (ac_sp F) 32) 0),
    forall (ALO : Z.le (Z.add ATOP 4096) (ac_lo F)),
    forall (LOS : Z.le (Z.add (ac_lo F) 131072) (ac_sp F)),
    forall (SPAB : Z.le (Z.add (ac_sp F) 536) (ac_ab F)),
    forall (AB47 : Z.le (ac_ab F) (Z.pow 2 47)),
    forall (SMF3x : FrameOccA.sm_free (ac_L F) (ac_fk F) 3),
    forall (SMF0 : FrameOccA.sm_free (ac_L F) (ac_fk F) 0),
    forall (AOKs : actx_siteA F),
    forall (AL : Z.le 140735332483072 ATOP),
    forall (AH : Z.le ATOP 140737479966720),
    forall (V : VAT psegs m (V_A F) c),
    forall (S1T47 : Z.le (Z.add (ac_s1 F) 536) (Z.pow 2 47)),
    forall (m1 : forall _ : bv 64, option (bv 8)),
    forall (C1 : rw_cells psegs m1 (Z.add (ac_s1 F) 360) (cons (C8 (Z_to_bv 64 (Z.of_N 4))) nil)),
    forall (PR01 : presFA AI F (fun a : Z => or (winVA F a) (and (not (eq (Z.add (ac_s1 F) 360) 0)) (and (Z.le (Z.add (ac_s1 F) 360) a) (Z.lt a (Z.add (Z.add (ac_s1 F) 360) 8))))) m m1),
    forall (slot : N),
    forall (hnv : Z),
    forall (z : zstrm),
    forall (ds : deflate_state),
    forall (d2 : dstate AsanCtrl.aptr zt zobj),
    forall (st2 : PStateA),
    forall (RNG2 : ExecF.footprint),
    forall (FPLE2 : AFpZone.fpk (ac_L F) RNG RNG2),
    forall (FR2 : bvmap 5 (bv 64)),
    forall (pv : Z),
    forall (SLT : N.lt slot 16),
    forall (FP2 : fpA F RNG2),
    forall (b0 b1 : Z),
    forall (S1 : eq (fst (A_hsiteS.u8DA (L5.u5_dsA d2 1))) b1),
    forall (SEP : Z.le (Z.add (Z.add (ac_fr F) 480) 648) (ac_s1 F)),
    forall (S1L4 : Z.le 0 (ac_s1 F)),
    forall (S18_4 : eq (Z.modulo (ac_s1 F) 8) 0),
    forall (m5 : forall _ : bv 64, option (bv 8)),
    forall (NWs : forall (a : Z) (_ : and (Z.le (ac_s1 F) a) (Z.lt a (Z.add (ac_s1 F) 536))), not (winVA F a)),
    forall (NWv : forall (a : Z) (_ : and (Z.le (Z.add (ac_fr F) 32) a) (Z.lt a (Z.add (ac_fr F) 480))), not (winVA F a)),
    forall (PR15 : presFA AI F (WD.hnWinA F (Z.add (ac_s1 F) 504)) m1 m5),
    forall (C360_5 : rw_cells psegs m5 (Z.add (ac_s1 F) 360) (cons (C8 (Z_to_bv 64 (Z.of_N 4))) nil)),
    forall (LA5 LBL5 : list (prod (prod AsanCtrl.aptr Z) Z)),
    forall (HP5 : AMalloc_iface.AHEAP AI (ac_L F) RNG2 (psa_m st2) (app (map to_ablock (app (ac_lb F) (app LA5 LBL5))) (ac_fk F)) m5),
    forall (cf : Z),
    forall (FSZ : Z.le 1128 (BA.AF.fk_fsize cf)),
    forall (FBK : or (and (Z.le 6533120 (ac_fr F)) (Z.le (Z.add (ac_fr F) (BA.AF.fk_fsize cf)) 2147446784)) (and (Z.le 17594333495296 (ac_fr F)) (Z.le (Z.add (ac_fr F) (BA.AF.fk_fsize cf)) ATOP))),
    forall (KL5 : Z.lt 2147446784 (Z.add (shadow_of (ac_fr F)) 4)),
    forall (SH60 : Z.le (Z.add (shadow_of (ac_fr F)) 60) 17594333495296),
    forall (FR1128 : Z.le (Z.add (ac_fr F) 1128) ATOP),
    forall (ALO' : Z.le (Z.add ATOP 4096) (ac_lo F)),
    forall (LOS' : Z.le (Z.add (ac_lo F) 131072) (ac_sp F)),
    forall (SHF : eq (shadow_of (ac_fr F)) (Z.add (Z.div (ac_fr F) 8) SHB)),
    forall (jb0 jb2 jb4 : list (bv 8)),
    forall (BA0 : rw_cells psegs m5 (Z.add (ac_fr F) 32) (cons (CB 96 jb0) nil)),
    forall (BA2 : rw_cells psegs m5 (Z.add (Z.add (ac_fr F) 32) 100) (cons (CB 12 jb2) nil)),
    forall (BA4 : rw_cells psegs m5 (Z.add (Z.add (ac_fr F) 32) 116) (cons (CB 332 jb4) nil)),
    forall (SB0 : rw_cells psegs m5 (Z.add (shadow_of (ac_fr F)) 4) (firstn 12 ASpFrame.fkband_cells)),
    forall (SB17 : rw_cells psegs m5 (Z.add (shadow_of (ac_fr F)) 17) (firstn 1 (skipn 13 ASpFrame.fkband_cells))),
    forall (SB19 : rw_cells psegs m5 (Z.add (shadow_of (ac_fr F)) 19) (skipn 15 ASpFrame.fkband_cells)),
    forall (FRB : and (Z.le 0 (ac_fr F)) (Z.le (Z.add (ac_fr F) 2048) ATOP)),
    forall (SHF0 : Z.le 0 (shadow_of (ac_fr F))),
    forall (SEPB : or (Z.le (Z.add (shadow_of (ac_fr F)) 60) (Z.add (ac_fr F) 32)) (Z.le (Z.add (ac_fr F) 480) (Z.add (shadow_of (ac_fr F)) 4))),
    forall (SHS1 : Z.le (Z.add (shadow_of (ac_fr F)) 24) (ac_s1 F)),
    forall (IFR : Z.le 6533120 (ac_fr F)),
    forall (IS1 : Z.le 6533120 (ac_s1 F)),
    forall (FRS1 : Z.le (Z.add (ac_fr F) 480) (ac_s1 F)),
    forall (IMG0 : Z.le 0 6533120),
    forall (W3BAND : BA.bandA F (cons (pair (Z.add (shadow_of (ac_fr F)) 16) (Z.add (shadow_of (ac_fr F)) 17)) (cons (pair (Z.add (ac_fr F) 128) (Z.add (Z.add (ac_fr F) 128) 4)) (cons (pair (Z.add (shadow_of (ac_fr F)) 18) (Z.add (shadow_of (ac_fr F)) 19)) (cons (pair (Z.add (ac_fr F) 144) (Z.add (Z.add (ac_fr F) 144) 4)) nil))))),
    forall (WSBAND : BA.bandA F (cons (pair (Z.add (shadow_of (ac_fr F)) 16) (Z.add (shadow_of (ac_fr F)) 17)) (cons (pair (Z.add (shadow_of (ac_fr F)) 18) (Z.add (shadow_of (ac_fr F)) 19)) nil))),
    forall (PV0 : Z.lt 0 pv),
    forall (PV8 : eq (Z.modulo pv 8) 0),
    forall (PVB : or (and (Z.le 6533120 pv) (Z.le (Z.add pv 112) 2147446784)) (and (Z.le (Z.add 17594333495296 16) pv) (Z.le (Z.add pv 112) ATOP))),
    forall (PVFR : or (Z.le (Z.add pv 112) (ac_fr F)) (Z.le (Z.add (ac_fr F) 1128) pv)),
    forall (m6 : forall _ : bv 64, option (bv 8)),
    forall (MU6 : munch (cons (pair (Z.add (shadow_of (ac_fr F)) 16) (Z.add (shadow_of (ac_fr F)) 17)) (cons (pair (Z.add (ac_fr F) 128) (Z.add (Z.add (ac_fr F) 128) 4)) (cons (pair (Z.add (shadow_of (ac_fr F)) 18) (Z.add (shadow_of (ac_fr F)) 19)) (cons (pair (Z.add (ac_fr F) 144) (Z.add (Z.add (ac_fr F) 144) 4)) nil)))) m5 m6),
    forall (WM6 : wmono psegs m5 m6),
    forall (d6 : DSt.dstate AsanCtrl.aptr zt zobj),
    forall (ds' : deflate_state),
    forall (zr : ZRet),
    forall (c7 : vmc),
    forall (c0 c1 : Z),
    let oc : Z := Z.modulo (Z.add c0 (Z.mul 256 c1)) 16385 in
    forall (pend pbits : Z),
    forall (m7 : forall _ : bv 64, option (bv 8)),
    forall (PR67 : presFA AI F (winVA F) m6 m7),
    forall (LA7 LBL7 : list (prod (prod AsanCtrl.aptr Z) Z)),
    forall (errv7 : bv 64),
    forall (MO7 : MA.MemInvAo (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA) LibRepA.hpA AI glob_shzA F RNG2 d6 st2 m7 c7 LA7 LBL7 errv7),
    forall (HP7 : AMalloc_iface.AHEAP AI (ac_L F) RNG2 (psa_m st2) (app (map to_ablock (app (ac_lb F) (app LA7 LBL7))) (ac_fk F)) m7),
    forall (NTH6 : eq (nthN slot (DSt.d_h d6) h_empty) (def_e_set4 z ds hnv)),
    forall (SK7 : A2P.scrkA F m7),
    forall (sj0 : list (bv 8)),
    forall (w152 w232 : bv 64),
    forall (SWJ0 : rw_cells psegs m7 (Z.add (ac_s1 F) 112) (cons (CB 40 sj0) nil)),
    forall (SW152 : rw_cells psegs m7 (Z.add (ac_s1 F) 152) (cons (C8 w152) nil)),
    forall (SW232 : rw_cells psegs m7 (Z.add (ac_s1 F) 232) (cons (C8 w232) nil)),
    forall (p2' : AsanCtrl.aptr),
    forall (A2' : Z),
    forall (IN2L' : In (pair (pair p2' A2') 16400) (app (ac_lb F) (app LA7 LBL7))),
    forall (ZB1 : or (and (Z.le 6533120 A2') (Z.le (Z.add A2' 16400) 2147446784)) (and (Z.le 17594333495296 A2') (Z.le (Z.add A2' 16400) ATOP))),
    forall (SOR7 : and (Z.le 0 (Z.add A2' 16)) (Z.lt (Z.add A2' 16) (Z.pow 2 64))),
    forall (PVH : Z.le (Z.add pv 112) (Z.pow 2 47)),
    forall (PVS1 : Z.le (Z.add pv 112) (ac_s1 F)),
    forall (PVSH32 : or (Z.le (Z.add (Z.add (Z.shiftr (Z.add pv 32) 3) SHB) 1) (Z.add pv 24)) (Z.le (Z.add pv 40) (Z.add (Z.shiftr (Z.add pv 32) 3) SHB))),
    forall (m8 : forall _ : bv 64, option (bv 8)),
    let W8 : list (prod Z Z) := cons (pair pv (Z.add pv 8)) (cons (pair (Z.add pv 8) (Z.add pv 12)) (cons (pair (Z.add (ac_s1 F) 160) (Z.add (ac_s1 F) 168)) (cons (pair (Z.add (ac_s1 F) 168) (Z.add (ac_s1 F) 176)) (cons (pair (Z.add pv 24) (Z.add pv 32)) nil)))) in
    forall (MU8 : munch W8 m7 m8),
    forall (WM8 : wmono psegs m7 m8),
    forall (SW160_8 : rw_cells psegs m8 (Z.add (ac_s1 F) 160) (cons (C8 (Z_to_bv 64 (Z.add (Z.shiftr (Z.add pv 24) 3) SHB))) nil)),
    forall (SW168_8 : rw_cells psegs m8 (Z.add (ac_s1 F) 168) (cons (C8 (Z_to_bv 64 (Z.add pv 24))) nil)),
    forall (PR78 : presFA AI F (fun a : Z => or (winVA F a) (ex (fun iv : prod Z Z => and (In iv W8) (and (Z.le (ac_sp F) (fst iv)) (and (Z.le (fst iv) a) (Z.lt a (snd iv))))))) m7 m8),
    let W10 : list (prod Z Z) := cons (pair (Z.add (V_A F) 16) (Z.add (V_A F) 24)) (cons (pair (Z.sub (ac_sp F) 16) (ac_sp F)) nil) in
    forall (m10 : forall _ : bv 64, option (bv 8)),
    let c10 : vmc := L5.u5_vsA c7 2 in
    forall (LA8 LBL8 : list (prod (prod AsanCtrl.aptr Z) Z)),
    forall (HP8 : AMalloc_iface.AHEAP AI (ac_L F) RNG2 (psa_m st2) (app (map to_ablock (app (ac_lb F) (app LA8 LBL8))) (ac_fk F)) m8),
    forall (OCR : and (Z.le 0 oc) (Z.le oc 16384)),
    forall (MU810 : munch W10 m8 m10),
    forall (WM810 : wmono psegs m8 m10),
    forall (HW10 : Forall (ArmTopKitA.VSw F) W10),
    forall (DJW10 : forall (A n : Z) (_ : or (Z.le (Z.add A n) (V_A F)) (Z.le (Z.add (V_A F) A_V_SIZE) A)) (_ : or (Z.le (Z.add A n) (Z.sub (ac_sp F) 16)) (Z.le (ac_sp F) A)), disjoint_from W10 A n),
    forall (m11 : forall _ : bv 64, option (bv 8)),
    let W11 : list (prod Z Z) := cons (pair (Z.add (ac_s1 F) 232) (Z.add (ac_s1 F) 240)) (cons (pair (Z.add (ac_s1 F) 152) (Z.add (ac_s1 F) 160)) (cons (pair (Z.add pv 32) (Z.add pv 36)) nil)) in
    forall (MU11 : munch W11 m10 m11),
    forall (WM11 : wmono psegs m10 m11),
    forall (SW232_11 : rw_cells psegs m11 (Z.add (ac_s1 F) 232) (cons (C8 (Z_to_bv 64 (Z.add pv 32))) nil)),
    forall (SW152_11 : rw_cells psegs m11 (Z.add (ac_s1 F) 152) (cons (C8 (Z_to_bv 64 (Z.add (Z.shiftr (Z.add pv 32) 3) SHB))) nil)),
    forall (PWS10 : eq (nthN slot (pws c10) 0) pv),
    forall (PR1011 : presFA AI F (fun a : Z => or (winVA F a) (ex (fun iv : prod Z Z => and (In iv W11) (and (Z.le (ac_sp F) (fst iv)) (and (Z.le (fst iv) a) (Z.lt a (snd iv))))))) m10 m11),
    forall (LVR : and (Z.le (-1) (Z.sub (Z.modulo b0 11) 1)) (Z.le (Z.sub (Z.modulo b0 11) 1) 9)),
    forall (STR : and (Z.le 0 (Z.modulo b1 5)) (Z.le (Z.modulo b1 5) 4)),
    forall (m12 : forall _ : bv 64, option (bv 8)),
    forall (RCR : and (Z.le (Z.opp (Z.pow 2 31)) (zr_rc zr)) (Z.lt (zr_rc zr) (Z.pow 2 31))),
    forall (d12 : DSt.dstate AsanCtrl.aptr zt zobj),
    forall (DI12 : dinv d12),
    forall (CUR12 : AU_A04_dp.DP.zs_curwA m12 pv (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 (Z.add (Z.add A2' 16) (zlength (zr_output zr)))) (Z_to_bv 64 (Z.sub oc (zlength (zr_output zr))))),
    forall (OLEN : Z.le (zlength (zr_output zr)) oc),
    forall (OBY : Forall (fun b : Z => and (Z.le 0 b) (Z.lt b 256)) (zr_output zr)),
    forall (OUT12 : bytes_at psegs m12 (Z.add A2' 16) (to_bytes (zr_output zr))),
    forall (SO12 : rw_cells psegs m12 AddrAU.d_sc_out (cons (C8 (Z_to_bv 64 (Z.add A2' 16))) nil)),
    forall (PR1112 : presFA AI F (winVA F) m11 m12),
    forall (NTH12 : eq (nthN slot (DSt.d_h d12) h_empty) {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hnv DEF_USED |}),
    forall (PSL12 : pslotsA F m12),
    forall (BANDC : forall (A : Z) (cs : list cell) (_ : or (and (Z.le (Z.add (ac_fr F) 32) A) (Z.le (Z.add A (Z.of_nat (cells_size cs))) (Z.add (ac_fr F) 480))) (and (Z.le (Z.add (shadow_of (ac_fr F)) 4) A) (Z.le (Z.add A (Z.of_nat (cells_size cs))) (Z.add (shadow_of (ac_fr F)) 60)))) (_ : rw_cells psegs m6 A cs), rw_cells psegs m12 A cs),
    forall (SH16_12 : rw_cells psegs m12 (Z.add (shadow_of (ac_fr F)) 16) (cons (Cells.C1 (Z_to_bv 8 4)) nil)),
    forall (SH18_12 : rw_cells psegs m12 (Z.add (shadow_of (ac_fr F)) 18) (cons (Cells.C1 (Z_to_bv 8 4)) nil)),
    forall (v0 v1 v2 k7 v3 v4 v5 v6 : bv 64),
    forall (fc13 : bv 32),
    forall (m13 : forall _ : bv 64, option (bv 8)),
    forall (FRM13 : frm0 fc13),
    forall (PENDR : and (Z.le 0 pend) (Z.lt pend (Z.pow 2 32))),
    forall (BITSR : and (Z.le (Z.opp (Z.pow 2 31)) pbits) (Z.lt pbits (Z.pow 2 31))),
    forall (MC13 : MemInvAc (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA) LibRepA.hpA AI glob_shzA F RNG2 d12 st2 m13 c10),
    forall (PP13 : rw_cells psegs m13 (Z.add (ac_fr F) 128) (cons (C4 (Z_to_bv 64 pend)) nil)),
    forall (PB13 : rw_cells psegs m13 (Z.add (ac_fr F) 144) (cons (C4 (Z_to_bv 64 pbits)) nil)),
    forall (PR1213 : presFA AI F (fun a : Z => or (and (Z.le (Z.add (ac_fr F) 128) a) (Z.lt a (Z.add (Z.add (ac_fr F) 128) 4))) (and (Z.le (Z.add (ac_fr F) 144) a) (Z.lt a (Z.add (Z.add (ac_fr F) 144) 4)))) m12 m13),
    forall (MU13 : munch (cons (pair (Z.add (ac_fr F) 128) (Z.add (Z.add (ac_fr F) 128) 4)) (cons (pair (Z.add (ac_fr F) 144) (Z.add (Z.add (ac_fr F) 144) 4)) (cons (pair (ac_lo F) (ac_sp F)) nil))) m12 m13),
    forall (WM13 : wmono psegs m12 m13),
    forall (MF012 : K25.mf 6 d d12),
    forall (OB12 : Z.lt (Z.add (DSt.d_out_bytes d12) (Z.mul 239 3)) (Z.pow 2 63)),
    ExecF.evtF psegs RNG2 (fun ms' : machine_state => ImplA.implMDA RNG2 (bindD (znote psa_so set_so_psa (app (DslBytes.s "def_params lvl=") (app (sdecZ (Z.sub (Z.modulo b0 11) 1)) (app (DslBytes.s " st=") (app (sdecZ (Z.modulo b1 5)) (app (DslBytes.s " rc=") (app (sdecZ (zr_rc zr)) (app (DslBytes.s " pend=") (app (udecZ pend) (app (DslBytes.s " bits=") (app (sdecZ pbits) nl))))))))))) (fun _ : unit => bindD match zr_output zr with | nil => ret tt | cons z0 l => zreport psa_so set_so_psa (DslBytes.s "  out") (zr_rc zr) (cons z0 l) end (fun _ : unit => bindD (ZArmsGen.note_msg psa_so set_so_psa (zr_strm zr)) (fun _ : unit => ret (ZArmsD.rc_okZ (zr_rc zr))))) d12) st2 (fun (r : prod Z (dstate AsanCtrl.aptr zt zobj)) (s' : PStateA) (RNG' : ExecF.footprint) (ms'0 : machine_state) => ImplA.implMDA RNG' (accountD (Z.of_N 4) (fst r) (snd r)) s' (fun (r0 : prod unit (dstate AsanCtrl.aptr zt zobj)) (s'0 : PStateA) (RNG'0 : ExecF.footprint) (ms'1 : machine_state) => and (AFpZone.fpk (ac_L F) RNG RNG'0) (arm_postA (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA) LibRepA.hpA AI glob_shzA F 4 d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP_A) s0 r0 s'0 RNG'0 ms'1)) ms'0) ms') (MS (mkR (Z_to_bv 64 W4.AU4_RET_NOTE) (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP_A) v0 v1 v2 s0 (Z_to_bv 64 (ac_s1 F)) (Z_to_bv 64 (V_A F)) (Z_to_bv 64 W4.AU4_FMT) (Z_to_bv 64 (Z.sub (Z.modulo b0 11) 1)) (Z_to_bv 64 (Z.modulo b1 5)) (Z_to_bv 64 (zr_rc zr)) (sx32 (Z_to_bv 64 pend)) (sx32 (Z_to_bv 64 pbits)) k7 (Z_to_bv 64 pv) (Z_to_bv 64 (zr_rc zr)) (Z_to_bv 64 (Z.add (ac_fr F) 128)) (Z_to_bv 64 (Z.modulo (Z.add c0 (Z.mul 256 c1)) 16385)) (Z_to_bv 64 (Z.sub (Z.modulo b0 11) 1)) (Z_to_bv 64 (shadow_of (ac_fr F))) (Z_to_bv 64 (Z.modulo b1 5)) (Z_to_bv 64 (Z.add (ac_fr F) 144)) (Z_to_bv 64 (V_A F)) (Z_to_bv 64 (Z.add (V_A F) 576)) v3 v4 v5 v6) FR2 (Z_to_bv 64 AddrAU.f_dsl_note) fc13 None m13 (seg_rom psegs)).
  Proof.
    intros F RNG d s s0 fc m AOK ES1 S1T c ROOM0 NOK NLE NSK A32 ALO LOS SPAB AB47 SMF3x SMF0 AOKs AL AH V S1T47 m1 C1 PR01 slot hnv z ds d2 st2 RNG2 FPLE2 FR2 pv SLT FP2 b0 b1 S1 SEP S1L4 S18_4 m5 NWs NWv PR15 C360_5 LA5 LBL5 HP5 cf FSZ FBK KL5 SH60 FR1128 ALO' LOS' SHF jb0 jb2 jb4 BA0 BA2 BA4 SB0 SB17 SB19 FRB SHF0 SEPB SHS1 IFR IS1 FRS1 IMG0 W3BAND WSBAND PV0 PV8 PVB PVFR m6 MU6 WM6 d6 ds' zr c7 c0 c1 oc pend pbits m7 PR67 LA7 LBL7 errv7 MO7 HP7 NTH6 SK7 sj0 w152 w232 SWJ0 SW152 SW232 p2' A2' IN2L' ZB1 SOR7 PVH PVS1 PVSH32 m8 W8 MU8 WM8 SW160_8 SW168_8 PR78 W10 m10 c10 LA8 LBL8 HP8 OCR MU810 WM810 HW10 DJW10 m11 W11 MU11 WM11 SW232_11 SW152_11 PWS10 PR1011 LVR STR m12 RCR d12 DI12 CUR12 OLEN OBY OUT12 SO12 PR1112 NTH12 PSL12 BANDC SH16_12 SH18_12 v0 v1 v2 k7 v3 v4 v5 v6 fc13 m13 FRM13 PENDR BITSR MC13 PP13 PB13 PR1213 MU13 WM13 MF012 OB12.
        assert (SP16 : ac_sp F mod 16 = 0) by (clear - A32; Z.div_mod_to_equations; lia).
        assert (SPR : 0 <= ac_sp F <= 2^64) by (clear - ALO LOS SPAB AB47 AL; lia).
        assert (SPN : ac_sp F - ARM_STACK_A + NS.NOTE_STACK_A <= ac_sp F) by (unfold ARM_STACK_A, NS.NOTE_STACK_A; clear; lia).
        (* ==== target_run+0xd78: dsl_note(V, fmt, level, strategy, rc, pend, bits) (        's note4A) ==== *)
        unfold W4.AU4_FMT.
        apply EX.evtF_done. cbv beta.
        apply HS.implMDA_bindD_cps.
        eapply IK.implMDA_mono.
        { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A04_tl.note4A;
            first [ exact NSITE | exact AOKs | exact FP2 | exact MC13 | exact SMF0 | exact SMF3x | exact FRM13
                  | exact RCR | exact PENDR | exact BITSR | exact SPN | exact SPR | exact SP16 | (clear; lia)
                  | (clear - LVR; lia) | (clear - STR; lia) | (clear - OB12; lia) ]. }
        cbv beta. intros [ut13 dn13] st3 RNG3 ms3 (FPLE3 & PO3).
        unfold NS.note_postA in PO3.
        destruct PO3 as (nw0 & nw1 & nw2 & ne0 & ne1 & ne2 & ne3 & ne4 & ne5 & ne6 & ne7 & nw3 & nw4 & nw5 & nw6 & FR3 & fc3 & m14 & -> & FRM14
                         & ED13 & MC14 & PR1314 & MU14 & WM14 & KP14).
        cbn [snd] in ED13. subst dn13.
        cbn [snd] in MC14 |- *.
        (* ---- the model after the note: d13 = the note's step of d12 (slots kept, one line more) ---- *)
        set (L1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A04_tl.ParamsLine4.params_line (b0 mod 11 - 1) (b1 mod 5) (zr_rc zr) pend pbits) in *.
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A04_tl.ParamsLine4.params_line_len (b0 mod 11 - 1) (b1 mod 5) (zr_rc zr) pend pbits)
          as LL1. fold L1 in LL1.
        destruct (vnote_keep4 L1 d12) as (KH13 & KT13 & KP13 & KO13).
        set (d13 := NS.vnote_dA true L1 d12) in *.
        match type of MC14 with MemInvAc _ _ _ _ _ _ _ _ _ ?cc => set (c13 := cc) in * end.
        assert (NTH13 : nthN slot (DSt.d_h d13) h_empty
                        = {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hnv DEF_USED |}) by (rewrite KH13; exact NTH12).
        assert (PWS13 : nthN slot (pws c13) 0 = pv) by (subst c13; exact PWS10).
        assert (OB13 : DSt.d_out_bytes d13 + 239 * 2 < 2^63) by (rewrite KO13; clear - OB12 LL1; lia).
        assert (DI13 : dinv d13)
          by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_lib.vnote_dA_dinv; [clear - LL1; lia| clear - OB12; lia| exact DI12]).
        assert (PC12 : DSt.d_pc d12 <= DSt.d_fe d12) by exact (K25.mf_pcfe _ _ _ MF012).
        assert (MF013 : K25.mf (6 + 1) d d13).
        { eapply K25.mf_trans; [exact MF012| | clear; lia| clear; lia].
          exact (L5.mf_of_mfA _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_lib.vnote_dA_mf L1 d12 ltac:(clear - LL1; lia) PC12)). }
        (* ---- the frame at m14: the invariant opened, the footprint, the stream's shadow ---- *)
        destruct (proj1 (MA.MemInvAc_iff LIBA HPA AI glob_shzA F RNG3 d13 st3 m14 c13) MC14) as (LA14 & LBL14 & errv14 & MO14).
        pose proof MO14 as (_ & _ & _ & _ & _ & HP14 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI14 & _).
        pose proof (AFpZoneA.fpA_fpk_minvc AI LIBA HPA glob_shzA F RNG2 RNG3 RNG3 d13 st3 m14 c13 AOKs MC14 FPLE3 FP2) as FP3.
        pose proof FP3 as (FSTK3 & FSTKS3 & FIMG3 & FIMGS3 & FFK3 & FV3 & FVS3 & FFR3 & FFRS3).
        destruct (strm4 F RNG3 d13 st3 m14 c13 LA14 LBL14 errv14 slot (zr_strm zr) ds' (Z.lor hnv DEF_USED) AOKs MO14 SLT NTH13)
          as (_ & _ & _ & _ & SHS14 & RPV3 & RPVS3 & _ & _).
        rewrite PWS13 in SHS14, RPV3, RPVS3.
        (* ---- the cells the walk reads, carried from m8 / m11 / m12 through deflatePending (munch) and the note (munch,
                HEAPFK for the heap) ---- *)
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflateParams_siteO_r2.zs_curwA in CUR12. rewrite ?Z.add_0_r in CUR12.
        destruct CUR12 as (CN12 & CA12 & CO12 & CV12).
        set (W13 := [(ac_fr F + 128, ac_fr F + 128 + 4); (ac_fr F + 144, ac_fr F + 144 + 4); (ac_lo F, ac_sp F)]) in MU13.
        assert (DJ13 : forall A n, (A + n <= ac_lo F \/ ac_sp F <= A) -> (A + n <= ac_fr F + 128 \/ ac_fr F + 148 <= A) -> disjoint_from W13 A n).
        { intros A n H1 H2. subst W13. cbn [disjoint_from]. clear - H1 H2. repeat split; try exact I; lia. }
        assert (PVLO : pv + 112 <= ac_lo F) by (clear - PVB ALO' AL; lia).
        assert (NWS : forall A n, pv <= A -> A + n <= pv + 112 -> 0 <= n -> disjoint_from (NS.noteWA F (ac_sp F)) A n).
        { intros A n H1 H2 H3.
          assert (E7 : nthN slot (pws c7) 0 = pv) by (rewrite <- PWS10; subst c10; rewrite L5.u5_pwsA; reflexivity).
          eapply (strm_note4 F RNG2 d6 st2 m7 c7 LA7 LBL7 errv7 slot z ds (Z.lor hnv DEF_USED) (ac_sp F) A n AOKs (Z.le_refl _) MO7 SLT NTH6);
            rewrite ?E7; clear - H1 H2 H3; lia. }
        assert (CV14 : rw_cells psegs m14 (pv + 32) [C4 (wz (oc - zlength (zr_output zr)))]).
        { eapply rw_cells_transport; [| exact MU14| exact WM14| apply NWS; cbn [cells_size csize Nat.add]; clear; lia].
          eapply rw_cells_transport; [exact CV12| exact MU13| exact WM13| apply DJ13; cbn [cells_size csize Nat.add]; clear - PVLO PVFR; lia]. }
        assert (S1C14 : forall A cs, rw_cells psegs m11 A cs -> ac_s1 F <= A -> A + Z.of_nat (cells_size cs) <= ac_s1 F + 536 ->
                          rw_cells psegs m14 A cs).
        { intros A cs R H1 H2.
          eapply rw_cells_transport; [| exact MU14| exact WM14|
            apply stk_note4; [exact AOKs| clear; lia| clear; lia| clear - H1 ES1; lia| clear - H2 S1T47; lia]].
          eapply rw_cells_transport; [| exact MU13| exact WM13| apply DJ13; clear - H1 ES1 FRS1; lia].
          eapply LF.rw_cells_presFA; [exact PR1112| |exact R]. intros a Ha.
          apply LF.aclient_stk; [clear - Ha H1 H2 ES1 S1T47; lia| apply NWs; clear - Ha H1 H2; lia]. }
        assert (W811 : forall A cs, rw_cells psegs m8 A cs -> ac_s1 F + 160 <= A -> A + Z.of_nat (cells_size cs) <= ac_s1 F + 232 ->
                         rw_cells psegs m11 A cs).
        { intros A cs R H1 H2.
          eapply rw_cells_transport; [| exact MU11| exact WM11| subst W11; cbn [disjoint_from]; clear - H1 H2 PVS1; repeat split; try exact I; lia].
          eapply rw_cells_transport; [exact R| exact MU810| exact WM810| apply DJW10; clear - H1 H2 SEP ES1; unfold V_A, A_V_OFF, A_V_SIZE in *; lia]. }
        pose proof (S1C14 _ _ SW152_11 ltac:(clear; lia) ltac:(cbn [cells_size csize Nat.add]; clear; lia)) as SW152_14.
        pose proof (S1C14 _ _ SW232_11 ltac:(clear; lia) ltac:(cbn [cells_size csize Nat.add]; clear; lia)) as SW232_14.
        pose proof (S1C14 _ _ (W811 _ _ SW160_8 ltac:(clear; lia) ltac:(cbn [cells_size csize Nat.add]; clear; lia))
                      ltac:(clear; lia) ltac:(cbn [cells_size csize Nat.add]; clear; lia)) as SW160_14.
        pose proof (S1C14 _ _ (W811 _ _ SW168_8 ltac:(clear; lia) ltac:(cbn [cells_size csize Nat.add]; clear; lia))
                      ltac:(clear; lia) ltac:(cbn [cells_size csize Nat.add]; clear; lia)) as SW168_14.
        assert (PSL14 : pslotsA F m14).
        { eapply (LF.pslotsA_presFA AI F (winVA F) m13 m14 ES1 S1T47 NWs PR1314).
          eapply (pslotsA_munch4 F m12 m13 W13 PSL12 MU13 WM13); subst W13; cbn [disjoint_from]; clear - ES1 FRS1; repeat split; try exact I; lia. }
        destruct (slot392_424_4 F m14 PSL14) as (S392_14 & S424_14).
        assert (IDS13 : AddrAU.d_sc_out + 8 <= ac_fr F + 128).
        { assert (IDS' : AddrAU.d_sc_out + 8 <= AddrAU.img_hi) by (unfold Z.le; vm_compute; discriminate). clear - IDS' IFR; lia. }
        assert (SO14 : rw_cells psegs m14 AddrAU.d_sc_out [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (A2' + 16))]).
        { eapply rw_cells_transport; [| exact MU14| exact WM14| exact (sco_note4 F (ac_sp F) AOKs (Z.le_refl _))].
          eapply rw_cells_transport; [exact SO12| exact MU13| exact WM13| apply DJ13; cbn [cells_size csize Nat.add];
            clear - IDS13 FR1128 ALO' AL; lia]. }
        assert (OLEN' : 0 <= zlength (zr_output zr) <= 16384) by (clear - OLEN OCR; unfold zlength in *; lia).
        assert (A2FR : A2' + 16400 <= ac_fr F \/ ac_fr F + 1128 <= A2').
        { pose proof AOKs as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (cf' & INF' & VSZ') & _).
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP7
                        (MA.In_LBa_l _ _ _ _ IN2L') (MA.In_LBa_fk _ _ _ _ INF') ltac:(discriminate)) as DJ.
          cbn [to_ablock fst snd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr
               OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in DJ.
          unfold A_V_OFF, A_V_SIZE in VSZ'. clear - DJ VSZ'. lia. }
        assert (OUT14 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m14 (A2' + 16) (to_bytes (zr_output zr))).
        { eapply bytes_at_transport; [| exact MU14|].
          - eapply bytes_at_transport; [exact OUT12| exact MU13|]. apply DJ13; unfold to_bytes; rewrite length_map;
              clear - ZB1 A2FR OLEN' ALO' AL; unfold zlength in OLEN'; lia.
          - unfold to_bytes; rewrite length_map.
            eapply (blk_note4 F RNG2 d6 st2 m7 c7 LA7 LBL7 errv7 (ac_sp F) (p2', A2', 16400) (A2' + 16) _ AOKs (Z.le_refl _) MO7 IN2L');
              unfold ab3_addr, ab3_size; cbn [fst snd]; clear - OLEN'; unfold zlength in OLEN'; lia. }
        pose proof (shz0_at4 m14 pv 4 PV8 ltac:(clear - PV0; lia) ltac:(clear; lia) SHS14) as SHZ32_14.
        replace (pv + 8 * Z.of_nat 4) with (pv + 32) in SHZ32_14 by (clear; lia).
        assert (RS152_3 : EX.rng RNG3 (ac_s1 F + 152) 8) by (eapply EX.rng_sub; [exact FSTK3| clear - ES1 LOS S1T; lia| clear - ES1 LOS S1T; lia]).
        assert (RS232_3 : EX.rng RNG3 (ac_s1 F + 232) 8) by (eapply EX.rng_sub; [exact FSTK3| clear - ES1 LOS S1T; lia| clear - ES1 LOS S1T; lia]).
        assert (RS160_3 : EX.rng RNG3 (ac_s1 F + 160) 8) by (eapply EX.rng_sub; [exact FSTK3| clear - ES1 LOS S1T; lia| clear - ES1 LOS S1T; lia]).
        assert (RS168_3 : EX.rng RNG3 (ac_s1 F + 168) 8) by (eapply EX.rng_sub; [exact FSTK3| clear - ES1 LOS S1T; lia| clear - ES1 LOS S1T; lia]).
        assert (RS424_3 : EX.rng RNG3 (ac_s1 F + 424) 8) by (eapply EX.rng_sub; [exact FSTK3| clear - ES1 LOS S1T; lia| clear - ES1 LOS S1T; lia]).
        assert (RS368_3 : EX.rng RNG3 (ac_s1 F + 368) 8) by (eapply EX.rng_sub; [exact FSTK3| clear - ES1 LOS S1T; lia| clear - ES1 LOS S1T; lia]).
        assert (RP24_3 : EX.rng RNG3 (pv + 24) 8) by (eapply EX.rng_sub; [exact RPV3| clear; lia| clear; lia]).
        assert (RP32_3 : EX.rng RNG3 (pv + 32) 4) by (eapply EX.rng_sub; [exact RPV3| clear; lia| clear; lia]).
        assert (RSCO3 : EX.rng RNG3 AddrAU.d_sc_out 8)
          by (eapply EX.rng_sub; [exact FIMG3| unfold Z.le; vm_compute; discriminate| unfold Z.le; vm_compute; discriminate]).
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in RPVS3.
        assert (RSV24_3 : EX.rng RNG3 (Z.shiftr (pv + 24) 3 + SHB) 1)
          by (eapply EX.rng_sub; [exact RPVS3| |]; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; unfold SHB;
              clear - PV0 PV8; Z.div_mod_to_equations; lia).
        assert (RSV32_3 : EX.rng RNG3 (Z.shiftr (pv + 32) 3 + SHB) 1)
          by (eapply EX.rng_sub; [exact RPVS3| |]; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; unfold SHB;
              clear - PV0 PV8; Z.div_mod_to_equations; lia).
        (* ==== target_run+0xd78: avail_out's shadow check ; avail_out < oc -> dsl_report(V, "  out", rc, sc_out, oc - avail_out)
                | the note_msg call +0xdbc ==== *)
        (* CUT2-BEGIN *)
        exact (tail4_m14 F RNG d s s0 fc m AOK ES1 S1T c ROOM0 NOK NLE NSK A32 LOS SMF3x SMF0 AOKs AL AH V S1T47 m1 C1 PR01 slot hnv d2 st2 RNG2 FPLE2 pv SLT b0 b1 S1 SEP S1L4 S18_4 m5 NWs NWv PR15 C360_5 LA5 LBL5 HP5 cf FSZ FBK KL5 SH60 FR1128 ALO' LOS' SHF jb0 jb2 jb4 BA0 BA2 BA4 SB0 SB17 SB19 FRB SHF0 SEPB SHS1 IS1 FRS1 IMG0 W3BAND WSBAND PV0 PV8 PVB PVFR m6 MU6 WM6 ds' zr c0 c1 pend pbits m7 PR67 SK7 sj0 w152 w232 SWJ0 SW152 SW232 A2' SOR7 PVH PVS1 PVSH32 m8 MU8 WM8 SW160_8 SW168_8 PR78 m10 LA8 LBL8 HP8 OCR MU810 WM810 HW10 DJW10 m11 MU11 WM11 SW232_11 SW152_11 PR1011 m12 RCR OLEN OBY PR1112 BANDC SH16_12 SH18_12 m13 PP13 PB13 PR1213 MU13 WM13 SP16 SPN st3 RNG3 FPLE3 nw0 nw1 nw2 ne0 ne1 ne2 ne3 ne4 ne5 ne6 ne7 nw3 nw4 nw5 nw6 FR3 fc3 m14 FRM14 d13 c13 MC14 PR1314 NTH13 PWS13 OB13 DI13 MF013 FP3 PVLO CV14 S1C14 W811 SW152_14 SW232_14 SW160_14 SW168_14 PSL14 S424_14 SO14 OLEN' OUT14 SHZ32_14 RS152_3 RS232_3 RS160_3 RS168_3 RS424_3 RP32_3 RSCO3 RSV32_3).
  Qed.

  (* CUT-INSERT-PEND *)
  (**      cut (                     ): a tail of dparams_AU4 as one Section lemma, its statement the context and goal
      printed at the cut (cut down to what the tail and the goal name), so the core's Qed does not re-check it *)
  Lemma tail4_pend :
    forall (F : actxA),
    forall (RNG : ExecF.footprint),
    forall (d : dstate AsanCtrl.aptr zt zobj),
    forall (s : PStateA),
    forall (s0 s3 : bv 64),
    forall (fc : bv 32),
    forall (m : forall _ : bv 64, option (bv 8)),
    forall (AOK : actx_okA F),
    forall (ES1 : eq (ac_s1 F) (ac_sp F)),
    forall (S1T : Z.le (Z.add (ac_s1 F) 536) (ABase.al_top (ac_L F))),
    forall (c : vmc),
    forall (ROOM0 : arm_room d),
    forall (NOK : Z.lt (d_n_ok d) (d_budget d)),
    forall (NLE : Z.lt (d_n_liberr d) (d_budget d)),
    forall (NSK : Z.lt (d_n_skip d) (d_budget d)),
    forall (A32 : eq (Z.modulo (ac_sp F) 32) 0),
    forall (ALO : Z.le (Z.add ATOP 4096) (ac_lo F)),
    forall (LOS : Z.le (Z.add (ac_lo F) 131072) (ac_sp F)),
    forall (SPAB : Z.le (Z.add (ac_sp F) 536) (ac_ab F)),
    forall (AB47 : Z.le (ac_ab F) (Z.pow 2 47)),
    forall (SMF3x : FrameOccA.sm_free (ac_L F) (ac_fk F) 3),
    forall (SMF0 : FrameOccA.sm_free (ac_L F) (ac_fk F) 0),
    forall (AOKs : actx_siteA F),
    forall (AL : Z.le 140735332483072 ATOP),
    forall (AH : Z.le ATOP 140737479966720),
    forall (V : VAT psegs m (V_A F) c),
    forall (S1T47 : Z.le (Z.add (ac_s1 F) 536) (Z.pow 2 47)),
    forall (m1 : forall _ : bv 64, option (bv 8)),
    forall (C1 : rw_cells psegs m1 (Z.add (ac_s1 F) 360) (cons (C8 (Z_to_bv 64 (Z.of_N 4))) nil)),
    forall (PR01 : presFA AI F (fun a : Z => or (winVA F a) (and (not (eq (Z.add (ac_s1 F) 360) 0)) (and (Z.le (Z.add (ac_s1 F) 360) a) (Z.lt a (Z.add (Z.add (ac_s1 F) 360) 8))))) m m1),
    forall (slot : N),
    forall (hnv : Z),
    forall (z : zstrm),
    forall (ds : deflate_state),
    forall (d2 : dstate AsanCtrl.aptr zt zobj),
    forall (st2 : PStateA),
    forall (RNG2 : ExecF.footprint),
    forall (FPLE2 : AFpZone.fpk (ac_L F) RNG RNG2),
    forall (FR2 : bvmap 5 (bv 64)),
    forall (pv : Z),
    forall (SLT : N.lt slot 16),
    forall (FP2 : fpA F RNG2),
    forall (b0 : Z),
    forall (b1 : Z),
    forall (S1 : eq (fst (A_hsiteS.u8DA (L5.u5_dsA d2 1))) b1),
    forall (SEP : Z.le (Z.add (Z.add (ac_fr F) 480) 648) (ac_s1 F)),
    forall (S1L4 : Z.le 0 (ac_s1 F)),
    forall (S18_4 : eq (Z.modulo (ac_s1 F) 8) 0),
    forall (m5 : forall _ : bv 64, option (bv 8)),
    forall (NWs : forall (a : Z) (_ : and (Z.le (ac_s1 F) a) (Z.lt a (Z.add (ac_s1 F) 536))), not (winVA F a)),
    forall (NWv : forall (a : Z) (_ : and (Z.le (Z.add (ac_fr F) 32) a) (Z.lt a (Z.add (ac_fr F) 480))), not (winVA F a)),
    forall (PR15 : presFA AI F (WD.hnWinA F (Z.add (ac_s1 F) 504)) m1 m5),
    forall (C360_5 : rw_cells psegs m5 (Z.add (ac_s1 F) 360) (cons (C8 (Z_to_bv 64 (Z.of_N 4))) nil)),
    forall (MF05 : K25.mf (Z.add 6 0) d (L5.u5_dsA d2 2)),
    forall (LA5 LBL5 : list (prod (prod AsanCtrl.aptr Z) Z)),
    forall (HP5 : AMalloc_iface.AHEAP AI (ac_L F) RNG2 (psa_m st2) (app (map to_ablock (app (ac_lb F) (app LA5 LBL5))) (ac_fk F)) m5),
    forall (cf : Z),
    forall (FSZ : Z.le 1128 (BA.AF.fk_fsize cf)),
    forall (FBK : or (and (Z.le 6533120 (ac_fr F)) (Z.le (Z.add (ac_fr F) (BA.AF.fk_fsize cf)) 2147446784)) (and (Z.le 17594333495296 (ac_fr F)) (Z.le (Z.add (ac_fr F) (BA.AF.fk_fsize cf)) ATOP))),
    forall (F8 : eq (ac_fr F) (Z.mul 8 (Z.div (ac_fr F) 8))),
    forall (KL5 : Z.lt 2147446784 (Z.add (shadow_of (ac_fr F)) 4)),
    forall (SH60 : Z.le (Z.add (shadow_of (ac_fr F)) 60) 17594333495296),
    forall (FR1128 : Z.le (Z.add (ac_fr F) 1128) ATOP),
    forall (ALO' : Z.le (Z.add ATOP 4096) (ac_lo F)),
    forall (LOS' : Z.le (Z.add (ac_lo F) 131072) (ac_sp F)),
    forall (SHF : eq (shadow_of (ac_fr F)) (Z.add (Z.div (ac_fr F) 8) SHB)),
    forall (jb0 jb2 jb4 : list (bv 8)),
    forall (BA0 : rw_cells psegs m5 (Z.add (ac_fr F) 32) (cons (CB 96 jb0) nil)),
    forall (BA2 : rw_cells psegs m5 (Z.add (Z.add (ac_fr F) 32) 100) (cons (CB 12 jb2) nil)),
    forall (BA4 : rw_cells psegs m5 (Z.add (Z.add (ac_fr F) 32) 116) (cons (CB 332 jb4) nil)),
    forall (SB0 : rw_cells psegs m5 (Z.add (shadow_of (ac_fr F)) 4) (firstn 12 ASpFrame.fkband_cells)),
    forall (SB17 : rw_cells psegs m5 (Z.add (shadow_of (ac_fr F)) 17) (firstn 1 (skipn 13 ASpFrame.fkband_cells))),
    forall (SB19 : rw_cells psegs m5 (Z.add (shadow_of (ac_fr F)) 19) (skipn 15 ASpFrame.fkband_cells)),
    forall (FRB : and (Z.le 0 (ac_fr F)) (Z.le (Z.add (ac_fr F) 2048) ATOP)),
    forall (SHF0 : Z.le 0 (shadow_of (ac_fr F))),
    forall (SEPB : or (Z.le (Z.add (shadow_of (ac_fr F)) 60) (Z.add (ac_fr F) 32)) (Z.le (Z.add (ac_fr F) 480) (Z.add (shadow_of (ac_fr F)) 4))),
    forall (SHS1 : Z.le (Z.add (shadow_of (ac_fr F)) 24) (ac_s1 F)),
    forall (IFR : Z.le 6533120 (ac_fr F)),
    forall (IS1 : Z.le 6533120 (ac_s1 F)),
    forall (FRS1 : Z.le (Z.add (ac_fr F) 480) (ac_s1 F)),
    forall (IMG0 : Z.le 0 6533120),
    forall (RS208 : EX.rng RNG2 (Z.add (ac_s1 F) 208) 8),
    forall (RS200 : EX.rng RNG2 (Z.add (ac_s1 F) 200) 8),
    forall (RPP : EX.rng RNG2 (Z.add (ac_fr F) 128) 4),
    forall (RPB : EX.rng RNG2 (Z.add (ac_fr F) 144) 4),
    forall (W3BAND : BA.bandA F (cons (pair (Z.add (shadow_of (ac_fr F)) 16) (Z.add (shadow_of (ac_fr F)) 17)) (cons (pair (Z.add (ac_fr F) 128) (Z.add (Z.add (ac_fr F) 128) 4)) (cons (pair (Z.add (shadow_of (ac_fr F)) 18) (Z.add (shadow_of (ac_fr F)) 19)) (cons (pair (Z.add (ac_fr F) 144) (Z.add (Z.add (ac_fr F) 144) 4)) nil))))),
    forall (WSBAND : BA.bandA F (cons (pair (Z.add (shadow_of (ac_fr F)) 16) (Z.add (shadow_of (ac_fr F)) 17)) (cons (pair (Z.add (shadow_of (ac_fr F)) 18) (Z.add (shadow_of (ac_fr F)) 19)) nil))),
    forall (PV0 : Z.lt 0 pv),
    forall (PV8 : eq (Z.modulo pv 8) 0),
    forall (PVB : or (and (Z.le 6533120 pv) (Z.le (Z.add pv 112) 2147446784)) (and (Z.le (Z.add 17594333495296 16) pv) (Z.le (Z.add pv 112) ATOP))),
    forall (PVFR : or (Z.le (Z.add pv 112) (ac_fr F)) (Z.le (Z.add (ac_fr F) 1128) pv)),
    forall (m6 : forall _ : bv 64, option (bv 8)),
    forall (MU6 : munch (cons (pair (Z.add (shadow_of (ac_fr F)) 16) (Z.add (shadow_of (ac_fr F)) 17)) (cons (pair (Z.add (ac_fr F) 128) (Z.add (Z.add (ac_fr F) 128) 4)) (cons (pair (Z.add (shadow_of (ac_fr F)) 18) (Z.add (shadow_of (ac_fr F)) 19)) (cons (pair (Z.add (ac_fr F) 144) (Z.add (Z.add (ac_fr F) 144) 4)) nil)))) m5 m6),
    forall (WM6 : wmono psegs m5 m6),
    forall (SH16_6 : rw_cells psegs m6 (Z.add (shadow_of (ac_fr F)) 16) (cons (Cells.C1 (Z_to_bv 8 4)) nil)),
    forall (SH18_6 : rw_cells psegs m6 (Z.add (shadow_of (ac_fr F)) 18) (cons (Cells.C1 (Z_to_bv 8 4)) nil)),
    forall (PP6 : rw_cells psegs m6 (Z.add (ac_fr F) 128) (cons (C4 (Z_to_bv 64 0)) nil)),
    forall (PB6 : rw_cells psegs m6 (Z.add (ac_fr F) 144) (cons (C4 (Z_to_bv 64 0)) nil)),
    let d6 : DSt.dstate AsanCtrl.aptr zt zobj := DSt.sd_h (L5.u5_dsA d2 2) (set_nthN slot (DSt.d_h (L5.u5_dsA d2 2)) (def_e_set4 z ds hnv)) in
    forall (ds' : deflate_state),
    forall (zr : ZRet),
    forall (c7 : vmc),
    forall (c0 c1 : Z),
    let oc : Z := Z.modulo (Z.add c0 (Z.mul 256 c1)) 16385 in
    let d10 : dstate AsanCtrl.aptr zt zobj := L5.u5_dsA d6 2 in
    forall (prc pend pbits : Z),
    forall (EPD : eq (DeflateApi2.deflatePending14_m ds') (pair (pair prc pend) pbits)),
    forall (m7 : forall _ : bv 64, option (bv 8)),
    forall (PR67 : presFA AI F (winVA F) m6 m7),
    forall (LA7 LBL7 : list (prod (prod AsanCtrl.aptr Z) Z)),
    forall (errv7 : bv 64),
    forall (MO7 : MA.MemInvAo (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA) LibRepA.hpA AI glob_shzA F RNG2 d6 st2 m7 c7 LA7 LBL7 errv7),
    forall (HP7 : AMalloc_iface.AHEAP AI (ac_L F) RNG2 (psa_m st2) (app (map to_ablock (app (ac_lb F) (app LA7 LBL7))) (ac_fk F)) m7),
    forall (NTH6 : eq (nthN slot (DSt.d_h d6) h_empty) (def_e_set4 z ds hnv)),
    forall (PSL7 : pslotsA F m7),
    forall (SK7 : A2P.scrkA F m7),
    forall (sj0 : list (bv 8)),
    forall (w152 w232 : bv 64),
    forall (SWJ0 : rw_cells psegs m7 (Z.add (ac_s1 F) 112) (cons (CB 40 sj0) nil)),
    forall (SW152 : rw_cells psegs m7 (Z.add (ac_s1 F) 152) (cons (C8 w152) nil)),
    forall (SW232 : rw_cells psegs m7 (Z.add (ac_s1 F) 232) (cons (C8 w232) nil)),
    forall (p2' : AsanCtrl.aptr),
    forall (A2' : Z),
    forall (IN2L' : In (pair (pair p2' A2') 16400) (app (ac_lb F) (app LA7 LBL7))),
    forall (ZB1 : or (and (Z.le 6533120 A2') (Z.le (Z.add A2' 16400) 2147446784)) (and (Z.le 17594333495296 A2') (Z.le (Z.add A2' 16400) ATOP))),
    forall (SOR7 : and (Z.le 0 (Z.add A2' 16)) (Z.lt (Z.add A2' 16) (Z.pow 2 64))),
    forall (PVH : Z.le (Z.add pv 112) (Z.pow 2 47)),
    forall (PVS1 : Z.le (Z.add pv 112) (ac_s1 F)),
    forall (PVSH32 : or (Z.le (Z.add (Z.add (Z.shiftr (Z.add pv 32) 3) SHB) 1) (Z.add pv 24)) (Z.le (Z.add pv 40) (Z.add (Z.shiftr (Z.add pv 32) 3) SHB))),
    forall (m8 : forall _ : bv 64, option (bv 8)),
    forall (a25 : bv 64),
    let W8 : list (prod Z Z) := cons (pair pv (Z.add pv 8)) (cons (pair (Z.add pv 8) (Z.add pv 12)) (cons (pair (Z.add (ac_s1 F) 160) (Z.add (ac_s1 F) 168)) (cons (pair (Z.add (ac_s1 F) 168) (Z.add (ac_s1 F) 176)) (cons (pair (Z.add pv 24) (Z.add pv 32)) nil)))) in
    forall (MU8 : munch W8 m7 m8),
    forall (WM8 : wmono psegs m7 m8),
    forall (SW160_8 : rw_cells psegs m8 (Z.add (ac_s1 F) 160) (cons (C8 (Z_to_bv 64 (Z.add (Z.shiftr (Z.add pv 24) 3) SHB))) nil)),
    forall (SW168_8 : rw_cells psegs m8 (Z.add (ac_s1 F) 168) (cons (C8 (Z_to_bv 64 (Z.add pv 24))) nil)),
    forall (PR78 : presFA AI F (fun a : Z => or (winVA F a) (ex (fun iv : prod Z Z => and (In iv W8) (and (Z.le (ac_sp F) (fst iv)) (and (Z.le (fst iv) a) (Z.lt a (snd iv))))))) m7 m8),
    let W10 : list (prod Z Z) := cons (pair (Z.add (V_A F) 16) (Z.add (V_A F) 24)) (cons (pair (Z.sub (ac_sp F) 16) (ac_sp F)) nil) in
    forall (m10 : forall _ : bv 64, option (bv 8)),
    let c10 : vmc := L5.u5_vsA c7 2 in
    forall (LA8 LBL8 : list (prod (prod AsanCtrl.aptr Z) Z)),
    forall (HP8 : AMalloc_iface.AHEAP AI (ac_L F) RNG2 (psa_m st2) (app (map to_ablock (app (ac_lb F) (app LA8 LBL8))) (ac_fk F)) m8),
    forall (MF610 : ArmKit25A.mf 0 d6 d10),
    forall (OCR : and (Z.le 0 oc) (Z.le oc 16384)),
    forall (MU810 : munch W10 m8 m10),
    forall (WM810 : wmono psegs m8 m10),
    forall (HW10 : Forall (ArmTopKitA.VSw F) W10),
    forall (DJW10 : forall (A n : Z) (_ : or (Z.le (Z.add A n) (V_A F)) (Z.le (Z.add (V_A F) A_V_SIZE) A)) (_ : or (Z.le (Z.add A n) (Z.sub (ac_sp F) 16)) (Z.le (ac_sp F) A)), disjoint_from W10 A n),
    forall (m11 : forall _ : bv 64, option (bv 8)),
    let W11 : list (prod Z Z) := cons (pair (Z.add (ac_s1 F) 232) (Z.add (ac_s1 F) 240)) (cons (pair (Z.add (ac_s1 F) 152) (Z.add (ac_s1 F) 160)) (cons (pair (Z.add pv 32) (Z.add pv 36)) nil)) in
    forall (MU11 : munch W11 m10 m11),
    forall (WM11 : wmono psegs m10 m11),
    forall (SW232_11 : rw_cells psegs m11 (Z.add (ac_s1 F) 232) (cons (C8 (Z_to_bv 64 (Z.add pv 32))) nil)),
    forall (SW152_11 : rw_cells psegs m11 (Z.add (ac_s1 F) 152) (cons (C8 (Z_to_bv 64 (Z.add (Z.shiftr (Z.add pv 32) 3) SHB))) nil)),
    forall (PWS10 : eq (nthN slot (pws c10) 0) pv),
    forall (DI10 : dinv d10),
    forall (PR1011 : presFA AI F (fun a : Z => or (winVA F a) (ex (fun iv : prod Z Z => and (In iv W11) (and (Z.le (ac_sp F) (fst iv)) (and (Z.le (fst iv) a) (Z.lt a (snd iv))))))) m10 m11),
    forall (LVR : and (Z.le (-1) (Z.sub (Z.modulo b0 11) 1)) (Z.le (Z.sub (Z.modulo b0 11) 1) 9)),
    forall (STR : and (Z.le 0 (Z.modulo b1 5)) (Z.le (Z.modulo b1 5) 4)),
    forall (u0 u1 u2 n1 n2 n3 n4 n5 n6 n7 u3 u4 u5 u6 : bv 64),
    forall (fc12 : bv 32),
    forall (m12 : forall _ : bv 64, option (bv 8)),
    forall (FRM12 : frm0 fc12),
    forall (RCR : and (Z.le (Z.opp (Z.pow 2 31)) (zr_rc zr)) (Z.lt (zr_rc zr) (Z.pow 2 31))),
    forall (MC12 : MemInvAc (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA) LibRepA.hpA AI glob_shzA F RNG2 (sd_h d10 (set_nthN slot (d_h d10) {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hnv DEF_USED |})) st2 m12 c10),
    forall (DI12 : dinv (sd_h d10 (set_nthN slot (d_h d10) {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hnv DEF_USED |}))),
    forall (CUR12 : AU_A04_dp.DP.zs_curwA m12 pv (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 (Z.add (Z.add A2' 16) (zlength (zr_output zr)))) (Z_to_bv 64 (Z.sub oc (zlength (zr_output zr))))),
    forall (OLEN : Z.le (zlength (zr_output zr)) oc),
    forall (OBY : Forall (fun b : Z => and (Z.le 0 b) (Z.lt b 256)) (zr_output zr)),
    forall (OUT12 : bytes_at psegs m12 (Z.add A2' 16) (to_bytes (zr_output zr))),
    forall (SO12 : rw_cells psegs m12 AddrAU.d_sc_out (cons (C8 (Z_to_bv 64 (Z.add A2' 16))) nil)),
    forall (PR1112 : presFA AI F (winVA F) m11 m12),
    EX.evtF psegs RNG2 (fun ms' : machine_state => ImplA.implMDA RNG2 (bindD (znote psa_so set_so_psa (app (DslBytes.s "def_params lvl=") (app (sdecZ (Z.sub (Z.modulo b0 11) 1)) (app (DslBytes.s " st=") (app (sdecZ (Z.modulo b1 5)) (app (DslBytes.s " rc=") (app (sdecZ (zr_rc zr)) (app (DslBytes.s " pend=") (app (udecZ pend) (app (DslBytes.s " bits=") (app (sdecZ pbits) nl))))))))))) (fun _ : unit => bindD match zr_output zr with | nil => ret tt | cons z0 l => zreport psa_so set_so_psa (DslBytes.s "  out") (zr_rc zr) (cons z0 l) end (fun _ : unit => bindD (ZArmsGen.note_msg psa_so set_so_psa (zr_strm zr)) (fun _ : unit => ret (ZArmsD.rc_okZ (zr_rc zr))))) (sd_h d10 (set_nthN slot (d_h d10) {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hnv DEF_USED |}))) st2 (fun (r : prod Z (dstate AsanCtrl.aptr zt zobj)) (s' : PStateA) (RNG' : ExecF.footprint) (ms'0 : machine_state) => ImplA.implMDA RNG' (accountD (Z.of_N 4) (fst r) (snd r)) s' (fun (r0 : prod unit (dstate AsanCtrl.aptr zt zobj)) (s'0 : PStateA) (RNG'0 : ExecF.footprint) (ms'1 : machine_state) => and (AFpZone.fpk (ac_L F) RNG RNG'0) (arm_postA (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA) LibRepA.hpA AI glob_shzA F 4 d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP_A) s0 r0 s'0 RNG'0 ms'1)) ms'0) ms') (MS (mkR (Z_to_bv 64 W4.AU4_RET_PARAMS) (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP_A) u0 u1 u2 s0 (Z_to_bv 64 (ac_s1 F)) (Z_to_bv 64 (zr_rc zr)) n1 n2 n3 n4 n5 n6 n7 (Z_to_bv 64 pv) (Z_to_bv 64 c0) (Z_to_bv 64 2) (Z_to_bv 64 (Z.modulo (Z.add c0 (Z.mul 256 c1)) 16385)) (Z_to_bv 64 (Z.sub (Z.modulo b0 11) 1)) (Z_to_bv 64 (shadow_of (ac_fr F))) (Z_to_bv 64 (Z.modulo b1 5)) a25 (Z_to_bv 64 (V_A F)) (Z_to_bv 64 (Z.add (V_A F) 576)) u3 u4 u5 u6) FR2 (ret_pc (Z_to_bv 64 W4.AU4_RET_PARAMS)) fc12 None m12 (seg_rom psegs)).
  Proof.
    intros F RNG d s s0 s3 fc m AOK ES1 S1T c ROOM0 NOK NLE NSK A32 ALO LOS SPAB AB47 SMF3x SMF0 AOKs AL AH V S1T47 m1 C1 PR01 slot hnv z ds d2 st2 RNG2 FPLE2 FR2 pv SLT FP2 b0 b1 S1 SEP S1L4 S18_4 m5 NWs NWv PR15 C360_5 MF05 LA5 LBL5 HP5 cf FSZ FBK F8 KL5 SH60 FR1128 ALO' LOS' SHF jb0 jb2 jb4 BA0 BA2 BA4 SB0 SB17 SB19 FRB SHF0 SEPB SHS1 IFR IS1 FRS1 IMG0 RS208 RS200 RPP RPB W3BAND WSBAND PV0 PV8 PVB PVFR m6 MU6 WM6 SH16_6 SH18_6 PP6 PB6 d6 ds' zr c7 c0 c1 oc d10 prc pend pbits EPD m7 PR67 LA7 LBL7 errv7 MO7 HP7 NTH6 PSL7 SK7 sj0 w152 w232 SWJ0 SW152 SW232 p2' A2' IN2L' ZB1 SOR7 PVH PVS1 PVSH32 m8 a25 W8 MU8 WM8 SW160_8 SW168_8 PR78 W10 m10 c10 LA8 LBL8 HP8 MF610 OCR MU810 WM810 HW10 DJW10 m11 W11 MU11 WM11 SW232_11 SW152_11 PWS10 DI10 PR1011 LVR STR u0 u1 u2 n1 n2 n3 n4 n5 n6 n7 u3 u4 u5 u6 fc12 m12 FRM12 RCR MC12 DI12 CUR12 OLEN OBY OUT12 SO12 PR1112.
        set (d12 := DSt.sd_h d10 (set_nthN slot (DSt.d_h d10)
                      {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hnv DEF_USED |})) in *.
        assert (NTH12 : nthN slot (DSt.d_h d12) h_empty
                        = {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hnv DEF_USED |}).
        { subst d12. cbn [DSt.d_h DSt.sd_h]. apply HS.nthN_set_nthN_sameA.
          rewrite (vw_h_len _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.di_wf _ DI10)). clear - SLT; lia. }
        (* ---- the frame carried from m6 / m7 to m12: the slots, the two locals and their shadow bytes ---- *)
        assert (PSL12 : pslotsA F m12).
        { eapply (LF.pslotsA_presFA AI F (winVA F) m11 m12 ES1 S1T47 NWs PR1112).
          eapply (pslotsA_munch4 F m10 m11 W11); [| exact MU11| exact WM11| | | |];
            [| subst W11; cbn [disjoint_from]; clear - PVS1 PVB ALO' AL ES1; repeat split; try exact I; lia ..].
          eapply (pslotsA_munch4 F m8 m10 W10); [| exact MU810| exact WM810| | | |];
            [| subst W10; cbn [disjoint_from]; clear - SEP ES1; unfold V_A, A_V_OFF, A_V_SIZE in *; repeat split; try exact I; lia ..].
          eapply (pslotsA_munch4 F m7 m8 W8); [exact PSL7| exact MU8| exact WM8| | | |];
            subst W8; cbn [disjoint_from]; clear - PVS1 PVB ALO' AL ES1; repeat split; try exact I; lia. }
        destruct (slot200_208_4 F m12 PSL12) as (S200_12 & S208_12).
        assert (SHFR : shadow_of (ac_fr F) + 60 <= ac_fr F + 480 \/ ac_fr F + 1128 <= shadow_of (ac_fr F) + 4).
        { pose proof (MA.fk_fsize_2048 cf FSZ) as F2048'.
          rewrite SHF; unfold SHB; clear - FBK FRB FSZ AL F8 F2048'; Z.div_mod_to_equations; lia. }
        assert (BANDC : forall A cs, ((ac_fr F + 32 <= A /\ A + Z.of_nat (cells_size cs) <= ac_fr F + 480)
                          \/ (shadow_of (ac_fr F) + 4 <= A /\ A + Z.of_nat (cells_size cs) <= shadow_of (ac_fr F) + 60)) ->
                          rw_cells psegs m6 A cs -> rw_cells psegs m12 A cs).
        { intros A cs HA H.
          (* the band and the shadow band sit below the stack (FR1128 / SH60) and apart from the stream (PVB / PVFR) *)
          assert (STKA : ac_fr F + 1128 <= ac_lo F /\ shadow_of (ac_fr F) + 60 <= ac_lo F) by (clear - FR1128 ALO' SH60 AL; lia).
          assert (DJB : forall W, Forall (fun iv : Z * Z => ac_lo F <= fst iv \/ (pv <= fst iv /\ snd iv <= pv + 112)
                                                    \/ (ac_fr F + 480 <= fst iv /\ snd iv <= ac_fr F + 1128)) W ->
                                disjoint_from W A (Z.of_nat (cells_size cs))).
          { intros W HW. induction HW as [|[l h] W' X _ IH]; cbn [disjoint_from]; [exact I|]. cbn [fst snd] in X.
            split; [clear - X HA STKA PVB KL5 SH60 PVFR SHFR; lia| exact IH]. }
          eapply (band_presFA4 AI F (winVA F) m11 m12); [exact AOK| exact NWv| exact PR1112| exact HA|].
          eapply rw_cells_transport; [| exact MU11| exact WM11| apply DJB; subst W11;
            repeat (apply Forall_cons; [cbn [fst snd]; clear - ES1 LOS'; lia|]); apply Forall_nil].
          eapply rw_cells_transport; [| exact MU810| exact WM810| apply DJB; subst W10;
            repeat (apply Forall_cons; [cbn [fst snd]; clear - ES1 LOS'; unfold V_A, A_V_OFF in *; lia|]); apply Forall_nil].
          eapply rw_cells_transport; [| exact MU8| exact WM8| apply DJB; subst W8;
            repeat (apply Forall_cons; [cbn [fst snd]; clear - ES1 LOS'; lia|]); apply Forall_nil].
          eapply (band_presFA4 AI F (winVA F) m6 m7); [exact AOK| exact NWv| exact PR67| exact HA| exact H]. }
        assert (PP12 : rw_cells psegs m12 (ac_fr F + 128) [C4 (wz 0)])
          by (apply BANDC; [left; cbn [cells_size csize Nat.add]; clear; lia| exact PP6]).
        assert (PB12 : rw_cells psegs m12 (ac_fr F + 144) [C4 (wz 0)])
          by (apply BANDC; [left; cbn [cells_size csize Nat.add]; clear; lia| exact PB6]).
        assert (SH16_12 : rw_cells psegs m12 (shadow_of (ac_fr F) + 16) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 (Z_to_bv 8 4)])
          by (apply BANDC; [right; cbn [cells_size csize Nat.add]; clear; lia| exact SH16_6]).
        assert (SH18_12 : rw_cells psegs m12 (shadow_of (ac_fr F) + 18) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 (Z_to_bv 8 4)])
          by (apply BANDC; [right; cbn [cells_size csize Nat.add]; clear; lia| exact SH18_6]).
        destruct (proj1 (MA.MemInvAc_iff LIBA HPA AI glob_shzA F RNG2 d12 st2 m12 c10) MC12) as (LA12 & LBL12 & errv12 & MO12).
        pose proof MO12 as (_ & _ & _ & _ & _ & HP12 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI12 & STK12 & _ & _ & SZS12 & _).
        (* ==== target_run+0xd38: s3 := rc ; deflatePending(s, &pend.i, &bits.i) (        's dpend4A) ==== *)
        eapply W4.au4_s7 with (F := FR2) (fc := fc12) (S1 := ac_s1 F) (vA := V_A F) (pv := pv) (PP := ac_fr F + 128) (PB := ac_fr F + 144);
          first [ exact S208_12 | exact S200_12 | (clear - FRB AH; lia) | exact S1L4 | exact RS208 | exact RS200 | idtac ].
        rewrite <- PWS10.
        eapply EX.evtF_cut.
        { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A04_dp.dpend4A AI glob_shzA DPEND F RNG2 d12 st2 m12 c10 slot
                    (zr_strm zr) ds' (Z.lor hnv DEF_USED) (wz 0) (wz 0));
            first [ exact AOKs | exact FP2 | exact MC12 | exact SLT | exact NTH12 | exact PP12 | exact PB12 | exact SH16_12 | exact SH18_12
                  | exact SZS12 | exact FRM12
                  | exact (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_fkbandA.fkband_actxA AI FKSHW F RNG2 _ LA12 LBL12 m12 AOKs HP12))
                  | (match goal with |- bv_unsigned _ mod 2 = 0 => vm_compute; reflexivity end) ]. }
        cbv beta. intros ms13 PO13.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflatePending_siteO_r2.dpd_postA_r2 in PO13.
        rewrite EPD in PO13. cbv beta iota zeta in PO13.
        destruct PO13 as (v0 & v1 & v2 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & v3 & v4 & v5 & v6 & fc13 & m13 & -> & FRM13 & PRCR & PENDR & BITSR
                          & MC13 & PP13 & PB13 & PR1213 & MU13 & WM13).
        rewrite PWS10 in *.
        destruct (pend_cells4A ds' prc pend pbits EPD) as (EP1 & EP2). rewrite EP1 in PP13. rewrite EP2 in PB13.
        (* ==== target_run+0xd54: the two 32-bit loads ; dsl_note(V, fmt, level, strategy, rc, pend, bits) ==== *)
        eapply W4.au4_s8 with (F := FR2) (fc := fc13) (S1 := ac_s1 F) (vA := V_A F) (PP := ac_fr F + 128) (PB := ac_fr F + 144)
                              (pend := pend) (bits := pbits);
          first [ exact PP13 | exact PB13 | (clear - FRB AH; lia) | exact S1L4 | exact PENDR | exact BITSR | exact RPP | exact RPB | idtac ].
        (* ---- the model's output count: d12 is d's arm frame of 6 lines (want_def's), so three more notes fit ---- *)
        assert (MF012 : K25.mf 6 d d12).
        { assert (M6 : K25.mf 6 d d6)
            by (eapply K25.mf_mono; [eapply K25.mf_trans; [exact MF05| subst d6; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM2A.hstore_mf0;
                                                           exact MF05| lia| lia]| lia]).
          assert (M10 : K25.mf 6 d d10) by (eapply K25.mf_mono; [eapply K25.mf_trans; [exact M6| exact MF610| lia| lia]| lia]).
          eapply K25.mf_mono; [eapply K25.mf_trans; [exact M10| subst d12; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM2A.hstore_mf0;
                                                     exact M10| lia| lia]| lia]. }
        assert (OB12 : DSt.d_out_bytes d12 + 239 * 3 < 2^63).
        { pose proof (K25.mf_out_bytes _ _ _ MF012) as OBk. pose proof ROOM0 as (RM1 & RM2 & RM3).
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX in RM3.
          clear - OBk RM3. lia. }
        (* CUT5-BEGIN *)
        exact (tail4_note F RNG d s s0 fc m AOK ES1 S1T c ROOM0 NOK NLE NSK A32 ALO LOS SPAB AB47 SMF3x SMF0 AOKs AL AH V S1T47 m1 C1 PR01 slot hnv z ds d2 st2 RNG2 FPLE2 FR2 pv SLT FP2 b0 b1 S1 SEP S1L4 S18_4 m5 NWs NWv PR15 C360_5 LA5 LBL5 HP5 cf FSZ FBK KL5 SH60 FR1128 ALO' LOS' SHF jb0 jb2 jb4 BA0 BA2 BA4 SB0 SB17 SB19 FRB SHF0 SEPB SHS1 IFR IS1 FRS1 IMG0 W3BAND WSBAND PV0 PV8 PVB PVFR m6 MU6 WM6 d6 ds' zr c7 c0 c1 pend pbits m7 PR67 LA7 LBL7 errv7 MO7 HP7 NTH6 SK7 sj0 w152 w232 SWJ0 SW152 SW232 p2' A2' IN2L' ZB1 SOR7 PVH PVS1 PVSH32 m8 MU8 WM8 SW160_8 SW168_8 PR78 m10 LA8 LBL8 HP8 OCR MU810 WM810 HW10 DJW10 m11 MU11 WM11 SW232_11 SW152_11 PWS10 PR1011 LVR STR m12 RCR d12 DI12 CUR12 OLEN OBY OUT12 SO12 PR1112 NTH12 PSL12 BANDC SH16_12 SH18_12 v0 v1 v2 k7 v3 v4 v5 v6 fc13 m13 FRM13 PENDR BITSR MC13 PP13 PB13 PR1213 MU13 WM13 MF012 OB12).
        (* CUTEND-PEND *)
  Qed.

  (**      cut (                     ): a tail of dparams_AU4 as one Section lemma, its statement the context and goal
      printed at the cut (cut down to what the tail and the goal name), so the core's Qed does not re-check it *)
  Lemma tail4_m7 :
    forall (F : actxA),
    forall (RNG : ExecF.footprint),
    forall (d : dstate AsanCtrl.aptr zt zobj),
    forall (s : PStateA),
    forall (s0 s3 s9 : bv 64),
    forall (fc : bv 32),
    forall (m : forall _ : bv 64, option (bv 8)),
    forall (AOK : actx_okA F),
    forall (ES1 : eq (ac_s1 F) (ac_sp F)),
    forall (S1T : Z.le (Z.add (ac_s1 F) 536) (ABase.al_top (ac_L F))),
    forall (c : vmc),
    forall (ROOM0 : arm_room d),
    forall (PRG : Z.lt 0 (zlength (d_prog d))),
    forall (NOK : Z.lt (d_n_ok d) (d_budget d)),
    forall (NLE : Z.lt (d_n_liberr d) (d_budget d)),
    forall (NSK : Z.lt (d_n_skip d) (d_budget d)),
    forall (A32 : eq (Z.modulo (ac_sp F) 32) 0),
    forall (ALO : Z.le (Z.add ATOP 4096) (ac_lo F)),
    forall (LOS : Z.le (Z.add (ac_lo F) 131072) (ac_sp F)),
    forall (SPAB : Z.le (Z.add (ac_sp F) 536) (ac_ab F)),
    forall (AB47 : Z.le (ac_ab F) (Z.pow 2 47)),
    forall (SMF3x : FrameOccA.sm_free (ac_L F) (ac_fk F) 3),
    forall (SMF0 : FrameOccA.sm_free (ac_L F) (ac_fk F) 0),
    forall (AOKs : actx_siteA F),
    forall (AL : Z.le 140735332483072 ATOP),
    forall (AH : Z.le ATOP 140737479966720),
    forall (V : VAT psegs m (V_A F) c),
    forall (S1T47 : Z.le (Z.add (ac_s1 F) 536) (Z.pow 2 47)),
    forall (m1 : forall _ : bv 64, option (bv 8)),
    forall (C1 : rw_cells psegs m1 (Z.add (ac_s1 F) 360) (cons (C8 (Z_to_bv 64 (Z.of_N 4))) nil)),
    forall (PR01 : presFA AI F (fun a : Z => or (winVA F a) (and (not (eq (Z.add (ac_s1 F) 360) 0)) (and (Z.le (Z.add (ac_s1 F) 360) a) (Z.lt a (Z.add (Z.add (ac_s1 F) 360) 8))))) m m1),
    forall (slot : N),
    forall (hnv : Z),
    forall (z : zstrm),
    forall (ds : deflate_state),
    forall (d2 : dstate AsanCtrl.aptr zt zobj),
    forall (st2 : PStateA),
    forall (RNG2 : ExecF.footprint),
    forall (FPLE2 : AFpZone.fpk (ac_L F) RNG RNG2),
    forall (o5 o6 : bv 64),
    forall (FR2 : bvmap 5 (bv 64)),
    forall (fc2 : bv 32),
    forall (c2 : vmc),
    forall (pv : Z),
    forall (FRM2 : frm0 fc2),
    forall (SLT : N.lt slot 16),
    forall (HNR : and (Z.le 0 hnv) (Z.lt hnv (Z.pow 2 64))),
    forall (WK2 : BlkKeepC.WK (fst (pair (Some (pair (pair (pair slot hnv) z) ds)) d2))),
    forall (FP2 : fpA F RNG2),
    forall (FSTK2 : ExecF.rng RNG2 (ac_lo F) (Z.sub (ABase.al_top (ac_L F)) (ac_lo F))),
    let P : list (bv 8) := to_bytes (DSt.d_prog d2) in
    let b0 : Z := u8_val (L5.u5_vsA c2 0) P in
    let b1 : Z := u8_val (L5.u5_vsA c2 1) P in
    forall (S1 : eq (fst (A_hsiteS.u8DA (L5.u5_dsA d2 1))) b1),
    forall (B0R : and (Z.le 0 b0) (Z.lt b0 256)),
    forall (B1R : and (Z.le 0 b1) (Z.lt b1 256)),
    forall (SEP : Z.le (Z.add (Z.add (ac_fr F) 480) 648) (ac_s1 F)),
    forall (S1L4 : Z.le 0 (ac_s1 F)),
    forall (S18_4 : eq (Z.modulo (ac_s1 F) 8) 0),
    forall (LO16 : Z.le (Z.add (ac_lo F) 16) (ac_sp F)),
    forall (VSEP : Z.le (Z.add (V_A F) VSIZE) (Z.sub (ac_sp F) 16)),
    forall (m5 : forall _ : bv 64, option (bv 8)),
    forall (NWs : forall (a : Z) (_ : and (Z.le (ac_s1 F) a) (Z.lt a (Z.add (ac_s1 F) 536))), not (winVA F a)),
    forall (NWv : forall (a : Z) (_ : and (Z.le (Z.add (ac_fr F) 32) a) (Z.lt a (Z.add (ac_fr F) 480))), not (winVA F a)),
    forall (PSC5 : pscratchA F m5),
    forall (PR15 : presFA AI F (WD.hnWinA F (Z.add (ac_s1 F) 504)) m1 m5),
    forall (C360_5 : rw_cells psegs m5 (Z.add (ac_s1 F) 360) (cons (C8 (Z_to_bv 64 (Z.of_N 4))) nil)),
    forall (DI5 : dinv (L5.u5_dsA d2 2)),
    forall (MF05 : K25.mf (Z.add 6 0) d (L5.u5_dsA d2 2)),
    forall (LA5 LBL5 : list (prod (prod AsanCtrl.aptr Z) Z)),
    forall (HP5 : AMalloc_iface.AHEAP AI (ac_L F) RNG2 (psa_m st2) (app (map to_ablock (app (ac_lb F) (app LA5 LBL5))) (ac_fk F)) m5),
    forall (cf : Z),
    forall (FSZ : Z.le 1128 (BA.AF.fk_fsize cf)),
    forall (FBK : or (and (Z.le 6533120 (ac_fr F)) (Z.le (Z.add (ac_fr F) (BA.AF.fk_fsize cf)) 2147446784)) (and (Z.le 17594333495296 (ac_fr F)) (Z.le (Z.add (ac_fr F) (BA.AF.fk_fsize cf)) ATOP))),
    forall (F8 : eq (ac_fr F) (Z.mul 8 (Z.div (ac_fr F) 8))),
    forall (KL5 : Z.lt 2147446784 (Z.add (shadow_of (ac_fr F)) 4)),
    forall (SH60 : Z.le (Z.add (shadow_of (ac_fr F)) 60) 17594333495296),
    forall (IHF : Z.le 6533120 (ac_fr F)),
    forall (FR1128 : Z.le (Z.add (ac_fr F) 1128) ATOP),
    forall (ALO' : Z.le (Z.add ATOP 4096) (ac_lo F)),
    forall (LOS' : Z.le (Z.add (ac_lo F) 131072) (ac_sp F)),
    forall (SPAB' : Z.le (Z.add (ac_sp F) 536) (ac_ab F)),
    forall (SHF : eq (shadow_of (ac_fr F)) (Z.add (Z.div (ac_fr F) 8) SHB)),
    forall (jb0 jb2 jb4 : list (bv 8)),
    forall (BA0 : rw_cells psegs m5 (Z.add (ac_fr F) 32) (cons (CB 96 jb0) nil)),
    forall (BA2 : rw_cells psegs m5 (Z.add (Z.add (ac_fr F) 32) 100) (cons (CB 12 jb2) nil)),
    forall (BA4 : rw_cells psegs m5 (Z.add (Z.add (ac_fr F) 32) 116) (cons (CB 332 jb4) nil)),
    forall (SB0 : rw_cells psegs m5 (Z.add (shadow_of (ac_fr F)) 4) (firstn 12 ASpFrame.fkband_cells)),
    forall (SB17 : rw_cells psegs m5 (Z.add (shadow_of (ac_fr F)) 17) (firstn 1 (skipn 13 ASpFrame.fkband_cells))),
    forall (SB19 : rw_cells psegs m5 (Z.add (shadow_of (ac_fr F)) 19) (skipn 15 ASpFrame.fkband_cells)),
    forall (IMGB : Z.lt 6533120 2147450880),
    forall (FRB : and (Z.le 0 (ac_fr F)) (Z.le (Z.add (ac_fr F) 2048) ATOP)),
    forall (SHF0 : Z.le 0 (shadow_of (ac_fr F))),
    forall (SEPB : or (Z.le (Z.add (shadow_of (ac_fr F)) 60) (Z.add (ac_fr F) 32)) (Z.le (Z.add (ac_fr F) 480) (Z.add (shadow_of (ac_fr F)) 4))),
    forall (SHS1 : Z.le (Z.add (shadow_of (ac_fr F)) 24) (ac_s1 F)),
    forall (IFR : Z.le 6533120 (ac_fr F)),
    forall (IS1 : Z.le 6533120 (ac_s1 F)),
    forall (FRS1 : Z.le (Z.add (ac_fr F) 480) (ac_s1 F)),
    forall (IMG0 : Z.le 0 6533120),
    forall (RS208 : EX.rng RNG2 (Z.add (ac_s1 F) 208) 8),
    forall (RS200 : EX.rng RNG2 (Z.add (ac_s1 F) 200) 8),
    forall (RS424 : EX.rng RNG2 (Z.add (ac_s1 F) 424) 8),
    forall (RPP : EX.rng RNG2 (Z.add (ac_fr F) 128) 4),
    forall (RPB : EX.rng RNG2 (Z.add (ac_fr F) 144) 4),
    forall (RSCO : EX.rng RNG2 AddrAU.d_sc_out 8),
    forall (W3BAND : BA.bandA F (cons (pair (Z.add (shadow_of (ac_fr F)) 16) (Z.add (shadow_of (ac_fr F)) 17)) (cons (pair (Z.add (ac_fr F) 128) (Z.add (Z.add (ac_fr F) 128) 4)) (cons (pair (Z.add (shadow_of (ac_fr F)) 18) (Z.add (shadow_of (ac_fr F)) 19)) (cons (pair (Z.add (ac_fr F) 144) (Z.add (Z.add (ac_fr F) 144) 4)) nil))))),
    forall (WSBAND : BA.bandA F (cons (pair (Z.add (shadow_of (ac_fr F)) 16) (Z.add (shadow_of (ac_fr F)) 17)) (cons (pair (Z.add (shadow_of (ac_fr F)) 18) (Z.add (shadow_of (ac_fr F)) 19)) nil))),
    forall (PWS5 : eq (nthN slot (pws (L5.u5_vsA c2 2)) 0) pv),
    forall (PV0 : Z.lt 0 pv),
    forall (PV8 : eq (Z.modulo pv 8) 0),
    forall (PVB : or (and (Z.le 6533120 pv) (Z.le (Z.add pv 112) 2147446784)) (and (Z.le (Z.add 17594333495296 16) pv) (Z.le (Z.add pv 112) ATOP))),
    forall (RPV : EX.rng RNG2 pv 112),
    forall (RPVS : CalleeF6a.win_shad_rng RNG2 pv 112),
    forall (PVFR : or (Z.le (Z.add pv 112) (ac_fr F)) (Z.le (Z.add (ac_fr F) 1128) pv)),
    forall (VFR : Z.le (Z.add (V_A F) A_V_SIZE) (Z.add (ac_fr F) 1128)),
    forall (m6 : forall _ : bv 64, option (bv 8)),
    forall (MU6 : munch (cons (pair (Z.add (shadow_of (ac_fr F)) 16) (Z.add (shadow_of (ac_fr F)) 17)) (cons (pair (Z.add (ac_fr F) 128) (Z.add (Z.add (ac_fr F) 128) 4)) (cons (pair (Z.add (shadow_of (ac_fr F)) 18) (Z.add (shadow_of (ac_fr F)) 19)) (cons (pair (Z.add (ac_fr F) 144) (Z.add (Z.add (ac_fr F) 144) 4)) nil)))) m5 m6),
    forall (WM6 : wmono psegs m5 m6),
    forall (SH16_6 : rw_cells psegs m6 (Z.add (shadow_of (ac_fr F)) 16) (cons (Cells.C1 (Z_to_bv 8 4)) nil)),
    forall (SH18_6 : rw_cells psegs m6 (Z.add (shadow_of (ac_fr F)) 18) (cons (Cells.C1 (Z_to_bv 8 4)) nil)),
    forall (PP6 : rw_cells psegs m6 (Z.add (ac_fr F) 128) (cons (C4 (Z_to_bv 64 0)) nil)),
    forall (PB6 : rw_cells psegs m6 (Z.add (ac_fr F) 144) (cons (C4 (Z_to_bv 64 0)) nil)),
    forall (PSL6 : pslotsA F m6),
    let d6 : DSt.dstate AsanCtrl.aptr zt zobj := DSt.sd_h (L5.u5_dsA d2 2) (set_nthN slot (DSt.d_h (L5.u5_dsA d2 2)) (def_e_set4 z ds hnv)) in
    forall (ds' : deflate_state),
    forall (zr : ZRet),
    forall (ESP : eq (DeflateGz.deflateParams_pm (hd_lookup (zt_heads (DSt.d_t (L5.u5_dsA d6 2))) (ds_gzhead ds)) ds {| zc_input := nil; zc_avail_out := Z.of_N (N.modulo (Z.to_N (Z.add (fst (A_hsiteS.u8DA d6)) (Z.mul 256 (fst (A_hsiteS.u8DA (L5.u5_dsA d6 1)))))) 16385); zc_strm := z |} (Z.sub (Z.modulo b0 11) 1) (Z.modulo b1 5)) (pair ds' zr)),
    forall (prc pend pbits : Z),
    forall (EPD : eq (DeflateApi2.deflatePending14_m ds') (pair (pair prc pend) pbits)),
    forall (r1 r5 r6 r7 r10 r11 r15 r16 r17 r28 r29 : bv 64),
    forall (m7 : forall _ : bv 64, option (bv 8)),
    let c7 : vmc := set_h (L5.u5_vsA c2 2) (set_nth (N.to_nat slot) (mv_h (L5.u5_vsA c2 2)) (pair (pair (h_kind (def_e_set4 z ds hnv)) pv) (h_n (def_e_set4 z ds hnv)))) in
    forall (MC7 : MemInvAc (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA) LibRepA.hpA AI glob_shzA F RNG2 d6 st2 m7 c7),
    forall (PWS7 : eq (pws c7) (pws (L5.u5_vsA c2 2))),
    forall (PR67 : presFA AI F (winVA F) m6 m7),
    EX.evtF psegs RNG2 (fun ms' : machine_state => ImplA.implMDA RNG2 (bindD (znote psa_so set_so_psa (app (DslBytes.s "def_params lvl=") (app (sdecZ (Z.sub (Z.modulo b0 11) 1)) (app (DslBytes.s " st=") (app (sdecZ (Z.modulo b1 5)) (app (DslBytes.s " rc=") (app (sdecZ (zr_rc zr)) (app (DslBytes.s " pend=") (app (udecZ pend) (app (DslBytes.s " bits=") (app (sdecZ pbits) nl))))))))))) (fun _ : unit => bindD match zr_output zr with | nil => ret tt | cons z0 l => zreport psa_so set_so_psa (DslBytes.s "  out") (zr_rc zr) (cons z0 l) end (fun _ : unit => bindD (ZArmsGen.note_msg psa_so set_so_psa (zr_strm zr)) (fun _ : unit => ret (ZArmsD.rc_okZ (zr_rc zr))))) (sd_h (L5.u5_dsA d6 2) (set_nthN slot (d_h (L5.u5_dsA d6 2)) {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hnv DEF_USED |}))) st2 (fun (r : prod Z (dstate AsanCtrl.aptr zt zobj)) (s' : PStateA) (RNG' : ExecF.footprint) (ms'0 : machine_state) => ImplA.implMDA RNG' (accountD (Z.of_N 4) (fst r) (snd r)) s' (fun (r0 : prod unit (dstate AsanCtrl.aptr zt zobj)) (s'0 : PStateA) (RNG'0 : ExecF.footprint) (ms'1 : machine_state) => and (AFpZone.fpk (ac_L F) RNG RNG'0) (arm_postA (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA) LibRepA.hpA AI glob_shzA F 4 d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP_A) s0 r0 s'0 RNG'0 ms'1)) ms'0) ms') (MS (mkR r1 (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP_A) r5 r6 r7 s0 (Z_to_bv 64 (ac_s1 F)) r10 r11 (Z_to_bv 64 pv) (Z_to_bv 64 pv) (Z_to_bv 64 (h_n (def_e_set4 z ds hnv))) r15 r16 r17 (Z_to_bv 64 pv) s3 (Z_to_bv 64 2) (Z_to_bv 64 (Z.add (ac_fr F) 160)) (Z_to_bv 64 (u8_val (L5.u5_vsA c2 0) P)) (Z_to_bv 64 (shadow_of (ac_fr F))) (Z_to_bv 64 (u8_val (L5.u5_vsA c2 1) P)) s9 (Z_to_bv 64 (V_A F)) (Z_to_bv 64 (Z.add (V_A F) 576)) r28 r29 o5 o6) FR2 (ret_pc (Z_to_bv 64 W4.AU4_RET_HSET)) fc2 None m7 (seg_rom psegs)).
  Proof.
    intros F RNG d s s0 s3 s9 fc m AOK ES1 S1T c ROOM0 PRG NOK NLE NSK A32 ALO LOS SPAB AB47 SMF3x SMF0 AOKs AL AH V S1T47 m1 C1 PR01 slot hnv z ds d2 st2 RNG2 FPLE2 o5 o6 FR2 fc2 c2 pv FRM2 SLT HNR WK2 FP2 FSTK2 P b0 b1 S1 B0R B1R SEP S1L4 S18_4 LO16 VSEP m5 NWs NWv PSC5 PR15 C360_5 DI5 MF05 LA5 LBL5 HP5 cf FSZ FBK F8 KL5 SH60 IHF FR1128 ALO' LOS' SPAB' SHF jb0 jb2 jb4 BA0 BA2 BA4 SB0 SB17 SB19 IMGB FRB SHF0 SEPB SHS1 IFR IS1 FRS1 IMG0 RS208 RS200 RS424 RPP RPB RSCO W3BAND WSBAND PWS5 PV0 PV8 PVB RPV RPVS PVFR VFR m6 MU6 WM6 SH16_6 SH18_6 PP6 PB6 PSL6 d6 ds' zr ESP prc pend pbits EPD r1 r5 r6 r7 r10 r11 r15 r16 r17 r28 r29 m7 c7 MC7 PWS7 PR67.
        (* ---- the frame at m7: the invariant opened, the stream's facts, the slots, the scratch words, sc_out ---- *)
        destruct (proj1 (MA.MemInvAc_iff LIBA HPA AI glob_shzA F RNG2 d6 st2 m7 c7) MC7) as (LA7 & LBL7 & errv7 & MO7).
        pose proof MO7 as (_ & _ & _ & _ & SCR7 & HP7 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI7 & STK7 & _ & _ & SZS7 & _).
        assert (NTH6 : nthN slot (DSt.d_h d6) h_empty = def_e_set4 z ds hnv).
        { subst d6. cbn [DSt.d_h DSt.sd_h]. apply HS.nthN_set_nthN_sameA.
          rewrite (vw_h_len _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.di_wf _ DI5)). clear - SLT; lia. }
        assert (PWS7' : nthN slot (pws c7) 0 = pv) by (rewrite PWS7; exact PWS5).
        destruct (strm4 F RNG2 d6 st2 m7 c7 LA7 LBL7 errv7 slot z ds (Z.lor hnv DEF_USED) AOKs MO7 SLT NTH6)
          as (_ & _ & _ & CUR7 & SHS7 & _ & _ & _ & _).
        rewrite PWS7' in CUR7, SHS7.
        destruct CUR7 as (ni7 & ai7 & no7 & ao7 & CN7 & CA7 & CO7 & CV7).
        pose proof (LF.pslotsA_presFA AI F (winVA F) m6 m7 ES1 S1T47 NWs PR67 PSL6) as PSL7.
        destruct (slot392_424_4 F m7 PSL7) as (S392_7 & S424_7).
        assert (SK6 : A2P.scrkA F m6).
        { eapply (A2P.scrkA_munchA F m5 m6 _ (A2P.scrkA_of_pscratchA F m5 PSC5) MU6 WM6); [lia| rewrite ES1; clear - A32; Z.div_mod_to_equations; lia| |].
          - cbn [disjoint_from]. clear - SEPB SHS1 FRS1 SHF0. repeat split; try exact I; lia.
          - cbn [disjoint_from]. rewrite (MA.shadow_of_div (ac_s1 F)). rewrite SHF. unfold SHB.
            clear - FBK FSZ FRB FR1128 ALO' LOS' ES1 AL S1T47 IMG0. Z.div_mod_to_equations. repeat split; try exact I; lia. }
        pose proof (scrkA_presFA4 AI F (winVA F) m6 m7 AOK ES1 S1T47 NWs PR67 SK6) as SK7.
        destruct (scr_words4 F m7 SK7) as (sj0 & w152 & w160 & w168 & w232 & SWJ0 & SW152 & SW160 & SW168 & SW232).
        pose proof SCR7 as (_ & T2_7 & _ & _ & LA0' & p1' & p2' & p3' & p4' & A1' & A2' & A3' & A4' & jI' & jO' & jD' & ELA'
                            & _ & SCO7 & _ & _ & _ & SJ27 & _).
        assert (IN2L' : In (p2', A2', 16400) (ac_lb F ++ LA7 ++ LBL7)).
        { apply in_or_app; right; apply in_or_app; left; rewrite ELA'; apply in_or_app; right; right; right; left; reflexivity. }
        pose proof (MA.blkA_range AI _ _ _ F LA7 LBL7 m7 _ HP7 IN2L') as (ZB1 & _ & _).
        unfold ab3_addr, ab3_size in ZB1. cbn [fst snd] in ZB1.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in ZB1.
        assert (SOR7 : 0 <= A2' + 16 < 2^64) by (clear - ZB1 IMG0 AH; lia).
        (* the stream's three shadow bytes (zero) and the footprint *)
        pose proof (shz0_at4 m7 pv 0 PV8 ltac:(lia) ltac:(lia) SHS7) as SHZ0. rewrite Z.add_0_r in SHZ0.
        pose proof (shz0_at4 m7 pv 1 PV8 ltac:(lia) ltac:(lia) SHS7) as SHZ8.
        replace (pv + 8 * Z.of_nat 1) with (pv + 8) in SHZ8 by lia.
        pose proof (shz0_at4 m7 pv 3 PV8 ltac:(lia) ltac:(lia) SHS7) as SHZ24.
        replace (pv + 8 * Z.of_nat 3) with (pv + 24) in SHZ24 by lia.
        pose proof (shz0_at4 m7 pv 4 PV8 ltac:(lia) ltac:(lia) SHS7) as SHZ32.
        replace (pv + 8 * Z.of_nat 4) with (pv + 32) in SHZ32 by lia.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in RPVS.
        assert (RSV0 : EX.rng RNG2 (Z.shiftr pv 3 + SHB) 1)
          by (eapply EX.rng_sub; [exact RPVS| |]; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; unfold SHB;
              clear - PV0 PV8; Z.div_mod_to_equations; lia).
        assert (RSV8 : EX.rng RNG2 (Z.shiftr (pv + 8) 3 + SHB) 1)
          by (eapply EX.rng_sub; [exact RPVS| |]; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; unfold SHB;
              clear - PV0 PV8; Z.div_mod_to_equations; lia).
        assert (RSV24 : EX.rng RNG2 (Z.shiftr (pv + 24) 3 + SHB) 1)
          by (eapply EX.rng_sub; [exact RPVS| |]; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; unfold SHB;
              clear - PV0 PV8; Z.div_mod_to_equations; lia).
        assert (RSV32 : EX.rng RNG2 (Z.shiftr (pv + 32) 3 + SHB) 1)
          by (eapply EX.rng_sub; [exact RPVS| |]; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; unfold SHB;
              clear - PV0 PV8; Z.div_mod_to_equations; lia).
        assert (RP0 : EX.rng RNG2 pv 8) by (eapply EX.rng_sub; [exact RPV| clear; lia| clear; lia]).
        assert (RP8 : EX.rng RNG2 (pv + 8) 4) by (eapply EX.rng_sub; [exact RPV| clear; lia| clear; lia]).
        assert (RP24 : EX.rng RNG2 (pv + 24) 8) by (eapply EX.rng_sub; [exact RPV| clear; lia| clear; lia]).
        assert (RP32 : EX.rng RNG2 (pv + 32) 4) by (eapply EX.rng_sub; [exact RPV| clear; lia| clear; lia]).
        assert (RS392 : EX.rng RNG2 (ac_s1 F + 392) 8) by (eapply EX.rng_sub; [exact FSTK2| clear - ES1 LOS S1T; lia| clear - ES1 LOS S1T; lia]).
        assert (RS160 : EX.rng RNG2 (ac_s1 F + 160) 8) by (eapply EX.rng_sub; [exact FSTK2| clear - ES1 LOS S1T; lia| clear - ES1 LOS S1T; lia]).
        assert (RS168 : EX.rng RNG2 (ac_s1 F + 168) 8) by (eapply EX.rng_sub; [exact FSTK2| clear - ES1 LOS S1T; lia| clear - ES1 LOS S1T; lia]).
        (* the stream's place: in a heap block of an app region, so apart from its shadow and from the real frame *)
        assert (PVA : AddrAU.img_hi <= pv /\ pv + 112 <= 2^47 /\ pv + 112 <= ac_s1 F
                      /\ (Z.shiftr pv 3 + SHB + 5 <= pv \/ pv + 112 <= Z.shiftr pv 3 + SHB)
                      /\ (Z.shiftr pv 3 + SHB + 5 <= ac_s1 F \/ ac_s1 F + 536 <= Z.shiftr pv 3 + SHB)
                      /\ (Z.shiftr (pv + 32) 3 + SHB + 1 <= pv + 24 \/ pv + 40 <= Z.shiftr (pv + 32) 3 + SHB)).
        { rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. unfold SHB.
          clear - PVB PV0 PV8 IMGB AL AH ALO' LOS' ES1. Z.div_mod_to_equations. lia. }
        destruct PVA as (IPV & PVH & PVS1 & PVSH & PVSS & PVSH32).
        (* ==== target_run+0xbf8: s 8-aligned (UBSan) ; s5 := the shadow offset ; next_in := 0 ; avail_in := 0 ;
                next_out := sc_out (s1 + 160 / + 168: its shadow address and its address) ; dsl_u8(V) (the u16's low byte) ==== *)
        eapply W4.au4_s4 with (F := FR2) (fc := fc2) (S1 := ac_s1 F) (vA := V_A F) (pv := pv) (sout := A2' + 16);
          first [ exact MI7 | exact S392_7 | exact CN7 | exact CA7 | exact CO7 | exact SW160 | exact SW168
                | exact S424_7 | exact SCO7 | exact SHZ0 | exact SHZ8 | exact SHZ24
                | (clear - PV0 PVH PV8 SOR7 IPV IS1 PVS1 PVSH PVSS; lia)
                | exact RS392 | exact RP0 | exact RP8 | exact RP24 | exact RS160 | exact RS168 | exact RS424 | exact RSCO | exact RSV0 | exact RSV8 | exact RSV24 | idtac ].
        intros m8 a11 a25 MU8 WM8 MI8 CN8 CA8 CO8 SW160_8 SW168_8.
        set (W8 := [(pv, pv + 8); (pv + 8, pv + 12); (ac_s1 F + 160, ac_s1 F + 168); (ac_s1 F + 168, ac_s1 F + 176); (pv + 24, pv + 32)]) in MU8.
        assert (DI6 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d6).
        { subst d6. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM2A.hstore_dinv;
            [exact DI5| reflexivity| unfold K_DEF; lia| cbn [def_e_set4 h_n]; apply lor_u64_4; [exact HNR| unfold DEF_USED; lia]]. }
        assert (CV8 : rw_cells psegs m8 (pv + 32) [C4 ao7]).
        { eapply rw_cells_transport; [exact CV7| exact MU8| exact WM8|]. subst W8. cbn [disjoint_from cells_size csize Nat.add].
          clear - PVS1 PV0. repeat split; try exact I; lia. }
        assert (STK8 : stk psegs m8 (ac_lo F) (ac_sp F)).
        { eapply stk_transport_disjoint; [exact STK7| exact MU8| exact WM8|]. subst W8. cbn [disjoint_from].
          clear - PVB AL ALO' LOS' ES1 PV0. repeat split; try exact I; lia. }
        destruct (CURC F RNG2 d6 st2 m7 m8 c7 LA7 LBL7 errv7 slot z ds (Z.lor hnv DEF_USED) pv (ac_sp F) W8 AOKs MO7 DI6 SLT NTH6 PWS7'
                    ltac:(clear - LOS; lia) ltac:(clear; lia) MU8 WM8 MI8) as (MC8 & PR78).
        { subst W8. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.cur_ivlA.
          constructor; [cbn [fst snd]; split; [clear; lia| left; intros a Ha; left; clear - Ha; lia]|].
          constructor; [cbn [fst snd]; split; [clear; lia| left; intros a Ha; right; left; clear - Ha; lia]|].
          constructor; [cbn [fst snd]; split; [clear; lia| right; right; clear - ES1 SPAB'; lia]|].
          constructor; [cbn [fst snd]; split; [clear; lia| right; right; clear - ES1 SPAB'; lia]|].
          constructor; [cbn [fst snd]; split; [clear; lia| left; intros a Ha; right; right; left; clear - Ha; lia]| constructor]. }
        { exists (wz 0), (wz 0), (wz (A2' + 16)), ao7. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.zs_curwA.
          rewrite ?Z.add_0_r.
          repeat (first [split; [exact CN8|] | split; [exact CA8|] | split; [exact CO8|] | split; [exact CV8|]]);
          first [exact CN8| exact CA8| exact CO8| exact CV8]. }
        { exact STK8. }
        (* ==== target_run+0xc6c .. +0xc7c: the u16's two bytes, dsl_u8(V) twice (the placed AU site proof) ==== *)
        assert (PLP6 : 0 < Z.of_nat (length (DSt.d_prog d6))).
        { subst d6. cbn [DSt.d_prog DSt.sd_h]. rewrite (K25.mf_prog _ _ _ MF05). exact PRG. }
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.entry_sitesA LIBA HPA AI glob_shzA F RNG2 d6 st2 m8 c7 AOK FP2 MC8 PLP6)
          as ES6. cbv zeta in ES6.
        destruct ES6 as (V8 & PB8 & MI8' & PRE8 & _ & STK8' & _ & ATL8 & _ & PLO8 & PLEN8 & SHB8 & SZV8 & SZP8 & AMV8 & AMP8 & IHV8
                         & RST8 & RIM8 & RV18 & RVS8 & RP18 & RPS8).
        set (P6 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes (DSt.d_prog d6)) in *.
        eapply (L5.u8_contA _ RNG2 (ac_sp F) (V_A F) (ac_lo F) (VmCells.mv_prog c7) (VmCells.mv_prog_len c7) (L5.u5_vsA c7 0) P6 m8 FR2 fc2);
          [ reflexivity | reflexivity | exact V8 | exact PB8 | exact MI8' | exact (L5.u5_preA _ _ _ 0 PRE8) | exact STK8' | exact LO16 | exact ATL8
          | right; exact VSEP | exact PLO8 | exact PLEN8 | exact SHB8 | exact SZV8 | exact SZP8 | exact AMV8 | exact AMP8
          | exact IHV8 | exact RST8 | exact RIM8 | exact RV18 | exact RVS8 | exact RP18 | exact RPS8 | ].
        intros e1 g11 g12 g13 g14 g15 m9 MU9 WM9 MI9 V9 PB9 ST9 SHB9 SZV9 SZP9.
        change (set_pc (L5.u5_vsA c7 0) (u8_pc (L5.u5_vsA c7 0))) with (L5.u5_vsA c7 1) in V9.
        eapply (W4.au4_s5 FR2 fc2 (ac_s1 F) (V_A F)); first [exact S1L4 | exact S1T47 | exact S18_4 | idtac].
        eapply (L5.u8_contA _ RNG2 (ac_sp F) (V_A F) (ac_lo F) (VmCells.mv_prog c7) (VmCells.mv_prog_len c7) (L5.u5_vsA c7 1) P6 m9 FR2 fc2);
          [ reflexivity | reflexivity | exact V9 | exact PB9 | exact MI9 | exact (L5.u5_preA _ _ _ 1 PRE8) | exact ST9 | exact LO16 | exact ATL8
          | right; exact VSEP | exact PLO8 | exact PLEN8 | exact SHB9 | exact SZV9 | exact SZP9 | exact AMV8 | exact AMP8
          | exact IHV8 | exact RST8 | exact RIM8 | exact RV18 | exact RVS8 | exact RP18 | exact RPS8 | ].
        intros e2 h11 h12 h13 h14 h15 m10 MU10 WM10 MI10 V10 PB10 ST10 SHB10 SZV10 SZP10.
        change (set_pc (L5.u5_vsA c7 1) (u8_pc (L5.u5_vsA c7 1))) with (L5.u5_vsA c7 2) in V10.
        (* ---- the invariant after the reads; the model's u16 in the machine's bytes ---- *)
        destruct (proj1 (MA.MemInvAc_iff LIBA HPA AI glob_shzA F RNG2 d6 st2 m8 c7) MC8) as (LA8 & LBL8 & errv8 & MO8).
        pose proof MO8 as (_ & REL8 & WF8 & _ & _ & HP8 & _).
        pose proof (L5.u5_simA HPA (ac_pay F) (ac_cfg F) d6 c7 0 REL8 WF8) as (_ & _ & _ & _ & _ & S0').
        pose proof (L5.u5_simA HPA (ac_pay F) (ac_cfg F) d6 c7 1 REL8 WF8) as (_ & _ & _ & _ & _ & S1').
        pose proof (L5.u5_simA HPA (ac_pay F) (ac_cfg F) d6 c7 2 REL8 WF8) as (REL10 & WF10 & K610 & MF610 & DI610 & _).
        change (L5.u5_dsA d6 0) with d6 in S0'.
        rewrite S0', S1' in ESP.
        set (c0 := u8_val (L5.u5_vsA c7 0) P6) in *. set (c1 := u8_val (L5.u5_vsA c7 1) P6) in *.
        assert (C0R : 0 <= c0 < 256) by apply u8_val_range. assert (C1R : 0 <= c1 < 256) by apply u8_val_range.
        assert (EOC : Z.of_N (Z.to_N (c0 + 256 * c1) mod 16385) = (c0 + 256 * c1) mod 16385)
          by (rewrite N2Z.inj_mod, Z2N.id by (clear - C0R C1R; lia); reflexivity).
        rewrite EOC in ESP.
        set (oc := (c0 + 256 * c1) mod 16385) in *.
        assert (OCR : 0 <= oc <= 16384)
          by (subst oc; pose proof (Z.mod_pos_bound (c0 + 256 * c1) 16385 ltac:(clear; lia)) as MB; clear - MB; lia).
        pose proof (L5.u5_vsA_keep c7 2) as (EAR10 & EH10 & _ & EP10 & EL10).
        set (W10 := [(V_A F + 16, V_A F + 24); (ac_sp F - 16, ac_sp F)]) in MU9, MU10.
        assert (MU810 : munch W10 m8 m10) by (eapply munch_trans; [exact MU9| exact MU10]).
        assert (WM810 : wmono psegs m8 m10) by (eapply wmono_trans; [exact WM9| exact WM10]).
        assert (HW10 : Forall (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.VSw F) W10).
        { unfold W10, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.VSw. unfold V_A, A_V_OFF, A_V_SIZE in *.
          constructor; [right; cbn [fst snd]; lia|]. constructor; [left; cbn [fst snd]; lia| constructor]. }
        set (d10 := L5.u5_dsA d6 2) in *. set (c10 := L5.u5_vsA c7 2) in *.
        assert (MC10 : MemInvAc LIBA HPA AI glob_shzA F RNG2 d10 st2 m10 c10).
        { eapply (L5.closeVS5 LIBA HPA AI glob_shzA LRF LRV GSF ACIF ACIB F RNG2 d6 d10 st2 m8 m10 W10 c7 c10
                    LA8 LBL8 errv8 MO8 AOKs MU810 WM810 HW10 MI10 ST10 V10 REL10 WF10 EAR10 EH10);
            pose proof K610 as (KP' & KC' & KF' & KH' & KT' & KA' & KB' & KS' & KN' & _); assumption. }
        pose proof K610 as (_ & _ & _ & KH10 & KT10 & _).
        (* the cells carried from m7 to m10 (the reads write V and the stack only) *)
        assert (DJ10 : forall A n, ac_sp F <= A -> A + n <= 2^47 \/ AddrAU.img_hi <= A ->
                         (A + n <= V_A F \/ V_A F + A_V_SIZE <= A) -> A + n <= ac_sp F - 16 \/ ac_sp F <= A -> disjoint_from W10 A n).
        { intros A n _ _ H1 H2. subst W10. cbn [disjoint_from]. clear - H1 H2. unfold V_A, A_V_OFF, A_V_SIZE in *. repeat split; try exact I; lia. }
        assert (VPV : pv + 112 <= V_A F \/ V_A F + A_V_SIZE <= pv) by (clear - PVFR VFR; unfold V_A, A_V_OFF, A_V_SIZE in *; lia).
        assert (DJW10 : forall A n, (A + n <= V_A F \/ V_A F + A_V_SIZE <= A) -> (A + n <= ac_sp F - 16 \/ ac_sp F <= A) ->
                          disjoint_from W10 A n).
        { intros A n H1 H2. subst W10. cbn [disjoint_from]. clear - H1 H2. unfold V_A, A_V_OFF, A_V_SIZE in *. repeat split; try exact I; lia. }
        assert (CN10 : rw_cells psegs m10 pv [C8 (wz 0)])
          by (eapply rw_cells_transport; [exact CN8| exact MU810| exact WM810| apply DJW10; cbn [cells_size csize Nat.add]; clear - VPV PVS1 ES1; lia]).
        assert (CA10 : rw_cells psegs m10 (pv + 8) [C4 (wz 0)])
          by (eapply rw_cells_transport; [exact CA8| exact MU810| exact WM810| apply DJW10; cbn [cells_size csize Nat.add]; clear - VPV PVS1 ES1; lia]).
        assert (CO10 : rw_cells psegs m10 (pv + 24) [C8 (wz (A2' + 16))])
          by (eapply rw_cells_transport; [exact CO8| exact MU810| exact WM810| apply DJW10; cbn [cells_size csize Nat.add]; clear - VPV PVS1 ES1; lia]).
        assert (CV10 : rw_cells psegs m10 (pv + 32) [C4 ao7])
          by (eapply rw_cells_transport; [exact CV8| exact MU810| exact WM810| apply DJW10; cbn [cells_size csize Nat.add]; clear - VPV PVS1 ES1; lia]).
        assert (SW152_10 : rw_cells psegs m10 (ac_s1 F + 152) [C8 w152]).
        { eapply rw_cells_transport; [| exact MU810| exact WM810| apply DJW10; cbn [cells_size csize Nat.add]; clear - SEP ES1; unfold V_A, A_V_OFF, A_V_SIZE in *; lia].
          eapply rw_cells_transport; [exact SW152| exact MU8| exact WM8|]. subst W8. cbn [disjoint_from cells_size csize Nat.add].
          clear - PVS1. repeat split; try exact I; lia. }
        assert (SW232_10 : rw_cells psegs m10 (ac_s1 F + 232) [C8 w232]).
        { eapply rw_cells_transport; [| exact MU810| exact WM810| apply DJW10; cbn [cells_size csize Nat.add]; clear - SEP ES1; unfold V_A, A_V_OFF, A_V_SIZE in *; lia].
          eapply rw_cells_transport; [exact SW232| exact MU8| exact WM8|]. subst W8. cbn [disjoint_from cells_size csize Nat.add].
          clear - PVS1. repeat split; try exact I; lia. }
        assert (SCO10 : rw_cells psegs m10 AddrAU.d_sc_out [C8 (wz (A2' + 16))]).
        { assert (IDS : AddrAU.img_lo <= AddrAU.d_sc_out /\ AddrAU.d_sc_out + 8 <= AddrAU.img_hi) by (split; unfold Z.le; vm_compute; discriminate).
          eapply rw_cells_transport; [| exact MU810| exact WM810| apply DJW10; cbn [cells_size csize Nat.add]; clear - IDS IFR FRS1 ES1; unfold V_A, A_V_OFF, A_V_SIZE in *; lia].
          eapply rw_cells_transport; [exact SCO7| exact MU8| exact WM8|]. subst W8. cbn [disjoint_from cells_size csize Nat.add].
          clear - IDS IPV IS1 PV0. repeat split; try exact I; lia. }
        assert (SHZ32_10 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro psegs m10 (Z.shiftr (pv + 32) 3 + SHB) [Z_to_bv 8 0]).
        { change (Z.shiftr (pv + 32) 3 + SHB) with (shadow_of (pv + 32)).
          assert (SP32 : shadow_of (pv + 32) = (pv + 32) / 8 + SHB) by apply MA.shadow_of_div.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro in *.
          eapply bytes_at_transport; [| exact MU810| apply DJW10; cbn [length]; rewrite SP32; unfold SHB;
                                        clear - PVB PV0 FBK FSZ IHF FR1128 VFR AH AL ALO' LOS' ES1; unfold V_A, A_V_OFF, A_V_SIZE in *; Z.div_mod_to_equations; lia].
          eapply bytes_at_transport; [exact SHZ32| exact MU8|]. subst W8. cbn [disjoint_from length]. rewrite SP32. unfold SHB.
          clear - PVB PV0 PVS1 ES1 S1L4 AH AL ALO' LOS'. Z.div_mod_to_equations. repeat split; try exact I; lia. }
        assert (RS152 : EX.rng RNG2 (ac_s1 F + 152) 8) by (eapply EX.rng_sub; [exact FSTK2| clear - ES1 LOS S1T; lia| clear - ES1 LOS S1T; lia]).
        assert (RS232 : EX.rng RNG2 (ac_s1 F + 232) 8) by (eapply EX.rng_sub; [exact FSTK2| clear - ES1 LOS S1T; lia| clear - ES1 LOS S1T; lia]).
        (* ==== target_run+0xc7c: avail_out's address and shadow address parked ; avail_out := oc ; the level / strategy / oc
                arithmetic ; deflateParams(s, level, strategy) ==== *)
        eapply W4.au4_s6 with (F := FR2) (fc := fc2) (S1 := ac_s1 F) (vA := V_A F) (pv := pv) (b0 := b0) (b1 := b1) (c0 := c0) (c1 := c1);
          first [ exact MI10 | exact CV10 | exact SW152_10 | exact SW232_10 | exact SHZ32_10
                | (clear - PV0 PVH PV8 B0R B1R C0R C1R PVS1 PVSH PVSS; lia) | exact RP32 | exact RS152 | exact RS232 | exact RSV32 | idtac ].
        intros m11 w5 w6 w8 y13 y14 E6 E8 E5 MU11 WM11 MI11 SW232_11 SW152_11 CV11. subst w5 w6 w8.
        fold oc in CV11.
        set (W11 := [(ac_s1 F + 232, ac_s1 F + 240); (ac_s1 F + 152, ac_s1 F + 160); (pv + 32, pv + 36)]) in MU11.
        assert (DJW11 : forall A n, A + n <= pv + 32 \/ pv + 36 <= A -> (A + n <= ac_s1 F + 152 \/ ac_s1 F + 240 <= A) ->
                          (A + n <= ac_s1 F + 232 \/ ac_s1 F + 160 <= A) -> disjoint_from W11 A n).
        { intros A n H1 H2 H3. subst W11. cbn [disjoint_from]. clear - H1 H2 H3. repeat split; try exact I; lia. }
        assert (CN11 : rw_cells psegs m11 pv [C8 (wz 0)])
          by (eapply rw_cells_transport; [exact CN10| exact MU11| exact WM11| apply DJW11; cbn [cells_size csize Nat.add]; clear - PVS1; lia]).
        assert (CA11 : rw_cells psegs m11 (pv + 8) [C4 (wz 0)])
          by (eapply rw_cells_transport; [exact CA10| exact MU11| exact WM11| apply DJW11; cbn [cells_size csize Nat.add]; clear - PVS1; lia]).
        assert (CO11 : rw_cells psegs m11 (pv + 24) [C8 (wz (A2' + 16))])
          by (eapply rw_cells_transport; [exact CO10| exact MU11| exact WM11| apply DJW11; cbn [cells_size csize Nat.add]; clear - PVS1; lia]).
        assert (SCO11 : rw_cells psegs m11 AddrAU.d_sc_out [C8 (wz (A2' + 16))]).
        { assert (IDS : AddrAU.img_lo <= AddrAU.d_sc_out /\ AddrAU.d_sc_out + 8 <= AddrAU.img_hi) by (split; unfold Z.le; vm_compute; discriminate).
          eapply rw_cells_transport; [exact SCO10| exact MU11| exact WM11| apply DJW11; cbn [cells_size csize Nat.add]; clear - IDS IPV IS1; lia]. }
        assert (ST11 : stk psegs m11 (ac_lo F) (ac_sp F)).
        { eapply stk_transport_disjoint; [exact ST10| exact MU11| exact WM11|]. subst W11. cbn [disjoint_from].
          clear - PVS1 ES1 PVB ALO'. repeat split; try exact I; lia. }
        destruct (proj1 (MA.MemInvAc_iff LIBA HPA AI glob_shzA F RNG2 d10 st2 m10 c10) MC10) as (LA10 & LBL10 & errv10 & MO10).
        assert (NTH10 : nthN slot (DSt.d_h d10) h_empty = def_e_set4 z ds hnv) by (rewrite KH10; exact NTH6).
        assert (PWS10 : nthN slot (pws c10) 0 = pv) by (subst c10; rewrite L5.u5_pwsA; exact PWS7').
        assert (DI10 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d10) by exact (DI610 DI6).
        destruct (CURC F RNG2 d10 st2 m10 m11 c10 LA10 LBL10 errv10 slot z ds (Z.lor hnv DEF_USED) pv (ac_sp F) W11 AOKs MO10 DI10 SLT NTH10 PWS10
                    ltac:(clear - LOS; lia) ltac:(clear; lia) MU11 WM11 MI11) as (MC11 & PR1011).
        { subst W11. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.cur_ivlA.
          constructor; [cbn [fst snd]; split; [clear; lia| right; right; clear - ES1 SPAB'; lia]|].
          constructor; [cbn [fst snd]; split; [clear; lia| right; right; clear - ES1 SPAB'; lia]|].
          constructor; [cbn [fst snd]; split; [clear; lia| left; intros a Ha; right; right; right; clear - Ha; lia]| constructor]. }
        { exists (wz 0), (wz 0), (wz (A2' + 16)), (wz oc). unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.zs_curwA.
          rewrite ?Z.add_0_r.
          repeat (first [split; [exact CN11|] | split; [exact CA11|] | split; [exact CO11|] | split; [exact CV11|]]);
          first [exact CN11| exact CA11| exact CO11| exact CV11]. }
        { exact ST11. }
        (* ==== +0xd34: deflateParams(s, level, strategy) (        's Pf/AU_A04_dp.dpar4A: the guards from dsk_blk and Pdef) ==== *)
        destruct (proj1 (MA.MemInvAc_iff LIBA HPA AI glob_shzA F RNG2 d10 st2 m11 c10) MC11) as (LA11 & LBL11 & errv11 & MO11).
        pose proof MO11 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SZS11 & _).
        pose proof (MPSd F RNG2 d10 st2 m11 (ex_intro _ c10 MC11)) as PSD11.
        assert (PD11 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.BudKeepC.Pdef (DSt.d_t d10) z ds)
          by (apply (PSD11 slot); rewrite NTH10; reflexivity).
        assert (BLKds : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdRdiBlkDefU.dsk_blk ds)
          by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.BlkSiteA.wk_someA slot hnv z ds WK2).
        assert (LVR : -1 <= b0 mod 11 - 1 <= 9) by (pose proof (Z.mod_pos_bound b0 11 ltac:(clear; lia)) as MB; clear - MB; lia).
        assert (STR : 0 <= b1 mod 5 <= 4) by (pose proof (Z.mod_pos_bound b1 5 ltac:(clear; lia)) as MB; clear - MB; lia).
        assert (CUR11 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflateParams_siteO_r2.zs_curwA m11 (nthN slot (pws c10) 0)
                          (wz 0) (wz 0) (wz (A2' + 16)) (wz oc)).
        { rewrite PWS10. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflateParams_siteO_r2.zs_curwA. rewrite ?Z.add_0_r.
          split; [exact CN11|]. split; [exact CA11|]. split; [exact CO11| exact CV11]. }
        rewrite <- PWS10.
        eapply EX.evtF_cut.
        { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A04_dp.dpar4A AI glob_shzA DPAR F RNG2 d10 st2 m11 c10 slot z ds
                    (Z.lor hnv DEF_USED) (b0 mod 11 - 1) (b1 mod 5) oc (A2' + 16));
            first [ exact AOKs | exact FP2 | exact MC11 | exact DI10 | exact SLT | exact NTH10
                  | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdHdrpApiU.used_set hnv)
                  | exact SCO11 | exact CUR11 | exact SOR7 | exact OCR | exact LVR | exact STR | exact BLKds | exact PD11
                  | exact SZS11 | exact FRM2
                  | (match goal with |- bv_unsigned _ mod 2 = 0 => vm_compute; reflexivity end) ]. }
        cbv beta. intros ms12 PO12.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflateParams_siteO_r2.dpar_postA_r2 in PO12.
        rewrite ESP in PO12. cbv beta iota zeta in PO12.
        destruct PO12 as (u0 & u1 & u2 & n1 & n2 & n3 & n4 & n5 & n6 & n7 & u3 & u4 & u5 & u6 & fc12 & m12 & -> & FRM12 & RCR & MC12 & DI12
                          & CUR12 & OLEN & OBY & OUT12 & SO12 & PR1112).
        rewrite PWS10 in *.
        (* CUT3-BEGIN *)
        exact (tail4_pend F RNG d s s0 s3 fc m AOK ES1 S1T c ROOM0 NOK NLE NSK A32 ALO LOS SPAB AB47 SMF3x SMF0 AOKs AL AH V S1T47 m1 C1 PR01 slot hnv z ds d2 st2 RNG2 FPLE2 FR2 pv SLT FP2 b0 b1 S1 SEP S1L4 S18_4 m5 NWs NWv PR15 C360_5 MF05 LA5 LBL5 HP5 cf FSZ FBK F8 KL5 SH60 FR1128 ALO' LOS' SHF jb0 jb2 jb4 BA0 BA2 BA4 SB0 SB17 SB19 FRB SHF0 SEPB SHS1 IFR IS1 FRS1 IMG0 RS208 RS200 RPP RPB W3BAND WSBAND PV0 PV8 PVB PVFR m6 MU6 WM6 SH16_6 SH18_6 PP6 PB6 ds' zr c7 c0 c1 prc pend pbits EPD m7 PR67 LA7 LBL7 errv7 MO7 HP7 NTH6 PSL7 SK7 sj0 w152 w232 SWJ0 SW152 SW232 p2' A2' IN2L' ZB1 SOR7 PVH PVS1 PVSH32 m8 a25 MU8 WM8 SW160_8 SW168_8 PR78 m10 LA8 LBL8 HP8 MF610 OCR MU810 WM810 HW10 DJW10 m11 MU11 WM11 SW232_11 SW152_11 PWS10 DI10 PR1011 LVR STR u0 u1 u2 n1 n2 n3 n4 n5 n6 n7 u3 u4 u5 u6 fc12 m12 FRM12 RCR MC12 DI12 CUR12 OLEN OBY OUT12 SO12 PR1112).
  Qed.

  (**      cut (                     ): a tail of dparams_AU4 as one Section lemma, its statement the context and goal
      printed at the cut (cut down to what the tail and the goal name), so the core's Qed does not re-check it *)
  Lemma skip4 :
    forall (F : actxA),
    forall (RNG : ExecF.footprint),
    forall (d : dstate AsanCtrl.aptr zt zobj),
    forall (s0 s3 s9 : bv 64),
    forall (fc : bv 32),
    forall (m : forall _ : bv 64, option (bv 8)),
    forall (AOK : actx_okA F),
    forall (ES1 : eq (ac_s1 F) (ac_sp F)),
    forall (S1T : Z.le (Z.add (ac_s1 F) 536) (ABase.al_top (ac_L F))),
    forall (NOK : Z.lt (d_n_ok d) (d_budget d)),
    forall (NLE : Z.lt (d_n_liberr d) (d_budget d)),
    forall (NSK : Z.lt (d_n_skip d) (d_budget d)),
    forall (A32 : eq (Z.modulo (ac_sp F) 32) 0),
    forall (AOKs : actx_siteA F),
    forall (AL : Z.le 140735332483072 ATOP),
    forall (S1T47 : Z.le (Z.add (ac_s1 F) 536) (Z.pow 2 47)),
    forall (m1 : forall _ : bv 64, option (bv 8)),
    forall (C1 : rw_cells psegs m1 (Z.add (ac_s1 F) 360) (cons (C8 (Z_to_bv 64 (Z.of_N 4))) nil)),
    forall (PR01 : presFA AI F (fun a : Z => or (winVA F a) (and (not (eq (Z.add (ac_s1 F) 360) 0)) (and (Z.le (Z.add (ac_s1 F) 360) a) (Z.lt a (Z.add (Z.add (ac_s1 F) 360) 8))))) m m1),
    forall (d2 : dstate AsanCtrl.aptr zt zobj),
    forall (st2 : PStateA),
    forall (RNG2 : ExecF.footprint),
    forall (FPLE2 : AFpZone.fpk (ac_L F) RNG RNG2),
    forall (o0 o1 o2 q6 q7 o3 o4 o5 o6 : bv 64),
    forall (FR2 : bvmap 5 (bv 64)),
    forall (fc2 : bv 32),
    forall (c2 : vmc),
    forall (pv : Z),
    forall (FRM2 : frm0 fc2),
    forall (WRES : eq pv 0),
    forall (FP2 : fpA F RNG2),
    forall (hw3 : bv 64),
    let P : list (bv 8) := to_bytes (DSt.d_prog d2) in
    let b1 : Z := u8_val (L5.u5_vsA c2 1) P in
    forall (S1 : eq (fst (A_hsiteS.u8DA (L5.u5_dsA d2 1))) b1),
    forall (a2' v11 v12 v13 v14 v15 : bv 64),
    forall (m5 : forall _ : bv 64, option (bv 8)),
    forall (MI5 : mem_inv psegs m5),
    forall (MC5 : MemInvAc (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA) LibRepA.hpA AI glob_shzA F RNG2 (L5.u5_dsA d2 2) st2 m5 (L5.u5_vsA c2 2)),
    forall (PSL5 : pslotsA F m5),
    forall (PSC5 : pscratchA F m5),
    forall (PR15 : presFA AI F (WD.hnWinA F (Z.add (ac_s1 F) 504)) m1 m5),
    forall (C360_5 : rw_cells psegs m5 (Z.add (ac_s1 F) 360) (cons (C8 (Z_to_bv 64 (Z.of_N 4))) nil)),
    forall (DI5 : dinv (L5.u5_dsA d2 2)),
    forall (MF05 : K25.mf (Z.add 6 0) d (L5.u5_dsA d2 2)),
    forall (S200 : rw_cells psegs m5 (Z.add (ac_s1 F) 200) (cons (C8 (Z_to_bv 64 (Z.add (ac_fr F) 144))) nil)),
    forall (S208 : rw_cells psegs m5 (Z.add (ac_s1 F) 208) (cons (C8 (Z_to_bv 64 (Z.add (ac_fr F) 128))) nil)),
    forall (S424 : rw_cells psegs m5 (Z.add (ac_s1 F) 424) (cons (C8 (Z_to_bv 64 SF.A_SCO_BASE)) nil)),
    forall (LA5 LBL5 : list (prod (prod AsanCtrl.aptr Z) Z)),
    forall (HP5 : AMalloc_iface.AHEAP AI (ac_L F) RNG2 (psa_m st2) (app (map to_ablock (app (ac_lb F) (app LA5 LBL5))) (ac_fk F)) m5),
    forall (A2 : Z),
    forall (SCO5 : rw_cells psegs m5 AddrAU.d_sc_out (cons (C8 (Z_to_bv 64 (Z.add A2 16))) nil)),
    forall (cf : Z),
    forall (FSZ : Z.le 1128 (BA.AF.fk_fsize cf)),
    forall (FBK : or (and (Z.le 6533120 (ac_fr F)) (Z.le (Z.add (ac_fr F) (BA.AF.fk_fsize cf)) 2147446784)) (and (Z.le 17594333495296 (ac_fr F)) (Z.le (Z.add (ac_fr F) (BA.AF.fk_fsize cf)) ATOP))),
    forall (FR1128 : Z.le (Z.add (ac_fr F) 1128) ATOP),
    forall (ALO' : Z.le (Z.add ATOP 4096) (ac_lo F)),
    forall (LOS' : Z.le (Z.add (ac_lo F) 131072) (ac_sp F)),
    forall (SPAB' : Z.le (Z.add (ac_sp F) 536) (ac_ab F)),
    forall (AB47' : Z.le (ac_ab F) (Z.pow 2 47)),
    forall (SHF : eq (shadow_of (ac_fr F)) (Z.add (Z.div (ac_fr F) 8) SHB)),
    forall (jb0 jb1 jb2 jb3 jb4 : list (bv 8)),
    forall (BA0 : rw_cells psegs m5 (Z.add (ac_fr F) 32) (cons (CB 96 jb0) nil)),
    forall (BAP : rw_cells psegs m5 (Z.add (ac_fr F) 128) (cons (C4 (le_bytes_to_word jb1)) nil)),
    forall (BA2 : rw_cells psegs m5 (Z.add (Z.add (ac_fr F) 32) 100) (cons (CB 12 jb2) nil)),
    forall (BAB : rw_cells psegs m5 (Z.add (ac_fr F) 144) (cons (C4 (le_bytes_to_word jb3)) nil)),
    forall (BA4 : rw_cells psegs m5 (Z.add (Z.add (ac_fr F) 32) 116) (cons (CB 332 jb4) nil)),
    forall (SB0 : rw_cells psegs m5 (Z.add (shadow_of (ac_fr F)) 4) (firstn 12 ASpFrame.fkband_cells)),
    forall (SB16 : rw_cells psegs m5 (Z.add (shadow_of (ac_fr F)) 16) (cons (Cells.C1 (Z_to_bv 8 248)) nil)),
    forall (SB17 : rw_cells psegs m5 (Z.add (shadow_of (ac_fr F)) 17) (firstn 1 (skipn 13 ASpFrame.fkband_cells))),
    forall (SB18 : rw_cells psegs m5 (Z.add (shadow_of (ac_fr F)) 18) (cons (Cells.C1 (Z_to_bv 8 248)) nil)),
    forall (SB19 : rw_cells psegs m5 (Z.add (shadow_of (ac_fr F)) 19) (skipn 15 ASpFrame.fkband_cells)),
    let hnz : Z := bv_unsigned hw3 in
    forall (HC5' : rw_cells psegs m5 (Z.add (ac_s1 F) 504) (cons (C8 (Z_to_bv 64 hnz)) nil)),
    forall (HNZR : and (Z.le 0 hnz) (Z.lt hnz (Z.pow 2 64))),
    forall (FRB : and (Z.le 0 (ac_fr F)) (Z.le (Z.add (ac_fr F) 2048) ATOP)),
    forall (SHF0 : Z.le 0 (shadow_of (ac_fr F))),
    forall (SEPB : or (Z.le (Z.add (shadow_of (ac_fr F)) 60) (Z.add (ac_fr F) 32)) (Z.le (Z.add (ac_fr F) 480) (Z.add (shadow_of (ac_fr F)) 4))),
    forall (SHS1 : Z.le (Z.add (shadow_of (ac_fr F)) 24) (ac_s1 F)),
    forall (ISH : Z.le 6533120 (shadow_of (ac_fr F))),
    forall (IFR : Z.le 6533120 (ac_fr F)),
    forall (IS1 : Z.le 6533120 (ac_s1 F)),
    forall (FRS1 : Z.le (Z.add (ac_fr F) 480) (ac_s1 F)),
    forall (IMG0 : Z.le 0 6533120),
    forall (SOR : and (Z.le 0 (Z.add A2 16)) (Z.lt (Z.add A2 16) (Z.pow 2 64))),
    forall (RS208 : EX.rng RNG2 (Z.add (ac_s1 F) 208) 8),
    forall (RS200 : EX.rng RNG2 (Z.add (ac_s1 F) 200) 8),
    forall (RS424 : EX.rng RNG2 (Z.add (ac_s1 F) 424) 8),
    forall (RS504 : EX.rng RNG2 (Z.add (ac_s1 F) 504) 8),
    forall (RS360 : EX.rng RNG2 (Z.add (ac_s1 F) 360) 8),
    forall (RPP : EX.rng RNG2 (Z.add (ac_fr F) 128) 4),
    forall (RPB : EX.rng RNG2 (Z.add (ac_fr F) 144) 4),
    forall (RSH16 : EX.rng RNG2 (Z.add (shadow_of (ac_fr F)) 16) 1),
    forall (RSH18 : EX.rng RNG2 (Z.add (shadow_of (ac_fr F)) 18) 1),
    forall (RSCO : EX.rng RNG2 AddrAU.d_sc_out 8),
    forall (W3BAND : BA.bandA F (cons (pair (Z.add (shadow_of (ac_fr F)) 16) (Z.add (shadow_of (ac_fr F)) 17)) (cons (pair (Z.add (ac_fr F) 128) (Z.add (Z.add (ac_fr F) 128) 4)) (cons (pair (Z.add (shadow_of (ac_fr F)) 18) (Z.add (shadow_of (ac_fr F)) 19)) (cons (pair (Z.add (ac_fr F) 144) (Z.add (Z.add (ac_fr F) 144) 4)) nil))))),
    forall (WSBAND : BA.bandA F (cons (pair (Z.add (shadow_of (ac_fr F)) 16) (Z.add (shadow_of (ac_fr F)) 17)) (cons (pair (Z.add (shadow_of (ac_fr F)) 18) (Z.add (shadow_of (ac_fr F)) 19)) nil))),
    ExecF.evtF psegs RNG2 (fun ms' : machine_state => ImplA.implMDA RNG2 (ret DSL_SKIP (L5.u5_dsA d2 2)) st2 (fun (r : prod Z (dstate AsanCtrl.aptr zt zobj)) (s' : PStateA) (RNG' : ExecF.footprint) (ms'0 : machine_state) => ImplA.implMDA RNG' (accountD (Z.of_N 4) (fst r) (snd r)) s' (fun (r0 : prod unit (dstate AsanCtrl.aptr zt zobj)) (s'0 : PStateA) (RNG'0 : ExecF.footprint) (ms'1 : machine_state) => and (AFpZone.fpk (ac_L F) RNG RNG'0) (arm_postA (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA) LibRepA.hpA AI glob_shzA F 4 d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP_A) s0 r0 s'0 RNG'0 ms'1)) ms'0) ms') (MS (mkR a2' (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP_A) o0 o1 o2 s0 (Z_to_bv 64 (ac_s1 F)) (Z_to_bv 64 (u8_val (L5.u5_vsA c2 1) P)) v11 v12 v13 v14 v15 q6 q7 (Z_to_bv 64 pv) s3 (Z_to_bv 64 (Z.add (V_A F) 192)) (Z_to_bv 64 (Z.add (ac_fr F) 160)) (Z_to_bv 64 (u8_val (L5.u5_vsA c2 0) P)) (Z_to_bv 64 (shadow_of (ac_fr F))) (Z_to_bv 64 1) s9 (Z_to_bv 64 (V_A F)) (Z_to_bv 64 (Z.add (V_A F) 576)) o3 o4 o5 o6) FR2 (ret_pc (Z_to_bv 64 W4.AU4_RET_U8B)) fc2 None m5 (seg_rom psegs)).
  Proof.
    intros F RNG d s0 s3 s9 fc m AOK ES1 S1T NOK NLE NSK A32 AOKs AL S1T47 m1 C1 PR01 d2 st2 RNG2 FPLE2 o0 o1 o2 q6 q7 o3 o4 o5 o6 FR2 fc2 c2 pv FRM2 WRES FP2 hw3 P b1 S1 a2' v11 v12 v13 v14 v15 m5 MI5 MC5 PSL5 PSC5 PR15 C360_5 DI5 MF05 S200 S208 S424 LA5 LBL5 HP5 A2 SCO5 cf FSZ FBK FR1128 ALO' LOS' SPAB' AB47' SHF jb0 jb1 jb2 jb3 jb4 BA0 BAP BA2 BAB BA4 SB0 SB16 SB17 SB18 SB19 hnz HC5' HNZR FRB SHF0 SEPB SHS1 ISH IFR IS1 FRS1 IMG0 SOR RS208 RS200 RS424 RS504 RS360 RPP RPB RSH16 RSH18 RSCO W3BAND WSBAND.
      rename WRES into PV0. subst pv.
      eapply W4.au4_s3 with (F := FR2) (fc := fc2) (S1 := ac_s1 F) (vA := V_A F) (SH := shadow_of (ac_fr F))
                            (PP := ac_fr F + 128) (PB := ac_fr F + 144) (pv := 0) (sout := A2 + 16) (hnv := hnz);
        first [ exact MI5 | exact S208 | exact S200 | exact BAP | exact BAB | exact SB16 | exact SB18 | exact S424
              | exact SCO5 | exact HC5'
              | (clear - SHF0 SHS1 SEPB ISH IFR IS1 FRS1 SOR HNZR FRB AL ES1 S1T47 AB47' SPAB' LOS' ALO'; lia)
              | exact RS208 | exact RS200 | exact RPP | exact RPB | exact RSH16 | exact RSH18 | exact RS424 | exact RSCO | exact RS504 | idtac ].
      + (* the skip: pv = 0 *)
        intros m6 y10 _ MU6 WM6 MI6 SH16_6 SH18_6 PP6 PB6.
        assert (C360_6 : rw_cells psegs m6 (ac_s1 F + 360) [C8 (wz (Z.of_N 4))]).
        { eapply rw_cells_transport; [exact C360_5| exact MU6| exact WM6|]. cbn [disjoint_from cells_size csize Nat.add].
          clear - SEPB SHS1 FRS1 SHF0. repeat split; try exact I; lia. }
        eapply W4.au4_skip with (F := FR2) (fc := fc2) (S1 := ac_s1 F) (vA := V_A F) (SH := shadow_of (ac_fr F));
          first [ exact MI6 | exact C360_6 | exact SH16_6 | exact SH18_6
                | (clear - SHF0 SHS1 SEPB ISH IFR IS1 FRS1 FRB AL ES1 S1T47 AB47' SPAB' LOS' ALO'; lia)
                | exact RS360 | exact RSH16 | exact RSH18 | idtac ].
        intros m7 y10' MU7 WM7 MI7 SH16_7 SH18_7 C360_7.
        apply EX.evtF_done. cbv beta iota.
        apply HS.implMDA_retD'. cbv beta. cbn [fst snd].
        change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.DSL_SKIP with 2.
        replace (wz W4.AU_TAIL_CLAMP) with (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.A_TAIL_CLAMP)
          by (apply bv_eq; vm_compute; reflexivity).
        (* the frame at m7 *)
        assert (MC7 : MemInvAc LIBA HPA AI glob_shzA F RNG2 (L5.u5_dsA d2 2) st2 m7 (L5.u5_vsA c2 2)).
        { eapply (BA.minvc_bandA LIBA HPA AI glob_shzA LRF GSF); [| exact AOKs| exact MU7| exact WM7| exact WSBAND| exact MI7].
          eapply (BA.minvc_bandA LIBA HPA AI glob_shzA LRF GSF); [exact MC5| exact AOKs| exact MU6| exact WM6| exact W3BAND| exact MI6]. }
        assert (PSL7 : pslotsA F m7).
        { eapply (pslotsA_band4 F m6 m7 _ AOKs ES1 MU7 WM7 WSBAND). exact (pslotsA_band4 F m5 m6 _ AOKs ES1 MU6 WM6 W3BAND PSL5). }
        assert (MU57 : munch [(shadow_of (ac_fr F) + 16, shadow_of (ac_fr F) + 17); (ac_fr F + 128, ac_fr F + 128 + 4);
                              (shadow_of (ac_fr F) + 18, shadow_of (ac_fr F) + 19); (ac_fr F + 144, ac_fr F + 144 + 4)] m5 m7).
        { eapply munch_trans; [exact MU6|]. eapply munch_weaken; [apply sub_fp_2_4| exact MU7]. }
        assert (WM57 : wmono psegs m5 m7) by (eapply wmono_trans; [exact WM6| exact WM7]).
        assert (SK7 : A2P.scrkA F m7).
        { eapply (A2P.scrkA_munchA F m5 m7 _ (A2P.scrkA_of_pscratchA F m5 PSC5) MU57 WM57); [lia| rewrite ES1; clear - A32; Z.div_mod_to_equations; lia| |].
          - cbn [disjoint_from]. clear - SEPB SHS1 FRS1 SHF0. repeat split; try exact I; lia.
          - cbn [disjoint_from]. rewrite (MA.shadow_of_div (ac_s1 F)). rewrite SHF. unfold SHB.
            clear - FBK FSZ FRB FR1128 ALO' LOS' ES1 AL S1T47 IMG0. Z.div_mod_to_equations. repeat split; try exact I; lia. }
        assert (BAND7 : exists j, rw_cells psegs m7 (ac_fr F + 32) [CB 448 j]).
        { eapply (band_join4 m7 (ac_fr F + 32) jb0 (C4 (wz 0)) jb2 (C4 (wz 0)) jb4); [reflexivity| reflexivity| | | | |].
          - eapply rw_cells_transport; [exact BA0| exact MU57| exact WM57|]. cbn [disjoint_from cells_size csize Nat.add].
            clear - SEPB; repeat split; try exact I; lia.
          - replace (ac_fr F + 32 + 96) with (ac_fr F + 128) by lia.
            eapply rw_cells_transport; [exact PP6| exact MU7| exact WM7|]. cbn [disjoint_from cells_size csize Nat.add].
            clear - SEPB; repeat split; try exact I; lia.
          - eapply rw_cells_transport; [exact BA2| exact MU57| exact WM57|]. cbn [disjoint_from cells_size csize Nat.add].
            clear - SEPB; repeat split; try exact I; lia.
          - replace (ac_fr F + 32 + 112) with (ac_fr F + 144) by lia.
            eapply rw_cells_transport; [exact PB6| exact MU7| exact WM7|]. cbn [disjoint_from cells_size csize Nat.add].
            clear - SEPB; repeat split; try exact I; lia.
          - eapply rw_cells_transport; [exact BA4| exact MU57| exact WM57|]. cbn [disjoint_from cells_size csize Nat.add].
            clear - SEPB; repeat split; try exact I; lia. }
        assert (E248 : Z_to_bv 8 (-8) = Z_to_bv 8 248) by (apply bv_eq; vm_compute; reflexivity).
        rewrite E248 in SH16_7, SH18_7.
        assert (SHB7 : rw_cells psegs m7 (shadow_of (ac_fr F) + 4) SF.fkband_cells).
        { apply shband_join4; [| exact SH16_7| | exact SH18_7|].
          - eapply rw_cells_transport; [exact SB0| exact MU57| exact WM57|].
            change (cells_size (firstn 12 SF.fkband_cells)) with 12%nat. cbn [disjoint_from]. clear - SEPB; repeat split; try exact I; lia.
          - eapply rw_cells_transport; [exact SB17| exact MU57| exact WM57|].
            change (cells_size (firstn 1 (skipn 13 SF.fkband_cells))) with 1%nat. cbn [disjoint_from]. clear - SEPB; repeat split; try exact I; lia.
          - eapply rw_cells_transport; [exact SB19| exact MU57| exact WM57|].
            change (cells_size (skipn 15 SF.fkband_cells)) with 41%nat. cbn [disjoint_from]. clear - SEPB; repeat split; try exact I; lia. }
        pose proof (pscratchA_of4 F m7 SK7 BAND7 SHB7) as PSC7.
        (* the arm window from the entry: the two stores, want_def, the reads (all in winArmA), then the band (winArmShA) *)
        assert (PRA5 : presFA AI F (BA.winArmShA F) m m5).
        { eapply (LF.presFA_trans AI).
          - eapply (LF.presFA_widen AI F); [| exact PR01].
            intros x [X|[_ X]]; [left; left; exact X| left; right; right; right; left; unfold SF.A_SCR3; lia].
          - eapply (LF.presFA_widen AI F); [| exact PR15].
            intros x [X|[_ X]]; [left; left; exact X| left; right; right; right; right; left; unfold SF.A_SCR4; lia]. }
        assert (PRA7 : presFA AI F (winArmA F) m m7).
        { apply (BA.presFA_band_closeA AI F m m7 AOKs).
          eapply (LF.presFA_trans AI); [exact PRA5|].
          eapply (LF.presFA_trans AI);
            [exact (BA.presFA_bandA AI F RNG2 st2 LA5 LBL5 m5 m5 m6 _ HP5 AOKs MU6 WM6 W3BAND)|].
          exact (BA.presFA_bandA AI F RNG2 st2 LA5 LBL5 m5 m6 m7 _ HP5 AOKs MU7 WM7 WSBAND). }
        eapply (acct_exit4 F RNG RNG2 d (L5.u5_dsA d2 2) m m7 st2 (L5.u5_vsA c2 2) 2 2); [lia| reflexivity| exact FPLE2|].
        unfold AP.acct_preA.
        refine (conj AOK (conj ES1 (conj S1T (conj FP2 (conj NOK (conj NLE (conj NSK (conj _ (conj _ (conj MC7 (conj PSL7 (conj PSC7
                  (conj PRA7 (conj DI5 (conj _ FRM2))))))))))))))); [lia| cbn; lia|].
        eapply (K25.mf_arm_frame (6 + 0)); [exact MF05| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX; lia].
  Qed.

  (**      cut (                     ): a tail of dparams_AU4 as one Section lemma, its statement the context and goal
      printed at the cut (cut down to what the tail and the goal name), so the core's Qed does not re-check it *)
  Lemma tail4_some :
    forall (F : actxA),
    forall (RNG : ExecF.footprint),
    forall (d : dstate AsanCtrl.aptr zt zobj),
    forall (s : PStateA),
    forall (s0 s3 s9 : bv 64),
    forall (fc : bv 32),
    forall (m : forall _ : bv 64, option (bv 8)),
    forall (AOK : actx_okA F),
    forall (ES1 : eq (ac_s1 F) (ac_sp F)),
    forall (S1T : Z.le (Z.add (ac_s1 F) 536) (ABase.al_top (ac_L F))),
    forall (c : vmc),
    forall (ROOM0 : arm_room d),
    forall (PRG : Z.lt 0 (zlength (d_prog d))),
    forall (NOK : Z.lt (d_n_ok d) (d_budget d)),
    forall (NLE : Z.lt (d_n_liberr d) (d_budget d)),
    forall (NSK : Z.lt (d_n_skip d) (d_budget d)),
    forall (A32 : eq (Z.modulo (ac_sp F) 32) 0),
    forall (ALO : Z.le (Z.add ATOP 4096) (ac_lo F)),
    forall (LOS : Z.le (Z.add (ac_lo F) 131072) (ac_sp F)),
    forall (SPAB : Z.le (Z.add (ac_sp F) 536) (ac_ab F)),
    forall (AB47 : Z.le (ac_ab F) (Z.pow 2 47)),
    forall (SMF3x : FrameOccA.sm_free (ac_L F) (ac_fk F) 3),
    forall (SMF0 : FrameOccA.sm_free (ac_L F) (ac_fk F) 0),
    forall (AOKs : actx_siteA F),
    forall (AL : Z.le 140735332483072 ATOP),
    forall (AH : Z.le ATOP 140737479966720),
    forall (V : VAT psegs m (V_A F) c),
    forall (S1T47 : Z.le (Z.add (ac_s1 F) 536) (Z.pow 2 47)),
    forall (m1 : forall _ : bv 64, option (bv 8)),
    forall (C1 : rw_cells psegs m1 (Z.add (ac_s1 F) 360) (cons (C8 (Z_to_bv 64 (Z.of_N 4))) nil)),
    forall (PR01 : presFA AI F (fun a : Z => or (winVA F a) (and (not (eq (Z.add (ac_s1 F) 360) 0)) (and (Z.le (Z.add (ac_s1 F) 360) a) (Z.lt a (Z.add (Z.add (ac_s1 F) 360) 8))))) m m1),
    forall (slot : N),
    forall (hnv : Z),
    forall (z : zstrm),
    forall (ds : deflate_state),
    forall (d2 : dstate AsanCtrl.aptr zt zobj),
    forall (st2 : PStateA),
    forall (RNG2 : ExecF.footprint),
    forall (FPLE2 : AFpZone.fpk (ac_L F) RNG RNG2),
    forall (o0 o1 o2 q6 q7 o3 o4 o5 o6 : bv 64),
    forall (FR2 : bvmap 5 (bv 64)),
    forall (fc2 : bv 32),
    forall (c2 : vmc),
    forall (pv : Z),
    forall (FRM2 : frm0 fc2),
    forall (WRES : and (and (Z.lt 0 pv) (Z.lt pv (Z.pow 2 64))) (and (N.lt slot 16) (and (and (Z.le 0 hnv) (Z.lt hnv (Z.pow 2 64))) (and (eq (nthN slot (d_h d2) h_empty) {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |}) (eq (nthN slot (pws c2) 0) pv))))),
    forall (WK2 : BlkKeepC.WK (fst (pair (Some (pair (pair (pair slot hnv) z) ds)) d2))),
    forall (FP2 : fpA F RNG2),
    forall (FSTK2 : ExecF.rng RNG2 (ac_lo F) (Z.sub (ABase.al_top (ac_L F)) (ac_lo F))),
    forall (hw3 : bv 64),
    forall (HW3 : eq hw3 (Z_to_bv 64 hnv)),
    let P : list (bv 8) := to_bytes (DSt.d_prog d2) in
    let b0 : Z := u8_val (L5.u5_vsA c2 0) P in
    let b1 : Z := u8_val (L5.u5_vsA c2 1) P in
    forall (S1 : eq (fst (A_hsiteS.u8DA (L5.u5_dsA d2 1))) b1),
    forall (B0R : and (Z.le 0 b0) (Z.lt b0 256)),
    forall (B1R : and (Z.le 0 b1) (Z.lt b1 256)),
    forall (SEP : Z.le (Z.add (Z.add (ac_fr F) 480) 648) (ac_s1 F)),
    forall (S1L4 : Z.le 0 (ac_s1 F)),
    forall (S18_4 : eq (Z.modulo (ac_s1 F) 8) 0),
    forall (LO16 : Z.le (Z.add (ac_lo F) 16) (ac_sp F)),
    forall (VSEP : Z.le (Z.add (V_A F) VSIZE) (Z.sub (ac_sp F) 16)),
    forall (a2' v11 v12 v13 v14 v15 : bv 64),
    forall (m5 : forall _ : bv 64, option (bv 8)),
    forall (MI5 : mem_inv psegs m5),
    forall (KH : eq (d_h (L5.u5_dsA d2 2)) (d_h d2)),
    forall (MC5 : MemInvAc (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA) LibRepA.hpA AI glob_shzA F RNG2 (L5.u5_dsA d2 2) st2 m5 (L5.u5_vsA c2 2)),
    forall (NWs : forall (a : Z) (_ : and (Z.le (ac_s1 F) a) (Z.lt a (Z.add (ac_s1 F) 536))), not (winVA F a)),
    forall (NWv : forall (a : Z) (_ : and (Z.le (Z.add (ac_fr F) 32) a) (Z.lt a (Z.add (ac_fr F) 480))), not (winVA F a)),
    forall (PSL5 : pslotsA F m5),
    forall (PSC5 : pscratchA F m5),
    forall (PR15 : presFA AI F (WD.hnWinA F (Z.add (ac_s1 F) 504)) m1 m5),
    forall (C360_5 : rw_cells psegs m5 (Z.add (ac_s1 F) 360) (cons (C8 (Z_to_bv 64 (Z.of_N 4))) nil)),
    forall (DI5 : dinv (L5.u5_dsA d2 2)),
    forall (MF05 : K25.mf (Z.add 6 0) d (L5.u5_dsA d2 2)),
    forall (S200 : rw_cells psegs m5 (Z.add (ac_s1 F) 200) (cons (C8 (Z_to_bv 64 (Z.add (ac_fr F) 144))) nil)),
    forall (S208 : rw_cells psegs m5 (Z.add (ac_s1 F) 208) (cons (C8 (Z_to_bv 64 (Z.add (ac_fr F) 128))) nil)),
    forall (S424 : rw_cells psegs m5 (Z.add (ac_s1 F) 424) (cons (C8 (Z_to_bv 64 SF.A_SCO_BASE)) nil)),
    forall (LA5 LBL5 : list (prod (prod AsanCtrl.aptr Z) Z)),
    forall (errv5 : bv 64),
    forall (MO5 : MA.MemInvAo (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA) LibRepA.hpA AI glob_shzA F RNG2 (L5.u5_dsA d2 2) st2 m5 (L5.u5_vsA c2 2) LA5 LBL5 errv5),
    forall (HP5 : AMalloc_iface.AHEAP AI (ac_L F) RNG2 (psa_m st2) (app (map to_ablock (app (ac_lb F) (app LA5 LBL5))) (ac_fk F)) m5),
    forall (A2 : Z),
    forall (SCO5 : rw_cells psegs m5 AddrAU.d_sc_out (cons (C8 (Z_to_bv 64 (Z.add A2 16))) nil)),
    forall (cf : Z),
    forall (FSZ : Z.le 1128 (BA.AF.fk_fsize cf)),
    forall (FBK : or (and (Z.le 6533120 (ac_fr F)) (Z.le (Z.add (ac_fr F) (BA.AF.fk_fsize cf)) 2147446784)) (and (Z.le 17594333495296 (ac_fr F)) (Z.le (Z.add (ac_fr F) (BA.AF.fk_fsize cf)) ATOP))),
    forall (F8 : eq (ac_fr F) (Z.mul 8 (Z.div (ac_fr F) 8))),
    forall (KL5 : Z.lt 2147446784 (Z.add (shadow_of (ac_fr F)) 4)),
    forall (SH60 : Z.le (Z.add (shadow_of (ac_fr F)) 60) 17594333495296),
    forall (IHF : Z.le 6533120 (ac_fr F)),
    forall (FR1128 : Z.le (Z.add (ac_fr F) 1128) ATOP),
    forall (ALO' : Z.le (Z.add ATOP 4096) (ac_lo F)),
    forall (LOS' : Z.le (Z.add (ac_lo F) 131072) (ac_sp F)),
    forall (SPAB' : Z.le (Z.add (ac_sp F) 536) (ac_ab F)),
    forall (AB47' : Z.le (ac_ab F) (Z.pow 2 47)),
    forall (SHF : eq (shadow_of (ac_fr F)) (Z.add (Z.div (ac_fr F) 8) SHB)),
    forall (jb0 jb1 jb2 jb3 jb4 : list (bv 8)),
    forall (BA0 : rw_cells psegs m5 (Z.add (ac_fr F) 32) (cons (CB 96 jb0) nil)),
    forall (BAP : rw_cells psegs m5 (Z.add (ac_fr F) 128) (cons (C4 (le_bytes_to_word jb1)) nil)),
    forall (BA2 : rw_cells psegs m5 (Z.add (Z.add (ac_fr F) 32) 100) (cons (CB 12 jb2) nil)),
    forall (BAB : rw_cells psegs m5 (Z.add (ac_fr F) 144) (cons (C4 (le_bytes_to_word jb3)) nil)),
    forall (BA4 : rw_cells psegs m5 (Z.add (Z.add (ac_fr F) 32) 116) (cons (CB 332 jb4) nil)),
    forall (SB0 : rw_cells psegs m5 (Z.add (shadow_of (ac_fr F)) 4) (firstn 12 ASpFrame.fkband_cells)),
    forall (SB16 : rw_cells psegs m5 (Z.add (shadow_of (ac_fr F)) 16) (cons (Cells.C1 (Z_to_bv 8 248)) nil)),
    forall (SB17 : rw_cells psegs m5 (Z.add (shadow_of (ac_fr F)) 17) (firstn 1 (skipn 13 ASpFrame.fkband_cells))),
    forall (SB18 : rw_cells psegs m5 (Z.add (shadow_of (ac_fr F)) 18) (cons (Cells.C1 (Z_to_bv 8 248)) nil)),
    forall (SB19 : rw_cells psegs m5 (Z.add (shadow_of (ac_fr F)) 19) (skipn 15 ASpFrame.fkband_cells)),
    forall (TOK : eq (zt_out_ok (DSt.d_t (L5.u5_dsA d2 2))) true),
    let hnz : Z := bv_unsigned hw3 in
    forall (HC5' : rw_cells psegs m5 (Z.add (ac_s1 F) 504) (cons (C8 (Z_to_bv 64 hnz)) nil)),
    forall (IMGB : Z.lt 6533120 2147450880),
    forall (FRB : and (Z.le 0 (ac_fr F)) (Z.le (Z.add (ac_fr F) 2048) ATOP)),
    forall (SHF0 : Z.le 0 (shadow_of (ac_fr F))),
    forall (SEPB : or (Z.le (Z.add (shadow_of (ac_fr F)) 60) (Z.add (ac_fr F) 32)) (Z.le (Z.add (ac_fr F) 480) (Z.add (shadow_of (ac_fr F)) 4))),
    forall (SHS1 : Z.le (Z.add (shadow_of (ac_fr F)) 24) (ac_s1 F)),
    forall (ISH : Z.le 6533120 (shadow_of (ac_fr F))),
    forall (IFR : Z.le 6533120 (ac_fr F)),
    forall (IS1 : Z.le 6533120 (ac_s1 F)),
    forall (FRS1 : Z.le (Z.add (ac_fr F) 480) (ac_s1 F)),
    forall (IMG0 : Z.le 0 6533120),
    forall (SOR : and (Z.le 0 (Z.add A2 16)) (Z.lt (Z.add A2 16) (Z.pow 2 64))),
    forall (SONZ : not (eq (Z.add A2 16) 0)),
    forall (RS208 : EX.rng RNG2 (Z.add (ac_s1 F) 208) 8),
    forall (RS200 : EX.rng RNG2 (Z.add (ac_s1 F) 200) 8),
    forall (RS424 : EX.rng RNG2 (Z.add (ac_s1 F) 424) 8),
    forall (RS504 : EX.rng RNG2 (Z.add (ac_s1 F) 504) 8),
    forall (RPP : EX.rng RNG2 (Z.add (ac_fr F) 128) 4),
    forall (RPB : EX.rng RNG2 (Z.add (ac_fr F) 144) 4),
    forall (RSH16 : EX.rng RNG2 (Z.add (shadow_of (ac_fr F)) 16) 1),
    forall (RSH18 : EX.rng RNG2 (Z.add (shadow_of (ac_fr F)) 18) 1),
    forall (RSCO : EX.rng RNG2 AddrAU.d_sc_out 8),
    forall (W3BAND : BA.bandA F (cons (pair (Z.add (shadow_of (ac_fr F)) 16) (Z.add (shadow_of (ac_fr F)) 17)) (cons (pair (Z.add (ac_fr F) 128) (Z.add (Z.add (ac_fr F) 128) 4)) (cons (pair (Z.add (shadow_of (ac_fr F)) 18) (Z.add (shadow_of (ac_fr F)) 19)) (cons (pair (Z.add (ac_fr F) 144) (Z.add (Z.add (ac_fr F) 144) 4)) nil))))),
    forall (WSBAND : BA.bandA F (cons (pair (Z.add (shadow_of (ac_fr F)) 16) (Z.add (shadow_of (ac_fr F)) 17)) (cons (pair (Z.add (shadow_of (ac_fr F)) 18) (Z.add (shadow_of (ac_fr F)) 19)) nil))),
    ExecF.evtF psegs RNG2 (fun ms' : machine_state => ImplA.implMDA RNG2 ((if negb (zt_out_ok (DSt.d_t (L5.u5_dsA d2 2))) then ret DSL_SKIP else bindD (ZArmsGen.hstore slot K_DEF (ZO_def z ds) (Z.lor hnv DEF_USED)) (fun _ : unit => bindD (dsl_bounded Lz SC_OUT) (fun oc : N => bindD (ZArmsGen.hd_get (ds_gzhead ds)) (fun gzh : GzHeader.gz_header => let 'pair ds' zr := DeflateGz.deflateParams_pm gzh ds {| zc_input := nil; zc_avail_out := Z.of_N oc; zc_strm := z |} (Z.sub (Z.modulo b0 11) 1) (Z.modulo b1 5) in let 'pair (pair _ pending) bits := DeflateApi2.deflatePending14_m ds' in bindD (ZArmsGen.hstore slot K_DEF (ZO_def (zr_strm zr) ds') (Z.lor hnv DEF_USED)) (fun _ : unit => bindD (znote psa_so set_so_psa (app (DslBytes.s "def_params lvl=") (app (sdecZ (Z.sub (Z.modulo b0 11) 1)) (app (DslBytes.s " st=") (app (sdecZ (Z.modulo b1 5)) (app (DslBytes.s " rc=") (app (sdecZ (zr_rc zr)) (app (DslBytes.s " pend=") (app (udecZ pending) (app (DslBytes.s " bits=") (app (sdecZ bits) nl))))))))))) (fun _ : unit => bindD match zr_output zr with | nil => ret tt | cons z1 l => zreport psa_so set_so_psa (DslBytes.s "  out") (zr_rc zr) (cons z1 l) end (fun _ : unit => bindD (ZArmsGen.note_msg psa_so set_so_psa (zr_strm zr)) (fun _ : unit => ret (ZArmsD.rc_okZ (zr_rc zr)))))))))) (L5.u5_dsA d2 2)) st2 (fun (r : prod Z (dstate AsanCtrl.aptr zt zobj)) (s' : PStateA) (RNG' : ExecF.footprint) (ms'0 : machine_state) => ImplA.implMDA RNG' (accountD (Z.of_N 4) (fst r) (snd r)) s' (fun (r0 : prod unit (dstate AsanCtrl.aptr zt zobj)) (s'0 : PStateA) (RNG'0 : ExecF.footprint) (ms'1 : machine_state) => and (AFpZone.fpk (ac_L F) RNG RNG'0) (arm_postA (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA) LibRepA.hpA AI glob_shzA F 4 d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP_A) s0 r0 s'0 RNG'0 ms'1)) ms'0) ms') (MS (mkR a2' (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP_A) o0 o1 o2 s0 (Z_to_bv 64 (ac_s1 F)) (Z_to_bv 64 (u8_val (L5.u5_vsA c2 1) P)) v11 v12 v13 v14 v15 q6 q7 (Z_to_bv 64 pv) s3 (Z_to_bv 64 (Z.add (V_A F) 192)) (Z_to_bv 64 (Z.add (ac_fr F) 160)) (Z_to_bv 64 (u8_val (L5.u5_vsA c2 0) P)) (Z_to_bv 64 (shadow_of (ac_fr F))) (Z_to_bv 64 1) s9 (Z_to_bv 64 (V_A F)) (Z_to_bv 64 (Z.add (V_A F) 576)) o3 o4 o5 o6) FR2 (ret_pc (Z_to_bv 64 W4.AU4_RET_U8B)) fc2 None m5 (seg_rom psegs)).
  Proof.
    intros F RNG d s s0 s3 s9 fc m AOK ES1 S1T c ROOM0 PRG NOK NLE NSK A32 ALO LOS SPAB AB47 SMF3x SMF0 AOKs AL AH V S1T47 m1 C1 PR01 slot hnv z ds d2 st2 RNG2 FPLE2 o0 o1 o2 q6 q7 o3 o4 o5 o6 FR2 fc2 c2 pv FRM2 WRES WK2 FP2 FSTK2 hw3 HW3 P b0 b1 S1 B0R B1R SEP S1L4 S18_4 LO16 VSEP a2' v11 v12 v13 v14 v15 m5 MI5 KH MC5 NWs NWv PSL5 PSC5 PR15 C360_5 DI5 MF05 S200 S208 S424 LA5 LBL5 errv5 MO5 HP5 A2 SCO5 cf FSZ FBK F8 KL5 SH60 IHF FR1128 ALO' LOS' SPAB' AB47' SHF jb0 jb1 jb2 jb3 jb4 BA0 BAP BA2 BAB BA4 SB0 SB16 SB17 SB18 SB19 TOK hnz HC5' IMGB FRB SHF0 SEPB SHS1 ISH IFR IS1 FRS1 IMG0 SOR SONZ RS208 RS200 RS424 RS504 RPP RPB RSH16 RSH18 RSCO W3BAND WSBAND.
      destruct WRES as (PVP & SLT & HNR & NTH2 & PWS2). cbv beta iota in HW3. subst hw3.
      assert (EHZ : hnz = hnv).
      { subst hnz. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64). apply Z.mod_small. exact HNR. }
      rewrite EHZ in HC5'.
      assert (NTH5 : nthN slot (DSt.d_h (L5.u5_dsA d2 2)) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |})
        by (rewrite KH; exact NTH2).
      assert (PWS5 : nthN slot (pws (L5.u5_vsA c2 2)) 0 = pv) by (rewrite L5.u5_pwsA; exact PWS2).
      destruct (strm4 F RNG2 _ st2 m5 _ LA5 LBL5 errv5 slot z ds hnv AOKs MO5 SLT NTH5)
        as (PV0 & PV8 & PVB & CUR5 & SHS5 & RPV & RPVS & PVFR & VFR).
      rewrite PWS5 in PV0, PV8, PVB, CUR5, SHS5, RPV, RPVS, PVFR.
      eapply W4.au4_s3 with (F := FR2) (fc := fc2) (S1 := ac_s1 F) (vA := V_A F) (SH := shadow_of (ac_fr F))
                            (PP := ac_fr F + 128) (PB := ac_fr F + 144) (pv := pv) (sout := A2 + 16) (hnv := hnv);
        first [ exact MI5 | exact S208 | exact S200 | exact BAP | exact BAB | exact SB16 | exact SB18 | exact S424
              | exact SCO5 | exact HC5'
              | (clear - SHF0 SHS1 SEPB ISH IFR IS1 FRS1 SOR HNR PVP FRB AL ES1 S1T47 AB47' SPAB' LOS' ALO'; lia)
              | exact RS208 | exact RS200 | exact RPP | exact RPB | exact RSH16 | exact RSH18 | exact RS424 | exact RSCO | exact RS504 | idtac ].
      + (* the skip is impossible: s and sc_out are both there *)
        intros m6 y10 [PZ|SZ]; exfalso; [clear - PZ PVP; lia| clear - SZ SONZ; lia].
      + intros m6 _ _ MU6 WM6 MI6 SH16_6 SH18_6 PP6 PB6.
        assert (MC6 : MemInvAc LIBA HPA AI glob_shzA F RNG2 (L5.u5_dsA d2 2) st2 m6 (L5.u5_vsA c2 2))
          by (eapply (BA.minvc_bandA LIBA HPA AI glob_shzA LRF GSF); [exact MC5| exact AOKs| exact MU6| exact WM6| exact W3BAND| exact MI6]).
        pose proof (pslotsA_band4 F m5 m6 _ AOKs ES1 MU6 WM6 W3BAND PSL5) as PSL6.
        (* ==== the model up to the note: the DEF_USED hstore, the u16 read (dsl_bounded), hd_get, deflateParams_pm,
                deflatePending14_m, the second hstore (all state functions of the D-state) ==== *)
        apply EX.evtF_done. cbv beta.
        rewrite TOK. cbn [negb]. cbv iota.
        unfold ZArmsGen.hstore. apply HS.implMDA_modify_bind. cbv beta.
        set (d6 := DSt.sd_h (L5.u5_dsA d2 2) (set_nthN slot (DSt.d_h (L5.u5_dsA d2 2)) (def_e_set4 z ds hnv))).
        change (DSt.sd_h (L5.u5_dsA d2 2)
                  (set_nthN slot (DSt.d_h (L5.u5_dsA d2 2))
                     {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := Z.lor hnv DEF_USED |})) with d6.
        apply (HS.implMDA_run_bind RNG2 (DslPrimD.dsl_bounded Lz SC_OUT) (ArmKitM1A.boundedDA SC_OUT));
          [intros st0; apply ArmKitM1A.dsl_bounded_runA|].
        cbv beta.
        rewrite (u4_boundedA d6). cbn [fst snd].
        change (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d6)) with (L5.u5_dsA d6 1).
        change (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA (L5.u5_dsA d6 1))) with (L5.u5_dsA d6 2).
        apply (HS.implMDA_run_bind RNG2 _ (fun d0 => (hd_lookup (zt_heads (DSt.d_t d0)) (ds_gzhead ds), d0)));
          [intros s0'; reflexivity|].
        cbn [fst snd].
        match goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateGz.deflateParams_pm ?g ?s0x ?zc ?l ?t] =>
          destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateGz.deflateParams_pm g s0x zc l t) as [ds' zr] eqn:ESP end.
        cbv beta iota zeta.
        destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateApi2.deflatePending14_m ds') as [[prc pend] pbits] eqn:EPD.
        cbv beta iota zeta.
        unfold ZArmsGen.hstore. apply HS.implMDA_modify_bind. cbv beta.
        apply ZA.implMDA_prefix.
        (* ==== target_run+0xbf4: dsl_hset(V, K_DEF, s, s, hn | DEF_USED) (         's AU site), the n set first (minvc_hn_set4) ==== *)
        pose proof (minvc_hn_set4 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA
                      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA
                      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA
                      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LibRepFullA.rep_lawsA_full
                      HPA AI glob_shzA F RNG2 (L5.u5_dsA d2 2) st2 m6 (L5.u5_vsA c2 2) slot z ds hnv MC6 SLT NTH5) as MR6.
        destruct (proj1 (MA.MemInvAc_iff LIBA HPA AI glob_shzA F RNG2 _ st2 m6 _) MC6) as (LA6 & LBL6 & errv6 & MO6).
        pose proof MO6 as (_ & _ & _ & _ & _ & HP6 & LR6 & _).
        eapply EX.evtF_cut.
        { eapply (HSITE F RNG2 (L5.u5_dsA d2 2) st2 m6 (L5.u5_vsA c2 2) slot (def_e_set4 z ds hnv) pv).
          all: first [ exact AOKs | exact FP2 | exact MR6 | exact SLT | exact PWS5 | exact PVP | exact FRM2
                  | (rewrite NTH5; reflexivity)
                  | (intros j Hj Kj; rewrite <- PWS5;
                     apply (first_def4 m6 _ _ LA6 LBL6 slot LR6 SLT); [rewrite NTH5; discriminate| exact Hj| exact Kj])
                  | (cbn [def_e_set4 h_n]; apply lor_u64_4; [exact HNR| unfold DEF_USED; lia])
                  | (cbn [def_e_set4 h_kind]; unfold K_DEF; lia)
                  | (clear - PVP; lia)
                  | (match goal with |- bv_unsigned _ mod 2 = 0 => vm_compute; reflexivity end) ]. }
        cbv beta. intros ms7 PO7.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.hset_siteA_r2.hset_postA_r2 in PO7. cbv zeta in PO7.
        destruct PO7 as (r1 & r5 & r6 & r7 & r10 & r11 & r15 & r16 & r17 & r28 & r29 & m7 & -> & MC7 & PWS7 & PR67).
        fold d6 in MC7.
        match type of MC7 with MemInvAc _ _ _ _ _ _ _ _ _ ?cc => set (c7 := cc) in * end.
        (* CUT4-BEGIN *)
        exact (tail4_m7 F RNG d s s0 s3 s9 fc m AOK ES1 S1T c ROOM0 PRG NOK NLE NSK A32 ALO LOS SPAB AB47 SMF3x SMF0 AOKs AL AH V S1T47 m1 C1 PR01 slot hnv z ds d2 st2 RNG2 FPLE2 o5 o6 FR2 fc2 c2 pv FRM2 SLT HNR WK2 FP2 FSTK2 S1 B0R B1R SEP S1L4 S18_4 LO16 VSEP m5 NWs NWv PSC5 PR15 C360_5 DI5 MF05 LA5 LBL5 HP5 cf FSZ FBK F8 KL5 SH60 IHF FR1128 ALO' LOS' SPAB' SHF jb0 jb2 jb4 BA0 BA2 BA4 SB0 SB17 SB19 IMGB FRB SHF0 SEPB SHS1 IFR IS1 FRS1 IMG0 RS208 RS200 RS424 RPP RPB RSCO W3BAND WSBAND PWS5 PV0 PV8 PVB RPV RPVS PVFR VFR m6 MU6 WM6 SH16_6 SH18_6 PP6 PB6 PSL6 ds' zr ESP prc pend pbits EPD r1 r5 r6 r7 r10 r11 r15 r16 r17 r28 r29 m7 MC7 PWS7 PR67).
  Qed.

  (* CUT-INSERT *)
  Theorem dparams_AU4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudPA.arm_stmtAxTP RESV zstepD zkill_def zkill_inf zser_def zser_inf
                          LIBA HPA AI glob_shzA exit_kitA 4%N.
  Proof.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudPA.arm_stmtAxTP.
    intros F RNG d s ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s9 t3 t4 t5 t6 FR fc m
           AOK ES1 S1T FP [c MC] PSL PSC DI ROOM ARS NOK NLE NSK NB0 -> -> -> -> FRM XK SM2 TRR BPRE.
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & FR32 & INB & STOP & FAKE & FKA & VFK & SMF3x & U2 & U1 & VR & VIM & VAB
                       & SMF0 & SMF32 & ATR).
    pose proof (actx_okA_site F AOK) as AOKs.
    unfold ARM_STACK_A in LOS.
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FFK & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    destruct ROOM as (ROOM0 & PRG).
    destruct (proj1 (MA.MemInvAc_iff LIBA HPA AI glob_shzA F RNG d s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                      & AUX & RT & SZS0 & SW0 & SZV & GS & VH & PEN).
    pose proof (Vtop4 F AOK) as VT.
    assert (S1T47 : ac_s1 F + 536 <= 2^47) by lia.
    destruct (nshz_scr4_4 (ac_s1 F) ltac:(rewrite ES1; exact A32) ltac:(lia)) as (N32 & N8).
    apply HS.implMDA_bindD_cps.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.dtD_step
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibDA.zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf) 4%N d)
      with (zstepD 4%N d).
    rewrite Z4. unfold ZArmsGen.op_def_params_r2.
    unfold arm_regsA. rewrite <- AU4_ENTRY_arm.
    (* ==== target_run+0xb7c: sd s6,360(s1) (the op word into SCR3) ==== *)
    apply ZA.implMDA_prefix.
    pose proof PSC as (_ & _ & (j3 & C3) & _).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_cstrWA.rw_cells_CB8_C8A in C3. unfold SF.A_SCR3 in C3.
    eapply (W4.au4_s0a FR fc (ac_s1 F) (V_A F));
      first [ lia | exact MI | exact C3 | (eapply EX.rng_sub; [exact FSTK| lia| lia]) | idtac ].
    intros m1 MU1 WM1 MI1 C1.
    assert (MU1' : munch [(ac_s1 F + 360, ac_s1 F + 360 + 8)] m m1)
      by (replace (ac_s1 F + 360 + 8) with (ac_s1 F + 368) by lia; exact MU1).
    pose proof (HN.minvo_hnA LIBA HPA AI glob_shzA LRF GSF F RNG d s m m1 c LA LBL errv (ac_s1 F + 360) AOKs MO MU1' WM1 MI1
                  ltac:(lia) ltac:(lia)) as MO1.
    pose proof (HN.presFA_hnA AI F RNG s LA LBL m m m1 (ac_s1 F + 360) AOKs HP MU1' WM1 ltac:(lia) ltac:(lia)) as PR01.
    pose proof (L5.pslotsA_store F m m1 MU1 WM1 PSL) as PSL1.
    pose proof (L5.pscratchA_store F m m1 _ AOKs ES1 MU1 WM1 C1 PSC) as PSC1.
    (* ==== target_run+0xb80: sd zero,504(s1) (S's first word, the hn word) ; want_def(V, &S) ==== *)
    pose proof PSC1 as (_ & _ & _ & (j4 & P4) & _ & _ & _ & _ & _ & _ & _ & _ & Z4w & W4w).
    assert (P4s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m1 (ac_s1 F + SF.A_SCR4)
                    ([CB 8 (firstn 8 j4)] ++ [CB 24 (skipn 8 j4)])).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells_cb_split psegs m1 _ [CB 32 j4] _ 0 8); [exact P4| reflexivity| reflexivity]. }
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m1 _ [CB 8 (firstn 8 j4)] [CB 24 (skipn 8 j4)]) P4s)
      as [C504 _].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_cstrWA.rw_cells_CB8_C8A in C504. unfold SF.A_SCR4 in C504.
    eapply (W4.au4_s0b FR fc (ac_s1 F) (V_A F));
      first [ lia | exact MI1 | exact C504 | (eapply EX.rng_sub; [exact FSTK| lia| lia]) | idtac ].
    intros m2 MU2 WM2 MI2 C504'.
    replace (ac_s1 F + 512) with (ac_s1 F + 504 + 8) in MU2 by lia.
    apply EX.evtF_done.
    assert (MO2 : MA.MemInvAo LIBA HPA AI glob_shzA F RNG d s m2 c LA LBL errv).
    { eapply HN.minvo_hnA; first [exact LRF | exact GSF | exact AOKs | exact MO1 | exact MU2 | exact WM2 | exact MI2 | lia]. }
    pose proof (HN.presFA_hnA AI F RNG s LA LBL m m1 m2 (ac_s1 F + 504) AOKs HP MU2 WM2 ltac:(lia) ltac:(lia)) as PR12.
    pose proof MO2 as (V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32 & ERR2 & SPC2 & MI2'
                       & STK2 & AUX2 & RT2 & SZS2 & SW2 & SZV2 & GS2 & VH2 & PEN2).
    destruct (stk_room_sub4 m2 (ac_sp F) ARM_STACK_A WD.WD_STACK_A
                ltac:(unfold ARM_STACK_A, WD.WD_STACK_A, KILL_STACK_A in *; lia)
                ltac:(unfold ARM_STACK_A in *; lia) ltac:(lia) SZS2 SW2) as (SZWD & SWWD).
    (* the hn word's shadow at m2: SCR4's first shadow byte, which both stores kept *)
    assert (SH2 : m2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (shadow_of (ac_s1 F + 504)))
                  = m1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (shadow_of (ac_s1 F + 504)))).
    { apply MU2. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned
        by (rewrite MA.shadow_of_div; unfold SHB; clear - S1T47 ALO LOS AL ES1; Z.div_mod_to_equations; lia).
      cbn [outside]. split; [| exact I].
      rewrite MA.shadow_of_div; unfold SHB; clear - S1T47 ALO LOS AL ES1; Z.div_mod_to_equations; lia. }
    assert (SHZ2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m2 (ac_s1 F + 504) 8).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro in *.
      unfold SF.A_SCR4 in Z4w. rewrite N32 in Z4w. rewrite N8.
      change (repeat (Z_to_bv 8 0) 4) with ([Z_to_bv 8 0] ++ repeat (Z_to_bv 8 0) 3) in Z4w.
      pose proof (proj1 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_app _ _ _ _ _) Z4w)) as Z40.
      eapply bytes_at_keep4; [| exact Z40]. intros i Hi. cbn [length repeat] in Hi. assert (I0 : i = 0%nat) by lia. subst i.
      change (Z.of_nat 0) with 0. rewrite Z.add_0_r. exact SH2. }
    (* ==== want_def(V, &S) (ED.3), with the model's dsk_blk of the stream (bud_pre's dblk, BlkSiteA) ==== *)
    apply HS.implMDA_bindD_cps.
    eapply IK.implMDA_mono.
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.BlkSiteA.want_def_site_blk_preA (amallocD RESV) afreeD psa_so set_so_psa
                RNG d s); [exact BPRE|].
      change (ZArmsGen.want_def (amallocD RESV) afreeD psa_so set_so_psa) with (WD.want_defA RESV).
      eapply (WSITE F RNG d s m2 c LA LBL errv (ac_s1 F + 504));
        first [ exact AOKs | exact FP | exact MO2 | exact DI | exact SMF0 | exact SMF3x | exact PRG | exact ROOM0 | exact ARS
              | exact ES1 | exact SZWD | exact SWWD | exact FRM
              | (apply atraces_inA; [exact ATR| unfold ATRACES_A; left; reflexivity])
              | exact (d2w_free_in4 _ ATR)
              | (right; split; [reflexivity| split; [eexists; exact C504'| split; [exact SHZ2| split; lia]]])
              | (match goal with |- bv_unsigned _ mod 2 = 0 => vm_compute; reflexivity end) ]. }
    cbv beta. intros [w d2] st2 RNG2 ms2 [(FPLE2 & PO2) (BLK2 & WK2)].
    cbv beta iota in PO2.
    destruct PO2 as (o0 & o1 & o2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR2 & fc2 & m3 & c2 & pv & -> & FRM2 & MC2
                     & PR23 & DI2 & MF2 & WVW & HNC & HNSH & WRES).
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
    cbn [fst snd].
    (* ---- the frame from m1 to m3; the invariant at m3, opened ---- *)
    assert (PR12' : presFA AI F (WD.hnWinA F (ac_s1 F + 504)) m1 m2) by exact PR12.
    assert (PR13 : presFA AI F (WD.hnWinA F (ac_s1 F + 504)) m1 m3) by (eapply (LF.presFA_trans AI); [exact PR12'| exact PR23]).
    pose proof (AFpZoneA.fpA_fpk_minvc AI LIBA HPA glob_shzA F RNG RNG2 RNG2 d2 st2 m3 c2 AOKs MC2 FPLE2 FP) as FP2.
    pose proof FP2 as (FSTK2 & FSTKS2 & FIMG2 & FIMGS2 & FFK2 & FV2 & FVS2 & FFR2 & FFRS2).
    pose proof (L5.mf_of_mfA _ _ _ MF2) as MF2'.
    destruct (proj1 (MA.MemInvAc_iff LIBA HPA AI glob_shzA F RNG2 d2 st2 m3 c2) MC2) as (LA3 & LBL3 & errv3 & MO3).
    pose proof MO3 as (V3 & REL3 & WF3 & CH3 & SCR3 & HP3 & LR3 & _).
    assert (HN0 : ac_s1 F + 504 <> 0) by lia.
    destruct (HNC HN0) as (hw3 & HC3 & HW3).
    destruct (HNSH HN0) as (SH23 & SW23).
    assert (NW480 : forall a, ac_s1 F <= a < ac_s1 F + 480 -> ~ WD.hnWinA F (ac_s1 F + 504) a)
      by (intros a Ha [HV|[_ HH]]; [unfold winVA in HV; lia| lia]).
    assert (NW504 : forall a, ac_s1 F <= a < ac_s1 F + 504 -> ~ WD.hnWinA F (ac_s1 F + 504) a)
      by (intros a Ha [HV|[_ HH]]; [unfold winVA in HV; lia| lia]).
    assert (NW536 : forall a, ac_s1 F + 512 <= a < ac_s1 F + 536 -> ~ WD.hnWinA F (ac_s1 F + 504) a)
      by (intros a Ha [HV|[_ HH]]; [unfold winVA in HV; lia| lia]).
    assert (NWf : forall a, ac_fr F + 32 <= a < ac_fr F + 480 -> ~ WD.hnWinA F (ac_s1 F + 504) a).
    { intros a Ha [HV|[_ HH]]; [unfold winVA, V_A, A_V_OFF in HV; lia|].
      pose proof AOK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & FKA' & (cf & INF & VSZ) & _).
      pose proof (FKA' _ INF) as BK.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in BK.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK.
      unfold A_V_OFF, A_V_SIZE in VSZ. lia. }
    pose proof (pslotsA_presFA_hn4 AI F _ m1 m3 ES1 S1T47 NW480 PR13 PSL1) as PSL3.
    assert (PSC3 : pscratchA F m3).
    { eapply (pscratchA_presFA_hn4 AI F _ m1 m3 AOK ES1 S1T47 NW504 NW536 NWf PR13 PSC1); [exists hw3; exact HC3| |].
      - change (ac_s1 F + SF.A_SCR4) with (ac_s1 F + 504). rewrite SH23. exact SH2.
      - change (ac_s1 F + SF.A_SCR4) with (ac_s1 F + 504). intros X. apply SW23. apply WM2. exact X. }
    (* ==== the model: lv <- dsl_choice 11 ;; stc <- dsl_choice 5 ;; t <- zget (rewrites only: u8DA terms stay folded) ==== *)
    apply (HS.implMDA_run_bind RNG2 (DslPrimD.dsl_choice 11) (HS.choiceDA 11)); [intros st0; apply HS.dsl_choice_runA|].
    cbv beta.
    apply (HS.implMDA_run_bind RNG2 (DslPrimD.dsl_choice 5) (HS.choiceDA 5)); [intros st0; apply HS.dsl_choice_runA|].
    cbv beta zeta.
    apply (HS.implMDA_run_bind RNG2 _ (fun d0 => (DSt.d_t d0, d0))); [intros s0'; reflexivity|].
    rewrite (choiceDA_u8_4 11 d2) by discriminate. cbn [fst snd].
    rewrite (choiceDA_u8_4 5) by discriminate. cbn [fst snd].
    change (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d2)) with (L5.u5_dsA d2 1).
    change (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA (L5.u5_dsA d2 1))) with (L5.u5_dsA d2 2).
    pose proof (L5.u5_simA HPA (ac_pay F) (ac_cfg F) d2 c2 0 REL3 WF3) as (_ & _ & _ & _ & _ & S0).
    pose proof (L5.u5_simA HPA (ac_pay F) (ac_cfg F) d2 c2 1 REL3 WF3) as (_ & _ & _ & _ & _ & S1).
    pose proof (L5.u5_simA HPA (ac_pay F) (ac_cfg F) d2 c2 2 REL3 WF3) as (REL5 & WF5 & K25' & MF25 & DI25 & _).
    change (L5.u5_dsA d2 0) with d2 in S0.
    rewrite S0, S1.
    set (P := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes (DSt.d_prog d2)) in *.
    set (b0 := u8_val (L5.u5_vsA c2 0) P) in *. set (b1 := u8_val (L5.u5_vsA c2 1) P) in *.
    assert (B0R : 0 <= b0 < 256) by apply u8_val_range. assert (B1R : 0 <= b1 < 256) by apply u8_val_range.
    rewrite (lvl_of_u8_4 b0 B0R), (st_of_u8_4 b1 B1R).
    (* ==== +0xb90 .. +0xba8: s2 := s ; two dsl_u8(V) (the placed AU site proof, AU_A05_lib.u8_contA) ==== *)
    assert (PLP2 : 0 < Z.of_nat (length (DSt.d_prog d2))) by (rewrite (K25.mf_prog _ _ _ MF2'); exact PRG).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.entry_sitesA LIBA HPA AI glob_shzA F RNG2 d2 st2 m3 c2 AOK FP2 MC2 PLP2)
      as ES. cbv zeta in ES.
    destruct ES as (V0 & PB0 & MI0 & PRE0 & FOK0 & STK0 & LO4096 & ATL & VLO & PLO & PLEN & SHB0 & SZV0 & SZP0 & AMV & AMP & IHV
                    & RST & RIM & RV1 & RVS & RP1 & RPS).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2_proof.tail_sepA F AOK ES1) as SEP.
    unfold V_A, A_V_OFF, A_V_SIZE in SEP.
    assert (S1L4 : 0 <= ac_s1 F) by (clear - ES1 LOS ALO AL; lia).
    assert (S18_4 : ac_s1 F mod 8 = 0) by (rewrite ES1; clear - A32; Z.div_mod_to_equations; lia).
    assert (LO16 : ac_lo F + 16 <= ac_sp F) by (clear - LOS; lia).
    assert (VSEP : V_A F + VSIZE <= ac_sp F - 16) by (clear - VLO LOS; lia).
    apply ZA.implMDA_prefix.
    eapply (W4.au4_s1 FR2 fc2 (ac_s1 F) (V_A F)); first [exact S1L4 | exact S1T47 | exact S18_4 | idtac].
    eapply (L5.u8_contA _ RNG2 (ac_sp F) (V_A F) (ac_lo F) (VmCells.mv_prog c2) (VmCells.mv_prog_len c2) (L5.u5_vsA c2 0) P m3 FR2 fc2);
      [ reflexivity | reflexivity | exact V0 | exact PB0 | exact MI0 | exact (L5.u5_preA _ _ _ 0 PRE0) | exact STK0 | exact LO16 | exact ATL
      | right; exact VSEP | exact PLO | exact PLEN | exact SHB0 | exact SZV0 | exact SZP0 | exact AMV | exact AMP
      | exact IHV | exact RST | exact RIM | exact RV1 | exact RVS | exact RP1 | exact RPS | ].
    intros a1' u11 u12 u13 u14 u15 m4 MU4 WM4 MI4 V4 PB4 ST4 SHB4 SZV4 SZP4.
    change (set_pc (L5.u5_vsA c2 0) (u8_pc (L5.u5_vsA c2 0))) with (L5.u5_vsA c2 1) in V4.
    eapply (W4.au4_s2 FR2 fc2 (ac_s1 F) (V_A F)); first [exact S1L4 | exact S1T47 | exact S18_4 | idtac].
    eapply (L5.u8_contA _ RNG2 (ac_sp F) (V_A F) (ac_lo F) (VmCells.mv_prog c2) (VmCells.mv_prog_len c2) (L5.u5_vsA c2 1) P m4 FR2 fc2);
      [ reflexivity | reflexivity | exact V4 | exact PB4 | exact MI4 | exact (L5.u5_preA _ _ _ 1 PRE0) | exact ST4 | exact LO16 | exact ATL
      | right; exact VSEP | exact PLO | exact PLEN | exact SHB4 | exact SZV4 | exact SZP4 | exact AMV | exact AMP
      | exact IHV | exact RST | exact RIM | exact RV1 | exact RVS | exact RP1 | exact RPS | ].
    intros a2' v11 v12 v13 v14 v15 m5 MU5 WM5 MI5 V5 PB5 ST5 SHB5 SZV5 SZP5.
    change (set_pc (L5.u5_vsA c2 1) (u8_pc (L5.u5_vsA c2 1))) with (L5.u5_vsA c2 2) in V5.
    (* ---- the invariant after the reads (closeVS5), the frame facts at m5 ---- *)
    pose proof (L5.u5_vsA_keep c2 2) as (EAR5 & EH5 & _ & EP5 & EL5).
    pose proof K25' as (KP & KC & KF & KH & KT & KA & KB & KS & KN & KOB & KOW & KD & KTE & KL & KB2).
    set (W5 := [(V_A F + 16, V_A F + 24); (ac_sp F - 16, ac_sp F)]) in MU4, MU5.
    assert (MU35 : munch W5 m3 m5) by (eapply munch_trans; [exact MU4| exact MU5]).
    assert (WM35 : wmono psegs m3 m5) by (eapply wmono_trans; [exact WM4| exact WM5]).
    assert (HW5 : Forall (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.VSw F) W5).
    { unfold W5, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.VSw. unfold V_A, A_V_OFF, A_V_SIZE in *.
      constructor; [right; cbn [fst snd]; lia|]. constructor; [left; cbn [fst snd]; lia| constructor]. }
    assert (MC5 : MemInvAc LIBA HPA AI glob_shzA F RNG2 (L5.u5_dsA d2 2) st2 m5 (L5.u5_vsA c2 2)).
    { eapply (L5.closeVS5 LIBA HPA AI glob_shzA LRF LRV GSF ACIF ACIB F RNG2 d2 (L5.u5_dsA d2 2) st2 m3 m5 W5 c2 (L5.u5_vsA c2 2)
                LA3 LBL3 errv3 MO3 AOKs MU35 WM35 HW5 MI5 ST5 V5 REL5 WF5 EAR5 EH5); assumption. }
    assert (PR35 : presFA AI F (winVA F) m3 m5).
    { apply (MA.presF_armA AI F RNG2 st2 LA3 LBL3 m3 m5 W5 [] HP3 AOKs MU35 WM35
               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.VS_warm F _ HW5)). intros iv []. }
    assert (NWs : forall a, ac_s1 F <= a < ac_s1 F + 536 -> ~ winVA F a)
      by (intros a Ha Hw; unfold winVA, V_A, A_V_OFF, A_V_SIZE in Hw; lia).
    assert (NWv : forall a, ac_fr F + 32 <= a < ac_fr F + 480 -> ~ winVA F a)
      by (intros a Ha Hw; unfold winVA, V_A, A_V_OFF in Hw; lia).
    pose proof (LF.pslotsA_presFA AI F (winVA F) m3 m5 ES1 S1T47 NWs PR35 PSL3) as PSL5.
    pose proof (LF.pscratchA_presFA AI F (winVA F) m3 m5 AOK ES1 S1T47 NWs NWv PR35 PSC3) as PSC5.
    pose proof (HN.hn_cell_keepA AI F m3 m5 (ac_s1 F + 504) _ AOKs PR35 ltac:(lia) ltac:(lia) HC3) as HC5.
    assert (PR15 : presFA AI F (WD.hnWinA F (ac_s1 F + 504)) m1 m5).
    { eapply (LF.presFA_trans AI); [exact PR13|]. eapply (LF.presFA_widen AI F (winVA F)); [| exact PR35]. intros x X. left. exact X. }
    assert (C360_5 : rw_cells psegs m5 (ac_s1 F + 360) [C8 (wz (Z.of_N 4))]).
    { eapply LF.rw_cells_presFA; [exact PR15| |exact C1]. intros a Ha. cbn [cells_size csize Nat.add] in Ha.
      change (Z.of_nat 8) with 8 in Ha.
      apply LF.aclient_stk; [lia| intros [HV|[_ HH]]; [unfold winVA, V_A, A_V_OFF, A_V_SIZE in HV; lia| lia]]. }
    assert (DI5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv (L5.u5_dsA d2 2)) by exact (DI25 DI2).
    assert (MF05 : K25.mf (6 + 0) d (L5.u5_dsA d2 2)) by (eapply K25.mf_trans; [exact MF2'| exact MF25| lia| lia]).
    (* the slot words, the scratch statics, the band at m5 *)
    destruct (slot200_208_4 F m5 PSL5) as (S200 & S208).
    destruct (slot392_424_4 F m5 PSL5) as (S392 & S424).
    destruct (proj1 (MA.MemInvAc_iff LIBA HPA AI glob_shzA F RNG2 _ st2 m5 _) MC5) as (LA5 & LBL5 & errv5 & MO5).
    pose proof MO5 as (_ & _ & _ & _ & SCR5 & HP5 & _).
    pose proof SCR5 as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & jI & jO & jD & ELA
                        & SCI5 & SCO5 & SCD5 & SCW5 & SJ15 & SJ25 & SJ35).
    assert (IN2L : In (p2, A2, 16400) (ac_lb F ++ LA5 ++ LBL5)).
    { apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; right; right; left; reflexivity. }
    pose proof (MA.blkA_range AI _ _ _ F LA5 LBL5 m5 _ HP5 IN2L) as (ZA1 & ZA2 & ZA3).
    unfold ab3_addr, ab3_size in ZA1, ZA2, ZA3. cbn [fst snd] in ZA1, ZA2, ZA3.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in ZA1.
    destruct (BA.frA_facts F AOKs) as (cf & INF & FSZ & FBK & F8).
    pose proof (BA.shbA_bounds F AOKs) as (KL5 & SH60 & IHF & FR1128 & ALO' & LOS' & SPAB' & AB47').
    assert (SHF : shadow_of (ac_fr F) = ac_fr F / 8 + SHB) by apply MA.shadow_of_div.
    pose proof PSC5 as (_ & _ & _ & _ & (jb & BAND5) & SHBAND5 & _).
    unfold SF.A_TR_LOCALS in BAND5.
    destruct (band_split4 m5 (ac_fr F + 32) jb BAND5) as (jb0 & jb1 & jb2 & jb3 & jb4 & BA0 & BAP & BA2 & BAB & BA4).
    destruct (shband_split4 m5 (shadow_of (ac_fr F)) SHBAND5) as (SB0 & SB16 & SB17 & SB18 & SB19).
    apply rw_cells_CB4_C4_4 in BAP. apply rw_cells_CB4_C4_4 in BAB.
    replace (ac_fr F + 32 + 96) with (ac_fr F + 128) in BAP by lia.
    replace (ac_fr F + 32 + 112) with (ac_fr F + 144) in BAB by lia.
    assert (TOK : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt_out_ok (DSt.d_t (L5.u5_dsA d2 2)) = true) by exact T2.
    (* the hn word's value at m5, and the stream word *)
    set (hnz := bv_unsigned hw3) in *.
    assert (HC5' : rw_cells psegs m5 (ac_s1 F + 504) [C8 (wz hnz)]) by (subst hnz; rewrite Z_to_bv_bv_unsigned; exact HC5).
    assert (HNZR : 0 <= hnz < 2^64).
    { subst hnz. pose proof (bv_unsigned_in_range 64 hw3) as HR. unfold bv_modulus in HR. change (2 ^ Z.of_N 64) with (2^64) in HR. lia. }
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in FBK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in SH60, KL5.
    assert (IMGB : AddrAU.img_hi < 2147450880) by (vm_compute; reflexivity).
    assert (FRB : 0 <= ac_fr F /\ ac_fr F + 2048 <= ATOP).
    { pose proof (MA.fk_fsize_2048 cf FSZ) as F2048. clear - FBK AL F2048. lia. }
    assert (SHF0 : 0 <= shadow_of (ac_fr F)) by (rewrite SHF; unfold SHB; clear - FRB; Z.div_mod_to_equations; lia).
    assert (SEPB : shadow_of (ac_fr F) + 60 <= ac_fr F + 32 \/ ac_fr F + 480 <= shadow_of (ac_fr F) + 4)
      by (rewrite SHF; unfold SHB; clear - FBK FRB FSZ AL F8; Z.div_mod_to_equations; lia).
    assert (SHS1 : shadow_of (ac_fr F) + 24 <= ac_s1 F) by (clear - SH60 AL ALO' LOS' ES1; lia).
    assert (ISH : AddrAU.img_hi <= shadow_of (ac_fr F)) by (rewrite SHF; unfold SHB; clear - IMGB FRB; Z.div_mod_to_equations; lia).
    assert (IFR : AddrAU.img_hi <= ac_fr F) by exact IHF.
    assert (IS1 : AddrAU.img_hi <= ac_s1 F) by (clear - IHF FR1128 ALO' LOS' ES1; lia).
    assert (FRS1 : ac_fr F + 480 <= ac_s1 F) by (clear - FR1128 ALO' LOS' ES1; lia).
    assert (IMG0 : 0 <= AddrAU.img_hi) by (unfold Z.le; vm_compute; discriminate).
    assert (SOR : 0 <= A2 + 16 < 2^64) by (clear - ZA1 ZA2 ZA3 IMG0; lia).
    assert (SONZ : A2 + 16 <> 0) by (clear - ZA1 ZA2 ZA3 IMG0; lia).
    assert (RS208 : EX.rng RNG2 (ac_s1 F + 208) 8) by (eapply EX.rng_sub; [exact FSTK2| clear - ES1 LOS S1T; lia| clear - ES1 LOS S1T; lia]).
    assert (RS200 : EX.rng RNG2 (ac_s1 F + 200) 8) by (eapply EX.rng_sub; [exact FSTK2| clear - ES1 LOS S1T; lia| clear - ES1 LOS S1T; lia]).
    assert (RS424 : EX.rng RNG2 (ac_s1 F + 424) 8) by (eapply EX.rng_sub; [exact FSTK2| clear - ES1 LOS S1T; lia| clear - ES1 LOS S1T; lia]).
    assert (RS504 : EX.rng RNG2 (ac_s1 F + 504) 8) by (eapply EX.rng_sub; [exact FSTK2| clear - ES1 LOS S1T; lia| clear - ES1 LOS S1T; lia]).
    assert (RS360 : EX.rng RNG2 (ac_s1 F + 360) 8) by (eapply EX.rng_sub; [exact FSTK2| clear - ES1 LOS S1T; lia| clear - ES1 LOS S1T; lia]).
    assert (RPP : EX.rng RNG2 (ac_fr F + 128) 4) by (eapply EX.rng_sub; [exact FFR2| clear; lia| clear; lia]).
    assert (RPB : EX.rng RNG2 (ac_fr F + 144) 4) by (eapply EX.rng_sub; [exact FFR2| clear; lia| clear; lia]).
    assert (RSH16 : EX.rng RNG2 (shadow_of (ac_fr F) + 16) 1) by (eapply EX.rng_sub; [exact FFRS2| clear; lia| clear; lia]).
    assert (RSH18 : EX.rng RNG2 (shadow_of (ac_fr F) + 18) 1) by (eapply EX.rng_sub; [exact FFRS2| clear; lia| clear; lia]).
    assert (RSCO : EX.rng RNG2 AddrAU.d_sc_out 8)
      by (eapply EX.rng_sub; [exact FIMG2| unfold Z.le; vm_compute; discriminate| unfold Z.le; vm_compute; discriminate]).
    assert (W3BAND : BA.bandA F [(shadow_of (ac_fr F) + 16, shadow_of (ac_fr F) + 17); (ac_fr F + 128, ac_fr F + 128 + 4);
                                 (shadow_of (ac_fr F) + 18, shadow_of (ac_fr F) + 19); (ac_fr F + 144, ac_fr F + 144 + 4)]).
    { unfold BA.bandA. constructor; [right; cbn [fst snd]; clear; lia|]. constructor; [left; cbn [fst snd]; clear; lia|].
      constructor; [right; cbn [fst snd]; clear; lia|]. constructor; [left; cbn [fst snd]; clear; lia| constructor]. }
    assert (WSBAND : BA.bandA F [(shadow_of (ac_fr F) + 16, shadow_of (ac_fr F) + 17); (shadow_of (ac_fr F) + 18, shadow_of (ac_fr F) + 19)]).
    { unfold BA.bandA. constructor; [right; cbn [fst snd]; clear; lia|]. constructor; [right; cbn [fst snd]; clear; lia| constructor]. }
    (* ==== +0xba8: s8 := the strategy byte ; pend.i / bits.i in scope (shadow 4) and := 0 ; s4 := 2 ; the two NULL tests ==== *)
    destruct w as [[[[slot hnv] z] ds]|].
    - (* ===== a stream at pv: the main path ===== *)
      (* CUT7-BEGIN *)
      exact (tail4_some F RNG d s s0 s3 s9 fc m AOK ES1 S1T c ROOM0 PRG NOK NLE NSK A32 ALO LOS SPAB AB47 SMF3x SMF0 AOKs AL AH V S1T47 m1 C1 PR01 slot hnv z ds d2 st2 RNG2 FPLE2 o0 o1 o2 q6 q7 o3 o4 o5 o6 FR2 fc2 c2 pv FRM2 WRES WK2 FP2 FSTK2 hw3 HW3 S1 B0R B1R SEP S1L4 S18_4 LO16 VSEP a2' v11 v12 v13 v14 v15 m5 MI5 KH MC5 NWs NWv PSL5 PSC5 PR15 C360_5 DI5 MF05 S200 S208 S424 LA5 LBL5 errv5 MO5 HP5 A2 SCO5 cf FSZ FBK F8 KL5 SH60 IHF FR1128 ALO' LOS' SPAB' AB47' SHF jb0 jb1 jb2 jb3 jb4 BA0 BAP BA2 BAB BA4 SB0 SB16 SB17 SB18 SB19 TOK HC5' IMGB FRB SHF0 SEPB SHS1 ISH IFR IS1 FRS1 IMG0 SOR SONZ RS208 RS200 RS424 RS504 RPP RPB RSH16 RSH18 RSCO W3BAND WSBAND).
        (* CUTEND-MAIN *)
    - (* ===== no stream (pv = 0): the skip with rc 2 ===== *)
      (* CUT6-BEGIN *)
      exact (skip4 F RNG d s0 s3 s9 fc m AOK ES1 S1T NOK NLE NSK A32 AOKs AL S1T47 m1 C1 PR01 d2 st2 RNG2 FPLE2 o0 o1 o2 q6 q7 o3 o4 o5 o6 FR2 fc2 c2 pv FRM2 WRES FP2 hw3 S1 a2' v11 v12 v13 v14 v15 m5 MI5 MC5 PSL5 PSC5 PR15 C360_5 DI5 MF05 S200 S208 S424 LA5 LBL5 HP5 A2 SCO5 cf FSZ FBK FR1128 ALO' LOS' SPAB' AB47' SHF jb0 jb1 jb2 jb3 jb4 BA0 BAP BA2 BAB BA4 SB0 SB16 SB17 SB18 SB19 HC5' HNZR FRB SHF0 SEPB SHS1 ISH IFR IS1 FRS1 IMG0 SOR RS208 RS200 RS424 RS504 RS360 RPP RPB RSH16 RSH18 RSCO W3BAND WSBAND).
      (* CUTEND-SKIP *)
  Qed.

  (** the budget keeps at PSd for op 4 (ArmBudA's two lift premises;            's     list for the AU arm rows) *)
  Hypothesis BK4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.bud_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf
                     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.BudKeepC.PSd 4%N.
  Hypothesis BKK4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.blk_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf
                      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.BudKeepC.PSd 4%N.

  (** THE ROW: Seg/AU_A04.AU_A04_stmt (arm_stmtAxB 4 at the AU instance), the P form lifted at PSd
      (ArmBudPA.arm_stmtAxB_ofTP) *)
  Theorem AU_A04_proof : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A04.AU_A04_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf
                           AI glob_shzA exit_kitA.
  Proof using RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA Z4 LRF LRV GSF ACIF ACIB WSITE HSITE DPAR DPEND
              NSITE RSITE NMSG ERRL ACCT MPSd REFILE HEAPFK FKSHW BK4 BKK4.
    exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudPA.arm_stmtAxB_ofTP RESV zstepD zkill_def zkill_inf zser_def zser_inf LIBA HPA
             AI glob_shzA exit_kitA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.BudKeepC.PSd 4%N MPSd dparams_AU4 BK4 BKK4).
  Qed.
End Arm4A.
