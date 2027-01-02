(*                     (api r2          PLAIN, pin            , lps         ): THE TOP OF ARM 18 (OP_INF_HEADER) on r2, at the
   contract's own statement Tr2/ArmStmtP.arm_stmtP 18 (the core; P_A18_proof lifts it to arm_stmtPxB by sites/ArmBud_r2).
                   11-15 text                        (               r1, w2 plain-tactic source) with the r2 offsets, frame,
   registers and the r2 shared texts:
   - the machine pieces          A18_head / _grant / _rd / _opt / _tl, the zalloc sites A18_zs (over LibRepPin_r2);
   - the library steps around the call target_run+0x3920 (11-15 l.1083-1452: HDNEW, IBPUT, ZI_GH, the re-file, the close)
     are ONE combined site, sites/infhdr_siteO_r2 (        ,    ), whose post is an abstract pinned representation P;
   - the note is sites/note_siteG_r2 at P; the record write closes by infhdr_ihdr_law; every way out ends at P_ACCT
     (target_run+0x3acc) through Tr2/Sp/P_tails.tail_generic and Tr2/Sp/P_infO_lib.acct_from_tailK (      ).
   r2 frame: V = SPF+520; hn at SPF+280 (the        band); the op spill at SPF+264; the s6 / a3 spills at SPF+64 / +72
   (the scratch band). W18 below is the union of what the arm writes at / above SPF. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate InflateApi2 GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MState Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import RDriver_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD SpinePure ArmKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sp Require Import PA_fr_lib PA_lib PA_minv PA_hnO PA_model PA_sites P_tails P_infO_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites Require Import zinl_mallocO_r2 zinl_grantO_r2 LibRepPin_r2 HdNew_r2
     want_inf_site_stmtO_r2 note_siteG_r2 infhdr_siteO_r2 acct_tailK_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sp Require Import PA_zsite PA_mut PA_supd.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sp Require PA_a26 P_infpush_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Seg Require Import P_A18_head P_A18_grant P_A18_rd P_A18_opt P_A18_tl P_A18_zs.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_P_A18_proof () := KReplay.lz_vm "##doI47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2le!sB<3opp!sC=powK!t]?2!sD=8positive!sKI3!sKG1!uY>t!tw@1C:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees6Common7PrintfL<!s-%_convs>udec_len_bound!tg<>pow_pos_nonneg!x,84True!x->:pow!sf&K!sf19Datatypes4list01I4!sj&9micromega:ZM!s1';!t#%!uu$!ya4!sr30K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE2K!v>A!uvG3!sj<6option02!wk<8B!sl&C!z\@CZ!sT$Checker_soundK!|>72eq01!xb=bool00K!sFA1I!t$;0!ttA=!tt0C!{l<4find!#3|r8!#3|&!t#sDpct_d!s2$!#5',!t3e=!t3&pieces>!t41!u;s@hex_digits_len64!|PI5!|PE7!#9S=N02C9!u?U4Spec6Prelim7zlength!v/nmodel:!v/,!x:nz!w3$<hex8_count32!#?$<max!uLnlines=renders_intro!t+nzfmts@ZF_inf_header_wb!#<aA2I!w{r4parg00K!s}x2!s}y3C!vC;3app!wi^3Dsl8DslBytes1s!}`+7Strings6!s-%6s!s,$02!sG45Ascii5ascii01!#8cA2!t-C1!uAk5sdecZ!stlu!stb!#7U8A!#7U,!s8%!#7Xr;udec!t&'!#3J;addC!#=D68eq_ind_rI!#@&B!#Fj=prod00!#6xrBp!vg/_loop!z:<3nat!#C&=!sE$1!#B]C!{B>!uY$1!uYs;!y--!#3\r3dir!uH/!#O853!zJs7ppl_nul!s~xlit!s~s6lit_ok!|E<8max_spec!#Fh8or!#M-7!#P<:2!#B&C5Psatz06!sOK2!tLN!#Kh6!#P|+3!sD@!#N%E3!#CGV!wb&5FmtFp7INT_MAX!xSs>!|s-_d'!uAE6!tPs8ppl!s0$I!~Bw!#6ws9parse_dir!#?y;4negb!#9d<eqb!vbs=!x4/u!uis=!#9b/!#QH'5Lists4List6conca!#40sC!s}%_!#>e$!#>`xB!t2&!#>g-!uX6:!sM&app".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** 11-15 P_infhdrO.v l.165-258, the record helpers, restated (   ): the arm's 80 stored bytes as HdNew_r2.hdr_cellsO, the
    model's zero buffers, the header line *)
Lemma rw_cells_addrIH : forall m A B cs, A = B -> rw_cells psegs m A cs -> rw_cells psegs m B cs.
Proof. intros m A B cs -> H. exact H. Qed.

Lemma hdrO_of_hcellsIH : forall m s g pe pn pc,
  gzh_text g = 0 -> gzh_time g = 0 -> gzh_xflags g = 0 -> gzh_os g = 0 -> gzh_extra_len g = 0 -> gzh_hcrc g = 0 -> gzh_done g = 0 ->
  rw_cells psegs m s (hcellsIH pe (gzh_extra_max g) pn (gzh_name_max g) pc (gzh_comm_max g)) ->
  hdr_cellsO m s g pe pn pc.
Proof.
  intros m s g pe pn pc E1 E2 E3 E4 E5 E6 E7 H. unfold hcellsIH in H. unfold hdr_cellsO.
  rewrite E1, E2, E3, E4, E5, E6, E7.
  pose proof (proj1 (rw_cells_app psegs _ _ [_] _) H) as [H0 R1]. cbn [cells_size csize Nat.add] in R1.
  pose proof (proj1 (rw_cells_app psegs _ _ [_] _) R1) as [H1 R2]. cbn [cells_size csize Nat.add] in R2.
  pose proof (proj1 (rw_cells_app psegs _ _ [_] _) R2) as [H2 R3]. cbn [cells_size csize Nat.add] in R3.
  pose proof (proj1 (rw_cells_app psegs _ _ [_] _) R3) as [H3 R4]. cbn [cells_size csize Nat.add] in R4.
  pose proof (proj1 (rw_cells_app psegs _ _ [_] _) R4) as [H4 R5]. cbn [cells_size csize Nat.add] in R5.
  pose proof (proj1 (rw_cells_app psegs _ _ [_] _) R5) as [H5 R6]. cbn [cells_size csize Nat.add] in R6.
  pose proof (proj1 (rw_cells_app psegs _ _ [_] _) R6) as [H6 R7]. cbn [cells_size csize Nat.add] in R7.
  pose proof (proj1 (rw_cells_app psegs _ _ [_] _) R7) as [H7 R8]. cbn [cells_size csize Nat.add] in R8.
  pose proof (proj1 (rw_cells_app psegs _ _ [_] _) R8) as [H8 R9]. cbn [cells_size csize Nat.add] in R9.
  pose proof (proj1 (rw_cells_app psegs _ _ [_] _) R9) as [H9 R10]. cbn [cells_size csize Nat.add] in R10.
  pose proof (proj1 (rw_cells_app psegs _ _ [_] _) R10) as [H10 R11]. cbn [cells_size csize Nat.add] in R11.
  pose proof (proj1 (rw_cells_app psegs _ _ [_] _) R11) as [H11 R12]. cbn [cells_size csize Nat.add] in R12.
  pose proof (proj1 (rw_cells_app psegs _ _ [_] _) R12) as [H12 R13]. cbn [cells_size csize Nat.add] in R13.
  pose proof (proj1 (rw_cells_app psegs _ _ [_] _) R13) as [H13 R14]. cbn [cells_size csize Nat.add] in R14.
  pose proof (proj1 (rw_cells_app psegs _ _ [_] _) R14) as [H14 R15]. cbn [cells_size csize Nat.add] in R15.
  clear H1 H10 R15.
  split; [eapply rw_cells_addrIH; [| exact H0]; cbn; lia|].
  split; [eapply rw_cells_addrIH; [| exact H2]; cbn; lia|].
  split; [eapply rw_cells_addrIH; [| exact H3]; cbn; lia|].
  split; [eapply rw_cells_addrIH; [| exact H4]; cbn; lia|].
  split; [eapply rw_cells_addrIH; [| exact H5]; cbn; lia|].
  split; [eapply rw_cells_addrIH; [| exact H6]; cbn; lia|].
  split; [eapply rw_cells_addrIH; [| exact H7]; cbn; lia|].
  split; [eapply rw_cells_addrIH; [| exact H8]; cbn; lia|].
  split; [eapply rw_cells_addrIH; [| exact H9]; cbn; lia|].
  split; [eapply rw_cells_addrIH; [| exact H11]; cbn; lia|].
  split; [eapply rw_cells_addrIH; [| exact H12]; cbn; lia|].
  split; [eapply rw_cells_addrIH; [| exact H13]; cbn; lia|].
  eapply rw_cells_addrIH; [| exact H14]; cbn; lia.
Qed.

Lemma zeros_repeatN_IH : forall n, 0 <= n ->
  length (repeatN (Z.to_N n) 0) = Z.to_nat n /\ map (fun v => Z_to_bv 8 v) (repeatN (Z.to_N n) 0) = repeat (Z_to_bv 8 0) (Z.to_nat n).
Proof. intros n Hn. rewrite repeatN_repeat, Z_N_nat. split; [apply repeat_length| apply map_repeat]. Qed.
Lemma bytes_repeatN_IH : forall k, Forall (fun v => 0 <= v < 256) (repeatN k 0).
Proof. intros k. rewrite repeatN_repeat. apply Forall_forall. intros x Hx. apply repeat_spec in Hx. lia. Qed.

(** the arm's window inside target_run's frame on r2: V, the op spill word (SPF+264), the hn word (SPF+280) and the two
    spill words of the name grant (SPF+64, SPF+72) *)
Definition W18 (F : actxP) (a : Z) : Prop :=
  winVP F a \/ (ac_sp F + 264 <= a < ac_sp F + 272) \/ (ac_sp F + 280 <= a < ac_sp F + 288) \/ (ac_sp F + 64 <= a < ac_sp F + 80).

Lemma W18_arm : forall F a, W18 F a -> winArmP F a.
Proof.
  intros F a [H|[H|[H|H]]]; unfold winArmP, winVP, P_V_OFF, P_BAND_OFF, P_HN_OFF, P_PRIME_OFF, P_S_OFF, P_SAVES_OFF in *; lia.
Qed.

(** the header line (dsl.c "inf_header wb=%d emax=%u nmax=%u cmax=%u rc=%d\n"): 11-15 l.234-258, unchanged *)
Definition hdr_lineIH (wb em nm cm rc : Z) : list Z :=
  s"inf_header wb=" ++ sdecZ wb ++ s" emax=" ++ udecZ em ++ s" nmax=" ++ udecZ nm ++ s" cmax=" ++ udecZ cm ++ s" rc=" ++ sdecZ rc ++ nl.
Lemma zline_inf_headerIH : forall wb em nm cm rc, -2^31 <= wb < 2^31 -> 0 <= em < 2^32 -> 0 <= nm < 2^32 -> 0 <= cm < 2^32 -> -2^31 <= rc < 2^31 ->
  renders ZF_inf_header_wb [PA_i wb; PA_u em; PA_u nm; PA_u cm; PA_i rc]
    (s"inf_header wb=" ++ sdecZ wb ++ s" emax=" ++ udecZ em ++ s" nmax=" ++ udecZ nm ++ s" cmax=" ++ udecZ cm ++ s" rc=" ++ sdecZ rc ++ [10]).
Proof. ltac2:(KReplay.run1z (kr_t_P_A18_proof ()) [] "#'@jp%1p%2p%3p%4p%5p%6p%7p'2g0000S10Q!s%-g000NS11g000iS12g001ES13g001bS14g002?S15g002]S16g003BS17O1O1S18Q!s@$3gS19Q!s%,!sD&:O1S1;O1S1<O1S1=O2S1>O1S1?f4O2g004LS1@f4Q1>O2O2S1AQ11Q!tR$4hS1Bf4O2Q!sG%4Q!t:$Q16!s%1!t8&CO1S1DO1S1EO1S1FO1S1GO2S1H!t#%IQ!s%&Ag005FS1Jf8g006eS1K!t$$!sS$LQ1@Q1BQ18O2S1MQ12!s4$G!tT$!s1$HO2pB1000!s+%S1N!sK'!sY$Og007MS1Pg007iS1Q!t&%f1O3pB0000i202HapB0120S1RQ1OQ1P!si'!t'/!sF$SQ!tl&!vX$TQ!ta,=!ta,>!ta3U!s|'!tL%=!tL,!tF'V!tF1>!tF3Wp-!y1&8MS1Xg008mS1YO1g009YS1ZQ!s3&:9S1[Q10f1O2S1\g00:WS1]Q10!sE$;5S1^g00;YS1_!s;'<DS1`g00<cS1aQ1ag00=CS1bg00=cS1cQ!sQ&Q1`Q!sG$Q!sB$>GS1d!sB;kS1e!u#%?VS1f!{@$BO2S1gg00@9S1hg00@`S1i!sA$7O2S1jO4g00ACS1kO7S1lg00AcS1m!t27f3O6S1nO7g00BGS1oQ1aO1Q1lO8g00Bi!sZ,bO2S1pg00CKf0f2g00D=S1qg00DWS1rg00E7S1sO2S1tg00EWS1uQ!s>$F1f0f2O2Q1sO3dg00F]!u>%f1O3O4S1vi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!xd$4i254__p!s4%5!xO%!||%Q1Bf0O2S1wf1O2!s7&!x?$x!y,-4!s+$5f0Q1@f=!zk$f=f8O3i267__arith!tF$6S1yi276__sat4!s9$7i28!s6%5!s6$8i29!s6%6!s6$9i2:!s6%7!s6$:O2!ti'5!~A$g00G<S1zf8O!tq'!s2$!~p-9!~m/{O1S1|!s2%}!~`%~Q1Jf8Q1LQ1NQ1RQ1SQ1TQ1UQ1VQ1WQ1y!th%!t^%!tT%i2;!td%!s<%;O2Q!smJ!sg&!s]%i2<!sm%!s<%<!sm$g00HUS20f<O1!ub4J:S21f<!ub'!s2%!sF$9Q!uM&22O2O2Q20f9!sg3Q21f9!sb-9O1Q!sU%g00KZS23f=!u71K!#6[,FO1S24O1S25O2S26!#3{+25!#3{+4Q18!s7$S27!#4-128!#4-/25!#4-329!#4-/!sh0!sF$:!vr10Q1XQ1YO1Q!#4$%Q1\Q!#3l%Q1^!}g7Q!#3N8Q1lQ!#3L8Q1e!t7$jg00M;S2;g00MbS2<!s<$!#3X$8O2S2=g00NES2>!vI$O3O4Q1kO7O7S2?Q!~w+!tL[Q2;Q!tB%2=Q2>Q24!t20O8Q1pQ1v!~`%!~T%!~K%!~C%S2@!~5'wQ1@f0Q!#;G%2!#<H$xQ1@f1!w8$!w:04S2Bf0fDf?O!sv%6S2C!zl%i2=7!z|$10!s7$=i2>!s7&!tO%>i2?!s7&!sb%?i2@!s7&3!s7$@i2A!s7&!~n%A!~>'g00NcS2D!#7b$OkS2EQ1Gf=!{B$15Q1E!{-%@Q1Bf=!~X&!{L'D!vE$!sW$!#>}$2F!uK'O2S2GQ!{O426Q28Q29Q!yx2!ub&=!uF%!u;%!u0%!t}%i2B!u6&!#4n$BO2Q!t-V!t$6!su%i2C!t-&!#5f$C!t-$g00QFS2Hf>f9O2Q1u!vD%RdS2I!u|$DO1S2JQ2FO2Q2JO3Q2Hf@f;!sR'Q2IQ2J!vF0@O!#3=%!sT&!vs&!sT:B!sT-g00SAg00T_S2Kg00V@S2Lg00V`S2Mg00X7S2NfDO1Q2LQ!s8$YNS2OfC!s8'Q2OfB!s3/A!s3,Nf@O1Q1XQ2MO1O3S2PO3S2QO3S2RO3S2SO3S2Tg00ZeS2U!u}%[BS2Vg00\LS2Wg00\mS2XQ1sg00]LS2YQ2YQ1s!s+&!s/$O8Q2WQ2X!s:,!sF3S2Z!sI3!so+!si1!sf+!sl/!t11!tQ@!sZ-!tQ3[!sI0!so/!sI+\!t40!tt;[!uB0!sI/!so+]!t}3!sx1O8S2^!uh3!sl3!t46!uh@!so/2YO8g00]lO2S2_!z,%!s$81S2`Q!xi'^MS2a!z&%U!zl$V!t2$^!ul0!t>/!t^5\!wn6!uL2!t]&S2b!tP'c!tP+_[S2d!{B%!tP5ZQ!sY,e!sG'd!{c%!sT5X!v+/!tx1S2f!sq-g!sq,A!sq9!x<%f!u1+O1S2h!sO'a!|r$2LQ10Q15Q1|O1S2iQ1XQ10!}'%jO3!s$5S2k!s[$Z!#:R$!sf,9!#BW0!#O['2lO1S2m!s2%nO1!s[0!sO%9Q2mO1S2oO1!sM%p!sI616Q!sq%qO1S2r!sQ%!tN1!s%+{O1S2s!sI%!t>2!tQ4!t$%rO1S2t!tL%u!uL6!tD%v!to'w!sz1!s_&x!s<&!sh06!v9-:O1S2y!tf'S2z!sN'G!u?62yO1S2{!u:619Q2vO1S2|!uB71;O1S2}!t0%~!x?-30!x?7!xE&31!xE/!s[&!yB$Z!#Ng&`iS32!#7y&!xo2G!uq7!vy%!xD'33!sJ'!v\116Q!t|%O1S34Q!tt'S35!s,%6!tgDbLS37!#9P&!tg;pQ!sw'8!swAQ37!#:7&!sr:!uR%!wD%S39!t#+:!t#EA!tsA!y#'39!u~-;!s}C2!~%+!s}'j!sN$!s4%O1S3<O3S3=O3S3>!sz%?O3S3@!s2%AO3S3B!s2%CO3S3D!s2%EO3S3F!s2%Gg00chS3HQ!s%A1BQ15!zy%3IO2S3JQ21fDO1O2S3K!sB$lO1S3LO2S3MQ1zfC!sB%NQ!s:%OQ1zfB!s:%P!s:&QQ1zfA!s:%R!wD$CO1S3SO2S3TQ21f@!sB%U!sB$7!s3%Vg00dES3Wg00dcS3Xg00eES3Y!v6$!v9,!s0$2S3[O1S3\Q3XQ3[Q3\g00eeS3]g00gHS3^Q!s%~!s%Qg00ggS3_!u5%`O1S3aO1S3bO1S3c!#3c&!s$YS3dO1S3eO1S3fO1S3gO1S3hO1S3iO1S3jO1S3kO1S3!x4$mO1S3nO1S3o!|%0!#5K%C!s},!#7x&!#5z'!#384!~~534!s8'~!s8'p!t63!#5w&S3q!t$4p!t$W!sn539!sni!~</!s\;!#9:+i!se'B!#7i-rO3S3sO3S3tO3S3u!#7f+vO3S3wO3S3xO!#8#/yO3S3zO3S3{!s?1|O3S3}O3S3~!s?040O3S41O3S42Q2T!~5&!#J#$31O2O2O4Q3YQ!|I$Q3\f0g00hFS43Q3[g00hhS44!sD&2!#4C+31f1O3f0O4O2i2D1pi2E2psi2F1rn200112D00012112E12FS45Q1oQ!}O$46i2G1xn10112G00021!sU%Q3\Q1u!tS$Q!tN$Q!tI9!s4/!#6A8E!#6A0!#9mBQ37!#;Q2!#9OF!#:C1!#9%F!#:&1!#8]FAO1Q3=!xC/!s$5!#7oA!#7_$!#Su$3LO2Q1z!#7m$!s4+C!s40B!s4%SO2Q21!#7S$!#74+O4O2S47O3i2H1opB012HQ3WQ!#6n0iHS48Q3Jg00jdS49!{a$Bg00l:S4:!#U;%Y!|1$iO6S4;Q!#Pp$O3S4<!zO1!s}+Q3]Q3nQ4!x}$!#Pv$F!vn%!s3%E!s3/!#Qd'Q2N!wp$!#Q8+4=O3S4>O3S4?!{'%!t?2!z;=!wi5f4f1O3!{r'!{b00!{b'@Q46!{U/0!sH$i2I3ps1i2J4cnt'!|E3I12J!s^2!|52!v7+f0Q45!sR947O3!wj0!uR2!#D3%3KO4O2!t$5!t1/!w[LG!wN/!wh;!#VN$!w[-AO3S4BO3S4C!w[&!vV:!vGM!v3L!uC0mQ3~Q2S!|G$K!#6%&6!#6%6!#4T>6!#5w+!#5g8D!xKJ!wI=!zeOQ32fHO1!zjEE!w:8!viV48Q3MQ!~X'Q!~S-3qQ15Q2sO1O6S4FQ!#\8$O3S4G!y{?lQ3|Q4?!y1i!w,=!|d0!wk:!vDd!}<3!#9C$3N!}<B!}NS!vQ%C!|\j!v'{!u%0kQ3{Q2R!}4$N!}4'8!}4S8!}4CH!y,\!}Fk7fG!}FGI!v{:!wS~!wS%48Q3OQ!}U%B!}U%J!z&?jQ3yQ4>!}U~!}U1!wW8!xF;!ve~!ve9!~?5BO1Q3P!~?T!z6F!wM6B!~Qj!vm~!vmP!uY0iQ3xQ2QQ3HQ3P!#3%&:!#3%R:!#3%BK!zYn!x'=!#3;RF!#3;FL!w5:!x=~!x=Y48Q3Q!#3k%A!#3k$M!{D?hQ3vQ4=!#3k~!#3kA!xA8!yB;!wO~!wOi!#4U4AO1Q3R!#4Ue!vG8!xIDA!#4gi!wW~!wW~\!v11gQ3uQ2PQ3HQ3R!#5?&;!#5?R;!#5?BN!tj9!xm~!xm%!#5QRE!#5QFO!wG:!y#~!y#~!y#-48Q3TQ!#Xw$@!#6%$P!|^?fQ3s!#Sf&!|cSS4Q!y&~!y&-!y3/!zF;!xA~!xA~!xA>!#Yy4@O1Q3U!#6sw!w19!xM:!wI~!wI~!wIV!v3,]Q3eQ3r!|8'Q3HQ3U!$5@&j!#6jQ2j!#6j9!#4M'R!u/9!xd~!xd,!#\+`D!#6|FS!w^:!~9~!~9~!~9e<Q3V!~5~!~5/!xX/!y};!wf~!wf~!wfh1q!wf7G!wf&S4TO2!~k6VO4g00lXQ3d!{}+!sC/O6!#<Z%2!$6G$jQ3rO3!sI,U!sf$n0S4UQ3e!sF%!sD-Q1tQ!$U9&oHS4V!sh&!$U>'10_S4W!$BZ2CO2O2S4XO2S4Yg011AS4ZQ11Q1@Q2JQ4X!$C>1!sP%[Q4XO3!$H+&Q4XQ2J!sO+4[Q2JO3!t#%\!$Cv5D!sA%]O2S4^!sX$!te$!s7%_Q!tN0]!s},^Q4]!tC/]!tC0^!tC-`!tC6E!sA%aO2S4b!tC-!s7$c!tC1a!s},bQ4a!tC/a!tC0b!tC-d!tC6F!$;g$S4!$N5$!$T{8p-0!s%/!sP$!s%-2LQ1!w`$[S4fg012GS4gQ10g0130S4hQ10Q3cO2Q!s<$Q!s7&b!s73a!s73`!s73^Q3_O1O2!s6'_O2O3O3S4iO3S4jO3S4kO3g013YS4lO2!{+$Y!#Dm$mQ1!$`;&14ES4n!s~$!s+$!$`G$4O2f2g014cS4o!{c$O4S4pf1!sL05O2f3Q!sG+O4S4q!$T0Z!$R_?!$So$!$24'4rQ1hQ!$`D%{O2S4s!$Rj%Q!$`797O6S4tO7!$T9+!tlm!t\&j!tQ&S4u!tT;8O6S4v!tT~!v2'CO2S4w!t_+x!t_;9O6S4y!t_~!t_'9!x%+z!td+{!td;:O6S4|!td~!td'6!td+}!td+~!td;;O6S50!td/!zq@gQ1hg015AS51Q10Q!s+Y1g!{c&3IO2O3S52Q1jO3S53!s>'LO2S54O3S55Q4}O3S56Q!s6%7Q4zO3S58!s6&9Q4wO3S5:!sa'S!sy%;Q4sO3S5<!$\>&8!s$'!$\D@i2K4__x2!s4$Ki2L4__x!sB%Li2M4__x4!s4$Mi2N4__x5!s4$N!s+$5i2O4__p!sd%Oi2P4__p!sd%Pi2Q4__p!sd%Qi2R4__p!sd%R!#6}A!$cy/f4O2S5=f5O!$g_1f1O2f7!s<45O2S5!$YM%1Q5>!$Y'$!s0$!$\T&B!$0<@!t9$3LO2f6!s/'7!s/'8!$0$%f9O2S5?!$dN0!s+8!$j}&K!s+$L!s+$M!s+$N!$k=$!s+$O!s+$P!s+$Q!s+$Rf0!$j'%NO1Q1}O2S5@!s8&M!s8+A!s8&L!s8+B!$gA%OO!$gA$S5C!s8&K!s8&!s2'!s]'!sv&!t7%!s`%fAfBfCfDfEO!$]j$6i2S!$]^%!$jP$Si2T!s7&!$ir$Ti2U!s7%2!$b+$Ui2V!s7&!z7%Vi2W3z1!$lv$Wi2X3H!s3&Xi2Y3z!$^`%Yi2Z3H!s3&Zi2[3z!$`&%[i2\3H!s3&\!x9'UO2eQ4YQ4\Q!#@i%_Q4`Q!#?X%cQ4dQ!#>J^!#<V+Q!#;_[4t!#5#AsQ1h!~0&!wz%D!$g>'!#6?Y4v!$h^C1hQ!t6+S5E!t9]y!uTBw!uT,!zb%F!tD+G!tD]|!tDBz!uW$!t9,H!t9\50!t9B}!t92I!#9XJ!#8u%<Q4rO3!vD-!$XS1!s%e<O1S5JO1!s$US5KO2S5L!#9OQ!#9G$!#9?$!#97$!#9/-!#9#$!#8w$!#8o$!#8gIf5Q12f4!$uK%Q11f7Q12f1!s7-9Q12f5!z$&M!s:%;Q!s0'=!s0&2Q3HQ5?!#Eg+Q5K!#7t~!#7t%!$oG%!#6k$O2S5N!s=2M!s=%O!s=2L!s=%PQ!$xZ0O!s=%Q!s=2K!uG$!#85V!#8&$!#7w$!#7l$!#7a$!#7Z$!#7S$!#7L$!#7E$!#7>$!#77+3Vg015dS5RO2eO8O6Q4Pg016mS5SQ3Tf@!#7Pj!y-02LQ1YQ4fQ4kQ!#M=15T!#7e+!#M8$pf1!#Li%3O2S5UO4S5V!#8#Z!#JE;6O6S5WO7S5X!#57ZxQ4tO7S5Y!sg[{Q4vO7S5Z!sg[~Q4yO7S5[!#GVMQ5;!#311!#3/W!#3%6!~x<!#D//0O2S5\!#De$]Q11Q5=f6O2S5^!s3&8O2S5_!s3&:O2S5`!#DEBJf4!#D0&!#DK7S5aQ3SO2S5b!#3K?!#3E<!#3?5f0Q5@Q5AQ5BQ5C!}~@!}|'<S5c!~#i1BQ3T!#B8m!ww0!}K-!}1\5WQ5EO7S5d!{D[tQ5GO7S5e!#BA\5HO7S5f!#Ao\5IO7S5g!#>lO;!#>d+2vO1S5hO2S5i!#?#$!#=?3!}4~!}4'f4Q12f!#F9&jO2S5kQ11f6!#=B$!#<x$lO2S5mQ11f8Q!s3%nQ11f:!s3&o!#=%&bQ5h!#<|D!|WTNQ5OQ5PQ5Q!|WKp!|Wi3HQ3T!uJ&R!|_b!sA$!%5Fk!z%>g018LS5qQ10!%3z/1<!#<C$rO2!#^n/!%4jF5r!#LB'S5s!{X+5s!%4hC5tQ!#84+?f0O2!%4o%!%2:$5u!sB,!%2q$f1!sB&!yF/S5vf0fKfF!%4v&!xHa!t@'@!t@%@!t@&eO5!#ml%!$1u'TO4g018oS5wQ3fQ3tQ4;Q3s!%/B1Q3TQ1qQ3XQ3Yg01:HS5x!#wg&O2S5yO1S5zQ43Q5yQ44Q!sD,!su%O4O2S5{O2Q1uQ5zg01;^S5|Q3tO1Q5{O3d!#nm,1=8S5}g01=VS5~Q2xQ3pO2O1!#nw$S60O9!u<&!%#K&3;Q3uO3!uG$RO4Q4U!uX$;!u['R!t++Q4V!sT&!#on%!#99~!#99H!#BbD!#BCD!#A|D!#A]Q:!#7O~!#7O65]Q5^Q5_Q!#@~'5a!#6clQ!#?`nR!#?`~!#?`K!#?AD!#>zD!#>[D!#><K;!#=v~!#=v<5kQ5mQ5nQ!#=:$5b!#=2oQ!#<VkTQ!#Q',Mg01>3S61Q3QfA!yah!v0,!#P}+j!#P}262!#P}1!#Px$2O2S63f1Q5UO4S64!#P}s5O6S65O7S66!#P<\5WO7S67!#P<]tO7S68!#5]O9!{60!{4R!{-1!z}61Q5\f3O2S69!#P51!s;$:f5O2S6;Q11Q6:f7O2S6<!#Os<Jf3!#O[&!#Ov-S6=!#qz$6>!|#:!{y7!{s0!#OR+C!#Eo:DfEO9S6!#ZGi1BQ3Q!#6dj!w7,!{f-!{L\65!#O@$6@!zHZ5W!#NW$6A!{1[t!#NW$6B!#NWO9Q!#ND9!{<tf3Q5jO2S6C!#dB'3!#M~$6DO2S6E!#dH$!s3%F!#KM%6>!#MqA!zdH!#M_$Q!zdBG!zdi3HQ3Q!#MS~!#MSC!%ZX,2?!#KpC6HQ10Q!%YH0!%Y]$!#KP/6If0fLfG!#KPnBfA!#KP$A!t@&!#KP+!$d`'QO4Q5wQ3hQ3wQ4FQ3v!%St'PQ3QQ1qQ!#K%:FQ3vO4O2S6!$6J%5zQ5|Q3wO1Q6J!#J|-Q5}Q5~Q3q!#Jr1K!#Jr'j!#Jr&:Q3xO3!ti$P!#Jr%i!s<%!s:%!#Jr0!sT$!#JrnQ!#4eX!#<QD!#<2D!#;kQ8!#3U~69Q6;Q!#;>'6=!~}[Q!#:;nP!#:;~!#:;E!#9tD!#9UD!#96K9!#9'~!#9'$6CQ6EQ!#8[$6>!#8S]Q!#8'kQ!#I$-JQ61Q3OfB!xce!uh&!#Hu+i!#Hu3L!#Hu163f1!$@S+S6M!#Hps4O6S6NO7S6O!#H/\!#IY$P!#3BO7!yl-!yjL!yd'!y[01Q5\!#L9$Q!#Gs12!#G8$S6R!#Gc6Jf2!#GT&3O2S6S!#GT%T!zA4!z;1!z5&!#GB%C!#?R3EO6S6U!zKi1BQ3O!#3yg!|~'!yy,!yd\6N!#G0%V!yIZ65!#FG%W!#FGO7!#FG8!yTbf2!#F3%X!#mJ'2Q!%|r%6Y!#E{&T!#E{;!y3<N!#Ef%!y35Z!y3i3HQ3O!#E]j6HQ6If0fMfHO2S6[!tqg!#D1&B!#D1$B!#D13!%5n'O!#D1%jQ3zQ4FQ3y!%q4'QQ3O!#D1Ay!#D1$\!#D1/zO1Q6\O3dQ!#Cj,l!#Cj&8Q3{O3!tJ$N!#Cj%k!s<%!s:%!#Cj0!sT$!#Cjk!}AW!#7ED!#6~Q6!|Pk6QQ!#6^'6S!|,IQ!#5vnN!#5v~!#5v?!#5WD!#58K7!#5,p6XQ!#4j$6T!#4bKQ!#4FkO!#Ax-GQ61Q3MfC!wjb!sD$!#y\j4uQ1nO7S6]!|CP5!wf+!wdF!&9i,5\f1O2S6^!#?n0J!s<%_!#?_%`!#T>0!wb%f0Q5C!#96'O3S6a!wli1BQ3M!|Ie!w]p1n!#?@%b!#>WO5!#>W6!whPf1!#>C%c!#>/&`!#>/5!w[0Q!w[0d!w[i3HQ3M!#=irNfIO2S6e!tqg!#=i&C!#=i$C!#=i3!%Vg'M!#=i%lQ3}Q4FQ3|!%Rr%Q2RQ3M!#=iA|!#=i$f!#=i/}O1Q6f!#=i1n!#=i&6Q3~O3!tJ$K!#=i%m!s<%!s:%!#=i0!sT$!#=ih!{iY!#4%Q3!{?W!#3w'6_!{,7Q!#3RnK!#3R~!#3R>!#33K5!#3$\!~v%6`!~n:Q!~^lM!#<%-<Q5SQ3JfD!v44!#Uj%!v9,!yXF2!$5+'!um9!x7'JO2S6gf!$^,$6Q6ge!tMa!#7K%2!#7K4!tX?3HQ3JQ5hO2S6h!w=$!t`+12Q6h!#5ve5tQ5vf0fOf!ui$i!t,%!s+$!#5va?fD!#5v$D!$6>3oQ!%tb%J!#5v%nQ41Q4;Q40!%gf&2SQ3J!#5v>;Q40!#5v$j!#5v-41O1Q6jO3dQ!$5A,^Q3oO1!#5{&1Q42O3Q2TQ1B!#5{%o!s<%!s:%!#5{0!sT$!#5{&!zBf1g!zBI1BO2S6k!zB,k!zBc2!z7MJ!z+43J!}L-1uQ3\g01?QQ2KQ2TO2Q4TO3eQ3W!wh+!w3$g01@oS6l!w>$2!&,9%6mQ!s8&EO2O3S6n!s[+1u!sf1Q3!s/'!%'k%f0O3S6oO3!%'_&!&>_%Q2a!%nC$!s3%!&=K%Q2d!&>p-!&=-,!&=\,!&<Q,!&=D,!&<1,AO1Q!&;n96pO3i2]1lpB012]!uv4!u_'7!&/h%6q!s8'C!uq%r!uqM!sx12!%xE$S6s!sU'6Q6o!tg'Q6p!%0/%!tb?!&18$6t!s8'A!tb%u!tbU!tS-!u&>7!xo'v!sU'8!u&-!u0O!&3-$6w!s8'?!u0%x!u0u!ty-!sF8q!sF':!uA4!uGM2!&53%6y!s8'=!uG%z!uG~!uGE!sF8t!sF';!ug:!umA!}1%!uLrf0!uKm!sF8!wm'!&%i$!s;%!&<n%!&1j$6!&1,%S6|!s/'}!v3OB!v3u!#5S0!v89f0Q!tvQA!tv~!tv>!#7Y0!x49f0Q!wC'!uHM!&P`$!uHR!z,,!uG~!#:0+!uLW@!wnV!#<1/!uQ~!uQ-!sJ&!}+8f0Q6{!up;!uv51q!u\,k!#DA$!ulKD!ulFC!ulFB!ulFA!ulB!x''!uqD2kO3eQ6yg01AJS6~!$q7J!&le&5JO1S70O2S71!&l]+7!$Yy$Q!&l]'!sH%2!#dm0S73!&l]/70!&l]374!&l]/!sh0!sF$5!$7tp!$\f,!$^TUQ!$^O45JO1O3S76O!$^OT7!#mp'!&l'D77!tN$!$^$'3Q72!%4q$!$9[$72!$9[378Q!#tKBi2^!%0p%!t<%^i2_!s7&!&ke$_!s+$!#O2AO2O6Q6mQ6~fD!ytH71Q73Q74Q!xM>77Q78f0fQfL!$;lG^!t~Swg01BnS79!$P,U!&l;;@Q2BQ!#avG!t~TtQ79!$0'U!tyBi!tywqQ79!#o+U!ty@f0fPfK!xyx!#@0Km!#8N@!#Dn+!#E69t!#8F@6w!#8B:6z!#83F!#EU$>O2g01DQS7:!s6$!%h,%=O3!ua~!uaM6x!u;G@O2Q!u6&!%z2%?!u6~!u6/6u!thAB!th/BO1Q3A!thj6r!tB;D!tB/CO1Q3C!tBJ6n!st5F!st,!&I4%E!st3!sP&GO2!sa%O7i2`3H!&}9%`i2a3H!&}W%ai2b3H!&}u%bi2c3H!&~;%ci2d3H!&~Y%di2e2H!%Cp$ei2f2H!%D5$fi2g2H!%CL$gi2h2H!~:%hi2i2H!%C0$ii2j2H!tJ%j!#>}'!s+8i2k2rcpB012ki2l2cm!s2$li2m2n!s2%mi2n2e!s2%ni2o2wb!s2$oo").
Qed.
Lemma hdr_lineIH_len : forall wb em nm cm rc, 1 <= zlength (hdr_lineIH wb em nm cm rc) <= 239.
Proof.
  intros wb em nm cm rc. unfold hdr_lineIH, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (sdecZ_length wb) as L1. pose proof (udecZ_length em) as L2. pose proof (udecZ_length nm) as L3. pose proof (udecZ_length cm) as L4.
  pose proof (sdecZ_length rc) as L5. cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5.
  generalize dependent (sdecZ wb). generalize dependent (udecZ em). generalize dependent (udecZ nm). generalize dependent (udecZ cm).
  generalize dependent (sdecZ rc). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma hdr_lineIH_bytes : forall wb em nm cm rc, Forall (fun ch => 0 <= ch < 256) (hdr_lineIH wb em nm cm rc).
Proof.
  intros wb em nm cm rc. unfold hdr_lineIH, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.
(** the note's argument words (11-15 liIH / luIH) *)
Ltac liIH H := split; [clear - H; lia| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); apply P_infpush_lib.mod64_mod32S].
Ltac luIH H := split; [clear - H; lia| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); rewrite P_infpush_lib.mod64_mod32S;
                       apply Z.mod_small; clear - H; lia].

(** three words of the r2 constant band A (cfg_len @80, cfg @208, the statics pointer @256) *)
Lemma band_cellsIH : forall m SPF k af rp, PCONSTS m SPF k af rp ->
  rw_cells psegs m (SPF + 80) [C8 (Z_to_bv 64 (pk_cfg_len k))] /\ rw_cells psegs m (SPF + 208) [C8 (Z_to_bv 64 (pk_cfg k))]
  /\ rw_cells psegs m (SPF + 256) [C8 (Z_to_bv 64 PDSL_STATICS)].
Proof.
  intros m SPF k af rp [H _]. unfold const_cells in H.
  match type of H with rw_cells _ _ _ (?c0 :: ?c1 :: ?c2 :: ?c3 :: ?c4 :: ?c5 :: ?c6 :: ?c7 :: ?c8 :: ?c9 :: ?c10 :: ?c11 :: ?c12 :: ?c13 :: ?c14
                                       :: ?c15 :: ?c16 :: ?c17 :: ?c18 :: ?c19 :: ?c20 :: ?c21 :: ?rest) =>
    pose proof (proj1 (rw_cells_app psegs m _ [c0; c1; c2; c3; c4; c5; c6; c7; c8; c9; c10; c11; c12; c13; c14; c15]
                                          (c16 :: c17 :: c18 :: c19 :: c20 :: c21 :: rest)) H) as [HA HB];
    pose proof (proj1 (rw_cells_app psegs m _ [c16; c17; c18; c19; c20; c21] rest) HB) as [HC HD] end.
  pose proof (proj1 (rw_cells_app psegs m _ [_] _) HA) as [X80 _].
  pose proof (proj1 (rw_cells_app psegs m _ [_] _) HC) as [X208 _].
  split; [eapply rw_cells_addrIH; [| exact X80]; unfold P_BAND_OFF; lia|].
  split; [eapply rw_cells_addrIH; [| exact X208]; unfold P_BAND_OFF; cbn; lia|].
  eapply rw_cells_addrIH; [| exact HD]; unfold P_BAND_OFF; cbn; lia.
Qed.

(** the 48 ihdr bytes of dsl.c's 88-byte statics block (arm_machP.lr_statics' cells) as the record's eight word cells *)
Lemma le8_bytesIH : forall l : list byte, length l = 8%nat -> le8 (Z_to_bv 64 (bytes_le_to_Z l)) = l.
Proof. intros l L. rewrite le8_Z_to_bv. rewrite <- L at 1. apply Z_to_le_bytes_to_Z. Qed.
Lemma le4_bytesIH : forall l : list byte, length l = 4%nat -> le4 (Z_to_bv 64 (bytes_le_to_Z l)) = l.
Proof. intros l L. rewrite CellBridge.le4_Z_to_bv. rewrite <- L at 1. apply Z_to_le_bytes_to_Z. Qed.
Lemma ihdr_cells_of_staticsIH : forall m cs, cells_size cs = 88%nat -> rw_cells psegs m PDSL_STATICS cs ->
  exists w40 w48 w56 w64 w72 w76 w80 w84 : word,
    rw_cells psegs m (PDSL_STATICS + 40) [C8 w40; C8 w48; C8 w56; C8 w64; C4 w72; C4 w76; C4 w80; C4 w84].
Proof.
  intros m cs SZ H.
  assert (WF : cells_wf cs) by (destruct H as [[W _] _]; exact W).
  remember (cells_bytes cs) as bs eqn:EB.
  assert (L : length bs = 88%nat) by (rewrite EB, cells_bytes_length by exact WF; exact SZ).
  assert (H88 : rw_cells psegs m PDSL_STATICS [CB 40 (firstn 40 bs); CB 48 (skipn 40 bs)]).
  { eapply rw_cells_recast; [exact H| | |].
    - cbn [cells_wf cell_wf]. rewrite firstn_length, skipn_length, L. split; [reflexivity| split; [reflexivity| exact I]].
    - cbn [cells_bytes cbytes]. rewrite app_nil_r, firstn_skipn. exact EB.
    - cbn [cells_size csize]. rewrite SZ. reflexivity. }
  pose proof (proj1 (rw_cells_app psegs m _ [_] _) H88) as [_ H48].
  assert (H48' : rw_cells psegs m (PDSL_STATICS + 40) [CB 48 (skipn 40 bs)]) by (eapply rw_cells_addrIH; [| exact H48]; cbn; lia).
  clear H48 H88. remember (skipn 40 bs) as b48 eqn:E48.
  assert (L48 : length b48 = 48%nat) by (rewrite E48, skipn_length, L; reflexivity).
  exists (Z_to_bv 64 (bytes_le_to_Z (firstn 8 b48))), (Z_to_bv 64 (bytes_le_to_Z (firstn 8 (skipn 8 b48)))),
         (Z_to_bv 64 (bytes_le_to_Z (firstn 8 (skipn 16 b48)))), (Z_to_bv 64 (bytes_le_to_Z (firstn 8 (skipn 24 b48)))),
         (Z_to_bv 64 (bytes_le_to_Z (firstn 4 (skipn 32 b48)))), (Z_to_bv 64 (bytes_le_to_Z (firstn 4 (skipn 36 b48)))),
         (Z_to_bv 64 (bytes_le_to_Z (firstn 4 (skipn 40 b48)))), (Z_to_bv 64 (bytes_le_to_Z (firstn 4 (skipn 44 b48)))).
  eapply rw_cells_recast; [exact H48'| cbn; tauto| | reflexivity].
  cbn [cells_bytes cbytes].
  rewrite !le8_bytesIH, !le4_bytesIH by (rewrite ?firstn_length, ?skipn_length, L48; reflexivity).
  clear - L48. do 48 (destruct b48 as [|? b48]; [discriminate L48|]). destruct b48; [reflexivity| discriminate L48].
Qed.

(**      (Qed time): run a case-analysing tactic with the goal hidden behind a local definition. Each match a destruct
    builds re-types its return clause in the kernel; the arm's goal (the op's rest, the machine) is large, a [set] name is not. *)
Tactic Notation "hidg" tactic3(t) :=
  let G := fresh "GH" in
  lazymatch goal with |- ?g => set (G := g) end; t; subst G.

(* ---- BEGIN verbatim text of                                                     l.48-128 (         , md5         ) ---- *)
(*           for          (P_A18, the     's assignment       ): the         transport of arm 18. The statement is
           's                   text, unchanged (no premise added). The proof is the 11-15 move of the MemInvPc conjuncts
   across the 48-byte ihdr record write (w2 D17b/DP/Sp/P_infhdrO.v l.1585-1630, MC13), with the r2 vocabulary: every
   conjunct but the library's relation is carried by the write's munch (the record lies in the dsl statics, apart from V,
   the frame, the heap, the stdio and errno cells and the relro page); the relation comes from the site's law
   infhdr_ihdr_law (sites/infhdr_siteO_r2.v), as 11-15's SETIHDR site gave it. *)
Section IhdrOkIH.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  Lemma ihdr_ok_transportIH :
    forall (P : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop)
           (F : actxP) (D1 D : DS) (st : PState) (m m' : word -> option byte) (c : vmc)
           (hid hs pe pn pcm : Z) (g : gz_header),
      pactx_ok F ->
      infhdr_ihdr_law librep P D1 hid hs pe pn pcm g ->
      d_h D = d_h D1 -> d_t D = d_t D1 -> d_blocks D = d_blocks D1 -> d_arena D = d_arena D1 ->
      MemInvPc P hp F D st m c ->
      rw_cells psegs m' AddrP.d_ihdr (infhdr_rec_cells hs pe pn pcm g) ->
      munch [(AddrP.d_ihdr, AddrP.d_ihdr + 48)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
      MemInvPc librep hp F (sd_t D (zt_set_ihdr (d_t D) hid)) st m' c.
  Proof.
    intros P F D1 D st m m' c hid hs pe pn pcm g AOK LAW EH ET EB EA MI IHW MU WM MI'.
    destruct MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    (* the write touches only [d_ihdr, d_ihdr + 48) *)
    assert (T : forall A0 cs, rw_cells psegs m A0 cs -> A0 + Z.of_nat (cells_size cs) <= AddrP.d_ihdr \/ AddrP.d_ihdr + 48 <= A0 ->
                rw_cells psegs m' A0 cs).
    { intros A0 cs H Dj. eapply rw_cells_transport; [exact H| exact MU| exact WM|]. cbn. clear - Dj. lia. }
    assert (TB : forall b A0 cs, In b (ac_lb F ++ LA ++ LBL) -> blk_addr b <= A0 -> A0 + Z.of_nat (cells_size cs) <= blk_addr b + blk_size b ->
                 rw_cells psegs m A0 cs -> rw_cells psegs m' A0 cs).
    { intros b A0 cs Hb B1 B2 H. pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb) as (R1 & R2 & R3 & R4 & R5).
      apply T; [exact H| clear - B1 B2 R1 R3 R4 R5 AL; lia]. }
    exists LA, LBL, errv.
    split; [unfold VAT in *; apply T; [exact V| right; unfold P_V_OFF; clear - CE ALO AL; lia]|].
    split; [exact REL|].
    split; [clear - WF; destruct WF; constructor; assumption|].
    split; [eapply pconsts_transport; [exact BAND| exact MU| exact WM| cbn; unfold P_BAND_OFF; clear - CE ALO AL; lia
                                     | cbn; unfold P_PRIME_OFF; clear - CE ALO AL; lia]|].
    split. { eapply arena_chain_keep; [| exact CH]. intros b0 A0 cs Hb B1 B2 H.
             apply (TB b0); [apply in_or_app; right; apply in_or_app; left; exact Hb| exact B1| exact B2| exact H]. }
    split. { destruct SCR as (T1 & T2 & T3 & T4 & LA0' & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA' & SCC & J1 & J2 & J3).
             assert (IN1 : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA'; apply in_or_app; right; right; right; right; left; reflexivity).
             assert (IN2 : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA'; apply in_or_app; right; right; right; left; reflexivity).
             assert (IN3 : In (p3, A3, 32784) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA'; apply in_or_app; right; right; left; reflexivity).
             split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
             exists LA0', p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact ELA'|].
             split; [apply T; [exact SCC| left; cbn; unfold PDSL_STATICS; clear; lia]|].
             split; [apply (TB _ _ _ IN1); [cbn [blk_addr fst snd]; clear; lia| change (Z.of_nat (cells_size [CB 8192 j1])) with 8192; cbn [blk_addr blk_size fst snd]; clear; lia| exact J1]|].
             split; [apply (TB _ _ _ IN2); [cbn [blk_addr fst snd]; clear; lia| change (Z.of_nat (cells_size [CB 16384 j2])) with 16384; cbn [blk_addr blk_size fst snd]; clear; lia| exact J2]|].
             apply (TB _ _ _ IN3); [cbn [blk_addr fst snd]; clear; lia| change (Z.of_nat (cells_size [CB 32768 j3])) with 32768; cbn [blk_addr blk_size fst snd]; clear; lia| exact J3]. }
    split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
             constructor; [right; left; cbn [fst snd]; unfold RLIBC, RCTX, RSSP_GUARD, RGOT_SSP; clear; lia| constructor]. }
    split; [exact (LAW st m m' D (pws c) (ac_lb F) LA LBL LR EH ET EB EA HP IHW MU WM)|].
    split. { destruct ALLOCINJ as (AEa & AEb & AEc & rest & LRr & AEd). unfold allocinj_cells.
             assert (CS4096 : forall l, Z.of_nat (cells_size [CB 4096 l]) = 4096) by (intros; reflexivity).
             split; [apply T; [exact AEa| unfold PAEF_BLOCK; cbn; clear; lia]|].
             split; [apply T; [exact AEb| unfold PAEF_BLOCK; cbn; clear; lia]|].
             split; [apply T; [exact AEc| unfold PAEF_BLOCK; cbn; clear; lia]|].
             exists rest. split; [exact LRr|]. apply T; [exact AEd|]. rewrite CS4096. unfold PAEF_EXT. clear. lia. }
    split. { destruct SO as (flags & mode & tail & bufbytes & SF1 & SF2 & SF3 & SF4 & SF5 & SF6).
             exists flags, mode, tail, bufbytes. split; [apply T; [exact SF1| unfold file_cells; cbn; clear; lia]|].
             split; [exact SF2|]. split; [apply T; [exact SF3| cbn; clear; lia]| auto]. }
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (QI1 & QI2 & QI3 & QI4 & QI5).
    split. { eapply bytes_at_transport; [exact PAY| exact MU|]. rewrite to_bytes_length. cbn. unfold zlength in *.
             clear - IB1 IB2 IB3 QI1 QI3 QI4 QI5 AL. lia. }
    split. { eapply bytes_at_transport; [exact CFG| exact MU|]. rewrite to_bytes_length. cbn. unfold zlength in *.
             clear - IB1 IB2 IB3 QI1 QI3 QI4 QI5 AL. lia. }
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split; [apply T; [exact ERR| unfold RERRNO; cbn; clear; lia]|].
    split. { destruct UP as [UPa UPb]. split; [apply T; [exact UPa| unfold PGOT_STDOUT; cbn; clear; lia]| apply T; [exact UPb| unfold PSTDOUT_CONST; cbn; clear; lia]]. }
    split. { intros a Ha. pose proof (UR a Ha) as U. unfold wz in *. rewrite (MU (Z_to_bv 64 a)); [exact U|].
             unfold PRELRO_LO, PRELRO_HI in Ha. rewrite (unsigned_lit a) by (clear - Ha; lia). cbn. split; [| exact I]. clear - Ha. lia. }
    split; [exact MI'|].
    split; [eapply stk_transport_disjoint; [exact ST| exact MU| exact WM| cbn; clear - CE ALO AL; lia]|].
    eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
    constructor; [cbn [fst snd]; unfold RAUXV_CELL; clear - CE ALO AAB AL; lia| constructor].
  Qed.
End IhdrOkIH.
(* ---- END verbatim text of          's IhdrOkIH ---- *)

Section Arm18.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  (**      the free librep's laws (arm_machP field shapes); 11-15 l.348-358 (srep / trep frame and map laws) *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
      (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
      arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
      d_arena d' = d_arena d -> librep m d' ps LA LBL.
  (**      arm_machP.lr_statics (11-15: the old ihdr record's cells came from the concrete trep, LIBX -> lux_trep -> ihdr_rep,
      P_infhdrO.v l.1513-1517) *)
  Hypothesis LR_STATICS : forall m d ps LA LBL, librep m d ps LA LBL ->
      exists cs, cells_size cs = 88%nat /\ rw_cells psegs m PDSL_STATICS cs.
  (** 11-15 l.363-373 and the sites that replace its proved lemmas (R3) *)
  Hypothesis TW : towrite_stmt.
  Hypothesis want_inf_site_stmtO_r2 : want_inf_site_stmtO_r2_stmt librep hp.
  Hypothesis Z18 : zstepD 18%N = ZArmsGen.op_inf_header raw_malloc raw_free ps_so set_so_ps.
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis zinl_mallocO_r2 : zinl_mallocO_r2_stmt.
  Hypothesis zinl_grantO_r2 : forall R : mem -> DS -> list Z -> list block -> list block -> Prop, zinl_grantO_r2_stmt R hp.
  Hypothesis infhdr_siteO_r2 : infhdr_siteO_r2_stmt librep hp.
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.

  #[local] Abbreviation MINVC := (MemInvPc librep hp).
  #[local] Abbreviation PIN := (librepPin librep).

  (** the constant band rides across a [presP] whose window misses band A [SPF+80, SPF+264) and band B (the prime) *)
  Lemma band_presIH : forall F (W : Z -> Prop) m m', PCONSTS_any F m -> presP F W m m' -> pactx_ok F ->
    (forall a, ac_sp F + 80 <= a < ac_sp F + 264 -> ~ W a) -> (forall a, ac_sp F + 272 <= a < ac_sp F + 280 -> ~ W a) ->
    PCONSTS_any F m'.
  Proof.
    intros F W m m' (af & rp & PCA & PCB) PR AOK NWA NWB. pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC).
    pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P in *.
    exists af, rp. unfold PCONSTS. split.
    - eapply (rw_cells_presP_keepO F W m m'); [exact PCA| exact PR| unfold P_BAND_OFF; lia| rewrite const_cells_size; change (Z.of_nat 184) with 184; unfold P_BAND_OFF; lia|].
      rewrite const_cells_size. change (Z.of_nat 184) with 184. intros a Ha. apply NWA. unfold P_BAND_OFF in Ha. lia.
    - eapply (rw_cells_presP_keepO F W m m'); [exact PCB| exact PR| unfold P_PRIME_OFF; lia| cbn; unfold P_PRIME_OFF; lia|].
      intros a Ha. apply NWB. cbn in Ha. unfold P_PRIME_OFF in Ha. lia.
  Qed.

  (** a store inside one of the arena's blocks keeps [presP F W] for any W (A_keepO.presP_heap_write at any list place) *)
  Lemma presP_blkIH : forall F st (L : list block) (b : block) m m' (W : Z -> Prop) (q n : Z),
    pactx_ok F -> RHEAP st (ac_lb F ++ L) m -> In b L -> blk_addr b <= q -> q + n <= blk_addr b + blk_size b ->
    munch [(q, q + n)] m m' -> wmono psegs m m' -> presP F W m m'.
  Proof.
    intros F st L b m m' W q n AOK HP Hb B1 B2 MU WM a Ha HC.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH. unfold P_TR_FRAME, ARM_STACK_P in *.
    assert (INbL : In b (ac_lb F ++ L)) by (apply in_or_app; right; exact Hb).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INbL) as (Q1 & Q2 & Q3 & Q4 & Q5).
    split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia. cbn. split; [| exact I].
    unfold pclient, plib_w, GLOBALS_TOP, PRELRO_LO in HC.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - clear - H1 Q4 CE ALO B1 B2. lia.
    - destruct HC as (b' & Hb' & Hr').
      assert (NI : blk_id b' <> blk_id b).
      { intros E. pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND. rewrite map_app in ND.
        apply (nodup_app_both _ _ (blk_id b') ND); [apply in_map; exact Hb'| rewrite E; apply in_map; exact Hb]. }
      pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP ltac:(apply in_or_app; left; exact Hb') INbL NI) as DJ.
      clear - DJ Hr' B1 B2. lia.
    - clear - HC Q5 B1 B2 Q1 Q3. lia.
  Qed.

  (** an invariant at a representation that implies librep is the arm's own *)
  Lemma minvc_of_repIH : forall (P : mem -> DS -> list Z -> list block -> list block -> Prop) F d st m c,
    (forall m0 d0 ps LA LBL, P m0 d0 ps LA LBL -> librep m0 d0 ps LA LBL) -> MemInvPc P hp F d st m c -> MINVC F d st m c.
  Proof.
    intros P F d st m c PL (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & REST).
    exists LA, LBL, errv. split; [exact V|]. split; [exact REL|]. split; [exact WF|]. split; [exact BAND|].
    split; [exact CH|]. split; [exact SCR|]. split; [exact HP|]. split; [exact (PL _ _ _ _ _ LR)| exact REST].
  Qed.

  (** the site's D-state changes only the table and the slots *)
  Lemma mf_infhdr_dIH : forall k (d0 d : DS) g slot z ist hn, mf k d0 d -> mf 0 d (infhdr_d d g slot z ist hn).
  Proof.
    intros k d0 d g slot z ist hn F. pose proof (mf_pc _ _ _ F). pose proof (mf_fe _ _ _ F).
    unfold infhdr_d. destruct (infhdr_call d g ist) as [[ist' r] h']. cbv zeta.
    destruct d; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
  Qed.

  (** stores to stack ranges at/above SPF, each inside the window W, keep [presP F W] (11-15 presP_storesIH, unchanged) *)
  Lemma presP_storesIH : forall F st (L : list block) m m' (W : Z -> Prop) (Ws : list (Z * Z)),
    RHEAP st (ac_lb F ++ L) m -> pactx_ok F ->
    Forall (fun iv : Z * Z => ac_sp F <= fst iv /\ (forall a, fst iv <= a < snd iv -> W a)) Ws ->
    munch Ws m m' -> wmono psegs m m' -> presP F W m m'.
  Proof.
    intros F st L m m' W Ws HP AOK FW MU WM a Ha HC.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold ARM_STACK_P in ALO.
    split; [| intros X; apply WM; exact X].
    assert (OUT : forall l h, ac_sp F <= l -> (forall x, l <= x < h -> W x) -> ~ (l <= a < h)).
    { intros l h Hl HW Hin. unfold pclient, GLOBALS_TOP in HC. destruct HC as [[H1 H2]|[HC|[HC _]]].
      - exact (H2 (HW a Hin)).
      - destruct HC as (b & Hb & Hr).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact Hb)) as (Q1 & _ & _ & Q4 & _). lia.
      - lia. }
    apply MU. rewrite wa_unsigned by lia.
    clear MU WM. induction FW as [|[l h] Ws' [F1 F2] FW' IH]; cbn; [exact I|]. split; [apply OUT; assumption| exact IH].
  Qed.

  (** EVERY EXIT: at target_run+0x3acc (P_ACCT) with the r2 loop file and s11 = rcv: the accounting tail (Tr2/Sp/P_tails
      .tail_generic) from the closed relation at the last memory (Tr2/Sp/P_infO_lib.acct_from_tailK) *)
  Lemma ihdr_exit : forall F (d dn : DS) (m mn : mem) (stn : PState) (cn : vmc) (rcv : Z)
      (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x28 x29 x30 x31 : word) (FRn : bvmap 5 word) (fcn : bv 32),
    pactx_ok F -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d -> 0 <= rcv <= 2 ->
    MINVC F dn stn mn cn -> dinv dn -> arm_frame d dn -> pscratch F mn -> presP F (winArmP F) m mn -> frm0 fcn ->
    evt psegs (arm_postP librep hp F 18%N d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) (tt, account_fun (Z.of_N 18%N) rcv dn) stn)
      (MS (plregs (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) x1 (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7 x8 x9 x10 x11 x12 x13
               x14 x15 x16 x17 x18 (Z_to_bv 64 18) (Z_to_bv 64 rcv) x28 x29 x30 x31)
          FRn (Z_to_bv 64 P_ACCT) fcn None mn (seg_rom psegs)).
  Proof.
    intros until fcn. intros AOK NOK NLE NSK RCB MCn DIn AFn PSCRn PRAn FRMn.
    destruct (acct_from_tailK librep hp LR_FRAME LR_VM F 18%N d dn m mn stn cn rcv AOK NOK NLE NSK RCB MCn PSCRn PRAn DIn AFn)
      as (WFCn & Vn & MEMIn & SP0 & SPB & PRIME & TK).
    change (Z_to_bv 64 P_ACCT) with (Z_to_bv 64 P_TAIL_GENERIC).
    eapply (tail_generic _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) cn FRn fcn WFCn mn 18 rcv);
      [lia| exact RCB| exact Vn| exact PRIME| exact MEMIn|].
    exact (TK x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 18) (Z_to_bv 64 rcv) x28 x29 x30 x31 FRn fcn FRMn).
  Qed.

  (** the four inlined-zalloc sites (A18_zs) at this Section's laws and sites *)
  Let ZIH := zih_site librep hp LR_FRAME MALLOC zinl_mallocO_r2 zinl_grantO_r2.
  Let ZIE := zie_site librep hp LR_FRAME MALLOC zinl_mallocO_r2 zinl_grantO_r2.
  Let ZIN := zin_site librep hp LR_FRAME MALLOC zinl_mallocO_r2 zinl_grantO_r2.
  Let ZIC := zic_site librep hp LR_FRAME MALLOC zinl_mallocO_r2 zinl_grantO_r2.

  (** the arm's opened PINNED invariant at named lists (MemInvPc's body over LibRepPin_r2.librepPin; the three input-block
      bounds aside) (11-15 MIo l.444, over PEND) *)
  Definition MIo (LA0 : list block) (d0 : DS) (F : actxP) (d : DS) (st : PState) (m : mem) (c : vmc) (LA LBL : list block)
      (errv : word) : Prop :=
    VAT psegs m (ac_sp F + P_V_OFF) c /\ vm_rel hp (ac_pay F) (ac_cfg F) d c /\ vm_wf d /\ PCONSTS_any F m
    /\ arena_chain psegs m (mv_arena c) (d_arena d) LA /\ scratch_ok m d LA /\ RHEAP st (ac_lb F ++ LA ++ LBL) m
    /\ PIN LA0 d0 m d (pws c) LA LBL
    /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d /\ stdout_file m (ps_so st)
    /\ bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) /\ bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d))
    /\ rw_cells psegs m RERRNO [C4 errv] /\ stdout_ptr_cells m /\ prelro_cells0 m /\ mem_inv psegs m
    /\ stk psegs m (ac_lo F) (ac_sp F) /\ rauxv_ok m (ac_ab F).

  (** a grant's packaging (zinl_grantP over PIN) as the opened invariant at the grown state and list (11-15 MIo_grant l.454;
      the pinned relation grows by LibRepPin_r2.pin_arena) *)
  Lemma MIo_grant : forall LA0 d0 F (d : DS) st c LA LBL m n st' m' errv' p A,
    pactx_ok F -> PCONSTS_any F m ->
    zinl_grantP (PIN LA0 d0) hp F d st c LA LBL m (ac_sp F) n st' m' errv' p A ->
    MIo LA0 d0 F (zgrant d p (16 + n)) st' m' (zgrow_c c A (16 + n)) ((p, A, 16 + n) :: LA) LBL errv'.
  Proof.
    intros LA0 d0 F d st c LA LBL m n st' m' errv' p A AOK BAND G.
    destruct G as (ZC & BR & LOK & VG & RELG & WFG & CHG & SCRG & HPG & LRG & QCG).
    destruct ZC as (MI' & ST' & ERR' & AUX' & SOE & ALLOCINJ' & SO' & PAY' & CFG' & UP' & UR' & FRK & PRV & RP).
    assert (BAND' : PCONSTS_any F m').
    { eapply (band_presIH F (winVP F) m m'); [exact BAND| exact PRV| exact AOK| |];
        intros a Ha X; unfold winVP, P_V_OFF in X; lia. }
    split; [exact VG|]. split; [exact RELG|]. split; [exact WFG|]. split; [exact BAND'|]. split; [exact CHG|]. split; [exact SCRG|].
    split; [exact HPG|].
    split. { eapply (pin_arena librep LA0 d0 m' (zgrant d p (16 + n)) (pws c) LA LBL d p A (16 + n)); [reflexivity| reflexivity| reflexivity| reflexivity|].
             exact LRG. }
    split; [exact ALLOCINJ'|]. split; [exact SO'|]. split; [exact PAY'|]. split; [exact CFG'|].
    split; [exact ERR'|]. split; [exact UP'|]. split; [exact UR'|]. split; [exact MI'|]. split; [exact ST'| exact AUX'].
  Qed.

  (** the opened pinned invariant moved across the op spill at SPF+264 alone (the comment buffer's NO way, r2), proved apart
      so that its arithmetic runs in a small context (   ) *)
  Lemma MIo_spill264 : forall LA0 d0 F (d : DS) st m m' c LA LBL errv,
    pactx_ok F -> MIo LA0 d0 F d st m c LA LBL errv ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F ->
    ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    munch [(ac_sp F + 264, ac_sp F + 272)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
    exists errv', MIo LA0 d0 F d st m' c LA LBL errv'.
  Proof.
    intros LA0 d0 F d st m m' c LA LBL errv AOK MIO IB1 IB2 IB3 MU WM MI'.
    pose proof MIO as (V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P in *.
    assert (V' : VAT psegs m' (ac_sp F + P_V_OFF) c).
    { unfold VAT, P_V_OFF in *. eapply rw_cells_transport; [exact V| exact MU| exact WM| rewrite vcells_size; cbn; lia]. }
    assert (ST' : stk psegs m' (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU| exact WM| cbn; lia]).
    assert (BAND' : PCONSTS_any F m')
      by (eapply pconsts_transport; [exact BAND| exact MU| exact WM| unfold P_BAND_OFF; cbn; lia| unfold P_PRIME_OFF; cbn; lia]).
    assert (MC' : MemInvPc (PINL librep LA0 d0 LA LBL) hp F d st m' c).
    { eapply (minvc_reframe (PINL librep LA0 d0 LA LBL) hp (pinl_frame librep LR_FRAME LA0 d0 LA LBL) (pinl_vm librep LA0 d0 LA LBL)
                F d d st m m' [(ac_sp F + 264, ac_sp F + 272)] c c LA LBL errv);
        try first [exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| (split; [reflexivity| split; [reflexivity| exact LR]])
                  | exact ALLOCINJ| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                  | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact BAND'| exact MU| exact WM| exact MI'
                  | exact ST'| exact V'| reflexivity].
      all: try (eapply arena_chain_blocks_of; exact CH).
      all: try (unfold wbelow, P_LOCALS_OFF; repeat constructor; cbn; lia).
      all: unfold zlength in *; lia. }
    destruct MC' as (LAx & LBLx & errvx & Vx & RELx & WFx & BANDx & CHx & SCRx & HPx & (ELAx & ELBLx & LRx) & AEFx & SOx & PAYx & CFGx
                     & IB1x & IB2x & IB3x & ERRx & UPx & URx & MEMIx & STx & AUXx).
    subst LAx LBLx. exists errvx.
    split; [exact Vx|]. split; [exact RELx|]. split; [exact WFx|]. split; [exact BANDx|]. split; [exact CHx|]. split; [exact SCRx|].
    split; [exact HPx|]. split; [exact LRx|]. split; [exact AEFx|]. split; [exact SOx|]. split; [exact PAYx|]. split; [exact CFGx|].
    split; [exact ERRx|]. split; [exact UPx|]. split; [exact URx|]. split; [exact MEMIx|]. split; [exact STx| exact AUXx].
  Qed.

  (** the model's table steps of the tail, each one pure (11-15 P_infhdrO.v l.87-115,    ) *)
  Lemma implMD_hd_newIH : forall {B} (h : gz_header) (k : Z -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
    implM psegs (k (zt_next_hid (d_t d)) (sd_t d (snd (zt_new_head (d_t d) h)))) st Q ms ->
    implM psegs (bindD (ZArmsGen.hd_new h) k d) st Q ms.
  Proof.
    intros B h k d st Q ms H. unfold ZArmsGen.hd_new.
    eapply implMD_bind with (Q1 := fun r s' ms' => r = (zt_next_hid (d_t d), sd_t d (snd (zt_new_head (d_t d) h))) /\ s' = st /\ ms' = ms).
    - unfold DslPrimD.tget. apply implMD_pure_bind. cbn [fst snd]. unfold zt_new_head. cbn beta iota zeta.
      unfold DslPrimD.tput. apply implMD_modify_bind. apply implMD_ret. apply evt_done. split; [reflexivity| split; reflexivity].
    - intros a d' s' ms' (E & -> & ->). injection E as -> ->. exact H.
  Qed.
  Lemma implMD_ib_putIH : forall {B} (id : Z) (b : ibufs) (k : unit -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
    implM psegs (k tt (sd_t d (zt_set_ibufs (d_t d) (ib_update (zt_ibufs (d_t d)) id b)))) st Q ms ->
    implM psegs (bindD (ZArmsGen.ib_put id b) k d) st Q ms.
  Proof.
    intros B id b k d st Q ms H. unfold ZArmsGen.ib_put.
    eapply implMD_bind with (Q1 := fun r s' ms' => r = (tt, sd_t d (zt_set_ibufs (d_t d) (ib_update (zt_ibufs (d_t d)) id b))) /\ s' = st /\ ms' = ms).
    - unfold DslPrimD.tget. apply implMD_pure_bind. cbn [fst snd]. unfold DslPrimD.tput. apply implMD_modify. apply evt_done. auto.
    - intros [] d' s' ms' (E & -> & ->). injection E as ->. exact H.
  Qed.
  Lemma implMD_hd_putIH : forall {B} (id : Z) (h : gz_header) (k : unit -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
    implM psegs (k tt (sd_t d (zt_set_heads (d_t d) (hd_update (zt_heads (d_t d)) id h)))) st Q ms ->
    implM psegs (bindD (ZArmsGen.hd_put id h) k d) st Q ms.
  Proof.
    intros B id h k d st Q ms H. unfold ZArmsGen.hd_put.
    eapply implMD_bind with (Q1 := fun r s' ms' => r = (tt, sd_t d (zt_set_heads (d_t d) (hd_update (zt_heads (d_t d)) id h))) /\ s' = st /\ ms' = ms).
    - unfold DslPrimD.tget. apply implMD_pure_bind. cbn [fst snd]. unfold DslPrimD.tput. apply implMD_modify. apply evt_done. auto.
    - intros [] d' s' ms' (E & -> & ->). injection E as ->. exact H.
  Qed.

  (** 11-15 P_infpushO.v l.644-650 (dinv_sd_t20, mf_sd_t20) and ArmGrowP's hstore_dinv / hstore_mf0 (as           restates
      them, P_A22_proof.v l.417-431), proved here by     *)
  Lemma dinv_sd_t20 : forall (d : DS) t, dinv d -> dinv (sd_t d t).
  Proof. intros d t [W L A H00 HBY HID]. destruct W; constructor; [constructor| | | | |]; cbn; assumption. Qed.
  Lemma mf_sd_t20 : forall k (d0 d : DS) t, mf k d0 d -> mf 0 d (sd_t d t).
  Proof.
    intros k d0 d t F. pose proof (mf_pc _ _ _ F). pose proof (mf_fe _ _ _ F).
    destruct d; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
  Qed.
  Lemma hstore_dinv : forall (d : DS) i kind (o' : DslZlib.zobj) n',
    dinv d -> lib_payload (Some o') = true -> 1 <= kind <= 64 -> 0 <= n' < 2^64 ->
    dinv (sd_h d (set_nthN i (d_h d) {| h_kind := kind; h_p := Some o'; h_n := n' |})).
  Proof.
    intros d i kind o' n' D Hl Hk Hn'. pose proof (vw_h_len _ (di_wf _ D)) as Hlen.
    apply dinv_set_h; [exact D| rewrite length_set_nthN; exact Hlen| | |].
    - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (vw_h _ (di_wf _ D))| cbn; lia].
    - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_h0 _ D)| cbn; intros; lia].
    - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_bytes _ D)| intros bs [E|E]; injection E as E2; subst o'; discriminate Hl].
  Qed.
  Lemma hstore_mf0 : forall k (d0 d : DS) hs, mf k d0 d -> mf 0 d (sd_h d hs).
  Proof.
    intros k d0 d hs F. pose proof (mf_pc _ _ _ F). pose proof (mf_fe _ _ _ F).
    destruct d; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
  Qed.

  (** 11-15 P_infhdrO.v l.319-336 (nodup_ids_midIH, head_ne_IH), proved here by     *)
  Lemma nodup_ids_midIH : forall st LB P Q LBL m x y, RHEAP st (LB ++ (P ++ Q) ++ LBL) m -> In x P -> In y (Q ++ LBL) ->
    blk_id x <> blk_id y.
  Proof.
    intros st LB P Q LBL m x y HP Hx Hy E.
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
    rewrite <- app_assoc in ND. rewrite !map_app in ND. apply NoDup_app_remove_l in ND.
    apply (nodup_app_both _ _ (blk_id x) ND); [apply in_map; exact Hx| rewrite <- map_app, E; apply in_map; exact Hy].
  Qed.

  Lemma head_ne_IH : forall st LB LA LBL m x y, RHEAP st (LB ++ (x :: LA) ++ LBL) m -> In y LA -> x <> y.
  Proof.
    intros st LB LA LBL m x y HP Hy E. subst y.
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
    rewrite map_app in ND. apply NoDup_app_remove_l in ND. cbn [app map] in ND. apply NoDup_cons_iff in ND. destruct ND as [NI _].
    apply NI. rewrite map_app. apply in_or_app. left. apply in_map. exact Hy.
  Qed.

  (** the arena chain reads only the 16-byte header of each block *)
  Lemma arena_chain_hdr_keep : forall m m' head ar LA,
    (forall b cs, In b LA -> 16 <= blk_size b -> Z.of_nat (cells_size cs) = 16 -> rw_cells psegs m (blk_addr b) cs ->
       rw_cells psegs m' (blk_addr b) cs) ->
    arena_chain psegs m head ar LA -> arena_chain psegs m' head ar LA.
  Proof.
    intros m m' head ar. revert head. induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA] K CH; cbn in CH |- *; try exact CH.
    destruct CH as (E1 & E2 & E3 & AP & TR & next & RC & CH'). subst.
    repeat (split; [first [reflexivity| assumption]|]). exists next. split.
    - apply (K (b, A, t)); [left; reflexivity| cbn; lia| reflexivity| exact RC].
    - apply IH; [| exact CH']. intros b0 cs Hb0. apply K. right. exact Hb0.
  Qed.

  (** the opened pinned invariant across the header's field stores (A18_tl.oih_s11: inside the payload of the header block
      [hb], one of the arm's own grants [pre]) (11-15: inside the close, P_infhdrO.v l.1050-1080 and l.1406-1452) *)
  Lemma MIo_hdrstore : forall LA0 d0 F (d : DS) st m m' c pre LBL errv (hb : block),
    pactx_ok F -> MIo LA0 d0 F d st m c (pre ++ LA0) LBL errv -> In hb pre -> blk_size hb = 96 ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F ->
    ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    munch [(blk_addr hb + 16, blk_addr hb + 96)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
    MIo LA0 d0 F d st m' c (pre ++ LA0) LBL errv.
  Proof.
    intros LA0 d0 F d st m m' c pre LBL errv hb AOK MIO HB HBS IB1 IB2 IB3 MU WM MI'.
    pose proof MIO as (V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    assert (HBL : In hb (ac_lb F ++ (pre ++ LA0) ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply in_or_app; left; exact HB).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HBL) as (R1 & R2 & R3 & R4 & R5). rewrite HBS in R3, R4, R5.
    assert (T : forall A0 cs, rw_cells psegs m A0 cs ->
                  A0 + Z.of_nat (cells_size cs) <= blk_addr hb + 16 \/ blk_addr hb + 96 <= A0 -> rw_cells psegs m' A0 cs).
    { intros A0 cs H D. eapply rw_cells_transport; [exact H| exact MU| exact WM|]. cbn. clear - D. lia. }
    assert (TB : forall b A0 cs, In b (ac_lb F ++ (pre ++ LA0) ++ LBL) -> b <> hb -> blk_addr b <= A0 ->
                   A0 + Z.of_nat (cells_size cs) <= blk_addr b + blk_size b -> rw_cells psegs m A0 cs -> rw_cells psegs m' A0 cs).
    { intros b A0 cs Hb NE B1 B2 H.
      assert (NI : blk_id b <> blk_id hb).
      { intros E. apply NE. exact (nodup_map_inj blk_id _ b _ (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) Hb HBL E). }
      pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP Hb HBL NI) as DJ. rewrite HBS in DJ.
      apply T; [exact H| clear - B1 B2 DJ; lia]. }
    assert (NOTP : forall b, In b (LA0 ++ LBL) -> b <> hb).
    { intros b Hb E. subst b. apply (nodup_ids_midIH st (ac_lb F) pre LA0 LBL m hb hb); [exact HP| exact HB| exact Hb| reflexivity]. }
    split; [unfold VAT in *; apply T; [exact V| right; unfold P_V_OFF; clear - CE ALO AL R4; lia]|].
    split; [exact REL|]. split; [exact WF|].
    split. { destruct BAND as (af & rp & PCA & PCB). exists af, rp. unfold PCONSTS in *.
             split; [apply T; [exact PCA| right; unfold P_BAND_OFF; clear - CE ALO AL R4; lia]|].
             apply T; [exact PCB| right; unfold P_PRIME_OFF; clear - CE ALO AL R4; lia]. }
    split. { eapply arena_chain_hdr_keep; [| exact CH]. intros b0 cs Hb0 B16 SZ H.
             assert (Hb0L : In b0 (ac_lb F ++ (pre ++ LA0) ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb0).
             destruct (Z.eq_dec (blk_addr b0) (blk_addr hb)) as [EA|NA].
             - apply T; [exact H| left; rewrite EA, SZ; clear; lia].
             - apply (TB b0); [exact Hb0L| intros E; apply NA; rewrite E; reflexivity| clear; lia| rewrite SZ; clear - B16; lia| exact H]. }
    split. { destruct SCR as (Q1 & Q2 & Q3 & Q4 & LA0' & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA' & SCC & J1 & J2 & J3).
             assert (IN1 : In (p1, A1, 8208) (ac_lb F ++ (pre ++ LA0) ++ LBL))
               by (apply in_or_app; right; apply in_or_app; left; rewrite ELA'; apply in_or_app; right; right; right; right; left; reflexivity).
             assert (IN2 : In (p2, A2, 16400) (ac_lb F ++ (pre ++ LA0) ++ LBL))
               by (apply in_or_app; right; apply in_or_app; left; rewrite ELA'; apply in_or_app; right; right; right; left; reflexivity).
             assert (IN3 : In (p3, A3, 32784) (ac_lb F ++ (pre ++ LA0) ++ LBL))
               by (apply in_or_app; right; apply in_or_app; left; rewrite ELA'; apply in_or_app; right; right; left; reflexivity).
             split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
             exists LA0', p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact ELA'|].
             split; [apply T; [exact SCC| unfold PDSL_STATICS; cbn; clear - R5; lia]|].
             split; [apply (TB _ _ _ IN1); [intros E; rewrite <- E in HBS; cbn in HBS; lia| cbn [blk_addr fst snd]; clear; lia
                                              | change (Z.of_nat (cells_size [CB 8192 j1])) with 8192; cbn [blk_addr blk_size fst snd]; clear; lia| exact J1]|].
             split; [apply (TB _ _ _ IN2); [intros E; rewrite <- E in HBS; cbn in HBS; lia| cbn [blk_addr fst snd]; clear; lia
                                              | change (Z.of_nat (cells_size [CB 16384 j2])) with 16384; cbn [blk_addr blk_size fst snd]; clear; lia| exact J2]|].
             apply (TB _ _ _ IN3); [intros E; rewrite <- E in HBS; cbn in HBS; lia| cbn [blk_addr fst snd]; clear; lia
                                   | change (Z.of_nat (cells_size [CB 32768 j3])) with 32768; cbn [blk_addr blk_size fst snd]; clear; lia| exact J3]. }
    split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
             constructor; [right; right; exists hb; split; [exact HBL| rewrite HBS; cbn [fst snd]; clear; lia]| constructor]. }
    (* every library block (LBL, the pre-grant arena LA0) lies apart from the header's payload *)
    assert (HAPART : forall b a, In b (LA0 ++ LBL) -> blk_addr b <= a < blk_addr b + blk_size b ->
                       ~ (blk_addr hb + 16 <= a < blk_addr hb + 96)).
    { intros b a Hb Ra Rh.
      assert (HbL : In b (ac_lb F ++ (pre ++ LA0) ++ LBL)).
      { apply in_or_app; right. rewrite <- app_assoc. apply in_or_app; right. exact Hb. }
      assert (NI : blk_id b <> blk_id hb).
      { intros E. apply (nodup_ids_midIH st (ac_lb F) pre LA0 LBL m hb b); [exact HP| exact HB| exact Hb| symmetry; exact E]. }
      pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP HbL HBL NI) as DJ. rewrite HBS in DJ.
      clear - DJ Ra Rh. lia. }
    split. { destruct LR as (pre' & ELA & EAR & EH & ET & EB & LRb).
             exists pre'. split; [exact ELA|]. split; [exact EAR|]. split; [exact EH|]. split; [exact ET|]. split; [exact EB|].
             assert (AB0 : arena_blocks_of d0 LA0).
             { eapply arena_blocks_pin; [| exact EAR]. rewrite <- ELA. eapply arena_chain_blocks_of. exact CH. }
             eapply LR_FRAME; [exact LRb| | exact AB0].
             intros a Ha. destruct Ha as [(b & Hb & Rb)|[(b & Hb & Rb)|Hw]].
             - assert (HbL : In b (ac_lb F ++ (pre ++ LA0) ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact Hb).
               pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (S1 & _ & _ & S4 & _).
               apply MU. rewrite wa_unsigned by (clear - Rb S1 S4 AH; lia). cbn. split; [| exact I].
               apply (HAPART b a); [apply in_or_app; right; exact Hb| exact Rb].
             - assert (HbA : In b LA0) by (apply In_lib_arena; exact Hb).
               assert (HbL : In b (ac_lb F ++ (pre ++ LA0) ++ LBL))
                 by (apply in_or_app; right; apply in_or_app; left; apply in_or_app; right; exact HbA).
               pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (S1 & _ & _ & S4 & _).
               apply MU. rewrite wa_unsigned by (clear - Rb S1 S4 AH; lia). cbn. split; [| exact I].
               apply (HAPART b a); [apply in_or_app; left; exact HbA| exact Rb].
             - apply MU. unfold PLIB_W_LO, PLIB_W_HI in Hw. rewrite wa_unsigned by (clear - Hw; lia). cbn. split; [| exact I].
               clear - Hw R5. lia. }
    split. { destruct ALLOCINJ as (AEa & AEb & AEc & rest & LRr & AEd). unfold allocinj_cells.
             split; [apply T; [exact AEa| unfold PAEF_BLOCK; cbn; clear - R5; lia]|].
             split; [apply T; [exact AEb| unfold PAEF_BLOCK; cbn; clear - R5; lia]|].
             split; [apply T; [exact AEc| unfold PAEF_BLOCK; cbn; clear - R5; lia]|].
             exists rest. split; [exact LRr| apply T; [exact AEd| unfold PAEF_EXT; cbn [cells_size csize]; change (Z.of_nat 4096) with 4096; clear - R5; lia]]. }
    split. { destruct SO as (flags & mode & tail & bufbytes & SF1 & SF2 & SF3 & SF4 & SF5 & SF6).
             exists flags, mode, tail, bufbytes. split; [apply T; [exact SF1| unfold file_cells; cbn; clear - R5; lia]|].
             split; [exact SF2|]. split; [apply T; [exact SF3| cbn; clear - R5; lia]| auto]. }
    assert (NOTB : blk_id (ac_buf F) <> blk_id hb).
    { intros E. pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND. rewrite map_app in ND.
      apply (nodup_app_both _ _ (blk_id hb) ND); [rewrite <- E; apply in_map; exact INB| apply in_map; apply in_or_app; left; apply in_or_app; left; exact HB]. }
    assert (INBL : In (ac_buf F) (ac_lb F ++ (pre ++ LA0) ++ LBL)) by (apply in_or_app; left; exact INB).
    pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP INBL HBL NOTB) as DJB. rewrite HBS in DJB.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INBL) as (QI1 & QI2 & QI3 & QI4 & QI5).
    split. { eapply bytes_at_transport; [exact PAY| exact MU|]. rewrite to_bytes_length. cbn. unfold zlength in *.
             clear - IB1 IB2 IB3 DJB QI1 QI3 QI4 QI5. lia. }
    split. { eapply bytes_at_transport; [exact CFG| exact MU|]. rewrite to_bytes_length. cbn. unfold zlength in *.
             clear - IB1 IB2 IB3 DJB QI1 QI3 QI4 QI5. lia. }
    split; [apply T; [exact ERR| unfold RERRNO; cbn; clear - R5; lia]|].
    split. { destruct UP as [UPa UPb]. split; [apply T; [exact UPa| unfold PGOT_STDOUT; cbn; clear - R5; lia]| apply T; [exact UPb| unfold PSTDOUT_CONST; cbn; clear - R5; lia]]. }
    split. { intros a Ha. pose proof (UR a Ha) as U. unfold wz in *. rewrite (MU (Z_to_bv 64 a)); [exact U|].
             unfold PRELRO_LO, PRELRO_HI in Ha. rewrite (unsigned_lit a) by (clear - Ha; lia). cbn. split; [| exact I]. clear - Ha R5. lia. }
    split; [exact MI'|].
    split; [eapply stk_transport_disjoint; [exact ST| exact MU| exact WM| cbn; clear - CE ALO AL R4; lia]|].
    eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
    constructor; [cbn [fst snd]; split; [clear - CE ALO AAB AL R4; lia| unfold RAUXV_CELL; clear - R5; lia]| constructor].
  Qed.

  (** ====      split: OP_INF_HEADER after inflateGetHeader returns (target_run+0x3924): the note, the ihdr record when
      rc = Z_OK, the way out to target_run+0x3acc. Stated over the facts at the call's return memory m11 only. ==== *)
  Definition ihdr_tail_act (hnv emx nmx cmx rcv hid : Z) : MD PState bptr DslZlib.zt DslZlib.zobj Z :=
    DslZlibD.znote ps_so set_so_ps (hdr_lineIH (WB_OF hnv) emx nmx cmx rcv) ;;;
    (if rcv =? Z_OK then (t <- DslPrimD.tget ;; DslPrimD.tput (zt_set_ihdr t hid) ;;; ret DSL_OK) else ret DSL_LIBERR).

  Lemma ihdr_tailIH : forall (F : actxP) (d : DS) (m : mem) (D11 : DS) (st9 : PState) (c9 : vmc) (m11 : mem)
      (Pq : mem -> DS -> list Z -> list block -> list block -> Prop) (hh : gz_header)
      (hid hnv emx nmx cmx rcv pe pn pc Ahd : Z)
      (w64' w72' x8 x24 x27 u0 u1 u2 u11 u12 u13 u14 u15 u16 u17 u28 u29 u30 u31 : word) (FR2 : bvmap 5 word) (fc11 : bv 32)
      (ACT : MD PState bptr DslZlib.zt DslZlib.zobj Z) (QQ : Z * DS -> PState -> machine_state -> Prop),
    (* the caller's action and continuation, as equations (its goal is matched syntactically; the kernel checks eq_refl) *)
    ACT = ihdr_tail_act hnv emx nmx cmx rcv hid ->
    QQ = (fun (r : Z * DS) (st' : PState) (ms'' : machine_state) =>
            implM psegs (accountD (Z.of_N 18) (fst r) (snd r)) st'
              (arm_postP librep hp F 18%N d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms'') ->
    pactx_ok F -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    (forall mn (wa1 wa2 wa3 wa4 : word), presP F (W18 F) m mn ->
       rw_cells psegs mn (ac_sp F + 64) [C8 wa1; C8 wa2] -> rw_cells psegs mn (ac_sp F + 264) [C8 wa3] ->
       rw_cells psegs mn (ac_sp F + 280) [C8 wa4] -> pscratch F mn) ->
    presP F (W18 F) m m11 ->
    rw_cells psegs m11 (ac_sp F + 280) [C8 (Z_to_bv 64 hnv)] ->
    rw_cells psegs m11 (ac_sp F + 264) [C8 (Z_to_bv 64 (Z.of_N 18))] ->
    rw_cells psegs m11 (ac_sp F + 64) [C8 w64'; C8 w72'] ->
    MemInvPc Pq hp F D11 st9 m11 c9 -> LR_FRAME_law Pq -> LR_VM_law Pq ->
    (forall m0 d0 ps LA LBL, Pq m0 d0 ps LA LBL -> librep m0 d0 ps LA LBL) ->
    infhdr_ihdr_law librep Pq D11 hid (Ahd + 16) pe pn pc hh ->
    gzh_extra_max hh = emx -> gzh_name_max hh = nmx -> gzh_comm_max hh = cmx ->
    mf 1 d D11 -> dinv D11 -> d_out_bytes D11 + 239 < 2^63 ->
    -2^31 <= rcv < 2^31 -> frm0 fc11 ->
    0 <= emx < 2^32 -> 0 <= nmx < 2^32 -> 0 <= cmx < 2^32 ->
    0 <= Ahd + 16 < 2^64 -> 0 <= pe < 2^64 -> 0 <= pn < 2^64 -> 0 <= pc < 2^64 ->
    evt psegs (fun ms' => implM psegs (ACT D11) st9 QQ ms')
      (MS (mkR (Z_to_bv 64 P_IH_RET_GH) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) u0 u1 u2 x8 (Z_to_bv 64 pe) (Z_to_bv 64 rcv)
               u11 u12 u13 u14 u15 u16 u17 (Z_to_bv 64 (Ahd + 16)) (Z_to_bv 64 emx) (Z_to_bv 64 nmx) (Z_to_bv 64 cmx) (Z_to_bv 64 pc)
               (Z_to_bv 64 (ac_sp F + P_VH_END)) x24 (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 pn) x27 u28 u29 u30 u31)
          FR2 (Z_to_bv 64 P_IH_RET_GH) fc11 None m11 (seg_rom psegs)).
  Proof.
    intros F d m D11 st9 c9 m11 Pq hh hid hnv emx nmx cmx rcv pe pn pc Ahd w64' w72' x8 x24 x27 u0 u1 u2 u11 u12 u13 u14 u15 u16 u17
           u28 u29 u30 u31 FR2 fc11 ACT QQ EACT EQQ AOK NOK NLE NSK PSCRof PR011 HN11 S26411 S6411 MC11 LRF LRV PLR IHL EHE EHN EHC
           MF011 DI11 OB11 RCR FRM11 EXR NXR CXR HBR PER7 PNR PCR.
    subst ACT QQ.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *. unfold ihdr_tail_act.
    (* ==== target_run+0x3924: the header line (oih_s12, then note_siteG_r2 at P, sp = SPF, frame []) ==== *)
    eapply (oih_s12 _ (ac_sp F) hnv emx nmx cmx (Z_to_bv 64 rcv) m11 FR2 fc11);
      [clear - CE AL ALO; lia| clear - ALO AAB AB47; lia| clear - EXR; lia| clear - NXR; lia| clear - CXR; lia| exact HN11|].
    apply evt_done.
    assert (WBR : -2^31 <= WB_OF hnv < 2^31).
    { unfold WB_OF, WB_BIAS. change 255 with (Z.ones 8). rewrite Z.land_ones by (clear; lia).
      pose proof (Z.mod_pos_bound hnv (2^8) ltac:(clear; lia)) as MB. clear - MB. lia. }
    eapply implMD_bind.
    { eapply (note_siteG_r2 Pq hp LRF LRV TW F (ac_sp F) D11 st9 m11 c9 ZF_inf_header_wb _
                [PA_i (WB_OF hnv); PA_u emx; PA_u nmx; PA_u cmx; PA_i rcv] P_IH_FMT [] []);
        [ (* AOK *) exact AOK
        | (* MI *) exact MC11
        | (* FRM *) apply rw_cells_nil17; clear - ALO CE AL AAB AB47; lia
        | (* FSZ *) cbn; clear; lia
        | (* SP16 *) exact A16
        | (* SPLO *) unfold P_vnote.P_VNOTE_DEPTH; clear - ALO; lia
        | (* STWB *) cbn [u64s map app]; apply bytes_at_nil; clear -ALO CE AL AAB AB47; lia
        | (* FS *) vm_compute; reflexivity
        | (* AS *) cbn [Pf_iface.args_static Pf_iface.arg_static app]; split; [liIH WBR|]; split; [luIH EXR|]; split; [luIH NXR|];
                   split; [luIH CXR|]; split; [liIH RCR| exact I]
        | (* REN *) unfold hdr_lineIH, nl; apply zline_inf_headerIH; [exact WBR| exact EXR| exact NXR| exact CXR| exact RCR]
        | (* FPC *) vm_compute; reflexivity
        | (* LLR *) apply hdr_lineIH_len
        | (* BY *) apply hdr_lineIH_bytes
        | (* STWL *) unfold zlength; cbn [length Z.of_nat]; clear - ALO; lia
        | (* OBR *) exact OB11
        | (* FRM0 *) exact FRM11 ]. }
    cbv beta. intros [] d12 st12 ms12 PO12.
    destruct PO12 as (o08 & o18 & o28 & q08 & q18 & q28 & q38 & q48 & q58 & q68 & q78 & o38 & o48 & o58 & o68 & FR12 & fc12 & m12
                      & -> & FRM12 & Ed12 & MC12 & FRc12 & PRN12 & MU12 & WM12).
    cbn [snd] in Ed12. subst d12. cbn [snd] in MC12.
    set (l12 := hdr_lineIH (WB_OF hnv) emx nmx cmx rcv) in *.
    assert (LL12 : 1 <= zlength l12 <= 239) by (subst l12; apply hdr_lineIH_len).
    assert (PC11 : d_pc D11 <= d_fe D11) by (pose proof (mf_pc _ _ _ MF011) as Q1; pose proof (mf_fe _ _ _ MF011) as Q2; clear - Q1 Q2; lia).
    assert (MF012 : mf 2 d (vnote_d true l12 D11)).
    { replace 2 with (1 + 1) by reflexivity. eapply mf_trans; [exact MF011| apply vnote_d_mf; [clear - LL12; lia| exact PC11]| clear; lia| clear; lia]. }
    assert (DI12 : dinv (vnote_d true l12 D11)) by (apply vnote_d_dinv; [clear - LL12; lia| exact OB11| exact DI11]).
    destruct (vnote_d_same true l12 D11) as (VA12 & VH12 & VT12 & VB12 & _).
    set (d12 := vnote_d true l12 D11) in *.
    (* ---- the frame words across the note (its footprint: below SPF, V's output cells, the stdout FILE and buffer) ---- *)
    assert (T1112 : forall A0 cs, rw_cells psegs m11 A0 cs -> ac_sp F <= A0 -> A0 + Z.of_nat (cells_size cs) <= ac_sp F + 520 ->
                    rw_cells psegs m12 A0 cs).
    { intros A0 cs H HA0 HB0. eapply rw_cells_transport; [exact H| exact MU12| exact WM12|].
      unfold noteW_G_r2, P_V_OFF. cbn. clear - HA0 HB0 ALO CE AL. lia. }
    assert (HN12 : rw_cells psegs m12 (ac_sp F + 280) [C8 (Z_to_bv 64 hnv)]) by (apply T1112; [exact HN11| lia| cbn; lia]).
    assert (S26412 : rw_cells psegs m12 (ac_sp F + 264) [C8 (Z_to_bv 64 (Z.of_N 18))]) by (apply T1112; [exact S26411| lia| cbn; lia]).
    assert (S6412 : rw_cells psegs m12 (ac_sp F + 64) [C8 w64'; C8 w72']) by (apply T1112; [exact S6411| lia| cbn; lia]).
    assert (PR012 : presP F (W18 F) m m12) by (eapply presP_trans; [exact PR011| eapply presP_weakenO; [| exact PRN12]; intros a X; left; exact X]).
    rewrite (ret_pc_even P_IH_RET_NOTE) by (unfold P_IH_RET_NOTE; cbn; clear; lia).
    (* ==== target_run+0x3950: the ihdr record when rc = Z_OK, then target_run+0x3acc (oih_s13) ==== *)
    pose proof MC12 as (LA12 & LBL12 & errv12 & V12 & REL12 & WF12 & BAND12 & CH12 & SCR12 & HP12 & LR12 & AEF12 & SO12 & PAY12 & CFG12
                        & IB112 & IB212 & IB312 & ERR12 & UP12 & UR12 & MEMI12 & ST12 & AUX12).
    pose proof BAND12 as (af12 & rp12 & PC12').
    destruct (band_cellsIH _ _ _ _ _ PC12') as (BCL12 & BCF12 & BST12). rewrite PKC in BCF12.
    destruct (LR_STATICS _ _ _ _ _ (PLR _ _ _ _ _ LR12)) as (cs12 & CS12 & STC12).
    destruct (ihdr_cells_of_staticsIH _ _ CS12 STC12) as (w40 & w48 & w56 & w64x & w72x & w76 & w80 & w84 & IHC12).
    rewrite <- IH_REC_statics in IHC12.
    assert (AF12 : arm_frame d d12) by (eapply (mf_arm_frame 2); [exact MF012| unfold ARM_OUT_MAX, ARM_NOTES_MAX; clear; lia]).
    destruct (Z.eqb_spec rcv Z_OK) as [RZ|RNZ]; cbv beta iota.
    2:{ (* ======== not Z_OK: DSL_LIBERR, nothing filed; target_run+0x3acc with s11 = 1 ======== *)
      apply implM_prefix'.
      eapply (oih_s13 _ (ac_sp F) (Ahd + 16) pe pn pc emx nmx cmx (pk_cfg_len (ac_k F)) (ac_cfg F) (Z_to_bv 64 rcv) (Z_to_bv 64 (Z.of_N 18))
                w40 w48 w56 w64x w72x w76 w80 w84 m12 FR12 fc12);
        [ clear - CE AL ALO; lia | clear - ALO AAB AB47; lia | exact HBR | exact PER7 | exact PNR | exact PCR
        | clear - EXR; lia | clear - NXR; lia | clear - CXR; lia | exact MEMI12 | exact BCL12 | exact BCF12 | exact BST12 | exact S26412
        | exact IHC12 | | ].
      - intros _. apply evt_done. apply implMD_ret. apply evt_done. cbn [fst snd].
        rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
        change (Z_to_bv 64 (Z.of_N 18)) with (Z_to_bv 64 18).
        eapply (ihdr_exit F d d12 m m12 st12 _ DSL_LIBERR);
          [ exact AOK| exact NOK| exact NLE| exact NSK| unfold DSL_LIBERR; clear; lia| exact (minvc_of_repIH Pq F _ _ _ _ PLR MC12)
          | exact DI12| exact AF12
          | exact (PSCRof m12 _ _ _ _ PR012 S6412 S26412 HN12)| eapply presP_weakenO; [exact (W18_arm F)| exact PR012]| exact FRM12].
      - intros m13 R0 _ _ _ _. exfalso. apply RNZ.
        rewrite Z_to_bv_unsigned in R0. unfold bv_wrap, bv_modulus in R0. change (2 ^ Z.of_N 64) with (2^64) in R0.
        unfold Z_OK. clear - R0 RCR. Z.div_mod_to_equations. lia. }
    (* ======== Z_OK: the record filed (infhdr_ihdr_law through          's ihdr_ok_transportIH), DSL_OK; s11 = 0 ======== *)
    apply implM_prefix'.
    eapply (oih_s13 _ (ac_sp F) (Ahd + 16) pe pn pc emx nmx cmx (pk_cfg_len (ac_k F)) (ac_cfg F) (Z_to_bv 64 rcv) (Z_to_bv 64 (Z.of_N 18))
              w40 w48 w56 w64x w72x w76 w80 w84 m12 FR12 fc12);
      [ clear - CE AL ALO; lia | clear - ALO AAB AB47; lia | exact HBR | exact PER7 | exact PNR | exact PCR
      | clear - EXR; lia | clear - NXR; lia | clear - CXR; lia | exact MEMI12 | exact BCL12 | exact BCF12 | exact BST12 | exact S26412
      | exact IHC12 | intros RN; exfalso; apply RN; rewrite RZ; reflexivity | ].
    intros m13 _ IHW MU13 WM13 MI13. apply evt_done.
    unfold DslPrimD.tget. apply implMD_pure_bind. cbn [fst snd]. unfold DslPrimD.tput. apply implMD_modify_bind. cbv beta.
    apply implMD_ret. apply evt_done. cbn [fst snd].
    rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
    change (Z_to_bv 64 (Z.of_N 18)) with (Z_to_bv 64 18).
    assert (IHW' : rw_cells psegs m13 AddrP.d_ihdr (infhdr_rec_cells (Ahd + 16) pe pn pc hh)).
    { unfold infhdr_rec_cells. rewrite EHE, EHN, EHC. exact IHW. }
    pose proof (ihdr_ok_transportIH librep hp Pq F D11 d12 st12 m12 m13 _ hid (Ahd + 16) pe pn pc hh AOK IHL
                  VH12 VT12 VB12 VA12 MC12 IHW' MU13 WM13 MI13) as MC13.
    set (d13 := sd_t d12 (zt_set_ihdr (d_t d12) hid)) in *.
    assert (DI13 : dinv d13) by (subst d13; apply dinv_sd_t20; exact DI12).
    assert (MF013 : mf 2 d d13).
    { replace 2 with (2 + 0) by reflexivity. eapply mf_trans; [exact MF012| subst d13; exact (mf_sd_t20 _ _ _ _ MF012)| clear; lia| clear; lia]. }
    assert (AF13 : arm_frame d d13) by (eapply (mf_arm_frame 2); [exact MF013| unfold ARM_OUT_MAX, ARM_NOTES_MAX; clear; lia]).
    assert (T1213 : forall A0 cs, rw_cells psegs m12 A0 cs -> ac_sp F <= A0 -> rw_cells psegs m13 A0 cs).
    { intros A0 cs H HA0. eapply rw_cells_transport; [exact H| exact MU13| exact WM13|]. cbn. clear - HA0 CE ALO AL. lia. }
    assert (PR1213 : presP F (W18 F) m12 m13).
    { intros a Ha HC. split; [| intros X; apply WM13; exact X].
      apply MU13. rewrite wa_unsigned by (clear - Ha; lia). cbn. split; [| exact I].
      unfold pclient, GLOBALS_TOP in HC. destruct HC as [[HS1 _]|[(b & Hb & Hr)|[_ NU]]].
      - clear - HS1 CE ALO AL. lia.
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP12 ltac:(apply in_or_app; left; exact Hb)) as (R1 & _ & _ & R4 & R5).
        clear - Hr R1 R4 R5 AL. lia.
      - unfold plib_w, PLIB_W_LO, PLIB_W_HI in NU. clear - NU. lia. }
    assert (PR013 : presP F (W18 F) m m13) by (eapply presP_trans; [exact PR012| exact PR1213]).
    eapply (ihdr_exit F d d13 m m13 st12 _ DSL_OK);
      [ exact AOK| exact NOK| exact NLE| exact NSK| unfold DSL_OK; clear; lia| exact MC13| exact DI13| exact AF13
      | exact (PSCRof m13 _ _ _ _ PR013 (T1213 _ _ S6412 ltac:(lia)) (T1213 _ _ S26412 ltac:(lia)) (T1213 _ _ HN12 ltac:(lia)))
      | eapply presP_weakenO; [exact (W18_arm F)| exact PR013]| exact FRM12].
  Qed.

  (** ====      split: the three buffer grants' outcomes as one description each (the core's U7 / U8 / U9), stated over
      the site's post and the few facts their proofs read; the registers the post fixes are variables ==== *)
  Lemma ihdr_u7IH : forall (LA2 : list block) (d2 : DS) (F : actxP) (d6 : DS) (st4 : PState) (c6 : vmc) (LA3 LBL2 : list block)
      (m5 : mem) (errv5 : word) (em h0 : Z) (FR2 : bvmap 5 word) (fc2 : bv 32)
      (x1 x5 x6 x7 x8 x9 x15 x16 x17 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (pH : bptr) (Ahd : Z) (eok : bool) (d7 : DS) (st7 : PState) (ms7 : machine_state),
    pactx_ok F -> PCONSTS_any F m5 -> MIo LA2 d2 F d6 st4 m5 c6 LA3 LBL2 errv5 ->
    zie_post librep hp LA2 d2 F d6 st4 c6 LA3 LBL2 m5 em h0 FR2 fc2 x1 x5 x6 x7 x8 x9 x15 x16 x17 x19 x21 x22 x23 x24 x25 x26 x27
      x28 x29 x30 x31 (eok, d7) st7 ms7 ->
    exists (pe : Z) (c7 : vmc) (m7 : mem) (LA7 : list block) (errv7 : word) (p7 : bptr) (A7 : Z)
           (q1 q5 q6 q7 q10 q11 q12 q14 q15 q16 q17 q18 q21 q28 q29 q30 q31 : word),
      ms7 = MS (mkR q1 (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) q5 q6 q7 x8 x9 q10 q11 q12
                    (Z_to_bv 64 pe) q14 q15 q16 q17 q18 x19 (Z_to_bv 64 em) q21 x22 x23 x24 x25 x26 x27 q28 q29 q30 q31)
               FR2 (Z_to_bv 64 P_IH_MOD1) fc2 None m7 (seg_rom psegs)
      /\ MIo LA2 d2 F d7 st7 m7 c7 LA7 LBL2 errv7
      /\ presP F (winVP F) m5 m7
      /\ (forall A0 cs, rw_cells psegs m5 A0 cs -> ac_sp F <= A0 -> A0 + Z.of_nat (cells_size cs) <= ac_sp F + 520 -> rw_cells psegs m7 A0 cs)
      /\ rpres (ac_lb F ++ LA3 ++ LBL2) (ac_sp F) (vwin_al (ac_sp F + 520)) m5 m7
      /\ (eok = false -> d7 = d6 /\ c7 = c6 /\ LA7 = LA3 /\ pe = 0 /\ st7 = st4 /\ m7 = m5)
      /\ (eok = true -> d7 = zgrant d6 p7 (16 + em) /\ c7 = zgrow_c c6 A7 (16 + em)
            /\ LA7 = (p7, A7, 16 + em) :: LA3 /\ pe = A7 + 16 /\ rblock_range A7 (16 + em) /\ d_live d6 + (16 + em) <= 4194304
            /\ rw_cells psegs m7 (A7 + 16) [CB (Z.to_nat em) (repeat (Z_to_bv 8 0) (Z.to_nat em))] /\ em <> 0).
  Proof.
    intros LA2 d2 F d6 st4 c6 LA3 LBL2 m5 errv5 em h0 FR2 fc2 x1 x5 x6 x7 x8 x9 x15 x16 x17 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29
           x30 x31 pH Ahd eok d7 st7 ms7 AOK BAND6 MIO5 PO7.
    destruct eok.
    - destruct PO7 as (p & A & m7 & errv7 & t0' & t1' & t2' & a0' & a1' & a2' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & EMN0 & -> & GP7 & ->).
      pose proof GP7 as (ZC7 & BR7 & LV7 & _ & _ & _ & _ & _ & _ & _ & QC7).
      pose proof ZC7 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & FRK7 & PRV7 & RP7).
      exists (A + 16), (zgrow_c c6 A (16 + em)), m7, ((p, A, 16 + em) :: LA3), errv7, p, A.
      do 17 eexists.
      split; [reflexivity|].
      split; [eapply MIo_grant; [exact AOK| exact BAND6| exact GP7]|].
      split; [exact PRV7|]. split; [unfold P_V_OFF in FRK7; exact FRK7|]. split; [unfold P_V_OFF in RP7; exact RP7|].
      split; [intros X; discriminate X|].
      intros _. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact BR7|]. split; [exact LV7| split; [exact QC7| exact EMN0]].
    - destruct PO7 as (-> & -> & y10 & y11 & y12 & y18 & ->).
      exists 0, c6, m5, LA3, errv5, pH, Ahd.
      do 17 eexists.
      split; [reflexivity|].
      split; [exact MIO5|].
      split; [apply presP_refl|]. split; [intros A0 cs H _ _; exact H|]. split; [apply rpres_refl|].
      split; [intros _; repeat split; reflexivity|].
      intros X. discriminate X.
  Qed.

  Lemma ihdr_u8IH : forall (LA2 : list block) (d2 : DS) (F : actxP) (d7 : DS) (st7 : PState) (c7 : vmc) (LA7 LBL2 : list block)
      (m7 : mem) (errv7 : word) (nm h1 pe : Z) (FR2 : bvmap 5 word) (fc2 : bv 32)
      (x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x19 x20 x22 x23 x25 x27 x28 x29 x30 x31 : word) (wa wb : word)
      (pH : bptr) (Ahd : Z) (nok : bool) (d8 : DS) (st8 : PState) (ms8 : machine_state),
    pactx_ok F -> PCONSTS_any F m7 -> RHEAP st7 (ac_lb F ++ LA7 ++ LBL2) m7 -> MIo LA2 d2 F d7 st7 m7 c7 LA7 LBL2 errv7 ->
    rw_cells psegs m7 (ac_sp F + 64) [C8 wa; C8 wb] ->
    zin_post librep hp LA2 d2 F d7 st7 c7 LA7 LBL2 m7 nm h1 pe FR2 fc2 x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x19 x20 x22 x23 x25 x27
      x28 x29 x30 x31 (nok, d8) st8 ms8 ->
    exists (pn : Z) (c8 : vmc) (m8 : mem) (LA8 : list block) (errv8 : word) (p8 : bptr) (A8 : Z)
           (r1 r5 r6 r7 r10 r11 r12 r14 r15 r16 r17 r18 r28 r29 r30 r31 w64' w72' : word),
      ms8 = MS (mkR r1 (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) r5 r6 r7 x8 x9 r10 r11 r12
                    (Z_to_bv 64 pe) r14 r15 r16 r17 r18 x19 x20 (Z_to_bv 64 P_IH_C129V) x22 x23 (Z_to_bv 64 nm) x25
                    (Z_to_bv 64 pn) x27 r28 r29 r30 r31)
               FR2 (Z_to_bv 64 P_IH_MOD2) fc2 None m8 (seg_rom psegs)
      /\ MIo LA2 d2 F d8 st8 m8 c8 LA8 LBL2 errv8
      /\ presP F (W18 F) m7 m8
      /\ rw_cells psegs m8 (ac_sp F + 64) [C8 w64'; C8 w72']
      /\ (forall A0 cs, rw_cells psegs m7 A0 cs -> ac_sp F + 80 <= A0 -> A0 + Z.of_nat (cells_size cs) <= ac_sp F + 520 -> rw_cells psegs m8 A0 cs)
      /\ (forall A0 cs, rw_cells psegs m7 A0 cs ->
            (exists b, In b LA7 /\ blk_addr b <= A0 /\ A0 + Z.of_nat (cells_size cs) <= blk_addr b + blk_size b) -> rw_cells psegs m8 A0 cs)
      /\ (nok = false -> d8 = d7 /\ c8 = c7 /\ LA8 = LA7 /\ pn = 0 /\ st8 = st7 /\ m8 = m7)
      /\ (nok = true -> d8 = zgrant d7 p8 (16 + nm) /\ c8 = zgrow_c c7 A8 (16 + nm)
            /\ LA8 = (p8, A8, 16 + nm) :: LA7 /\ pn = A8 + 16 /\ rblock_range A8 (16 + nm) /\ d_live d7 + (16 + nm) <= 4194304
            /\ rw_cells psegs m8 (A8 + 16) [CB (Z.to_nat nm) (repeat (Z_to_bv 8 0) (Z.to_nat nm))] /\ nm <> 0).
  Proof.
    intros LA2 d2 F d7 st7 c7 LA7 LBL2 m7 errv7 nm h1 pe FR2 fc2 x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x19 x20 x22 x23 x25 x27 x28 x29 x30
           x31 wa wb pH Ahd nok d8 st8 ms8 AOK BAND7 HP7 MIO7 S647 PO8.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P in *.
    destruct nok.
    - destruct PO8 as (p & A & m64 & m8 & errv8 & t0' & t1' & t2' & a0' & a1' & a2' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6'
                       & NMN0 & -> & MU764 & WM764 & W6464 & GP8 & ->).
      pose proof GP8 as (ZC8 & BR8 & LV8 & _ & _ & _ & _ & _ & _ & _ & QC8).
      pose proof ZC8 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & FRK8 & PRV8 & RP8). unfold P_V_OFF in FRK8, RP8.
      assert (BAND64 : PCONSTS_any F m64)
        by (eapply pconsts_transport; [exact BAND7| exact MU764| exact WM764| unfold P_BAND_OFF; cbn; lia| unfold P_PRIME_OFF; cbn; lia]).
      exists (A + 16), (zgrow_c c7 A (16 + nm)), m8, ((p, A, 16 + nm) :: LA7), errv8, p, A.
      do 18 eexists.
      split; [reflexivity|].
      split; [eapply MIo_grant; [exact AOK| exact BAND64| exact GP8]|].
      split.
      { eapply presP_trans; [| eapply presP_weakenO; [| exact PRV8]; intros a X; left; exact X].
        eapply (presP_storesIH F st7 (LA7 ++ LBL2) m7 m64 (W18 F) [(ac_sp F + 64, ac_sp F + 80)]); [exact HP7| exact AOK| | exact MU764| exact WM764].
        constructor; [split; [cbn; lia| intros a Ha; right; right; right; cbn in Ha; lia]| constructor]. }
      split; [apply (FRK8 _ _ W6464); [lia| cbn; lia]|].
      split.
      { intros A0 cs H HA0 HB0. apply (FRK8 _ _); [eapply rw_cells_transport; [exact H| exact MU764| exact WM764| cbn; lia]| lia| exact HB0]. }
      split.
      { intros A0 cs H (b & Hb & Hr1 & Hr2).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP7 ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb))
          as (G1 & G2 & G3 & G4 & G5).
        assert (H64 : rw_cells psegs m64 A0 cs) by (eapply rw_cells_transport; [exact H| exact MU764| exact WM764| cbn; clear - Hr2 G4 CE ALO AL; lia]).
        eapply rpres_rw_cells; [exact RP8| exact H64| right; right; exists b; split; [apply in_or_app; right; apply in_or_app; left; exact Hb| lia]|].
        intros a Ha X. unfold vwin_al in X. clear - Ha X Hr2 G4 CE ALO AL. lia. }
      split; [intros X; discriminate X|].
      intros _. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact BR8|]. split; [exact LV8| split; [exact QC8| exact NMN0]].
    - destruct PO8 as (-> & -> & y10 & y11 & y12 & y18 & ->).
      exists 0, c7, m7, LA7, errv7, pH, Ahd.
      do 18 eexists.
      split; [reflexivity|].
      split; [exact MIO7|].
      split; [apply presP_refl|]. split; [exact S647|].
      split; [intros A0 cs H _ _; exact H|]. split; [intros A0 cs H _; exact H|].
      split; [intros _; repeat split; reflexivity|].
      intros X. discriminate X.
  Qed.

  Lemma ihdr_u9IH : forall (LA2 : list block) (d2 : DS) (F : actxP) (d8 : DS) (st8 : PState) (c8 : vmc) (LA8 LBL2 : list block)
      (m8 : mem) (errv8 : word) (cm h2 pe : Z) (FR2 : bvmap 5 word) (fc2 : bv 32)
      (x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x19 x20 x23 x24 x25 x26 x28 x29 x30 x31 : word)
      (pH : bptr) (Ahd : Z) (cok : bool) (d9 : DS) (st9 : PState) (ms9 : machine_state),
    pactx_ok F -> PCONSTS_any F m8 -> RHEAP st8 (ac_lb F ++ LA8 ++ LBL2) m8 ->
    (forall m264, munch [(ac_sp F + 264, ac_sp F + 272)] m8 m264 -> wmono psegs m8 m264 -> mem_inv psegs m264 ->
       exists errv', MIo LA2 d2 F d8 st8 m264 c8 LA8 LBL2 errv') ->
    zic_post librep hp LA2 d2 F d8 st8 c8 LA8 LBL2 m8 cm h2 pe FR2 fc2 x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x19 x20 x23 x24 x25 x26
      x28 x29 x30 x31 (cok, d9) st9 ms9 ->
    exists (pc : Z) (c9 : vmc) (m9 : mem) (LA9 : list block) (errv9 : word) (p9 : bptr) (A9 : Z)
           (u1 u5 u6 u7 u10 u11 u12 u14 u15 u16 u17 u18 u19 u27 u28 u29 u30 u31 : word),
      ms9 = MS (mkR u1 (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) u5 u6 u7 x8 x9 u10 u11 u12
                    (Z_to_bv 64 pe) u14 u15 u16 u17 u18 u19 x20
                    (Z_to_bv 64 cm) (Z_to_bv 64 pc) x23 x24 x25 x26 u27 u28 u29 u30 u31)
               FR2 (Z_to_bv 64 P_IH_FILL) fc2 None m9 (seg_rom psegs)
      /\ MIo LA2 d2 F d9 st9 m9 c9 LA9 LBL2 errv9
      /\ presP F (W18 F) m8 m9
      /\ rw_cells psegs m9 (ac_sp F + 264) [C8 x19]
      /\ (forall A0 cs, rw_cells psegs m8 A0 cs -> ac_sp F <= A0 -> (A0 + Z.of_nat (cells_size cs) <= ac_sp F + 264 \/ ac_sp F + 272 <= A0) ->
            A0 + Z.of_nat (cells_size cs) <= ac_sp F + 520 -> rw_cells psegs m9 A0 cs)
      /\ (forall A0 cs, rw_cells psegs m8 A0 cs ->
            (exists b, In b LA8 /\ blk_addr b <= A0 /\ A0 + Z.of_nat (cells_size cs) <= blk_addr b + blk_size b) -> rw_cells psegs m9 A0 cs)
      /\ (cok = false -> d9 = d8 /\ c9 = c8 /\ LA9 = LA8 /\ pc = 0 /\ st9 = st8)
      /\ (cok = true -> d9 = zgrant d8 p9 (16 + cm) /\ c9 = zgrow_c c8 A9 (16 + cm)
            /\ LA9 = (p9, A9, 16 + cm) :: LA8 /\ pc = A9 + 16 /\ rblock_range A9 (16 + cm) /\ d_live d8 + (16 + cm) <= 4194304
            /\ rw_cells psegs m9 (A9 + 16) [CB (Z.to_nat cm) (repeat (Z_to_bv 8 0) (Z.to_nat cm))] /\ cm <> 0).
  Proof.
    intros LA2 d2 F d8 st8 c8 LA8 LBL2 m8 errv8 cm h2 pe FR2 fc2 x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x19 x20 x23 x24 x25 x26 x28 x29 x30
           x31 pH Ahd cok d9 st9 ms9 AOK BAND8 HP8 MIOsp PO9.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P in *.
    destruct cok.
    - destruct PO9 as (p & A & m264 & m9 & errv9 & t0' & t1' & t2' & a0' & a1' & a2' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6'
                       & CMN0 & -> & MU8264 & WM8264 & W264' & GP9 & ->).
      pose proof GP9 as (ZC9 & BR9 & LV9 & _ & _ & _ & _ & _ & _ & _ & QC9).
      pose proof ZC9 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & FRK9 & PRV9 & RP9). unfold P_V_OFF in FRK9, RP9.
      assert (BAND264 : PCONSTS_any F m264)
        by (eapply pconsts_transport; [exact BAND8| exact MU8264| exact WM8264| unfold P_BAND_OFF; cbn; lia| unfold P_PRIME_OFF; cbn; lia]).
      exists (A + 16), (zgrow_c c8 A (16 + cm)), m9, ((p, A, 16 + cm) :: LA8), errv9, p, A.
      do 18 eexists.
      split; [reflexivity|].
      split; [eapply MIo_grant; [exact AOK| exact BAND264| exact GP9]|].
      split.
      { eapply presP_trans; [| eapply presP_weakenO; [| exact PRV9]; intros a X; left; exact X].
        eapply (presP_storesIH F st8 (LA8 ++ LBL2) m8 m264 (W18 F) [(ac_sp F + 264, ac_sp F + 272)]); [exact HP8| exact AOK| | exact MU8264| exact WM8264].
        constructor; [split; [cbn; lia| intros a Ha; right; left; cbn in Ha; lia]| constructor]. }
      split; [apply (FRK9 _ _ W264'); [lia| cbn; lia]|].
      split.
      { intros A0 cs H HA0 HD HB0. apply (FRK9 _ _); [eapply rw_cells_transport; [exact H| exact MU8264| exact WM8264| cbn; lia]| lia| exact HB0]. }
      split.
      { intros A0 cs H (b & Hb & Hr1 & Hr2).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP8 ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb))
          as (G1 & G2 & G3 & G4 & G5).
        assert (H264 : rw_cells psegs m264 A0 cs) by (eapply rw_cells_transport; [exact H| exact MU8264| exact WM8264| cbn; clear - Hr2 G4 CE ALO AL; lia]).
        eapply rpres_rw_cells; [exact RP9| exact H264| right; right; exists b; split; [apply in_or_app; right; apply in_or_app; left; exact Hb| lia]|].
        intros a Ha X. unfold vwin_al in X. clear - Ha X Hr2 G4 CE ALO AL. lia. }
      split; [intros X; discriminate X|].
      intros _. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact BR9|]. split; [exact LV9| split; [exact QC9| exact CMN0]].
    - destruct PO9 as (-> & -> & m264 & y10 & y11 & y12 & y18 & MU8264 & WM8264 & W264' & MI264 & ->).
      destruct (MIOsp m264 MU8264 WM8264 MI264) as (errv264 & MIO264).
      exists 0, c8, m264, LA8, errv264, pH, Ahd.
      do 18 eexists.
      split; [reflexivity|].
      split; [exact MIO264|].
      split.
      { eapply (presP_storesIH F st8 (LA8 ++ LBL2) m8 m264 (W18 F) [(ac_sp F + 264, ac_sp F + 272)]); [exact HP8| exact AOK| | exact MU8264| exact WM8264].
        constructor; [split; [cbn; lia| intros a Ha; right; left; cbn in Ha; lia]| constructor]. }
      split; [exact W264'|].
      split; [intros A0 cs H _ HD _; eapply rw_cells_transport; [exact H| exact MU8264| exact WM8264| cbn; lia]|].
      split.
      { intros A0 cs H (b & Hb & Hr1 & Hr2).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP8 ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb))
          as (G1 & G2 & G3 & G4 & G5).
        eapply rw_cells_transport; [exact H| exact MU8264| exact WM8264| cbn; clear - Hr2 G4 CE ALO AL; lia]. }
      split; [intros _; repeat split; reflexivity|].
      intros X. discriminate X.
  Qed.

  (**      continuation cut of infhdr_core (generated by                 from the context at the cut) *)
  Lemma infhdr_restIH :
    forall (F : actxP),
    forall (d : DS),
    forall (st : PState),
    forall (ra : word),
    forall (t0 : word),
    forall (t1 : word),
    forall (t2 : word),
    forall (s0 : word),
    forall (s1 : word),
    forall (a0 : word),
    forall (a1 : word),
    forall (a2 : word),
    forall (a3 : word),
    forall (a4 : word),
    forall (a5 : word),
    forall (a6 : word),
    forall (a7 : word),
    forall (s2 : word),
    forall (s11 : word),
    forall (t3 : word),
    forall (t4 : word),
    forall (t5 : word),
    forall (t6 : word),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (m : mem),
    forall (AOK : pactx_ok F),
    forall (c : vmc),
    forall (MI : MINVC F d st m c),
    forall (scr : list byte),
    forall (SB0 : rw_cells psegs m (ac_sp F) [CB 80 scr]),
    forall (hn0 : list byte),
    forall (hl : list byte),
    forall (SB1 : rw_cells psegs m (ac_sp F + 280) [CB 240 hl]),
    forall (loc : list byte),
    forall (SB2 : rw_cells psegs m (ac_sp F + 1168) [CB 56 loc]),
    forall (DI : dinv d),
    forall (ROOM : arm_room d),
    forall (NOK : d_n_ok d < d_budget d),
    forall (NLE : d_n_liberr d < d_budget d),
    forall (NSK : d_n_skip d < d_budget d),
    forall (NB0 : d_nbits d = 0),
    forall (FRM : frm0 fc),
    forall (LA : list block),
    forall (LBL : list block),
    forall (errv : word),
    forall (V : VAT psegs m (ac_sp F + P_V_OFF) c),
    forall (REL : vm_rel hp (ac_pay F) (ac_cfg F) d c),
    forall (WF : vm_wf d),
    forall (BAND : PCONSTS_any F m),
    forall (CH : arena_chain psegs m (mv_arena c) (d_arena d) LA),
    forall (SCR : scratch_ok m d LA),
    forall (HP : RHEAP st (ac_lb F ++ LA ++ LBL) m),
    forall (LR : librep m d (pws c) LA LBL),
    forall (ALLOCINJ : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d),
    forall (SO : stdout_file m (ps_so st)),
    forall (PAY : bytes_at psegs m (ac_pay F) (to_bytes (d_prog d))),
    forall (CFG : bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d))),
    forall (IB1 : blk_addr (ac_buf F) <= ac_cfg F),
    forall (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F),
    forall (IB3 : ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F)),
    forall (ERR : rw_cells psegs m RERRNO [C4 errv]),
    forall (UP : stdout_ptr_cells m),
    forall (UR : prelro_cells0 m),
    forall (MEMI : mem_inv psegs m),
    forall (ST : stk psegs m (ac_lo F) (ac_sp F)),
    forall (AUX : rauxv_ok m (ac_ab F)),
    forall (A16 : ac_sp F mod 16 = 0),
    forall (CE : ATOP <= ac_lo F),
    forall (ALO : ac_lo F + 65536 <= ac_sp F),
    forall (AAB : ac_sp F + 1328 <= ac_ab F),
    forall (AB47 : ac_ab F <= 2 ^ 47),
    forall (INB : In (ac_buf F) (ac_lb F)),
    forall (PKC : pk_cfg (ac_k F) = ac_cfg F),
    forall (RM1 : d_pc d <= d_fe d),
    forall (RM2 : d_alloc_n d + 64 < 2 ^ 31),
    forall (RM3 : d_out_bytes d + 239 * 64 < 2 ^ 62),
    let hz1 := firstn 8 hl in
    let hz2 := firstn 232 (skipn 8 hl) in
    let whn := zjunk (firstn 8 hz1) in
    forall (HN0 : rw_cells psegs m (ac_sp F + 280) [C8 (Z_to_bv 64 whn)]),
    forall (SH2 : rw_cells psegs m (ac_sp F + 288) [CB 232 hz2]),
    let w264 := zjunk (firstn 8 hn0) in
    forall (S264 : rw_cells psegs m (ac_sp F + 264) [C8 (Z_to_bv 64 w264)]),
    let s0a := firstn 64 scr in
    let s0b := firstn 16 (skipn 64 scr) in
    let w64 := zjunk (firstn 8 s0b) in
    let w72 := zjunk (firstn 8 (skipn 8 s0b)) in
    forall (S0A : rw_cells psegs m (ac_sp F) [CB 64 s0a]),
    forall (S64 : rw_cells psegs m (ac_sp F + 64) [C8 (Z_to_bv 64 w64); C8 (Z_to_bv 64 w72)]),
    forall (m1 : mem),
    forall (HN1 : rw_cells psegs m1 (ac_sp F + 280) [C8 Startup_kit.z64]),
    forall (MU1 : munch [(ac_sp F + 280, ac_sp F + 288)] m m1),
    forall (WM1 : wmono psegs m m1),
    forall (MI1 : mem_inv psegs m1),
    forall (ST1 : stk psegs m1 (ac_lo F) (ac_sp F)),
    forall (BAND1 : PCONSTS_any F m1),
    forall (V1 : VAT psegs m1 (ac_sp F + P_V_OFF) c),
    forall (MC1 : MINVC F d st m1 c),
    forall (PR01 : presP F (W18 F) m m1),
    forall (S2641 : rw_cells psegs m1 (ac_sp F + 264) [C8 (Z_to_bv 64 w264)]),
    forall (S641 : rw_cells psegs m1 (ac_sp F + 64) [C8 (Z_to_bv 64 w64); C8 (Z_to_bv 64 w72)]),
    forall (LA1 : list block),
    forall (LBL1 : list block),
    forall (errv1 : word),
    forall (V1' : VAT psegs m1 (ac_sp F + P_V_OFF) c),
    forall (REL1 : vm_rel hp (ac_pay F) (ac_cfg F) d c),
    forall (WF1 : vm_wf d),
    forall (BAND1' : PCONSTS_any F m1),
    forall (CH1 : arena_chain psegs m1 (mv_arena c) (d_arena d) LA1),
    forall (SCR1 : scratch_ok m1 d LA1),
    forall (HP1 : RHEAP st (ac_lb F ++ LA1 ++ LBL1) m1),
    forall (LR1 : librep m1 d (pws c) LA1 LBL1),
    forall (AEF1 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m1 d),
    forall (SO1 : stdout_file m1 (ps_so st)),
    forall (PAY1 : bytes_at psegs m1 (ac_pay F) (to_bytes (d_prog d))),
    forall (CFG1 : bytes_at psegs m1 (ac_cfg F) (to_bytes (d_cfg d))),
    forall (IB11 : blk_addr (ac_buf F) <= ac_cfg F),
    forall (IB21 : ac_cfg F + zlength (d_cfg d) <= ac_pay F),
    forall (IB31 : ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F)),
    forall (ERR1 : rw_cells psegs m1 RERRNO [C4 errv1]),
    forall (UP1 : stdout_ptr_cells m1),
    forall (UR1 : prelro_cells0 m1),
    forall (MEMI1 : mem_inv psegs m1),
    forall (ST1' : stk psegs m1 (ac_lo F) (ac_sp F)),
    forall (AUX1 : rauxv_ok m1 (ac_ab F)),
    forall (slot : N),
    forall (hnv : Z),
    forall (z : zstrm),
    forall (ist : inflate_state),
    forall (d2 : DS),
    forall (st2 : PState),
    forall (o0 : word),
    forall (o1 : word),
    forall (o2 : word),
    forall (q1 : word),
    forall (q2 : word),
    forall (q3 : word),
    forall (q4 : word),
    forall (q5 : word),
    forall (q6 : word),
    forall (q7 : word),
    forall (o3 : word),
    forall (o4 : word),
    forall (o5 : word),
    forall (o6 : word),
    forall (FR2 : bvmap 5 word),
    forall (fc2 : bv 32),
    forall (m2 : mem),
    forall (c2 : vmc),
    forall (pv : Z),
    forall (FRM2 : frm0 fc2),
    forall (MC2 : MINVC F d2 st2 m2 c2),
    forall (PR2 : presP F (hnWinO F (ac_sp F + 280)) m1 m2),
    forall (DI2 : dinv d2),
    forall (MF2 : mf 1 d d2),
    forall (HNC : ac_sp F + 280 ≠ 0 → ∃ w' : word, rw_cells psegs m2 (ac_sp F + 280) [C8 w'] ∧ w' = wz hnv),
    forall (PVP : 0 < pv < 2 ^ 64),
    forall (SLT : (slot < 16)%N),
    forall (HNR : 0 <= hnv < 2 ^ 64),
    forall (NTH : nthN slot (d_h d2) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |}),
    forall (PWSL : nthN slot (pws c2) 0 = pv),
    forall (HN2 : rw_cells psegs m2 (ac_sp F + 280) [C8 (wz hnv)]),
    forall (LA2 : list block),
    forall (LBL2 : list block),
    forall (errv2 : word),
    forall (V2 : VAT psegs m2 (ac_sp F + P_V_OFF) c2),
    forall (REL2 : vm_rel hp (ac_pay F) (ac_cfg F) d2 c2),
    forall (WF2 : vm_wf d2),
    forall (BAND2 : PCONSTS_any F m2),
    forall (CH2 : arena_chain psegs m2 (mv_arena c2) (d_arena d2) LA2),
    forall (SCR2 : scratch_ok m2 d2 LA2),
    forall (HP2 : RHEAP st2 (ac_lb F ++ LA2 ++ LBL2) m2),
    forall (LR2 : librep m2 d2 (pws c2) LA2 LBL2),
    forall (AEF2 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m2 d2),
    forall (SO2 : stdout_file m2 (ps_so st2)),
    forall (PAY2 : bytes_at psegs m2 (ac_pay F) (to_bytes (d_prog d2))),
    forall (CFG2 : bytes_at psegs m2 (ac_cfg F) (to_bytes (d_cfg d2))),
    forall (IB12 : blk_addr (ac_buf F) <= ac_cfg F),
    forall (IB22 : ac_cfg F + zlength (d_cfg d2) <= ac_pay F),
    forall (IB32 : ac_pay F + zlength (d_prog d2) <= blk_addr (ac_buf F) + blk_size (ac_buf F)),
    forall (ERR2 : rw_cells psegs m2 RERRNO [C4 errv2]),
    forall (UP2 : stdout_ptr_cells m2),
    forall (UR2 : prelro_cells0 m2),
    forall (MEMI2 : mem_inv psegs m2),
    forall (ST2 : stk psegs m2 (ac_lo F) (ac_sp F)),
    forall (AUX2 : rauxv_ok m2 (ac_ab F)),
    forall (WFC2 : vmc_wf c2),
    forall (PRE2 : u8_pre (ac_sp F + P_V_OFF) c2 (to_bytes (d_prog d2))),
    forall (PVR : 0 <= pv < 2 ^ 64),
    forall (PC2 : d_pc d2 <= d_fe d2),
    forall (PR12 : presP F (W18 F) m1 m2),
    forall (PR02 : presP F (W18 F) m m2),
    forall (AF2 : arm_frame d d2),
    forall (S2642 : rw_cells psegs m2 (ac_sp F + 264) [C8 (Z_to_bv 64 w264)]),
    forall (S642 : rw_cells psegs m2 (ac_sp F + 64) [C8 (Z_to_bv 64 w64); C8 (Z_to_bv 64 w72)]),
    forall (PSCRof : ∀ (mn : mem) (wa1 wa2 wa3 wa4 : word), presP F (W18 F) m mn → rw_cells psegs mn (ac_sp F + 64) [C8 wa1; C8 wa2] → rw_cells psegs mn (ac_sp F + 264) [C8 wa3] → rw_cells psegs mn (ac_sp F + 280) [C8 wa4] → pscratch F mn),
    forall (st4 : PState),
    forall (pH : bptr),
    forall (Ahd : Z),
    forall (m3 : mem),
    forall (errv3 : word),
    forall (y5 : word),
    forall (y6 : word),
    forall (y7 : word),
    forall (z11 : word),
    forall (z14 : word),
    forall (z15 : word),
    forall (z16 : word),
    forall (z17 : word),
    forall (y28 : word),
    forall (y29 : word),
    forall (y30 : word),
    forall (y31 : word),
    forall (GP3 : zinl_grantP (PIN LA2 d2) hp F d2 st2 c2 LA2 LBL2 m2 (ac_sp F) 80 st4 m3 errv3 pH Ahd),
    forall (ZC3 : zsite_common F st2 st4 d2 LA2 LBL2 (ac_sp F) m2 m3 errv3),
    forall (BR3 : rblock_range Ahd (16 + 80)),
    forall (LV3 : d_live d2 + (16 + 80) <= 4194304),
    let c3 := zgrow_c c2 Ahd (16 + 80) in
    forall (V3 : VAT psegs m3 (ac_sp F + P_V_OFF) c3),
    let d3 := zgrant d2 pH (16 + 80) in
    forall (REL3 : vm_rel hp (ac_pay F) (ac_cfg F) d3 c3),
    forall (WF3 : vm_wf d3),
    let LA3 := (pH, Ahd, 16 + 80) :: LA2 in
    forall (CH3 : arena_chain psegs m3 Ahd (d_arena d3) LA3),
    forall (SCR3 : scratch_ok m3 d3 LA3),
    forall (HP3 : RHEAP st4 (ac_lb F ++ LA3 ++ LBL2) m3),
    forall (LR3 : PIN LA2 d2 m3 d2 (pws c2) LA2 LBL2),
    forall (QC3 : rw_cells psegs m3 (Ahd + 16) [CB (Z.to_nat 80) (repeat (Z_to_bv 8 0) (Z.to_nat 80))]),
    forall (MI3 : mem_inv psegs m3),
    forall (ST3 : stk psegs m3 (ac_lo F) (ac_sp F)),
    forall (ERR3 : rw_cells psegs m3 RERRNO [C4 errv3]),
    forall (AUX3 : rauxv_ok m3 (ac_ab F)),
    forall (SOE3 : ps_so st4 = ps_so st2),
    forall (AEF3 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m3 d2),
    forall (SO3 : stdout_file m3 (ps_so st4)),
    forall (PAY3 : bytes_at psegs m3 (ac_pay F) (to_bytes (d_prog d2))),
    forall (CFG3 : bytes_at psegs m3 (ac_cfg F) (to_bytes (d_cfg d2))),
    forall (UP3 : stdout_ptr_cells m3),
    forall (UR3 : prelro_cells0 m3),
    forall (FRK3 : ∀ (A0 : Z) (cs : list cell), rw_cells psegs m2 A0 cs → ac_sp F <= A0 → A0 + Z.of_nat (cells_size cs) <= ac_sp F + 520 → rw_cells psegs m3 A0 cs),
    forall (PRV3 : presP F (winVP F) m2 m3),
    forall (RP3 : rpres (ac_lb F ++ LA2 ++ LBL2) (ac_sp F) (vwin_al (ac_sp F + P_V_OFF)) m2 m3),
    forall (BH1 : 0 < Ahd),
    forall (BH2 : Ahd mod 16 = 0),
    forall (BH3 : 0 <= 16 + 80),
    forall (BH4 : Ahd + (16 + 80) <= ATOP),
    forall (BH5 : Ahd + (16 + 80) <= 65536 ∨ 446464 <= Ahd),
    forall (G_ar : d_arena d3 = (pH, 16 + 80) :: d_arena d2),
    forall (G_h : d_h d3 = d_h d2),
    forall (G_t : d_t d3 = d_t d2),
    forall (G_bl : d_blocks d3 = d_blocks d2),
    forall (G_pg : d_prog d3 = d_prog d2),
    forall (G_cf : d_cfg d3 = d_cfg d2),
    forall (G_sc : d_sched32 d3 = d_sched32 d2),
    forall (G_an : d_alloc_n d3 = d_alloc_n d2),
    forall (G_lv : d_live d3 = d_live d2 + (16 + 80)),
    forall (G_pc : d_pc d3 = d_pc d2),
    forall (G_fe : d_fe d3 = d_fe d2),
    forall (G_ob : d_out_bytes d3 = d_out_bytes d2),
    forall (G_rg : d_rng d3 = d_rng d2),
    forall (BAND3 : PCONSTS_any F m3),
    forall (PR03 : presP F (W18 F) m m3),
    forall (S643 : rw_cells psegs m3 (ac_sp F + 64) [C8 (Z_to_bv 64 w64); C8 (Z_to_bv 64 w72)]),
    forall (S2643 : rw_cells psegs m3 (ac_sp F + 264) [C8 (Z_to_bv 64 w264)]),
    forall (HN3 : rw_cells psegs m3 (ac_sp F + 280) [C8 (Z_to_bv 64 hnv)]),
    forall (DI3 : dinv d3),
    forall (PC3 : d_pc d3 <= d_fe d3),
    forall (LR3p : PIN LA2 d2 m3 d3 (pws c3) LA3 LBL2),
    let emN := (boundedD 256 d3).1 in
    let d4 := (boundedD 256 d3).2 in
    let nmN := (boundedD 128 d4).1 in
    let d5 := (boundedD 128 d4).2 in
    let cmN := (boundedD 128 d5).1 in
    let d6 := (boundedD 128 d5).2 in
    forall (WFC3 : vmc_wf c3),
    let P := to_bytes (d_prog d3) in
    forall (PRE3 : u8_pre (ac_sp F + P_V_OFF) c3 P),
    forall (PTOP3 : ac_pay F + zlength (d_prog d3) <= ATOP),
    forall (GR1 : mv_prog c3 = ac_pay F),
    forall (GR2 : mv_prog_len c3 = zlength (d_prog d3)),
    forall (GR3 : mv_pc c3 = d_pc d3),
    forall (GR4 : mv_op_off c3 = d_op_off d3),
    forall (GR5 : mv_frame_end c3 = d_fe d3),
    forall (GRrest : mv_cfg c3 = ac_cfg F ∧ mv_cfg_len c3 = zlength (d_cfg d3) ∧ mv_repeats c3 = d_repeats d3 ∧ mv_terse c3 = zb (d_terse d3) ∧ mv_step_max c3 = d_step_max d3 ∧ mv_budget c3 = d_budget d3 ∧ mv_steps c3 = d_steps d3 ∧ mv_n_ok c3 = d_n_ok d3 ∧ mv_n_liberr c3 = d_n_liberr d3 ∧ mv_n_skip c3 = d_n_skip d3 ∧ mv_saw_liberr c3 = zb (d_saw_liberr d3) ∧ mv_last_rc c3 = d_last_rc d3 ∧ mv_n_chk c3 = d_n_chk d3 ∧ mv_n_fail c3 = d_n_fail d3 ∧ mv_failed c3 = zb (d_failed d3) ∧ mv_alloc_base c3 = d_alloc_base d3 ∧ mv_out_bytes c3 = d_out_bytes d3 ∧ mv_out_written c3 = d_out_written d3 ∧ mv_digest c3 = d_digest d3 ∧ mv_rng c3 = d_rng d3 ∧ mv_live c3 = d_live d3 ∧ hs_rel hp (d_h d3) (mv_h c3) ∧ mv_bits c3 = d_bits d3 ∧ mv_nbits c3 = d_nbits d3),
    forall (PB3 : u8ro psegs m3 (mv_prog c3) P),
    forall (BB4 : Z.of_N emN = u16_val c3 (map (Z_to_bv 8) (d_prog d2)) mod (256 + 1)),
    forall (REL4 : vm_rel hp (ac_pay F) (ac_cfg F) d4 (set_pc c3 (u16_pc c3 P))),
    forall (WF4 : vm_wf d4),
    forall (K34 : dkeep d3 d4),
    forall (E4P : d_prog d4 = d_prog d3),
    forall (E4C : d_cfg d4 = d_cfg d3),
    forall (E4F : d_fe d4 = d_fe d3),
    forall (E4H : d_h d4 = d_h d3),
    forall (E4T : d_t d4 = d_t d3),
    forall (E4A : d_arena d4 = d_arena d3),
    forall (E4B : d_blocks d4 = d_blocks d3),
    forall (E4S : d_sched32 d4 = d_sched32 d3),
    forall (E4N : d_alloc_n d4 = d_alloc_n d3),
    forall (E4OB : d_out_bytes d4 = d_out_bytes d3),
    forall (E4OW : d_out_written d4 = d_out_written d3),
    forall (E4DG : d_digest d4 = d_digest d3),
    forall (E4TE : d_terse d4 = d_terse d3),
    forall (BB5 : Z.of_N nmN = u16_val (set_pc c3 (u16_pc c3 (map (Z_to_bv 8) (d_prog d2)))) (map (Z_to_bv 8) (d_prog d2)) mod (128 + 1)),
    forall (REL5 : vm_rel hp (ac_pay F) (ac_cfg F) d5 (set_pc (set_pc c3 (u16_pc c3 P)) (u16_pc (set_pc c3 (u16_pc c3 P)) P))),
    forall (WF5 : vm_wf d5),
    forall (K45 : dkeep d4 d5),
    forall (E5P : d_prog d5 = d_prog d4),
    forall (E5C : d_cfg d5 = d_cfg d4),
    forall (E5F : d_fe d5 = d_fe d4),
    forall (E5H : d_h d5 = d_h d4),
    forall (E5T : d_t d5 = d_t d4),
    forall (E5A : d_arena d5 = d_arena d4),
    forall (E5B : d_blocks d5 = d_blocks d4),
    forall (E5S : d_sched32 d5 = d_sched32 d4),
    forall (E5N : d_alloc_n d5 = d_alloc_n d4),
    forall (E5OB : d_out_bytes d5 = d_out_bytes d4),
    forall (E5OW : d_out_written d5 = d_out_written d4),
    forall (E5DG : d_digest d5 = d_digest d4),
    forall (E5TE : d_terse d5 = d_terse d4),
    forall (BB6 : Z.of_N cmN = u16_val (set_pc (set_pc c3 (u16_pc c3 (map (Z_to_bv 8) (d_prog d2)))) (u16_pc (set_pc c3 (u16_pc c3 (map (Z_to_bv 8) (d_prog d2)))) (map (Z_to_bv 8) (d_prog d2)))) (map (Z_to_bv 8) (d_prog d2)) mod (128 + 1)),
    forall (REL6 : vm_rel hp (ac_pay F) (ac_cfg F) d6 (set_pc (set_pc (set_pc c3 (u16_pc c3 P)) (u16_pc (set_pc c3 (u16_pc c3 P)) P)) (u16_pc (set_pc (set_pc c3 (u16_pc c3 P)) (u16_pc (set_pc c3 (u16_pc c3 P)) P)) P))),
    forall (WF6 : vm_wf d6),
    forall (K56 : dkeep d5 d6),
    forall (E6P : d_prog d6 = d_prog d5),
    forall (E6C : d_cfg d6 = d_cfg d5),
    forall (E6F : d_fe d6 = d_fe d5),
    forall (E6H : d_h d6 = d_h d5),
    forall (E6T : d_t d6 = d_t d5),
    forall (E6A : d_arena d6 = d_arena d5),
    forall (E6B : d_blocks d6 = d_blocks d5),
    forall (E6S : d_sched32 d6 = d_sched32 d5),
    forall (E6N : d_alloc_n d6 = d_alloc_n d5),
    forall (E6OB : d_out_bytes d6 = d_out_bytes d5),
    forall (E6OW : d_out_written d6 = d_out_written d5),
    forall (E6DG : d_digest d6 = d_digest d5),
    forall (E6TE : d_terse d6 = d_terse d5),
    forall (m5 : mem),
    forall (l0 : Z),
    forall (h0 : Z),
    forall (l1 : Z),
    forall (h1 : Z),
    forall (l2 : Z),
    forall (h2 : Z),
    forall (r5a : word),
    forall (r5b : word),
    forall (r5c : word),
    forall (L0 : 0 <= l0 < 256),
    forall (H0 : 0 <= h0 < 256),
    forall (L1 : 0 <= l1 < 256),
    forall (H1 : 0 <= h1 < 256),
    forall (L2 : 0 <= l2 < 256),
    forall (H2 : 0 <= h2 < 256),
    forall (U0 : l0 + 256 * h0 = u16_val c3 P),
    forall (U1 : l1 + 256 * h1 = u16_val (set_pc c3 (u16_pc c3 P)) P),
    forall (U2 : l2 + 256 * h2 = u16_val (vr2IH c3 P) P),
    let c6 := vr3IH c3 P in
    forall (V5 : VAT psegs m5 (ac_sp F + 520) c6),
    forall (PB5 : u8ro psegs m5 (mv_prog c3) P),
    forall (MI5 : mem_inv psegs m5),
    forall (MU35 : munch [(ac_sp F + 520 + 16, ac_sp F + 520 + 24)] m3 m5),
    forall (WM35 : wmono psegs m3 m5),
    forall (EHV6 : mv_h c6 = mv_h c3),
    forall (EAR6 : mv_arena c6 = mv_arena c3),
    forall (REL6' : vm_rel hp (ac_pay F) (ac_cfg F) d6 c6),
    forall (ST5 : stk psegs m5 (ac_lo F) (ac_sp F)),
    forall (BAND5 : PCONSTS_any F m5),
    forall (V5' : VAT psegs m5 (ac_sp F + P_V_OFF) c6),
    forall (MC5 : MemInvPc (PINL librep LA2 d2 LA3 LBL2) hp F d6 st4 m5 c6),
    forall (errv5 : word),
    forall (V6 : VAT psegs m5 (ac_sp F + P_V_OFF) c6),
    forall (REL6'' : vm_rel hp (ac_pay F) (ac_cfg F) d6 c6),
    forall (WF6' : vm_wf d6),
    forall (BAND6 : PCONSTS_any F m5),
    forall (HP6 : RHEAP st4 (ac_lb F ++ LA3 ++ LBL2) m5),
    forall (SCR6 : scratch_ok m5 d6 LA3),
    forall (CH6 : arena_chain psegs m5 (mv_arena c6) (d_arena d6) LA3),
    forall (LR6 : PIN LA2 d2 m5 d6 (pws c6) LA3 LBL2),
    forall (AEF6 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m5 d6),
    forall (SO6 : stdout_file m5 (ps_so st4)),
    forall (PAY6 : bytes_at psegs m5 (ac_pay F) (to_bytes (d_prog d6))),
    forall (CFG6 : bytes_at psegs m5 (ac_cfg F) (to_bytes (d_cfg d6))),
    forall (IB16 : blk_addr (ac_buf F) <= ac_cfg F),
    forall (IB26 : ac_cfg F + zlength (d_cfg d6) <= ac_pay F),
    forall (IB36 : ac_pay F + zlength (d_prog d6) <= blk_addr (ac_buf F) + blk_size (ac_buf F)),
    forall (ERR6 : rw_cells psegs m5 RERRNO [C4 errv5]),
    forall (UP6 : stdout_ptr_cells m5),
    forall (UR6 : prelro_cells0 m5),
    forall (MEMI6 : mem_inv psegs m5),
    forall (ST6 : stk psegs m5 (ac_lo F) (ac_sp F)),
    forall (AUX6 : rauxv_ok m5 (ac_ab F)),
    let em := (l0 + 256 * h0) mod 257 in
    forall (EMZ : Z.of_N emN = em),
    forall (EMN : emN = Z.to_N em),
    forall (eok : bool),
    forall (d7 : DS),
    forall (st7 : PState),
    forall (S645 : rw_cells psegs m5 (ac_sp F + 64) [C8 (Z_to_bv 64 w64); C8 (Z_to_bv 64 w72)]),
    forall (S2645 : rw_cells psegs m5 (ac_sp F + 264) [C8 (Z_to_bv 64 w264)]),
    forall (HN5 : rw_cells psegs m5 (ac_sp F + 280) [C8 (Z_to_bv 64 hnv)]),
    forall (QC5 : rw_cells psegs m5 (Ahd + 16) [CB (Z.to_nat 80) (repeat (Z_to_bv 8 0) (Z.to_nat 80))]),
    forall (PR35 : presP F (W18 F) m3 m5),
    forall (PR05 : presP F (W18 F) m m5),
    forall (MIO5 : MIo LA2 d2 F d6 st4 m5 c6 LA3 LBL2 errv5),
    forall (pe : Z),
    forall (c7 : vmc),
    forall (m7 : mem),
    forall (LA7 : list block),
    forall (errv7 : word),
    forall (p7 : bptr),
    forall (A7 : Z),
    forall (kk1 : word),
    forall (kk5 : word),
    forall (kk6 : word),
    forall (kk7 : word),
    forall (kk10 : word),
    forall (kk11 : word),
    forall (kk12 : word),
    forall (kk14 : word),
    forall (kk15 : word),
    forall (kk16 : word),
    forall (kk17 : word),
    forall (kk18 : word),
    forall (kk21 : word),
    forall (kk28 : word),
    forall (kk29 : word),
    forall (kk30 : word),
    forall (kk31 : word),
    forall (MIO7 : MIo LA2 d2 F d7 st7 m7 c7 LA7 LBL2 errv7),
    forall (PRV57 : presP F (winVP F) m5 m7),
    forall (FRK57 : ∀ (A0 : Z) (cs : list cell), rw_cells psegs m5 A0 cs → ac_sp F <= A0 → A0 + Z.of_nat (cells_size cs) <= ac_sp F + 520 → rw_cells psegs m7 A0 cs),
    forall (RP57 : rpres (ac_lb F ++ LA3 ++ LBL2) (ac_sp F) (vwin_al (ac_sp F + 520)) m5 m7),
    forall (UF7 : eok = false → d7 = d6 ∧ c7 = c6 ∧ LA7 = LA3 ∧ pe = 0 ∧ st7 = st4 ∧ m7 = m5),
    forall (UT7 : eok = true → d7 = zgrant d6 p7 (16 + em) ∧ c7 = zgrow_c c6 A7 (16 + em) ∧ LA7 = (p7, A7, 16 + em) :: LA3 ∧ pe = A7 + 16 ∧ rblock_range A7 (16 + em) ∧ d_live d6 + (16 + em) <= 4194304 ∧ rw_cells psegs m7 (A7 + 16) [CB (Z.to_nat em) (repeat (Z_to_bv 8 0) (Z.to_nat em))] ∧ em ≠ 0),
    forall (V7 : VAT psegs m7 (ac_sp F + P_V_OFF) c7),
    forall (REL7 : vm_rel hp (ac_pay F) (ac_cfg F) d7 c7),
    forall (WF7 : vm_wf d7),
    forall (BAND7 : PCONSTS_any F m7),
    forall (CH7 : arena_chain psegs m7 (mv_arena c7) (d_arena d7) LA7),
    forall (SCR7 : scratch_ok m7 d7 LA7),
    forall (HP7 : RHEAP st7 (ac_lb F ++ LA7 ++ LBL2) m7),
    forall (LR7 : PIN LA2 d2 m7 d7 (pws c7) LA7 LBL2),
    forall (AEF7 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m7 d7),
    forall (SO7 : stdout_file m7 (ps_so st7)),
    forall (PAY7 : bytes_at psegs m7 (ac_pay F) (to_bytes (d_prog d7))),
    forall (CFG7 : bytes_at psegs m7 (ac_cfg F) (to_bytes (d_cfg d7))),
    forall (ERR7 : rw_cells psegs m7 RERRNO [C4 errv7]),
    forall (UP7 : stdout_ptr_cells m7),
    forall (UR7 : prelro_cells0 m7),
    forall (MEMI7 : mem_inv psegs m7),
    forall (ST7 : stk psegs m7 (ac_lo F) (ac_sp F)),
    forall (AUX7 : rauxv_ok m7 (ac_ab F)),
    forall (K7P : d_prog d7 = d_prog d6),
    forall (K7C : d_cfg d7 = d_cfg d6),
    forall (K7PC : d_pc d7 = d_pc d6),
    forall (K7FE : d_fe d7 = d_fe d6),
    forall (K7H : d_h d7 = d_h d6),
    forall (K7T : d_t d7 = d_t d6),
    forall (K7B : d_blocks d7 = d_blocks d6),
    forall (PER7 : 0 <= pe < 2 ^ 64),
    forall (S647 : rw_cells psegs m7 (ac_sp F + 64) [C8 (Z_to_bv 64 w64); C8 (Z_to_bv 64 w72)]),
    forall (S2647 : rw_cells psegs m7 (ac_sp F + 264) [C8 (Z_to_bv 64 w264)]),
    forall (HN7 : rw_cells psegs m7 (ac_sp F + 280) [C8 (Z_to_bv 64 hnv)]),
    forall (PR07 : presP F (W18 F) m m7),
    forall (IB27 : ac_cfg F + zlength (d_cfg d7) <= ac_pay F),
    forall (IB37 : ac_pay F + zlength (d_prog d7) <= blk_addr (ac_buf F) + blk_size (ac_buf F)),
    let nm := (l1 + 256 * h1) mod 129 in
    forall (NMZ : Z.of_N nmN = nm),
    forall (NMN : nmN = Z.to_N nm),
    forall (nok : bool),
    forall (d8 : DS),
    forall (st8 : PState),
    forall (pn : Z),
    forall (c8 : vmc),
    forall (m8 : mem),
    forall (LA8 : list block),
    forall (errv8 : word),
    forall (p8 : bptr),
    forall (A8 : Z),
    forall (jj1 : word),
    forall (jj5 : word),
    forall (jj6 : word),
    forall (jj7 : word),
    forall (jj10 : word),
    forall (jj11 : word),
    forall (jj12 : word),
    forall (jj14 : word),
    forall (jj15 : word),
    forall (jj16 : word),
    forall (jj17 : word),
    forall (jj18 : word),
    forall (jj28 : word),
    forall (jj29 : word),
    forall (jj30 : word),
    forall (jj31 : word),
    forall (w64' : word),
    forall (w72' : word),
    forall (MIO8 : MIo LA2 d2 F d8 st8 m8 c8 LA8 LBL2 errv8),
    forall (PR78 : presP F (W18 F) m7 m8),
    forall (S648 : rw_cells psegs m8 (ac_sp F + 64) [C8 w64'; C8 w72']),
    forall (FRK78 : ∀ (A0 : Z) (cs : list cell), rw_cells psegs m7 A0 cs → ac_sp F + 80 <= A0 → A0 + Z.of_nat (cells_size cs) <= ac_sp F + 520 → rw_cells psegs m8 A0 cs),
    forall (BKT78 : ∀ (A0 : Z) (cs : list cell), rw_cells psegs m7 A0 cs → (∃ b : block, In b LA7 ∧ blk_addr b <= A0 ∧ A0 + Z.of_nat (cells_size cs) <= blk_addr b + blk_size b) → rw_cells psegs m8 A0 cs),
    forall (UF8 : nok = false → d8 = d7 ∧ c8 = c7 ∧ LA8 = LA7 ∧ pn = 0 ∧ st8 = st7 ∧ m8 = m7),
    forall (UT8 : nok = true → d8 = zgrant d7 p8 (16 + nm) ∧ c8 = zgrow_c c7 A8 (16 + nm) ∧ LA8 = (p8, A8, 16 + nm) :: LA7 ∧ pn = A8 + 16 ∧ rblock_range A8 (16 + nm) ∧ d_live d7 + (16 + nm) <= 4194304 ∧ rw_cells psegs m8 (A8 + 16) [CB (Z.to_nat nm) (repeat (Z_to_bv 8 0) (Z.to_nat nm))] ∧ nm ≠ 0),
    forall (V8 : VAT psegs m8 (ac_sp F + P_V_OFF) c8),
    forall (REL8 : vm_rel hp (ac_pay F) (ac_cfg F) d8 c8),
    forall (WF8 : vm_wf d8),
    forall (BAND8 : PCONSTS_any F m8),
    forall (CH8 : arena_chain psegs m8 (mv_arena c8) (d_arena d8) LA8),
    forall (SCR8 : scratch_ok m8 d8 LA8),
    forall (HP8 : RHEAP st8 (ac_lb F ++ LA8 ++ LBL2) m8),
    forall (LR8 : PIN LA2 d2 m8 d8 (pws c8) LA8 LBL2),
    forall (AEF8 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m8 d8),
    forall (SO8 : stdout_file m8 (ps_so st8)),
    forall (PAY8 : bytes_at psegs m8 (ac_pay F) (to_bytes (d_prog d8))),
    forall (CFG8 : bytes_at psegs m8 (ac_cfg F) (to_bytes (d_cfg d8))),
    forall (ERR8 : rw_cells psegs m8 RERRNO [C4 errv8]),
    forall (UP8 : stdout_ptr_cells m8),
    forall (UR8 : prelro_cells0 m8),
    forall (MEMI8 : mem_inv psegs m8),
    forall (ST8 : stk psegs m8 (ac_lo F) (ac_sp F)),
    forall (AUX8 : rauxv_ok m8 (ac_ab F)),
    forall (K8P : d_prog d8 = d_prog d7),
    forall (K8C : d_cfg d8 = d_cfg d7),
    forall (K8PC : d_pc d8 = d_pc d7),
    forall (K8FE : d_fe d8 = d_fe d7),
    forall (K8H : d_h d8 = d_h d7),
    forall (K8T : d_t d8 = d_t d7),
    forall (K8B : d_blocks d8 = d_blocks d7),
    forall (S2648 : rw_cells psegs m8 (ac_sp F + 264) [C8 (Z_to_bv 64 w264)]),
    forall (HN8 : rw_cells psegs m8 (ac_sp F + 280) [C8 (Z_to_bv 64 hnv)]),
    forall (PR08 : presP F (W18 F) m m8),
    forall (IB28 : ac_cfg F + zlength (d_cfg d8) <= ac_pay F),
    forall (IB38 : ac_pay F + zlength (d_prog d8) <= blk_addr (ac_buf F) + blk_size (ac_buf F)),
    implM psegs ((cok <- (if (cmN =? 0)%N then ret false else dsl_zalloc raw_malloc Lz cmN);; hid <- ZArmsGen.hd_new {| gzh_text := 0; gzh_time := 0; gzh_xflags := 0; gzh_os := 0; gzh_extra := if eok then Some (repeatN (Z.to_N em) 0) else None; gzh_extra_len := 0; gzh_extra_max := if eok then Z.of_N (Z.to_N em) else 0; gzh_name := if nok then Some (repeatN (Z.to_N nm) 0) else None; gzh_name_max := if nok then Z.of_N (Z.to_N nm) else 0; gzh_comment := if cok then Some (repeatN cmN 0) else None; gzh_comm_max := if cok then Z.of_N cmN else 0; gzh_hcrc := 0; gzh_done := 0 |};; ZArmsGen.ib_put hid {| ib_extra := gzh_extra {| gzh_text := 0; gzh_time := 0; gzh_xflags := 0; gzh_os := 0; gzh_extra := if eok then Some (repeatN (Z.to_N em) 0) else None; gzh_extra_len := 0; gzh_extra_max := if eok then Z.of_N (Z.to_N em) else 0; gzh_name := if nok then Some (repeatN (Z.to_N nm) 0) else None; gzh_name_max := if nok then Z.of_N (Z.to_N nm) else 0; gzh_comment := if cok then Some (repeatN cmN 0) else None; gzh_comm_max := if cok then Z.of_N cmN else 0; gzh_hcrc := 0; gzh_done := 0 |}; ib_name := gzh_name {| gzh_text := 0; gzh_time := 0; gzh_xflags := 0; gzh_os := 0; gzh_extra := if eok then Some (repeatN (Z.to_N em) 0) else None; gzh_extra_len := 0; gzh_extra_max := if eok then Z.of_N (Z.to_N em) else 0; gzh_name := if nok then Some (repeatN (Z.to_N nm) 0) else None; gzh_name_max := if nok then Z.of_N (Z.to_N nm) else 0; gzh_comment := if cok then Some (repeatN cmN 0) else None; gzh_comm_max := if cok then Z.of_N cmN else 0; gzh_hcrc := 0; gzh_done := 0 |}; ib_comm := gzh_comment {| gzh_text := 0; gzh_time := 0; gzh_xflags := 0; gzh_os := 0; gzh_extra := if eok then Some (repeatN (Z.to_N em) 0) else None; gzh_extra_len := 0; gzh_extra_max := if eok then Z.of_N (Z.to_N em) else 0; gzh_name := if nok then Some (repeatN (Z.to_N nm) 0) else None; gzh_name_max := if nok then Z.of_N (Z.to_N nm) else 0; gzh_comment := if cok then Some (repeatN cmN 0) else None; gzh_comm_max := if cok then Z.of_N cmN else 0; gzh_hcrc := 0; gzh_done := 0 |} |};;; (let '(st', rc0, h') := InflateApi2.inflateGetHeader_m ist hid {| gzh_text := 0; gzh_time := 0; gzh_xflags := 0; gzh_os := 0; gzh_extra := if eok then Some (repeatN (Z.to_N em) 0) else None; gzh_extra_len := 0; gzh_extra_max := if eok then Z.of_N (Z.to_N em) else 0; gzh_name := if nok then Some (repeatN (Z.to_N nm) 0) else None; gzh_name_max := if nok then Z.of_N (Z.to_N nm) else 0; gzh_comment := if cok then Some (repeatN cmN 0) else None; gzh_comm_max := if cok then Z.of_N cmN else 0; gzh_hcrc := 0; gzh_done := 0 |} in ZArmsGen.hd_put hid h';;; ZArmsGen.hstore slot K_INF (ZO_inf z st') hnv;;; znote ps_so set_so_ps (s "inf_header wb=" ++ sdecZ (WB_OF hnv) ++ s " emax=" ++ udecZ (if eok then Z.of_N (Z.to_N em) else 0) ++ s " nmax=" ++ udecZ (if nok then Z.of_N (Z.to_N nm) else 0) ++ s " cmax=" ++ udecZ (if cok then Z.of_N cmN else 0) ++ s " rc=" ++ sdecZ rc0 ++ nl);;; (if rc0 =? Z_OK then t <- tget;; tput (zt_set_ihdr t hid);;; ret DSL_OK else ret DSL_LIBERR))) d8) st8 (λ (r : Z * DS) (st' : PState) (ms' : machine_state), implM psegs (accountD (Z.of_N 18) r.1 r.2) st' (arm_postP librep hp F 18 d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms') (MS (mkR jj1 (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) jj5 jj6 jj7 (wz pv) (wz Ahd) jj10 jj11 jj12 (Z_to_bv 64 pe) jj14 jj15 jj16 jj17 jj18 (Z_to_bv 64 (Z.of_N 18)) (Z_to_bv 64 em) (Z_to_bv 64 P_IH_C129V) (Z_to_bv 64 l2) (Z_to_bv 64 (ac_sp F + P_VH_END)) (Z_to_bv 64 nm) (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 pn) (Z_to_bv 64 (256 * h2)) jj28 jj29 jj30 jj31) FR2 (Z_to_bv 64 P_IH_MOD2) fc2 None m8 (seg_rom psegs)).
  Proof.
    intros F d st ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s11 t3 t4 t5 t6 FR fc m AOK c MI scr SB0 hn0 hl SB1 loc SB2 DI ROOM NOK NLE NSK NB0 FRM LA LBL errv V REL WF BAND CH SCR HP LR ALLOCINJ SO PAY CFG IB1 IB2 IB3 ERR UP UR MEMI ST AUX A16 CE ALO AAB AB47 INB PKC RM1 RM2 RM3 hz1 hz2 whn HN0 SH2 w264 S264 s0a s0b w64 w72 S0A S64 m1 HN1 MU1 WM1 MI1 ST1 BAND1 V1 MC1 PR01 S2641 S641 LA1 LBL1 errv1 V1' REL1 WF1 BAND1' CH1 SCR1 HP1 LR1 AEF1 SO1 PAY1 CFG1 IB11 IB21 IB31 ERR1 UP1 UR1 MEMI1 ST1' AUX1 slot hnv z ist d2 st2 o0 o1 o2 q1 q2 q3 q4 q5 q6 q7 o3 o4 o5 o6 FR2 fc2 m2 c2 pv FRM2 MC2 PR2 DI2 MF2 HNC PVP SLT HNR NTH PWSL HN2 LA2 LBL2 errv2 V2 REL2 WF2 BAND2 CH2 SCR2 HP2 LR2 AEF2 SO2 PAY2 CFG2 IB12 IB22 IB32 ERR2 UP2 UR2 MEMI2 ST2 AUX2 WFC2 PRE2 PVR PC2 PR12 PR02 AF2 S2642 S642 PSCRof st4 pH Ahd m3 errv3 y5 y6 y7 z11 z14 z15 z16 z17 y28 y29 y30 y31 GP3 ZC3 BR3 LV3 c3 V3 d3 REL3 WF3 LA3 CH3 SCR3 HP3 LR3 QC3 MI3 ST3 ERR3 AUX3 SOE3 AEF3 SO3 PAY3 CFG3 UP3 UR3 FRK3 PRV3 RP3 BH1 BH2 BH3 BH4 BH5 G_ar G_h G_t G_bl G_pg G_cf G_sc G_an G_lv G_pc G_fe G_ob G_rg BAND3 PR03 S643 S2643 HN3 DI3 PC3 LR3p emN d4 nmN d5 cmN d6 WFC3 P PRE3 PTOP3 GR1 GR2 GR3 GR4 GR5 GRrest PB3 BB4 REL4 WF4 K34 E4P E4C E4F E4H E4T E4A E4B E4S E4N E4OB E4OW E4DG E4TE BB5 REL5 WF5 K45 E5P E5C E5F E5H E5T E5A E5B E5S E5N E5OB E5OW E5DG E5TE BB6 REL6 WF6 K56 E6P E6C E6F E6H E6T E6A E6B E6S E6N E6OB E6OW E6DG E6TE m5 l0 h0 l1 h1 l2 h2 r5a r5b r5c L0 H0 L1 H1 L2 H2 U0 U1 U2 c6 V5 PB5 MI5 MU35 WM35 EHV6 EAR6 REL6' ST5 BAND5 V5' MC5 errv5 V6 REL6'' WF6' BAND6 HP6 SCR6 CH6 LR6 AEF6 SO6 PAY6 CFG6 IB16 IB26 IB36 ERR6 UP6 UR6 MEMI6 ST6 AUX6 em EMZ EMN eok d7 st7 S645 S2645 HN5 QC5 PR35 PR05 MIO5 pe c7 m7 LA7 errv7 p7 A7 kk1 kk5 kk6 kk7 kk10 kk11 kk12 kk14 kk15 kk16 kk17 kk18 kk21 kk28 kk29 kk30 kk31 MIO7 PRV57 FRK57 RP57 UF7 UT7 V7 REL7 WF7 BAND7 CH7 SCR7 HP7 LR7 AEF7 SO7 PAY7 CFG7 ERR7 UP7 UR7 MEMI7 ST7 AUX7 K7P K7C K7PC K7FE K7H K7T K7B PER7 S647 S2647 HN7 PR07 IB27 IB37 nm NMZ NMN nok d8 st8 pn c8 m8 LA8 errv8 p8 A8 jj1 jj5 jj6 jj7 jj10 jj11 jj12 jj14 jj15 jj16 jj17 jj18 jj28 jj29 jj30 jj31 w64' w72' MIO8 PR78 S648 FRK78 BKT78 UF8 UT8 V8 REL8 WF8 BAND8 CH8 SCR8 HP8 LR8 AEF8 SO8 PAY8 CFG8 ERR8 UP8 UR8 MEMI8 ST8 AUX8 K8P K8C K8PC K8FE K8H K8T K8B S2648 HN8 PR08 IB28 IB38.
    pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    (* ==== cok <- (if cm = 0 then false else dsl_zalloc(cm)) (the site zic_site; the op spill at SPF+264 comes first) ==== *)
    unfold vr2IH, vr1IH in U2.
    assert (CMZ : Z.of_N cmN = (l2 + 256 * h2) mod 129) by (rewrite BB6, <- U2; reflexivity).
    assert (CMN : cmN = Z.to_N ((l2 + 256 * h2) mod 129)) by (rewrite <- CMZ, N2Z.id; reflexivity).
    rewrite CMN.
    eapply implMD_bind.
    { eapply (ZIC LA2 d2 F d8 st8 m8 c8 LA8 LBL2 errv8 l2 h2 ((l2 + 256 * h2) mod 129) pe (Z_to_bv 64 w264) FR2 fc2);
        first [ exact AOK| exact V8| exact REL8| exact WF8| exact BAND8| exact CH8| exact SCR8| exact HP8| exact LR8| exact AEF8| exact SO8| exact PAY8| exact CFG8
              | exact IB16| exact IB28| exact IB38| exact ERR8| exact UP8| exact UR8| exact MEMI8| exact AUX8| exact ST8| exact PER7| exact S2648| lia| reflexivity ]. }
    cbv beta. intros cok d9 st9 ms9 PO9.
    set (cm := (l2 + 256 * h2) mod 129) in *.
    (* the opened invariant moved across the op spill alone (the comment buffer's NO way) *)
    assert (MIOsp : forall m264, munch [(ac_sp F + 264, ac_sp F + 272)] m8 m264 -> wmono psegs m8 m264 -> mem_inv psegs m264 ->
                      exists errv', MIo LA2 d2 F d8 st8 m264 c8 LA8 LBL2 errv').
    { intros m264 MU WM MI'. exact (MIo_spill264 LA2 d2 F d8 st8 m8 m264 c8 LA8 LBL2 errv8 AOK MIO8 IB16 IB28 IB38 MU WM MI'). }
    (* ---- the two outcomes of the comment buffer's site as one description (cok stays symbolic below) ---- *)
    pose proof (ihdr_u9IH LA2 d2 F d8 st8 c8 LA8 LBL2 m8 errv8 cm h2 pe FR2 fc2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                  pH Ahd cok d9 st9 ms9 AOK BAND8 HP8 MIOsp PO9) as U9.
    clear PO9.
    hidg (destruct U9 as (pc & c9 & m9 & LA9 & errv9 & p9 & A9 & ii1 & ii5 & ii6 & ii7 & ii10 & ii11 & ii12 & ii14 & ii15 & ii16 & ii17 & ii18 & ii19
                    & ii27 & ii28 & ii29 & ii30 & ii31 & -> & MIO9 & PR89 & S2649 & FRK89 & BKT89 & UF9 & UT9)).
    hidg (pose proof MIO9 as (V9 & REL9 & WF9 & BAND9 & CH9 & SCR9 & HP9 & LR9 & AEF9 & SO9 & PAY9 & CFG9 & ERR9 & UP9 & UR9 & MEMI9 & ST9 & AUX9)).
    assert (K89 : d_prog d9 = d_prog d8 /\ d_cfg d9 = d_cfg d8 /\ d_pc d9 = d_pc d8 /\ d_fe d9 = d_fe d8
                  /\ d_h d9 = d_h d8 /\ d_t d9 = d_t d8 /\ d_blocks d9 = d_blocks d8).
    { destruct cok.
      - destruct (UT9 eq_refl) as (-> & _).
        pose proof (zgrant_fields d8 p9 (16 + cm)) as (Z1 & Z2 & Z3 & Z4 & Z5 & Z6 & Z7 & Z8 & Z9 & Z10 & Z11 & Z12 & Z13).
        repeat split; assumption.
      - destruct (UF9 eq_refl) as (-> & _). repeat split; reflexivity. }
    hidg (destruct K89 as (K9P & K9C & K9PC & K9FE & K9H & K9T & K9B)).
    assert (HN9 : rw_cells psegs m9 (ac_sp F + 280) [C8 (Z_to_bv 64 hnv)]) by (apply (FRK89 _ _ HN8); [lia| right; lia| cbn; lia]).
    assert (S649 : rw_cells psegs m9 (ac_sp F + 64) [C8 w64'; C8 w72']) by (apply (FRK89 _ _ S648); [lia| left; cbn; lia| cbn; lia]).
    assert (PR09 : presP F (W18 F) m m9) by (eapply presP_trans; [exact PR08| exact PR89]).
    assert (IB29 : ac_cfg F + zlength (d_cfg d9) <= ac_pay F) by (rewrite K9C; exact IB28).
    assert (IB39 : ac_pay F + zlength (d_prog d9) <= blk_addr (ac_buf F) + blk_size (ac_buf F)) by (rewrite K9P; exact IB38).
    (* ---- the arena lists of the three buffer sites, uniformly ---- *)
    assert (E7 : LA7 = (if eok then [(p7, A7, 16 + em)] else []) ++ LA3).
    { destruct eok; [destruct (UT7 eq_refl) as (_ & _ & -> & _); reflexivity| destruct (UF7 eq_refl) as (_ & _ & -> & _); reflexivity]. }
    assert (E8 : LA8 = (if nok then [(p8, A8, 16 + nm)] else []) ++ LA7).
    { destruct nok; [destruct (UT8 eq_refl) as (_ & _ & -> & _); reflexivity| destruct (UF8 eq_refl) as (_ & _ & -> & _); reflexivity]. }
    assert (E9 : LA9 = (if cok then [(p9, A9, 16 + cm)] else []) ++ LA8).
    { destruct cok; [destruct (UT9 eq_refl) as (_ & _ & -> & _); reflexivity| destruct (UF9 eq_refl) as (_ & _ & -> & _); reflexivity]. }
    assert (PNR : 0 <= pn < 2^64).
    { destruct nok.
      - destruct (UT8 eq_refl) as (_ & _ & _ & -> & (B1 & B2 & B3 & B4 & B5) & _). clear - B1 B3 B4 AH. lia.
      - destruct (UF8 eq_refl) as (_ & _ & _ & -> & _). lia. }
    assert (PCR : 0 <= pc < 2^64).
    { destruct cok.
      - destruct (UT9 eq_refl) as (_ & _ & _ & -> & (B1 & B2 & B3 & B4 & B5) & _). clear - B1 B3 B4 AH. lia.
      - destruct (UF9 eq_refl) as (_ & _ & _ & -> & _). lia. }
    assert (EMR : 0 <= em < 257) by (subst em; apply Z.mod_pos_bound; lia).
    assert (NMR : 0 <= nm < 129) by (subst nm; apply Z.mod_pos_bound; lia).
    assert (CMR : 0 <= cm < 129) by (subst cm; apply Z.mod_pos_bound; lia).
    (* ---- the header block's zeros, m5 -> m7 -> m8 -> m9 ---- *)
    assert (QC9 : rw_cells psegs m9 (Ahd + 16) [CB (Z.to_nat 80) (repeat (Z_to_bv 8 0) (Z.to_nat 80))]).
    { assert (QC7 : rw_cells psegs m7 (Ahd + 16) [CB (Z.to_nat 80) (repeat (Z_to_bv 8 0) (Z.to_nat 80))]).
      { eapply rpres_rw_cells; [exact RP57| exact QC5| right; right; exists (pH, Ahd, 16 + 80); split; [apply in_or_app; right; apply in_or_app; left; left; reflexivity| cbn; lia]|].
        intros a Ha X. unfold vwin_al in X. cbn in Ha. clear - Ha X BH4 CE ALO AL. lia. }
      apply BKT89; [apply BKT78; [exact QC7| exists (pH, Ahd, 16 + 80); split; [rewrite E7; apply in_or_app; right; left; reflexivity| cbn; lia]]|].
      exists (pH, Ahd, 16 + 80). split; [rewrite E8, E7; apply in_or_app; right; apply in_or_app; right; left; reflexivity| cbn; lia]. }
    change (Z.to_nat 80) with 80%nat in QC9.
    (* ---- the D-states from d3 to d9: dinv, and the frame count from d (11-15 l.1365-1398) ---- *)
    pose proof (PA_a26.boundedD_prstep 256 d3) as PS4. fold d4 in PS4.
    pose proof (prstep_dinv _ _ PS4 PC3 DI3) as DI4. pose proof (prstep_mf _ _ PS4 PC3) as MF34.
    assert (PC4 : d_pc d4 <= d_fe d4) by (pose proof (mf_pc _ _ _ MF34) as Q1; pose proof (mf_fe _ _ _ MF34) as Q2; clear - Q1 Q2; lia).
    pose proof (PA_a26.boundedD_prstep 128 d4) as PS5. fold d5 in PS5.
    pose proof (prstep_dinv _ _ PS5 PC4 DI4) as DI5. pose proof (prstep_mf _ _ PS5 PC4) as MF45.
    assert (PC5 : d_pc d5 <= d_fe d5) by (pose proof (mf_pc _ _ _ MF45) as Q1; pose proof (mf_fe _ _ _ MF45) as Q2; clear - Q1 Q2; lia).
    pose proof (PA_a26.boundedD_prstep 128 d5) as PS6. fold d6 in PS6.
    pose proof (prstep_dinv _ _ PS6 PC5 DI5) as DI6. pose proof (prstep_mf _ _ PS6 PC5) as MF56.
    assert (PC6 : d_pc d6 <= d_fe d6) by (pose proof (mf_pc _ _ _ MF56) as Q1; pose proof (mf_fe _ _ _ MF56) as Q2; clear - Q1 Q2; lia).
    assert (DM7 : dinv d7 /\ mf 0 d6 d7).
    { destruct eok.
      - destruct (UT7 eq_refl) as (-> & _ & _ & _ & _ & LV & _).
        split; [apply zgrant_dinv; [exact DI6| clear - EMR; lia| exact LV]| apply zgrant_mf; exact PC6].
      - destruct (UF7 eq_refl) as (-> & _). split; [exact DI6| apply mf_refl; [clear; lia| exact PC6]]. }
    destruct DM7 as [DI7 MF67].
    assert (PC7 : d_pc d7 <= d_fe d7) by (pose proof (mf_pc _ _ _ MF67) as Q1; pose proof (mf_fe _ _ _ MF67) as Q2; clear - Q1 Q2; lia).
    assert (DM8 : dinv d8 /\ mf 0 d7 d8).
    { destruct nok.
      - destruct (UT8 eq_refl) as (-> & _ & _ & _ & _ & LV & _).
        split; [apply zgrant_dinv; [exact DI7| clear - NMR; lia| exact LV]| apply zgrant_mf; exact PC7].
      - destruct (UF8 eq_refl) as (-> & _). split; [exact DI7| apply mf_refl; [clear; lia| exact PC7]]. }
    destruct DM8 as [DI8 MF78].
    assert (PC8 : d_pc d8 <= d_fe d8) by (pose proof (mf_pc _ _ _ MF78) as Q1; pose proof (mf_fe _ _ _ MF78) as Q2; clear - Q1 Q2; lia).
    assert (DM9 : dinv d9 /\ mf 0 d8 d9).
    { destruct cok.
      - destruct (UT9 eq_refl) as (-> & _ & _ & _ & _ & LV & _).
        split; [apply zgrant_dinv; [exact DI8| clear - CMR; lia| exact LV]| apply zgrant_mf; exact PC8].
      - destruct (UF9 eq_refl) as (-> & _). split; [exact DI8| apply mf_refl; [clear; lia| exact PC8]]. }
    destruct DM9 as [DI9 MF89].
    assert (MF23 : mf 0 d2 d3) by (subst d3; apply zgrant_mf; exact PC2).
    assert (MF09 : mf 1 d d9).
    { replace 1 with (1 + 0 + 0 + 0 + 0 + 0 + 0 + 0) by reflexivity.
      repeat (eapply mf_trans; [| eassumption| clear; lia| clear; lia]). exact MF2. }
    (* ==== target_run+0x38d4: the header's fields ; inflateGetHeader(V's stream, H + 16) (oih_s11) ==== *)
    apply implM_prefix'.
    eapply (oih_s11 _ (ac_sp F) Ahd pv pe pn pc em nm cm m9 FR2 fc2);
      [ clear - CE AL ALO; lia | clear - ALO AAB AB47; lia | clear - BH1; lia | clear - BH4 AH; lia | exact PVR | exact PER7 | exact PNR | exact PCR
      | clear - EMR; lia | clear - NMR; lia | clear - CMR; lia | exact MEMI9 | exact QC9 | ].
    intros m10 emx nmx cmx EMX NMX CMX HC10 MU910 WM910 MI10. apply evt_done.
    (* ---- the three caps the machine stored are the model's ---- *)
    assert (EMXe : emx = (if eok then Z.of_N (Z.to_N em) else 0)).
    { rewrite EMX. destruct eok.
      - destruct (UT7 eq_refl) as (_ & _ & _ & -> & (B1 & _) & _). rewrite Z2N.id by (clear - EMR; lia).
        replace (A7 + 16 =? 0) with false by (symmetry; apply Z.eqb_neq; clear - B1; lia). reflexivity.
      - destruct (UF7 eq_refl) as (_ & _ & _ & -> & _). reflexivity. }
    assert (NMXe : nmx = (if nok then Z.of_N (Z.to_N nm) else 0)).
    { rewrite NMX. destruct nok.
      - destruct (UT8 eq_refl) as (_ & _ & _ & -> & (B1 & _) & _). rewrite Z2N.id by (clear - NMR; lia).
        replace (A8 + 16 =? 0) with false by (symmetry; apply Z.eqb_neq; clear - B1; lia). reflexivity.
      - destruct (UF8 eq_refl) as (_ & _ & _ & -> & _). reflexivity. }
    assert (CMXe : cmx = (if cok then Z.of_N (Z.to_N cm) else 0)).
    { rewrite CMX. destruct cok.
      - destruct (UT9 eq_refl) as (_ & _ & _ & -> & (B1 & _) & _). rewrite Z2N.id by (clear - CMR; lia).
        replace (A9 + 16 =? 0) with false by (symmetry; apply Z.eqb_neq; clear - B1; lia). reflexivity.
      - destruct (UF9 eq_refl) as (_ & _ & _ & -> & _). reflexivity. }
    cbv zeta.
    set (hh := mkGZH 0 0 0 0 (if eok then Some (repeatN (Z.to_N em) 0) else None) 0 (if eok then Z.of_N (Z.to_N em) else 0)
                     (if nok then Some (repeatN (Z.to_N nm) 0) else None) (if nok then Z.of_N (Z.to_N nm) else 0)
                     (if cok then Some (repeatN (Z.to_N cm) 0) else None) (if cok then Z.of_N (Z.to_N cm) else 0) 0 0).
    (* ---- the arena: the arm's four grants [pre] before the list of before them ---- *)
    set (pre := (if cok then [(p9, A9, 16 + cm)] else []) ++ (if nok then [(p8, A8, 16 + nm)] else [])
                ++ (if eok then [(p7, A7, 16 + em)] else []) ++ [(pH, Ahd, 16 + 80)]).
    assert (ELA9 : LA9 = pre ++ LA2) by (rewrite E9, E8, E7; subst pre LA3; rewrite <- !app_assoc; reflexivity).
    assert (HBpre : In (pH, Ahd, 16 + 80) pre).
    { subst pre. apply in_or_app; right; apply in_or_app; right; apply in_or_app; right; left; reflexivity. }
    rewrite ELA9 in MIO9.
    pose proof (MIo_hdrstore LA2 d2 F d9 st9 m9 m10 c9 pre LBL2 errv9 (pH, Ahd, 16 + 80) AOK MIO9 HBpre eq_refl IB16 IB29 IB39 MU910 WM910 MI10)
      as MIO10.
    hidg (pose proof MIO10 as (V10 & REL10 & WF10 & BAND10 & CH10 & SCR10 & HP10 & LR10 & AEF10 & SO10 & PAY10 & CFG10 & ERR10 & UP10 & UR10 & MEMI10 & ST10 & AUX10)).
    hidg (destruct LR10 as (pre' & EPRE & EAR10 & EH10 & ET10 & EB10 & LRb10)).
    apply app_inv_tail in EPRE. subst pre'.
    assert (HBIN : In (pH, Ahd, 16 + 80) (ac_lb F ++ (pre ++ LA2) ++ LBL2)).
    { apply in_or_app; right; apply in_or_app; left. apply in_or_app; left. exact HBpre. }
    (* the buffers' zeros, from their grants to m10 (the header's field stores lie in another block) *)
    assert (T910 : forall b A0 cs, In b (ac_lb F ++ (pre ++ LA2) ++ LBL2) -> b <> (pH, Ahd, 16 + 80) -> blk_addr b <= A0 ->
                   A0 + Z.of_nat (cells_size cs) <= blk_addr b + blk_size b -> rw_cells psegs m9 A0 cs -> rw_cells psegs m10 A0 cs).
    { intros b A0 cs Hb NE B1 B2 H.
      assert (NI : blk_id b <> blk_id (pH, Ahd, 16 + 80)).
      { intros E. apply NE. exact (nodup_map_inj blk_id _ b _ (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP10) Hb HBIN E). }
      pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP10 Hb HBIN NI) as DJ. cbn [blk_addr blk_size fst snd] in DJ.
      eapply rw_cells_transport; [exact H| exact MU910| exact WM910|]. cbn. clear - B1 B2 DJ. lia. }
    (* ---- the buffer blocks apart from the header block and from each other (RHEAP's ids, at each grant) ---- *)
    assert (DEH : eok = true -> (p7, A7, 16 + em) <> (pH, Ahd, 16 + 80)).
    { intros ET. destruct (UT7 ET) as (_ & _ & ELA7 & _).
      apply (head_ne_IH st7 (ac_lb F) LA3 LBL2 m7); [rewrite <- ELA7; exact HP7| left; reflexivity]. }
    assert (DNH : nok = true -> (p8, A8, 16 + nm) <> (pH, Ahd, 16 + 80)).
    { intros NT. destruct (UT8 NT) as (_ & _ & ELA8 & _).
      apply (head_ne_IH st8 (ac_lb F) LA7 LBL2 m8); [rewrite <- ELA8; exact HP8| rewrite E7; apply in_or_app; right; left; reflexivity]. }
    assert (DNE : nok = true -> eok = true -> (p8, A8, 16 + nm) <> (p7, A7, 16 + em)).
    { intros NT ET. destruct (UT8 NT) as (_ & _ & ELA8 & _).
      apply (head_ne_IH st8 (ac_lb F) LA7 LBL2 m8); [rewrite <- ELA8; exact HP8| rewrite E7, ET; simpl; left; reflexivity]. }
    assert (DCH : cok = true -> (p9, A9, 16 + cm) <> (pH, Ahd, 16 + 80)).
    { intros CT. destruct (UT9 CT) as (_ & _ & ELA9' & _).
      apply (head_ne_IH st9 (ac_lb F) LA8 LBL2 m9); [rewrite <- ELA9'; exact HP9| ].
      rewrite E8, E7. apply in_or_app; right; apply in_or_app; right; left; reflexivity. }
    assert (DCE : cok = true -> eok = true -> (p9, A9, 16 + cm) <> (p7, A7, 16 + em)).
    { intros CT ET. destruct (UT9 CT) as (_ & _ & ELA9' & _).
      apply (head_ne_IH st9 (ac_lb F) LA8 LBL2 m9); [rewrite <- ELA9'; exact HP9|].
      rewrite E8, E7, ET. apply in_or_app; right. simpl. left; reflexivity. }
    assert (DCN : cok = true -> nok = true -> (p9, A9, 16 + cm) <> (p8, A8, 16 + nm)).
    { intros CT NT. destruct (UT9 CT) as (_ & _ & ELA9' & _).
      apply (head_ne_IH st9 (ac_lb F) LA8 LBL2 m9); [rewrite <- ELA9'; exact HP9|].
      rewrite E8, NT. simpl. left; reflexivity. }
    (* ==== the model: hid <- hd_new hh ; ib_put hid (hh's buffers) ; the call's model ; hd_put ; hstore ==== *)
    apply implMD_hd_newIH. cbv beta.
    apply implMD_ib_putIH. cbv beta.
    destruct (InflateApi2.inflateGetHeader_m ist (zt_next_hid (d_t d9)) hh) as [[ist' rcv] h'] eqn:EGH.
    apply implMD_hd_putIH. unfold ZArmsGen.hstore. apply implMD_modify_bind. cbv beta.
    (* ---- the model's state after the site's steps is the site's infhdr_d ---- *)
    lazymatch goal with |- implM _ (_ ?D) _ _ _ => assert (ED11 : infhdr_d d9 hh slot z ist hnv = D) end.
    { unfold infhdr_d, infhdr_call, infhdr_t2, infhdr_hid, infhdr_view.
      change (fst (zt_new_head (d_t d9) hh)) with (zt_next_hid (d_t d9)). rewrite EGH. reflexivity. }
    rewrite <- ED11.
    assert (ERC : infhdr_rc d9 hh ist = rcv).
    { unfold infhdr_rc, infhdr_call, infhdr_hid. change (fst (zt_new_head (d_t d9) hh)) with (zt_next_hid (d_t d9)). rewrite EGH. reflexivity. }
    (* ---- the site's premises that need work ---- *)
    assert (EPW : pws c9 = pws c2).
    { assert (E98 : mv_h c9 = mv_h c8) by (destruct cok; [destruct (UT9 eq_refl) as (_ & -> & _); reflexivity| destruct (UF9 eq_refl) as (_ & -> & _); reflexivity]).
      assert (E87 : mv_h c8 = mv_h c7) by (destruct nok; [destruct (UT8 eq_refl) as (_ & -> & _); reflexivity| destruct (UF8 eq_refl) as (_ & -> & _); reflexivity]).
      assert (E76 : mv_h c7 = mv_h c6) by (destruct eok; [destruct (UT7 eq_refl) as (_ & -> & _); reflexivity| destruct (UF7 eq_refl) as (_ & -> & _); reflexivity]).
      unfold pws. rewrite E98, E87, E76, EHV6. reflexivity. }
    assert (PWSL9 : nthN slot (pws c9) 0 = pv) by (rewrite EPW; exact PWSL).
    assert (NTH9 : nthN slot (d_h d9) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |}) by (rewrite EH10; exact NTH).
    assert (HCO : hdr_cellsO m10 (blk_addr (pH, Ahd, 16 + 80) + 16) hh pe pn pc).
    { cbn [blk_addr fst snd]. apply hdrO_of_hcellsIH; try reflexivity.
      subst hh. cbn [gzh_extra_max gzh_name_max gzh_comm_max]. rewrite <- EMXe, <- NMXe, <- CMXe. exact HC10. }
    assert (FITS : hdr_fitsO hh).
    { unfold hdr_fitsO. subst hh.
      cbn [gzh_time gzh_extra_len gzh_extra_max gzh_name_max gzh_comm_max gzh_text gzh_xflags gzh_os gzh_hcrc gzh_done].
      clear - EMR NMR CMR.
      destruct eok, nok, cok; rewrite ?Z2N.id by lia; repeat split; lia. }
    assert (MXE : infhdr_max_ok (gzh_extra hh) (gzh_extra_max hh)).
    { subst hh. cbn [gzh_extra gzh_extra_max]. unfold infhdr_max_ok. destruct eok; [| reflexivity].
      destruct (UT7 eq_refl) as (_ & _ & _ & _ & _ & _ & _ & EM0x).
      destruct (zeros_repeatN_IH em ltac:(clear - EMR; lia)) as [ZLn _]. rewrite ZLn, Z2Nat.id, Z2N.id by (clear - EMR; lia).
      first [reflexivity| split; [reflexivity| clear - EMR EM0x; lia]]. }
    assert (MXN : infhdr_max_ok (gzh_name hh) (gzh_name_max hh)).
    { subst hh. cbn [gzh_name gzh_name_max]. unfold infhdr_max_ok. destruct nok; [| reflexivity].
      destruct (UT8 eq_refl) as (_ & _ & _ & _ & _ & _ & _ & NM0x).
      destruct (zeros_repeatN_IH nm ltac:(clear - NMR; lia)) as [ZLn _]. rewrite ZLn, Z2Nat.id, Z2N.id by (clear - NMR; lia).
      first [reflexivity| split; [reflexivity| clear - NMR NM0x; lia]]. }
    assert (MXC : infhdr_max_ok (gzh_comment hh) (gzh_comm_max hh)).
    { subst hh. cbn [gzh_comment gzh_comm_max]. unfold infhdr_max_ok. destruct cok; [| reflexivity].
      destruct (UT9 eq_refl) as (_ & _ & _ & _ & _ & _ & _ & CM0x).
      destruct (zeros_repeatN_IH cm ltac:(clear - CMR; lia)) as [ZLn _]. rewrite ZLn, Z2Nat.id, Z2N.id by (clear - CMR; lia).
      first [reflexivity| split; [reflexivity| clear - CMR CM0x; lia]]. }
    assert (HBE : hbufO m10 pre (gzh_extra hh) (p7, A7, 16 + em) pe).
    { subst hh. cbn [gzh_extra]. unfold hbufO. destruct eok.
      - destruct (UT7 eq_refl) as (_ & _ & _ & -> & _ & _ & Z7 & _).
        destruct (zeros_repeatN_IH em ltac:(clear - EMR; lia)) as [ZLn ZMp]. rewrite ZLn, ZMp.
        split; [subst pre; apply in_or_app; right; apply in_or_app; right; apply in_or_app; left; left; reflexivity|].
        split; [reflexivity|]. split; [cbn [blk_size snd]; clear - EMR; lia|].
        split; [| split; [apply bytes_repeatN_IH| clear - EMR; lia]].
        apply (T910 (p7, A7, 16 + em)); [| exact (DEH eq_refl)| cbn; clear - EMR; lia| cbn [cells_size csize blk_addr blk_size fst snd]; clear - EMR; lia|].
        { apply in_or_app; right; apply in_or_app; left; apply in_or_app; left.
          subst pre. apply in_or_app; right; apply in_or_app; right; apply in_or_app; left; left; reflexivity. }
        apply BKT89; [apply BKT78; [exact Z7| exists (p7, A7, 16 + em); split; [rewrite E7; left; reflexivity| cbn [cells_size csize blk_addr blk_size fst snd]; clear - EMR; lia]]|].
        exists (p7, A7, 16 + em). split; [rewrite E8, E7; apply in_or_app; right; left; reflexivity| cbn [cells_size csize blk_addr blk_size fst snd]; clear - EMR; lia].
      - destruct (UF7 eq_refl) as (_ & _ & _ & -> & _). reflexivity. }
    assert (HBN : hbufO m10 pre (gzh_name hh) (p8, A8, 16 + nm) pn).
    { subst hh. cbn [gzh_name]. unfold hbufO. destruct nok.
      - destruct (UT8 eq_refl) as (_ & _ & _ & -> & _ & _ & Z8 & _).
        destruct (zeros_repeatN_IH nm ltac:(clear - NMR; lia)) as [ZLn ZMp]. rewrite ZLn, ZMp.
        split; [subst pre; apply in_or_app; right; apply in_or_app; left; left; reflexivity|].
        split; [reflexivity|]. split; [cbn [blk_size snd]; clear - NMR; lia|].
        split; [| split; [apply bytes_repeatN_IH| clear - NMR; lia]].
        apply (T910 (p8, A8, 16 + nm)); [| exact (DNH eq_refl)| cbn; clear - NMR; lia| cbn [cells_size csize blk_addr blk_size fst snd]; clear - NMR; lia|].
        { apply in_or_app; right; apply in_or_app; left; apply in_or_app; left.
          subst pre. apply in_or_app; right; apply in_or_app; left; left; reflexivity. }
        apply BKT89; [exact Z8|].
        exists (p8, A8, 16 + nm). split; [rewrite E8; left; reflexivity| cbn [cells_size csize blk_addr blk_size fst snd]; clear - NMR; lia].
      - destruct (UF8 eq_refl) as (_ & _ & _ & -> & _). reflexivity. }
    assert (HBC : hbufO m10 pre (gzh_comment hh) (p9, A9, 16 + cm) pc).
    { subst hh. cbn [gzh_comment]. unfold hbufO. destruct cok.
      - destruct (UT9 eq_refl) as (_ & _ & _ & -> & _ & _ & Z9 & _).
        destruct (zeros_repeatN_IH cm ltac:(clear - CMR; lia)) as [ZLn ZMp]. rewrite ZLn, ZMp.
        split; [subst pre; left; reflexivity|].
        split; [reflexivity|]. split; [cbn [blk_size snd]; clear - CMR; lia|].
        split; [| split; [apply bytes_repeatN_IH| clear - CMR; lia]].
        apply (T910 (p9, A9, 16 + cm)); [| exact (DCH eq_refl)| cbn; clear - CMR; lia| cbn [cells_size csize blk_addr blk_size fst snd]; clear - CMR; lia| exact Z9].
        apply in_or_app; right; apply in_or_app; left; apply in_or_app; left. subst pre. left; reflexivity.
      - destruct (UF9 eq_refl) as (_ & _ & _ & -> & _). reflexivity. }
    assert (DS1 : gzh_extra hh <> None -> (p7, A7, 16 + em) <> (pH, Ahd, 16 + 80)).
    { subst hh. cbn [gzh_extra]. destruct eok; [intros _; exact (DEH eq_refl)| intros X; exfalso; apply X; reflexivity]. }
    assert (DS2 : gzh_name hh <> None -> (p8, A8, 16 + nm) <> (pH, Ahd, 16 + 80)
                  /\ (gzh_extra hh <> None -> (p8, A8, 16 + nm) <> (p7, A7, 16 + em))).
    { subst hh. cbn [gzh_extra gzh_name]. destruct nok; [| intros X; exfalso; apply X; reflexivity].
      intros _. split; [exact (DNH eq_refl)|]. destruct eok; [intros _; exact (DNE eq_refl eq_refl)| intros X; exfalso; apply X; reflexivity]. }
    assert (DS3 : gzh_comment hh <> None -> (p9, A9, 16 + cm) <> (pH, Ahd, 16 + 80)
                  /\ (gzh_extra hh <> None -> (p9, A9, 16 + cm) <> (p7, A7, 16 + em))
                  /\ (gzh_name hh <> None -> (p9, A9, 16 + cm) <> (p8, A8, 16 + nm))).
    { subst hh. cbn [gzh_extra gzh_name gzh_comment]. destruct cok; [| intros X; exfalso; apply X; reflexivity].
      intros _. split; [exact (DCH eq_refl)|]. split.
      - destruct eok; [intros _; exact (DCE eq_refl eq_refl)| intros X; exfalso; apply X; reflexivity].
      - destruct nok; [intros _; exact (DCN eq_refl eq_refl)| intros X; exfalso; apply X; reflexivity]. }
    assert (EVR : bv_unsigned (Z_to_bv 64 P_IH_RET_GH) mod 2 = 0) by (unfold P_IH_RET_GH; vm_compute; reflexivity).
    pose proof (infhdr_siteO_r2 F d9 d2 st9 m10 c9 LA2 pre LBL2 errv9 hh (pH, Ahd, 16 + 80) (p7, A7, 16 + em) (p8, A8, 16 + nm)
                  (p9, A9, 16 + cm) pe pn pc slot z ist hnv (Z_to_bv 64 P_IH_RET_GH) ii5 ii6 ii7 (Z_to_bv 64 pv) (Z_to_bv 64 pe)
                  ii12 (Z_to_bv 64 pe) ii14 ii15 ii16 ii17 (Z_to_bv 64 (Ahd + 16)) (Z_to_bv 64 emx) (Z_to_bv 64 nmx) (Z_to_bv 64 cmx)
                  (Z_to_bv 64 pc) (Z_to_bv 64 (ac_sp F + P_VH_END)) (Z_to_bv 64 nm) (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 pn)
                  ii27 ii28 ii29 ii30 ii31 FR2 fc2
                  AOK V10 REL10 WF10 BAND10 CH10 SCR10 HP10 EAR10 EH10 ET10 EB10 LRb10 AEF10 SO10 PAY10 CFG10 IB16 IB29 IB39
                  ERR10 UP10 UR10 MEMI10 ST10 AUX10 DI9 SLT NTH9 HBpre eq_refl HCO FITS eq_refl MXE MXN MXC HBE HBN HBC DS1 DS2 DS3
                  EVR FRM2) as SITE11.
    rewrite PWSL9 in SITE11. cbn [blk_addr fst] in SITE11.
    apply implM_prefix'. eapply evt_cut; [exact SITE11|]. clear SITE11.
    intros ms11 PO11.
    hidg (destruct PO11 as (u0 & u1 & u2 & u11 & u12 & u13 & u14 & u15 & u16 & u17 & u28 & u29 & u30 & u31 & fc11 & m11 & Pq
                      & -> & FRM11 & RCR & LRF & LRV & PLR & IHL & HID & MC11 & DI11 & PR1011 & KEEP11 & HC11)).
    rewrite (ret_pc_even P_IH_RET_GH) by (unfold P_IH_RET_GH; cbn; lia).
    rewrite ERC in RCR |- *.
    (* ---- the frame words across the header stores (m9 -> m10) and the call (m10 -> m11) ---- *)
    assert (T910s : forall A0 cs, rw_cells psegs m9 A0 cs -> ac_sp F <= A0 -> rw_cells psegs m10 A0 cs).
    { intros A0 cs H HA0. eapply rw_cells_transport; [exact H| exact MU910| exact WM910| cbn; clear - HA0 BH4 CE ALO AL; lia]. }
    assert (T1011s : forall A0 cs, rw_cells psegs m10 A0 cs -> ac_sp F <= A0 -> A0 + Z.of_nat (cells_size cs) <= ac_sp F + 520 ->
                     rw_cells psegs m11 A0 cs).
    { intros A0 cs H HA0 HB0. eapply (rw_cells_presP_keepO F (winVP F) m10 m11); [exact H| exact PR1011| exact HA0| clear - HB0 ALO AAB AB47; lia|].
      intros a Ha X. unfold winVP, P_V_OFF in X. clear - Ha X HB0. lia. }
    assert (HN11 : rw_cells psegs m11 (ac_sp F + 280) [C8 (Z_to_bv 64 hnv)]) by (apply T1011s; [apply T910s; [exact HN9| lia]| lia| cbn; lia]).
    assert (S26411 : rw_cells psegs m11 (ac_sp F + 264) [C8 (Z_to_bv 64 (Z.of_N 18))]) by (apply T1011s; [apply T910s; [exact S2649| lia]| lia| cbn; lia]).
    assert (S6411 : rw_cells psegs m11 (ac_sp F + 64) [C8 w64'; C8 w72']) by (apply T1011s; [apply T910s; [exact S649| lia]| lia| cbn; lia]).
    assert (PR910 : presP F (W18 F) m9 m10).
    { pose proof HP9 as HP9'. rewrite ELA9, <- app_assoc in HP9'.
      eapply (presP_blkIH F st9 (pre ++ LA2 ++ LBL2) (pH, Ahd, 16 + 80) m9 m10 (W18 F) (Ahd + 16) 80);
        [exact AOK| exact HP9'| apply in_or_app; left; exact HBpre| cbn; lia| cbn; lia| replace (Ahd + 16 + 80) with (Ahd + 96) by lia; exact MU910| exact WM910]. }
    assert (PR011 : presP F (W18 F) m m11).
    { eapply presP_trans; [exact PR09|]. eapply presP_trans; [exact PR910|].
      eapply presP_weakenO; [| exact PR1011]. intros a X. left. exact X. }
    (* ==== target_run+0x3924: the header line (oih_s12, then note_siteG_r2 at P, sp = SPF, frame []) ==== *)
    rewrite <- EMXe, <- NMXe, <- CMXe.
    assert (EXR : 0 <= emx < 2^32) by (rewrite EMXe; destruct eok; rewrite ?Z2N.id by (clear - EMR; lia); clear - EMR; lia).
    assert (NXR : 0 <= nmx < 2^32) by (rewrite NMXe; destruct nok; rewrite ?Z2N.id by (clear - NMR; lia); clear - NMR; lia).
    assert (CXR : 0 <= cmx < 2^32) by (rewrite CMXe; destruct cok; rewrite ?Z2N.id by (clear - CMR; lia); clear - CMR; lia).
    set (d11 := infhdr_d d9 hh slot z ist hnv) in *.
    assert (MF011 : mf 1 d d11).
    { replace 1 with (1 + 0) by reflexivity. eapply mf_trans; [exact MF09| subst d11; eapply mf_infhdr_dIH; exact MF09| clear; lia| clear; lia]. }
    pose proof (mf_out_bytes _ _ _ MF011) as OBX.
    assert (OB11 : d_out_bytes d11 + 239 < 2^63) by (clear - OBX RM3; lia).
    assert (EHE : gzh_extra_max hh = emx) by (rewrite EMXe; reflexivity).
    assert (EHN : gzh_name_max hh = nmx) by (rewrite NMXe; reflexivity).
    assert (EHC : gzh_comm_max hh = cmx) by (rewrite CMXe; reflexivity).
    assert (HBR : 0 <= Ahd + 16 < 2^64) by (clear - BH1 BH4 AH; lia).
    (* ==== target_run+0x3924 .. target_run+0x3acc: ihdr_tailIH (the      split) ==== *)
    exact (ihdr_tailIH F d m d11 st9 c9 m11 Pq hh (zt_next_hid (d_t d9)) hnv emx nmx cmx rcv pe pn pc Ahd w64' w72'
             (Z_to_bv 64 pv) (Z_to_bv 64 nm) ii27 u0 u1 u2 u11 u12 u13 u14 u15 u16 u17 u28 u29 u30 u31 FR2 fc11 _ _ eq_refl eq_refl
             AOK NOK NLE NSK PSCRof PR011 HN11 S26411 S6411 MC11 LRF LRV PLR IHL EHE EHN EHC MF011 DI11 OB11
             RCR FRM11 EXR NXR CXR HBR PER7 PNR PCR).
  Qed.

  Theorem infhdr_core : @arm_stmtP rc zstepD zkill_def zkill_inf zser_def zser_inf librep hp 18%N.
  Proof.
    unfold arm_stmtP.
    intros F d st ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s11 t3 t4 t5 t6 FR fc m
           AOK [c MI] PSCR DI ROOM NOK NLE NSK NB0 -> -> -> FRM.
    hidg (pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX)).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. unfold ARM_TICKS_MAX in RM2.
    destruct PSCR as ((scr & SB0) & (hn0 & SBH) & (hl & SB1) & (loc & SB2)). unfold P_HN_OFF, P_S_OFF, P_LOCALS_OFF in SBH, SB1, SB2.
    (* the        band: [280,288) the hn word | [288,520) *)
    pose proof (rw_cells_split_CB psegs m (ac_sp F + 280) [] 240 hl [] [8; 232]%nat SB1 ltac:(reflexivity)) as SBs.
    cbn [mk_CB_cells app] in SBs.
    lazymatch type of SBs with rw_cells _ _ _ (CB 8 ?a :: CB 232 ?b :: _) => set (hz1 := a) in SBs; set (hz2 := b) in SBs end.
    pose proof (rw_cells_cb_words m (ac_sp F + 280) [] 1 hz1 [CB 232 hz2] SBs) as SHw.
    cbn [zcells zjunks app map firstn skipn] in SHw. clear SBs.
    set (whn := zjunk _) in SHw.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SHw) as [HN0 SH2]. cbn [cells_size csize Nat.add] in SH2. change (Z.of_nat 8) with 8 in SH2.
    replace (ac_sp F + 280 + 8) with (ac_sp F + 288) in SH2 by lia. clear SHw.
    (* the op spill word at 264 *)
    pose proof (rw_cells_cb_words m (ac_sp F + 264) [] 1 hn0 [] SBH) as SPw.
    cbn [zcells zjunks app map firstn skipn] in SPw. clear SBH.
    set (w264 := zjunk _) in SPw. rename SPw into S264.
    (* the scratch band: [0,64) | the two spill words at 64 and 72 *)
    pose proof (rw_cells_split_CB psegs m (ac_sp F) [] 80 scr [] [64; 16]%nat SB0 ltac:(reflexivity)) as SBa.
    cbn [mk_CB_cells app] in SBa.
    lazymatch type of SBa with rw_cells _ _ _ (CB 64 ?a :: CB 16 ?b :: _) => set (s0a := a) in SBa; set (s0b := b) in SBa end.
    pose proof (rw_cells_cb_words m (ac_sp F) [CB 64 s0a] 2 s0b [] SBa) as SBb.
    cbn [zcells zjunks app map firstn skipn] in SBb. clear SBa.
    lazymatch type of SBb with rw_cells _ _ _ (_ :: C8 (Z_to_bv 64 ?u) :: C8 (Z_to_bv 64 ?v) :: _) => set (w64 := u) in SBb; set (w72 := v) in SBb end.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SBb) as [S0A S64]. cbn [cells_size csize Nat.add] in S64. change (Z.of_nat 64) with 64 in S64.
    clear SBb.
    apply implMD_bind_cps.
    change (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) 18%N d) with (zstepD 18%N d).
    rewrite Z18. unfold ZArmsGen.op_inf_header.
    change (ZArmsGen.want_inf raw_malloc raw_free ps_so set_so_ps) with want_inf_mP.
    unfold arm_regsP. rewrite <- P_IH_ENTRY_arm. unfold wz in *.
    (* ==== target_run+0xdcc: hn := 0 ; want_inf(V, &hn) ==== *)
    apply implM_prefix'. eapply (oih_s0 _ (ac_sp F) (Z_to_bv 64 whn) m FR fc); [lia| lia| exact MEMI| exact HN0|].
    intros m1 HN1 MU1 WM1 MI1. apply evt_done.
    assert (ST1 : stk psegs m1 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn; lia]).
    assert (BAND1 : PCONSTS_any F m1)
      by (eapply pconsts_transport; [exact BAND| exact MU1| exact WM1| unfold P_BAND_OFF; cbn; lia| unfold P_PRIME_OFF; cbn; lia]).
    assert (V1 : VAT psegs m1 (ac_sp F + P_V_OFF) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1| rewrite vcells_size; unfold P_V_OFF; try unfold VSIZE; cbn; lia]. }
    assert (MC1 : MINVC F d st m1 c).
    { eapply (minvc_reframe librep hp LR_FRAME LR_VM F d d st m m1 [(ac_sp F + 280, ac_sp F + 288)] c c LA LBL errv);
        try first [exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact LR| exact ALLOCINJ| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                  | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact BAND1| exact MU1| exact WM1| exact MI1| exact ST1| exact V1| reflexivity].
      all: try (eapply arena_chain_blocks_of; exact CH).
      all: try (unfold wbelow, P_LOCALS_OFF; repeat constructor; cbn; lia).
      all: unfold zlength in *; lia. }
    assert (PR01 : presP F (W18 F) m m1).
    { eapply (presP_storeO F st (LA ++ LBL) m m1 _ (ac_sp F + 280) (ac_sp F + 288)); [exact HP| exact AOK| lia| exact MU1| exact WM1|].
      intros a Ha. right. right. left. lia. }
    assert (S2641 : rw_cells psegs m1 (ac_sp F + 264) [C8 (Z_to_bv 64 w264)]) by (eapply rw_cells_transport; [exact S264| exact MU1| exact WM1| cbn; lia]).
    assert (S641 : rw_cells psegs m1 (ac_sp F + 64) [C8 (Z_to_bv 64 w64); C8 (Z_to_bv 64 w72)])
      by (eapply rw_cells_transport; [exact S64| exact MU1| exact WM1| cbn; lia]).
    hidg (pose proof MC1 as (LA1 & LBL1 & errv1 & V1' & REL1 & WF1 & BAND1' & CH1 & SCR1 & HP1 & LR1 & AEF1 & SO1 & PAY1 & CFG1 & IB11 & IB21 & IB31 & ERR1 & UP1 & UR1 & MEMI1 & ST1' & AUX1)).
    (* ==== w <- want_inf ==== *)
    eapply implMD_bind.
    { eapply (want_inf_site_stmtO_r2 F d st m1 c LA1 LBL1 errv1 (ac_sp F + 280));
        first [ exact AOK| exact V1'| exact REL1| exact WF1| exact BAND1'| exact CH1| exact SCR1| exact HP1| exact LR1| exact AEF1| exact SO1| exact PAY1| exact CFG1
              | exact IB11| exact IB21| exact IB31| exact ERR1| exact UP1| exact UR1| exact MEMI1| exact AUX1| exact ST1'| exact DI| exact RM1
              | (unfold ZI_TICKS_P; lia)| lia| (right; split; [reflexivity| eexists; exact HN1])| exact FRM| idtac]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    hidg (destruct PO2 as (o0 & o1 & o2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR2 & fc2 & m2 & c2 & pv & -> & FRM2 & MC2 & PR2 & DI2 & MF2 & HNC & WRES)).
    rewrite (ret_pc_even P_IH_RET_WI) by (unfold P_IH_RET_WI; cbn; lia).
    destruct (HNC ltac:(lia)) as (w2 & HN2 & HNV).
    hidg (pose proof MC2 as (LA2 & LBL2 & errv2 & V2 & REL2 & WF2 & BAND2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32 & ERR2 & UP2 & UR2 & MEMI2 & ST2 & AUX2)).
    pose proof (u8_pre_ofA hp F d2 st2 m2 c2 LA2 LBL2 AOK V2 REL2 WF2 CH2 HP2 IB12 IB22 IB32) as (WFC2 & PRE2 & _ & _).
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
    assert (PC2 : d_pc d2 <= d_fe d2) by (pose proof (mf_pc _ _ _ MF2); pose proof (mf_fe _ _ _ MF2); lia).
    assert (PR12 : presP F (W18 F) m1 m2).
    { eapply presP_weakenO; [| exact PR2]. intros a [X|[_ X]]; [left; exact X| right; right; left; lia]. }
    assert (PR02 : presP F (W18 F) m m2) by (eapply presP_trans; [exact PR01| exact PR12]).
    assert (AF2 : arm_frame d d2) by (eapply (mf_arm_frame 1); [exact MF2| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
    assert (S2642 : rw_cells psegs m2 (ac_sp F + 264) [C8 (Z_to_bv 64 w264)]).
    { eapply (rw_cells_presP_keepO F (hnWinO F (ac_sp F + 280)) m1 m2); [exact S2641| exact PR2| lia| cbn; lia|].
      intros a Ha [X|[_ X]]; [unfold winVP, P_V_OFF in X; cbn in Ha; lia| cbn in Ha; lia]. }
    assert (S642 : rw_cells psegs m2 (ac_sp F + 64) [C8 (Z_to_bv 64 w64); C8 (Z_to_bv 64 w72)]).
    { eapply (rw_cells_presP_keepO F (hnWinO F (ac_sp F + 280)) m1 m2); [exact S641| exact PR2| lia| cbn; lia|].
      intros a Ha [X|[_ X]]; [unfold winVP, P_V_OFF in X; cbn in Ha; lia| cbn in Ha; lia]. }
    (* the scratch at a later memory from the words the arm writes and presP W18 from the entry *)
    assert (PSCRof : forall mn (wa1 wa2 wa3 wa4 : word), presP F (W18 F) m mn ->
              rw_cells psegs mn (ac_sp F + 64) [C8 wa1; C8 wa2] -> rw_cells psegs mn (ac_sp F + 264) [C8 wa3] ->
              rw_cells psegs mn (ac_sp F + 280) [C8 wa4] -> pscratch F mn).
    { intros mn wa1 wa2 wa3 wa4 PRn Q64 Q264 Q280.
      assert (KA : rw_cells psegs mn (ac_sp F) [CB 64 s0a]).
      { eapply (rw_cells_presP_keepO F (W18 F) m mn); [exact S0A| exact PRn| lia| cbn; lia|].
        intros a Ha [X|[X|[X|X]]]; [unfold winVP, P_V_OFF in X; cbn in Ha; lia| cbn in Ha; lia| cbn in Ha; lia| cbn in Ha; lia]. }
      assert (KB : rw_cells psegs mn (ac_sp F + 288) [CB 232 hz2]).
      { eapply (rw_cells_presP_keepO F (W18 F) m mn); [exact SH2| exact PRn| lia| cbn; lia|].
        intros a Ha [X|[X|[X|X]]]; [unfold winVP, P_V_OFF in X; cbn in Ha; lia| cbn in Ha; lia| cbn in Ha; lia| cbn in Ha; lia]. }
      assert (KC : rw_cells psegs mn (ac_sp F + 1168) [CB 56 loc]).
      { eapply (rw_cells_presP_keepO F (W18 F) m mn); [exact SB2| exact PRn| lia| cbn; lia|].
        intros a Ha [X|[X|[X|X]]]; [unfold winVP, P_V_OFF in X; cbn in Ha; lia| cbn in Ha; lia| cbn in Ha; lia| cbn in Ha; lia]. }
      split; [| split; [| split]].
      - assert (X : rw_cells psegs mn (ac_sp F) ([] ++ [CB 64 s0a; C8 wa1; C8 wa2] ++ [])).
        { cbn [app]. apply (proj2 (rw_cells_app psegs _ _ [_] _)). split; [exact KA|]. cbn [cells_size csize Nat.add].
          change (Z.of_nat 64) with 64. exact Q64. }
        pose proof (rw_cells_merge psegs mn _ [] _ [] X) as Y. cbn [app cells_size csize Nat.add] in Y. eexists. exact Y.
      - assert (X : rw_cells psegs mn (ac_sp F + P_HN_OFF) ([] ++ [C8 wa3] ++ [])) by (unfold P_HN_OFF; cbn [app]; exact Q264).
        pose proof (rw_cells_merge psegs mn _ [] _ [] X) as Y. cbn [app cells_size csize Nat.add] in Y. eexists. exact Y.
      - assert (X : rw_cells psegs mn (ac_sp F + P_S_OFF) ([] ++ [C8 wa4; CB 232 hz2] ++ [])).
        { unfold P_S_OFF. cbn [app]. apply (proj2 (rw_cells_app psegs _ _ [_] _)). split; [exact Q280|]. cbn [cells_size csize Nat.add].
          replace (ac_sp F + 280 + Z.of_nat 8) with (ac_sp F + 288) by lia. exact KB. }
        pose proof (rw_cells_merge psegs mn _ [] _ [] X) as Y. cbn [app cells_size csize Nat.add] in Y. eexists. exact Y.
      - unfold P_LOCALS_OFF. eexists. exact KC. }
    destruct w as [[[[slot hnv] z] ist]|].
    2:{ (* ===== want_inf gave NULL: SKIP (target_run+0x3acc with s11 = 2) ===== *)
      subst pv.
      pose proof REL2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ELV2 & _).
      pose proof (vw_live _ WF2) as RLV2.
      pose proof BAND2 as (af2 & rp2 & PC2').
      apply implM_prefix'.
      eapply (oih_s1 _ (ac_sp F) 0 af2 rp2 (ac_k F) c2 m2 FR2 fc2); [lia| lia| lia| exact V2| exact WFC2| exact PC2'| lia| | |].
      - intros _. apply evt_done. cbn beta iota zeta. apply implMD_ret. apply evt_done. cbn [fst snd].
        rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
        change (Z_to_bv 64 (Z.of_N 18)) with (Z_to_bv 64 18).
        eapply (ihdr_exit F d d2 m m2 st2 c2 DSL_SKIP);
          [exact AOK| exact NOK| exact NLE| exact NSK| unfold DSL_SKIP; lia| exact MC2| exact DI2| exact AF2
          | exact (PSCRof m2 _ _ _ _ PR02 S642 S2642 HN2)| eapply presP_weakenO; [exact (W18_arm F)| exact PR02]| exact FRM2].
      - intros y10 y11 y12 X. exfalso. apply X. reflexivity.
      - intros y11 y12 X. exfalso. apply X. reflexivity. }
    (* ===== the stream at pv: the header's inlined dsl_zalloc(V, 80) (the site zih_site) ===== *)
    destruct WRES as (PVP & SLT & HNR & NTH & PWSL). cbn beta iota in HNV. subst w2.
    cbn beta iota zeta.
    eapply implMD_bind.
    { eapply (ZIH LA2 d2 F d2 st2 m2 c2 LA2 LBL2 errv2 pv FR2 fc2);
        first [ exact AOK| exact V2| exact REL2| exact WF2| exact BAND2| exact CH2| exact SCR2| exact HP2
              | (apply pin_open; exact LR2)
              | exact AEF2| exact SO2| exact PAY2| exact CFG2
              | exact IB12| exact IB22| exact IB32| exact ERR2| exact UP2| exact UR2| exact MEMI2| exact AUX2| exact ST2| exact PVP ]. }
    cbv beta. intros ok dz st4 ms4 PO.
    destruct ok.
    2:{ (* ======== the arena refused: DSL_SKIP, nothing changed; the machine is at target_run+0x3acc with s11 = 2 ======== *)
      destruct PO as (-> & -> & y10 & y11 & y12 & ->). cbn [negb].
      apply implMD_ret. apply evt_done. cbn [fst snd].
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      change (Z_to_bv 64 (Z.of_N 18)) with (Z_to_bv 64 18).
      eapply (ihdr_exit F d d2 m m2 st2 c2 DSL_SKIP);
        [exact AOK| exact NOK| exact NLE| exact NSK| unfold DSL_SKIP; lia| exact MC2| exact DI2| exact AF2
        | exact (PSCRof m2 _ _ _ _ PR02 S642 S2642 HN2)| eapply presP_weakenO; [exact (W18_arm F)| exact PR02]| exact FRM2]. }
    (* ======== granted: the zeroed 96-byte header block heads the arena; the machine is at the first reader ======== *)
    hidg (destruct PO as (pH & Ahd & m3 & errv3 & y5 & y6 & y7 & z11 & z14 & z15 & z16 & z17 & y28 & y29 & y30 & y31 & -> & GP3 & ->)).
    cbn [negb].
    hidg (pose proof GP3 as (ZC3 & BR3 & LV3 & V3 & REL3 & WF3 & CH3 & SCR3 & HP3 & LR3 & QC3)).
    hidg (pose proof ZC3 as (MI3 & ST3 & ERR3 & AUX3 & SOE3 & AEF3 & SO3 & PAY3 & CFG3 & UP3 & UR3 & FRK3 & PRV3 & RP3)).
    unfold P_V_OFF in FRK3.
    hidg (pose proof BR3 as (BH1 & BH2 & BH3 & BH4 & BH5)).
    set (d3 := zgrant d2 pH (16 + 80)) in *.
    set (c3 := zgrow_c c2 Ahd (16 + 80)) in *.
    pose proof (zgrant_fields d2 pH (16 + 80)) as (G_ar & G_h & G_t & G_bl & G_pg & G_cf & G_sc & G_an & G_lv & G_pc & G_fe & G_ob & G_rg).
    fold d3 in G_ar, G_h, G_t, G_bl, G_pg, G_cf, G_sc, G_an, G_lv, G_pc, G_fe, G_ob, G_rg.
    assert (BAND3 : PCONSTS_any F m3).
    { eapply (band_presIH F (winVP F) m2 m3); [exact BAND2| exact PRV3| exact AOK| |]; intros a Ha X; unfold winVP, P_V_OFF in X; lia. }
    assert (PR03 : presP F (W18 F) m m3).
    { eapply presP_trans; [exact PR02|]. eapply presP_weakenO; [| exact PRV3]. intros a X. left. exact X. }
    assert (S643 : rw_cells psegs m3 (ac_sp F + 64) [C8 (Z_to_bv 64 w64); C8 (Z_to_bv 64 w72)]) by (apply (FRK3 _ _ S642); [lia| cbn; lia]).
    assert (S2643 : rw_cells psegs m3 (ac_sp F + 264) [C8 (Z_to_bv 64 w264)]) by (apply (FRK3 _ _ S2642); [lia| cbn; lia]).
    assert (HN3 : rw_cells psegs m3 (ac_sp F + 280) [C8 (Z_to_bv 64 hnv)]) by (apply (FRK3 _ _ HN2); [lia| cbn; lia]).
    assert (DI3 : dinv d3) by (subst d3; apply zgrant_dinv; [exact DI2| clear; lia| exact LV3]).
    assert (PC3 : d_pc d3 <= d_fe d3) by (rewrite G_pc, G_fe; exact PC2).
    set (LA3 := (pH, Ahd, 16 + 80) :: LA2) in *.
    assert (LR3p : PIN LA2 d2 m3 d3 (pws c3) LA3 LBL2).
    { exact (pin_arena librep LA2 d2 m3 d3 (pws c2) LA2 LBL2 d2 pH Ahd (16 + 80) G_ar G_h G_t G_bl LR3). }
    (* ==== the model: em <- dsl_bounded Lz 256 ; nm <- dsl_bounded Lz 128 ; cm <- dsl_bounded Lz 128 ==== *)
    eapply (implMD_run_bind _ (boundedD 256)); [intros st0; apply dsl_bounded_run|]. cbv beta zeta.
    eapply (implMD_run_bind _ (boundedD 128)); [intros st0; apply dsl_bounded_run|]. cbv beta zeta.
    eapply (implMD_run_bind _ (boundedD 128)); [intros st0; apply dsl_bounded_run|]. cbv beta zeta.
    set (emN := fst (boundedD 256 d3)) in *. set (d4 := snd (boundedD 256 d3)) in *.
    set (nmN := fst (boundedD 128 d4)) in *. set (d5 := snd (boundedD 128 d4)) in *.
    set (cmN := fst (boundedD 128 d5)) in *. set (d6 := snd (boundedD 128 d5)) in *.
    pose proof (u8_pre_ofA hp F d3 st4 m3 c3 LA3 LBL2 AOK V3 REL3 WF3 CH3 HP3 IB12 IB22 IB32) as (WFC3 & PRE3 & _ & PTOP3).
    hidg (pose proof REL3 as (GR1 & GR2 & GR3 & GR4 & GR5 & GRrest)).
    set (P := to_bytes (d_prog d3)) in *.
    assert (PB3 : u8ro psegs m3 (mv_prog c3) P) by (rewrite GR1; unfold u8ro; subst P; exact PAY3).
    pose proof (PA_a26.bounded_sim hp (ac_pay F) (ac_cfg F) 256 d3 c3 REL3 WF3) as (BB4 & REL4 & WF4 & K34). fold d4 emN P in BB4, REL4, WF4, K34.
    hidg (pose proof K34 as (E4P & E4C & E4F & E4H & E4T & E4A & E4B & E4S & E4N & E4OB & E4OW & E4DG & E4TE)).
    pose proof (PA_a26.bounded_sim hp (ac_pay F) (ac_cfg F) 128 d4 (set_pc c3 (u16_pc c3 P)) REL4 WF4) as (BB5 & REL5 & WF5 & K45).
    fold d5 nmN in BB5, REL5, WF5, K45. rewrite E4P in BB5, REL5. fold P in BB5, REL5.
    hidg (pose proof K45 as (E5P & E5C & E5F & E5H & E5T & E5A & E5B & E5S & E5N & E5OB & E5OW & E5DG & E5TE)).
    pose proof (PA_a26.bounded_sim hp (ac_pay F) (ac_cfg F) 128 d5 (set_pc (set_pc c3 (u16_pc c3 P)) (u16_pc (set_pc c3 (u16_pc c3 P)) P))
                  REL5 WF5) as (BB6 & REL6 & WF6 & K56).
    fold d6 cmN in BB6, REL6, WF6, K56. rewrite E5P, E4P in BB6, REL6. fold P in BB6, REL6.
    hidg (pose proof K56 as (E6P & E6C & E6F & E6H & E6T & E6A & E6B & E6S & E6N & E6OB & E6OW & E6DG & E6TE)).
    unfold PA_a26.bounded_val, PA_a26.cap_clamp, PA_a26.DSL_BUF_MAX in BB4, BB5, BB6. cbn in BB4, BB5, BB6.
    (* ==== target_run+0xe54: the six operand bytes (oih_s3) ==== *)
    apply implM_prefix'.
    eapply (oih_s3 _ (ac_sp F) c3 P m3 FR2 fc2);
      [ lia | lia | exact V3 | exact PB3 | exact MI3 | exact PRE3
      | rewrite GR1, GR2; clear - PTOP3 CE ALO AL; unfold zlength in *; lia | ].
    intros m5 l0 h0 l1 h1 l2 h2 r5a r5b r5c L0 H0 L1 H1 L2 H2 U0 U1 U2 V5 PB5 MI5 MU35 WM35. apply evt_done.
    (* ---- the pinned relation at m5 (V's cursor changed), its lists kept by PINL ---- *)
    set (c6 := vr3IH c3 P) in *.
    assert (EHV6 : mv_h c6 = mv_h c3) by (subst c6; unfold vr3IH, vr2IH, vr1IH; vmcbn; reflexivity).
    assert (EAR6 : mv_arena c6 = mv_arena c3) by (subst c6; unfold vr3IH, vr2IH, vr1IH; vmcbn; reflexivity).
    assert (REL6' : vm_rel hp (ac_pay F) (ac_cfg F) d6 c6) by (subst c6; unfold vr3IH, vr2IH, vr1IH; exact REL6).
    assert (ST5 : stk psegs m5 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST3| exact MU35| exact WM35| cbn; lia]).
    assert (BAND5 : PCONSTS_any F m5)
      by (eapply pconsts_transport; [exact BAND3| exact MU35| exact WM35| unfold P_BAND_OFF; cbn; lia| unfold P_PRIME_OFF; cbn; lia]).
    assert (V5' : VAT psegs m5 (ac_sp F + P_V_OFF) c6) by (unfold P_V_OFF; exact V5).
    assert (MC5 : MemInvPc (PINL librep LA2 d2 LA3 LBL2) hp F d6 st4 m5 c6).
    { eapply (minvc_reframe (PINL librep LA2 d2 LA3 LBL2) hp (pinl_frame librep LR_FRAME LA2 d2 LA3 LBL2) (pinl_vm librep LA2 d2 LA3 LBL2)
                F d3 d6 st4 m3 m5 [(ac_sp F + 520 + 16, ac_sp F + 520 + 24)] c3 c6 LA3 LBL2 errv3);
        try first [exact V3| exact REL3| exact WF3| exact CH3| exact SCR3| exact HP3| (split; [reflexivity| split; [reflexivity| exact LR3p]])
                  | exact AEF3| exact SO3| exact PAY3| exact CFG3| exact IB12| exact IB22| exact IB32
                  | exact ERR3| exact UP3| exact UR3| exact AUX3| exact AOK| exact BAND5| exact MU35| exact WM35| exact MI5
                  | exact ST5| exact V5'| exact REL6'| exact WF6| exact EAR6| exact EHV6| congruence].
      all: try (eapply arena_chain_blocks_of; exact CH3).
      all: try (unfold wbelow, P_LOCALS_OFF; repeat constructor; cbn; lia).
      all: rewrite ?G_cf, ?G_pg; unfold zlength in *; lia. }
    hidg (pose proof MC5 as (LA5 & LBL5 & errv5 & V6 & REL6'' & WF6' & BAND6 & CH6 & SCR6 & HP6 & (ELA5 & ELBL5 & LR6) & AEF6 & SO6 & PAY6 & CFG6
                       & IB16 & IB26 & IB36 & ERR6 & UP6 & UR6 & MEMI6 & ST6 & AUX6)).
    subst LA5 LBL5.
    (* ---- the three values the model read, as the machine's bytes ---- *)
    assert (EMZ : Z.of_N emN = (l0 + 256 * h0) mod 257) by (rewrite BB4, <- U0; reflexivity).
    assert (EMN : emN = Z.to_N ((l0 + 256 * h0) mod 257)) by (rewrite <- EMZ, N2Z.id; reflexivity).
    (* ==== eok <- (if em = 0 then false else dsl_zalloc(em)) (the site zie_site) ==== *)
    rewrite EMN.
    eapply implMD_bind.
    { eapply (ZIE LA2 d2 F d6 st4 m5 c6 LA3 LBL2 errv5 l0 h0 ((l0 + 256 * h0) mod 257) FR2 fc2);
        first [ exact AOK| exact V6| exact REL6''| exact WF6'| exact BAND6| exact CH6| exact SCR6| exact HP6| exact LR6| exact AEF6| exact SO6| exact PAY6| exact CFG6
              | exact IB16| exact IB26| exact IB36| exact ERR6| exact UP6| exact UR6| exact MEMI6| exact AUX6| exact ST6| lia| reflexivity ]. }
    cbv beta. intros eok d7 st7 ms7 PO7.
    (* ---- what rides from m3 to m5, and the opened invariant at m5 ---- *)
    assert (S645 : rw_cells psegs m5 (ac_sp F + 64) [C8 (Z_to_bv 64 w64); C8 (Z_to_bv 64 w72)])
      by (eapply rw_cells_transport; [exact S643| exact MU35| exact WM35| cbn; lia]).
    assert (S2645 : rw_cells psegs m5 (ac_sp F + 264) [C8 (Z_to_bv 64 w264)]) by (eapply rw_cells_transport; [exact S2643| exact MU35| exact WM35| cbn; lia]).
    assert (HN5 : rw_cells psegs m5 (ac_sp F + 280) [C8 (Z_to_bv 64 hnv)]) by (eapply rw_cells_transport; [exact HN3| exact MU35| exact WM35| cbn; lia]).
    assert (QC5 : rw_cells psegs m5 (Ahd + 16) [CB (Z.to_nat 80) (repeat (Z_to_bv 8 0) (Z.to_nat 80))]).
    { eapply rw_cells_transport; [exact QC3| exact MU35| exact WM35| cbn; clear - BH4 CE ALO AL; lia]. }
    assert (PR35 : presP F (W18 F) m3 m5).
    { eapply (presP_storesIH F st4 (LA3 ++ LBL2) m3 m5 (W18 F) [(ac_sp F + 520 + 16, ac_sp F + 520 + 24)]); [exact HP3| exact AOK| | exact MU35| exact WM35].
      constructor; [split; [cbn; lia| intros a Ha; left; unfold winVP, P_V_OFF; cbn in Ha; lia]| constructor]. }
    assert (PR05 : presP F (W18 F) m m5) by (eapply presP_trans; [exact PR03| exact PR35]).
    assert (MIO5 : MIo LA2 d2 F d6 st4 m5 c6 LA3 LBL2 errv5).
    { split; [exact V6|]. split; [exact REL6''|]. split; [exact WF6'|]. split; [exact BAND6|]. split; [exact CH6|]. split; [exact SCR6|].
      split; [exact HP6|]. split; [exact LR6|]. split; [exact AEF6|]. split; [exact SO6|]. split; [exact PAY6|]. split; [exact CFG6|].
      split; [exact ERR6|]. split; [exact UP6|]. split; [exact UR6|]. split; [exact MEMI6|]. split; [exact ST6| exact AUX6]. }
    (* ---- the two outcomes of the extra buffer's site as one description (eok stays symbolic below) ---- *)
    set (em := (l0 + 256 * h0) mod 257) in *.
    pose proof (ihdr_u7IH LA2 d2 F d6 st4 c6 LA3 LBL2 m5 errv5 em h0 FR2 fc2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                  pH Ahd eok d7 st7 ms7 AOK BAND6 MIO5 PO7) as U7.
    clear PO7.
    hidg (destruct U7 as (pe & c7 & m7 & LA7 & errv7 & p7 & A7 & kk1 & kk5 & kk6 & kk7 & kk10 & kk11 & kk12 & kk14 & kk15 & kk16 & kk17 & kk18 & kk21
                    & kk28 & kk29 & kk30 & kk31 & -> & MIO7 & PRV57 & FRK57 & RP57 & UF7 & UT7)).
    hidg (pose proof MIO7 as (V7 & REL7 & WF7 & BAND7 & CH7 & SCR7 & HP7 & LR7 & AEF7 & SO7 & PAY7 & CFG7 & ERR7 & UP7 & UR7 & MEMI7 & ST7 & AUX7)).
    assert (K67 : d_prog d7 = d_prog d6 /\ d_cfg d7 = d_cfg d6 /\ d_pc d7 = d_pc d6 /\ d_fe d7 = d_fe d6
                  /\ d_h d7 = d_h d6 /\ d_t d7 = d_t d6 /\ d_blocks d7 = d_blocks d6).
    { destruct eok.
      - destruct (UT7 eq_refl) as (-> & _).
        pose proof (zgrant_fields d6 p7 (16 + em)) as (Z1 & Z2 & Z3 & Z4 & Z5 & Z6 & Z7 & Z8 & Z9 & Z10 & Z11 & Z12 & Z13).
        repeat split; assumption.
      - destruct (UF7 eq_refl) as (-> & _). repeat split; reflexivity. }
    hidg (destruct K67 as (K7P & K7C & K7PC & K7FE & K7H & K7T & K7B)).
    assert (PER7 : 0 <= pe < 2^64).
    { destruct eok.
      - destruct (UT7 eq_refl) as (_ & _ & _ & -> & (B1 & B2 & B3 & B4 & B5) & _). clear - B1 B3 B4 AH. lia.
      - destruct (UF7 eq_refl) as (_ & _ & _ & -> & _). lia. }
    assert (S647 : rw_cells psegs m7 (ac_sp F + 64) [C8 (Z_to_bv 64 w64); C8 (Z_to_bv 64 w72)]) by (apply (FRK57 _ _ S645); [lia| cbn; lia]).
    assert (S2647 : rw_cells psegs m7 (ac_sp F + 264) [C8 (Z_to_bv 64 w264)]) by (apply (FRK57 _ _ S2645); [lia| cbn; lia]).
    assert (HN7 : rw_cells psegs m7 (ac_sp F + 280) [C8 (Z_to_bv 64 hnv)]) by (apply (FRK57 _ _ HN5); [lia| cbn; lia]).
    assert (PR07 : presP F (W18 F) m m7).
    { eapply presP_trans; [exact PR05|]. eapply presP_weakenO; [| exact PRV57]. intros a X. left. exact X. }
    assert (IB27 : ac_cfg F + zlength (d_cfg d7) <= ac_pay F) by (rewrite K7C; exact IB26).
    assert (IB37 : ac_pay F + zlength (d_prog d7) <= blk_addr (ac_buf F) + blk_size (ac_buf F)) by (rewrite K7P; exact IB36).
    (* ==== nok <- (if nm = 0 then false else dsl_zalloc(nm)) (the site zin_site) ==== *)
    unfold vr1IH in U1.
    assert (NMZ : Z.of_N nmN = (l1 + 256 * h1) mod 129) by (rewrite BB5, <- U1; reflexivity).
    assert (NMN : nmN = Z.to_N ((l1 + 256 * h1) mod 129)) by (rewrite <- NMZ, N2Z.id; reflexivity).
    rewrite NMN.
    eapply implMD_bind.
    { eapply (ZIN LA2 d2 F d7 st7 m7 c7 LA7 LBL2 errv7 l1 h1 ((l1 + 256 * h1) mod 129) pe (Z_to_bv 64 w64) (Z_to_bv 64 w72) FR2 fc2);
        first [ exact AOK| exact V7| exact REL7| exact WF7| exact BAND7| exact CH7| exact SCR7| exact HP7| exact LR7| exact AEF7| exact SO7| exact PAY7| exact CFG7
              | exact IB16| exact IB27| exact IB37| exact ERR7| exact UP7| exact UR7| exact MEMI7| exact AUX7| exact ST7| exact PER7| exact S647| lia| reflexivity ]. }
    cbv beta. intros nok d8 st8 ms8 PO8.
    set (nm := (l1 + 256 * h1) mod 129) in *.
    (* ---- the two outcomes of the name buffer's site as one description (nok stays symbolic below) ---- *)
    pose proof (ihdr_u8IH LA2 d2 F d7 st7 c7 LA7 LBL2 m7 errv7 nm h1 pe FR2 fc2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                  (Z_to_bv 64 w64) (Z_to_bv 64 w72) pH Ahd nok d8 st8 ms8 AOK BAND7 HP7 MIO7 S647 PO8) as U8.
    clear PO8.
    hidg (destruct U8 as (pn & c8 & m8 & LA8 & errv8 & p8 & A8 & jj1 & jj5 & jj6 & jj7 & jj10 & jj11 & jj12 & jj14 & jj15 & jj16 & jj17 & jj18 & jj28 & jj29
                    & jj30 & jj31 & w64' & w72' & -> & MIO8 & PR78 & S648 & FRK78 & BKT78 & UF8 & UT8)).
    hidg (pose proof MIO8 as (V8 & REL8 & WF8 & BAND8 & CH8 & SCR8 & HP8 & LR8 & AEF8 & SO8 & PAY8 & CFG8 & ERR8 & UP8 & UR8 & MEMI8 & ST8 & AUX8)).
    assert (K78 : d_prog d8 = d_prog d7 /\ d_cfg d8 = d_cfg d7 /\ d_pc d8 = d_pc d7 /\ d_fe d8 = d_fe d7
                  /\ d_h d8 = d_h d7 /\ d_t d8 = d_t d7 /\ d_blocks d8 = d_blocks d7).
    { destruct nok.
      - destruct (UT8 eq_refl) as (-> & _).
        pose proof (zgrant_fields d7 p8 (16 + nm)) as (Z1 & Z2 & Z3 & Z4 & Z5 & Z6 & Z7 & Z8 & Z9 & Z10 & Z11 & Z12 & Z13).
        repeat split; assumption.
      - destruct (UF8 eq_refl) as (-> & _). repeat split; reflexivity. }
    hidg (destruct K78 as (K8P & K8C & K8PC & K8FE & K8H & K8T & K8B)).
    assert (S2648 : rw_cells psegs m8 (ac_sp F + 264) [C8 (Z_to_bv 64 w264)]) by (apply (FRK78 _ _ S2647); [lia| cbn; lia]).
    assert (HN8 : rw_cells psegs m8 (ac_sp F + 280) [C8 (Z_to_bv 64 hnv)]) by (apply (FRK78 _ _ HN7); [lia| cbn; lia]).
    assert (PR08 : presP F (W18 F) m m8) by (eapply presP_trans; [exact PR07| exact PR78]).
    assert (IB28 : ac_cfg F + zlength (d_cfg d8) <= ac_pay F) by (rewrite K8C; exact IB27).
    assert (IB38 : ac_pay F + zlength (d_prog d8) <= blk_addr (ac_buf F) + blk_size (ac_buf F)) by (rewrite K8P; exact IB37).
    exact (infhdr_restIH F d st ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s11 t3 t4 t5 t6 FR fc m AOK c MI scr SB0 hn0 hl SB1 loc SB2 DI ROOM NOK NLE NSK NB0 FRM LA LBL errv V REL WF BAND CH SCR HP LR ALLOCINJ SO PAY CFG IB1 IB2 IB3 ERR UP UR MEMI ST AUX A16 CE ALO AAB AB47 INB PKC RM1 RM2 RM3 HN0 SH2 S264 S0A S64 m1 HN1 MU1 WM1 MI1 ST1 BAND1 V1 MC1 PR01 S2641 S641 LA1 LBL1 errv1 V1' REL1 WF1 BAND1' CH1 SCR1 HP1 LR1 AEF1 SO1 PAY1 CFG1 IB11 IB21 IB31 ERR1 UP1 UR1 MEMI1 ST1' AUX1 slot hnv z ist d2 st2 o0 o1 o2 q1 q2 q3 q4 q5 q6 q7 o3 o4 o5 o6 FR2 fc2 m2 c2 pv FRM2 MC2 PR2 DI2 MF2 HNC PVP SLT HNR NTH PWSL HN2 LA2 LBL2 errv2 V2 REL2 WF2 BAND2 CH2 SCR2 HP2 LR2 AEF2 SO2 PAY2 CFG2 IB12 IB22 IB32 ERR2 UP2 UR2 MEMI2 ST2 AUX2 WFC2 PRE2 PVR PC2 PR12 PR02 AF2 S2642 S642 PSCRof st4 pH Ahd m3 errv3 y5 y6 y7 z11 z14 z15 z16 z17 y28 y29 y30 y31 GP3 ZC3 BR3 LV3 V3 REL3 WF3 CH3 SCR3 HP3 LR3 QC3 MI3 ST3 ERR3 AUX3 SOE3 AEF3 SO3 PAY3 CFG3 UP3 UR3 FRK3 PRV3 RP3 BH1 BH2 BH3 BH4 BH5 G_ar G_h G_t G_bl G_pg G_cf G_sc G_an G_lv G_pc G_fe G_ob G_rg BAND3 PR03 S643 S2643 HN3 DI3 PC3 LR3p WFC3 PRE3 PTOP3 GR1 GR2 GR3 GR4 GR5 GRrest PB3 BB4 REL4 WF4 K34 E4P E4C E4F E4H E4T E4A E4B E4S E4N E4OB E4OW E4DG E4TE BB5 REL5 WF5 K45 E5P E5C E5F E5H E5T E5A E5B E5S E5N E5OB E5OW E5DG E5TE BB6 REL6 WF6 K56 E6P E6C E6F E6H E6T E6A E6B E6S E6N E6OB E6OW E6DG E6TE m5 l0 h0 l1 h1 l2 h2 r5a r5b r5c L0 H0 L1 H1 L2 H2 U0 U1 U2 V5 PB5 MI5 MU35 WM35 EHV6 EAR6 REL6' ST5 BAND5 V5' MC5 errv5 V6 REL6'' WF6' BAND6 HP6 SCR6 CH6 LR6 AEF6 SO6 PAY6 CFG6 IB16 IB26 IB36 ERR6 UP6 UR6 MEMI6 ST6 AUX6 EMZ EMN eok d7 st7 S645 S2645 HN5 QC5 PR35 PR05 MIO5 pe c7 m7 LA7 errv7 p7 A7 kk1 kk5 kk6 kk7 kk10 kk11 kk12 kk14 kk15 kk16 kk17 kk18 kk21 kk28 kk29 kk30 kk31 MIO7 PRV57 FRK57 RP57 UF7 UT7 V7 REL7 WF7 BAND7 CH7 SCR7 HP7 LR7 AEF7 SO7 PAY7 CFG7 ERR7 UP7 UR7 MEMI7 ST7 AUX7 K7P K7C K7PC K7FE K7H K7T K7B PER7 S647 S2647 HN7 PR07 IB27 IB37 NMZ NMN nok d8 st8 pn c8 m8 LA8 errv8 p8 A8 jj1 jj5 jj6 jj7 jj10 jj11 jj12 jj14 jj15 jj16 jj17 jj18 jj28 jj29 jj30 jj31 w64' w72' MIO8 PR78 S648 FRK78 BKT78 UF8 UT8 V8 REL8 WF8 BAND8 CH8 SCR8 HP8 LR8 AEF8 SO8 PAY8 CFG8 ERR8 UP8 UR8 MEMI8 ST8 AUX8 K8P K8C K8PC K8FE K8H K8T K8B S2648 HN8 PR08 IB28 IB38).
  Qed.
End Arm18.

(* ======== the fixed statement: Tr2/Seg/P_A18.P_A18_stmt = arm_stmtPxB 18, by sites/ArmBud_r2 (   ) ======== *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import BlkLift.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites Require Import ArmBud_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Seg Require Import P_A18.

Section Arm18Lift.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  (** the hypotheses of Section Arm18, word for word (sources there and in             /                   ) *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
      (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
      arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
      d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LR_STATICS : forall m d ps LA LBL, librep m d ps LA LBL ->
      exists cs, cells_size cs = 88%nat /\ rw_cells psegs m PDSL_STATICS cs.
  Hypothesis TW : towrite_stmt.
  Hypothesis want_inf_site_stmtO_r2 : want_inf_site_stmtO_r2_stmt librep hp.
  Hypothesis Z18 : zstepD 18%N = ZArmsGen.op_inf_header raw_malloc raw_free ps_so set_so_ps.
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis zinl_mallocO_r2 : zinl_mallocO_r2_stmt.
  Hypothesis zinl_grantO_r2 : forall R : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop, zinl_grantO_r2_stmt R hp.
  Hypothesis infhdr_siteO_r2 : infhdr_siteO_r2_stmt librep hp.
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.
  (**      the budget lift of arm 18 (ArmBud_r2) *)
  Hypothesis BK18 : bud_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 18%N.
  Hypothesis BKK18 : blk_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 18%N.

  Theorem P_A18_proof : P_A18_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    unfold P_A18_stmt.
    apply (arm_stmtPxB_of0 zstepD zkill_def zkill_inf zser_def zser_inf librep hp 18%N); [| exact BK18| exact BKK18].
    apply arm_stmtPx_of. eapply infhdr_core; eassumption.
  Qed.
End Arm18Lift.
(* Print Assumptions P_A18_proof is in the separate check file A18_chk.v / P_A18_chk.v (      it costs ~4 s) *)
