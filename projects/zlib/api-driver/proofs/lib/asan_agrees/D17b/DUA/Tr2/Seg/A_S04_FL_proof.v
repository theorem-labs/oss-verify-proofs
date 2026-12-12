(*                         (api r2         , ASan pin         , lps         ;                ): PROOF of the fixed statement
                      (D17b/DUA/Tr2/Seg/A_S04_FL.frag_FL_stmtA), r2 ASan. Port of the 11-15         D17b/DUA/Sp/A_fr_FL.v
   (frag_FL_proofA; 0 replay lines; base text            relabel/e6/D17b/DUA/Tr2/Sp/A_fr_FL.v, the same lines).
   Section hypotheses = the 11-15 proof's (A_fr_FL.v line): LR_FRAME (140), LR_VM (146), GS_FRAME (148), ACI_FILE (153),
   ACI_BUF (155), EKP (159; the r2 A_SegBase.ekit_presA), and ARMS (162) carried as the 28 arm statements
   A00 .. A27 : ArmBudAS.arm_stmtAxTSB .. librep hp .. k over FL's own Section librep / hp (the 11-15 ARMS form;        RA-1
           edition 2 of                 fixes A_Akk_stmt at LibRepA.librepA / hpA, the fragments keep librep / hp free);
   [ARMS] below is derived from them.
   r2 changes, all outside the statement: the dispatch walk is A_S04_FL_walk.tr_DA (target_run+0x898 .. +0x8e8; the op
   index in s4, steps++ through the frame word 504(s1); 11-15: A_tr_FL0, s5, 480(s1)); the frame word lemma is [slot504A]
   (aflo_cells word 63 = FB + 560 = V + 80); the arm is entered with s5 = 1 and left with s5 free (r2 arm_regsA / jregsA). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem SysStep MState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpInv. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import ASpPure. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpPres. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpKitS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require Import A_SegBase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpKitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpClose.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_tr_T0.   (* rw_cells_skipT / takeT, as the 11-15 route *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA A_tr_closeA ASpKitE0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import ArmSpecA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DriverD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslRunD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require BudDef. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ArmBudAS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require A_S04_FL A_S04_FL_walk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_A_S04_FL_proof () := KReplay.lz_vm "##T1I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z00I;9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b3DUA3Tr28ArmStmtA5atrsA!swpscrA00C9!swT3Lib4Step8rw_cellsC:!td]5DAImg5psegsC!uTk:aflo!tj&<!sza2Sp7A_tr_T0>!uf'_takeTC56Stdlib6ZArith6BinInt1Z3add!sC<6of_nat!w>Z5Cells:!tT%sizeC!z>+5Lists7ListDef6firstnI!t5_4cell!|{/!{k23nat!|W/!sE71!to;3mapK!tle1C!#34?7Z_to_bv!ts<4list02C!}_n_j0!suq8!sul6at_j16!#6==Z!#5pH1!tac7ShadowA9s!s-$_of!u[nx_112!svq20!svr8!svq36!svq44!svq5!wVr6!wVr6!wVr7!wVm7A_V_OFF!top24!ugm7at_f256!#;W<sub!t<l:at_repeat!#>nl;at_step_max!s{l8at_terse!x#nt_cfg!vipcfg_len!trppay!trppay!trp7at_seed!w_q03!}Xp42!#7%c!#<S&3SHB!ubprep!#IjU6Common3Dsl8DslBytes9fnv_prime!swobasis!yEpj5!#;Xm!sw%52!#ElA!#Gb;5skipn!#LHwskipT".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).

Section Slots.
  Context {rc : runConstT}.

  (** the frame word 504 (&V.steps = the fake frame + 560), a constant of the contract's frame (11-15 slot480A; r2: word 63
      of ArmStmtA.aflo_cells) *)
  Lemma slot504A : forall m A FB T X, rw_cells psegs m A (aflo_cells FB T X) ->
    rw_cells psegs m (A + 504) [C8 (Z_to_bv 64 (FB + 560))].
  Proof.
    ltac2:(KReplay.run1z (kr_t_A_S04_FL_proof ()) [] "##Oxp%1p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1g002;Q10Q11Q15O1O1O1pB1000g002]S1:Q1:g003;g004Lg005]S1;g006bS1<f4f3g007jf2f1f0O3O4g009>f5g00:XS1=f4g00;5g00;Ug00<]S1>g00=<S1?g00>@S1@Q!s%~!s%~Q1@g00>_S1A!vW%!s$~!s$@S1Bg00?>Q1:Q1?!ww%?Zg00@^Q19f0O2O1i201zpB0120g00ADS1C!sO%Adf2O1Q!s5'C3!s50DB!s5,Q1=!x\$ERS1DQ!z37F0S1EQ!z/%F!th%G!s,%H!tz&2!sq-Q!sl0E!s%$!s2+!zz&IO1S1JO1S1K!uh-!sl,g00FUf3O1!ss-E!s%'!sj&LO1S1M!s2%N!sd,f3!s-1!tb62Q!tE:!sO3J!t+%OO1S1P!sP=!}+$QO1S1R!su@!s%%L!tI-!sTBEQ1I!sT/S1S!sW58!sl,g00Ggf1!xW-I7!s50JG!s50KW!s50L!sb1N!sb1O!sb1P!sb1Q!sb-!w{7!uJ/!s//E!s/-O!v801S1T!s71!s$'!ux+!zy'S7O2S1UQ!v=72Q!x%$!w067!wE=N!t9&!sE4H!s;7Q!x6F!u[%!zy&V!uD/S1W!x--TH!vu0UX!}n0ViS1X!yk7!s%~!s%aRO1S1YO1S1ZO!x;8S1[!s?9!s$eS1\!vJ$E!tg7E!s%C!#3a%]O1S1^O1S1_!t>B!xq,Q1U!tG$6!}Q0WF!#6s-XQ!tl6!t`A2Q1^!tRB!tT-!t/S2Q!uXM!{F5Y!sO/!ui+XZ!z}0Yo!s50[A!s50\Q!s50]e!s50_5!s50`I!s50a!t7-!|-:!#4#-TO!xJ$`!uZ5!x2+!#:g8E!#B,%S1aO!v6HR!t'H!t-/FO!tc3!t,>Z!t,HEQ!#=G$!sv1g00bj!#7\7!s_/!vX2!s+%6!tr4!tU6!{HV!sP%]!t+?!s$&!v25!#9F4!xM$S1bO1S1c!sd/!uv+d:!sm7!sg%cO1S1d!s[3!t?4d!s}6eF!zL8!uZ/b!t^/!x%-Q1UQ!#8_+!yA9!z98!w4/[!sA1!#?o9!#9|/!y'-fV!s1+gg!s1+i8!}#0j!}6-f3g00kZQ1:O1O3!s$~!s$U4S1eO3!uW%S1fg00l!#Gs$BQ1eO3S1gQ1@Q1AO1g00lXf5f4Q1eQ1Bf0O5O5Q1;Q1<f5Q1fQ1>!s_$!sT%Q1gO3O4f0i212H1pB2121i221HpB0122i231X!s1$3i241T!s1$4i252FB!s2$5i261A!s1$6i271m!s1$7o").
Qed.

  (** target_run's frame record as an inlined arm's heap call walks it (11-15 A_fr_FL.trrec_ofA, word for word) *)
  Lemma trrec_ofA : forall F K SPE T sv m, spctx_okA F K SPE -> sprivXA F SPE T sv m -> unw_okA F SPE sv ->
    bv_unsigned (sv1 sv) = A_MAIN_TR_RA ->
    trrec_okA (ac_L F) m (ac_s1 F) (bv_unsigned (Z_to_bv 64 SPE)).
  Proof.
    intros F K SPE T sv m HC SPR UW RAM.
    pose proof HC as (AOK & FK5 & ESP & ES1 & S16 & SLO & SP0 & SAB & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    pose proof (@ATOP_lo rc) as AL.
    assert (SPA : 704 <= SPE) by (unfold TR_STACK_A, A_TR_FRAME, ARM_STACK_A in SLO; lia).
    pose proof (tr_s1_cases SPE SPA S16) as (TS & _).
    pose proof ESP as ESP'. unfold A_TRF_SIZE in ESP'. rewrite <- ES1 in TS.
    pose proof UW as (U1 & U2 & U3 & CS & _).
    pose proof (ASpKitE0.sprivXA_savesE _ _ _ _ _ SPR ESP') as SV.
    pose proof (rw_cells_takeT _ _ _ 1 (rw_cells_skipT _ _ _ 11 SV)) as S8.
    pose proof (rw_cells_skipT _ _ _ 12 SV) as S1.
    unfold sv_cells, saves_cells in S8, S1.
    cbn [firstn skipn cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in S8, S1.
    replace (SPE - 104 + 88) with (SPE - 16) in S8 by lia. replace (SPE - 104 + 96) with (SPE - 8) in S1 by lia.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.SysStep.rw_cells_bytes_at in S8.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.SysStep.rw_cells_bytes_at in S1.
    cbn [cells_bytes cbytes] in S8, S1. rewrite app_nil_r in S8, S1.
    pose proof (bv_unsigned_in_range 64 (sv8 sv)) as R8. pose proof (bv_unsigned_in_range 64 (sv1 sv)) as R1.
    unfold bv_modulus in R8, R1. cbn in R8, R1.
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.MState.unsigned_lit SPE) by (unfold ARM_STACK_A in ALS; lia).
    unfold trrec_okA.
    assert (TOPB : SPE - 32 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top (ac_L F)).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top, page_round_up_Z. rewrite <- SP0. Z.div_mod_to_equations. lia. }
    split; [lia|]. split; [lia|].
    assert (CH : forall pc p (k : nat), bv_unsigned (sv1 sv) <> pc -> p <= ac_s1 F -> (0 < k)%nat ->
              OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.uchain m (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top (ac_L F))
                pc p SPE k
                (if SPE + 16 <? OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top (ac_L F) then [A_MAIN_TR_RA] else [])).
    2: { split; intros p k Pp KP; (apply CH; [first [exact U2| exact U3]| exact Pp| exact KP]). }
    intros pc p k NEpc Pp KP.
    destruct (Z.ltb_spec (SPE + 16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top (ac_L F))) as [LT|GE].
    - replace [A_MAIN_TR_RA]
        with ((if bv_unsigned (sv1 sv) =? pc then []
               else [bv_unsigned (sv1 sv)]) ++ []) by (rewrite (proj2 (Z.eqb_neq _ _) NEpc), RAM; reflexivity).
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.uc_step _ _ _ _ _ _ (bv_unsigned (sv8 sv)) (bv_unsigned (sv1 sv)) []).
      + lia.
      + lia.
      + Z.div_mod_to_equations. lia.
      + exact KP.
      + rewrite Z_to_bv_bv_unsigned. exact S8.
      + rewrite Z_to_bv_bv_unsigned. exact S1.
      + lia.
      + lia.
      + apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.uc_stop. unfold atr_cstop in CS.
        rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.MState.unsigned_lit SPE) in CS by (unfold ARM_STACK_A in ALS; lia).
        intros (X1 & X2 & X3 & _). apply CS. lia.
    - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.uc_stop. lia.
  Qed.
End Slots.

Section FrFL.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MD PStateA aptrA DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  (** 11-15 A_fr_FL.v:140 *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  (** 11-15 A_fr_FL.v:146 *)
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  (** 11-15 A_fr_FL.v:148 *)
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI) a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  (** 11-15 A_fr_FL.v:153 *)
  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  (** 11-15 A_fr_FL.v:155 *)
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Variable exit_kitA : mem -> Prop.
  (** 11-15 A_fr_FL.v:159 *)
  Hypothesis EKP : ekit_presA AI glob_shzA exit_kitA.
  (** 11-15 A_fr_FL.v:162 (ARMS), carried as the 28 arm statements ArmBudAS.arm_stmtAxTSB k over FL's own librep / hp
      (       RA-1         edition 2 of                 states A_Akk_stmt at the instance LibRepA.librepA / hpA, and the
      fragments keep librep / hp free; at the instance each hypothesis is literally A_Akk_stmt) *)
  Hypothesis A00 : ArmBudAS.arm_stmtAxTSB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 0%N.
  Hypothesis A01 : ArmBudAS.arm_stmtAxTSB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 1%N.
  Hypothesis A02 : ArmBudAS.arm_stmtAxTSB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 2%N.
  Hypothesis A03 : ArmBudAS.arm_stmtAxTSB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 3%N.
  Hypothesis A04 : ArmBudAS.arm_stmtAxTSB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 4%N.
  Hypothesis A05 : ArmBudAS.arm_stmtAxTSB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 5%N.
  Hypothesis A06 : ArmBudAS.arm_stmtAxTSB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 6%N.
  Hypothesis A07 : ArmBudAS.arm_stmtAxTSB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 7%N.
  Hypothesis A08 : ArmBudAS.arm_stmtAxTSB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 8%N.
  Hypothesis A09 : ArmBudAS.arm_stmtAxTSB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 9%N.
  Hypothesis A10 : ArmBudAS.arm_stmtAxTSB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 10%N.
  Hypothesis A11 : ArmBudAS.arm_stmtAxTSB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 11%N.
  Hypothesis A12 : ArmBudAS.arm_stmtAxTSB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 12%N.
  Hypothesis A13 : ArmBudAS.arm_stmtAxTSB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 13%N.
  Hypothesis A14 : ArmBudAS.arm_stmtAxTSB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 14%N.
  Hypothesis A15 : ArmBudAS.arm_stmtAxTSB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 15%N.
  Hypothesis A16 : ArmBudAS.arm_stmtAxTSB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 16%N.
  Hypothesis A17 : ArmBudAS.arm_stmtAxTSB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 17%N.
  Hypothesis A18 : ArmBudAS.arm_stmtAxTSB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 18%N.
  Hypothesis A19 : ArmBudAS.arm_stmtAxTSB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 19%N.
  Hypothesis A20 : ArmBudAS.arm_stmtAxTSB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 20%N.
  Hypothesis A21 : ArmBudAS.arm_stmtAxTSB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 21%N.
  Hypothesis A22 : ArmBudAS.arm_stmtAxTSB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 22%N.
  Hypothesis A23 : ArmBudAS.arm_stmtAxTSB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 23%N.
  Hypothesis A24 : ArmBudAS.arm_stmtAxTSB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 24%N.
  Hypothesis A25 : ArmBudAS.arm_stmtAxTSB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 25%N.
  Hypothesis A26 : ArmBudAS.arm_stmtAxTSB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 26%N.
  Hypothesis A27 : ArmBudAS.arm_stmtAxTSB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 27%N.
  #[local] Abbreviation TGT := (zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Ltac afrag_open F SPE SP FP MI := afrag_openA librep hp AI glob_shzA F SPE SP FP MI.

  (** the 11-15 ARMS hypothesis, from the 28 statements: one sentence per arm (   ) *)
  Lemma ARMS : forall k, (k < 28)%N ->
    ArmBudAS.arm_stmtAxTSB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA k.
  Proof.
    intros k Hk.
    assert (CASES : k = 0%N \/ k = 1%N \/ k = 2%N \/ k = 3%N \/ k = 4%N \/ k = 5%N \/ k = 6%N \/ k = 7%N \/ k = 8%N \/ k = 9%N
                    \/ k = 10%N \/ k = 11%N \/ k = 12%N \/ k = 13%N \/ k = 14%N \/ k = 15%N \/ k = 16%N \/ k = 17%N \/ k = 18%N
                    \/ k = 19%N \/ k = 20%N \/ k = 21%N \/ k = 22%N \/ k = 23%N \/ k = 24%N \/ k = 25%N \/ k = 26%N \/ k = 27%N) by lia.
    destruct CASES as [E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|E]]]]]]]]]]]]]]]]]]]]]]]]]]];
      subst k.
    - exact A00. - exact A01. - exact A02. - exact A03. - exact A04. - exact A05. - exact A06.
    - exact A07. - exact A08. - exact A09. - exact A10. - exact A11. - exact A12. - exact A13.
    - exact A14. - exact A15. - exact A16. - exact A17. - exact A18. - exact A19. - exact A20.
    - exact A21. - exact A22. - exact A23. - exact A24. - exact A25. - exact A26. - exact A27.
  Qed.

  Lemma dtD_ops_28 : dtD_ops TGT = 28%N.
  Proof. reflexivity. Qed.

  Theorem frag_FL_proofA : A_S04_FL.frag_FL_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA.
  Proof.
    unfold A_S04_FL.frag_FL_stmtA.
    intros F K SPE RNG d st m T sv raw x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 FR fc
      SP FP MI SPR SLI DC RB RNE BS BOK BLE BSK DI AR NB RVF FC EK SM2 UW RAM BUD.
    afrag_open F SPE SP FP MI.
    pose proof ESP as ESP'. unfold A_TRF_SIZE in ESP'. rewrite <- ES1 in TS.
    destruct (frame_ctxA _ _ _ _ SP FP) as (S1L & S1H & RS1).
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E12 & _).
    pose proof (vw_budget _ WF) as WB. pose proof (vw_steps _ WF) as WS. pose proof (vw_step_max _ WF) as WSM.
    (* the frame word 504 (&V.steps), cut out of the contract's frame cells *)
    assert (W504 : rw_cells psegs m (ac_s1 F + 504) [C8 (Z_to_bv 64 (V_A F + 80))]).
    { destruct (sprivXA_open _ _ _ _ _ SPR) as (Xa & hva & sna & swa & h2a & fsva & _ & AFa & _ & _).
      pose proof (slot504A _ _ _ _ _ (aframe_loA _ _ _ _ _ _ _ _ _ AFa)) as W.
      replace (ac_fr F + 560) with (V_A F + 80) in W by (unfold V_A, A_V_OFF; lia). exact W. }
    rewrite dtD_ops_28. cbv zeta.
    set (d1 := sd_steps d (d_steps d + 1)) in *.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_tr_closeA.implMDA_modify_bindA. cbv beta.
    fold d1.
    (* the dispatch block: op := raw % 28, steps++, the table jump (A_S04_FL_walk.tr_DA) *)
    apply A_zallocA.implMDA_prefix.
    pose proof (wf_steps _ WFC) as WST. unfold zu64 in WST.
    apply (A_S04_FL_walk.tr_DA RNG _ F SPE raw c m FR fc x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31).
    - exact VIM.
    - exact V.
    - exact WST.
    - rewrite E12. lia.
    - exact MEMI.
    - exact W504.
    - right. unfold A_V_SIZE, ARM_STACK_A in *. lia.
    - exact FP6.
    - eapply ExecF.rng_sub; [exact RS1| lia| lia].
    - first [exact FP3| eapply ExecF.rng_sub'; [exact FP3| lia]].
    - exact RB.
    - intros k m1 y10 y11 y12 y13 HK0 EK0 V1 MU1 WM1 MI1. subst k. apply ExecF.evtF_done.
      (* MemInvA at d1 (steps + 1), the frame predicate, presFA *)
      assert (C1 : MemInvA librep hp AI glob_shzA F RNG d1 st m1 /\ sprivXA F SPE T sv m1 /\ presFA AI F (winFA F SPE) m m1).
      { eapply (frag_closeA librep hp AI glob_shzA LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F K SPE RNG d d1 st m m1 T sv
                  c (A_S04_FL_walk.inc_stepsA c) LA LBL errv _ (ac_lo F + 4096) SP MO SPR MU1 WM1 MI1);
          [eapply stk_munchA; [| exact MU1| exact WM1| cbn; split; [lia| exact I]];
             destruct STK as (S0 & S1 & S2); split; [exact S0|]; split; [lia|]; intros a Ha; apply S2; unfold ARM_STACK_A in *; lia
          | constructor; [left; cbn; unfold A_V_SIZE; lia| constructor]
          | lia| unfold ARM_STACK_A in ALS; lia| exact V1
          | unfold A_S04_FL_walk.inc_stepsA, d1; vm_rel_fromA REL
          | unfold d1; destruct WF; constructor; dvcbnA; try assumption; lia| reflexivity..]. }
      destruct C1 as (MI1' & SPR1 & PR1).
      assert (EK1 : exit_kitA m1).
      { eapply ekit_MemInvA; [exact EKP| exact PR1| exact MI1'| exact EK]. }
      (* the frame the arm takes *)
      destruct (sprivXA_open _ _ _ _ _ SPR1) as (X0 & hv0 & sn0 & sw0 & h20 & fsv0 & FSZ & AF1 & SR1 & AK1).
      (* the fake-frame header's four shadow bytes are mapped (11-15 r1): fkprivA's 7th conjunct *)
      assert (HSW : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.wr_at psegs m1 (shadow_of (ac_fr F)) 4)
        by (destruct SR1 as (_ & (_ & _ & _ & _ & _ & _ & HS & _) & _); exact (proj2 HS)).
      (* the arm, entered at its first instruction *)
      assert (HK : (Z.to_N raw mod 28 < 28)%N) by (apply N.mod_lt; discriminate).
      assert (EOP : Z.of_N (Z.to_N raw mod 28) = raw mod 28) by (rewrite N2Z.inj_mod, Z2N.id by lia; reflexivity).
      assert (EKN : Z.to_N (raw mod 28) = (Z.to_N raw mod 28)%N).
      { apply N2Z.inj. rewrite EOP. apply Z2N.id. pose proof (Z.mod_pos_bound raw 28 ltac:(lia)). lia. }
      rewrite EKN.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
      { eapply (ARMS (Z.to_N raw mod 28)%N HK F RNG d1 st T X0 hv0 sn0 sw0 h20 fsv0
                  x1 (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP_A) x5 x6 x7 (Z_to_bv 64 SPE) y10 y11 y12 y13 x14 x15 x16 x17
                  x18 x19 (Z_to_bv 64 (raw mod 28)) (Z_to_bv 64 1) x28 x29 x30 x31 FR fc m1).
        all: try (first [exact AOK| exact ESP| exact FP| exact MI1'| exact FSZ| exact AF1| exact AK1| exact DI| exact AR
                        | exact BOK| exact BLE| exact BSK| exact NB| exact RVF| exact FC| exact EK1| exact SM2| exact BUD
                        | exact (spctx_s0_topA F K SPE SP)| exact (trrec_ofA F K SPE T sv m1 SP SPR1 UW RAM)| exact HSW
                        | reflexivity]).
        rewrite EOP. reflexivity. }
      (* at the join: the arm's post is the fragment's *)
      intros [u d'] s' RNG' ms' (FPL & AP & BPO). cbn [snd] in BPO |- *.
      unfold arm_postA in AP.
      destruct AP as (ra' & t0' & t1' & t2' & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & c2 & c3 & c4 & c5 & t3' & t4' & t5' & t6'
                      & X' & hv' & h2' & FR' & fc' & m' & EMS & FC' & MI' & AF' & AK' & PRV & FLR).
      split; [exact FPL|].
      exists ra', t0', t1', t2', b0, b1, b2, b3, b4, b5, b6, b7, c2, c3, c4, c5, t3', t4', t5', t6', FR', fc', m'.
      split; [exact EMS|]. split; [exact FC'|]. split; [exact MI'|]. split; [| split; [| split]].
      + (* the frame predicate, closed from the frame the arm hands back *)
        eapply (sprivXA_close F SPE T X' hv' sn0 sw0 h2' fsv0 sv m' FSZ AF'); [| exact AK'].
        (*     (2): each side goal by lia over the facts it needs only (11-15: one unfold .. in *; lia over the whole
           context, 12.3 s u on r2) *)
        eapply (sprestA_presFA AI F SPE sv fsv0 m1 m' SR1 PRV);
          [ exact FK5| exact FR32| clear - VF; lia| clear - VF ALS; unfold ARM_STACK_A in ALS; lia| exact A32
          | clear - ESP' TS; lia| clear - SAB AB47; lia ].
      + eapply presFA_trans; [exact PR1|]. eapply presFA_weaken; [exact PRV|].
        intros a Ha. unfold winFA. right. unfold winArmA, V_A, A_V_OFF, A_V_SIZE, A_FK_LOC in Ha.
        change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048. lia.
      + rewrite EOP in FLR. exact FLR.
      + exact BPO.
  Qed.
End FrFL.
