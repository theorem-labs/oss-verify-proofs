(*                         (                ;             ,    ,     ,    ,    ): PROOF of the FIXED statement
                       (             for            ; 4c485d91): Theorem AU_S08_TD_segment, the eight teardown fragments
   target_run+0x3ae0 .. +0x3b38 of the r2 ASan+UBSan pin 82286177 (api r2         , lps         ).
   Built over       alone (   ): the statements                              + AU_S08_TD and             placed by l0bk.
   PART 1, the six register-only walks (my au_s08/src/AU_S08_TD_walk.v, the evtF form, symbol + offset):
     head +0x3ae0 [li a0,64 ; ld s6,456(s1)] (the slot load under fpA: ASpFrags 48d88c85); ohead +0x3ae8 [li s2,0 ; mv s3,a0 ;
     mv s4,s6]; itail +0x3b08 [add s4,s4,24 ; addw s2,s2,1 ; bne s4,s11]; otail +0x3b14 [addw a0,s3,-1 ; bltu s8,s3];
     TD2 head +0x3b1c [li s2,0 ; li s3,16]; TD2 tail +0x3b30 [addw s2,s2,1 ; bne s2,s3].
   PART 2, the two bodies (TD1 +0x3af4, TD2 +0x3b24): the 11-15 Both D17b/Both/DUA/Sp/A_fr_TD.v Section FrTDA (0 replay
   lines,      route), module paths by                   over              , then these AU edits only:
     - the walks are my AU kit Sp/A_tr_TDB (        , the AU registers lregsA: no lregs0 change), under the AU site
       Sites/dsl_hclear_segA_r2 (         's proof, Section hypothesis MSETF there and here);
     - the kill entries Sp.A_hclearA.A_DEFLATE_END / A_INFLATE_END (ASpMach's am_kill_*A since       ; no _M copies);
     - implMDA_modify_bindA restated from Both A_fr_FL (   ; A_fr_FL is AU_S04_FL's row proof, not a kit), implMDA_bindDA
       from Sp/ASpKitTD (2652b436);
     - the AU statements bind x25 (TD1) and x20 x22 x25 (TD2); the return points are ASpFrags.A_TR_TDI / A_TR_TD2T;
     - AU tr_s1_cases takes 1024 <= SPE (Both 512); the AU frame kits bound SPE by ASpFrame.A_TR_REAL (Both: the literals
       480 / 512), unfolded at sprivA_munchVSS and the four sprivA_presFA calls;
     -     speed: hclr_windowA's window disjointness lia runs over its arithmetic facts only (1.90 -> under 0.5 s u).
   Section hypotheses (Section FrTDA): the 11-15 A_fr_TD Section's: MSETF (CalleeF6a.asan_memset_run6aF, the hclear site
   proof's own) and the arm_machA fields LR_FRAME, LR_VM, GS_FRAME, ACI_FILE, ACI_BUF, LR_CLEAR, LR_KINDS, LR_HP_NONE,
   AM_KILL_DEF, AM_KILL_INF (Sp/ASpMach lr_frameA .. am_kill_infA). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmStmtA ASpFrame ASpInv SpineStmtA ASpFrags.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Notation wz z := (Z_to_bv 64 z).

Local Ltac unf := unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.lregsA,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.A_TR_TDO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.A_TR_TD1,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.A_TR_TDI, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.A_TR_TDT,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.A_TR_TD2I, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.A_TR_TD2,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.A_TR_TD2T, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.A_TR_END in *.

Local Ltac swrap := repeat match goal with |- context [Z_to_bv 64 (bv_swrap 32 ?e)] => rewrite (swrap32_id e) by lia end.

(** 11-15 D17b/DP/Sp/P_mut_lib.v l.66 (as my DU P_tails) *)
Lemma land_ones64' : forall x, Z.land x 18446744073709551615 = x mod 2^64.
Proof. intros x. change 18446744073709551615 with (Z.ones 64). apply Z.land_ones. lia. Qed.

(* zify_cond leaves a compare as [Z.land x (2^64 - 1)] terms: as [x mod 2^64], then the bounds drop the mod *)
Local Ltac lfB :=
  first [ lia
        | match goal with H : context [Z.land _ 18446744073709551615] |- _ =>
            rewrite !land_ones64' in H end; Z.div_mod_to_equations; lia
        | Z.div_mod_to_equations; lia ].

(** page_round_up_Z n >= n (LPS State: (n + 4095) / 4096 * 4096) *)
Lemma page_round_up_ge : forall n, n <= page_round_up_Z n.
Proof. intros n. unfold page_round_up_Z, page_size. Z.div_mod_to_equations. lia. Qed.

(** head +0x3ae0: li a0,64 ; ld s6,456(s1) (slot ta_vh = V + 192). Proved in the CORRECTED form (                   
    fpA F RNG after spctx_okA;                                   ); the published statement lacks fpA and is false. *)
Lemma au_TD_head_fpA {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} :
  forall (F : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.actxA) (K : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.spconst) (SPE : Z)
         (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem)
         (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.trslotsA) (sv : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.svregs)
         (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.spctx_okA F K SPE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.fpA F RNG ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.sprivA F SPE s sv m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.slots_invA F K s ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG
      (fun ms' => ms' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.lregsA F SPE x1 x5 x6 x7 (wz 64) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.V_A F + 192)) x25 x28 x29 x30 x31)
                           FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.A_TR_TDO) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs))
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31) FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.A_TR_TD) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
Proof.
  intros F K SPE RNG m s sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 FR fc SC FP PV SI.
  destruct SC as (AOK & _ & ES & ESP & S16 & LO & SP0 & _).
  pose proof AOK as (_ & A2 & A3 & _).
  destruct FP as (FP1 & _).
  destruct PV as ((_ & _ & _ & R4) & _).
  destruct SI as (SCX & _). unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.slots_ctxA in SCX. cbv zeta in SCX.
  destruct SCX as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                   & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HV & _ & _).
  (* the slot word: run 4's 12th cell, s1 + 368 + 88 *)
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.wcells, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_run4 in R4.
  cbn [map] in R4.
  match type of R4 with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells _ _ _ ?L =>
    assert (E : L = firstn 11 L ++ skipn 11 L) by (symmetry; apply firstn_skipn) end.
  rewrite E in R4. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app in R4. destruct R4 as [_ R4]. cbn [firstn skipn] in R4.
  match type of R4 with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells _ _ _ ?L2 =>
    assert (E2 : L2 = firstn 1 L2 ++ skipn 1 L2) by (symmetry; apply firstn_skipn) end.
  rewrite E2 in R4. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app in R4. destruct R4 as [R4 _]. cbn [firstn skipn] in R4.
  rewrite HV in R4.
  match type of R4 with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells _ _ ?A _ =>
    replace A with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_s1 F + 456) in R4
      by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN4; cbn; lia) end.
  (* its footprint: [s1+456, s1+464) inside fpA's stack range [ac_lo, al_top) *)
  assert (SPEB : 1024 <= SPE).
  { pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN in AR.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.SpineStmtA.TR_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.SpineStmtA.A_TR_FRAME,
           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ARM_STACK_A in LO. lia. }
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.tr_s1_cases SPE SPEB S16) as (TS & _).
  pose proof (page_round_up_ge (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_sp0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) - 0xa0)) as PR.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top in FP1.
  assert (RG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_s1 F + 456) 8).
  { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FP1| |];
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ARM_STACK_A in A3; lia. }
  unf. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.A_TR_TD.
  zstep. zstep. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. reflexivity.
Qed.

(** ohead +0x3ae8 (k in a0, s6 = V + 192): li s2,0 ; mv s3,a0 ; mv s4,s6 *)
Lemma au_TD_ohead : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.frag_TD_ohead_stmtA.
Proof.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.frag_TD_ohead_stmtA. intros. unf.
  zstep. zstep. zstep. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. reflexivity.
Qed.

(** itail +0x3b08: add s4,s4,24 ; addw s2,s2,1 ; bne s4,s11 (s11 = V + 576) -> +0x3af4, else +0x3b14 *)
Lemma au_TD_itail : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.frag_TD_itail_stmtA.
Proof.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.frag_TD_itail_stmtA.
  intros F SPE RNG k i m x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x25 x28 x29 x30 x31 FR fc V0 VB IR. unf.
  zstep. zstep. zstep.
  destruct (Z.eq_dec (i + 1) 16) as [E16|N16].
  - brF_f_by Br lfB. clear Br. swrap.
    replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.V_A F + 192 + 24 * i + 24)
      with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.V_A F + 192 + 24 * (i + 1)) by lia.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    rewrite E16. replace (16 <? 16) with false by reflexivity. cbv beta iota. rewrite <- E16. reflexivity.
  - brF_t_by Br lfB. clear Br. swrap.
    replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.V_A F + 192 + 24 * i + 24)
      with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.V_A F + 192 + 24 * (i + 1)) by lia.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    rewrite (proj2 (Z.ltb_lt (i + 1) 16) ltac:(lia)). reflexivity.
Qed.

(** otail +0x3b14 (k in s3, s8 = 1): addw a0,s3,-1 ; bltu s8,s3 -> +0x3ae8, else +0x3b1c *)
Lemma au_TD_otail : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.frag_TD_otail_stmtA.
Proof.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.frag_TD_otail_stmtA.
  intros F SPE RNG k m x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x25 x28 x29 x30 x31 FR fc KR. unf.
  zstep. swrap. replace (k + -1) with (k - 1) by lia || idtac.
  zstep. destruct (Z.eq_dec k 1) as [E1|N1].
  - brF_f_by Br lfB. clear Br. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    subst k. replace (1 <? 1) with false by reflexivity. cbv beta iota. reflexivity.
  - brF_t_by Br lfB. clear Br. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    rewrite (proj2 (Z.ltb_lt 1 k) ltac:(lia)). reflexivity.
Qed.

(** TD2 head +0x3b1c: li s2,0 ; li s3,16 *)
Lemma au_TD2_head : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.frag_TD2_head_stmtA.
Proof.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.frag_TD2_head_stmtA. intros. unf.
  zstep. zstep. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. reflexivity.
Qed.

(** TD2 tail +0x3b30 (s3 = 16): addw s2,s2,1 ; bne s2,s3 -> +0x3b24, else +0x3b38 *)
Lemma au_TD2_tail : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.frag_TD2_tail_stmtA.
Proof.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.frag_TD2_tail_stmtA.
  intros F SPE RNG i m x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x25 x28 x29 x30 x31 FR fc IR. unf.
  zstep. swrap. zstep. destruct (Z.eq_dec (i + 1) 16) as [E16|N16].
  - brF_f_by Br lfB. clear Br. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    rewrite E16. replace (16 <? 16) with false by reflexivity. cbv beta iota. reflexivity.
  - brF_t_by Br lfB. clear Br. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    rewrite (proj2 (Z.ltb_lt (i + 1) 16) ltac:(lia)). reflexivity.
Qed.

(** head, against the PUBLISHED corrected statement (ASpFrags          in       l0bc: fpA F RNG after spctx_okA) *)
Lemma au_TD_head {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} :
  @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.frag_TD_head_stmtA rc.
Proof. exact (@au_TD_head_fpA rc). Qed.

(** ** The two bodies: 11-15 Both D17b/Both/DUA/Sp/A_fr_TD.v Section FrTDA (    names), AU edits only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslState. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateState. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Image. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ZBridge. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Walk. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Arr. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Frame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplAKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ASpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ASpInv. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ASpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import ASpPure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ASpKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ASpKitW. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ASpKitTD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_tr_J. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_tr_TDB. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ASpFrags. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ASpClose.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hclearA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpecA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require dsl_hclear_segA_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_S08_TD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).

Section FrTDA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable zkill_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zkill_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable librep : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem -> Prop.
  Hypothesis MSETF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.asan_memset_run6aF.
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.in_ablk3 LBL a \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.in_ablk3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.lib_arenaA LA) a \/ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_LO <= a < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_HI)
        \/ (exists a', (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.in_ablk3 LBL a' \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.in_ablk3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.lib_arenaA LA) a') /\ a = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a')) ->
       m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) /\ (wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None -> wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d -> librep m d' ps LA LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI) a ->
       m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a))
       /\ (wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) <> None -> wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT_BUF /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis LR_CLEAR : forall m d ps LA LBL i, librep m d ps LA LBL -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.lib_payload (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN i (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty)) = false ->
    librep m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.hclr i d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.set_nthN i ps 0) LA LBL.
  Hypothesis LR_KINDS : forall m d ps LA LBL e, librep m d ps LA LBL -> In e (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) ->
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_kind e = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_DEF <-> exists z ds, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p e = Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_def z ds))
    /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_kind e = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_INF <-> exists z st, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p e = Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_inf z st))
    /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_kind e = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p e = None) /\ (exists pv, hp (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p e) pv /\ 0 <= pv < 2^64)
    /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_kind e = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_RAW <-> exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p e = Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_raw bs))
    /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_kind e = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_ZBUF <-> exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p e = Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_zbuf bs)).
  Hypothesis LR_HP_NONE : forall pv, hp None pv <-> pv = 0.
  Hypothesis AM_KILL_DEF : forall F d i z ds pv, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN i (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty) = Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_def z ds) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.kill_stmtA librep hp AI glob_shzA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hclearA.A_DEFLATE_END (zkill_def z ds) pv F i d.
  Hypothesis AM_KILL_INF : forall F d i z st pv, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN i (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty) = Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_inf z st) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.kill_stmtA librep hp AI glob_shzA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hclearA.A_INFLATE_END (zkill_inf z st) pv F i d.
  #[local] Abbreviation MINV := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.MemInvA librep hp AI glob_shzA).

  (**      from 11-15 Both A_fr_FL (l.64), restated here (A_fr_FL is AU_S04_FL's row proof, not a kit) *)
  Lemma implMDA_modify_bindA : forall {B} RNG (f : DS -> DS) (k : unit -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj B) (d : DS) s Q ms,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (k tt (f d)) s Q ms -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify f) k d) s Q ms.
  Proof.
    intros B RNG f k d s Q ms H. unfold bindD, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify, modifyD.
    eapply (ImplAKit.implMDA_bind RNG _ _ s (fun p s' RNG' ms' => p = (tt, f d) /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
    - apply ImplAKit.implMDA_ret. apply ExecF.evtF_done. auto.
    - intros p s' RNG' ms' (-> & -> & -> & ->). cbn [fst snd]. exact H.
  Qed.

  (** what dsl_hclear's clearing path leaves, closed: the window is an arm window and a [win_vss] window; the stack's
      zero shadow over ARM_STACK_A, stdout, the scratch layer, the private cells and presFA carry across it *)
  Lemma hclr_windowA : forall F K SPE RNG (d : DS) st m m' s sv c LA LBL errv i,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.spctx_okA F K SPE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAo librep hp AI glob_shzA F RNG d st m c LA LBL errv -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.sprivA F SPE s sv m -> 0 <= i < 16 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hclearA.hclr_mem (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.V_A F) i (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_sp F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lo F) c m m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.warmA F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hclearA.hclear_ws (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.V_A F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VH_OFF + 24 * i) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_sp F)) []
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_sp F) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ARM_STACK_A /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.stdout_file m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so st) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.scratch_okA m' d LA
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.sprivA F SPE s sv m' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.presFA AI F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.winFA F SPE) m m'.
  Proof.
    intros F K SPE RNG d st m m' s sv c LA LBL errv i SP MO SPR IR (V' & MU & WM & MI' & ST' & SZ4).
    pose proof SP as (AOK & FK5 & ES1 & ESP & SPE16 & LOS & SP0 & SAB & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF3 & UZ2 & UZ1 & RV & VIM
                       & VAB & SMF0 & SMF3b & _).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC
                      & SZ0 & SW & SHZV & GLOB & VHU & PENA).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (FKA _ FK5) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FKF.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048 in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FKF.
    assert (SPA : 1024 <= SPE) by (unfold TR_STACK_A, A_TR_FRAME, ARM_STACK_A in LOS; lia).
    pose proof (tr_s1_cases SPE SPA SPE16) as (TS & _).
    assert (VF : 0 <= ac_fr F /\ ac_fr F + 2048 <= ac_lo F /\ V_A F + 648 <= ac_lo F) by (unfold V_A, A_V_OFF in *; lia).
    unfold ARM_STACK_A in ALS.
    pose proof (div8_bounds (ac_sp F - 4128)). pose proof (div8_bounds (ac_sp F)). pose proof (div8_bounds (ac_lo F + 4096)).
    assert (N4 : Z.of_nat (nshz (ac_sp F - 4128) 4096) = 512)
      by (rewrite nshz_val by lia; Z.div_mod_to_equations; lia).
    set (W := A_hclearA.hclear_ws (V_A F + VH_OFF + 24 * i) (ac_sp F)) in MU |- *.
    assert (WA : warmA F W []).
    { subst W. unfold A_hclearA.hclear_ws, warmA. rewrite N4.
      constructor; [| constructor; [| constructor; [| constructor]]]; cbn [fst snd].
      - right. right. left. unfold VH_OFF, V_A, A_V_OFF, A_V_SIZE in *. lia.
      - left. lia.
      - right. left. rewrite !shadow_of_div. Z.div_mod_to_equations. lia. }
    assert (HWS : win_vss F (ac_sp F - 4128) W).
    { subst W. unfold A_hclearA.hclear_ws, win_vss. rewrite N4.
      constructor; [| constructor; [| constructor; [| constructor]]]; cbn [fst snd].
      - left. unfold VH_OFF, V_A, A_V_OFF, A_V_SIZE in *. lia.
      - right. left. lia.
      - right. right. rewrite !shadow_of_div. Z.div_mod_to_equations. lia. }
    assert (SI : scr_ivsA LA []) by (intros iv []).
    (* a range of the image, a block below ATOP apart from V, misses the window *)
    assert (DJW : forall A k, 0 <= k -> (A + k <= V_A F \/ V_A F + A_V_SIZE <= A) -> A + k <= ac_sp F - 4128 ->
                    (A + k <= SHB \/ HIGHMEM_LO <= A) -> disjoint_from W A k).
    { intros A k K0 D1 D2 D3. subst W. unfold A_hclearA.hclear_ws. cbn [disjoint_from]. rewrite N4.
      rewrite !shadow_of_div. unfold VH_OFF, V_A, A_V_OFF, A_V_SIZE, amem_rng, SHB, HIGHMEM_LO in *.
      (*     speed: only the window's arithmetic (1.90 s u over the whole context) *)
      repeat split; first [clear - K0 D1 D2 D3 IR ALO ALS AAB AB47 AL; lia | lia]. }
    split; [exact WA|].
    split.
    { eapply (stk_shz0_join W m m' (ac_sp F) 4128); [unfold ARM_STACK_A; lia| reflexivity| Z.div_mod_to_equations; lia
                                                   | unfold ARM_STACK_A; lia| lia| exact SZ0| exact MU| | exact SZ4].
      subst W. unfold A_hclearA.hclear_ws. cbn [disjoint_from]. rewrite N4.
      rewrite nshz_val by (unfold ARM_STACK_A; lia). rewrite !shadow_of_div.
      unfold VH_OFF, V_A, A_V_OFF, A_V_SIZE, amem_rng, SHB, HIGHMEM_LO, ARM_STACK_A in *.
      Z.div_mod_to_equations. repeat split; lia. }
    split.
    { eapply stdout_file_munchA; [exact SO| exact MU| apply DJW| apply DJW]; unfold V_A, A_V_OFF, A_V_SIZE, SHB in *; lia. }
    split.
    { eapply scratch_okA_munchD; [exact SCR| reflexivity| exact MU| apply DJW; unfold V_A, A_V_OFF, A_V_SIZE, SHB in *; lia..|].
      intros b Hb. assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
      pose proof (V_apart_blk AI F RNG st LA LBL m HP (actx_okA_site F AOK) b HbL) as VB.
      pose proof (blkA_range AI (ac_L F) RNG (psa_m st) F LA LBL m b HP HbL) as (BK & B1 & BR).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK.
      apply DJW; unfold SHB, HIGHMEM_LO in *; lia. }
    split.
    { eapply sprivA_munchVSS; [exact SPR| exact MU| exact WM| exact HWS| exact RV| | | | | | exact ES1| | |];
        unfold amem_rng, SHB, HIGHMEM_LO, TR_STACK_A, A_TR_FRAME, ARM_STACK_A, A_TR_REAL in *; lia. }
    eapply presFA_weaken; [exact (presF_armA AI F RNG st LA LBL m m' _ _ HP (actx_okA_site F AOK) MU WM WA SI)|].
    intros a Ha. unfold winFA. right. unfold winVA, V_A, A_V_OFF, A_V_SIZE in Ha.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048. lia.
  Qed.

  (** the opened invariant and the context facts every body uses *)
  #[local] Ltac td_open SP FP MO :=
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX
                      & RTC & SZ0 & SW & SHZV & GLOB & VHU & PENA);
    pose proof SP as (AOK & FK5 & ES1 & ESP & SPE16 & LOS & SP0 & SAB & _);
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF3 & UZ2 & UZ1 & RV & VIM
                       & VAB & SMF0 & SMF3b & _);
    pose proof FP as (FP1 & FP2 & FP3 & FP4 & FP5 & FP6 & FP7 & FP8 & FP9);
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_lo _) as AL; pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_hi _) as AH;
    pose proof (FKA _ FK5) as FKF;
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FKF;
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_FKC) with 2048 in FKF;
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FKF.

  (** dsl_hclear_segA's premises at target_run's sp, from the opened invariant *)
  Lemma td_hcl_preA : forall F K SPE RNG (d : DS) st m c LA LBL errv i kd p n,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.spctx_okA F K SPE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.fpA F RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAo librep hp AI glob_shzA F RNG d st m c LA LBL errv -> 0 <= i < 16 ->
    nth_error (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_h c) (Z.to_nat i) = Some (kd, p, n) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_tr_TDB.hcl_pre RNG m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_sp F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.V_A F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lo F) i c kd p n.
  Proof.
    intros F K SPE RNG d st m c LA LBL errv i kd p n SP FP MO IR NTH. td_open SP FP MO.
    assert (SPA : 1024 <= SPE) by (unfold TR_STACK_A, A_TR_FRAME, ARM_STACK_A in LOS; lia).
    pose proof (tr_s1_cases SPE SPA SPE16) as (TS & _).
    unfold ARM_STACK_A in ALS.
    pose proof (minv_wfcA librep hp AI glob_shzA _ _ _ _ _ c LA LBL errv AOK MO) as WFC.
    split; [exact V|]. split; [exact WFC|]. split; [unfold V_A, A_V_OFF; Z.div_mod_to_equations; lia|].
    split; [exact RV|]. split; [exact VIM|]. split; [exact MEMI|]. split; [lia|]. split; [exact NTH|].
    split; [exact RTC|]. split; [exact SHZV|]. split; [exact VHU|]. split; [exact STK|]. split; [lia|]. split; [lia|].
    split; [unfold V_A, A_V_OFF, VSIZE in *; lia|]. split; [Z.div_mod_to_equations; lia|]. split; [lia|].
    split; [unfold stk_shz0 in *; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub; [| | | | | exact SZ0];
            unfold ARM_STACK_A; lia|].
    split; [eapply ExecF.rng_sub'; [exact FP1| lia]|]. split; [eapply ExecF.rng_sub'; [exact FP3| lia]|].
    split; [exact FP6| exact FP7].
  Qed.

  Lemma frag_TD2_body_proofA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.frag_TD2_body_stmtA zkill_def zkill_inf librep hp AI glob_shzA.
  Proof.
    unfold frag_TD2_body_stmtA.
    intros F K SPE RNG d st m s sv i x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x25 x28 x29 x30 x31 FR fc
      SP FP MI SPR DC DINV IR FRM.
    destruct MI as (c & MC). apply MemInvAc_iff in MC. destruct MC as (LA & LBL & errv & MO).
    td_open SP FP MO.
    assert (SPA : 1024 <= SPE) by (unfold TR_STACK_A, A_TR_FRAME, ARM_STACK_A in LOS; lia).
    pose proof (tr_s1_cases SPE SPA SPE16) as (TS & _).
    unfold ARM_STACK_A in ALS.
    pose proof (minv_wfcA librep hp AI glob_shzA _ _ _ _ _ c LA LBL errv AOK MO) as WFC.
    destruct (slot_factsA librep hp LR_KINDS F d c m _ _ LBL i REL WF LR IR)
      as (kd & p & n & NTH & EKD & HPP & PR & EN & KD & KI & K0 & KDR).
    assert (L16 : (Z.to_nat i < length (mv_h c))%nat) by (pose proof (wf_h_len c WFC) as HL16; unfold NHANDLES in HL16; lia).
    set (e0 := nthN (Z.to_N i) (d_h d) h_empty) in *.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hclear, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.handle_at. apply implMDA_pure_bindA. cbn [fst snd]. fold e0. rewrite <- EKD.
    apply A_zallocA.implMDA_prefix.
    apply (A_tr_TD2_step (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_hclear_segA_r2_proof.dsl_hclear_segA_r2_proof _ MSETF) RNG _ F SPE (ac_lo F) i c
             kd p n m FR fc x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x25 x28 x29 x30 x31).
    - exact (td_hcl_preA F K SPE RNG d st m c LA LBL errv i kd p n SP FP MO IR NTH).
    - (* exit A: an empty slot: nothing happens but the frame *)
      intros K00 m' y10 y11 y12 y13 y14 V' MU' WM' MI' ST'. apply ExecF.evtF_done.
      rewrite (proj2 (Z.eqb_eq _ _) K00). apply A_zallocA.implMDA_retD. apply ExecF.evtF_done.
      assert (HWV : win_vs F (ac_sp F - 32) [(V_A F + VH_OFF + 24 * i, V_A F + VH_OFF + 24 * i + 24); (ac_sp F - 32, ac_sp F)]).
      { constructor; [left; cbn; unfold VH_OFF, V_A, A_V_OFF, A_V_SIZE; lia| constructor; [right; cbn; lia| constructor]]. }
      destruct (frag_closeA librep hp AI glob_shzA LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F K SPE RNG d d st m m' s sv c c LA LBL
                  errv _ (ac_sp F - 32) SP MO SPR MU' WM' MI' ST' HWV ltac:(lia) ltac:(lia) V' REL WF
                  eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) as (MI2 & SPR2 & PR2).
      split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_refl|].
      exists (Z_to_bv 64 A_TR_TD2T), x5, x6, x7, y10, y11, y12, y13, y14, x15, x16, x17, x28, x29, x30, x31, FR, fc, m'.
      split; [reflexivity|]. split; [exact FRM|]. split; [exact MI2|]. split; [exact SPR2|]. split; [exact PR2|].
      split; [exact DINV|].
      unfold hclear_relA. left. split; [| reflexivity].
      pose proof (vw_h_len _ WF) as HL16.
      pose proof (proj1 (Forall_forall _ _) (di_h0 _ DINV) e0
                    ltac:(subst e0; rewrite nthN_nth; apply nth_In; rewrite Z_nat_NA by lia; lia)) as H00.
      apply H00. rewrite <- EKD. exact K00.
    - (* exit B: a kind without destructor: the slot cleared *)
      intros N0 N3 N4 m' y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 HM. apply ExecF.evtF_done.
      rewrite (proj2 (Z.eqb_neq kd 0) N0). apply implMDA_modify_bindA. unfold z_killD.
      assert (NLP : lib_payload (h_p e0) = false).
      { destruct (h_p e0) as [[bs|bs|z ds|z st0]|] eqn:EP; try reflexivity; exfalso.
        - apply N3. apply (proj2 KD). exists z, ds. reflexivity.
        - apply N4. apply (proj2 KI). exists z, st0. reflexivity. }
      pose proof (hclr_windowA F K SPE RNG d st m m' s sv c LA LBL errv i SP MO SPR IR HM) as (WA & SZ' & SO' & SCR' & SPR' & PR').
      destruct HM as (V' & MU' & WM' & MI' & ST' & SZ4).
      assert (MINV' : MemInvAc librep hp AI glob_shzA F RNG (hclr (Z.to_N i) d) st m'
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_h c (A_hclearA.hclear_list (mv_h c) (Z.to_nat i)))).
      { eapply minv_clear_closeA; try eassumption.
        - eapply vm_rel_hclrA; try eassumption; lia.
        - reflexivity.
        - rewrite pws_hclearA by exact L16. rewrite set_nthN_set_nth, Z_nat_NA by lia. reflexivity. }
      destruct (h_p e0) as [[bs|bs|z ds|z st0]|] eqn:EP; try discriminate NLP.
      all: apply A_zallocA.implMDA_retD; apply ExecF.evtF_done.
      all: split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_refl|].
      all: exists (Z_to_bv 64 A_TR_TD2T), y5, y6, y7, y10, y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, FR, fc, m'.
      all: split; [reflexivity|]; split; [exact FRM|]; split; [eexists; exact MINV'|].
      all: split; [exact SPR'|]; split; [exact PR'|]; split; [apply dinv_clear_slotA; exact DINV|].
      all: unfold hclear_relA; right; split; [subst e0; rewrite <- EKD; lia| constructor; [reflexivity| apply incl_refl]].
    - (* exit C: K_DEF: deflateEnd by am_kill_defA *)
      intros E3 m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 HM. apply ExecF.evtF_done.
      rewrite (proj2 (Z.eqb_neq kd 0) ltac:(lia)). apply implMDA_modify_bindA. unfold z_killD.
      destruct (proj1 KD ltac:(unfold DslZlib.K_DEF; lia)) as (z & ds & EP). rewrite EP.
      pose proof (hclr_windowA F K SPE RNG d st m m' s sv c LA LBL errv i SP MO SPR IR HM) as (WA & SZ' & SO' & SCR' & SPR' & PR').
      destruct HM as (V' & MU' & WM' & MI' & ST' & SZ4).
      assert (MK : MemInvKcA librep hp AI glob_shzA F RNG (Z.to_N i) p d st m'
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_h c (A_hclearA.hclear_list (mv_h c) (Z.to_nat i))) LA LBL).
      { eapply minvK_closeA; try eassumption.
        - eapply vm_rel_hclrA; try eassumption; lia.
        - reflexivity.
        - eapply pws_hclear_restoreA; [exact NTH| lia]. }
      pose proof (AM_KILL_DEF F d (Z.to_N i) z ds p EP) as KS. unfold kill_stmtA in KS.
      eapply ImplAKit.implMDA_mono.
      { eapply (KS RNG st); [exact (actx_okA_site F AOK)| exact FP| exact MK| exact DINV
                            | rewrite unsigned_lit by lia; unfold KILL_STACK_A, ARM_STACK_A; lia
                            | rewrite unsigned_lit by lia; Z.div_mod_to_equations; lia
                            | reflexivity| reflexivity| rewrite unsigned_lit by (unfold A_TR_TD2T; lia); reflexivity
                            | reflexivity| exact FRM]. }
      cbv beta. intros [[] d'] st' RNG' ms' (LE & PO). unfold kill_postA in PO. cbn [snd] in PO.
      destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m'' & -> & FRM' & MI2
                      & PR2 & PA2 & STK2 & DINV' & KF & WMk).
      split; [exact LE|].
      exists (Z_to_bv 64 A_TR_TD2T), t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m''.
      replace (ret_pc (Z_to_bv 64 A_TR_TD2T)) with (Z_to_bv 64 A_TR_TD2T)
        by (symmetry; apply ret_pc_even; [unfold A_TR_TD2T; lia| reflexivity]).
      split; [reflexivity|]. split; [exact FRM'|]. split; [eexists; exact MI2|].
      split.
      { eapply sprivA_presFA; [exact SPR'| eapply presFA_weaken; [exact PR2| intros a0' []]| exact FK5| exact FR32| lia| lia
                              | exact ES1| exact A32| unfold A_TR_REAL; lia| lia]. }
      split; [eapply presFA_trans; [exact PR'| eapply presFA_weaken; [exact PR2| intros a0' []]]|].
      split; [exact DINV'|].
      unfold hclear_relA. right. split; [subst e0; rewrite <- EKD; lia| exact KF].
    - (* exit D: K_INF: inflateEnd by am_kill_infA *)
      intros E4 m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 HM. apply ExecF.evtF_done.
      rewrite (proj2 (Z.eqb_neq kd 0) ltac:(lia)). apply implMDA_modify_bindA. unfold z_killD.
      destruct (proj1 KI ltac:(unfold DslZlib.K_INF; lia)) as (z & st0 & EP). rewrite EP.
      pose proof (hclr_windowA F K SPE RNG d st m m' s sv c LA LBL errv i SP MO SPR IR HM) as (WA & SZ' & SO' & SCR' & SPR' & PR').
      destruct HM as (V' & MU' & WM' & MI' & ST' & SZ4).
      assert (MK : MemInvKcA librep hp AI glob_shzA F RNG (Z.to_N i) p d st m'
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_h c (A_hclearA.hclear_list (mv_h c) (Z.to_nat i))) LA LBL).
      { eapply minvK_closeA; try eassumption.
        - eapply vm_rel_hclrA; try eassumption; lia.
        - reflexivity.
        - eapply pws_hclear_restoreA; [exact NTH| lia]. }
      pose proof (AM_KILL_INF F d (Z.to_N i) z st0 p EP) as KS. unfold kill_stmtA in KS.
      eapply ImplAKit.implMDA_mono.
      { eapply (KS RNG st); [exact (actx_okA_site F AOK)| exact FP| exact MK| exact DINV
                            | rewrite unsigned_lit by lia; unfold KILL_STACK_A, ARM_STACK_A; lia
                            | rewrite unsigned_lit by lia; Z.div_mod_to_equations; lia
                            | reflexivity| reflexivity| rewrite unsigned_lit by (unfold A_TR_TD2T; lia); reflexivity
                            | reflexivity| exact FRM]. }
      cbv beta. intros [[] d'] st' RNG' ms' (LE & PO). unfold kill_postA in PO. cbn [snd] in PO.
      destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m'' & -> & FRM' & MI2
                      & PR2 & PA2 & STK2 & DINV' & KF & WMk).
      split; [exact LE|].
      exists (Z_to_bv 64 A_TR_TD2T), t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m''.
      replace (ret_pc (Z_to_bv 64 A_TR_TD2T)) with (Z_to_bv 64 A_TR_TD2T)
        by (symmetry; apply ret_pc_even; [unfold A_TR_TD2T; lia| reflexivity]).
      split; [reflexivity|]. split; [exact FRM'|]. split; [eexists; exact MI2|].
      split.
      { eapply sprivA_presFA; [exact SPR'| eapply presFA_weaken; [exact PR2| intros a0' []]| exact FK5| exact FR32| lia| lia
                              | exact ES1| exact A32| unfold A_TR_REAL; lia| lia]. }
      split; [eapply presFA_trans; [exact PR'| eapply presFA_weaken; [exact PR2| intros a0' []]]|].
      split; [exact DINV'|].
      unfold hclear_relA. right. split; [subst e0; rewrite <- EKD; lia| exact KF].
  Qed.

  Lemma frag_TD1_body_proofA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.frag_TD1_body_stmtA zkill_def zkill_inf librep hp AI glob_shzA.
  Proof.
    unfold frag_TD1_body_stmtA.
    intros F K SPE RNG d st m s sv k i x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x25 x28 x29 x30 x31 FR fc
      SP FP MI SPR DC DINV KR IR FRM.
    pose proof MI as MI0.
    destruct MI as (c & MC). apply MemInvAc_iff in MC. destruct MC as (LA & LBL & errv & MO).
    td_open SP FP MO.
    assert (SPA : 1024 <= SPE) by (unfold TR_STACK_A, A_TR_FRAME, ARM_STACK_A in LOS; lia).
    pose proof (tr_s1_cases SPE SPA SPE16) as (TS & _).
    unfold ARM_STACK_A in ALS.
    pose proof (minv_wfcA librep hp AI glob_shzA _ _ _ _ _ c LA LBL errv AOK MO) as WFC.
    destruct (slot_factsA librep hp LR_KINDS F d c m _ _ LBL i REL WF LR IR)
      as (kd & p & n & NTH & EKD & HPP & PR & EN & KD & KI & K0 & KDR).
    assert (L16 : (Z.to_nat i < length (mv_h c))%nat) by (pose proof (wf_h_len c WFC) as HL16; unfold NHANDLES in HL16; lia).
    set (e0 := nthN (Z.to_N i) (d_h d) h_empty) in *.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.handle_at. apply implMDA_pure_bindA. cbn [fst snd]. fold e0. rewrite <- EKD.
    apply A_zallocA.implMDA_prefix.
    apply (A_tr_TD1_step (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_hclear_segA_r2_proof.dsl_hclear_segA_r2_proof _ MSETF) RNG _ F SPE (ac_lo F) k i c
             kd p n m FR fc x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x25 x28 x29 x30 x31).
    - exact (td_hcl_preA F K SPE RNG d st m c LA LBL errv i kd p n SP FP MO IR NTH).
    - exact KR.
    - (* exit A: another kind: nothing happens *)
      intros NK y10. apply ExecF.evtF_done.
      rewrite (proj2 (Z.eqb_neq _ _) NK). apply A_zallocA.implMDA_retD. apply ExecF.evtF_done.
      split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_refl|].
      exists x1, x5, x6, x7, y10, x11, x12, x13, x14, x15, x16, x17, x28, x29, x30, x31, FR, fc, m.
      split; [reflexivity|]. split; [exact FRM|]. split; [exact MI0|]. split; [exact SPR|]. split; [apply presFA_refl|].
      split; [exact DINV|].
      unfold td1_relA. fold e0. rewrite <- EKD, (proj2 (Z.eqb_neq _ _) NK). reflexivity.
    - (* exit B: the kind, without destructor: the slot cleared *)
      intros EK N3 N4 m' y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 HM. apply ExecF.evtF_done.
      rewrite (proj2 (Z.eqb_eq _ _) EK).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hclear, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.handle_at. apply implMDA_pure_bindA. cbn [fst snd]. fold e0. rewrite <- EKD.
      rewrite (proj2 (Z.eqb_neq kd 0) ltac:(lia)). apply implMDA_modify_bindA. unfold z_killD.
      assert (NLP : lib_payload (h_p e0) = false).
      { destruct (h_p e0) as [[bs|bs|z ds|z st0]|] eqn:EP; try reflexivity; exfalso.
        - apply N3. rewrite <- EK. apply (proj2 KD). exists z, ds. reflexivity.
        - apply N4. rewrite <- EK. apply (proj2 KI). exists z, st0. reflexivity. }
      pose proof (hclr_windowA F K SPE RNG d st m m' s sv c LA LBL errv i SP MO SPR IR HM) as (WA & SZ' & SO' & SCR' & SPR' & PR').
      destruct HM as (V' & MU' & WM' & MI' & ST' & SZ4).
      assert (MINV' : MemInvAc librep hp AI glob_shzA F RNG (hclr (Z.to_N i) d) st m'
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_h c (A_hclearA.hclear_list (mv_h c) (Z.to_nat i)))).
      { eapply minv_clear_closeA; try eassumption.
        - eapply vm_rel_hclrA; try eassumption; lia.
        - reflexivity.
        - rewrite pws_hclearA by exact L16. rewrite set_nthN_set_nth, Z_nat_NA by lia. reflexivity. }
      destruct (h_p e0) as [[bs|bs|z ds|z st0]|] eqn:EP; try discriminate NLP.
      all: apply A_zallocA.implMDA_retD; apply ExecF.evtF_done.
      all: split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_refl|].
      all: exists (Z_to_bv 64 A_TR_TDI), y5, y6, y7, y10, y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, FR, fc, m'.
      all: split; [reflexivity|]; split; [exact FRM|]; split; [eexists; exact MINV'|].
      all: split; [exact SPR'|]; split; [exact PR'|]; split; [apply dinv_clear_slotA; exact DINV|].
      all: unfold td1_relA; fold e0; rewrite <- EKD, (proj2 (Z.eqb_eq _ _) EK).
      all: unfold hclear_relA; right; split; [subst e0; rewrite <- EKD; lia| constructor; [reflexivity| apply incl_refl]].
    - (* exit C: K_DEF: deflateEnd by am_kill_defA *)
      intros EK E3 m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 HM. apply ExecF.evtF_done.
      rewrite (proj2 (Z.eqb_eq _ _) EK).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hclear, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.handle_at. apply implMDA_pure_bindA. cbn [fst snd]. fold e0. rewrite <- EKD.
      rewrite (proj2 (Z.eqb_neq kd 0) ltac:(lia)). apply implMDA_modify_bindA. unfold z_killD.
      destruct (proj1 KD ltac:(unfold DslZlib.K_DEF; lia)) as (z & ds & EP). rewrite EP.
      pose proof (hclr_windowA F K SPE RNG d st m m' s sv c LA LBL errv i SP MO SPR IR HM) as (WA & SZ' & SO' & SCR' & SPR' & PR').
      destruct HM as (V' & MU' & WM' & MI' & ST' & SZ4).
      assert (MK : MemInvKcA librep hp AI glob_shzA F RNG (Z.to_N i) p d st m'
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_h c (A_hclearA.hclear_list (mv_h c) (Z.to_nat i))) LA LBL).
      { eapply minvK_closeA; try eassumption.
        - eapply vm_rel_hclrA; try eassumption; lia.
        - reflexivity.
        - eapply pws_hclear_restoreA; [exact NTH| lia]. }
      pose proof (AM_KILL_DEF F d (Z.to_N i) z ds p EP) as KS. unfold kill_stmtA in KS.
      eapply ImplAKit.implMDA_mono.
      { eapply (KS RNG st); [exact (actx_okA_site F AOK)| exact FP| exact MK| exact DINV
                            | rewrite unsigned_lit by lia; unfold KILL_STACK_A, ARM_STACK_A; lia
                            | rewrite unsigned_lit by lia; Z.div_mod_to_equations; lia
                            | reflexivity| reflexivity| rewrite unsigned_lit by (unfold A_TR_TDI; lia); reflexivity
                            | reflexivity| exact FRM]. }
      cbv beta. intros [[] d'] st' RNG' ms' (LE & PO). unfold kill_postA in PO. cbn [snd] in PO.
      destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m'' & -> & FRM' & MI2
                      & PR2 & PA2 & STK2 & DINV' & KF & WMk).
      split; [exact LE|].
      exists (Z_to_bv 64 A_TR_TDI), t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m''.
      replace (ret_pc (Z_to_bv 64 A_TR_TDI)) with (Z_to_bv 64 A_TR_TDI)
        by (symmetry; apply ret_pc_even; [unfold A_TR_TDI; lia| reflexivity]).
      split; [reflexivity|]. split; [exact FRM'|]. split; [eexists; exact MI2|].
      split.
      { eapply sprivA_presFA; [exact SPR'| eapply presFA_weaken; [exact PR2| intros a0' []]| exact FK5| exact FR32| lia| lia
                              | exact ES1| exact A32| unfold A_TR_REAL; lia| lia]. }
      split; [eapply presFA_trans; [exact PR'| eapply presFA_weaken; [exact PR2| intros a0' []]]|].
      split; [exact DINV'|].
      unfold td1_relA. fold e0. rewrite <- EKD, (proj2 (Z.eqb_eq _ _) EK).
      unfold hclear_relA. right. split; [subst e0; rewrite <- EKD; lia| exact KF].
    - (* exit D: K_INF: inflateEnd by am_kill_infA *)
      intros EK E4 m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 HM. apply ExecF.evtF_done.
      rewrite (proj2 (Z.eqb_eq _ _) EK).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hclear, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.handle_at. apply implMDA_pure_bindA. cbn [fst snd]. fold e0. rewrite <- EKD.
      rewrite (proj2 (Z.eqb_neq kd 0) ltac:(lia)). apply implMDA_modify_bindA. unfold z_killD.
      destruct (proj1 KI ltac:(unfold DslZlib.K_INF; lia)) as (z & st0 & EP). rewrite EP.
      pose proof (hclr_windowA F K SPE RNG d st m m' s sv c LA LBL errv i SP MO SPR IR HM) as (WA & SZ' & SO' & SCR' & SPR' & PR').
      destruct HM as (V' & MU' & WM' & MI' & ST' & SZ4).
      assert (MK : MemInvKcA librep hp AI glob_shzA F RNG (Z.to_N i) p d st m'
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_h c (A_hclearA.hclear_list (mv_h c) (Z.to_nat i))) LA LBL).
      { eapply minvK_closeA; try eassumption.
        - eapply vm_rel_hclrA; try eassumption; lia.
        - reflexivity.
        - eapply pws_hclear_restoreA; [exact NTH| lia]. }
      pose proof (AM_KILL_INF F d (Z.to_N i) z st0 p EP) as KS. unfold kill_stmtA in KS.
      eapply ImplAKit.implMDA_mono.
      { eapply (KS RNG st); [exact (actx_okA_site F AOK)| exact FP| exact MK| exact DINV
                            | rewrite unsigned_lit by lia; unfold KILL_STACK_A, ARM_STACK_A; lia
                            | rewrite unsigned_lit by lia; Z.div_mod_to_equations; lia
                            | reflexivity| reflexivity| rewrite unsigned_lit by (unfold A_TR_TDI; lia); reflexivity
                            | reflexivity| exact FRM]. }
      cbv beta. intros [[] d'] st' RNG' ms' (LE & PO). unfold kill_postA in PO. cbn [snd] in PO.
      destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m'' & -> & FRM' & MI2
                      & PR2 & PA2 & STK2 & DINV' & KF & WMk).
      split; [exact LE|].
      exists (Z_to_bv 64 A_TR_TDI), t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m''.
      replace (ret_pc (Z_to_bv 64 A_TR_TDI)) with (Z_to_bv 64 A_TR_TDI)
        by (symmetry; apply ret_pc_even; [unfold A_TR_TDI; lia| reflexivity]).
      split; [reflexivity|]. split; [exact FRM'|]. split; [eexists; exact MI2|].
      split.
      { eapply sprivA_presFA; [exact SPR'| eapply presFA_weaken; [exact PR2| intros a0' []]| exact FK5| exact FR32| lia| lia
                              | exact ES1| exact A32| unfold A_TR_REAL; lia| lia]. }
      split; [eapply presFA_trans; [exact PR'| eapply presFA_weaken; [exact PR2| intros a0' []]]|].
      split; [exact DINV'|].
      unfold td1_relA. fold e0. rewrite <- EKD, (proj2 (Z.eqb_eq _ _) EK).
      unfold hclear_relA. right. split; [subst e0; rewrite <- EKD; lia| exact KF].
  Qed.
  (** THE SEGMENT: the eight teardown fragments of row AU_S08_TD (                   ,         ) *)
  Theorem AU_S08_TD_segment :
    @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_S08_TD.AU_S08_TD_head_stmt rc /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_S08_TD.AU_S08_TD_ohead_stmt
    /\ @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_S08_TD.AU_S08_TD_TD1_body_stmt rc zkill_def zkill_inf librep hp AI glob_shzA
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_S08_TD.AU_S08_TD_itail_stmt /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_S08_TD.AU_S08_TD_otail_stmt
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_S08_TD.AU_S08_TD_TD2_head_stmt
    /\ @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_S08_TD.AU_S08_TD_TD2_body_stmt rc zkill_def zkill_inf librep hp AI glob_shzA
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_S08_TD.AU_S08_TD_TD2_tail_stmt.
  Proof.
    split; [exact (@au_TD_head rc)|]. split; [exact au_TD_ohead|]. split; [exact frag_TD1_body_proofA|].
    split; [exact au_TD_itail|]. split; [exact au_TD_otail|]. split; [exact au_TD2_head|].
    split; [exact frag_TD2_body_proofA| exact au_TD2_tail].
  Qed.
End FrTDA.
