(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Inflate.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Bytes Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require stage_siteSA_stmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DsFrameSAU ASpPresSAU AFpZoneSAU ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteS A_keepWA A_hgetA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_zfmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_vnote.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A16_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require A_hsiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A16_walk SAU_A16_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation mfSA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA.
Local Notation wz z := (Z_to_bv 64 z).

 
Lemma mf_stage16 : forall k (d0 d : DS) p r, mfSA k d0 d -> d_pc d <= p <= d_fe d -> mfSA k d0 (sd_rng (sd_pc d p) r).
Proof.
  intros k d0 d p r M P. destruct M. destruct d. cbn in *.
  constructor; cbn; first [assumption | lia].
Qed.

 
Lemma mf_vnote1_16 : forall (d : DS) line, d_pc d <= d_fe d -> zlength line <= 239 ->
  mfSA 1 d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.vnote_dA true line d).
Proof.
  intros d line PC L. assert (L0 : 0 <= zlength line) by (unfold zlength; lia).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.vnote_dA. cbv zeta.
  destruct (d_terse d); [| destruct (_ <? _) eqn:W; [| apply Z.ltb_ge in W]].
  all: constructor; cbn.
  all: first [ reflexivity | lia | (exists []; reflexivity) | (exists [line]; reflexivity) ].
Qed.
 
Lemma mf_vnote16 : forall k (d0 d : DS) line, mfSA k d0 d -> 0 <= k -> zlength line <= 239 ->
  mfSA (k + 1) d0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.vnote_dA true line d).
Proof.
  intros k d0 d line M K L.
  pose proof (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_pcA _ _ _ M) as PC.
  pose proof (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_feA _ _ _ M) as FE.
  apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_transA k 1 d0 d _ M); [| exact K | lia].
  apply mf_vnote1_16; [lia | exact L].
Qed.

 
Lemma mf_alloc16 : forall k (d0 d : DS) bl n, mfSA k d0 d -> 0 <= k -> d_alloc_n d <= n <= d_alloc_n d + 2 ->
  mfSA (k + 2) d0 (sd_alloc_n (sd_blocks d bl) n).
Proof.
  intros k d0 d bl n M K N2.
  pose proof (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_pcA _ _ _ M) as PC.
  pose proof (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_feA _ _ _ M) as FE.
  apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_transA k 2 d0 d _ M); [| exact K | lia].
  constructor; cbn; first [ reflexivity | lia | (exists []; reflexivity) ].
Qed.

 
Lemma slot_len16 : forall {T} (l : list T) slot (v e : T), nthN slot l e = v -> v <> e -> (N.to_nat slot < length l)%nat.
Proof.
  intros T l slot v e E NE. destruct (Nat.lt_ge_cases (N.to_nat slot) (length l)) as [H|H]; [exact H|].
  exfalso. apply NE. rewrite <- E.
  first [ (rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.nthN_nth; apply nth_overflow; exact H)
        | (unfold nthN; apply nth_overflow; exact H) ].
Qed.

 
Lemma fmt_static16 :
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.fmt_staticA SAU16_FMT
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_zfmts.ZF_inf_setdict_n = true.
Proof. vm_compute. reflexivity. Qed.

Lemma fp_calls16 : forall n r,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.fp_calls
    (length OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_zfmts.ZF_inf_setdict_n)
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_zfmts.ZF_inf_setdict_n
    [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.PA_lu n;
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.PA_i r] = [].
Proof. intros. vm_compute. reflexivity. Qed.

 
Lemma args_static16 : forall n r (x14 x15 x16 x17 : word), 0 <= n < 2^64 -> -2^31 <= r < 2^31 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.args_staticA ([wz n; wz r; x14; x15; x16; x17] ++ [])
    [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.PA_lu n;
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.PA_i r].
Proof.
  intros n r x14 x15 x16 x17 HN HR. cbn [app OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.args_staticA].
  split; [| split; [| exact I]]; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.arg_staticA.
  - split; [exact HN|]. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (Z.of_N 64) with 64.
    apply Z.mod_small. exact HN.
  - split; [exact HR|]. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (Z.of_N 64) with 64.
    apply Z.mod_mod_divide. exists (2^32). reflexivity.
Qed.

Section Arm16SitesSA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.

   
  Lemma v_below16 : forall F, actx_siteA F -> V_A F + SAU_V_SIZE <= ac_lo F.
  Proof.
    intros F AOK.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & UZ2 & UZ1 & RVA & VIMA
                       & VAB).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (FKA _ INF) as FKF.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size]
      in FKF.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in FKF.
    unfold V_A, SAU_V_OFF, SAU_V_SIZE in *; lia.
  Qed.

  

  Lemma dfk_pres16 : forall (F : actxA) (FB : Z) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) st
      (LB : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock) (m0 m m' : word -> option byte),
    actx_okA F -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI (ac_L F) RNG st
                    (LB ++ ac_fk (arm_ctxA F FB)) m0 ->
    presFA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) m m' -> dfkA FB m -> dfkA FB m'.
  Proof.
    intros F FB RNG st LB m0 m m' AOK HA H (HD & (bs & HL) & HS).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DsFrameSAU.ds_fk_apartSAU AI F FB RNG st LB m0 HA AOK) as (ST & DJ).
    pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DsFrameSAU.ds_fk_fsizeSAU as FS.
    pose proof AOK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (cf & INc & VS) & _).
    assert (INB : In (ds_fkblkA FB) (ac_fk (arm_ctxA F FB))) by (unfold arm_ctxA, push_fkA; cbn [ac_fk]; left; reflexivity).
    assert (NV : forall a, FB <= a < FB + 1024 -> ~ winVA (arm_ctxA F FB) a).
    { intros a Ha WV. change (winVA F a) in WV. unfold winVA, V_A, SAU_V_OFF in WV. unfold SAU_V_OFF in VS.
      destruct (DJ _ INc) as [D|D];
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size]
          in D; lia. }
    assert (CL : forall a, FB <= a < FB + 1024 -> aclientA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) a).
    { intros a Ha. unfold aclientA. right; right; left. exists (ds_fkblkA FB). split; [exact INB|].
      unfold ds_fkblkA.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size].
      split; [lia| exact (NV a Ha)]. }
    split; [|split].
    - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.rw_cells_presFA AI); [exact H| exact HD|].
      intros a Ha. match type of Ha with _ <= _ < _ + ?n => assert (SZ : n = 24) by reflexivity; rewrite SZ in Ha; clear SZ end.
      apply CL. lia.
    - exists bs. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.rw_cells_presFA AI); [exact H| exact HL|].
      intros a Ha. match type of Ha with _ <= _ < _ + ?n => assert (SZ : n = 832) by reflexivity; rewrite SZ in Ha; clear SZ end.
      apply CL. unfold SAU_DS_LOC in Ha. lia.
    - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.rw_cells_presFA AI); [exact H| exact HS|].
      intros a Ha. match type of Ha with _ <= _ < _ + ?n => assert (SZ : n = 108) by reflexivity; rewrite SZ in Ha; clear SZ end.
      unfold shadow_of in Ha. rewrite Z.shiftr_div_pow2 in Ha by lia. change (2 ^ 3) with 8 in Ha.
      assert (RA : FB <= 8 * (a - SHB) + FB mod 8 < FB + 1024) by (Z.div_mod_to_equations; lia).
      unfold aclientA. right; right; right; right. exists (8 * (a - SHB) + FB mod 8). split; [|split].
      + right. exists (ds_fkblkA FB). split; [exact INB|]. unfold ds_fkblkA.
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size]. lia.
      + exact (NV _ RA).
      + unfold shadow_of. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
  Qed.

   
  Lemma STAGE16_of :
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.stage_siteSA_stmt.stage_siteSA_stmt librep hp AI ->
    STAGE16_stmt RESV librep hp AI.
  Proof.
    intros SITE F FB RNG d0 d s m c sv slot hnv z ist pv sdict t0 t1 t2 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
           CTX ST DI RM FRM SRC SDC SDR SDI SDL.
    destruct CTX as (AOK & ESP & BK & LSV & AR).
    destruct ST as (FPA & MC & (lo & mid & DF) & DK).
    pose proof MC as MO0. apply MemInvAc_iff in MO0. destruct MO0 as (LA & LBL & errv & MO).
    pose proof MO as (_ & _ & _ & _ & _ & HP & _).
    pose proof (actx_site_pushA F FB AOK BK) as ASITE.
    pose proof (actx_okA_site F AOK) as AS0.
    pose proof AS0 as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & UZ2 & UZ1 & RVA & VIMA
                       & VAB & _).
    pose proof (v_below16 F AS0) as VLO.
    destruct RM as (AR0 & GZ0 & MF).
    assert (PLP : 0 < zlength (d_prog d)).
    { pose proof AR0 as (_ & P0). rewrite (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_progA _ _ _ MF).
      exact P0. }
    assert (CAP : Z.of_N (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.stage_siteSA_stmt.scr_capA 2) = 32768) by reflexivity.
    assert (SCD : AddrAUS.d_sc_dict + 8 <= AddrAUS.img_hi) by (apply Z.leb_le; vm_compute; reflexivity).
    assert (SCD0 : 0 <= AddrAUS.d_sc_dict) by (apply Z.leb_le; vm_compute; reflexivity).
    assert (STK1 : ac_sp (arm_ctxA F FB) - ARM_STACK_A + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.stage_siteSA_stmt.STAGE_DEPTH_A
                   <= ac_s1 F).
    { change (ac_sp (arm_ctxA F FB)) with (ac_sp F).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.stage_siteSA_stmt.STAGE_DEPTH_A, ARM_STACK_A, SAU_DS_FRAME in *. lia. }
    assert (STK2 : ac_s1 F <= ac_sp (arm_ctxA F FB) - SAU_DS_FRAME) by (change (ac_sp (arm_ctxA F FB)) with (ac_sp F); lia).
    assert (STK3 : ac_s1 F mod 16 = 0).
    { clear - A32 ESP. unfold SAU_DS_FRAME in ESP. rewrite ESP in A32. Z.div_mod_to_equations. lia. }
    assert (SLO : ac_lo F + 8192 <= ac_s1 F) by (unfold ARM_STACK_A, SAU_DS_FRAME in *; lia).
    assert (RPE : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc (wz SAU16_RET_STAGE) = wz SAU16_RET_STAGE).
    { apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc_even; unfold SAU16_RET_STAGE;
        [split; [apply Z.leb_le| apply Z.ltb_lt] | apply Z.eqb_eq]; vm_compute; reflexivity. }
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
    { exact (SITE (arm_ctxA F FB) RNG d s m c LA LBL errv (ac_s1 F) sdict 2%nat K_RAW FR fc
               (wz SAU16_RET_STAGE) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (ac_sp F)) (wz (ac_s1 F))
               a4 a5 a6 a7 (wz FB) (wz (shadow_of FB)) (wz FB) (wz 2) (wz pv) (wz SAU16_SDBASE) s8 s9 s10 (wz (V_A F))
               t3 t4 t5 t6
               ASITE FPA MO DI PLP ltac:(lia) SDC ltac:(lia) (or_introl eq_refl) STK1 STK2 STK3). }
    intros [inb d'] s' RNG' ms' POST.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.stage_siteSA_stmt.stageA_post in POST. cbv beta iota zeta in POST.
    destruct POST as (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & m' & c'
                      & EMS & ES & FPLE & MO' & EMH & EMA & ED' & PCR & DI' & LEN & FB8 & BY & MU & WM & PR).
    subst ms' s'. rewrite CAP in LEN, MU.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.stage_siteSA_stmt.stageWA,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.stage_siteSA_stmt.STAGE_DEPTH_A in MU.
    change (V_A (arm_ctxA F FB)) with (V_A F) in MU.
    assert (FPK : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) RNG RNG')
      by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_of_le _ _ _ FPLE).
    assert (FPA' : fpA (arm_ctxA F FB) RNG').
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFpZoneSAU.fpA_fpk_minvc; [exact ASITE| exact MC| exact FPK| exact FPA]. }
    cbn [fst snd]. unfold st_post16.
    split; [exact FPK|].
    exists fc, m', c'.
    split.
    { unfold ret16. exists (wz SAU16_RET_STAGE), y5, y6, y7, y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, FR.
      rewrite RPE. reflexivity. }
    split; [exact FRM|].
    split.
    { split; [exact FPA'|]. split.
      { apply MemInvAc_iff. exists LA, LBL, errv. exact MO'. }
      split.
      { exists lo, mid. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.dframeA_keepSA;
          [exact LSV| exact DF| exact MU| exact WM|].
        unfold SAU_V_SIZE in VLO. cbn [disjoint_from].
        repeat split; first [ exact I | (left; lia) | (right; lia) ]. }
      eapply dfk_pres16; [exact AOK| exact HP| exact PR| exact DK]. }
    split; [exact DI'|].
    split.
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_weaken; [exact PR|].
      intros a Ha. right. exact Ha. }
    split.
    { split; [exact AR0| split; [exact GZ0|]]. rewrite ED'. apply mf_stage16; [exact MF| exact PCR]. }
    split.
    { destruct SRC as (PV & SL & NTH & PW). split; [exact PV|]. split; [exact SL|]. split.
      - rewrite ED'. first [exact NTH | (destruct d; exact NTH)].
      - unfold pws. rewrite EMH. exact PW. }
    split; [exact LEN|].
    split; [exact FB8|].
    split; [| exact BY].
    eapply rw_cells_transport; [exact SDC| exact MU| exact WM|].
    lazymatch goal with |- disjoint_from _ _ ?n => let v := eval vm_compute in n in change n with v end.
    unfold SAU_V_SIZE in VLO. cbn [disjoint_from].
    repeat split; first [ exact I | (left; lia) | (right; lia) ].
  Qed.

   
  Lemma NOTE16_of :
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.note_siteA_stmt librep hp AI ->
    NOTE16_stmt RESV librep hp AI.
  Proof.
    intros SITE F FB RNG d0 d s m c sv slot hnv z ist pv n rcv t0 t1 t2 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
           CTX ST RM FRM SRC NR RCR.
    destruct CTX as (AOK & ESP & BK & LSV & AR).
    destruct ST as (FPA & MC & (lo & mid & DF) & DK).
    pose proof MC as MO0. apply MemInvAc_iff in MO0. destruct MO0 as (LA & LBL & errv & MO).
    pose proof MO as (_ & _ & _ & _ & _ & HP & _).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB AOK BK) as (ASITE & SF0 & SF3 & _).
    pose proof (actx_okA_site F AOK) as AS0.
    pose proof AS0 as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & UZ2 & UZ1 & RVA & VIMA
                       & VAB & _).
    pose proof (v_below16 F AS0) as VLO.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hgetA.amem_rng_bnd _ _ RVA) as [VA0 VA47].
    destruct RM as (AR0 & GZ0 & MF).
    assert (NRU : 0 <= n < 2^64) by lia.
    assert (STK1 : ac_sp (arm_ctxA F FB) - ARM_STACK_A + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.NOTE_STACK_A
                   <= ac_s1 F).
    { change (ac_sp (arm_ctxA F FB)) with (ac_sp F).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.NOTE_STACK_A, ARM_STACK_A, SAU_DS_FRAME in *. lia. }
    assert (STK2 : ac_s1 F + 8 * zlength (@nil word) <= ac_sp (arm_ctxA F FB) - 32).
    { change (ac_sp (arm_ctxA F FB)) with (ac_sp F). change (zlength (@nil word)) with 0.
      unfold SAU_DS_FRAME in ESP. lia. }
    assert (STK3 : ac_s1 F mod 16 = 0).
    { clear - A32 ESP. unfold SAU_DS_FRAME in ESP. rewrite ESP in A32. Z.div_mod_to_equations. lia. }
    assert (BYN : bytes_at psegsAUS m (ac_s1 F) (u64s (@nil word))).
    { assert (S1R : 0 <= ac_s1 F <= 2^64) by (unfold SAU_V_SIZE, ARM_STACK_A, SAU_DS_FRAME in *; lia).
      first [ (apply bytes_at_nil; lia)
            | (change (u64s (@nil word)) with (@nil byte); apply bytes_at_nil; lia)
            | (cbn; first [exact I | lia | (apply bytes_at_nil; lia)]) ]. }
    assert (OB : d_out_bytes d + 239 < 2^63).
    { pose proof AR0 as ((_ & _ & OUT) & _).
      pose proof (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_out_bytesA _ _ _ MF) as OBM.
      unfold ARM_OUT_MAX, ARM_NOTES_MAX in *. lia. }
    assert (RPE : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc (wz SAU16_RET_NOTE) = wz SAU16_RET_NOTE).
    { apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc_even; unfold SAU16_RET_NOTE;
        [split; [apply Z.leb_le| apply Z.ltb_lt] | apply Z.eqb_eq]; vm_compute; reflexivity. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.SU_A16_proof.setdict_line16_len n rcv) as LEN.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
    { exact (SITE (arm_ctxA F FB) RNG d s m c OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_zfmts.ZF_inf_setdict_n
               (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.SU_A16_proof.setdict_line16 n rcv)
               [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.PA_lu n;
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.PA_i rcv]
               SAU16_FMT (ac_s1 F) []
               (wz SAU16_RET_NOTE) t0 t1 t2 (wz (ac_sp F)) (wz (ac_s1 F)) (wz n) (wz rcv) a4 a5 a6 a7
               (wz FB) (wz (shadow_of FB)) (wz FB) (wz n) (wz pv) (wz rcv) s8 s9 s10 (wz (V_A F)) t3 t4 t5 t6 FR fc
               ASITE FPA MC SF0 SF3 STK1 STK2 STK3 BYN fmt_static16 (args_static16 n rcv a4 a5 a6 a7 NRU RCR)
               (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.SU_A16_proof.zline_inf_setdict16 n rcv NRU RCR)
               (fp_calls16 n rcv) LEN
               (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.SU_A16_proof.setdict_line16_bytes n rcv) OB FRM). }
    intros r s' RNG' ms' (FPK & POST).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.note_postA in POST.
    destruct POST as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR' & fc' & m'
                      & EMS & FRM' & ED' & MC' & PR & MU & WM & ABOVE).
    subst ms'.
    assert (FPA' : fpA (arm_ctxA F FB) RNG').
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFpZoneSAU.fpA_fpk_minvc; [exact ASITE| exact MC| exact FPK| exact FPA]. }
    unfold nt_post16. split; [exact FPK|].
    match type of MC' with MemInvAc _ _ _ _ _ _ _ _ ?cc => exists b0, fc', m', cc end.
    split.
    { unfold ret16. exists (wz SAU16_RET_NOTE), u0, u1, u2, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, FR'.
      rewrite RPE. reflexivity. }
    split; [exact FRM'|].
    split.
    { split; [exact FPA'|]. split; [exact MC'|]. split.
      { exists lo, mid. unfold dframeA in *. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_keepWA.rw_cells_agreeK;
          [exact DF|]. intros x HX. pose proof (rw_cells_bound psegsAUS _ _ _ DF) as RB. apply ABOVE. lia. }
      eapply dfk_pres16; [exact AOK| exact HP| exact PR| exact DK]. }
    split.
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_weaken; [exact PR|].
      intros a Ha. right. exact Ha. }
    split.
    { split; [exact AR0| split; [exact GZ0|]]. rewrite ED'.
      exact (mf_vnote16 23 d0 d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.SU_A16_proof.setdict_line16 n rcv) MF
               ltac:(lia) (proj2 LEN)). }
    destruct SRC as (PV & SL & NTH & PW). split; [exact PV|]. split; [exact SL|]. split.
    - rewrite ED'. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.vnote_dA. cbv zeta.
      destruct (d_terse d); [| destruct (_ <? _)]; exact NTH.
    - unfold pws in *.
      first [ exact PW
            | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_vnote.vnote_vmc; exact PW)
            | (destruct c; exact PW) ].
  Qed.
End Arm16SitesSA.
