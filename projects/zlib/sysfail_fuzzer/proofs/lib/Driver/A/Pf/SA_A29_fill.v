(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Bytes Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require H_fill PA_stageSU H_stageSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hsiteSA ArmKitM1SA ArmFrameKitSA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A29_walk SA_A29_join SA_A29_fcell SA_A29_hget.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.
#[local] Abbreviation fpk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk.
Local Notation wz z := (Z_to_bv 64 z).

 
Definition SC_SH29 : Z := Z.shiftr AddrAS.d_sc_file 3 + SHB.
Lemma sc_file_facts29 :
  0 < AddrAS.d_sc_file /\ AddrAS.d_sc_file + 65536 <= SHB /\ AddrAS.d_sc_file mod 8 = 0
  /\ SHB <= SC_SH29 /\ SC_SH29 + 8192 <= HIGHMEM_LO
  /\ AddrAS.img_lo <= AddrAS.d_sc_file /\ AddrAS.d_sc_file + 65536 <= AddrAS.img_hi
  /\ shadow_of AddrAS.img_lo <= SC_SH29 /\ SC_SH29 + 8192 <= shadow_of AddrAS.img_hi
  /\ AddrAS.d_sc_file + 65536 <= 2^47.
Proof.
  repeat split; first [ (apply Z.ltb_lt; vm_compute; reflexivity) | (apply Z.leb_le; vm_compute; reflexivity)
                      | (apply Z.eqb_eq; vm_compute; reflexivity) ].
Qed.
 
Lemma mf_rng29 : forall k (d0 d : DS) x,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA k d0 d ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA k d0 (sd_rng d x).
Proof. intros k d0 d x M. destruct M. destruct d. constructor; cbn in *; assumption. Qed.

Section Arm29Fill.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.

   
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       ((exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b)
        \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', ((exists b, In b LBL /\ ab3_addr b <= a' < ab3_addr b + ab3_size b)
                        \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b)) /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegsAS m (Mem.wa a) <> None -> wview psegsAS m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis GS_FRAME : forall m m', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.glob_shzSA m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_ranges
                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI) a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegsAS m (Mem.wa (shadow_of a)) <> None -> wview psegsAS m' (Mem.wa (shadow_of a)) <> None)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.glob_shzSA m'.
  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= AddrAS.d___stdout_FILE /\ AddrAS.d___stdout_FILE + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= (addr! (AddrAS.d_stdout__buf + 0x8))
                                  /\ (addr! (AddrAS.d_stdout__buf + 0x8)) + 1024 <= snd iv.

  Hypothesis FSET29 : FSET29_stmt librep hp AI.
  Hypothesis DIG29 : DIG29_stmt librep hp AI.
  Hypothesis NOTE29 : NOTE29_stmt librep hp AI.

   
  Definition bd_post29 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (m : mem) (sv : list word)
      (rcw s6 s7 s8 s9 s10 s11 : word) (n : N) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (fc' : bv 32) (m' : mem) (c' : vmc),
         ret29 F FB rcw SA29_RET_U16 (wz (Z.of_N n)) s6 s7 s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc' /\ st29c librep hp AI F FB RNG' d' s' m' c' sv
         /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
         /\ room29 d0 0 d' /\ Z.of_N n < 65536 /\ mv_rng c' = d_rng d'.

   
  Definition BND29_stmt : Prop := forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (rcw : word)
      (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx29 F FB sv -> st29c librep hp AI F FB RNG d s m c sv -> room29 d0 0 d -> frm0 fc ->
    implMDA RNG (dsl_bounded OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.Lz SC_FILE d) s
      (fun r s' RNG' ms' => bd_post29 F FB RNG d0 m sv rcw s6 s7 s8 s9 s10 s11 (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSA F FB rcw (wz SA29_RET_U16) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) a1 a2 a3 a4 a5 a6 a7
             s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAS.f_dsl_u16) fc None m (seg_rom psegsAS)).
  Hypothesis BND29 : BND29_stmt.

   
  Definition SCFILE29_stmt : Prop := forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (n : Z),
    ctx29 F FB sv -> st29c librep hp AI F FB RNG d s m c sv -> 0 <= n <= 65536 ->
    u8ro psegsAS m SC_SH29 (repeat (Z_to_bv 8 0) 8192) /\ src_win29 F RNG m AddrAS.d_sc_file n.
  Hypothesis SCFILE29 : SCFILE29_stmt.

  

  Definition FILLMINV29_stmt : Prop := forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m m' : mem)
      (c : vmc) (n x : Z) (bs : list byte),
    actx_okA F -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB
      (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC) ->
    MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c -> 0 < n < 65536 -> 0 <= x < 2^64 ->
    munch [(V_A F + 168, V_A F + 176); (AddrAS.d_sc_file, AddrAS.d_sc_file + n)] m m' -> wmono psegsAS m m' ->
    mem_inv psegsAS m' -> VAT psegsAS m' (V_A F) (set_rng c x) ->
    rw_cells psegsAS m' AddrAS.d_sc_file [CB (Z.to_nat n) bs] ->
    MemInvAc librep hp AI (arm_ctxA F FB) RNG (sd_rng d x) s m' (set_rng c x)
    /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'.
  Hypothesis FILLMINV29 : FILLMINV29_stmt.

   
  Lemma src_win_empty29 : forall F RNG m, src_win29 F RNG m AddrAS.d_sc_file 0.
  Proof. intros F RNG m. split; left; reflexivity. Qed.

   
  Lemma v_below_fill29 : forall F FB, actx_okA F ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB
      (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC) ->
    V_A F + SA_V_SIZE <= ac_lo F.
  Proof.
    intros F FB AOK BK.
    assert (ASITE : actx_siteA (arm_ctxA F FB)) by exact (actx_site_pushA F FB AOK BK).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ASITE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & FKA & (cf & INF & VSZ) & _).
    pose proof (FKA _ INF) as FKF.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size]
      in FKF.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in FKF.
    change (ac_fr (arm_ctxA F FB)) with (ac_fr F) in FKF.
    unfold V_A, SA_V_OFF, SA_V_SIZE in *; lia.
  Qed.

   
  Lemma fill_frames29 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m m' : mem) (c : vmc)
      (lo mid : list byte) (sv : list word) (n : Z),
    ctx29 F FB sv -> MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c -> dframeA F FB lo mid sv m -> dfkA FB m ->
    0 < n < 65536 ->
    munch [(V_A F + 168, V_A F + 176); (AddrAS.d_sc_file, AddrAS.d_sc_file + n)] m m' -> wmono psegsAS m m' ->
    dframeA F FB lo mid sv m' /\ dfkA FB m'.
  Proof.
    intros F FB RNG d s m m' c lo mid sv n CTX MC DF DK NR MU WM.
    pose proof CTX as (AOK & ESP & BK & LSV).
    assert (ASITE : actx_siteA (arm_ctxA F FB)) by exact (actx_site_pushA F FB AOK BK).
    pose proof MC as MC0. apply MemInvAc_iff in MC0. destruct MC0 as (LA & LBL & errv & MO).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof sc_file_facts29 as (Q0 & Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9).
    pose proof ASITE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & FKA & (cf & INF & VSZ) & _ & _ & RVA & VIMA & _).
    pose proof (FKA _ INF) as FKF.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size]
      in FKF.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in FKF.
    change (V_A (arm_ctxA F FB)) with (V_A F) in RVA, VIMA.
    change (ac_fr (arm_ctxA F FB)) with (ac_fr F) in FKF.
    assert (VLO : V_A F + SA_V_SIZE <= ac_lo F) by (unfold V_A, SA_V_OFF, SA_V_SIZE in *; lia).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmFrameKitSA.arm_fb_apartSA librep hp AI F FB RNG d s m c
                LA LBL errv AOK MO) as (_ & FBV).
    replace (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC) with 1024 in BK
      by (vm_compute; reflexivity).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in BK.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShzArithA.div8_bounds FB) as D8.
    assert (VIH : AddrAS.img_hi <= V_A F) by exact VIMA.
    split.
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmFrameKitSA.dframeA_keepSA; [exact LSV| exact DF| exact MU| exact WM|].
      cbn [disjoint_from]. unfold SA_DS_FRAME in ESP. unfold ARM_STACK_A in ALS. unfold SA_V_SIZE in VLO.
      split; [lia| split; [lia| exact I]].
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmFrameKitSA.dfkA_keepSA; [exact DK| exact MU| exact WM| |].
      + cbn [disjoint_from]. unfold SA_V_SIZE in *. split; [lia| split; [lia| exact I]].
      + cbn [disjoint_from]. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShzArithA.shadow_of_div.
        unfold amem_rng, SHB, HIGHMEM_LO, SC_SH29, SA_V_SIZE in *. split; [lia| split; [lia| exact I]].
  Qed.

  

  Lemma fill29 : forall (F : actxA) (FB : Z) (RNG0 RNG : footprint) (d0 d1 : DS) (s : PStateA) (m0 m1 : mem) (c1 : vmc)
      (sv : list word) (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    ctx29 F FB sv -> st29c librep hp AI F FB RNG d1 s m1 c1 sv -> fpk (ac_L F) RNG0 RNG -> room29 d0 0 d1 -> frm0 fc ->
    presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 m1 ->
    implMDA RNG (bindD (bindD (dsl_bounded OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.Lz SC_FILE)
                              (fun n => if (n =? 0)%N then ret (Some [])
                                        else bindD (dsl_fill n) (fun bs => ret (Some bs))))
                       (fun po => fset_tail29 1%N po) d1) s
      (fun r s' RNG' ms' => fpk (ac_L F) RNG0 RNG'
                            /\ arm_postSA librep hp AI F FB 29%N d0 m0 sv (wz (ac_gp F)) (wz RATP_A) r s' RNG' ms')
      (MS (arm_regsSA F FB (wz 1) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz 1)
             s7 s8 s9 s10 (wz SHB) t3 t4 t5 t6)
          FR (wz SA29_FILL) fc None m1 (seg_rom psegsAS)).
  Proof.
    intros F FB RNG0 RNG d0 d1 s m0 m1 c1 sv ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 FR fc
           CTX S1 FK0 RM1 FRM PR0.
    pose proof CTX as (AOK & ESP & BK & LSV).
    pose proof sc_file_facts29 as (Q0 & Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9).
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.implMDA_bindD_cps.
     
    apply implMDA_prefix29j. unfold arm_regsSA.
    eapply (sa29_fill0 _ RNG m1 FR fc).
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    eapply implMDA_bindD29.
    { eapply (BND29 F FB RNG d0 d1 s m1 c1 sv (wz 1) t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 (wz 1) s7 s8 s9 s10 (wz SHB) t3 t4 t5 t6
                FR fc);
        [exact CTX| exact S1| exact RM1| exact FRM]. }
    cbv beta. intros n d3 s3 RNG3 ms3 PO3. cbn [fst snd] in PO3. unfold bd_post29 in PO3.
    destruct PO3 as (FK3 & fc3 & m3 & c3 & RT3 & FRM3 & S3 & PR3 & RM3 & NB & RNGE).
    destruct RT3 as (ra3 & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR3 & ->).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_trans _ _ _ _ FK0 FK3) as FK03.
    pose proof (presFA_trans29 AI _ _ _ _ _ PR0 PR3) as PR03.
    pose proof S3 as (FPA3 & MC3 & (lo3 & mid3 & DF3) & DK3).
    destruct (dframe_cells29 F FB lo3 mid3 sv m3 DF3) as (v0 & v1 & _ & C112).
    pose proof (cnt_rng29 F RNG3 AOK ESP FPA3) as R112.
    pose proof (minvc_meminv29 librep hp AI _ _ _ _ _ _ MC3) as MI3.
    cbv beta.
    destruct (N.eqb_spec n 0) as [N0|NNZ].
    -  
      subst n. cbn [N.eqb].
      apply (implMDA_run29 RNG3 _ (fun dd : DS => (Some [], dd))); [intros s0; reflexivity|].
      cbv beta. cbn [fst snd].
      unfold arm_regsSA.
      change (Z_to_bv 64 (Z.of_N 0)) with (Z_to_bv 64 0).
      eapply (sa29_u16_zero _ RNG3 (ac_s1 F) v1 m3 FR3 fc3); [exact MI3| exact C112| exact R112|].
      intros m4 y13 C112' MU4 WM4 MI4.
      replace (ac_s1 F + 120) with (ac_s1 F + 112 + 8) in MU4 by lia.
      destruct (st_fcell29 librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F FB RNG3 d3 s3 m3 m4 c3 sv 112 (wz 0)
                  CTX S3 (or_intror eq_refl) MU4 WM4 MI4 C112') as (S4 & PR34).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      eapply (join29 librep hp AI FSET29 DIG29 NOTE29 F FB RNG0 RNG3 d0 d3 s3 m0 m4 c3 sv 1%N [] AddrAS.d_sc_file
                ra3 u0 u1 u2 b1 b2 y13 b4 b5 b6 b7 (wz 1) s7 s8 s9 s10 (wz SHB) u3 u4 u5 u6 FR3 fc3);
        [ exact CTX | exact S4 | exact FK03 | exact RM3 | exact FRM3 | exact (presFA_trans29 AI _ _ _ _ _ PR03 PR34)
        | lia | constructor | (cbn [List.length Z.of_nat]; unfold SysState.FILE_MAX; lia) | lia
        | exact C112'
        | first [ (apply bytes_at_nil; lia)
                | (cbn; split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]]) ]
        | exact (src_win_empty29 F RNG3 m4) ].
    -  
      replace ((n =? 0)%N) with false by (symmetry; apply N.eqb_neq; exact NNZ).
      cbv beta iota zeta.
      apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.implMDA_run_bind RNG3 _
               (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.fillDA n));
        [intros s0; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.dsl_fill_runA|].
      apply (implMDA_run29 RNG3 _ (fun dd : DS => (Some (fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.fillDA n d3)),
                                                  dd))); [intros s0; reflexivity|].
      cbv beta. cbn [fst snd].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.fillDA.
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_stageSU.fill_bytes_post. cbn [fst snd].
      set (nn := Z.of_N n) in *.
      assert (NNR : 0 < nn < 65536) by (unfold nn; lia).
      replace (N.to_nat n) with (Z.to_nat nn) by (unfold nn; lia).
      set (r0 := d_rng d3) in *.
      unfold arm_regsSA.
      eapply (sa29_u16_nz _ RNG3 (ac_s1 F) nn v1 m3 FR3 fc3); [exact NNR| exact MI3| exact C112| exact R112|].
      intros m4 C112' MU4 WM4 MI4.
      replace (ac_s1 F + 120) with (ac_s1 F + 112 + 8) in MU4 by lia.
      destruct (st_fcell29 librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F FB RNG3 d3 s3 m3 m4 c3 sv 112 (wz nn)
                  CTX S3 (or_intror eq_refl) MU4 WM4 MI4 C112') as (S4 & PR34).
       
      pose proof S4 as (FPA4 & MC4 & (lo4 & mid4 & DF4) & DK4).
      assert (ASITE : actx_siteA (arm_ctxA F FB)) by exact (actx_site_pushA F FB AOK BK).
      assert (PLP3 : 0 < zlength (d_prog d3)).
      { pose proof RM3 as ((_ & PLP0) & _ & MF3).
        rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_progA _ _ _ MF3). exact PLP0. }
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.rd_pre_ofA librep hp AI (arm_ctxA F FB) RNG3 d3 s3 m4 c3
                    ASITE MC4 PLP3) as (WFC & PRE & RO & SHB0 & SZV0 & SZP0 & RV & RP & VIM & PLP').
      pose proof MC4 as MC4o. apply MemInvAc_iff in MC4o. destruct MC4o as (LA & LBL & errv & MO).
      pose proof MO as (V4 & REL4 & WF4 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                        & _ & _ & _ & SBUF & _).
      destruct SBUF as (_ & (fb & QC) & _).
      destruct (SCFILE29 F FB RNG3 d3 s3 m4 c3 sv nn CTX S4 ltac:(lia)) as (SZQ & _).
      pose proof FPA4 as (FP1 & FP2 & FP3 & FP4 & FP5 & FP6 & FP7 & FP8 & FP9).
      assert (QCn : exists junk, length junk = Z.to_nat nn
                      /\ rw_cells psegsAS m4 AddrAS.d_sc_file [CB (Z.to_nat nn) junk]).
      { assert (LE : (0 + Z.to_nat nn <= 65536)%nat).
        { change 65536%nat with (Z.to_nat 65536). rewrite Nat.add_0_l. apply Z2Nat.inj_le; lia. }
        destruct (rw_cells_CB_split3_29 m4 AddrAS.d_sc_file 65536 0 (Z.to_nat nn) fb LE QC) as (_ & M1 & _).
        exists (firstn (Z.to_nat nn) (skipn 0 fb)). split.
        - destruct M1 as [[[W _] _] _]. exact W.
        - replace (AddrAS.d_sc_file + Z.of_nat 0) with AddrAS.d_sc_file in M1 by lia. exact M1. }
      destruct QCn as (junk & LJ & QCJ).
      assert (VSET : set_rng c3 (mv_rng c3) = c3) by (destruct c3; reflexivity).
      rewrite RNGE in VSET. fold r0 in VSET.
      assert (R0R : 0 <= r0 < 2^64).
      { change (0 <= r0 < 2^64). rewrite <- RNGE.
        first [ (clear - WFC; destruct WFC; unfold zu64 in *; lia)
              | (rewrite RNGE; clear - WF4; destruct WF4; lia) ]. }
      assert (V4' : VAT psegsAS m4 (V_A F) (set_rng c3 r0)) by (rewrite VSET; exact V4).
       
      pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & _).
      assert (VAL : V_A F mod 8 = 0) by (clear - FR32; unfold V_A, SA_V_OFF; Z.div_mod_to_equations; lia).
      assert (RV' : amem_rng (V_A F) 648) by exact RV.
      set (SV := Z.shiftr (V_A F) 3 + SHB) in *.
      assert (SVB : SHB <= SV /\ SV + 81 <= HIGHMEM_LO).
      { unfold SV. clear - RV'. rewrite Z.shiftr_div_pow2 by (unfold amem_rng in RV'; lia). change (2 ^ 3) with 8.
        unfold amem_rng, SHB, HIGHMEM_LO in *. Z.div_mod_to_equations. lia. }
      destruct SVB as (SV0 & SVT).
      assert (N81 : nshz (V_A F) 648 = 81%nat).
      { clear - VAL RV'. unfold nshz. rewrite !Z.shiftr_div_pow2 by (unfold amem_rng in RV'; lia). change (2 ^ 3) with 8.
        replace ((V_A F + 648 - 1) / 8 - V_A F / 8 + 1) with 81 by (Z.div_mod_to_equations; lia). reflexivity. }
      assert (SZV81 : u8ro psegsAS m4 SV (repeat (Z_to_bv 8 0) 81)).
      { pose proof SZV0 as SZ. change (shz0 psegsAS m4 (V_A F) 648) in SZ. unfold shz0 in SZ. rewrite N81 in SZ.
        unfold shadow_of in SZ. exact SZ. }
       
      assert (FV' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG3 (V_A F) 648).
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub'; [exact FP6| unfold SA_V_SIZE; lia]. }
      assert (FVS' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG3 SV 81).
      { assert (NS : (81 <= nshz (V_A F) SA_V_SIZE)%nat).
        { clear - VAL RV'. unfold nshz, SA_V_SIZE. rewrite !Z.shiftr_div_pow2 by (unfold amem_rng in RV'; lia).
          change (2 ^ 3) with 8. apply Nat2Z.inj_le. rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
          Z.div_mod_to_equations. lia. }
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub'; [exact FP7|].
        unfold SV, shadow_of. split; [lia|]. lia. }
      assert (FQ' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG3 AddrAS.d_sc_file 65536).
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub'; [exact FP3| lia]. }
      assert (FQS' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG3 SC_SH29 8192).
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub'; [exact FP4| lia]. }
      assert (RQ' : amem_rng AddrAS.d_sc_file 65536) by (left; lia).
      assert (VIM' : AddrAS.img_hi <= V_A F) by exact VIM.
      pose proof (v_below_fill29 F FB AOK BK) as VLO.
      assert (CV' : AddrAS.d_sc_file + 65536 <= V_A F \/ V_A F + 648 <= AddrAS.d_sc_file) by (left; lia).
       
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_mono.
      { eapply sa29_fill.
        all: first [ exact V4' | exact QCJ | exact LJ | reflexivity | (intros ms' H; exact H) | idtac ].
        all: first [ exact SZV81 | exact SZQ | exact MI4 | exact R0R | exact NNR | exact RV' | exact VAL | exact RQ'
                   | exact Q2 | exact CV' | exact SV0 | exact SVT | exact Q3 | exact Q4 | exact FV' | exact FVS' | exact FQ'
                   | exact FQS' | lia
                   | (idtac "FILL-LEFT"; match goal with |- ?G => idtac G end; fail 1) ]. }
      cbv beta. intros ms5 PF. unfold fill_post29 in PF.
      destruct PF as (z5 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & m5 & -> & MU5 & WM5 & MI5 & V5 & QC5 & _ & _).
      cbn [app] in QC5.
      set (x5 := H_fill.fb_last (Z.to_nat nn) r0) in *.
      assert (X5R : 0 <= x5 < 2^64)
        by (unfold x5; exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_stageSU.fb_last_range (Z.to_nat nn) r0 R0R)).
      destruct (FILLMINV29 F FB RNG3 d3 s3 m4 m5 c3 nn x5 _ AOK BK MC4 NNR X5R MU5 WM5 MI5 V5 QC5) as (MC5 & PR45).
      destruct (fill_frames29 F FB RNG3 d3 s3 m4 m5 c3 lo4 mid4 sv nn CTX MC4 DF4 DK4 NNR MU5 WM5) as (DF5 & DK5).
      assert (S5 : st29c librep hp AI F FB RNG3 (sd_rng d3 x5) s3 m5 (set_rng c3 x5) sv).
      { split; [exact FPA4| split; [exact MC5| split; [exists lo4, mid4; exact DF5| exact DK5]]]. }
       
      assert (C112'' : cnt29 F m5 (Z.of_nat (List.length (H_fill.fb_list (Z.to_nat nn) r0)))).
      { rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_stageSU.fb_list_length, Z2Nat.id by lia. unfold cnt29.
        eapply rw_cells_transport; [exact C112'| exact MU5| exact WM5|].
        cbn [disjoint_from cells_size csize]. unfold SA_DS_FRAME in ESP. unfold ARM_STACK_A in ALS. unfold SA_V_SIZE in VLO.
        split; [lia| split; [lia| exact I]]. }
      assert (LENB : Z.of_nat (List.length (H_fill.fb_list (Z.to_nat nn) r0)) = nn)
        by (rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_stageSU.fb_list_length, Z2Nat.id by lia; reflexivity).
      assert (BYP : Forall (fun b => 0 <= b < 256) (H_fill.fb_list (Z.to_nat nn) r0)).
      { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.fillD_bytes n d3) as X.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.fillDA in X.
        rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_stageSU.fill_bytes_post in X. cbn [fst] in X.
        replace (N.to_nat n) with (Z.to_nat nn) in X by (unfold nn; lia). fold r0 in X.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.bytes_ok in X. exact X. }
      assert (BAT : bytes_at psegsAS m5 AddrAS.d_sc_file (to_bytes (H_fill.fb_list (Z.to_nat nn) r0))).
      { pose proof (rw_cells_bytes_at psegsAS m5 AddrAS.d_sc_file _ QC5) as X. cbn [cells_bytes cbytes] in X.
        rewrite app_nil_r in X. unfold to_bytes. exact X. }
      destruct (SCFILE29 F FB RNG3 (sd_rng d3 x5) s3 m5 (set_rng c3 x5) sv nn CTX S5 ltac:(lia)) as (_ & WIN5).
      assert (RM5 : room29 d0 0 (sd_rng d3 x5)).
      { destruct RM3 as (X1 & X2 & X3). exact (conj X1 (conj X2 (mf_rng29 _ _ _ _ X3))). }
      rewrite <- LENB in WIN5.
      eapply (join29 librep hp AI FSET29 DIG29 NOTE29 F FB RNG0 RNG3 d0 (sd_rng d3 x5) s3 m0 m5 (set_rng c3 x5) sv 1%N
                (H_fill.fb_list (Z.to_nat nn) r0) AddrAS.d_sc_file
                ra3 z5 u1 u2 z11 z12 z13 z14 z15 z16 z17 (wz 1) s7 s8 s9 s10 (wz SHB) u3 u4 u5 u6 FR3 fc3);
        [ exact CTX | exact S5 | exact FK03 | exact RM5 | exact FRM3
        | exact (presFA_trans29 AI _ _ _ _ _ PR03 (presFA_trans29 AI _ _ _ _ _ PR34 PR45))
        | lia | exact BYP | (rewrite LENB; unfold SysState.FILE_MAX; lia) | lia | exact C112'' | exact BAT | exact WIN5 ].
  Qed.
End Arm29Fill.
