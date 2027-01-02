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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hsiteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A29_walk SA_A29_join SA_A29_fcell.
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

 
Definition hsrc29 (w : option (N * handle zobj)) : option (list Z) :=
  match w with
  | Some (_, e) => match h_p e with Some o => Some (ltakeN (Z.to_N (h_n e)) (zobj_bytes o)) | None => None end
  | None => None
  end.

Section Arm29Hget.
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

  

  Definition hg_post29 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (m : mem) (sv : list word)
      (rcw s6 s7 s8 s9 s10 s11 : word) (w : option (N * handle zobj)) (d' : DS) (s' : PStateA) (RNG' : footprint)
      (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (pv : Z) (fc' : bv 32) (m' : mem) (c' : vmc),
         ret29 F FB rcw SA29_RET_HGET (wz pv) s6 s7 s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc' /\ st29c librep hp AI F FB RNG' d' s' m' c' sv
         /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
         /\ room29 d0 0 d'
         /\ match hsrc29 w with
            | None => pv = 0
            | Some p => 0 < pv < 2^64 /\ rw_cells psegsAS m' (ac_s1 F + 104) [C8 (wz (Z.of_nat (List.length p)))]
                        /\ Forall (fun b => 0 <= b < 256) p /\ Z.of_nat (List.length p) <= SysState.FILE_MAX
                         
                        /\ (forall m'' : mem, munch [(ac_s1 F + 112, ac_s1 F + 112 + 8)] m' m'' -> wmono psegsAS m' m'' ->
                              bytes_at psegsAS m'' pv (to_bytes p) /\ src_win29 F RNG' m'' pv (Z.of_nat (List.length p)))
            end.

   
  Definition HGET29_stmt : Prop := forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (src : N) (rcw : word)
      (t0 t1 t2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx29 F FB sv -> st29c librep hp AI F FB RNG d s m c sv -> room29 d0 0 d -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d -> frm0 fc -> (src = 2%N \/ src = 3%N) ->
    rw_cells psegsAS m (ac_s1 F + 104) [C8 (wz 0)] ->
    implMDA RNG (dsl_hget OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.Lz
                   (if (src =? 2)%N then OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_RAW
                    else OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_ZBUF) d) s
      (fun r s' RNG' ms' => hg_post29 F FB RNG d0 m sv rcw (wz (Z.of_N src)) s7 s8 s9 s10 s11 (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSA F FB rcw (wz SA29_RET_HGET) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F))
             (wz (if Z.of_N src =? 2 then 1 else 2)) (wz (ac_s1 F + 104)) a3 a4 a5 a6 a7 (wz (Z.of_N src))
             s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAS.f_dsl_hget) fc None m (seg_rom psegsAS)).
  Hypothesis HGET29 : HGET29_stmt.

   
  Lemma out_rng29 : forall F RNG, actx_okA F -> ac_sp F = ac_s1 F + SA_DS_FRAME -> fpA F RNG ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (ac_s1 F + 104) 8.
  Proof.
    intros F RNG AOK ESP FPA. pose proof FPA as (FP1 & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & _).
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub'; [exact FP1|].
    unfold SA_DS_FRAME in ESP. unfold ARM_STACK_A in ALS. split; lia.
  Qed.

   
  Lemma st_fcell29 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m m' : mem) (c : vmc)
      (sv : list word) (o : Z) (x : word),
    ctx29 F FB sv -> st29c librep hp AI F FB RNG d s m c sv -> (o = 104 \/ o = 112) ->
    munch [(ac_s1 F + o, ac_s1 F + o + 8)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
    rw_cells psegsAS m' (ac_s1 F + o) [C8 x] ->
    st29c librep hp AI F FB RNG d s m' c sv /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'.
  Proof.
    intros F FB RNG d s m m' c sv o x CTX S HO MU WM MI' CW.
    pose proof CTX as (AOK & ESP & BK & LSV).
    destruct S as (FPA & MC & (lo & mid & DF) & DK).
    assert (ASITE : actx_siteA (arm_ctxA F FB)) by exact (actx_site_pushA F FB AOK BK).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    assert (EL : ac_lo (arm_ctxA F FB) = ac_lo F) by reflexivity.
    assert (ES : ac_sp (arm_ctxA F FB) = ac_sp F) by reflexivity.
    assert (HL : ac_lo (arm_ctxA F FB) + 4096 <= ac_s1 F + o)
      by (rewrite EL; unfold SA_DS_FRAME in ESP; unfold ARM_STACK_A in ALS; lia).
    assert (HH : ac_s1 F + o + 8 <= ac_sp (arm_ctxA F FB)) by (rewrite ES; unfold SA_DS_FRAME in ESP; lia).
    split; [split; [exact FPA| split; [| split]]|].
    - exact (minv_fcell29 librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF (arm_ctxA F FB) RNG d s m m' c (ac_s1 F + o) x
               ASITE MC HL HH MU WM MI' CW).
    - destruct (dframe_fcell29 F FB lo mid sv m m' o x LSV HO DF MU WM CW) as (mid' & DF'). exists lo, mid'. exact DF'.
    - eapply (dfk_fcell29 F FB m m' (ac_s1 F + o)); [exact AOK| exact BK| | exact DK| exact MU| exact WM].
      unfold SA_DS_FRAME in ESP. unfold ARM_STACK_A in ALS. lia.
    - pose proof MC as MC0. apply MemInvAc_iff in MC0. destruct MC0 as (LA & LBL & errv & MO).
      pose proof MO as (_ & _ & _ & _ & _ & HP & _).
      assert (HW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.win_vs (arm_ctxA F FB) (ac_lo (arm_ctxA F FB) + 4096)
                     [(ac_s1 F + o, ac_s1 F + o + 8)]).
      { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.win_vs.
        apply Forall_cons; [right; cbn [fst snd]; lia| apply Forall_nil]. }
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpCloseSA.warmA_of_vsSA _ _ _ HW ltac:(lia)) as WA.
      assert (SI : scr_ivsA LA []) by (intros iv []).
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmFrameKitSA.presFA_weakenSA;
        [| exact (presF_armA AI (arm_ctxA F FB) RNG s LA LBL m m' _ _ HP ASITE MU WM WA SI)].
      intros a H. unfold winArmSA. right. exact H.
  Qed.

  

  Lemma hget29 : forall (F : actxA) (FB : Z) (RNG0 RNG : footprint) (d0 d1 : DS) (s : PStateA) (m0 m1 : mem) (c1 : vmc)
      (sv : list word) (src : N) (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    ctx29 F FB sv -> st29c librep hp AI F FB RNG d1 s m1 c1 sv -> fpk (ac_L F) RNG0 RNG -> room29 d0 0 d1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d1 -> frm0 fc ->
    presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 m1 -> (src = 2%N \/ src = 3%N) ->
    implMDA RNG (bindD (bindD (dsl_hget OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.Lz
                                 (if (src =? 2)%N then OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_RAW
                                  else OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_ZBUF))
                              (fun w => ret (hsrc29 w)))
                       (fun po => fset_tail29 src po) d1) s
      (fun r s' RNG' ms' => fpk (ac_L F) RNG0 RNG'
                            /\ arm_postSA librep hp AI F FB 29%N d0 m0 sv (wz (ac_gp F)) (wz RATP_A) r s' RNG' ms')
      (MS (arm_regsSA F FB (wz 1) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz (Z.of_N src))
             s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz SA29_HGET) fc None m1 (seg_rom psegsAS)).
  Proof.
    intros F FB RNG0 RNG d0 d1 s m0 m1 c1 sv src ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
           CTX S1 FK0 RM1 DI FRM PR0 SRC.
    pose proof CTX as (AOK & ESP & BK & LSV).
    pose proof S1 as (FPA & MC1 & (lo1 & mid1 & DF1) & _).
    destruct (dframe_cells29 F FB lo1 mid1 sv m1 DF1) as (u0 & u1 & C104 & _).
    pose proof (out_rng29 F RNG AOK ESP FPA) as R104.
    pose proof (cnt_rng29 F RNG AOK ESP FPA) as R112.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.implMDA_bindD_cps.
     
    apply implMDA_prefix29j. unfold arm_regsSA.
    eapply (sa29_hget0 _ RNG (ac_s1 F) (Z.of_N src) u0 m1 FR fc);
      [ destruct SRC as [-> | ->]; [left| right]; reflexivity
      | exact (minvc_meminv29 librep hp AI _ _ _ _ _ _ MC1) | exact C104 | exact R104 |].
    intros m2 C104' MU2 WM2 MI2.
    replace (ac_s1 F + 112) with (ac_s1 F + 104 + 8) in MU2 by lia.
    destruct (st_fcell29 F FB RNG d1 s m1 m2 c1 sv 104 (wz 0) CTX S1 (or_introl eq_refl) MU2 WM2 MI2 C104') as (S2 & PR12).
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    eapply implMDA_bindD29.
    { eapply (HGET29 F FB RNG d0 d1 s m2 c1 sv src (wz 1) t0 t1 t2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc);
        [exact CTX| exact S2| exact RM1| exact DI| exact FRM| exact SRC| exact C104']. }
    cbv beta. intros w d3 s3 RNG3 ms3 PO3. cbn [fst snd] in PO3. unfold hg_post29 in PO3.
    destruct PO3 as (FK3 & pv & fc3 & m3 & c3 & RT3 & FRM3 & S3 & PR3 & RM3 & HS3).
    destruct RT3 as (ra3 & u0' & u1' & u2' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3' & u4' & u5' & u6' & FR3 & ->).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_trans _ _ _ _ FK0 FK3) as FK03.
    pose proof (presFA_trans29 AI _ _ _ _ _ PR0 (presFA_trans29 AI _ _ _ _ _ PR12 PR3)) as PR03.
     
    apply (implMDA_run29 RNG3 _ (fun dd : DS => (hsrc29 w, dd))); [intros s0; reflexivity|].
    cbv beta. cbn [fst snd].
    revert HS3. destruct (hsrc29 w) as [p|] eqn:HW; intros HS3.
    -  
      destruct HS3 as (PVR & C104n & BYP & LENP & KEEP).
      pose proof S3 as (FPA3 & MC3 & (lo3 & mid3 & DF3) & _).
      destruct (dframe_cells29 F FB lo3 mid3 sv m3 DF3) as (v0 & v1 & _ & C112).
      unfold arm_regsSA.
      eapply (sa29_hget_ok _ RNG3 (ac_s1 F) pv (wz (Z.of_nat (List.length p))) v1 m3 FR3 fc3);
        [ exact PVR | exact (minvc_meminv29 librep hp AI _ _ _ _ _ _ MC3) | exact C104n | exact C112
        | exact (out_rng29 F RNG3 AOK ESP FPA3) | exact (cnt_rng29 F RNG3 AOK ESP FPA3) |].
      intros m4 C112' MU4 WM4 MI4.
      replace (ac_s1 F + 120) with (ac_s1 F + 112 + 8) in MU4 by lia.
      destruct (st_fcell29 F FB RNG3 d3 s3 m3 m4 c3 sv 112 (wz (Z.of_nat (List.length p))) CTX S3 (or_intror eq_refl)
                  MU4 WM4 MI4 C112') as (S4 & PR34).
      destruct (KEEP m4 MU4 WM4) as (BAT4 & WIN4).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      assert (SRC4 : (src < 4)%N) by (destruct SRC as [-> | ->]; lia).
      eapply (join29 librep hp AI FSET29 DIG29 NOTE29 F FB RNG0 RNG3 d0 d3 s3 m0 m4 c3 sv src p pv
                ra3 u0' u1' u2' (wz (Z.of_nat (List.length p))) b2 b3 b4 b5 b6 b7 (wz (Z.of_N src)) s7 s8 s9 s10 s11
                u3' u4' u5' u6' FR3 fc3);
        [ exact CTX | exact S4 | exact FK03 | exact RM3 | exact FRM3 | exact (presFA_trans29 AI _ _ _ _ _ PR03 PR34)
        | exact SRC4 | exact BYP | exact LENP | exact PVR | exact C112' | exact BAT4 | exact WIN4 ].
    -  
      subst pv.
      unfold arm_regsSA.
      eapply (sa29_hget_null _ RNG3 m3 FR3 fc3).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      cbn [fset_tail29].
      apply (implMDA_run29 RNG3 _ (fun dd : DS => (DSL_SKIP, dd))); [intros s0; reflexivity|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      change (Z_to_bv 64 2) with (Z_to_bv 64 DSL_SKIP).
      eapply (post29 librep hp AI F FB RNG0 RNG3 d0 d3 s3 m0 m3 sv _ _ DSL_SKIP 0);
        [exact FK03| exists c3; exact S3| exact FRM3| cbv [DSL_SKIP]; lia| exact PR03| exact RM3| lia].
  Qed.
End Arm29Hget.
