(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipQuery Require InspectUbsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS GzqS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib PA_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudLift BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP ExitKitUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzqStmtSU GzHandleSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require HStoreKitSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqLeaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A54_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A54_note.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.      
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require hget0_siteSU note_siteGSU towrite_proof_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A54.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

Lemma implMD_ret_bindU54 : forall {A B} (a : A) (k : A -> MD PState bptr DslZlibS.zt DslZlibS.zobj B) (d : DS) st Q ms,
  implM psegsUS (k a d) st Q ms -> implM psegsUS (bindD (ret a) k d) st Q ms.
Proof.
  intros A B a k d st Q ms H0.
  eapply implMD_bind with (Q1 := fun p s' ms' => p = (a, d) /\ s' = st /\ ms' = ms).
  - apply implMD_ret. apply evt_done. auto.
  - intros a' d' s' ms' (E & -> & ->). inversion E; subst. exact H0.
Qed.

Lemma implMD_bind_assocU54 : forall {A B C} (m0 : MD PState bptr DslZlibS.zt DslZlibS.zobj A)
    (g : A -> MD PState bptr DslZlibS.zt DslZlibS.zobj B) (f : B -> MD PState bptr DslZlibS.zt DslZlibS.zobj C) (d : DS) st Q ms,
  implM psegsUS (bindD m0 (fun a => bindD (g a) f) d) st Q ms -> implM psegsUS (bindD (bindD m0 g) f d) st Q ms.
Proof. intros A B C m0 g f d st Q ms H. unfold bindD in *. apply implM_bind_assoc. exact H. Qed.

Lemma mf_sd_pcU54 : forall (d : DS) x, d_pc d <= x <= d_fe d -> mf 0 d (sd_pc d x).
Proof. intros d x R. destruct d; constructor; cbn in *; try reflexivity; try lia; try (exists []; reflexivity). Qed.

Lemma cells_size_map_C8U54 : forall (l : list word), Z.of_nat (cells_size (map C8 l)) = 8 * Z.of_nat (length l).
Proof.
  induction l as [|x l IH]; [reflexivity|]. cbn [map cells_size length]. rewrite Nat2Z.inj_add, IH. cbn [csize]. lia.
Qed.

Section Arm54SU.
  Context {rc : runConstT}.
  #[local] Abbreviation mem := (word -> option byte).
  Variable zstepS    : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def  : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : DslZlibS.zt -> Z -> list Z.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable librep    : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp        : option DslZlibS.zobj -> Z -> Prop.

   
  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
  Hypothesis LR_KINDS : LR_KINDS_lawSU gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawSU hp.
  Hypothesis HGET0 : hget0_siteSU.hget0_siteSU_stmt.
  Hypothesis NOTE : note_siteGSU.note_siteGSU_stmt.
  Hypothesis Z54S : zstepS 54%N = ArmsGzqS.op_gz_eof ps_so set_so_ps.
  Hypothesis BK54S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 54%N.
  Hypothesis BKK54S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 54%N.

  Lemma presSU_monoU54 : forall F (W W' : Z -> Prop) (m m' : mem), presSU F W m m' -> (forall a, W a -> W' a) -> presSU F W' m m'.
  Proof using.
    intros F W W' m m' P H a Ha HC. apply P; [exact Ha|].
    unfold pclientSU in *. destruct HC as [[H1 H2]|HC]; [left; split; [exact H1| intros X; apply H2, H, X]| right; exact HC].
  Qed.

  Theorem su54_core : arm_stmtSUx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 54%N.
  Proof using HGET0 LR_FRAME LR_HP_NZ LR_KINDS LR_VM NOTE Z54S.
    unfold arm_stmtSUx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MC] DI ROOM NB0 LSV SV LOC -> -> FRM FSZ GRM XK.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC).
    pose proof (@ATOP_lo rc) as AL.
     
    cbn [dtD_step zlib_targetSP zlib_targetS zlib_targetS_e]. unfold z_stepS.
    change ((54 =? 27)%N) with false. change ((28 <=? 54)%N) with true. cbv iota.
    apply PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    first [ rewrite (proj2 (Z.ltb_ge _ _) (proj1 (FSZ ltac:(lia))))    
          | rewrite (proj2 (Z.ltb_ge _ _) (FSZ ltac:(lia))) ].
    rewrite Z54S. unfold ArmsGzqS.op_gz_eof, ArmsGzqS.gzq_handle.
    apply implMD_bind_assocU54.
    rewrite U54_ENTRY_arm.
     
    apply PA_fr_lib.implM_prefix'. apply su54_s0. apply evt_done.
    eapply implMD_bind.
    { unfold wz.
      eapply (HGET0 gz_defrep gz_infrep gz_rhinv gz_whinv librep hp LR_FRAME LR_VM LR_KINDS LR_HP_NZ
                F d st m c K_GZ (ac_sp F - SU_DS_FRAME));
        first [ exact AOK | exact MC | (cbn; tauto) | (unfold ARM_STACK_SU, SU_DS_FRAME in *; lia)
              | (match goal with |- ?G => idtac "SU54_HG_LEFT" G end; fail 1) ]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (y1 & y11 & y12 & y13 & y14 & y15 & m2 & -> & -> & ED & MC2 & A0R & FOUND & MU2 & WM2 & PR2).
    cbn [snd] in ED, MC2. cbn [fst] in A0R, FOUND. subst d2. cbn [fst snd].
    set (pv := match w with Some (slot, _) => nthN slot (pws c) 0 | None => 0 end) in *.
    set (d2 := sd_pc d (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d)) in *.
    set (c2 := set_pc c (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d)) in *.
    assert (MF2 : mf 0 d d2).
    { apply mf_sd_pcU54. pose proof MC as (LA0 & LBL0 & _ & _ & WF0 & _). pose proof (vw_cur _ WF0).
      destruct (Z.ltb_spec (d_pc d) (d_fe d)); lia. }
    rewrite (ret_pc_even U54_RET_HGET) by (unfold U54_RET_HGET; cbn; lia).
    unfold wz in *.
     
    assert (SV2 : rw_cells psegsUS m2 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv)).
    { pose proof (cells_size_map_C8U54 sv) as CS. rewrite LSV in CS.
      eapply (rw_cells_transport psegsUS); [exact SV| exact MU2| exact WM2| rewrite CS; cbn [disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF; lia]. }
    assert (LOC2 : rw_cells psegsUS m2 (ac_sp F - SU_DS_FRAME) [CB 248 loc]).
    { eapply (rw_cells_transport psegsUS); [exact LOC| exact MU2| exact WM2| cbn [cells_size csize disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME; lia]. }
    assert (PRA2 : presSU F (winArmSU F) m m2) by (eapply presSU_monoU54; [exact PR2| intros q X; left; exact X]).
    destruct w as [[slot e]|].
    -  
      destruct FOUND as (SL & EE & HK & HPN & HPA & P0).
      assert (PVE : pv = nthN slot (pws c) 0) by reflexivity. rewrite <- PVE in HPA, P0.
      assert (DH2 : d_h d2 = d_h d) by (unfold d2; destruct d; reflexivity).
      destruct (proj1 (MemInvSUc_NL librep hp F d2 st m2 c2) MC2) as (LA2 & LBL2 & MNL2 & LR2).
      pose proof MNL2 as (V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & BRK2 & AEF2 & SO2 & PAY2 & CFG2 & B12 & B22 & B32 & ERR2
                          & SOP2 & PRE2 & SYS2 & SB2 & MEMI2 & ST2 & AUX2 & GZB2).
      destruct (LR_KINDS m2 d2 (pws c2) LA2 LBL2 LR2) as (KE & KG & _).
      assert (EIN : In e (d_h d2)).
      { rewrite DH2, EE. rewrite nthN_nth. apply nth_In. pose proof (vw_h_len _ WF2) as HL. rewrite DH2 in HL. lia. }
      pose proof (KE e EIN) as (_ & _ & _ & _ & _ & _ & KGZ & _).
      destruct (proj1 KGZ HK) as (g & HPG).
      assert (HPG2 : h_p (nthN slot (d_h d2) h_empty) = Some (ZO_gz g)) by (rewrite DH2, <- EE; exact HPG).
      pose proof (KG slot g SL HPG2) as HINV.
      change (pws c2) with (pws c) in HINV. rewrite <- PVE in HINV.
      destruct HINV as (GRP & _ & _).
       
      pose proof (HStoreKitSU.gzrep_cells37U gz_defrep gz_infrep m2 _ pv g GRP)
        as (_ & _ & _ & _ & _ & BIS & PP0 & P248 & _ & _).
      destruct BIS as (k0 & Hk0 & HA0 & Hn0).
      assert (K0L : In k0 LBL2) by exact (LibBlkMap.bmap_In _ _ _ _ Hk0).
      assert (K0F : In k0 (ac_lb F ++ LA2 ++ LBL2)) by (apply in_or_app; right; apply in_or_app; right; exact K0L).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 K0F) as (KR1 & KR2 & KR3 & KR4 & KR5).
      assert (PTR : 0 < pv /\ pv mod 8 = 0).
      { split; [lia|]. rewrite <- HA0. Z.div_mod_to_equations. lia. }
      pose proof (GzqRepCellsP.gzrep_gzeof_cells psegsUS gz_defrep gz_infrep m2 _ pv g GRP P0) as GC.
      pose proof (GzqRepCellsP.gzrep_bounds psegsUS gz_defrep gz_infrep m2 _ pv g GRP) as (_ & _ & GR).
      set (v := GzqS.gzeof_m g).
      assert (VR : -2^31 <= v < 2^31).
      { unfold v, GzqS.gzeof_m. unfold GzStateS.gz_ranges, GzStateS.gz_s32 in GR.
        destruct (GzStateS.gz_mode g =? GzStateS.GZ_READ); lia. }
      assert (EV : GzqLeaf.gzeof_val pv (GzStateS.gz_mode g) (GzStateS.gz_past g) = v).
      { unfold GzqLeaf.gzeof_val, v, GzqS.gzeof_m. rewrite (proj2 (Z.eqb_neq pv 0)) by lia. reflexivity. }
       
      cbv beta iota. rewrite HPG. apply implMD_ret_bindU54. cbv beta iota.
      apply PA_fr_lib.implM_prefix'.
      eapply (su54_s1 _ pv m2 FR fc); [exact A0R| intros PZ; exfalso; lia|]. intros _.
       
      eapply (InspectUbsan.eof _ pv (GzStateS.gz_mode g) (GzStateS.gz_past g) m2 FR fc);
        [exact MEMI2| right; split; [exact GC| unfold GzHandleSU.gz_ptrU; exact PTR]|].
      intros z11 z12. rewrite EV.
      rewrite (ret_pc_even U54_RET_EOF) by (unfold U54_RET_EOF; cbn; lia).
      eapply (su54_s2 _ (Z_to_bv 64 v) m2 FR fc).
      apply evt_done.
       
      assert (FR2 : rw_cells psegsUS m2 (ac_sp F - SU_DS_FRAME) ([CB 248 loc] ++ map C8 sv)).
      { apply (proj2 (Startup_kit.rw_cells_app psegsUS m2 _ _ _)). split; [exact LOC2|].
        match goal with |- rw_cells _ _ ?A _ =>
          replace A with (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) by (cbn [cells_size csize]; unfold SU_DS_SAVES_OFF; clear; lia) end.
        exact SV2. }
      assert (OB2 : d_out_bytes d2 + 239 < 2^63).
      { assert (E : d_out_bytes d2 = d_out_bytes d) by (unfold d2; destruct d; reflexivity). rewrite E.
        destruct ROOM as (_ & _ & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. clear - RM3. lia. }
      pose proof (@ATOP_hi rc) as AH.
      eapply implMD_bind.
      { eapply (NOTE librep hp LR_FRAME LR_VM towrite_proof_r2_proof.towrite_proof_r2 F (ac_sp F - SU_DS_FRAME) d2 st m2 c2
                  SU_A54_note.ZF_gz_eof54 (SU_A54_note.eof54_line v) (SU_A54_note.eof54_args v) U54_FMT []
                  ([CB 248 loc] ++ map C8 sv));
           
          [ exact AOK
          | exact MC2
          | exact FR2
          | pose proof (cells_size_map_C8U54 sv) as CSV; rewrite LSV in CSV; cbn [cells_size app csize]; unfold SU_DS_FRAME in *; clear - CSV; lia
          | unfold SU_DS_FRAME; clear - A16; lia
          | clear - ALO ARS; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia
          | clear - ALO ARS; unfold SU_VNOTE_DEPTH, ARM_STACK_SU in *; lia
          | cbn [u64s map app concat]; apply bytes_at_nil; clear - ALO ARS ATR AB47 A16 AL AH;
            unfold SU_DS_FRAME, SU_TR_FRAME, ARM_STACK_SU in *; lia
          | exact SU_A54_note.eof54_fmt_static
          | apply SU_A54_note.eof54_args_static; exact VR
          | apply SU_A54_note.eof54_renders_args; exact VR
          | apply SU_A54_note.eof54_fp_calls_args
          | apply SU_A54_note.eof54_line_len
          | apply SU_A54_note.eof54_line_bytes
          | unfold zlength; cbn [length Z.of_nat]; unfold SU_V_OFF, SU_DS_FRAME; clear; lia
          | exact OB2
          | exact FRM ]. }
      cbv beta. intros [] d4 st4 ms4 PO4.
      destruct PO4 as (o0 & o1 & o2 & q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR4 & fc4 & m4 & -> & FC4 & Ed4
                       & MC4 & FRM4 & PR24 & MU4 & WM4).
      cbn [snd] in Ed4. subst d4. cbn [snd] in MC4.
      pose proof (proj1 (Startup_kit.rw_cells_app psegsUS _ _ [_] _) FRM4) as [LO4 SV4].
      match type of SV4 with rw_cells _ _ ?A _ =>
        replace A with (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) in SV4 by (cbn [cells_size csize]; unfold SU_DS_SAVES_OFF; clear; lia) end.
       
      assert (PC2 : d_pc d2 <= d_fe d2) by (pose proof (vw_cur _ WF2) as CUR2; clear - CUR2; lia).
      pose proof (SU_A54_note.eof54_line_len v) as LL.
      assert (MF4 : mf (0 + 1) d (PA_model.vnote_d true (SU_A54_note.eof54_line v) d2)).
      { eapply mf_trans; [exact MF2| apply PA_model.vnote_d_mf; [clear - LL; lia| exact PC2]| lia| lia]. }
      assert (AF4 : arm_frame d (PA_model.vnote_d true (SU_A54_note.eof54_line v) d2))
        by (eapply mf_arm_frame; [exact MF4| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
      assert (PR04 : presSU F (winArmSU F) m m4).
      { eapply PA_fr_lib.presSU_trans; [exact PRA2|]. eapply presSU_monoU54; [exact PR24| intros q X; left; exact X]. }
       
      rewrite (ret_pc_even U54_RET_NOTE) by (unfold U54_RET_NOTE; cbn; lia).
      apply implMD_ret.
      apply su54_s3. apply evt_done.
      unfold arm_postSU. cbv beta iota.
      do 31 eexists.
      split; [reflexivity|].
      split; [exact FC4|].
      split; [unfold DSL_OK; lia|].
      split; [eexists; exact MC4|].
      split; [exact SV4|].
      split; [exact LO4|].
      split; [exact PR04| exact AF4].
    -  
      cbv beta iota. apply implMD_ret_bindU54. cbv beta iota.
      apply PA_fr_lib.implM_prefix'.
      eapply (su54_s1 _ 0 m2 FR fc); [lia| |intros X; exfalso; apply X; reflexivity].
      intros _. apply evt_done. apply implMD_ret. apply evt_done.
      unfold arm_postSU. cbv beta iota.
      do 31 eexists. split; [reflexivity|].
      split; [exact FRM|]. split; [unfold DSL_SKIP; lia|]. split; [exists c2; exact MC2|].
      split; [exact SV2|]. split; [exact LOC2|]. split; [exact PRA2|].
      eapply mf_arm_frame; [exact MF2| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia].
  Qed.

   
  Theorem SU_A54_proof : SU_A54.SU_A54_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using BK54S BKK54S HGET0 LR_FRAME LR_HP_NZ LR_KINDS LR_VM NOTE Z54S.
    unfold SU_A54.SU_A54_stmt. eapply arm_stmtSUxB_of0; [exact su54_core | exact BK54S | exact BKK54S].
  Qed.
End Arm54SU.
