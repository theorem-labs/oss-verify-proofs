(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Inflate InflateApi2.
Import -(notations) ZIface DeflateState InflateState InflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MonadX.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_printf_iface.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen BudLift BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCloseS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import kill_stmtSU hput_siteSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import stage_consts_r2 stage_sitePSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require towrite_proof_r2 towrite_proof_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A16_walk.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib PA_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import want_inf_site_stmtOSU inflateSetDictionary_sitePSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import note_siteGSU note_msg_siteOSU LibRepMsg_r2.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
Lemma S16_ENTRY_arm : S16_ENTRY = SU_ARM_ENTRY 16.
Proof. vm_compute. reflexivity. Qed.
Lemma S16_EXIT_depi : S16_EXIT = SU_DEPI.
Proof. reflexivity. Qed.
Lemma sc_dict_statics16 : AddrUS.d_sc_dict = PDSL_STATICS + 24.
Proof. vm_compute. reflexivity. Qed.

 
Lemma cs_mapC8_16 : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|w l IH]; [reflexivity| cbn [map cells_size csize length]; rewrite IH; lia]. Qed.
Lemma rw_cells_nil16 : forall m A, 0 <= A <= 2^64 -> rw_cells psegsUS m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.
 
Lemma presSU_mono16 : forall {rc : runConstT} F (W W' : Z -> Prop) m m', (forall a, W a -> W' a) -> presSU F W m m' -> presSU F W' m m'.
Proof.
  intros rc F W W' m m' HW P a Ha HC. apply P; [exact Ha|].
  destruct HC as [[H1 H2]|HC]; [left; split; [exact H1| intros X; apply H2; apply HW; exact X]| right; exact HC].
Qed.

 
Lemma hstore_mf0_16 : forall k (d0 d : DS) hs, mf k d0 d -> mf 0 d (sd_h d hs).
Proof.
  intros k d0 d hs F. pose proof (mf_pc _ _ _ F). pose proof (mf_fe _ _ _ F).
  destruct d; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.
Lemma mf_hook_16 : forall k (d : DS) bl n, 0 <= k -> d_pc d <= d_fe d -> d_alloc_n d <= n <= d_alloc_n d + k ->
  mf k d (sd_alloc_n (sd_blocks d bl) n).
Proof. intros k d bl n Hk Hpc Hn. constructor; cbn; try reflexivity; try lia; exists []; reflexivity. Qed.

 
Definition setdict_line16 (n rcx : Z) : list Z := s"inf_setdict n=" ++ udecZ n ++ s" rc=" ++ sdecZ rcx ++ nl.
Lemma setdict_line16_len : forall n r, 1 <= zlength (setdict_line16 n r) <= 239.
Proof.
  intros n r. unfold setdict_line16, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (PA_model.udecZ_length n) as L1. pose proof (PA_model.sdecZ_length r) as L2. cbv delta [DslBytes.byte] in L1, L2.
  generalize dependent (udecZ n). generalize dependent (sdecZ r). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma setdict_line16_bytes : forall n r, Forall (fun ch => 0 <= ch < 256) (setdict_line16 n r).
Proof.
  intros n r. unfold setdict_line16, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.
Lemma zline_inf_setdict16 : forall n rcx, 0 <= n < 2^64 -> -2^31 <= rcx < 2^31 ->
  renders ZF_inf_setdict_n [PA_lu n; PA_i rcx] (s"inf_setdict n=" ++ udecZ n ++ s" rc=" ++ sdecZ rcx ++ [10]).
Proof. intros. pp_zline. Qed.
Lemma nm_line16_len : forall z, zlength (nm_linePSU z) <= 239.
Proof.
  intros z. unfold nm_linePSU. destruct (zs_msg z =? MSG_NULL).
  - vm_compute. discriminate.
  - unfold zlength. rewrite length_firstn. lia.
Qed.
Lemma in_lib_arena16 : forall (LA : list block) x, In x (lib_arena LA) -> In x LA.
Proof. intros LA x H. unfold lib_arena in H. rewrite <- (firstn_skipn (length LA - 3) LA). apply in_or_app. left. exact H. Qed.
Lemma mod64_mod32_16 : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.
Ltac li16 H := split; [clear - H; lia| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); apply mod64_mod32_16].

Section Arm16SU.
  Context {rc : runConstT}.
  Variable zstepS : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd : DslZlibS.zt -> Z -> list Z.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variable GZCLOSE_STACK_SU : Z.    
  #[local] Abbreviation KD := (ZArmsD.zkillD_def raw_malloc raw_free).
  #[local] Abbreviation KI := (ZArmsD.zkillD_inf raw_malloc raw_free).
  #[local] Abbreviation KG := (ZArmsD.zkillD_gz raw_malloc raw_free).

  

  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
  Hypothesis LR_KINDS : LR_KINDS_lawSU gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis LR_ZSTRM : LR_ZSTRM_lawSU librep.
   
  Hypothesis LR_INF_MSG : LR_INF_MSG_stmt librep.
   
   
  Hypothesis KILL : KILL_SU_stmt KD KI KG librep hp GZCLOSE_STACK_SU.
  Hypothesis HPUT : hput_siteSU_stmt KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU.
  

  Hypothesis LR_HP_NZ : LR_HP_NZ_lawSU hp.
  Hypothesis LR_FA_READY : LR_FA_READY_lawSU librep.
  

  Hypothesis GZS_LE : 0 <= GZCLOSE_STACK_SU <= GzCloseS.GZCLOSE_STACK_S.
   
  Hypothesis Z16S : zstepS 16%N = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_inf_setdict raw_malloc raw_free ps_so set_so_ps.
  Hypothesis BK16S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 16%N.
  Hypothesis BKK16S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 16%N.
   
  Hypothesis WI : want_inf_site_stmtOSU_stmt gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU.
  Hypothesis STAGE : stage_sitePSU_stmt librep hp.
  Hypothesis ISD : inflateSetDictionary_sitePSU_stmt librep hp.
  Hypothesis NOTE : note_siteGSU_stmt.
  Hypothesis MSG : note_msg_siteOSU_stmt.

   
  Lemma SU_A16_of_core :
    arm_stmtSUx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 16%N ->
    SU_A16.SU_A16_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof.
    intros CORE. unfold SU_A16.SU_A16_stmt.
    eapply arm_stmtSUxB_of0; [exact CORE| exact BK16S| exact BKK16S].
  Qed.

  

  Theorem setdict16_SU_A : arm_stmtSUx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 16%N.
  Proof.
    unfold arm_stmtSUx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MI] DI ROOM NB0 LSV SVC LOC -> -> FC FS GZR EXK.
    pose proof MI as (LA & LBL & V & REL & WF & CH & SCR & HP & C6B & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX & GZB).
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC).
    pose proof (@ATOP_lo rc) as AL.
    pose proof ROOM as (RM1 & RM2 & RM3).
    set (SPD := ac_sp F - SU_DS_FRAME) in *.
    assert (ESPD : SPD + SU_DS_FRAME = ac_sp F) by (subst SPD; lia).
     
    set (frame := CB 248 loc :: map C8 sv).
    assert (FRM : rw_cells psegsUS m SPD frame).
    { subst frame. change (CB 248 loc :: map C8 sv) with ([CB 248 loc] ++ map C8 sv).
      apply (proj2 (rw_cells_app psegsUS _ _ [_] _)). split; [exact LOC|]. exact SVC. }
    assert (FRS : Z.of_nat (cells_size frame) = SU_DS_FRAME).
    { subst frame. cbn [cells_size csize]. rewrite cs_mapC8_16, LSV. reflexivity. }
     
    change (dtD_step (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd) 16%N d) with (zstepS 16%N d).
    rewrite Z16S. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_inf_setdict.
    rewrite <- S16_ENTRY_arm. unfold wz in *.
     
    apply PA_fr_lib.implM_prefix'.
    eapply (ss16_s0 _ SPD m FR fc).
    apply evt_done.
    eapply implMD_bind.
    { assert (WID : WI_DEPTH_SU GZCLOSE_STACK_SU <= 20592).
      { pose proof GZS_LE as G. unfold GzCloseS.GZCLOSE_STACK_S in G.
        unfold WI_DEPTH_SU, WI_FRAME_SU, HPUT_DEPTH_SU, KILL_STACK_SU.
        lazymatch goal with |- context [Z.max SU_VNOTE_DEPTH ?e] =>
          assert (CV : (Z.max SU_VNOTE_DEPTH e <=? 16384) = true) by (vm_compute; reflexivity) end.
        apply Z.leb_le in CV. lia. }
      eapply (WI KILL HPUT LR_HP_NZ LR_FA_READY F SPD frame d st m c 0).    
      all: first [ exact AOK | exact MI | exact FRM | exact DI | exact FC | exact RM1
                 | exact (proj2 (proj2 EXK))
                 | (unfold GzCloseM.GZCLOSE_TICKS_S; unfold ARM_TICKS_MAX in RM2; clear - RM2; lia)
                 | (left; reflexivity)
                 | (rewrite FRS; unfold SU_DS_FRAME in *; lia)
                 | (unfold SPD, SU_DS_FRAME; clear - A16; lia)
                 | (unfold SPD; lia)
                 | (unfold ARM_STACK_SU in *; lia)
                 | (unfold ZI_TICKS_SU, ARM_TICKS_MAX in *; lia)
                 | (unfold ARM_OUT_MAX, ARM_NOTES_MAX in *; lia)
                 | (idtac "UNSOLVED-WI"; match goal with |- ?G => idtac G end; fail 1) ]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (u0 & u1 & u2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & u3 & u4 & u5 & u6 & FR2 & fc2 & m2 & c2 & pv & -> & FC2 & MC2 & FRM2
                     & PR2 & DI2 & MF2 & _ & WRES).
    rewrite (ret_pc_even S16_RET_WI) by (unfold S16_RET_WI; cbn; lia).
     
    unfold DslPrimD.tget. apply PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    unfold wz in *.
     
    pose proof MC2 as (LA2 & LBL2 & V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & C6B2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32 & ERR2
                       & UP2 & UR2 & SYS2 & SB2 & MEMI2 & ST2 & AUX2 & GZB2).
    pose proof SCR2 as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
    pose proof (proj1 (rw_cells_app psegsUS _ _ [_; _] _) SCC) as [_ SCC34]. cbn [cells_size csize Nat.add] in SCC34.
    pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) SCC34) as [SD24 _]. cbn [cells_size csize Nat.add] in SD24.
    replace (PDSL_STATICS + 8 + Z.of_nat 16) with (PDSL_STATICS + 24) in SD24 by lia.
    clear SCC34.
    lazymatch type of ELA with _ = _ ++ [_; (p3, A3, ?t3); _; _] => set (T3S := t3) in ELA end.
    assert (IN3L : In (p3, A3, T3S) (ac_lb F ++ LA2 ++ LBL2)).
    { apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto. }
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 IN3L) as (Y1 & Y2 & Y3 & Y4 & Y5). cbn in Y1, Y2, Y3, Y4, Y5.
    pose proof (@ATOP_hi rc) as AH.
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
    assert (SDD : rw_cells psegsUS m2 AddrUS.d_sc_dict [C8 (Z_to_bv 64 (A3 + 16))]) by (rewrite sc_dict_statics16; exact SD24).
     
    apply PA_fr_lib.implM_prefix'.
    eapply (ss16_s1 _ SPD pv (A3 + 16) m2 FR2 fc2); [exact PVR| clear - Y1 Y4 AH; lia| exact MEMI2| exact SDD| | |].
    -  
      intros PV0.
      destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); exfalso; clear - X PV0; lia|].
      apply evt_done. cbn beta iota zeta. apply implMD_ret. apply evt_done.
       
      pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) FRM2) as [LO2 SV2]. cbn [cells_size csize Nat.add] in SV2.
      replace (SPD + Z.of_nat 248) with (SPD + SU_DS_SAVES_OFF) in SV2 by (unfold SU_DS_SAVES_OFF; lia).
      assert (PR02 : presSU F (winArmSU F) m m2).
      { eapply presSU_mono16; [| exact PR2]. intros a [X|[X _]]; [left; exact X| exfalso; apply X; reflexivity]. }
      assert (AF2 : arm_frame d d2) by (eapply mf_arm_frame; [exact MF2| vm_compute; discriminate]).
      unfold arm_postSU. cbv beta iota.
      do 30 eexists. eexists.
      split; [reflexivity|].
      split; [exact FC2|].
      split; [unfold DSL_SKIP; lia|].
      split; [exists c2; exact MC2|].
      split; [exact SV2|].
      split; [exact LO2|].
      split; [exact PR02|].
      exact AF2.
    -  
      intros _ SZ. exfalso. clear - SZ Y1. lia.
    -  
      intros PNZ _.
      destruct w as [[[[slot hnv] z] ist]|]; [| exfalso; exact (PNZ WRES)].
      destruct WRES as (PVP & SLT & HNR & NTH & PWSL).
      apply evt_done. cbn beta iota zeta.
      rewrite T3. cbn [negb].
       
      eapply implMD_bind.
      { eapply (STAGE F d2 st2 m2 c2 SPD (A3 + 16) 2%nat K_RAW FR2 fc2).
        all: first [ exact AOK | exact MC2 | exact DI2
                   | (replace (PDSL_STATICS + 8 + 8 * Z.of_nat 2) with (PDSL_STATICS + 24) by lia; exact SD24)
                   | (left; reflexivity)
                   | (clear - Y1 Y4 AH; lia)
                   | lia
                   | (unfold STAGE_DEPTHP, ARM_STACK_SU in *; lia)
                   | (unfold SPD; lia)
                   | (unfold SPD, SU_DS_FRAME; clear - A16; Z.div_mod_to_equations; lia)
                   | (idtac "UNSOLVED-STAGE"; match goal with |- ?G => idtac G end; fail 1) ]. }
      cbv beta. intros inb d3 st3 ms3 PO3. unfold stageP_postSU in PO3. cbv beta iota in PO3.
      destruct PO3 as (y5 & y6 & y7 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31 & m3 & c3 & -> & -> & MC3 & EH3 & EA3
                       & K23 & MF23 & DI3 & ILEN & IBY & DICTB3 & MU3 & WM3 & PR23).
      rewrite (ret_pc_even S16_RET_STAGE) by (unfold S16_RET_STAGE; cbn; lia).
      change (Z.of_N (scr_cap 2)) with 32768 in ILEN, MU3.
      assert (PWS3 : pws c3 = pws c2) by (unfold pws; rewrite EH3; reflexivity).
      pose proof K23 as (J3P & J3C & J3F & J3H & J3T & J3A & J3B & J3S & J3N & J3OB & J3OW & J3DG & J3TE).
      set (nst := zlength inb) in *.
      assert (NR : 0 <= nst <= 32768) by (subst nst; pose proof (zlength_nonneg' inb); lia).
       
      assert (FRM3 : rw_cells psegsUS m3 SPD frame).
      { eapply rw_cells_transport; [exact FRM2| exact MU3| exact WM3|]. rewrite FRS. cbn [disjoint_from].
        unfold STAGE_DEPTHP, SU_V_OFF in *. unfold SPD in *. clear - Y1 Y4 AH ALO ALS AL. unfold SU_DS_FRAME, ARM_STACK_SU in *. lia. }
      assert (SDm3 : rw_cells psegsUS m3 (PDSL_STATICS + 24) [C8 (Z_to_bv 64 (A3 + 16))]).
      { eapply rw_cells_transport; [exact SD24| exact MU3| exact WM3|]. cbn [disjoint_from cells_size csize].
        unfold STAGE_DEPTHP, SU_V_OFF, PDSL_STATICS in *. unfold SPD in *. clear - Y1 Y2 Y3 Y4 Y5 AH ALO ALS AL.
        unfold SU_DS_FRAME, ARM_STACK_SU in *. lia. }
      assert (SDDm3 : rw_cells psegsUS m3 AddrUS.d_sc_dict [C8 (Z_to_bv 64 (A3 + 16))]) by (rewrite sc_dict_statics16; exact SDm3).
      pose proof MC3 as (LA3 & LBL3 & V3 & REL3 & WF3 & CH3 & SCR3 & HP3 & C6B3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33 & ERR3
                         & UP3 & UR3 & SYS3 & SB3 & MEMI3 & ST3 & AUX3 & GZB3).
      assert (NTH3 : nthN slot (d_h d3) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |}) by (rewrite J3H; exact NTH).
      assert (PWSL3 : nthN slot (pws c3) 0 = pv) by (rewrite PWS3; exact PWSL).
      assert (PC2 : d_pc d2 <= d_fe d2) by (pose proof (mf_pc _ _ _ MF2); pose proof (mf_fe _ _ _ MF2); lia).
      assert (PC3 : d_pc d3 <= d_fe d3) by (pose proof (mf_pc _ _ _ MF23); pose proof (mf_fe _ _ _ MF23); lia).
       
      apply PA_fr_lib.implM_prefix'.
      eapply (ss16_s2 _ SPD pv (A3 + 16) nst m3 FR2 fc2); [exact PVR| clear - Y1 Y4 AH; lia| exact NR| exact MEMI3| exact SDDm3|].
      apply evt_done.
      eapply implMD_bind.
      { rewrite <- PWSL3. subst nst.
        eapply (ISD F d3 st2 m3 c3 slot hnv z ist (A3 + 16) inb SPD frame).
        all: first [ exact AOK | exact MC3 | exact DI3 | exact FRM3 | exact SLT | exact NTH3 | exact SDm3 | exact DICTB3 | exact IBY
                   | exact FC2
                   | (rewrite FRS; unfold SU_DS_FRAME in *; lia)
                   | (unfold SPD, SU_DS_FRAME; clear - A16; lia)
                   | (unfold SPD; lia)
                   | (unfold ISD_STACK_SU, ARM_STACK_SU in *; lia)
                   | (unfold ZI2_TICKS_SU; rewrite J3N; pose proof (mf_alloc_n _ _ _ MF2); unfold ARM_TICKS_MAX, GzCloseM.GZCLOSE_TICKS_S in *; lia)
                   | (unfold S16_RET_ISD; vm_compute; reflexivity)
                   | lia
                   | (idtac "UNSOLVED-ISD"; match goal with |- ?G => idtac G end; fail 1) ]. }
      cbv beta. intros [ist' zr] d4 st4 ms4 PO4. cbv beta iota in PO4.
      destruct PO4 as (w0 & w1 & w2 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & w3 & w4 & w5 & w6 & FR4 & fc4 & m4 & nb
                       & -> & FC4 & RCR & ED4 & AN4 & NBF & NBND & MC4 & FRM4 & ERR4 & PR34).
      remember (d_alloc_n d4) as n4 eqn:EN4. subst d4.
      set (d4h := sd_alloc_n (sd_blocks d3 (nb ++ d_blocks d3)) n4) in *.
      set (rcv := zr_rc zr) in *.
      rewrite (ret_pc_even S16_RET_ISD) by (unfold S16_RET_ISD; cbn; lia).
      set (e1 := {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist'); h_n := hnv |}) in *.
      set (d5 := sd_h d4h (set_nthN slot (d_h d4h) e1)) in *.
       
      assert (MF34 : mf 2 d3 d4h) by (subst d4h; apply mf_hook_16; [lia| exact PC3| unfold ZI2_TICKS_SU in AN4; lia]).
      assert (MF05 : mf (1 + GzCloseM.GZCLOSE_TICKS_S + 0 + 2 + 0) d d5).
      { eapply mf_trans; [eapply mf_trans; [eapply mf_trans; [exact MF2| exact MF23| |]| exact MF34| |]| subst d5; eapply hstore_mf0_16; exact MF34| |].
        all: first [lia | (unfold GzCloseM.GZCLOSE_TICKS_S; lia)]. }
      assert (PC5 : d_pc d5 <= d_fe d5) by (pose proof (mf_pc _ _ _ MF05); pose proof (mf_fe _ _ _ MF05); lia).
      assert (OB5 : d_out_bytes d5 + 239 * 2 < 2^63).
      { pose proof (mf_out_bytes _ _ _ MF05) as OBX. unfold ARM_OUT_MAX, ARM_NOTES_MAX, GzCloseM.GZCLOSE_TICKS_S in *. lia. }
       
      apply PA_fr_lib.implMD_modify_bind.
      apply PA_fr_lib.implM_prefix'.
      eapply (ss16_s3 _ SPD (Z_to_bv 64 nst) (Z_to_bv 64 rcv) m4 FR4 fc4). apply evt_done.
      unfold S16_FMT.
      assert (NRU : 0 <= nst < 2^64) by lia.
      eapply implMD_bind.
      { eapply (NOTE librep hp LR_FRAME LR_VM towrite_proof_r2_proof.towrite_proof_r2 F SPD d5 st4 m4 c3 ZF_inf_setdict_n (setdict_line16 nst rcv)
                  [PA_lu nst; PA_i rcv] AddrUS.a_dsl_step_15 [] frame);
           
          [ exact AOK
          | exact MC4
          | exact FRM4
          | rewrite FRS; unfold SU_DS_FRAME in *; lia
          | unfold SPD, SU_DS_FRAME; clear - A16; lia
          | unfold SPD; lia
          | unfold SU_VNOTE_DEPTH, ARM_STACK_SU in *; lia
          | cbn [u64s map app concat]; apply bytes_at_nil; unfold SPD, SU_DS_FRAME, SU_TR_FRAME, ARM_STACK_SU in *; lia
          | vm_compute; reflexivity
          | cbn [Pf_iface.args_static Pf_iface.arg_static app]; split; [split; [exact NRU| apply unsigned_lit; exact NRU]|];
            split; [li16 RCR| exact I]
          | unfold setdict_line16, nl; apply zline_inf_setdict16; [exact NRU| exact RCR]
          | vm_compute; reflexivity
          | apply setdict_line16_len
          | apply setdict_line16_bytes
          | unfold zlength; cbn [length Z.of_nat]; unfold SU_V_OFF, SPD, SU_DS_FRAME; lia
          | lia
          | exact FC4 ]. }
      cbv beta. intros [] d6 st6 ms6 PO6.
      destruct PO6 as (o0 & o1 & o2 & p0 & p1' & p2' & p3' & p4' & p5' & p6' & p7' & o3 & o4 & o5 & o6 & FR6 & fc6 & m6 & -> & FC6 & Ed6
                       & MC6 & FRM6 & PR46 & MU6 & WM6).
      cbn [snd] in Ed6. subst d6. cbn [snd] in MC6.
      set (l1 := setdict_line16 nst rcv) in *.
      assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply setdict_line16_len).
      assert (MF56 : mf 1 d5 (PA_model.vnote_d true l1 d5)) by (apply PA_model.vnote_d_mf; [lia| exact PC5]).
      pose proof (PA_model.vnote_d_same true l1 d5) as (_ & EH6 & _ & _ & _ & _ & _ & _ & P6 & F6 & _).
      set (d6 := PA_model.vnote_d true l1 d5) in *.
      assert (OB6 : d_out_bytes d6 + 239 < 2^63) by (pose proof (mf_out_bytes _ _ _ MF56) as OBX; lia).
      set (c6 := vnote_vmc_f_SU true l1 c3 (zlength l1) (vnote_emitted_SU c3 (zlength l1))) in *.
      assert (PWS6 : pws c6 = pws c3) by (subst c6; first [reflexivity| (unfold pws; reflexivity)]).
       
      pose proof MC6 as (LA6 & LBL6 & _ & _ & WF6 & _ & _ & HP6 & _ & LR6 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI6 & ST6 & _ & _).
      assert (HLEN : length (d_h d2) = 16%nat) by exact (vw_h_len _ WF2).
      assert (NTH6 : nthN slot (d_h d6) h_empty = e1).
      { subst d6. rewrite EH6. subst d5. cbn [d_h sd_h]. rewrite nthN_nth, set_nthN_set_nth. apply nth_set_nth_same.
        subst d4h. cbn [d_h sd_alloc_n sd_blocks]. rewrite J3H, HLEN. lia. }
      destruct (LR_INF_MSG m6 d6 (pws c6) LA6 LBL6 slot (zr_strm zr) ist' hnv st6 (ac_lb F) LR6 HP6 SLT NTH6) as (ma & ZM & MSG6 & PV8).
      rewrite PWS6, PWSL3 in MSG6, PV8.
      destruct (LR_ZSTRM m6 d6 (pws c6) LA6 LBL6 slot (ZO_inf (zr_strm zr) ist') LR6 SLT ltac:(rewrite NTH6; reflexivity)
                  (or_intror (ex_intro _ _ (ex_intro _ _ eq_refl)))) as (pz & Az & tz & INz & ZLO & ZHI).
      rewrite PWS6, PWSL3 in ZLO, ZHI.
      assert (INzL : In (pz, Az, tz) (ac_lb F ++ LA6 ++ LBL6)).
      { apply in_or_app; right; apply in_or_app; left; apply in_lib_arena16; exact INz. }
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP6 INzL) as (SB1' & SB2' & SB3' & SB4' & SB5'). cbn in SB1', SB2', SB3', SB4', SB5'.
       
      rewrite (ret_pc_even S16_RET_NOTE) by (unfold S16_RET_NOTE; cbn; lia).
      rewrite PWSL3.    
      apply PA_fr_lib.implM_prefix'.
      eapply (ss16_s4 _ SPD (Z_to_bv 64 pv) m6 FR6 fc6). apply evt_done.
      eapply implMD_bind.
      { eapply (MSG librep hp LR_FRAME LR_VM towrite_proof_r2_proof.towrite_proof_r2 F SPD d6 st6 m6 c6 (zr_strm zr) pv ma frame).
        all: first [ exact AOK | exact MC6 | exact FRM6 | exact ZM | exact MSG6 | exact PV8 | exact FC6
                   | (rewrite FRS; unfold SU_DS_FRAME in *; lia)
                   | (unfold SPD, SU_DS_FRAME; clear - A16; lia)
                   | (unfold SPD; lia)
                   | (unfold SU_VNOTE_DEPTH, ARM_STACK_SU in *; lia)
                   | (clear - SB1' SB2' SB3' SB4' SB5' ZLO ZHI ALO AL PVR; lia)
                   | lia
                   | (idtac "UNSOLVED-MSG"; match goal with |- ?G => idtac G end; fail 1) ]. }
      cbv beta. intros [] d7 st7 ms7 PO7.
      destruct PO7 as (o0' & o1' & o2' & q0' & q1' & q2' & q3' & q4' & q5' & q6' & q7' & o3' & o4' & o5' & o6' & FR7 & fc7 & m7 & -> & FC7 & Ed7
                       & MC7 & FRM7 & PR67 & MU7 & WM7).
      cbn [snd] in Ed7. subst d7. cbn [snd] in MC7.
      set (l2 := nm_linePSU (zr_strm zr)) in *.
      assert (LL2 : zlength l2 <= 239) by (subst l2; apply nm_line16_len).
      assert (MF67 : mf 1 d6 (PA_model.vnote_d true l2 d6)).
      { apply PA_model.vnote_d_mf; [exact LL2|]. subst d6. rewrite P6, F6. exact PC5. }
      set (d7 := PA_model.vnote_d true l2 d6) in *.
      rewrite (ret_pc_even S16_RET_MSG) by (unfold S16_RET_MSG; cbn; lia).
       
      assert (PR07 : presSU F (winArmSU F) m m7).
      { eapply PA_fr_lib.presSU_trans; [| eapply presSU_mono16; [| exact PR67]; intros a X; left; exact X].
        eapply PA_fr_lib.presSU_trans; [| eapply presSU_mono16; [| exact PR46]; intros a X; left; exact X].
        eapply PA_fr_lib.presSU_trans; [| eapply presSU_mono16; [| exact PR34]; intros a X; left; exact X].
        eapply PA_fr_lib.presSU_trans; [| eapply presSU_mono16; [| exact PR23]; intros a X; left; exact X].
        eapply presSU_mono16; [| exact PR2]. intros a [X|[X _]]; [left; exact X| exfalso; apply X; reflexivity]. }
      assert (MF07 : mf (1 + GzCloseM.GZCLOSE_TICKS_S + 0 + 2 + 0 + 1 + 1) d d7).
      { eapply mf_trans; [eapply mf_trans; [exact MF05| exact MF56| |]| exact MF67| |].
        all: first [lia | (unfold GzCloseM.GZCLOSE_TICKS_S; lia)]. }
      assert (AF7 : arm_frame d d7) by (eapply mf_arm_frame; [exact MF07| vm_compute; discriminate]).
       
      pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) FRM7) as [LO7 SV7]. cbn [cells_size csize Nat.add] in SV7.
      replace (SPD + Z.of_nat 248) with (SPD + SU_DS_SAVES_OFF) in SV7 by (unfold SU_DS_SAVES_OFF; lia).
       
      apply implMD_ret.
      eapply (ss16_s5 _ SPD rcv m7 FR7 fc7); [exact RCR|].
      replace (if rcv =? 0 then 0 else 1) with (ZArmsD.rc_okZ rcv) by (unfold ZArmsD.rc_okZ; reflexivity).
      apply evt_done.
      unfold arm_postSU. cbv beta iota.
      do 30 eexists. eexists.
      split; [reflexivity|].
      split; [exact FC7|].
      split; [unfold ZArmsD.rc_okZ; destruct (rcv =? Z_OK); cbv [DSL_OK DSL_LIBERR]; lia|].
      split; [eexists; exact MC7|].
      split; [exact SV7|].
      split; [exact LO7|].
      split; [exact PR07|].
      exact AF7.
  Qed.

   
  Theorem SU_A16_proof : SU_A16.SU_A16_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof. exact (SU_A16_of_core setdict16_SU_A). Qed.
End Arm16SU.
