(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipQuery Require InspectPlain.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS GzqS GzqLeaf SysState SysStateBody ZHooksS LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP TrampSysStmt TrampSysStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen BudLift BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_printf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_fr_lib PA_model minvc_sysS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzqStmtPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP GzqLocalsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import GzqArmLibP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require note_siteGS hget0_siteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_Agzq_walk S_Agzq_walk2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A53.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmBudS LawTsysS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Definition FMT_gz_offsetS : list Z := str "gz_offset rc=%lld err=%d" ++ [10; 0].
Definition offset_lineS (v e : Z) : list Z := s"gz_offset rc=" ++ sdecZ v ++ s" err=" ++ sdecZ e ++ nl.
Lemma line_gz_offsetS : forall v e, -2^63 <= v < 2^63 -> -2^31 <= e < 2^31 ->
  renders FMT_gz_offsetS [PA_li v; PA_i e] (offset_lineS v e).
Proof. intros v e R1 R2. unfold FMT_gz_offsetS, offset_lineS, nl. pp_lineG. Qed.
Lemma offset_lineS_len : forall v e, 1 <= zlength (offset_lineS v e) <= 239.
Proof.
  intros v e. unfold offset_lineS, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (PA_model.sdecZ_length v) as L1. pose proof (PA_model.sdecZ_length e) as L2. cbv delta [DslBytes.byte] in L1, L2.
  generalize dependent (sdecZ v). generalize dependent (sdecZ e). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma offset_lineS_bytes : forall v e, Forall (fun ch => 0 <= ch < 256) (offset_lineS v e).
Proof.
  intros. unfold offset_lineS, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

 
Lemma sys_lseek_errno : forall s e1 e2 fd off wh,
  fst (fst (SysState.sys_lseek s e1 fd off wh)) = fst (fst (SysState.sys_lseek s e2 fd off wh))
  /\ snd (SysState.sys_lseek s e1 fd off wh) = snd (SysState.sys_lseek s e2 fd off wh)
  /\ ((snd (fst (SysState.sys_lseek s e1 fd off wh)) = e1 /\ snd (fst (SysState.sys_lseek s e2 fd off wh)) = e2)
      \/ snd (fst (SysState.sys_lseek s e1 fd off wh)) = snd (fst (SysState.sys_lseek s e2 fd off wh))).
Proof.
  intros. unfold SysState.sys_lseek. destruct (SysState.tick s SysState.K_LSEEK) as [en s0].
  destruct (SysState.desc_of s0 fd) as [dd|]; [| cbn; auto].
  cbv zeta.
  repeat match goal with |- context [if ?b then _ else _] => destruct b end; cbn; auto.
Qed.

 
Lemma sys_lseek_erange : forall s e fd off wh, - 2 ^ 31 <= e < 2 ^ 31 ->
  - 2 ^ 31 <= snd (fst (SysState.sys_lseek s e fd off wh)) < 2 ^ 31.
Proof.
  intros s e fd off wh HE. unfold SysState.sys_lseek. destruct (SysState.tick s SysState.K_LSEEK) as [en s0].
  destruct (SysState.desc_of s0 fd) as [dd|]; [| cbn; cbv [SysState.EBADF]; lia].
  cbv zeta.
  repeat match goal with |- context [if ?b then _ else _] => destruct b end; cbn; cbv [SysState.EINVAL SysState.ESPIPE]; lia.
Qed.

 
Lemma sys_lseek_range : forall s e fd off wh, let r := fst (fst (SysState.sys_lseek s e fd off wh)) in r = -1 \/ 0 <= r < 2^63.
Proof.
  intros. unfold r, SysState.sys_lseek. destruct (SysState.tick s SysState.K_LSEEK) as [en s0].
  destruct (SysState.desc_of s0 fd) as [dd|]; [| cbn; auto].
  cbv zeta.
  repeat match goal with |- context [if ?b then _ else _] => destruct b eqn:? end.
  all: cbn [fst snd].
  all: first [ (left; reflexivity)
             | (right; match goal with H : (SysState.s64 ?x <? 0) = false |- _ =>
                  apply Z.ltb_ge in H; pose proof (SysStateBody.s64_range x); lia end) ].
Qed.

 
Lemma vm_rel_tsys : forall hp PAY CFG (d : DS) c t, vm_rel hp PAY CFG d c -> vm_rel hp PAY CFG (sd_alloc_n (sd_t d t) (d_alloc_n d)) c.
Proof. intros hp PAY CFG d c t R. destruct d. exact R. Qed.
Lemma vm_wf_tsys : forall (d : DS) t, vm_wf d -> vm_wf (sd_alloc_n (sd_t d t) (d_alloc_n d)).
Proof. intros d t W. destruct d. destruct W. constructor; cbn in *; assumption. Qed.
Lemma mf_tsys : forall (d : DS) t, d_pc d <= d_fe d -> mf 0 d (sd_alloc_n (sd_t d t) (d_alloc_n d)).
Proof. intros d t P. destruct d. constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity. Qed.

 
Lemma stk_store4 : forall (m m' : word -> option byte) lo hi q w, stk psegsS m lo hi -> munch [(q, q + 4)] m m' ->
  wmono psegsS m m' -> rw_cells psegsS m' q [C4 w] -> 0 <= q -> stk psegsS m' lo hi.
Proof.
  intros m m' lo hi q w (L0 & H0 & HS) MU WM [[_ HB] _] Q0. split; [exact L0|]. split; [exact H0|].
  intros a Ha. destruct (HS a Ha) as [W [b B]]. split; [apply WM; exact W|].
  destruct HB as (B0 & B1 & HB). cbn [cells_bytes cbytes app] in HB, B1.
  destruct (Z_lt_ge_dec a q) as [L|L]; [| destruct (Z_lt_ge_dec a (q + 4)) as [L2|L2]].
  - exists b. unfold mrd in *. rewrite MU; [exact B|]. rewrite wa_unsigned by lia. cbn [outside]. split; [lia| exact I].
  - assert (I4 : (Z.to_nat (a - q) < length (le4 w ++ []))%nat) by (rewrite app_nil_r, length_le4; lia).
    pose proof (HB _ I4) as HBi.
    destruct (nth_error (le4 w ++ []) (Z.to_nat (a - q))) as [x|] eqn:NE; [| apply nth_error_None in NE; lia].
    exists x. replace (wa a) with (wa (q + Z.of_nat (Z.to_nat (a - q)))) by (f_equal; lia). exact HBi.
  - exists b. unfold mrd in *. rewrite MU; [exact B|]. rewrite wa_unsigned by lia. cbn [outside]. split; [lia| exact I].
Qed.

 
Lemma presS_of_munch_out : forall F (Wn : Z -> Prop) W (m m' : word -> option byte), munch W m m' -> wmono psegsS m m' ->
  (forall a, 0 <= a < 2^64 -> pclientS F Wn a -> outside W a) -> presS F Wn m m'.
Proof.
  intros F Wn W m m' MU WM H a Ha HC. split; [| intros X; apply WM; exact X].
  apply MU. rewrite wa_unsigned by lia. exact (H a Ha HC).
Qed.

Section Arm53S.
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

   
  Hypothesis LR_FRAME : LR_FRAME_lawS librep.                                      
  Hypothesis LR_VM : LR_VM_lawS librep.                                            
  Hypothesis LR_KINDS : LR_KINDS_lawS gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.    
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawS hp.                                          
  Hypothesis TW : F_printf_iface.towrite_stmt.                                                       
  Hypothesis note_siteGS : note_siteGS.note_siteGS_stmt.                                             
  Hypothesis hget0_siteS : hget0_siteS.hget0_siteS_stmt.                           
  Hypothesis Z53S : zstepS 53%N = ArmsGzqS.op_gz_offset raw_malloc raw_free ps_so set_so_ps.    
  Hypothesis BK53S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 53%N.
  Hypothesis BKK53S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 53%N.
  

  Hypothesis LR_TSYS : LawTsysS.LR_TSYS_lawS librep.
  Hypothesis LR_ZTINV : LR_ZTINV_lawS librep.

  Theorem offset_S_core : arm_stmtSx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 53%N.
  Proof.
    unfold arm_stmtSx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MC] DI ROOM NB0 LSV SV LOC -> -> FRM FSZ GR _.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    unfold ARM_STACK_S, S_TR_FRAME, S_DS_FRAME in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in RM2, RM3.
     
    cbn [dtD_step zlib_targetSP zlib_targetS zlib_targetS_e]. unfold z_stepS.
    change ((53 =? 27)%N) with false. change ((28 <=? 53)%N) with true. cbv iota.
    apply PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    first [ rewrite (proj2 (Z.ltb_ge _ _) (proj1 (FSZ ltac:(lia)))) | rewrite (proj2 (Z.ltb_ge _ _) (FSZ ltac:(lia))) ].
    rewrite Z53S. unfold ArmsGzqS.op_gz_offset, ArmsGzqS.gzq_handle.
    rewrite <- S53_ENTRY_arm. unfold wz in *.
    assert (ND : (S_VNOTE_DEPTH <=? 65536) = true) by (vm_compute; reflexivity). apply Z.leb_le in ND.
    assert (SPD16 : (ac_sp F - 336) mod 16 = 0) by (rewrite Zminus_mod, A16; reflexivity).
     
    apply PA_fr_lib.implM_prefix'. apply s53_s0. apply evt_done.
    apply ZcLift.implMD_assoc_l.
    eapply implMD_bind.
    { eapply (hget0_siteS gz_defrep gz_infrep gz_rhinv gz_whinv librep hp LR_FRAME LR_VM LR_KINDS LR_HP_NZ F d st m c K_GZ);
        first [ exact AOK| exact MC| (cbn; tauto)
              | (match goal with |- ?G => idtac "S53_HG_LEFT" G end; fail 1) ]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (y13 & y14 & y15 & y16 & m2 & -> & -> & ED & MC2 & A0R & FOUND & MU2 & WM2 & PR2).
    cbn [snd] in ED, MC2. cbn [fst] in A0R, FOUND. subst d2.
    rewrite (ret_pc_even S53_RET_HGET) by (unfold S53_RET_HGET; cbn; lia).
    unfold wz in *.
    assert (PCB : d_pc d <= hget0_siteS.hget0_pcS d <= d_fe d).
    { unfold hget0_siteS.hget0_pcS. destruct (Z.ltb_spec (d_pc d) (d_fe d)); lia. }
    set (d2 := sd_pc d (hget0_siteS.hget0_pcS d)) in *.
    set (c2 := set_pc c (hget0_siteS.hget0_pcS d)) in *.
    assert (DH2 : d_h d2 = d_h d) by (unfold d2; destruct d; reflexivity).
    assert (OB2 : d_out_bytes d2 = d_out_bytes d) by (unfold d2; destruct d; reflexivity).
    assert (PC2 : d_pc d2 <= d_fe d2) by (unfold d2; destruct d; cbn in *; lia).
    assert (SV2 : rw_cells psegsS m2 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
    { eapply (rw_cells_transport psegsS); [exact SV| exact MU2| exact WM2|].
      eapply (PA_fr_lib.wbelow_disjoint _ (ac_sp F + S_V_OFF + 16) (ac_sp F + S_V_OFF + 24));
        [unfold PA_fr_lib.wbelow; repeat constructor; cbn; lia| rewrite cells_size_map_C8G, LSV; unfold S_DS_SAVES_OFF, S_V_OFF; lia]. }
    assert (LOC2 : rw_cells psegsS m2 (ac_sp F - 336) [CB 232 loc]).
    { eapply (rw_cells_transport psegsS); [exact LOC| exact MU2| exact WM2|].
      eapply (PA_fr_lib.wbelow_disjoint _ (ac_sp F + S_V_OFF + 16) (ac_sp F + S_V_OFF + 24));
        [unfold PA_fr_lib.wbelow; repeat constructor; cbn; lia| cbn; unfold S_V_OFF; lia]. }
    assert (PRA2 : presS F (winArmS F) m m2) by (eapply presS_monoG; [exact PR2| intros q X; left; exact X]).
    assert (MF2 : mf 0 d d2) by (apply mf_sd_pcG; exact PCB).
    destruct w as [[slot e]|].
    -  
      destruct FOUND as (SL & EE & HK & HPN & HPA & P0).
      destruct (proj1 (MemInvSc_NL librep hp F d2 st m2 c2) MC2) as (LA2 & LBL2 & NL2 & LR2).
      pose proof NL2 as (V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & CB2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32
                         & ERR2 & UP2 & UR2 & SYS2 & SB2 & MEMI2 & ST2 & AUX2 & GZ2).
      pose proof WF2 as WF20. destruct WF20 as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ WHL2 _ _ _ _ _].
      destruct (LR_KINDS m2 d2 (pws c2) LA2 LBL2 LR2) as (KE & KG & _).
      assert (EN : nthN slot (d_h d2) h_empty = e) by (rewrite DH2; symmetry; exact EE).
      assert (EIN : In e (d_h d2)).
      { rewrite <- EN. rewrite nthN_nth. apply nth_In. rewrite WHL2. lia. }
      pose proof (KE e EIN) as (_ & _ & _ & _ & _ & _ & KGZ & _).
      destruct (proj1 KGZ HK) as (g & HPG).
      pose proof (KG slot g SL ltac:(rewrite EN; exact HPG)) as (HREP & _ & _).
      change (pws c2) with (pws c) in HREP.
      set (pv := nthN slot (pws c) 0) in *.
      change (hget0_siteS.hget0_a0S c (Some (slot, e))) with pv in *.
      pose proof (GzqRepCellsP.gzrep_gzoffset_cells psegsS gz_defrep gz_infrep m2 _ pv g HREP P0) as GO.
      destruct (GzqLocalsP.gzrep_gzerror_cells psegsS gz_defrep gz_infrep m2 _ pv g HREP P0) as (ma & GE).
       
      cbv iota. rewrite HPG. rewrite bindD_retD. cbv iota zeta.
      destruct (GzqS.gz_valid g) eqn:GV.
      +  
        unfold ZHooksS.zliftS.
        apply ZcLift.implMD_assoc_l.
        apply PA_fr_lib.implMD_getD.
        cbn [ZHooksS.gh_lseek ZHooksS.hooksS].
        unfold ZIface.sbind, ZHooksS.sys_step, ZIface.sret.
        cbn [ZHooksS.gs0 ZHooksS.gs_sys ZHooksS.gs_errno].
        destruct (SysState.sys_lseek (DslZlibS.zt_sys (d_t d2)) (DslZlibS.zt_errno (d_t d2)) (GzStateS.gz_fd g) 0 1)
          as [[o x1'] s1'] eqn:LS.
        cbn [Prog.mbind fst snd ZHooksS.gs_with ZHooksS.gs_log ZHooksS.gs_sys ZHooksS.gs_errno ZHooksS.gs_tick ZHooksS.gs0
             rev ZHooksD.replayD].
        apply ZcLift.implMD_assoc_l. rewrite bindD_retD.
        apply ZcLift.implMD_assoc_l. apply PA_fr_lib.implMD_modify_bind.
        rewrite bindD_retD. cbv beta.
        set (d3 := sd_alloc_n (sd_t d2 (DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d2) s1') x1')) (d_alloc_n d2)).
        set (v := GzqS.gzoffset_m g o).
         
        set (ERRM := bv_unsigned (Z_to_bv 64 (DslZlibS.zt_errno (d_t d2)))).
        destruct (SysState.sys_lseek (DslZlibS.zt_sys (d_t d2)) ERRM (GzStateS.gz_fd g) 0 1) as [[om xm] sm] eqn:LSM.
        pose proof (sys_lseek_errno (DslZlibS.zt_sys (d_t d2)) (DslZlibS.zt_errno (d_t d2)) ERRM (GzStateS.gz_fd g) 0 1)
          as (EO & ES & EX).
        rewrite LS, LSM in EO, ES, EX. cbn [fst snd] in EO, ES, EX. subst om sm.
        assert (EXW : Z_to_bv 64 xm = Z_to_bv 64 x1').
        { destruct EX as [[X1 X2]|X]; [| rewrite X; reflexivity].
          rewrite X1, X2. unfold ERRM. rewrite Z_to_bv_bv_unsigned. reflexivity. }
        pose proof (sys_lseek_range (DslZlibS.zt_sys (d_t d2)) (DslZlibS.zt_errno (d_t d2)) (GzStateS.gz_fd g) 0 1) as OR.
        rewrite LS in OR. cbn [fst snd] in OR.
         
        assert (PVR : pv + 248 <= ATOP /\ (pv + 248 <= AddrPS.img_lo \/ AddrPS.img_hi <= pv)).
        { destruct HREP as (pa & ma' & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                            (k & Hk & HA & Hn) & _).
          pose proof (LibBlkMap.bmap_In _ _ _ _ Hk) as KIN.
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2
                        ltac:(apply in_or_app; right; apply in_or_app; right; exact KIN)) as (_ & _ & _ & R4 & R5).
          lia. }
        assert (EA : errno_addr (Z_to_bv 64 RATP) = RERRNO).
        { first [unfold errno_addr| idtac]. rewrite (unsigned_lit RATP) by (unfold RATP; lia). unfold RATP, RERRNO.
          reflexivity. }
        assert (VALID : GzqLeaf.gz_mode_ok (GzStateS.gz_mode g) = true) by exact GV.
         
        apply PA_fr_lib.implM_prefix'.
        eapply (s53_s1 _ pv m2 FR fc); [exact A0R| intros PZ; exfalso; lia|]. intros _.
         
        assert (SPDR : bv_unsigned (Z_to_bv 64 (ac_sp F - 336)) = ac_sp F - 336) by (apply unsigned_lit; lia).
        assert (TPR : bv_unsigned (Z_to_bv 64 RATP) = RATP) by (apply unsigned_lit; unfold RATP; lia).
        destruct (stk_split psegsS m2 (ac_lo F) (ac_sp F - 336) (ac_sp F) ST2 ltac:(lia)) as [STL2 STH2].
        unfold S_GQ_OFF.
        eapply (InspectPlain.offset _ pv (GzStateS.gz_mode g) (GzStateS.gz_fd g) (GzStateS.gz_avail_in g) m2 FR fc
                  (DslZlibS.zt_sys (d_t d2)) (Z_to_bv 64 (DslZlibS.zt_errno (d_t d2))) (ac_lo F)).
        { exact MEMI2. }
        { right; exact GO. }
        { exact SYS2. }
        { rewrite EA. exact ERR2. }
        { rewrite SPDR. exact STL2. }
        { rewrite SPDR. unfold GzqLeaf.GZOFF_DEPTH. lia. }
        { rewrite TPR. unfold RATP. lia. }
        { rewrite EA, SPDR. unfold GzqLeaf.GZOFF_DEPTH, RERRNO. lia. }
        { rewrite SPDR. unfold GzqLeaf.GZOFF_DEPTH, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END. lia. }
        { rewrite EA. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO. lia. }
        { right. rewrite EA, SPDR. unfold GzqLeaf.GZOFF_DEPTH, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO. lia. }
        {  
          intros m' y11 y12 NC. exfalso. unfold GzqLeaf.gzoffset_calls in NC.
          rewrite VALID, (proj2 (Z.eqb_neq pv 0)) in NC by lia. discriminate. }
        intros m3 y5 y6 y7 y11 y12 y13' y14' y15' y16' y17 y28 y29 y30 y31 CALLS.
        change (bv_unsigned (Z_to_bv 64 (DslZlibS.zt_errno (d_t d2)))) with ERRM.
        rewrite LSM. cbv beta iota.
        intros MU3 WM3 MI3 STK3 SYS3 ERR3.
        rewrite EA, SPDR in *.
         
        assert (EV : GzqLeaf.gzoffset_val pv (GzStateS.gz_mode g) (GzStateS.gz_avail_in g) o = v).
        { unfold GzqLeaf.gzoffset_val, v, GzqS.gzoffset_m. rewrite (proj2 (Z.eqb_neq pv 0)) by lia.
          change (GzqLeaf.gz_mode_ok (GzStateS.gz_mode g)) with (GzqS.gz_valid g). rewrite GV. reflexivity. }
        rewrite EV.
        destruct GO as (GO1 & GO2 & GO3 & GO4 & GO5 & GO6 & GO7).
        assert (VR : -2^63 <= v < 2^63).
        { unfold v, GzqS.gzoffset_m. rewrite GV. cbn [negb].
          destruct (Z.eqb_spec o (-1)); [lia|]. destruct (GzStateS.gz_mode g =? GzStateS.GZ_READ); lia. }
        rewrite (ret_pc_even S53_RET_OFF) by (unfold S53_RET_OFF; cbn; lia).
         
        unfold GzqLeaf.GZOFF_DEPTH in MU3.
        assert (OUTH : forall a, a < ATOP -> (a < AddrPS.img_lo \/ AddrPS.img_hi <= a) ->
                  outside [(ac_sp F - 336 - 32, ac_sp F - 336);
                           (TrampSysStmt.PLAN_TAB AddrPS.d_fabsent, TrampSysStmt.SYS_END AddrPS.d_fabsent);
                           (RERRNO, RERRNO + 4)] a).
        { intros a H1 H2. cbn [outside]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO.
          split; [lia| split; [lia| split; [lia| exact I]]]. }
        assert (STH3 : stk psegsS m3 (ac_sp F - 336) (ac_sp F)).
        { eapply (stk_transport_disjoint psegsS); [exact STH2| exact MU3| exact WM3|].
          cbn [disjoint_from]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO.
          split; [lia| split; [lia| split; [lia| exact I]]]. }
        assert (ST3 : stk psegsS m3 (ac_lo F) (ac_sp F)) by exact (stk_merge psegsS m3 (ac_lo F) (ac_sp F - 336) (ac_sp F) STK3 STH3 ltac:(lia)).
        assert (V3 : VAT psegsS m3 (ac_sp F + S_V_OFF) c2).
        { unfold VAT in *. eapply (rw_cells_transport psegsS); [exact V2| exact MU3| exact WM3|].
          cbn [disjoint_from]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, S_V_OFF.
          split; [lia| split; [lia| split; [lia| exact I]]]. }
        assert (LR3 : librep m3 d3 (pws c2) LA2 LBL2).
        { apply (LR_TSYS m2 m3 d2 d3 (pws c2) LA2 LBL2 s1' x1' LR2); try reflexivity; try (pose proof (sys_lseek_erange (DslZlibS.zt_sys (d_t d2)) (DslZlibS.zt_errno (d_t d2)) (GzStateS.gz_fd g) 0 1 ltac:(destruct (LR_ZTINV _ _ _ _ _ LR2) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EZ); exact EZ)) as XR; rewrite LS in XR; exact XR).
          intros a Ha. apply MU3.
          assert (AR : 0 <= a < ATOP /\ (a < AddrPS.img_lo \/ AddrPS.img_hi <= a) \/ (PDSL_STATICS <= a < PDSL_STATICS + 88)).
          { destruct Ha as [(b & Hb & Hr)|[(b & Hb & Hr)|Hs]]; [left| left| right; exact Hs].
            - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2
                            ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (R1 & _ & _ & R4 & R5). lia.
            - apply PA_fr_lib.In_lib_arena in Hb.
              pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2
                            ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (R1 & _ & _ & R4 & R5). lia. }
          rewrite wa_unsigned by (unfold PDSL_STATICS in AR; lia).
          destruct AR as [[A1 A2]|A3]; [apply OUTH; lia|].
          cbn [outside]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, PDSL_STATICS in *.
          split; [lia| split; [lia| split; [lia| exact I]]]. }
        assert (MC3 : MemInvSc librep hp F d3 st m3 c2).
        { eapply (minvc_sysS.minvc_sysS librep hp F d2 d3 st m2 m3 [(ac_sp F - 336 - 32, ac_sp F - 336)] c2 c2 LA2 LBL2 s1' x1'
                    AOK NL2); try reflexivity.
          - unfold minvc_sysS.sys_winS. exact MU3.
          - exact WM3.
          - unfold PA_fr_lib.wbelow. repeat constructor; cbn [fst snd]; unfold S_V_OFF; lia.
          - exact MI3.
          - exact ST3.
          - exact SYS3.
          - rewrite <- EXW. exact ERR3.
          - exact V3.
          - exact (vm_rel_tsys hp _ _ d2 c2 _ REL2).
          - exact (vm_wf_tsys d2 _ WF2).
          - exact LR3. }
         
        destruct (GzqLocalsP.locals_split112 psegsS m2 (ac_sp F - 336) loc LOC2) as (l1 & w & l2 & LS2).
        assert (LS3 : rw_cells psegsS m3 (ac_sp F - 336) [CB 112 l1; C4 w; CB 116 l2]).
        { eapply (rw_cells_transport psegsS); [exact LS2| exact MU3| exact WM3|].
          cbn [disjoint_from]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO.
          split; [lia| split; [lia| split; [lia| exact I]]]. }
        pose proof (GzqLocalsP.locals_e_cell psegsS m3 (ac_sp F - 336) l1 w l2 LS3) as EC3.
        eapply (s53_s2 _ (Z_to_bv 64 v) (ac_sp F - 336) w m3 FR fc); [exact EC3| exact MI3|].
        intros m4 CQ4 MU4 WM4 MI4.
         
        assert (TRH : forall A cs, rw_cells psegsS m2 A cs -> A + Z.of_nat (cells_size cs) <= ATOP ->
                        (A + Z.of_nat (cells_size cs) <= AddrPS.img_lo \/ AddrPS.img_hi <= A) -> rw_cells psegsS m4 A cs).
        { intros A cs RC HA1 HA2.
          eapply (rw_cells_transport psegsS); [| exact MU4| exact WM4|].
          - eapply (rw_cells_transport psegsS); [exact RC| exact MU3| exact WM3|].
            cbn [disjoint_from]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO.
            split; [lia| split; [lia| split; [lia| exact I]]].
          - cbn [disjoint_from]. split; [lia| exact I]. }
        destruct GE as (GE1 & GE2 & GE3 & GE4 & GE5 & GE6 & GE7 & GE8).
        unfold S_GQ_ERR.
        eapply (InspectPlain.error _ pv (ac_sp F - 336 + 112) (GzStateS.gz_mode g) (GzStateS.gz_err g) ma m4 FR fc).
        { exact MI4. }
        { right. split; [exact GE1|]. split; [exact GE2|]. split; [exact GE3|]. split; [exact GE4|]. split; [exact GE5|].
          split; [apply TRH; [exact GE6| cbn; lia| cbn; lia]|].
          split; [apply TRH; [exact GE7| cbn; lia| cbn; lia]|].
          apply TRH; [exact GE8| cbn; lia| cbn; lia]. }
        { right. split; [lia|]. split; [lia|]. split; [exists (Z_to_bv 64 0); exact CQ4|]. right. lia. }
        { intros y11'' y12'' y13'' NS. exfalso. unfold GzqLeaf.gzerror_stores in NS.
          rewrite VALID, (proj2 (Z.eqb_neq pv 0)), (proj2 (Z.eqb_neq (ac_sp F - 336 + 112) 0)) in NS by lia. discriminate. }
        intros m5 y11'' y12'' y13'' STO CQ5 MU5 WM5 MI5.
        rewrite (ret_pc_even S53_RET_ERR) by (unfold S53_RET_ERR; cbn; lia).
         
        assert (ER : - 2 ^ 31 <= GzStateS.gz_err g < 2 ^ 31) by (unfold GzStateS.gz_s32 in GE4; lia).
        eapply (s53_s3 _ (Z_to_bv 64 v) _ (ac_sp F - 336) (GzStateS.gz_err g) m5 FR fc); [exact ER| exact CQ5|].
        apply evt_done.
         
        assert (MU45 : munch [(ac_sp F - 336 + 112, ac_sp F - 336 + 116)] m3 m5).
        { intros x Hx. rewrite (MU5 x).
          - apply MU4. exact Hx.
          - cbn [outside] in *. replace (ac_sp F - 336 + 112 + 4) with (ac_sp F - 336 + 116) by lia. exact Hx. }
        assert (WM45 : wmono psegsS m3 m5) by exact (wmono_trans psegsS m3 m4 m5 WM4 WM5).
        assert (ST5 : stk psegsS m5 (ac_lo F) (ac_sp F)).
        { apply (stk_store4 m3 m5 (ac_lo F) (ac_sp F) (ac_sp F - 336 + 112) (Z_to_bv 64 (GzStateS.gz_err g)) ST3); [| exact WM45| exact CQ5| lia].
          replace (ac_sp F - 336 + 112 + 4) with (ac_sp F - 336 + 116) by lia. exact MU45. }
        assert (V5 : VAT psegsS m5 (ac_sp F + S_V_OFF) c2).
        { unfold VAT in *. eapply (rw_cells_transport psegsS); [exact V3| exact MU45| exact WM45|].
          cbn [disjoint_from]. unfold S_V_OFF. split; [lia| exact I]. }
        assert (MC5 : MemInvSc librep hp F d3 st m5 c2).
        { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d3 d3 st m3 m5 _ c2 c2);
            first [ exact AOK| exact MC3| exact MU45| exact WM45| exact MI5| exact ST5| exact V5
                  | (unfold PA_fr_lib.wbelow; repeat constructor; cbn [fst snd]; unfold S_V_OFF; lia)
                  | exact (vm_rel_tsys hp _ _ d2 c2 _ REL2) | exact (vm_wf_tsys d2 _ WF2) | reflexivity | apply Z.le_refl ]. }
         
        assert (ERRN : GzqS.gz_errnum g = GzStateS.gz_err g) by (unfold GzqS.gz_errnum; rewrite GV; reflexivity).
        rewrite ERRN.
        change (s"gz_offset rc=" ++ sdecZ v ++ s" err=" ++ sdecZ (GzStateS.gz_err g) ++ nl)
          with (offset_lineS v (GzStateS.gz_err g)).
        assert (OB3 : d_out_bytes d3 = d_out_bytes d) by (unfold d3, d2; destruct d; reflexivity).
        assert (PC3 : d_pc d3 <= d_fe d3) by (unfold d3, d2; destruct d; cbn in *; lia).
        assert (ASTAT : Pf_iface.args_static
                          ([Z_to_bv 64 v; Z_to_bv 64 (GzStateS.gz_err g); y14'; y15'; y16'; y17] ++ [])
                          [PA_li v; PA_i (GzStateS.gz_err g)]).
        { cbn [Pf_iface.args_static Pf_iface.arg_static app].
          split; [split; [exact VR| rewrite Z_to_bv_unsigned; reflexivity]|].
          split; [| exact I]. split; [exact ER|].
          rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2 ^ 64). apply mod64_mod32G. }
        eapply implMD_bind.
        { eapply (note_siteGS librep hp LR_FRAME LR_VM TW F (ac_sp F - 336) d3 st m5 c2 FMT_gz_offsetS
                    (offset_lineS v (GzStateS.gz_err g)) [PA_li v; PA_i (GzStateS.gz_err g)] S_FMT_GZ_OFFSET [] []);
            first [ exact AOK| exact MC5| exact FRM| exact SPD16| (apply rw_cells_nilG; lia)
                  | (apply line_gz_offsetS; [exact VR| exact ER])
                  | apply offset_lineS_len | apply offset_lineS_bytes
                  | exact ASTAT
                  | (match goal with |- Pf_iface.fmt_static _ _ = true => vm_compute; reflexivity end)
                  | (match goal with |- fp_calls _ _ _ = [] => vm_compute; reflexivity end)
                  | (change (u64s []) with (cells_bytes []); apply rw_cells_bytes_at; apply rw_cells_nilG; lia)
                  | (unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia) | (unfold S_DS_FRAME; lia)
                  | (match goal with |- context [zlength ?l] => change (zlength l) with 0 end; unfold S_V_OFF; lia)
                  | (rewrite OB3; lia)
                  | lia
                  | (match goal with |- ?G => idtac "S53_NOTE_LEFT" G end; fail 1) ]. }
        cbv beta. intros [] d6 st6 ms6 PO6.
        destruct PO6 as (o0 & o1 & o2 & q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR6 & fc6 & m6 & -> & FRM6 & Ed6
                         & MC6 & FC6 & PR6 & MU6 & WM6).
        cbn [snd] in Ed6, MC6. subst d6.
        apply implMD_ret.
        rewrite (ret_pc_even S53_RET_NOTE) by (unfold S53_RET_NOTE; cbn; lia).
        apply s53_s4.
        eapply (s52_s3 _ v); [exact VR|]. apply evt_done.
        pose proof (offset_lineS_len v (GzStateS.gz_err g)) as LL.
         
        assert (SV5 : rw_cells psegsS m5 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
        { eapply (rw_cells_transport psegsS); [| exact MU45| exact WM45|].
          - eapply (rw_cells_transport psegsS); [exact SV2| exact MU3| exact WM3|].
            cbn [disjoint_from]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, S_DS_SAVES_OFF.
            split; [lia| split; [lia| split; [lia| exact I]]].
          - cbn [disjoint_from]. unfold S_DS_SAVES_OFF. split; [lia| exact I]. }
        assert (LOC5 : exists loc', rw_cells psegsS m5 (ac_sp F - 336) [CB 232 loc']).
        { pose proof (GzqRepCellsP.rw_cells_slice psegsS m3 _ _ 0 1 LS3) as P1. cbn in P1. rewrite Z.add_0_r in P1.
          pose proof (GzqRepCellsP.rw_cells_slice psegsS m3 _ _ 2 1 LS3) as P3. cbn in P3.
          assert (P1' : rw_cells psegsS m5 (ac_sp F - 336) [CB 112 l1]).
          { eapply (rw_cells_transport psegsS); [exact P1| exact MU45| exact WM45|]. cbn [disjoint_from]. split; [cbn; lia| exact I]. }
          assert (P3' : rw_cells psegsS m5 (ac_sp F - 336 + 116) [CB 116 l2]).
          { eapply (rw_cells_transport psegsS); [exact P3| exact MU45| exact WM45|]. cbn [disjoint_from]. split; [lia| exact I]. }
          assert (J : rw_cells psegsS m5 (ac_sp F - 336) [CB 112 l1; C4 (Z_to_bv 64 (GzStateS.gz_err g)); CB 116 l2]).
          { apply (GzqLocalsP.rw_cells_app2 psegsS m5 _ [CB 112 l1] [C4 (Z_to_bv 64 (GzStateS.gz_err g)); CB 116 l2]); [exact P1'|].
            replace (ac_sp F - 336 + Z.of_nat (cells_size [CB 112 l1])) with (ac_sp F - 336 + 112) by reflexivity.
            apply (GzqLocalsP.rw_cells_app2 psegsS m5 _ [C4 (Z_to_bv 64 (GzStateS.gz_err g))] [CB 116 l2]); [exact CQ5|].
            replace (ac_sp F - 336 + 112 + Z.of_nat (cells_size [C4 (Z_to_bv 64 (GzStateS.gz_err g))])) with (ac_sp F - 336 + 116)
              by (cbn; lia).
            exact P3'. }
          exact (GzqLocalsP.locals_merge112 psegsS m5 _ _ _ _ J). }
        destruct LOC5 as (loc5 & LOC5).
        assert (SV6 : rw_cells psegsS m6 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
        { eapply (rw_cells_presSG F (winVS F)); [exact SV5| exact PR6| unfold S_DS_SAVES_OFF, S_DS_FRAME; lia|].
          intros q Hq X. rewrite cells_size_map_C8G, LSV in Hq. unfold winVS, S_V_OFF, S_DS_SAVES_OFF in *. lia. }
        assert (LOC6 : rw_cells psegsS m6 (ac_sp F - 336) [CB 232 loc5]).
        { eapply (rw_cells_presSG F (winVS F)); [exact LOC5| exact PR6| unfold S_DS_FRAME; lia|].
          intros q Hq X. cbn in Hq. unfold winVS, S_V_OFF in *. lia. }
         
        assert (PR23 : presS F (winArmS F) m2 m3).
        { apply (presS_of_munch_out F _ _ m2 m3 MU3 WM3). intros a Ha HC.
          unfold pclientS in HC. destruct HC as [[H1 H2]|[(b & Hb & Hr)|[H1 H2]]].
          - cbn [outside]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, S_DS_FRAME in *.
            split; [lia| split; [lia| split; [lia| exact I]]].
          - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 (in_or_app _ _ _ (or_introl Hb))) as (R1 & _ & _ & R4 & R5).
            apply OUTH; lia.
          - cbn [outside]. unfold PRELRO_LO, GLOBALS_TOP in H1.
            split; [unfold S_DS_FRAME; lia|]. split.
            + intros X. apply H2. unfold plib_wS. left.
              unfold PLIB_W_LO, PLIB_W_HI, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in *. lia.
            + split; [| exact I]. intros X. apply H2. unfold plib_wS. right; left. unfold ralloc_static. right; left. exact X. }
        assert (PR35 : presS F (winArmS F) m3 m5).
        { apply (presS_of_munch_out F _ _ m3 m5 MU45 WM45). intros a Ha HC.
          unfold pclientS in HC. destruct HC as [[H1 H2]|[(b & Hb & Hr)|[H1 H2]]].
          - cbn [outside]. split; [| exact I]. intros X. apply H2. right. unfold winDS, S_DS_SAVES_OFF, S_DS_FRAME. lia.
          - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 (in_or_app _ _ _ (or_introl Hb))) as (R1 & _ & _ & R4 & R5).
            cbn [outside]. split; [lia| exact I].
          - cbn [outside]. unfold PRELRO_LO, GLOBALS_TOP in H1. split; [lia| exact I]. }
        assert (PRA6 : presS F (winArmS F) m m6).
        { eapply PA_fr_lib.presS_trans; [exact PRA2|]. eapply PA_fr_lib.presS_trans; [exact PR23|].
          eapply PA_fr_lib.presS_trans; [exact PR35|]. eapply presS_monoG; [exact PR6| intros q X; left; exact X]. }
        assert (MF3 : mf 0 d d3).
        { change 0 with (0 + 0). eapply mf_trans; [exact MF2| apply mf_tsys; exact PC2| lia| lia]. }
        assert (MF6 : mf (0 + 1) d (note_siteGS.vnote_d_S true (offset_lineS v (GzStateS.gz_err g)) d3)).
        { eapply mf_trans; [exact MF3| apply PA_model.vnote_d_mf; [lia| exact PC3]| lia| lia]. }
        unfold arm_postS.
        do 31 eexists. split; [reflexivity|].
        split; [exact FRM6|]. split; [destruct (v <? 0); unfold DSL_LIBERR, DSL_OK; lia|].
        split; [eexists; exact MC6|].
        split; [exact SV6|]. split; [exact LOC6|]. split; [exact PRA6|].
        eapply mf_arm_frame; [exact MF6| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia].
      +  
        rewrite bindD_retD. cbv beta.
        assert (ERRN : GzqS.gz_errnum g = 0) by (unfold GzqS.gz_errnum; rewrite GV; reflexivity).
        rewrite ERRN.
        change (s"gz_offset rc=" ++ sdecZ (-1) ++ s" err=" ++ sdecZ 0 ++ nl) with (offset_lineS (-1) 0).
        assert (NVALID : GzqLeaf.gz_mode_ok (GzStateS.gz_mode g) = false) by exact GV.
        assert (EA : errno_addr (Z_to_bv 64 RATP) = RERRNO).
        { first [unfold errno_addr| idtac]. rewrite (unsigned_lit RATP) by (unfold RATP; lia). unfold RATP, RERRNO.
          reflexivity. }
        assert (PVR : pv + 248 <= ATOP /\ (pv + 248 <= AddrPS.img_lo \/ AddrPS.img_hi <= pv)).
        { destruct HREP as (pa & ma' & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                            (k & Hk & HA & Hn) & _).
          pose proof (LibBlkMap.bmap_In _ _ _ _ Hk) as KIN.
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2
                        ltac:(apply in_or_app; right; apply in_or_app; right; exact KIN)) as (_ & _ & _ & R4 & R5).
          lia. }
        apply PA_fr_lib.implM_prefix'.
        eapply (s53_s1 _ pv m2 FR fc); [exact A0R| intros PZ; exfalso; lia|]. intros _.
        assert (SPDR : bv_unsigned (Z_to_bv 64 (ac_sp F - 336)) = ac_sp F - 336) by (apply unsigned_lit; lia).
        assert (TPR : bv_unsigned (Z_to_bv 64 RATP) = RATP) by (apply unsigned_lit; unfold RATP; lia).
        destruct (stk_split psegsS m2 (ac_lo F) (ac_sp F - 336) (ac_sp F) ST2 ltac:(lia)) as [STL2 STH2].
        unfold S_GQ_OFF.
        eapply (InspectPlain.offset _ pv (GzStateS.gz_mode g) (GzStateS.gz_fd g) (GzStateS.gz_avail_in g) m2 FR fc
                  (DslZlibS.zt_sys (d_t d2)) (Z_to_bv 64 (DslZlibS.zt_errno (d_t d2))) (ac_lo F)).
        { exact MEMI2. }
        { right; exact GO. }
        { exact SYS2. }
        { rewrite EA. exact ERR2. }
        { rewrite SPDR. exact STL2. }
        { rewrite SPDR. unfold GzqLeaf.GZOFF_DEPTH. lia. }
        { rewrite TPR. unfold RATP. lia. }
        { rewrite EA, SPDR. unfold GzqLeaf.GZOFF_DEPTH, RERRNO. lia. }
        { rewrite SPDR. unfold GzqLeaf.GZOFF_DEPTH, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END. lia. }
        { rewrite EA. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO. lia. }
        { right. rewrite EA, SPDR. unfold GzqLeaf.GZOFF_DEPTH, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO. lia. }
        2:{  
          intros m' y5 y6 y7 y11 y12 y13' y14' y15' y16' y17 y28 y29 y30 y31 CALLS. exfalso.
          unfold GzqLeaf.gzoffset_calls in CALLS. rewrite NVALID in CALLS. destruct (negb (pv =? 0)); discriminate. }
        intros m3 y11 y12 NC MU3 WM3 MI3 STK3.
        rewrite SPDR in *.
        rewrite (ret_pc_even S53_RET_OFF) by (unfold S53_RET_OFF; cbn; lia).
         
        assert (STH3 : stk psegsS m3 (ac_sp F - 336) (ac_sp F)).
        { eapply (stk_transport_disjoint psegsS); [exact STH2| exact MU3| exact WM3|]. cbn [disjoint_from]. split; [lia| exact I]. }
        assert (ST3 : stk psegsS m3 (ac_lo F) (ac_sp F)) by exact (stk_merge psegsS m3 (ac_lo F) (ac_sp F - 336) (ac_sp F) STK3 STH3 ltac:(lia)).
        assert (V3 : VAT psegsS m3 (ac_sp F + S_V_OFF) c2).
        { unfold VAT in *. eapply (rw_cells_transport psegsS); [exact V2| exact MU3| exact WM3|].
          cbn [disjoint_from]. unfold S_V_OFF. split; [lia| exact I]. }
        assert (MC3 : MemInvSc librep hp F d2 st m3 c2).
        { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d2 d2 st m2 m3 _ c2 c2);
            first [ exact AOK| exact MC2| exact MU3| exact WM3| exact MI3| exact ST3| exact V3| exact REL2| exact WF2
                  | (unfold PA_fr_lib.wbelow; repeat constructor; cbn [fst snd]; unfold S_V_OFF; lia)
                  | reflexivity | apply Z.le_refl ]. }
         
        destruct (GzqLocalsP.locals_split112 psegsS m2 (ac_sp F - 336) loc LOC2) as (l1 & w & l2 & LS2).
        assert (LS3 : rw_cells psegsS m3 (ac_sp F - 336) [CB 112 l1; C4 w; CB 116 l2]).
        { eapply (rw_cells_transport psegsS); [exact LS2| exact MU3| exact WM3|]. cbn [disjoint_from]. split; [lia| exact I]. }
        pose proof (GzqLocalsP.locals_e_cell psegsS m3 (ac_sp F - 336) l1 w l2 LS3) as EC3.
        eapply (s53_s2 _ (Z_to_bv 64 (-1)) (ac_sp F - 336) w m3 FR fc); [exact EC3| exact MI3|].
        intros m4 CQ4 MU4 WM4 MI4.
        destruct GE as (GE1 & GE2 & GE3 & GE4 & GE5 & GE6 & GE7 & GE8).
        assert (TRH : forall A cs, rw_cells psegsS m2 A cs -> A + Z.of_nat (cells_size cs) <= ATOP -> rw_cells psegsS m4 A cs).
        { intros A cs RC HA1.
          eapply (rw_cells_transport psegsS); [| exact MU4| exact WM4|].
          - eapply (rw_cells_transport psegsS); [exact RC| exact MU3| exact WM3|]. cbn [disjoint_from]. split; [lia| exact I].
          - cbn [disjoint_from]. split; [lia| exact I]. }
        unfold S_GQ_ERR.
        eapply (InspectPlain.error _ pv (ac_sp F - 336 + 112) (GzStateS.gz_mode g) (GzStateS.gz_err g) ma m4 FR fc).
        { exact MI4. }
        { right. split; [exact GE1|]. split; [exact GE2|]. split; [exact GE3|]. split; [exact GE4|]. split; [exact GE5|].
          split; [apply TRH; [exact GE6| cbn; lia]|].
          split; [apply TRH; [exact GE7| cbn; lia]|].
          apply TRH; [exact GE8| cbn; lia]. }
        { right. split; [lia|]. split; [lia|]. split; [exists (Z_to_bv 64 0); exact CQ4|]. right. lia. }
        2:{ intros m' y11'' y12'' y13'' STO. exfalso. unfold GzqLeaf.gzerror_stores in STO. rewrite NVALID in STO.
            destruct (negb (pv =? 0)); discriminate. }
        intros y11'' y12'' y13'' NS.
        rewrite (ret_pc_even S53_RET_ERR) by (unfold S53_RET_ERR; cbn; lia).
         
        eapply (s53_s3 _ (Z_to_bv 64 (-1)) _ (ac_sp F - 336) 0 m4 FR fc); [lia| exact CQ4|].
        apply evt_done.
        assert (ST4 : stk psegsS m4 (ac_lo F) (ac_sp F)).
        { apply (stk_store4 m3 m4 (ac_lo F) (ac_sp F) (ac_sp F - 336 + 112) (Z_to_bv 64 0) ST3); [| exact WM4| exact CQ4| lia].
          replace (ac_sp F - 336 + 112 + 4) with (ac_sp F - 336 + 116) by lia. exact MU4. }
        assert (V4 : VAT psegsS m4 (ac_sp F + S_V_OFF) c2).
        { unfold VAT in *. eapply (rw_cells_transport psegsS); [exact V3| exact MU4| exact WM4|].
          cbn [disjoint_from]. unfold S_V_OFF. split; [lia| exact I]. }
        assert (MC4 : MemInvSc librep hp F d2 st m4 c2).
        { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d2 d2 st m3 m4 _ c2 c2);
            first [ exact AOK| exact MC3| exact MU4| exact WM4| exact MI4| exact ST4| exact V4| exact REL2| exact WF2
                  | (unfold PA_fr_lib.wbelow; repeat constructor; cbn [fst snd]; unfold S_V_OFF; lia)
                  | reflexivity | apply Z.le_refl ]. }
        assert (VR : -2^63 <= -1 < 2^63) by lia.
        assert (ER : -2^31 <= 0 < 2^31) by lia.
        assert (ASTAT : Pf_iface.args_static
                          ([Z_to_bv 64 (-1); Z_to_bv 64 0; y14; y15; y16; a7] ++ [])
                          [PA_li (-1); PA_i 0]).
        { cbn [Pf_iface.args_static Pf_iface.arg_static app].
          split; [split; [exact VR| rewrite Z_to_bv_unsigned; reflexivity]|].
          split; [| exact I]. split; [exact ER|].
          rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2 ^ 64). apply mod64_mod32G. }
        eapply implMD_bind.
        { eapply (note_siteGS librep hp LR_FRAME LR_VM TW F (ac_sp F - 336) d2 st m4 c2 FMT_gz_offsetS
                    (offset_lineS (-1) 0) [PA_li (-1); PA_i 0] S_FMT_GZ_OFFSET [] []);
            first [ exact AOK| exact MC4| exact FRM| exact SPD16| (apply rw_cells_nilG; lia)
                  | (apply line_gz_offsetS; [exact VR| exact ER])
                  | apply offset_lineS_len | apply offset_lineS_bytes
                  | exact ASTAT
                  | (match goal with |- Pf_iface.fmt_static _ _ = true => vm_compute; reflexivity end)
                  | (match goal with |- fp_calls _ _ _ = [] => vm_compute; reflexivity end)
                  | (change (u64s []) with (cells_bytes []); apply rw_cells_bytes_at; apply rw_cells_nilG; lia)
                  | (unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia) | (unfold S_DS_FRAME; lia)
                  | (match goal with |- context [zlength ?l] => change (zlength l) with 0 end; unfold S_V_OFF; lia)
                  | (rewrite OB2; lia)
                  | lia
                  | (match goal with |- ?G => idtac "S53_NOTE2_LEFT" G end; fail 1) ]. }
        cbv beta. intros [] d6 st6 ms6 PO6.
        destruct PO6 as (o0 & o1 & o2 & q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR6 & fc6 & m6 & -> & FRM6 & Ed6
                         & MC6 & FC6 & PR6 & MU6 & WM6).
        cbn [snd] in Ed6, MC6. subst d6.
        apply implMD_ret.
        rewrite (ret_pc_even S53_RET_NOTE) by (unfold S53_RET_NOTE; cbn; lia).
        apply s53_s4.
        eapply (s52_s3 _ (-1)); [exact VR|]. apply evt_done.
        pose proof (offset_lineS_len (-1) 0) as LL.
        assert (SV4 : rw_cells psegsS m4 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
        { eapply (rw_cells_transport psegsS); [| exact MU4| exact WM4|].
          - eapply (rw_cells_transport psegsS); [exact SV2| exact MU3| exact WM3|]. cbn [disjoint_from].
            unfold S_DS_SAVES_OFF. split; [lia| exact I].
          - cbn [disjoint_from]. unfold S_DS_SAVES_OFF. split; [lia| exact I]. }
        assert (LOC4 : exists loc', rw_cells psegsS m4 (ac_sp F - 336) [CB 232 loc']).
        { pose proof (GzqRepCellsP.rw_cells_slice psegsS m3 _ _ 0 1 LS3) as P1. cbn in P1. rewrite Z.add_0_r in P1.
          pose proof (GzqRepCellsP.rw_cells_slice psegsS m3 _ _ 2 1 LS3) as P3. cbn in P3.
          assert (P1' : rw_cells psegsS m4 (ac_sp F - 336) [CB 112 l1]).
          { eapply (rw_cells_transport psegsS); [exact P1| exact MU4| exact WM4|]. cbn [disjoint_from]. split; [cbn; lia| exact I]. }
          assert (P3' : rw_cells psegsS m4 (ac_sp F - 336 + 116) [CB 116 l2]).
          { eapply (rw_cells_transport psegsS); [exact P3| exact MU4| exact WM4|]. cbn [disjoint_from]. split; [lia| exact I]. }
          assert (J : rw_cells psegsS m4 (ac_sp F - 336) [CB 112 l1; C4 (Z_to_bv 64 0); CB 116 l2]).
          { apply (GzqLocalsP.rw_cells_app2 psegsS m4 _ [CB 112 l1] [C4 (Z_to_bv 64 0); CB 116 l2]); [exact P1'|].
            replace (ac_sp F - 336 + Z.of_nat (cells_size [CB 112 l1])) with (ac_sp F - 336 + 112) by reflexivity.
            apply (GzqLocalsP.rw_cells_app2 psegsS m4 _ [C4 (Z_to_bv 64 0)] [CB 116 l2]); [exact CQ4|].
            replace (ac_sp F - 336 + 112 + Z.of_nat (cells_size [C4 (Z_to_bv 64 0)])) with (ac_sp F - 336 + 116) by (cbn; lia).
            exact P3'. }
          exact (GzqLocalsP.locals_merge112 psegsS m4 _ _ _ _ J). }
        destruct LOC4 as (loc4 & LOC4).
        assert (SV6 : rw_cells psegsS m6 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
        { eapply (rw_cells_presSG F (winVS F)); [exact SV4| exact PR6| unfold S_DS_SAVES_OFF, S_DS_FRAME; lia|].
          intros q Hq X. rewrite cells_size_map_C8G, LSV in Hq. unfold winVS, S_V_OFF, S_DS_SAVES_OFF in *. lia. }
        assert (LOC6 : rw_cells psegsS m6 (ac_sp F - 336) [CB 232 loc4]).
        { eapply (rw_cells_presSG F (winVS F)); [exact LOC4| exact PR6| unfold S_DS_FRAME; lia|].
          intros q Hq X. cbn in Hq. unfold winVS, S_V_OFF in *. lia. }
        assert (PR23 : presS F (winArmS F) m2 m3).
        { apply (presS_of_munch_out F _ _ m2 m3 MU3 WM3). intros a Ha HC.
          unfold pclientS in HC. destruct HC as [[H1 H2]|[(b & Hb & Hr)|[H1 H2]]].
          - cbn [outside]. unfold S_DS_FRAME in *. split; [lia| exact I].
          - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 (in_or_app _ _ _ (or_introl Hb))) as (R1 & _ & _ & R4 & R5).
            cbn [outside]. split; [lia| exact I].
          - cbn [outside]. unfold PRELRO_LO, GLOBALS_TOP in H1. split; [lia| exact I]. }
        assert (PR34 : presS F (winArmS F) m3 m4).
        { apply (presS_of_munch_out F _ _ m3 m4 MU4 WM4). intros a Ha HC.
          unfold pclientS in HC. destruct HC as [[H1 H2]|[(b & Hb & Hr)|[H1 H2]]].
          - cbn [outside]. split; [| exact I]. intros X. apply H2. right. unfold winDS, S_DS_SAVES_OFF, S_DS_FRAME. lia.
          - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 (in_or_app _ _ _ (or_introl Hb))) as (R1 & _ & _ & R4 & R5).
            cbn [outside]. split; [lia| exact I].
          - cbn [outside]. unfold PRELRO_LO, GLOBALS_TOP in H1. split; [lia| exact I]. }
        assert (PRA6 : presS F (winArmS F) m m6).
        { eapply PA_fr_lib.presS_trans; [exact PRA2|]. eapply PA_fr_lib.presS_trans; [exact PR23|].
          eapply PA_fr_lib.presS_trans; [exact PR34|]. eapply presS_monoG; [exact PR6| intros q X; left; exact X]. }
        assert (MF6 : mf (0 + 1) d (note_siteGS.vnote_d_S true (offset_lineS (-1) 0) d2)).
        { eapply mf_trans; [exact MF2| apply PA_model.vnote_d_mf; [lia| exact PC2]| lia| lia]. }
        unfold arm_postS.
        do 31 eexists. split; [reflexivity|].
        split; [exact FRM6|]. split; [cbn; unfold DSL_LIBERR; lia|].
        split; [eexists; exact MC6|].
        split; [exact SV6|]. split; [exact LOC6|]. split; [exact PRA6|].
        eapply mf_arm_frame; [exact MF6| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia].
    -  
      cbv iota. rewrite bindD_retD. cbv iota.
      apply PA_fr_lib.implM_prefix'.
      eapply (s53_s1 _ 0 m2 FR fc); [lia| |intros X; exfalso; apply X; reflexivity].
      intros _. apply evt_done. apply implMD_ret. apply evt_done.
      unfold arm_postS.
      do 31 eexists. split; [reflexivity|].
      split; [exact FRM|]. split; [unfold DSL_SKIP; lia|]. split; [exists c2; exact MC2|].
      split; [exact SV2|]. split; [exact LOC2|]. split; [exact PRA2|].
      eapply mf_arm_frame; [exact MF2| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia].
  Qed.

   
  Theorem S_A53_proof : S_A53.S_A53_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof.
    unfold S_A53.S_A53_stmt.
    exact (ArmBudS.arm_stmtSxB_of0 zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 53%N
             offset_S_core BK53S BKK53S).
  Qed.
End Arm53S.
