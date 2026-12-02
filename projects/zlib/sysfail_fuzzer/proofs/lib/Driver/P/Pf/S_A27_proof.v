(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec BudDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudLift BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmBudS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A27.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import HgetModelS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_u16_u64 P_vop_lib P_mut_model P_aflag P_mut_lib P_tr_M.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import flag_siteS tr_hget_S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PA_fr_lib.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require U2Kit.                  
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require P_fr_mut2.           
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MonadX.                    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMallocE.               
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_printf_iface.      
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require dsl_zalloc_spec_r2 zalloc_siteAS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PSpPres.             
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_fr_core P_fr_mut4.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_A27_W1 S_A27_W2 S_A27_C1 S_A27_C2 S_A27_G1 S_A27_G2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_A27_C3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A27_G3.                
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require anote_sitePxS HdNewT keep_siteOS_proof.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require hput_siteS keep_capS.        
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ExitKitP.                    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ByteFacts.                  
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitP.          
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Ltac dproj := repeat progress (rewrite ?d_fe_sd_nbits, ?d_fe_sd_bits, ?d_fe_sd_pc, ?d_prog_sd_nbits, ?d_prog_sd_bits, ?d_prog_sd_pc,
                                       ?d_pc_sd_nbits, ?d_pc_sd_bits, ?d_pc_sd_pc, ?d_h_sd_nbits, ?d_h_sd_bits, ?d_h_sd_pc,
                                       ?d_live_sd_nbits, ?d_live_sd_bits, ?d_live_sd_pc, ?sd_pc_sd_pc).
 
Lemma a26_choiceD : forall n (d : DS), A26D.choiceD n d = choiceD n d. Proof. reflexivity. Qed.
Lemma a26_hgetD : forall kind (d : DS), A26D.hgetD kind d = hgetD DslZlib.Lz kind d. Proof. reflexivity. Qed.
Lemma a26_u16D : forall (d : DS), A26D.u16D d = u16D d. Proof. reflexivity. Qed.
Lemma S27_RA_ZALLOC_ret : ret_pc (Z_to_bv 64 S27_RA_ZALLOC) = Z_to_bv 64 S27_RA_ZALLOC.
Proof. apply ret_pc_even; unfold S27_RA_ZALLOC; cbn; lia. Qed.
 
Lemma nodup_mid_ne {X Y} (f : X -> Y) : forall (l1 l2 : list X) x b, List.NoDup (map f (l1 ++ x :: l2)) -> In b (l1 ++ l2) -> f b <> f x.
Proof.
  intros l1 l2 x b ND IN E. revert ND IN. induction l1 as [|y l1 IH]; cbn; intros ND IN.
  - inversion ND as [|z l NIN ND']; subst. apply NIN. rewrite <- E. apply in_map. exact IN.
  - inversion ND as [|z l NIN ND']; subst. destruct IN as [<-|IN].
    + apply NIN. rewrite map_app. cbn. apply in_or_app. right. left. symmetry. exact E.
    + exact (IH ND' IN).
Qed.
Lemma fresh_disjointS {rc : runConstT} : forall (F : actxS) s LA LBL (m : word -> option byte) p A t (b0 : block),
  RHEAP s (ac_lb F ++ ((p, A, t) :: LA) ++ LBL) m -> In b0 (LA ++ LBL) \/ In b0 (ac_lb F) ->
  blk_addr b0 + blk_size b0 <= A \/ A + t <= blk_addr b0.
Proof.
  intros F s LA LBL m p A t b0 HP Hb.
  pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
  assert (HbL : In b0 (ac_lb F ++ ((p, A, t) :: LA) ++ LBL)).
  { destruct Hb as [Hb|Hb]; [| apply in_or_app; left; exact Hb].
    apply in_or_app; right. apply in_app_or in Hb. destruct Hb as [Hb|Hb]; [apply in_or_app; left; right; exact Hb| apply in_or_app; right; exact Hb]. }
  assert (NE : blk_id (p, A, t) <> blk_id b0).
  { destruct Hb as [Hb|Hb].
    - intros E. rewrite map_app in ND. cbn [map app] in ND. apply List.NoDup_app_remove_l in ND. inversion ND as [|x l NI ND']; subst.
      apply NI. rewrite E. apply in_map. exact Hb.
    - intros E. exact (nodup_mid_ne blk_id (ac_lb F) (LA ++ LBL) (p, A, t) b0 ND ltac:(apply in_or_app; left; exact Hb) (eq_sym E)). }
  pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; left; reflexivity) HbL NE) as DJ.
  cbn in DJ. lia.
Qed.
 
Lemma pws_nthN : forall c slot kd pp nn, 0 <= slot -> nth_error (mv_h c) (Z.to_nat slot) = Some (kd, pp, nn) -> nthN (Z.to_N slot) (pws c) 0 = pp.
Proof.
  intros c slot kd pp nn S E. rewrite nthN_nth. replace (N.to_nat (Z.to_N slot)) with (Z.to_nat slot) by lia.
  unfold pws. apply nth_error_nth. rewrite nth_error_map, E. reflexivity.
Qed.
 
Lemma implMD_bind_assocS {rc : runConstT} : forall {A B C} (m0 : MD PState bptr DslZlibS.zt DslZlibS.zobj A)
    (g : A -> MD PState bptr DslZlibS.zt DslZlibS.zobj B) (f : B -> MD PState bptr DslZlibS.zt DslZlibS.zobj C) (d : DS) st Q ms,
  implM psegsS (bindD m0 (fun a => bindD (g a) f) d) st Q ms -> implM psegsS (bindD (bindD m0 g) f d) st Q ms.
Proof. intros A B C m0 g f d st Q ms H. unfold bindD in *. apply MonadX.implM_bind_assoc. exact H. Qed.
 
Lemma vm_wf_sd_rng : forall (D : DS) x, vm_wf D -> 0 <= x < 2^64 -> vm_wf (sd_rng D x).
Proof. intros D x W X. destruct W; constructor; dvcbn; try assumption; exact X. Qed.
Lemma dinv_sd_rng : forall (D : DS) x, dinv D -> vm_wf (sd_rng D x) -> dinv (sd_rng D x).
Proof. intros D x DI W. destruct DI; constructor; try assumption; exact W. Qed.
Lemma mf_sd_rng : forall k (d D : DS) x, ArmKitP.mf k d D -> ArmKitP.mf k d (sd_rng D x).
Proof. intros k d D x M. destruct M; constructor; dvcbn; assumption. Qed.
Lemma vm_rel_sd_rng : forall (hp : option DslZlibS.zobj -> Z -> Prop) pay cfg (D : DS) c x,
  vm_rel hp pay cfg D c -> vm_rel hp pay cfg (sd_rng D x) (set_rng c x).
Proof. intros hp pay cfg D c x R. unfold set_rng. vm_rel_from R. Qed.
Lemma set_rng_same : forall c, set_rng c (mv_rng c) = c.
Proof. intros c. destruct c; reflexivity. Qed.
 
Lemma zgrant_fields27 : forall (D : DS) (p : bptr) (t : Z),
  d_arena (zinl_mallocO_r2.zgrant D p t) = (p, t) :: d_arena D /\ d_h (zinl_mallocO_r2.zgrant D p t) = d_h D
  /\ d_t (zinl_mallocO_r2.zgrant D p t) = d_t D /\ d_blocks (zinl_mallocO_r2.zgrant D p t) = d_blocks D
  /\ d_prog (zinl_mallocO_r2.zgrant D p t) = d_prog D /\ d_cfg (zinl_mallocO_r2.zgrant D p t) = d_cfg D
  /\ d_sched32 (zinl_mallocO_r2.zgrant D p t) = d_sched32 D /\ d_alloc_n (zinl_mallocO_r2.zgrant D p t) = d_alloc_n D
  /\ d_steps (zinl_mallocO_r2.zgrant D p t) = d_steps D.
Proof. intros D p t. repeat split; reflexivity. Qed.
Lemma sd_rng_fields27 : forall (D : DS) (x : Z),
  d_arena (sd_rng D x) = d_arena D /\ d_h (sd_rng D x) = d_h D /\ d_t (sd_rng D x) = d_t D /\ d_blocks (sd_rng D x) = d_blocks D
  /\ d_prog (sd_rng D x) = d_prog D /\ d_cfg (sd_rng D x) = d_cfg D /\ d_sched32 (sd_rng D x) = d_sched32 D
  /\ d_alloc_n (sd_rng D x) = d_alloc_n D /\ d_steps (sd_rng D x) = d_steps D /\ d_out_bytes (sd_rng D x) = d_out_bytes D.
Proof. intros D x. repeat split; reflexivity. Qed.
Lemma zgrow_fields27 : forall (c : vmc) (A t : Z),
  mv_arena (zinl_grantO_r2.zgrow_c c A t) = A /\ mv_h (zinl_grantO_r2.zgrow_c c A t) = mv_h c.
Proof. intros c A t. split; reflexivity. Qed.
Lemma set_rng_fields27 : forall (c : vmc) (x : Z), mv_arena (set_rng c x) = mv_arena c /\ mv_h (set_rng c x) = mv_h c.
Proof. intros c x. split; reflexivity. Qed.

Section Arm27S.
  Context {rc : runConstT}.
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
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
   
  Hypothesis LR_BYTES : LR_BYTES_lawS librep.
  Hypothesis LR_KINDS : LR_KINDS_lawS gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis LR_FRAME : LR_FRAME_lawS librep.
  Hypothesis LR_VM : LR_VM_lawS librep.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawS hp.
  Hypothesis LR_HP_NONE : LR_HP_NONE_lawS hp.
  Hypothesis LR_ARENA : LR_ARENA_lawS librep.
  Hypothesis SLOTW : HdNewT.SLOTW_T librep.                          
   
  Hypothesis FILE : forall (kind : Z) (bs : list Z) (pv : Z), (kind = K_RAW \/ kind = K_ZBUF) -> 0 < pv < 2^64 ->
    hput_siteS.pend_lawsS zkill_def zkill_inf zkill_gz gz_defrep gz_infrep gz_rhinv gz_whinv librep hp
      (keep_capS.keep_viewS librep bs pv) kind (DslZlibS.obj_of_kind kind bs) pv (Z.of_N (lengthN bs)).
   
  Hypothesis FLAG : P_dsl_flag_S_stmt.
  Hypothesis HGET : tr_hget_S_stmt.
  Hypothesis MALLOC : RMallocE.rmalloc_stmt_e.
  Hypothesis TW : F_printf_iface.towrite_stmt.
   
  Hypothesis ZALLOC : zalloc_siteAS.zalloc_siteAS_stmt librep hp.
  Hypothesis ANOTE : anote_sitePxS.anote_sitePxS_stmt.
  Hypothesis HPUT : hput_siteS.hput_siteS_stmt zkill_def zkill_inf zkill_gz gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
   
  Hypothesis BK27S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 27%N.
  Hypothesis BKK27S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 27%N.

   
  Check (arm_stmtSx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 27%N : Prop).
  Check (S_A27.S_A27_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp : Prop).

   
   
   
  Lemma s27_granted :
    forall (F : actxS),
    forall (d : DS),
    forall (s : PState),
    forall (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    forall (sv : list word),
    forall (loc : list byte),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (m : mem),
    forall (AOK : sactx_ok F),
    forall (c : vmc),
    forall (MIc : MemInvSc librep hp F d s m c),
    forall (DINV : dinv d),
    forall (ROOM : arm_room d),
    forall (NB0 : d_nbits d = 0),
    forall (SVL : length sv = 13%nat),
    forall (SV : rw_cells psegsS m (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)),
    forall (LC : rw_cells psegsS m (ac_sp F - 336) [CB 232 loc]),
    forall (FRM : frm0 fc),
    forall (FCAP : (28 <= 27)%N → SysState.sysm_file_size (zt_sys (d_t d)) <= SysState.FILE_MAX),
    forall (GR : gz_roomS d),
    forall (EXK : ExitKitP.exit_kitP m),
    forall (LA LBL : list block),
    forall (V : VAT psegsS m (ac_sp F + 480) c),
    forall (REL : vm_rel hp (ac_pay F) (ac_cfg F) d c),
    forall (WF : vm_wf d),
    forall (CH : arena_chain psegsS m (mv_arena c) (d_arena d) LA),
    forall (SC : scratch_ok m d LA),
    forall (HP : RHEAP s (ac_lb F ++ LA ++ LBL) m),
    forall (BRK : Malloc.c_brk (Malloc.s_ctx (ps_m s)) ≠ Malloc.BrkUntried),
    forall (LR : librep m d (pws c) LA LBL),
    forall (AEF : aef_cells psegsS PAEF_BLOCK PAEF_EXT m d),
    forall (SO : stdout_file m (ps_so s)),
    let P : list byte := to_bytes (d_prog d) in
    forall (PAY : bytes_at psegsS m (ac_pay F) P),
    forall (CFG : bytes_at psegsS m (ac_cfg F) (to_bytes (d_cfg d))),
    forall (IB1 : blk_addr (ac_buf F) <= ac_cfg F),
    forall (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F),
    forall (IB3 : ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F)),
    forall (ERR : rw_cells psegsS m RERRNO [C4 (Z_to_bv 64 (zt_errno (d_t d)))]),
    forall (UP : stdout_ptr_cells m),
    forall (UR : prelro_cells0 m),
    forall (SYS : TrampSysStmtS.sys_cells m (zt_sys (d_t d))),
    forall (SB : sbufs_cellsS m),
    forall (MEMI : mem_inv psegsS m),
    forall (ST : stk psegsS m (ac_lo F) (ac_sp F)),
    forall (AUX : rauxv_ok m (ac_ab F)),
    forall (GZ : ∀ (i : N) (g : GzStateS.gzst), (i < 16)%N → h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) → GzBoundS.gz_runU (d_steps d) g),
    forall (AI : AINV librep hp F d s m c LA LBL),
    forall (WFC : vmc_wf c),
    forall (ATOPS : ATOP + 65536 <= ac_sp F - 336),
    forall (IMGS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.AddrPS.img_hi + 65536 <= ac_sp F - 336),
    forall (SPB : ac_sp F + 1232 <= 2 ^ 47),
    forall (A16 : ac_sp F mod 16 = 0),
    forall (ALO : ATOP <= ac_lo F),
    forall (LO65 : ac_lo F + 65536 <= ac_sp F - 336),
    forall (BUF0 : 0 < blk_addr (ac_buf F)),
    forall (BUFT : blk_addr (ac_buf F) + blk_size (ac_buf F) <= ATOP),
    forall (PROGT : mv_prog c + mv_prog_len c <= ATOP),
    forall (ARR : 0 <= mv_arena c < 2 ^ 64),
    forall (E1 : mv_prog c = ac_pay F),
    forall (E2 : mv_prog_len c = zlength (d_prog d)),
    forall (E3 : mv_pc c = d_pc d),
    forall (E4 : mv_op_off c = d_op_off d),
    forall (E5 : mv_frame_end c = d_fe d),
    forall (E6 : mv_cfg c = ac_cfg F),
    forall (E7 : mv_cfg_len c = zlength (d_cfg d)),
    forall (E8 : mv_repeats c = d_repeats d),
    forall (E9 : mv_terse c = zb (d_terse d)),
    forall (E10 : mv_step_max c = d_step_max d),
    forall (E11 : mv_budget c = d_budget d),
    forall (E12 : mv_steps c = d_steps d),
    forall (E13 : mv_n_ok c = d_n_ok d),
    forall (E14 : mv_n_liberr c = d_n_liberr d),
    forall (E15 : mv_n_skip c = d_n_skip d),
    forall (E16 : mv_saw_liberr c = zb (d_saw_liberr d)),
    forall (E17 : mv_last_rc c = d_last_rc d),
    forall (E18 : mv_n_chk c = d_n_chk d),
    forall (E19 : mv_n_fail c = d_n_fail d),
    forall (E20 : mv_failed c = zb (d_failed d)),
    forall (E21 : mv_alloc_base c = d_alloc_base d),
    forall (E22 : mv_out_bytes c = d_out_bytes d),
    forall (E23 : mv_out_written c = d_out_written d),
    forall (E24 : mv_digest c = d_digest d),
    forall (E25 : mv_rng c = d_rng d),
    forall (E26 : mv_live c = d_live d),
    forall (HSR : hs_rel hp (d_h d) (mv_h c)),
    forall (EB1 : mv_bits c = d_bits d),
    forall (EB2 : mv_nbits c = d_nbits d),
    forall (VC1 : 0 <= d_op_off d <= d_pc d),
    forall (VC2 : d_pc d <= d_fe d),
    forall (VC3 : d_fe d <= zlength (d_prog d)),
    forall (VBI : 0 <= d_bits d < 256),
    forall (VNB : 0 <= d_nbits d <= 8),
    forall (l1 : list byte),
    forall (z0 : Z),
    forall (l2 : list byte),
    forall (LL1 : length l1 = 112%nat),
    forall (LL2 : length l2 = 112%nat),
    forall (LC1 : rw_cells psegsS m (ac_sp F - 336) [CB 112 l1]),
    forall (SN0 : rw_cells psegsS m (ac_sp F - 336 + 112) [C8 (Z_to_bv 64 z0)]),
    forall (LC2 : rw_cells psegsS m (ac_sp F - 336 + 120) [CB 112 l2]),
    forall (PB : u8ro psegsS m (mv_prog c) P),
    forall (PL : Z.of_nat (length P) = mv_prog_len c),
    forall (VPR : Forall (λ b : Z, 0 <= b < 256) (d_prog d)),
    forall (DHL : length (d_h d) = 16%nat),
    let b0 : Z := (obyte (d_fe d) P (d_pc d)).1 in
    let pc1 : Z := (obyte (d_fe d) P (d_pc d)).2 in
    forall (B0R : 0 <= (obyte (d_fe d) P (d_pc d)).1 < 256),
    forall (P1R : d_pc d <= (obyte (d_fe d) P (d_pc d)).2 <= d_fe d),
    let b1 : Z := (obyte (d_fe d) P pc1).1 in
    forall (B1R : 0 <= b1 < 256),
    let pc2 : Z := (obyte (d_fe d) P pc1).2 in
    forall (P2R : pc1 <= pc2 <= d_fe d),
    let b2 : Z := (obyte (d_fe d) P pc2).1 in
    forall (B2R : 0 <= b2 < 256),
    let pc3 : Z := (obyte (d_fe d) P pc2).2 in
    forall (P3R : pc2 <= pc3 <= d_fe d),
    forall (HSC : hscan Lz 16 0 (Z.to_N b2 mod 16) (if Z.odd b0 then K_ZBUF else K_RAW) (d_h d) =
          match mscan 16 0 b2 (if Z.odd b0 then K_ZBUF else K_RAW) (mv_h c) with
          | Some s => Some (Z.to_N s)
          | None => None
          end),
    forall (NBc : mv_nbits c = 0),
    forall (FV : flag_val c P = b0 mod 2),
    forall (FPC : mv_pc (P_aflag.flag_vmc c P) = pc1),
    forall (FFE : mv_frame_end (P_aflag.flag_vmc c P) = mv_frame_end c),
    forall (EQKIND : flag_val c P + 1 = (if Z.odd b0 then K_ZBUF else K_RAW)),
    forall (EQIN : obyte (mv_frame_end (P_aflag.flag_vmc c P)) P (mv_pc (P_aflag.flag_vmc c P)) = (b1, pc2)),
    forall (EQB2 : chb (set_pc (P_aflag.flag_vmc c P) pc2) P = b2 ∧ chpc (set_pc (P_aflag.flag_vmc c P) pc2) = pc3),
    forall (m1 : mem),
    forall (slot : Z),
    forall (y11 y12 y13 y14 y15 y16 : word),
    forall (SOME : mscan 16 0 b2 (if Z.odd b0 then K_ZBUF else K_RAW) (mv_h c) = Some slot),
    forall (kd pp nn : Z),
    forall (HP1 : pp ≠ 0),
    forall (HN1 : nn ≠ 0),
    let c3 : vmc := set_pc (set_pc (set_bits (set_pc c pc1) (b0 ≫ 1) 7) pc2) pc3 in
    forall (V1 : VAT psegsS m1 (ac_sp F + 480) c3),
    forall (SS1 : rw_cells psegsS m1 (ac_sp F - 336 + 112) [C8 (Z_to_bv 64 nn)]),
    forall (PB1 : u8ro psegsS m1 (mv_prog c) P),
    forall (MU1 : munch [(ac_sp F + 480 + 16, ac_sp F + 480 + 24); (ac_sp F + 480 + 576, ac_sp F + 480 + 584); (ac_sp F - 336 + 112, ac_sp F - 336 + 120)] m m1),
    forall (WM1 : wmono psegsS m m1),
    forall (MI1 : mem_inv psegsS m1),
    forall (EV1 : P_aflag.flag_vmc c P = set_bits (set_pc c pc1) (b0 ≫ 1) 7),
    forall (HLc : length (d_h d) = length (mv_h c)),
    forall (SR : 0 <= slot < 16),
    forall (SK : kd = (if Z.odd b0 then K_ZBUF else K_RAW)),
    forall (NTH : nth_error (mv_h c) (Z.to_nat slot) = Some (kd, pp, nn)),
    let eD : handle zobj := nth (Z.to_nat slot) (d_h d) h_empty in
    forall (HK : kd = h_kind eD),
    forall (o : zobj),
    forall (EP : h_p eD = Some o),
    forall (HPP : hp (Some o) pp),
    forall (PPR : 0 <= pp < 2 ^ 64),
    forall (HNN : nn = h_n eD),
    forall (INeD : In eD (d_h d)),
    forall (HKD : h_kind eD = (if Z.odd b0 then K_ZBUF else K_RAW)),
    forall (bs : list Z),
    forall (OBS : o = ZO_raw bs ∨ o = ZO_zbuf bs),
    forall (EPN : h_p (nthN (Z.to_N slot) (d_h d) h_empty) = Some o),
    forall (ENN : nn = zlength bs),
    forall (SRCB : bytes_at psegsS m (nthN (Z.to_N slot) (pws c) 0) (to_bytes bs)),
    forall (pb : bptr),
    forall (Ab tb : Z),
    forall (INb : In (pb, Ab, tb) (lib_arena LA)),
    forall (EPV : nthN (Z.to_N slot) (pws c) 0 = Ab + 16),
    forall (TB : 16 + zlength bs <= tb),
    forall (INbL : In (pb, Ab, tb) LA),
    forall (TBR : 16 <= tb <= 16 + 65536),
    forall (SNR : 0 < nn <= 65536),
    let o16 : Z := (u16_fun (d_fe d) P pc3).1 in
    forall (O16R : 0 <= o16 < 65536),
    let pc4 : Z := (u16_fun (d_fe d) P pc3).2 in
    forall (P4R : pc3 <= pc4 <= d_fe d),
    let l16 : Z := (u16_fun (d_fe d) P pc4).1 in
    forall (L16R : 0 <= l16 < 65536),
    let pc5 : Z := (u16_fun (d_fe d) P pc4).2 in
    forall (P5R : pc4 <= pc5 <= d_fe d),
    let bm : Z := (obyte (d_fe d) P pc5).1 in
    forall (BMR : 0 <= bm < 256),
    let pc6 : Z := (obyte (d_fe d) P pc5).2 in
    forall (P6R : pc5 <= pc6 <= d_fe d),
    forall (ESH : b0 ≫ 1 = b0 / 2),
    forall (VPL : zlength (d_prog d) < 2 ^ 27),
    forall (WFC3 : vmc_wf c3),
    forall (OP3 : opnd_pre (ac_sp F + 480) c3 P),
    forall (HKR : 0 <= h_kind eD <= 64),
    forall (HNR : 0 <= h_n eD < 2 ^ 64),
    forall (m2 : mem),
    forall (w12 w13 w14 : word),
    let newn : Z := newn_of (b1 mod 3) (o16 mod nn) nn in
    forall (NC : newn <= 65536),
    let c6 : vmc := set_pc c3 pc6 in
    forall (V2 : VAT psegsS m2 (ac_sp F + 480) c6),
    forall (PB2 : u8ro psegsS m2 (mv_prog c3) P),
    forall (MU2 : munch [(ac_sp F + 480 + 16, ac_sp F + 480 + 24)] m1 m2),
    forall (WM2 : wmono psegsS m1 m2),
    forall (MI2 : mem_inv psegsS m2),
    forall (EMODE : Z.of_N (Z.to_N b1 mod 3) = b1 mod 3),
    forall (ENW : (if (Z.to_N b1 mod 3 =? 1)%N then if o16 mod nn =? 0 then 1 else o16 mod nn else nn) = newn),
    forall (EZB : zobj_bytes o = bs),
    forall (OFR : 0 <= o16 mod nn < nn),
    forall (NWR : 1 <= newn <= nn),
    let d6 : DS := sd_pc (sd_nbits (sd_bits (sd_pc d pc1) (b0 ≫ 1)) 7) pc6 in
    forall (MU12 : munch [(ac_sp F + 480 + 16, ac_sp F + 480 + 24); (ac_sp F + 480 + 576, ac_sp F + 480 + 584); (ac_sp F - 336 + 112, ac_sp F - 336 + 120)] m m2),
    forall (WM12 : wmono psegsS m m2),
    forall (ST2 : stk psegsS m2 (ac_lo F) (ac_sp F)),
    forall (REL6 : vm_rel hp (ac_pay F) (ac_cfg F) d6 c6),
    forall (WF6 : vm_wf d6),
    forall (V6 : VAT psegsS m2 (ac_sp F + S_V_OFF) c6),
    forall (REL6' : vm_rel hp (ac_pay F) (ac_cfg F) d6 c6),
    forall (WF6' : vm_wf d6),
    forall (CH6 : arena_chain psegsS m2 (mv_arena c6) (d_arena d6) LA),
    forall (SC6 : scratch_ok m2 d6 LA),
    forall (HP6 : RHEAP s (ac_lb F ++ LA ++ LBL) m2),
    forall (BRK6 : Malloc.c_brk (Malloc.s_ctx (ps_m s)) ≠ Malloc.BrkUntried),
    forall (LR6 : librep m2 d6 (pws c6) LA LBL),
    forall (AEF6 : aef_cells psegsS PAEF_BLOCK PAEF_EXT m2 d6),
    forall (SO6 : stdout_file m2 (ps_so s)),
    forall (PAY6 : bytes_at psegsS m2 (ac_pay F) (to_bytes (d_prog d6))),
    forall (CFG6 : bytes_at psegsS m2 (ac_cfg F) (to_bytes (d_cfg d6))),
    forall (IB16 : blk_addr (ac_buf F) <= ac_cfg F),
    forall (IB26 : ac_cfg F + zlength (d_cfg d6) <= ac_pay F),
    forall (IB36 : ac_pay F + zlength (d_prog d6) <= blk_addr (ac_buf F) + blk_size (ac_buf F)),
    forall (ERR6 : rw_cells psegsS m2 RERRNO [C4 (Z_to_bv 64 (zt_errno (d_t d6)))]),
    forall (UP6 : stdout_ptr_cells m2),
    forall (UR6 : prelro_cells0 m2),
    forall (SYS6 : TrampSysStmtS.sys_cells m2 (zt_sys (d_t d6))),
    forall (SB6 : sbufs_cellsS m2),
    forall (MEMI6 : mem_inv psegsS m2),
    forall (ST6 : stk psegsS m2 (ac_lo F) (ac_sp F)),
    forall (AUX6 : rauxv_ok m2 (ac_ab F)),
    forall (GZ6 : ∀ (i : N) (g : GzStateS.gzst), (i < 16)%N → h_p (nthN i (d_h d6) h_empty) = Some (ZO_gz g) → GzBoundS.gz_runU (d_steps d6) g),
    forall (ZB : zalloc_siteAS.zalloc_siteAS_body librep hp),
    forall (dZ : DS),
    forall (sZ : PState),
    forall (msZ : machine_state),
    forall (ZPO : zalloc_siteAS.zallocA_postS librep hp F d6 s c6 LA LBL m2 (ac_sp F - 336) newn (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 (ac_sp F + 480))
            (Z_to_bv 64 2) (Z_to_bv 64 (flag_val c P + 1)) (Z_to_bv 64 (b1 mod 3)) (Z_to_bv 64 (flag_val c P)) (Z_to_bv 64 newn) (Z_to_bv 64 (mask_of bm))
            (Z_to_bv 64 (o16 mod nn)) s8 (Z_to_bv 64 pp) (Z_to_bv 64 l16) (Z_to_bv 64 nn) FR fc (Z_to_bv 64 S27_RA_ZALLOC) (true, dZ) sZ msZ),
    implM psegsS
      ((c0 <- ret (Some (map byte_of (zfirstn newn bs) ++ repeatN 0 0));;
        match c0 with
        | Some copy =>
            ' (copy', lenr) <-
            (if (Z.to_N b1 mod 3 =? 0)%N
             then ret (set_nthN (Z.to_N (o16 mod nn)) copy (Z.lxor (nthN (Z.to_N (o16 mod nn)) copy 0) (1 + Z.of_N (Z.to_N bm mod 255))), 0)
             else
              if (Z.to_N b1 mod 3 =? 2)%N
              then
               fb <- dsl_fill (Z.to_N (if newn - o16 mod nn <? 1 + l16 mod nn then newn - o16 mod nn else 1 + l16 mod nn));;
               ret
                 (firstn (Z.to_nat (o16 mod nn)) copy ++
                  fb ++ skipn (Z.to_nat (o16 mod nn + (if newn - o16 mod nn <? 1 + l16 mod nn then newn - o16 mod nn else 1 + l16 mod nn))) copy,
                  if newn - o16 mod nn <? 1 + l16 mod nn then newn - o16 mod nn else 1 + l16 mod nn)
              else ret (copy, 1 + l16 mod nn));;
            znote ps_so set_so_ps
              (DslBytes.s
                 (String.String (Ascii.Ascii true false true true false true true false)
                    (String.String (Ascii.Ascii true false true false true true true false)
                       (String.String (Ascii.Ascii false false true false true true true false)
                          (String.String (Ascii.Ascii true false false false false true true false)
                             (String.String (Ascii.Ascii false false true false true true true false)
                                (String.String (Ascii.Ascii true false true false false true true false)
                                   (String.String (Ascii.Ascii false false false false false true false false)
                                      (String.String (Ascii.Ascii true true false true false true true false)
                                         (String.String (Ascii.Ascii true false false true false true true false)
                                            (String.String (Ascii.Ascii false true true true false true true false)
                                               (String.String (Ascii.Ascii false false true false false true true false)
                                                  (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))))))))))) ++
               (if Z.odd b0
                then
                 DslBytes.s
                   (String.String (Ascii.Ascii false true false true true true true false)
                      (String.String (Ascii.Ascii false true false false false true true false)
                         (String.String (Ascii.Ascii true false true false true true true false)
                            (String.String (Ascii.Ascii false true true false false true true false) String.EmptyString))))
                else
                 DslBytes.s
                   (String.String (Ascii.Ascii false true false false true true true false)
                      (String.String (Ascii.Ascii true false false false false true true false)
                         (String.String (Ascii.Ascii true true true false true true true false) String.EmptyString)))) ++
               DslBytes.s
                 (String.String (Ascii.Ascii false false false false false true false false)
                    (String.String (Ascii.Ascii true false true true false true true false)
                       (String.String (Ascii.Ascii true true true true false true true false)
                          (String.String (Ascii.Ascii false false true false false true true false)
                             (String.String (Ascii.Ascii true false true false false true true false)
                                (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))))) ++
               udecN (Z.to_N b1 mod 3) ++
               DslBytes.s
                 (String.String (Ascii.Ascii false false false false false true false false)
                    (String.String (Ascii.Ascii true true false false true true true false)
                       (String.String (Ascii.Ascii false true false false true true true false)
                          (String.String (Ascii.Ascii true true false false false true true false)
                             (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))) ++
               udecZ nn ++
               DslBytes.s
                 (String.String (Ascii.Ascii false false false false false true false false)
                    (String.String (Ascii.Ascii true true true true false true true false)
                       (String.String (Ascii.Ascii false true true false false true true false)
                          (String.String (Ascii.Ascii false true true false false true true false)
                             (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))) ++
               udecZ (o16 mod nn) ++
               DslBytes.s
                 (String.String (Ascii.Ascii false false false false false true false false)
                    (String.String (Ascii.Ascii false false true true false true true false)
                       (String.String (Ascii.Ascii true false true false false true true false)
                          (String.String (Ascii.Ascii false true true true false true true false)
                             (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))) ++
               udecZ (if (Z.to_N b1 mod 3 =? 2)%N then lenr else 0) ++
               DslBytes.s
                 (String.String (Ascii.Ascii false false false false false true false false)
                    (String.String (Ascii.Ascii true false true true false true true false)
                       (String.String (Ascii.Ascii true false false false false true true false)
                          (String.String (Ascii.Ascii true true false false true true true false)
                             (String.String (Ascii.Ascii true true false true false true true false)
                                (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))))) ++
               hex2 (1 + Z.of_N (Z.to_N bm mod 255)) ++ nl);;;
            zreport ps_so set_so_ps
              (DslBytes.s
                 (String.String (Ascii.Ascii false false false false false true false false)
                    (String.String (Ascii.Ascii false false false false false true false false)
                       (String.String (Ascii.Ascii true true true true false true true false)
                          (String.String (Ascii.Ascii true false true false true true true false)
                             (String.String (Ascii.Ascii false false true false true true true false) String.EmptyString))))))
              0 copy';;;
            dsl_hput Lz (z_killS zkill_def zkill_inf zkill_gz) (if Z.odd b0 then K_ZBUF else K_RAW)
              (Some (obj_of_kind (if Z.odd b0 then K_ZBUF else K_RAW) copy')) newn;;;
            ret DSL_OK
        | None => ret DSL_SKIP
        end) dZ)
      sZ (arm_postS librep hp F 27 d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) msZ.
  Proof using ANOTE FILE HPUT LR_ARENA LR_FRAME LR_VM SLOTW TW zstepS zser_def zser_inf zser_gz zser_fd.
    intros F d s ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m AOK c MIc DINV ROOM NB0 SVL SV LC FRM FCAP GR EXK LA LBL V REL WF CH SC HP BRK LR AEF SO P PAY CFG IB1 IB2 IB3 ERR UP UR SYS SB MEMI ST AUX GZ AI WFC ATOPS IMGS SPB A16 ALO LO65 BUF0 BUFT PROGT ARR E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 E15 E16 E17 E18 E19 E20 E21 E22 E23 E24 E25 E26 HSR EB1 EB2 VC1 VC2 VC3 VBI VNB l1 z0 l2 LL1 LL2 LC1 SN0 LC2 PB PL VPR DHL b0 pc1 B0R P1R b1 B1R pc2 P2R b2 B2R pc3 P3R HSC NBc FV FPC FFE EQKIND EQIN EQB2 m1 slot y11 y12 y13 y14 y15 y16 SOME kd pp nn HP1 HN1 c3 V1 SS1 PB1 MU1 WM1 MI1 EV1 HLc SR SK NTH eD HK o EP HPP PPR HNN INeD HKD bs OBS EPN ENN SRCB pb Ab tb INb EPV TB INbL TBR SNR o16 O16R pc4 P4R l16 L16R pc5 P5R bm BMR pc6 P6R ESH VPL WFC3 OP3 HKR HNR m2 w12 w13 w14 newn NC c6 V2 PB2 MU2 WM2 MI2 EMODE ENW EZB OFR NWR d6 MU12 WM12 ST2 REL6 WF6 V6 REL6' WF6' CH6 SC6 HP6 BRK6 LR6 AEF6 SO6 PAY6 CFG6 IB16 IB26 IB36 ERR6 UP6 UR6 SYS6 SB6 MEMI6 ST6 AUX6 GZ6 ZB dZ sZ msZ ZPO.
     
    assert (ASTR6 : astr_okS m2).
    { pose proof AI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ASTRm).
      destruct ASTRm as (saK & CK & AOKK). exists saK. split; [| exact AOKK].
      eapply rw_cells_transport; [exact CK| exact MU12| exact WM12|].
      replace (Z.of_nat (cells_size [CB 40001 saK])) with 40001 by (vm_compute; reflexivity).
      unfold S_SC_ASTR. cbn. clear - IMGS. repeat split; lia. }
          destruct ZPO as (u0 & u1 & u2 & q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & u3 & u4 & u5 & u6 & m3 & -> & ZC & BRK3 & SYS3 & SB3 & RR).
          destruct RR as (pb' & A & -> & A0E & RBR & LIVE & V3 & REL3' & WF3' & CH3 & SC3 & HP3 & LR3 & ZC3).
          pose proof ZC as (MI3 & ST3 & ERR3 & AUX3 & SOE & AEF3 & SO3 & PAY3 & CFG3 & UP3 & UR3 & KEEP3 & PRV3 & RP3).
          rewrite S27_RA_ZALLOC_ret, A0E. unfold wz.
          cbv beta iota. apply implMD_ret_bind. cbv beta iota.
           
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 ltac:(apply in_or_app; right; apply in_or_app; left; left; reflexivity))
            as (BB1 & BB2 & BB3 & BB4 & BB5).
          cbn [blk_addr blk_size fst snd] in BB1, BB2, BB3, BB4, BB5.
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; exact INbL))
            as (Q1 & Q2 & Q3 & Q4 & Q5).
          cbn [blk_addr blk_size fst snd] in Q1, Q2, Q3, Q4, Q5.
          pose proof (hbytes_of_dinv d (Z.to_N slot) o bs DINV EPN OBS) as FBS.
          assert (FBS' : Forall (fun b => 0 <= b < 256) (zfirstn newn bs)) by (unfold zfirstn; apply bytes_ok_firstn; exact FBS).
          assert (ECOPY : map byte_of (zfirstn newn bs) ++ repeatN 0 0 = zfirstn newn bs)
            by (rewrite (map_byte_of_id _ FBS'); cbn; rewrite app_nil_r; reflexivity).
          rewrite !ECOPY.
          assert (CLn : Z.of_nat (length (zfirstn newn bs)) = newn)
            by (clear - NWR ENN; unfold zfirstn, zlength in *; rewrite length_firstn; lia).
          rewrite (pws_nthN c slot kd pp nn ltac:(lia) NTH) in SRCB, EPV.
          assert (PPE : Ab + 16 = pp /\ pp + newn <= Ab + tb) by (clear - EPV TB NWR ENN; unfold zlength in *; lia).
          assert (SRC0 : bytes_at psegsS m pp (to_bytes (zfirstn newn bs))).
          { unfold zfirstn. rewrite to_bytes_firstn. rewrite <- (firstn_skipn (Z.to_nat newn) (to_bytes bs)) in SRCB.
            apply (proj1 (proj1 (bytes_at_app _ _ _ _ _) SRCB)). }
          assert (SRC3 : bytes_at psegsS m3 pp (to_bytes (zfirstn newn bs))).
          { eapply PSpPres.rpres_bytes_at; [exact RP3| | |].
            - eapply bytes_at_transport; [exact SRC0| exact MU12|]. rewrite to_bytes_length, CLn. cbn.
              clear - PPE Q1 Q2 Q3 Q4 Q5 ALO LO65 ATOPS. lia.
            - right; right. exists (pb, Ab, tb). cbn [blk_addr blk_size fst snd]. rewrite to_bytes_length, CLn.
              split; [apply in_or_app; right; apply in_or_app; left; exact INbL| clear - PPE; lia].
            - intros a Ha. unfold zinl_mallocO_r2.vwin_al. rewrite to_bytes_length, CLn in Ha.
              clear - Ha PPE Q1 Q2 Q3 Q4 Q5 ALO LO65 ATOPS. unfold S_V_OFF. lia. }
          pose proof (fresh_disjointS F sZ LA LBL m3 pb' A (16 + newn) (pb, Ab, tb) HP3 (or_introl (in_or_app _ _ _ (or_introl INbL)))) as DJ.
          cbn [blk_addr blk_size fst snd] in DJ.
           
          assert (SV2 : rw_cells psegsS m2 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv))
            by (eapply rw_cells_transport; [exact SV| exact MU12| exact WM12| rewrite cells_size_mapC8, SVL; unfold S_DS_SAVES_OFF; cbn; lia]).
          assert (LC12 : rw_cells psegsS m2 (ac_sp F - 336) [CB 112 l1])
            by (eapply rw_cells_transport; [exact LC1| exact MU12| exact WM12| cbn; lia]).
          assert (LC22 : rw_cells psegsS m2 (ac_sp F - 336 + 120) [CB 112 l2])
            by (eapply rw_cells_transport; [exact LC2| exact MU12| exact WM12| cbn; lia]).
          assert (SS2 : rw_cells psegsS m2 (ac_sp F - 336 + 112) [C8 (Z_to_bv 64 nn)])
            by (eapply rw_cells_transport; [exact SS1| exact MU2| exact WM2| cbn; lia]).
          assert (LC13 : rw_cells psegsS m3 (ac_sp F - 336) [CB 112 l1]) by (apply KEEP3; [exact LC12| lia| unfold S_V_OFF; cbn; lia]).
          assert (LC23 : rw_cells psegsS m3 (ac_sp F - 336 + 120) [CB 112 l2]) by (apply KEEP3; [exact LC22| lia| unfold S_V_OFF; cbn; lia]).
          assert (SS3 : rw_cells psegsS m3 (ac_sp F - 336 + 112) [C8 (Z_to_bv 64 nn)]) by (apply KEEP3; [exact SS2| lia| unfold S_V_OFF; cbn; lia]).
          assert (SV3 : rw_cells psegsS m3 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv))
            by (apply KEEP3; [exact SV2| unfold S_DS_SAVES_OFF; lia| rewrite cells_size_mapC8, SVL; unfold S_DS_SAVES_OFF, S_V_OFF; lia]).
          assert (PR2 : presS F (winArmS F) m m2).
          { eapply (presS_of_munch_in F s (LA ++ LBL)); [exact HP| unfold S_DS_FRAME; lia| exact MU12| exact WM12|].
            unfold winArmS, winVS, winDS, S_V_OFF, S_DS_FRAME, S_DS_SAVES_OFF.
            apply Forall_forall. intros [l h] IN a Ha. cbn in IN, Ha.
            destruct IN as [IN|[IN|[IN|[]]]]; inversion IN; subst; lia. }
          assert (PR3 : presS F (winArmS F) m m3)
            by (eapply presS_trans; [exact PR2| eapply presS_mono; [intros a Ha; left; exact Ha| exact PRV3]]).
           
          pose proof ROOM as (RMa & RMb & RMc).
          assert (FVE : flag_val c P = Z.b2z (Z.odd b0))
            by (clear - EQKIND; unfold K_ZBUF, K_RAW in EQKIND; destruct (Z.odd b0); cbn [Z.b2z]; lia).
          assert (MSK : mask_of bm = 1 + Z.of_N (Z.to_N bm mod 255)).
          { clear - BMR. unfold mask_of. rewrite N2Z.inj_mod, Z2N.id by lia. change (Z.of_N 255) with 255.
            destruct (Z.eqb_spec bm 255) as [E|E]; [rewrite E; reflexivity| rewrite Z.mod_small by lia; lia]. }
          rewrite EQKIND, FVE, MSK, <- EMODE.
          set (md := (Z.to_N b1 mod 3)%N) in *.
          assert (MD3 : (md < 3)%N) by (subst md; apply N.mod_lt; discriminate).
          set (cp0 := zfirstn newn bs) in *.
          assert (CL0 : zlength cp0 = newn) by (unfold zlength; exact CLn).
          assert (MKR : 1 <= 1 + Z.of_N (Z.to_N bm mod 255) < 256)
            by (pose proof (N.mod_lt (Z.to_N bm) 255 ltac:(discriminate)) as X; clear - X; lia).
          assert (LENR : 1 <= 1 + l16 mod nn <= nn) by (pose proof (Z.mod_pos_bound l16 nn ltac:(clear - SNR; lia)) as X; clear - X; lia).
          assert (NSN : Z.of_N md <> 1 -> newn = nn).
          { intros H. rewrite <- ENW. destruct (N.eqb_spec md 1) as [E|E]; [exfalso; apply H; rewrite E; reflexivity| reflexivity]. }
           
          assert (DI6 : dinv d6) by (subst d6; destruct DINV; constructor; try assumption; exact WF6).
          assert (DIZ : dinv (zinl_mallocO_r2.zgrant d6 pb' (16 + newn)))
            by (apply keep_siteOS_proof.zgrant_dinvK; [exact DI6| exact WF3'| clear - NWR SNR; lia]).
          assert (MF6 : ArmKitP.mf 0 d d6)
            by (subst d6; clear - P1R P2R P3R P4R P5R P6R; constructor; dvcbn; try reflexivity; try lia; exists []; reflexivity).
          assert (PC6 : d_pc d6 <= d_fe d6).
          { pose proof (ArmKitP.mf_pc _ _ _ MF6) as X1. pose proof (ArmKitP.mf_fe _ _ _ MF6) as X2. clear - X1 X2. lia. }
          assert (MFZ : ArmKitP.mf 0 d (zinl_mallocO_r2.zgrant d6 pb' (16 + newn))).
          { eapply ArmKitP.mf_mono; [eapply ArmKitP.mf_trans; [exact MF6| apply keep_siteOS_proof.zgrant_mfK; exact PC6| clear; lia| clear; lia]| clear; lia]. }
          assert (OBZ : d_out_bytes (zinl_mallocO_r2.zgrant d6 pb' (16 + newn)) + 478 < 2^63).
          { replace (d_out_bytes (zinl_mallocO_r2.zgrant d6 pb' (16 + newn))) with (d_out_bytes d) by (subst d6; reflexivity).
            unfold ARM_OUT_MAX, ARM_NOTES_MAX in RMc. clear - RMc. lia. }
          assert (HW6 : forall j, (j < 16)%N -> h_p (nthN j (d_h d6) h_empty) <> None -> nthN j (pws c6) 0 <> A + 16).
          { intros j Hj Hne.
            assert (Hne' : h_p (nth (N.to_nat j) (d_h d6) h_empty) <> None) by (rewrite <- KitFacts.nthN_nth; exact Hne).
            pose proof (SLOTW m3 d6 (pws c6) LA LBL sZ (ac_lb F) (pb', A, 16 + newn) m3 LR3 HP3 ltac:(cbn; clear - NWR SNR; lia)
                          ltac:(cbn; clear - NWR SNR; lia) (N.to_nat j) ltac:(clear - Hj; lia) Hne') as G.
            intros E. apply G. rewrite <- KitFacts.nthN_nth. exact E. }
          pose proof (aminv_machine hp F (zinl_mallocO_r2.zgrant d6 pb' (16 + newn)) sZ m3 (zinl_grantO_r2.zgrow_c c6 A (16 + newn))
                        ((pb', A, 16 + newn) :: LA) LBL AOK V3 REL3' WF3' CH3 HP3 IB16 IB26 IB36) as (WFCZ & _).
          pose proof RBR as (RB1 & RB2 & RB3 & RB4 & RB5).
           
          assert (XK2 : ExitKitP.exit_kitP m2).
          { eapply ExitKitP.exit_kitP_munch; [exact MU12| exact WM12| | exact EXK].
            intros a Ha. pose proof (ExitKitP.exit_kit_cells_imgP a Ha) as (H1 & _). cbn [outside].
            clear - H1 IMGS. repeat split; lia. }
          pose proof (S_A27_G3.xk_rpres27 F _ _ m2 m3 AOK RP3 XK2) as XK3.
          assert (TKZ : d_alloc_n (zinl_mallocO_r2.zgrant d6 pb' (16 + newn)) + (1 + GzCloseM.GZCLOSE_TICKS_S) < 2^31)
            by (pose proof (ArmKitP.mf_alloc_n _ _ _ MFZ) as X; unfold ARM_TICKS_MAX in RMb; unfold GzCloseM.GZCLOSE_TICKS_S;
                clear - X RMb; lia).
          pose proof (zgrant_fields27 d6 pb' (16 + newn)) as (ZFa & ZFh & ZFt & ZFb & ZFp & ZFc & ZFs & ZFn & ZFst).
          pose proof (zgrow_fields27 c6 A (16 + newn)) as (ZGa & ZGh).
           
          apply implM_prefix.
          eapply (s27_m3 _ (ac_sp F - 336) (ac_sp F + 480) (Z.b2z (Z.odd b0)) (if Z.odd b0 then K_ZBUF else K_RAW) pp nn (Z.of_N md)
                    (1 + Z.of_N (Z.to_N bm mod 255)) (o16 mod nn) newn l16 (A + 16) (zinl_grantO_r2.zgrow_c c6 A (16 + newn)) (to_bytes cp0)
                    (repeat (Z_to_bv 8 0) (Z.to_nat newn)) m3 FR fc);
            [ clear - IMGS; lia | clear; lia | clear - SPB; lia | exact V3 | exact WFCZ | exact MI3 | exact SS3 | exact ZC3 | exact SRC3
            | rewrite to_bytes_length; clear - CLn NWR; lia
            | clear - DJ PPE; cbn [blk_addr blk_size fst snd] in DJ; lia
            | clear - RB1; lia
            | clear - RB5 NWR; lia
            | clear - RB4 ATOPS; lia
            | clear - Q1 Q3 Q4 PPE NWR ATOPS SPB; lia
            | clear - Q1 Q4 PPE ATOPS; lia
            | clear; destruct (Z.odd b0); cbn; lia
            | clear; destruct (Z.odd b0); unfold K_ZBUF, K_RAW; lia
            | exact SNR
            | clear - MD3; lia
            | exact MKR
            | exact OFR
            | clear - NWR SNR; lia
            | clear - L16R; lia
            | exact NSN
            | ].
          intros m5 w0 w1 w2 w3 w4 w5 w6.
          assert (M012 : md = 0%N \/ md = 1%N \/ md = 2%N) by (clear - MD3; lia).
          clearbody md. destruct M012 as [EM|[EM|EM]]; subst md.
          --  
             cbn [m5_out Z.of_N Z.eqb].
             intros V5 CP5 SN5 SRC5 MU5 WM5 MI5. apply evt_done.
             pose proof (ExitKitP.exit_kitP_munch _ m3 m5 MU5 WM5
                           (S_A27_G3.xk_c3_27 F A newn AOK RBR ltac:(clear - NWR; lia)) XK3) as XK5.
             cbn [N.eqb]. apply implMD_ret_bind. cbv beta iota.
             rewrite (set_rng_same (zinl_grantO_r2.zgrow_c c6 A (16 + newn))) in V5.
             assert (EN0 : newn = nn) by (apply NSN; discriminate).
             assert (OL : (Z.to_nat (o16 mod nn) < length cp0)%nat) by (unfold zlength in CL0; clear - CL0 OFR EN0; lia).
             assert (B0 : 0 <= nth (Z.to_nat (o16 mod nn)) cp0 0 < 256) by exact (proj1 (Forall_forall _ _) FBS' _ (nth_In _ _ OL)).
             assert (B0N : 0 <= nthN (Z.to_N (o16 mod nn)) cp0 0 < 256).
             { rewrite nthN_nth. replace (N.to_nat (Z.to_N (o16 mod nn))) with (Z.to_nat (o16 mod nn)) by (clear - OFR; lia). exact B0. }
             set (cp1 := set_nthN (Z.to_N (o16 mod nn)) cp0 (Z.lxor (nthN (Z.to_N (o16 mod nn)) cp0 0) (1 + Z.of_N (Z.to_N bm mod 255)))) in *.
             assert (CPY5 : rw_cells psegsS m5 (A + 16) [CB (Z.to_nat newn) (to_bytes cp1)]).
             { unfold flip_at in CP5. rewrite nth_to_bytes in CP5 by exact OL. rewrite unsigned_lit8' in CP5 by exact B0.
               rewrite to_bytes_length in CP5. unfold zlength in CL0. replace (length cp0) with (Z.to_nat newn) in CP5 by (clear - CL0; lia).
               subst cp1. rewrite set_nthN_set_nth, to_bytes_set_nth, nthN_nth.
               replace (N.to_nat (Z.to_N (o16 mod nn))) with (Z.to_nat (o16 mod nn)) by (clear - OFR; lia). exact CP5. }
             assert (CL1 : zlength cp1 = newn) by (subst cp1; unfold zlength; rewrite length_set_nthN; exact CLn).
             assert (CB1 : Forall (fun b => 0 <= b < 256) cp1).
             { subst cp1. apply ByteFacts.bytes_ok_set_nthN; [exact FBS'| apply ByteFacts.lxor_byte; [exact B0N| clear - MKR; lia]]. }
              
             assert (LC15 : rw_cells psegsS m5 (ac_sp F - 336) [CB 112 l1])
               by (eapply rw_cells_transport; [exact LC13| exact MU5| exact WM5| cbn; clear - RB4 ALO LO65 ATOPS; repeat split; lia]).
             assert (LC25 : rw_cells psegsS m5 (ac_sp F - 336 + 120) [CB 112 l2])
               by (eapply rw_cells_transport; [exact LC23| exact MU5| exact WM5| cbn; clear - RB4 ALO LO65 ATOPS; repeat split; lia]).
             assert (SV5 : rw_cells psegsS m5 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv))
               by (eapply rw_cells_transport; [exact SV3| exact MU5| exact WM5| rewrite cells_size_mapC8, SVL; unfold S_DS_SAVES_OFF; cbn;
                                               clear - RB4 ALO LO65 ATOPS; repeat split; lia]).
             pose proof (loc_merge m5 (ac_sp F - 336) l1 l2 (Z_to_bv 64 nn) LL1 LL2 LC15 SN5 LC25) as LCM5.
             assert (ST35 : stk psegsS m5 (ac_lo F) (ac_sp F - 336))
               by (eapply stk_transport_disjoint; [exact ST3| exact MU5| exact WM5| cbn; clear - RB4 ALO LO65 ATOPS; repeat split; lia]).
             assert (STF5 : stk psegsS m5 (ac_lo F) (ac_sp F)).
             { pose proof (stk_release psegsS m5 (ac_lo F) (ac_sp F - 336) _ ST35 LCM5 ltac:(clear - LO65; lia)) as S1.
               replace (ac_sp F - 336 + Z.of_nat (cells_size [CB 232 (l1 ++ le8 (Z_to_bv 64 nn) ++ l2)])) with (ac_sp F - 336 + S_DS_SAVES_OFF)
                 in S1 by (unfold S_DS_SAVES_OFF; cbn; clear; lia).
               pose proof (stk_release psegsS m5 (ac_lo F) _ (map C8 sv) S1 SV5 ltac:(unfold S_DS_SAVES_OFF; clear - LO65; lia)) as S2.
               rewrite cells_size_mapC8, SVL in S2. unfold S_DS_SAVES_OFF in S2.
               replace (ac_sp F - 336 + 232 + Z.of_nat (8 * 13)) with (ac_sp F) in S2 by (clear; lia). exact S2. }
             eapply (S_A27_G3.s27_grant_note zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd gz_defrep gz_infrep gz_rhinv
                       gz_whinv librep hp LR_FRAME LR_VM LR_ARENA TW ANOTE HPUT FILE
                       F d m sv (l1 ++ le8 (Z_to_bv 64 nn) ++ l2) d6 (zinl_mallocO_r2.zgrant d6 pb' (16 + newn)) s sZ m2 m3 m5 c6
                       (zinl_grantO_r2.zgrow_c c6 A (16 + newn)) LA LBL pb' A (if Z.odd b0 then K_ZBUF else K_RAW) newn cp1 0 (Z.odd b0) 0%N nn
                       (o16 mod nn) 0 (1 + Z.of_N (Z.to_N bm mod 255)));
               first [ exact XK5 | exact TK5 | exact TKZ | exact OB5
                     | exact (eq_trans SFa ZFa) | exact (eq_trans SFh ZFh) | exact (eq_trans SFt ZFt) | exact (eq_trans SFb ZFb)
                     | exact (eq_trans SFp ZFp) | exact (eq_trans SFc ZFc) | exact (eq_trans SFs ZFs) | exact (eq_trans SFn ZFn)
                     | exact (eq_trans SFst ZFst) | exact (eq_trans SGa ZGa) | exact (eq_trans SGh ZGh)
                     | exact ZFa | exact ZFh | exact ZFt | exact ZFb | exact ZFp | exact ZFc | exact ZFs | exact ZFn | exact ZFst
                     | exact ZGa | exact ZGh
                     | exact AOK | exact FRM | exact IB16 | exact IB26 | exact IB36 | exact ZC | exact CH3 | exact SC3 | exact HP3 | exact BRK3
                     | exact RBR | exact SYS3 | exact SB3 | exact (conj GZ6 ASTR6) | exact LR3 | exact MU5 | exact WM5 | exact MI5 | exact STF5 | exact V5
                     | exact REL3' | exact WF3' | exact CPY5 | exact CL1 | exact CB1 | exact HW6 | exact SNR | exact OFR | exact MKR | exact LCM5
                     | exact SV5 | exact SVL | exact PR3 | exact DIZ | exact MFZ | exact OBZ | reflexivity
                     | (clear - NWR SNR; lia) | (clear; destruct (Z.odd b0); reflexivity)
                     | (unfold ARM_OUT_MAX, ARM_NOTES_MAX; clear; lia) | (clear; lia) ].
          --  
             cbn [m5_out Z.of_N Z.eqb].
             intros V5 CP5 SN5 SRC5 MU5 WM5 MI5. apply evt_done.
             pose proof (ExitKitP.exit_kitP_munch _ m3 m5 MU5 WM5
                           (S_A27_G3.xk_c3_27 F A newn AOK RBR ltac:(clear - NWR; lia)) XK3) as XK5.
             cbn [N.eqb]. apply implMD_ret_bind. cbv beta iota.
             rewrite (set_rng_same (zinl_grantO_r2.zgrow_c c6 A (16 + newn))) in V5.
             assert (CPY5 : rw_cells psegsS m5 (A + 16) [CB (Z.to_nat newn) (to_bytes cp0)]).
             { rewrite to_bytes_length in CP5. unfold zlength in CL0. replace (length cp0) with (Z.to_nat newn) in CP5 by (clear - CL0; lia).
               exact CP5. }
             assert (LRR1 : 0 <= 1 + l16 mod nn <= 65536) by (clear - LENR SNR; lia).
             assert (LC15 : rw_cells psegsS m5 (ac_sp F - 336) [CB 112 l1])
               by (eapply rw_cells_transport; [exact LC13| exact MU5| exact WM5| cbn; clear - RB4 ALO LO65 ATOPS; repeat split; lia]).
             assert (LC25 : rw_cells psegsS m5 (ac_sp F - 336 + 120) [CB 112 l2])
               by (eapply rw_cells_transport; [exact LC23| exact MU5| exact WM5| cbn; clear - RB4 ALO LO65 ATOPS; repeat split; lia]).
             assert (SV5 : rw_cells psegsS m5 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv))
               by (eapply rw_cells_transport; [exact SV3| exact MU5| exact WM5| rewrite cells_size_mapC8, SVL; unfold S_DS_SAVES_OFF; cbn;
                                               clear - RB4 ALO LO65 ATOPS; repeat split; lia]).
             pose proof (loc_merge m5 (ac_sp F - 336) l1 l2 (Z_to_bv 64 nn) LL1 LL2 LC15 SN5 LC25) as LCM5.
             assert (ST35 : stk psegsS m5 (ac_lo F) (ac_sp F - 336))
               by (eapply stk_transport_disjoint; [exact ST3| exact MU5| exact WM5| cbn; clear - RB4 ALO LO65 ATOPS; repeat split; lia]).
             assert (STF5 : stk psegsS m5 (ac_lo F) (ac_sp F)).
             { pose proof (stk_release psegsS m5 (ac_lo F) (ac_sp F - 336) _ ST35 LCM5 ltac:(clear - LO65; lia)) as S1.
               replace (ac_sp F - 336 + Z.of_nat (cells_size [CB 232 (l1 ++ le8 (Z_to_bv 64 nn) ++ l2)])) with (ac_sp F - 336 + S_DS_SAVES_OFF)
                 in S1 by (unfold S_DS_SAVES_OFF; cbn; clear; lia).
               pose proof (stk_release psegsS m5 (ac_lo F) _ (map C8 sv) S1 SV5 ltac:(unfold S_DS_SAVES_OFF; clear - LO65; lia)) as S2.
               rewrite cells_size_mapC8, SVL in S2. unfold S_DS_SAVES_OFF in S2.
               replace (ac_sp F - 336 + 232 + Z.of_nat (8 * 13)) with (ac_sp F) in S2 by (clear; lia). exact S2. }
             eapply (S_A27_G3.s27_grant_note zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd gz_defrep gz_infrep gz_rhinv
                       gz_whinv librep hp LR_FRAME LR_VM LR_ARENA TW ANOTE HPUT FILE
                       F d m sv (l1 ++ le8 (Z_to_bv 64 nn) ++ l2) d6 (zinl_mallocO_r2.zgrant d6 pb' (16 + newn)) s sZ m2 m3 m5 c6
                       (zinl_grantO_r2.zgrow_c c6 A (16 + newn)) LA LBL pb' A (if Z.odd b0 then K_ZBUF else K_RAW) newn cp0 0 (Z.odd b0) 1%N nn
                       (o16 mod nn) (1 + l16 mod nn) (1 + Z.of_N (Z.to_N bm mod 255)));
               first [ exact XK5 | exact TK5 | exact TKZ | exact OB5
                     | exact (eq_trans SFa ZFa) | exact (eq_trans SFh ZFh) | exact (eq_trans SFt ZFt) | exact (eq_trans SFb ZFb)
                     | exact (eq_trans SFp ZFp) | exact (eq_trans SFc ZFc) | exact (eq_trans SFs ZFs) | exact (eq_trans SFn ZFn)
                     | exact (eq_trans SFst ZFst) | exact (eq_trans SGa ZGa) | exact (eq_trans SGh ZGh)
                     | exact ZFa | exact ZFh | exact ZFt | exact ZFb | exact ZFp | exact ZFc | exact ZFs | exact ZFn | exact ZFst
                     | exact ZGa | exact ZGh
                     | exact AOK | exact FRM | exact IB16 | exact IB26 | exact IB36 | exact ZC | exact CH3 | exact SC3 | exact HP3 | exact BRK3
                     | exact RBR | exact SYS3 | exact SB3 | exact (conj GZ6 ASTR6) | exact LR3 | exact MU5 | exact WM5 | exact MI5 | exact STF5 | exact V5
                     | exact REL3' | exact WF3' | exact CPY5 | exact CL0 | exact FBS' | exact HW6 | exact SNR | exact OFR | exact MKR | exact LCM5
                     | exact SV5 | exact SVL | exact PR3 | exact DIZ | exact MFZ | exact OBZ | exact LRR1 | reflexivity
                     | (clear - NWR SNR; lia) | (clear; destruct (Z.odd b0); reflexivity)
                     | (unfold ARM_OUT_MAX, ARM_NOTES_MAX; clear; lia) | (clear; lia) ].
          --  
             assert (EN2 : newn = nn) by (apply NSN; discriminate).
             assert (LB : 1 <= (if newn - o16 mod nn <? 1 + l16 mod nn then newn - o16 mod nn else 1 + l16 mod nn)
                          /\ o16 mod nn + (if newn - o16 mod nn <? 1 + l16 mod nn then newn - o16 mod nn else 1 + l16 mod nn) <= newn
                          /\ (if newn - o16 mod nn <? 1 + l16 mod nn then newn - o16 mod nn else 1 + l16 mod nn) <= 1 + l16 mod nn)
               by (clear - EN2 OFR LENR; destruct (Z.ltb_spec (newn - o16 mod nn) (1 + l16 mod nn)); lia).
             set (len' := if newn - o16 mod nn <? 1 + l16 mod nn then newn - o16 mod nn else 1 + l16 mod nn) in *.
             assert (ECL : clamp_len (l16 mod nn + 1) nn (o16 mod nn) = len').
             { subst len'. unfold clamp_len. clear - EN2 OFR LENR.
               destruct (Z.ltb_spec (l16 mod nn + 1 - 1) (nn - o16 mod nn)); destruct (Z.ltb_spec (newn - o16 mod nn) (1 + l16 mod nn)); lia. }
             assert (EM5 : forall (xq : Z) (yq : list byte), m5_out 2 (o16 mod nn) (1 + Z.of_N (Z.to_N bm mod 255)) (l16 mod nn + 1) nn xq yq
                                        = let '(bq, xr') := fillw (Z.to_nat len') (o16 mod nn) xq yq in (bq, xr', len')).
             { intros xq yq. unfold m5_out. rewrite ECL. change (2 =? 2) with true. cbv beta iota zeta.
               replace (len' =? 0) with false by (symmetry; apply Z.eqb_neq; clear - LB; lia). reflexivity. }
             cbn [Z.of_N]. rewrite EM5.
             pose proof REL3' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RNGE & _).
             pose proof (vw_rng _ WF3') as RNG.
             assert (LCP : (Z.to_nat (o16 mod nn) + Z.to_nat len' <= length (to_bytes cp0))%nat)
               by (rewrite to_bytes_length; unfold zlength in CL0; clear - CL0 LB OFR; lia).
             pose proof (fillw_fill_bytes (Z.to_nat len') (o16 mod nn) (mv_rng (zinl_grantO_r2.zgrow_c c6 A (16 + newn))) (to_bytes cp0)
                           ltac:(clear - OFR; lia) LCP) as [FW1 FW2].
             destruct (fillw (Z.to_nat len') (o16 mod nn) (mv_rng (zinl_grantO_r2.zgrow_c c6 A (16 + newn))) (to_bytes cp0)) as [cpw xw] eqn:EFW.
             cbn [fst snd] in FW1, FW2. rewrite RNGE in FW1, FW2.
             cbn beta iota.
             intros V5 CP5 SN5 SRC5 MU5 WM5 MI5. apply evt_done.
             pose proof (ExitKitP.exit_kitP_munch _ m3 m5 MU5 WM5
                           (S_A27_G3.xk_c3_27 F A newn AOK RBR ltac:(clear - NWR; lia)) XK3) as XK5.
             cbn [N.eqb]. cbv zeta.
             apply implMD_bind_assocS. unfold DslPrimD.dsl_fill. apply implMD_pure_bind.
             assert (EK : N.to_nat (Z.to_N len') = Z.to_nat len').
             { destruct LB as (LB1 & _ & _). clear - LB1. clearbody len'. clear - LB1. lia. }
             rewrite EK.
             destruct (fill_bytes (Z.to_nat len') (d_rng (zinl_mallocO_r2.zgrant d6 pb' (16 + newn))) []) as [fb xr] eqn:EFB.
             cbn [fst snd].
             apply implMD_ret_bind. cbv beta iota.
             cbn [fst snd] in FW1, FW2. subst cpw xw.
             pose proof (ByteFacts.fill_bytes_ok (Z.to_nat len') (d_rng (zinl_mallocO_r2.zgrant d6 pb' (16 + newn))) [] ltac:(constructor)) as FBO.
             rewrite EFB in FBO. cbn [fst] in FBO.
             pose proof (fill_bytes_length (Z.to_nat len') (d_rng (zinl_mallocO_r2.zgrant d6 pb' (16 + newn)))) as FBL.
             rewrite EFB in FBL. cbn [fst] in FBL.
             pose proof (KitFacts.fill_bytes_rng (Z.to_nat len') (d_rng (zinl_mallocO_r2.zgrant d6 pb' (16 + newn))) [] RNG) as FXR.
             rewrite EFB in FXR. cbn [snd] in FXR.
             set (cp2 := firstn (Z.to_nat (o16 mod nn)) cp0 ++ fb ++ skipn (Z.to_nat (o16 mod nn + len')) cp0) in *.
             assert (CPY5 : rw_cells psegsS m5 (A + 16) [CB (Z.to_nat newn) (to_bytes cp2)]).
             { subst cp2. rewrite !to_bytes_app, to_bytes_firstn, to_bytes_skipn, Z2Nat.inj_add by (clear - OFR LB; lia).
               rewrite to_bytes_length in CP5. unfold zlength in CL0. replace (length cp0) with (Z.to_nat newn) in CP5 by (clear - CL0; lia).
               exact CP5. }
             assert (CL2 : zlength cp2 = newn).
             { subst cp2. unfold zlength in *. rewrite !length_app, length_firstn, length_skipn, FBL.
               destruct LB as (LB1 & LB2 & _). clear - CL0 LB1 LB2 OFR. clearbody len'. revert CL0 LB1 LB2 OFR.
               generalize (o16 mod nn) (length cp0). intros o L X1 X2 X3 X4.
               rewrite Z2Nat.inj_add by (clear - X2 X4; lia). rewrite <- X1. f_equal.
               assert (Y : (Z.to_nat o + Z.to_nat len' <= L)%nat) by (clear - X1 X2 X3 X4; lia).
               revert Y. generalize (Z.to_nat o) (Z.to_nat len'). clear. intros a b Y. lia. }
             assert (CB2 : Forall (fun b => 0 <= b < 256) cp2).
             { subst cp2. apply Forall_app. split; [apply bytes_ok_firstn; exact FBS'|].
               apply Forall_app. split; [exact FBO| apply ByteFacts.bytes_ok_skipn; exact FBS']. }
             assert (LRR2 : 0 <= len' <= 65536) by (clear - LB LENR SNR; lia).
             pose proof (vm_wf_sd_rng _ xr WF3' FXR) as WF5.
             pose proof (vm_rel_sd_rng _ _ _ _ _ xr REL3') as REL5.
             pose proof (dinv_sd_rng _ xr DIZ WF5) as DI5.
             pose proof (mf_sd_rng _ _ _ xr MFZ) as MF5.
             assert (TK5 : d_alloc_n (sd_rng (zinl_mallocO_r2.zgrant d6 pb' (16 + newn)) xr) + (1 + GzCloseM.GZCLOSE_TICKS_S) < 2^31)
               by (pose proof (ArmKitP.mf_alloc_n _ _ _ MF5) as X; unfold ARM_TICKS_MAX in RMb; unfold GzCloseM.GZCLOSE_TICKS_S;
                   clear - X RMb; lia).
             pose proof (sd_rng_fields27 (zinl_mallocO_r2.zgrant d6 pb' (16 + newn)) xr)
               as (SFa & SFh & SFt & SFb & SFp & SFc & SFs & SFn & SFst & SFo).
             pose proof (set_rng_fields27 (zinl_grantO_r2.zgrow_c c6 A (16 + newn)) xr) as (SGa & SGh).
             assert (OB5 : d_out_bytes (sd_rng (zinl_mallocO_r2.zgrant d6 pb' (16 + newn)) xr) + 478 < 2^63)
               by (rewrite SFo; exact OBZ).
             assert (LC15 : rw_cells psegsS m5 (ac_sp F - 336) [CB 112 l1])
               by (eapply rw_cells_transport; [exact LC13| exact MU5| exact WM5| cbn; clear - RB4 ALO LO65 ATOPS; repeat split; lia]).
             assert (LC25 : rw_cells psegsS m5 (ac_sp F - 336 + 120) [CB 112 l2])
               by (eapply rw_cells_transport; [exact LC23| exact MU5| exact WM5| cbn; clear - RB4 ALO LO65 ATOPS; repeat split; lia]).
             assert (SV5 : rw_cells psegsS m5 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv))
               by (eapply rw_cells_transport; [exact SV3| exact MU5| exact WM5| rewrite cells_size_mapC8, SVL; unfold S_DS_SAVES_OFF; cbn;
                                               clear - RB4 ALO LO65 ATOPS; repeat split; lia]).
             pose proof (loc_merge m5 (ac_sp F - 336) l1 l2 (Z_to_bv 64 nn) LL1 LL2 LC15 SN5 LC25) as LCM5.
             assert (ST35 : stk psegsS m5 (ac_lo F) (ac_sp F - 336))
               by (eapply stk_transport_disjoint; [exact ST3| exact MU5| exact WM5| cbn; clear - RB4 ALO LO65 ATOPS; repeat split; lia]).
             assert (STF5 : stk psegsS m5 (ac_lo F) (ac_sp F)).
             { pose proof (stk_release psegsS m5 (ac_lo F) (ac_sp F - 336) _ ST35 LCM5 ltac:(clear - LO65; lia)) as S1.
               replace (ac_sp F - 336 + Z.of_nat (cells_size [CB 232 (l1 ++ le8 (Z_to_bv 64 nn) ++ l2)])) with (ac_sp F - 336 + S_DS_SAVES_OFF)
                 in S1 by (unfold S_DS_SAVES_OFF; cbn; clear; lia).
               pose proof (stk_release psegsS m5 (ac_lo F) _ (map C8 sv) S1 SV5 ltac:(unfold S_DS_SAVES_OFF; clear - LO65; lia)) as S2.
               rewrite cells_size_mapC8, SVL in S2. unfold S_DS_SAVES_OFF in S2.
               replace (ac_sp F - 336 + 232 + Z.of_nat (8 * 13)) with (ac_sp F) in S2 by (clear; lia). exact S2. }
             eapply (S_A27_G3.s27_grant_note zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd gz_defrep gz_infrep gz_rhinv
                       gz_whinv librep hp LR_FRAME LR_VM LR_ARENA TW ANOTE HPUT FILE
                       F d m sv (l1 ++ le8 (Z_to_bv 64 nn) ++ l2) d6 (sd_rng (zinl_mallocO_r2.zgrant d6 pb' (16 + newn)) xr) s sZ m2 m3 m5 c6
                       (set_rng (zinl_grantO_r2.zgrow_c c6 A (16 + newn)) xr) LA LBL pb' A (if Z.odd b0 then K_ZBUF else K_RAW) newn cp2 0 (Z.odd b0) 2%N nn
                       (o16 mod nn) len' (1 + Z.of_N (Z.to_N bm mod 255)));
               first [ exact XK5 | exact TK5 | exact TKZ | exact OB5
                     | exact (eq_trans SFa ZFa) | exact (eq_trans SFh ZFh) | exact (eq_trans SFt ZFt) | exact (eq_trans SFb ZFb)
                     | exact (eq_trans SFp ZFp) | exact (eq_trans SFc ZFc) | exact (eq_trans SFs ZFs) | exact (eq_trans SFn ZFn)
                     | exact (eq_trans SFst ZFst) | exact (eq_trans SGa ZGa) | exact (eq_trans SGh ZGh)
                     | exact ZFa | exact ZFh | exact ZFt | exact ZFb | exact ZFp | exact ZFc | exact ZFs | exact ZFn | exact ZFst
                     | exact ZGa | exact ZGh
                     | exact AOK | exact FRM | exact IB16 | exact IB26 | exact IB36 | exact ZC | exact CH3 | exact SC3 | exact HP3 | exact BRK3
                     | exact RBR | exact SYS3 | exact SB3 | exact (conj GZ6 ASTR6) | exact LR3 | exact MU5 | exact WM5 | exact MI5 | exact STF5 | exact V5
                     | exact REL5 | exact WF5 | exact CPY5 | exact CL2 | exact CB2 | exact HW6 | exact SNR | exact OFR | exact MKR | exact LCM5
                     | exact SV5 | exact SVL | exact PR3 | exact DI5 | exact MF5 | exact OBZ | exact LRR2 | reflexivity
                     | (clear - NWR SNR; lia) | (clear; destruct (Z.odd b0); reflexivity)
                     | (unfold ARM_OUT_MAX, ARM_NOTES_MAX; clear; lia) | (clear; lia) ].
  Qed.

   
   
   
  Theorem s27_core : arm_stmtSx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 27%N.
  Proof using ANOTE FILE FLAG HGET HPUT LR_ARENA LR_BYTES LR_FRAME LR_HP_NONE LR_HP_NZ LR_KINDS LR_VM MALLOC SLOTW TW ZALLOC.
    unfold arm_stmtSx.
    intros F d s ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK MI DINV ROOM NB0 SVL SV LC EGP ETP FRM FCAP GR EXK.
    subst gp tp.
    destruct MI as (c & MIc).
    pose proof MIc as (LA & LBL & V & REL & WF & CH & SC & HP & BRK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                       & SYS & SB & MEMI & ST & AUX & GZ).
    assert (AI : AINV librep hp F d s m c LA LBL) by (unfold AINV; repeat (split; [assumption|]); assumption).
    pose proof (aminv_machine hp F d s m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3)
      as (WFC & ATOPS & IMGS & SPB & A16 & ALO & LO65 & BUF0 & BUFT & PROGT & ARR).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19
                       & E20 & E21 & E22 & E23 & E24 & E25 & E26 & HSR & EB1 & EB2).
    pose proof (vw_cur _ WF) as (VC1 & VC2 & VC3). pose proof (vw_bits _ WF) as VBI. pose proof (vw_nbits _ WF) as VNB.
    destruct (loc_split m (ac_sp F - S_DS_FRAME) loc LC) as (l1 & z0 & l2 & LL1 & LL2 & LC1 & SN0 & LC2).
    set (P := to_bytes (d_prog d)) in *.
    assert (PB : u8ro psegsS m (mv_prog c) P) by (rewrite E1; exact PAY).
    assert (PL : Z.of_nat (length P) = mv_prog_len c) by (subst P; unfold to_bytes; rewrite length_map, E2; reflexivity).
    eapply (implMD_run_bind _ flagD); [intros st0; apply dsl_flag_run0; exact NB0|].
    eapply implMD_run_bind; [intros st0; exact (A26D.dsl_choice_run 3 _ st0)|].
    eapply implMD_run_bind; [intros st0; exact (A26D.dsl_hget_run _ _ st0)|].
     
    pose proof (vw_prog _ WF) as VPR. pose proof (vw_h_len _ WF) as DHL.
    rewrite a26_hgetD, !a26_choiceD.
    rewrite (flagD_fun d VPR ltac:(lia)). cbn [fst snd]. fold P.
    set (b0 := fst (obyte (d_fe d) P (d_pc d))) in *. set (pc1 := snd (obyte (d_fe d) P (d_pc d))) in *.
    pose proof (obyte_range (d_fe d) P (d_pc d) VC2) as [B0R P1R].
    rewrite (choiceD_fun 3 (sd_nbits (sd_bits (sd_pc d pc1) (Z.shiftr b0 1)) 7) ltac:(dproj; exact VPR) ltac:(dproj; lia)).
    cbn [fst snd N.eqb]. dproj. fold P.
    pose proof (obyte_range (d_fe d) P pc1 ltac:(lia)) as [B1R P2R].
    set (b1 := fst (obyte (d_fe d) P pc1)) in *. set (pc2 := snd (obyte (d_fe d) P pc1)) in *.
    unfold hgetD.
    rewrite (choiceD_fun (DSL_HANDLES DslZlib.Lz) (sd_pc (sd_nbits (sd_bits (sd_pc d pc1) (Z.shiftr b0 1)) 7) pc2)
               ltac:(dproj; exact VPR) ltac:(dproj; lia)).
    cbn [fst snd]. dproj. fold P.
    change (DSL_HANDLES DslZlib.Lz) with 16%N. cbn [N.eqb]. change (N.to_nat 16) with 16%nat.
    pose proof (obyte_range (d_fe d) P pc2 ltac:(lia)) as [B2R P3R].
    set (b2 := fst (obyte (d_fe d) P pc2)) in *. set (pc3 := snd (obyte (d_fe d) P pc2)) in *.
    rewrite ?sd_pc_sd_pc.
    pose proof (hscan_mscan hp 16 0 b2 (if Z.odd b0 then K_ZBUF else K_RAW) (d_h d) (mv_h c) HSR DHL B2R ltac:(lia)) as HSC.
    cbn [Z.to_N] in HSC. rewrite HSC.
     
    assert (NBc : mv_nbits c = 0) by (rewrite EB2; exact NB0).
    pose proof (s27_flag_views c P NBc) as (FV & FPC & FFE).
    rewrite E3, E5 in FV, FPC. fold b0 in FV. fold pc1 in FPC.
    assert (EQKIND : flag_val c P + 1 = (if Z.odd b0 then K_ZBUF else K_RAW))
      by (rewrite FV; unfold K_ZBUF, K_RAW; rewrite kind_of_odd; reflexivity).
     
    assert (EQIN : obyte (mv_frame_end (P_aflag.flag_vmc c P)) P (mv_pc (P_aflag.flag_vmc c P)) = (b1, pc2))
      by (rewrite FFE, FPC, E5; unfold b1, pc2; destruct (obyte (d_fe d) P pc1); reflexivity).
    assert (EQB2 : chb (set_pc (P_aflag.flag_vmc c P) pc2) P = b2 /\ chpc (set_pc (P_aflag.flag_vmc c P) pc2) = pc3).
    { pose proof (chb_obyte (set_pc (P_aflag.flag_vmc c P) pc2) P) as [C1 C2]. rewrite C1, C2.
      change (mv_frame_end (set_pc (P_aflag.flag_vmc c P) pc2)) with (mv_frame_end (P_aflag.flag_vmc c P)).
      change (mv_pc (set_pc (P_aflag.flag_vmc c P) pc2)) with pc2. rewrite FFE, E5. split; reflexivity. }
    apply implM_prefix.
    unfold wz. rewrite S27_ENTRY_eq.
    unfold S_TR_FRAME, S_DS_FRAME, S_V_OFF in *.
    eapply (s27_m1 FLAG HGET _ (ac_sp F - 336) (ac_sp F + 480) c P (Z_to_bv 64 z0) m FR fc ra
              (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) t0 t1 t2 (Z_to_bv 64 2) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              t3 t4 t5 t6).
    all: try lia.
    - exact V.
    - exact MEMI.
    - exact PB.
    - unfold u8_pre, VSIZE. split; [exact WFC|]. unfold zlength in *. repeat split; lia.
    - unfold flag_ok. rewrite EB1, EB2. lia.
    - exact SN0.
    -  
      intros m1 y1 y10 y11 y12 y13 y14 y15 y16 y27 COND V1 [svs SS1] PB1 MU1 WM1 MI1. apply evt_done.
      rewrite EQIN in COND, V1 |- *. cbn [fst snd] in COND, V1 |- *. rewrite (proj1 EQB2), (proj2 EQB2) in *. rewrite EQKIND in COND.
      assert (EV1 : P_aflag.flag_vmc c P = set_bits (set_pc c pc1) (Z.shiftr b0 1) 7).
      { unfold P_aflag.flag_vmc, flag_pc, flag_bits, flag_nbits. rewrite NBc, E3, E5. reflexivity. }
      rewrite EV1 in V1.
      set (d3 := sd_pc (sd_nbits (sd_bits (sd_pc d pc1) (Z.shiftr b0 1)) 7) pc3) in *.
      set (c3 := set_pc (set_pc (set_bits (set_pc c pc1) (Z.shiftr b0 1) 7) pc2) pc3) in *.
      assert (ESH : Z.shiftr b0 1 = b0 / 2) by (rewrite (Z.shiftr_div_pow2 b0 1) by lia; reflexivity).
      assert (REL3 : vm_rel hp (ac_pay F) (ac_cfg F) d3 c3) by (subst d3 c3; vm_rel_from REL).
      assert (WF3 : vm_wf d3) by (subst d3; rewrite ESH; destruct WF; constructor; dvcbn; try assumption; try lia).
      assert (AF3 : arm_frame d d3)
        by (subst d3; constructor; dvcbn; try reflexivity; try lia; try (eexists []; reflexivity);
            unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX; lia).
      pose proof (hs_rel_length _ _ _ HSR) as HLc.
       
      match goal with |- implM _ (?X _) _ _ _ => assert (MODEL : X = ret DSL_SKIP) end.
      { destruct COND as [NONE|(slot & SOME & ZZ)]; [rewrite NONE; reflexivity|].
        rewrite SOME. pose proof (mscan_range _ _ _ _ _ _ SOME) as [SR SK].
        destruct (nth_error (mv_h c) (Z.to_nat slot)) as [[[kd pp] nn]|] eqn:NTH; [| apply nth_error_None in NTH; lia].
        pose proof (hs_rel_nth_error hp _ _ _ _ _ _ HSR NTH) as (HK & HPP & PPR & HNN). rewrite nthN_nth.
        rewrite ?Z_nat_N by lia. try replace (N.to_nat (Z.to_N slot)) with (Z.to_nat slot) by lia.
        rewrite (nth_error_nth _ _ hzero NTH) in ZZ. unfold hnn, hpp in ZZ. cbn [fst snd] in ZZ.
        destruct (h_p (nth (Z.to_nat slot) (d_h d) h_empty)) as [o|] eqn:EP; [| reflexivity].
        destruct ZZ as [ZP|ZN]; [exfalso; try rewrite EP in HPP; subst pp; pose proof (LR_HP_NZ o 0 HPP); lia|].
        rewrite <- HNN, ZN. reflexivity. }
      rewrite MODEL. apply implMD_ret. apply evt_done.
       
      assert (ST1 : stk psegsS m1 (ac_lo F) (ac_sp F)) by (eapply U2Kit.stk_wmono; [exact ST| pose proof ATOP_lo; lia| exact WM1]).
      assert (LC1' : rw_cells psegsS m1 (ac_sp F - 336) [CB 112 l1])
        by (eapply rw_cells_transport; [exact LC1| exact MU1| exact WM1| cbn; lia]).
      assert (LC2' : rw_cells psegsS m1 (ac_sp F - 336 + 120) [CB 112 l2])
        by (eapply rw_cells_transport; [exact LC2| exact MU1| exact WM1| cbn; lia]).
      assert (SV1 : rw_cells psegsS m1 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv))
        by (eapply rw_cells_transport; [exact SV| exact MU1| exact WM1| rewrite cells_size_mapC8, SVL; unfold S_DS_SAVES_OFF; cbn; lia]).
      pose proof (loc_merge m1 (ac_sp F - 336) l1 l2 svs LL1 LL2 LC1' SS1 LC2') as LC3.
      eapply (s27_skip_post librep hp LR_FRAME LR_VM F d d3 s m m1 c c3 LA LBL).
      all: try first [exact AI| exact AOK| exact FRM| exact MU1| exact WM1| exact MI1| exact ST1| exact V1| exact REL3| exact WF3
                     | exact AF3| exact SV1| exact LC3| reflexivity].
      + unfold wbelow, S_V_OFF. repeat constructor; cbn; lia.
      + eapply (presS_of_munch_in F s (LA ++ LBL)); [exact HP| unfold S_DS_FRAME; lia| exact MU1| exact WM1|].
        unfold winArmS, winVS, winDS, S_V_OFF, S_DS_FRAME, S_DS_SAVES_OFF.
        apply Forall_forall. intros [l h] IN a Ha. cbn in IN, Ha.
        destruct IN as [IN|[IN|[IN|[]]]]; inversion IN; subst; lia.
    -  
      cbv zeta. intros m1 slot y11 y12 y13 y14 y15 y16 SOME HP1 HN1 V1 SS1 PB1 MU1 WM1 MI1. apply evt_done.
      rewrite EQIN in SOME, V1 |- *. cbn [fst snd] in SOME, V1 |- *. rewrite (proj1 EQB2), (proj2 EQB2) in *. rewrite EQKIND in SOME.
      assert (EV1 : P_aflag.flag_vmc c P = set_bits (set_pc c pc1) (Z.shiftr b0 1) 7).
      { unfold P_aflag.flag_vmc, flag_pc, flag_bits, flag_nbits. rewrite NBc, E3, E5. reflexivity. }
      rewrite EV1 in V1.
      set (c3 := set_pc (set_pc (set_bits (set_pc c pc1) (Z.shiftr b0 1) 7) pc2) pc3) in *.
      pose proof (hs_rel_length _ _ _ HSR) as HLc.
      rewrite SOME. pose proof (mscan_range _ _ _ _ _ _ SOME) as [SR SK].
      destruct (nth_error (mv_h c) (Z.to_nat slot)) as [[[kd pp] nn]|] eqn:NTH; [| exfalso; apply nth_error_None in NTH; lia].
      pose proof (hs_rel_nth_error hp _ _ _ _ _ _ HSR NTH) as (HK & HPP & PPR & HNN).
      rewrite (nth_error_nth _ _ hzero NTH) in HN1, HP1, SS1, SK |- *. unfold hnn, hpp, hkd in HN1, HP1, SS1, SK |- *.
      cbn [fst snd] in HN1, HP1, SS1, SK |- *.
      rewrite nthN_nth. rewrite ?Z_nat_N by lia. try replace (N.to_nat (Z.to_N slot)) with (Z.to_nat slot) by lia.
      set (eD := nth (Z.to_nat slot) (d_h d) h_empty) in *.
      destruct (h_p eD) as [o|] eqn:EP.
      2:{ exfalso. apply HP1. apply (proj1 (LR_HP_NONE pp)). exact HPP. }
      cbv beta iota. rewrite <- HNN. replace (nn =? 0) with false by (symmetry; apply Z.eqb_neq; exact HN1).
       
      assert (INeD : In eD (d_h d)) by (subst eD; apply nth_In; lia).
      assert (HKD : h_kind eD = (if Z.odd b0 then K_ZBUF else K_RAW)) by (rewrite <- HK; exact SK).
      assert (OBS : exists bs, o = ZO_raw bs \/ o = ZO_zbuf bs).
      { pose proof (proj1 (LR_KINDS m d (pws c) LA LBL LR) eD INeD) as (_ & _ & _ & _ & KRF & KZF & _).
        case_eq (Z.odd b0); intros ODD; rewrite ODD in HKD.
        - destruct (proj1 KZF HKD) as [bs Hb]. exists bs. right. congruence.
        - destruct (proj1 KRF HKD) as [bs Hb]. exists bs. left. congruence. }
      destruct OBS as [bs OBS].
      assert (EPN : h_p (nthN (Z.to_N slot) (d_h d) h_empty) = Some o)
        by (rewrite nthN_nth; replace (N.to_nat (Z.to_N slot)) with (Z.to_nat slot) by lia; exact EP).
      pose proof (LR_BYTES m d (pws c) LA LBL (Z.to_N slot) o bs LR ltac:(lia) EPN OBS) as (ENN & SRCB & pb & Ab & tb & INb & EPV & TB).
      pose proof (in_lib_arena _ _ INb) as INbL.
      pose proof (P_fr_mut2.arena_chain_sizes _ _ _ _ _ CH INbL) as TBR. cbn [blk_size snd] in TBR.
      rewrite nthN_nth in ENN. replace (N.to_nat (Z.to_N slot)) with (Z.to_nat slot) in ENN by lia. fold eD in ENN. rewrite <- HNN in ENN.
      assert (SNR : 0 < nn <= 65536) by (unfold zlength in ENN, TB; lia).
       
      eapply implMD_run_bind; [intros st0; exact (A26D.dsl_u16_run _ st0)|]. rewrite a26_u16D.
      rewrite (u16D_fun (sd_pc (sd_nbits (sd_bits (sd_pc d pc1) (Z.shiftr b0 1)) 7) pc3) ltac:(dproj; exact VPR) ltac:(dproj; lia)).
      cbn [fst snd]. dproj. fold P.
      pose proof (u16_bounds (d_fe d) P pc3 ltac:(lia)) as [O16R P4R].
      set (o16 := fst (u16_fun (d_fe d) P pc3)) in *. set (pc4 := snd (u16_fun (d_fe d) P pc3)) in *.
      eapply implMD_run_bind; [intros st0; exact (A26D.dsl_u16_run _ st0)|]. rewrite a26_u16D.
      rewrite (u16D_fun (sd_pc (sd_nbits (sd_bits (sd_pc d pc1) (Z.shiftr b0 1)) 7) pc4) ltac:(dproj; exact VPR) ltac:(dproj; lia)).
      cbn [fst snd]. dproj. fold P.
      pose proof (u16_bounds (d_fe d) P pc4 ltac:(lia)) as [L16R P5R].
      set (l16 := fst (u16_fun (d_fe d) P pc4)) in *. set (pc5 := snd (u16_fun (d_fe d) P pc4)) in *.
      eapply implMD_run_bind; [intros st0; exact (A26D.dsl_choice_run 255 _ st0)|]. rewrite !a26_choiceD.
      rewrite (choiceD_fun 255 (sd_pc (sd_nbits (sd_bits (sd_pc d pc1) (Z.shiftr b0 1)) 7) pc5) ltac:(dproj; exact VPR) ltac:(dproj; lia)).
      cbn [fst snd N.eqb]. dproj. fold P.
      pose proof (obyte_range (d_fe d) P pc5 ltac:(lia)) as [BMR P6R].
      set (bm := fst (obyte (d_fe d) P pc5)) in *. set (pc6 := snd (obyte (d_fe d) P pc5)) in *.
       
      assert (ESH : Z.shiftr b0 1 = b0 / 2) by (rewrite (Z.shiftr_div_pow2 b0 1) by lia; reflexivity).
      pose proof (vw_prog_len _ WF) as VPL.
      assert (WFC3 : vmc_wf c3)
        by (subst c3; apply set_pc_wf; [apply set_pc_wf; [apply set_bits_wf; [apply set_pc_wf; [exact WFC| unfold zlength in *; lia]| rewrite ESH; lia| lia]| unfold zlength in *; lia]| unfold zlength in *; lia]).
      assert (OP3 : opnd_pre (ac_sp F + 480) c3 P)
        by (unfold opnd_pre, VSIZE; split; [exact WFC3|]; subst c3; dvcbn; unfold zlength in *; repeat split; lia).
      pose proof (proj1 (Forall_forall _ _) (vw_h _ WF) eD INeD) as [HKR HNR].
      apply implM_prefix.
      eapply (s27_m2 _ (ac_sp F - 336) (ac_sp F + 480) pp nn (flag_val c P + 1) (b1 mod 3) (flag_val c P) c3 P m1 FR fc);
        [lia| lia| lia| exact V1| exact MI1| exact PB1
        | change (mv_prog c3) with (mv_prog c); change (mv_prog_len c3) with (mv_prog_len c); lia
        | exact OP3| lia| lia| |].
      +  
        intros m2 w10 w11 w12 w13 w14 CAP. exfalso.
        assert (NWL : forall md off, 0 <= off < nn -> newn_of md off nn <= nn)
          by (intros md off R; unfold newn_of; destruct (md =? 1); [destruct (off =? 0)|]; lia).
        pose proof (NWL (b1 mod 3) ((u16_fun (mv_frame_end c3) P (mv_pc c3)).1 mod nn) ltac:(apply Z.mod_pos_bound; lia)). lia.
      +  
        intros m2 w12 w13 w14 NC V2 PB2 MU2 WM2 MI2. apply evt_done.
        change (mv_pc c3) with pc3 in *.
        replace (mv_frame_end c3) with (d_fe d) in * by (rewrite <- E5; reflexivity).
        fold o16 pc4 in V2, NC |- *. fold l16 pc5 in V2, NC |- *. fold bm pc6 in V2, NC |- *.
        set (newn := newn_of (b1 mod 3) (o16 mod nn) nn) in *.
        assert (EMODE : Z.of_N (Z.to_N b1 mod 3) = b1 mod 3) by (rewrite N2Z.inj_mod, Z2N.id by lia; reflexivity).
        assert (ENW : (if (Z.to_N b1 mod 3 =? 1)%N then (if o16 mod nn =? 0 then 1 else o16 mod nn) else nn) = newn).
        { subst newn. unfold newn_of.
          destruct (N.eqb_spec (Z.to_N b1 mod 3) 1) as [EM1|EM1]; destruct (Z.eqb_spec (b1 mod 3) 1) as [EM2|EM2];
            try reflexivity; exfalso; clear - EMODE EM1 EM2; lia. }
        rewrite ENW.
        assert (EZB : zobj_bytes o = bs) by (destruct OBS as [-> | ->]; reflexivity). rewrite EZB.
        assert (OFR : 0 <= o16 mod nn < nn) by (apply Z.mod_pos_bound; lia).
        assert (NWR : 1 <= newn <= nn).
        { subst newn. unfold newn_of. destruct (b1 mod 3 =? 1); [| lia]. destruct (Z.eqb_spec (o16 mod nn) 0); lia. }
         
        unfold DslPrimD.dsl_dup.
        rewrite (lengthN_zfirstn newn bs ltac:(clear - NWR ENN; unfold zlength in *; lia)).
        change (DSL_BUF_MAX DslZlib.Lz) with 65536%N.
        rewrite !(proj2 (N.ltb_ge _ _)) by (clear - NWR SNR; lia). cbn [orb]. rewrite N.add_0_r.
        apply implMD_bind_assocS.
         
        set (d6 := sd_pc (sd_nbits (sd_bits (sd_pc d pc1) (Z.shiftr b0 1)) 7) pc6) in *.
        set (c6 := set_pc c3 pc6) in *.
        assert (MU12 : munch [(ac_sp F + 480 + 16, ac_sp F + 480 + 24); (ac_sp F + 480 + 576, ac_sp F + 480 + 584);
                              (ac_sp F - 336 + 112, ac_sp F - 336 + 120)] m m2).
        { eapply munch_trans; [exact MU1|]. eapply munch_weaken; [| exact MU2]. unfold sub_fp. cbn. intros x Hx. tauto. }
        assert (WM12 : wmono psegsS m m2) by (eapply wmono_trans; [exact WM1| exact WM2]).
        assert (ST2 : stk psegsS m2 (ac_lo F) (ac_sp F))
          by (eapply U2Kit.stk_wmono; [exact ST| clear - ALO; pose proof ATOP_lo; lia| exact WM12]).
        assert (REL6 : vm_rel hp (ac_pay F) (ac_cfg F) d6 c6) by (subst d6 c6 c3; vm_rel_from REL).
        assert (WF6 : vm_wf d6)
          by (subst d6; rewrite ESH; clear - WF B0R P1R P2R P3R P4R P5R P6R; destruct WF; constructor; dvcbn; try assumption; try lia).
        assert (AI6 : AINV librep hp F d6 s m2 c6 LA LBL).
        { eapply ainv_reframeL; try eassumption; try (subst d6 c6 c3; reflexivity).
          unfold wbelow, S_V_OFF. repeat constructor; cbn; lia. }
        destruct AI6 as (V6 & REL6' & WF6' & CH6 & SC6 & HP6 & BRK6 & LR6 & AEF6 & SO6 & PAY6 & CFG6 & IB16 & IB26 & IB36 & ERR6
                         & UP6 & UR6 & SYS6 & SB6 & MEMI6 & ST6 & AUX6 & GZ6 & ASTR6).
        pose proof (ZALLOC LR_FRAME LR_VM LR_ARENA MALLOC TW) as ZB.
        eapply implMD_bind.
        { eapply (ZB F d6 s m2 c6 LA LBL (ac_sp F - 336) newn FR fc); try eassumption.
          - exact (proj1 (stk_split psegsS m2 (ac_lo F) (ac_sp F - 336) (ac_sp F) ST6 ltac:(clear - LO65; lia))).
          - unfold dsl_zalloc_spec_r2.P_ZALLOC_STACK, RMALLOC_STACK. clear - LO65. lia.
          - unfold S_DS_FRAME. lia.
          - clear - A16. lia.
          - clear - NWR SNR. lia. }
        intros [|] dZ sZ msZ ZPO.
        *  
          exact (s27_granted F d s ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m AOK c MIc DINV ROOM NB0 SVL SV LC FRM (fun Hk => proj1 (FCAP Hk)) GR EXK LA LBL V REL WF CH SC HP BRK LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR SYS SB MEMI ST AUX (proj1 GZ) AI WFC ATOPS IMGS SPB A16 ALO LO65 BUF0 BUFT PROGT ARR E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 E15 E16 E17 E18 E19 E20 E21 E22 E23 E24 E25 E26 HSR EB1 EB2 VC1 VC2 VC3 VBI VNB l1 z0 l2 LL1 LL2 LC1 SN0 LC2 PB PL VPR DHL B0R P1R B1R P2R B2R P3R HSC NBc FV FPC FFE EQKIND EQIN EQB2 m1 slot y11 y12 y13 y14 y15 y16 SOME kd pp nn HP1 HN1 V1 SS1 PB1 MU1 WM1 MI1 EV1 HLc SR SK NTH HK o EP HPP PPR HNN INeD HKD bs OBS EPN ENN SRCB pb Ab tb INb EPV TB INbL TBR SNR O16R P4R L16R P5R BMR P6R ESH VPL WFC3 OP3 HKR HNR m2 w12 w13 w14 NC V2 PB2 MU2 WM2 MI2 EMODE ENW EZB OFR NWR MU12 WM12 ST2 REL6 WF6 V6 REL6' WF6' CH6 SC6 HP6 BRK6 LR6 AEF6 SO6 PAY6 CFG6 IB16 IB26 IB36 ERR6 UP6 UR6 SYS6 SB6 MEMI6 ST6 AUX6 GZ6 ZB dZ sZ msZ ZPO).
        *  
          destruct ZPO as (u0 & u1 & u2 & q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & u3 & u4 & u5 & u6 & m3 & -> & ZC & BRK3 & SYS3 & SB3 & RR).
          destruct RR as (-> & A0Z & V3 & CH3 & SC3 & HP3 & LR3).
          destruct ZC as (MI3 & ST3 & ERR3 & AUX3 & SOE & AEF3 & SO3 & PAY3 & CFG3 & UP3 & UR3 & KEEP3 & PRV3 & RP3).
          rewrite S27_RA_ZALLOC_ret, A0Z. unfold wz.
          cbv beta iota. apply implMD_ret_bind. cbv beta iota.
           
          assert (SV2 : rw_cells psegsS m2 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv))
            by (eapply rw_cells_transport; [exact SV| exact MU12| exact WM12| rewrite cells_size_mapC8, SVL; unfold S_DS_SAVES_OFF; cbn; lia]).
          assert (LC12 : rw_cells psegsS m2 (ac_sp F - 336) [CB 112 l1])
            by (eapply rw_cells_transport; [exact LC1| exact MU12| exact WM12| cbn; lia]).
          assert (LC22 : rw_cells psegsS m2 (ac_sp F - 336 + 120) [CB 112 l2])
            by (eapply rw_cells_transport; [exact LC2| exact MU12| exact WM12| cbn; lia]).
          assert (SS2 : rw_cells psegsS m2 (ac_sp F - 336 + 112) [C8 (Z_to_bv 64 nn)])
            by (eapply rw_cells_transport; [exact SS1| exact MU2| exact WM2| cbn; lia]).
          pose proof (loc_merge m2 (ac_sp F - 336) l1 l2 (Z_to_bv 64 nn) LL1 LL2 LC12 SS2 LC22) as LCM2.
          assert (LCM3 : rw_cells psegsS m3 (ac_sp F - 336) [CB 232 (l1 ++ le8 (Z_to_bv 64 nn) ++ l2)])
            by (apply KEEP3; [exact LCM2| lia| unfold S_V_OFF; cbn; lia]).
          assert (SV3 : rw_cells psegsS m3 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv))
            by (apply KEEP3; [exact SV2| unfold S_DS_SAVES_OFF; lia| rewrite cells_size_mapC8, SVL; unfold S_DS_SAVES_OFF, S_V_OFF; lia]).
          assert (STF : stk psegsS m3 (ac_lo F) (ac_sp F)).
          { pose proof (stk_release psegsS m3 (ac_lo F) (ac_sp F - 336) _ ST3 LCM3 ltac:(clear - LO65; lia)) as S1.
            replace (ac_sp F - 336 + Z.of_nat (cells_size [CB 232 (l1 ++ le8 (Z_to_bv 64 nn) ++ l2)])) with (ac_sp F - 336 + S_DS_SAVES_OFF)
              in S1 by (unfold S_DS_SAVES_OFF; cbn; lia).
            pose proof (stk_release psegsS m3 (ac_lo F) _ (map C8 sv) S1 SV3 ltac:(unfold S_DS_SAVES_OFF; clear - LO65; lia)) as S2.
            rewrite cells_size_mapC8, SVL in S2. unfold S_DS_SAVES_OFF in S2.
            replace (ac_sp F - 336 + 232 + Z.of_nat (8 * 13)) with (ac_sp F) in S2 by lia. exact S2. }
          assert (PR2 : presS F (winArmS F) m m2).
          { eapply (presS_of_munch_in F s (LA ++ LBL)); [exact HP| unfold S_DS_FRAME; lia| exact MU12| exact WM12|].
            unfold winArmS, winVS, winDS, S_V_OFF, S_DS_FRAME, S_DS_SAVES_OFF.
            apply Forall_forall. intros [l h] IN a Ha. cbn in IN, Ha.
            destruct IN as [IN|[IN|[IN|[]]]]; inversion IN; subst; lia. }
          assert (PR3 : presS F (winArmS F) m m3)
            by (eapply presS_trans; [exact PR2| eapply presS_mono; [intros a Ha; left; exact Ha| exact PRV3]]).
          assert (AF6 : arm_frame d d6)
            by (subst d6; clear - P1R P2R P3R P4R P5R P6R; constructor; dvcbn; try reflexivity; try lia; try (eexists []; reflexivity);
                unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX; lia).
           
          assert (ASTR3 : astr_okS m3).
          { pose proof ASTR6 as (saK & CK & AOKK). exists saK. split; [| exact AOKK].
            eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.PSpPres.rpres_rw_cells; [exact RP3| exact CK| |];
              replace (Z.of_nat (cells_size [CB 40001 saK])) with 40001 by (vm_compute; reflexivity).
            - unfold rclient_range, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; right; left; unfold S_SC_ASTR; cbn; lia.
            - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.zinl_mallocO_r2.vwin_al, S_SC_ASTR, S_V_OFF; cbn; intros; lia. }
          assert (MI6 : MemInvS librep hp F d6 sZ m3).
          { exists c6, LA, LBL. repeat (split; [assumption|]); assumption. }
          apply implM_prefix.
          eapply (s27_w5 _ 0 pp newn l16 nn m3 FR fc); [lia| lia| lia| |].
          -- intros _. apply evt_done. apply implMD_ret. apply evt_done.
             eapply (s27_post_minv librep hp F d d6 sZ m m3 sv (l1 ++ le8 (Z_to_bv 64 nn) ++ l2));
               [exact MI6| exact SV3| exact LCM3| exact PR3| exact AF6| exact FRM].
          -- intros QZ. exfalso. apply QZ. reflexivity.
  Qed.

   
  Lemma S_A27_of_core :
    arm_stmtSx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 27%N ->
    S_A27.S_A27_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using BK27S BKK27S.
    intros CORE. unfold S_A27.S_A27_stmt.
    exact (ArmBudS.arm_stmtSxB_of0 zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 27%N
             CORE BK27S BKK27S).
  Qed.

  Theorem S_A27_proof : S_A27.S_A27_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using ANOTE BK27S BKK27S FILE FLAG HGET HPUT LR_ARENA LR_BYTES LR_FRAME LR_HP_NONE LR_HP_NZ LR_KINDS LR_VM MALLOC SLOTW TW
              ZALLOC.
    exact (S_A27_of_core s27_core).
  Qed.
End Arm27S.
