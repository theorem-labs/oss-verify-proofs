(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipPutc Require Spec Results.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipQuery Require InspectUbsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzPutCallsU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib PA_lib PA_model PA_minv H_u16 U_u32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DinvKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudLift BlkLift LibInvD ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP ExitKitUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap GzRunFacts ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSExitP ZliftSRefileP SysCellsP GzStateP GzCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Step Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RDriver_kit GzqStmtSU GzReadFrameHU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPutArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzErrorS StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCloseS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU GzRepsC U_u16_SU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzArmCallSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A46_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require hget0_siteSU note_siteGSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP GzInHeapS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqLeaf GzPutRun GzWriteRun GzWriteRunPf GzPut_m GzWrite_m GzBoundS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzArmCallSUf GzRefileMachSU SU_A37_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require towrite_proof_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzPutSUw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWriteGrowth GzWriteGrowthPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A46_note GzPutArmSitesU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A46.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdErrno GzWrErrno.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSExitErrnoP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

Lemma S46_ENTRY_arm : SU_ARM_ENTRY 46 = S46_ENTRY.
Proof. vm_compute. reflexivity. Qed.

Lemma mf_sd_pc46 : forall (d : DS) x, d_pc d <= x <= d_fe d -> mf 0 d (sd_pc d x).
Proof. intros d x R. destruct d; constructor; cbn in *; try reflexivity; try lia; try (exists []; reflexivity). Qed.
Lemma vm_wf_sd_pc46 : forall (d : DS) x, vm_wf d -> d_op_off d <= x <= d_fe d -> vm_wf (sd_pc d x).
Proof. intros d x W R. destruct d. destruct W. constructor; cbn in *; try assumption; lia. Qed.
Lemma dinv_sd_pc46 : forall (d : DS) x, dinv d -> d_op_off d <= x <= d_fe d -> dinv (sd_pc d x).
Proof.
  intros d x DI R. destruct DI as [W L A H0 B I]. constructor.
  - apply vm_wf_sd_pc46; [exact W| exact R].
  - destruct d; exact L.
  - destruct d; exact A.
  - destruct d; exact H0.
  - destruct d; exact B.
  - destruct d; exact I.
Qed.
Lemma sd_pc_h46 : forall (d : DS) x, d_h (sd_pc d x) = d_h d.
Proof. intros d x. destruct d. reflexivity. Qed.
Lemma cells_size_map_C8_46 : forall (l : list word), Z.of_nat (cells_size (map C8 l)) = 8 * Z.of_nat (length l).
Proof.
  induction l as [|x l IH]; [reflexivity|]. cbn [map cells_size length]. rewrite Nat2Z.inj_add, IH. cbn [csize]. lia.
Qed.

 
Section Sim46.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variables PAY CFG : Z.
  Lemma u16_two_u8_46 : forall c P,
    H_u16.u16_val c P = U_u8.u8_val c P + 256 * U_u8.u8_val (set_pc c (U_u8.u8_pc c)) P
    /\ H_u16.u16_pc c P = U_u8.u8_pc (set_pc c (U_u8.u8_pc c)).
  Proof.
    intros c P. unfold H_u16.u16_val, H_u16.u16_pc, H_u16.u16_fun.
    rewrite !(U_u32.u8_val_obyte _ P), !(U_u32.u8_pc_obyte _ P). vmcbn.
    destruct (U_u32.obyte (mv_frame_end c) P (mv_pc c)) as [a pc1]. cbn [fst snd].
    destruct (U_u32.obyte (mv_frame_end c) P pc1) as [b pc2]. cbn [fst snd]. split; reflexivity.
  Qed.
  Lemma u16_sim46 : forall (d : DS) c, vm_rel hp PAY CFG d c -> vm_wf d ->
    fst (A26D.u16D d) = H_u16.u16_val c (to_bytes (d_prog d))
    /\ vm_rel hp PAY CFG (snd (A26D.u16D d)) (set_pc c (H_u16.u16_pc c (to_bytes (d_prog d))))
    /\ vm_wf (snd (A26D.u16D d)) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.dkeep d (snd (A26D.u16D d)).
  Proof.
    intros d c R WF. unfold A26D.u16D.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.u8_sim hp PAY CFG d c R WF) as (A1 & R1 & W1 & K1). destruct (A26D.u8D d) as [a d1]. cbn [fst snd] in *.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.u8_sim hp PAY CFG d1 _ R1 W1) as (A2 & R2 & W2 & K2). destruct (A26D.u8D d1) as [b d2]. cbn [fst snd] in *.
    pose proof (u16_two_u8_46 c (to_bytes (d_prog d))) as [EV EP].
    assert (EPG : d_prog d1 = d_prog d) by (destruct K1 as [? _]; assumption).
    rewrite EPG in A2. subst a b.
    split; [rewrite EV; reflexivity|]. split; [| split; [exact W2| eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.dkeep_trans; [exact K1| exact K2]]].
    rewrite EP. exact R2.
  Qed.
End Sim46.

 
Lemma lfr_putc46 : forall garb g a c, GzRunFacts.gz_lfr garb (fun hk => GzPut_m.gzputc_m hk g a c).
Proof.
  intros garb g a c. unfold GzPut_m.gzputc_m.
  GzWriteRunPf.lfrK ltac:(first [apply GzWriteRunPf.lfr_error_h | apply GzWriteRunPf.lfr_zero | apply GzWriteRunPf.lfr_write]).
Qed.



Lemma zlift_putc_addr46 : forall segs g a a' c (d : DS) (st : PState) Q ms x,
  (GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWrite_m.gz_wok g) ->
  GzPut_m.gzputc_m (ZHooksS.hooksS ZHooksD.G0) g a c (ZHooksS.gs0 d) = Prog.MRet x ->
  Monad.implM segs (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzPut_m.gzputc_m hk g a c) d) st Q ms ->
  Monad.implM segs (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzPut_m.gzputc_m hk g a' c) d) st Q ms.
Proof.
  intros segs g a a' c d st Q ms x W E H.
  pose proof (proj1 (GzipPutc.Results.scratch_independent (GzipPutc.Spec.put g c)
    (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) a a' x W) E) as E'.
  unfold GzipPutc.Spec.model in E'.
  cbn [GzipPutc.Spec.handle GzipPutc.Spec.character] in E'.
  unfold Monad.implM, ZHooksS.zliftS, bindD, getD in *. cbv beta in H |- *.
  rewrite Monad.mbind_mret in H. rewrite Monad.mbind_mret. cbv beta in H |- *. cbn [fst snd] in H |- *.
  rewrite E'. rewrite E in H. exact H.
Qed.

Section SU46.
  Context {rc : runConstT}.
  #[local] Abbreviation mem := (word -> option byte).
  Variable zstepS : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd : DslZlibS.zt -> Z -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.

  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
  Hypothesis LR_KINDS : LR_KINDS_lawSU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC librep hp.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawSU hp.
  Hypothesis LR_HP_SOME : LR_HP_SOME_lawSU hp.
  Hypothesis LR_REFILE_GZ : LR_REFILE_GZ_lawSU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC librep.
  Hypothesis LR_ZTINV : LR_ZTINV_lawSU librep.
  Hypothesis LR_BLKS : LR_BLKS_lawSU librep.
  Hypothesis Z46S : zstepS 46%N = GzPutArmsS.op_gz_putc raw_malloc raw_free ps_so set_so_ps.
  Hypothesis BK46S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 46%N.
  Hypothesis BKK46S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 46%N.
  Hypothesis HGET0 : hget0_siteSU.hget0_siteSU_stmt.
  Hypothesis NOTE : note_siteGSU.note_siteGSU_stmt.
   
  Hypothesis GZPUTC : @GzPutCallsU.gzputc_stmtU rc GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU
                        GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU
                        GzCallConcU.gzc_prelro0U GzCallConcU.gzc_bmapU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC.
  Hypothesis GZPUTC_RUN : GzPutRun.gzputc_run_stmt.

   
  Lemma presSU_of_munchG46 : forall F (Wp : Z -> Prop) (Wl : list (Z * Z)) (m m' : mem),
    (forall b a, In b (ac_lb F) -> blk_addr b <= a < blk_addr b + blk_size b -> a < ac_sp F - SU_DS_FRAME) ->
    GLOBALS_TOP <= ac_sp F - SU_DS_FRAME ->
    munch Wl m m' -> wmono psegsUS m m' ->
    Forall (fun iv : Z * Z => forall a, fst iv <= a < snd iv -> Wp a /\ ac_sp F - SU_DS_FRAME <= a) Wl ->
    presSU F Wp m m'.
  Proof.
    intros F Wp Wl m m' KB GT MU WM FW a Ha HC. split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    assert (OUT : forall x, (~ Wp x \/ x < ac_sp F - SU_DS_FRAME) -> outside Wl x).
    { intros x Hx. clear MU. induction Wl as [|[l h] Wr IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
      split; [| apply IH; exact F2]. intros R. destruct (F1 x R) as [F1a F1b]. destruct Hx as [Hx|Hx]; [apply Hx; exact F1a| lia]. }
    apply OUT. unfold pclientSU in HC.
    destruct HC as [[H1 H2]|[HC|[HC NU]]]; [left; exact H2| right| right].
    - destruct HC as (b & Hb & Hr). exact (KB b a Hb Hr).
    - unfold PRELRO_LO in HC. lia.
  Qed.

  Lemma presSU_monoG46 : forall F (W W' : Z -> Prop) (m m' : mem), presSU F W m m' -> (forall a, W a -> W' a) -> presSU F W' m m'.
  Proof using.
    intros F W W' m m' P H a Ha HC. apply P; [exact Ha|].
    unfold pclientSU in *. destruct HC as [[H1 H2]|HC]; [left; split; [exact H1| intros X; apply H2, H, X]| right; exact HC].
  Qed.

  

  Lemma su46_found_call :
    forall (F : actxSU)
      (d : DS)
      (st : PState)
      (t0 : word)
      (t1 : word)
      (t2 : word)
      (a6 : word)
      (a7 : word)
      (s4 : word)
      (s5 : word)
      (s6 : word)
      (s7 : word)
      (s8 : word)
      (s9 : word)
      (s10 : word)
      (s11 : word)
      (t3 : word)
      (t4 : word)
      (t5 : word)
      (t6 : word)
      (sv : list word)
      (loc : list byte)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (m : mem)
      (AOK : @suactx_ok rc F)
      (c : vmc)
      (NB0 : @d_nbits bptr zt zobj d = 0)
      (LSV : @length word sv = 13%nat)
      (FRM : frm0 fc)
      (FSZ : (28 <= 46)%N -> SysState.sysm_file_size (zt_sys (@d_t bptr zt zobj d)) <= SysState.FILE_MAX)
      (GR1 : 1 <= @d_steps bptr zt zobj d)
      (GR2 : forall (i : N) (g : GzStateS.gzst), (i < 16)%N -> @h_p zobj (@nthN (handle zobj) i (@d_h bptr zt zobj d) (@h_empty zobj)) = @Some zobj (ZO_gz g) -> GzBoundS.gz_runU (@d_steps bptr zt zobj d - 1) g)
      (XK : ExitKitUS.exit_kitSU m)
      (A16 : ac_sp F mod 16 = 0)
      (ALO : @ATOP rc <= ac_lo F)
      (ARS : ac_lo F + ARM_STACK_SU <= ac_sp F - SU_DS_FRAME)
      (ATR : ac_sp F + SU_TR_FRAME <= ac_ab F)
      (AB47 : ac_ab F <= 2 ^ 47)
      (PKC : pk_cfg (ac_k F) = ac_cfg F)
      (slot : N)
      (e : handle zobj)
      (d2 : DS := @sd_pc bptr zt zobj d (if @d_pc bptr zt zobj d <? @d_fe bptr zt zobj d then @d_pc bptr zt zobj d + 1 else @d_pc bptr zt zobj d))
      (c2 : vmc := set_pc c (if @d_pc bptr zt zobj d <? @d_fe bptr zt zobj d then @d_pc bptr zt zobj d + 1 else @d_pc bptr zt zobj d))
      (pv : Z := @nthN Z slot (pws c) 0)
      (A0R : 0 <= pv < 2 ^ 64)
      (SL : (slot < 16)%N)
      (EE : e = @nthN (handle zobj) slot (@d_h bptr zt zobj d) (@h_empty zobj))
      (HK : @h_kind zobj e = K_GZ)
      (HPN : @h_p zobj e <> @None zobj)
      (P0 : 0 < pv)
      (MF2 : mf 0 d d2)
      (CB2 : Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried)
      (P2 : list byte := to_bytes (@d_prog bptr zt zobj d2))
      (IB12 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB22 : ac_cfg F + @zlength Z (@d_cfg bptr zt zobj d2) <= ac_pay F)
      (IB32 : ac_pay F + @zlength Z (@d_prog bptr zt zobj d2) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (G232 : forall (i : N) (g : GzStateS.gzst), (i < 16)%N -> @h_p zobj (@nthN (handle zobj) i (@d_h bptr zt zobj d2) (@h_empty zobj)) = @Some zobj (ZO_gz g) -> GzBoundS.gz_runU (@d_steps bptr zt zobj d2) g)
      (PPOS2 : 0 < ac_pay F)
      (PTOP2 : ac_pay F + @zlength Z (@d_prog bptr zt zobj d2) <= @ATOP rc)
      (E21 : mv_prog c2 = ac_pay F)
      (E22 : mv_prog_len c2 = @zlength Z (@d_prog bptr zt zobj d2))
      (E23 : mv_pc c2 = @d_pc bptr zt zobj d2)
      (E24 : mv_op_off c2 = @d_op_off bptr zt zobj d2)
      (E25 : mv_frame_end c2 = @d_fe bptr zt zobj d2)
      (PLO : mv_prog c2 + mv_prog_len c2 <= ac_lo F)
      (cv : Z := (A26D.u16D d2).1)
      (UV3 : cv = H_u16.u16_val c2 (to_bytes (@d_prog bptr zt zobj d2)))
      (d3 : DS := (A26D.u16D d2).2)
      (z12 : word)
      (z13 : word)
      (z14 : word)
      (z15 : word)
      (m3 : mem)
      (c3 : vmc := set_pc c2 (H_u16.u16_pc c2 P2))
      (PC2 : @d_pc bptr zt zobj d2 <= @d_fe bptr zt zobj d2)
      (MF3 : mf 0 d2 d3)
      (DI3 : dinv d3)
      (DST3 : @d_steps bptr zt zobj d3 = @d_steps bptr zt zobj d2)
      (KP : @d_prog bptr zt zobj d3 = @d_prog bptr zt zobj d2)
      (KC : @d_cfg bptr zt zobj d3 = @d_cfg bptr zt zobj d2)
      (KFE : @d_fe bptr zt zobj d3 = @d_fe bptr zt zobj d2)
      (KH : @d_h bptr zt zobj d3 = @d_h bptr zt zobj d2)
      (KT : @d_t bptr zt zobj d3 = @d_t bptr zt zobj d2)
      (KA : @d_arena bptr zt zobj d3 = @d_arena bptr zt zobj d2)
      (KB : @d_blocks bptr zt zobj d3 = @d_blocks bptr zt zobj d2)
      (KS : @d_sched32 bptr zt zobj d3 = @d_sched32 bptr zt zobj d2)
      (KN : @d_alloc_n bptr zt zobj d3 = @d_alloc_n bptr zt zobj d2)
      (KOB : @d_out_bytes bptr zt zobj d3 = @d_out_bytes bptr zt zobj d2)
      (KOW : @d_out_written bptr zt zobj d3 = @d_out_written bptr zt zobj d2)
      (KDG : @d_digest bptr zt zobj d3 = @d_digest bptr zt zobj d2)
      (KTE : @d_terse bptr zt zobj d3 = @d_terse bptr zt zobj d2)
      (SV3 : rw_cells psegsUS m3 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (@map word cell C8 sv))
      (LOC3 : rw_cells psegsUS m3 (ac_sp F - SU_DS_FRAME) [CB 248 loc])
      (PRA3 : presSU F (winArmSU F) m m3)
      (PNZ : pv <> 0)
      (PVE : pv = @nthN Z slot (pws c) 0)
      (KH3 : @d_h bptr zt zobj d3 = @d_h bptr zt zobj d2)
      (DH3 : @d_h bptr zt zobj d3 = @d_h bptr zt zobj d)
      (PWS3 : pws c3 = pws c)
      (KE : forall e : handle zobj, @In (handle zobj) e (@d_h bptr zt zobj d3) -> (@h_kind zobj e = K_DEF <-> exists (z : zstrm) (ds : deflate_state), @h_p zobj e = @Some zobj (ZO_def z ds)) /\ (@h_kind zobj e = K_INF <-> exists (z : zstrm) (st : inflate_state), @h_p zobj e = @Some zobj (ZO_inf z st)) /\ (@h_kind zobj e = 0 -> @h_p zobj e = @None zobj) /\ (exists pv : Z, hp (@h_p zobj e) pv /\ 0 <= pv < 2 ^ 64) /\ (@h_kind zobj e = K_RAW <-> exists bs : list Z, @h_p zobj e = @Some zobj (ZO_raw bs)) /\ (@h_kind zobj e = K_ZBUF <-> exists bs : list Z, @h_p zobj e = @Some zobj (ZO_zbuf bs)) /\ (@h_kind zobj e = K_GZ <-> exists g : GzStateS.gzst, @h_p zobj e = @Some zobj (ZO_gz g)) /\ (@h_kind zobj e = K_FD <-> exists fd : Z, @h_p zobj e = @Some zobj (ZO_fd fd)))
      (EIN : @In (handle zobj) e (@d_h bptr zt zobj d3))
      (KGZ : @h_kind zobj e = K_GZ <-> exists g : GzStateS.gzst, @h_p zobj e = @Some zobj (ZO_gz g))
      (g : GzStateS.gzst)
      (HPG : @h_p zobj e = @Some zobj (ZO_gz g))
      (HPG3 : @h_p zobj (@nthN (handle zobj) slot (@d_h bptr zt zobj d3) (@h_empty zobj)) = @Some zobj (ZO_gz g))
      (LA4 : list block)
      (LBL4 : list block)
      (MNL4 : @MemInvSUcNL rc hp F d3 st m3 c3 LA4 LBL4 (Z_to_bv 64 (zt_errno (@d_t bptr zt zobj d3))))
      (LR4 : librep m3 d3 (pws c3) LA4 LBL4)
      (HP4 : @RHEAP rc st (ac_lb F ++ LA4 ++ LBL4) m3)
      (BRK4 : Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried)
      (B14 : blk_addr (ac_buf F) <= ac_cfg F)
      (B24 : ac_cfg F + @zlength Z (@d_cfg bptr zt zobj d3) <= ac_pay F)
      (B34 : ac_pay F + @zlength Z (@d_prog bptr zt zobj d3) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (GZB4 : forall (i : N) (g : GzStateS.gzst), (i < 16)%N -> @h_p zobj (@nthN (handle zobj) i (@d_h bptr zt zobj d3) (@h_empty zobj)) = @Some zobj (ZO_gz g) -> GzBoundS.gz_runU (@d_steps bptr zt zobj d3) g)
      (KG4 : forall (i : N) (g : GzStateS.gzst), (i < 16)%N -> @h_p zobj (@nthN (handle zobj) i (@d_h bptr zt zobj d3) (@h_empty zobj)) = @Some zobj (ZO_gz g) -> GzStateP.gz_handle_inv psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC m3 (LibBlkMap.bmap (@d_blocks bptr zt zobj d3) LBL4) (@nthN Z i (pws c3) 0) g)
      (HINV4 : GzStateP.gz_handle_inv psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC m3 (LibBlkMap.bmap (@d_blocks bptr zt zobj d3) LBL4) pv g)
      (HPGd : @h_p zobj (@nthN (handle zobj) slot (@d_h bptr zt zobj d) (@h_empty zobj)) = @Some zobj (ZO_gz g))
      (KT3 : @d_t bptr zt zobj d3 = @d_t bptr zt zobj d2)
      (KA3 : @d_arena bptr zt zobj d3 = @d_arena bptr zt zobj d2)
      (KB3 : @d_blocks bptr zt zobj d3 = @d_blocks bptr zt zobj d2)
      (KS3 : @d_sched32 bptr zt zobj d3 = @d_sched32 bptr zt zobj d2)
      (KN3 : @d_alloc_n bptr zt zobj d3 = @d_alloc_n bptr zt zobj d2)
      (KOB3 : @d_out_bytes bptr zt zobj d3 = @d_out_bytes bptr zt zobj d2)
      (DT2 : @d_t bptr zt zobj d2 = @d_t bptr zt zobj d)
      (DB2 : @d_blocks bptr zt zobj d2 = @d_blocks bptr zt zobj d)
      (DN2 : @d_alloc_n bptr zt zobj d2 = @d_alloc_n bptr zt zobj d)
      (DO2 : @d_out_bytes bptr zt zobj d2 = @d_out_bytes bptr zt zobj d)
      (DS2 : @d_steps bptr zt zobj d2 = @d_steps bptr zt zobj d)
      (DL2 : @d_live bptr zt zobj d2 = @d_live bptr zt zobj d)
      (DA2 : @d_arena bptr zt zobj d2 = @d_arena bptr zt zobj d)
      (DB3 : @d_blocks bptr zt zobj d3 = @d_blocks bptr zt zobj d)
      (DN3 : @d_alloc_n bptr zt zobj d3 = @d_alloc_n bptr zt zobj d)
      (DO3 : @d_out_bytes bptr zt zobj d3 = @d_out_bytes bptr zt zobj d)
      (DS3 : @d_steps bptr zt zobj d3 = @d_steps bptr zt zobj d)
      (PTR : 0 < pv /\ pv mod 8 = 0)
      (ROOM4 : arm_room d3)
      (PERM4 : @Permutation N (@map (N * (bptr * Z)) N (@fst N (bptr * Z)) (@d_blocks bptr zt zobj d3)) (Spec.DslSpec.LibInvD.slots_blks (@d_h bptr zt zobj d3)))
      (LBLR4 : LibBlkMap.lbl_rel (@d_blocks bptr zt zobj d3) LBL4)
      (ND4 : @List.NoDup N (@map (N * (bptr * Z)) N (@fst N (bptr * Z)) (@d_blocks bptr zt zobj d3)))
      (GIH : GzStateP.gz_in_heap (LibBlkMap.bmap (@d_blocks bptr zt zobj d3) LBL4) g ([] ++ LBL4))
      (SPR : ac_lo F + GzPutSUw.GZPUTC_DEPTH_U <= ac_sp F - SU_DS_FRAME)
      (SP16 : (ac_sp F - SU_DS_FRAME) mod 16 = 0)
      (RUNg : GzBoundS.gz_runU (@d_steps bptr zt zobj d - 1) g)
      (STP4 : 0 <= @d_steps bptr zt zobj d3 <= @d_budget bptr zt zobj d3)
      (BUD4 : 0 <= @d_budget bptr zt zobj d3 <= @d_step_max bptr zt zobj d3)
      (SMX4 : @d_step_max bptr zt zobj d3 = 1024 \/ @d_step_max bptr zt zobj d3 = 4096 \/ @d_step_max bptr zt zobj d3 = 16384 \/ @d_step_max bptr zt zobj d3 = 65536)
      (SUM62 : GzBoundS.gz_sum g < 2 ^ 62)
      (CVR : 0 <= cv < 2 ^ 16)
      (WOKW : GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWriteRun.gz_wokw g)
      (WOK : GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWrite_m.gz_wok g)
      (RUNS : @GzRunS.gz_runS (Z * GzStateS.gzst) 16 16 ZHooksD.G0 (fun hk : ZHooksS.gzhooks ZHooksS.zgS => @GzPut_m.gzputc_m ZHooksS.zgS hk g (@bv_unsigned 64 (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) - GzPutSUw.GZPUTC_FRAME_U + 7) cv) (GzStateS.gz_blks g) (fun (r : Z * GzStateS.gzst) (kept : list N) => (GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWriteRun.wrel g r kept) /\ (GzStateS.gz_mode g <> GzStateS.GZ_WRITE -> r = (-1, g) /\ @Permutation N (GzStateS.gz_blks g) kept) /\ (r.1 = -1 \/ 0 <= r.1 < 256) /\ (GzStateS.gz_posbound g -> GzStateS.gz_u32 (GzStateS.gz_have g) -> GzStateS.gz_pos g + GzStateS.gz_skip g + GzStateS.gz_have g + 1 <= GzStateS.GZ_OFF_MAX -> GzStateS.gz_posbound r.2)))
      (RUNL : @GzRunFacts.gz_runL (Z * GzStateS.gzst) 16 16 ZHooksD.G0 (fun hk : ZHooksS.gzhooks ZHooksS.zgS => @GzPut_m.gzputc_m ZHooksS.zgS hk g (@bv_unsigned 64 (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) - GzPutSUw.GZPUTC_FRAME_U + 7) cv) (GzStateS.gz_blks g) (fun (r : Z * GzStateS.gzst) (kept : list N) => (GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWriteRun.wrel g r kept) /\ (GzStateS.gz_mode g <> GzStateS.GZ_WRITE -> r = (-1, g) /\ @Permutation N (GzStateS.gz_blks g) kept) /\ (r.1 = -1 \/ 0 <= r.1 < 256) /\ (GzStateS.gz_posbound g -> GzStateS.gz_u32 (GzStateS.gz_have g) -> GzStateS.gz_pos g + GzStateS.gz_skip g + GzStateS.gz_have g + 1 <= GzStateS.GZ_OFF_MAX -> GzStateS.gz_posbound r.2)))
      (SWF4 : SysState.sys_wf (zt_sys (@d_t bptr zt zobj d3)))
      (a0' : Z * GzStateS.gzst)
      (gh' : ZHooksS.zgS)
      (EQR : @GzPut_m.gzputc_m ZHooksS.zgS (ZHooksS.hooksS ZHooksD.G0) g (@bv_unsigned 64 (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) - GzPutSUw.GZPUTC_FRAME_U + 7) cv (@ZHooksS.gs0 bptr d3) = @Prog.MRet (Z * GzStateS.gzst * ZHooksS.zgS) (a0', gh'))
      (S32R : ZHooksS.gs_sched32 gh' = ZHooksS.gs_sched32 (@ZHooksS.gs0 bptr d3))
      (CFGR : ZHooksS.gs_cfg gh' = ZHooksS.gs_cfg (@ZHooksS.gs0 bptr d3))
      (NTR : Z.of_nat (GzRunS.gz_ntick (ZHooksS.gs_log gh')) <= 16)
      (PKR : GzRunS.gz_peak 0 (@rev ZHooksD.zev (ZHooksS.gs_log gh')) <= 16)
      (RR : (GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWriteRun.wrel g a0' (GzRunS.gz_kept (GzStateS.gz_blks g) (@rev ZHooksD.zev (ZHooksS.gs_log gh')))) /\ (GzStateS.gz_mode g <> GzStateS.GZ_WRITE -> a0' = (-1, g) /\ @Permutation N (GzStateS.gz_blks g) (GzRunS.gz_kept (GzStateS.gz_blks g) (@rev ZHooksD.zev (ZHooksS.gs_log gh')))) /\ (a0'.1 = -1 \/ 0 <= a0'.1 < 256) /\ (GzStateS.gz_posbound g -> GzStateS.gz_u32 (GzStateS.gz_have g) -> GzStateS.gz_pos g + GzStateS.gz_skip g + GzStateS.gz_have g + 1 <= GzStateS.GZ_OFF_MAX -> GzStateS.gz_posbound a0'.2))
      (AN4 : 0 <= @d_alloc_n bptr zt zobj d3 < 2 ^ 31)
      (TKS : ZHooksS.gs_tick gh' = @d_alloc_n bptr zt zobj d3 + Z.of_nat (GzRunS.gz_ntick (ZHooksS.gs_log gh'))),
    @implM PState psegsUS (Z * DS) ((' (r, g') <- @ZHooksS.zliftS PState bptr raw_malloc raw_free (Z * GzStateS.gzst) ZHooksD.G0 (fun hk : ZHooksS.gzhooks ZHooksS.zgS => @GzPut_m.gzputc_m ZHooksS.zgS hk g GzPutArmsS.GZ_ADDR_ANY cv);; @GzPutArmsS.gz_hstore PState bptr slot K_GZ (ZO_gz g') (@h_n zobj e);;; @znote PState bptr ps_so set_so_ps (s (String.String (Ascii.Ascii true true true false false true true false) (String.String (Ascii.Ascii false true false true true true true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii true false true false true true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))))))))) ++ sdecZ cv ++ s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))) ++ sdecZ r ++ s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))) ++ sdecZ (GzPutArmsS.gz_errS g') ++ [10]);;; @ret PState bptr zt zobj Z (if r <? 0 then DSL_LIBERR else DSL_OK)) d3) st (@arm_postSU rc librep hp F 46 d m sv (wz (ac_gp F)) (wz RATP)) (MS (mkR (Z_to_bv 64 S46_RET_GZPC) (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) t0 t1 t2 (Z_to_bv 64 (ac_sp F + SU_V_OFF)) (Z_to_bv 64 2) (Z_to_bv 64 pv) (Z_to_bv 64 cv) z12 z13 z14 z15 a6 a7 (Z_to_bv 64 cv) (Z_to_bv 64 pv) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (Z_to_bv 64 AddrUS.f_gzputc) fc (@None word) m3 (seg_rom psegsUS)).
  Proof.
    intros F d st t0 t1 t2 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m AOK c NB0 LSV FRM FSZ GR1 GR2 XK A16 ALO ARS ATR AB47 PKC slot e d2 c2 pv A0R SL EE HK HPN P0 MF2 CB2 P2 IB12 IB22 IB32 G232 PPOS2 PTOP2 E21 E22 E23 E24 E25 PLO cv UV3 d3 z12 z13 z14 z15 m3 c3 PC2 MF3 DI3 DST3 KP KC KFE KH KT KA KB KS KN KOB KOW KDG KTE SV3 LOC3 PRA3 PNZ PVE KH3 DH3 PWS3 KE EIN KGZ g HPG HPG3 LA4 LBL4 MNL4 LR4 HP4 BRK4 B14 B24 B34 GZB4 KG4 HINV4 HPGd KT3 KA3 KB3 KS3 KN3 KOB3 DT2 DB2 DN2 DO2 DS2 DL2 DA2 DB3 DN3 DO3 DS3 PTR ROOM4 PERM4 LBLR4 ND4 GIH SPR SP16 RUNg STP4 BUD4 SMX4 SUM62 CVR WOKW WOK RUNS RUNL SWF4 a0' gh' EQR S32R CFGR NTR PKR RR AN4 TKS.
      

      eapply implMD_bind.
      { eapply (zlift_putc_addr46 psegsUS g _ GzPutArmsS.GZ_ADDR_ANY cv d3 st _ _ _ WOK EQR).
        eapply (ZliftSExitErrnoP.zliftS_exit_implM_errno _ _ ZHooksD.G0 _ d3 a0' gh' st _ _ EQR).
        eapply (ZliftSRefileP.zliftS_refile raw_malloc raw_free _ _ ZHooksD.G0 _ snd _ 16 16 d3 slot g st _ _ RUNL).
        - intros a kept (RW & RN & _). destruct (Z.eq_dec (GzStateS.gz_mode g) GzStateS.GZ_WRITE) as [WM|WM].
          + exact (proj1 (proj2 (RW WM))).
          + destruct (RN WM) as [-> P]. exact P.
        - exact SWF4.
        - exact HPG3.
        - exact PERM4.
        - exact ND4.
        - exact (proj1 (di_ids _ DI3)).
        - lia.
        - destruct ROOM4 as (_ & RM42 & _). unfold ARM_TICKS_MAX in RM42. lia.
        -  
          lazymatch goal with
          | |- Monad.implM _ _ _ _ (MS (mkR ?w1 ?w2 ?w3 ?w4 ?w5 ?w6 ?w7 ?w8 ?w9 ?w10 ?w11 ?w12 ?w13 ?w14 ?w15 ?w16 ?w17 ?w18
                                          ?w19 ?w20 ?w21 ?w22 ?w23 ?w24 ?w25 ?w26 ?w27 ?w28 ?w29 ?w30 ?w31) _ _ _ _ _ _) =>
              eapply (GZPUTC w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26
                        w27 w28 w29 w30 w31 FR fc m3 st d3 (ac_lb F ++ LA4) LBL4 pv cv g (ac_lo F) (ac_ab F))
          end.
          + apply unsigned_lit. exact A0R.
          + exact (proj1 PTR).
          + unfold GzHandleSU.gz_ptrU. exact PTR.
          + reflexivity.
          + lia.
          + exact (proj1 HINV4).
          + exact GIH.
          + exact (proj2 (proj2 HINV4)).
          + intros RM. exact (proj1 (proj1 (proj2 HINV4) RM)).
          + intros _. exact (proj1 RUNg).
          + unfold GzStateS.GZ_OFF_MAX. unfold GzBoundS.gz_sum in SUM62. lia.
          + eapply (GzArmCallSU.minv_gz_call_preU librep hp F d3 st m3 c3 LA4 LBL4 (ac_sp F - SU_DS_FRAME)
                      GzPutSUw.GZPUTC_DEPTH_U GzPutCallsU.GZPUTC_TICKS_U);
              first [ exact AOK | exact MNL4 | exact LR4 | exact LR_BLKS | exact DI3 | exact ROOM4 | exact FRM
                    | exact (GzPutArmSitesU.loc_presSU F m m3 XK PRA3)
                    | (apply Z.leb_le; vm_compute; reflexivity)
                    | (split; apply Z.leb_le; vm_compute; reflexivity)
                    | (vm_compute; reflexivity)
                    | (unfold GzArmCallSU.gzarm_spU; clear - A16 ALO ARS ATR AB47; lia)
                    | (idtac "SU46_SLOW_PRE1"; unfold GzArmCallSU.gzarm_spU; lia)
                    | (idtac "SU46_SLOW_PRE2"; lia)
                    | (match goal with |- ?G => idtac "SU46_PRE_LEFT" G end; fail 1) ]. }
      cbv beta. intros [r g'] d5 st5 ms5 ((PO5 & RF5) & EA5 & ZX5 & AN5 & SO5 & ZE5).
      cbn [fst snd] in EA5, ZX5, AN5, RF5, ZE5.
      unfold GzPutSUw.gzput_postU in PO5. cbv beta iota in PO5.
      destruct PO5 as (q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & q8 & q9 & q10 & q11 & q12 & q13 & F5 & fc5 & m5 & LBL5
                       & -> & POST5 & LK5 & GZR5 & GIH5 & HW5 & HR5).
       
      pose proof EQR as EQ5. rewrite <- EA5 in EQ5.
      pose proof HINV4 as ((pa7 & ma7 & ia7 & oa7 & nx7 & st7 & jk7 & hw7 & ef7 & rs7 & fn7 & ni7 & no7 & ao7 & pd17 & pd27
                            & zr17 & zr27 & BI4 & _ & _ & _ & _ & _ & RG4 & _) & _).
      destruct (GzWriteGrowthPf.gzputc_growth g _ cv (ZHooksS.gs0 d3) gh' r g' WOKW (proj1 RG4) (proj1 RUNg)
                  ltac:(unfold GzBoundS.GZ_OFF_MAX; lia) SWF4 EQ5) as (LOWg' & SUMg' & MODEg').
       
      assert (HR5c : GzStateS.gz_mode g' = GzStateS.GZ_READ ->
                     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC m5 (LibBlkMap.bmap (d_blocks d5) LBL5) pv g').
      { intros RM5. split; [exact (HR5 RM5)|].
        assert (RMg : GzStateS.gz_mode g = GzStateS.GZ_READ) by (rewrite <- MODEg'; exact RM5).
        assert (NWg : GzStateS.gz_mode g <> GzStateS.GZ_WRITE)
          by (intros WM; rewrite RMg in WM; vm_compute in WM; discriminate WM).
        pose proof RR as RR5. rewrite <- EA5 in RR5. destruct RR5 as (_ & RN5 & _).
        destruct (RN5 NWg) as [EQg _]. injection EQg as _ EQg'. rewrite EQg'.
        exact (proj2 (proj1 (proj2 HINV4) RMg)). }
       
      assert (AN59 : d_alloc_n d3 <= d_alloc_n d5 <= d_alloc_n d3 + 16 /\ d_alloc_n d5 < 2^31).
      { rewrite AN5, TKS.
        destruct ROOM4 as (_ & RM42 & _). unfold ARM_TICKS_MAX in RM42.
        first [ (clear - RM42 AN4 NTR; lia) | (idtac "SU46_SLOW_AN59"; lia) ]. }
      assert (AN5R : 0 <= d_alloc_n d5 < 2^31) by (clear - AN59 AN4; lia).
       
      assert (XIN : forall a, GzStateP.gzfp (LibBlkMap.bmap (d_blocks d3) LBL4) pv g a -> in_block LBL4 a).
      { intros a [Ha|(b & k & Hb & _ & Lk & Hr)].
        - destruct HINV4 as ((pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                              & BI & _) & _).
          destruct BI as (k & Lk & Ak & Sk). exists k.
          split; [exact (LibBlkMap.bmap_In _ _ _ _ Lk)| first [ (clear - Ha Ak Sk; lia) | (idtac "SU46_SLOW_XIN"; lia) ]].
        - exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Lk)| exact Hr]. }
       
      destruct (GzArmCallSUf.minv_of_gz_call_postU hp F d3 d5 st st5 m3 m5 c3 LA4 LBL4 LBL5
                  (GzStateP.gzfp (LibBlkMap.bmap (d_blocks d3) LBL4) pv g) (ac_sp F - SU_DS_FRAME) fc5 AOK
                  ltac:(unfold GzArmCallSU.gzarm_spU; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia) MNL4 POST5 XIN ZX5 AN5R SO5)
        as (MNL5 & PRS5 & MAG5 & FRM5 & NDB5 & IDS5).
      pose proof MNL5 as (V5 & REL5 & WF5 & CH5 & SCR5 & HP5 & BRK5 & AEF5 & SO5' & PAY5 & CFG5 & B15 & B25 & B35 & ERR5
                          & SOP5 & PRE5 & SYS5 & SB5 & MEMI5 & ST5 & AUX5 & GZB5).
      lazymatch type of GZB5 with _ /\ _ => destruct GZB5 as [GZB5 ASTR5] | _ => idtac end.
      rewrite (ret_pc_even S46_RET_GZPC) by (unfold S46_RET_GZPC; cbn; lia).
       
      unfold GzPutArmsS.gz_hstore.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implMD_modify_bind. cbv beta.
      set (d6 := sd_h d5 (set_nthN slot (d_h d5) {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n e |})) in *.
       
      assert (LOC5 : rw_cells psegsUS m5 (ac_sp F - SU_DS_FRAME) [CB 248 loc]).
      { eapply (DrvAgree.rw_cells_magree psegsUS _ m3 m5); [exact MAG5| exact LOC3|].
        cbn [cells_size csize]. intros a Ha. lia. }
      destruct (SU_A37_proof.locals_C4 psegsUS m5 _ loc LOC5) as (lx & ly & lw & Llx & Lly & SPL5).
      assert (CW5 : rw_cells psegsUS m5 (ac_sp F - SU_DS_FRAME + 128) [C4 lw]).
      { pose proof (GzqRepCellsP.rw_cells_slice psegsUS m5 _ _ 1 1 SPL5) as X. cbn in X. exact X. }
       
      assert (HINV5 : GzStateP.gz_handle_inv psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC
                        m5 (LibBlkMap.bmap (d_blocks d5) LBL5) pv g')
        by (split; [exact GZR5| split; [exact HR5c| exact HW5]]).
      destruct (SU_A37_proof.gzrep_gzerror_cells psegsUS _ _ m5 _ pv g' GZR5 ltac:(lia)) as (msg & GEC5).
      assert (MODE5 : GzqLeaf.gz_mode_ok (GzStateS.gz_mode g') = true).
      { destruct GZR5 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                          & _ & _ & _ & _ & _ & _ & _ & _ & _ & MD & _).
        unfold GzqLeaf.gz_mode_ok. destruct MD as [-> | ->]; [reflexivity| apply orb_true_r]. }
       
      assert (PHI : pv + 248 <= ac_sp F - SU_DS_FRAME + 128).
      { destruct GZR5 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                          & BI & _). destruct BI as (k & Lk & Ak & Sk).
        pose proof (LibBlkMap.bmap_In _ _ _ _ Lk) as KIN.
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP5
                      (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror KIN))))) as (R1 & R2 & R3 & R4 & _).
        pose proof ATOP_lo as ATL.
        first [ (clear - R1 R2 R3 R4 Ak Sk ATL A16 ALO ARS ATR AB47; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia)
              | (idtac "SU46_SLOW_PHI"; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia) ]. }
       
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
      eapply (ss46_s3 _ (ac_sp F - SU_DS_FRAME) _ _ lw m5 F5 fc5); [exact MEMI5| exact CW5|].
      intros m6 CW6 MU6 WM6 MI6.
      assert (GEC6 : GzqLeaf.gzerror_cells psegsUS m6 pv (GzStateS.gz_mode g') (GzStateS.gz_err g') msg).
      { destruct GEC5 as (G1 & G2 & G3 & G4 & G5 & C1 & C2 & C3).
        split; [exact G1|]. split; [exact G2|]. split; [exact G3|]. split; [exact G4|]. split; [exact G5|].
        split; [eapply (rw_cells_transport psegsUS); [exact C1| exact MU6| exact WM6| cbn [disjoint_from cells_size csize]; lia]|].
        split; [eapply (rw_cells_transport psegsUS); [exact C2| exact MU6| exact WM6| cbn [disjoint_from cells_size csize]; lia]|].
        eapply (rw_cells_transport psegsUS); [exact C3| exact MU6| exact WM6| cbn [disjoint_from cells_size csize]; lia]. }
      eapply (InspectUbsan.error _ pv (ac_sp F - SU_DS_FRAME + 128) (GzStateS.gz_mode g') (GzStateS.gz_err g') msg
                m6 F5 fc5).
      { exact MI6. }
      { right. split; [exact GEC6| unfold GzHandleSU.gz_ptrU; exact PTR]. }
      { right. pose proof ATOP_lo. pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
        split; [unfold ARM_STACK_SU, SU_DS_FRAME in *; lia|]. split; [unfold SU_DS_FRAME, SU_TR_FRAME in *; lia|].
        split; [unfold SU_DS_FRAME; Z.div_mod_to_equations; lia|].
        split; [exists (Z_to_bv 64 0); exact CW6| right; lia]. }
      { intros e11 e12 e13 NS. exfalso. unfold GzqLeaf.gzerror_stores in NS. rewrite MODE5 in NS.
        rewrite (proj2 (Z.eqb_neq pv 0)) in NS by lia.
        rewrite (proj2 (Z.eqb_neq (ac_sp F - SU_DS_FRAME + 128) 0)) in NS by (unfold ARM_STACK_SU, SU_DS_FRAME in *; pose proof ATOP_lo; lia).
        cbn in NS. discriminate NS. }
      intros m7 e11 e12 e13 STO CE7 MU7 WM7 MI7.
       
      rewrite (ret_pc_even S46_RET_GZERR) by (unfold S46_RET_GZERR; cbn; lia).
      pose proof GEC6 as (_ & _ & _ & ER6 & _). unfold GzStateS.gz_s32 in ER6.
      eapply (ss46_s4 _ (ac_sp F - SU_DS_FRAME) (GzStateS.gz_err g')); [exact ER6| exact MI7| exact CE7|].
      apply evt_done.
       
      assert (MCI7 : MemInvSUc librep hp F d6 st5 m7 c3).
      {  
        destruct (SU_A37_proof.zlift_exit_fields38 d3 d5 ZX5) as (XH5 & XA5 & XS5 & XT5).
         
        pose proof RF5 as RF5c. destruct RF5 as (FR6 & nb & FINC & DB5 & DH5r & PERM6 & NDB5r & NBF).
        pose proof POST5 as ((_ & _ & _ & _ & LBR5 & _) & _).
        assert (NDL5 : List.NoDup (map blk_id LBL5)).
        { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP5) as ND. rewrite !map_app in ND.
          apply NoDup_app_remove_l in ND. apply NoDup_app_remove_l in ND. exact ND. }
        assert (LKEEP : ZliftSRefileP.gz_lkeep d3 d5 LBL4 LBL5) by exact LK5.    
        destruct (ZliftSRefileP.refile_lbl d3 d5 FR6 nb LBL4 LBL5 DB5 LBLR4 LBR5 ND4 NDB5r NDL5 LKEEP) as (NL & ELBL & LRNL).
         
        destruct (GzRefileMachSU.refile_machU hp F d3 d5 st st5 m3 m5 c3 LA4 LBL4 LBL5 (ac_sp F - SU_DS_FRAME) fc5 slot g g' 16
                    AOK ltac:(unfold GzArmCallSU.gzarm_spU; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia) MNL4 POST5 SL HPG3
                    BI4 PERM4 ND4 LBLR4 RF5c) as (M2 & M3).
         
        assert (DH6 : d_h d6 = set_nthN slot (d_h d3)
                        {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n (nthN slot (d_h d3) h_empty) |}).
        { change (d_h d6) with (set_nthN slot (d_h d5) {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n e |}).
          rewrite XH5, DH3, <- EE. reflexivity. }
         
        assert (LR6 : librep m5 d6 (pws c3) LA4 LBL5).
        { pose proof (LR_ZTINV _ _ _ _ _ LR4) as ZTI4.
          first [ pose proof ZTI4 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & GSM4 & ZER4)
                  | pose proof ZTI4 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & GSM4) ].
          eapply (LR_REFILE_GZ m3 m5 d3 d6 (pws c3) LA4 LBL4 LBL5 slot g g' (DslZlibS.zt_sys (d_t d5))
                    (DslZlibS.zt_errno (d_t d5)) FR6 nb NL);
            [ exact LR4 | exact SL | exact HPG3 | exact DH6 | exact XT5 | exact XA5 | exact FINC | exact DB5 | exact ELBL
            | exact LRNL | exact ND4 | exact NDB5r | (rewrite DH6; exact PERM6) | idtac | exact HINV5 | exact M2
            | exact M3 ].
          eapply (SU_A37_proof.ztinv_refileU d3 d6 slot _ (DslZlibS.zt_sys (d_t d5)) (DslZlibS.zt_errno (d_t d5)) ZTI4 XT5 DH6).
          - intros z ds E. cbn in E. discriminate E.
          - intros z s0 E. cbn in E. discriminate E.
          - intros g0 E. cbn in E. injection E as <-. cbn [h_n]. rewrite MODEg', DH3, <- EE. exact (GSM4 e g EIN HPG).
          -  
            refine (eq_ind_r GzRdErrno.erange (GzWrErrno.gzputc_m_errno ZHooksD.G0 _ _ _ (ZHooksS.gs0 d3) _ gh' _ EQR) ZE5).
            exact ZER4. }
         
        assert (E5x : nth (N.to_nat slot) (d_h d5) h_empty = e).
        { rewrite XH5, DH3, <- nthN_nth. symmetry. exact EE. }
        assert (HS6 : hs_rel hp (set_nthN slot (d_h d5) {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n e |})
                        (mv_h c3)).
        { assert (HS5 : hs_rel hp (d_h d5) (mv_h c3)) by (clear - REL5; unfold vm_rel in REL5; tauto).
          rewrite set_nthN_set_nth. apply (SU_A37_proof.hs_rel_set_nth38 hp _ _ _ _ h_empty HS5).
          rewrite E5x. intros [[k p] n] (Hk & Hp & Hr & Hn). unfold h_rel. cbn [h_kind h_p h_n].
          rewrite HPG in Hp. pose proof (LR_HP_NZ _ _ Hp) as PNZ7.
          split; [rewrite Hk; exact HK|]. split; [apply LR_HP_SOME; lia|]. split; [exact Hr | exact Hn]. }
        assert (WF6 : vm_wf d6).
        { apply SU_A37_proof.vm_wf_sd_h38;
            [exact WF5 | rewrite set_nthN_set_nth, SU_A37_proof.set_nth_length38; exact (vw_h_len _ WF5) |].
          pose proof (vw_h _ WF5) as FH5. rewrite set_nthN_set_nth. apply Forall_forall. intros x Hx.
          destruct (SU_A37_proof.In_set_nth38 _ _ _ _ Hx) as [->|Hx'].
          - assert (EIN5 : In e (d_h d5)) by (rewrite XH5; exact EIN).
            pose proof (proj1 (Forall_forall _ _) FH5 e EIN5) as (K1 & N1). cbn [h_kind h_n]. rewrite <- HK.
            split; [exact K1 | exact N1].
          - exact (proj1 (Forall_forall _ _) FH5 x Hx'). }
        assert (REL6 : vm_rel hp (ac_pay F) (ac_cfg F) d6 c3) by (apply SU_A37_proof.vm_rel_sd_h38; [exact REL5 | exact HS6]).
         
        assert (GZB6 : forall i g0, (i < 16)%N -> h_p (nthN i (d_h d6) h_empty) = Some (ZO_gz g0) ->
                         GzBoundS.gz_runU (d_steps d6) g0).
        { intros i g0 Hi Hg. change (d_steps d6) with (d_steps d5).
          change (d_h d6) with (set_nthN slot (d_h d5) {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n e |}) in Hg.
          rewrite nthN_nth, set_nthN_set_nth in Hg.
          destruct (N.eq_dec i slot) as [->|NEi].
          - rewrite nth_set_nth_same in Hg by (rewrite (vw_h_len _ WF5); lia).
            cbn in Hg. injection Hg as <-. rewrite XS5, DS3.
            replace (d_steps d) with (d_steps d - 1 + 1) by lia.
            apply (GzBoundS_proof.gz_runU_step (d_steps d - 1) g g'); [lia| exact RUNg| exact LOWg'| unfold GzBoundS.GZ_STEP; lia].
          - rewrite nth_set_nth_other in Hg by lia.
            rewrite <- nthN_nth in Hg. exact (GZB5 i g0 Hi Hg). }
        assert (MNL6 : MemInvSUcNL hp F d6 st5 m5 c3 LA4 LBL5 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d6)))).
        { split; [exact V5|]. split; [exact REL6|]. split; [exact WF6|]. split; [exact CH5|]. split; [exact SCR5|].
          split; [exact HP5|]. split; [exact BRK5|]. split; [exact AEF5|]. split; [exact SO5'|]. split; [exact PAY5|].
          split; [exact CFG5|]. split; [exact B15|]. split; [exact B25|]. split; [exact B35|]. split; [exact ERR5|].
          split; [exact SOP5|]. split; [exact PRE5|]. split; [exact SYS5|]. split; [exact SB5|]. split; [exact MEMI5|].
          split; [exact ST5|]. split; [exact AUX5 | first [ exact GZB6 | split; [ exact GZB6 | exact ASTR5 ] ] ]. }
        assert (MCI5 : MemInvSUc librep hp F d6 st5 m5 c3).
        { apply (proj2 (MemInvSUc_NL librep hp F d6 st5 m5 c3)). exists LA4, LBL5. split; [exact MNL6 | exact LR6]. }
         
        replace (ac_sp F - SU_DS_FRAME + 128 + 4) with (ac_sp F - SU_DS_FRAME + 132) in MU7 by lia.
        assert (MU57 : munch [(ac_sp F - SU_DS_FRAME + 128, ac_sp F - SU_DS_FRAME + 132)] m5 m7)
          by (eapply munch_trans; [exact MU6 | exact MU7]).
        assert (WM57 : wmono psegsUS m5 m7) by (eapply wmono_trans; [exact WM6 | exact WM7]).
        assert (ST7 : stk psegsUS m7 (ac_lo F) (ac_sp F)).
        { destruct (stk_split psegsUS m5 (ac_lo F) (ac_sp F - SU_DS_FRAME + 128) (ac_sp F) ST5
                      ltac:(unfold ARM_STACK_SU, SU_DS_FRAME in *; lia)) as [SA7 SB7].
          destruct (stk_split psegsUS m5 (ac_sp F - SU_DS_FRAME + 128) (ac_sp F - SU_DS_FRAME + 132) (ac_sp F) SB7
                      ltac:(unfold ARM_STACK_SU, SU_DS_FRAME in *; lia)) as [_ SC7].
          pose proof (stk_of_rw_cells psegsUS m7 _ _ CE7) as SM7. rewrite SU_A37_proof.cells_size_C4_38 in SM7.
          replace (ac_sp F - SU_DS_FRAME + 128 + 4) with (ac_sp F - SU_DS_FRAME + 132) in SM7 by lia.
          eapply (stk_merge psegsUS m7 (ac_lo F) (ac_sp F - SU_DS_FRAME + 128) (ac_sp F));
            [ eapply (stk_transport_disjoint psegsUS); [exact SA7 | exact MU57 | exact WM57 | cbn [disjoint_from]; lia]
            | eapply (stk_merge psegsUS m7 _ (ac_sp F - SU_DS_FRAME + 132) (ac_sp F));
                [ exact SM7
                | eapply (stk_transport_disjoint psegsUS); [exact SC7 | exact MU57 | exact WM57 | cbn [disjoint_from]; lia]
                | unfold ARM_STACK_SU, SU_DS_FRAME in *; lia ]
            | unfold ARM_STACK_SU, SU_DS_FRAME in *; lia ]. }
        assert (V7 : VAT psegsUS m7 (ac_sp F + SU_V_OFF) c3).
        { unfold VAT in *. eapply (rw_cells_transport psegsUS); [exact V5 | exact MU57 | exact WM57 |].
          rewrite vcells_size. cbn [disjoint_from]. unfold SU_V_OFF, SU_DS_FRAME in *; lia. }
        eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d6 d6 st5 m5 m7
                  [(ac_sp F - SU_DS_FRAME + 128, ac_sp F - SU_DS_FRAME + 132)] c3 c3);
          first [ exact AOK | exact MCI5 | exact MU57 | exact WM57 | exact MI7 | exact ST7 | exact V7 | exact REL6
                | exact WF6 | reflexivity | apply Z.le_refl
                | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow; repeat constructor; cbn; unfold ARM_STACK_SU, SU_DS_FRAME, SU_V_OFF in *; lia)
                | (match goal with |- ?G => idtac "MCI7_LEFT" G end; fail 1) ]. }
       
      assert (LX7 : rw_cells psegsUS m7 (ac_sp F - SU_DS_FRAME) [CB 128 lx]).
      { pose proof (GzqRepCellsP.rw_cells_slice psegsUS m5 _ _ 0 1 SPL5) as X. cbn in X. rewrite ?Z.add_0_r in X.
        eapply (rw_cells_transport psegsUS); [| exact MU7| exact WM7| cbn [cells_size csize disjoint_from]; lia].
        eapply (rw_cells_transport psegsUS); [exact X| exact MU6| exact WM6| cbn [cells_size csize disjoint_from]; lia]. }
      assert (LY7 : rw_cells psegsUS m7 (ac_sp F - SU_DS_FRAME + 132) [CB 116 ly]).
      { pose proof (GzqRepCellsP.rw_cells_slice psegsUS m5 _ _ 2 1 SPL5) as X. cbn in X.
        eapply (rw_cells_transport psegsUS); [| exact MU7| exact WM7| cbn [cells_size csize disjoint_from]; lia].
        eapply (rw_cells_transport psegsUS); [exact X| exact MU6| exact WM6| cbn [cells_size csize disjoint_from]; lia]. }
      assert (LOC7 : rw_cells psegsUS m7 (ac_sp F - SU_DS_FRAME) [CB 248 (lx ++ le4 (Z_to_bv 64 (GzStateS.gz_err g')) ++ ly)]).
      { apply SU_A37_proof.locals_merge; [exact Llx| exact Lly|].
        apply (proj2 (Startup_kit.rw_cells_app psegsUS m7 _ [CB 128 lx] [C4 (Z_to_bv 64 (GzStateS.gz_err g')); CB 116 ly])).
        split; [exact LX7|].
        apply (proj2 (Startup_kit.rw_cells_app psegsUS m7 _ [C4 (Z_to_bv 64 (GzStateS.gz_err g'))] [CB 116 ly])).
        split.
        - match goal with |- rw_cells _ _ ?A _ => replace A with (ac_sp F - SU_DS_FRAME + 128) by (cbn; lia) end. exact CE7.
        - match goal with |- rw_cells _ _ ?A _ => replace A with (ac_sp F - SU_DS_FRAME + 132) by (cbn; lia) end. exact LY7. }
      assert (SV7 : rw_cells psegsUS m7 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv)).
      { pose proof (cells_size_map_C8_46 sv) as CS. rewrite LSV in CS.
        eapply (rw_cells_transport psegsUS); [| exact MU7| exact WM7| cbn [disjoint_from]; unfold SU_DS_SAVES_OFF; lia].
        eapply (rw_cells_transport psegsUS); [| exact MU6| exact WM6| cbn [disjoint_from]; unfold SU_DS_SAVES_OFF; lia].
        eapply (DrvAgree.rw_cells_magree psegsUS _ m3 m5); [exact MAG5| exact SV3|].
        intros a Ha. unfold SU_DS_SAVES_OFF in *. lia. }
      assert (FR7 : rw_cells psegsUS m7 (ac_sp F - SU_DS_FRAME)
                      ([CB 248 (lx ++ le4 (Z_to_bv 64 (GzStateS.gz_err g')) ++ ly)] ++ map C8 sv)).
      { apply (proj2 (Startup_kit.rw_cells_app psegsUS m7 _ _ _)). split; [exact LOC7|].
        match goal with |- rw_cells _ _ ?A _ =>
          replace A with (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) by (cbn [cells_size csize]; unfold SU_DS_SAVES_OFF; lia) end.
        exact SV7. }
       
      assert (CVR' : -2^31 <= cv < 2^31) by lia.
      assert (RCR : -2^31 <= r < 2^31).
      { rewrite <- EA5 in RR. cbn [fst] in RR. destruct RR as (_ & _ & [R1|R1] & _);
        first [ (clear - R1; lia) | (idtac "SU46_SLOW_RCR"; lia) ]. }
      assert (OB6 : d_out_bytes d6 + 239 < 2^63).
      { assert (E : d_out_bytes d6 = d_out_bytes d3) by (subst d6; rewrite ZX5; reflexivity).
        destruct ROOM4 as (_ & _ & RM43). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM43. lia. }
       
      eapply implMD_bind.
      { eapply (NOTE librep hp LR_FRAME LR_VM OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.towrite_proof_r2_proof.towrite_proof_r2 F (ac_sp F - SU_DS_FRAME) d6 st5 m7 c3
                  SU_A46_note.ZF_gz_putc46
                  (SU_A46_note.pc46_line cv r (GzStateS.gz_err g'))
                  (SU_A46_note.pc46_args cv r (GzStateS.gz_err g'))
                  S46_FMT [] ([CB 248 (lx ++ le4 (Z_to_bv 64 (GzStateS.gz_err g')) ++ ly)] ++ map C8 sv));
          [ exact AOK
          | exact MCI7
          | exact FR7
          | pose proof (cells_size_map_C8_46 sv) as CS; rewrite LSV in CS; cbn [cells_size app csize];
            first [ (clear - CS; unfold SU_DS_FRAME in *; lia) | (idtac "SU46_SLOW_N1"; unfold SU_DS_FRAME in *; lia) ]
          | unfold SU_DS_FRAME; clear - A16; lia
          | first [ (clear - A16 ALO ARS ATR AB47; lia) | (idtac "SU46_SLOW_N3"; lia) ]
          | first [ (clear - A16 ALO ARS ATR AB47; unfold SU_VNOTE_DEPTH, ARM_STACK_SU in *; lia)
                  | (idtac "SU46_SLOW_N4"; unfold SU_VNOTE_DEPTH, ARM_STACK_SU in *; lia) ]
          | cbn [u64s map app concat]; apply bytes_at_nil;
            pose proof ATOP_lo as ATL; pose proof (@ATOP_range rc) as AR; unfold ATOP_MIN, ATOP_MAX in AR;
            first [ (clear - ATL AR A16 ALO ARS ATR AB47; unfold SU_DS_FRAME, SU_TR_FRAME, ARM_STACK_SU in *; lia)
                  | (idtac "SU46_SLOW_N5"; unfold SU_DS_FRAME, SU_TR_FRAME, ARM_STACK_SU in *; lia) ]
          | exact SU_A46_note.pc46_fmt_static
          | apply SU_A46_note.pc46_args_static; assumption
          | apply SU_A46_note.pc46_renders_args; assumption
          | apply SU_A46_note.pc46_fp_calls_args
          | apply SU_A46_note.pc46_line_len
          | apply SU_A46_note.pc46_line_bytes
          | unfold zlength; cbn [length Z.of_nat]; unfold SU_V_OFF, SU_DS_FRAME;
            first [ (clear - A16 ALO ARS ATR AB47; lia) | (idtac "SU46_SLOW_N6"; lia) ]
          | exact OB6
          | exact FRM5 ]. }
      cbv beta. intros [] d8 st8 ms8 PO8.
      destruct PO8 as (o0 & o1 & o2 & p0 & p1 & p2 & p3 & p4 & p5 & p6 & p7 & o3 & o4 & o5 & o6 & FR8 & fc8 & m8 & -> & FC8 & Ed8
                       & MC8 & FRM8 & PR78 & MU8 & WM8).
      cbn [snd] in Ed8. subst d8. cbn [snd] in MC8.
       
      assert (PC3 : d_pc d3 <= d_fe d3) by (destruct ROOM4 as (RP & _); exact RP).
      assert (PC5 : d_pc d5 <= d_fe d5) by (rewrite ZX5; cbn; exact PC3).
      assert (MF35 : mf 16 d3 d5).
      { clear - ZX5 AN59 PC3. rewrite ZX5. constructor; cbn; try reflexivity; try lia; try (exists []; reflexivity). }
      assert (MF56 : mf 0 d5 d6).
      { clear - PC5. subst d6. constructor; cbn; try reflexivity; try lia; try (exists []; reflexivity). }
      assert (PC6 : d_pc d6 <= d_fe d6) by (subst d6; cbn; exact PC5).
      pose proof (SU_A46_note.pc46_line_len cv r (GzStateS.gz_err g')) as LL1.
      assert (MF68 : mf 1 d6 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true (SU_A46_note.pc46_line cv r (GzStateS.gz_err g')) d6))
        by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d_mf; [lia| exact PC6]).
      assert (MF08 : mf (0 + 0 + 16 + 0 + 1) d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true (SU_A46_note.pc46_line cv r (GzStateS.gz_err g')) d6)).
      { eapply mf_trans; [| exact MF68| lia| lia].
        eapply mf_trans; [| exact MF56| lia| lia].
        eapply mf_trans; [| exact MF35| lia| lia].
        eapply mf_trans; [exact MF2| exact MF3| lia| lia]. }
      assert (AF8 : arm_frame d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true (SU_A46_note.pc46_line cv r (GzStateS.gz_err g')) d6))
        by (eapply mf_arm_frame; [exact MF08| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
       
      assert (KB8 : forall b a, In b (ac_lb F) -> blk_addr b <= a < blk_addr b + blk_size b -> a < ac_sp F - SU_DS_FRAME).
      { intros b a Hb Hr. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP4 (in_or_app _ _ _ (or_introl Hb)))
          as (_ & _ & _ & R4 & _). pose proof ATOP_lo as ATL.
        first [ (clear - R4 Hr ATL A16 ALO ARS ATR AB47; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia)
              | (idtac "SU46_SLOW_KB8"; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia) ]. }
      assert (GT8 : GLOBALS_TOP <= ac_sp F - SU_DS_FRAME).
      { pose proof ATOP_lo as ATL.
        first [ (clear - ATL A16 ALO ARS ATR AB47; unfold GLOBALS_TOP, ARM_STACK_SU, SU_DS_FRAME in *; lia)
              | (idtac "SU46_SLOW_GT8"; unfold GLOBALS_TOP, ARM_STACK_SU, SU_DS_FRAME in *; lia) ]. }
      assert (PR56 : presSU F (winArmSU F) m5 m6).
      { eapply presSU_of_munchG46; [exact KB8| exact GT8| exact MU6| exact WM6|].
        apply Forall_cons; [| apply Forall_nil]. cbn [fst snd]. intros q Hq.
        split; [right; unfold winDSU, SU_DS_SAVES_OFF; lia| lia]. }
      assert (PR67 : presSU F (winArmSU F) m6 m7).
      { eapply presSU_of_munchG46; [exact KB8| exact GT8| exact MU7| exact WM7|].
        apply Forall_cons; [| apply Forall_nil]. cbn [fst snd]. intros q Hq.
        split; [right; unfold winDSU, SU_DS_SAVES_OFF; lia| lia]. }
      assert (PR08 : presSU F (winArmSU F) m m8).
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [| eapply presSU_monoG46; [exact PR78| intros q X; left; exact X]].
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [| exact PR67].
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [| exact PR56].
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PRA3| exact PRS5]. }
       
      pose proof (proj1 (Startup_kit.rw_cells_app psegsUS _ _ [_] _) FRM8) as [LO8 SV8].
      match type of SV8 with rw_cells _ _ ?A _ =>
        replace A with (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) in SV8 by (cbn [cells_size csize]; unfold SU_DS_SAVES_OFF; lia) end.
       
      rewrite (ret_pc_even S46_RET_NOTE) by (unfold S46_RET_NOTE; cbn; lia).
      apply implMD_ret.
      eapply (ss46_s5 _ (ac_sp F - SU_DS_FRAME) r m8 FR8 fc8); [exact RCR|].
      apply evt_done.
      unfold arm_postSU. cbv beta iota.
      do 31 eexists.
      split; [reflexivity|].
      split; [exact FC8|].
      split; [destruct (r <? 0); cbv [DSL_OK DSL_LIBERR]; lia|].
      split; [eexists; exact MC8|].
      split; [exact SV8|].
      split; [exact LO8|].
      split; [exact PR08| exact AF8].
  Qed.

  Theorem su46_core : arm_stmtSUx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 46%N.
  Proof.
    unfold arm_stmtSUx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MC] DI ROOM NB0 LSV SV LOC -> -> FRM FSZ GR XK.
     
    assert (FSZ0 : (28 <= 46)%N -> SysState.sysm_file_size (zt_sys (d_t d)) <= SysState.FILE_MAX).
    { intros H. first [ exact (FSZ H) | exact (proj1 (FSZ H)) ]. }
    clear FSZ. rename FSZ0 into FSZ.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC).
     
    cbn [dtD_step zlib_targetSP zlib_targetS zlib_targetS_e]. unfold z_stepS.
    change ((46 =? 27)%N) with false. change ((28 <=? 46)%N) with true. cbv iota.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    rewrite (proj2 (Z.ltb_ge _ _) (FSZ ltac:(lia))).
    rewrite Z46S. unfold GzPutArmsS.op_gz_putc.
    rewrite S46_ENTRY_arm.
     
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'. apply ss46_s0. apply evt_done.
    eapply implMD_bind.
    { unfold wz.
      eapply (HGET0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC librep hp LR_FRAME LR_VM
                LR_KINDS LR_HP_NZ F d st m c K_GZ (ac_sp F - SU_DS_FRAME));
        first [ exact AOK | exact MC | (cbn; tauto) | (unfold ARM_STACK_SU, SU_DS_FRAME in *; lia)
              | (match goal with |- ?G => idtac "SU46_HG_LEFT" G end; fail 1) ]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (y1 & y11 & y12 & y13 & y14 & y15 & m2 & -> & -> & ED & MC2 & A0R & FOUND & MU2 & WM2 & PR2).
    cbn [snd] in ED, MC2. cbn [fst] in A0R, FOUND. subst d2. cbn [fst snd].
    set (pv := match w with Some (slot, _) => nthN slot (pws c) 0 | None => 0 end) in *.
    set (d2 := sd_pc d (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d)) in *.
    set (c2 := set_pc c (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d)) in *.
    assert (MF2 : mf 0 d d2).
    { apply mf_sd_pc46. pose proof (vw_cur _ (di_wf _ DI)) as CUR. destruct (Z.ltb_spec (d_pc d) (d_fe d)); lia. }
    assert (DI2 : dinv d2).
    { apply dinv_sd_pc46; [exact DI|]. pose proof (vw_cur _ (di_wf _ DI)) as CUR.
      destruct (Z.ltb_spec (d_pc d) (d_fe d)); lia. }
    rewrite (ret_pc_even S46_RET_HGET) by (unfold S46_RET_HGET; cbn; lia).
     
    pose proof MC2 as (LA2 & LBL2 & V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & CB2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22
                       & IB32 & ERR2 & UP2 & UR2 & SYS2 & SB2 & MEMI2 & ST2 & AUX2 & G232).
    lazymatch type of G232 with _ /\ _ => destruct G232 as [G232 ASTR2] | _ => idtac end.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_lib.u8_pre_ofA hp F d2 st m2 c2 LA2 LBL2 AOK V2 REL2 WF2 CH2 HP2 IB12 IB22 IB32) as (WFC2 & PRE2 & PPOS2 & PTOP2).
    pose proof REL2 as (E21 & E22 & E23 & E24 & E25 & _).
    set (P2 := to_bytes (d_prog d2)) in *.
    assert (PB2 : u8ro psegsUS m2 (mv_prog c2) P2) by (rewrite E21; exact PAY2).
    destruct (stk_split _ _ _ (ac_sp F - SU_DS_FRAME) _ ST2 ltac:(unfold SU_DS_FRAME, ARM_STACK_SU in *; lia)) as [STL2 STH2].
    assert (PLO : mv_prog c2 + mv_prog_len c2 <= ac_lo F) by (clear - E21 E22 PTOP2 ALO; unfold zlength in *; lia).
    pose proof (u16_sim46 hp (ac_pay F) (ac_cfg F) d2 c2 REL2 WF2) as (UV3 & REL3 & WF3 & K3).
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_lib.implMD_run_bind _ A26D.u16D); [intros st0; apply A26D.dsl_u16_run|].
    set (cv := fst (A26D.u16D d2)) in *. set (d3 := snd (A26D.u16D d2)) in *.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
    apply ss46_s1.
    eapply evt_cut.
    { eapply (U_u16_SU_proof.U_dsl_u16_SU_proof (ac_sp F - SU_DS_FRAME) (ac_sp F + SU_V_OFF) c2 P2 (ac_lo F) m2);
        [exact V2| exact PB2| exact MEMI2| exact PRE2| exact STL2| unfold SU_DS_FRAME, ARM_STACK_SU in *; lia
        | unfold SU_DS_FRAME, SU_V_OFF in *; lia| exact PLO]. }
    cbv beta. intros ms3 (z1 & z11 & z12 & z13 & z14 & z15 & m3 & -> & MU3 & WM3 & MI3 & V3 & PB3 & STL3).
    rewrite (ret_pc_even S46_RET_U16) by (unfold S46_RET_U16; cbn; lia).
    rewrite <- UV3.
    set (c3 := set_pc c2 (H_u16.u16_pc c2 P2)) in *.
    assert (PC2 : d_pc d2 <= d_fe d2) by (pose proof (mf_pc _ _ _ MF2); pose proof (mf_fe _ _ _ MF2); lia).
    assert (MD3 : mf 0 d2 d3 /\ dinv d3).
    { unfold d3, A26D.u16D. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.u8D_prstep d2) as S1. destruct (A26D.u8D d2) as [ub1 ue1]. cbn [snd] in S1.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep_mf _ _ S1 PC2) as M1. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep_dinv _ _ S1 PC2 DI2) as D1.
      assert (PE1 : d_pc ue1 <= d_fe ue1) by (pose proof (mf_pc _ _ _ M1); pose proof (mf_fe _ _ _ M1); lia).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.u8D_prstep ue1) as S2. destruct (A26D.u8D ue1) as [ub2 ue2]. cbn [snd] in S2 |- *.
      split; [replace 0 with (0 + 0) by reflexivity; eapply mf_trans; [exact M1| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep_mf _ _ S2 PE1)| lia| lia]|].
      exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep_dinv _ _ S2 PE1 D1). }
    destruct MD3 as [MF3 DI3].
    assert (ST3 : stk psegsUS m3 (ac_lo F) (ac_sp F))
      by (eapply stk_merge; [exact STL3| eapply stk_transport_disjoint; [exact STH2| exact MU3| exact WM3| cbn; unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia]
          | unfold SU_DS_FRAME, ARM_STACK_SU in *; lia]).
    assert (DST3 : d_steps d3 = d_steps d2)
      by exact (af_steps _ _ (mf_arm_frame 0 d2 d3 MF3 ltac:(first [ (unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia) | (vm_compute; discriminate) ]))).
    pose proof K3 as (KP & KC & KFE & KH & KT & KA & KB & KS & KN & KOB & KOW & KDG & KTE).
    assert (MC3 : MemInvSUc librep hp F d3 st m3 c3).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d2 d3 st m2 m3 _ c2 c3 AOK MC2 MU3 WM3);
        try first [exact MI3| exact ST3| exact V3| exact REL3| exact WF3| exact KA| exact KH| exact KT| exact KB| exact KP| exact KC
                  | exact KS| exact KN| exact DST3| exact (Z.eq_le_incl _ _ (eq_sym DST3))| reflexivity].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow.
      apply Forall_cons; [cbn [fst snd]; unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia|].
      apply Forall_cons; [cbn [fst snd]; unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia|].
      apply Forall_nil. }
     
    assert (SV3 : rw_cells psegsUS m3 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv)).
    { pose proof (cells_size_map_C8_46 sv) as CS. rewrite LSV in CS.
      eapply (rw_cells_transport psegsUS); [| exact MU3| exact WM3
        | rewrite CS; cbn [disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF, ARM_STACK_SU in *; lia].
      eapply (rw_cells_transport psegsUS); [exact SV| exact MU2| exact WM2
        | rewrite CS; cbn [disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF, ARM_STACK_SU in *; lia]. }
    assert (LOC3 : rw_cells psegsUS m3 (ac_sp F - SU_DS_FRAME) [CB 248 loc]).
    { eapply (rw_cells_transport psegsUS); [| exact MU3| exact WM3
        | cbn [cells_size csize disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia].
      eapply (rw_cells_transport psegsUS); [exact LOC| exact MU2| exact WM2
        | cbn [cells_size csize disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia]. }
    assert (PRA23 : presSU F (winArmSU F) m2 m3).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minv.presSU_arm F st LA2 LBL2 m2 m3 _ []); [exact HP2| exact AOK| exact MU3| exact WM3| | intros iv []].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minv.wpres_cons_V; [unfold SU_V_OFF in *; lia| unfold SU_V_OFF in *; lia|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minv.wpres_cons_stk; [unfold SU_DS_FRAME, ARM_STACK_SU in *; lia| unfold SU_DS_FRAME, SU_DS_SAVES_OFF, ARM_STACK_SU in *; lia|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minv.wpres_nil. }
    assert (PRA3 : presSU F (winArmSU F) m m3).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [eapply presSU_monoG46; [exact PR2| intros q X; left; exact X]|].
      exact PRA23. }
    assert (MFA : arm_frame d d3).
    { assert (M3 : mf (0 + 0) d d3) by (apply (mf_trans 0 0 d d2 d3); [exact MF2| exact MF3| lia| lia]).
      apply (mf_arm_frame (0 + 0) d d3 M3). unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia. }
     
    eapply (ss46_s2 _ (ac_sp F - SU_DS_FRAME) pv (Z_to_bv 64 cv) m3 FR fc); [exact A0R| |].
    -  
      intros PZ. apply evt_done.
      destruct w as [[slot e]|].
      + exfalso. destruct FOUND as (_ & _ & _ & _ & _ & P0). unfold pv in PZ. lia.
      + cbn [GzPutArmsS.gz_of]. cbv iota. apply implMD_ret. apply evt_done.
        unfold arm_postSU.
        do 31 eexists. split; [reflexivity|].
        split; [exact FRM|]. split; [unfold DSL_SKIP; lia|].
        split; [exists c3; exact MC3|].
        split; [exact SV3|]. split; [exact LOC3|]. split; [exact PRA3| exact MFA].
    -  
      intros PNZ.
      destruct w as [[slot e]|]; [| exfalso; apply PNZ; reflexivity].
      assert (PVE : pv = nthN slot (pws c) 0) by reflexivity.
      destruct FOUND as (SL & EE & HK & HPN & HPA & P0). rewrite <- PVE in HPA, P0.
      pose proof K3 as (_ & _ & _ & KH3 & _).
      assert (DH3 : d_h d3 = d_h d) by (rewrite KH3; unfold d2; apply sd_pc_h46).
      assert (PWS3 : pws c3 = pws c) by (unfold pws; reflexivity).
      pose proof MC3 as (LA3 & LBL3 & _ & _ & WF3' & _ & _ & HP3 & _ & LR3 & _).
      destruct (LR_KINDS m3 d3 (pws c3) LA3 LBL3 LR3) as (KE & KG & _).
      assert (EIN : In e (d_h d3)).
      { rewrite DH3, EE. rewrite nthN_nth. apply nth_In. pose proof (vw_h_len _ WF3') as HL. rewrite DH3 in HL. lia. }
      pose proof (KE e EIN) as (_ & _ & _ & _ & _ & _ & KGZ & _).
      destruct (proj1 KGZ HK) as (g & HPG).
      assert (HPG3 : h_p (nthN slot (d_h d3) h_empty) = Some (ZO_gz g)) by (rewrite DH3, <- EE; exact HPG).
      pose proof (KG slot g SL HPG3) as HINV. rewrite PWS3, <- PVE in HINV.
      cbn [GzPutArmsS.gz_of]. rewrite HPG. cbv iota.
      apply evt_done.
       
      destruct (proj1 (MemInvSUc_NL librep hp F d3 st m3 c3) MC3) as (LA4 & LBL4 & MNL4 & LR4).
      pose proof MNL4 as (V4 & REL4 & WF4 & CH4 & SCR4 & HP4 & BRK4 & AEF4 & SO4 & PAY4 & CFG4 & B14 & B24 & B34 & ERR4
                          & SOP4 & PRE4 & SYS4 & SB4 & MEMI4 & ST4 & AUX4 & GZB4).
      lazymatch type of GZB4 with _ /\ _ => destruct GZB4 as [GZB4 ASTR4] | _ => idtac end.
      destruct (LR_KINDS m3 d3 (pws c3) LA4 LBL4 LR4) as (_ & KG4 & _).
      pose proof (KG4 slot g SL HPG3) as HINV4. rewrite PWS3, <- PVE in HINV4.
      assert (HPGd : h_p (nthN slot (d_h d) h_empty) = Some (ZO_gz g)) by (rewrite <- EE; exact HPG).
      pose proof K3 as (_ & _ & _ & _ & KT3 & KA3 & KB3 & KS3 & KN3 & KOB3 & _).
      assert (DF2 : d_t d2 = d_t d /\ d_blocks d2 = d_blocks d /\ d_alloc_n d2 = d_alloc_n d /\ d_out_bytes d2 = d_out_bytes d
                    /\ d_steps d2 = d_steps d /\ d_live d2 = d_live d /\ d_arena d2 = d_arena d).
      { unfold d2. destruct d; cbn; repeat split. }
      destruct DF2 as (DT2 & DB2 & DN2 & DO2 & DS2 & DL2 & DA2).
      assert (DB3 : d_blocks d3 = d_blocks d) by (rewrite KB3; exact DB2).
      assert (DN3 : d_alloc_n d3 = d_alloc_n d) by (rewrite KN3; exact DN2).
      assert (DO3 : d_out_bytes d3 = d_out_bytes d) by (rewrite KOB3; exact DO2).
      assert (DS3 : d_steps d3 = d_steps d) by (rewrite DST3; exact DS2).
      assert (PTR : 0 < pv /\ pv mod 8 = 0).
      { split; [lia|].
        destruct HINV4 as ((pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                            & BI & _) & _).
        destruct BI as (k & Lk & Ak & Sk).
        pose proof (LibBlkMap.bmap_In _ _ _ _ Lk) as KIN.
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP4
                      (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror KIN))))) as (R1 & R2 & _).
        rewrite <- Ak. Z.div_mod_to_equations. lia. }
      assert (ROOM4 : arm_room d3).
      { pose proof (vw_cur _ WF4) as CUR4. destruct ROOM as (_ & RM2 & RM3). split; [lia|]. rewrite DN3, DO3. split; assumption. }
      destruct (LR_BLKS _ _ _ _ _ LR4) as [PERM4 LBLR4].
      assert (NDL4 : List.NoDup (map blk_id LBL4)).
      { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP4) as ND. rewrite !map_app in ND.
        apply NoDup_app_remove_l in ND. apply NoDup_app_remove_l in ND. exact ND. }
      assert (ND4 : List.NoDup (map fst (d_blocks d3))) by exact (proj2 (di_ids _ DI3)).
      pose proof (GzInHeapS.gz_in_heap_slotS d3 [] LBL4 slot g HPG3 ND4 PERM4 LBLR4 NDL4) as GIH.
      pose proof (GzArmCallSU.gzarm_sp_roomU F GzPutSUw.GZPUTC_DEPTH_U AOK
                    ltac:(split; apply Z.leb_le; vm_compute; reflexivity)) as (SPR & SP16).
      unfold GzArmCallSU.gzarm_spU in SPR, SP16.
       
      destruct GR as (GR1 & GR2).
      pose proof (GR2 slot g SL HPGd) as RUNg.
      pose proof (vw_steps _ WF4) as STP4. pose proof (vw_budget _ WF4) as BUD4. pose proof (vw_step_max _ WF4) as SMX4.
      assert (SUM62 : GzBoundS.gz_sum g < 2^62).
      { destruct RUNg as (_ & SUMg). unfold GzBoundS.GZ_STEP in SUMg. rewrite DS3 in STP4.
        destruct SMX4 as [SX|[SX|[SX|SX]]]; rewrite SX in BUD4; lia. }
      assert (CVR : 0 <= cv < 2^16).
      { rewrite UV3. unfold H_u16.u16_val.
        pose proof (H_u16.u16_bounds (mv_frame_end c2) (to_bytes (d_prog d2)) (mv_pc c2) ltac:(rewrite E23, E25; exact PC2))
          as [R _].
        exact R. }
       
      assert (WOKW : GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWriteRun.gz_wokw g).
      { intros WM. destruct HINV4 as (_ & _ & HW). exact (proj1 (proj2 (HW WM))). }
      assert (WOK : GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWrite_m.gz_wok g) by (intros WM; exact (proj1 (WOKW WM))).
      pose proof (GZPUTC_RUN g (bv_unsigned (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) - GzPutSUw.GZPUTC_FRAME_U + 7) cv WOKW)
        as RUNS.
      pose proof (GzRunFacts.gz_runL_of_runS_lfr _ _ _ _ _ _ RUNS (lfr_putc46 _ _ _ _)) as RUNL.
      pose proof (SysCellsP.sys_cells_wf _ _ _ _ SYS4) as SWF4.
      destruct (RUNS (ZHooksS.gs0 d3) eq_refl SWF4) as (a0' & gh' & EQR & S32R & CFGR & EVR & TKR & NTR & RQR & PKR & SWR & RR).
      pose proof (vw_alloc_n _ WF4) as AN4.
       
      assert (TKS : ZHooksS.gs_tick gh' = d_alloc_n d3 + Z.of_nat (GzRunS.gz_ntick (ZHooksS.gs_log gh'))).
      { rewrite TKR. cbn [ZHooksS.gs_tick ZHooksS.gs0].
        assert (TSM : forall k t, 0 <= t -> t + Z.of_nat k < 2^32 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks k t = t + Z.of_nat k).
        { clear. induction k as [|k IH]; intros t H0 H1; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks]; [lia|].
          rewrite IH by lia. rewrite ZliftSRefileP.rf_m32_small by lia. lia. }
        first [ (apply TSM; clear - AN4 NTR; lia) | (idtac "SU46_SLOW_TKS"; apply TSM; lia) ]. }
      clear TKR.
      exact (su46_found_call F d st t0 t1 t2 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m AOK c NB0 LSV FRM FSZ GR1 GR2 XK A16 ALO ARS ATR AB47 PKC slot e A0R SL EE HK HPN P0 MF2 CB2 IB12 IB22 IB32 G232 PPOS2 PTOP2 E21 E22 E23 E24 E25 PLO UV3 z12 z13 z14 z15 m3 PC2 MF3 DI3 DST3 KP KC KFE KH KT KA KB KS KN KOB KOW KDG KTE SV3 LOC3 PRA3 PNZ PVE KH3 DH3 PWS3 KE EIN KGZ g HPG HPG3 LA4 LBL4 MNL4 LR4 HP4 BRK4 B14 B24 B34 GZB4 KG4 HINV4 HPGd KT3 KA3 KB3 KS3 KN3 KOB3 DT2 DB2 DN2 DO2 DS2 DL2 DA2 DB3 DN3 DO3 DS3 PTR ROOM4 PERM4 LBLR4 ND4 GIH SPR SP16 RUNg STP4 BUD4 SMX4 SUM62 CVR WOKW WOK RUNS RUNL SWF4 a0' gh' EQR S32R CFGR NTR PKR RR AN4 TKS).
  Qed.

  Theorem SU_A46_proof : SU_A46.SU_A46_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof.
    unfold SU_A46.SU_A46_stmt. eapply arm_stmtSUxB_of0; [exact su46_core | exact BK46S | exact BKK46S].
  Qed.
End SU46.
