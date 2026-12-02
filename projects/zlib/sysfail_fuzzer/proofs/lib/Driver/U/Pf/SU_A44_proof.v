(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib PA_lib PA_model PA_minv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DinvKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudLift BlkLift LibInvD ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP ExitKitUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap GzRunFacts GzWriteRun ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSExitP ZliftSRefileP SysCellsP GzStateP GzCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Step Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RDriver_kit GzqStmtSU GzReadFrameHU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzqLeafPfU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqLeaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzWriteArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzErrorS StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCloseS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU GzRepsC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzArmCallSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A44_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A44.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require stage_sitePSU_io.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzWriteSUw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWritePf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP GzInHeapS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWriteRunPf GzWrite_m GzBoundS_proof GzWriteGrowth GzWriteGrowthPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzArmCallSUf GzRefileMachSU SU_A37_proof GzPutArmSitesU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require towrite_proof_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPutcAddr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdErrno GzWrErrno.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSExitErrnoP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A44_note.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require hget0_siteSU note_siteGSU dsl_flag_spec_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import stage_consts_r2 stage_sitePSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

Lemma S44_ENTRY_arm : SU_ARM_ENTRY 44 = S44_ENTRY.
Proof. vm_compute. reflexivity. Qed.

Lemma sd_pc_same : forall (d : DS), sd_pc d (d_pc d) = d.
Proof. intros d. destruct d. reflexivity. Qed.
Lemma mf_sd_pc : forall (d : DS) x, d_pc d <= x <= d_fe d -> mf 0 d (sd_pc d x).
Proof. intros d x R. destruct d; constructor; cbn in *; try reflexivity; try lia; try (exists []; reflexivity). Qed.
Lemma vm_wf_sd_pc : forall (d : DS) x, vm_wf d -> d_op_off d <= x <= d_fe d -> vm_wf (sd_pc d x).
Proof. intros d x W R. destruct d. destruct W. constructor; cbn in *; try assumption; lia. Qed.
Lemma sd_pc_h44 : forall (d : DS) x, d_h (sd_pc d x) = d_h d.
Proof. intros d x. destruct d. reflexivity. Qed.
Lemma cells_size_map_C8_44 : forall (l : list word), Z.of_nat (cells_size (map C8 l)) = 8 * Z.of_nat (length l).
Proof.
  induction l as [|x l IH]; [reflexivity|]. cbn [map cells_size length]. rewrite Nat2Z.inj_add, IH. cbn [csize]. lia.
Qed.
 
Lemma dinv_sd_pc44 : forall (d : DS) x, dinv d -> d_op_off d <= x <= d_fe d -> dinv (sd_pc d x).
Proof.
  intros d x DI R. destruct DI as [W L A H0 B I]. constructor.
  - apply vm_wf_sd_pc; [exact W| exact R].
  - destruct d; exact L.
  - destruct d; exact A.
  - destruct d; exact H0.
  - destruct d; exact B.
  - destruct d; exact I.
Qed.

 
Lemma lor_flag_small44 : forall (b : bool) n, 0 <= n <= 32768 -> 0 <= Z.lor (Z.b2z b) n < 2^63.
Proof.
  intros b n N. assert (B0 : 0 <= Z.b2z b <= 1) by (destruct b; cbn; lia).
  assert (L0 : 0 <= Z.lor (Z.b2z b) n) by (apply Z.lor_nonneg; split; lia).
  split; [exact L0|].
  destruct (Z.eq_dec (Z.lor (Z.b2z b) n) 0) as [E|E]; [rewrite E; lia|].
  apply Z.log2_lt_pow2; [lia|]. rewrite Z.log2_lor by lia.
  pose proof (Z.log2_le_mono (Z.b2z b) 1 ltac:(lia)) as M1. pose proof (Z.log2_le_mono n 32768 ltac:(lia)) as M2.
  change (Z.log2 1) with 0 in M1. change (Z.log2 32768) with 15 in M2. lia.
Qed.

Section SU44.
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
  Hypothesis Z44S : zstepS 44%N = GzWriteArmS.op_gz_write raw_malloc raw_free ps_so set_so_ps
                                    (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.stageD PState bptr)
                                    AddrUS.d_sc_io.
  Hypothesis BK44S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 44%N.
  Hypothesis BKK44S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 44%N.
  Hypothesis HGET0 : hget0_siteSU.hget0_siteSU_stmt.
  Hypothesis STAGE_IO : stage_sitePSU_io.stage_sitePSU_io_stmt librep hp.
  Hypothesis FLAG : dsl_flag_spec_r2.dsl_flag_spec_stmt_r2.
  Hypothesis NOTE : note_siteGSU.note_siteGSU_stmt.
   
  Hypothesis GZWRITE : @GzWriteSUw.gzwrite_stmtU rc GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU
                         GzCallConcU.gzc_bmapU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
                         GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U GzCallConcU.gzc_rclientU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC
                         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC.

  Lemma presSU_monoG44 : forall F (W W' : Z -> Prop) (m m' : mem), presSU F W m m' -> (forall a, W a -> W' a) -> presSU F W' m m'.
  Proof using.
    intros F W W' m m' P H a Ha HC. apply P; [exact Ha|].
    unfold pclientSU in *. destruct HC as [[H1 H2]|HC]; [left; split; [exact H1| intros X; apply H2, H, X]| right; exact HC].
  Qed.

   
  Lemma presSU_of_munchG44 : forall F (Wp : Z -> Prop) (Wl : list (Z * Z)) (m m' : mem),
    (forall b a, In b (ac_lb F) -> blk_addr b <= a < blk_addr b + blk_size b -> a < ac_sp F - SU_DS_FRAME) ->
    GLOBALS_TOP <= ac_sp F - SU_DS_FRAME ->
    munch Wl m m' -> wmono psegsUS m m' ->
    Forall (fun iv : Z * Z => forall a, fst iv <= a < snd iv -> Wp a /\ ac_sp F - SU_DS_FRAME <= a) Wl ->
    presSU F Wp m m'.
  Proof using.
    intros F Wp Wl m m' KB GT MU WM FW a Ha HC. split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    assert (OUT : forall x, (~ Wp x \/ x < ac_sp F - SU_DS_FRAME) -> outside Wl x).
    { intros x Hx. clear MU. induction Wl as [|[l h] Wr IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
      split; [| apply IH; exact F2]. intros R. destruct (F1 x R) as [F1a F1b]. destruct Hx as [Hx|Hx]; [apply Hx; exact F1a| lia]. }
    apply OUT. unfold pclientSU in HC.
    destruct HC as [[H1 H2]|[HC|[HC NU]]]; [left; exact H2| right| right].
    - destruct HC as (b & Hb & Hr). exact (KB b a Hb Hr).
    - unfold PRELRO_LO in HC. lia.
  Qed.

  

  Lemma su44_tail
    (F : actxSU)
    (d : dstate bptr zt zobj)
    (st : PState)
    (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
    (sv : list (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))))
    (loc : list (bv (Npos (xO (xO (xO xH))))))
    (FR : bvmap (Npos (xI (xO xH))) (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))))
    (fc : bv (Npos (xO (xO (xO (xO (xO xH)))))))
    (m : forall _ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))), option (bv (Npos (xO (xO (xO xH))))))
    (AOK : @suactx_ok rc F)
    (c : vmc)
    (MC : @MemInvSUc rc librep hp F d st m c)
    (DI : dinv d)
    (ROOM : arm_room d)
    (NB0 : @eq Z (@d_nbits bptr zt zobj d) Z0)
    (LSV : @eq nat (@length (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) sv) (S (S (S (S (S (S (S (S (S (S (S (S (S O))))))))))))))
    (SV : rw_cells psegsUS m (Z.add (Z.sub (ac_sp F) SU_DS_FRAME) SU_DS_SAVES_OFF) (@map (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) cell C8 sv))
    (LOC : rw_cells psegsUS m (Z.sub (ac_sp F) SU_DS_FRAME) (@cons cell (CB (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) loc) (@nil cell)))
    (FRM : frm0 fc)
    (GR : gz_roomSU d)
    (XK : ExitKitUS.exit_kitSU m)
    (FSZ : forall _ : N.le (Npos (xO (xO (xI (xI xH))))) (Npos (xO (xO (xI (xI (xO xH)))))), Z.le (SysState.sysm_file_size (zt_sys (@d_t bptr zt zobj d))) SysState.FILE_MAX)
    (A16 : @eq Z (Z.modulo (ac_sp F) (Zpos (xO (xO (xO (xO xH)))))) Z0)
    (ALO : Z.le (@ATOP rc) (ac_lo F))
    (ARS : Z.le (Z.add (ac_lo F) ARM_STACK_SU) (Z.sub (ac_sp F) SU_DS_FRAME))
    (ATR : Z.le (Z.add (ac_sp F) SU_TR_FRAME) (ac_ab F))
    (AB47 : Z.le (ac_ab F) (Z.pow (Zpos (xO xH)) (Zpos (xI (xI (xI (xI (xO xH))))))))
    (INB : @In block (ac_buf F) (ac_lb F))
    (PKC : @eq Z (pk_cfg (ac_k F)) (ac_cfg F))
    (slot : N)
    (e : handle zobj)
    (y1 y11 y12 y13 y14 y15 : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
    (m2 : forall _ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))), option (bv (Npos (xO (xO (xO xH))))))
    (d2 : dstate bptr zt zobj := @sd_pc bptr zt zobj d match Z.ltb (@d_pc bptr zt zobj d) (@d_fe bptr zt zobj d) return Z with | true => Z.add (@d_pc bptr zt zobj d) (Zpos xH) | false => @d_pc bptr zt zobj d end)
    (c2 : vmc := set_pc c match Z.ltb (@d_pc bptr zt zobj d) (@d_fe bptr zt zobj d) return Z with | true => Z.add (@d_pc bptr zt zobj d) (Zpos xH) | false => @d_pc bptr zt zobj d end)
    (MC2 : @MemInvSUc rc librep hp F d2 st m2 c2)
    (pv : Z := @nthN Z slot (pws c) Z0)
    (A0R : and (Z.le Z0 pv) (Z.lt pv (Z.pow (Zpos (xO xH)) (Zpos (xO (xO (xO (xO (xO (xO xH))))))))))
    (SL : N.lt slot (Npos (xO (xO (xO (xO xH))))))
    (EE : @eq (handle zobj) e (@nthN (handle zobj) slot (@d_h bptr zt zobj d) (@h_empty zobj)))
    (HK : @eq Z (@h_kind zobj e) K_GZ)
    (HPN : not (@eq (option zobj) (@h_p zobj e) (@None zobj)))
    (HPA : hp (@h_p zobj e) pv)
    (P0 : Z.lt Z0 pv)
    (MU2 : munch (@cons (prod Z Z) (@pair Z Z (Z.add (Z.add (ac_sp F) SU_V_OFF) (Zpos (xO (xO (xO (xO xH)))))) (Z.add (Z.add (ac_sp F) SU_V_OFF) (Zpos (xO (xO (xO (xI xH))))))) (@cons (prod Z Z) (@pair Z Z (Z.sub (Z.sub (ac_sp F) SU_DS_FRAME) (Zpos (xO (xO (xO (xO (xO xH))))))) (Z.sub (ac_sp F) SU_DS_FRAME)) (@nil (prod Z Z)))) m m2)
    (WM2 : wmono psegsUS m m2)
    (PR2 : presSU F (winVSU F) m m2)
    (MF2 : mf Z0 d d2)
    (LA2 LBL2 : list block)
    (V2 : VAT psegsUS m2 (Z.add (ac_sp F) SU_V_OFF) c2)
    (REL2 : @vm_rel zt zobj hp (ac_pay F) (ac_cfg F) d2 c2)
    (WF2 : @vm_wf zt zobj d2)
    (CH2 : arena_chain psegsUS m2 (mv_arena c2) (@d_arena bptr zt zobj d2) LA2)
    (SCR2 : scratch_ok m2 d2 LA2)
    (HP2 : @RHEAP rc st (@app block (ac_lb F) (@app block LA2 LBL2)) m2)
    (CB2 : not (@eq Malloc.brkstate (Malloc.c_brk (Malloc.s_ctx (ps_m st))) Malloc.BrkUntried))
    (LR2 : librep m2 d2 (pws c2) LA2 LBL2)
    (SO2 : stdout_file m2 (ps_so st))
    (PAY2 : bytes_at psegsUS m2 (ac_pay F) (to_bytes (@d_prog bptr zt zobj d2)))
    (CFG2 : bytes_at psegsUS m2 (ac_cfg F) (to_bytes (@d_cfg bptr zt zobj d2)))
    (IB12 : Z.le (blk_addr (ac_buf F)) (ac_cfg F))
    (IB22 : Z.le (Z.add (ac_cfg F) (@zlength Z (@d_cfg bptr zt zobj d2))) (ac_pay F))
    (IB32 : Z.le (Z.add (ac_pay F) (@zlength Z (@d_prog bptr zt zobj d2))) (Z.add (blk_addr (ac_buf F)) (blk_size (ac_buf F))))
    (ERR2 : rw_cells psegsUS m2 RERRNO (@cons cell (C4 (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (zt_errno (@d_t bptr zt zobj d2)))) (@nil cell)))
    (UP2 : stdout_ptr_cells m2)
    (UR2 : prelro_cells0 m2)
    (SYS2 : TrampSysStmtSU.sys_cells m2 (zt_sys (@d_t bptr zt zobj d2)))
    (io : list (bv (Npos (xO (xO (xO xH))))))
    (IO2 : rw_cells psegsUS m2 SU_SC_IO (@cons cell (CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D3 (Decimal.D2 (Decimal.D7 (Decimal.D6 (Decimal.D9 Decimal.Nil))))))) io) (@nil cell)))
    (MEMI2 : mem_inv psegsUS m2)
    (ST2 : stk psegsUS m2 (ac_lo F) (ac_sp F))
    (AUX2 : @rauxv_ok rc m2 (ac_ab F))
    (DI2 : dinv d2)
    (inb : list Z)
    (d3 : dstate bptr zt zobj)
    (y5 y6 y7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
    (m3 : forall _ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))), option (bv (Npos (xO (xO (xO xH))))))
    (c3 : vmc)
    (MC3 : @MemInvSUc rc librep hp F d3 st m3 c3)
    (EH3 : @eq (list (prod (prod Z Z) Z)) (mv_h c3) (mv_h c2))
    (EA3 : @eq Z (mv_arena c3) (mv_arena c2))
    (K23 : PA_model.dkeep d2 d3)
    (MF23 : mf Z0 d2 d3)
    (DI3 : dinv d3)
    (ILEN : Z.le (@zlength Z inb) (Z.of_N SC_IO))
    (IBY : @Forall Z (fun b : Z => and (Z.le Z0 b) (Z.lt b (Zpos (xO (xO (xO (xO (xO (xO (xO (xO xH))))))))))) inb)
    (IOB3 : bytes_at psegsUS m3 SU_SC_IO (to_bytes inb))
    (MU3 : munch (@cons (prod Z Z) (@pair Z Z (Z.add (Z.add (ac_sp F) SU_V_OFF) (Zpos (xO (xO (xO (xO xH)))))) (Z.add (Z.add (ac_sp F) SU_V_OFF) (Zpos (xO (xO (xO (xI xH))))))) (@cons (prod Z Z) (@pair Z Z (Z.add (Z.add (ac_sp F) SU_V_OFF) (Zpos (xO (xO (xO (xI (xO (xI (xO xH))))))))) (Z.add (Z.add (ac_sp F) SU_V_OFF) (Zpos (xO (xO (xO (xO (xI (xI (xO xH)))))))))) (@cons (prod Z Z) (@pair Z Z SU_SC_IO (Z.add SU_SC_IO (Z.of_N SC_IO))) (@cons (prod Z Z) (@pair Z Z (Z.sub (Z.sub (ac_sp F) SU_DS_FRAME) STAGE_DEPTHP) (Z.sub (ac_sp F) SU_DS_FRAME)) (@nil (prod Z Z)))))) m2 m3)
    (WM3 : wmono psegsUS m2 m3)
    (PR23 : presSU F (winVSU F) m2 m3)
    (LA3 LBL3 : list block)
    (V3 : VAT psegsUS m3 (Z.add (ac_sp F) SU_V_OFF) c3)
    (REL3 : @vm_rel zt zobj hp (ac_pay F) (ac_cfg F) d3 c3)
    (WF3 : @vm_wf zt zobj d3)
    (CH3 : arena_chain psegsUS m3 (mv_arena c3) (@d_arena bptr zt zobj d3) LA3)
    (SCR3 : scratch_ok m3 d3 LA3)
    (HP3 : @RHEAP rc st (@app block (ac_lb F) (@app block LA3 LBL3)) m3)
    (CB3 : not (@eq Malloc.brkstate (Malloc.c_brk (Malloc.s_ctx (ps_m st))) Malloc.BrkUntried))
    (LR3 : librep m3 d3 (pws c3) LA3 LBL3)
    (SO3 : stdout_file m3 (ps_so st))
    (P3 : list (bv (Npos (xO (xO (xO xH))))) := to_bytes (@d_prog bptr zt zobj d3))
    (PAY3 : bytes_at psegsUS m3 (ac_pay F) P3)
    (CFG3 : bytes_at psegsUS m3 (ac_cfg F) (to_bytes (@d_cfg bptr zt zobj d3)))
    (IB13 : Z.le (blk_addr (ac_buf F)) (ac_cfg F))
    (IB23 : Z.le (Z.add (ac_cfg F) (@zlength Z (@d_cfg bptr zt zobj d3))) (ac_pay F))
    (IB33 : Z.le (Z.add (ac_pay F) (@zlength Z (@d_prog bptr zt zobj d3))) (Z.add (blk_addr (ac_buf F)) (blk_size (ac_buf F))))
    (ERR3 : rw_cells psegsUS m3 RERRNO (@cons cell (C4 (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (zt_errno (@d_t bptr zt zobj d3)))) (@nil cell)))
    (UP3 : stdout_ptr_cells m3)
    (UR3 : prelro_cells0 m3)
    (SYS3 : TrampSysStmtSU.sys_cells m3 (zt_sys (@d_t bptr zt zobj d3)))
    (SB3 : sbufs_cellsSU m3)
    (MEMI3 : mem_inv psegsUS m3)
    (ST3 : stk psegsUS m3 (ac_lo F) (ac_sp F))
    (AUX3 : @rauxv_ok rc m3 (ac_ab F))
    (WFC3 : vmc_wf c3)
    (PRE3 : u8_pre (Z.add (ac_sp F) SU_V_OFF) c3 P3)
    (PPOS3 : Z.lt Z0 (ac_pay F))
    (PTOP3 : Z.le (Z.add (ac_pay F) (@zlength Z (@d_prog bptr zt zobj d3))) (@ATOP rc))
    (E31 : @eq Z (mv_prog c3) (ac_pay F))
    (E32 : @eq Z (mv_prog_len c3) (@zlength Z (@d_prog bptr zt zobj d3)))
    (E33 : @eq Z (mv_pc c3) (@d_pc bptr zt zobj d3))
    (E34 : @eq Z (mv_op_off c3) (@d_op_off bptr zt zobj d3))
    (E35 : @eq Z (mv_frame_end c3) (@d_fe bptr zt zobj d3))
    (EB3 : @eq Z (mv_bits c3) (@d_bits bptr zt zobj d3))
    (ENB3 : @eq Z (mv_nbits c3) (@d_nbits bptr zt zobj d3))
    (PB3 : u8ro psegsUS m3 (mv_prog c3) P3)
    (FOK3 : dsl_flag_spec_r2.flag_ok c3)
    (STlo3 : stk psegsUS m3 (ac_lo F) (Z.sub (ac_sp F) SU_DS_FRAME))
    (SThi3 : stk psegsUS m3 (Z.sub (ac_sp F) SU_DS_FRAME) (ac_sp F))
    (wb : bool := @fst bool (dstate bptr zt zobj) (PA_model.flagD d3))
    (FV : @eq Z (Z.b2z wb) (dsl_flag_spec_r2.flag_val c3 (to_bytes (@d_prog bptr zt zobj d3))))
    (d4 : dstate bptr zt zobj := @snd bool (dstate bptr zt zobj) (PA_model.flagD d3))
    (REL4 : @vm_rel zt zobj hp (ac_pay F) (ac_cfg F) d4 (dsl_flag_spec_r2.flag_vmc c3 (to_bytes (@d_prog bptr zt zobj d3))))
    (WF4 : @vm_wf zt zobj d4)
    (DK4 : PA_model.dkeep d3 d4)
    (MF4 : mf Z0 d3 d4)
    (DI4 : dinv d4)
    (y41 y411 y412 y413 : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))
    (m4 : forall _ : bv (Npos (xO (xO (xO (xO (xO (xO xH))))))), option (bv (Npos (xO (xO (xO xH))))))
    (MU4 : munch (@cons (prod Z Z) (@pair Z Z (Z.add (Z.add (ac_sp F) SU_V_OFF) (Zpos (xO (xO (xO (xO xH)))))) (Z.add (Z.add (ac_sp F) SU_V_OFF) (Zpos (xO (xO (xO (xI xH))))))) (@cons (prod Z Z) (@pair Z Z (Z.add (Z.add (ac_sp F) SU_V_OFF) (Zpos (xO (xO (xO (xO (xO (xO (xI (xO (xO xH))))))))))) (Z.add (Z.add (ac_sp F) SU_V_OFF) (Zpos (xO (xO (xO (xI (xO (xO (xI (xO (xO xH)))))))))))) (@cons (prod Z Z) (@pair Z Z (Z.sub (Z.sub (ac_sp F) SU_DS_FRAME) (Zpos (xO (xO (xO (xO xH)))))) (Z.sub (ac_sp F) SU_DS_FRAME)) (@nil (prod Z Z))))) m3 m4)
    (WM4 : wmono psegsUS m3 m4)
    (MI4 : mem_inv psegsUS m4)
    (c4 : vmc := dsl_flag_spec_r2.flag_vmc c3 P3)
    (V4 : VAT psegsUS m4 (Z.add (ac_sp F) SU_V_OFF) c4)
    (PB4 : u8ro psegsUS m4 (mv_prog c3) P3)
    (STlo4 : stk psegsUS m4 (ac_lo F) (Z.sub (ac_sp F) SU_DS_FRAME))
    (ST4 : stk psegsUS m4 (ac_lo F) (ac_sp F))
    (DST4 : @eq Z (@d_steps bptr zt zobj d4) (@d_steps bptr zt zobj d3))
    (KP : @eq (list Z) (@d_prog bptr zt zobj d4) (@d_prog bptr zt zobj d3))
    (KC : @eq (list Z) (@d_cfg bptr zt zobj d4) (@d_cfg bptr zt zobj d3))
    (KFE : @eq Z (@d_fe bptr zt zobj d4) (@d_fe bptr zt zobj d3))
    (KH : @eq (list (handle zobj)) (@d_h bptr zt zobj d4) (@d_h bptr zt zobj d3))
    (KT : @eq zt (@d_t bptr zt zobj d4) (@d_t bptr zt zobj d3))
    (KA : @eq (list (prod bptr Z)) (@d_arena bptr zt zobj d4) (@d_arena bptr zt zobj d3))
    (KB : @eq (list (prod N (prod bptr Z))) (@d_blocks bptr zt zobj d4) (@d_blocks bptr zt zobj d3))
    (KS : @eq Z (@d_sched32 bptr zt zobj d4) (@d_sched32 bptr zt zobj d3))
    (KN : @eq Z (@d_alloc_n bptr zt zobj d4) (@d_alloc_n bptr zt zobj d3))
    (KOB : @eq Z (@d_out_bytes bptr zt zobj d4) (@d_out_bytes bptr zt zobj d3))
    (KOW : @eq Z (@d_out_written bptr zt zobj d4) (@d_out_written bptr zt zobj d3))
    (KDG : @eq Z (@d_digest bptr zt zobj d4) (@d_digest bptr zt zobj d3))
    (KTE : @eq bool (@d_terse bptr zt zobj d4) (@d_terse bptr zt zobj d3))
    (MC4 : @MemInvSUc rc librep hp F d4 st m4 c4)
    (ESC : @eq Z (Z.of_N SC_IO) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH)))))))))))))))))
    (SCIO_LO : Z.le (Z.add SU_SC_IO (Zpos (xI (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH))))))))))))))))) (ac_lo F))
    (SV4 : rw_cells psegsUS m4 (Z.add (Z.sub (ac_sp F) SU_DS_FRAME) SU_DS_SAVES_OFF) (@map (bv (Npos (xO (xO (xO (xO (xO (xO xH)))))))) cell C8 sv))
    (LOC4 : rw_cells psegsUS m4 (Z.sub (ac_sp F) SU_DS_FRAME) (@cons cell (CB (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) loc) (@nil cell)))
    (PRA34 : presSU F (winArmSU F) m3 m4)
    (PRA4 : presSU F (winArmSU F) m m4)
    (MFA : arm_frame d d4)
    (NR : and (Z.le Z0 (@zlength Z inb)) (Z.le (@zlength Z inb) (Zpos (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO (xO xH))))))))))))))))))
    (PNZ : not (@eq Z pv Z0))
    (PVE : @eq Z pv (@nthN Z slot (pws c) Z0))
    (KH3 : @eq (list (handle zobj)) (@d_h bptr zt zobj d3) (@d_h bptr zt zobj d2))
    (DH4 : @eq (list (handle zobj)) (@d_h bptr zt zobj d4) (@d_h bptr zt zobj d))
    (EH4 : @eq (list (prod (prod Z Z) Z)) (mv_h c4) (mv_h c3))
    (PWS4 : @eq (list Z) (pws c4) (pws c))
    (LA4 LBL4 : list block)
    (MNL4 : @MemInvSUcNL rc hp F d4 st m4 c4 LA4 LBL4 (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (zt_errno (@d_t bptr zt zobj d4))))
    (LR4 : librep m4 d4 (pws c4) LA4 LBL4)
    (V4n : VAT psegsUS m4 (Z.add (ac_sp F) SU_V_OFF) c4)
    (REL4n : @vm_rel zt zobj hp (ac_pay F) (ac_cfg F) d4 c4)
    (WF4n : @vm_wf zt zobj d4)
    (CH4 : arena_chain psegsUS m4 (mv_arena c4) (@d_arena bptr zt zobj d4) LA4)
    (SCR4 : scratch_ok m4 d4 LA4)
    (HP4 : @RHEAP rc st (@app block (ac_lb F) (@app block LA4 LBL4)) m4)
    (BRK4 : not (@eq Malloc.brkstate (Malloc.c_brk (Malloc.s_ctx (ps_m st))) Malloc.BrkUntried))
    (SO4 : stdout_file m4 (ps_so st))
    (PAY4 : bytes_at psegsUS m4 (ac_pay F) (to_bytes (@d_prog bptr zt zobj d4)))
    (CFG4 : bytes_at psegsUS m4 (ac_cfg F) (to_bytes (@d_cfg bptr zt zobj d4)))
    (B14 : Z.le (blk_addr (ac_buf F)) (ac_cfg F))
    (B24 : Z.le (Z.add (ac_cfg F) (@zlength Z (@d_cfg bptr zt zobj d4))) (ac_pay F))
    (B34 : Z.le (Z.add (ac_pay F) (@zlength Z (@d_prog bptr zt zobj d4))) (Z.add (blk_addr (ac_buf F)) (blk_size (ac_buf F))))
    (ERR4 : rw_cells psegsUS m4 RERRNO (@cons cell (C4 (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (zt_errno (@d_t bptr zt zobj d4)))) (@nil cell)))
    (SOP4 : stdout_ptr_cells m4)
    (PRE4 : prelro_cells0 m4)
    (SYS4 : TrampSysStmtSU.sys_cells m4 (zt_sys (@d_t bptr zt zobj d4)))
    (SB4 : sbufs_cellsSU m4)
    (MEMI4 : mem_inv psegsUS m4)
    (ST4n : stk psegsUS m4 (ac_lo F) (ac_sp F))
    (AUX4 : @rauxv_ok rc m4 (ac_ab F))
    (KE : forall (e : handle zobj) (_ : @In (handle zobj) e (@d_h bptr zt zobj d4)), and (iff (@eq Z (@h_kind zobj e) K_DEF) (@ex zstrm (fun z : zstrm => @ex deflate_state (fun ds : deflate_state => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_def z ds)))))) (and (iff (@eq Z (@h_kind zobj e) K_INF) (@ex zstrm (fun z : zstrm => @ex inflate_state (fun st : inflate_state => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_inf z st)))))) (and (forall _ : @eq Z (@h_kind zobj e) Z0, @eq (option zobj) (@h_p zobj e) (@None zobj)) (and (@ex Z (fun pv : Z => and (hp (@h_p zobj e) pv) (and (Z.le Z0 pv) (Z.lt pv (Z.pow (Zpos (xO xH)) (Zpos (xO (xO (xO (xO (xO (xO xH)))))))))))) (and (iff (@eq Z (@h_kind zobj e) K_RAW) (@ex (list Z) (fun bs : list Z => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_raw bs))))) (and (iff (@eq Z (@h_kind zobj e) K_ZBUF) (@ex (list Z) (fun bs : list Z => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_zbuf bs))))) (and (iff (@eq Z (@h_kind zobj e) K_GZ) (@ex GzStateS.gzst (fun g : GzStateS.gzst => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_gz g))))) (iff (@eq Z (@h_kind zobj e) K_FD) (@ex Z (fun fd : Z => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_fd fd))))))))))))
    (KG4 : forall (i : N) (g : GzStateS.gzst) (_ : N.lt i (Npos (xO (xO (xO (xO xH)))))) (_ : @eq (option zobj) (@h_p zobj (@nthN (handle zobj) i (@d_h bptr zt zobj d4) (@h_empty zobj))) (@Some zobj (ZO_gz g))), GzStateP.gz_handle_inv psegsUS U.GzRepsC.gz_defrepC U.GzRepsC.gz_infrepC U.GzRepsC.gz_rhinvC U.GzRepsC.gz_whinvC m4 (LibBlkMap.bmap (@d_blocks bptr zt zobj d4) LBL4) (@nthN Z i (pws c4) Z0) g)
    (EIN : @In (handle zobj) e (@d_h bptr zt zobj d4))
    (KGZ : iff (@eq Z (@h_kind zobj e) K_GZ) (@ex GzStateS.gzst (fun g : GzStateS.gzst => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_gz g)))))
    (g : GzStateS.gzst)
    (HPG : @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_gz g)))
    (HPG4 : @eq (option zobj) (@h_p zobj (@nthN (handle zobj) slot (@d_h bptr zt zobj d4) (@h_empty zobj))) (@Some zobj (ZO_gz g)))
    (HINV4 : GzStateP.gz_handle_inv psegsUS U.GzRepsC.gz_defrepC U.GzRepsC.gz_infrepC U.GzRepsC.gz_rhinvC U.GzRepsC.gz_whinvC m4 (LibBlkMap.bmap (@d_blocks bptr zt zobj d4) LBL4) pv g)
    :
    @implM PState psegsUS (prod Z (dstate bptr zt zobj)) (@bindD PState bptr zt zobj (prod Z GzStateS.gzst) Z (@ZHooksS.zliftS PState bptr raw_malloc raw_free (prod Z GzStateS.gzst) ZHooksD.G0 (fun hk : ZHooksS.gzhooks ZHooksS.zgS => @GzWrite_m.gzwrite_m ZHooksS.zgS hk (@GzErrorS.gz_error_h ZHooksS.zgS hk) StrError.strerror_m g (AddrUS.d_sc_io) inb match wb return Z with | true => GzWriteArmS.GZW_SENT_LEN | false => Z.of_nat (@length Z inb) end)) (fun res : prod Z GzStateS.gzst => match res return MD PState bptr zt zobj Z with | @pair _ _ r g' => @bindD PState bptr zt zobj unit Z (@GzWriteArmS.gzw_hstore PState bptr slot K_GZ (ZO_gz g') (@h_n zobj e)) (fun _ : unit => @bindD PState bptr zt zobj unit Z (@znote PState bptr ps_so set_so_ps (@app Z (s (String.String (Ascii.Ascii true true true false false true true false) (String.String (Ascii.Ascii false true false true true true true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true true true false true true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))))))))))) (@app Z (udecZ (Z.of_nat (@length Z inb))) (@app Z (s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true false false true true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))))) (@app Z (sdecZ match wb return Z with | true => Zpos xH | false => Z0 end) (@app Z (s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))) (@app Z (sdecZ r) (@app Z (s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))))) (@app Z (sdecZ (GzWriteArmS.gzw_errS g')) (@cons Z (Zpos (xO (xI (xO xH)))) (@nil Z))))))))))) (fun _ : unit => @ret PState bptr zt zobj Z match andb (Z.eqb r Z0) (orb wb (negb (Z.eqb (Z.of_nat (@length Z inb)) Z0))) return Z with | true => DSL_LIBERR | false => DSL_OK end)) end) d4) st (@arm_postSU rc librep hp F (Npos (xO (xO (xI (xI (xO xH)))))) d m sv (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (ac_gp F)) (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) RATP)) (MS (mkR (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) S44_RET_GZW) (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (Z.sub (ac_sp F) SU_DS_FRAME)) (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (ac_gp F)) (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) RATP) y5 y6 y7 (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (Z.add (ac_sp F) SU_V_OFF)) (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (Zpos (xO xH))) (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) pv) (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) S44_SCIO) (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) match Z.eqb (Z.b2z wb) Z0 return Z with | true => @zlength Z inb | false => Z.opp (Z.pow (Zpos (xO xH)) (Zpos (xI (xI (xI (xI xH)))))) end) y413 z14 z15 z16 z17 (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) pv) (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (@zlength Z inb)) (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (Z.b2z wb)) (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (Z.lor (Z.b2z wb) (@zlength Z inb))) s6 s7 s8 s9 s10 s11 z28 z29 z30 z31) FR (Z_to_bv (Npos (xO (xO (xO (xO (xO (xO xH))))))) (AddrUS.f_gzwrite)) fc (@None (bv (Npos (xO (xO (xO (xO (xO (xO xH))))))))) m4 (seg_rom psegsUS)).
  Proof.
      assert (HPGd : h_p (nthN slot (d_h d) h_empty) = Some (ZO_gz g)) by (rewrite <- EE; exact HPG).
      pose proof K23 as (_ & _ & _ & _ & KT3 & KA3 & KB3 & KS3 & KN3 & KOB3 & _).
      assert (DF2 : d_t d2 = d_t d /\ d_blocks d2 = d_blocks d /\ d_alloc_n d2 = d_alloc_n d /\ d_out_bytes d2 = d_out_bytes d
                    /\ d_steps d2 = d_steps d /\ d_live d2 = d_live d /\ d_arena d2 = d_arena d).
      { unfold d2. destruct d; cbn; repeat split. }
      destruct DF2 as (DT2 & DB2 & DN2 & DO2 & DS2 & DL2 & DA2).
      assert (DS3 : d_steps d3 = d_steps d2)
        by exact (af_steps _ _ (mf_arm_frame 0 d2 d3 MF23 ltac:(first [ (unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia) | (vm_compute; discriminate) ]))).
      assert (DB4 : d_blocks d4 = d_blocks d) by (rewrite KB, KB3; exact DB2).
      assert (DN4 : d_alloc_n d4 = d_alloc_n d) by (rewrite KN, KN3; exact DN2).
      assert (DO4 : d_out_bytes d4 = d_out_bytes d) by (rewrite KOB, KOB3; exact DO2).
      assert (DS4 : d_steps d4 = d_steps d) by (rewrite DST4, DS3; exact DS2).
      assert (PTR : 0 < pv /\ pv mod 8 = 0).
      { split; [lia|].
        destruct HINV4 as ((pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                            & BI & _) & _).
        destruct BI as (k & Lk & Ak & Sk).
        pose proof (LibBlkMap.bmap_In _ _ _ _ Lk) as KIN.
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP4
                      (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror KIN))))) as (R1 & R2 & _).
        rewrite <- Ak. Z.div_mod_to_equations. lia. }
      assert (ROOM4 : arm_room d4).
      { pose proof (vw_cur _ WF4n) as CUR4. destruct ROOM as (_ & RM2 & RM3). split; [lia|]. rewrite DN4, DO4. split; assumption. }
      destruct (LR_BLKS _ _ _ _ _ LR4) as [PERM4 LBLR4].
      assert (NDL4 : List.NoDup (map blk_id LBL4)).
      { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP4) as ND.
        rewrite !map_app in ND.
        apply NoDup_app_remove_l in ND. apply NoDup_app_remove_l in ND. exact ND. }
      assert (ND4 : List.NoDup (map fst (d_blocks d4))) by exact (proj2 (di_ids _ DI4)).
      pose proof (GzInHeapS.gz_in_heap_slotS d4 [] LBL4 slot g HPG4 ND4 PERM4 LBLR4 NDL4) as GIH.
      pose proof (GzArmCallSU.gzarm_sp_roomU F GzWriteDSU.GZWRITEF_DEPTH_U AOK
                    ltac:(split; apply Z.leb_le; vm_compute; reflexivity)) as (SPR & SP16).
      unfold GzArmCallSU.gzarm_spU in SPR, SP16.
       
      destruct GR as (GR1 & GR2).
      pose proof (GR2 slot g SL HPGd) as RUNg.
      pose proof (vw_steps _ WF4n) as STP4. pose proof (vw_budget _ WF4n) as BUD4. pose proof (vw_step_max _ WF4n) as SMX4.
      assert (SUM62 : GzBoundS.gz_sum g < 2^62).
      { destruct RUNg as (_ & SUMg). unfold GzBoundS.GZ_STEP in SUMg. rewrite DS4 in STP4.
        destruct SMX4 as [SX|[SX|[SX|SX]]]; rewrite SX in BUD4;
          first [ (clear - SUMg STP4 BUD4; lia) | (idtac "SU44_SLOW_SUM62"; lia) ]. }
       
      assert (WOKW : GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWriteRun.gz_wokw g).
      { intros WM. destruct HINV4 as (_ & _ & HW). exact (proj1 (proj2 (HW WM))). }
      assert (WOK : GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWrite_m.gz_wok g) by (intros WM; exact (proj1 (WOKW WM))).
      set (lenw := if wb then GzWriteArmS.GZW_SENT_LEN else Z.of_nat (length inb)) in *.
      assert (LENR : 0 <= lenw < 2^32).
      { unfold lenw. destruct wb; [split; vm_compute; first [discriminate | reflexivity] | unfold zlength in NR; lia]. }
      assert (LENS : lenw < 2^31 -> lenw <= GzWrite_m.zlen inb /\ GzWrite_m.byte_list inb).
      { unfold lenw. destruct wb; [intros H; exfalso; revert H; vm_compute; discriminate|].
        intros _. split; [unfold GzWrite_m.zlen; lia| exact IBY]. }
      pose proof (GzWritePf.gzwrite_run g AddrUS.d_sc_io inb lenw WOKW LENR LENS) as RUNS.
      pose proof (GzRunFacts.gz_runL_of_runS_lfr _ _ _ _ _ _ RUNS (GzWriteRunPf.lfr_gzwrite _ _ _ _ _)) as RUNL.
      pose proof (SysCellsP.sys_cells_wf _ _ _ _ SYS4) as SWF4.
      destruct (RUNS (ZHooksS.gs0 d4) eq_refl SWF4) as (a0' & gh' & EQR & S32R & CFGR & EVR & TKR & NTR & RQR & PKR & SWR & RR).
      pose proof (vw_alloc_n _ WF4n) as AN4.
      assert (TKS : ZHooksS.gs_tick gh' = d_alloc_n d4 + Z.of_nat (GzRunS.gz_ntick (ZHooksS.gs_log gh'))).
      { rewrite TKR. cbn [ZHooksS.gs_tick ZHooksS.gs0].
        assert (TSM : forall k t, 0 <= t -> t + Z.of_nat k < 2^32 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks k t = t + Z.of_nat k).
        { clear. induction k as [|k IH]; intros t H0 H1; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks]; [lia|].
          rewrite IH by lia. rewrite ZliftSRefileP.rf_m32_small by lia. lia. }
        first [ (apply TSM; clear - AN4 NTR; lia) | (apply TSM; lia) ]. }
      clear TKR.
       
      assert (XIN : forall a, GzStateP.gzfp (LibBlkMap.bmap (d_blocks d4) LBL4) pv g a -> in_block LBL4 a).
      { intros a [Ha|(b0 & k & Hb & _ & Lk & Hr)].
        - destruct HINV4 as ((pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                              & BI & _) & _).
          destruct BI as (k & Lk & Ak & Sk). exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Lk)|].
          first [ (clear - Ha Ak Sk; lia) | lia ].
        - exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Lk)| exact Hr]. }
       
      assert (IOB4 : bytes_at psegsUS m4 SU_SC_IO (to_bytes inb)).
      { assert (LB : Z.of_nat (length (to_bytes inb)) <= 32768).
        { unfold to_bytes. rewrite length_map. clear - NR. unfold zlength in NR. lia. }
        eapply (bytes_at_transport psegsUS); [exact IOB3| exact MU4| cbn [disjoint_from]].
        first [ (clear - SCIO_LO LB A16 ALO ARS ATR AB47; unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia)
              | (match goal with |- ?G => idtac "SU44_DJ4" G end; unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia) ]. }
      assert (NOTFP : forall x, SU_SC_IO <= x < SU_SC_IO + 32768 ->
                        ~ GzStateP.gzfp (LibBlkMap.bmap (d_blocks d4) LBL4) pv g x).
      { intros x Hx FP. apply XIN in FP. destruct FP as (k & Hk & Hr).
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP4
                      (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror Hk))))) as RG.
        exact (GzPutArmSitesU.scio_apart_block _ _ x RG Hx Hr). }
       
      assert (SCP : 0 < SU_SC_IO /\ SU_SC_IO + 32768 < 2^63).
      { assert (E : ((0 <? SU_SC_IO) && (SU_SC_IO + 32768 <? 2^63))%bool = true) by (vm_compute; reflexivity).
        apply andb_true_iff in E. destruct E as [E1 E2]. apply Z.ltb_lt in E1. apply Z.ltb_lt in E2. lia. }
      

      eapply implMD_bind.
      { eapply (ZliftSExitErrnoP.zliftS_exit_implM_errno _ _ ZHooksD.G0 _ d4 a0' gh' st _ _ EQR).
        eapply (ZliftSRefileP.zliftS_refile raw_malloc raw_free _ _ ZHooksD.G0 _ snd _ 8 8 d4 slot g st _ _ RUNL).
        - intros a kept (RW & RN & _). destruct (Z.eq_dec (GzStateS.gz_mode g) GzStateS.GZ_WRITE) as [WM|WM].
          + exact (proj1 (proj2 (RW WM))).
          + destruct (RN WM) as [-> P]. exact P.
        - exact SWF4.
        - exact HPG4.
        - exact PERM4.
        - exact ND4.
        - exact (proj1 (di_ids _ DI4)).
        - lia.
        - destruct ROOM4 as (_ & RM42 & _). unfold ARM_TICKS_MAX in RM42. lia.
        -  
          lazymatch goal with
          | |- Monad.implM _ _ _ _ (MS (mkR ?w1 ?w2 ?w3 ?w4 ?w5 ?w6 ?w7 ?w8 ?w9 ?w10 ?w11 ?w12 ?w13 ?w14 ?w15 ?w16 ?w17 ?w18
                                          ?w19 ?w20 ?w21 ?w22 ?w23 ?w24 ?w25 ?w26 ?w27 ?w28 ?w29 ?w30 ?w31) _ _ _ _ _ _) =>
              eapply (GZWRITE w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24
                        w25 w26 w27 w28 w29 w30 w31 FR fc m4 st d4 (ac_lb F ++ LA4) LBL4 pv g S44_SCIO lenw inb
                        (ac_lo F) (ac_ab F))
          end.
          + apply unsigned_lit. exact A0R.
          + exact (proj1 PTR).
          + unfold GzHandleSU.gz_ptrU. exact PTR.
          + apply unsigned_lit. change S44_SCIO with SU_SC_IO. clear - SCP. lia.
          + exact LENR.
          +  
            unfold GzWriteS.sext32u, lenw. destruct wb.
            * first [ (vm_compute; reflexivity) | (match goal with |- ?G => idtac "SU44_A2T" G end; fail 1) ].
            * cbn [Z.b2z Z.eqb]. rewrite unsigned_lit by (clear - NR; unfold zlength in *; lia).
              rewrite (proj2 (Z.ltb_lt _ _)) by (clear - NR; unfold zlength in *; lia). reflexivity.
          + split; [exact HINV4| exact GIH].
          +  
            intros _ LP.
            assert (LNW : lenw = Z.of_nat (length inb)).
            { unfold lenw in *. destruct wb; [exfalso; revert LP; vm_compute; first [ (intros [_ H]; discriminate H) | (intros [H _]; discriminate H) ]| reflexivity]. }
            rewrite LNW. change S44_SCIO with SU_SC_IO.
            assert (LN2 : 0 <= Z.of_nat (length inb) <= 32768) by (clear - NR; unfold zlength in NR; lia).
            split; [exact IOB4|]. split; [reflexivity|]. split; [exact IBY|].
            split; [apply GzPutArmSitesU.scio_kept_U; exact LN2|].
            split; [intros x Hx; apply NOTFP; clear - Hx LN2; lia|].
            clear - SCP LN2; lia.
          + intros _ LP. split.
            * unfold GzStateS.GZ_OFF_MAX. unfold GzBoundS.gz_sum in SUM62.
              first [ (clear - SUM62 LP; lia) | (match goal with |- ?G => idtac "SU44_OFF" G end; lia) ].
            * exact (proj1 RUNg).
          + eapply (GzArmCallSU.minv_gz_call_preU librep hp F d4 st m4 c4 LA4 LBL4 (ac_sp F - SU_DS_FRAME)
                      GzWriteDSU.GZWRITEF_DEPTH_U GzWriteDS.GZWRITEF_TICKS_D);
              first [ exact AOK | exact MNL4 | exact LR4 | exact LR_BLKS | exact DI4 | exact ROOM4 | exact FRM
                    | exact (GzPutArmSitesU.loc_presSU F m m4 XK PRA4)
                    | exact SPR | exact SP16
                    | (unfold GzArmCallSU.gzarm_spU; apply Z.le_refl)
                    | (apply Z.leb_le; vm_compute; reflexivity)
                    | (split; apply Z.leb_le; vm_compute; reflexivity)
                    | (vm_compute; reflexivity)
                    | (match goal with |- ?G => idtac "SU44_PRE_LIA" G end; lia)
                    | (match goal with |- ?G => idtac "SU44_PRE_LEFT" G end; fail 1) ]. }
      cbv beta. intros [r g'] d5 st5 ms5 ((PO5 & RF5) & EA5 & ZX5 & AN5 & SO5 & ZE5).
      cbn [fst snd] in EA5, ZX5, AN5, RF5, ZE5.
      unfold GzWriteS.gz_w_post in PO5. cbv beta iota in PO5.
      destruct PO5 as (q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & q8 & q9 & q10 & q11 & q12 & q13 & F5 & fc5 & m5 & LBL5
                       & -> & POST5 & BK5 & LK5 & HINV5 & GIH5).
       
      pose proof EQR as EQ5. rewrite <- EA5 in EQ5.
      pose proof HINV4 as ((pa7 & ma7 & ia7 & oa7 & nx7 & st7 & jk7 & hw7 & ef7 & rs7 & fn7 & ni7 & no7 & ao7 & pd17 & pd27
                            & zr17 & zr27 & BI4 & _ & _ & _ & _ & _ & RG4 & _) & _).
      destruct (GzWriteGrowthPf.gzwrite_growth g AddrUS.d_sc_io inb lenw (ZHooksS.gs0 d4) gh' r g' WOKW ltac:(lia)
                  (fun LP => LENS (proj2 LP)) (proj1 RG4) (proj1 RUNg)
                  ltac:(clear - SUM62 LENR; unfold GzWriteGrowth.gzwrite_inc, GzBoundS.GZ_OFF_MAX; destruct (lenw <? 2^31); lia)
                  SWF4 EQ5) as (LOWg' & SUMg' & MODEg').
       
      assert (AN45 : d_alloc_n d4 <= d_alloc_n d5 <= d_alloc_n d4 + 8 /\ d_alloc_n d5 < 2^31).
      { rewrite AN5, TKS.
        destruct ROOM4 as (_ & RM42 & _). unfold ARM_TICKS_MAX in RM42.
        first [ (clear - RM42 AN4 NTR; lia) | (idtac "SU44_SLOW_AN45"; lia) ]. }
      assert (AN5R : 0 <= d_alloc_n d5 < 2^31) by (clear - AN45 AN4; lia).
       
      destruct (GzArmCallSUf.minv_of_gz_call_postU hp F d4 d5 st st5 m4 m5 c4 LA4 LBL4 LBL5
                  (GzStateP.gzfp (LibBlkMap.bmap (d_blocks d4) LBL4) pv g) (ac_sp F - SU_DS_FRAME) fc5 AOK
                  ltac:(unfold GzArmCallSU.gzarm_spU; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia) MNL4 POST5 XIN ZX5 AN5R SO5)
        as (MNL5 & PRS5 & MAG5 & FRM5 & NDB5 & IDS5).
      pose proof MNL5 as (V5 & REL5 & WF5 & CH5 & SCR5 & HP5 & BRK5 & AEF5 & SO5' & PAY5 & CFG5 & B15 & B25 & B35 & ERR5
                          & SOP5 & PRE5 & SYS5 & SB5 & MEMI5 & ST5 & AUX5 & GZB5R).
       
      lazymatch type of GZB5R with
      | _ /\ _ => destruct GZB5R as [GZB5 AST5]
      | _ => rename GZB5R into GZB5
      end.
      rewrite (ret_pc_even S44_RET_GZW) by (unfold S44_RET_GZW; cbn; lia).
       
      unfold GzWriteArmS.gzw_hstore.
      apply PA_fr_lib.implMD_modify_bind. cbv beta.
      set (d6 := sd_h d5 (set_nthN slot (d_h d5) {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n e |})) in *.
       
      assert (LOC5 : rw_cells psegsUS m5 (ac_sp F - SU_DS_FRAME) [CB 248 loc]).
      { eapply (DrvAgree.rw_cells_magree psegsUS _ m4 m5); [exact MAG5| exact LOC4|].
        cbn [cells_size csize]. intros a Ha. lia. }
      destruct (SU_A37_proof.locals_C4 psegsUS m5 _ loc LOC5) as (lx & ly & lw & Llx & Lly & SPL5).
      assert (CW5 : rw_cells psegsUS m5 (ac_sp F - SU_DS_FRAME + 128) [C4 lw]).
      { pose proof (GzqRepCellsP.rw_cells_slice psegsUS m5 _ _ 1 1 SPL5) as X. cbn in X. exact X. }
       
      pose proof HINV5 as (GZR5 & HR5 & HW5).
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
        first [ (clear - R1 R2 R3 R4 Ak Sk ATL A16 ALO ARS ATR AB47 SPR; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia)
              | (idtac "SU44_SLOW_PHI"; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia) ]. }
       
      assert (RCR : 0 <= r < 2^31).
      { pose proof RR as RR5. rewrite <- EA5 in RR5. cbn [fst] in RR5. destruct RR5 as (_ & _ & R1).
        destruct (Z.leb_spec 2147483648 lenw) as [LB|LB]; [| clear - R1 LB; lia].
        pose proof EQ5 as H. unfold GzWrite_m.gzwrite_m in H.
        match type of H with (if ?c then _ else _) _ = _ => destruct c end.
        - unfold ZIface.sret in H. injection H as <- _ _. lia.
        - apply GzPutcAddr.sbind_inv_pa in H as (g1 & gh1 & E1 & H). cbv beta in H.
          rewrite (proj2 (Z.leb_le 2147483648 lenw) LB) in H.
          apply GzPutcAddr.sbind_inv_pa in H as (g2 & gh2 & E2 & H). cbv beta in H.
          unfold ZIface.sret in H. injection H as <- _ _. lia. }
       
      apply PA_fr_lib.implM_prefix'.
      eapply (ss44_s4 _ (ac_sp F - SU_DS_FRAME) _ _ lw m5 F5 fc5); [exact MEMI5| exact CW5|].
      intros m6 CW6 MU6 WM6 MI6.
      assert (GEC6 : GzqLeaf.gzerror_cells psegsUS m6 pv (GzStateS.gz_mode g') (GzStateS.gz_err g') msg).
      { destruct GEC5 as (G1 & G2 & G3 & G4 & G5 & C1 & C2 & C3).
        split; [exact G1|]. split; [exact G2|]. split; [exact G3|]. split; [exact G4|]. split; [exact G5|].
        split; [eapply (rw_cells_transport psegsUS); [exact C1| exact MU6| exact WM6| cbn [disjoint_from cells_size csize]; lia]|].
        split; [eapply (rw_cells_transport psegsUS); [exact C2| exact MU6| exact WM6| cbn [disjoint_from cells_size csize]; lia]|].
        eapply (rw_cells_transport psegsUS); [exact C3| exact MU6| exact WM6| cbn [disjoint_from cells_size csize]; lia]. }
      eapply (GzqLeafPfU.gzerror_stmtSU_proof _ pv (ac_sp F - SU_DS_FRAME + 128) (GzStateS.gz_mode g') (GzStateS.gz_err g') msg
                m6 F5 fc5).
      { exact MI6. }
      { right. split; [exact GEC6| unfold GzHandleSU.gz_ptrU; exact PTR]. }
      { right. pose proof ATOP_lo as ATL. pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
        split; [first [ (clear - ATL AR A16 ALO ARS ATR AB47 SPR SP16; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia)
                      | (idtac "SU44_SLOW_GE1"; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia) ]|].
        split; [first [ (clear - ATL AR A16 ALO ARS ATR AB47 SPR SP16; unfold SU_DS_FRAME, SU_TR_FRAME in *; lia)
                      | (idtac "SU44_SLOW_GE2"; unfold SU_DS_FRAME, SU_TR_FRAME in *; lia) ]|].
        split; [first [ (clear - A16 SP16; unfold SU_DS_FRAME in *; Z.div_mod_to_equations; lia)
                      | (idtac "SU44_SLOW_GE3"; unfold SU_DS_FRAME; Z.div_mod_to_equations; lia) ]|].
        split; [exists (Z_to_bv 64 0); exact CW6| right; first [ (clear - PHI; lia) | (idtac "SU44_SLOW_GE4"; lia) ]]. }
      { intros e11 e12 e13 NS. exfalso. unfold GzqLeaf.gzerror_stores in NS. rewrite MODE5 in NS.
        rewrite (proj2 (Z.eqb_neq pv 0)) in NS by (clear - PTR; lia).
        rewrite (proj2 (Z.eqb_neq (ac_sp F - SU_DS_FRAME + 128) 0)) in NS
          by (pose proof ATOP_lo as ATL; clear - PHI PTR; lia).
        cbn in NS. discriminate NS. }
      intros m7 e11 e12 e13 STO CE7 MU7 WM7 MI7.
       
      rewrite (ret_pc_even S44_RET_GZERR) by (unfold S44_RET_GZERR; cbn; lia).
      pose proof GEC6 as (_ & _ & _ & ER6 & _). unfold GzStateS.gz_s32 in ER6.
      eapply (ss44_s5 _ (ac_sp F - SU_DS_FRAME) (GzStateS.gz_err g')); [exact ER6| exact MI7| exact CE7|].
      apply evt_done.
       
      assert (MCI7 : MemInvSUc librep hp F d6 st5 m7 c4).
      {  
        destruct (SU_A37_proof.zlift_exit_fields38 d4 d5 ZX5) as (XH5 & XA5 & XS5 & XT5).
         
        pose proof RF5 as RF5c. destruct RF5 as (FR6 & nb & FINC & DB5r & DH5r & PERM6 & NDB5r & NBF).
        pose proof POST5 as ((_ & _ & _ & _ & LBR5 & _) & _).
        assert (NDL5 : List.NoDup (map blk_id LBL5)).
        { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP5) as ND.
          rewrite !map_app in ND.
          apply NoDup_app_remove_l in ND. apply NoDup_app_remove_l in ND. exact ND. }
        assert (LKEEP : ZliftSRefileP.gz_lkeep d4 d5 LBL4 LBL5) by exact LK5.    
        destruct (ZliftSRefileP.refile_lbl d4 d5 FR6 nb LBL4 LBL5 DB5r LBLR4 LBR5 ND4 NDB5r NDL5 LKEEP) as (NL & ELBL & LRNL).
         
        assert (PV4 : pv = nthN slot (pws c4) 0) by (rewrite PWS4; exact PVE).
        pose proof POST5 as POST5c. rewrite PV4 in POST5c.
        pose proof BI4 as BI4c. try rewrite PV4 in BI4c.
        destruct (GzRefileMachSU.refile_machU hp F d4 d5 st st5 m4 m5 c4 LA4 LBL4 LBL5 (ac_sp F - SU_DS_FRAME) fc5 slot g g' 8
                    AOK ltac:(unfold GzArmCallSU.gzarm_spU; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia) MNL4 POST5c SL HPG4
                    BI4c PERM4 ND4 LBLR4 RF5c) as (M2 & M3).
         
        assert (DH6 : d_h d6 = set_nthN slot (d_h d4)
                        {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n (nthN slot (d_h d4) h_empty) |}).
        { change (d_h d6) with (set_nthN slot (d_h d5) {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n e |}).
          rewrite XH5, DH4, <- EE. reflexivity. }
         
        assert (LR6 : librep m5 d6 (pws c4) LA4 LBL5).
        { pose proof (LR_ZTINV _ _ _ _ _ LR4) as ZTI4.
          pose proof ZTI4 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & GSM4R).
           
          lazymatch type of GSM4R with
          | _ /\ _ => destruct GSM4R as [GSM4 ER4]
          | _ => rename GSM4R into GSM4
          end.
          eapply (LR_REFILE_GZ m4 m5 d4 d6 (pws c4) LA4 LBL4 LBL5 slot g g' (DslZlibS.zt_sys (d_t d5))
                    (DslZlibS.zt_errno (d_t d5)) FR6 nb NL);
            [ exact LR4 | exact SL | exact HPG4 | exact DH6 | exact XT5 | exact XA5 | exact FINC | exact DB5r | exact ELBL
            | exact LRNL | exact ND4 | exact NDB5r | (rewrite DH6; exact PERM6) | idtac | (rewrite <- PV4; exact HINV5) | exact M2
            | exact M3 ].
          eapply (SU_A37_proof.ztinv_refileU d4 d6 slot _ (DslZlibS.zt_sys (d_t d5)) (DslZlibS.zt_errno (d_t d5)) ZTI4 XT5 DH6).
           
          all: first [ (intros z ds E; cbn in E; discriminate E)
                     | (intros z s0 E; cbn in E; discriminate E)
                     | (intros g0 E; cbn in E; injection E as <-; cbn [h_n]; rewrite MODEg', DH4, <- EE; exact (GSM4 e g EIN HPG))
                     | (refine (eq_ind_r GzRdErrno.erange
                                 (GzWrErrno.gzwrite_m_errno ZHooksD.G0 _ _ _ _ (ZHooksS.gs0 d4) _ gh' _ EQR) ZE5);
                        exact ER4)
                     | (match goal with |- ?G => idtac "SU44_ZTI_LEFT" G end; fail 1) ]. }
         
        assert (E5x : nth (N.to_nat slot) (d_h d5) h_empty = e).
        { rewrite XH5, DH4, <- nthN_nth. symmetry. exact EE. }
        assert (HS6 : hs_rel hp (set_nthN slot (d_h d5) {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n e |})
                        (mv_h c4)).
        { assert (HS5 : hs_rel hp (d_h d5) (mv_h c4)) by (clear - REL5; unfold vm_rel in REL5; tauto).
          rewrite set_nthN_set_nth. apply (SU_A37_proof.hs_rel_set_nth38 hp _ _ _ _ h_empty HS5).
          rewrite E5x. intros [[k7 p7] n7] (Hk & Hp & Hr & Hn). unfold h_rel. cbn [h_kind h_p h_n].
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
        assert (REL6 : vm_rel hp (ac_pay F) (ac_cfg F) d6 c4) by (apply SU_A37_proof.vm_rel_sd_h38; [exact REL5 | exact HS6]).
         
        assert (GZB6 : forall i g0, (i < 16)%N -> h_p (nthN i (d_h d6) h_empty) = Some (ZO_gz g0) ->
                         GzBoundS.gz_runU (d_steps d6) g0).
        { intros i g0 Hi Hg. change (d_steps d6) with (d_steps d5).
          change (d_h d6) with (set_nthN slot (d_h d5) {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n e |}) in Hg.
          rewrite nthN_nth, set_nthN_set_nth in Hg.
          destruct (N.eq_dec i slot) as [->|NEi].
          - rewrite nth_set_nth_same in Hg by (rewrite (vw_h_len _ WF5); lia).
            cbn in Hg. injection Hg as <-. rewrite XS5, DS4.
            replace (d_steps d) with (d_steps d - 1 + 1) by lia.
            apply (GzBoundS_proof.gz_runU_step (d_steps d - 1) g g');
              [ first [ (clear - STP4 DS4 GR1; lia) | (idtac "SU44_SLOW_RS1"; lia) ]
              | exact RUNg| exact LOWg'
              | unfold GzBoundS.GZ_STEP; unfold GzWriteGrowth.gzwrite_inc in SUMg';
                destruct (Z.ltb_spec lenw (2^31)) as [L31|L31];
                  [ pose proof (proj1 (LENS L31)) as LZ; unfold GzWrite_m.zlen in LZ; unfold zlength in NR;
                    first [ (clear - SUMg' LZ NR; lia) | (match goal with |- ?G => idtac "SU44_RS2" G end; lia) ]
                  | first [ (clear - SUMg'; lia) | (match goal with |- ?G => idtac "SU44_RS3" G end; lia) ] ] ].
          - rewrite nth_set_nth_other in Hg by (clear - NEi; lia).
            rewrite <- nthN_nth in Hg. exact (GZB5 i g0 Hi Hg). }
        assert (MNL6 : MemInvSUcNL hp F d6 st5 m5 c4 LA4 LBL5 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d6)))).
        { split; [exact V5|]. split; [exact REL6|]. split; [exact WF6|]. split; [exact CH5|]. split; [exact SCR5|].
          split; [exact HP5|]. split; [exact BRK5|]. split; [exact AEF5|]. split; [exact SO5'|]. split; [exact PAY5|].
          split; [exact CFG5|]. split; [exact B15|]. split; [exact B25|]. split; [exact B35|]. split; [exact ERR5|].
          split; [exact SOP5|]. split; [exact PRE5|]. split; [exact SYS5|]. split; [exact SB5|]. split; [exact MEMI5|].
          split; [exact ST5|]. split; [exact AUX5 | first [ exact GZB6 | (split; [exact GZB6 | exact AST5]) ]]. }
        assert (MCI5 : MemInvSUc librep hp F d6 st5 m5 c4).
        { apply (proj2 (MemInvSUc_NL librep hp F d6 st5 m5 c4)). exists LA4, LBL5. split; [exact MNL6 | exact LR6]. }
         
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
        assert (V7 : VAT psegsUS m7 (ac_sp F + SU_V_OFF) c4).
        { unfold VAT in *. eapply (rw_cells_transport psegsUS); [exact V5 | exact MU57 | exact WM57 |].
          rewrite vcells_size. cbn [disjoint_from]. unfold SU_V_OFF, SU_DS_FRAME in *; lia. }
        eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d6 d6 st5 m5 m7
                  [(ac_sp F - SU_DS_FRAME + 128, ac_sp F - SU_DS_FRAME + 132)] c4 c4);
          first [ exact AOK | exact MCI5 | exact MU57 | exact WM57 | exact MI7 | exact ST7 | exact V7 | exact REL6
                | exact WF6 | reflexivity | apply Z.le_refl
                | (unfold PA_fr_lib.wbelow; repeat constructor; cbn; unfold ARM_STACK_SU, SU_DS_FRAME, SU_V_OFF in *; lia)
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
      { pose proof (cells_size_map_C8_44 sv) as CS. rewrite LSV in CS.
        eapply (rw_cells_transport psegsUS); [| exact MU7| exact WM7| cbn [disjoint_from]; unfold SU_DS_SAVES_OFF; lia].
        eapply (rw_cells_transport psegsUS); [| exact MU6| exact WM6| cbn [disjoint_from]; unfold SU_DS_SAVES_OFF; lia].
        eapply (DrvAgree.rw_cells_magree psegsUS _ m4 m5); [exact MAG5| exact SV4|].
        intros a Ha. unfold SU_DS_SAVES_OFF in *. lia. }
      assert (FR7 : rw_cells psegsUS m7 (ac_sp F - SU_DS_FRAME)
                      ([CB 248 (lx ++ le4 (Z_to_bv 64 (GzStateS.gz_err g')) ++ ly)] ++ map C8 sv)).
      { apply (proj2 (Startup_kit.rw_cells_app psegsUS m7 _ _ _)). split; [exact LOC7|].
        match goal with |- rw_cells _ _ ?A _ =>
          replace A with (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) by (cbn [cells_size csize]; unfold SU_DS_SAVES_OFF; lia) end.
        exact SV7. }
       
      assert (ERR6 : -2^31 <= GzStateS.gz_err g' < 2^31) by (clear - ER6; lia).
      assert (OVR : 0 <= Z.b2z wb <= 1) by (destruct wb; cbn; lia).
      assert (OB6 : d_out_bytes d6 + 239 < 2^63).
      { assert (E : d_out_bytes d6 = d_out_bytes d4) by (subst d6; rewrite ZX5; reflexivity).
        destruct ROOM4 as (_ & _ & RM43). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM43.
        first [ (clear - E RM43; lia) | (idtac "SU44_SLOW_OB6"; lia) ]. }
       
      eapply implMD_bind.
      { eapply (NOTE librep hp LR_FRAME LR_VM towrite_proof_r2_proof.towrite_proof_r2 F (ac_sp F - SU_DS_FRAME) d6 st5 m7 c4
                  SU_A44_note.ZF_gz_write44
                  (SU_A44_note.gw44_line (zlength inb) (Z.b2z wb) r (GzStateS.gz_err g'))
                  (SU_A44_note.gw44_args (zlength inb) (Z.b2z wb) r (GzStateS.gz_err g'))
                  S44_FMT [] ([CB 248 (lx ++ le4 (Z_to_bv 64 (GzStateS.gz_err g')) ++ ly)] ++ map C8 sv));
          [ exact AOK
          | exact MCI7
          | exact FR7
          | pose proof (cells_size_map_C8_44 sv) as CS; rewrite LSV in CS; cbn [cells_size app csize];
            first [ (clear - CS; unfold SU_DS_FRAME in *; lia) | (idtac "SU44_SLOW_N1"; unfold SU_DS_FRAME in *; lia) ]
          | unfold SU_DS_FRAME; clear - A16; lia
          | first [ (clear - A16 ALO ARS ATR AB47 SPR SP16; lia) | (idtac "SU44_SLOW_N3"; lia) ]
          | first [ (clear - A16 ALO ARS ATR AB47 SPR SP16; unfold SU_VNOTE_DEPTH, ARM_STACK_SU in *; lia)
                  | (idtac "SU44_SLOW_N4"; unfold SU_VNOTE_DEPTH, ARM_STACK_SU in *; lia) ]
          | cbn [u64s map app concat]; apply bytes_at_nil;
            pose proof ATOP_lo as ATL; pose proof (@ATOP_range rc) as AR; unfold ATOP_MIN, ATOP_MAX in AR;
            first [ (clear - ATL AR A16 ALO ARS ATR AB47 SPR SP16; unfold SU_DS_FRAME, SU_TR_FRAME, ARM_STACK_SU in *; lia)
                  | (idtac "SU44_SLOW_N5"; unfold SU_DS_FRAME, SU_TR_FRAME, ARM_STACK_SU in *; lia) ]
          | exact SU_A44_note.gw44_fmt_static
          | apply SU_A44_note.gw44_args_static; clear - NR OVR RCR ERR6; unfold zlength in *; lia
          | apply SU_A44_note.gw44_renders; clear - NR OVR RCR ERR6; unfold zlength in *; lia
          | apply SU_A44_note.gw44_fp_calls
          | apply SU_A44_note.gw44_line_len
          | apply SU_A44_note.gw44_line_bytes
          | unfold zlength; cbn [length Z.of_nat]; unfold SU_V_OFF, SU_DS_FRAME;
            first [ (clear - A16 ALO ARS ATR AB47 SPR SP16; lia) | (idtac "SU44_SLOW_N6"; lia) ]
          | exact OB6
          | exact FRM5 ]. }
      cbv beta. intros [] d8 st8 ms8 PO8.
      destruct PO8 as (o0 & o1 & o2 & p0 & p1 & p2 & p3 & p4 & p5 & p6 & p7 & o3 & o4 & o5 & o6 & FR8 & fc8 & m8 & -> & FC8 & Ed8
                       & MC8 & FRM8 & PR78 & MU8 & WM8).
      cbn [snd] in Ed8. subst d8. cbn [snd] in MC8.
      

      assert (PC4 : d_pc d4 <= d_fe d4) by (destruct ROOM4 as (RP & _); exact RP).
      assert (PC5 : d_pc d5 <= d_fe d5) by (rewrite ZX5; cbn; exact PC4).
      assert (MF45 : mf 8 d4 d5).
      { clear - ZX5 AN45 PC4. clearbody d4. rewrite ZX5. constructor; cbn; try reflexivity; try lia; try (exists []; reflexivity). }
      assert (MF56 : mf 0 d5 d6).
      { clear - PC5. subst d6. constructor; cbn; try reflexivity; try lia; try (exists []; reflexivity). }
      assert (PC6 : d_pc d6 <= d_fe d6) by (subst d6; cbn; exact PC5).
      set (ln44 := SU_A44_note.gw44_line (zlength inb) (Z.b2z wb) r (GzStateS.gz_err g')) in *.
      pose proof (SU_A44_note.gw44_line_len (zlength inb) (Z.b2z wb) r (GzStateS.gz_err g')) as LL1. fold ln44 in LL1.
      assert (MF68 : mf 1 d6 (PA_model.vnote_d true ln44 d6))
        by (apply PA_model.vnote_d_mf; [first [ (clear - LL1; lia) | lia ]| exact PC6]).
      assert (MF08 : mf (0 + 0 + 0 + 8 + 0 + 1) d (PA_model.vnote_d true ln44 d6)).
      { clear - MF2 MF23 MF4 MF45 MF56 MF68.
        eapply mf_trans; [| exact MF68| lia| lia].
        eapply mf_trans; [| exact MF56| lia| lia].
        eapply mf_trans; [| exact MF45| lia| lia].
        eapply mf_trans; [| exact MF4| lia| lia].
        eapply mf_trans; [exact MF2| exact MF23| lia| lia]. }
      assert (AF8 : arm_frame d (PA_model.vnote_d true ln44 d6))
        by (clear - MF08; eapply mf_arm_frame; [exact MF08| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
       
      assert (KB8 : forall b a, In b (ac_lb F) -> blk_addr b <= a < blk_addr b + blk_size b -> a < ac_sp F - SU_DS_FRAME).
      { intros bk a8 Hb Hr.
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP4
                      (in_or_app _ _ _ (or_introl Hb))) as (_ & _ & _ & R4 & _). pose proof ATOP_lo as ATL.
        first [ (clear - R4 Hr ATL A16 ALO ARS ATR AB47 SPR; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia)
              | (idtac "SU44_SLOW_KB8"; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia) ]. }
      assert (GT8 : GLOBALS_TOP <= ac_sp F - SU_DS_FRAME).
      { pose proof ATOP_lo as ATL.
        first [ (clear - ATL A16 ALO ARS ATR AB47 SPR SCIO_LO; unfold GLOBALS_TOP, ARM_STACK_SU, SU_DS_FRAME in *; lia)
              | (idtac "SU44_SLOW_GT8"; unfold GLOBALS_TOP, ARM_STACK_SU, SU_DS_FRAME in *; lia) ]. }
      assert (PR56 : presSU F (winArmSU F) m5 m6).
      { eapply presSU_of_munchG44; [exact KB8| exact GT8| exact MU6| exact WM6|].
        apply Forall_cons; [| apply Forall_nil]. cbn [fst snd]. intros q Hq. clear - Hq.
        split; [right; unfold winDSU, SU_DS_SAVES_OFF; lia| lia]. }
      assert (PR67 : presSU F (winArmSU F) m6 m7).
      { eapply presSU_of_munchG44; [exact KB8| exact GT8| exact MU7| exact WM7|].
        apply Forall_cons; [| apply Forall_nil]. cbn [fst snd]. intros q Hq. clear - Hq.
        split; [right; unfold winDSU, SU_DS_SAVES_OFF; lia| lia]. }
      assert (PR08 : presSU F (winArmSU F) m m8).
      { eapply PA_fr_lib.presSU_trans; [| eapply presSU_monoG44; [exact PR78| intros q X; left; exact X]].
        eapply PA_fr_lib.presSU_trans; [| exact PR67].
        eapply PA_fr_lib.presSU_trans; [| exact PR56].
        eapply PA_fr_lib.presSU_trans; [exact PRA4| exact PRS5]. }
       
      pose proof (proj1 (Startup_kit.rw_cells_app psegsUS _ _ [_] _) FRM8) as [LO8 SV8].
      match type of SV8 with rw_cells _ _ ?A _ =>
        replace A with (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) in SV8
          by (clear - A16; cbn [cells_size csize]; unfold SU_DS_SAVES_OFF; lia) end.
       
      pose proof (lor_flag_small44 wb (zlength inb) NR) as SVR.
      rewrite (ret_pc_even S44_RET_NOTE) by (unfold S44_RET_NOTE; cbn; lia).
      apply implMD_ret.
      eapply (ss44_s6 _ (ac_sp F - SU_DS_FRAME) r (Z.lor (Z.b2z wb) (zlength inb)) m8 FR8 fc8); [lia| exact SVR|].
      intros y10.
      apply evt_done.
       
      assert (EQRC : (if (r =? 0) && negb (Z.lor (Z.b2z wb) (zlength inb) =? 0) then 1 else 0)
                     = (if (r =? 0) && (wb || negb (Z.of_nat (length inb) =? 0)) then DSL_LIBERR else DSL_OK)).
      { destruct wb; cbn [Z.b2z orb].
        - assert (NZ : (Z.lor 1 (zlength inb) =? 0) = false)
            by (apply Z.eqb_neq; intros E; apply Z.lor_eq_0_iff in E; lia).
          rewrite NZ. cbn [negb]. destruct (r =? 0); reflexivity.
        - rewrite Z.lor_0_l. unfold zlength. destruct (r =? 0), (Z.of_nat (length inb) =? 0); reflexivity. }
      rewrite EQRC.
      unfold arm_postSU. cbv beta iota.
      do 31 eexists.
      split; [reflexivity|].
      split; [exact FC8|].
      split; [destruct wb, (r =? 0), (Z.of_nat (length inb) =? 0); cbn; cbv [DSL_OK DSL_LIBERR];
              first [ reflexivity | lia ]|].
      split; [eexists; exact MC8|].
      split; [exact SV8|].
      split; [exact LO8|].
      split; [exact PR08| exact AF8].
  Qed.

  Theorem su44_core : arm_stmtSUx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 44%N.
  Proof.
    unfold arm_stmtSUx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MC] DI ROOM NB0 LSV SV LOC -> -> FRM FSZ GR XK.
     
    assert (FSZ0 : (28 <= 44)%N -> SysState.sysm_file_size (zt_sys (d_t d)) <= SysState.FILE_MAX).
    { intros H. first [ exact (FSZ H) | exact (proj1 (FSZ H)) ]. }
    clear FSZ. rename FSZ0 into FSZ.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC).
     
    cbn [dtD_step zlib_targetSP zlib_targetS zlib_targetS_e]. unfold z_stepS.
    change ((44 =? 27)%N) with false. change ((28 <=? 44)%N) with true. cbv iota.
    apply PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    rewrite (proj2 (Z.ltb_ge _ _) (FSZ ltac:(lia))).
    rewrite Z44S. unfold GzWriteArmS.op_gz_write.
    rewrite S44_ENTRY_arm.
     
    apply PA_fr_lib.implM_prefix'. apply ss44_s0. apply evt_done.
    eapply implMD_bind.
    { unfold wz.
      eapply (HGET0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC librep hp LR_FRAME LR_VM
                LR_KINDS LR_HP_NZ F d st m c K_GZ (ac_sp F - SU_DS_FRAME));
        first [ exact AOK | exact MC | (cbn; tauto) | (unfold ARM_STACK_SU, SU_DS_FRAME in *; lia)
              | (match goal with |- ?G => idtac "SU44_HG_LEFT" G end; fail 1) ]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (y1 & y11 & y12 & y13 & y14 & y15 & m2 & -> & -> & ED & MC2 & A0R & FOUND & MU2 & WM2 & PR2).
    cbn [snd] in ED, MC2. cbn [fst] in A0R, FOUND. subst d2. cbn [fst snd].
    set (pv := match w with Some (slot, _) => nthN slot (pws c) 0 | None => 0 end) in *.
    set (d2 := sd_pc d (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d)) in *.
    set (c2 := set_pc c (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d)) in *.
    assert (MF2 : mf 0 d d2).
    { apply mf_sd_pc. pose proof (vw_cur _ (di_wf _ DI)) as CUR. destruct (Z.ltb_spec (d_pc d) (d_fe d)); lia. }
    rewrite (ret_pc_even S44_RET_HGET) by (unfold S44_RET_HGET; cbn; lia).
     
    apply PA_fr_lib.implM_prefix'. apply ss44_s1. apply evt_done.
    pose proof MC2 as (LA2 & LBL2 & V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & CB2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22
                       & IB32 & ERR2 & UP2 & UR2 & SYS2 & SB2 & MEMI2 & ST2 & AUX2 & G232).
    destruct SB2 as ((io & IO2) & _).
    assert (DI2 : dinv d2).
    { apply dinv_sd_pc44; [exact DI|]. pose proof (vw_cur _ (di_wf _ DI)) as CUR.
      destruct (Z.ltb_spec (d_pc d) (d_fe d)); lia. }
    eapply implMD_bind.
    { unfold S44_SCIO.
      eapply (STAGE_IO F d2 st m2 c2 (ac_sp F - SU_DS_FRAME) io FR fc).
      all: first [ exact AOK | exact MC2 | exact DI2 | exact IO2
                 | (unfold STAGE_DEPTHP, ARM_STACK_SU, SU_DS_FRAME in *; lia)
                 | lia
                 | (unfold SU_DS_FRAME; clear - A16; Z.div_mod_to_equations; lia)
                 | (idtac "UNSOLVED-STAGEIO"; match goal with |- ?G => idtac G end; fail 1) ]. }
    cbv beta. intros inb d3 st3 ms3 PO3. unfold stageP_postSU in PO3. cbv beta iota in PO3.
    destruct PO3 as (y5 & y6 & y7 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31 & m3 & c3 & -> & -> & MC3
                     & EH3 & EA3 & K23 & MF23 & DI3 & ILEN & IBY & IOB3 & MU3 & WM3 & PR23).
    rewrite (ret_pc_even S44_RET_STAGE) by (unfold S44_RET_STAGE; cbn; lia).
     
    pose proof MC3 as (LA3 & LBL3 & V3 & REL3 & WF3 & CH3 & SCR3 & HP3 & CB3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23
                       & IB33 & ERR3 & UP3 & UR3 & SYS3 & SB3 & MEMI3 & ST3 & AUX3 & G233).
    pose proof (PA_lib.u8_pre_ofA hp F d3 st m3 c3 LA3 LBL3 AOK V3 REL3 WF3 CH3 HP3 IB13 IB23 IB33) as (WFC3 & PRE3 & PPOS3 & PTOP3).
    pose proof REL3 as (E31 & E32 & E33 & E34 & E35 & _).
    pose proof REL3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EB3 & ENB3).
    set (P3 := to_bytes (d_prog d3)) in *.
    assert (PB3 : u8ro psegsUS m3 (mv_prog c3) P3) by (rewrite E31; exact PAY3).
    assert (FOK3 : dsl_flag_spec_r2.flag_ok c3).
    { pose proof (vw_bits _ WF3) as RB. pose proof (vw_nbits _ WF3) as RNB. unfold dsl_flag_spec_r2.flag_ok. rewrite EB3, ENB3. lia. }
    destruct (stk_split _ _ _ (ac_sp F - SU_DS_FRAME) _ ST3 ltac:(unfold SU_DS_FRAME, ARM_STACK_SU in *; lia)) as [STlo3 SThi3].
    pose proof (PA_model.flag_sim hp (ac_pay F) (ac_cfg F) d3 c3 REL3 WF3) as (FV & REL4 & WF4 & DK4).
    pose proof (PA_model.flagD_mf d3 (DinvKeepD.dinv_pc d3 DI3)) as MF4. pose proof (PA_model.flagD_dinv d3 DI3) as DI4.
    eapply (PA_lib.implMD_run_bind _ PA_model.flagD); [intros st0; apply PA_model.dsl_flag_run|].
    set (wb := fst (PA_model.flagD d3)) in *. set (d4 := snd (PA_model.flagD d3)) in *.
    apply PA_fr_lib.implM_prefix'.
    apply ss44_s2.
    eapply evt_cut.
    { eapply (FLAG (ac_sp F - SU_DS_FRAME) (ac_sp F + SU_V_OFF) c3 P3 (ac_lo F) m3 FR fc);
        [exact V3| exact PB3| exact MEMI3| exact PRE3| exact FOK3| exact STlo3| unfold SU_DS_FRAME, ARM_STACK_SU in *; lia
        | unfold SU_DS_FRAME, SU_V_OFF, ARM_STACK_SU in *; lia
        | clear - E31 E32 PTOP3 ALO; unfold zlength in *; lia]. }
    cbv beta. intros ms4 (y41 & y411 & y412 & y413 & m4 & -> & MU4 & WM4 & MI4 & V4 & PB4 & STlo4).
    rewrite (ret_pc_even S44_RET_FLAG) by (unfold S44_RET_FLAG; cbn; lia).
    rewrite <- FV. unfold wz.
    set (c4 := dsl_flag_spec_r2.flag_vmc c3 P3) in *.
     
    assert (ST4 : stk psegsUS m4 (ac_lo F) (ac_sp F))
      by (eapply stk_merge; [exact STlo4| eapply stk_transport_disjoint; [exact SThi3| exact MU4| exact WM4| cbn; unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia]
          | unfold SU_DS_FRAME, ARM_STACK_SU in *; lia]).
    assert (DST4 : d_steps d4 = d_steps d3)
      by exact (af_steps _ _ (mf_arm_frame 0 d3 d4 MF4 ltac:(first [ (unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia) | (vm_compute; discriminate) ]))).
    pose proof DK4 as (KP & KC & KFE & KH & KT & KA & KB & KS & KN & KOB & KOW & KDG & KTE).
    assert (MC4 : MemInvSUc librep hp F d4 st m4 c4).
    { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d3 d4 st m3 m4 _ c3 c4 AOK MC3 MU4 WM4);
        try first [exact MI4| exact ST4| exact V4| exact REL4| exact WF4| exact KA| exact KH| exact KT| exact KB| exact KP| exact KC
                  | exact KS| exact KN| exact DST4| (subst c4; unfold dsl_flag_spec_r2.flag_vmc; vmcbn; reflexivity)].
      unfold PA_fr_lib.wbelow.
      apply Forall_cons; [cbn [fst snd]; unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia|].
      apply Forall_cons; [cbn [fst snd]; unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia|].
      apply Forall_cons; [cbn [fst snd]; unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia|].
      apply Forall_nil.
      clear - DST4; lia. }
     
    assert (ESC : Z.of_N SC_IO = 32768) by reflexivity.
    assert (SCIO_LO : SU_SC_IO + 32769 <= ac_lo F).
    { pose proof ATOP_range as (AR1 & _).
      assert (E : (SU_SC_IO + 32769 <=? ATOP_MIN) = true) by (vm_compute; reflexivity). apply Z.leb_le in E. lia. }
    assert (SV4 : rw_cells psegsUS m4 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv)).
    { pose proof (cells_size_map_C8_44 sv) as CS. rewrite LSV in CS.
      eapply (rw_cells_transport psegsUS); [| exact MU4| exact WM4
        | rewrite CS; cbn [disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF, ARM_STACK_SU in *; lia].
      eapply (rw_cells_transport psegsUS); [| exact MU3| exact WM3
        | rewrite CS; cbn [disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF, ARM_STACK_SU in *; lia].
      eapply (rw_cells_transport psegsUS); [exact SV| exact MU2| exact WM2
        | rewrite CS; cbn [disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF, ARM_STACK_SU in *; lia]. }
    assert (LOC4 : rw_cells psegsUS m4 (ac_sp F - SU_DS_FRAME) [CB 248 loc]).
    { eapply (rw_cells_transport psegsUS); [| exact MU4| exact WM4
        | cbn [cells_size csize disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia].
      eapply (rw_cells_transport psegsUS); [| exact MU3| exact WM3
        | cbn [cells_size csize disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia].
      eapply (rw_cells_transport psegsUS); [exact LOC| exact MU2| exact WM2
        | cbn [cells_size csize disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia]. }
    assert (PRA34 : presSU F (winArmSU F) m3 m4).
    { eapply (PA_minv.presSU_arm F st LA3 LBL3 m3 m4 _ []); [exact HP3| exact AOK| exact MU4| exact WM4| | intros iv []].
      apply PA_minv.wpres_cons_V; [unfold SU_V_OFF in *; lia| unfold SU_V_OFF in *; lia|].
      apply PA_minv.wpres_cons_V; [unfold SU_V_OFF in *; lia| unfold SU_V_OFF in *; lia|].
      apply PA_minv.wpres_cons_stk; [unfold SU_DS_FRAME, ARM_STACK_SU in *; lia| unfold SU_DS_FRAME, SU_DS_SAVES_OFF, ARM_STACK_SU in *; lia|].
      apply PA_minv.wpres_nil. }
    assert (PRA4 : presSU F (winArmSU F) m m4).
    { eapply PA_fr_lib.presSU_trans; [eapply presSU_monoG44; [exact PR2| intros q X; left; exact X]|].
      eapply PA_fr_lib.presSU_trans; [eapply presSU_monoG44; [exact PR23| intros q X; left; exact X]|].
      exact PRA34. }
    assert (MFA : arm_frame d d4).
    { assert (M3 : mf (0 + 0) d d3) by (apply (mf_trans 0 0 d d2 d3); [exact MF2| exact MF23| lia| lia]).
      assert (M4 : mf (0 + 0 + 0) d d4) by (apply (mf_trans (0 + 0) 0 d d3 d4); [exact M3| exact MF4| lia| lia]).
      apply (mf_arm_frame (0 + 0 + 0) d d4 M4). unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia. }
    assert (NR : 0 <= zlength inb <= 32768) by (rewrite ESC in ILEN; unfold zlength in *; lia).
     
    eapply (ss44_s3 _ (ac_sp F - SU_DS_FRAME) pv (Z.b2z wb) (zlength inb) m4 FR fc);
      [exact A0R| destruct wb; cbn; lia| exact NR| |].
    -  
      intros PZ. apply evt_done.
      destruct w as [[slot e]|].
      + exfalso. destruct FOUND as (_ & _ & _ & _ & _ & P0). unfold pv in PZ. lia.
      + cbn [GzWriteArmS.gzw_of]. cbv iota. apply implMD_ret. apply evt_done.
        unfold arm_postSU.
        do 31 eexists. split; [reflexivity|].
        split; [exact FRM|]. split; [unfold DSL_SKIP; lia|].
        split; [exists c4; exact MC4|].
        split; [exact SV4|]. split; [exact LOC4|]. split; [exact PRA4| exact MFA].
    -  
      intros PNZ.
      destruct w as [[slot e]|]; [| exfalso; apply PNZ; reflexivity].
      assert (PVE : pv = nthN slot (pws c) 0) by reflexivity.
      destruct FOUND as (SL & EE & HK & HPN & HPA & P0). rewrite <- PVE in HPA, P0.
       
      pose proof K23 as (_ & _ & _ & KH3 & _).
      assert (DH4 : d_h d4 = d_h d) by (rewrite KH, KH3; unfold d2; apply sd_pc_h44).
      assert (EH4 : mv_h c4 = mv_h c3) by (subst c4; unfold dsl_flag_spec_r2.flag_vmc; vmcbn; reflexivity).
      assert (PWS4 : pws c4 = pws c) by (unfold pws; rewrite EH4, EH3; reflexivity).
       
      destruct (proj1 (MemInvSUc_NL librep hp F d4 st m4 c4) MC4) as (LA4 & LBL4 & MNL4 & LR4).
      pose proof MNL4 as (V4n & REL4n & WF4n & CH4 & SCR4 & HP4 & BRK4 & AEF4 & SO4 & PAY4 & CFG4 & B14 & B24 & B34 & ERR4
                          & SOP4 & PRE4 & SYS4 & SB4 & MEMI4 & ST4n & AUX4 & GZB4).
      destruct (LR_KINDS m4 d4 (pws c4) LA4 LBL4 LR4) as (KE & KG4 & _).
      assert (EIN : In e (d_h d4)).
      { rewrite DH4, EE. rewrite nthN_nth. apply nth_In. pose proof (vw_h_len _ WF4n) as HL. rewrite DH4 in HL. lia. }
      pose proof (KE e EIN) as (_ & _ & _ & _ & _ & _ & KGZ & _).
      destruct (proj1 KGZ HK) as (g & HPG).
      assert (HPG4 : h_p (nthN slot (d_h d4) h_empty) = Some (ZO_gz g)) by (rewrite DH4, <- EE; exact HPG).
      pose proof (KG4 slot g SL HPG4) as HINV4. rewrite PWS4, <- PVE in HINV4.
       
      cbn [GzWriteArmS.gzw_of]. rewrite HPG. cbv iota.
      apply evt_done.
      exact (su44_tail F d st ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m AOK c MC DI ROOM NB0 LSV SV LOC FRM GR XK FSZ A16 ALO ARS ATR AB47 INB PKC slot e y1 y11 y12 y13 y14 y15 m2 MC2 A0R SL EE HK HPN HPA P0 MU2 WM2 PR2 MF2 LA2 LBL2 V2 REL2 WF2 CH2 SCR2 HP2 CB2 LR2 SO2 PAY2 CFG2 IB12 IB22 IB32 ERR2 UP2 UR2 SYS2 io IO2 MEMI2 ST2 AUX2 DI2 inb d3 y5 y6 y7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 m3 c3 MC3 EH3 EA3 K23 MF23 DI3 ILEN IBY IOB3 MU3 WM3 PR23 LA3 LBL3 V3 REL3 WF3 CH3 SCR3 HP3 CB3 LR3 SO3 PAY3 CFG3 IB13 IB23 IB33 ERR3 UP3 UR3 SYS3 SB3 MEMI3 ST3 AUX3 WFC3 PRE3 PPOS3 PTOP3 E31 E32 E33 E34 E35 EB3 ENB3 PB3 FOK3 STlo3 SThi3 FV REL4 WF4 DK4 MF4 DI4 y41 y411 y412 y413 m4 MU4 WM4 MI4 V4 PB4 STlo4 ST4 DST4 KP KC KFE KH KT KA KB KS KN KOB KOW KDG KTE MC4 ESC SCIO_LO SV4 LOC4 PRA34 PRA4 MFA NR PNZ PVE KH3 DH4 EH4 PWS4 LA4 LBL4 MNL4 LR4 V4n REL4n WF4n CH4 SCR4 HP4 BRK4 SO4 PAY4 CFG4 B14 B24 B34 ERR4 SOP4 PRE4 SYS4 SB4 MEMI4 ST4n AUX4 KE KG4 EIN KGZ g HPG HPG4 HINV4).
  Qed.

  Theorem SU_A44_proof : SU_A44.SU_A44_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof.
    unfold SU_A44.SU_A44_stmt. eapply arm_stmtSUxB_of0; [exact su44_core | exact BK44S | exact BKK44S].
  Qed.
End SU44.
