(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS SysState SysStateBody.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP TrampSysStmt TrampSysStmtS SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require F_tramp_sysm_file_get F_tramp_sysm_get.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep VmCells DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudLift BlkLift ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_printf_iface Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_fr_lib PA_model minvc_sysS minvc_sysF P_aflag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import GzqArmLibP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require note_siteGS report_siteGPS hget0_siteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require kill_stmtS hput_siteS keep_capS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ExitKitP GzLocaleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_A30_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A30.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmBudS LawTsysS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
 
 
 
Lemma u8_model : forall (d : DS) c, mv_pc c = d_pc d -> mv_frame_end c = d_fe d ->
  Forall (fun b => 0 <= b < 256) (d_prog d) -> 0 <= d_pc d ->
  P_aflag.u8_val c (to_bytes (d_prog d)) = (if d_fe d <=? d_pc d then 0 else znth (d_prog d) (d_pc d)).
Proof.
  intros d c E1 E2 BY P0. unfold P_aflag.u8_val. rewrite E1, E2.
  destruct (Z.ltb_spec (d_pc d) (d_fe d)) as [LT|GE].
  - rewrite (proj2 (Z.leb_gt (d_fe d) (d_pc d)) LT). apply PA_fr_lib.zbyte_at_to_bytes; assumption.
  - rewrite (proj2 (Z.leb_le (d_fe d) (d_pc d)) GE). reflexivity.
Qed.
Lemma u8_pc_model : forall (d : DS) c, mv_pc c = d_pc d -> mv_frame_end c = d_fe d ->
  P_aflag.u8_pc c = (if d_fe d <=? d_pc d then d_pc d else d_pc d + 1).
Proof.
  intros d c E1 E2. unfold P_aflag.u8_pc. rewrite E1, E2.
  destruct (Z.ltb_spec (d_pc d) (d_fe d)) as [LT|GE];
    [rewrite (proj2 (Z.leb_gt (d_fe d) (d_pc d)) LT)| rewrite (proj2 (Z.leb_le (d_fe d) (d_pc d)) GE)]; reflexivity.
Qed.
Lemma sd_pc_same30 : forall (d : DS), sd_pc d (d_pc d) = d.
Proof. intros d. destruct d. reflexivity. Qed.
Lemma vm_rel_sd_pc30 : forall hp PAY CFG (d : DS) c x, vm_rel hp PAY CFG d c -> vm_rel hp PAY CFG (sd_pc d x) (set_pc c x).
Proof. intros hp PAY CFG d c x R. destruct d. unfold vm_rel in *. cbn in *. tauto. Qed.
Lemma vm_wf_sd_pc30 : forall (d : DS) x, vm_wf d -> d_op_off d <= x <= d_fe d -> vm_wf (sd_pc d x).
Proof. intros d x W R. destruct d. destruct W. constructor; cbn in *; try assumption; lia. Qed.
Lemma dinv_sd_pc30 : forall (d : DS) x, dinv d -> d_op_off d <= x <= d_fe d -> dinv (sd_pc d x).
Proof.
  intros d x DI R. pose proof (vm_wf_sd_pc30 d x (di_wf d DI) R) as W'.
  destruct d. destruct DI. constructor; cbn in *; assumption.
Qed.

 
Lemma presS_of_munch_out30 : forall F (Wn : Z -> Prop) W (m m' : word -> option byte), munch W m m' -> wmono psegsS m m' ->
  (forall a, 0 <= a < 2^64 -> pclientS F Wn a -> outside W a) -> presS F Wn m m'.
Proof.
  intros F Wn W m m' MU WM H a Ha HC. split; [| intros X; apply WM; exact X].
  apply MU. rewrite wa_unsigned by lia. exact (H a Ha HC).
Qed.

Lemma zt_same30 : forall t : DslZlibS.zt,
  DslZlibS.zt_set_errno (DslZlibS.zt_set_sys t (DslZlibS.zt_sys t)) (DslZlibS.zt_errno t) = t.
Proof. intros t. destruct t. reflexivity. Qed.

 
Definition GW30 (SP : Z) : list (Z * Z) :=
  [(SP, SP); (TrampSysStmt.PLAN_TAB AddrPS.d_fabsent, TrampSysStmt.SYS_END AddrPS.d_fabsent)].
Lemma gcall30 : forall (f : Z) (val : SysState.sysS -> Z),
  TrampSysStmt.sysm_getter_stmt psegsS AddrPS.d_fabsent f val ->
  forall (Q : machine_state -> Prop) (s : SysState.sysS) (lo SP : Z) (m0 m : word -> option byte)
    (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  0 <= SP < 2^64 -> lo <= SP ->
  (TrampSysStmt.SYS_END AddrPS.d_fabsent <= SP \/ SP <= TrampSysStmt.PLAN_TAB AddrPS.d_fabsent) -> 164 <= bv_unsigned tp ->
  TrampSysStmtS.sys_cells m s -> stk psegsS m lo SP -> mem_inv psegsS m -> munch (GW30 SP) m0 m -> wmono psegsS m0 m ->
  (forall (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : word -> option byte),
     TrampSysStmtS.sys_cells m' s -> stk psegsS m' lo SP -> mem_inv psegsS m' -> munch (GW30 SP) m0 m' -> wmono psegsS m0 m' ->
     evt psegsS Q (MS (mkR ra (Z_to_bv 64 SP) gp tp y5 y6 y7 s0 s1 (Z_to_bv 64 (val s)) y11 y12 y13 y14 y15 y16 y17
                      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 y28 y29 y30 y31) F (ret_pc ra) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                   t3 t4 t5 t6) F (Z_to_bv 64 f) fc None m (seg_rom psegsS)).
Proof.
  intros f val G Q s lo SP m0 m ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc SPR LOS SEP TP SC ST MI MU0 WM0 K.
  assert (SPU : bv_unsigned (Z_to_bv 64 SP) = SP) by (apply unsigned_lit; lia).
  eapply evt_cut.
  { apply (G ra (Z_to_bv 64 SP) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc m s lo).
    unfold TrampSysStmt.sys_pre. rewrite SPU.
    refine (conj SC (conj ST (conj _ (conj MI (conj _ TP))))); lia. }
  cbv beta. intros ms' (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & m' & -> & MU & WM
                        & MI' & ST' & SC').
  rewrite SPU in MU, ST'. cbn [app] in MU. replace (SP - 0) with SP in MU by lia.
  apply K; try assumption.
  - exact (munch_trans _ _ _ _ MU0 MU).
  - exact (wmono_trans psegsS _ _ _ WM0 WM).
Qed.

 
 
 
Definition FMT_fgetS : list Z := str "file_get present=%d size=%lu" ++ [10; 0].
Definition fget_lineS (p z : Z) : list Z := s"file_get present=" ++ sdecZ p ++ s" size=" ++ udecZ z ++ [10].
Lemma line_fgetS : forall p z, -2^31 <= p < 2^31 -> 0 <= z < 2^64 ->
  renders FMT_fgetS [PA_i p; PA_lu z] (fget_lineS p z).
Proof. intros p z R1 R2. unfold FMT_fgetS, fget_lineS. pp_line; try reflexivity. Qed.
Lemma fget_lineS_len : forall p z, 1 <= zlength (fget_lineS p z) <= 239.
Proof.
  intros p z. pose proof (PA_model.sdecZ_length p) as L1. pose proof (PA_model.udecZ_length z) as L2.
  unfold fget_lineS, zlength. cbv delta [DslBytes.byte] in *.
  generalize dependent (sdecZ p). generalize dependent (udecZ z). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma fget_lineS_bytes : forall p z, Forall (fun ch => 0 <= ch < 256) (fget_lineS p z).
Proof.
  intros. unfold fget_lineS.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil
               | apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.
Lemma arg_i_ok30 : forall i, -2^31 <= i < 2^31 -> Pf_iface.arg_static (Z_to_bv 64 i) (PA_i i).
Proof.
  intros i R. cbn [Pf_iface.arg_static]. split; [exact R|].
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2 ^ 64). apply mod64_mod32G.
Qed.
Lemma arg_lu_ok30 : forall u, 0 <= u < 2^64 -> Pf_iface.arg_static (Z_to_bv 64 u) (PA_lu u).
Proof. intros u R. cbn [Pf_iface.arg_static]. split; [exact R|]. apply unsigned_lit. lia. Qed.
Lemma present_range30 : forall s, 0 <= SysState.sysm_file_present s <= 1.
Proof. intros s. unfold SysState.sysm_file_present. destruct (SysState.s_absent s); lia. Qed.

 
Lemma fget_facts30 : forall s rg bs, SysState.sys_wf s -> SysState.sysm_file_get s 16384 false = (rg, bs) ->
  rg = SysState.zmin (SysState.sysm_file_size s) 16384 /\ zlength bs = rg /\ Forall (fun b => 0 <= b < 256) bs.
Proof.
  intros s rg bs W FG. destruct W as (LB & BB & _ & _ & _ & _ & _ & _ & SZ & _).
  unfold SysState.sysm_file_get in FG. unfold SysState.sysm_file_size, SysState.zmin.
  revert FG. destruct (SysState.s_absent s); intros FG.
  - cbn in FG. injection FG as <- <-. split; [reflexivity| split; [reflexivity| constructor]].
  - set (z := SysState.s_size s) in *. cbv beta iota zeta in FG.
    assert (RN : (if z >? 16384 then 16384 else z) = (if z <? 16384 then z else 16384))
      by (destruct (Z.gtb_spec z 16384), (Z.ltb_spec z 16384); lia).
    rewrite RN in FG.
    set (n := if z <? 16384 then z else 16384) in *.
    assert (NR : 0 <= n <= 16384) by (unfold n; destruct (Z.ltb_spec z 16384); lia).
    injection FG as <- <-. split; [reflexivity|]. clearbody n.
    destruct (Z.eqb_spec n 0) as [N0|N0]; [rewrite N0; split; [reflexivity| constructor]|].
    unfold SysState.file_copy_out, SysState.zmin, SysState.slice. cbv zeta.
    rewrite (proj2 (Z.ltb_lt 0 SysState.FILE_MAX)) by (unfold SysState.FILE_MAX; lia).
    rewrite Z.sub_0_r.
    rewrite (proj2 (Z.ltb_ge SysState.FILE_MAX n)) by (unfold SysState.FILE_MAX; lia).
    cbv beta iota. rewrite Z.sub_diag. cbn [Z.to_nat repeat skipn]. rewrite app_nil_r.
    split.
    + unfold zlength. rewrite length_firstn, LB. unfold SysState.FILE_MAX. lia.
    + rewrite <- (firstn_skipn (Z.to_nat n) (SysState.s_bytes s)) in BB. apply Forall_app in BB. exact (proj1 BB).
Qed.

Section Arm30S.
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
  #[local] Abbreviation KD := (ZArmsD.zkillD_def raw_malloc raw_free).
  #[local] Abbreviation KI := (ZArmsD.zkillD_inf raw_malloc raw_free).
  #[local] Abbreviation KG := (ZArmsD.zkillD_gz raw_malloc raw_free).

   
  Hypothesis LR_FRAME : LR_FRAME_lawS librep.
  Hypothesis LR_VM : LR_VM_lawS librep.
  Hypothesis LR_KINDS : LR_KINDS_lawS gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawS hp.
  Hypothesis TW : F_printf_iface.towrite_stmt.
  Hypothesis note_siteGS : note_siteGS.note_siteGS_stmt.
  Hypothesis Z30S : zstepS 30%N = SysArmsS.op_file_get raw_malloc raw_free ps_so set_so_ps.
  Hypothesis BK30S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 30%N.
  Hypothesis BKK30S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 30%N.
  Hypothesis LR_TSYS : LawTsysS.LR_TSYS_lawS librep.
  Hypothesis LR_ZTINV : LR_ZTINV_lawS librep.
  Hypothesis report_siteGPS : report_siteGPS.report_siteGPS_stmt.
  Hypothesis keep_capS : keep_capS.keep_capS_stmt gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis KILLS : kill_stmtS.KILL_S_stmt KD KI KG librep hp.
  Hypothesis HPUT : hput_siteS.hput_siteS_stmt KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis KFILE : forall (kind : Z) (bs : list Z) (pv : Z), (kind = K_RAW \/ kind = K_ZBUF) -> 0 < pv < 2^64 ->
    hput_siteS.pend_lawsS KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp (keep_capS.keep_viewS librep bs pv)
      kind (DslZlibS.obj_of_kind kind bs) pv (Z.of_N (lengthN bs)).

  Theorem fget_S_core : arm_stmtSx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 30%N.
  Proof.
    unfold arm_stmtSx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MC] DI ROOM NB0 LSV SV LOC -> -> FRM FSZ GROOM XK.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    unfold ARM_STACK_S, S_TR_FRAME, S_DS_FRAME in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in RM2, RM3.
    cbn [dtD_step zlib_targetSP zlib_targetS zlib_targetS_e]. unfold z_stepS.
    change ((30 =? 27)%N) with false. change ((28 <=? 30)%N) with true. cbv iota.
    apply PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    first [ rewrite (proj2 (Z.ltb_ge _ _) (proj1 (FSZ ltac:(lia)))) | rewrite (proj2 (Z.ltb_ge _ _) (FSZ ltac:(lia))) ].
    rewrite Z30S. unfold SysArmsS.op_file_get.
    rewrite <- S_G_ENTRY_arm. unfold wz in *.
    assert (ND : (S_VNOTE_DEPTH <=? 65536) = true) by (vm_compute; reflexivity). apply Z.leb_le in ND.
    assert (SPD16 : (ac_sp F - 336) mod 16 = 0) by (rewrite Zminus_mod, A16; reflexivity).
    assert (PC0 : d_pc d <= d_fe d) by exact RM1.
    destruct (proj1 (MemInvSc_NL librep hp F d st m c) MC) as (LA & LBL & NL & LR).
    pose proof NL as (V & REL & WF & CH & SCR & HP & CB & AEF & SO & PAY & CFG & IB1 & IB2 & IB3
                      & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & GZ).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20
                       & E21 & E22 & E23 & E24 & E25 & E26 & HSR & E27 & E28).
    pose proof WF as WF0. destruct WF0 as [WP _ WPL _ WCUR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ WHL _ _ _ _ _].
     
    set (b0 := if d_fe d <=? d_pc d then 0 else znth (d_prog d) (d_pc d)).
    set (pc1 := if d_fe d <=? d_pc d then d_pc d else d_pc d + 1).
    set (d1 := sd_pc d pc1).
    assert (B0R : 0 <= b0 < 256).
    { unfold b0. destruct (d_fe d <=? d_pc d); [lia|]. unfold znth. destruct (Z.ltb_spec (d_pc d) 0); [lia|].
      destruct (nth_error (d_prog d) (Z.to_nat (d_pc d))) eqn:EN.
      - rewrite (nth_error_nth _ _ _ EN). exact (proj1 (Forall_forall _ _) WP _ (nth_error_In _ _ EN)).
      - rewrite nth_overflow by (apply nth_error_None; exact EN). lia. }
    match goal with |- implM _ _ _ _ ?MS0 => set (ms0 := MS0) end.
    unfold dsl_choice.
    eapply implMD_bind with (Q1 := fun r s' ms' => r = ((Z.to_N b0 mod 2)%N, d1) /\ s' = st /\ ms' = ms0).
    { eapply implMD_bind with (Q1 := fun r s' ms' => r = (b0, d1) /\ s' = st /\ ms' = ms0).
      - unfold dsl_u8. apply implMD_pure. apply evt_done. split; [| split; reflexivity].
        unfold b0, d1, pc1. destruct (d_fe d <=? d_pc d); [rewrite sd_pc_same30|]; reflexivity.
      - intros aa d' s' ms' (EA & -> & ->). injection EA as -> ->.
        apply implMD_ret. apply evt_done. split; [reflexivity| split; reflexivity]. }
    intros aa d' s' ms' (EA & -> & ->). injection EA as -> ->. subst ms0.
    set (kind := if (Z.to_N b0 mod 2 =? 0)%N then K_RAW else K_ZBUF).
     
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as BR.
    unfold rblock_range in BR.
    assert (WFC : vmc_wf c).
    { eapply (PA_fr_lib.vm_rel_wf hp (ac_pay F) (ac_cfg F) d c REL WF); unfold zlength in *; try lia.
      - pose proof (PA_fr_lib.arena_head_range st _ m _ _ _ CH HP
                      ltac:(intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb)) as HR. lia.
      - exact (proj1 (PA_fr_lib.VAT_lengths _ _ _ V)). }
    assert (U8P : P_aflag.u8_pre (ac_sp F + S_V_OFF) c (to_bytes (d_prog d))).
    { unfold P_aflag.u8_pre. split; [exact WFC|].
      split; [unfold S_V_OFF; clear - A16; Z.div_mod_to_equations; lia|].
      split; [unfold S_V_OFF; lia|]. split; [unfold VSIZE, S_V_OFF; lia|].
      split; [rewrite PA_fr_lib.to_bytes_length, E2; reflexivity|].
      split; [rewrite E3, E5; lia|]. split; [rewrite E5, E2; unfold zlength in *; lia|].
      split; [rewrite E1; unfold zlength in *; lia|].
      left. unfold S_V_OFF in *. rewrite ?E1, ?E2. unfold zlength in *. lia. }
    apply PA_fr_lib.implM_prefix'.
    eapply (s30_choice _ (ac_sp F + S_V_OFF) c (to_bytes (d_prog d)) m FR fc);
      [exact V| (unfold u8ro; rewrite E1; exact PAY)| exact MEMI| exact U8P|].
    intros m1 z10 z11 z12 V1 MI1 MU1 WM1.
    assert (UV : P_aflag.u8_val c (to_bytes (d_prog d)) = b0) by (apply u8_model; [exact E3| exact E5| exact WP| lia]).
    assert (UPC : P_aflag.u8_pc c = pc1) by (apply u8_pc_model; [exact E3| exact E5]).
    rewrite UV in *. rewrite UPC in V1.
    assert (KIND : Z_to_bv 64 (b0 mod 2 + 1) = Z_to_bv 64 kind).
    { f_equal. unfold kind, K_RAW, K_ZBUF.
      assert (EM : (Z.to_N b0 mod 2)%N = Z.to_N (b0 mod 2)) by (rewrite Z2N.inj_mod by lia; reflexivity).
      rewrite EM. pose proof (Z.mod_pos_bound b0 2 ltac:(lia)) as MB.
      destruct (Z.eq_dec (b0 mod 2) 0) as [Z0|Z1]; [rewrite Z0; reflexivity|].
      replace (b0 mod 2) with 1 by lia. reflexivity. }
    rewrite KIND.
    assert (PCB : d_op_off d <= pc1 <= d_fe d) by (unfold pc1; destruct (Z.leb_spec (d_fe d) (d_pc d)); lia).
    assert (STV : stk psegsS m1 (ac_lo F) (ac_sp F)).
    { eapply (stk_transport_disjoint psegsS); [exact ST| exact MU1| exact WM1| cbn; unfold S_V_OFF; split; [lia| exact I]]. }
    assert (MC1 : MemInvSc librep hp F d1 st m1 (set_pc c pc1)).
    { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d d1 st m m1 [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24)] c
                (set_pc c pc1));
        first [ exact AOK| exact MC| exact MU1| exact WM1| exact MI1| exact STV| exact V1
              | (apply vm_rel_sd_pc30; exact REL) | (apply vm_wf_sd_pc30; [exact WF| exact PCB])
              | reflexivity | (unfold d1; destruct d; reflexivity) | apply Z.le_refl
              | (unfold PA_fr_lib.wbelow; repeat constructor; cbn; unfold S_V_OFF; lia) ]. }
    assert (DI1 : dinv d1) by (apply dinv_sd_pc30; [exact DI| exact PCB]).
    assert (MF1 : mf 0 d d1) by (apply mf_sd_pcG; unfold pc1; destruct (Z.leb_spec (d_fe d) (d_pc d)); lia).
     
    apply evt_done.
    apply PA_fr_lib.implMD_pure_bind. cbn [fst snd]. cbv beta.
    assert (DT1 : d_t d1 = d_t d) by (unfold d1; destruct d; reflexivity).
    rewrite DT1.
    set (sy := DslZlibS.zt_sys (d_t d)).
    change (Z.of_N FILE_GET_MAX) with 16384.
    destruct (SysState.sysm_file_get sy 16384 false) as [rg bs] eqn:FG.
     
    destruct (proj1 (MemInvSc_NL librep hp F d1 st m1 (set_pc c pc1)) MC1) as (LA1 & LBL1 & NL1 & LR1).
    pose proof NL1 as (V1' & REL1 & WF1 & CH1 & SCR1 & HP1 & CB1 & AEF1 & SO1 & PAY1 & CFG1 & IB11 & IB21 & IB31
                       & ERR1 & UP1 & UR1 & SYS1 & SB1 & MEMI1 & ST1 & AUX1 & GZ1).
    rewrite DT1 in ERR1, SYS1. fold sy in SYS1.
    pose proof SYS1 as SYSW. unfold TrampSysStmtS.sys_cells, TrampSysStmt.sys_cells in SYSW.
    destruct SYSW as (_ & _ & _ & _ & _ & WFS).
    assert (SZR : 0 <= SysState.sysm_file_size sy < 2^64).
    { unfold SysState.sysm_file_size. destruct WFS as (_ & _ & _ & _ & _ & _ & _ & _ & SZ & _).
      destruct (SysState.s_absent sy); lia. }
    set (L := SysState.zmin (SysState.sysm_file_size sy) 16384).
    assert (LR16 : 0 <= L <= 16384) by (unfold L, SysState.zmin; destruct (Z.ltb_spec (SysState.sysm_file_size sy) 16384); lia).
    destruct SB1 as (SBio & (fb & SF1) & SBas).
    assert (NLE : (Z.to_nat L <= 65536)%nat).
    { apply Nat2Z.inj_le. rewrite Z2Nat.id by lia. change (Z.of_nat 65536) with 65536. lia. }
    assert (SPL : (Z.to_nat L + (65536 - Z.to_nat L) + 0 = 65536)%nat).
    { rewrite Nat.add_0_r, Nat.add_comm. apply Nat.sub_add. exact NLE. }
    pose proof (rw_cells_split_CB psegsS m1 S_SC_FILE [] 65536 fb [] [Z.to_nat L; (65536 - Z.to_nat L)%nat]
                  SF1 ltac:(cbn [sum_nat]; rewrite Nat.add_0_r, Nat.add_comm; apply Nat.sub_add; exact NLE)) as SFS.
    cbn [mk_CB_cells app] in SFS.
    lazymatch type of SFS with rw_cells _ _ _ (Cells.CB _ ?b0' :: Cells.CB _ ?b1' :: _) =>
      set (jL := b0') in SFS; set (jR := b1') in SFS end.
    pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) SFS) as [SFL SFR]. cbn [cells_size csize Nat.add] in SFR. clear SFS.
    rewrite Nat.add_0_r in SFR.
     
    apply PA_fr_lib.implM_prefix'.
    apply s30_s0.
    assert (SPDR : bv_unsigned (Z_to_bv 64 (ac_sp F - 336)) = ac_sp F - 336) by (apply unsigned_lit; lia).
    assert (TPR : bv_unsigned (Z_to_bv 64 RATP) = RATP) by (apply unsigned_lit; unfold RATP; lia).
    assert (SFU : bv_unsigned (Z_to_bv 64 AddrPS.d_sc_file) = S_SC_FILE) by (apply unsigned_lit; unfold S_SC_FILE; lia).
    destruct (stk_split psegsS m1 (ac_lo F) (ac_sp F - 336) (ac_sp F) ST1 ltac:(lia)) as [STL1 STH1].
    assert (BA : TrampSysStmt.buf_apart AddrPS.d_fabsent 48 S_SC_FILE L (Z_to_bv 64 (ac_sp F - 336)) (Z_to_bv 64 RATP)).
    { assert (SR1 : S_SC_FILE + 16384 <= TrampSysStmt.PLAN_TAB AddrPS.d_fabsent) by (unfold S_SC_FILE, TrampSysStmt.PLAN_TAB; lia).
      assert (SR3 : S_SC_FILE + 16384 <= RERRNO) by (unfold S_SC_FILE, RERRNO; lia).
      assert (SR2 : S_SC_FILE + 16384 <= ac_sp F - 336 - 48) by (unfold S_SC_FILE; lia).
      assert (EA : errno_addr (Z_to_bv 64 RATP) = RERRNO).
      { first [unfold errno_addr| idtac]. rewrite (unsigned_lit RATP) by (unfold RATP; lia). unfold RATP, RERRNO.
        reflexivity. }
      assert (P1 : S_SC_FILE + L <= TrampSysStmt.PLAN_TAB AddrPS.d_fabsent) by lia.
      assert (P2 : S_SC_FILE + L <= bv_unsigned (Z_to_bv 64 (ac_sp F - 336)) - 48) by (rewrite SPDR; lia).
      assert (P3 : S_SC_FILE + L <= errno_addr (Z_to_bv 64 RATP)) by (rewrite EA; lia).
      exact (or_intror (conj (or_introl P1) (conj (or_introl P2) (or_introl P3)))). }
    eapply evt_cut.
    { pose proof F_tramp_sysm_file_get.tramp_sysm_file_get_spec as G.
      unfold TrampSysStmt.tramp_sysm_file_get_stmt in G.
      specialize (G (Z_to_bv 64 S_G_RET_FGET) (Z_to_bv 64 (ac_sp F - 336)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)
                    t0 t1 t2 (Z_to_bv 64 (ac_sp F + S_V_OFF)) (Z_to_bv 64 kind) (Z_to_bv 64 AddrPS.d_sc_file)
                    (Z_to_bv 64 16384) z12 a3 a4 a5 a6 a7 (Z_to_bv 64 AddrPS.d_sc_file) s3 s4 s5 s6 s7 s8 s9 s10 s11
                    t3 t4 t5 t6 FR fc m1 sy 16384 (ac_lo F) jL).
      cbv zeta in G. rewrite SFU in G. change (S_SC_FILE =? 0) with false in G. rewrite FG in G.
      apply G.
      - unfold TrampSysStmt.sys_pre. rewrite SPDR, TPR.
        refine (conj SYS1 (conj STL1 (conj _ (conj MEMI1 (conj _ _))))).
        + lia.
        + unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END. lia.
        + unfold RATP. lia.
      - reflexivity.
      - lia.
      - intros _. split; [exact SFL| exact BA]. }
    cbv beta. intros ms2 (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & m2
                          & -> & MU2 & WM2 & MI2 & STK2 & SYS2 & BF2).
    rewrite (ret_pc_even S_G_RET_FGET) by (unfold S_G_RET_FGET; cbn; lia).
    rewrite SPDR in MU2, STK2. try rewrite SFU in MU2. try rewrite SFU in BF2.
    specialize (BF2 ltac:(unfold S_SC_FILE; lia)).
    try fold L in MU2. try fold L in BF2.
     
    assert (SEP : TrampSysStmt.SYS_END AddrPS.d_fabsent <= ac_sp F - 336 \/ ac_sp F - 336 <= TrampSysStmt.PLAN_TAB AddrPS.d_fabsent)
      by (unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia).
    assert (TPG : 164 <= bv_unsigned (Z_to_bv 64 RATP)) by (rewrite TPR; unfold RATP; lia).
    pose proof (munch_refl (GW30 (ac_sp F - 336)) m2) as MU20. pose proof (wmono_refl psegsS m2) as WM20.
    apply s30_s1.
    eapply (gcall30 _ _ F_tramp_sysm_get.tramp_sysm_file_present_spec _ sy (ac_lo F) (ac_sp F - 336) m2 m2);
      [lia| lia| exact SEP| exact TPG| exact SYS2| exact STK2| exact MI2| exact MU20| exact WM20|].
    intros ? ? ? ? ? ? ? ? ? ? ? ? ? ? m3 SC3 ST3 MI3 MU3 WM3.
    rewrite (ret_pc_even S_G_RET_PRES) by (unfold S_G_RET_PRES; cbn; lia). apply s30_s2.
    eapply (gcall30 _ _ F_tramp_sysm_get.tramp_sysm_file_size_spec _ sy (ac_lo F) (ac_sp F - 336) m2 m3);
      [lia| lia| exact SEP| exact TPG| exact SC3| exact ST3| exact MI3| exact MU3| exact WM3|].
    clear SC3 ST3 MI3 MU3 WM3. intros ? ? ? ? ? ? ? ? ? ? ? ? ? ? m4 SC4 ST4 MI4 MU4 WM4.
    rewrite (ret_pc_even S_G_RET_SIZE) by (unfold S_G_RET_SIZE; cbn; lia).
     
    pose proof (wmono_trans psegsS _ _ _ WM2 WM4) as WM14.
    assert (MUc : munch ([(ac_sp F - 336 - 48, ac_sp F - 336)] ++ minvc_sysF.sys_winF) m1 m4).
    { unfold minvc_sysF.sys_winF, minvc_sysS.sys_winS, GW30 in *. cbn [app] in *.
      refine (munch_trans _ _ _ _ (munch_weaken _ _ _ _ _ MU2) (munch_weaken _ _ _ _ _ MU4)).
      - intros x Hx. cbn [outside app] in Hx |- *. destruct Hx as (X1 & X2 & X3 & X4 & _).
        split; [exact X1| split; [exact X2| split; [clear - X3 X4 LR16; lia| exact I]]].
      - intros x Hx. cbn [outside app] in Hx |- *. destruct Hx as (X1 & X2 & X3 & X4 & _).
        split; [lia| split; [exact X2| exact I]]. }
    assert (OUTH : forall a, a < ATOP -> (a < AddrPS.img_lo \/ AddrPS.img_hi <= a) ->
              outside ([(ac_sp F - 336 - 48, ac_sp F - 336)] ++ minvc_sysF.sys_winF) a).
    { intros a H1 H2. clear - H1 H2 AL ALO ARS. unfold minvc_sysF.sys_winF, minvc_sysS.sys_winS. cbn [outside app].
      unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, S_SC_FILE.
      split; [lia| split; [lia| split; [lia| split; [lia| exact I]]]]. }
    assert (DJ4 : forall A n, A + n <= ac_sp F - 336 - 48 \/ ac_sp F - 336 <= A ->
                   A + n <= TrampSysStmt.PLAN_TAB AddrPS.d_fabsent \/ TrampSysStmt.SYS_END AddrPS.d_fabsent <= A ->
                   A + n <= RERRNO \/ RERRNO + 4 <= A -> A + n <= S_SC_FILE \/ S_SC_FILE + 65536 <= A ->
                   disjoint_from ([(ac_sp F - 336 - 48, ac_sp F - 336)] ++ minvc_sysF.sys_winF) A n).
    { intros A n H1 H2 H3 H4. unfold minvc_sysF.sys_winF, minvc_sysS.sys_winS. cbn [disjoint_from app].
      split; [lia| split; [exact H2| split; [exact H3| split; [exact H4| exact I]]]]. }
    assert (STH4 : stk psegsS m4 (ac_sp F - 336) (ac_sp F)).
    { eapply (stk_transport_disjoint psegsS); [exact STH1| exact MUc| exact WM14|]. apply DJ4; unfold TrampSysStmt.PLAN_TAB,
        TrampSysStmt.SYS_END, RERRNO, S_SC_FILE; lia. }
    assert (ST4' : stk psegsS m4 (ac_lo F) (ac_sp F)) by exact (stk_merge psegsS m4 (ac_lo F) (ac_sp F - 336) (ac_sp F) ST4 STH4 ltac:(lia)).
    assert (ERR4 : rw_cells psegsS m4 RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d)))]).
    { eapply (rw_cells_transport psegsS); [| exact MU4| exact WM4|].
      - eapply (rw_cells_transport psegsS); [exact ERR1| exact MU2| exact WM2|].
        cbn [disjoint_from app cells_size csize]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, S_SC_FILE.
        split; [lia| split; [lia| split; [lia| exact I]]].
      - unfold GW30. cbn [disjoint_from cells_size csize]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO.
        split; [lia| split; [lia| exact I]]. }
    assert (V4 : VAT psegsS m4 (ac_sp F + S_V_OFF) (set_pc c pc1)).
    { unfold VAT in *. eapply (rw_cells_transport psegsS); [exact V1'| exact MUc| exact WM14|].
      apply DJ4; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, S_SC_FILE, S_V_OFF;
        first [ (clear - AL ALO ARS; lia) | lia ]. }
    assert (SFR4 : rw_cells psegsS m4 (S_SC_FILE + Z.of_nat (Z.to_nat L)) [Cells.CB (65536 - Z.to_nat L) jR]).
    { assert (ZL : Z.of_nat (Z.to_nat L) = L) by (apply Z2Nat.id; lia).
      assert (ZR : Z.of_nat (cells_size [Cells.CB (65536 - Z.to_nat L) jR]) = 65536 - L).
      { cbn [cells_size csize]. rewrite Nat.add_0_r, Nat2Z.inj_sub by exact NLE. rewrite ZL. reflexivity. }
      eapply (rw_cells_transport psegsS); [| exact MU4| exact WM4|].
      - eapply (rw_cells_transport psegsS); [exact SFR| exact MU2| exact WM2|].
        rewrite ZR, ZL. cbn [disjoint_from app]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, S_SC_FILE.
        split; [lia| split; [lia| split; [lia| exact I]]].
      - rewrite ZR, ZL. unfold GW30. cbn [disjoint_from]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, S_SC_FILE.
        split; [lia| split; [lia| exact I]]. }
    assert (BF4 : rw_cells psegsS m4 S_SC_FILE [Cells.CB (Z.to_nat L) (map (Z_to_bv 8) bs)]).
    { eapply (rw_cells_transport psegsS); [exact BF2| exact MU4| exact WM4|].
      cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by lia. unfold GW30. cbn [disjoint_from].
      unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, S_SC_FILE. split; [lia| split; [lia| exact I]]. }
    assert (SBF4 : exists fb', rw_cells psegsS m4 S_SC_FILE [Cells.CB 65536 fb']).
    { assert (X : rw_cells psegsS m4 S_SC_FILE ([Cells.CB (Z.to_nat L) (map (Z_to_bv 8) bs)] ++ [Cells.CB (65536 - Z.to_nat L) jR])).
      { apply (proj2 (rw_cells_app psegsS _ _ _ _)). split; [exact BF4|]. cbn [cells_size csize]. rewrite Nat.add_0_r.
        exact SFR4. }
      pose proof (rw_cells_merge psegsS m4 S_SC_FILE [] _ [] (ltac:(rewrite app_nil_r; exact X))) as Y.
      cbn [app cells_size csize] in Y. rewrite !Nat.add_0_r in Y.
      replace (Z.to_nat L + (65536 - Z.to_nat L))%nat with 65536%nat in Y by (rewrite Nat.add_comm, Nat.sub_add; [reflexivity| exact NLE]).
      eexists. exact Y. }
    assert (LR4 : librep m4 d1 (pws (set_pc c pc1)) LA1 LBL1).
    { apply (LR_TSYS m1 m4 d1 d1 (pws (set_pc c pc1)) LA1 LBL1 sy (DslZlibS.zt_errno (d_t d)) LR1); try reflexivity;
        try (rewrite DT1; unfold sy; symmetry; apply zt_same30); try (destruct (LR_ZTINV _ _ _ _ _ LR1) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EZ); rewrite <- DT1; exact EZ).
      intros a Ha. apply MUc.
        assert (AR : 0 <= a < ATOP /\ (a < AddrPS.img_lo \/ AddrPS.img_hi <= a) \/ (PDSL_STATICS <= a < PDSL_STATICS + 88)).
        { destruct Ha as [(b & Hb & Hr)|[(b & Hb & Hr)|Hs]]; [left| left| right; exact Hs].
          - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP1
                          ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (R1 & _ & _ & R4 & R5).
            clear - Hr R1 R4 R5 AL. lia.
          - apply PA_fr_lib.In_lib_arena in Hb.
            pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP1
                          ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (R1 & _ & _ & R4 & R5).
            clear - Hr R1 R4 R5 AL. lia. }
        rewrite wa_unsigned by (unfold PDSL_STATICS in AR; pose proof ATOP_hi as AH; clear - AR AH; lia).
        destruct AR as [[A1 A2]|A3]; [apply OUTH; clear - A1 A2; lia|].
        unfold minvc_sysF.sys_winF, minvc_sysS.sys_winS. cbn [outside app].
        unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, S_SC_FILE, PDSL_STATICS in *.
        split; [lia| split; [lia| split; [lia| split; [lia| exact I]]]]. }
    assert (MC4 : MemInvSc librep hp F d1 st m4 (set_pc c pc1)).
    { eapply (minvc_sysF.minvc_sysF librep hp F d1 d1 st m1 m4 [(ac_sp F - 336 - 48, ac_sp F - 336)] (set_pc c pc1)
                (set_pc c pc1) LA1 LBL1 sy (DslZlibS.zt_errno (d_t d)) AOK NL1); try reflexivity.
      all: first [ exact MUc | exact WM14 | exact MI4 | exact ST4' | exact SC4 | exact ERR4 | exact SBF4 | exact V4 | exact LR4
                 | exact REL1 | exact WF1
                 | (rewrite DT1; unfold sy; symmetry; apply zt_same30)
                 | (unfold PA_fr_lib.wbelow; repeat constructor; cbn [fst snd]; unfold S_V_OFF; lia)
                 | (match goal with |- ?G => idtac "MC4_LEFT" G end; fail 1) ]. }
     
    destruct (fget_facts30 sy rg bs WFS FG) as (RGL & ZLB & BYB).
    change (SysState.zmin (SysState.sysm_file_size sy) 16384) with L in RGL.
    rewrite <- ZLB.
     
    apply s30_s3. apply evt_done.
    set (pv := SysState.sysm_file_present sy). set (zv := SysState.sysm_file_size sy).
    assert (PVR : 0 <= pv <= 1) by exact (present_range30 sy).
    change (s"file_get present=" ++ sdecZ pv ++ s" size=" ++ udecZ zv ++ [10]) with (fget_lineS pv zv).
    assert (OB1 : d_out_bytes d1 = d_out_bytes d) by (unfold d1; destruct d; reflexivity).
    pose proof (PA_model.mf_pcfe _ _ _ MF1) as PC1.
     
    assert (FRB : ac_sp F - S_DS_FRAME <= ac_sp F - 336 + Z.of_nat (cells_size []) <= ac_sp F)
      by (unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; clear; lia).
    assert (FRB2 : ac_sp F - 336 <= ac_sp F - S_DS_FRAME) by (unfold S_DS_FRAME; clear; lia).
    assert (DEPN : ac_lo F + S_VNOTE_DEPTH <= ac_sp F - 336) by (clear - ND ARS; lia).
    assert (STW0 : ac_sp F - 336 + 8 * zlength (@nil word) <= ac_sp F + S_V_OFF)
      by (unfold zlength; cbn [length Z.of_nat]; unfold S_V_OFF; clear; lia).
    assert (PVR2 : -2^31 <= pv < 2^31) by (clear - PVR; lia).
    assert (OBN1 : d_out_bytes d1 + 239 < 2^63) by (rewrite OB1; clear - RM3; lia).
    assert (SPDB : 0 <= ac_sp F - 336 <= 2^64) by (clear - AL ALO ARS ATR AB47; lia).
    pose proof (rw_cells_nilG m4 _ SPDB) as RWN4.
    assert (BAT4 : bytes_at psegsS m4 (ac_sp F - 336) (u64s [])).
    { cbn. split; [clear - SPDB; lia|]. split; [cbn [length Z.of_nat]; clear - SPDB; lia|].
      intros i Hi. exfalso. clear - Hi. cbn [length] in Hi. lia. }
    eapply implMD_bind.
    { eapply (note_siteGS librep hp LR_FRAME LR_VM TW F (ac_sp F - 336) d1 st m4 (set_pc c pc1) FMT_fgetS
                (fget_lineS pv zv) [PA_i pv; PA_lu zv] S_FMT_FGET [] []);
        first [ exact AOK| exact MC4| exact SPD16| exact FRM | exact RWN4 | exact FRB | exact FRB2 | exact DEPN
              | exact STW0 | exact OBN1
              | exact (line_fgetS pv zv PVR2 SZR)
              | exact (fget_lineS_len pv zv) | exact (fget_lineS_bytes pv zv)
              | (match goal with |- Pf_iface.fmt_static _ _ = true => vm_compute; reflexivity end)
              | (match goal with |- fp_calls _ _ _ = [] => vm_compute; reflexivity end)
              | (match goal with |- Pf_iface.args_static _ _ => cbn [Pf_iface.args_static app];
                   split; [exact (arg_i_ok30 pv PVR2)| split; [exact (arg_lu_ok30 zv SZR)| exact I]] end)
              | exact BAT4
              | (match goal with |- ?G => idtac "S30_NOTE_LEFT" G end; fail 1) ]. }
    cbv beta. intros [] d5 st5 ms5 PO5.
    destruct PO5 as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & FR5 & fc5 & m5 & -> & FRM5 & Ed5
                     & MC5 & FC5 & PR5 & MU5 & WM5).
    cbn [snd] in Ed5, MC5. subst d5.
    set (d5 := PA_model.vnote_d true (fget_lineS pv zv) d1) in *.
    assert (Z0 : 0 <= 0) by reflexivity. assert (Z1 : 0 <= 1) by (clear; lia).
    assert (MF5 : mf (0 + 1) d d5).
    { exact (mf_trans 0 1 d d1 d5 MF1 (PA_model.vnote_d_mf true (fget_lineS pv zv) d1
                                          (proj2 (fget_lineS_len pv zv)) PC1) Z0 Z1). }
    assert (OB5 : d_out_bytes d5 <= d_out_bytes d + 239).
    { pose proof (mf_out_bytes _ _ _ MF5) as X. clear - X. lia. }
    assert (DI5 : dinv d5) by exact (PA_model.vnote_d_dinv true (fget_lineS pv zv) d1 (proj2 (fget_lineS_len pv zv)) OBN1 DI1).
    rewrite (ret_pc_even S_G_RET_NOTE) by (unfold S_G_RET_NOTE; cbn; lia).
     
    apply PA_fr_lib.implM_prefix'.
    apply s30_s4. apply evt_done.
    assert (BF5 : rw_cells psegsS m5 S_SC_FILE [Cells.CB (Z.to_nat L) (map (Z_to_bv 8) bs)]).
    { eapply (rw_cells_transport psegsS); [exact BF4| exact MU5| exact WM5|].
      cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by lia. unfold note_siteGS.noteW_GS. cbn [disjoint_from].
      unfold S_SC_FILE, S_V_OFF. repeat split; try exact I; lia. }
    assert (U5 : u8ro psegsS m5 S_SC_FILE (F_fmt_fp_lib.zb bs)).
    { unfold u8ro. pose proof (rw_cells_bytes_at psegsS m5 S_SC_FILE _ BF5) as X. cbn [cells_bytes cbytes] in X.
      rewrite app_nil_r in X. exact X. }
    pose proof (rw_cells_nilG m5 _ SPDB) as RWN5.
    assert (WL : (length (s"  bytes") <= 64)%nat) by (apply Nat.leb_le; vm_compute; reflexivity).
    assert (RV0 : -2^31 <= 0 < 2^31) by (clear; lia).
    assert (SC0 : 0 <= S_SC_FILE) by (unfold S_SC_FILE; clear; lia).
    assert (SCB : S_SC_FILE + zlength bs < 2^64) by (rewrite ZLB, RGL; unfold S_SC_FILE; clear - LR16; lia).
    assert (OBN5 : d_out_bytes d5 + 239 < 2^63) by (clear - OB5 RM3; lia).
    eapply implMD_bind.
    { eapply (report_siteGPS librep hp LR_FRAME LR_VM TW F (ac_sp F - 336) d5 st5 m5 _ (s"  bytes") bs S_REP_BYTES
                S_SC_FILE 0 []);
        first [ exact AOK| exact MC5| exact SPD16| exact FRM5 | exact BYB | exact U5 | exact RWN5 | exact FRB | exact FRB2
              | exact DEPN | exact WL | exact RV0 | exact SC0 | exact SCB | exact OBN5
              | (match goal with |- Pf_iface.str_static _ _ = true => vm_compute; reflexivity end)
              | (match goal with |- ?G => idtac "S30_REP_LEFT" G end; fail 1) ]. }
    cbv beta. intros [] d6 st6 ms6 PO6.
    destruct PO6 as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & FR6 & fc6 & m6 & -> & FRM6 & Ed6
                     & MC6 & FC6 & PR6 & MU6 & WM6).
    cbn [snd] in Ed6, MC6. subst d6.
    lazymatch type of MC6 with MemInvSc _ _ _ (PA_model.vnote_d true ?l6 _) _ _ _ => set (line6 := l6) in * end.
    assert (LL6 : zlength line6 <= 239) by (unfold line6, zlength; rewrite length_firstn; lia).
    set (d6 := PA_model.vnote_d true line6 d5) in *.
    assert (MF6 : mf (0 + 1 + 1) d d6).
    { exact (mf_trans (0 + 1) 1 d d5 d6 MF5 (PA_model.vnote_d_mf true line6 d5 LL6 (PA_model.mf_pcfe _ _ _ MF5))
               ltac:(clear; lia) Z1). }
    assert (DI6 : dinv d6) by exact (PA_model.vnote_d_dinv true line6 d5 LL6 OBN5 DI5).
    pose proof (PA_model.mf_pcfe _ _ _ MF6) as PC6.
    rewrite (ret_pc_even S_G_RET_REP) by (unfold S_G_RET_REP; cbn; lia).
     
    apply PA_fr_lib.implM_prefix'.
    apply s30_s5. apply evt_done.
    assert (BF6 : rw_cells psegsS m6 S_SC_FILE [Cells.CB (Z.to_nat L) (map (Z_to_bv 8) bs)]).
    { eapply (rw_cells_transport psegsS); [exact BF5| exact MU6| exact WM6|].
      cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by lia. unfold note_siteGS.noteW_GS. cbn [disjoint_from].
      unfold S_SC_FILE, S_V_OFF. repeat split; try exact I; lia. }
    assert (BYT6 : bytes_at psegsS m6 S_SC_FILE (to_bytes bs)).
    { pose proof (rw_cells_bytes_at psegsS m6 S_SC_FILE _ BF6) as X. cbn [cells_bytes cbytes] in X.
      rewrite app_nil_r in X. exact X. }
    assert (KDP : keep_capS.KEEP_CAP_DEPTH_S <= 65536) by (apply Z.leb_le; vm_compute; reflexivity).
    pose proof (rw_cells_nilG m6 _ SPDB) as RWN6.
    assert (DEPK : ac_lo F + keep_capS.KEEP_CAP_DEPTH_S <= ac_sp F - 336) by (clear - KDP ARS; lia).
    assert (KINDR : kind = K_RAW \/ kind = K_ZBUF) by (unfold kind; destruct (Z.to_N b0 mod 2 =? 0)%N; [left| right]; reflexivity).
    assert (ZB65 : zlength bs <= 65536) by (rewrite ZLB, RGL; clear - LR16; lia).
    assert (RAK : bv_unsigned (Z_to_bv 64 S_G_RET_KEEP) mod 2 = 0) by (vm_compute; reflexivity).
     
    assert (PRV1 : presS F (winVS F) m m1).
    { apply (presS_of_munch_out30 F _ _ m m1 MU1 WM1). intros a Ha HC. cbn [outside].
      unfold pclientS in HC. destruct HC as [[H1 H2]|[(b & Hb & Hr)|[H1 H2]]].
      - clear - H1 H2. unfold winVS, S_DS_FRAME, S_V_OFF in *. split; [lia| exact I].
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (R1 & _ & _ & R4 & R5).
        clear - Hr R1 R4 R5 AL ALO ARS. unfold S_V_OFF. split; [lia| exact I].
      - clear - H1 AL ALO ARS. unfold PRELRO_LO, GLOBALS_TOP, S_V_OFF in *. split; [lia| exact I]. }
    assert (PRV4 : presS F (winVS F) m1 m4).
    { apply (presS_of_munch_out30 F _ _ m1 m4 MUc WM14). intros a Ha HC.
      unfold pclientS in HC. destruct HC as [[H1 H2]|[(b & Hb & Hr)|[H1 H2]]].
      - clear - H1 AL ALO ARS. unfold minvc_sysF.sys_winF, minvc_sysS.sys_winS. cbn [outside app].
        unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, S_SC_FILE, S_DS_FRAME in *.
        repeat split; try exact I; lia.
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (R1 & _ & _ & R4 & R5).
        apply OUTH; clear - Hr R1 R4 R5 AL; lia.
      - clear - H1 H2 AL ALO ARS. unfold minvc_sysF.sys_winF, minvc_sysS.sys_winS. cbn [outside app].
        unfold PRELRO_LO, GLOBALS_TOP in H1.
        repeat split; try exact I;
          first [ lia
                | (intros X; apply H2; unfold plib_wS; left;
                   unfold PLIB_W_LO, PLIB_W_HI, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, S_SC_FILE in *; lia)
                | (intros X; apply H2; unfold plib_wS; right; left; unfold ralloc_static; right; left; exact X)
                | (match goal with |- ?G => idtac "S30_PRV4_LEFT" G end; fail 1) ]. }
     
    assert (LOCL6 : GzLocaleP.LOCALE_OK psegsS m6 (Z_to_bv 64 RATP)).
    { apply (ExitKitP.LOCALE_OK_magreeP (pclientS F (winVS F)) m m6).
      - exact (PA_fr_lib.presS_trans _ _ _ _ _ PRV1 (PA_fr_lib.presS_trans _ _ _ _ _ PRV4
                 (PA_fr_lib.presS_trans _ _ _ _ _ PR5 PR6))).
      - intros a Ha. right; right.
        pose proof (ExitKitP.exit_kit_cells_imgP a (or_intror (or_intror Ha))) as (I1 & I2 & I3 & I4 & I5).
        split; [clear - Ha I1; unfold ExitKitP.locale_tlsP, RATP, PRELRO_LO, GLOBALS_TOP in *; lia|].
        unfold plib_wS. intros [X|[X|[X|X]]]; [exact (I2 X)| exact (I3 X)| exact (I4 X)| exact (I5 X)].
      - exact (proj2 (proj2 XK)). }
     
    assert (AN6 : d_alloc_n d6 = d_alloc_n d).
    { destruct (PA_model.vnote_d_same true line6 d5) as (_ & _ & _ & _ & _ & _ & _ & N6 & _).
      destruct (PA_model.vnote_d_same true (fget_lineS pv zv) d1) as (_ & _ & _ & _ & _ & _ & _ & N5 & _).
      unfold d6. rewrite N6. unfold d5. rewrite N5. unfold d1. destruct d; reflexivity. }
    assert (TK6 : d_alloc_n d6 + GzCloseM.GZCLOSE_TICKS_S < 2^31)
      by (rewrite AN6; unfold GzCloseM.GZCLOSE_TICKS_S; clear - RM2; lia).
    eapply implMD_bind.
    { eapply (keep_capS KILLS HPUT KFILE LR_FRAME F d6 st6 m6 _ kind bs (ac_sp F - 336) []);
        first [ exact AOK| exact MC6| exact DI6| exact PC6| exact SPD16| exact FRM6 | exact BYB | exact BYT6
              | exact RWN6 | exact FRB | exact FRB2 | exact DEPK | exact KINDR | exact ZB65 | exact RAK
              | exact LOCL6 | exact TK6
              | (match goal with |- ?G => idtac "S30_KEEP_LEFT" G end; fail 1) ]. }
    cbv beta. intros [] d7 st7 ms7 PO7.
    destruct PO7 as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & FR7 & fc7 & m7 & c7 & -> & FRM7 & MC7
                     & FC7 & PR7 & DI7 & MF7).
    cbn [snd] in MC7, DI7, MF7.
    apply implMD_ret.
    rewrite (ret_pc_even S_G_RET_KEEP) by (unfold S_G_RET_KEEP; cbn; lia).
    apply s30_s6. apply evt_done.
     
    assert (PRV7 : presS F (winVS F) m m7).
    { eapply PA_fr_lib.presS_trans; [exact PRV1|]. eapply PA_fr_lib.presS_trans; [exact PRV4|].
      eapply PA_fr_lib.presS_trans; [exact PR5|]. eapply PA_fr_lib.presS_trans; [exact PR6| exact PR7]. }
    assert (SV7 : rw_cells psegsS m7 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
    { eapply (rw_cells_presSG F (winVS F)); [exact SV| exact PRV7| unfold S_DS_SAVES_OFF, S_DS_FRAME; lia|].
      intros q Hq X. rewrite cells_size_map_C8G, LSV in Hq. unfold winVS, S_V_OFF, S_DS_SAVES_OFF in *. lia. }
    assert (LOC7 : rw_cells psegsS m7 (ac_sp F - 336) [Cells.CB 232 loc]).
    { eapply (rw_cells_presSG F (winVS F)); [exact LOC| exact PRV7| unfold S_DS_FRAME; lia|].
      intros q Hq X. cbn [cells_size csize Nat.add] in Hq. unfold winVS, S_V_OFF in *. lia. }
    assert (PRA7 : presS F (winArmS F) m m7) by (eapply presS_monoG; [exact PRV7| intros q X; left; exact X]).
    assert (MFA : mf (0 + 1 + 1 + GZCLOSE_TICKS_S) d d7).
    { eapply mf_trans; [exact MF6| exact MF7| lia| unfold GZCLOSE_TICKS_S; lia]. }
    unfold arm_postS.
    do 31 eexists. split; [reflexivity|].
    split; [exact FRM7|]. split; [unfold DSL_OK; lia|].
    split; [eexists; exact MC7|].
    split; [exact SV7|]. split; [exact LOC7|]. split; [exact PRA7|].
    eapply mf_arm_frame; [exact MFA| unfold ARM_OUT_MAX, ARM_NOTES_MAX, GZCLOSE_TICKS_S; lia].
  Qed.

   
  Theorem S_A30_proof : S_A30.S_A30_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof.
    unfold S_A30.S_A30_stmt.
    exact (ArmBudS.arm_stmtSxB_of0 zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 30%N
             fget_S_core BK30S BKK30S).
  Qed.
End Arm30S.
