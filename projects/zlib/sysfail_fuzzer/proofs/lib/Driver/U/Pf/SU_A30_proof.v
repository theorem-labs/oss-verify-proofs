(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS SysState SysStateBody.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib PA_model LocalePresSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudLift BlkLift ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP ExitKitUS TrampSysStmtSU LawTsysSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt GzLocaleP GzCloseS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require F_printf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require u8_pre_ofA_r2 u8_pre_ofA_r2_proof note_siteGSU report_siteGPSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import dsl_zalloc_spec_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require kill_stmtSU hput_siteSU keep_capSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import kill_stmtSU hput_siteSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A30_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A30_note SU_A30_H.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A30.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

Lemma S30_ENTRY_arm : SU_ARM_ENTRY 30 = S30_ENTRY.
Proof. vm_compute. reflexivity. Qed.

Lemma rw_cells_nil30 : forall (m : word -> option byte) A, 0 <= A <= 2^64 -> rw_cells psegsUS m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.
Lemma cells_size_map_C8_30 : forall l : list word, Z.of_nat (cells_size (map C8 l)) = 8 * Z.of_nat (length l).
Proof. induction l as [|w l IH]; [reflexivity|]. cbn [map cells_size csize length]. lia. Qed.

Lemma zt_same30 : forall t : DslZlibS.zt,
  DslZlibS.zt_set_errno (DslZlibS.zt_set_sys t (DslZlibS.zt_sys t)) (DslZlibS.zt_errno t) = t.
Proof. intros t. destruct t. reflexivity. Qed.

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

Definition chb_m (d : DS) : Z := if d_fe d <=? d_pc d then 0 else znth (d_prog d) (d_pc d).
Definition chd_m (d : DS) : DS := if d_fe d <=? d_pc d then d else sd_pc d (d_pc d + 1).

Lemma sd_pc_same : forall (d : DS), sd_pc d (d_pc d) = d.
Proof. intros d. destruct d. reflexivity. Qed.
Lemma vm_rel_sd_pc : forall hp PAY CFG (d : DS) c x, vm_rel hp PAY CFG d c -> vm_rel hp PAY CFG (sd_pc d x) (set_pc c x).
Proof. intros hp PAY CFG d c x R. destruct d. unfold vm_rel in *. cbn in *. tauto. Qed.
Lemma vm_wf_sd_pc : forall (d : DS) x, vm_wf d -> d_op_off d <= x <= d_fe d -> vm_wf (sd_pc d x).
Proof. intros d x W R. destruct d. destruct W. constructor; cbn in *; try assumption; lia. Qed.

Lemma chb_m_range : forall d, vm_wf d -> 0 <= chb_m d < 256.
Proof.
  intros d WF. pose proof (vw_prog _ WF) as WP. unfold chb_m. destruct (d_fe d <=? d_pc d); [lia|].
  unfold znth. destruct (Z.ltb_spec (d_pc d) 0); [lia|].
  destruct (nth_error (d_prog d) (Z.to_nat (d_pc d))) eqn:EN.
  - rewrite (nth_error_nth _ _ _ EN). exact (proj1 (Forall_forall _ _) WP _ (nth_error_In _ _ EN)).
  - rewrite nth_overflow by (apply nth_error_None; exact EN). lia.
Qed.

Lemma u8_val_model : forall (d : DS) c, mv_pc c = d_pc d -> mv_frame_end c = d_fe d ->
  Forall (fun b => 0 <= b < 256) (d_prog d) -> 0 <= d_pc d -> u8_val c (to_bytes (d_prog d)) = chb_m d.
Proof.
  intros d c E1 E2 FB PC. unfold u8_val, chb_m. rewrite E1, E2.
  destruct (Z.ltb_spec (d_pc d) (d_fe d)); destruct (Z.leb_spec (d_fe d) (d_pc d)); try lia; try reflexivity.
  apply PA_fr_lib.zbyte_at_to_bytes; assumption.
Qed.

Lemma vm_rel_chd : forall hp PAY CFG (d : DS) c, vm_rel hp PAY CFG d c -> vm_rel hp PAY CFG (chd_m d) (set_pc c (u8_pc c)).
Proof.
  intros hp PAY CFG d c R. pose proof R as (E1 & E2 & E3 & E4 & E5 & _). unfold chd_m, u8_pc. rewrite E3, E5.
  destruct (Z.leb_spec (d_fe d) (d_pc d)); destruct (Z.ltb_spec (d_pc d) (d_fe d)); try lia.
  - pose proof (vm_rel_sd_pc hp PAY CFG d c (d_pc d) R) as R'. rewrite sd_pc_same in R'. exact R'.
  - apply vm_rel_sd_pc. exact R.
Qed.

Lemma vm_wf_chd : forall (d : DS), vm_wf d -> vm_wf (chd_m d).
Proof.
  intros d WF. pose proof (vw_cur _ WF) as CUR. unfold chd_m. destruct (Z.leb_spec (d_fe d) (d_pc d)); [exact WF|].
  apply vm_wf_sd_pc; [exact WF| lia].
Qed.

Lemma chd_fields : forall (d : DS), d_arena (chd_m d) = d_arena d /\ d_h (chd_m d) = d_h d /\ d_t (chd_m d) = d_t d
  /\ d_blocks (chd_m d) = d_blocks d /\ d_prog (chd_m d) = d_prog d /\ d_cfg (chd_m d) = d_cfg d
  /\ d_sched32 (chd_m d) = d_sched32 d /\ d_alloc_n (chd_m d) = d_alloc_n d /\ d_steps (chd_m d) = d_steps d
  /\ d_out_bytes (chd_m d) = d_out_bytes d /\ d_fe (chd_m d) = d_fe d /\ d_op_off (chd_m d) = d_op_off d.
Proof. intros d. unfold chd_m. destruct (d_fe d <=? d_pc d); [repeat split| destruct d; repeat split]. Qed.

Lemma chd_pc : forall (d : DS), d_pc d <= d_fe d -> d_pc d <= d_pc (chd_m d) <= d_fe d.
Proof. intros d H. unfold chd_m. destruct (Z.leb_spec (d_fe d) (d_pc d)); [lia| destruct d; cbn in *; lia]. Qed.

Lemma mf_sd_pc : forall (d : DS) x, d_pc d <= x <= d_fe d -> mf 0 d (sd_pc d x).
Proof. intros d x R. destruct d; constructor; cbn in *; try reflexivity; try lia; try (exists []; reflexivity). Qed.

Lemma mf_chd : forall (d : DS), d_pc d <= d_fe d -> mf 0 d (chd_m d).
Proof.
  intros d H. unfold chd_m. destruct (Z.leb_spec (d_fe d) (d_pc d)); [apply mf_refl; lia| apply mf_sd_pc; lia].
Qed.

Section SU30.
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

  Variable GZCLOSE_STACK_SU : Z.
  #[local] Abbreviation KD := (ZArmsD.zkillD_def raw_malloc raw_free).
  #[local] Abbreviation KI := (ZArmsD.zkillD_inf raw_malloc raw_free).
  #[local] Abbreviation KG := (ZArmsD.zkillD_gz raw_malloc raw_free).

  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
  Hypothesis LR_KINDS : LR_KINDS_lawSU gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawSU hp.
  Hypothesis TW : F_printf_iface.towrite_stmt.
  Hypothesis NOTE : note_siteGSU.note_siteGSU_stmt.
  Hypothesis Z30S : zstepS 30%N = SysArmsS.op_file_get raw_malloc raw_free ps_so set_so_ps.
  Hypothesis BK30S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 30%N.
  Hypothesis BKK30S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 30%N.
  Hypothesis LR_TSYS : LawTsysSU.LR_TSYS_lawSU librep.
  Hypothesis LR_ZTINV : LR_ZTINV_lawSU librep.
  Hypothesis REPORT : report_siteGPSU.report_siteGPSU_stmt.
  Hypothesis TFGET : TrampSysStmtSU.tramp_sysm_file_getSU_stmt.
  Hypothesis TFPRES : TrampSysStmtSU.tramp_sysm_file_presentSU_stmt.
  Hypothesis TFSIZE : TrampSysStmtSU.tramp_sysm_file_sizeSU_stmt.
  Hypothesis GZS_LE : 0 <= GZCLOSE_STACK_SU <= GzCloseS.GZCLOSE_STACK_S.
  Hypothesis KEEPCAP : keep_capSU.keep_capSU_stmt gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU.
  Hypothesis KILLS : KILL_SU_stmt KD KI KG librep hp GZCLOSE_STACK_SU.
  Hypothesis HPUT : hput_siteSU_stmt KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU.
  Hypothesis KFILE : forall (kind : Z) (bs : list Z) (pv : Z), (kind = K_RAW \/ kind = K_ZBUF) -> 0 < pv < 2^64 ->
    pend_lawsSU KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU
      (keep_capSU.keep_viewSU librep bs pv) kind (DslZlibS.obj_of_kind kind bs) pv (Z.of_N (lengthN bs)).

  Lemma presSU_monoG : forall F (W W' : Z -> Prop) (m m' : mem), presSU F W m m' -> (forall a, W a -> W' a) -> presSU F W' m m'.
  Proof using.
    intros F W W' m m' P H a Ha HC. apply P; [exact Ha|].
    unfold pclientSU in *. destruct HC as [[H1 H2]|HC]; [left; split; [exact H1| intros X; apply H2, H, X]| right; exact HC].
  Qed.

  Lemma presSU_V_of_munch : forall F st L (Wl : list (Z * Z)) (m m' : mem),
    RHEAP st (ac_lb F ++ L) m -> ATOP <= ac_sp F - SU_DS_FRAME ->
    munch Wl m m' -> wmono psegsUS m m' -> Forall (fun iv : Z * Z => forall a, fst iv <= a < snd iv -> winVSU F a) Wl ->
    presSU F (winVSU F) m m'.
  Proof using.
    intros F st L Wl m m' HP SPA MU WM FW a Ha HC. pose proof ATOP_lo as AL. split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    assert (OUT : forall x, ~ winVSU F x -> outside Wl x).
    { intros x Hx. clear MU. induction Wl as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
      split; [| apply IH; exact F2]. intros R. apply Hx. apply F1. exact R. }
    apply OUT. unfold pclientSU, winVSU, PRELRO_LO, GLOBALS_TOP, SU_V_OFF, SU_DS_FRAME in *.
    destruct HC as [[H1 H2]|[HC|[HC NU]]]; [exact H2| |].
    - destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (_ & _ & _ & R4 & _). lia.
    - lia.
  Qed.

  Lemma presSU_of_munchG : forall F (Wp : Z -> Prop) (Wl : list (Z * Z)) (m m' : mem),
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

  Lemma choice_stepSU : forall (n : N) {B : Type} (k : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj B)
      (F : actxSU) (d : DS) st (m : mem) c (Q : B * DS -> PState -> machine_state -> Prop) (sp : Z)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    suactx_ok F -> MemInvSUc librep hp F d st m c ->
    (forall (m' : mem) (y11 y12 y13 : word),
       MemInvSUc librep hp F (chd_m d) st m' (set_pc c (u8_pc c)) ->
       munch [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24)] m m' -> wmono psegsUS m m' ->
       presSU F (winVSU F) m m' -> 0 <= chb_m d < 256 -> mf 0 d (chd_m d) ->
       implM psegsUS (k (if (n =? 0)%N then 0%N else (Z.to_N (chb_m d) mod n)%N) (chd_m d)) st Q
         (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (chb_m d)) y11 y12 y13 x14 x15 x16 x17
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (ret_pc x1) fc None m' (seg_rom psegsUS))) ->
    implM psegsUS (bindD (dsl_choice n) k d) st Q
      (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz (ac_sp F + SU_V_OFF)) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz U_DSL_U8) fc None m (seg_rom psegsUS)).
  Proof using LR_FRAME LR_VM.
    intros n B k F d st m c Q sp x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
           x28 x29 x30 x31 FR fc AOK MC K.
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CB & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX & G23).
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & _).
    pose proof (vw_prog _ WF) as WP. pose proof (vw_cur _ WF) as CUR.
    pose proof (chb_m_range d WF) as B0R.
    match goal with |- implM _ _ _ _ ?ms0 => set (MS0 := ms0) end.
    eapply implMD_bind with (Q1 := fun r s' ms' => r = ((if (n =? 0)%N then 0%N else (Z.to_N (chb_m d) mod n)%N), chd_m d)
                                                  /\ s' = st /\ ms' = MS0).
    { unfold dsl_choice.
      eapply implMD_bind with (Q1 := fun r s' ms' => r = (chb_m d, chd_m d) /\ s' = st /\ ms' = MS0).
      - unfold dsl_u8. apply implMD_pure. apply evt_done. split; [| split; reflexivity].
        unfold chb_m, chd_m. destruct (d_fe d <=? d_pc d); reflexivity.
      - intros a d' s' ms' (EA & -> & ->). injection EA as -> ->.
        apply implMD_ret. apply evt_done. split; [reflexivity| split; reflexivity]. }
    intros a d' s' ms' (EA & -> & ->). injection EA as -> ->.
    destruct (u8_pre_ofA_r2_proof.u8_pre_ofA_r2_proof hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3)
      as (WFC & UPRE & PAY0 & PAYT).
    apply PA_fr_lib.implM_prefix'. unfold MS0, wz, U_DSL_U8.
    eapply evt_mono.
    { apply (dsl_u8_spec (ac_sp F + SU_V_OFF) c (to_bytes (d_prog d)) m FR fc x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9
               x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31);
        [exact V| (unfold u8ro; rewrite E1; exact PAY)| exact MEMI| exact UPRE]. }
    intros ms' (y11 & y12 & y13 & m' & -> & MU & WM & MI' & V' & U8R).
    rewrite (u8_val_model d c E3 E5 WP ltac:(lia)).
    pose proof (chd_fields d) as (FA & FH & FT & FB & FP & FC & FS & FN & FST & FO & FFE & FOO).
    assert (WBW : PA_fr_lib.wbelow [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24)] (ac_lo F) (ac_sp F + SU_V_OFF + 648)).
    { unfold PA_fr_lib.wbelow. repeat constructor; cbn; unfold ARM_STACK_SU, SU_DS_FRAME, SU_V_OFF in *; lia. }
    apply K.
    - eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d (chd_m d) st m m' _ c (set_pc c (u8_pc c)));
        first [ exact AOK| exact MC| exact MU| exact WM| exact WBW| exact MI'| exact V'
              | (apply vm_rel_chd; exact REL) | (apply vm_wf_chd; exact WF)
              | reflexivity | apply Z.le_refl
              | (pose proof (chd_fields d) as (_ & _ & _ & _ & _ & _ & _ & _ & CSt & _); rewrite CSt; first [reflexivity | apply Z.le_refl])
              | assumption | idtac ].
      eapply (stk_transport_disjoint psegsUS); [exact ST| exact MU| exact WM|].
      eapply (PA_fr_lib.wbelow_disjoint _ (ac_sp F + SU_V_OFF + 16) (ac_sp F + SU_V_OFF + 24));
        [unfold PA_fr_lib.wbelow; repeat constructor; cbn; lia| unfold SU_V_OFF; lia].
    - exact MU.
    - exact WM.
    - eapply presSU_V_of_munch; [exact HP| unfold ARM_STACK_SU, SU_DS_FRAME in *; lia| exact MU| exact WM|].
      apply Forall_cons; [| apply Forall_nil]. cbn. intros q Hq. unfold winVSU, SU_V_OFF in *. lia.
    - exact B0R.
    - apply mf_chd. lia.
  Qed.

  Lemma rw_cells_presSU30 : forall F (W : Z -> Prop) (m m' : mem) A cs,
    rw_cells psegsUS m A cs -> presSU F W m m' -> ac_sp F - SU_DS_FRAME <= A ->
    (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ W a) -> rw_cells psegsUS m' A cs.
  Proof using.
    intros F W m m' A cs [[Hwf HB] HW0] PR LoA NW. split; [split; [exact Hwf|]|].
    - destruct HB as (B0 & B1 & B2). split; [exact B0|]. split; [exact B1|]. intros i Hi.
      rewrite <- (B2 i Hi). unfold mrd. rewrite cells_bytes_length in Hi, B1 by exact Hwf.
      destruct (PR (A + Z.of_nat i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [E _]. rewrite E. reflexivity.
    - destruct HW0 as (W0 & W1' & W2'). split; [exact W0|]. split; [exact W1'|]. intros i Hi.
      destruct (PR (A + i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [_ X]. apply X. apply W2'. exact Hi.
  Qed.

  Definition GW30 (SP : Z) : list (Z * Z) :=
    [(SP, SP); (TrampSysStmt.PLAN_TAB AddrUS.d_fabsent, TrampSysStmt.SYS_END AddrUS.d_fabsent)].
  Lemma gcall30 : forall (f : Z) (val : SysState.sysS -> Z),
    TrampSysStmt.sysm_getter_stmt psegsUS AddrUS.d_fabsent f val ->
    forall (Q : machine_state -> Prop) (s : SysState.sysS) (lo SP : Z) (m0 m : mem)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32),
    0 <= SP < 2^64 -> lo <= SP ->
    (TrampSysStmt.SYS_END AddrUS.d_fabsent <= SP \/ SP <= TrampSysStmt.PLAN_TAB AddrUS.d_fabsent) -> 164 <= bv_unsigned tp ->
    TrampSysStmtSU.sys_cells m s -> stk psegsUS m lo SP -> mem_inv psegsUS m -> munch (GW30 SP) m0 m -> wmono psegsUS m0 m ->
    (forall (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
       TrampSysStmtSU.sys_cells m' s -> stk psegsUS m' lo SP -> mem_inv psegsUS m' -> munch (GW30 SP) m0 m' -> wmono psegsUS m0 m' ->
       evt psegsUS Q (MS (mkR ra (Z_to_bv 64 SP) gp tp y5 y6 y7 s0 s1 (Z_to_bv 64 (val s)) y11 y12 y13 y14 y15 y16 y17
                        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 y28 y29 y30 y31) F (ret_pc ra) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                     t3 t4 t5 t6) F (Z_to_bv 64 f) fc None m (seg_rom psegsUS)).
  Proof using.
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
    - exact (wmono_trans psegsUS _ _ _ WM0 WM).
  Qed.

  Theorem fget_SU_core : arm_stmtSUx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 30%N.
  Proof using BKK30S BK30S GZS_LE HPUT KEEPCAP KFILE KILLS LR_FRAME LR_TSYS LR_ZTINV LR_VM NOTE REPORT TFGET TFPRES TFSIZE TW Z30S.
    unfold arm_stmtSUx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MC] DI ROOM NB0 LSV SV LOC -> -> FRM FSZ GR XK.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in RM2, RM3.
    pose proof XK as (_ & _ & LOC0).
    cbn [dtD_step zlib_targetSP zlib_targetS zlib_targetS_e]. unfold z_stepS.
    change ((30 =? 27)%N) with false. change ((28 <=? 30)%N) with true. cbv iota.
    apply PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    first [ rewrite (proj2 (Z.ltb_ge _ _) (proj1 (FSZ ltac:(lia))))    
          | rewrite (proj2 (Z.ltb_ge _ _) (FSZ ltac:(lia))) ].
    rewrite Z30S. unfold SysArmsS.op_file_get.
    rewrite S30_ENTRY_arm.

    apply PA_fr_lib.implM_prefix'. apply su30_s0. apply evt_done.
    eapply (choice_stepSU 2%N _ F d st m c _ (ac_sp F - SU_DS_FRAME)); [exact AOK| exact MC|].
    intros m1 z11 z12 z13 MC1 MU1 WM1 PR1 B0R MF1.
    try change ((2 =? 0)%N) with false. cbv iota beta.
    rewrite (ret_pc_even S30_RET_U8) by (unfold S30_RET_U8; cbn; lia).
    unfold wz in *.
    set (b0 := chb_m d) in *. set (d1 := chd_m d) in *. set (c1 := set_pc c (u8_pc c)) in *.
    set (kind := if (Z.to_N b0 mod 2 =? 0)%N then K_RAW else K_ZBUF).
    assert (KIND : Z_to_bv 64 (b0 mod 2 + 1) = Z_to_bv 64 kind).
    { f_equal. unfold kind, K_RAW, K_ZBUF.
      assert (EM : (Z.to_N b0 mod 2)%N = Z.to_N (b0 mod 2)) by (rewrite Z2N.inj_mod by lia; reflexivity).
      rewrite EM. pose proof (Z.mod_pos_bound b0 2 ltac:(lia)) as MB.
      destruct (Z.eq_dec (b0 mod 2) 0) as [Z0|Z1]; [rewrite Z0; reflexivity|].
      replace (b0 mod 2) with 1 by lia. reflexivity. }
    pose proof (chd_fields d) as (FA1 & FH1 & DT1 & FB1 & FP1 & FC1 & FS1 & FN1 & FST1 & FO1 & FFE1 & FOO1).
    fold d1 in FA1, FH1, DT1, FB1, FP1, FC1, FS1, FN1, FST1, FO1, FFE1, FOO1.
    assert (DI1 : dinv d1).
    { pose proof (di_wf d DI) as W0. pose proof (vm_wf_chd d W0) as W'. unfold d1, chd_m in *.
      destruct (d_fe d <=? d_pc d); [exact DI|]. destruct d. destruct DI. constructor; cbn in *; assumption. }

    apply PA_fr_lib.implMD_pure_bind. cbn [fst snd]. cbv beta.
    rewrite DT1.
    set (sy := DslZlibS.zt_sys (d_t d)).
    change (Z.of_N FILE_GET_MAX) with 16384.
    destruct (SysState.sysm_file_get sy 16384 false) as [rg bs] eqn:FG.

    destruct (proj1 (MemInvSUc_NL librep hp F d1 st m1 c1) MC1) as (LA1 & LBL1 & NL1 & LR1).
    pose proof NL1 as (V1' & REL1 & WF1 & CH1 & SCR1 & HP1 & BRK1 & AEF1 & SO1 & PAY1 & CFG1 & IB11 & IB21 & IB31
                       & ERR1 & UP1 & UR1 & SYS1 & SB1 & MEMI1 & ST1 & AUX1 & G231).
    rewrite DT1 in ERR1, SYS1. fold sy in SYS1.
    pose proof SYS1 as SYSW. unfold TrampSysStmtSU.sys_cells, TrampSysStmt.sys_cells in SYSW.
    destruct SYSW as (_ & _ & _ & _ & _ & WFS).
    assert (SZR : 0 <= SysState.sysm_file_size sy < 2^64).
    { unfold SysState.sysm_file_size. destruct WFS as (_ & _ & _ & _ & _ & _ & _ & _ & SZ & _).
      destruct (SysState.s_absent sy); lia. }
    set (L := SysState.zmin (SysState.sysm_file_size sy) 16384).
    assert (LR16 : 0 <= L <= 16384) by (unfold L, SysState.zmin; destruct (Z.ltb_spec (SysState.sysm_file_size sy) 16384); lia).
    destruct SB1 as (SBio & (fb & SF1) & SBas).
    assert (NLE : (Z.to_nat L <= 65536)%nat).
    { apply Nat2Z.inj_le. rewrite Z2Nat.id by lia. change (Z.of_nat 65536) with 65536. lia. }
    pose proof (rw_cells_split_CB psegsUS m1 SU_SC_FILE [] 65536 fb [] [Z.to_nat L; (65536 - Z.to_nat L)%nat]
                  SF1 ltac:(cbn [sum_nat]; rewrite Nat.add_0_r, Nat.add_comm; apply Nat.sub_add; exact NLE)) as SFS.
    cbn [mk_CB_cells app] in SFS.
    lazymatch type of SFS with rw_cells _ _ _ (CB _ ?b0' :: CB _ ?b1' :: _) =>
      set (jL := b0') in SFS; set (jR := b1') in SFS end.
    pose proof (proj1 (Startup_kit.rw_cells_app psegsUS _ _ [_] _) SFS) as [SFL SFR]. cbn [cells_size csize Nat.add] in SFR.
    clear SFS. rewrite Nat.add_0_r in SFR.
    set (SPD := ac_sp F - SU_DS_FRAME) in *.
    assert (SPDR : bv_unsigned (Z_to_bv 64 SPD) = SPD)
      by (apply unsigned_lit; unfold SPD, SU_DS_FRAME, SU_TR_FRAME, ARM_STACK_SU in *; lia).
    assert (TPR : bv_unsigned (Z_to_bv 64 RATP) = RATP) by (apply unsigned_lit; unfold RATP; lia).
    assert (SFU : bv_unsigned (Z_to_bv 64 AddrUS.d_sc_file) = SU_SC_FILE) by (apply unsigned_lit; unfold SU_SC_FILE; lia).
    assert (EA : errno_addr (Z_to_bv 64 RATP) = RERRNO).
    { first [unfold errno_addr| idtac]. rewrite (unsigned_lit RATP) by (unfold RATP; lia). unfold RATP, RERRNO.
      reflexivity. }
    assert (IMGS : AddrUS.img_hi <= SPD - 65536) by (unfold SPD, ARM_STACK_SU, SU_DS_FRAME in *; lia).
    destruct (stk_split psegsUS m1 (ac_lo F) SPD (ac_sp F) ST1 ltac:(unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia)) as [STL1 STH1].
    assert (BA : TrampSysStmt.buf_apart AddrUS.d_fabsent 48 SU_SC_FILE L (Z_to_bv 64 SPD) (Z_to_bv 64 RATP)).
    { right. rewrite SPDR, EA. unfold SU_SC_FILE, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, RATP in *.
      split; [left; lia| split; [left; lia| lia]]. }
    apply PA_fr_lib.implM_prefix'. apply (su30_s1 _ b0); [exact B0R|]. rewrite KIND.
    eapply evt_cut.
    { pose proof TFGET as G.
      unfold TrampSysStmtSU.tramp_sysm_file_getSU_stmt, TrampSysStmt.tramp_sysm_file_get_stmt in G.
      specialize (G (Z_to_bv 64 S30_RET_FGET) (Z_to_bv 64 SPD) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)
                    t0 t1 t2 (Z_to_bv 64 (ac_sp F + SU_V_OFF)) (Z_to_bv 64 kind) (Z_to_bv 64 AddrUS.d_sc_file)
                    (Z_to_bv 64 16384) z12 z13 a4 a5 a6 a7 (Z_to_bv 64 AddrUS.d_sc_file) s3 s4 s5 s6 s7 s8 s9 s10 s11
                    t3 t4 t5 t6 FR fc m1 sy 16384 (ac_lo F) jL).
      cbv zeta in G. rewrite SFU in G. change (SU_SC_FILE =? 0) with false in G. rewrite FG in G.
      apply G.
      - unfold TrampSysStmt.sys_pre. rewrite SPDR, TPR.
        refine (conj SYS1 (conj STL1 (conj _ (conj MEMI1 (conj _ _))))).
        + unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *. lia.
        + left. unfold TrampSysStmt.SYS_END, SPD, SU_DS_FRAME, ARM_STACK_SU in *. lia.
        + unfold RATP. lia.
      - reflexivity.
      - lia.
      - intros _. split; [exact SFL| exact BA]. }
    cbv beta. intros ms2 (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & m2
                          & -> & MU2 & WM2 & MI2 & STK2 & SYS2 & BF2).
    rewrite (ret_pc_even S30_RET_FGET) by (unfold S30_RET_FGET; cbn; lia).
    rewrite SPDR in MU2, STK2. try rewrite SFU in MU2. try rewrite SFU in BF2.
    specialize (BF2 ltac:(unfold SU_SC_FILE; lia)).
    try fold L in MU2. try fold L in BF2.

    assert (SEP : TrampSysStmt.SYS_END AddrUS.d_fabsent <= SPD \/ SPD <= TrampSysStmt.PLAN_TAB AddrUS.d_fabsent)
      by (left; unfold TrampSysStmt.SYS_END, SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia).
    assert (TPG : 164 <= bv_unsigned (Z_to_bv 64 RATP)) by (rewrite TPR; unfold RATP; lia).
    pose proof (munch_refl (GW30 SPD) m2) as MU20. pose proof (wmono_refl psegsUS m2) as WM20.
    apply su30_s2.
    eapply (gcall30 _ _ TFPRES _ sy (ac_lo F) SPD m2 m2);
      [unfold SPD, SU_DS_FRAME, SU_TR_FRAME, ARM_STACK_SU in *; lia| unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia| exact SEP| exact TPG| exact SYS2
      | exact STK2| exact MI2| exact MU20| exact WM20|].
    intros ? ? ? ? ? ? ? ? ? ? ? ? ? ? m3 SC3 ST3 MI3 MU3 WM3.
    rewrite (ret_pc_even S30_RET_PRES) by (unfold S30_RET_PRES; cbn; lia). apply su30_s3.
    eapply (gcall30 _ _ TFSIZE _ sy (ac_lo F) SPD m2 m3);
      [unfold SPD, SU_DS_FRAME, SU_TR_FRAME, ARM_STACK_SU in *; lia| unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia| exact SEP| exact TPG| exact SC3
      | exact ST3| exact MI3| exact MU3| exact WM3|].
    clear SC3 ST3 MI3 MU3 WM3. intros ? ? ? ? ? ? ? ? ? ? ? ? ? ? m4 SC4 ST4 MI4 MU4 WM4.
    rewrite (ret_pc_even S30_RET_SIZE) by (unfold S30_RET_SIZE; cbn; lia).

    pose proof (wmono_trans psegsUS _ _ _ WM2 WM4) as WM14.
    assert (MUc : munch ([(SPD - 48, SPD)] ++ SU_A30_H.sys_winFU) m1 m4).
    { unfold SU_A30_H.sys_winFU, GW30 in *. cbn [app] in *.
      refine (munch_trans _ _ _ _ (munch_weaken _ _ _ _ _ MU2) (munch_weaken _ _ _ _ _ MU4)).
      - intros x Hx. cbn [outside app] in Hx |- *. destruct Hx as (X1 & X2 & X3 & X4 & _).
        split; [exact X1| split; [exact X2| split; [clear - X4 LR16; lia| exact I]]].
      - intros x Hx. cbn [outside app] in Hx |- *. destruct Hx as (X1 & X2 & X3 & X4 & _).
        split; [lia| split; [exact X2| exact I]]. }
    assert (OUTH : forall a, a < ATOP -> (a < AddrUS.img_lo \/ AddrUS.img_hi <= a) ->
              outside ([(SPD - 48, SPD)] ++ SU_A30_H.sys_winFU) a).
    { intros a H1 H2. unfold SU_A30_H.sys_winFU. cbn [outside app].
      unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, SU_SC_FILE, SPD, ARM_STACK_SU, SU_DS_FRAME in *.
      split; [lia| split; [lia| split; [lia| split; [lia| exact I]]]]. }
    assert (DJ4 : forall A n, A + n <= SPD - 48 \/ SPD <= A ->
                   A + n <= TrampSysStmt.PLAN_TAB AddrUS.d_fabsent \/ TrampSysStmt.SYS_END AddrUS.d_fabsent <= A ->
                   A + n <= RERRNO \/ RERRNO + 4 <= A -> A + n <= SU_SC_FILE \/ SU_SC_FILE + 65536 <= A ->
                   disjoint_from ([(SPD - 48, SPD)] ++ SU_A30_H.sys_winFU) A n).
    { intros A n H1 H2 H3 H4. unfold SU_A30_H.sys_winFU. cbn [disjoint_from app].
      split; [lia| split; [exact H2| split; [exact H3| split; [exact H4| exact I]]]]. }
    assert (STH4 : stk psegsUS m4 SPD (ac_sp F)).
    { eapply (stk_transport_disjoint psegsUS); [exact STH1| exact MUc| exact WM14|]. apply DJ4; unfold TrampSysStmt.PLAN_TAB,
        TrampSysStmt.SYS_END, RERRNO, SU_SC_FILE, SPD, ARM_STACK_SU, SU_DS_FRAME in *; lia. }
    assert (ST4' : stk psegsUS m4 (ac_lo F) (ac_sp F))
      by exact (stk_merge psegsUS m4 (ac_lo F) SPD (ac_sp F) ST4 STH4 ltac:(unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia)).
    assert (ERR4 : rw_cells psegsUS m4 RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d)))]).
    { eapply (rw_cells_transport psegsUS); [| exact MU4| exact WM4|].
      - eapply (rw_cells_transport psegsUS); [exact ERR1| exact MU2| exact WM2|].
        cbn [disjoint_from app cells_size csize].
        unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, SU_SC_FILE, SPD, ARM_STACK_SU, SU_DS_FRAME in *.
        split; [lia| split; [lia| split; [lia| exact I]]].
      - unfold GW30. cbn [disjoint_from cells_size csize].
        unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, SPD, ARM_STACK_SU, SU_DS_FRAME in *.
        split; [lia| split; [lia| exact I]]. }
    assert (V4 : VAT psegsUS m4 (ac_sp F + SU_V_OFF) c1).
    { unfold VAT in *. eapply (rw_cells_transport psegsUS); [exact V1'| exact MUc| exact WM14|].
      apply DJ4; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, SU_SC_FILE, SU_V_OFF, SPD, ARM_STACK_SU,
        SU_DS_FRAME in *; first [ rewrite vcells_size; lia | lia ]. }
    assert (SFR4 : rw_cells psegsUS m4 (SU_SC_FILE + Z.of_nat (Z.to_nat L)) [CB (65536 - Z.to_nat L) jR]).
    { assert (ZL : Z.of_nat (Z.to_nat L) = L) by (apply Z2Nat.id; lia).
      assert (ZR : Z.of_nat (cells_size [CB (65536 - Z.to_nat L) jR]) = 65536 - L).
      { cbn [cells_size csize]. rewrite Nat.add_0_r, Nat2Z.inj_sub by exact NLE. rewrite ZL. reflexivity. }
      eapply (rw_cells_transport psegsUS); [| exact MU4| exact WM4|].
      - eapply (rw_cells_transport psegsUS); [exact SFR| exact MU2| exact WM2|].
        rewrite ZR, ZL. cbn [disjoint_from app].
        unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, SU_SC_FILE, SPD, ARM_STACK_SU, SU_DS_FRAME in *.
        split; [lia| split; [lia| split; [lia| exact I]]].
      - rewrite ZR, ZL. unfold GW30. cbn [disjoint_from].
        unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, SU_SC_FILE, SPD, ARM_STACK_SU, SU_DS_FRAME in *.
        split; [lia| split; [lia| exact I]]. }
    assert (BF4 : rw_cells psegsUS m4 SU_SC_FILE [CB (Z.to_nat L) (map (Z_to_bv 8) bs)]).
    { eapply (rw_cells_transport psegsUS); [exact BF2| exact MU4| exact WM4|].
      cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by lia. unfold GW30. cbn [disjoint_from].
      unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, SU_SC_FILE, SPD, ARM_STACK_SU, SU_DS_FRAME in *.
      split; [lia| split; [lia| exact I]]. }
    assert (SBF4 : exists fb', rw_cells psegsUS m4 SU_SC_FILE [CB 65536 fb']).
    { assert (X : rw_cells psegsUS m4 SU_SC_FILE ([CB (Z.to_nat L) (map (Z_to_bv 8) bs)] ++ [CB (65536 - Z.to_nat L) jR])).
      { apply (proj2 (Startup_kit.rw_cells_app psegsUS _ _ _ _)). split; [exact BF4|]. cbn [cells_size csize].
        rewrite Nat.add_0_r. exact SFR4. }
      pose proof (rw_cells_merge psegsUS m4 SU_SC_FILE [] _ [] (ltac:(rewrite app_nil_r; exact X))) as Y.
      cbn [app cells_size csize] in Y. rewrite !Nat.add_0_r in Y.
      replace (Z.to_nat L + (65536 - Z.to_nat L))%nat with 65536%nat in Y
        by (rewrite Nat.add_comm, Nat.sub_add; [reflexivity| exact NLE]).
      eexists. exact Y. }
    assert (LR4 : librep m4 d1 (pws c1) LA1 LBL1).
    { assert (ZER : - 2 ^ 31 <= DslZlibS.zt_errno (d_t d) < 2 ^ 31).
      { rewrite <- DT1. destruct (LR_ZTINV _ _ _ _ _ LR1) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZER).
        exact ZER. }
      apply (LR_TSYS m1 m4 d1 d1 (pws c1) LA1 LBL1 sy (DslZlibS.zt_errno (d_t d)) LR1); try reflexivity; try exact ZER;
        try (rewrite DT1; unfold sy; symmetry; apply zt_same30).
      intros a Ha. apply MUc.
      assert (AR2 : 0 <= a < ATOP /\ (a < AddrUS.img_lo \/ AddrUS.img_hi <= a) \/ (PDSL_STATICS <= a < PDSL_STATICS + 88)).
      { destruct Ha as [(b & Hb & Hr)|[(b & Hb & Hr)|Hs]]; [left| left| right; exact Hs].
        - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP1
                        ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (R1 & _ & _ & R4 & R5).
          clear - Hr R1 R4 R5 AL. lia.
        - apply PA_fr_lib.In_lib_arena in Hb.
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP1
                        ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (R1 & _ & _ & R4 & R5).
          clear - Hr R1 R4 R5 AL. lia. }
      rewrite wa_unsigned by (unfold PDSL_STATICS in AR2; pose proof ATOP_hi as AH; clear - AR2 AH; lia).
      destruct AR2 as [[A1 A2]|A3]; [apply OUTH; clear - A1 A2; lia|].
      unfold SU_A30_H.sys_winFU. cbn [outside app].
      unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, SU_SC_FILE, PDSL_STATICS, SPD, ARM_STACK_SU,
        SU_DS_FRAME in *.
      split; [lia| split; [lia| split; [lia| split; [lia| exact I]]]]. }
    assert (MC4 : MemInvSUc librep hp F d1 st m4 c1).
    { eapply (SU_A30_H.minvc_sysFU librep hp F d1 d1 st m1 m4 [(SPD - 48, SPD)] c1 c1 LA1 LBL1 sy
                (DslZlibS.zt_errno (d_t d)) AOK NL1); try reflexivity.
      all: first [ exact MUc | exact WM14 | exact MI4 | exact ST4' | exact SC4 | exact ERR4 | exact SBF4 | exact V4 | exact LR4
                 | exact REL1 | exact WF1
                 | (rewrite DT1; unfold sy; symmetry; apply zt_same30)
                 | (unfold PA_fr_lib.wbelow; repeat constructor; cbn [fst snd];
                    unfold SPD, SU_V_OFF, ARM_STACK_SU, SU_DS_FRAME in *; lia)
                 | (match goal with |- ?G => idtac "MC4_LEFT" G end; fail 1) ]. }

    destruct (fget_facts30 sy rg bs WFS FG) as (RGL & ZLB & BYB).
    change (SysState.zmin (SysState.sysm_file_size sy) 16384) with L in RGL.
    rewrite <- ZLB.

    apply su30_s4. apply evt_done.
    set (pv := SysState.sysm_file_present sy). set (zv := SysState.sysm_file_size sy).
    assert (PVR : 0 <= pv <= 1) by exact (present_range30 sy).
    assert (PVR2 : -2^31 <= pv < 2^31) by (clear - PVR; lia).
    assert (OB1 : d_out_bytes d1 = d_out_bytes d) by exact FO1.
    assert (PC1 : d_pc d1 <= d_fe d1) by (pose proof (vw_cur _ WF1) as CUR1; clear - CUR1; lia).
    assert (SPD16 : SPD mod 16 = 0) by (unfold SPD, SU_DS_FRAME; rewrite Zminus_mod, A16; reflexivity).
    assert (SPDB : 0 <= SPD <= 2^64) by (unfold SPD, SU_DS_FRAME, SU_TR_FRAME, ARM_STACK_SU in *; lia).
    assert (DEPN : ac_lo F + SU_VNOTE_DEPTH <= SPD) by (unfold SPD, SU_VNOTE_DEPTH, ARM_STACK_SU in *; lia).
    assert (OBN1 : d_out_bytes d1 + 239 < 2^63) by (rewrite OB1; clear - RM3; lia).
    eapply implMD_bind.
    { eapply (NOTE librep hp LR_FRAME LR_VM TW F SPD d1 st m4 c1 SU_A30_note.ZF_fget30
                (SU_A30_note.fget30_line pv zv) (SU_A30_note.fget30_args pv zv) S30_FMT [] []);
        [ exact AOK
        | exact MC4
        | exact (rw_cells_nil30 m4 SPD SPDB)
        | unfold SPD, SU_DS_FRAME; cbn [cells_size Z.of_nat]; clear; lia
        | exact SPD16
        | unfold SPD; clear; lia
        | exact DEPN
        | cbn [u64s map app concat]; apply bytes_at_nil; exact SPDB
        | exact SU_A30_note.fget30_fmt_static
        | apply SU_A30_note.fget30_args_static; assumption
        | apply SU_A30_note.fget30_renders_args; assumption
        | apply SU_A30_note.fget30_fp_calls_args
        | apply SU_A30_note.fget30_line_len
        | apply SU_A30_note.fget30_line_bytes
        | unfold zlength; cbn [length Z.of_nat]; unfold SPD, SU_V_OFF, SU_DS_FRAME; clear; lia
        | exact OBN1
        | exact FRM ]. }
    cbv beta. intros [] d5 st5 ms5 PO5.
    destruct PO5 as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & FR5 & fc5 & m5 & -> & FRM5 & Ed5
                     & MC5 & _ & PR5 & MU5 & WM5).
    cbn [snd] in Ed5, MC5. subst d5.
    set (d5 := PA_model.vnote_d true (SU_A30_note.fget30_line pv zv) d1) in *.
    pose proof (SU_A30_note.fget30_line_len pv zv) as LL5.
    assert (MF5 : mf (0 + 1) d d5).
    { exact (mf_trans 0 1 d d1 d5 MF1 (PA_model.vnote_d_mf true (SU_A30_note.fget30_line pv zv) d1 (proj2 LL5) PC1)
                       ltac:(lia) ltac:(lia)). }
    assert (OB5 : d_out_bytes d5 <= d_out_bytes d + 239) by (pose proof (mf_out_bytes _ _ _ MF5) as X; clear - X; lia).
    assert (DI5 : dinv d5) by exact (PA_model.vnote_d_dinv true _ d1 (proj2 LL5) OBN1 DI1).
    rewrite (ret_pc_even S30_RET_NOTE) by (unfold S30_RET_NOTE; cbn; lia).

    apply PA_fr_lib.implM_prefix'.
    apply su30_s5. apply evt_done.
    assert (BF5 : rw_cells psegsUS m5 SU_SC_FILE [CB (Z.to_nat L) (map (Z_to_bv 8) bs)]).
    { eapply (rw_cells_transport psegsUS); [exact BF4| exact MU5| exact WM5|].
      cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by lia. unfold note_siteGSU.noteW_GSU. cbn [disjoint_from].
      unfold SU_SC_FILE, SU_V_OFF, SPD, ARM_STACK_SU, SU_DS_FRAME in *. repeat split; try exact I; lia. }
    assert (U5 : u8ro psegsUS m5 SU_SC_FILE (F_fmt_fp_lib.zb bs)).
    { unfold u8ro. pose proof (rw_cells_bytes_at psegsUS m5 SU_SC_FILE _ BF5) as X. cbn [cells_bytes cbytes] in X.
      rewrite app_nil_r in X. exact X. }
    assert (SCB : SU_SC_FILE + zlength bs < 2^64) by (rewrite ZLB, RGL; unfold SU_SC_FILE; clear - LR16; lia).
    assert (OBN5 : d_out_bytes d5 + 239 < 2^63) by (clear - OB5 RM3; lia).
    eapply implMD_bind.
    { eapply (REPORT librep hp LR_FRAME LR_VM TW F SPD d5 st5 m5 _ _ bs S30_REP SU_SC_FILE 0 []);
        first [ exact AOK| exact MC5| exact SPD16| exact FRM5 | exact BYB | exact U5 | exact (rw_cells_nil30 m5 SPD SPDB)
              | exact DEPN | exact SU_A30_note.rep30_static | exact SU_A30_note.rep30_len | exact SCB | exact OBN5
              | (unfold SPD, SU_DS_FRAME; cbn [cells_size Z.of_nat]; clear; lia)
              | (unfold SPD; clear; lia)
              | (clear; lia)
              | (unfold SU_SC_FILE; lia)
              | (match goal with |- ?G => idtac "S30_REP_LEFT" G end; fail 1) ]. }
    cbv beta. intros [] d6 st6 ms6 PO6.
    destruct PO6 as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & FR6 & fc6 & m6 & -> & FRM6 & Ed6
                     & MC6 & _ & PR6 & MU6 & WM6).
    cbn [snd] in Ed6, MC6. subst d6.
    lazymatch type of MC6 with MemInvSUc _ _ _ (PA_model.vnote_d true ?l6 _) _ _ _ => set (line6 := l6) in * end.
    assert (LL6 : zlength line6 <= 239) by (unfold line6, zlength; rewrite length_firstn; lia).
    set (d6 := PA_model.vnote_d true line6 d5) in *.
    assert (PC5 : d_pc d5 <= d_fe d5) by (pose proof (mf_pc _ _ _ MF5); pose proof (mf_fe _ _ _ MF5); lia).
    assert (MF6 : mf (0 + 1 + 1) d d6).
    { exact (mf_trans (0 + 1) 1 d d5 d6 MF5 (PA_model.vnote_d_mf true line6 d5 LL6 PC5) ltac:(clear; lia) ltac:(clear; lia)). }
    assert (DI6 : dinv d6) by exact (PA_model.vnote_d_dinv true line6 d5 LL6 OBN5 DI5).
    assert (PC6 : d_pc d6 <= d_fe d6) by (pose proof (mf_pc _ _ _ MF6); pose proof (mf_fe _ _ _ MF6); lia).
    rewrite (ret_pc_even S30_RET_REP) by (unfold S30_RET_REP; cbn; lia).

    assert (PRV4 : presSU F (winVSU F) m1 m4).
    { intros a Ha HC. split; [| intros X; apply WM14; exact X]. apply MUc. rewrite wa_unsigned by lia.
      unfold pclientSU in HC. destruct HC as [[H1 H2]|[(b & Hb & Hr)|[H1 H2]]].
      - unfold SU_A30_H.sys_winFU. cbn [outside app].
        unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, SU_SC_FILE, SPD, ARM_STACK_SU, SU_DS_FRAME in *.
        repeat split; try exact I; lia.
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP1 (in_or_app _ _ _ (or_introl Hb))) as (R1 & _ & _ & R4 & R5).
        apply OUTH; clear - Hr R1 R4 R5 AL; lia.
      - unfold SU_A30_H.sys_winFU. cbn [outside app]. unfold PRELRO_LO, GLOBALS_TOP in H1.
        repeat split; try exact I;
          first [ (unfold SPD, ARM_STACK_SU, SU_DS_FRAME in *; lia)
                | (intros X; apply H2; unfold plib_wSU; left;
                   unfold PLIB_W_LO, PLIB_W_HI, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, SU_SC_FILE in *; lia)
                | (intros X; apply H2; unfold plib_wSU; right; left; unfold ralloc_static; right; left; exact X)
                | (match goal with |- ?G => idtac "S30_PRV4_LEFT" G end; fail 1) ]. }
    assert (PRV6 : presSU F (winVSU F) m m6).
    { eapply PA_fr_lib.presSU_trans; [exact PR1|]. eapply PA_fr_lib.presSU_trans; [exact PRV4|].
      eapply PA_fr_lib.presSU_trans; [exact PR5| exact PR6]. }
    assert (LOC6 : GzLocaleP.LOCALE_OK psegsUS m6 (Z_to_bv 64 RATP)) by exact (LocalePresSU.LOCALE_OK_presSU F _ m m6 PRV6 LOC0).

    apply PA_fr_lib.implM_prefix'.
    apply su30_s6. apply evt_done.
    assert (BF6 : rw_cells psegsUS m6 SU_SC_FILE [CB (Z.to_nat L) (map (Z_to_bv 8) bs)]).
    { eapply (rw_cells_transport psegsUS); [exact BF5| exact MU6| exact WM6|].
      cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by lia. unfold note_siteGSU.noteW_GSU. cbn [disjoint_from].
      unfold SU_SC_FILE, SU_V_OFF, SPD, ARM_STACK_SU, SU_DS_FRAME in *. repeat split; try exact I; lia. }
    assert (BYT6 : bytes_at psegsUS m6 SU_SC_FILE (to_bytes bs)).
    { pose proof (rw_cells_bytes_at psegsUS m6 SU_SC_FILE _ BF6) as X. cbn [cells_bytes cbytes] in X.
      rewrite app_nil_r in X. exact X. }
    assert (DEPK : ac_lo F + keep_capSU.KEEP_CAP_DEPTH_SU GZCLOSE_STACK_SU <= SPD).
    { assert (ZA : ZALLOC_STACK < 40000) by (vm_compute; reflexivity).
      unfold keep_capSU.KEEP_CAP_DEPTH_SU, HPUT_DEPTH_SU, KILL_STACK_SU, GzCloseS.GZCLOSE_STACK_S in *.
      unfold SPD, ARM_STACK_SU, SU_DS_FRAME in *. lia. }
    assert (KINDR : kind = K_RAW \/ kind = K_ZBUF) by (unfold kind; destruct (Z.to_N b0 mod 2 =? 0)%N; [left| right]; reflexivity).
    assert (ZB65 : zlength bs <= 65536) by (rewrite ZLB, RGL; clear - LR16; lia).
    assert (RAK : bv_unsigned (Z_to_bv 64 S30_RET_KEEP) mod 2 = 0) by (vm_compute; reflexivity).
    assert (TK6 : d_alloc_n d6 + GzCloseM.GZCLOSE_TICKS_S < 2^31).
    { pose proof (mf_alloc_n _ _ _ MF6) as X. unfold GzCloseM.GZCLOSE_TICKS_S. clear - X RM2. lia. }
    eapply implMD_bind.
    { eapply (KEEPCAP KILLS HPUT KFILE LR_FRAME F d6 st6 m6 _ kind bs SPD []);
        first [ exact AOK| exact MC6| exact DI6| exact PC6| exact SPD16| exact FRM6 | exact BYB | exact BYT6
              | exact (rw_cells_nil30 m6 SPD SPDB) | exact DEPK | exact KINDR | exact ZB65 | exact RAK
              | exact LOC6 | exact TK6
              | (unfold SPD, SU_DS_FRAME; cbn [cells_size Z.of_nat]; clear; lia)
              | (unfold SPD; clear; lia)
              | (match goal with |- ?G => idtac "S30_KEEP_LEFT" G end; fail 1) ]. }
    cbv beta. intros [] d7 st7 ms7 PO7.
    destruct PO7 as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & FR7 & fc7 & m7 & c7 & -> & FRM7 & MC7
                     & _ & PR7 & DI7 & MF7).
    cbn [snd] in MC7, DI7, MF7.
    apply implMD_ret.
    rewrite (ret_pc_even S30_RET_KEEP) by (unfold S30_RET_KEEP; cbn; lia).
    apply su30_s7. apply evt_done.

    assert (PRV7 : presSU F (winVSU F) m m7) by (eapply PA_fr_lib.presSU_trans; [exact PRV6| exact PR7]).
    assert (SV7 : rw_cells psegsUS m7 (SPD + SU_DS_SAVES_OFF) (map C8 sv)).
    { eapply (rw_cells_presSU30 F (winVSU F)); [exact SV| exact PRV7| unfold SPD, SU_DS_SAVES_OFF; lia|].
      intros q Hq X. rewrite cells_size_map_C8_30, LSV in Hq. unfold winVSU, SU_V_OFF, SU_DS_SAVES_OFF, SPD, SU_DS_FRAME in *.
      lia. }
    assert (LOC7 : rw_cells psegsUS m7 SPD [CB 248 loc]).
    { eapply (rw_cells_presSU30 F (winVSU F)); [exact LOC| exact PRV7| lia|].
      intros q Hq X. cbn [cells_size csize Nat.add] in Hq. unfold winVSU, SU_V_OFF, SPD, SU_DS_FRAME in *. lia. }
    assert (PRA7 : presSU F (winArmSU F) m m7) by (eapply presSU_monoG; [exact PRV7| intros q X; left; exact X]).
    assert (MFA : mf (0 + 1 + 1 + GZCLOSE_TICKS_S) d d7).
    { eapply mf_trans; [exact MF6| exact MF7| lia| unfold GZCLOSE_TICKS_S; lia]. }
    unfold arm_postSU.
    do 31 eexists. split; [reflexivity|].
    split; [exact FRM7|]. split; [unfold DSL_OK; lia|].
    split; [eexists; exact MC7|].
    split; [exact SV7|]. split; [exact LOC7|]. split; [exact PRA7|].
    eapply mf_arm_frame; [exact MFA| unfold ARM_OUT_MAX, ARM_NOTES_MAX, GZCLOSE_TICKS_S; lia].
  Qed.

  Theorem SU_A30_proof : SU_A30.SU_A30_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using BKK30S BK30S GZS_LE HPUT KEEPCAP KFILE KILLS LR_FRAME LR_TSYS LR_ZTINV LR_VM NOTE REPORT TFGET TFPRES TFSIZE TW Z30S.
    unfold SU_A30.SU_A30_stmt. eapply arm_stmtSUxB_of0; [exact fget_SU_core | exact BK30S | exact BKK30S].
  Qed.
End SU30.
