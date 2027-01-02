(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS SysState SysStateBody.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP TrampSysStmtSU LawTsysSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require U_slot_forget_SU U_slot_forget_SU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_printf_iface.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep VmCells DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import HclearListS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudLift BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require towrite_proof_r2 towrite_proof_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require hget0_siteSU hgetN_siteSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib PA_model minvc_sysSU P_fr_td LR_FD_RANGE_lawSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A34_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A34.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import note_siteGSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
 
 
Definition FMT_closeSU : list Z := str "fd_close fd=%d rc=%d err=%d" ++ [10; 0].
Definition close_lineSU (fd r e : Z) : list Z :=
  s"fd_close fd=" ++ sdecZ fd ++ s" rc=" ++ sdecZ r ++ s" err=" ++ sdecZ e ++ [10].
Lemma line_closeSU : forall fd r e, -2^31 <= fd < 2^31 -> -2^31 <= r < 2^31 -> -2^31 <= e < 2^31 ->
  renders FMT_closeSU [PA_i fd; PA_i r; PA_i e] (close_lineSU fd r e).
Proof. intros fd r e R1 R2 R3. unfold FMT_closeSU, close_lineSU. pp_line. Qed.
Lemma close_lineSU_len : forall fd r e, 1 <= zlength (close_lineSU fd r e) <= 239.
Proof.
  intros fd r e. unfold close_lineSU, zlength. cbv delta [DslBytes.byte].
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.sdecZ_length fd) as L1.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.sdecZ_length r) as L2.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.sdecZ_length e) as L3.
  cbv delta [DslBytes.byte] in L1, L2, L3.
  generalize dependent (sdecZ fd). generalize dependent (sdecZ r). generalize dependent (sdecZ e). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma close_lineSU_bytes : forall fd r e, Forall (fun ch => 0 <= ch < 256) (close_lineSU fd r e).
Proof.
  intros. unfold close_lineSU.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

 
 
 
Lemma close_reU : forall s fd r e s', SysState.sysm_close s 0 fd = (r, e, s') ->
  (r = 0 /\ e = 0) \/ (r = -1 /\ e = SysState.EBADF).
Proof.
  intros s fd r e s' H. unfold SysState.sysm_close in H.
  destruct (SysState.desc_of s fd); injection H as <- <- _; auto.
Qed.

Lemma zle_splitU : forall a b v, 0 <= v ->
  Z_to_le_bytes (a + b) v = Z_to_le_bytes a v ++ Z_to_le_bytes b (Z.shiftr v (8 * Z.of_nat a)).
Proof.
  induction a as [|a IH]; intros b v Hv.
  - cbn [Nat.add Z_to_le_bytes app]. rewrite Z.shiftr_0_r. reflexivity.
  - cbn [Nat.add Z_to_le_bytes app]. rewrite IH by (apply Z.shiftr_nonneg; lia). rewrite Z.shiftr_shiftr by lia.
    replace (8 * Z.of_nat (S a)) with (8 + 8 * Z.of_nat a) by lia. reflexivity.
Qed.

Lemma c8_c4c4U : forall (m : mem) A n, 0 <= n < 2^32 ->
  rw_cells psegsUS m A [C8 (Z_to_bv 64 n)] -> rw_cells psegsUS m A [C4 (Z_to_bv 64 n); C4 (Z_to_bv 64 0)].
Proof.
  intros m A n R [[Hwf Hb] Hw]. split; [split|].
  - cbn. tauto.
  - cbn [cells_bytes cbytes] in *. rewrite app_nil_r in *. rewrite !le4_Z_to_bv. rewrite le8_Z_to_bv in Hb.
    replace (Z_to_le_bytes 8 n) with (Z_to_le_bytes 4 n ++ Z_to_le_bytes 4 0) in Hb; [exact Hb|].
    change 8%nat with (4 + 4)%nat. rewrite zle_splitU by lia. f_equal. f_equal.
    rewrite Z.shiftr_div_pow2 by lia. change (8 * Z.of_nat 4) with 32. symmetry. apply Z.div_small. lia.
  - cbn [cells_size csize] in *. exact Hw.
Qed.

Lemma mf_tU34 : forall (d : DS) t, d_pc d <= d_fe d -> mf 0 d (sd_t d t).
Proof. intros d t P. destruct d. constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity. Qed.
Lemma mf_hU34 : forall (d : DS) hs, d_pc d <= d_fe d -> mf 0 d (sd_h d hs).
Proof. intros d hs P. destruct d. constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity. Qed.
Lemma mf_sd_pcU34 : forall (d : DS) x, d_pc d <= x <= d_fe d -> mf 0 d (sd_pc d x).
Proof. intros d x R. destruct d; constructor; cbn in *; try reflexivity; try lia; try (exists []; reflexivity). Qed.
Lemma vm_rel_tU34 : forall hp PAY CFG (d : DS) c t, vm_rel hp PAY CFG d c -> vm_rel hp PAY CFG (sd_t d t) c.
Proof. intros hp PAY CFG d c t R. destruct d. exact R. Qed.
Lemma vm_wf_tU34 : forall (d : DS) t, vm_wf d -> vm_wf (sd_t d t).
Proof. intros d t W. destruct d. destruct W. constructor; cbn in *; assumption. Qed.
Lemma sd_h_sameU34 : forall (d : DS), sd_h d (d_h d) = d.
Proof. intros d. destruct d. reflexivity. Qed.
Lemma cs_mapC8_34 : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|w l IH]; [reflexivity| cbn [map cells_size csize length]; rewrite IH; lia]. Qed.

 
Lemma stk_over_cellsU : forall (m m' : mem) lo hi A cs,
  stk psegsUS m lo hi -> lo <= A -> A + Z.of_nat (cells_size cs) <= hi ->
  munch [(A, A + Z.of_nat (cells_size cs))] m m' -> wmono psegsUS m m' -> rw_cells psegsUS m' A cs ->
  stk psegsUS m' lo hi.
Proof.
  intros m m' lo hi A cs ST L H MU WM C.
  destruct (stk_split psegsUS m lo A hi ST ltac:(lia)) as [S1 S23].
  destruct (stk_split psegsUS m A (A + Z.of_nat (cells_size cs)) hi S23 ltac:(lia)) as [_ S3].
  assert (S1' : stk psegsUS m' lo A)
    by (eapply (stk_transport_disjoint psegsUS); [exact S1| exact MU| exact WM| cbn; split; [lia| exact I]]).
  assert (S3' : stk psegsUS m' (A + Z.of_nat (cells_size cs)) hi)
    by (eapply (stk_transport_disjoint psegsUS); [exact S3| exact MU| exact WM| cbn; split; [lia| exact I]]).
  pose proof (stk_of_rw_cells psegsUS m' A cs C) as S2.
  exact (stk_merge psegsUS m' lo A hi S1' (stk_merge psegsUS m' A _ hi S2 S3' ltac:(lia)) ltac:(lia)).
Qed.

 
Definition ff_matchU (kind : Z) (same : DslZlibS.zobj -> bool) (e : handle DslZlibS.zobj) : bool :=
  (h_kind e =? kind) && (match h_p e with Some o => same o | None => false end).
Lemma forget_first_noneU : forall kind same hs,
  (forall j, (j < length hs)%nat -> ff_matchU kind same (nth j hs h_empty) = false) -> DslZlibS.forget_first kind same hs = hs.
Proof.
  intros kind same. induction hs as [|e hs IH]; intros H; [reflexivity|]. cbn [DslZlibS.forget_first].
  pose proof (H 0%nat ltac:(cbn; lia)) as H0. cbn [nth] in H0. unfold ff_matchU in H0. rewrite H0.
  f_equal. apply IH. intros j Hj. apply (H (S j)). cbn. lia.
Qed.
Lemma forget_first_atU : forall kind same hs i, (i < length hs)%nat ->
  (forall j, (j < i)%nat -> ff_matchU kind same (nth j hs h_empty) = false) -> ff_matchU kind same (nth i hs h_empty) = true ->
  DslZlibS.forget_first kind same hs = set_nth i hs h_empty.
Proof.
  intros kind same. induction hs as [|e hs IH]; intros i L H Hi; [cbn in L; lia|].
  destruct i as [|i]; cbn [DslZlibS.forget_first set_nth].
  - cbn [nth] in Hi. unfold ff_matchU in Hi. rewrite Hi. reflexivity.
  - pose proof (H 0%nat ltac:(lia)) as H0. cbn [nth] in H0. unfold ff_matchU in H0. rewrite H0.
    f_equal. apply IH; [cbn in L; lia| |].
    + intros j Hj. apply (H (S j)). lia.
    + exact Hi.
Qed.

Section Pres34.
  Context {rc : runConstT}.
   
  Lemma presSU_of_munch_out34 : forall F (Wn : Z -> Prop) W (m m' : mem), munch W m m' -> wmono psegsUS m m' ->
    (forall a, 0 <= a < 2^64 -> pclientSU F Wn a -> outside W a) -> presSU F Wn m m'.
  Proof using.
    intros F Wn W m m' MU WM H a Ha HC. split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia. exact (H a Ha HC).
  Qed.
  Lemma presSU_mono34 : forall F (W W' : Z -> Prop) m m', (forall a, W a -> W' a) -> presSU F W m m' -> presSU F W' m m'.
  Proof using.
    intros F W W' m m' HW P a Ha HC. apply P; [exact Ha|].
    unfold pclientSU in *. destruct HC as [[H1 H2]|[H|H]]; [left; split; [exact H1| intros X; apply H2, HW, X]| right; left; exact H| right; right; exact H].
  Qed.
End Pres34.

Section Arm34SU.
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
  Variable librep    : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp        : option DslZlibS.zobj -> Z -> Prop.

  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
  Hypothesis LR_KINDS : LR_KINDS_lawSU gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawSU hp.
  Hypothesis LR_TSYS : LawTsysSU.LR_TSYS_lawSU librep.
  Hypothesis LR_CLEAR : LR_CLEAR_lawSU librep.
  Hypothesis LR_HP_NONE : LR_HP_NONE_lawSU hp.
  Hypothesis LR_FD : LR_FD_RANGE_lawSU.LR_FD_RANGE_lawSU librep.
  Hypothesis NOTE : note_siteGSU_stmt.
  Hypothesis TCLOSE : TrampSysStmtSU.tramp_sysm_closeSU_stmt.
  Hypothesis HGETN : hgetN_siteSU.hgetN_siteSU_stmt.
  Hypothesis Z34S : zstepS 34%N = SysArmsS.op_fd_close ps_so set_so_ps.
  Hypothesis BK34S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 34%N.
  Hypothesis BKK34S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 34%N.

   
  Theorem su34_core : arm_stmtSUx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 34%N.
  Proof using LR_CLEAR LR_FD LR_FRAME LR_HP_NONE LR_HP_NZ LR_KINDS LR_TSYS LR_VM NOTE TCLOSE HGETN Z34S.
    unfold arm_stmtSUx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MC] DI ROOM NB0 LSV SV LOC -> -> FC FSZ GR XK.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in RM2, RM3.
    set (SPD := ac_sp F - SU_DS_FRAME) in *.
    assert (ESPD : SPD + 352 = ac_sp F) by (subst SPD; unfold SU_DS_FRAME; lia).
    assert (ALS' : ac_lo F + 65536 <= SPD) by exact ALS.
    cbn [dtD_step zlib_targetSP zlib_targetS zlib_targetS_e]. unfold z_stepS.
    change ((34 =? 27)%N) with false. change ((28 <=? 34)%N) with true. cbv iota.
    apply PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    rewrite (proj2 (Z.ltb_ge _ _) (proj1 (FSZ ltac:(lia)))).
    rewrite Z34S. unfold SysArmsS.op_fd_close.
    rewrite <- S34_ENTRY_arm. unfold wz in *.
    assert (ND : (SU_VNOTE_DEPTH <=? 65536) = true) by (vm_compute; reflexivity). apply Z.leb_le in ND.
    assert (SPD16 : SPD mod 16 = 0) by (unfold SPD, SU_DS_FRAME; clear - A16; rewrite Zminus_mod, A16; reflexivity).
    assert (SA8 : (SPD + 128) mod 8 = 0) by (clear - SPD16; Z.div_mod_to_equations; lia).
    assert (VA8 : (ac_sp F + SU_V_OFF) mod 8 = 0) by (unfold SU_V_OFF; clear - A16; Z.div_mod_to_equations; lia).
    assert (PC0 : d_pc d <= d_fe d) by exact RM1.
     
    destruct (proj1 (MemInvSUc_NL librep hp F d st m c) MC) as (LA & LBL & NL & LR).
    pose proof NL as (V & REL & WF & CH & SCR & HP & CBK & AEF & SO & PAY & CFG & IB1 & IB2 & IB3
                      & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & GZB).
    assert (SPDR : bv_unsigned (Z_to_bv 64 SPD) = SPD) by (apply unsigned_lit; unfold SU_TR_FRAME in AAB; lia).
    assert (TPR : bv_unsigned (Z_to_bv 64 RATP) = RATP) by (apply unsigned_lit; unfold RATP; lia).
     
    pose proof (rw_cells_split_CB psegsUS m SPD [] 248 loc [] [128; 8; 112]%nat LOC ltac:(reflexivity)) as LS.
    cbn [mk_CB_cells app] in LS.
    lazymatch type of LS with rw_cells _ _ _ (Cells.CB _ ?b0 :: Cells.CB _ ?b1 :: Cells.CB _ ?b2 :: _) =>
      set (l0 := b0) in LS; set (j8 := b1) in LS; set (l2 := b2) in LS
    | ?T => idtac "SU34_LS" T; fail 1 end.
    change (rw_cells psegsUS m SPD ([CB 128 l0] ++ CB (8 * 1) j8 :: [CB 112 l2])) in LS.
    pose proof (rw_cells_cb_wordsSU m SPD [CB 128 l0] 1 j8 [CB 112 l2] LS) as LS2. clear LS.
    cbn [zcells zjunks app map] in LS2.
    lazymatch type of LS2 with rw_cells _ _ _ (_ :: C8 ?w0 :: _) => set (u := w0) in LS2 end.
    pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) LS2) as [L0 LS3]. cbn [cells_size csize Nat.add] in LS3. clear LS2.
    pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) LS3) as [U0 L2]. cbn [cells_size csize Nat.add] in L2. clear LS3.
    replace (SPD + Z.of_nat 128) with (SPD + 128) in U0 by lia.
    replace (SPD + Z.of_nat 128 + Z.of_nat 8) with (SPD + 136) in L2 by lia.
     
    apply PA_fr_lib.implM_prefix'.
    assert (SPB : AddrUS.img_hi <= SPD /\ SPD + 352 < 2^64 /\ SPD + 352 <= 2^47)
      by (unfold SU_TR_FRAME, ARM_STACK_SU, SU_DS_FRAME in *; lia).
    eapply (su34_s0 _ SPD m FR fc u); [apply SPB| lia| exact U0| exact MEMI|].
    intros m1 U1 MU1 WM1 MI1.
    assert (ST1 : stk psegsUS m1 (ac_lo F) (ac_sp F)).
    { eapply (stk_over_cellsU m m1 _ _ (SPD + 128) [C8 (Z_to_bv 64 0)]); [exact ST| lia| cbn; lia| | exact WM1| exact U1].
      cbn [cells_size csize]. replace (SPD + 128 + Z.of_nat 8) with (SPD + 136) by lia. exact MU1. }
    assert (V1 : VAT psegsUS m1 (ac_sp F + SU_V_OFF) c).
    { unfold VAT in *. eapply (rw_cells_transport psegsUS); [exact V| exact MU1| exact WM1|].
      cbn [disjoint_from]. unfold SU_V_OFF. split; [lia| exact I]. }
    assert (MC1 : MemInvSUc librep hp F d st m1 c).
    { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d d st m m1 [(SPD + 128, SPD + 136)] c c);
        try reflexivity;
        first [ exact AOK| exact MC| exact MU1| exact WM1| exact MI1| exact ST1| exact V1| exact REL| exact WF
              | apply Z.le_refl
              | (unfold PA_fr_lib.wbelow; repeat constructor; cbn [fst snd]; unfold SU_V_OFF; lia) ]. }
    apply evt_done.
     
    eapply implMD_bind.
    { unfold hget0_siteSU.SU_DSL_HGET0 in *.
      eapply (HGETN gz_defrep gz_infrep gz_rhinv gz_whinv librep hp LR_FRAME LR_VM LR_KINDS LR_HP_NZ F d st m1 c K_FD
                SPD (SPD + 128) (Z_to_bv 64 0));
        first [ exact AOK| exact MC1| exact U1| exact SA8| (cbn; tauto)
              | (unfold SU_DS_FRAME, SU_DS_SAVES_OFF in *; lia)
              | (match goal with |- ?G => idtac "SU34_HG_LEFT" G end; fail 1) ]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (y1 & y11 & y12 & y13 & y14 & y15 & m2 & -> & -> & ED & MC2 & A0R & FOUND & MU2 & WM2 & PR2).
    cbn [snd] in ED, MC2. cbn [fst] in A0R, FOUND. subst d2.
    rewrite (ret_pc_even S34_RET_HGET) by (unfold S34_RET_HGET; cbn; lia).
    unfold wz in *.
    set (pc1 := if d_pc d <? d_fe d then d_pc d + 1 else d_pc d) in *.
    assert (PCB : d_pc d <= pc1 <= d_fe d) by (unfold pc1; destruct (Z.ltb_spec (d_pc d) (d_fe d)); lia).
    set (d2 := sd_pc d pc1) in *.
    set (c2 := set_pc c pc1) in *.
    assert (DH2 : d_h d2 = d_h d) by (unfold d2; destruct d; reflexivity).
    assert (PC2 : d_pc d2 <= d_fe d2) by (unfold d2; destruct d; cbn in *; lia).
    assert (SV2 : rw_cells psegsUS m2 (SPD + SU_DS_SAVES_OFF) (map C8 sv)).
    { eapply (rw_cells_transport psegsUS); [| exact MU2| exact WM2|].
      - eapply (rw_cells_transport psegsUS); [exact SV| exact MU1| exact WM1|].
        cbn [disjoint_from]. rewrite cs_mapC8_34, LSV. unfold SU_DS_SAVES_OFF. split; [lia| exact I].
      - rewrite cs_mapC8_34, LSV. cbn [disjoint_from]. unfold SU_V_OFF, SU_DS_SAVES_OFF.
        split; [lia| split; [lia| split; [lia| exact I]]]. }
    assert (L02 : rw_cells psegsUS m2 SPD [CB 128 l0]).
    { eapply (rw_cells_transport psegsUS); [| exact MU2| exact WM2|].
      - eapply (rw_cells_transport psegsUS); [exact L0| exact MU1| exact WM1| cbn; split; [lia| exact I]].
      - cbn [disjoint_from cells_size csize]. unfold SU_V_OFF. split; [lia| split; [lia| split; [lia| exact I]]]. }
    assert (L22 : rw_cells psegsUS m2 (SPD + 136) [CB 112 l2]).
    { eapply (rw_cells_transport psegsUS); [| exact MU2| exact WM2|].
      - eapply (rw_cells_transport psegsUS); [exact L2| exact MU1| exact WM1| cbn; split; [lia| exact I]].
      - cbn [disjoint_from cells_size csize]. unfold SU_V_OFF. split; [lia| split; [lia| split; [lia| exact I]]]. }
    assert (PR012 : presSU F (winArmSU F) m m2).
    { eapply PA_fr_lib.presSU_trans; [| exact PR2].
      apply (presSU_of_munch_out34 F _ _ m m1 MU1 WM1). intros a Ha HC. cbn [outside].
      unfold pclientSU in HC. destruct HC as [[H1 H2]|[(b & Hb & Hr)|[H1 H2]]].
      - split; [| exact I]. intros X. apply H2. right. unfold winDSU, SU_DS_SAVES_OFF. fold SPD. lia.
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (R1 & _ & _ & R4 & R5).
        split; [lia| exact I].
      - split; [| exact I]. unfold PRELRO_LO, GLOBALS_TOP in H1. lia. }
    assert (MF2 : mf 0 d d2) by (apply mf_sd_pcU34; exact PCB).
    destruct w as [[slot e]|].
    2: {  
      cbv iota. apply implMD_ret.
      apply su34_skip. apply evt_done.
      assert (LOC2 : exists loc', rw_cells psegsUS m2 SPD [CB 248 loc']).
      { assert (X : rw_cells psegsUS m2 SPD ([CB 128 l0] ++ [C8 (Z_to_bv 64 0)] ++ [CB 112 l2])).
        { apply (proj2 (rw_cells_app psegsUS _ _ _ _)). split; [exact L02|]. cbn [cells_size csize Nat.add].
          apply (proj2 (rw_cells_app psegsUS _ _ _ _)).
          replace (SPD + Z.of_nat 128) with (SPD + 128) by lia. split; [exact FOUND|].
          cbn [cells_size csize Nat.add]. replace (SPD + 128 + Z.of_nat 8) with (SPD + 136) by lia. exact L22. }
        pose proof (rw_cells_merge psegsUS m2 SPD [] _ [] (ltac:(rewrite app_nil_r; exact X))) as Y.
        cbn [app cells_size csize Nat.add] in Y. eexists. exact Y. }
      destruct LOC2 as (loc' & LOC2).
      unfold arm_postSU. cbv beta iota.
      do 31 eexists. split; [reflexivity|].
      split; [exact FC|]. split; [unfold DSL_SKIP; lia|].
      split; [eexists; exact MC2|].
      split; [exact SV2|]. split; [exact LOC2|]. split; [exact PR012|].
      eapply mf_arm_frame; [exact MF2| first [ (vm_compute; discriminate) | (unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia) ]]. }
     
    destruct FOUND as (SL & EE & HK & HPN & HPA & P0 & U2).
    cbn [fst] in A0R |- *.
    set (pv := nthN slot (pws c) 0) in *.
    destruct (proj1 (MemInvSUc_NL librep hp F d2 st m2 c2) MC2) as (LA2 & LBL2 & NL2 & LR2).
    pose proof NL2 as (V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & CB2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32
                       & ERR2 & UP2 & UR2 & SYS2 & SB2 & MEMI2 & ST2 & AUX2 & GZB2).
    pose proof WF2 as WF20. destruct WF20 as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ WHL2 _ _ _ _ _].
    assert (PWS2 : pws c2 = pws c) by reflexivity.
    destruct (LR_KINDS m2 d2 (pws c2) LA2 LBL2 LR2) as (KE & KG & KFD).
    assert (EN : nthN slot (d_h d2) h_empty = e) by (rewrite DH2; symmetry; exact EE).
    assert (EIN : In e (d_h d2)).
    { rewrite <- EN. rewrite nthN_nth. apply nth_In. rewrite WHL2. lia. }
    pose proof (KE e EIN) as (_ & _ & _ & _ & _ & _ & _ & KFDe).
    destruct (proj1 KFDe HK) as (fd & HPF).
    pose proof (KFD slot fd SL ltac:(rewrite EN; exact HPF)) as (PSF & HNF).
    rewrite EN in HNF. rewrite PWS2 in PSF.
    assert (PV : pv = fd + 1) by exact PSF.
    pose proof (LR_FD m2 d2 (pws c2) LA2 LBL2 slot fd LR2 ltac:(rewrite EN; exact HPF)) as FDR.
    unfold SysState.FD_BASE, SysState.NFD in FDR.
     
    rewrite HPF. cbv iota. rewrite HNF.
    apply PA_fr_lib.implMD_pure_bind. cbn [fst snd]. cbv beta.
    destruct (SysState.sysm_close (DslZlibS.zt_sys (d_t d2)) 0 fd) as [[r e'] s'] eqn:CL.
    pose proof (close_reU _ _ _ _ _ CL) as RE.
    assert (RR : r = 0 \/ r = -1) by (destruct RE as [[-> _]|[-> _]]; auto).
    assert (ER : 0 <= e' < 2^31) by (destruct RE as [[_ ->]|[_ ->]]; unfold SysState.EBADF; lia).
    assert (EEQ : (if r =? 0 then 0 else e') = e') by (destruct RE as [[-> ->]|[-> ->]]; reflexivity).
    apply PA_fr_lib.implMD_modify_bind.
    set (d3 := sd_t d2 (DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d2) s') e')).
    apply PA_fr_lib.implMD_modify_bind.
    set (d4 := sd_h d3 (DslZlibS.forget_fd fd (d_h d3))).
     
    pose proof (c8_c4c4U m2 (SPD + 128) fd ltac:(lia) ltac:(rewrite <- HNF; exact U2)) as U2'.
    apply PA_fr_lib.implM_prefix'.
    eapply (su34_s1 _ SPD pv fd m2 FR fc (Z_to_bv 64 (DslZlibS.zt_errno (d_t d2))) (Z_to_bv 64 0));
      [lia| lia| lia| lia| exact ERR2| exact U2'| exact MEMI2|].
    intros m3 E3 MU3 WM3 MI3.
    destruct (stk_split psegsUS m2 (ac_lo F) SPD (ac_sp F) ST2 ltac:(lia)) as [STL2 STH2].
    assert (DE : forall A n, A + n <= RERRNO \/ RERRNO + 4 <= A -> disjoint_from [(RERRNO, RERRNO + 4)] A n).
    { intros A n H. cbn [disjoint_from]. split; [lia| exact I]. }
    assert (STL3 : stk psegsUS m3 (ac_lo F) SPD).
    { eapply (stk_transport_disjoint psegsUS); [exact STL2| exact MU3| exact WM3|]. apply DE. unfold RERRNO. lia. }
    assert (SYS3 : TrampSysStmtSU.sys_cells m3 (DslZlibS.zt_sys (d_t d2))).
    { eapply SysCellsP.sys_cells_magree; [exact (DrvAgree.magree_of_munch psegsUS _ m2 m3 MU3 WM3)| | exact SYS2].
      intros a Ha. cbn [outside]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO in *. split; [lia| exact I]. }
    assert (EA : errno_addr (Z_to_bv 64 RATP) = RERRNO).
    { first [unfold errno_addr| idtac]. rewrite (unsigned_lit RATP) by (unfold RATP; lia). unfold RATP, RERRNO.
      reflexivity. }
    eapply evt_cut.
    { pose proof TCLOSE as G.
      unfold TrampSysStmtSU.tramp_sysm_closeSU_stmt, TrampSysStmt.tramp_sysm_close_stmt in G.
      lazymatch goal with
      | |- evt _ _ (MS (mkR ?ra ?sp ?gp ?tp ?t0 ?t1 ?t2 ?s0 ?s1 ?a0 ?a1 ?a2 ?a3 ?a4 ?a5 ?a6 ?a7
                         ?s2 ?s3 ?s4 ?s5 ?s6 ?s7 ?s8 ?s9 ?s10 ?s11 ?t3 ?t4 ?t5 ?t6) ?FR0 _ ?fc0 None ?mm _) =>
          specialize (G ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                        FR0 fc0 mm (DslZlibS.zt_sys (d_t d2)) (Z_to_bv 64 0) fd (ac_lo F))
      end.
      change (bv_unsigned (Z_to_bv 64 0)) with 0 in G. rewrite CL in G. apply G.
      - unfold TrampSysStmt.sys_pre. rewrite SPDR, TPR.
        refine (conj SYS3 (conj STL3 (conj _ (conj MI3 (conj _ _))))).
        + lia.
        + unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END. lia.
        + unfold RATP. lia.
      - unfold TrampSysStmt.errno_pre. rewrite EA, SPDR.
        refine (conj E3 (conj _ _)); unfold RERRNO, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia.
      - reflexivity.
      - lia. }
    cbv beta. intros ms4 (z5 & z6 & z7 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31 & m4
                          & -> & MU4 & WM4 & MI4 & STK4 & SYS4 & ERR4).
    rewrite (ret_pc_even S34_RET_CLOSE) by (unfold S34_RET_CLOSE; cbn; lia).
    rewrite SPDR in MU4, STK4. rewrite EA in ERR4. unfold TrampSysStmt.errno_ivl in MU4. rewrite EA in MU4.
    pose proof (wmono_trans psegsUS _ _ _ WM3 WM4) as WM34.
     
    assert (OUTH : forall a, a < ATOP -> (a < AddrUS.img_lo \/ AddrUS.img_hi <= a) ->
              outside [(SPD - 16, SPD);
                       (TrampSysStmt.PLAN_TAB AddrUS.d_fabsent, TrampSysStmt.SYS_END AddrUS.d_fabsent);
                       (RERRNO, RERRNO + 4)] a).
    { intros a H1 H2. cbn [outside]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO.
      split; [lia| split; [lia| split; [lia| exact I]]]. }
    assert (MUc : munch ([(SPD - 16, SPD)] ++ minvc_sysSU.sys_winSU) m2 m4).
    { unfold minvc_sysSU.sys_winSU. cbn [app].
      refine (munch_trans _ _ _ _ (munch_weaken _ _ _ _ _ MU3) (munch_weaken _ _ _ _ _ MU4)).
      - intros x Hx. cbn [outside app] in Hx |- *. destruct Hx as (X1 & X2 & X3 & _). split; [exact X3| exact I].
      - intros x Hx. cbn [outside app] in Hx |- *. destruct Hx as (X1 & X2 & X3 & _).
        split; [lia| split; [exact X2| split; [exact X3| exact I]]]. }
    assert (STH4 : stk psegsUS m4 SPD (ac_sp F)).
    { eapply (stk_transport_disjoint psegsUS); [exact STH2| exact MUc| exact WM34|].
      unfold minvc_sysSU.sys_winSU. cbn [disjoint_from app]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO.
      split; [lia| split; [lia| split; [lia| exact I]]]. }
    assert (ST4 : stk psegsUS m4 (ac_lo F) (ac_sp F)) by exact (stk_merge psegsUS m4 (ac_lo F) SPD (ac_sp F) STK4 STH4 ltac:(lia)).
    assert (V4 : VAT psegsUS m4 (ac_sp F + SU_V_OFF) c2).
    { unfold VAT in *. eapply (rw_cells_transport psegsUS); [exact V2| exact MUc| exact WM34|].
      unfold minvc_sysSU.sys_winSU. cbn [disjoint_from app]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, SU_V_OFF.
      split; [lia| split; [lia| split; [lia| exact I]]]. }
    assert (LR4 : librep m4 d3 (pws c2) LA2 LBL2).
    { apply (LR_TSYS m2 m4 d2 d3 (pws c2) LA2 LBL2 s' e' LR2); try reflexivity.
      intros a Ha. apply MUc.
        assert (AR : 0 <= a < ATOP /\ (a < AddrUS.img_lo \/ AddrUS.img_hi <= a) \/ (PDSL_STATICS <= a < PDSL_STATICS + 88)).
        { destruct Ha as [(b & Hb & Hr)|[(b & Hb & Hr)|Hs]]; [left| left| right; exact Hs].
          - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2
                          ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (R1 & _ & _ & R4 & R5). lia.
          - apply PA_fr_lib.In_lib_arena in Hb.
            pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2
                          ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (R1 & _ & _ & R4 & R5). lia. }
        rewrite wa_unsigned by (unfold PDSL_STATICS in AR; lia).
        unfold minvc_sysSU.sys_winSU. cbn [app].
        destruct AR as [[A1 A2]|A3]; [apply OUTH; lia|].
        cbn [outside]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, PDSL_STATICS in *.
        split; [lia| split; [lia| split; [lia| exact I]]]. clear - ER; lia. }
    assert (MC4 : MemInvSUc librep hp F d3 st m4 c2).
    { eapply (minvc_sysSU.minvc_sysSU librep hp F d2 d3 st m2 m4 [(SPD - 16, SPD)] c2 c2 LA2 LBL2 s' e' AOK NL2);
        try reflexivity.
      all: first [ exact MUc | exact WM34 | exact MI4 | exact ST4 | exact SYS4 | exact ERR4 | exact V4 | exact LR4
                 | exact (vm_rel_tU34 hp _ _ d2 c2 _ REL2) | exact (vm_wf_tU34 d2 _ WF2)
                 | (unfold PA_fr_lib.wbelow; repeat constructor; cbn [fst snd]; unfold SU_V_OFF; lia) ]. }
     
    assert (DJ4 : forall A n, SPD <= A -> A + n <= ac_sp F ->
               disjoint_from ([(SPD - 16, SPD)] ++ minvc_sysSU.sys_winSU) A n).
    { intros A n H1 H2. unfold minvc_sysSU.sys_winSU. cbn [disjoint_from app].
      unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO. split; [lia| split; [lia| split; [lia| exact I]]]. }
    assert (U4 : rw_cells psegsUS m4 (SPD + 128) [C4 (Z_to_bv 64 fd); C4 (Z_to_bv 64 0)]).
    { eapply (rw_cells_transport psegsUS); [exact U2'| exact MUc| exact WM34|]. apply DJ4; cbn; lia. }
    assert (SV4 : rw_cells psegsUS m4 (SPD + SU_DS_SAVES_OFF) (map C8 sv)).
    { eapply (rw_cells_transport psegsUS); [exact SV2| exact MUc| exact WM34|].
      rewrite cs_mapC8_34, LSV. apply DJ4; unfold SU_DS_SAVES_OFF; lia. }
    assert (L04 : rw_cells psegsUS m4 SPD [CB 128 l0]).
    { eapply (rw_cells_transport psegsUS); [exact L02| exact MUc| exact WM34|]. apply DJ4; cbn; lia. }
    assert (L24 : rw_cells psegsUS m4 (SPD + 136) [CB 112 l2]).
    { eapply (rw_cells_transport psegsUS); [exact L22| exact MUc| exact WM34|]. apply DJ4; cbn; lia. }
    assert (PR24 : presSU F (winArmSU F) m2 m4).
    { apply (presSU_of_munch_out34 F _ _ m2 m4 MUc WM34). intros a Ha HC.
      unfold minvc_sysSU.sys_winSU. cbn [app].
      unfold pclientSU in HC. destruct HC as [[H1 H2]|[(b & Hb & Hr)|[H1 H2]]].
      - cbn [outside]. fold SPD in H1. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO in *.
        split; [lia| split; [lia| split; [lia| exact I]]].
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 (in_or_app _ _ _ (or_introl Hb))) as (R1 & _ & _ & R4 & R5).
        apply OUTH; lia.
      - cbn [outside]. unfold PRELRO_LO, GLOBALS_TOP in H1.
        split; [lia|]. split.
        + intros X. apply H2. unfold plib_wSU. left.
          unfold PLIB_W_LO, PLIB_W_HI, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in *. lia.
        + split; [| exact I]. intros X. apply H2. unfold plib_wSU. right; left. unfold ralloc_static. right; left. exact X. }
    assert (PC3 : d_pc d3 <= d_fe d3) by (unfold d3; destruct d2; cbn in *; lia).
    assert (MF3 : mf 0 d2 d3) by (apply mf_tU34; exact PC2).
    assert (DH3 : d_h d3 = d_h d2) by (unfold d3; destruct d2; reflexivity).
    assert (PC4 : d_pc d4 <= d_fe d4) by (unfold d4; destruct d3; cbn in *; lia).
    assert (MF4 : mf (0 + (0 + 0)) d d4).
    { eapply mf_trans; [exact MF2| eapply mf_trans; [exact MF3| apply mf_hU34; exact PC3| lia| lia]| lia| lia]. }
    assert (OB4 : d_out_bytes d4 = d_out_bytes d) by (unfold d4, d3, d2; destruct d; reflexivity).
     
    assert (WFC : vmc_wf c2).
    { pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 ltac:(apply in_or_app; left; exact INB)) as BR.
      unfold rblock_range in BR.
      pose proof (vw_prog_len _ WF2) as WPL2. pose proof (vw_cfg_len _ WF2) as WCL2.
      eapply (PA_fr_lib.vm_rel_wf hp (ac_pay F) (ac_cfg F) d2 c2 REL2 WF2).
      all: first [ (clear - IB12 IB22 IB32 BR WPL2 WCL2 AL ALO; unfold zlength in *; lia) | (unfold zlength in *; lia) | idtac ].
      - pose proof (PA_fr_lib.arena_head_range st _ m2 _ _ _ CH2 HP2
                      ltac:(intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb)) as HR.
        first [ (clear - HR; unfold zlength in *; lia) | lia ].
      - exact (proj1 (PA_fr_lib.VAT_lengths _ _ _ V2)). }
    assert (HL2 : length (mv_h c2) = 16%nat) by exact (wf_h_len c2 WFC).
    assert (MATCH : forall j, (j < 16)%nat -> ff_matchU K_FD (DslZlibS.same_fd fd) (nth j (d_h d3) h_empty) = true ->
                     U_slot_forget_SU.slot_is (mv_h c2) (Z.of_nat j) 6 pv).
    { intros j Hj FM. rewrite DH3 in FM. unfold ff_matchU in FM. apply andb_prop in FM as [FK FS].
      apply Z.eqb_eq in FK.
      destruct (h_p (nth j (d_h d2) h_empty)) as [o|] eqn:HO; [| discriminate].
      destruct o; cbn [DslZlibS.same_fd] in FS; try discriminate. apply Z.eqb_eq in FS. subst fd0.
      assert (HOj : h_p (nthN (N.of_nat j) (d_h d2) h_empty) = Some (DslZlibS.ZO_fd fd))
        by (rewrite nthN_nth, Nat2N.id; exact HO).
      pose proof (KFD (N.of_nat j) fd ltac:(lia) HOj) as (PSj & _).
      destruct (P_fr_td.slot_facts gz_defrep gz_infrep gz_rhinv gz_whinv librep hp LR_KINDS F d2 c2 m2 (pws c2) LA2 LBL2
                  (Z.of_nat j) REL2 WF2 LR2 ltac:(lia))
        as (kd & p & n & NTH & EKD & _ & _ & _ & _ & _ & _ & _).
      rewrite Nat2Z.id in NTH. exists n. rewrite Nat2Z.id. rewrite NTH.
      replace (Z.to_N (Z.of_nat j)) with (N.of_nat j) in EKD by lia.
      rewrite nthN_nth, Nat2N.id in EKD. rewrite <- EKD in FK.
      pose proof (P_fr_td.pws_nthN c2 (Z.of_nat j) kd p n ltac:(lia) ltac:(rewrite Nat2Z.id; exact NTH)) as PP.
      replace (Z.to_N (Z.of_nat j)) with (N.of_nat j) in PP by lia. rewrite PP in PSj. unfold K_FD in FK.
      rewrite FK, PSj, PV. reflexivity. }
    assert (MATCHR : forall i, 0 <= i < 16 -> U_slot_forget_SU.slot_is (mv_h c2) i 6 pv ->
                      ff_matchU K_FD (DslZlibS.same_fd fd) (nth (Z.to_nat i) (d_h d3) h_empty) = true).
    { intros i IR (n & NTH). rewrite DH3.
      destruct (P_fr_td.slot_facts gz_defrep gz_infrep gz_rhinv gz_whinv librep hp LR_KINDS F d2 c2 m2 (pws c2) LA2 LBL2
                  i REL2 WF2 LR2 IR)
        as (kd & p & n' & NTH' & EKD & _ & _ & _ & _ & _ & _ & _).
      rewrite NTH in NTH'. injection NTH' as <- <- <-.
      rewrite nthN_nth in EKD. replace (N.to_nat (Z.to_N i)) with (Z.to_nat i) in EKD by lia.
      set (ei := nth (Z.to_nat i) (d_h d2) h_empty) in *.
      assert (EIi : In ei (d_h d2)) by (unfold ei; apply nth_In; rewrite WHL2; lia).
      pose proof (KE ei EIi) as (_ & _ & _ & _ & _ & _ & _ & KFDi).
      destruct (proj1 KFDi ltac:(unfold K_FD; lia)) as (fdi & HPi).
      assert (HPi' : h_p (nthN (Z.to_N i) (d_h d2) h_empty) = Some (DslZlibS.ZO_fd fdi))
        by (rewrite nthN_nth; replace (N.to_nat (Z.to_N i)) with (Z.to_nat i) by lia; exact HPi).
      pose proof (KFD (Z.to_N i) fdi ltac:(lia) HPi') as (PSi & _).
      pose proof (P_fr_td.pws_nthN c2 i 6 pv n ltac:(lia) NTH) as PP. rewrite PP in PSi.
      unfold ff_matchU. rewrite HPi. cbn [DslZlibS.same_fd]. rewrite <- EKD.
      apply andb_true_intro. split; apply Z.eqb_eq; unfold K_FD; lia. }
    match goal with |- evt _ ?QQ _ => set (QQ0 := QQ) end.
    set (frame := [CB 128 l0; C4 (Z_to_bv 64 fd); C4 (Z_to_bv 64 0); CB 112 l2] ++ map C8 sv).
    assert (FRS : Z.of_nat (cells_size frame) = SU_DS_FRAME).
    { subst frame. rewrite cells_size_app, cs_mapC8_34, LSV. cbn [cells_size csize]. unfold SU_DS_FRAME. lia. }
     
    assert (TAIL : forall (mX : mem) (cX : vmc) (w5 w6 w7 w9 w10 w11 w12 w13 w14 w15 w16 w17 : word),
      MemInvSUc librep hp F d4 st mX cX ->
      rw_cells psegsUS mX (SPD + 128) [C4 (Z_to_bv 64 fd); C4 (Z_to_bv 64 0)] ->
      rw_cells psegsUS mX (SPD + SU_DS_SAVES_OFF) (map C8 sv) ->
      rw_cells psegsUS mX SPD [CB 128 l0] -> rw_cells psegsUS mX (SPD + 136) [CB 112 l2] ->
      presSU F (winArmSU F) m mX ->
      evt psegsUS QQ0 (MS (mkR (Z_to_bv 64 S34_RET_FORGET) (Z_to_bv 64 SPD) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)
                           w5 w6 w7 (Z_to_bv 64 (ac_sp F + SU_V_OFF)) w9 w10 w11 w12 w13 w14 w15 w16 w17
                           (Z_to_bv 64 r) (Z_to_bv 64 (if r =? 0 then 0 else e'))
                           s4 s5 s6 s7 s8 s9 s10 s11 z28 z29 z30 z31)
                      FR (Z_to_bv 64 S34_RET_FORGET) fc None mX (seg_rom psegsUS))).
    { intros mX cX w5 w6 w7 w9 w10 w11 w12 w13 w14 w15 w16 w17 MCX UX SVX L0X L2X PRX. unfold QQ0.
      eapply (su34_s4 _ SPD fd mX FR fc (Z_to_bv 64 0)); [lia| lia| lia| exact UX|].
      apply evt_done.
      rewrite EEQ.
      change (s"fd_close fd=" ++ sdecZ fd ++ s" rc=" ++ sdecZ r ++ s" err=" ++ sdecZ e' ++ [10]) with (close_lineSU fd r e').
      assert (FRMX : rw_cells psegsUS mX SPD frame).
      { subst frame. change ([CB 128 l0; C4 (Z_to_bv 64 fd); C4 (Z_to_bv 64 0); CB 112 l2] ++ map C8 sv)
          with ([CB 128 l0] ++ ([C4 (Z_to_bv 64 fd); C4 (Z_to_bv 64 0)] ++ ([CB 112 l2] ++ map C8 sv))).
        apply (proj2 (rw_cells_app psegsUS _ _ _ _)). split; [exact L0X|]. cbn [cells_size csize Nat.add].
        replace (SPD + Z.of_nat 128) with (SPD + 128) by lia.
        apply (proj2 (rw_cells_app psegsUS _ _ _ _)). split; [exact UX|]. cbn [cells_size csize Nat.add].
        replace (SPD + 128 + Z.of_nat 8) with (SPD + 136) by lia.
        apply (proj2 (rw_cells_app psegsUS _ _ _ _)). split; [exact L2X|]. cbn [cells_size csize Nat.add].
        replace (SPD + 136 + Z.of_nat 112) with (SPD + SU_DS_SAVES_OFF) by (unfold SU_DS_SAVES_OFF; lia). exact SVX. }
      eapply implMD_bind.
      { eapply (NOTE librep hp LR_FRAME LR_VM OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.towrite_proof_r2_proof.towrite_proof_r2
                  F SPD d4 st mX cX FMT_closeSU (close_lineSU fd r e')
                  [PA_i fd; PA_i r; PA_i e'] S34_FMT [] frame);
          [ exact AOK
          | exact MCX
          | exact FRMX
          | rewrite FRS; unfold SU_DS_FRAME in *; lia
          | exact SPD16
          | unfold SU_DS_FRAME in *; lia
          | unfold SU_DS_FRAME in *; lia
          | cbn [u64s map app concat]; apply bytes_at_nil; unfold SU_TR_FRAME in AAB; lia
          | vm_compute; reflexivity
          | cbn [Pf_iface.args_static Pf_iface.arg_static app];
            split; [apply SU_A15_lib.arg_i_ofSU; lia|];
            split; [apply SU_A15_lib.arg_i_ofSU; destruct RR as [-> | ->]; lia|];
            split; [apply SU_A15_lib.arg_i_ofSU; lia| exact I]
          | apply line_closeSU; destruct RR as [-> | ->]; lia
          | vm_compute; reflexivity
          | apply close_lineSU_len
          | apply close_lineSU_bytes
          | unfold zlength; cbn [length Z.of_nat]; unfold SU_V_OFF; lia
          | rewrite OB4; lia
          | exact FC ]. }
      cbv beta. intros [] d6 st6 ms6 PO6.
      destruct PO6 as (o0 & o1 & o2 & p0 & p1' & p2' & p3' & p4' & p5' & p6' & p7' & o3 & o4 & o5 & o6 & FR6 & fc6 & m6 & -> & FC6 & Ed6
                       & MC6 & FRM6 & PR6 & MU6 & WM6).
      cbn [snd] in Ed6. subst d6. cbn [snd] in MC6.
      apply implMD_ret.
      rewrite (ret_pc_even S34_RET_NOTE) by (unfold S34_RET_NOTE; cbn; lia).
      eapply (su34_s5 _ r m6 FR6 fc6); [exact RR|].
      apply evt_done.
       
      subst frame. change ([CB 128 l0; C4 (Z_to_bv 64 fd); C4 (Z_to_bv 64 0); CB 112 l2] ++ map C8 sv)
        with (([CB 128 l0] ++ [C4 (Z_to_bv 64 fd); C4 (Z_to_bv 64 0)] ++ [CB 112 l2]) ++ map C8 sv) in FRM6.
      pose proof (proj1 (rw_cells_app psegsUS _ _ _ _) FRM6) as [LOW6 SV6]. cbn [app cells_size csize Nat.add] in SV6.
      replace (SPD + Z.of_nat 248) with (SPD + SU_DS_SAVES_OFF) in SV6 by (unfold SU_DS_SAVES_OFF; lia).
      assert (LOC6 : exists loc', rw_cells psegsUS m6 SPD [CB 248 loc']).
      { pose proof (rw_cells_merge psegsUS m6 SPD [] _ [] (ltac:(rewrite app_nil_r; exact LOW6))) as X.
        cbn [app cells_size csize Nat.add] in X. eexists. exact X. }
      destruct LOC6 as (loc' & LOC6).
      assert (PRA6 : presSU F (winArmSU F) m m6).
      { eapply PA_fr_lib.presSU_trans; [exact PRX|]. eapply presSU_mono34; [| exact PR6]. intros q X; left; exact X. }
      pose proof (close_lineSU_len fd r e') as LL.
      assert (MF6 : mf (0 + (0 + 0) + 1) d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true (close_lineSU fd r e') d4)).
      { eapply mf_trans; [exact MF4| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d_mf; [lia| exact PC4]| lia| lia]. }
      unfold arm_postSU. cbv beta iota.
      do 31 eexists. split; [destruct RR as [-> | ->]; reflexivity|].
      split; [exact FC6|]. split; [destruct (r =? 0); unfold DSL_OK, DSL_LIBERR; lia|].
      split; [eexists; exact MC6|].
      split; [exact SV6|]. split; [exact LOC6|]. split; [exact PRA6|].
      eapply mf_arm_frame; [exact MF6| first [ (vm_compute; discriminate) | (unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia) ]]. }
     
    assert (ERR4' : rw_cells psegsUS m4 RERRNO [C4 (Z_to_bv 64 e')]) by exact ERR4.
    eapply (su34_s2 _ (ac_sp F + SU_V_OFF) pv r e' m4 FR fc); [exact RR| exact ER| exact ERR4'|].
    eapply (U_slot_forget_SU_proof.U_slot_forget_SU_proof _ (ac_sp F + SU_V_OFF) 6 pv c2 m4 FR fc);
      [ exact V4| exact WFC| exact VA8| unfold SU_V_OFF; lia| unfold VSIZE, SU_V_OFF, SU_TR_FRAME in *; lia
      | exact MI4| lia| lia| |].
    -  
      intros NOM y10 y13' y14' y15' y16 y17 y5 y6.
      rewrite (ret_pc_even S34_RET_FORGET) by (unfold S34_RET_FORGET; cbn; lia).
      assert (FFN : DslZlibS.forget_fd fd (d_h d3) = d_h d3).
      { unfold DslZlibS.forget_fd. apply forget_first_noneU. intros j Hj.
        destruct (ff_matchU K_FD (DslZlibS.same_fd fd) (nth j (d_h d3) h_empty)) eqn:FM; [exfalso| reflexivity].
        rewrite DH3, WHL2 in Hj.
        apply (NOM (Z.of_nat j)); [lia|]. apply MATCH; [exact Hj| exact FM]. }
      assert (D43 : d4 = d3) by (unfold d4; rewrite FFN; apply sd_h_sameU34).
      apply (TAIL m4 c2); [rewrite D43; exact MC4| exact U4| exact SV4| exact L04| exact L24|].
      eapply PA_fr_lib.presSU_trans; [exact PR012| exact PR24].
    -  
      intros i IR SI FIRST m5 y10 y13' y14' y15' y16 y17 y5 y6 V5 MU5 WM5 MI5.
      rewrite (ret_pc_even S34_RET_FORGET) by (unfold S34_RET_FORGET; cbn; lia).
      assert (FFA : DslZlibS.forget_fd fd (d_h d3) = set_nth (Z.to_nat i) (d_h d3) h_empty).
      { unfold DslZlibS.forget_fd. apply forget_first_atU.
        - rewrite DH3, WHL2. lia.
        - intros j Hj. destruct (ff_matchU K_FD (DslZlibS.same_fd fd) (nth j (d_h d3) h_empty)) eqn:FM; [exfalso| reflexivity].
          apply (FIRST (Z.of_nat j)); [lia|]. apply MATCH; [lia| exact FM].
        - exact (MATCHR i IR SI). }
      assert (D4 : d4 = hclr (Z.to_N i) d3).
      { unfold d4, hclr. rewrite FFA, set_nthN_set_nth. f_equal. f_equal. lia. }
      set (c5 := set_h c2 (hclear_list (mv_h c2) (Z.to_nat i))) in *.
      assert (V5' : VAT psegsUS m5 (ac_sp F + SU_V_OFF) c5) by exact V5.
      destruct (proj1 (MemInvSUc_NL librep hp F d3 st m4 c2) MC4) as (LA4 & LBL4 & NL4 & LR4b).
      pose proof NL4 as (V4b & REL4 & WF4 & CH4 & SCR4 & HP4 & CB4 & AEF4 & SO4 & PAY4 & CFG4 & IB14 & IB24 & IB34
                         & ERR4b & UP4 & UR4 & SYS4b & SB4 & MEMI4 & ST4b & AUX4 & GZB4).
      assert (WB5 : PA_fr_lib.wbelow [(ac_sp F + SU_V_OFF + VH_OFF + 24 * i, ac_sp F + SU_V_OFF + VH_OFF + 24 * i + 24)]
                      (ac_lo F) (ac_sp F + SU_V_OFF + 648))
        by (unfold PA_fr_lib.wbelow; repeat constructor; cbn; unfold SU_V_OFF, VH_OFF; lia).
      assert (ST5 : stk psegsUS m5 (ac_lo F) (ac_sp F)).
      { eapply (stk_transport_disjoint psegsUS); [exact ST4| exact MU5| exact WM5| cbn; unfold SU_V_OFF, VH_OFF; split; [lia| exact I]]. }
      assert (REL5 : vm_rel hp (ac_pay F) (ac_cfg F) (hclr (Z.to_N i) d3) c5).
      { subst c5. unfold hclr. pose proof REL4 as RRl. unfold vm_rel in RRl |- *. PA_fr_lib.dvcbn_in RRl. PA_fr_lib.dvcbn.
        vmcbn_in RRl. vmcbn.
        repeat match type of RRl with _ /\ _ => destruct RRl as [? RRl] end.
        repeat (split; [first [assumption| reflexivity]|]); try (split; [| split; [assumption| assumption]]).
        rewrite set_nthN_set_nth. replace (N.to_nat (Z.to_N i)) with (Z.to_nat i) by lia.
        apply (P_fr_td.hs_rel_clear hp LR_HP_NONE); [assumption| rewrite HL2; lia]. }
      assert (PWS5 : pws c5 = set_nthN (Z.to_N i) (pws c2) 0).
      { subst c5. rewrite (P_fr_td.pws_hclear c2 (Z.to_nat i) ltac:(rewrite HL2; lia)), set_nthN_set_nth.
        f_equal. lia. }
      assert (NLP : lib_payload (h_p (nthN (Z.to_N i) (d_h d3) h_empty)) = false).
      { pose proof (MATCHR i IR SI) as FM. unfold ff_matchU in FM. rewrite nthN_nth.
        replace (N.to_nat (Z.to_N i)) with (Z.to_nat i) by lia.
        destruct (h_p (nth (Z.to_nat i) (d_h d3) h_empty)) as [o|]; [| reflexivity].
        destruct o; cbn [DslZlibS.same_fd] in FM; rewrite ?andb_false_r in FM; try discriminate; reflexivity. }
      pose proof (P_fr_td.minv_reframe_clear librep hp LR_FRAME LR_CLEAR F d3 (Z.to_N i) st m4 m5
                    [(ac_sp F + SU_V_OFF + VH_OFF + 24 * i, ac_sp F + SU_V_OFF + VH_OFF + 24 * i + 24)] c2 c5 LA4 LBL4
                    V4b REL4 WF4 CH4 SCR4 HP4 CB4 LR4b AEF4 SO4 PAY4 CFG4 IB14 IB24 IB34 ERR4b UP4 UR4 SYS4b SB4 AUX4 GZB4 AOK
                    IB34 ltac:(unfold zlength in *; lia) (PA_fr_lib.arena_chain_blocks_of _ _ _ _ CH4) NLP
                    MU5 WM5 WB5 MI5 ST5 V5' REL5 eq_refl PWS5 ltac:(rewrite HL2; lia)) as MS5.
      destruct MS5 as (c5' & MC5).
      rewrite <- D4 in MC5.
      assert (DJ5 : forall A n, A + n <= ac_sp F + SU_V_OFF + VH_OFF \/ ac_sp F + SU_V_OFF + 648 <= A ->
                 disjoint_from [(ac_sp F + SU_V_OFF + VH_OFF + 24 * i, ac_sp F + SU_V_OFF + VH_OFF + 24 * i + 24)] A n).
      { intros A n H. cbn [disjoint_from]. unfold SU_V_OFF, VH_OFF in *. split; [lia| exact I]. }
      apply (TAIL m5 c5'); [exact MC5| | | | |].
      + eapply (rw_cells_transport psegsUS); [exact U4| exact MU5| exact WM5| apply DJ5; cbn; unfold SU_V_OFF, VH_OFF; lia].
      + eapply (rw_cells_transport psegsUS); [exact SV4| exact MU5| exact WM5|].
        rewrite cs_mapC8_34, LSV. apply DJ5. unfold SU_V_OFF, VH_OFF, SU_DS_SAVES_OFF. lia.
      + eapply (rw_cells_transport psegsUS); [exact L04| exact MU5| exact WM5| apply DJ5; cbn; unfold SU_V_OFF, VH_OFF; lia].
      + eapply (rw_cells_transport psegsUS); [exact L24| exact MU5| exact WM5| apply DJ5; cbn; unfold SU_V_OFF, VH_OFF; lia].
      + eapply PA_fr_lib.presSU_trans; [eapply PA_fr_lib.presSU_trans; [exact PR012| exact PR24]|].
        apply (presSU_of_munch_out34 F _ _ m4 m5 MU5 WM5). intros a Ha HC. cbn [outside].
        unfold pclientSU in HC. destruct HC as [[H1 H2]|[(b & Hb & Hr)|[H1 H2]]].
        * split; [| exact I]. intros X. apply H2. left. unfold winVSU, SU_V_OFF, VH_OFF in *. lia.
        * pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP4 (in_or_app _ _ _ (or_introl Hb))) as (R1 & _ & _ & R4 & R5).
          split; [unfold SU_V_OFF, VH_OFF in *; lia| exact I].
        * split; [| exact I]. unfold PRELRO_LO, GLOBALS_TOP, SU_V_OFF, VH_OFF in *. lia.
  Qed.

   
  Theorem SU_A34_proof : SU_A34.SU_A34_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using BK34S BKK34S HGETN LR_CLEAR LR_FD LR_FRAME LR_HP_NONE LR_HP_NZ LR_KINDS LR_TSYS LR_VM NOTE TCLOSE Z34S.
    unfold SU_A34.SU_A34_stmt.
    eapply arm_stmtSUxB_of0; [exact su34_core | exact BK34S | exact BKK34S].
  Qed.
End Arm34SU.
