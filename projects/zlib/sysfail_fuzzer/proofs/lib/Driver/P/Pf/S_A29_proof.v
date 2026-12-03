(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_convs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP TrampSysStmt TrampSysStmtS SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require F_tramp_sysm_file_set F_tramp_sysm_file_digest.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep VmCells DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudLift BlkLift ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_printf_iface Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_fr_lib PA_model minvc_sysS minvc_sysF P_aflag PA_lib TakeModelS P_stage PA_stageS P_u16_u64 PA_mut.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require P_take_S P_take_S_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import GzqArmLibP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require note_siteGS hgetN_siteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_A29_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A29.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmBudS LawTsysS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
 
 
Lemma u8_model29 : forall (d : DS) c, mv_pc c = d_pc d -> mv_frame_end c = d_fe d ->
  Forall (fun b => 0 <= b < 256) (d_prog d) -> 0 <= d_pc d ->
  P_aflag.u8_val c (to_bytes (d_prog d)) = (if d_fe d <=? d_pc d then 0 else znth (d_prog d) (d_pc d)).
Proof.
  intros d c E1 E2 BY P0. unfold P_aflag.u8_val. rewrite E1, E2.
  destruct (Z.ltb_spec (d_pc d) (d_fe d)) as [LT|GE].
  - rewrite (proj2 (Z.leb_gt (d_fe d) (d_pc d)) LT). apply PA_fr_lib.zbyte_at_to_bytes; assumption.
  - rewrite (proj2 (Z.leb_le (d_fe d) (d_pc d)) GE). reflexivity.
Qed.
Lemma u8_pc_model29 : forall (d : DS) c, mv_pc c = d_pc d -> mv_frame_end c = d_fe d ->
  P_aflag.u8_pc c = (if d_fe d <=? d_pc d then d_pc d else d_pc d + 1).
Proof.
  intros d c E1 E2. unfold P_aflag.u8_pc. rewrite E1, E2.
  destruct (Z.ltb_spec (d_pc d) (d_fe d)) as [LT|GE];
    [rewrite (proj2 (Z.leb_gt (d_fe d) (d_pc d)) LT)| rewrite (proj2 (Z.leb_le (d_fe d) (d_pc d)) GE)]; reflexivity.
Qed.
Lemma sd_pc_same29 : forall (d : DS), sd_pc d (d_pc d) = d.
Proof. intros d. destruct d. reflexivity. Qed.
Lemma vm_rel_sd_pc29 : forall hp PAY CFG (d : DS) c x, vm_rel hp PAY CFG d c -> vm_rel hp PAY CFG (sd_pc d x) (set_pc c x).
Proof. intros hp PAY CFG d c x R. destruct d. unfold vm_rel in *. cbn in *. tauto. Qed.
Lemma vm_wf_sd_pc29 : forall (d : DS) x, vm_wf d -> d_op_off d <= x <= d_fe d -> vm_wf (sd_pc d x).
Proof. intros d x W R. destruct d. destruct W. constructor; cbn in *; try assumption; lia. Qed.
Lemma dinv_sd_pc29 : forall (d : DS) x, dinv d -> d_op_off d <= x <= d_fe d -> dinv (sd_pc d x).
Proof.
  intros d x DI R. pose proof (vm_wf_sd_pc29 d x (di_wf d DI) R) as W'.
  destruct d. destruct DI. constructor; cbn in *; assumption.
Qed.

 
Lemma presS_of_munch_out29 : forall F (Wn : Z -> Prop) W (m m' : word -> option byte), munch W m m' -> wmono psegsS m m' ->
  (forall a, 0 <= a < 2^64 -> pclientS F Wn a -> outside W a) -> presS F Wn m m'.
Proof.
  intros F Wn W m m' MU WM H a Ha HC. split; [| intros X; apply WM; exact X].
  apply MU. rewrite wa_unsigned by lia. exact (H a Ha HC).
Qed.
Lemma vm_rel_t29 : forall hp PAY CFG (d : DS) c t, vm_rel hp PAY CFG d c -> vm_rel hp PAY CFG (sd_t d t) c.
Proof. intros hp PAY CFG d c t R. destruct d. exact R. Qed.
Lemma vm_wf_t29 : forall (d : DS) t, vm_wf d -> vm_wf (sd_t d t).
Proof. intros d t W. destruct d. destruct W. constructor; cbn in *; assumption. Qed.
Lemma mf_t29 : forall (d : DS) t, d_pc d <= d_fe d -> mf 0 d (sd_t d t).
Proof. intros d t P. destruct d. constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity. Qed.
Lemma mf_refl29 : forall (d : DS), d_pc d <= d_fe d -> mf 0 d d.
Proof.
  intros d P. assert (E : sd_t d (d_t d) = d) by (destruct d; reflexivity).
  pose proof (mf_t29 d (d_t d) P) as M. rewrite E in M. exact M.
Qed.
Lemma zt_errno_same29 : forall (t : DslZlibS.zt) s',
  DslZlibS.zt_set_errno (DslZlibS.zt_set_sys t s') (DslZlibS.zt_errno t) = DslZlibS.zt_set_sys t s'.
Proof. intros t s'. destruct t. reflexivity. Qed.
Lemma bytes_at_nil29 : forall m A, 0 <= A <= 2^64 -> bytes_at psegsS m A [].
Proof.
  intros m A R. cbn. split; [lia|]. split; [cbn [length Z.of_nat]; lia|].
  intros i Hi. exfalso. cbn [length] in Hi. lia.
Qed.
Lemma to_bytes_unsigned29 : forall l, Forall (fun b => 0 <= b < 256) l -> map bv_unsigned (to_bytes l) = l.
Proof.
  induction l as [|x l IH]; intros H; [reflexivity|].
  apply Forall_cons_iff in H as [Hx Hl]. unfold to_bytes in *. cbn [map].
  rewrite IH by exact Hl. f_equal.
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256. apply Z.mod_small. exact Hx.
Qed.

 
 
 
Definition FMT_fsetS : list Z := str "file_set src=%u size=%lu h=%016llx" ++ [10; 0].
Definition fset_lineS (src n h : Z) : list Z :=
  s"file_set src=" ++ udecZ src ++ s" size=" ++ udecZ n ++ s" h=" ++ hex16 h ++ [10].
Lemma x16_open29 : forall h, 0 <= h < 2^64 ->
  concat (if 16 <=? zlength (Printf_model.hex_digits 32 h) + (if h =? 0 then 1 else 0) then []
          else [zrepeat 48 (16 - (zlength (Printf_model.hex_digits 32 h) + (if h =? 0 then 1 else 0)))])
  ++ concat (if h =? 0 then [[48]] else []) ++ Printf_model.hex_digits 32 h = hex16 h.
Proof.
  intros h H. rewrite <- (Printf_convs.concat_x16_pieces h H). unfold Printf_convs.x16_pieces. cbv zeta.
  cbn [app concat]. rewrite !concat_app. cbn [concat]. rewrite app_nil_r. reflexivity.
Qed.
Lemma line_fsetS : forall src n h, 0 <= src < 2^32 -> 0 <= n < 2^64 -> 0 <= h < 2^64 ->
  renders FMT_fsetS [PA_u src; PA_lu n; PA_lu h] (fset_lineS src n h).
Proof.
  intros src n h R1 R2 R3. unfold FMT_fsetS, fset_lineS. pp_line.
  rewrite (x16_open29 h R3). reflexivity.
Qed.
Lemma hex_aux_len29 : forall k v acc, length (DslBytes.hex_aux k v acc) = (k + length acc)%nat.
Proof. induction k as [|k IH]; intros v acc; cbn [DslBytes.hex_aux]; [reflexivity|]. rewrite IH. cbn [length]. lia. Qed.
Lemma fset_lineS_len : forall src n h, 1 <= zlength (fset_lineS src n h) <= 239.
Proof.
  intros src n h. pose proof (PA_model.udecZ_length src) as L1. pose proof (PA_model.udecZ_length n) as L2.
  assert (L3 : length (hex16 h) = 16%nat) by (unfold hex16; rewrite hex_aux_len29; reflexivity).
  unfold fset_lineS, zlength. cbv delta [DslBytes.byte] in *.
  generalize dependent (udecZ src). generalize dependent (udecZ n). generalize dependent (hex16 h). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma fset_lineS_bytes : forall src n h, Forall (fun ch => 0 <= ch < 256) (fset_lineS src n h).
Proof.
  intros. unfold fset_lineS.
  repeat first [apply bytes_ok_udecZ| apply bytes_ok_hex16| apply bytes_ok_s| apply bytes_ok_nil
               | apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.
Lemma arg_u_small29 : forall u, 0 <= u < 2^32 -> Pf_iface.arg_static (Z_to_bv 64 u) (PA_u u).
Proof. intros u R. cbn [Pf_iface.arg_static]. split; [exact R|]. rewrite unsigned_lit by lia. apply Z.mod_small. lia. Qed.
Lemma arg_lu_ok29 : forall u, 0 <= u < 2^64 -> Pf_iface.arg_static (Z_to_bv 64 u) (PA_lu u).
Proof. intros u R. cbn [Pf_iface.arg_static]. split; [exact R|]. apply unsigned_lit. lia. Qed.
Lemma fnv1a_range29 : forall bs h, 0 <= h < 2^64 -> 0 <= SysState.fnv1a h bs < 2^64.
Proof.
  induction bs as [|b r IH]; intros h H; cbn [SysState.fnv1a]; [exact H|].
  apply IH. unfold SysState.m64. apply Z.mod_pos_bound. lia.
Qed.
Lemma digest_range29 : forall s, 0 <= SysState.sysm_file_digest s < 2^64.
Proof. intros s. unfold SysState.sysm_file_digest. apply fnv1a_range29. unfold SysState.FNV_OFFSET. lia. Qed.

 
Definition GW29 (SP : Z) : list (Z * Z) :=
  [(SP, SP); (TrampSysStmt.PLAN_TAB AddrPS.d_fabsent, TrampSysStmt.SYS_END AddrPS.d_fabsent)].
Lemma gcall29 : forall (f : Z) (val : SysState.sysS -> Z),
  TrampSysStmt.sysm_getter_stmt psegsS AddrPS.d_fabsent f val ->
  forall (Q : machine_state -> Prop) (s : SysState.sysS) (lo SP : Z) (m0 m : word -> option byte)
    (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  0 <= SP < 2^64 -> lo <= SP ->
  (TrampSysStmt.SYS_END AddrPS.d_fabsent <= SP \/ SP <= TrampSysStmt.PLAN_TAB AddrPS.d_fabsent) -> 164 <= bv_unsigned tp ->
  TrampSysStmtS.sys_cells m s -> stk psegsS m lo SP -> mem_inv psegsS m -> munch (GW29 SP) m0 m -> wmono psegsS m0 m ->
  (forall (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : word -> option byte),
     TrampSysStmtS.sys_cells m' s -> stk psegsS m' lo SP -> mem_inv psegsS m' -> munch (GW29 SP) m0 m' -> wmono psegsS m0 m' ->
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



Lemma take_sim29 : forall hp PAY CFG (cap : N) (d : DS) c, vm_rel hp PAY CFG d c -> vm_wf d -> (Z.of_N cap <= 65536) ->
    to_bytes (fst (A26D.takeD cap d)) = fst (P_stage.take_src c (to_bytes (d_prog d)) (Z.of_N cap))
    /\ vm_rel hp PAY CFG (snd (A26D.takeD cap d)) (snd (P_stage.take_src c (to_bytes (d_prog d)) (Z.of_N cap)))
    /\ vm_wf (snd (A26D.takeD cap d)) /\ PA_model.dkeep d (snd (A26D.takeD cap d)).
Proof.
  intros hp PAY CFG cap d c R WF HC. unfold A26D.takeD, P_stage.take_src, TakeModelS.take_vmc, TakeModelS.take_w.
  pose proof (PA_stageS.bounded_sim hp PAY CFG cap d c R WF) as (A & R1 & W1 & K1).
  destruct (A26D.boundedD cap d) as [want d1]. cbn [fst snd] in *.
  unfold PA_stageS.bounded_val, PA_stageS.cap_clamp, PA_stageS.DSL_BUF_MAX in A.
  replace (65536 <? Z.of_N cap) with false in A by (symmetry; apply Z.ltb_ge; lia).
  pose proof R1 as ER. unfold vm_rel in ER. vmcbn_in ER.
  assert (EPC : d_pc d1 = TakeModelS.u16_pc c (to_bytes (d_prog d))) by (decompose [and] ER; congruence).
  assert (EFE : d_fe d1 = mv_frame_end c) by (decompose [and] ER; congruence).
  assert (EPG : d_prog d1 = d_prog d) by (destruct K1 as [? _]; assumption).
  pose proof (vw_cur _ W1) as CUR1.
  pose proof (Z.mod_pos_bound (TakeModelS.u16_val c (to_bytes (d_prog d))) (Z.of_N cap + 1) ltac:(lia)) as MB.
  set (pc1 := TakeModelS.u16_pc c (to_bytes (d_prog d))) in *. set (fe := mv_frame_end c) in *.
  set (w := if fe - pc1 <? Z.of_N want then fe - pc1 else Z.of_N want).
  assert (W0 : 0 <= w <= fe - pc1) by (subst w; destruct (Z.ltb_spec (fe - pc1) (Z.of_N want)); lia).
  rewrite EPC, EFE, EPG. fold w. replace (if w <? 0 then 0 else w) with w by (destruct (Z.ltb_spec w 0); lia).
  assert (TW : (if pc1 <? fe then Z.min (TakeModelS.u16_val c (to_bytes (d_prog d)) mod (Z.of_N cap + 1)) (fe - pc1) else 0) = w).
  { rewrite <- A. subst w. destruct (Z.ltb_spec pc1 fe); destruct (Z.ltb_spec (fe - pc1) (Z.of_N want)); lia. }
  rewrite TW.
  split. { unfold zslice, to_bytes. rewrite <- firstn_map, <- skipn_map. replace (pc1 + w - pc1) with w by lia. reflexivity. }
  split; [PA_fr_lib.vm_rel_from R1|]. split; [| eapply PA_model.dkeep_trans; [exact K1| repeat split; reflexivity]].
  destruct W1; constructor; PA_fr_lib.dvcbn; try assumption. lia.
Qed.

 
Definition fill_r29 (cap : N) (dd : DS) : list Z * DS :=
  let '(n, d3) := A26D.boundedD cap dd in if (n =? 0)%N then ([], d3) else A26D.fillD n d3.
Lemma fill_r29_prstep : forall cap dd, PA_model.prstep dd (snd (fill_r29 cap dd)).
Proof.
  intros cap dd. unfold fill_r29. pose proof (PA_stageS.boundedD_prstep cap dd) as H.
  destruct (A26D.boundedD cap dd) as [n d3]. cbn [snd] in H |- *.
  destruct (n =? 0)%N; [exact H| eapply PA_mut.prstep_trans; [exact H| apply PA_mut.fillD_prstep]].
Qed.
Lemma fill_r29_bytes : forall cap dd, KitFacts.bytes_ok (fst (fill_r29 cap dd)).
Proof.
  intros cap dd. unfold fill_r29. destruct (A26D.boundedD cap dd) as [n d3].
  destruct (n =? 0)%N; [constructor| apply PA_stageS.fillD_bytes].
Qed.
Lemma fillpath_sim29 : forall hp PAY CFG (cap : N) (d : DS) c, vm_rel hp PAY CFG d c -> vm_wf d -> (Z.of_N cap <= 65536) ->
    to_bytes (fst (fill_r29 cap d)) = fst (P_stage.fill_src c (to_bytes (d_prog d)) (Z.of_N cap))
    /\ vm_rel hp PAY CFG (snd (fill_r29 cap d)) (snd (P_stage.fill_src c (to_bytes (d_prog d)) (Z.of_N cap)))
    /\ vm_wf (snd (fill_r29 cap d)) /\ PA_model.dkeep d (snd (fill_r29 cap d)).
Proof.
  intros hp PAY CFG cap d c R WF HC. unfold fill_r29.
  pose proof (PA_stageS.bounded_sim hp PAY CFG cap d c R WF) as (A & R1 & W1 & K1).
  destruct (A26D.boundedD cap d) as [n d3]. cbn [fst snd] in *.
  unfold P_stage.fill_src. unfold PA_stageS.bounded_val, PA_stageS.cap_clamp, PA_stageS.DSL_BUF_MAX in A.
  replace (65536 <? Z.of_N cap) with false in A by (symmetry; apply Z.ltb_ge; lia).
  rewrite <- A.
  destruct (N.eqb_spec n 0) as [->|NZ].
  - cbn [Z.of_N Z.eqb fst snd]. split; [reflexivity|]. split; [exact R1|]. split; [exact W1| exact K1].
  - replace (Z.of_N n =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [fst snd].
    unfold A26D.fillD. rewrite PA_mut.fill_bytes_post. cbn [fst snd].
    pose proof R1 as ER. unfold vm_rel in ER. vmcbn_in ER.
    assert (ERNG : mv_rng c = d_rng d3) by (decompose [and] ER; congruence).
    replace (N.to_nat n) with (Z.to_nat (Z.of_N n)) by lia. vmcbn. rewrite ERNG.
    split; [reflexivity|]. split; [PA_fr_lib.vm_rel_from R1|].
    split; [| eapply PA_model.dkeep_trans; [exact K1| repeat split; reflexivity]].
    destruct W1; constructor; PA_fr_lib.dvcbn; try assumption. apply PA_mut.fb_last_range. assumption.
Qed.
 
Lemma stk_over_cells29 : forall (m m' : word -> option byte) lo hi A cs,
  stk psegsS m lo hi -> lo <= A -> A + Z.of_nat (cells_size cs) <= hi ->
  munch [(A, A + Z.of_nat (cells_size cs))] m m' -> wmono psegsS m m' -> rw_cells psegsS m' A cs ->
  stk psegsS m' lo hi.
Proof.
  intros m m' lo hi A cs ST L H MU WM C.
  destruct (stk_split psegsS m lo A hi ST ltac:(lia)) as [S1 S23].
  destruct (stk_split psegsS m A (A + Z.of_nat (cells_size cs)) hi S23 ltac:(lia)) as [_ S3].
  assert (S1' : stk psegsS m' lo A)
    by (eapply (stk_transport_disjoint psegsS); [exact S1| exact MU| exact WM| cbn; split; [lia| exact I]]).
  assert (S3' : stk psegsS m' (A + Z.of_nat (cells_size cs)) hi)
    by (eapply (stk_transport_disjoint psegsS); [exact S3| exact MU| exact WM| cbn; split; [lia| exact I]]).
  pose proof (stk_of_rw_cells psegsS m' A cs C) as S2.
  exact (stk_merge psegsS m' lo A hi S1' (stk_merge psegsS m' A _ hi S2 S3' ltac:(lia)) ltac:(lia)).
Qed.

 
Lemma arena_chain_size29 : forall m head (ar : list (bptr * Z)) LA p A t,
  arena_chain psegsS m head ar LA -> In (p, A, t) LA -> 16 <= t <= 16 + 65536.
Proof.
  intros m head ar. revert head.
  induction ar as [|[b t0] ar IH]; intros head [|[[b' A0] sz] LA] p A t Hc Hin; cbn in Hc, Hin; try tauto.
  destruct Hc as (E1 & E2 & E3 & HA & HT & next & _ & Hc'). destruct Hin as [Heq | Hin].
  - injection Heq as <- <- <-. lia.
  - exact (IH next LA p A t Hc' Hin).
Qed.
 
Lemma implM_bind_ret29 : forall {A B C : Type} (mm : MD PState bptr DslZlibS.zt DslZlibS.zobj A) (f : A -> B)
    (k : B -> MD PState bptr DslZlibS.zt DslZlibS.zobj C) (d : DS) st Q ms,
  implM psegsS (mm d) st (fun r s' ms' => implM psegsS (k (f (fst r)) (snd r)) s' Q ms') ms ->
  implM psegsS (bindD (bindD mm (fun w => retD (f w))) k d) st Q ms.
Proof.
  intros A B C mm f k d st Q ms H.
  eapply implMD_bind with (Q1 := fun r s' ms' => implM psegsS (k (fst r) (snd r)) s' Q ms').
  - eapply implMD_bind; [exact H|]. intros a d' s' ms' HH. apply implMD_ret. apply evt_done. exact HH.
  - intros b d' s' ms' HH. exact HH.
Qed.

 
Definition hsrc29 (w : option (N * handle DslZlibS.zobj)) : option (list Z) :=
  match w with
  | Some (_, e) => match h_p e with Some o => Some (ltakeN (Z.to_N (h_n e)) (DslZlibS.zobj_bytes o)) | None => None end
  | None => None
  end.
Lemma ltakeN_zlen29 : forall (bs : list Z), ltakeN (Z.to_N (zlength bs)) bs = bs.
Proof.
  intros bs. pose proof (DslLemmas.ltakeN_app_exact bs []) as H. rewrite app_nil_r in H.
  rewrite DslLemmas.lengthN_length in H. unfold zlength.
  replace (Z.to_N (Z.of_nat (length bs))) with (N.of_nat (length bs)) by lia. exact H.
Qed.
Lemma zt_same29 : forall t : DslZlibS.zt,
  DslZlibS.zt_set_errno (DslZlibS.zt_set_sys t (DslZlibS.zt_sys t)) (DslZlibS.zt_errno t) = t.
Proof. intros t. destruct t. reflexivity. Qed.

Section Arm29S.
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
  Hypothesis LR_TSYS : LawTsysS.LR_TSYS_lawS librep.
  Hypothesis LR_ZTINV : LR_ZTINV_lawS librep.
  Hypothesis hgetN_siteS : hgetN_siteS.hgetN_siteS_stmt.
  Hypothesis Z29S : zstepS 29%N = SysArmsS.op_file_set ps_so set_so_ps.
  Hypothesis BK29S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 29%N.
  Hypothesis BKK29S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 29%N.
  Hypothesis LR_BYTES : LR_BYTES_lawS librep.

   
  Local Open Scope dmd_scope.
  Definition fset_tail (src : N) (po : option (list Z)) : MD PState bptr DslZlibS.zt DslZlibS.zobj Z :=
    match po with
    | None => ret DSL_SKIP
    | Some p =>
        t <- tget ;;
        let '(r, s') := SysState.sysm_file_set (zt_sys t) p (Z.of_nat (List.length p)) false in
        tput (zt_set_sys t s') ;;;
        if negb (r =? 0) then ret DSL_SKIP
        else (znote ps_so set_so_ps (s"file_set src=" ++ udecN src ++ s" size=" ++ udecZ (Z.of_nat (List.length p))
                    ++ s" h=" ++ hex16 (SysState.sysm_file_digest s') ++ [10]) ;;;
              ret DSL_OK)
    end.
   
  Definition hsrc_m29 (kind : Z) : MD PState bptr DslZlibS.zt DslZlibS.zobj (option (list Z)) :=
    w <- dsl_hget Lz kind ;; ret (hsrc29 w).
  Local Close Scope dmd_scope.

  

  Lemma join29 : forall (F : actxS) (d dJ : DS) (st : PState) (m mJ : mem) (cJ : vmc) (sv : list word) (locJ : list byte)
      (FR : bvmap 5 word) (fc : bv 32) (src : N) (p : list Z) (P : Z)
      (ra t0 t1 t2 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    sactx_ok F -> MemInvSc librep hp F dJ st mJ cJ -> arm_room d -> mf 0 d dJ -> frm0 fc ->
    length sv = 13%nat -> rw_cells psegsS mJ (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv) ->
    rw_cells psegsS mJ (ac_sp F - 336) [Cells.CB 232 locJ] -> presS F (winArmS F) m mJ ->
    (src < 4)%N -> Forall (fun b => 0 <= b < 256) p -> Z.of_nat (length p) <= 65536 -> 0 < P < 2^64 ->
    bytes_at psegsS mJ P (to_bytes p) ->
    TrampSysStmt.buf_apart AddrPS.d_fabsent 32 P (Z.of_nat (length p)) (Z_to_bv 64 (ac_sp F - 336)) (Z_to_bv 64 RATP) ->
    implM psegsS (fset_tail src (Some p) dJ) st (arm_postS librep hp F 29%N d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP))
      (MS (mkR ra (Z_to_bv 64 (ac_sp F - 336)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) t0 t1 t2 (Z_to_bv 64 (ac_sp F + S_V_OFF))
               (Z_to_bv 64 (Z.of_N src)) (Z_to_bv 64 P) x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 (Z.of_nat (length p)))
               x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 S_F_JOIN) fc None mJ (seg_rom psegsS)).
  Proof.
    intros F d dJ st m mJ cJ sv locJ FR fc src p P ra t0 t1 t2 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26
           x27 x28 x29 x30 x31 AOK MC ROOM MFJ FRM LSV SV LOC PRJ SRC BYP LENP PR BAT APART.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold ARM_STACK_S, S_TR_FRAME, S_DS_FRAME in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in RM2, RM3.
    assert (ND : (S_VNOTE_DEPTH <=? 65536) = true) by (vm_compute; reflexivity). apply Z.leb_le in ND.
    assert (SPD16 : (ac_sp F - 336) mod 16 = 0) by (rewrite Zminus_mod, A16; reflexivity).
     
    unfold fset_tail.
    apply PA_fr_lib.implMD_pure_bind. cbn [fst snd]. cbv beta.
    set (n := Z.of_nat (length p)) in *.
    assert (NR : 0 <= n <= 65536) by (unfold n; lia).
    destruct (SysState.sysm_file_set (DslZlibS.zt_sys (d_t dJ)) p n false) as [r s'] eqn:FS.
    assert (R0 : r = 0).
    { pose proof FS as FS0. unfold SysState.sysm_file_set in FS0. rewrite Z.gtb_ltb in FS0.
      rewrite (proj2 (Z.ltb_ge SysState.FILE_MAX n) ltac:(unfold SysState.FILE_MAX; lia)) in FS0. cbn [orb andb] in FS0.
      injection FS0 as E1 E2. lia. }
    subst r.
    apply PA_fr_lib.implMD_modify_bind.
    set (d3 := sd_t dJ (DslZlibS.zt_set_sys (d_t dJ) s')).
    match goal with |- context [if negb (0 =? 0) then ?A else ?B] => change (if negb (0 =? 0) then A else B) with B end.
     
    destruct (proj1 (MemInvSc_NL librep hp F dJ st mJ cJ) MC) as (LA & LBL & NL & LR).
    pose proof NL as (V & REL & WF & CH & SCR & HP & CB & AEF & SO & PAY & CFG & IB1 & IB2 & IB3
                      & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & GZ).
    assert (SPDR : bv_unsigned (Z_to_bv 64 (ac_sp F - 336)) = ac_sp F - 336) by (apply unsigned_lit; lia).
    assert (TPR : bv_unsigned (Z_to_bv 64 RATP) = RATP) by (apply unsigned_lit; unfold RATP; lia).
    assert (PU : bv_unsigned (Z_to_bv 64 P) = P) by (apply unsigned_lit; lia).
    destruct (stk_split psegsS mJ (ac_lo F) (ac_sp F - 336) (ac_sp F) ST ltac:(lia)) as [STL STH].
     
    apply PA_fr_lib.implM_prefix'. apply s29_join.
    eapply evt_cut.
    { pose proof F_tramp_sysm_file_set.tramp_sysm_file_set_spec as G.
      unfold TrampSysStmt.tramp_sysm_file_set_stmt in G.
      specialize (G (Z_to_bv 64 S_F_RET_SET) (Z_to_bv 64 (ac_sp F - 336)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)
                    t0 t1 t2 (Z_to_bv 64 (ac_sp F + S_V_OFF)) (Z_to_bv 64 (Z.of_N src)) (Z_to_bv 64 P) (Z_to_bv 64 n)
                    x12 x13 x14 x15 x16 x17 (Z_to_bv 64 n) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
                    FR fc mJ (DslZlibS.zt_sys (d_t dJ)) n (ac_lo F) (to_bytes p)).
      rewrite PU, (to_bytes_unsigned29 p BYP) in G.
      replace (P =? 0) with false in G by (symmetry; apply Z.eqb_neq; lia).
      rewrite FS in G.
      apply G; clear G.
      - unfold TrampSysStmt.sys_pre. rewrite SPDR, TPR.
        refine (conj SYS (conj STL (conj _ (conj MEMI (conj _ _))))).
        + lia.
        + unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END. lia.
        + unfold RATP. lia.
      - reflexivity.
      - lia.
      - intros _ _. split; [exact BAT|].
        split; [rewrite PA_fr_lib.to_bytes_length; unfold n; rewrite Nat2Z.id; reflexivity| exact APART]. }
    cbv beta. intros ms1 (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & m1
                          & -> & MU1 & WM1 & MI1 & STK1 & SYS1).
    rewrite (ret_pc_even S_F_RET_SET) by (unfold S_F_RET_SET; cbn; lia).
    rewrite SPDR in MU1, STK1.
     
    apply s29_set_z.
    assert (SEP : TrampSysStmt.SYS_END AddrPS.d_fabsent <= ac_sp F - 336 \/ ac_sp F - 336 <= TrampSysStmt.PLAN_TAB AddrPS.d_fabsent)
      by (unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia).
    assert (TPG : 164 <= bv_unsigned (Z_to_bv 64 RATP)) by (rewrite TPR; unfold RATP; lia).
    pose proof (munch_refl (GW29 (ac_sp F - 336)) m1) as MU0. pose proof (wmono_refl psegsS m1) as WM0.
    eapply (gcall29 _ _ F_tramp_sysm_file_digest.tramp_sysm_file_digest_spec _ s' (ac_lo F) (ac_sp F - 336) m1 m1);
      [lia| lia| exact SEP| exact TPG| exact SYS1| exact STK1| exact MI1| exact MU0| exact WM0|].
    intros z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 m2 SYS2 STK2 MI2 MU2 WM2.
    rewrite (ret_pc_even S_F_RET_DIG) by (unfold S_F_RET_DIG; cbn; lia).
    apply s29_note.
     
    pose proof (wmono_trans psegsS _ _ _ WM1 WM2) as WM12.
    assert (OUTH : forall a, a < ATOP -> (a < AddrPS.img_lo \/ AddrPS.img_hi <= a) ->
              outside ([(ac_sp F - 336 - 32, ac_sp F - 336)] ++ minvc_sysS.sys_winS) a).
    { intros a H1 H2. clear - H1 H2 AL ALO ARS. unfold minvc_sysS.sys_winS. cbn [outside app].
      unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO.
      split; [lia| split; [lia| split; [lia| exact I]]]. }
    assert (MUc : munch ([(ac_sp F - 336 - 32, ac_sp F - 336)] ++ minvc_sysS.sys_winS) mJ m2).
    { unfold minvc_sysS.sys_winS. cbn [app] in MU1 |- *.
      refine (munch_trans _ _ _ _ (munch_weaken _ _ _ _ _ MU1) (munch_weaken _ _ _ _ _ MU2)).
      - intros x Hx. cbn [outside] in Hx |- *. destruct Hx as (X1 & X2 & X3 & _).
        split; [exact X1| split; [exact X2| exact I]].
      - intros x Hx. unfold GW29. cbn [outside] in Hx |- *. destruct Hx as (X1 & X2 & X3 & _).
        split; [lia| split; [exact X2| exact I]]. }
    assert (ERR2 : rw_cells psegsS m2 RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t dJ)))]).
    { eapply (rw_cells_transport psegsS); [| exact MU2| exact WM2|].
      - eapply (rw_cells_transport psegsS); [exact ERR| exact MU1| exact WM1|].
        cbn [disjoint_from app cells_size csize]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO.
        clear - AL ALO ARS. split; [lia| split; [lia| exact I]].
      - unfold GW29. cbn [disjoint_from app cells_size csize]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO.
        clear - AL ALO ARS. split; [lia| split; [lia| exact I]]. }
    assert (STH2 : stk psegsS m2 (ac_sp F - 336) (ac_sp F)).
    { eapply (stk_transport_disjoint psegsS); [exact STH| exact MUc| exact WM12|].
      unfold minvc_sysS.sys_winS. cbn [disjoint_from app]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO.
      clear - AL ALO ARS. split; [lia| split; [lia| split; [lia| exact I]]]. }
    assert (ST2 : stk psegsS m2 (ac_lo F) (ac_sp F))
      by exact (stk_merge psegsS m2 (ac_lo F) (ac_sp F - 336) (ac_sp F) STK2 STH2 ltac:(lia)).
    assert (V2 : VAT psegsS m2 (ac_sp F + S_V_OFF) cJ).
    { unfold VAT in *. eapply (rw_cells_transport psegsS); [exact V| exact MUc| exact WM12|].
      unfold minvc_sysS.sys_winS. cbn [disjoint_from app]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, S_V_OFF.
      clear - AL ALO ARS. split; [lia| split; [lia| split; [lia| exact I]]]. }
    assert (LR2 : librep m2 d3 (pws cJ) LA LBL).
    { apply (LR_TSYS mJ m2 dJ d3 (pws cJ) LA LBL s' (DslZlibS.zt_errno (d_t dJ)) LR); try reflexivity;
        try (unfold d3; cbn [d_t sd_t]; symmetry; apply zt_errno_same29); try (destruct (LR_ZTINV _ _ _ _ _ LR) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EZ); exact EZ).
      intros a Ha. apply MUc.
        assert (AR : 0 <= a < ATOP /\ (a < AddrPS.img_lo \/ AddrPS.img_hi <= a) \/ (PDSL_STATICS <= a < PDSL_STATICS + 88)).
        { destruct Ha as [(b & Hb & Hr)|[(b & Hb & Hr)|Hs]]; [left| left| right; exact Hs].
          - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP
                          ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (Q1 & _ & _ & Q4 & Q5).
            clear - Hr Q1 Q4 Q5 AL. lia.
          - apply PA_fr_lib.In_lib_arena in Hb.
            pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP
                          ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (Q1 & _ & _ & Q4 & Q5).
            clear - Hr Q1 Q4 Q5 AL. lia. }
        rewrite wa_unsigned by (unfold PDSL_STATICS in AR; clear - AR AH; lia).
        destruct AR as [[A1 A2]|A3]; [apply OUTH; clear - A1 A2; lia|].
        unfold minvc_sysS.sys_winS. cbn [outside app].
        unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, PDSL_STATICS in *.
        clear - A3 AL ALO ARS. split; [lia| split; [lia| split; [lia| exact I]]]. }
    assert (MC3 : MemInvSc librep hp F d3 st m2 cJ).
    { eapply (minvc_sysS.minvc_sysS librep hp F dJ d3 st mJ m2 [(ac_sp F - 336 - 32, ac_sp F - 336)] cJ cJ LA LBL s'
                (DslZlibS.zt_errno (d_t dJ)) AOK NL); try reflexivity.
      all: first [ exact MUc | exact WM12 | exact MI2 | exact ST2 | exact SYS2 | exact ERR2 | exact V2 | exact LR2
                 | exact (vm_rel_t29 hp _ _ dJ cJ _ REL) | exact (vm_wf_t29 dJ _ WF)
                 | (unfold PA_fr_lib.wbelow; repeat constructor; cbn [fst snd]; unfold S_V_OFF; clear - ALO ARS; lia)
                 | (unfold d3; cbn [d_t sd_t]; symmetry; apply zt_errno_same29)
                 | (match goal with |- ?G => idtac "S29_MC3_LEFT" G end; fail 1) ]. }
     
    apply evt_done.
    set (h := SysState.sysm_file_digest s').
    pose proof (digest_range29 s') as HR. fold h in HR.
    replace (udecN src) with (udecZ (Z.of_N src)) by reflexivity.
    change (s"file_set src=" ++ udecZ (Z.of_N src) ++ s" size=" ++ udecZ n ++ s" h=" ++ hex16 h ++ [10])
      with (fset_lineS (Z.of_N src) n h).
    assert (ASTAT : Pf_iface.args_static ([Z_to_bv 64 (Z.of_N src); Z_to_bv 64 n; Z_to_bv 64 h; z15; z16; z17] ++ [])
                      [PA_u (Z.of_N src); PA_lu n; PA_lu h]).
    { cbn [Pf_iface.args_static app].
      split; [apply arg_u_small29; lia|]. split; [apply arg_lu_ok29; lia|]. split; [apply arg_lu_ok29; exact HR| exact I]. }
    assert (OB3 : d_out_bytes d3 = d_out_bytes dJ) by (unfold d3; destruct dJ; reflexivity).
    assert (PCJ : d_pc dJ <= d_fe dJ) by exact (PA_model.mf_pcfe _ _ _ MFJ).
    assert (PC3 : d_pc d3 <= d_fe d3) by (unfold d3; destruct dJ; cbn in *; lia).
    pose proof (mf_out_bytes _ _ _ MFJ) as OBJ.
    eapply implMD_bind.
    { eapply (note_siteGS librep hp LR_FRAME LR_VM TW F (ac_sp F - 336) d3 st m2 cJ FMT_fsetS
                (fset_lineS (Z.of_N src) n h) [PA_u (Z.of_N src); PA_lu n; PA_lu h] S_FMT_FSET [] []);
        first [ exact AOK| exact MC3| exact FRM| exact SPD16| (apply rw_cells_nilG; lia)
              | (apply line_fsetS; lia)
              | apply fset_lineS_len | apply fset_lineS_bytes
              | exact ASTAT
              | (match goal with |- Pf_iface.fmt_static _ _ = true => vm_compute; reflexivity end)
              | (match goal with |- fp_calls _ _ _ = [] => vm_compute; reflexivity end)
              | (change (u64s []) with (cells_bytes []); apply rw_cells_bytes_at; apply rw_cells_nilG; lia)
              | (unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia) | (unfold S_DS_FRAME; lia)
              | (match goal with |- context [zlength ?l] => change (zlength l) with 0 end; unfold S_V_OFF; lia)
              | (rewrite OB3; clear - OBJ RM3; lia)
              | lia
              | (match goal with |- ?G => idtac "S29_NOTE_LEFT" G end; fail 1) ]. }
    cbv beta. intros [] d6 st6 ms6 PO6.
    destruct PO6 as (o0 & o1 & o2 & q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR6 & fc6 & m6 & -> & FRM6 & Ed6
                     & MC6 & FC6 & PR6 & MU6 & WM6).
    cbn [snd] in Ed6, MC6. subst d6.
    apply implMD_ret.
    rewrite (ret_pc_even S_F_RET_NOTE) by (unfold S_F_RET_NOTE; cbn; lia).
    eapply (s29_done _ m6 FR6 fc6).
    apply evt_done.
     
    pose proof (fset_lineS_len (Z.of_N src) n h) as LL.
    assert (SV2 : rw_cells psegsS m2 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
    { eapply (rw_cells_transport psegsS); [exact SV| exact MUc| exact WM12|].
      unfold minvc_sysS.sys_winS. cbn [disjoint_from app]. rewrite cells_size_map_C8G, LSV.
      unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, S_DS_SAVES_OFF.
      clear - AL ALO ARS. split; [lia| split; [lia| split; [lia| exact I]]]. }
    assert (LOC2 : rw_cells psegsS m2 (ac_sp F - 336) [Cells.CB 232 locJ]).
    { eapply (rw_cells_transport psegsS); [exact LOC| exact MUc| exact WM12|].
      unfold minvc_sysS.sys_winS. cbn [disjoint_from app cells_size csize].
      unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO.
      clear - AL ALO ARS. split; [lia| split; [lia| split; [lia| exact I]]]. }
    assert (SV6 : rw_cells psegsS m6 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
    { eapply (rw_cells_presSG F (winVS F)); [exact SV2| exact PR6| unfold S_DS_SAVES_OFF, S_DS_FRAME; lia|].
      intros q Hq X. rewrite cells_size_map_C8G, LSV in Hq. unfold winVS, S_V_OFF, S_DS_SAVES_OFF in *. lia. }
    assert (LOC6 : rw_cells psegsS m6 (ac_sp F - 336) [Cells.CB 232 locJ]).
    { eapply (rw_cells_presSG F (winVS F)); [exact LOC2| exact PR6| unfold S_DS_FRAME; lia|].
      intros q Hq X. cbn in Hq. unfold winVS, S_V_OFF in *. lia. }
    assert (PR2 : presS F (winArmS F) mJ m2).
    { apply (presS_of_munch_out29 F _ _ mJ m2 MUc WM12). intros a Ha HC.
      unfold pclientS in HC. destruct HC as [[H1 H2]|[(b & Hb & Hr)|[H1 H2]]].
      - clear - H1 AL ALO ARS. unfold minvc_sysS.sys_winS. cbn [outside app].
        unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, S_DS_FRAME in *.
        repeat split; try exact I; lia.
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (Q1 & _ & _ & Q4 & Q5).
        apply OUTH; clear - Hr Q1 Q4 Q5; lia.
      - clear - H1 H2 AL ALO ARS. unfold minvc_sysS.sys_winS. cbn [outside app].
        unfold PRELRO_LO, GLOBALS_TOP in H1.
        repeat split; try exact I;
          first [ lia
                | (intros X; apply H2; unfold plib_wS; left;
                   unfold PLIB_W_LO, PLIB_W_HI, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in *; lia)
                | (intros X; apply H2; unfold plib_wS; right; left; unfold ralloc_static; right; left; exact X)
                | (match goal with |- ?G => idtac "S29_PR2_LEFT" G end; fail 1) ]. }
    assert (PRA6 : presS F (winArmS F) m m6).
    { eapply PA_fr_lib.presS_trans; [exact PRJ|]. eapply PA_fr_lib.presS_trans; [exact PR2|].
      eapply presS_monoG; [exact PR6| intros q X; left; exact X]. }
    assert (Z0 : 0 <= 0) by reflexivity.
    assert (MF03 : mf (0 + 0) d d3) by exact (mf_trans 0 0 d dJ d3 MFJ (mf_t29 dJ _ PCJ) Z0 Z0).
    assert (MF6 : mf (0 + 0 + 1) d (note_siteGS.vnote_d_S true (fset_lineS (Z.of_N src) n h) d3)).
    { eapply mf_trans; [exact MF03| apply PA_model.vnote_d_mf; [lia| exact PC3]| lia| lia]. }
    unfold arm_postS.
    do 31 eexists. split; [reflexivity|].
    split; [exact FRM6|]. split; [unfold DSL_OK; lia|].
    split; [eexists; exact MC6|].
    split; [exact SV6|]. split; [exact LOC6|]. split; [exact PRA6|].
    eapply mf_arm_frame; [exact MF6| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia].
  Qed.

   
  Lemma take29 : forall (F : actxS) (d d1 : DS) (st : PState) (m m1 : mem) (c1 : vmc) (sv : list word) (loc1 : list byte)
      (FR : bvmap 5 word) (fc : bv 32)
      (ra t0 t1 t2 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    sactx_ok F -> MemInvSc librep hp F d1 st m1 c1 -> arm_room d -> mf 0 d d1 -> frm0 fc ->
    length sv = 13%nat -> rw_cells psegsS m1 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv) ->
    rw_cells psegsS m1 (ac_sp F - 336) [Cells.CB 232 loc1] -> presS F (winArmS F) m m1 ->
    implM psegsS (fset_tail 0 (Some (fst (A26D.takeD SC_FILE d1))) (snd (A26D.takeD SC_FILE d1))) st
      (arm_postS librep hp F 29%N d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP))
      (MS (mkR ra (Z_to_bv 64 (ac_sp F - 336)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) t0 t1 t2 (Z_to_bv 64 (ac_sp F + S_V_OFF))
               x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 S_F_TAKE) fc None m1 (seg_rom psegsS)).
  Proof.
    intros F d d1 st m m1 c1 sv loc1 FR fc ra t0 t1 t2 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
           x27 x28 x29 x30 x31 AOK MC1 ROOM MF1 FRM LSV SV1 LOC1 PR1.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold ARM_STACK_S, S_TR_FRAME, S_DS_FRAME in *.
    assert (SPD16 : (ac_sp F - 336) mod 16 = 0) by (rewrite Zminus_mod, A16; reflexivity).
    change SC_FILE with 65536%N.
    destruct (proj1 (MemInvSc_NL librep hp F d1 st m1 c1) MC1) as (LA1 & LBL1 & NL1 & LR1).
    pose proof NL1 as (V1' & REL1 & WF1 & CH1 & SCR1 & HP1 & CB1 & AEF1 & SO1 & PAY1 & CFG1 & IB11 & IB21 & IB31
                       & ERR1 & UP1 & UR1 & SYS1 & SB1 & MEMI1 & ST1 & AUX1 & GZ1).
    pose proof REL1 as (E1 & E2 & _).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP1 ltac:(apply in_or_app; left; exact INB)) as BR.
    unfold rblock_range in BR.
    pose proof (PA_lib.u8_pre_ofA hp F d1 st m1 c1 LA1 LBL1 AOK V1' REL1 WF1 CH1 HP1 IB11 IB21 IB31) as (WFC1 & U8P1 & PAYP & PAYT).
    pose proof (take_sim29 hp (ac_pay F) (ac_cfg F) 65536 d1 c1 REL1 WF1 ltac:(lia)) as (SBY & SR & SW & SK).
    set (P := to_bytes (d_prog d1)) in *.
    unfold P_stage.take_src in SBY, SR. cbn [fst snd] in SBY, SR. change (Z.of_N 65536) with 65536 in SBY, SR.
    pose proof (PA_stageS.takeD_prstep 65536 d1) as PS.
    pose proof (PA_stageS.takeD_bytes 65536 d1 (vw_prog _ WF1)) as FBI.
    set (e := fst (A26D.takeD 65536 d1)) in *. set (d2 := snd (A26D.takeD 65536 d1)) in *.
    assert (PC1 : d_pc d1 <= d_fe d1) by exact (PA_model.mf_pcfe _ _ _ MF1).
    assert (MF2 : mf 0 d1 d2) by (apply PA_model.prstep_mf; [exact PS| exact PC1]).
     
    pose proof (rw_cells_split_CB psegsS m1 (ac_sp F - 336) [] 232 loc1 [] [112%nat; 8%nat; 112%nat] LOC1
                  ltac:(reflexivity)) as LS.
    cbn [mk_CB_cells app] in LS.
    lazymatch type of LS with rw_cells _ _ _ (Cells.CB _ ?x0 :: Cells.CB _ ?x1 :: Cells.CB _ ?x2 :: _) =>
      set (j0 := x0) in LS; set (j1 := x1) in LS; set (j2 := x2) in LS end.
    pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) LS) as [LB0 LS']. cbn [cells_size csize Nat.add] in LS'.
    pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) LS') as [LB1 LB2]. cbn [cells_size csize Nat.add] in LB2.
    clear LS LS'.
    change (Z.of_nat 112) with 112 in LB1, LB2. change (Z.of_nat 8) with 8 in LB2.
    replace (ac_sp F - 336 + 112 + 8) with (ac_sp F - 336 + 120) in LB2 by lia.
    apply P_stage.rw_cells_CB8_C8 in LB1.
     
    assert (SPL : AddrPS.img_hi <= ac_sp F - 336) by (clear - AL ALO ARS; lia).
    assert (SPH : ac_sp F - 336 + 336 < 2^64) by (clear - ATR AB47; lia).
    apply PA_fr_lib.implM_prefix'.
    apply (s29_take0 _ (ac_sp F - 336)); [exact SPL| exact SPH|].
    destruct (stk_split psegsS m1 (ac_lo F) (ac_sp F - 336) (ac_sp F) ST1 ltac:(lia)) as [STL1 STH1].
    assert (PGE : mv_prog c1 = ac_pay F) by exact E1.
    assert (PLE : mv_prog_len c1 = zlength (d_prog d1)) by exact E2.
    assert (PAYU1 : u8ro psegsS m1 (mv_prog c1) P) by (unfold u8ro; rewrite PGE; exact PAY1).
    assert (OAM : (ac_sp F - 336 + 112) mod 8 = 0) by (clear - SPD16; Z.div_mod_to_equations; lia).
    assert (OAV : ac_sp F - 336 + 112 + 8 <= ac_sp F + S_V_OFF \/ ac_sp F + S_V_OFF + VSIZE <= ac_sp F - 336 + 112)
      by (left; unfold S_V_OFF; clear; lia).
    assert (OAS : ac_sp F - 336 + 112 + 8 <= ac_sp F - 336 - 32 \/ ac_sp F - 336 <= ac_sp F - 336 + 112) by (right; clear; lia).
    assert (OAP : ac_sp F - 336 + 112 + 8 <= mv_prog c1 \/ mv_prog c1 + mv_prog_len c1 <= ac_sp F - 336 + 112).
    { right. rewrite PGE, PLE. clear - PAYT AL ALO ARS. unfold zlength in *. lia. }
    assert (PLO : mv_prog c1 + mv_prog_len c1 <= ac_lo F) by (rewrite PGE, PLE; clear - PAYT ALO; unfold zlength in *; lia).
    assert (LO32 : ac_lo F + 32 <= ac_sp F - 336) by (clear - ARS; lia).
    assert (SP8 : (ac_sp F - 336) mod 8 = 0) by (clear - SPD16; Z.div_mod_to_equations; lia).
    assert (SPV : ac_sp F - 336 <= ac_sp F + S_V_OFF) by (unfold S_V_OFF; clear; lia).
    eapply evt_cut.
    { eapply (P_take_S_proof.P_dsl_take_S (ac_sp F - 336) (ac_sp F + S_V_OFF) (ac_sp F - 336 + 112) c1 P 65536 (ac_lo F) _ m1
                FR fc);
        first [ exact V1' | exact PAYU1 | exact MEMI1 | exact U8P1 | exact LB1 | exact OAM | exact OAV | exact OAS | exact OAP
              | exact STL1 | exact LO32 | exact SP8 | exact SPV | exact PLO | (clear; lia)
              | (match goal with |- ?G => idtac "S29_TAKE_LEFT" G end; fail 1) ]. }
    cbv beta. intros ms' PO. unfold P_take_S.P_dsl_take_S_post in PO.
    destruct PO as (y1 & y11 & y12 & y13 & y14 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2 & ST2 & OC2).
    rewrite (ret_pc_even S_F_RET_TAKE) by (unfold S_F_RET_TAKE; cbn; lia).
    set (c2 := TakeModelS.take_vmc c1 P 65536) in *.
    set (w := TakeModelS.take_w c1 P 65536) in *.
     
    destruct (stk_split psegsS m1 (ac_sp F - 336) (ac_sp F - 336 + 112) (ac_sp F) STH1 ltac:(lia)) as [STa STbc].
    destruct (stk_split psegsS m1 (ac_sp F - 336 + 112) (ac_sp F - 336 + 120) (ac_sp F) STbc ltac:(lia)) as [_ STc].
    assert (STa2 : stk psegsS m2 (ac_sp F - 336) (ac_sp F - 336 + 112)).
    { eapply (stk_transport_disjoint psegsS); [exact STa| exact MU2| exact WM2|].
      cbn [disjoint_from]. unfold S_V_OFF. clear. repeat split; try exact I; lia. }
    assert (STc2 : stk psegsS m2 (ac_sp F - 336 + 120) (ac_sp F)).
    { eapply (stk_transport_disjoint psegsS); [exact STc| exact MU2| exact WM2|].
      cbn [disjoint_from]. unfold S_V_OFF. clear. repeat split; try exact I; lia. }
    assert (STb2 : stk psegsS m2 (ac_sp F - 336 + 112) (ac_sp F - 336 + 120)).
    { pose proof (stk_of_rw_cells psegsS m2 _ _ OC2) as X. cbn [cells_size csize Nat.add] in X.
      replace (ac_sp F - 336 + 112 + Z.of_nat 8) with (ac_sp F - 336 + 120) in X by lia. exact X. }
    assert (ST2F : stk psegsS m2 (ac_lo F) (ac_sp F)).
    { refine (stk_merge psegsS m2 (ac_lo F) (ac_sp F - 336) (ac_sp F) ST2
                (stk_merge psegsS m2 (ac_sp F - 336) (ac_sp F - 336 + 112) (ac_sp F) STa2
                   (stk_merge psegsS m2 (ac_sp F - 336 + 112) (ac_sp F - 336 + 120) (ac_sp F) STb2 STc2 ltac:(lia))
                   ltac:(lia)) ltac:(lia)). }
    pose proof SK as (KP & KC & KFE & KH & KT & KA & KB & KS & KN & KOB & KOW & KDG & KTE).
    assert (MC2 : MemInvSc librep hp F d2 st m2 c2).
    { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d1 d2 st m1 m2 _ c1 c2);
        first [ exact AOK | exact MC1 | exact MU2 | exact WM2 | exact MI2 | exact ST2F | exact V2 | exact SR | exact SW
              | reflexivity
              | exact KP | exact KC | exact KFE | exact KH | exact KT | exact KA | exact KB | exact KS | exact KN
              | exact KOB | exact KOW | exact KDG | exact KTE
              | (unfold PA_fr_lib.wbelow; repeat constructor; cbn [fst snd]; unfold S_V_OFF; clear - ALO ARS; lia)
              | (let pp := fresh "pp" in let rr := fresh "rr" in let EPS := fresh "EPS" in
                 destruct PS as (pp & rr & EPS & _); rewrite EPS; apply Z.le_refl)
              | (match goal with |- ?G => idtac "S29_MC2_LEFT" G end; fail 1) ]. }
     
    pose proof U8P1 as (WFc1 & ALc1 & VPc1 & VBc1 & PLc1 & PCFE1 & FEPL1 & PPc1 & SEPc1).
    pose proof (wf_pc c1 WFc1) as RPC1. unfold zu64 in RPC1.
    pose proof (P_stage.take_w_range c1 P 65536 ltac:(lia) PCFE1) as (TW0 & TW1 & TW2). fold w in TW0, TW1, TW2.
    pose proof (P_u16_u64.u16_bounds (mv_frame_end c1) P (mv_pc c1) PCFE1) as [U16R PC1R].
    change (snd (P_u16_u64.u16_fun (mv_frame_end c1) P (mv_pc c1))) with (TakeModelS.u16_pc c1 P) in PC1R.
    assert (LENE : length e = Z.to_nat w).
    { pose proof (f_equal (@length _) SBY) as SL. rewrite PA_fr_lib.to_bytes_length, length_firstn, length_skipn in SL.
      rewrite SL. clear - TW0 TW1 FEPL1 PLc1 PC1R RPC1. unfold zlength in *. lia. }
    assert (LW : Z.of_nat (length e) = w) by (rewrite LENE; clear - TW0; lia).
    set (pt := P_take_S.take_ptrS c1 P) in *.
    assert (PTB : 0 < pt < 2^64 /\ (0 < w -> pt = mv_prog c1 + TakeModelS.u16_pc c1 P)).
    { unfold pt, P_take_S.take_ptrS. cbv zeta.
      destruct (Z.ltb_spec (TakeModelS.u16_pc c1 P) (mv_frame_end c1)) as [LT|GE].
      - split; [| intros _; reflexivity]. rewrite PGE. clear - PAYP PAYT PC1R RPC1 LT FEPL1 PLc1 PLE AH. unfold zlength in *. lia.
      - split; [unfold P_take_S.S_EMPTY_STR; clear; lia|]. intros POS. exfalso. clear - POS GE TW1. lia. }
    assert (ENTS : 0 < w -> bytes_at psegsS m2 pt (to_bytes e)).
    { intros POS. rewrite (proj2 PTB POS), PGE, SBY.
      unfold u8ro in PB2. rewrite PGE in PB2.
      pose proof (P_stage.bytes_at_skipnP m2 (ac_pay F) P (Z.to_nat (TakeModelS.u16_pc c1 P)) PB2) as SK1.
      replace (Z.of_nat (Nat.min (Z.to_nat (TakeModelS.u16_pc c1 P)) (length P))) with (TakeModelS.u16_pc c1 P) in SK1
        by (clear - PC1R RPC1 FEPL1 PLc1 TW1 PCFE1; unfold zlength in *; lia).
      apply P_stage.bytes_at_firstnP. exact SK1. }
    assert (SPDR : bv_unsigned (Z_to_bv 64 (ac_sp F - 336)) = ac_sp F - 336) by (apply unsigned_lit; lia).
    assert (EA : errno_addr (Z_to_bv 64 RATP) = RERRNO).
    { first [unfold errno_addr| idtac]. rewrite (unsigned_lit RATP) by (unfold RATP; lia). unfold RATP, RERRNO.
      reflexivity. }
    pose proof BR as (R1 & R2 & R3 & R4 & R5).
    assert (APART : 0 < w -> TrampSysStmt.buf_apart AddrPS.d_fabsent 32 pt w (Z_to_bv 64 (ac_sp F - 336)) (Z_to_bv 64 RATP)).
    { intros POS. right. rewrite SPDR, EA, (proj2 PTB POS), PGE.
      unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO.
      clear - R1 R2 R3 R4 R5 IB11 IB21 IB31 PAYT TW1 FEPL1 PLc1 PLE PC1R RPC1 AL ALO ARS. unfold zlength in *.
      first [lia | (repeat match goal with H : ?T |- _ => idtac "HYP" H T; revert H end;
                    match goal with |- ?G => idtac "GOAL" G end; fail)]. }
     
    assert (DJ2 : forall A n, ac_sp F - 336 <= A -> A + n <= ac_sp F - 336 + 112 \/ ac_sp F - 336 + 120 <= A ->
                   A + n <= ac_sp F - 336 + 336 ->
                   disjoint_from [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24); (ac_sp F - 336 + 112, ac_sp F - 336 + 112 + 8);
                                  (ac_sp F - 336 - 32, ac_sp F - 336)] A n).
    { intros A n H1 H2 H3. cbn [disjoint_from]. unfold S_V_OFF. clear - H1 H2 H3. repeat split; try exact I; lia. }
    assert (LB0' : rw_cells psegsS m2 (ac_sp F - 336) [Cells.CB 112 j0]).
    { eapply (rw_cells_transport psegsS); [exact LB0| exact MU2| exact WM2| apply DJ2; cbn [cells_size csize Nat.add]; clear; lia]. }
    assert (LB2' : rw_cells psegsS m2 (ac_sp F - 336 + 120) [Cells.CB 112 j2]).
    { eapply (rw_cells_transport psegsS); [exact LB2| exact MU2| exact WM2| apply DJ2; cbn [cells_size csize Nat.add]; clear; lia]. }
    assert (BAND : rw_cells psegsS m2 (ac_sp F - 336) [Cells.CB 112 j0; C8 (Z_to_bv 64 w); Cells.CB 112 j2]).
    { change [Cells.CB 112 j0; C8 (Z_to_bv 64 w); Cells.CB 112 j2] with ([Cells.CB 112 j0] ++ ([C8 (Z_to_bv 64 w)] ++ [Cells.CB 112 j2])).
      apply (proj2 (rw_cells_app psegsS _ _ _ _)). split; [exact LB0'|].
      apply (proj2 (rw_cells_app psegsS _ _ _ _)). cbn [cells_size csize Nat.add].
      change (Z.of_nat 112) with 112. split; [exact OC2|].
      cbn [cells_size csize Nat.add]. change (Z.of_nat 8) with 8.
      replace (ac_sp F - 336 + 112 + 8) with (ac_sp F - 336 + 120) by (clear; lia). exact LB2'. }
    assert (LOC2 : exists loc', rw_cells psegsS m2 (ac_sp F - 336) [Cells.CB 232 loc']).
    { pose proof (rw_cells_merge psegsS m2 (ac_sp F - 336) [] _ [] (ltac:(rewrite app_nil_r; exact BAND))) as X.
      cbn [app cells_size csize Nat.add] in X. eexists. exact X. }
    destruct LOC2 as (loc2 & LOC2).
    assert (SV2 : rw_cells psegsS m2 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
    { eapply (rw_cells_transport psegsS); [exact SV1| exact MU2| exact WM2|].
      cbn [disjoint_from]. rewrite cells_size_map_C8G, LSV. unfold S_V_OFF, S_DS_SAVES_OFF. clear. repeat split; try exact I; lia. }
    assert (PR12 : presS F (winArmS F) m1 m2).
    { apply (presS_of_munch_out29 F _ _ m1 m2 MU2 WM2). intros a Ha HC. cbn [outside].
      unfold pclientS in HC. destruct HC as [[H1 H2]|[(b & Hb & Hr)|[H1 H2]]].
      - clear - H1 H2. unfold winArmS, winVS, winDS, S_DS_FRAME, S_DS_SAVES_OFF, S_V_OFF in *.
        repeat split; try exact I; lia.
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP1 (in_or_app _ _ _ (or_introl Hb))) as (Q1 & _ & _ & Q4 & Q5).
        clear - Hr Q1 Q4 Q5 AL ALO ARS. unfold S_V_OFF. repeat split; try exact I; lia.
      - clear - H1 AL ALO ARS. unfold PRELRO_LO, GLOBALS_TOP, S_V_OFF in *. repeat split; try exact I; lia. }
     
    eapply (s29_take1 _ (ac_sp F - 336) m2 FR fc); [exact SPL| exact SPH| exact OC2|].
    apply evt_done.
    rewrite <- LW.
    assert (Z0 : 0 <= 0) by reflexivity.
    eapply (join29 F d d2 st m m2 c2 sv loc2 FR fc 0%N e pt).
    all: first [ exact AOK | exact MC2 | exact ROOM | exact FRM | exact LSV | exact SV2 | exact LOC2 | exact FBI
               | exact (mf_trans 0 0 d d1 d2 MF1 MF2 Z0 Z0)
               | exact (PA_fr_lib.presS_trans _ _ _ _ _ PR1 PR12)
               | (rewrite LW; clear - TW2; lia)
               | (clear - PTB; lia)
               | (destruct (Z.eq_dec w 0) as [W0|WPOS];
                  [rewrite (proj1 (length_zero_iff_nil e) ltac:(rewrite LENE, W0; reflexivity));
                   apply bytes_at_nil29; clear - PTB; lia
                  | apply ENTS; clear - TW0 WPOS; lia])
               | (rewrite LW; destruct (Z.eq_dec w 0) as [W0|WPOS]; [left; exact W0| apply APART; clear - TW0 WPOS; lia])
               | lia
               | (match goal with |- ?G => idtac "S29_TJ_LEFT" G end; fail 1) ].
  Qed.

  

  Lemma fill29 : forall (F : actxS) (d d1 : DS) (st : PState) (m m1 : mem) (c1 : vmc) (sv : list word) (loc1 : list byte)
      (FR : bvmap 5 word) (fc : bv 32)
      (ra t0 t1 t2 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    sactx_ok F -> MemInvSc librep hp F d1 st m1 c1 -> arm_room d -> mf 0 d d1 -> frm0 fc ->
    length sv = 13%nat -> rw_cells psegsS m1 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv) ->
    rw_cells psegsS m1 (ac_sp F - 336) [Cells.CB 232 loc1] -> presS F (winArmS F) m m1 ->
    implM psegsS (fset_tail 1 (Some (fst (fill_r29 SC_FILE d1))) (snd (fill_r29 SC_FILE d1))) st
      (arm_postS librep hp F 29%N d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP))
      (MS (mkR ra (Z_to_bv 64 (ac_sp F - 336)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) t0 t1 t2 (Z_to_bv 64 (ac_sp F + S_V_OFF))
               (Z_to_bv 64 1) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 S_F_FILL) fc None m1 (seg_rom psegsS)).
  Proof.
    intros F d d1 st m m1 c1 sv loc1 FR fc ra t0 t1 t2 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
           x27 x28 x29 x30 x31 AOK MC1 ROOM MF1 FRM LSV SV1 LOC1 PR1.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold ARM_STACK_S, S_TR_FRAME, S_DS_FRAME in *.
    destruct (proj1 (MemInvSc_NL librep hp F d1 st m1 c1) MC1) as (LA1 & LBL1 & NL1 & LR1).
    pose proof NL1 as (V1' & REL1 & WF1 & CH1 & SCR1 & HP1 & CB1 & AEF1 & SO1 & PAY1 & CFG1 & IB11 & IB21 & IB31
                       & ERR1 & UP1 & UR1 & SYS1 & SB1 & MEMI1 & ST1 & AUX1 & GZ1).
    pose proof REL1 as (E1 & E2 & _).
    pose proof (PA_lib.u8_pre_ofA hp F d1 st m1 c1 LA1 LBL1 AOK V1' REL1 WF1 CH1 HP1 IB11 IB21 IB31) as (WFC1 & U8P1 & PAYP & PAYT).
    pose proof (fillpath_sim29 hp (ac_pay F) (ac_cfg F) SC_FILE d1 c1 REL1 WF1 ltac:(unfold SC_FILE; lia)) as (FB & FRL & FW & FK).
    pose proof (fill_r29_prstep SC_FILE d1) as PS. pose proof (fill_r29_bytes SC_FILE d1) as FBY.
    set (P := to_bytes (d_prog d1)) in *.
    set (r := fill_r29 SC_FILE d1) in *.
    assert (PC1 : d_pc d1 <= d_fe d1) by exact (PA_model.mf_pcfe _ _ _ MF1).
    assert (Z0 : 0 <= 0) by reflexivity.
    assert (MFr : mf 0 d (snd r)) by exact (mf_trans 0 0 d d1 (snd r) MF1 (PA_model.prstep_mf _ _ PS PC1) Z0 Z0).
    pose proof FK as (KP & KC & KFE & KH & KT & KA & KB & KS & KN & KOB & KOW & KDG & KTE).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP1 ltac:(apply in_or_app; left; exact INB)) as BR.
    unfold rblock_range in BR.
     
    apply PA_fr_lib.implM_prefix'.
    apply s29_fill0.
    eapply evt_cut.
    { eapply (P_u16_u64.P_dsl_u16_spec (ac_sp F + S_V_OFF) c1 P m1 FR fc);
        [exact V1'| (unfold u8ro; rewrite E1; exact PAY1)| exact MEMI1| apply P_stage.opnd_of_u8_pre'; exact U8P1]. }
    cbv beta. intros ms' PO. unfold P_u16_u64.P_dsl_u16_post in PO.
    destruct PO as (y11 & y12 & y13 & y14 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2).
    rewrite (ret_pc_even S_F_RET_U16) by (unfold S_F_RET_U16; cbn; lia).
    pose proof U8P1 as (WFc1 & ALc1 & VPc1 & VBc1 & PLc1 & PCFE1 & FEPL1 & PPc1 & SEPc1).
    pose proof (P_u16_u64.u16_bounds (mv_frame_end c1) P (mv_pc c1) PCFE1) as [UR PC2R].
    set (u := fst (P_u16_u64.u16_fun (mv_frame_end c1) P (mv_pc c1))) in *.
    set (c2 := set_pc c1 (snd (P_u16_u64.u16_fun (mv_frame_end c1) P (mv_pc c1)))) in *.
    assert (WFc2 : vmc_wf c2) by exact (PA_mut.u16_wf c1 P WFc1 PCFE1).
    unfold P_stage.fill_src in FB, FRL. cbv zeta in FB, FRL.
    change (TakeModelS.u16_val c1 P) with u in FB, FRL.
    change (set_pc c1 (TakeModelS.u16_pc c1 P)) with c2 in FB, FRL.
    change (Z.of_N SC_FILE) with 65536 in FB, FRL.
    rewrite (Z.mod_small u (65536 + 1)) in FB, FRL by lia.
     
    assert (DJV : forall A n, A + n <= ac_sp F + S_V_OFF -> disjoint_from [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24)] A n).
    { intros A n H. cbn [disjoint_from]. split; [lia| exact I]. }
    assert (ST2 : stk psegsS m2 (ac_lo F) (ac_sp F)).
    { eapply (stk_transport_disjoint psegsS); [exact ST1| exact MU2| exact WM2| apply DJV; unfold S_V_OFF; lia]. }
    assert (SV2 : rw_cells psegsS m2 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
    { eapply (rw_cells_transport psegsS); [exact SV1| exact MU2| exact WM2|].
      apply DJV. rewrite cells_size_map_C8G, LSV. unfold S_V_OFF, S_DS_SAVES_OFF. lia. }
    assert (LOC2 : rw_cells psegsS m2 (ac_sp F - 336) [Cells.CB 232 loc1]).
    { eapply (rw_cells_transport psegsS); [exact LOC1| exact MU2| exact WM2|].
      apply DJV. cbn [cells_size csize]. unfold S_V_OFF. lia. }
    assert (PR12 : presS F (winArmS F) m1 m2).
    { apply (presS_of_munch_out29 F _ _ m1 m2 MU2 WM2). intros a Ha HC. cbn [outside].
      unfold pclientS in HC. destruct HC as [[H1 H2]|[(b & Hb & Hr)|[H1 H2]]].
      - clear - H1 H2. unfold winArmS, winVS, winDS, S_DS_FRAME, S_DS_SAVES_OFF, S_V_OFF in *. split; [lia| exact I].
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP1 (in_or_app _ _ _ (or_introl Hb))) as (Q1 & _ & _ & Q4 & Q5).
        clear - Hr Q1 Q4 Q5 AL ALO ARS. unfold S_V_OFF. split; [lia| exact I].
      - clear - H1 AL ALO ARS. unfold PRELRO_LO, GLOBALS_TOP, S_V_OFF in *. split; [lia| exact I]. }
    destruct (Z.eq_dec u 0) as [U0|UNZ].
    -  
      rewrite U0 in FB, FRL. cbn [Z.eqb fst snd] in FB, FRL.
      assert (E0 : fst r = []) by (unfold to_bytes in FB; exact (map_eq_nil _ _ FB)).
      rewrite U0. apply s29_fill_zero.
      assert (MC2 : MemInvSc librep hp F (snd r) st m2 c2).
      { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d1 (snd r) st m1 m2 _ c1 c2);
          first [ exact AOK | exact MC1 | exact MU2 | exact WM2 | exact MI2 | exact ST2 | exact V2 | exact FRL | exact FW
                | reflexivity
                | exact KP | exact KC | exact KFE | exact KH | exact KT | exact KA | exact KB | exact KS | exact KN
                | exact KOB | exact KOW | exact KDG | exact KTE
                | (unfold PA_fr_lib.wbelow; repeat constructor; cbn [fst snd]; unfold S_V_OFF; clear - ALO ARS; lia)
                | (let pp := fresh "pp" in let rr := fresh "rr" in let EPS := fresh "EPS" in
                   destruct PS as (pp & rr & EPS & _); rewrite EPS; apply Z.le_refl)
                | (match goal with |- ?G => idtac "S29_F0_MC2_LEFT" G end; fail 1) ]. }
      apply evt_done.
      rewrite E0.
      eapply (join29 F d (snd r) st m m2 c2 sv loc1 FR fc 1%N [] S_SC_FILE).
      all: first [ exact AOK | exact MC2 | exact ROOM | exact MFr | exact FRM | exact LSV | exact SV2 | exact LOC2
                 | exact (PA_fr_lib.presS_trans _ _ _ _ _ PR1 PR12)
                 | (match goal with |- Forall _ _ => constructor end)
                 | (cbn [length Z.of_nat]; lia)
                 | (left; reflexivity)
                 | (apply bytes_at_nil29; unfold S_SC_FILE; clear - AL; lia)
                 | (unfold S_SC_FILE; clear - AL; lia)
                 | lia
                 | (match goal with |- ?G => idtac "S29_F0_LEFT" G end; fail 1) ].
    -  
      assert (UP : 0 < u < 65536) by lia.
      replace (u =? 0) with false in FB, FRL by (symmetry; apply Z.eqb_neq; exact UNZ). cbn [fst snd] in FB, FRL.
      apply (s29_fill_pre _ m2 FR fc u); [exact UP|].
       
      destruct SB1 as (SBio & (fb & SF1) & SBas).
      assert (NLE : (Z.to_nat u <= 65536)%nat).
      { apply Nat2Z.inj_le. rewrite Z2Nat.id by lia. change (Z.of_nat 65536) with 65536. lia. }
      pose proof (rw_cells_split_CB psegsS m1 S_SC_FILE [] 65536 fb [] [Z.to_nat u; (65536 - Z.to_nat u)%nat]
                    SF1 ltac:(cbn [sum_nat]; rewrite Nat.add_0_r, Nat.add_comm; apply Nat.sub_add; exact NLE)) as SFS.
      cbn [mk_CB_cells app] in SFS.
      lazymatch type of SFS with rw_cells _ _ _ (Cells.CB _ ?b0' :: Cells.CB _ ?b1' :: _) =>
        set (jL := b0') in SFS; set (jR := b1') in SFS end.
      pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) SFS) as [SFL SFR]. cbn [cells_size csize Nat.add] in SFR. clear SFS.
      rewrite Nat.add_0_r in SFR.
      assert (LJL : length jL = Z.to_nat u) by (pose proof SFL as [[W0 _] _]; cbn in W0; exact (proj1 W0)).
      assert (ZL : Z.of_nat (Z.to_nat u) = u) by (apply Z2Nat.id; lia).
      assert (SCR : AddrPS.img_lo <= S_SC_FILE /\ S_SC_FILE + 65536 <= AddrPS.img_hi
                    /\ S_SC_FILE + 65536 <= TrampSysStmt.PLAN_TAB AddrPS.d_fabsent /\ S_SC_FILE + 65536 <= RERRNO)
        by (unfold S_SC_FILE, TrampSysStmt.PLAN_TAB, RERRNO; lia).
      assert (SFL2 : rw_cells psegsS m2 S_SC_FILE [Cells.CB (length jL) jL]).
      { rewrite LJL. eapply (rw_cells_transport psegsS); [exact SFL| exact MU2| exact WM2|].
        apply DJV. cbn [cells_size csize]. rewrite Nat.add_0_r, ZL. unfold S_V_OFF. clear - SCR AL ALO ARS UP. lia. }
      assert (SFR2 : rw_cells psegsS m2 (S_SC_FILE + Z.of_nat (Z.to_nat u)) [Cells.CB (65536 - Z.to_nat u) jR]).
      { eapply (rw_cells_transport psegsS); [exact SFR| exact MU2| exact WM2|].
        apply DJV. cbn [cells_size csize]. rewrite Nat.add_0_r, Nat2Z.inj_sub by exact NLE. rewrite ZL.
        change (Z.of_nat 65536) with 65536. unfold S_V_OFF. clear - SCR AL ALO ARS UP. lia. }
       
      eapply (s29_fill_loop (Z.to_nat u) _ (ac_sp F + S_V_OFF) S_SC_FILE 0 u jL c2 m2 FR fc);
        [ (unfold S_V_OFF; clear - AL ALO ARS; lia)
        | (unfold VSIZE, S_V_OFF; clear - ATR AB47; lia)
        | exact V2 | exact WFc2 | exact MI2 | exact SFL2
        | (clear - SCR AL; lia)
        | (rewrite LJL; exact ZL)
        | (clear - SCR AH UP; lia)
        | (left; unfold S_V_OFF; clear - SCR AL ALO ARS UP; lia)
        | lia
        | (rewrite ZL; lia)
        | ].
      intros m3 z14 z15.
      destruct (P_stage.fillw (Z.to_nat u) 0 (mv_rng c2) jL) as [bs' x'] eqn:EFW.
      intros V3 B3 MU3 WM3 MI3.
      rewrite (P_stage.fillw_fb (Z.to_nat u) 0 (mv_rng c2) jL ltac:(lia) ltac:(rewrite LJL; lia)) in EFW.
      cbn [Z.to_nat firstn app Nat.add] in EFW.
      rewrite (skipn_all2 jL) in EFW by (rewrite LJL; lia). rewrite app_nil_r in EFW.
      injection EFW as EBS EX. subst bs' x'.
      rewrite <- FB in B3.
      set (cF := set_rng c2 (PA_mut.fb_last (Z.to_nat u) (mv_rng c2))) in *.
      apply evt_done.
       
      pose proof (wmono_trans psegsS _ _ _ WM2 WM3) as WM13.
      set (WV := [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24); (ac_sp F + S_V_OFF + 168, ac_sp F + S_V_OFF + 176)]).
      assert (MUc : munch (WV ++ minvc_sysF.sys_winF) m1 m3).
      { unfold WV, minvc_sysF.sys_winF, minvc_sysS.sys_winS. cbn [app].
        refine (munch_trans _ _ _ _ (munch_weaken _ _ _ _ _ MU2) (munch_weaken _ _ _ _ _ MU3)).
        - intros x Hx. cbn [outside] in Hx |- *. destruct Hx as (X1 & X2 & X3 & X4 & X5 & _). split; [exact X1| exact I].
        - intros x Hx. cbn [outside] in Hx |- *. destruct Hx as (X1 & X2 & X3 & X4 & X5 & _).
          split; [clear - X5 UP; lia| split; [exact X2| exact I]]. }
      assert (OUTH : forall a, a < ATOP -> (a < AddrPS.img_lo \/ AddrPS.img_hi <= a) -> outside (WV ++ minvc_sysF.sys_winF) a).
      { intros a H1 H2. clear - H1 H2 AL ALO ARS SCR. unfold WV, minvc_sysF.sys_winF, minvc_sysS.sys_winS. cbn [outside app].
        unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, S_V_OFF in *.
        repeat split; try exact I; lia. }
      assert (STK3 : stk psegsS m3 (ac_lo F) (ac_sp F)).
      { eapply (stk_transport_disjoint psegsS); [exact ST1| exact MUc| exact WM13|].
        unfold WV, minvc_sysF.sys_winF, minvc_sysS.sys_winS. cbn [disjoint_from app].
        unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, S_V_OFF in *. clear - AL ALO ARS SCR.
        repeat split; try exact I; lia. }
      assert (SYS3 : TrampSysStmtS.sys_cells m3 (DslZlibS.zt_sys (d_t d1))).
      { eapply SysCellsP.sys_cells_magree; [exact (DrvAgree.magree_of_munch psegsS _ m2 m3 MU3 WM3)| |].
        - intros a Ha. cbn [outside]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, S_V_OFF in *.
          clear - Ha AL ALO ARS SCR UP. repeat split; try exact I; lia.
        - eapply SysCellsP.sys_cells_magree; [exact (DrvAgree.magree_of_munch psegsS _ m1 m2 MU2 WM2)| | exact SYS1].
          intros a Ha. cbn [outside]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, S_V_OFF in *.
          clear - Ha AL ALO ARS. repeat split; try exact I; lia. }
      assert (ERR3 : rw_cells psegsS m3 RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d1)))]).
      { eapply (rw_cells_transport psegsS); [| exact MU3| exact WM3|].
        - eapply (rw_cells_transport psegsS); [exact ERR1| exact MU2| exact WM2|].
          cbn [disjoint_from cells_size csize]. unfold RERRNO, S_V_OFF in *. clear - AL ALO ARS SCR.
          repeat split; try exact I; lia.
        - cbn [disjoint_from cells_size csize]. unfold RERRNO, S_V_OFF in *. clear - AL ALO ARS SCR UP.
          repeat split; try exact I; lia. }
      assert (SFR3 : rw_cells psegsS m3 (S_SC_FILE + Z.of_nat (Z.to_nat u)) [Cells.CB (65536 - Z.to_nat u) jR]).
      { eapply (rw_cells_transport psegsS); [exact SFR2| exact MU3| exact WM3|].
        cbn [disjoint_from cells_size csize]. rewrite Nat.add_0_r, Nat2Z.inj_sub by exact NLE. rewrite ZL.
        change (Z.of_nat 65536) with 65536. unfold S_V_OFF. clear - SCR AL ALO ARS UP. repeat split; try exact I; lia. }
      assert (SBF3 : exists fb', rw_cells psegsS m3 S_SC_FILE [Cells.CB 65536 fb']).
      { assert (X : rw_cells psegsS m3 S_SC_FILE ([Cells.CB (length jL) (to_bytes (fst r))] ++ [Cells.CB (65536 - Z.to_nat u) jR])).
        { apply (proj2 (rw_cells_app psegsS _ _ _ _)). split; [exact B3|]. cbn [cells_size csize]. rewrite Nat.add_0_r, LJL.
          exact SFR3. }
        pose proof (rw_cells_merge psegsS m3 S_SC_FILE [] _ [] (ltac:(rewrite app_nil_r; exact X))) as Y.
        cbn [app cells_size csize] in Y. rewrite !Nat.add_0_r, LJL in Y.
        replace (Z.to_nat u + (65536 - Z.to_nat u))%nat with 65536%nat in Y by (rewrite Nat.add_comm, Nat.sub_add; [reflexivity| exact NLE]).
        eexists. exact Y. }
      assert (LR3 : librep m3 (snd r) (pws cF) LA1 LBL1).
      { apply (LR_TSYS m1 m3 d1 (snd r) (pws c1) LA1 LBL1 (DslZlibS.zt_sys (d_t d1)) (DslZlibS.zt_errno (d_t d1)) LR1);
          first [ exact KH | exact KB | exact KA | (rewrite KT; symmetry; apply zt_same29) | idtac ]; try (destruct (LR_ZTINV _ _ _ _ _ LR1) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EZ); exact EZ).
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
        rewrite wa_unsigned by (unfold PDSL_STATICS in AR; clear - AR AH; lia).
        destruct AR as [[A1 A2]|A3]; [apply OUTH; clear - A1 A2; lia|].
        unfold WV, minvc_sysF.sys_winF, minvc_sysS.sys_winS. cbn [outside app].
        unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, PDSL_STATICS, S_SC_FILE, S_V_OFF in *.
        clear - A3 AL ALO ARS. repeat split; try exact I; lia. }
      assert (MC3 : MemInvSc librep hp F (snd r) st m3 cF).
      { eapply (minvc_sysF.minvc_sysF librep hp F d1 (snd r) st m1 m3 WV c1 cF LA1 LBL1 (DslZlibS.zt_sys (d_t d1))
                  (DslZlibS.zt_errno (d_t d1)) AOK NL1); try reflexivity.
        all: first [ exact MUc | exact WM13 | exact MI3 | exact STK3 | exact SYS3 | exact ERR3 | exact SBF3 | exact V3 | exact LR3
                   | exact FRL | exact FW
                   | exact KA | exact KH | exact KB | exact KP | exact KC | exact KS | exact KN
                   | (rewrite KT; symmetry; apply zt_same29)
                   | (unfold WV, PA_fr_lib.wbelow; repeat constructor; cbn [fst snd]; unfold S_V_OFF; clear - ALO ARS; lia)
                   | (let pp := fresh "pp" in let rr := fresh "rr" in let EPS := fresh "EPS" in
                      destruct PS as (pp & rr & EPS & _); rewrite EPS; reflexivity)
                   | (match goal with |- ?G => idtac "S29_F1_MC3_LEFT" G end; fail 1) ]. }
       
      assert (DJ3 : forall A n, ac_lo F <= A -> A + n <= ac_sp F ->
                     disjoint_from [(S_SC_FILE, S_SC_FILE + u); (ac_sp F + S_V_OFF + 168, ac_sp F + S_V_OFF + 176)] A n).
      { intros A n H1 H2. cbn [disjoint_from]. unfold S_V_OFF. clear - H1 H2 SCR AL ALO ARS UP. repeat split; try exact I; lia. }
      assert (SV3 : rw_cells psegsS m3 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
      { eapply (rw_cells_transport psegsS); [exact SV2| exact MU3| exact WM3|].
        apply DJ3; rewrite ?cells_size_map_C8G, ?LSV; unfold S_DS_SAVES_OFF; clear - ARS; lia. }
      assert (LOC3 : rw_cells psegsS m3 (ac_sp F - 336) [Cells.CB 232 loc1]).
      { eapply (rw_cells_transport psegsS); [exact LOC2| exact MU3| exact WM3|].
        apply DJ3; cbn [cells_size csize]; clear - ARS; lia. }
      assert (PR23 : presS F (winArmS F) m2 m3).
      { apply (presS_of_munch_out29 F _ _ m2 m3 MU3 WM3). intros a Ha HC.
        unfold pclientS in HC. destruct HC as [[H1 H2]|[(b & Hb & Hr)|[H1 H2]]].
        - cbn [outside]. clear - H1 H2 SCR AL ALO ARS UP.
          unfold winArmS, winVS, winDS, S_DS_FRAME, S_DS_SAVES_OFF, S_V_OFF in *. repeat split; try exact I; lia.
        - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP1 (in_or_app _ _ _ (or_introl Hb))) as (Q1 & _ & _ & Q4 & Q5).
          cbn [outside]. clear - Hr Q1 Q4 Q5 SCR AL ALO ARS UP. unfold S_V_OFF. repeat split; try exact I; lia.
        - cbn [outside]. clear - H1 H2 SCR AL ALO ARS UP.
          unfold PRELRO_LO, GLOBALS_TOP, S_V_OFF in *.
          repeat split; try exact I;
            first [ lia
                  | (intros X; apply H2; unfold plib_wS; left;
                     unfold PLIB_W_LO, PLIB_W_HI, TrampSysStmt.PLAN_TAB, S_SC_FILE in *; lia)
                  | (match goal with |- ?G => idtac "S29_PR23_LEFT" G end; fail 1) ]. }
       
      assert (LFR : length (to_bytes (fst r)) = length jL) by (pose proof B3 as [[W3 _] _]; cbn in W3; exact (proj1 W3)).
      rewrite PA_fr_lib.to_bytes_length in LFR.
      assert (BAT3 : bytes_at psegsS m3 S_SC_FILE (to_bytes (fst r))).
      { pose proof (rw_cells_bytes_at psegsS m3 S_SC_FILE _ B3) as X. cbn [cells_bytes cbytes] in X.
        rewrite app_nil_r in X. exact X. }
      replace (Z_to_bv 64 u) with (Z_to_bv 64 (Z.of_nat (length (fst r)))) by (rewrite LFR, LJL, ZL; reflexivity).
      eapply (join29 F d (snd r) st m m3 cF sv loc1 FR fc 1%N (fst r) S_SC_FILE).
      all: first [ exact AOK | exact MC3 | exact ROOM | exact MFr | exact FRM | exact LSV | exact SV3 | exact LOC3 | exact FBY
                 | exact BAT3
                 | exact (PA_fr_lib.presS_trans _ _ _ _ _ PR1 (PA_fr_lib.presS_trans _ _ _ _ _ PR12 PR23))
                 | (rewrite LFR, LJL, ZL; lia)
                 | (unfold S_SC_FILE; clear - AL SCR; lia)
                 | (right; rewrite LFR, LJL, ZL;
                    assert (SPDR : bv_unsigned (Z_to_bv 64 (ac_sp F - 336)) = ac_sp F - 336) by (apply unsigned_lit; lia);
                    assert (EA : errno_addr (Z_to_bv 64 RATP) = RERRNO)
                      by (first [unfold errno_addr| idtac]; rewrite (unsigned_lit RATP) by (unfold RATP; lia);
                          unfold RATP, RERRNO; reflexivity);
                    rewrite SPDR, EA; clear - SCR AL ALO ARS UP; repeat split; lia)
                 | lia
                 | (match goal with |- ?G => idtac "S29_F1_LEFT" G end; fail 1) ].
  Qed.

  

  Lemma hget29 : forall (F : actxS) (d d1 : DS) (st : PState) (m m1 : mem) (c1 : vmc) (sv : list word) (loc1 : list byte)
      (FR : bvmap 5 word) (fc : bv 32) (src : N) (kind : Z)
      (ra t0 t1 t2 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    (src = 2%N /\ kind = K_RAW) \/ (src = 3%N /\ kind = K_ZBUF) ->
    sactx_ok F -> MemInvSc librep hp F d1 st m1 c1 -> dinv d1 -> arm_room d -> mf 0 d d1 -> frm0 fc ->
    length sv = 13%nat -> rw_cells psegsS m1 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv) ->
    rw_cells psegsS m1 (ac_sp F - 336) [Cells.CB 232 loc1] -> presS F (winArmS F) m m1 ->
    implM psegsS (bindD (hsrc_m29 kind) (fset_tail src) d1) st
      (arm_postS librep hp F 29%N d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP))
      (MS (mkR ra (Z_to_bv 64 (ac_sp F - 336)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) t0 t1 t2 (Z_to_bv 64 (ac_sp F + S_V_OFF))
               (Z_to_bv 64 1) x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 (Z.of_N src))
               x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 S_F_HGET) fc None m1 (seg_rom psegsS)).
  Proof.
    intros F d d1 st m m1 c1 sv loc1 FR fc src kind ra t0 t1 t2 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24
           x25 x26 x27 x28 x29 x30 x31 KS AOK MC1 DI1 ROOM MF1 FRM LSV SV1 LOC1 PR1.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold ARM_STACK_S, S_TR_FRAME, S_DS_FRAME in *.
    destruct (proj1 (MemInvSc_NL librep hp F d1 st m1 c1) MC1) as (LA1 & LBL1 & NL1 & LR1).
    pose proof NL1 as (V1' & REL1 & WF1 & CH1 & SCR1 & HP1 & CB1 & AEF1 & SO1 & PAY1 & CFG1 & IB11 & IB21 & IB31
                       & ERR1 & UP1 & UR1 & SYS1 & SB1 & MEMI1 & ST1 & AUX1 & GZ1).
    assert (PC1 : d_pc d1 <= d_fe d1) by exact (PA_model.mf_pcfe _ _ _ MF1).
    assert (SRC4 : (src < 4)%N) by (destruct KS as [[-> _]|[-> _]]; lia).
     
    pose proof (rw_cells_split_CB psegsS m1 (ac_sp F - 336) [] 232 loc1 [] [64%nat; 8%nat; 160%nat] LOC1
                  ltac:(reflexivity)) as LS.
    cbn [mk_CB_cells app] in LS.
    lazymatch type of LS with rw_cells _ _ _ (Cells.CB _ ?x0 :: Cells.CB _ ?x1 :: Cells.CB _ ?x2 :: _) =>
      set (j0 := x0) in LS; set (j1 := x1) in LS; set (j2 := x2) in LS end.
    pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) LS) as [LB0 LS']. cbn [cells_size csize Nat.add] in LS'.
    pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) LS') as [LB1 LB2]. cbn [cells_size csize Nat.add] in LB2.
    clear LS LS'.
    change (Z.of_nat 64) with 64 in LB1, LB2. change (Z.of_nat 8) with 8 in LB2.
    replace (ac_sp F - 336 + 64 + 8) with (ac_sp F - 336 + 72) in LB2 by lia.
    apply P_stage.rw_cells_CB8_C8 in LB1.
     
    assert (SPL : AddrPS.img_hi <= ac_sp F - 336) by (clear - AL ALO ARS; lia).
    assert (SPH : ac_sp F - 336 + 336 < 2^64) by (clear - ATR AB47; lia).
    apply PA_fr_lib.implM_prefix'.
    eapply (s29_hget0 _ (ac_sp F - 336) (Z.of_N src) m1 FR fc);
      [exact SPL| exact SPH| (destruct KS as [[-> _]|[-> _]]; [left| right]; reflexivity)| exact LB1| exact MEMI1|].
    intros m2 C0 MU2 WM2 MI2.
    assert (ST2 : stk psegsS m2 (ac_lo F) (ac_sp F)).
    { eapply (stk_over_cells29 m1 m2 _ _ (ac_sp F - 336 + 64) [C8 (Z_to_bv 64 0)]); [exact ST1| lia| cbn; lia| | exact WM2| exact C0].
      cbn [cells_size csize]. replace (ac_sp F - 336 + 64 + Z.of_nat 8) with (ac_sp F - 336 + 72) by lia. exact MU2. }
    assert (V2 : VAT psegsS m2 (ac_sp F + S_V_OFF) c1).
    { unfold VAT in *. eapply (rw_cells_transport psegsS); [exact V1'| exact MU2| exact WM2|].
      cbn [disjoint_from]. unfold S_V_OFF. split; [lia| exact I]. }
    assert (MC2 : MemInvSc librep hp F d1 st m2 c1).
    { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d1 d1 st m1 m2 [(ac_sp F - 336 + 64, ac_sp F - 336 + 72)] c1 c1);
        try reflexivity;
        first [ exact AOK| exact MC1| exact MU2| exact WM2| exact MI2| exact ST2| exact V2| exact REL1| exact WF1
              | (unfold PA_fr_lib.wbelow; repeat constructor; cbn [fst snd]; unfold S_V_OFF; lia) | apply Z.le_refl ]. }
    assert (PR12 : presS F (winArmS F) m1 m2).
    { apply (presS_of_munch_out29 F _ _ m1 m2 MU2 WM2). intros a Ha HC. cbn [outside].
      unfold pclientS in HC. destruct HC as [[H1 H2]|[(b & Hb & Hr)|[H1 H2]]].
      - split; [| exact I]. destruct (Z_lt_le_dec a (ac_sp F - 336 + 72)) as [LT|GE]; [| lia].
        destruct (Z_lt_le_dec a (ac_sp F - 336 + 64)) as [LT'|GE']; [lia|].
        exfalso. apply H2. right. unfold winDS, S_DS_FRAME, S_DS_SAVES_OFF. lia.
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP1 (in_or_app _ _ _ (or_introl Hb))) as (R1 & _ & _ & R4 & R5).
        split; [lia| exact I].
      - split; [| exact I]. unfold PRELRO_LO, GLOBALS_TOP in H1. lia. }
    replace (Z_to_bv 64 (if Z.of_N src =? 2 then 1 else 2)) with (Z_to_bv 64 kind)
      by (destruct KS as [[-> ->]|[-> ->]]; reflexivity).
    apply evt_done.
     
    unfold hsrc_m29. apply implM_bind_ret29.
    eapply implMD_mono.
    { unfold hget0_siteS.S_DSL_HGET0 in *.
      eapply (hgetN_siteS gz_defrep gz_infrep gz_rhinv gz_whinv librep hp LR_FRAME LR_VM LR_KINDS LR_HP_NZ F d1 st m2 c1 kind
                (ac_sp F - 336 + 64) (Z_to_bv 64 0));
        first [ exact AOK| exact MC2| exact C0
              | (destruct KS as [[_ ->]|[_ ->]]; cbn; tauto)
              | (unfold S_DS_FRAME, S_DS_SAVES_OFF; lia)
              | (match goal with |- ?G => idtac "S29_HG_LEFT" G end; fail 1) ]. }
    cbv beta. intros [w d2'] st3 ms3 PO.
    destruct PO as (y13 & y14 & y15 & y16 & m3 & -> & -> & ED & MC3 & A0R & FOUND & MU3 & WM3 & PR3).
    cbn [fst snd] in ED, MC3, A0R, FOUND |- *. subst d2'.
    rewrite (ret_pc_even S_F_RET_HGET) by (unfold S_F_RET_HGET; cbn; lia).
    unfold wz in *.
    assert (PCB : d_pc d1 <= hget0_siteS.hget0_pcS d1 <= d_fe d1).
    { unfold hget0_siteS.hget0_pcS. destruct (Z.ltb_spec (d_pc d1) (d_fe d1)); lia. }
    set (d2 := sd_pc d1 (hget0_siteS.hget0_pcS d1)) in *.
    set (c2 := set_pc c1 (hget0_siteS.hget0_pcS d1)) in *.
    assert (Z0 : 0 <= 0) by reflexivity.
    assert (MF2 : mf 0 d d2) by exact (mf_trans 0 0 d d1 d2 MF1 (mf_sd_pcG d1 _ PCB) Z0 Z0).
     
    assert (WH : forall A n, A + n <= ac_sp F - 336 + 64 \/ ac_sp F - 336 + 72 <= A -> 0 <= n -> A + n <= ac_sp F ->
                  disjoint_from [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24); (ac_sp F - 336 + 64, ac_sp F - 336 + 64 + 8)] A n).
    { intros A n H1 H2 H3. cbn [disjoint_from]. unfold S_V_OFF. split; [lia| split; [lia| exact I]]. }
    assert (SV3 : rw_cells psegsS m3 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
    { eapply (rw_cells_transport psegsS); [| exact MU3| exact WM3|].
      - eapply (rw_cells_transport psegsS); [exact SV1| exact MU2| exact WM2|].
        cbn [disjoint_from]. rewrite cells_size_map_C8G, LSV. unfold S_DS_SAVES_OFF. split; [lia| exact I].
      - rewrite cells_size_map_C8G, LSV. apply WH; unfold S_DS_SAVES_OFF; lia. }
    assert (L03 : rw_cells psegsS m3 (ac_sp F - 336) [Cells.CB 64 j0]).
    { eapply (rw_cells_transport psegsS); [| exact MU3| exact WM3| apply WH; cbn; lia].
      eapply (rw_cells_transport psegsS); [exact LB0| exact MU2| exact WM2| cbn; split; [lia| exact I]]. }
    assert (L23 : rw_cells psegsS m3 (ac_sp F - 336 + 72) [Cells.CB 160 j2]).
    { eapply (rw_cells_transport psegsS); [| exact MU3| exact WM3| apply WH; cbn; lia].
      eapply (rw_cells_transport psegsS); [exact LB2| exact MU2| exact WM2| cbn; split; [lia| exact I]]. }
    assert (BAND3 : forall w8, rw_cells psegsS m3 (ac_sp F - 336 + 64) [C8 w8] ->
                     exists loc', rw_cells psegsS m3 (ac_sp F - 336) [Cells.CB 232 loc']).
    { intros w8 U.
      assert (X : rw_cells psegsS m3 (ac_sp F - 336) ([Cells.CB 64 j0] ++ [C8 w8] ++ [Cells.CB 160 j2])).
      { apply (proj2 (rw_cells_app psegsS _ _ _ _)). split; [exact L03|]. cbn [cells_size csize Nat.add].
        apply (proj2 (rw_cells_app psegsS _ _ _ _)).
        replace (ac_sp F - 336 + Z.of_nat 64) with (ac_sp F - 336 + 64) by lia. split; [exact U|].
        cbn [cells_size csize Nat.add]. replace (ac_sp F - 336 + 64 + Z.of_nat 8) with (ac_sp F - 336 + 72) by lia. exact L23. }
      pose proof (rw_cells_merge psegsS m3 (ac_sp F - 336) [] _ [] (ltac:(rewrite app_nil_r; exact X))) as Y.
      cbn [app cells_size csize Nat.add] in Y. eexists. exact Y. }
    assert (PR03 : presS F (winArmS F) m m3).
    { eapply PA_fr_lib.presS_trans; [exact PR1|]. eapply PA_fr_lib.presS_trans; [exact PR12| exact PR3]. }
    destruct w as [[slot e]|].
    2: {  
      unfold fset_tail, hsrc29. cbv iota. apply implMD_ret.
      apply s29_hget_null. apply evt_done.
      destruct (BAND3 _ FOUND) as (loc' & LOC3).
      unfold arm_postS.
      do 31 eexists. split; [reflexivity|].
      split; [exact FRM|]. split; [unfold DSL_SKIP; lia|].
      split; [eexists; exact MC3|].
      split; [exact SV3|]. split; [exact LOC3|]. split; [exact PR03|].
      eapply mf_arm_frame; [exact MF2| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]. }
     
    destruct FOUND as (SL & EE & HK & HPN & HPA & P0 & U3).
    set (pv := hget0_siteS.hget0_a0S c1 (Some (slot, e))) in *.
    destruct (proj1 (MemInvSc_NL librep hp F d2 st m3 c2) MC3) as (LA3 & LBL3 & NL3 & LR3).
    pose proof NL3 as (V3 & REL3 & WF3 & CH3 & SCR3 & HP3 & CB3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33
                       & ERR3 & UP3 & UR3 & SYS3 & SB3 & MEMI3 & ST3 & AUX3 & GZ3).
    pose proof WF3 as WF30. destruct WF30 as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ WHL3 _ _ _ _ _].
    destruct (LR_KINDS m3 d2 (pws c2) LA3 LBL3 LR3) as (KE & KG & KFD).
    assert (EN : nthN slot (d_h d2) h_empty = e) by (symmetry; exact EE).
    assert (EIN : In e (d_h d2)).
    { rewrite <- EN. rewrite nthN_nth. apply nth_In. rewrite WHL3. lia. }
    pose proof (KE e EIN) as (_ & _ & _ & _ & KRAW & KZBUF & _ & _).
    assert (OB : exists o bs, h_p e = Some o /\ (o = ZO_raw bs \/ o = ZO_zbuf bs)).
    { destruct KS as [[_ ->]|[_ ->]].
      - destruct (proj1 KRAW HK) as (bs & HPE). exists (ZO_raw bs), bs. split; [exact HPE| left; reflexivity].
      - destruct (proj1 KZBUF HK) as (bs & HPE). exists (ZO_zbuf bs), bs. split; [exact HPE| right; reflexivity]. }
    destruct OB as (o & bs & HPE & OBS).
    destruct (LR_BYTES m3 d2 (pws c2) LA3 LBL3 slot o bs LR3 SL ltac:(rewrite EN; exact HPE) OBS)
      as (HN & BAT & (p0 & A & t & INA & PVA & LTt)).
    rewrite EN in HN.
    assert (PVE : pv = A + 16) by exact PVA.
    assert (BATv : bytes_at psegsS m3 pv (to_bytes bs)) by exact BAT.
    assert (BYB : Forall (fun b => 0 <= b < 256) bs).
    { pose proof (proj1 (Forall_forall _ _) (di_bytes d1 DI1) e EIN) as HB.
      apply HB. destruct OBS as [<- | <-]; [left| right]; exact HPE. }
    assert (TB : 16 <= t <= 16 + 65536)
      by exact (arena_chain_size29 m3 _ _ LA3 p0 A t CH3 (PA_fr_lib.In_lib_arena _ _ INA)).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3
                  ltac:(apply in_or_app; right; apply in_or_app; left; exact (PA_fr_lib.In_lib_arena _ _ INA)))
      as (Q1 & Q2 & Q3 & Q4 & Q5).
    cbn [blk_addr blk_size fst snd] in Q1, Q2, Q3, Q4, Q5.
    assert (ZOB : DslZlibS.zobj_bytes o = bs) by (destruct OBS as [-> | ->]; reflexivity).
     
    unfold hsrc29. cbv iota. rewrite HPE. cbv iota. rewrite HN, ZOB, ltakeN_zlen29.
     
    apply PA_fr_lib.implM_prefix'.
    eapply (s29_hget_ok _ (ac_sp F - 336) pv m3 FR fc (Z_to_bv 64 (h_n e))); [exact SPL| exact SPH| lia| exact U3|].
    apply evt_done.
    replace (Z_to_bv 64 (h_n e)) with (Z_to_bv 64 (Z.of_nat (length bs))) by (rewrite HN; reflexivity).
    destruct (BAND3 _ U3) as (loc3 & LOC3).
    assert (SPDR : bv_unsigned (Z_to_bv 64 (ac_sp F - 336)) = ac_sp F - 336) by (apply unsigned_lit; lia).
    assert (EA : errno_addr (Z_to_bv 64 RATP) = RERRNO).
    { first [unfold errno_addr| idtac]. rewrite (unsigned_lit RATP) by (unfold RATP; lia). unfold RATP, RERRNO.
      reflexivity. }
    assert (APART : TrampSysStmt.buf_apart AddrPS.d_fabsent 32 pv (Z.of_nat (length bs)) (Z_to_bv 64 (ac_sp F - 336))
                      (Z_to_bv 64 RATP)).
    { right. rewrite SPDR, EA, PVE. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO.
      clear - Q1 Q2 Q3 Q4 Q5 LTt TB AL ALO ARS. unfold zlength in *.
      first [lia | (repeat match goal with H : ?T |- _ => idtac "HYP" H T; revert H end;
                    match goal with |- ?G => idtac "GOAL" G end; fail)]. }
    eapply (join29 F d d2 st m m3 c2 sv loc3 FR fc src bs pv).
    all: first [ exact AOK | exact MC3 | exact ROOM | exact MF2 | exact FRM | exact LSV | exact SV3 | exact LOC3 | exact PR03
               | exact SRC4 | exact BYB | exact BATv
               | (unfold zlength in HN; clear - HN LTt TB; unfold zlength in *; lia)
               | (clear - P0 A0R; lia)
               | (right; rewrite SPDR, EA, PVE; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO;
                  clear - Q1 Q2 Q3 Q4 Q5 LTt TB AL ALO ARS; unfold zlength in *; lia)
               | (match goal with |- ?G => idtac "S29_HJ_LEFT" G end; fail 1) ].
  Qed.

  Theorem fset_S_core : arm_stmtSx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 29%N.
  Proof.
    unfold arm_stmtSx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MC] DI ROOM NB0 LSV SV LOC -> -> FRM FSZ GROOM _.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    unfold ARM_STACK_S, S_TR_FRAME, S_DS_FRAME in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in RM2, RM3.
    cbn [dtD_step zlib_targetSP zlib_targetS zlib_targetS_e]. unfold z_stepS.
    change ((29 =? 27)%N) with false. change ((28 <=? 29)%N) with true. cbv iota.
    apply PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    first [ rewrite (proj2 (Z.ltb_ge _ _) (proj1 (FSZ ltac:(lia)))) | rewrite (proj2 (Z.ltb_ge _ _) (FSZ ltac:(lia))) ].
    rewrite Z29S. unfold SysArmsS.op_file_set.
    rewrite <- S_F_ENTRY_arm. unfold wz in *.
    assert (ND : (S_VNOTE_DEPTH <=? 65536) = true) by (vm_compute; reflexivity). apply Z.leb_le in ND.
    assert (SPD16 : (ac_sp F - 336) mod 16 = 0) by (rewrite Zminus_mod, A16; reflexivity).
    destruct (proj1 (MemInvSc_NL librep hp F d st m c) MC) as (LA & LBL & NL & LR).
    pose proof NL as (V & REL & WF & CH & SCR & HP & CB & AEF & SO & PAY & CFG & IB1 & IB2 & IB3
                      & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & GZ).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20
                       & E21 & E22 & E23 & E24 & E25 & E26 & HSR & E27 & E28).
    pose proof WF as WF0. destruct WF0 as [WP _ WPL _ WCUR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ WHL _ _ _ _ _].
    pose proof (PA_lib.u8_pre_ofA hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & U8P & PAYP0 & PAYT0).
     
    eapply (PA_lib.implMD_run_bind _ (A26D.choiceD 4)); [intros st0; apply A26D.dsl_choice_run|].
    apply PA_fr_lib.implM_prefix'.
    destruct (Z.leb_spec (d_fe d) (d_pc d)) as [GE|LT].
    -  
      assert (CH0 : A26D.choiceD 4 d = (0%N, d))
        by (unfold A26D.choiceD, A26D.u8D; rewrite (proj2 (Z.leb_le _ _) GE); reflexivity).
      rewrite CH0. cbn [fst snd].
      eapply (s29_choice_end _ (ac_sp F + S_V_OFF) c (to_bytes (d_prog d)) m FR fc);
        [exact V| exact U8P| rewrite E3, E5; exact GE|].
      intros z10 z11.
      apply evt_done.
      match goal with |- implM _ _ ?st0 _ ?MS0 =>
        eapply implMD_bind with (Q1 := fun r s' ms' => r = (Some (fst (A26D.takeD SC_FILE d)), snd (A26D.takeD SC_FILE d))
                                                      /\ s' = st0 /\ ms' = MS0) end.
      { change ((0 =? 0)%N) with true. cbv iota.
        eapply (PA_lib.implMD_run_bind _ (A26D.takeD SC_FILE)); [intros st0; apply A26D.dsl_take_run|].
        cbv beta. apply implMD_ret. apply evt_done. split; [reflexivity| split; reflexivity]. }
      intros aa d' s' ms' (EA & -> & ->). injection EA as -> ->.
      match goal with |- implM ?sg _ ?st0 ?Q0 ?ms0 =>
        change (implM sg (fset_tail 0 (Some (fst (A26D.takeD SC_FILE d))) (snd (A26D.takeD SC_FILE d))) st0 Q0 ms0) end.
      eapply (take29 F d d st m m c sv loc FR fc);
        first [ exact AOK | exact MC | exact ROOM | exact FRM | exact LSV | exact SV | exact LOC
              | exact (mf_refl29 d RM1) | apply PA_fr_lib.presS_refl
              | (match goal with |- ?G => idtac "S29_GE_LEFT" G end; fail 1) ].
    -  
      set (b0 := znth (d_prog d) (d_pc d)).
      assert (CH1 : A26D.choiceD 4 d = ((Z.to_N b0 mod 4)%N, sd_pc d (d_pc d + 1)))
        by (unfold A26D.choiceD, A26D.u8D; rewrite (proj2 (Z.leb_gt _ _) LT); reflexivity).
      rewrite CH1. cbn [fst snd].
      eapply (s29_choice_byte _ (ac_sp F + S_V_OFF) c (to_bytes (d_prog d)) m FR fc);
        [exact V| (unfold u8ro; rewrite E1; exact PAY)| exact MEMI| exact U8P| rewrite E3, E5; exact LT|].
      intros m1 z10 z11 z12 V1 MI1 MU1 WM1.
      assert (B0R : 0 <= b0 < 256).
      { unfold b0, znth. destruct (Z.ltb_spec (d_pc d) 0); [lia|].
        destruct (nth_error (d_prog d) (Z.to_nat (d_pc d))) eqn:EN.
        - rewrite (nth_error_nth _ _ _ EN). exact (proj1 (Forall_forall _ _) WP _ (nth_error_In _ _ EN)).
        - rewrite nth_overflow by (apply nth_error_None; exact EN). lia. }
      assert (UV : P_aflag.u8_val c (to_bytes (d_prog d)) = b0).
      { rewrite (u8_model29 d c E3 E5 WP ltac:(lia)). rewrite (proj2 (Z.leb_gt _ _) LT). reflexivity. }
      assert (UPC : P_aflag.u8_pc c = d_pc d + 1).
      { rewrite (u8_pc_model29 d c E3 E5). rewrite (proj2 (Z.leb_gt _ _) LT). reflexivity. }
      rewrite UV. rewrite UPC in V1.
      set (pc1 := d_pc d + 1) in *. set (d1 := sd_pc d pc1) in *.
      assert (PCB : d_op_off d <= pc1 <= d_fe d) by (unfold pc1; lia).
      assert (STV : stk psegsS m1 (ac_lo F) (ac_sp F)).
      { eapply (stk_transport_disjoint psegsS); [exact ST| exact MU1| exact WM1| cbn; unfold S_V_OFF; split; [lia| exact I]]. }
      assert (MC1 : MemInvSc librep hp F d1 st m1 (set_pc c pc1)).
      { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d d1 st m m1 [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24)] c
                  (set_pc c pc1));
          first [ exact AOK| exact MC| exact MU1| exact WM1| exact MI1| exact STV| exact V1
                | (apply vm_rel_sd_pc29; exact REL) | (apply vm_wf_sd_pc29; [exact WF| exact PCB])
                | reflexivity | (unfold d1; destruct d; reflexivity) | apply Z.le_refl
                | (unfold PA_fr_lib.wbelow; repeat constructor; cbn; unfold S_V_OFF; lia) ]. }
      assert (MF1 : mf 0 d d1) by (apply mf_sd_pcG; unfold pc1; lia).
      assert (DI1 : dinv d1) by (apply dinv_sd_pc29; [exact DI| exact PCB]).
      assert (LOC1 : rw_cells psegsS m1 (ac_sp F - 336) [Cells.CB 232 loc]).
      { eapply (rw_cells_transport psegsS); [exact LOC| exact MU1| exact WM1|].
        cbn [disjoint_from cells_size csize]. unfold S_V_OFF. split; [lia| exact I]. }
      assert (SV1 : rw_cells psegsS m1 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
      { eapply (rw_cells_transport psegsS); [exact SV| exact MU1| exact WM1|].
        cbn [disjoint_from]. rewrite cells_size_map_C8G, LSV. unfold S_V_OFF, S_DS_SAVES_OFF. split; [lia| exact I]. }
      assert (PR01 : presS F (winArmS F) m m1).
      { apply (presS_of_munch_out29 F _ _ m m1 MU1 WM1). intros a Ha HC. cbn [outside].
        unfold pclientS in HC. destruct HC as [[H1 H2]|[(b & Hb & Hr)|[H1 H2]]].
        - clear - H1 H2. unfold winArmS, winVS, winDS, S_DS_FRAME, S_DS_SAVES_OFF, S_V_OFF in *. split; [lia| exact I].
        - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (Q1 & _ & _ & Q4 & Q5).
          clear - Hr Q1 Q4 Q5 AL ALO ARS. unfold S_V_OFF. split; [lia| exact I].
        - clear - H1 AL ALO ARS. unfold PRELRO_LO, GLOBALS_TOP, S_V_OFF in *. split; [lia| exact I]. }
      pose proof (Z.mod_pos_bound b0 4 ltac:(lia)) as RB.
      replace ((Z.to_N b0 mod 4)%N) with (Z.to_N (b0 mod 4)) by (rewrite Z2N.inj_mod by lia; reflexivity).
      assert (RC : b0 mod 4 = 0 \/ b0 mod 4 = 1 \/ b0 mod 4 = 2 \/ b0 mod 4 = 3) by lia.
      destruct RC as [RK|[RK|[RK|RK]]]; rewrite RK.
      +  
        change (Z.to_N 0) with 0%N. change (S_F_TARGET 0) with S_F_TAKE.
        apply evt_done.
        match goal with |- implM _ _ ?st0 _ ?MS0 =>
          eapply implMD_bind with (Q1 := fun r s' ms' => r = (Some (fst (A26D.takeD SC_FILE d1)), snd (A26D.takeD SC_FILE d1))
                                                        /\ s' = st0 /\ ms' = MS0) end.
        { change ((0 =? 0)%N) with true. cbv iota.
          eapply (PA_lib.implMD_run_bind _ (A26D.takeD SC_FILE)); [intros st0; apply A26D.dsl_take_run|].
          cbv beta. apply implMD_ret. apply evt_done. split; [reflexivity| split; reflexivity]. }
        intros aa d' s' ms' (EA & -> & ->). injection EA as -> ->.
        match goal with |- implM ?sg _ ?st0 ?Q0 ?ms0 =>
          change (implM sg (fset_tail 0 (Some (fst (A26D.takeD SC_FILE d1))) (snd (A26D.takeD SC_FILE d1))) st0 Q0 ms0) end.
        eapply (take29 F d d1 st m m1 (set_pc c pc1) sv loc FR fc);
          first [ exact AOK | exact MC1 | exact ROOM | exact FRM | exact LSV | exact SV1 | exact LOC1 | exact MF1 | exact PR01
                | (match goal with |- ?G => idtac "S29_B0_LEFT" G end; fail 1) ].
      +  
        change (Z.to_N 1) with 1%N. change (S_F_TARGET 1) with S_F_FILL.
        apply evt_done.
        match goal with |- implM _ _ ?st0 _ ?MS0 =>
          eapply implMD_bind with (Q1 := fun r s' ms' => r = (Some (fst (fill_r29 SC_FILE d1)), snd (fill_r29 SC_FILE d1))
                                                        /\ s' = st0 /\ ms' = MS0) end.
        { change ((1 =? 0)%N) with false. change ((1 =? 1)%N) with true. cbv iota.
          eapply (PA_lib.implMD_run_bind _ (A26D.boundedD SC_FILE)); [intros st0; apply A26D.dsl_bounded_run|].
          unfold fill_r29. destruct (A26D.boundedD SC_FILE d1) as [n d3]. cbn [fst snd]. cbv beta.
          destruct (n =? 0)%N.
          - apply implMD_ret. apply evt_done. split; [reflexivity| split; reflexivity].
          - eapply (PA_lib.implMD_run_bind _ (A26D.fillD n)); [intros st0; apply A26D.dsl_fill_run|].
            cbv beta. apply implMD_ret. apply evt_done. split; [reflexivity| split; reflexivity]. }
        intros aa d' s' ms' (EA & -> & ->). injection EA as -> ->.
        match goal with |- implM ?sg _ ?st0 ?Q0 ?ms0 =>
          change (implM sg (fset_tail 1 (Some (fst (fill_r29 SC_FILE d1))) (snd (fill_r29 SC_FILE d1))) st0 Q0 ms0) end.
        eapply (fill29 F d d1 st m m1 (set_pc c pc1) sv loc FR fc);
          first [ exact AOK | exact MC1 | exact ROOM | exact FRM | exact LSV | exact SV1 | exact LOC1 | exact MF1 | exact PR01
                | (match goal with |- ?G => idtac "S29_B1_LEFT" G end; fail 1) ].
      +  
        change (Z.to_N 2) with 2%N. change (S_F_TARGET 2) with S_F_HGET.
        apply evt_done.
        match goal with |- implM ?sg _ ?st0 ?Q0 ?ms0 =>
          change (implM sg (bindD (hsrc_m29 K_RAW) (fset_tail 2) d1) st0 Q0 ms0) end.
        eapply (hget29 F d d1 st m m1 (set_pc c pc1) sv loc FR fc 2%N K_RAW);
          first [ (left; split; reflexivity) | exact AOK | exact MC1 | exact DI1 | exact ROOM | exact FRM | exact LSV
                | exact SV1 | exact LOC1 | exact MF1 | exact PR01
                | (match goal with |- ?G => idtac "S29_B2_LEFT" G end; fail 1) ].
      +  
        change (Z.to_N 3) with 3%N. change (S_F_TARGET 3) with S_F_HGET.
        apply evt_done.
        match goal with |- implM ?sg _ ?st0 ?Q0 ?ms0 =>
          change (implM sg (bindD (hsrc_m29 K_ZBUF) (fset_tail 3) d1) st0 Q0 ms0) end.
        eapply (hget29 F d d1 st m m1 (set_pc c pc1) sv loc FR fc 3%N K_ZBUF);
          first [ (right; split; reflexivity) | exact AOK | exact MC1 | exact DI1 | exact ROOM | exact FRM | exact LSV
                | exact SV1 | exact LOC1 | exact MF1 | exact PR01
                | (match goal with |- ?G => idtac "S29_B3_LEFT" G end; fail 1) ].
  Qed.

   
  Theorem S_A29_proof : S_A29.S_A29_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof.
    unfold S_A29.S_A29_stmt.
    exact (ArmBudS.arm_stmtSxB_of0 zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 29%N
             fset_S_core BK29S BKK29S).
  Qed.
End Arm29S.
