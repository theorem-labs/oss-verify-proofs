(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipQuery Require InspectPlain.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS GzqS GzqM GzqLeaf SysState SysStateBody ZHooksS LibBlkMap GzSeekM.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep VmCells DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen BudLift BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGz4951S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_printf_iface Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_fr_lib PA_model PA_lib P_aflag P_u16_u64 PA_mut TakeModelS P_stage.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRepsC GzStateP GzqStmtPS GzCallP GzCallConcP SchedRepS ZliftSRefileP ZliftSExitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP GzHinvMsgP GzCloseHinvP GzSeekPS GzInHeapS GzRepsCFrame ExitKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzArmCallP GzArmCallPf GzRefileMachS HStoreKitS GzqLocalsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunNoWf GzBoundS GzBoundS_proof GzGrowS GzGrowS_proof GzCloseRunS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzGrowArmsS GzGrowArmsS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require BudKeepD.
From Stdlib Require Import Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzSeekPSK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzSeekRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require note_siteGS hget0_siteS hgetN_siteS hgetN_siteS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import GzqArmLibP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_A50_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A50.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmBudS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdErrno GzWrErrno.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSExitErrnoP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
 
 
Lemma u8_model50 : forall (d : DS) c, mv_pc c = d_pc d -> mv_frame_end c = d_fe d ->
  Forall (fun b => 0 <= b < 256) (d_prog d) -> 0 <= d_pc d ->
  P_aflag.u8_val c (to_bytes (d_prog d)) = (if d_fe d <=? d_pc d then 0 else znth (d_prog d) (d_pc d)).
Proof.
  intros d c E1 E2 BY P0. unfold P_aflag.u8_val. rewrite E1, E2.
  destruct (Z.ltb_spec (d_pc d) (d_fe d)) as [LT|GE].
  - rewrite (proj2 (Z.leb_gt (d_fe d) (d_pc d)) LT). apply PA_fr_lib.zbyte_at_to_bytes; assumption.
  - rewrite (proj2 (Z.leb_le (d_fe d) (d_pc d)) GE). reflexivity.
Qed.
Lemma u8_pc_model50 : forall (d : DS) c, mv_pc c = d_pc d -> mv_frame_end c = d_fe d ->
  P_aflag.u8_pc c = (if d_fe d <=? d_pc d then d_pc d else d_pc d + 1).
Proof.
  intros d c E1 E2. unfold P_aflag.u8_pc. rewrite E1, E2.
  destruct (Z.ltb_spec (d_pc d) (d_fe d)) as [LT|GE];
    [rewrite (proj2 (Z.leb_gt (d_fe d) (d_pc d)) LT)| rewrite (proj2 (Z.leb_le (d_fe d) (d_pc d)) GE)]; reflexivity.
Qed.
Lemma vm_rel_sd_pc50 : forall hp PAY CFG (d : DS) c x, vm_rel hp PAY CFG d c -> vm_rel hp PAY CFG (sd_pc d x) (set_pc c x).
Proof. intros hp PAY CFG d c x R. destruct d. unfold vm_rel in *. cbn in *. tauto. Qed.
Lemma vm_wf_sd_pc50 : forall (d : DS) x, vm_wf d -> d_op_off d <= x <= d_fe d -> vm_wf (sd_pc d x).
Proof. intros d x W R. destruct d. destruct W. constructor; cbn in *; try assumption; lia. Qed.
Lemma dinv_sd_pc50 : forall (d : DS) x, dinv d -> d_op_off d <= x <= d_fe d -> dinv (sd_pc d x).
Proof.
  intros d x DI R. pose proof (vm_wf_sd_pc50 d x (di_wf d DI) R) as W'.
  destruct d. destruct DI. constructor; cbn in *; assumption.
Qed.
Lemma presS_of_munch_out50 : forall F (Wn : Z -> Prop) W (m m' : word -> option byte), munch W m m' -> wmono psegsS m m' ->
  (forall a, 0 <= a < 2^64 -> pclientS F Wn a -> outside W a) -> presS F Wn m m'.
Proof.
  intros F Wn W m m' MU WM H a Ha HC. split; [| intros X; apply WM; exact X].
  apply MU. rewrite wa_unsigned by lia. exact (H a Ha HC).
Qed.
Lemma stk_over_cells50 : forall (m m' : word -> option byte) lo hi A cs,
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

Lemma d_pc_sd_pc50 : forall (d : DS) x, d_pc (sd_pc d x) = x.
Proof. intros d x. destruct d. reflexivity. Qed.
Lemma d_fe_sd_pc50 : forall (d : DS) x, d_fe (sd_pc d x) = d_fe d.
Proof. intros d x. destruct d. reflexivity. Qed.
Lemma d_prog_sd_pc50 : forall (d : DS) x, d_prog (sd_pc d x) = d_prog d.
Proof. intros d x. destruct d. reflexivity. Qed.
Lemma mv_pc_set_pc50 : forall v x, mv_pc (set_pc v x) = x.
Proof. intros v x. destruct v. reflexivity. Qed.
Lemma mv_fe_set_pc50 : forall v x, mv_frame_end (set_pc v x) = mv_frame_end v.
Proof. intros v x. destruct v. reflexivity. Qed.
Lemma mv_prog_set_pc50 : forall v x, mv_prog (set_pc v x) = mv_prog v.
Proof. intros v x. destruct v. reflexivity. Qed.
 
Lemma s64_mod64_50 : forall x, SysState.s64 x mod 2^64 = x mod 2^64.
Proof.
  intros x. unfold SysState.s64, SysState.m64. cbv zeta.
  pose proof (Z.mod_pos_bound x (2^64) ltac:(lia)) as B.
  destruct (Z.ltb_spec (x mod 2^64) (2^63)).
  - apply Z.mod_mod. lia.
  - replace (x mod 2^64 - 2^64) with (x mod 2^64 + (-1) * 2^64) by lia. rewrite Z.mod_add by lia. apply Z.mod_mod. lia.
Qed.
 
Lemma off_model50 : forall n wh c6 mag tell, 0 <= c6 < 6 ->
  ArmsGz4951S.gz_seek_off n wh (Z.to_N c6) mag tell =
    (if S50_os n c6 =? 3 then (if (wh =? 1) && (0 <? tell) then 2^63 - 1 else mag) else S50_off (S50_os n c6) mag).
Proof.
  intros n wh c6 mag tell CR. unfold ArmsGz4951S.gz_seek_off, S50_os, S50_off, ArmsGz4951S.LLONG_MAX, ArmsGz4951S.LLONG_MIN.
  assert (HC : c6 = 0 \/ c6 = 1 \/ c6 = 2 \/ c6 = 3 \/ c6 = 4 \/ c6 = 5) by lia.
  change DslZlibS.GZ_W with 2. change SysState.SEEK_CUR with 1.
  destruct (n =? 2); destruct HC as [ -> | [ -> | [ -> | [ -> | [ -> | -> ] ] ] ] ]; cbn -[Z.pow GzSeekM.GZ_OFF_MAX];
    unfold GzSeekM.GZ_OFF_MAX; try reflexivity; try lia.
Qed.


Definition xtra50 (g : GzStateS.gzst) : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.WQ g
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.GzUI g
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.GzWB g
  /\ (GzStateS.gz_how g = GzStateS.COPY -> GzStateS.gz_avail_in g = 0).
Lemma xtra50_same : forall g g', GzStateS.gz_strm g' = GzStateS.gz_strm g -> GzStateS.gz_in g' = GzStateS.gz_in g ->
  (GzStateS.gz_how g' = GzStateS.COPY -> GzStateS.gz_avail_in g' = 0 \/
     (GzStateS.gz_how g = GzStateS.COPY /\ GzStateS.gz_avail_in g' = GzStateS.gz_avail_in g)) ->
  xtra50 g -> xtra50 g'.
Proof.
  intros g g' ES EI EC (WQ & UI & WB & CP).
  unfold xtra50, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.WQ,
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.GzUI,
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.GzWB in *.
  rewrite ES, EI. split; [exact WQ|]. split; [exact UI|]. split; [exact WB|].
  intros HC. destruct (EC HC) as [E|[HC0 E]]; [exact E| rewrite E; exact (CP HC0)].
Qed.
Lemma xtra50_tail : forall g pos, xtra50 g -> xtra50 (snd (GzSeekM.gz_seek_tail g pos)).
Proof.
  intros g pos X. unfold GzSeekM.gz_seek_tail. destruct (GzStateS.gz_mode g =? GzStateS.GZ_READ); cbn [snd];
    apply (xtra50_same g); try reflexivity; try exact X; (intros H; right; split; [exact H| reflexivity]).
Qed.
Lemma xtra50_reset : forall g, xtra50 g -> xtra50 (GzStateS.gz_reset_m g).
Proof.
  intros g X. apply (xtra50_same g); [reflexivity| reflexivity| | exact X]. intros _. left. reflexivity.
Qed.
Lemma xtra50_copy : forall g pos, xtra50 g -> xtra50 (GzSeekM.gz_seek_copy g pos).
Proof.
  intros g pos X. apply (xtra50_same g); [reflexivity| reflexivity| | exact X]. intros _. left. reflexivity.
Qed.
Lemma seek_xtra50 : forall G (hk : ZHooksS.gzhooks G) g off wh (gs gs' : G) a,
  GzSeekM.gzseek_m hk g off wh gs = ZIface.sret a gs' -> xtra50 g -> xtra50 (snd a).
Proof.
  intros G hk g off wh gs gs' a E X. unfold GzSeekM.gzseek_m, GzSeekM.gzseek64_m in E.
  destruct (GzSeekM.gzseek64_plan g off wh) as [|disp pos|pos|pos].
  - unfold ZIface.sret in E. cbv beta iota delta [fst snd Prog.mbind] in E. injection E as <- _. exact X.
  - unfold ZIface.sbind, ZIface.sret in E. cbv beta iota delta [fst snd Prog.mbind] in E.
    destruct (ZHooksS.gh_lseek hk (GzStateS.gz_fd g) disp SysState.SEEK_CUR gs) as [[r gs1]| | | ]; cbv beta iota delta [fst snd Prog.mbind] in E;
      try discriminate.
    destruct (r =? -1); cbv beta iota delta [fst snd Prog.mbind] in E.
    + injection E as <- _. exact X.
    + destruct (GzErrorS.gz_msg_free_h hk g gs1) as [[u gs2]| | | ]; cbv beta iota delta [fst snd Prog.mbind] in E; try discriminate.
      injection E as <- _. apply xtra50_copy. exact X.
  - unfold GzSeekM.gzrewind_m in E. unfold ZIface.sbind, ZIface.sret in E. cbv beta iota delta [fst snd Prog.mbind] in E.
    destruct (GzSeekM.gzrewind_ok g); cbv beta iota delta [fst snd Prog.mbind] in E.
    + destruct (ZHooksS.gh_lseek hk (GzStateS.gz_fd g) (GzStateS.gz_start g) SysState.SEEK_SET gs) as [[r gs1]| | | ];
        cbv beta iota delta [fst snd Prog.mbind] in E; try discriminate.
      destruct (r =? -1); cbv beta iota delta [fst snd Prog.mbind] in E.
      * cbn [Z.eqb Pos.eqb] in E. injection E as <- _. exact X.
      * destruct (GzErrorS.gz_msg_free_h hk g gs1) as [[u gs2]| | | ]; cbv beta iota delta [fst snd Prog.mbind] in E; try discriminate.
        cbn [Z.eqb] in E. injection E as <- _. apply xtra50_tail. apply xtra50_reset. exact X.
    + cbn [Z.eqb Pos.eqb] in E. injection E as <- _. exact X.
  - unfold ZIface.sret in E. cbv beta iota delta [fst snd Prog.mbind] in E. injection E as <- _. apply xtra50_tail. exact X.
Qed.


Local Definition xtra50z (g : GzStateS.gzst) : Prop :=
  (GzStateS.gz_size g = 0 -> GzStateS.gz_how g = GzStateS.LOOK /\ GzStateS.gz_again g = 0)
  /\ (GzStateS.gz_how g <> GzStateS.COPY -> GzStateS.gz_eof g <> 0 ->
      GzStateS.gz_again g = 0 \/ GzStateS.gz_avail_in g = 0).
Lemma xtra50z_tail : forall g pos, xtra50z g -> xtra50z (snd (GzSeekM.gz_seek_tail g pos)).
Proof.
  intros g pos X. unfold GzSeekM.gz_seek_tail. destruct (GzStateS.gz_mode g =? GzStateS.GZ_READ); cbn [snd]; exact X.
Qed.
Lemma xtra50z_reset : forall g, GzStateS.gz_mode g = GzStateS.GZ_READ -> xtra50z (GzStateS.gz_reset_m g).
Proof.
  intros g M. unfold xtra50z, GzStateS.gz_reset_m. cbv zeta. rewrite M, Z.eqb_refl.
  cbn [GzStateS.gz_size GzStateS.gz_how GzStateS.gz_again GzStateS.gz_eof GzStateS.gz_avail_in].
  split; [intros _; split; reflexivity| intros _ E; exfalso; apply E; reflexivity].
Qed.
Lemma xtra50z_copy : forall g pos, xtra50z g -> xtra50z (GzSeekM.gz_seek_copy g pos).
Proof.
  intros g pos (SZ & EA). split; [exact SZ| intros _ E; exfalso; apply E; reflexivity].
Qed.
Lemma seek_xtra50z : forall G (hk : ZHooksS.gzhooks G) g off wh (gs gs' : G) a,
  GzSeekM.gzseek_m hk g off wh gs = ZIface.sret a gs' -> xtra50z g -> xtra50z (snd a).
Proof.
  intros G hk g off wh gs gs' a E X. unfold GzSeekM.gzseek_m, GzSeekM.gzseek64_m in E.
  destruct (GzSeekM.gzseek64_plan g off wh) as [|disp pos|pos|pos].
  - unfold ZIface.sret in E. cbv beta iota delta [fst snd Prog.mbind] in E. injection E as <- _. exact X.
  - unfold ZIface.sbind, ZIface.sret in E. cbv beta iota delta [fst snd Prog.mbind] in E.
    destruct (ZHooksS.gh_lseek hk (GzStateS.gz_fd g) disp SysState.SEEK_CUR gs) as [[r gs1]| | | ]; cbv beta iota delta [fst snd Prog.mbind] in E;
      try discriminate.
    destruct (r =? -1); cbv beta iota delta [fst snd Prog.mbind] in E.
    + injection E as <- _. exact X.
    + destruct (GzErrorS.gz_msg_free_h hk g gs1) as [[u gs2]| | | ]; cbv beta iota delta [fst snd Prog.mbind] in E; try discriminate.
      injection E as <- _. apply xtra50z_copy. exact X.
  - unfold GzSeekM.gzrewind_m in E. unfold ZIface.sbind, ZIface.sret in E. cbv beta iota delta [fst snd Prog.mbind] in E.
    destruct (GzSeekM.gzrewind_ok g) eqn:RW; cbv beta iota delta [fst snd Prog.mbind] in E.
    + destruct (ZHooksS.gh_lseek hk (GzStateS.gz_fd g) (GzStateS.gz_start g) SysState.SEEK_SET gs) as [[r gs1]| | | ];
        cbv beta iota delta [fst snd Prog.mbind] in E; try discriminate.
      destruct (r =? -1); cbv beta iota delta [fst snd Prog.mbind] in E.
      * cbn [Z.eqb Pos.eqb] in E. injection E as <- _. exact X.
      * destruct (GzErrorS.gz_msg_free_h hk g gs1) as [[u gs2]| | | ]; cbv beta iota delta [fst snd Prog.mbind] in E; try discriminate.
        cbn [Z.eqb] in E. injection E as <- _. apply xtra50z_tail. apply xtra50z_reset.
        unfold GzSeekM.gzrewind_ok in RW. apply andb_prop in RW. destruct RW as [RW _]. apply Z.eqb_eq in RW. exact RW.
    + cbn [Z.eqb Pos.eqb] in E. injection E as <- _. exact X.
  - unfold ZIface.sret in E. cbv beta iota delta [fst snd Prog.mbind] in E. injection E as <- _. apply xtra50z_tail. exact X.
Qed.
 
Lemma plan_pos50 : forall g off wh,
  match GzSeekM.gzseek64_plan g off wh with
  | GzSeekM.SkRefuse => True
  | GzSeekM.SkCopy _ pos | GzSeekM.SkBack pos | GzSeekM.SkTail pos => -2^63 <= pos < 2^63
  end.
Proof.
  intros g off wh. unfold GzSeekM.gzseek64_plan. cbv zeta.
  repeat match goal with |- context [if ?b then _ else _] => destruct b end;
    first [exact I | apply SysStateBody.s64_range].
Qed.
Lemma tail_fm50 : forall g pos, fst (GzSeekM.gz_seek_tail g pos) = pos /\
  GzStateS.gz_mode (snd (GzSeekM.gz_seek_tail g pos)) = GzStateS.gz_mode g.
Proof. intros g pos. unfold GzSeekM.gz_seek_tail. destruct (GzStateS.gz_mode g =? GzStateS.GZ_READ); split; reflexivity. Qed.
 
Lemma seek_res50 : forall G (hk : ZHooksS.gzhooks G) g off wh (gs gs' : G) a,
  GzSeekM.gzseek_m hk g off wh gs = ZIface.sret a gs' ->
  (-2^63 <= fst a < 2^63) /\ GzStateS.gz_mode (snd a) = GzStateS.gz_mode g /\ (xtra50 g -> xtra50 (snd a)).
Proof.
  intros G hk g off wh gs gs' a E. pose proof (seek_xtra50 G hk g off wh gs gs' a E) as XT.
  unfold GzSeekM.gzseek_m, GzSeekM.gzseek64_m in E. pose proof (plan_pos50 g off wh) as PR.
  destruct (GzSeekM.gzseek64_plan g off wh) as [|disp pos|pos|pos].
  - unfold ZIface.sret in E. cbv beta iota delta [fst snd Prog.mbind] in E. injection E as <- _. cbn [fst snd].
    split; [lia| split; [reflexivity| exact XT]].
  - unfold ZIface.sbind, ZIface.sret in E. cbv beta iota delta [fst snd Prog.mbind] in E.
    destruct (ZHooksS.gh_lseek hk (GzStateS.gz_fd g) disp SysState.SEEK_CUR gs) as [[r gs1]| | | ];
      cbv beta iota delta [fst snd Prog.mbind] in E; try discriminate.
    destruct (r =? -1); cbv beta iota delta [fst snd Prog.mbind] in E.
    + injection E as <- _. cbn [fst snd]. split; [lia| split; [reflexivity| exact XT]].
    + destruct (GzErrorS.gz_msg_free_h hk g gs1) as [[u gs2]| | | ]; cbv beta iota delta [fst snd Prog.mbind] in E;
        try discriminate.
      injection E as <- _. cbn [fst snd]. split; [exact PR| split; [reflexivity| exact XT]].
  - unfold GzSeekM.gzrewind_m in E. unfold ZIface.sbind, ZIface.sret in E. cbv beta iota delta [fst snd Prog.mbind] in E.
    destruct (GzSeekM.gzrewind_ok g); cbv beta iota delta [fst snd Prog.mbind] in E.
    + destruct (ZHooksS.gh_lseek hk (GzStateS.gz_fd g) (GzStateS.gz_start g) SysState.SEEK_SET gs) as [[r gs1]| | | ];
        cbv beta iota delta [fst snd Prog.mbind] in E; try discriminate.
      destruct (r =? -1); cbv beta iota delta [fst snd Prog.mbind] in E.
      * cbn [Z.eqb Pos.eqb] in E. injection E as <- _. cbn [fst snd]. split; [lia| split; [reflexivity| exact XT]].
      * destruct (GzErrorS.gz_msg_free_h hk g gs1) as [[u gs2]| | | ]; cbv beta iota delta [fst snd Prog.mbind] in E;
          try discriminate.
        cbn [Z.eqb] in E. injection E as <- _. destruct (tail_fm50 (GzStateS.gz_reset_m g) pos) as (TF & TM).
        rewrite TF, TM. split; [exact PR| split; [reflexivity| exact XT]].
    + cbn [Z.eqb Pos.eqb] in E. injection E as <- _. cbn [fst snd]. split; [lia| split; [reflexivity| exact XT]].
  - unfold ZIface.sret in E. cbv beta iota delta [fst snd Prog.mbind] in E. injection E as <- _.
    destruct (tail_fm50 g pos) as (TF & TM). rewrite TF, TM. split; [exact PR| split; [reflexivity| exact XT]].
Qed.
 
Lemma bv_signed_lit50 : forall z, -2^63 <= z < 2^63 -> bv_signed (Z_to_bv 64 z) = z.
Proof.
  intros z R. unfold bv_signed. rewrite Z_to_bv_unsigned. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. Z.div_mod_to_equations. lia.
Qed.
 
Lemma plan_refuse_min50 : forall g wh, 0 <= GzStateS.gz_skip g -> -2^32 <= GzStateS.gz_pos g ->
  GzStateS.gz_pos g + GzStateS.gz_skip g <= 2^62 ->
  GzSeekM.gzseek64_plan g (- 2^63) wh = GzSeekM.SkRefuse.
Proof.
  intros g wh S0 P0 P1. unfold GzSeekM.gzseek64_plan. cbv zeta.
  destruct (negb _); [reflexivity|]. destruct (negb _); [reflexivity|]. destruct (negb _); [reflexivity|].
  assert (PR : forall x, -2^62 <= x <= 2^62 -> SysState.s64 x = x) by (intros x Hx; apply GzSeekM.s64_id; lia).
  assert (Q0 : -2^32 <= (if wh =? SysState.SEEK_SET then 0
                          else SysState.s64 (GzStateS.gz_pos g + (if GzStateS.gz_past g =? 0 then GzStateS.gz_skip g else 0))) <= 2^62).
  { destruct (wh =? SysState.SEEK_SET); [lia|]. rewrite PR; destruct (GzStateS.gz_past g =? 0); lia. }
  set (p0 := if wh =? SysState.SEEK_SET then 0 else _) in *.
  rewrite (proj2 (Z.ltb_ge (GzSeekM.GZ_OFF_MAX - p0) (- 2^63))) by (unfold GzSeekM.GZ_OFF_MAX; lia).
  rewrite andb_false_r. rewrite (PR (- p0)) by lia. rewrite (proj2 (Z.ltb_lt (- 2^63) (- p0))) by lia. reflexivity.
Qed.
Lemma plan_refuse_max50 : forall g, 0 < GzqS.gztell_m g ->
  GzSeekM.gzseek64_plan g (2^63 - 1) SysState.SEEK_CUR = GzSeekM.SkRefuse.
Proof.
  intros g T. unfold GzqS.gztell_m, GzqS.gz_valid in T. unfold GzSeekM.gzseek64_plan. cbv zeta.
  destruct ((GzStateS.gz_mode g =? GzStateS.GZ_READ) || (GzStateS.gz_mode g =? GzStateS.GZ_WRITE)); [|lia]. cbn [negb].
  destruct (negb _); [reflexivity|].
  change SysState.SEEK_CUR with 1. change SysState.SEEK_SET with 0. cbn [Z.eqb orb negb Pos.eqb].
  rewrite (proj2 (Z.ltb_lt 0 _) T). rewrite (proj2 (Z.ltb_lt (GzSeekM.GZ_OFF_MAX - _) (2^63 - 1))) by (unfold GzSeekM.GZ_OFF_MAX; lia).
  reflexivity.
Qed.
 
Lemma offr50 : forall n wh c6 mag tell, 0 <= c6 < 6 -> 0 <= mag < 65536 ->
  -2^63 <= ArmsGz4951S.gz_seek_off n wh (Z.to_N c6) mag tell < 2^63.
Proof.
  intros n wh c6 mag tell C6R MR. rewrite (off_model50 _ _ _ _ _ C6R). unfold S50_off.
  destruct (S50_os n c6 =? 3); [destruct ((wh =? 1) && (0 <? tell)); lia|].
  destruct (S50_os n c6 =? 0); [lia|]. destruct (S50_os n c6 =? 1); [lia|].
  destruct (S50_os n c6 =? 2); [lia|].
  destruct (S50_os n c6 =? 4); lia.
Qed.
Lemma offc50 : forall g n wh c6 mag, 0 <= c6 < 6 -> 0 <= mag -> GzBoundS.gz_bndU g -> 0 <= GzStateS.gz_have g < 2^32 ->
  Z.abs (ArmsGz4951S.gz_seek_off n wh (Z.to_N c6) mag (GzqS.gztell_m g)) <= 16 * mag \/
  GzSeekM.gzseek64_plan g (ArmsGz4951S.gz_seek_off n wh (Z.to_N c6) mag (GzqS.gztell_m g)) wh = GzSeekM.SkRefuse.
Proof.
  intros g n wh c6 mag C6R M0 BND HV. rewrite (off_model50 _ _ _ _ _ C6R). unfold S50_off.
  destruct (S50_os n c6 =? 3) eqn:O3.
  - destruct ((wh =? 1) && (0 <? GzqS.gztell_m g)) eqn:WT.
    + right. apply andb_true_iff in WT as [Wa1 Ta1]. apply Z.eqb_eq in Wa1. apply Z.ltb_lt in Ta1.
      rewrite Wa1. apply plan_refuse_max50. exact Ta1.
    + left. rewrite Z.abs_eq by lia. lia.
  - destruct (S50_os n c6 =? 0); [left; rewrite Z.abs_eq by lia; lia|].
    destruct (S50_os n c6 =? 1); [left; rewrite Z.abs_neq by lia; lia|].
    destruct (S50_os n c6 =? 2).
    + right. unfold GzBoundS.gz_bndU, GzBoundS.gz_lowU, GzBoundS.gz_sum, GzBoundS.GZ_BND in BND.
      apply plan_refuse_min50; lia.
    + destruct (S50_os n c6 =? 4); [left; rewrite Z.abs_eq by lia; lia| left; rewrite Z.abs_neq by lia; lia].
Qed.
 
Definition FMT_gz_seekS : list Z := str "gz_seek whence=%d off=%lld rc=%lld err=%d" ++ [10; 0].
Definition seek_lineS (w o r e : Z) : list Z :=
  s"gz_seek whence=" ++ sdecZ w ++ s" off=" ++ sdecZ o ++ s" rc=" ++ sdecZ r ++ s" err=" ++ sdecZ e ++ [10].
Lemma line_gz_seekS : forall w o r e, -2^31 <= w < 2^31 -> -2^63 <= o < 2^63 -> -2^63 <= r < 2^63 -> -2^31 <= e < 2^31 ->
  renders FMT_gz_seekS [PA_i w; PA_li o; PA_li r; PA_i e] (seek_lineS w o r e).
Proof. intros w o r e R1 R2 R3 R4. unfold FMT_gz_seekS, seek_lineS. first [pp_lineG | pp_line]. Qed.
Lemma seek_lineS_len : forall w o r e, 1 <= zlength (seek_lineS w o r e) <= 239.
Proof.
  intros w o r e. unfold seek_lineS, zlength. cbv delta [DslBytes.byte].
  pose proof (PA_model.sdecZ_length w) as L1. pose proof (PA_model.sdecZ_length o) as L2.
  pose proof (PA_model.sdecZ_length r) as L3. pose proof (PA_model.sdecZ_length e) as L4.
  cbv delta [DslBytes.byte] in L1, L2, L3, L4.
  generalize dependent (sdecZ w). generalize dependent (sdecZ o). generalize dependent (sdecZ r).
  generalize dependent (sdecZ e). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma seek_lineS_bytes : forall w o r e, Forall (fun ch => 0 <= ch < 256) (seek_lineS w o r e).
Proof.
  intros. unfold seek_lineS.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.
 
Local Lemma stk_store4_50 : forall (m m' : word -> option byte) lo hi q w, stk psegsS m lo hi -> munch [(q, q + 4)] m m' ->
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
 
Lemma mf_zexit_h50 : forall (d d' : DS) hs, ZliftSExitP.zexit_shape d d' -> d_alloc_n d' = d_alloc_n d ->
  d_pc d <= d_fe d -> mf 0 d (sd_h d' hs).
Proof.
  intros d d' hs ZX A P. unfold ZliftSExitP.zexit_shape in ZX. rewrite ZX. destruct d.
  constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.
 
Lemma ztinv_t50 : forall (d : DS) s e, ZtInvU.ztinv d -> GzRdErrno.erange e ->
  ZtInvU.ztinv (sd_t d (DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d) s) e)).
Proof.
  intros d s e H HE. destruct d as [? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ?]; destruct d_t;
    destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & _);
    exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11
             (conj H12 HE)))))))))))).
Qed.
Lemma znth_byte50 : forall (l : list Z) i, Forall (fun b => 0 <= b < 256) l -> 0 <= znth l i < 256.
Proof.
  intros l i BY. unfold znth. destruct (Z.ltb_spec i 0); [lia|].
  destruct (nth_error l (Z.to_nat i)) eqn:EN.
  - rewrite (nth_error_nth _ _ _ EN). exact (proj1 (Forall_forall _ _) BY _ (nth_error_In _ _ EN)).
  - rewrite nth_overflow by (apply nth_error_None; exact EN). lia.
Qed.
 
Lemma choice_model50 : forall (d : DS) c (n : N), mv_pc c = d_pc d -> mv_frame_end c = d_fe d ->
  Forall (fun b => 0 <= b < 256) (d_prog d) -> 0 <= d_pc d -> (0 < n)%N ->
  A26D.choiceD n d = (Z.to_N (P_aflag.u8_val c (to_bytes (d_prog d)) mod Z.of_N n), sd_pc d (P_aflag.u8_pc c)).
Proof.
  intros d c n E1 E2 BY P0 NP. rewrite (u8_model50 d c E1 E2 BY P0), (u8_pc_model50 d c E1 E2).
  unfold A26D.choiceD, A26D.u8D. rewrite (proj2 (N.eqb_neq n 0)) by lia.
  destruct (d_fe d <=? d_pc d).
  - rewrite Zmod_0_l. f_equal. destruct d; reflexivity.
  - pose proof (znth_byte50 (d_prog d) (d_pc d) BY) as B. f_equal.
    rewrite Z2N.inj_mod by lia. rewrite N2Z.id. reflexivity.
Qed.

Section Arm50S.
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
  Variable librep    : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp        : option DslZlibS.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : LR_FRAME_lawS librep.
  Hypothesis LR_VM : LR_VM_lawS librep.
  Hypothesis LR_KINDS : LR_KINDS_lawS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC librep hp.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawS hp.
  Hypothesis LR_HP_SOME : LR_HP_SOME_lawS hp.
  Hypothesis LR_REFILE_GZ : LR_REFILE_GZ_lawS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC librep.
  Hypothesis LR_ZTINV : LR_ZTINV_lawS librep.
  Hypothesis LR_BLKS : LR_BLKS_lawS librep.
  Hypothesis TW : F_printf_iface.towrite_stmt.
  Hypothesis NOTE : note_siteGS.note_siteGS_stmt.
  Hypothesis Z50S : zstepS 50%N = ArmsGz4951S.op_gz_seek raw_malloc raw_free ps_so set_so_ps.
  Hypothesis GZSEEK : @GzSeekPSK.gzseek_spec_sK_stmt rc psegsS AddrPS.d_fabsent AddrPS.f_gzseek RHEAP PSpPres.rpres
                        LibBlkMap.lbl_rel LibBlkMap.bmap (@SchedRepS.sched_repS DslZlibS.zt DslZlibS.zobj) SchedRepS.sched_fpS
                        rauxv_ok RATP prelro_cells0 GzRepsC.gz_defrepC GzRepsC.gz_infrepC 8240.

  Hypothesis BK50S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 50%N.
  Hypothesis BKK50S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 50%N.

   
  Lemma s50_noteH :
    forall (F : actxS),
    forall (d : dstate bptr zt zobj),
    forall (st : PState),
    forall (ra : bv 64),
    forall (t0 : bv 64),
    forall (t1 : bv 64),
    forall (t2 : bv 64),
    forall (a0 : bv 64),
    forall (a1 : bv 64),
    forall (a2 : bv 64),
    forall (a3 : bv 64),
    forall (a4 : bv 64),
    forall (a5 : bv 64),
    forall (a6 : bv 64),
    forall (a7 : bv 64),
    forall (s2 : bv 64),
    forall (s3 : bv 64),
    forall (s4 : bv 64),
    forall (s5 : bv 64),
    forall (s6 : bv 64),
    forall (s7 : bv 64),
    forall (s8 : bv 64),
    forall (s9 : bv 64),
    forall (s10 : bv 64),
    forall (s11 : bv 64),
    forall (t3 : bv 64),
    forall (t4 : bv 64),
    forall (t5 : bv 64),
    forall (t6 : bv 64),
    forall (sv : list (bv 64)),
    forall (loc : list (bv 8)),
    forall (FR : bvmap 5 (bv 64)),
    forall (fc : bv 32),
    forall (m : forall _ : bv 64, option (bv 8)),
    forall (AOK : @sactx_ok rc F),
    forall (c : vmc),
    forall (MC : @MemInvSc rc librep hp F d st m c),
    forall (DI : dinv d),
    forall (ROOM : arm_room d),
    forall (NB0 : @eq Z (@d_nbits bptr zt zobj d) 0),
    forall (LSV : @eq nat (@Datatypes.length (bv 64) sv) 13%nat),
    forall (SV : rw_cells psegsS m (Z.add (Z.sub (ac_sp F) 336) S_DS_SAVES_OFF) (@map (bv 64) cell C8 sv)),
    forall (LOC : rw_cells psegsS m (Z.sub (ac_sp F) 336) (@cons cell (Cells.CB 232 loc) (@nil cell))),
    forall (FRM : frm0 fc),
    forall (FSZ : forall _ : N.le 28 50, Z.le (SysState.sysm_file_size (zt_sys (@d_t bptr zt zobj d))) SysState.FILE_MAX),
    forall (GR : gz_roomS d),
    forall (EXK : ExitKitP.exit_kitP m),
    forall (A16 : @eq Z (Z.modulo (ac_sp F) 16) 0),
    forall (ALO : Z.le (@ATOP rc) (ac_lo F)),
    forall (ARS : Z.le (Z.add (ac_lo F) 65536) (Z.sub (ac_sp F) 336)),
    forall (ATR : Z.le (Z.add (ac_sp F) 1232) (ac_ab F)),
    forall (AB47 : Z.le (ac_ab F) (Z.pow 2 47)),
    forall (INB : @In block (ac_buf F) (ac_lb F)),
    forall (PKC : @eq Z (pk_cfg (ac_k F)) (ac_cfg F)),
    forall (AL : Z.le 140735332483072 (@ATOP rc)),
    forall (RM1 : Z.le (@d_pc bptr zt zobj d) (@d_fe bptr zt zobj d)),
    forall (RM2 : Z.lt (Z.add (@d_alloc_n bptr zt zobj d) 64) (Z.pow 2 31)),
    forall (RM3 : Z.lt (Z.add (@d_out_bytes bptr zt zobj d) (Z.mul 239 64)) (Z.pow 2 62)),
    forall (ND : Z.le S_VNOTE_DEPTH 65536),
    forall (SPD16 : @eq Z (Z.modulo (Z.sub (ac_sp F) 336) 16) 0),
    forall (PC0 : Z.le (@d_pc bptr zt zobj d) (@d_fe bptr zt zobj d)),
    forall (LA : list block),
    forall (LBL : list block),
    forall (NL : @MemInvScNL rc hp F d st m c LA LBL (Z_to_bv 64 (zt_errno (@d_t bptr zt zobj d)))),
    forall (LR : librep m d (pws c) LA LBL),
    forall (V : VAT psegsS m (Z.add (ac_sp F) S_V_OFF) c),
    forall (REL : @vm_rel zt zobj hp (ac_pay F) (ac_cfg F) d c),
    forall (WF : @vm_wf zt zobj d),
    forall (CH : arena_chain psegsS m (mv_arena c) (@d_arena bptr zt zobj d) LA),
    forall (SCR : scratch_ok m d LA),
    forall (HP : @RHEAP rc st (@app block (ac_lb F) (@app block LA LBL)) m),
    forall (CB : not (@eq Malloc.brkstate (Malloc.c_brk (Malloc.s_ctx (ps_m st))) Malloc.BrkUntried)),
    forall (AEF : @aef_cells zt zobj psegsS PAEF_BLOCK PAEF_EXT m d),
    forall (SO : stdout_file m (ps_so st)),
    forall (PAY : bytes_at psegsS m (ac_pay F) (to_bytes (@d_prog bptr zt zobj d))),
    forall (CFG : bytes_at psegsS m (ac_cfg F) (to_bytes (@d_cfg bptr zt zobj d))),
    forall (IB1 : Z.le (blk_addr (ac_buf F)) (ac_cfg F)),
    forall (IB2 : Z.le (Z.add (ac_cfg F) (@zlength Z (@d_cfg bptr zt zobj d))) (ac_pay F)),
    forall (IB3 : Z.le (Z.add (ac_pay F) (@zlength Z (@d_prog bptr zt zobj d))) (Z.add (blk_addr (ac_buf F)) (blk_size (ac_buf F)))),
    forall (ERR : rw_cells psegsS m RERRNO (@cons cell (C4 (Z_to_bv 64 (zt_errno (@d_t bptr zt zobj d)))) (@nil cell))),
    forall (UP : stdout_ptr_cells m),
    forall (UR : prelro_cells0 m),
    forall (SYS : TrampSysStmtS.sys_cells m (zt_sys (@d_t bptr zt zobj d))),
    forall (SB : sbufs_cellsS m),
    forall (MEMI : mem_inv psegsS m),
    forall (ST : stk psegsS m (ac_lo F) (ac_sp F)),
    forall (AUX : @rauxv_ok rc m (ac_ab F)),
    forall (GZ : forall (i : N) (g : GzStateS.gzst) (_ : N.lt i 16) (_ : @eq (option zobj) (@h_p zobj (@nthN (handle zobj) i (@d_h bptr zt zobj d) (@h_empty zobj))) (@Some zobj (ZO_gz g))), GzBoundS.gz_runU (@d_steps bptr zt zobj d) g),
    forall (l0 : list (bv 8) := @firstn (bv 8) 64 loc),
    forall (j4 : list (bv 8) := @firstn (bv 8) 4 (@skipn (bv 8) 64 loc)),
    forall (l1 : list (bv 8) := @firstn (bv 8) 44 (@skipn (bv 8) 4 (@skipn (bv 8) 64 loc))),
    forall (j8 : list (bv 8) := @firstn (bv 8) 8 (@skipn (bv 8) 44 (@skipn (bv 8) 4 (@skipn (bv 8) 64 loc)))),
    forall (l2 : list (bv 8) := @firstn (bv 8) 112 (@skipn (bv 8) 8 (@skipn (bv 8) 44 (@skipn (bv 8) 4 (@skipn (bv 8) 64 loc))))),
    forall (u : bv 64 := Z_to_bv 64 (zjunk (@firstn (bv 8) 8 j8))),
    forall (L0 : rw_cells psegsS m (Z.sub (ac_sp F) 336) (@cons cell (Cells.CB 64 l0) (@cons cell (Cells.CB 4 j4) (@cons cell (Cells.CB 44 l1) (@nil cell))))),
    forall (U0 : rw_cells psegsS m (Z.add (Z.sub (ac_sp F) 336) 112) (@cons cell (C8 u) (@nil cell))),
    forall (L2 : rw_cells psegsS m (Z.add (Z.sub (ac_sp F) 336) 120) (@cons cell (Cells.CB 112 l2) (@nil cell))),
    forall (m1 : forall _ : bv 64, option (bv 8)),
    forall (U1 : rw_cells psegsS m1 (Z.add (Z.sub (ac_sp F) 336) 112) (@cons cell (C8 (Z_to_bv 64 0)) (@nil cell))),
    forall (MU1 : munch (@cons (prod Z Z) (@pair Z Z (Z.add (Z.sub (ac_sp F) 336) 112) (Z.add (Z.sub (ac_sp F) 336) 120)) (@nil (prod Z Z))) m m1),
    forall (WM1 : wmono psegsS m m1),
    forall (MI1 : mem_inv psegsS m1),
    forall (ST1 : stk psegsS m1 (ac_lo F) (ac_sp F)),
    forall (V1 : VAT psegsS m1 (Z.add (ac_sp F) S_V_OFF) c),
    forall (MC1 : @MemInvSc rc librep hp F d st m1 c),
    forall (slot : N),
    forall (e : handle zobj),
    forall (y13 : bv 64),
    forall (y14 : bv 64),
    forall (y15 : bv 64),
    forall (y16 : bv 64),
    forall (m2 : forall _ : bv 64, option (bv 8)),
    forall (d2 : dstate bptr zt zobj := @sd_pc bptr zt zobj d (hget0_siteS.hget0_pcS d)),
    forall (c2 : vmc := set_pc c (hget0_siteS.hget0_pcS d)),
    forall (MC2 : @MemInvSc rc librep hp F d2 st m2 c2),
    forall (pv : Z := hget0_siteS.hget0_a0S c (@Some (prod N (handle zobj)) (@pair N (handle zobj) slot e))),
    forall (A0R : and (Z.le 0 pv) (Z.lt pv (Z.pow 2 64))),
    forall (SL : N.lt slot 16),
    forall (EE : @eq (handle zobj) e (@nthN (handle zobj) slot (@d_h bptr zt zobj d) (@h_empty zobj))),
    forall (HK : @eq Z (@h_kind zobj e) K_GZ),
    forall (HPN : not (@eq (option zobj) (@h_p zobj e) (@None zobj))),
    forall (HPA : hp (@h_p zobj e) pv),
    forall (P0 : Z.lt 0 pv),
    forall (U2 : rw_cells psegsS m2 (Z.add (Z.sub (ac_sp F) 336) 112) (@cons cell (C8 (Z_to_bv 64 (@h_n zobj e))) (@nil cell))),
    forall (MU2 : munch (@cons (prod Z Z) (@pair Z Z (Z.add (Z.add (ac_sp F) S_V_OFF) 16) (Z.add (Z.add (ac_sp F) S_V_OFF) 24)) (@cons (prod Z Z) (@pair Z Z (Z.add (Z.sub (ac_sp F) 336) 112) (Z.add (Z.add (Z.sub (ac_sp F) 336) 112) 8)) (@nil (prod Z Z)))) m1 m2),
    forall (WM2 : wmono psegsS m1 m2),
    forall (PR2 : presS F (winArmS F) m1 m2),
    forall (PCB : and (Z.le (@d_pc bptr zt zobj d) (hget0_siteS.hget0_pcS d)) (Z.le (hget0_siteS.hget0_pcS d) (@d_fe bptr zt zobj d))),
    forall (DH2 : @eq (list (handle zobj)) (@d_h bptr zt zobj d2) (@d_h bptr zt zobj d)),
    forall (OB2 : @eq Z (@d_out_bytes bptr zt zobj d2) (@d_out_bytes bptr zt zobj d)),
    forall (PC2 : Z.le (@d_pc bptr zt zobj d2) (@d_fe bptr zt zobj d2)),
    forall (MF2 : mf 0 d d2),
    forall (LA2 : list block),
    forall (LBL2 : list block),
    forall (NL2 : @MemInvScNL rc hp F d2 st m2 c2 LA2 LBL2 (Z_to_bv 64 (zt_errno (@d_t bptr zt zobj d2)))),
    forall (LR2 : librep m2 d2 (pws c2) LA2 LBL2),
    forall (V2 : VAT psegsS m2 (Z.add (ac_sp F) S_V_OFF) c2),
    forall (REL2 : @vm_rel zt zobj hp (ac_pay F) (ac_cfg F) d2 c2),
    forall (WF2 : @vm_wf zt zobj d2),
    forall (CH2 : arena_chain psegsS m2 (mv_arena c2) (@d_arena bptr zt zobj d2) LA2),
    forall (SCR2 : scratch_ok m2 d2 LA2),
    forall (HP2 : @RHEAP rc st (@app block (ac_lb F) (@app block LA2 LBL2)) m2),
    forall (CB2 : not (@eq Malloc.brkstate (Malloc.c_brk (Malloc.s_ctx (ps_m st))) Malloc.BrkUntried)),
    forall (AEF2 : @aef_cells zt zobj psegsS PAEF_BLOCK PAEF_EXT m2 d2),
    forall (SO2 : stdout_file m2 (ps_so st)),
    forall (P : list (bv 8) := to_bytes (@d_prog bptr zt zobj d2)),
    forall (PAY2 : bytes_at psegsS m2 (ac_pay F) P),
    forall (CFG2 : bytes_at psegsS m2 (ac_cfg F) (to_bytes (@d_cfg bptr zt zobj d2))),
    forall (IB12 : Z.le (blk_addr (ac_buf F)) (ac_cfg F)),
    forall (IB22 : Z.le (Z.add (ac_cfg F) (@zlength Z (@d_cfg bptr zt zobj d2))) (ac_pay F)),
    forall (IB32 : Z.le (Z.add (ac_pay F) (@zlength Z (@d_prog bptr zt zobj d2))) (Z.add (blk_addr (ac_buf F)) (blk_size (ac_buf F)))),
    forall (ERR2 : rw_cells psegsS m2 RERRNO (@cons cell (C4 (Z_to_bv 64 (zt_errno (@d_t bptr zt zobj d2)))) (@nil cell))),
    forall (UP2 : stdout_ptr_cells m2),
    forall (UR2 : prelro_cells0 m2),
    forall (SYS2 : TrampSysStmtS.sys_cells m2 (zt_sys (@d_t bptr zt zobj d2))),
    forall (SB2 : sbufs_cellsS m2),
    forall (MEMI2 : mem_inv psegsS m2),
    forall (ST2 : stk psegsS m2 (ac_lo F) (ac_sp F)),
    forall (AUX2 : @rauxv_ok rc m2 (ac_ab F)),
    forall (GZ2 : forall (i : N) (g : GzStateS.gzst) (_ : N.lt i 16) (_ : @eq (option zobj) (@h_p zobj (@nthN (handle zobj) i (@d_h bptr zt zobj d2) (@h_empty zobj))) (@Some zobj (ZO_gz g))), GzBoundS.gz_runU (@d_steps bptr zt zobj d2) g),
    forall (E1 : @eq Z (mv_prog c2) (ac_pay F)),
    forall (E2 : @eq Z (mv_prog_len c2) (@zlength Z (@d_prog bptr zt zobj d2))),
    forall (E3 : @eq Z (mv_pc c2) (@d_pc bptr zt zobj d2)),
    forall (E4 : @eq Z (mv_op_off c2) (@d_op_off bptr zt zobj d2)),
    forall (E5 : @eq Z (mv_frame_end c2) (@d_fe bptr zt zobj d2)),
    forall (E6 : @eq Z (mv_cfg c2) (ac_cfg F)),
    forall (E7 : @eq Z (mv_cfg_len c2) (@zlength Z (@d_cfg bptr zt zobj d2))),
    forall (E8 : @eq Z (mv_repeats c2) (@d_repeats bptr zt zobj d2)),
    forall (E9 : @eq Z (mv_terse c2) (zb (@d_terse bptr zt zobj d2))),
    forall (E10 : @eq Z (mv_step_max c2) (@d_step_max bptr zt zobj d2)),
    forall (E11 : @eq Z (mv_budget c2) (@d_budget bptr zt zobj d2)),
    forall (E12 : @eq Z (mv_steps c2) (@d_steps bptr zt zobj d2)),
    forall (E13 : @eq Z (mv_n_ok c2) (@d_n_ok bptr zt zobj d2)),
    forall (E14 : @eq Z (mv_n_liberr c2) (@d_n_liberr bptr zt zobj d2)),
    forall (E15 : @eq Z (mv_n_skip c2) (@d_n_skip bptr zt zobj d2)),
    forall (E16 : @eq Z (mv_saw_liberr c2) (zb (@d_saw_liberr bptr zt zobj d2))),
    forall (E17 : @eq Z (mv_last_rc c2) (@d_last_rc bptr zt zobj d2)),
    forall (E18 : @eq Z (mv_n_chk c2) (@d_n_chk bptr zt zobj d2)),
    forall (E19 : @eq Z (mv_n_fail c2) (@d_n_fail bptr zt zobj d2)),
    forall (E20 : @eq Z (mv_failed c2) (zb (@d_failed bptr zt zobj d2))),
    forall (E21 : @eq Z (mv_alloc_base c2) (@d_alloc_base bptr zt zobj d2)),
    forall (E22 : @eq Z (mv_out_bytes c2) (@d_out_bytes bptr zt zobj d2)),
    forall (E23 : @eq Z (mv_out_written c2) (@d_out_written bptr zt zobj d2)),
    forall (E24 : @eq Z (mv_digest c2) (@d_digest bptr zt zobj d2)),
    forall (E25 : @eq Z (mv_rng c2) (@d_rng bptr zt zobj d2)),
    forall (E26 : @eq Z (mv_live c2) (@d_live bptr zt zobj d2)),
    forall (HSR2 : @hs_rel zobj hp (@d_h bptr zt zobj d2) (mv_h c2)),
    forall (E27 : @eq Z (mv_bits c2) (@d_bits bptr zt zobj d2)),
    forall (E28 : @eq Z (mv_nbits c2) (@d_nbits bptr zt zobj d2)),
    forall (WP2 : @Forall Z (fun b : Z => and (Z.le 0 b) (Z.lt b 256)) (@d_prog bptr zt zobj d2)),
    forall (WPL2 : Z.lt (@zlength Z (@d_prog bptr zt zobj d2)) (Z.pow 2 27)),
    forall (WCUR2 : and (and (Z.le 0 (@d_op_off bptr zt zobj d2)) (Z.le (@d_op_off bptr zt zobj d2) (@d_pc bptr zt zobj d2))) (and (Z.le (@d_pc bptr zt zobj d2) (@d_fe bptr zt zobj d2)) (Z.le (@d_fe bptr zt zobj d2) (@zlength Z (@d_prog bptr zt zobj d2))))),
    forall (WHL2 : @eq nat (@Datatypes.length (handle zobj) (@d_h bptr zt zobj d2)) 16%nat),
    forall (WFC2 : vmc_wf c2),
    forall (U8P2 : P_aflag.u8_pre (Z.add (ac_sp F) S_V_OFF) c2 P),
    forall (PAYP2 : Z.lt 0 (ac_pay F)),
    forall (PAYT2 : Z.le (Z.add (ac_pay F) (@zlength Z (@d_prog bptr zt zobj d2))) (@ATOP rc)),
    forall (m3 : forall _ : bv 64, option (bv 8)),
    forall (z12 : bv 64),
    forall (pc3 : Z := P_aflag.u8_pc c2),
    forall (c3 : vmc := set_pc c2 pc3),
    forall (V3 : VAT psegsS m3 (Z.add (ac_sp F) S_V_OFF) c3),
    forall (MI3 : mem_inv psegsS m3),
    forall (MU3 : munch (@cons (prod Z Z) (@pair Z Z (Z.add (Z.add (ac_sp F) S_V_OFF) 16) (Z.add (Z.add (ac_sp F) S_V_OFF) 24)) (@nil (prod Z Z))) m2 m3),
    forall (WM3 : wmono psegsS m2 m3),
    forall (PB3 : u8ro psegsS m3 (mv_prog c2) P),
    forall (WFc2 : vmc_wf c2),
    forall (ALc2 : @eq Z (Z.modulo (Z.add (ac_sp F) S_V_OFF) 8) 0),
    forall (VPc2 : Z.lt 0 (Z.add (ac_sp F) S_V_OFF)),
    forall (VBc2 : Z.le (Z.add (Z.add (ac_sp F) S_V_OFF) VSIZE) (Z.pow 2 64)),
    forall (PLc2 : @eq Z (Z.of_nat (@Datatypes.length (bv 8) P)) (mv_prog_len c2)),
    forall (PCFE2 : Z.le (mv_pc c2) (mv_frame_end c2)),
    forall (FEPL2 : Z.le (mv_frame_end c2) (mv_prog_len c2)),
    forall (PPc2 : Z.lt 0 (mv_prog c2)),
    forall (SEPc2 : or (Z.le (Z.add (mv_prog c2) (mv_prog_len c2)) (Z.add (ac_sp F) S_V_OFF)) (Z.le (Z.add (Z.add (ac_sp F) S_V_OFF) VSIZE) (mv_prog c2))),
    forall (PCM3 : and (Z.le (mv_pc c2) pc3) (Z.le pc3 (mv_frame_end c2))),
    forall (PCB3 : and (Z.le (@d_op_off bptr zt zobj d2) pc3) (Z.le pc3 (@d_fe bptr zt zobj d2))),
    forall (d3 : dstate bptr zt zobj := @sd_pc bptr zt zobj d2 pc3),
    forall (STV3 : stk psegsS m3 (ac_lo F) (ac_sp F)),
    forall (MC3 : @MemInvSc rc librep hp F d3 st m3 c3),
    forall (MF3 : mf 0 d2 d3),
    forall (E3' : @eq Z (mv_pc c3) (@d_pc bptr zt zobj d3)),
    forall (E5' : @eq Z (mv_frame_end c3) (@d_fe bptr zt zobj d3)),
    forall (DP3 : @eq (list Z) (@d_prog bptr zt zobj d3) (@d_prog bptr zt zobj d2)),
    forall (WP3 : @Forall Z (fun b : Z => and (Z.le 0 b) (Z.lt b 256)) (@d_prog bptr zt zobj d3)),
    forall (U8P3 : P_aflag.u8_pre (Z.add (ac_sp F) S_V_OFF) c3 P),
    forall (P3 : Z.le 0 (@d_pc bptr zt zobj d3)),
    forall (m4 : forall _ : bv 64, option (bv 8)),
    forall (z11 : bv 64),
    forall (z12' : bv 64),
    forall (pc4 : Z := P_aflag.u8_pc c3),
    forall (c4 : vmc := set_pc c3 pc4),
    forall (V4 : VAT psegsS m4 (Z.add (ac_sp F) S_V_OFF) c4),
    forall (MI4 : mem_inv psegsS m4),
    forall (MU4 : munch (@cons (prod Z Z) (@pair Z Z (Z.add (Z.add (ac_sp F) S_V_OFF) 16) (Z.add (Z.add (ac_sp F) S_V_OFF) 24)) (@nil (prod Z Z))) m3 m4),
    forall (WM4 : wmono psegsS m3 m4),
    forall (PB4 : u8ro psegsS m4 (mv_prog c3) P),
    forall (WFc3 : vmc_wf c3),
    forall (ALc3 : @eq Z (Z.modulo (Z.add (ac_sp F) S_V_OFF) 8) 0),
    forall (VPc3 : Z.lt 0 (Z.add (ac_sp F) S_V_OFF)),
    forall (VBc3 : Z.le (Z.add (Z.add (ac_sp F) S_V_OFF) VSIZE) (Z.pow 2 64)),
    forall (PLc3 : @eq Z (Z.of_nat (@Datatypes.length (bv 8) P)) (mv_prog_len c3)),
    forall (PCFE3 : Z.le (mv_pc c3) (mv_frame_end c3)),
    forall (FEPL3 : Z.le (mv_frame_end c3) (mv_prog_len c3)),
    forall (PPc3 : Z.lt 0 (mv_prog c3)),
    forall (SEPc3 : or (Z.le (Z.add (mv_prog c3) (mv_prog_len c3)) (Z.add (ac_sp F) S_V_OFF)) (Z.le (Z.add (Z.add (ac_sp F) S_V_OFF) VSIZE) (mv_prog c3))),
    forall (PCM4 : and (Z.le (mv_pc c3) pc4) (Z.le pc4 (mv_frame_end c3))),
    forall (WFd3 : @vm_wf zt zobj d3),
    forall (REL3 : @vm_rel zt zobj hp (ac_pay F) (ac_cfg F) d3 c3),
    forall (PCB4 : and (Z.le (@d_op_off bptr zt zobj d3) pc4) (Z.le pc4 (@d_fe bptr zt zobj d3))),
    forall (d4 : dstate bptr zt zobj := @sd_pc bptr zt zobj d3 pc4),
    forall (STV4 : stk psegsS m4 (ac_lo F) (ac_sp F)),
    forall (MC4 : @MemInvSc rc librep hp F d4 st m4 c4),
    forall (MF4 : mf 0 d3 d4),
    forall (WFd4 : @vm_wf zt zobj d4),
    forall (REL4 : @vm_rel zt zobj hp (ac_pay F) (ac_cfg F) d4 c4),
    forall (DP4 : @eq (list Z) (@d_prog bptr zt zobj d4) (@d_prog bptr zt zobj d2)),
    forall (U8P4 : P_aflag.u8_pre (Z.add (ac_sp F) S_V_OFF) c4 P),
    forall (mag : Z := @fst Z Z (P_u16_u64.u16_fun (mv_frame_end c4) P (mv_pc c4))),
    forall (UA16 : @eq Z (@fst Z (dstate bptr zt zobj) (A26D.u16D d4)) mag),
    forall (c5 : vmc := set_pc c4 (@snd Z Z (P_u16_u64.u16_fun (mv_frame_end c4) P (mv_pc c4)))),
    forall (d5 : dstate bptr zt zobj := @snd Z (dstate bptr zt zobj) (A26D.u16D d4)),
    forall (UR16 : @vm_rel zt zobj hp (ac_pay F) (ac_cfg F) d5 c5),
    forall (UW16 : @vm_wf zt zobj d5),
    forall (UK16 : PA_model.dkeep d4 d5),
    forall (y11 : bv 64),
    forall (y12' : bv 64),
    forall (y13' : bv 64),
    forall (y14' : bv 64),
    forall (m5 : forall _ : bv 64, option (bv 8)),
    forall (MU5 : munch (@cons (prod Z Z) (@pair Z Z (Z.add (Z.add (ac_sp F) S_V_OFF) 16) (Z.add (Z.add (ac_sp F) S_V_OFF) 24)) (@nil (prod Z Z))) m4 m5),
    forall (WM5 : wmono psegsS m4 m5),
    forall (MI5 : mem_inv psegsS m5),
    forall (V5 : VAT psegsS m5 (Z.add (ac_sp F) S_V_OFF) c5),
    forall (PB5 : u8ro psegsS m5 (mv_prog c4) P),
    forall (WFc4 : vmc_wf c4),
    forall (ALc4 : @eq Z (Z.modulo (Z.add (ac_sp F) S_V_OFF) 8) 0),
    forall (VPc4 : Z.lt 0 (Z.add (ac_sp F) S_V_OFF)),
    forall (VBc4 : Z.le (Z.add (Z.add (ac_sp F) S_V_OFF) VSIZE) (Z.pow 2 64)),
    forall (PLc4 : @eq Z (Z.of_nat (@Datatypes.length (bv 8) P)) (mv_prog_len c4)),
    forall (PCFE4 : Z.le (mv_pc c4) (mv_frame_end c4)),
    forall (FEPL4 : Z.le (mv_frame_end c4) (mv_prog_len c4)),
    forall (PPc4 : Z.lt 0 (mv_prog c4)),
    forall (SEPc4 : or (Z.le (Z.add (mv_prog c4) (mv_prog_len c4)) (Z.add (ac_sp F) S_V_OFF)) (Z.le (Z.add (Z.add (ac_sp F) S_V_OFF) VSIZE) (mv_prog c4))),
    forall (MAGR : and (Z.le 0 mag) (Z.lt mag 65536)),
    forall (PC5R : and (Z.le (mv_pc c4) (@snd Z Z (P_u16_u64.u16_fun (mv_frame_end c4) P (mv_pc c4)))) (Z.le (@snd Z Z (P_u16_u64.u16_fun (mv_frame_end c4) P (mv_pc c4))) (mv_frame_end c4))),
    forall (PS5 : PA_model.prstep d4 d5),
    forall (KP : @eq (list Z) (@d_prog bptr zt zobj d5) (@d_prog bptr zt zobj d4)),
    forall (KC : @eq (list Z) (@d_cfg bptr zt zobj d5) (@d_cfg bptr zt zobj d4)),
    forall (KFE : @eq Z (@d_fe bptr zt zobj d5) (@d_fe bptr zt zobj d4)),
    forall (KH : @eq (list (handle zobj)) (@d_h bptr zt zobj d5) (@d_h bptr zt zobj d4)),
    forall (KT : @eq zt (@d_t bptr zt zobj d5) (@d_t bptr zt zobj d4)),
    forall (KA : @eq (list (prod bptr Z)) (@d_arena bptr zt zobj d5) (@d_arena bptr zt zobj d4)),
    forall (KB : @eq (list (prod N (prod bptr Z))) (@d_blocks bptr zt zobj d5) (@d_blocks bptr zt zobj d4)),
    forall (KS : @eq Z (@d_sched32 bptr zt zobj d5) (@d_sched32 bptr zt zobj d4)),
    forall (KN : @eq Z (@d_alloc_n bptr zt zobj d5) (@d_alloc_n bptr zt zobj d4)),
    forall (KOB : @eq Z (@d_out_bytes bptr zt zobj d5) (@d_out_bytes bptr zt zobj d4)),
    forall (KOW : @eq Z (@d_out_written bptr zt zobj d5) (@d_out_written bptr zt zobj d4)),
    forall (KDG : @eq Z (@d_digest bptr zt zobj d5) (@d_digest bptr zt zobj d4)),
    forall (KTE : @eq bool (@d_terse bptr zt zobj d5) (@d_terse bptr zt zobj d4)),
    forall (STV5 : stk psegsS m5 (ac_lo F) (ac_sp F)),
    forall (MC5 : @MemInvSc rc librep hp F d5 st m5 c5),
    forall (PC4' : Z.le (@d_pc bptr zt zobj d4) (@d_fe bptr zt zobj d4)),
    forall (MF5 : mf 0 d4 d5),
    forall (MF05 : mf 0 d d5),
    forall (TR25 : forall (A : Z) (cs : list cell) (_ : rw_cells psegsS m2 A cs) (_ : Z.le (Z.add A (Z.of_nat (cells_size cs))) (ac_sp F)), rw_cells psegsS m5 A cs),
    forall (TR05 : forall (A : Z) (cs : list cell) (_ : rw_cells psegsS m A cs) (_ : Z.le (Z.add A (Z.of_nat (cells_size cs))) (ac_sp F)) (_ : or (Z.le (Z.add A (Z.of_nat (cells_size cs))) (Z.add (Z.sub (ac_sp F) 336) 112)) (Z.le (Z.add (Z.sub (ac_sp F) 336) 120) A)), rw_cells psegsS m5 A cs),
    forall (SV5 : rw_cells psegsS m5 (Z.add (Z.sub (ac_sp F) 336) S_DS_SAVES_OFF) (@map (bv 64) cell C8 sv)),
    forall (L05 : rw_cells psegsS m5 (Z.sub (ac_sp F) 336) (@cons cell (Cells.CB 64 l0) (@cons cell (Cells.CB 4 j4) (@cons cell (Cells.CB 44 l1) (@nil cell))))),
    forall (L25 : rw_cells psegsS m5 (Z.add (Z.sub (ac_sp F) 336) 120) (@cons cell (Cells.CB 112 l2) (@nil cell))),
    forall (PRV : forall (ma mb : forall _ : bv 64, option (bv 8)) (_ : munch (@cons (prod Z Z) (@pair Z Z (Z.add (Z.add (ac_sp F) S_V_OFF) 16) (Z.add (Z.add (ac_sp F) S_V_OFF) 24)) (@nil (prod Z Z))) ma mb) (_ : wmono psegsS ma mb), presS F (winArmS F) ma mb),
    forall (PR012 : presS F (winArmS F) m m2),
    forall (PR05 : presS F (winArmS F) m m5),
    forall (U5 : rw_cells psegsS m5 (Z.add (Z.sub (ac_sp F) 336) 112) (@cons cell (C8 (Z_to_bv 64 (@h_n zobj e))) (@nil cell))),
    forall (LA5 : list block),
    forall (LBL5 : list block),
    forall (NL5 : @MemInvScNL rc hp F d5 st m5 c5 LA5 LBL5 (Z_to_bv 64 (zt_errno (@d_t bptr zt zobj d5)))),
    forall (LR5 : librep m5 d5 (pws c5) LA5 LBL5),
    forall (V5' : VAT psegsS m5 (Z.add (ac_sp F) S_V_OFF) c5),
    forall (REL5 : @vm_rel zt zobj hp (ac_pay F) (ac_cfg F) d5 c5),
    forall (WF5 : @vm_wf zt zobj d5),
    forall (CH5 : arena_chain psegsS m5 (mv_arena c5) (@d_arena bptr zt zobj d5) LA5),
    forall (SCR5 : scratch_ok m5 d5 LA5),
    forall (HP5 : @RHEAP rc st (@app block (ac_lb F) (@app block LA5 LBL5)) m5),
    forall (CB5 : not (@eq Malloc.brkstate (Malloc.c_brk (Malloc.s_ctx (ps_m st))) Malloc.BrkUntried)),
    forall (AEF5 : @aef_cells zt zobj psegsS PAEF_BLOCK PAEF_EXT m5 d5),
    forall (SO5 : stdout_file m5 (ps_so st)),
    forall (PAY5 : bytes_at psegsS m5 (ac_pay F) (to_bytes (@d_prog bptr zt zobj d5))),
    forall (CFG5 : bytes_at psegsS m5 (ac_cfg F) (to_bytes (@d_cfg bptr zt zobj d5))),
    forall (IB15 : Z.le (blk_addr (ac_buf F)) (ac_cfg F)),
    forall (IB25 : Z.le (Z.add (ac_cfg F) (@zlength Z (@d_cfg bptr zt zobj d5))) (ac_pay F)),
    forall (IB35 : Z.le (Z.add (ac_pay F) (@zlength Z (@d_prog bptr zt zobj d5))) (Z.add (blk_addr (ac_buf F)) (blk_size (ac_buf F)))),
    forall (ERR5 : rw_cells psegsS m5 RERRNO (@cons cell (C4 (Z_to_bv 64 (zt_errno (@d_t bptr zt zobj d5)))) (@nil cell))),
    forall (UP5 : stdout_ptr_cells m5),
    forall (UR5 : prelro_cells0 m5),
    forall (SYS5 : TrampSysStmtS.sys_cells m5 (zt_sys (@d_t bptr zt zobj d5))),
    forall (SB5 : sbufs_cellsS m5),
    forall (MEMI5 : mem_inv psegsS m5),
    forall (ST5 : stk psegsS m5 (ac_lo F) (ac_sp F)),
    forall (AUX5 : @rauxv_ok rc m5 (ac_ab F)),
    forall (GZ5 : forall (i : N) (g : GzStateS.gzst) (_ : N.lt i 16) (_ : @eq (option zobj) (@h_p zobj (@nthN (handle zobj) i (@d_h bptr zt zobj d5) (@h_empty zobj))) (@Some zobj (ZO_gz g))), GzBoundS.gz_runU (@d_steps bptr zt zobj d5) g),
    forall (WHL5 : @eq nat (@Datatypes.length (handle zobj) (@d_h bptr zt zobj d5)) 16%nat),
    forall (WH5 : @Forall (handle zobj) (fun e : handle zobj => and (and (Z.le 0 (@h_kind zobj e)) (Z.le (@h_kind zobj e) 64)) (and (Z.le 0 (@h_n zobj e)) (Z.lt (@h_n zobj e) (Z.pow 2 64)))) (@d_h bptr zt zobj d5)),
    forall (DH5 : @eq (list (handle zobj)) (@d_h bptr zt zobj d5) (@d_h bptr zt zobj d)),
    forall (KE : forall (e : handle zobj) (_ : @In (handle zobj) e (@d_h bptr zt zobj d5)), and (iff (@eq Z (@h_kind zobj e) K_DEF) (@ex zstrm (fun z : zstrm => @ex deflate_state (fun ds : deflate_state => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_def z ds)))))) (and (iff (@eq Z (@h_kind zobj e) K_INF) (@ex zstrm (fun z : zstrm => @ex inflate_state (fun st : inflate_state => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_inf z st)))))) (and (forall _ : @eq Z (@h_kind zobj e) 0, @eq (option zobj) (@h_p zobj e) (@None zobj)) (and (@ex Z (fun pv : Z => and (hp (@h_p zobj e) pv) (and (Z.le 0 pv) (Z.lt pv (Z.pow 2 64))))) (and (iff (@eq Z (@h_kind zobj e) K_RAW) (@ex (list Z) (fun bs : list Z => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_raw bs))))) (and (iff (@eq Z (@h_kind zobj e) K_ZBUF) (@ex (list Z) (fun bs : list Z => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_zbuf bs))))) (and (iff (@eq Z (@h_kind zobj e) K_GZ) (@ex GzStateS.gzst (fun g : GzStateS.gzst => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_gz g))))) (iff (@eq Z (@h_kind zobj e) K_FD) (@ex Z (fun fd : Z => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_fd fd)))))))))))),
    forall (KG : forall (i : N) (g : GzStateS.gzst) (_ : N.lt i 16) (_ : @eq (option zobj) (@h_p zobj (@nthN (handle zobj) i (@d_h bptr zt zobj d5) (@h_empty zobj))) (@Some zobj (ZO_gz g))), GzStateP.gz_handle_inv psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC m5 (LibBlkMap.bmap (@d_blocks bptr zt zobj d5) LBL5) (@nthN Z i (pws c5) 0) g),
    forall (EN : @eq (handle zobj) (@nthN (handle zobj) slot (@d_h bptr zt zobj d5) (@h_empty zobj)) e),
    forall (EIN : @In (handle zobj) e (@d_h bptr zt zobj d5)),
    forall (KGZ : iff (@eq Z (@h_kind zobj e) K_GZ) (@ex GzStateS.gzst (fun g : GzStateS.gzst => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_gz g))))),
    forall (g : GzStateS.gzst),
    forall (HPG : @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_gz g))),
    forall (HREP : GzStateP.gzrep psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m5 (LibBlkMap.bmap (@d_blocks bptr zt zobj d5) LBL5) pv g),
    forall (HHI : forall _ : @eq Z (GzStateS.gz_mode g) GzStateS.GZ_READ, GzRepsC.gz_rhinvC m5 (LibBlkMap.bmap (@d_blocks bptr zt zobj d5) LBL5) pv g),
    forall (HIH : forall _ : @eq Z (GzStateS.gz_mode g) GzStateS.GZ_WRITE, and (@eq Z (GzStateS.gz_have g) 0) (GzRepsC.gz_whinvC m5 (LibBlkMap.bmap (@d_blocks bptr zt zobj d5) LBL5) pv g)),
    forall (W1 : and (Z.le 0 (@h_kind zobj e)) (Z.le (@h_kind zobj e) 64)),
    forall (W2 : and (Z.le 0 (@h_n zobj e)) (Z.lt (@h_n zobj e) (Z.pow 2 64))),
    forall (whz : Z := Z.modulo (P_aflag.u8_val c2 P) 4),
    forall (c6 : Z := Z.modulo (P_aflag.u8_val c3 P) 6),
    forall (WHR : and (Z.le 0 whz) (Z.lt whz 4)),
    forall (C6R : and (Z.le 0 c6) (Z.lt c6 6)),
    forall (off : Z := ArmsGz4951S.gz_seek_off (@h_n zobj e) whz (Z.to_N c6) mag (GzqS.gztell_m g)),
    forall (QQ : forall _ : machine_state, Prop := fun ms' : machine_state => @implM PState psegsS (prod Z (dstate bptr zt zobj)) (@bindD PState bptr zt zobj (prod Z GzStateS.gzst) Z (@ZHooksS.zliftS PState bptr raw_malloc raw_free (prod Z GzStateS.gzst) ZHooksD.G0 (fun hk : ZHooksS.gzhooks ZHooksS.zgS => @GzSeekM.gzseek_m ZHooksS.zgS hk g off whz)) (fun '(@pair _ _ r g') => @bindD PState bptr zt zobj unit Z (@ZArmsGen.hstore PState bptr slot K_GZ (ZO_gz g') (@h_n zobj e)) (fun _ : unit => @bindD PState bptr zt zobj unit Z (@znote PState bptr ps_so set_so_ps (@app Z (s "gz_seek whence=") (@app Z (sdecZ whz) (@app Z (s " off=") (@app Z (sdecZ off) (@app Z (s " rc=") (@app Z (sdecZ r) (@app Z (s " err=") (@app Z (sdecZ (GzqS.gz_errnum g')) (@cons Z 10 (@nil Z))))))))))) (fun _ : unit => @ret PState bptr zt zobj Z (if Z.ltb r 0 then DSL_LIBERR else DSL_OK)))) d5) st (@arm_postS rc librep hp F 50 d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms'),
    forall (x1' : bv 64),
    forall (x10' : bv 64),
    forall (x11' : bv 64),
    forall (x12' : bv 64),
    forall (x13' : bv 64),
    forall (x14' : bv 64),
    forall (x15' : bv 64),
    forall (x16' : bv 64),
    forall (CUR0 : and (and (Z.le 0 (@d_op_off bptr zt zobj d)) (Z.le (@d_op_off bptr zt zobj d) (@d_pc bptr zt zobj d))) (and (Z.le (@d_pc bptr zt zobj d) (@d_fe bptr zt zobj d)) (Z.le (@d_fe bptr zt zobj d) (@zlength Z (@d_prog bptr zt zobj d))))),
    forall (DI5 : dinv d5),
    forall (EXK5 : ExitKitP.exit_kitP m5),
    forall (LOC5X : GzLocaleP.LOCALE_OK psegsS m5 (Z_to_bv 64 RATP)),
    forall (AN5 : @eq Z (@d_alloc_n bptr zt zobj d5) (@d_alloc_n bptr zt zobj d)),
    forall (RMT : Z.lt (Z.add (@d_alloc_n bptr zt zobj d5) GzSeekPS.GZSEEK_TICKS) (Z.pow 2 31)),
    forall (PRE0 : forall (_ : Z.le 0 8240) (_ : Z.le (Z.add (ac_lo F) 8240) (Z.sub (ac_sp F) 336)) (_ : Z.le (Z.sub (ac_sp F) 336) (GzArmCallP.gzarm_sp F)) (_ : @eq Z (Z.modulo (Z.sub (ac_sp F) 336) 16) 0) (_ : and (Z.le 0 GzSeekPS.GZSEEK_TICKS) (Z.le GzSeekPS.GZSEEK_TICKS ARM_TICKS_MAX)) (_ : @eq Z (Z.modulo (@bv_unsigned 64 (Z_to_bv 64 S50_RET_SEEK)) 2) 0) (_ : frm0 fc) (_ : GzLocaleP.LOCALE_OK psegsS m5 (Z_to_bv 64 RATP)), @GzCallP.gz_call_pre rc psegsS (addr! AddrPS.d_fabsent) (@RHEAP rc) LibBlkMap.lbl_rel (@SchedRepS.sched_repS zt zobj) (@rauxv_ok rc) RATP prelro_cells0 8240 GzSeekPS.GZSEEK_TICKS m5 st d5 (@app block (ac_lb F) LA5) LBL5 (Z_to_bv 64 S50_RET_SEEK) (Z_to_bv 64 (Z.sub (ac_sp F) 336)) (Z_to_bv 64 RATP) fc (ac_lo F) (ac_ab F)),
    forall (BP5 : @Permutation N (@map (prod N (prod bptr Z)) N (@fst N (prod bptr Z)) (@d_blocks bptr zt zobj d5)) (Spec.DslSpec.LibInvD.slots_blks (@d_h bptr zt zobj d5))),
    forall (LBR5 : LibBlkMap.lbl_rel (@d_blocks bptr zt zobj d5) LBL5),
    forall (ND5 : @List.NoDup N (@map (prod N (prod bptr Z)) N (@fst N (prod bptr Z)) (@d_blocks bptr zt zobj d5))),
    forall (NB5 : @List.NoDup bptr (@map block bptr blk_id LBL5)),
    forall (GIH : GzStateP.gz_in_heap (LibBlkMap.bmap (@d_blocks bptr zt zobj d5) LBL5) g LBL5),
    forall (OFFR : and (Z.le (Z.opp (Z.pow 2 63)) off) (Z.lt off (Z.pow 2 63))),
    forall (WA5 : and (Z.le 0 (@d_alloc_n bptr zt zobj d5)) (Z.lt (@d_alloc_n bptr zt zobj d5) (Z.pow 2 31))),
    forall (RUN : @GzRunNoWf.gz_runL_nowf (prod Z GzStateS.gzst) 0 0 ZHooksD.G0 (fun hk : ZHooksS.gzhooks ZHooksS.zgS => @GzSeekM.gzseek_m ZHooksS.zgS hk g off whz) (GzStateS.gz_blks g) GzSeekRun.gzseek_rel),
    forall (gs1 : ZHooksS.zgS),
    forall (es1 : list ZHooksD.zev),
    forall (r : Z),
    forall (g1 : GzStateS.gzst),
    forall (RR1 : @eq (Prog.M (prod (prod Z GzStateS.gzst) ZHooksS.zgS)) (@GzSeekM.gzseek_m ZHooksS.zgS (ZHooksS.hooksS ZHooksD.G0) g off whz (@ZHooksS.gs0 bptr d5)) (@Prog.MRet (prod (prod Z GzStateS.gzst) ZHooksS.zgS) (@pair (prod Z GzStateS.gzst) ZHooksS.zgS (@pair Z GzStateS.gzst r g1) gs1))),
    forall (LG1 : @eq (list ZHooksD.zev) (ZHooksS.gs_log gs1) (@app ZHooksD.zev (@rev ZHooksD.zev es1) (ZHooksS.gs_log (@ZHooksS.gs0 bptr d5)))),
    forall (SC1 : @eq Z (ZHooksS.gs_sched32 gs1) (ZHooksS.gs_sched32 (@ZHooksS.gs0 bptr d5))),
    forall (CF1 : @eq (list Z) (ZHooksS.gs_cfg gs1) (ZHooksS.gs_cfg (@ZHooksS.gs0 bptr d5))),
    forall (EV1 : GzRunS.gz_events_ok (ZHooksS.gs_tick (@ZHooksS.gs0 bptr d5)) (GzStateS.gz_blks g) (@nil N) es1),
    forall (TK1 : @eq Z (ZHooksS.gs_tick gs1) (GzRunFacts.gz_tick_end (ZHooksS.gs_tick (@ZHooksS.gs0 bptr d5)) es1)),
    forall (NT1 : Z.le (Z.of_nat (GzRunS.gz_ntick es1)) 0),
    forall (RQ1 : @Forall ZHooksD.zev OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.req_okT es1),
    forall (PK1 : Z.le (GzRunS.gz_peak 0 es1) 0),
    forall (REL1 : GzSeekRun.gzseek_rel (@pair Z GzStateS.gzst r g1) (GzRunS.gz_kept (GzStateS.gz_blks g) es1)),
    forall (d6 : dstate bptr zt zobj),
    forall (st6 : PState),
    forall (u0 : bv 64),
    forall (u1 : bv 64),
    forall (u2 : bv 64),
    forall (u3 : bv 64),
    forall (u4 : bv 64),
    forall (u5 : bv 64),
    forall (u6 : bv 64),
    forall (u7 : bv 64),
    forall (u8 : bv 64),
    forall (u9 : bv 64),
    forall (u10 : bv 64),
    forall (u11 : bv 64),
    forall (u12 : bv 64),
    forall (u13 : bv 64),
    forall (F6 : bvmap 5 (bv 64)),
    forall (fc6 : bv 32),
    forall (m6 : forall _ : bv 64, option (bv 8)),
    forall (LBL6 : list block),
    forall (GPOST : GzCallP.gz_call_post psegsS (addr! AddrPS.d_fabsent) (@RHEAP rc) PSpPres.rpres LibBlkMap.lbl_rel (@SchedRepS.sched_repS zt zobj) SchedRepS.sched_fpS (@rauxv_ok rc) (Z_to_bv 64 (Z.sub (ac_sp F) 336)) (Z_to_bv 64 RATP) (@app block (ac_lb F) LA5) LBL5 (GzStateP.gzfp (LibBlkMap.bmap (@d_blocks bptr zt zobj d5) LBL5) pv g) (ac_lo F) m5 st6 d6 m6 LBL6 fc6 (ac_ab F)),
    forall (GREP6 : GzStateP.gzrep psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m6 (LibBlkMap.bmap (@d_blocks bptr zt zobj d6) LBL6) pv g1),
    forall (GIH6 : GzStateP.gz_in_heap (LibBlkMap.bmap (@d_blocks bptr zt zobj d6) LBL6) g1 LBL6),
    forall (RD6 : forall _ : @eq Z (GzStateS.gz_mode g1) GzStateS.GZ_READ, GzReadM.gz_rhinv g1),
    forall (WR6 : forall _ : @eq Z (GzStateS.gz_mode g1) GzStateS.GZ_WRITE, and (@eq Z (GzStateS.gz_have g1) 0) (GzCallP.gz_whinv psegsS m6 (LibBlkMap.bmap (@d_blocks bptr zt zobj d6) LBL6) pv g1)),
    forall (FPK6 : forall (k : bv 5) (_ : not (@eq Z (@bv_unsigned 5 k) 10)), @eq (bv 64) (reg_get F6 k) (reg_get FR k)),
    forall (LK6 : GzCallP.gz_lkeep LibBlkMap.bmap d5 d6 LBL5 LBL6),
    forall (ZX : ZliftSExitP.zexit_shape d5 d6),
    forall (TK : @eq Z (@d_alloc_n bptr zt zobj d6) (ZHooksS.gs_tick gs1)),
    forall (SOx : @eq stdout_st (ps_so st6) (ps_so st)),
    forall (RF : ZliftSRefileP.gz_refile_facts d5 d6 slot g g1 0),
    forall (RR : and (Z.le (Z.opp (Z.pow 2 63)) r) (Z.lt r (Z.pow 2 63))),
    forall (GM1 : @eq Z (GzStateS.gz_mode g1) (GzStateS.gz_mode g)),
    forall (XT1 : forall _ : xtra50 g, xtra50 g1),
    forall (TKR : and (Z.le 0 (@d_alloc_n bptr zt zobj d6)) (Z.lt (@d_alloc_n bptr zt zobj d6) (Z.pow 2 31))),
    forall (TKE : @eq Z (@d_alloc_n bptr zt zobj d6) (@d_alloc_n bptr zt zobj d5)),
    forall (XIN : forall (a : Z) (_ : GzStateP.gzfp (LibBlkMap.bmap (@d_blocks bptr zt zobj d5) LBL5) pv g a), in_block LBL5 a),
    forall (NL6 : @MemInvScNL rc hp F d6 st6 m6 c5 LA5 LBL6 (Z_to_bv 64 (zt_errno (@d_t bptr zt zobj d6)))),
    forall (PRA6 : presS F (winArmS F) m5 m6),
    forall (MAG6 : DrvAgree.magree psegsS (fun a : Z => Z.le (Z.sub (ac_sp F) 336) a) m5 m6),
    forall (FC6 : frm0 fc6),
    forall (ND6 : @List.NoDup N (@map (prod N (prod bptr Z)) N (@fst N (prod bptr Z)) (@d_blocks bptr zt zobj d6))),
    forall (IDS6 : ids_ok (@d_blocks bptr zt zobj d6) (@d_alloc_n bptr zt zobj d6)),
    forall (HE7 : handle zobj := (Build_handle zobj K_GZ (@Some zobj (ZO_gz g1)) (@h_n zobj e) : handle zobj)),
    forall (d7 : dstate bptr zt zobj := @sd_h bptr zt zobj d6 (@set_nthN (handle zobj) slot (@d_h bptr zt zobj d6) HE7)),
    forall (Fr : list N),
    forall (nb : list (prod N (prod bptr Z))),
    forall (INC : @incl N Fr (GzStateS.gz_blks g)),
    forall (DB : @eq (list (prod N (prod bptr Z))) (@d_blocks bptr zt zobj d6) (@app (prod N (prod bptr Z)) nb (LibBlkMap.brems Fr (@d_blocks bptr zt zobj d5)))),
    forall (DH6 : @eq (list (handle zobj)) (@d_h bptr zt zobj d6) (@d_h bptr zt zobj d5)),
    forall (PERM6 : @Permutation N (@map (prod N (prod bptr Z)) N (@fst N (prod bptr Z)) (@d_blocks bptr zt zobj d6)) (Spec.DslSpec.LibInvD.slots_blks (ZliftSRefileP.gz_refile_h d5 slot g1))),
    forall (ND6' : @List.NoDup N (@map (prod N (prod bptr Z)) N (@fst N (prod bptr Z)) (@d_blocks bptr zt zobj d6))),
    forall (NBF : forall (x : N) (_ : @In N x (@map (prod N (prod bptr Z)) N (@fst N (prod bptr Z)) nb)), and (Z.le (@d_alloc_n bptr zt zobj d5) (Z.of_N x)) (Z.lt (Z.of_N x) (Z.add (@d_alloc_n bptr zt zobj d5) 0))),
    forall (DP6 : GzCallP.gz_dpost psegsS (addr! AddrPS.d_fabsent) (@RHEAP rc) PSpPres.rpres LibBlkMap.lbl_rel (@SchedRepS.sched_repS zt zobj) SchedRepS.sched_fpS (@rauxv_ok rc) (Z_to_bv 64 (Z.sub (ac_sp F) 336)) (Z_to_bv 64 RATP) (@app block (ac_lb F) LA5) LBL5 (GzStateP.gzfp (LibBlkMap.bmap (@d_blocks bptr zt zobj d5) LBL5) pv g) (ac_lo F) m5 st6 d6 m6 LBL6 (ac_ab F)),
    forall (XP6 : GzCallP.gz_xpost fc6 st6),
    forall (NDB6 : @List.NoDup N (@map (prod N (prod bptr Z)) N (@fst N (prod bptr Z)) (@d_blocks bptr zt zobj d6))),
    forall (IDB6 : GzCallP.gz_ids_ok (@d_blocks bptr zt zobj d6) (@d_alloc_n bptr zt zobj d6)),
    forall (MI6 : mem_inv psegsS m6),
    forall (STK6 : stk psegsS m6 (ac_lo F) (@bv_unsigned 64 (Z_to_bv 64 (Z.sub (ac_sp F) 336)))),
    forall (RAUX6 : @rauxv_ok rc m6 (ac_ab F)),
    forall (RH6 : @RHEAP rc st6 (@app block (@app block (ac_lb F) LA5) LBL6) m6),
    forall (LBR6 : LibBlkMap.lbl_rel (@d_blocks bptr zt zobj d6) LBL6),
    forall (RP6 : PSpPres.rpres (@app block (@app block (ac_lb F) LA5) LBL5) (@bv_unsigned 64 (Z_to_bv 64 (Z.sub (ac_sp F) 336))) (fun a : Z => or (GzStateP.gzfp (LibBlkMap.bmap (@d_blocks bptr zt zobj d5) LBL5) pv g a) (GzCallP.gz_xsys (addr! AddrPS.d_fabsent) SchedRepS.sched_fpS (Z_to_bv 64 RATP) a)) m5 m6),
    forall (SYS6 : TrampSysStmt.sys_cells psegsS (addr! AddrPS.d_fabsent) m6 (zt_sys (@d_t bptr zt zobj d6))),
    forall (ERR6 : rw_cells psegsS m6 (Z.add (@bv_unsigned 64 (Z_to_bv 64 RATP)) (-164)) (@cons cell (C4 (Z_to_bv 64 (zt_errno (@d_t bptr zt zobj d6)))) (@nil cell))),
    forall (SCH6 : @SchedRepS.sched_repS zt zobj m6 d6),
    forall (KL6 : forall (k : block) (_ : @In block k LBL5), or (@In block k LBL6) (forall (a : Z) (_ : and (Z.le (blk_addr k) a) (Z.lt a (Z.add (blk_addr k) (blk_size k)))), GzStateP.gzfp (LibBlkMap.bmap (@d_blocks bptr zt zobj d5) LBL5) pv g a)),
    forall (NB6 : @List.NoDup bptr (@map block bptr blk_id LBL6)),
    forall (NLr : list block),
    forall (ELBL : @eq (list block) LBL6 (@app block NLr (LibBlkMap.lrems Fr (@d_blocks bptr zt zobj d5) LBL5))),
    forall (LRNL : LibBlkMap.lbl_rel nb NLr),
    forall (SELF5 : GzStateP.blk_is (LibBlkMap.bmap (@d_blocks bptr zt zobj d5) LBL5) (GzStateS.gz_self g) pv 248),
    forall (M2 : forall (a : Z) (_ : or (in_block (LibBlkMap.lrems (GzStateS.gz_blks g) (@d_blocks bptr zt zobj d5) LBL5) a) (or (in_block (lib_arena LA5) a) (and (Z.le PDSL_STATICS a) (Z.lt a (Z.add PDSL_STATICS 88))))), @eq (option (bv 8)) (m6 (wa a)) (m5 (wa a))),
    forall (M3 : forall (a : Z) (_ : GzStateP.gzfp (LibBlkMap.bmap (@d_blocks bptr zt zobj d6) LBL6) (@nthN Z slot (pws c5) 0) g1 a), and (not (in_block (LibBlkMap.lrems (GzStateS.gz_blks g) (@d_blocks bptr zt zobj d5) LBL5) a)) (and (not (in_block (lib_arena LA5) a)) (not (and (Z.le PDSL_STATICS a) (Z.lt a (Z.add PDSL_STATICS 88)))))),
    forall (HINV7 : GzStateP.gz_handle_inv psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC m6 (LibBlkMap.bmap (@d_blocks bptr zt zobj d7) LBL6) pv g1),
    forall (DT6 : @eq zt (@d_t bptr zt zobj d6) (zt_set_errno (zt_set_sys (@d_t bptr zt zobj d5) (zt_sys (@d_t bptr zt zobj d6))) (zt_errno (@d_t bptr zt zobj d6)))),
    forall (DA6 : @eq (list (prod bptr Z)) (@d_arena bptr zt zobj d6) (@d_arena bptr zt zobj d5)),
    forall (DHX : @eq (list (handle zobj)) (@d_h bptr zt zobj d6) (@d_h bptr zt zobj d5)),
    forall (ZT7 : @ZtInvU.ztinv bptr d7),
    forall (LR7 : librep m6 d7 (pws c5) LA5 LBL6),
    forall (STV0 : Z.le 1 (@d_steps bptr zt zobj d)),
    forall (GRM : forall (i : N) (g : GzStateS.gzst) (_ : N.lt i 16) (_ : @eq (option zobj) (@h_p zobj (@nthN (handle zobj) i (@d_h bptr zt zobj d) (@h_empty zobj))) (@Some zobj (ZO_gz g))), GzBoundS.gz_runU (Z.sub (@d_steps bptr zt zobj d) 1) g),
    forall (BG : GzBoundS.gz_runU (Z.sub (@d_steps bptr zt zobj d) 1) g),
    forall (STP : and (Z.le 0 (Z.sub (@d_steps bptr zt zobj d) 1)) (Z.le (Z.sub (@d_steps bptr zt zobj d) 1) GzBoundS.GZ_STEPS_MAX)),
    forall (BND : GzBoundS_proof.GB.gz_bndU g),
    forall (GRG : GzStateS.gz_ranges g),
    forall (HVR : and (Z.le 0 (GzStateS.gz_have g)) (Z.lt (GzStateS.gz_have g) (Z.pow 2 32))),
    forall (GENT : GzGrowS.gz_entry g),
    forall (WH0 : forall _ : @eq Z (GzStateS.gz_mode g) GzStateS.GZ_WRITE, @eq Z (GzStateS.gz_have g) 0),
    forall (GROW : GzGrowS.grow (GzGrowS.gzseek_bound g off whz) g (@snd Z GzStateS.gzst (@pair Z GzStateS.gzst r g1))),
    forall (OFFC : or (Z.le (Z.abs off) (Z.mul 16 mag)) (@eq GzSeekM.seekp (GzSeekM.gzseek64_plan g off whz) GzSeekM.SkRefuse)),
    forall (CAP : Z.le (GzGrowS.gzseek_bound g off whz) GzBoundS.GZ_STEP),
    forall (LOW1 : GzBoundS.gz_lowU (@snd Z GzStateS.gzst (@pair Z GzStateS.gzst r g1))),
    forall (SUM1 : Z.le (GzBoundS.gz_sum (@snd Z GzStateS.gzst (@pair Z GzStateS.gzst r g1))) (Z.add (GzBoundS.gz_sum g) (GzGrowS.gzseek_bound g off whz))),
    forall (BG1 : GzBoundS.gz_runU (@d_steps bptr zt zobj d) g1),
    forall (SS5 : @eq Z (@d_steps bptr zt zobj d5) (@d_steps bptr zt zobj d)),
    forall (SS6 : @eq Z (@d_steps bptr zt zobj d6) (@d_steps bptr zt zobj d)),
    forall (V6 : VAT psegsS m6 (Z.add (ac_sp F) S_V_OFF) c5),
    forall (REL6 : @vm_rel zt zobj hp (ac_pay F) (ac_cfg F) d6 c5),
    forall (WF6 : @vm_wf zt zobj d6),
    forall (WHL6 : @eq nat (@Datatypes.length (handle zobj) (@d_h bptr zt zobj d6)) 16%nat),
    forall (WH6 : @Forall (handle zobj) (fun e : handle zobj => and (and (Z.le 0 (@h_kind zobj e)) (Z.le (@h_kind zobj e) 64)) (and (Z.le 0 (@h_n zobj e)) (Z.lt (@h_n zobj e) (Z.pow 2 64)))) (@d_h bptr zt zobj d6)),
    forall (EIN6 : @In (handle zobj) e (@d_h bptr zt zobj d6)),
    forall (HSR6 : @hs_rel zobj hp (@d_h bptr zt zobj d6) (mv_h c5)),
    forall (HS7 : list (handle zobj) := @set_nthN (handle zobj) slot (@d_h bptr zt zobj d6) HE7),
    forall (HSR7 : @hs_rel zobj hp HS7 (mv_h c5)),
    forall (WF7 : @vm_wf zt zobj (@sd_h bptr zt zobj d6 HS7)),
    forall (G6 : forall (i : N) (g : GzStateS.gzst) (_ : N.lt i 16) (_ : @eq (option zobj) (@h_p zobj (@nthN (handle zobj) i (@d_h bptr zt zobj d6) (@h_empty zobj))) (@Some zobj (ZO_gz g))), GzBoundS.gz_runU (@d_steps bptr zt zobj d6) g),
    forall (GZ7 : forall (i : N) (g0 : GzStateS.gzst) (_ : N.lt i 16) (_ : @eq (option zobj) (@h_p zobj (@nthN (handle zobj) i (@d_h bptr zt zobj (@sd_h bptr zt zobj d6 HS7)) (@h_empty zobj))) (@Some zobj (ZO_gz g0))), GzBoundS.gz_runU (@d_steps bptr zt zobj (@sd_h bptr zt zobj d6 HS7)) g0),
    forall (NL7 : @MemInvScNL rc hp F d7 st6 m6 c5 LA5 LBL6 (Z_to_bv 64 (zt_errno (@d_t bptr zt zobj d6)))),
    forall (MC7 : @MemInvSc rc librep hp F d7 st6 m6 c5),
    forall (AG6 : forall (A : Z) (cs : list cell) (_ : rw_cells psegsS m5 A cs) (_ : Z.le (Z.sub (ac_sp F) 336) A) (_ : Z.le (Z.add A (Z.of_nat (cells_size cs))) (ac_sp F)), rw_cells psegsS m6 A cs),
    forall (L06 : rw_cells psegsS m6 (Z.sub (ac_sp F) 336) (@cons cell (Cells.CB 64 l0) (@cons cell (Cells.CB 4 j4) (@cons cell (Cells.CB 44 l1) (@nil cell))))),
    forall (U6 : rw_cells psegsS m6 (Z.add (Z.sub (ac_sp F) 336) 112) (@cons cell (C8 (Z_to_bv 64 (@h_n zobj e))) (@nil cell))),
    forall (L26 : rw_cells psegsS m6 (Z.add (Z.sub (ac_sp F) 336) 120) (@cons cell (Cells.CB 112 l2) (@nil cell))),
    forall (SV6 : rw_cells psegsS m6 (Z.add (Z.sub (ac_sp F) 336) S_DS_SAVES_OFF) (@map (bv 64) cell C8 sv)),
    forall (LA06 : rw_cells psegsS m6 (Z.sub (ac_sp F) 336) (@cons cell (Cells.CB 64 l0) (@nil cell))),
    forall (LB06 : rw_cells psegsS m6 (Z.add (Z.sub (ac_sp F) 336) (Z.of_nat 64)) (@cons cell (Cells.CB 4 j4) (@cons cell (Cells.CB 44 l1) (@nil cell)))),
    forall (J46 : rw_cells psegsS m6 (Z.add (Z.sub (ac_sp F) 336) 64) (@cons cell (Cells.CB 4 j4) (@nil cell))),
    forall (LC06 : rw_cells psegsS m6 (Z.add (Z.sub (ac_sp F) 336) 68) (@cons cell (Cells.CB 44 l1) (@nil cell))),
    forall (w4 : bv 64),
    forall (EC6 : rw_cells psegsS m6 (Z.add (Z.sub (ac_sp F) 336) 64) (@cons cell (C4 w4) (@nil cell))),
    forall (m7 : forall _ : bv 64, option (bv 8)),
    forall (CQ7 : rw_cells psegsS m7 (Z.add (Z.sub (ac_sp F) 336) 64) (@cons cell (C4 (Z_to_bv 64 0)) (@nil cell))),
    forall (MU7 : munch (@cons (prod Z Z) (@pair Z Z (Z.add (Z.sub (ac_sp F) 336) 64) (Z.add (Z.sub (ac_sp F) 336) 68)) (@nil (prod Z Z))) m6 m7),
    forall (WM7 : wmono psegsS m6 m7),
    forall (MI7 : mem_inv psegsS m7),
    forall (PVR : and (Z.le (Z.add pv 248) (@ATOP rc)) (or (Z.le (Z.add pv 248) 65536) (Z.le AddrPS.img_hi pv))),
    forall (TRH7 : forall (A : Z) (cs : list cell) (_ : rw_cells psegsS m6 A cs) (_ : Z.le (Z.add A (Z.of_nat (cells_size cs))) (@ATOP rc)), rw_cells psegsS m7 A cs),
    forall (GMODE : or (@eq Z (GzStateS.gz_mode g) GzStateS.GZ_READ) (@eq Z (GzStateS.gz_mode g) GzStateS.GZ_WRITE)),
    forall (GV : @eq bool (GzqS.gz_valid g) true),
    forall (VALID1 : @eq bool (GzqLeaf.gz_mode_ok (GzStateS.gz_mode g1)) true),
    forall (GR6 : GzStateS.gz_ranges g1),
    forall (ma : Z),
    forall (GE1 : Z.lt 0 pv),
    forall (GE2 : Z.le (Z.add pv 248) (Z.pow 2 64)),
    forall (GE3 : GzStateS.gz_s32 (GzStateS.gz_mode g1)),
    forall (GE4 : GzStateS.gz_s32 (GzStateS.gz_err g1)),
    forall (GE5 : and (Z.le 0 ma) (Z.lt ma (Z.pow 2 64))),
    forall (GE6 : rw_cells psegsS m6 (Z.add pv 24) (@cons cell (C4 (Z_to_bv 64 (GzStateS.gz_mode g1))) (@nil cell))),
    forall (GE7 : rw_cells psegsS m6 (Z.add pv 120) (@cons cell (C4 (Z_to_bv 64 (GzStateS.gz_err g1))) (@nil cell))),
    forall (GE8 : rw_cells psegsS m6 (Z.add pv 128) (@cons cell (C8 (Z_to_bv 64 ma)) (@nil cell))),
    forall (m8 : forall _ : bv 64, option (bv 8)),
    forall (y11'' : bv 64),
    forall (y12'' : bv 64),
    forall (y13'' : bv 64),
    forall (STO : @eq bool (GzqLeaf.gzerror_stores pv (GzStateS.gz_mode g1) (Z.add (Z.sub (ac_sp F) 336) 64)) true),
    forall (CQ8 : rw_cells psegsS m8 (Z.add (Z.sub (ac_sp F) 336) 64) (@cons cell (C4 (Z_to_bv 64 (GzStateS.gz_err g1))) (@nil cell))),
    forall (MU8 : munch (@cons (prod Z Z) (@pair Z Z (Z.add (Z.sub (ac_sp F) 336) 64) (Z.add (Z.add (Z.sub (ac_sp F) 336) 64) 4)) (@nil (prod Z Z))) m7 m8),
    forall (WM8 : wmono psegsS m7 m8),
    forall (MI8 : mem_inv psegsS m8),
    evt psegsS (fun ms' : machine_state => @implM PState psegsS (prod Z (dstate bptr zt zobj)) (@bindD PState bptr zt zobj unit Z (@znote PState bptr ps_so set_so_ps (@app Z (s "gz_seek whence=") (@app Z (sdecZ whz) (@app Z (s " off=") (@app Z (sdecZ off) (@app Z (s " rc=") (@app Z (sdecZ r) (@app Z (s " err=") (@app Z (sdecZ (GzqS.gz_errnum g1)) (@cons Z 10 (@nil Z))))))))))) (fun _ : unit => @ret PState bptr zt zobj Z (if Z.ltb r 0 then DSL_LIBERR else DSL_OK)) d7) st6 (@arm_postS rc librep hp F 50 d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms') (MS (mkR (Z_to_bv 64 S50_RET_ERR) (Z_to_bv 64 (Z.sub (ac_sp F) 336)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) u0 u1 u2 (Z_to_bv 64 (Z.add (ac_sp F) S_V_OFF)) (Z_to_bv 64 pv) (Z_to_bv 64 (GzqLeaf.gzerror_ret (addr! AddrPS.a_gz_decomp_2) (addr! AddrPS.a___init_libc_2) pv (GzStateS.gz_mode g1) (GzStateS.gz_err g1) ma)) y11'' y12'' y13'' u6 u7 u8 u9 (Z_to_bv 64 whz) (Z_to_bv 64 off) (Z_to_bv 64 r) s5 s6 s7 s8 s9 s10 s11 u10 u11 u12 u13) F6 (Z_to_bv 64 S50_RET_ERR) fc6 (@None (bv 64)) m8 (seg_rom psegsS)).
  Proof.
    intros F d st ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m AOK c MC DI ROOM NB0 LSV SV LOC FRM FSZ GR EXK A16 ALO ARS ATR AB47 INB PKC AL RM1 RM2 RM3 ND SPD16 PC0 LA LBL NL LR V REL WF CH SCR HP CB AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR SYS SB MEMI ST AUX GZ l0 j4 l1 j8 l2 u L0 U0 L2 m1 U1 MU1 WM1 MI1 ST1 V1 MC1 slot e y13 y14 y15 y16 m2 d2 c2 MC2 pv A0R SL EE HK HPN HPA P0 U2 MU2 WM2 PR2 PCB DH2 OB2 PC2 MF2 LA2 LBL2 NL2 LR2 V2 REL2 WF2 CH2 SCR2 HP2 CB2 AEF2 SO2 P PAY2 CFG2 IB12 IB22 IB32 ERR2 UP2 UR2 SYS2 SB2 MEMI2 ST2 AUX2 GZ2 E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 E15 E16 E17 E18 E19 E20 E21 E22 E23 E24 E25 E26 HSR2 E27 E28 WP2 WPL2 WCUR2 WHL2 WFC2 U8P2 PAYP2 PAYT2 m3 z12 pc3 c3 V3 MI3 MU3 WM3 PB3 WFc2 ALc2 VPc2 VBc2 PLc2 PCFE2 FEPL2 PPc2 SEPc2 PCM3 PCB3 d3 STV3 MC3 MF3 E3' E5' DP3 WP3 U8P3 P3 m4 z11 z12' pc4 c4 V4 MI4 MU4 WM4 PB4 WFc3 ALc3 VPc3 VBc3 PLc3 PCFE3 FEPL3 PPc3 SEPc3 PCM4 WFd3 REL3 PCB4 d4 STV4 MC4 MF4 WFd4 REL4 DP4 U8P4 mag UA16 c5 d5 UR16 UW16 UK16 y11 y12' y13' y14' m5 MU5 WM5 MI5 V5 PB5 WFc4 ALc4 VPc4 VBc4 PLc4 PCFE4 FEPL4 PPc4 SEPc4 MAGR PC5R PS5 KP KC KFE KH KT KA KB KS KN KOB KOW KDG KTE STV5 MC5 PC4' MF5 MF05 TR25 TR05 SV5 L05 L25 PRV PR012 PR05 U5 LA5 LBL5 NL5 LR5 V5' REL5 WF5 CH5 SCR5 HP5 CB5 AEF5 SO5 PAY5 CFG5 IB15 IB25 IB35 ERR5 UP5 UR5 SYS5 SB5 MEMI5 ST5 AUX5 GZ5 WHL5 WH5 DH5 KE KG EN EIN KGZ g HPG HREP HHI HIH W1 W2 whz c6 WHR C6R off QQ x1' x10' x11' x12' x13' x14' x15' x16' CUR0 DI5 EXK5 LOC5X AN5 RMT PRE0 BP5 LBR5 ND5 NB5 GIH OFFR WA5 RUN gs1 es1 r g1 RR1 LG1 SC1 CF1 EV1 TK1 NT1 RQ1 PK1 REL1 d6 st6 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 F6 fc6 m6 LBL6 GPOST GREP6 GIH6 RD6 WR6 FPK6 LK6 ZX TK SOx RF RR GM1 XT1 TKR TKE XIN NL6 PRA6 MAG6 FC6 ND6 IDS6 HE7 d7 Fr nb INC DB DH6 PERM6 ND6' NBF DP6 XP6 NDB6 IDB6 MI6 STK6 RAUX6 RH6 LBR6 RP6 SYS6 ERR6 SCH6 KL6 NB6 NLr ELBL LRNL SELF5 M2 M3 HINV7 DT6 DA6 DHX ZT7 LR7 STV0 GRM BG STP BND GRG HVR GENT WH0 GROW OFFC CAP LOW1 SUM1 BG1 SS5 SS6 V6 REL6 WF6 WHL6 WH6 EIN6 HSR6 HS7 HSR7 WF7 G6 GZ7 NL7 MC7 AG6 L06 U6 L26 SV6 LA06 LB06 J46 LC06 w4 EC6 m7 CQ7 MU7 WM7 MI7 PVR TRH7 GMODE GV VALID1 GR6 ma GE1 GE2 GE3 GE4 GE5 GE6 GE7 GE8 m8 y11'' y12'' y13'' STO CQ8 MU8 WM8 MI8.
       
      assert (ER1' : - 2 ^ 31 <= GzStateS.gz_err g1 < 2 ^ 31) by (unfold GzStateS.gz_s32 in GE4; lia).
      eapply (s50_note _ _ (ac_sp F - 336) (GzStateS.gz_err g1) m8 F6 fc6); [exact ER1'| exact CQ8|].
      apply evt_done.
      assert (GV1 : GzqS.gz_valid g1 = true) by (unfold GzqS.gz_valid in *; rewrite GM1; exact GV).
      assert (ERRN : GzqS.gz_errnum g1 = GzStateS.gz_err g1) by (unfold GzqS.gz_errnum; rewrite GV1; reflexivity).
      rewrite ERRN.
      change (s"gz_seek whence=" ++ sdecZ whz ++ s" off=" ++ sdecZ off ++ s" rc=" ++ sdecZ r ++ s" err=" ++
              sdecZ (GzStateS.gz_err g1) ++ [10])
        with (seek_lineS whz off r (GzStateS.gz_err g1)).
       
      pose proof NL7 as (_ & _ & _ & _ & _ & HP7 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ST7 & _ & _).
      assert (MU68 : munch [(ac_sp F - 336 + 64, ac_sp F - 336 + 68)] m6 m8).
      { intros x Hx. rewrite (MU8 x).
        - apply MU7. exact Hx.
        - cbn [outside] in *. replace (ac_sp F - 336 + 64 + 4) with (ac_sp F - 336 + 68) by lia. exact Hx. }
      assert (WM68 : wmono psegsS m6 m8) by exact (wmono_trans psegsS m6 m7 m8 WM7 WM8).
      assert (ST8 : stk psegsS m8 (ac_lo F) (ac_sp F)).
      { apply (stk_store4_50 m6 m8 (ac_lo F) (ac_sp F) (ac_sp F - 336 + 64) (Z_to_bv 64 (GzStateS.gz_err g1)) ST7);
          [| exact WM68| exact CQ8| lia].
        replace (ac_sp F - 336 + 64 + 4) with (ac_sp F - 336 + 68) by lia. exact MU68. }
      assert (V8 : VAT psegsS m8 (ac_sp F + S_V_OFF) c5).
      { unfold VAT in *. eapply (rw_cells_transport psegsS); [exact V6| exact MU68| exact WM68|].
        cbn [disjoint_from]. unfold S_V_OFF. split; [lia| exact I]. }
      pose proof (HStoreKitS.vm_rel_sd_h37 _ _ _ _ _ _ REL6 HSR7) as REL7. change (sd_h d6 HS7) with d7 in REL7, WF7.
      assert (MC8 : MemInvSc librep hp F d7 st6 m8 c5).
      { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d7 d7 st6 m6 m8 _ c5 c5);
          first [ exact AOK| exact MC7| exact MU68| exact WM68| exact MI8| exact ST8| exact V8| exact REL7| exact WF7
                | reflexivity | apply Z.le_refl
                | (unfold PA_fr_lib.wbelow; repeat constructor; cbn [fst snd]; unfold S_V_OFF; lia)
                | (match goal with |- ?G => idtac "MC8_LEFT" G end; fail 1) ]. }
      pose proof (f_equal d_out_bytes ZX) as OBX. pose proof (f_equal d_pc ZX) as PCX. pose proof (f_equal d_fe ZX) as FEX.
      cbn in OBX, PCX, FEX.
      pose proof (PA_model.mf_pcfe _ _ _ MF05) as PC5.
      assert (PC7 : d_pc d7 <= d_fe d7) by (unfold d7; cbn [d_pc d_fe sd_h]; rewrite PCX, FEX; exact PC5).
      assert (OB7 : d_out_bytes d7 = d_out_bytes d).
      { unfold d7; cbn [d_out_bytes sd_h]; rewrite OBX, KOB. unfold d4, d3, d2. destruct d; reflexivity. }
      eapply implMD_bind.
      { eapply (NOTE librep hp LR_FRAME LR_VM TW F (ac_sp F - 336) d7 st6 m8 c5 FMT_gz_seekS
                  (seek_lineS whz off r (GzStateS.gz_err g1)) [PA_i whz; PA_li off; PA_li r; PA_i (GzStateS.gz_err g1)]
                  S_FMT_GZ_SEEK [] []).
          exact AOK. exact MC8. (apply rw_cells_nilG; lia). (unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia).
          exact SPD16. (unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia). (unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia).
          (apply rw_cells_nilG; lia).
          (match goal with |- Pf_iface.fmt_static _ _ = true => vm_compute; reflexivity end).
          (match goal with |- Pf_iface.args_static _ _ => idtac end;
             cbn [Pf_iface.args_static Pf_iface.arg_static app];
             split; [split; [lia| rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus;
                             change (2 ^ Z.of_N 64) with (2 ^ 64); apply mod64_mod32G]|];
             split; [split; [exact OFFR| rewrite Z_to_bv_unsigned; reflexivity]|];
             split; [split; [exact RR| rewrite Z_to_bv_unsigned; reflexivity]|];
             split; [split; [exact ER1'| rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus;
                             change (2 ^ Z.of_N 64) with (2 ^ 64); apply mod64_mod32G]| exact I]).
          (apply line_gz_seekS; [lia| exact OFFR| exact RR| exact ER1']).
          (match goal with |- fp_calls _ _ _ = [] => vm_compute; reflexivity end).
          apply seek_lineS_len. apply seek_lineS_bytes.
          (match goal with |- context [zlength ?l] => change (zlength l) with 0 end; unfold S_V_OFF; lia).
          (unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia).
          exact FC6. }
      cbv beta. intros [] d9 st9 ms9 PO9.
      destruct PO9 as (o0 & o1 & o2 & q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR9 & fc9 & m9 & -> & FRM9 & Ed9
                       & MC9 & FC9 & PR9 & MU9 & WM9).
      cbn [snd] in Ed9, MC9. subst d9.
      apply implMD_ret.
      rewrite (ret_pc_even S50_RET_NOTE) by (unfold S50_RET_NOTE; vm_compute; first [reflexivity | split; [discriminate | reflexivity]]).
      eapply (s50_rc _ r m9 FR9 fc9); [exact RR|]. apply evt_done.
      pose proof (seek_lineS_len whz off r (GzStateS.gz_err g1)) as LL.
       
      assert (TR68 : forall A cs, rw_cells psegsS m6 A cs ->
                       (A + Z.of_nat (cells_size cs) <= ac_sp F - 336 + 64 \/ ac_sp F - 336 + 68 <= A) -> rw_cells psegsS m8 A cs).
      { intros A cs RC HO. eapply (rw_cells_transport psegsS); [exact RC| exact MU68| exact WM68|].
        cbn [disjoint_from]. split; [first [ (clear - HO; lia) | lia ] | exact I]. }
      assert (SV8 : rw_cells psegsS m8 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
      { apply TR68; [exact SV6| right; unfold S_DS_SAVES_OFF; lia]. }
      assert (LOC8 : exists loc', rw_cells psegsS m8 (ac_sp F - 336) [Cells.CB 232 loc']).
      { assert (QL1 : rw_cells psegsS m8 (ac_sp F - 336) [Cells.CB 64 l0]) by (apply TR68; [exact LA06| left; cbn; lia]).
        assert (QL3 : rw_cells psegsS m8 (ac_sp F - 336 + 68) [Cells.CB 44 l1]) by (apply TR68; [exact LC06| right; lia]).
        assert (QL4 : rw_cells psegsS m8 (ac_sp F - 336 + 112) [C8 (Z_to_bv 64 (h_n e))]) by (apply TR68; [exact U6| right; lia]).
        assert (QL5 : rw_cells psegsS m8 (ac_sp F - 336 + 120) [Cells.CB 112 l2]) by (apply TR68; [exact L26| right; lia]).
        assert (X : rw_cells psegsS m8 (ac_sp F - 336)
                      ([Cells.CB 64 l0] ++ [C4 (Z_to_bv 64 (GzStateS.gz_err g1))] ++ [Cells.CB 44 l1] ++
                       [C8 (Z_to_bv 64 (h_n e))] ++ [Cells.CB 112 l2])).
        { apply (proj2 (rw_cells_app psegsS _ _ _ _)). split; [exact QL1|]. cbn [cells_size csize Nat.add].
          replace (ac_sp F - 336 + Z.of_nat 64) with (ac_sp F - 336 + 64) by lia.
          apply (proj2 (rw_cells_app psegsS _ _ _ _)). split; [exact CQ8|]. cbn [cells_size csize Nat.add].
          replace (ac_sp F - 336 + 64 + Z.of_nat 4) with (ac_sp F - 336 + 68) by lia.
          apply (proj2 (rw_cells_app psegsS _ _ _ _)). split; [exact QL3|]. cbn [cells_size csize Nat.add].
          replace (ac_sp F - 336 + 68 + Z.of_nat 44) with (ac_sp F - 336 + 112) by lia.
          apply (proj2 (rw_cells_app psegsS _ _ _ _)). split; [exact QL4|]. cbn [cells_size csize Nat.add].
          replace (ac_sp F - 336 + 112 + Z.of_nat 8) with (ac_sp F - 336 + 120) by lia. exact QL5. }
        pose proof (rw_cells_merge psegsS m8 (ac_sp F - 336) [] _ [] (ltac:(rewrite app_nil_r; exact X))) as Y.
        cbn [app cells_size csize Nat.add] in Y. eexists. exact Y. }
      destruct LOC8 as (loc8 & LOC8).
      assert (SV9 : rw_cells psegsS m9 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
      { eapply (rw_cells_presSG F (winVS F)); [exact SV8| exact PR9| unfold S_DS_SAVES_OFF, S_DS_FRAME; lia|].
        intros q Hq X. rewrite cells_size_map_C8G, LSV in Hq. unfold winVS, S_V_OFF, S_DS_SAVES_OFF in *. lia. }
      assert (LOC9 : rw_cells psegsS m9 (ac_sp F - 336) [Cells.CB 232 loc8]).
      { eapply (rw_cells_presSG F (winVS F)); [exact LOC8| exact PR9| unfold S_DS_FRAME; lia|].
        intros q Hq X. cbn in Hq. unfold winVS, S_V_OFF in *. lia. }
       
      assert (PR68 : presS F (winArmS F) m6 m8).
      { apply (presS_of_munch_out50 F _ _ m6 m8 MU68 WM68). intros a Ha HC.
        unfold pclientS in HC. destruct HC as [[H1 H2]|[(b & Hb & Hr)|[H1 H2]]].
        - cbn [outside]. split; [| exact I]. intros X. apply H2. right. unfold winDS, S_DS_SAVES_OFF, S_DS_FRAME. lia.
        - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP7 (in_or_app _ _ _ (or_introl Hb))) as (R1 & _ & _ & R4 & R5).
          cbn [outside]. split; [lia| exact I].
        - cbn [outside]. unfold PRELRO_LO, GLOBALS_TOP in H1. split; [lia| exact I]. }
      assert (PRA9 : presS F (winArmS F) m m9).
      { eapply PA_fr_lib.presS_trans; [exact PR05|]. eapply PA_fr_lib.presS_trans; [exact PRA6|].
        eapply PA_fr_lib.presS_trans; [exact PR68|]. eapply presS_monoG; [exact PR9| intros q X; left; exact X]. }
       
      assert (MF7 : mf 0 d d7).
      { change 0 with (0 + 0). eapply mf_trans; [exact MF05| apply mf_zexit_h50; [exact ZX| exact TKE| exact PC5]| lia| lia]. }
      assert (MF9 : mf (0 + 1) d (PA_model.vnote_d true (seek_lineS whz off r (GzStateS.gz_err g1)) d7)).
      { eapply mf_trans; [exact MF7| apply PA_model.vnote_d_mf; [lia| exact PC7]| lia| lia]. }
      unfold arm_postS.
      do 31 eexists. split; [reflexivity|].
      split; [exact FRM9|]. split; [destruct (r <? 0); unfold DSL_LIBERR, DSL_OK; lia|].
      split; [eexists; exact MC9|].
      split; [exact SV9|]. split; [exact LOC9|]. split; [exact PRA9|].
      eapply mf_arm_frame; [exact MF9| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia].
  Qed.
   
  Lemma s50_refileH :
    forall (F : actxS),
    forall (d : dstate bptr zt zobj),
    forall (st : PState),
    forall (ra : bv 64),
    forall (t0 : bv 64),
    forall (t1 : bv 64),
    forall (t2 : bv 64),
    forall (a0 : bv 64),
    forall (a1 : bv 64),
    forall (a2 : bv 64),
    forall (a3 : bv 64),
    forall (a4 : bv 64),
    forall (a5 : bv 64),
    forall (a6 : bv 64),
    forall (a7 : bv 64),
    forall (s2 : bv 64),
    forall (s3 : bv 64),
    forall (s4 : bv 64),
    forall (s5 : bv 64),
    forall (s6 : bv 64),
    forall (s7 : bv 64),
    forall (s8 : bv 64),
    forall (s9 : bv 64),
    forall (s10 : bv 64),
    forall (s11 : bv 64),
    forall (t3 : bv 64),
    forall (t4 : bv 64),
    forall (t5 : bv 64),
    forall (t6 : bv 64),
    forall (sv : list (bv 64)),
    forall (loc : list (bv 8)),
    forall (FR : bvmap 5 (bv 64)),
    forall (fc : bv 32),
    forall (m : forall _ : bv 64, option (bv 8)),
    forall (AOK : @sactx_ok rc F),
    forall (c : vmc),
    forall (MC : @MemInvSc rc librep hp F d st m c),
    forall (DI : dinv d),
    forall (ROOM : arm_room d),
    forall (NB0 : @eq Z (@d_nbits bptr zt zobj d) 0),
    forall (LSV : @eq nat (@Datatypes.length (bv 64) sv) 13%nat),
    forall (SV : rw_cells psegsS m (Z.add (Z.sub (ac_sp F) 336) S_DS_SAVES_OFF) (@map (bv 64) cell C8 sv)),
    forall (LOC : rw_cells psegsS m (Z.sub (ac_sp F) 336) (@cons cell (Cells.CB 232 loc) (@nil cell))),
    forall (FRM : frm0 fc),
    forall (FSZ : forall _ : N.le 28 50, Z.le (SysState.sysm_file_size (zt_sys (@d_t bptr zt zobj d))) SysState.FILE_MAX),
    forall (GR : gz_roomS d),
    forall (EXK : ExitKitP.exit_kitP m),
    forall (A16 : @eq Z (Z.modulo (ac_sp F) 16) 0),
    forall (ALO : Z.le (@ATOP rc) (ac_lo F)),
    forall (ARS : Z.le (Z.add (ac_lo F) 65536) (Z.sub (ac_sp F) 336)),
    forall (ATR : Z.le (Z.add (ac_sp F) 1232) (ac_ab F)),
    forall (AB47 : Z.le (ac_ab F) (Z.pow 2 47)),
    forall (INB : @In block (ac_buf F) (ac_lb F)),
    forall (PKC : @eq Z (pk_cfg (ac_k F)) (ac_cfg F)),
    forall (AL : Z.le 140735332483072 (@ATOP rc)),
    forall (RM1 : Z.le (@d_pc bptr zt zobj d) (@d_fe bptr zt zobj d)),
    forall (RM2 : Z.lt (Z.add (@d_alloc_n bptr zt zobj d) 64) (Z.pow 2 31)),
    forall (RM3 : Z.lt (Z.add (@d_out_bytes bptr zt zobj d) (Z.mul 239 64)) (Z.pow 2 62)),
    forall (ND : Z.le S_VNOTE_DEPTH 65536),
    forall (SPD16 : @eq Z (Z.modulo (Z.sub (ac_sp F) 336) 16) 0),
    forall (PC0 : Z.le (@d_pc bptr zt zobj d) (@d_fe bptr zt zobj d)),
    forall (LA : list block),
    forall (LBL : list block),
    forall (NL : @MemInvScNL rc hp F d st m c LA LBL (Z_to_bv 64 (zt_errno (@d_t bptr zt zobj d)))),
    forall (LR : librep m d (pws c) LA LBL),
    forall (V : VAT psegsS m (Z.add (ac_sp F) S_V_OFF) c),
    forall (REL : @vm_rel zt zobj hp (ac_pay F) (ac_cfg F) d c),
    forall (WF : @vm_wf zt zobj d),
    forall (CH : arena_chain psegsS m (mv_arena c) (@d_arena bptr zt zobj d) LA),
    forall (SCR : scratch_ok m d LA),
    forall (HP : @RHEAP rc st (@app block (ac_lb F) (@app block LA LBL)) m),
    forall (CB : not (@eq Malloc.brkstate (Malloc.c_brk (Malloc.s_ctx (ps_m st))) Malloc.BrkUntried)),
    forall (AEF : @aef_cells zt zobj psegsS PAEF_BLOCK PAEF_EXT m d),
    forall (SO : stdout_file m (ps_so st)),
    forall (PAY : bytes_at psegsS m (ac_pay F) (to_bytes (@d_prog bptr zt zobj d))),
    forall (CFG : bytes_at psegsS m (ac_cfg F) (to_bytes (@d_cfg bptr zt zobj d))),
    forall (IB1 : Z.le (blk_addr (ac_buf F)) (ac_cfg F)),
    forall (IB2 : Z.le (Z.add (ac_cfg F) (@zlength Z (@d_cfg bptr zt zobj d))) (ac_pay F)),
    forall (IB3 : Z.le (Z.add (ac_pay F) (@zlength Z (@d_prog bptr zt zobj d))) (Z.add (blk_addr (ac_buf F)) (blk_size (ac_buf F)))),
    forall (ERR : rw_cells psegsS m RERRNO (@cons cell (C4 (Z_to_bv 64 (zt_errno (@d_t bptr zt zobj d)))) (@nil cell))),
    forall (UP : stdout_ptr_cells m),
    forall (UR : prelro_cells0 m),
    forall (SYS : TrampSysStmtS.sys_cells m (zt_sys (@d_t bptr zt zobj d))),
    forall (SB : sbufs_cellsS m),
    forall (MEMI : mem_inv psegsS m),
    forall (ST : stk psegsS m (ac_lo F) (ac_sp F)),
    forall (AUX : @rauxv_ok rc m (ac_ab F)),
    forall (GZ : forall (i : N) (g : GzStateS.gzst) (_ : N.lt i 16) (_ : @eq (option zobj) (@h_p zobj (@nthN (handle zobj) i (@d_h bptr zt zobj d) (@h_empty zobj))) (@Some zobj (ZO_gz g))), GzBoundS.gz_runU (@d_steps bptr zt zobj d) g),
    forall (l0 : list (bv 8) := @firstn (bv 8) 64 loc),
    forall (j4 : list (bv 8) := @firstn (bv 8) 4 (@skipn (bv 8) 64 loc)),
    forall (l1 : list (bv 8) := @firstn (bv 8) 44 (@skipn (bv 8) 4 (@skipn (bv 8) 64 loc))),
    forall (j8 : list (bv 8) := @firstn (bv 8) 8 (@skipn (bv 8) 44 (@skipn (bv 8) 4 (@skipn (bv 8) 64 loc)))),
    forall (l2 : list (bv 8) := @firstn (bv 8) 112 (@skipn (bv 8) 8 (@skipn (bv 8) 44 (@skipn (bv 8) 4 (@skipn (bv 8) 64 loc))))),
    forall (u : bv 64 := Z_to_bv 64 (zjunk (@firstn (bv 8) 8 j8))),
    forall (L0 : rw_cells psegsS m (Z.sub (ac_sp F) 336) (@cons cell (Cells.CB 64 l0) (@cons cell (Cells.CB 4 j4) (@cons cell (Cells.CB 44 l1) (@nil cell))))),
    forall (U0 : rw_cells psegsS m (Z.add (Z.sub (ac_sp F) 336) 112) (@cons cell (C8 u) (@nil cell))),
    forall (L2 : rw_cells psegsS m (Z.add (Z.sub (ac_sp F) 336) 120) (@cons cell (Cells.CB 112 l2) (@nil cell))),
    forall (m1 : forall _ : bv 64, option (bv 8)),
    forall (U1 : rw_cells psegsS m1 (Z.add (Z.sub (ac_sp F) 336) 112) (@cons cell (C8 (Z_to_bv 64 0)) (@nil cell))),
    forall (MU1 : munch (@cons (prod Z Z) (@pair Z Z (Z.add (Z.sub (ac_sp F) 336) 112) (Z.add (Z.sub (ac_sp F) 336) 120)) (@nil (prod Z Z))) m m1),
    forall (WM1 : wmono psegsS m m1),
    forall (MI1 : mem_inv psegsS m1),
    forall (ST1 : stk psegsS m1 (ac_lo F) (ac_sp F)),
    forall (V1 : VAT psegsS m1 (Z.add (ac_sp F) S_V_OFF) c),
    forall (MC1 : @MemInvSc rc librep hp F d st m1 c),
    forall (slot : N),
    forall (e : handle zobj),
    forall (y13 : bv 64),
    forall (y14 : bv 64),
    forall (y15 : bv 64),
    forall (y16 : bv 64),
    forall (m2 : forall _ : bv 64, option (bv 8)),
    forall (d2 : dstate bptr zt zobj := @sd_pc bptr zt zobj d (hget0_siteS.hget0_pcS d)),
    forall (c2 : vmc := set_pc c (hget0_siteS.hget0_pcS d)),
    forall (MC2 : @MemInvSc rc librep hp F d2 st m2 c2),
    forall (pv : Z := hget0_siteS.hget0_a0S c (@Some (prod N (handle zobj)) (@pair N (handle zobj) slot e))),
    forall (A0R : and (Z.le 0 pv) (Z.lt pv (Z.pow 2 64))),
    forall (SL : N.lt slot 16),
    forall (EE : @eq (handle zobj) e (@nthN (handle zobj) slot (@d_h bptr zt zobj d) (@h_empty zobj))),
    forall (HK : @eq Z (@h_kind zobj e) K_GZ),
    forall (HPN : not (@eq (option zobj) (@h_p zobj e) (@None zobj))),
    forall (HPA : hp (@h_p zobj e) pv),
    forall (P0 : Z.lt 0 pv),
    forall (U2 : rw_cells psegsS m2 (Z.add (Z.sub (ac_sp F) 336) 112) (@cons cell (C8 (Z_to_bv 64 (@h_n zobj e))) (@nil cell))),
    forall (MU2 : munch (@cons (prod Z Z) (@pair Z Z (Z.add (Z.add (ac_sp F) S_V_OFF) 16) (Z.add (Z.add (ac_sp F) S_V_OFF) 24)) (@cons (prod Z Z) (@pair Z Z (Z.add (Z.sub (ac_sp F) 336) 112) (Z.add (Z.add (Z.sub (ac_sp F) 336) 112) 8)) (@nil (prod Z Z)))) m1 m2),
    forall (WM2 : wmono psegsS m1 m2),
    forall (PR2 : presS F (winArmS F) m1 m2),
    forall (PCB : and (Z.le (@d_pc bptr zt zobj d) (hget0_siteS.hget0_pcS d)) (Z.le (hget0_siteS.hget0_pcS d) (@d_fe bptr zt zobj d))),
    forall (DH2 : @eq (list (handle zobj)) (@d_h bptr zt zobj d2) (@d_h bptr zt zobj d)),
    forall (OB2 : @eq Z (@d_out_bytes bptr zt zobj d2) (@d_out_bytes bptr zt zobj d)),
    forall (PC2 : Z.le (@d_pc bptr zt zobj d2) (@d_fe bptr zt zobj d2)),
    forall (MF2 : mf 0 d d2),
    forall (LA2 : list block),
    forall (LBL2 : list block),
    forall (NL2 : @MemInvScNL rc hp F d2 st m2 c2 LA2 LBL2 (Z_to_bv 64 (zt_errno (@d_t bptr zt zobj d2)))),
    forall (LR2 : librep m2 d2 (pws c2) LA2 LBL2),
    forall (V2 : VAT psegsS m2 (Z.add (ac_sp F) S_V_OFF) c2),
    forall (REL2 : @vm_rel zt zobj hp (ac_pay F) (ac_cfg F) d2 c2),
    forall (WF2 : @vm_wf zt zobj d2),
    forall (CH2 : arena_chain psegsS m2 (mv_arena c2) (@d_arena bptr zt zobj d2) LA2),
    forall (SCR2 : scratch_ok m2 d2 LA2),
    forall (HP2 : @RHEAP rc st (@app block (ac_lb F) (@app block LA2 LBL2)) m2),
    forall (CB2 : not (@eq Malloc.brkstate (Malloc.c_brk (Malloc.s_ctx (ps_m st))) Malloc.BrkUntried)),
    forall (AEF2 : @aef_cells zt zobj psegsS PAEF_BLOCK PAEF_EXT m2 d2),
    forall (SO2 : stdout_file m2 (ps_so st)),
    forall (P : list (bv 8) := to_bytes (@d_prog bptr zt zobj d2)),
    forall (PAY2 : bytes_at psegsS m2 (ac_pay F) P),
    forall (CFG2 : bytes_at psegsS m2 (ac_cfg F) (to_bytes (@d_cfg bptr zt zobj d2))),
    forall (IB12 : Z.le (blk_addr (ac_buf F)) (ac_cfg F)),
    forall (IB22 : Z.le (Z.add (ac_cfg F) (@zlength Z (@d_cfg bptr zt zobj d2))) (ac_pay F)),
    forall (IB32 : Z.le (Z.add (ac_pay F) (@zlength Z (@d_prog bptr zt zobj d2))) (Z.add (blk_addr (ac_buf F)) (blk_size (ac_buf F)))),
    forall (ERR2 : rw_cells psegsS m2 RERRNO (@cons cell (C4 (Z_to_bv 64 (zt_errno (@d_t bptr zt zobj d2)))) (@nil cell))),
    forall (UP2 : stdout_ptr_cells m2),
    forall (UR2 : prelro_cells0 m2),
    forall (SYS2 : TrampSysStmtS.sys_cells m2 (zt_sys (@d_t bptr zt zobj d2))),
    forall (SB2 : sbufs_cellsS m2),
    forall (MEMI2 : mem_inv psegsS m2),
    forall (ST2 : stk psegsS m2 (ac_lo F) (ac_sp F)),
    forall (AUX2 : @rauxv_ok rc m2 (ac_ab F)),
    forall (GZ2 : forall (i : N) (g : GzStateS.gzst) (_ : N.lt i 16) (_ : @eq (option zobj) (@h_p zobj (@nthN (handle zobj) i (@d_h bptr zt zobj d2) (@h_empty zobj))) (@Some zobj (ZO_gz g))), GzBoundS.gz_runU (@d_steps bptr zt zobj d2) g),
    forall (E1 : @eq Z (mv_prog c2) (ac_pay F)),
    forall (E2 : @eq Z (mv_prog_len c2) (@zlength Z (@d_prog bptr zt zobj d2))),
    forall (E3 : @eq Z (mv_pc c2) (@d_pc bptr zt zobj d2)),
    forall (E4 : @eq Z (mv_op_off c2) (@d_op_off bptr zt zobj d2)),
    forall (E5 : @eq Z (mv_frame_end c2) (@d_fe bptr zt zobj d2)),
    forall (E6 : @eq Z (mv_cfg c2) (ac_cfg F)),
    forall (E7 : @eq Z (mv_cfg_len c2) (@zlength Z (@d_cfg bptr zt zobj d2))),
    forall (E8 : @eq Z (mv_repeats c2) (@d_repeats bptr zt zobj d2)),
    forall (E9 : @eq Z (mv_terse c2) (zb (@d_terse bptr zt zobj d2))),
    forall (E10 : @eq Z (mv_step_max c2) (@d_step_max bptr zt zobj d2)),
    forall (E11 : @eq Z (mv_budget c2) (@d_budget bptr zt zobj d2)),
    forall (E12 : @eq Z (mv_steps c2) (@d_steps bptr zt zobj d2)),
    forall (E13 : @eq Z (mv_n_ok c2) (@d_n_ok bptr zt zobj d2)),
    forall (E14 : @eq Z (mv_n_liberr c2) (@d_n_liberr bptr zt zobj d2)),
    forall (E15 : @eq Z (mv_n_skip c2) (@d_n_skip bptr zt zobj d2)),
    forall (E16 : @eq Z (mv_saw_liberr c2) (zb (@d_saw_liberr bptr zt zobj d2))),
    forall (E17 : @eq Z (mv_last_rc c2) (@d_last_rc bptr zt zobj d2)),
    forall (E18 : @eq Z (mv_n_chk c2) (@d_n_chk bptr zt zobj d2)),
    forall (E19 : @eq Z (mv_n_fail c2) (@d_n_fail bptr zt zobj d2)),
    forall (E20 : @eq Z (mv_failed c2) (zb (@d_failed bptr zt zobj d2))),
    forall (E21 : @eq Z (mv_alloc_base c2) (@d_alloc_base bptr zt zobj d2)),
    forall (E22 : @eq Z (mv_out_bytes c2) (@d_out_bytes bptr zt zobj d2)),
    forall (E23 : @eq Z (mv_out_written c2) (@d_out_written bptr zt zobj d2)),
    forall (E24 : @eq Z (mv_digest c2) (@d_digest bptr zt zobj d2)),
    forall (E25 : @eq Z (mv_rng c2) (@d_rng bptr zt zobj d2)),
    forall (E26 : @eq Z (mv_live c2) (@d_live bptr zt zobj d2)),
    forall (HSR2 : @hs_rel zobj hp (@d_h bptr zt zobj d2) (mv_h c2)),
    forall (E27 : @eq Z (mv_bits c2) (@d_bits bptr zt zobj d2)),
    forall (E28 : @eq Z (mv_nbits c2) (@d_nbits bptr zt zobj d2)),
    forall (WP2 : @Forall Z (fun b : Z => and (Z.le 0 b) (Z.lt b 256)) (@d_prog bptr zt zobj d2)),
    forall (WPL2 : Z.lt (@zlength Z (@d_prog bptr zt zobj d2)) (Z.pow 2 27)),
    forall (WCUR2 : and (and (Z.le 0 (@d_op_off bptr zt zobj d2)) (Z.le (@d_op_off bptr zt zobj d2) (@d_pc bptr zt zobj d2))) (and (Z.le (@d_pc bptr zt zobj d2) (@d_fe bptr zt zobj d2)) (Z.le (@d_fe bptr zt zobj d2) (@zlength Z (@d_prog bptr zt zobj d2))))),
    forall (WHL2 : @eq nat (@Datatypes.length (handle zobj) (@d_h bptr zt zobj d2)) 16%nat),
    forall (WFC2 : vmc_wf c2),
    forall (U8P2 : P_aflag.u8_pre (Z.add (ac_sp F) S_V_OFF) c2 P),
    forall (PAYP2 : Z.lt 0 (ac_pay F)),
    forall (PAYT2 : Z.le (Z.add (ac_pay F) (@zlength Z (@d_prog bptr zt zobj d2))) (@ATOP rc)),
    forall (m3 : forall _ : bv 64, option (bv 8)),
    forall (z12 : bv 64),
    forall (pc3 : Z := P_aflag.u8_pc c2),
    forall (c3 : vmc := set_pc c2 pc3),
    forall (V3 : VAT psegsS m3 (Z.add (ac_sp F) S_V_OFF) c3),
    forall (MI3 : mem_inv psegsS m3),
    forall (MU3 : munch (@cons (prod Z Z) (@pair Z Z (Z.add (Z.add (ac_sp F) S_V_OFF) 16) (Z.add (Z.add (ac_sp F) S_V_OFF) 24)) (@nil (prod Z Z))) m2 m3),
    forall (WM3 : wmono psegsS m2 m3),
    forall (PB3 : u8ro psegsS m3 (mv_prog c2) P),
    forall (WFc2 : vmc_wf c2),
    forall (ALc2 : @eq Z (Z.modulo (Z.add (ac_sp F) S_V_OFF) 8) 0),
    forall (VPc2 : Z.lt 0 (Z.add (ac_sp F) S_V_OFF)),
    forall (VBc2 : Z.le (Z.add (Z.add (ac_sp F) S_V_OFF) VSIZE) (Z.pow 2 64)),
    forall (PLc2 : @eq Z (Z.of_nat (@Datatypes.length (bv 8) P)) (mv_prog_len c2)),
    forall (PCFE2 : Z.le (mv_pc c2) (mv_frame_end c2)),
    forall (FEPL2 : Z.le (mv_frame_end c2) (mv_prog_len c2)),
    forall (PPc2 : Z.lt 0 (mv_prog c2)),
    forall (SEPc2 : or (Z.le (Z.add (mv_prog c2) (mv_prog_len c2)) (Z.add (ac_sp F) S_V_OFF)) (Z.le (Z.add (Z.add (ac_sp F) S_V_OFF) VSIZE) (mv_prog c2))),
    forall (PCM3 : and (Z.le (mv_pc c2) pc3) (Z.le pc3 (mv_frame_end c2))),
    forall (PCB3 : and (Z.le (@d_op_off bptr zt zobj d2) pc3) (Z.le pc3 (@d_fe bptr zt zobj d2))),
    forall (d3 : dstate bptr zt zobj := @sd_pc bptr zt zobj d2 pc3),
    forall (STV3 : stk psegsS m3 (ac_lo F) (ac_sp F)),
    forall (MC3 : @MemInvSc rc librep hp F d3 st m3 c3),
    forall (MF3 : mf 0 d2 d3),
    forall (E3' : @eq Z (mv_pc c3) (@d_pc bptr zt zobj d3)),
    forall (E5' : @eq Z (mv_frame_end c3) (@d_fe bptr zt zobj d3)),
    forall (DP3 : @eq (list Z) (@d_prog bptr zt zobj d3) (@d_prog bptr zt zobj d2)),
    forall (WP3 : @Forall Z (fun b : Z => and (Z.le 0 b) (Z.lt b 256)) (@d_prog bptr zt zobj d3)),
    forall (U8P3 : P_aflag.u8_pre (Z.add (ac_sp F) S_V_OFF) c3 P),
    forall (P3 : Z.le 0 (@d_pc bptr zt zobj d3)),
    forall (m4 : forall _ : bv 64, option (bv 8)),
    forall (z11 : bv 64),
    forall (z12' : bv 64),
    forall (pc4 : Z := P_aflag.u8_pc c3),
    forall (c4 : vmc := set_pc c3 pc4),
    forall (V4 : VAT psegsS m4 (Z.add (ac_sp F) S_V_OFF) c4),
    forall (MI4 : mem_inv psegsS m4),
    forall (MU4 : munch (@cons (prod Z Z) (@pair Z Z (Z.add (Z.add (ac_sp F) S_V_OFF) 16) (Z.add (Z.add (ac_sp F) S_V_OFF) 24)) (@nil (prod Z Z))) m3 m4),
    forall (WM4 : wmono psegsS m3 m4),
    forall (PB4 : u8ro psegsS m4 (mv_prog c3) P),
    forall (WFc3 : vmc_wf c3),
    forall (ALc3 : @eq Z (Z.modulo (Z.add (ac_sp F) S_V_OFF) 8) 0),
    forall (VPc3 : Z.lt 0 (Z.add (ac_sp F) S_V_OFF)),
    forall (VBc3 : Z.le (Z.add (Z.add (ac_sp F) S_V_OFF) VSIZE) (Z.pow 2 64)),
    forall (PLc3 : @eq Z (Z.of_nat (@Datatypes.length (bv 8) P)) (mv_prog_len c3)),
    forall (PCFE3 : Z.le (mv_pc c3) (mv_frame_end c3)),
    forall (FEPL3 : Z.le (mv_frame_end c3) (mv_prog_len c3)),
    forall (PPc3 : Z.lt 0 (mv_prog c3)),
    forall (SEPc3 : or (Z.le (Z.add (mv_prog c3) (mv_prog_len c3)) (Z.add (ac_sp F) S_V_OFF)) (Z.le (Z.add (Z.add (ac_sp F) S_V_OFF) VSIZE) (mv_prog c3))),
    forall (PCM4 : and (Z.le (mv_pc c3) pc4) (Z.le pc4 (mv_frame_end c3))),
    forall (WFd3 : @vm_wf zt zobj d3),
    forall (REL3 : @vm_rel zt zobj hp (ac_pay F) (ac_cfg F) d3 c3),
    forall (PCB4 : and (Z.le (@d_op_off bptr zt zobj d3) pc4) (Z.le pc4 (@d_fe bptr zt zobj d3))),
    forall (d4 : dstate bptr zt zobj := @sd_pc bptr zt zobj d3 pc4),
    forall (STV4 : stk psegsS m4 (ac_lo F) (ac_sp F)),
    forall (MC4 : @MemInvSc rc librep hp F d4 st m4 c4),
    forall (MF4 : mf 0 d3 d4),
    forall (WFd4 : @vm_wf zt zobj d4),
    forall (REL4 : @vm_rel zt zobj hp (ac_pay F) (ac_cfg F) d4 c4),
    forall (DP4 : @eq (list Z) (@d_prog bptr zt zobj d4) (@d_prog bptr zt zobj d2)),
    forall (U8P4 : P_aflag.u8_pre (Z.add (ac_sp F) S_V_OFF) c4 P),
    forall (mag : Z := @fst Z Z (P_u16_u64.u16_fun (mv_frame_end c4) P (mv_pc c4))),
    forall (UA16 : @eq Z (@fst Z (dstate bptr zt zobj) (A26D.u16D d4)) mag),
    forall (c5 : vmc := set_pc c4 (@snd Z Z (P_u16_u64.u16_fun (mv_frame_end c4) P (mv_pc c4)))),
    forall (d5 : dstate bptr zt zobj := @snd Z (dstate bptr zt zobj) (A26D.u16D d4)),
    forall (UR16 : @vm_rel zt zobj hp (ac_pay F) (ac_cfg F) d5 c5),
    forall (UW16 : @vm_wf zt zobj d5),
    forall (UK16 : PA_model.dkeep d4 d5),
    forall (y11 : bv 64),
    forall (y12' : bv 64),
    forall (y13' : bv 64),
    forall (y14' : bv 64),
    forall (m5 : forall _ : bv 64, option (bv 8)),
    forall (MU5 : munch (@cons (prod Z Z) (@pair Z Z (Z.add (Z.add (ac_sp F) S_V_OFF) 16) (Z.add (Z.add (ac_sp F) S_V_OFF) 24)) (@nil (prod Z Z))) m4 m5),
    forall (WM5 : wmono psegsS m4 m5),
    forall (MI5 : mem_inv psegsS m5),
    forall (V5 : VAT psegsS m5 (Z.add (ac_sp F) S_V_OFF) c5),
    forall (PB5 : u8ro psegsS m5 (mv_prog c4) P),
    forall (WFc4 : vmc_wf c4),
    forall (ALc4 : @eq Z (Z.modulo (Z.add (ac_sp F) S_V_OFF) 8) 0),
    forall (VPc4 : Z.lt 0 (Z.add (ac_sp F) S_V_OFF)),
    forall (VBc4 : Z.le (Z.add (Z.add (ac_sp F) S_V_OFF) VSIZE) (Z.pow 2 64)),
    forall (PLc4 : @eq Z (Z.of_nat (@Datatypes.length (bv 8) P)) (mv_prog_len c4)),
    forall (PCFE4 : Z.le (mv_pc c4) (mv_frame_end c4)),
    forall (FEPL4 : Z.le (mv_frame_end c4) (mv_prog_len c4)),
    forall (PPc4 : Z.lt 0 (mv_prog c4)),
    forall (SEPc4 : or (Z.le (Z.add (mv_prog c4) (mv_prog_len c4)) (Z.add (ac_sp F) S_V_OFF)) (Z.le (Z.add (Z.add (ac_sp F) S_V_OFF) VSIZE) (mv_prog c4))),
    forall (MAGR : and (Z.le 0 mag) (Z.lt mag 65536)),
    forall (PC5R : and (Z.le (mv_pc c4) (@snd Z Z (P_u16_u64.u16_fun (mv_frame_end c4) P (mv_pc c4)))) (Z.le (@snd Z Z (P_u16_u64.u16_fun (mv_frame_end c4) P (mv_pc c4))) (mv_frame_end c4))),
    forall (PS5 : PA_model.prstep d4 d5),
    forall (KP : @eq (list Z) (@d_prog bptr zt zobj d5) (@d_prog bptr zt zobj d4)),
    forall (KC : @eq (list Z) (@d_cfg bptr zt zobj d5) (@d_cfg bptr zt zobj d4)),
    forall (KFE : @eq Z (@d_fe bptr zt zobj d5) (@d_fe bptr zt zobj d4)),
    forall (KH : @eq (list (handle zobj)) (@d_h bptr zt zobj d5) (@d_h bptr zt zobj d4)),
    forall (KT : @eq zt (@d_t bptr zt zobj d5) (@d_t bptr zt zobj d4)),
    forall (KA : @eq (list (prod bptr Z)) (@d_arena bptr zt zobj d5) (@d_arena bptr zt zobj d4)),
    forall (KB : @eq (list (prod N (prod bptr Z))) (@d_blocks bptr zt zobj d5) (@d_blocks bptr zt zobj d4)),
    forall (KS : @eq Z (@d_sched32 bptr zt zobj d5) (@d_sched32 bptr zt zobj d4)),
    forall (KN : @eq Z (@d_alloc_n bptr zt zobj d5) (@d_alloc_n bptr zt zobj d4)),
    forall (KOB : @eq Z (@d_out_bytes bptr zt zobj d5) (@d_out_bytes bptr zt zobj d4)),
    forall (KOW : @eq Z (@d_out_written bptr zt zobj d5) (@d_out_written bptr zt zobj d4)),
    forall (KDG : @eq Z (@d_digest bptr zt zobj d5) (@d_digest bptr zt zobj d4)),
    forall (KTE : @eq bool (@d_terse bptr zt zobj d5) (@d_terse bptr zt zobj d4)),
    forall (STV5 : stk psegsS m5 (ac_lo F) (ac_sp F)),
    forall (MC5 : @MemInvSc rc librep hp F d5 st m5 c5),
    forall (PC4' : Z.le (@d_pc bptr zt zobj d4) (@d_fe bptr zt zobj d4)),
    forall (MF5 : mf 0 d4 d5),
    forall (MF05 : mf 0 d d5),
    forall (TR25 : forall (A : Z) (cs : list cell) (_ : rw_cells psegsS m2 A cs) (_ : Z.le (Z.add A (Z.of_nat (cells_size cs))) (ac_sp F)), rw_cells psegsS m5 A cs),
    forall (TR05 : forall (A : Z) (cs : list cell) (_ : rw_cells psegsS m A cs) (_ : Z.le (Z.add A (Z.of_nat (cells_size cs))) (ac_sp F)) (_ : or (Z.le (Z.add A (Z.of_nat (cells_size cs))) (Z.add (Z.sub (ac_sp F) 336) 112)) (Z.le (Z.add (Z.sub (ac_sp F) 336) 120) A)), rw_cells psegsS m5 A cs),
    forall (SV5 : rw_cells psegsS m5 (Z.add (Z.sub (ac_sp F) 336) S_DS_SAVES_OFF) (@map (bv 64) cell C8 sv)),
    forall (L05 : rw_cells psegsS m5 (Z.sub (ac_sp F) 336) (@cons cell (Cells.CB 64 l0) (@cons cell (Cells.CB 4 j4) (@cons cell (Cells.CB 44 l1) (@nil cell))))),
    forall (L25 : rw_cells psegsS m5 (Z.add (Z.sub (ac_sp F) 336) 120) (@cons cell (Cells.CB 112 l2) (@nil cell))),
    forall (PRV : forall (ma mb : forall _ : bv 64, option (bv 8)) (_ : munch (@cons (prod Z Z) (@pair Z Z (Z.add (Z.add (ac_sp F) S_V_OFF) 16) (Z.add (Z.add (ac_sp F) S_V_OFF) 24)) (@nil (prod Z Z))) ma mb) (_ : wmono psegsS ma mb), presS F (winArmS F) ma mb),
    forall (PR012 : presS F (winArmS F) m m2),
    forall (PR05 : presS F (winArmS F) m m5),
    forall (U5 : rw_cells psegsS m5 (Z.add (Z.sub (ac_sp F) 336) 112) (@cons cell (C8 (Z_to_bv 64 (@h_n zobj e))) (@nil cell))),
    forall (LA5 : list block),
    forall (LBL5 : list block),
    forall (NL5 : @MemInvScNL rc hp F d5 st m5 c5 LA5 LBL5 (Z_to_bv 64 (zt_errno (@d_t bptr zt zobj d5)))),
    forall (LR5 : librep m5 d5 (pws c5) LA5 LBL5),
    forall (V5' : VAT psegsS m5 (Z.add (ac_sp F) S_V_OFF) c5),
    forall (REL5 : @vm_rel zt zobj hp (ac_pay F) (ac_cfg F) d5 c5),
    forall (WF5 : @vm_wf zt zobj d5),
    forall (CH5 : arena_chain psegsS m5 (mv_arena c5) (@d_arena bptr zt zobj d5) LA5),
    forall (SCR5 : scratch_ok m5 d5 LA5),
    forall (HP5 : @RHEAP rc st (@app block (ac_lb F) (@app block LA5 LBL5)) m5),
    forall (CB5 : not (@eq Malloc.brkstate (Malloc.c_brk (Malloc.s_ctx (ps_m st))) Malloc.BrkUntried)),
    forall (AEF5 : @aef_cells zt zobj psegsS PAEF_BLOCK PAEF_EXT m5 d5),
    forall (SO5 : stdout_file m5 (ps_so st)),
    forall (PAY5 : bytes_at psegsS m5 (ac_pay F) (to_bytes (@d_prog bptr zt zobj d5))),
    forall (CFG5 : bytes_at psegsS m5 (ac_cfg F) (to_bytes (@d_cfg bptr zt zobj d5))),
    forall (IB15 : Z.le (blk_addr (ac_buf F)) (ac_cfg F)),
    forall (IB25 : Z.le (Z.add (ac_cfg F) (@zlength Z (@d_cfg bptr zt zobj d5))) (ac_pay F)),
    forall (IB35 : Z.le (Z.add (ac_pay F) (@zlength Z (@d_prog bptr zt zobj d5))) (Z.add (blk_addr (ac_buf F)) (blk_size (ac_buf F)))),
    forall (ERR5 : rw_cells psegsS m5 RERRNO (@cons cell (C4 (Z_to_bv 64 (zt_errno (@d_t bptr zt zobj d5)))) (@nil cell))),
    forall (UP5 : stdout_ptr_cells m5),
    forall (UR5 : prelro_cells0 m5),
    forall (SYS5 : TrampSysStmtS.sys_cells m5 (zt_sys (@d_t bptr zt zobj d5))),
    forall (SB5 : sbufs_cellsS m5),
    forall (MEMI5 : mem_inv psegsS m5),
    forall (ST5 : stk psegsS m5 (ac_lo F) (ac_sp F)),
    forall (AUX5 : @rauxv_ok rc m5 (ac_ab F)),
    forall (GZ5 : forall (i : N) (g : GzStateS.gzst) (_ : N.lt i 16) (_ : @eq (option zobj) (@h_p zobj (@nthN (handle zobj) i (@d_h bptr zt zobj d5) (@h_empty zobj))) (@Some zobj (ZO_gz g))), GzBoundS.gz_runU (@d_steps bptr zt zobj d5) g),
    forall (WHL5 : @eq nat (@Datatypes.length (handle zobj) (@d_h bptr zt zobj d5)) 16%nat),
    forall (WH5 : @Forall (handle zobj) (fun e : handle zobj => and (and (Z.le 0 (@h_kind zobj e)) (Z.le (@h_kind zobj e) 64)) (and (Z.le 0 (@h_n zobj e)) (Z.lt (@h_n zobj e) (Z.pow 2 64)))) (@d_h bptr zt zobj d5)),
    forall (DH5 : @eq (list (handle zobj)) (@d_h bptr zt zobj d5) (@d_h bptr zt zobj d)),
    forall (KE : forall (e : handle zobj) (_ : @In (handle zobj) e (@d_h bptr zt zobj d5)), and (iff (@eq Z (@h_kind zobj e) K_DEF) (@ex zstrm (fun z : zstrm => @ex deflate_state (fun ds : deflate_state => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_def z ds)))))) (and (iff (@eq Z (@h_kind zobj e) K_INF) (@ex zstrm (fun z : zstrm => @ex inflate_state (fun st : inflate_state => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_inf z st)))))) (and (forall _ : @eq Z (@h_kind zobj e) 0, @eq (option zobj) (@h_p zobj e) (@None zobj)) (and (@ex Z (fun pv : Z => and (hp (@h_p zobj e) pv) (and (Z.le 0 pv) (Z.lt pv (Z.pow 2 64))))) (and (iff (@eq Z (@h_kind zobj e) K_RAW) (@ex (list Z) (fun bs : list Z => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_raw bs))))) (and (iff (@eq Z (@h_kind zobj e) K_ZBUF) (@ex (list Z) (fun bs : list Z => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_zbuf bs))))) (and (iff (@eq Z (@h_kind zobj e) K_GZ) (@ex GzStateS.gzst (fun g : GzStateS.gzst => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_gz g))))) (iff (@eq Z (@h_kind zobj e) K_FD) (@ex Z (fun fd : Z => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_fd fd)))))))))))),
    forall (KG : forall (i : N) (g : GzStateS.gzst) (_ : N.lt i 16) (_ : @eq (option zobj) (@h_p zobj (@nthN (handle zobj) i (@d_h bptr zt zobj d5) (@h_empty zobj))) (@Some zobj (ZO_gz g))), GzStateP.gz_handle_inv psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC m5 (LibBlkMap.bmap (@d_blocks bptr zt zobj d5) LBL5) (@nthN Z i (pws c5) 0) g),
    forall (EN : @eq (handle zobj) (@nthN (handle zobj) slot (@d_h bptr zt zobj d5) (@h_empty zobj)) e),
    forall (EIN : @In (handle zobj) e (@d_h bptr zt zobj d5)),
    forall (KGZ : iff (@eq Z (@h_kind zobj e) K_GZ) (@ex GzStateS.gzst (fun g : GzStateS.gzst => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_gz g))))),
    forall (g : GzStateS.gzst),
    forall (HPG : @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_gz g))),
    forall (HREP : GzStateP.gzrep psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m5 (LibBlkMap.bmap (@d_blocks bptr zt zobj d5) LBL5) pv g),
    forall (HHI : forall _ : @eq Z (GzStateS.gz_mode g) GzStateS.GZ_READ, GzRepsC.gz_rhinvC m5 (LibBlkMap.bmap (@d_blocks bptr zt zobj d5) LBL5) pv g),
    forall (HIH : forall _ : @eq Z (GzStateS.gz_mode g) GzStateS.GZ_WRITE, and (@eq Z (GzStateS.gz_have g) 0) (GzRepsC.gz_whinvC m5 (LibBlkMap.bmap (@d_blocks bptr zt zobj d5) LBL5) pv g)),
    forall (W1 : and (Z.le 0 (@h_kind zobj e)) (Z.le (@h_kind zobj e) 64)),
    forall (W2 : and (Z.le 0 (@h_n zobj e)) (Z.lt (@h_n zobj e) (Z.pow 2 64))),
    forall (whz : Z := Z.modulo (P_aflag.u8_val c2 P) 4),
    forall (c6 : Z := Z.modulo (P_aflag.u8_val c3 P) 6),
    forall (WHR : and (Z.le 0 whz) (Z.lt whz 4)),
    forall (C6R : and (Z.le 0 c6) (Z.lt c6 6)),
    forall (off : Z := ArmsGz4951S.gz_seek_off (@h_n zobj e) whz (Z.to_N c6) mag (GzqS.gztell_m g)),
    forall (QQ : forall _ : machine_state, Prop := fun ms' : machine_state => @implM PState psegsS (prod Z (dstate bptr zt zobj)) (@bindD PState bptr zt zobj (prod Z GzStateS.gzst) Z (@ZHooksS.zliftS PState bptr raw_malloc raw_free (prod Z GzStateS.gzst) ZHooksD.G0 (fun hk : ZHooksS.gzhooks ZHooksS.zgS => @GzSeekM.gzseek_m ZHooksS.zgS hk g off whz)) (fun '(@pair _ _ r g') => @bindD PState bptr zt zobj unit Z (@ZArmsGen.hstore PState bptr slot K_GZ (ZO_gz g') (@h_n zobj e)) (fun _ : unit => @bindD PState bptr zt zobj unit Z (@znote PState bptr ps_so set_so_ps (@app Z (s "gz_seek whence=") (@app Z (sdecZ whz) (@app Z (s " off=") (@app Z (sdecZ off) (@app Z (s " rc=") (@app Z (sdecZ r) (@app Z (s " err=") (@app Z (sdecZ (GzqS.gz_errnum g')) (@cons Z 10 (@nil Z))))))))))) (fun _ : unit => @ret PState bptr zt zobj Z (if Z.ltb r 0 then DSL_LIBERR else DSL_OK)))) d5) st (@arm_postS rc librep hp F 50 d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms'),
    forall (x1' : bv 64),
    forall (x10' : bv 64),
    forall (x11' : bv 64),
    forall (x12' : bv 64),
    forall (x13' : bv 64),
    forall (x14' : bv 64),
    forall (x15' : bv 64),
    forall (x16' : bv 64),
    forall (CUR0 : and (and (Z.le 0 (@d_op_off bptr zt zobj d)) (Z.le (@d_op_off bptr zt zobj d) (@d_pc bptr zt zobj d))) (and (Z.le (@d_pc bptr zt zobj d) (@d_fe bptr zt zobj d)) (Z.le (@d_fe bptr zt zobj d) (@zlength Z (@d_prog bptr zt zobj d))))),
    forall (DI5 : dinv d5),
    forall (EXK5 : ExitKitP.exit_kitP m5),
    forall (LOC5X : GzLocaleP.LOCALE_OK psegsS m5 (Z_to_bv 64 RATP)),
    forall (AN5 : @eq Z (@d_alloc_n bptr zt zobj d5) (@d_alloc_n bptr zt zobj d)),
    forall (RMT : Z.lt (Z.add (@d_alloc_n bptr zt zobj d5) GzSeekPS.GZSEEK_TICKS) (Z.pow 2 31)),
    forall (PRE0 : forall (_ : Z.le 0 8240) (_ : Z.le (Z.add (ac_lo F) 8240) (Z.sub (ac_sp F) 336)) (_ : Z.le (Z.sub (ac_sp F) 336) (GzArmCallP.gzarm_sp F)) (_ : @eq Z (Z.modulo (Z.sub (ac_sp F) 336) 16) 0) (_ : and (Z.le 0 GzSeekPS.GZSEEK_TICKS) (Z.le GzSeekPS.GZSEEK_TICKS ARM_TICKS_MAX)) (_ : @eq Z (Z.modulo (@bv_unsigned 64 (Z_to_bv 64 S50_RET_SEEK)) 2) 0) (_ : frm0 fc) (_ : GzLocaleP.LOCALE_OK psegsS m5 (Z_to_bv 64 RATP)), @GzCallP.gz_call_pre rc psegsS (addr! AddrPS.d_fabsent) (@RHEAP rc) LibBlkMap.lbl_rel (@SchedRepS.sched_repS zt zobj) (@rauxv_ok rc) RATP prelro_cells0 8240 GzSeekPS.GZSEEK_TICKS m5 st d5 (@app block (ac_lb F) LA5) LBL5 (Z_to_bv 64 S50_RET_SEEK) (Z_to_bv 64 (Z.sub (ac_sp F) 336)) (Z_to_bv 64 RATP) fc (ac_lo F) (ac_ab F)),
    forall (BP5 : @Permutation N (@map (prod N (prod bptr Z)) N (@fst N (prod bptr Z)) (@d_blocks bptr zt zobj d5)) (Spec.DslSpec.LibInvD.slots_blks (@d_h bptr zt zobj d5))),
    forall (LBR5 : LibBlkMap.lbl_rel (@d_blocks bptr zt zobj d5) LBL5),
    forall (ND5 : @List.NoDup N (@map (prod N (prod bptr Z)) N (@fst N (prod bptr Z)) (@d_blocks bptr zt zobj d5))),
    forall (NB5 : @List.NoDup bptr (@map block bptr blk_id LBL5)),
    forall (GIH : GzStateP.gz_in_heap (LibBlkMap.bmap (@d_blocks bptr zt zobj d5) LBL5) g LBL5),
    forall (OFFR : and (Z.le (Z.opp (Z.pow 2 63)) off) (Z.lt off (Z.pow 2 63))),
    forall (WA5 : and (Z.le 0 (@d_alloc_n bptr zt zobj d5)) (Z.lt (@d_alloc_n bptr zt zobj d5) (Z.pow 2 31))),
    forall (RUN : @GzRunNoWf.gz_runL_nowf (prod Z GzStateS.gzst) 0 0 ZHooksD.G0 (fun hk : ZHooksS.gzhooks ZHooksS.zgS => @GzSeekM.gzseek_m ZHooksS.zgS hk g off whz) (GzStateS.gz_blks g) GzSeekRun.gzseek_rel),
    forall (gs1 : ZHooksS.zgS),
    forall (es1 : list ZHooksD.zev),
    forall (r : Z),
    forall (g1 : GzStateS.gzst),
    forall (RR1 : @eq (Prog.M (prod (prod Z GzStateS.gzst) ZHooksS.zgS)) (@GzSeekM.gzseek_m ZHooksS.zgS (ZHooksS.hooksS ZHooksD.G0) g off whz (@ZHooksS.gs0 bptr d5)) (@Prog.MRet (prod (prod Z GzStateS.gzst) ZHooksS.zgS) (@pair (prod Z GzStateS.gzst) ZHooksS.zgS (@pair Z GzStateS.gzst r g1) gs1))),
    forall (LG1 : @eq (list ZHooksD.zev) (ZHooksS.gs_log gs1) (@app ZHooksD.zev (@rev ZHooksD.zev es1) (ZHooksS.gs_log (@ZHooksS.gs0 bptr d5)))),
    forall (SC1 : @eq Z (ZHooksS.gs_sched32 gs1) (ZHooksS.gs_sched32 (@ZHooksS.gs0 bptr d5))),
    forall (CF1 : @eq (list Z) (ZHooksS.gs_cfg gs1) (ZHooksS.gs_cfg (@ZHooksS.gs0 bptr d5))),
    forall (EV1 : GzRunS.gz_events_ok (ZHooksS.gs_tick (@ZHooksS.gs0 bptr d5)) (GzStateS.gz_blks g) (@nil N) es1),
    forall (TK1 : @eq Z (ZHooksS.gs_tick gs1) (GzRunFacts.gz_tick_end (ZHooksS.gs_tick (@ZHooksS.gs0 bptr d5)) es1)),
    forall (NT1 : Z.le (Z.of_nat (GzRunS.gz_ntick es1)) 0),
    forall (RQ1 : @Forall ZHooksD.zev OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.req_okT es1),
    forall (PK1 : Z.le (GzRunS.gz_peak 0 es1) 0),
    forall (REL1 : GzSeekRun.gzseek_rel (@pair Z GzStateS.gzst r g1) (GzRunS.gz_kept (GzStateS.gz_blks g) es1)),
    forall (d6 : dstate bptr zt zobj),
    forall (st6 : PState),
    forall (u0 : bv 64),
    forall (u1 : bv 64),
    forall (u2 : bv 64),
    forall (u3 : bv 64),
    forall (u4 : bv 64),
    forall (u5 : bv 64),
    forall (u6 : bv 64),
    forall (u7 : bv 64),
    forall (u8 : bv 64),
    forall (u9 : bv 64),
    forall (u10 : bv 64),
    forall (u11 : bv 64),
    forall (u12 : bv 64),
    forall (u13 : bv 64),
    forall (F6 : bvmap 5 (bv 64)),
    forall (fc6 : bv 32),
    forall (m6 : forall _ : bv 64, option (bv 8)),
    forall (LBL6 : list block),
    forall (GPOST : GzCallP.gz_call_post psegsS (addr! AddrPS.d_fabsent) (@RHEAP rc) PSpPres.rpres LibBlkMap.lbl_rel (@SchedRepS.sched_repS zt zobj) SchedRepS.sched_fpS (@rauxv_ok rc) (Z_to_bv 64 (Z.sub (ac_sp F) 336)) (Z_to_bv 64 RATP) (@app block (ac_lb F) LA5) LBL5 (GzStateP.gzfp (LibBlkMap.bmap (@d_blocks bptr zt zobj d5) LBL5) pv g) (ac_lo F) m5 st6 d6 m6 LBL6 fc6 (ac_ab F)),
    forall (GREP6 : GzStateP.gzrep psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m6 (LibBlkMap.bmap (@d_blocks bptr zt zobj d6) LBL6) pv g1),
    forall (GIH6 : GzStateP.gz_in_heap (LibBlkMap.bmap (@d_blocks bptr zt zobj d6) LBL6) g1 LBL6),
    forall (RD6 : forall _ : @eq Z (GzStateS.gz_mode g1) GzStateS.GZ_READ, GzReadM.gz_rhinv g1),
    forall (WR6 : forall _ : @eq Z (GzStateS.gz_mode g1) GzStateS.GZ_WRITE, and (@eq Z (GzStateS.gz_have g1) 0) (GzCallP.gz_whinv psegsS m6 (LibBlkMap.bmap (@d_blocks bptr zt zobj d6) LBL6) pv g1)),
    forall (FPK6 : forall (k : bv 5) (_ : not (@eq Z (@bv_unsigned 5 k) 10)), @eq (bv 64) (reg_get F6 k) (reg_get FR k)),
    forall (LK6 : GzCallP.gz_lkeep LibBlkMap.bmap d5 d6 LBL5 LBL6),
    forall (ZX : ZliftSExitP.zexit_shape d5 d6),
    forall (TK : @eq Z (@d_alloc_n bptr zt zobj d6) (ZHooksS.gs_tick gs1)),
    forall (SOx : @eq stdout_st (ps_so st6) (ps_so st)),
    forall (RF : ZliftSRefileP.gz_refile_facts d5 d6 slot g g1 0),
    forall (RR : and (Z.le (Z.opp (Z.pow 2 63)) r) (Z.lt r (Z.pow 2 63))),
    forall (GM1 : @eq Z (GzStateS.gz_mode g1) (GzStateS.gz_mode g)),
    forall (XT1 : forall _ : xtra50 g, xtra50 g1),
    forall (TKR : and (Z.le 0 (@d_alloc_n bptr zt zobj d6)) (Z.lt (@d_alloc_n bptr zt zobj d6) (Z.pow 2 31))),
    forall (TKE : @eq Z (@d_alloc_n bptr zt zobj d6) (@d_alloc_n bptr zt zobj d5)),
    forall (XIN : forall (a : Z) (_ : GzStateP.gzfp (LibBlkMap.bmap (@d_blocks bptr zt zobj d5) LBL5) pv g a), in_block LBL5 a),
    forall (NL6 : @MemInvScNL rc hp F d6 st6 m6 c5 LA5 LBL6 (Z_to_bv 64 (zt_errno (@d_t bptr zt zobj d6)))),
    forall (PRA6 : presS F (winArmS F) m5 m6),
    forall (MAG6 : DrvAgree.magree psegsS (fun a : Z => Z.le (Z.sub (ac_sp F) 336) a) m5 m6),
    forall (FC6 : frm0 fc6),
    forall (ND6 : @List.NoDup N (@map (prod N (prod bptr Z)) N (@fst N (prod bptr Z)) (@d_blocks bptr zt zobj d6))),
    forall (IDS6 : ids_ok (@d_blocks bptr zt zobj d6) (@d_alloc_n bptr zt zobj d6)),
    forall (ER6 : GzRdErrno.erange (zt_errno (@d_t bptr zt zobj d6))),
    @implM PState psegsS (prod Z (dstate bptr zt zobj)) (@bindD PState bptr zt zobj unit Z (@ZArmsGen.hstore PState bptr slot K_GZ (ZO_gz g1) (@h_n zobj e)) (fun _ : unit => @bindD PState bptr zt zobj unit Z (@znote PState bptr ps_so set_so_ps (@app Z (s "gz_seek whence=") (@app Z (sdecZ whz) (@app Z (s " off=") (@app Z (sdecZ off) (@app Z (s " rc=") (@app Z (sdecZ r) (@app Z (s " err=") (@app Z (sdecZ (GzqS.gz_errnum g1)) (@cons Z 10 (@nil Z))))))))))) (fun _ : unit => @ret PState bptr zt zobj Z (if Z.ltb r 0 then DSL_LIBERR else DSL_OK))) d6) st6 (@arm_postS rc librep hp F 50 d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) (MS (mkR (Z_to_bv 64 S50_RET_SEEK) (Z_to_bv 64 (Z.sub (ac_sp F) 336)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) u0 u1 u2 (Z_to_bv 64 (Z.add (ac_sp F) S_V_OFF)) (Z_to_bv 64 pv) (Z_to_bv 64 r) u3 u4 u5 u6 u7 u8 u9 (Z_to_bv 64 whz) (Z_to_bv 64 off) (Z_to_bv 64 c6) s5 s6 s7 s8 s9 s10 s11 u10 u11 u12 u13) F6 (ret_pc (Z_to_bv 64 S50_RET_SEEK)) fc6 (@None (bv 64)) m6 (seg_rom psegsS)).
  Proof.
    intros F d st ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m AOK c MC DI ROOM NB0 LSV SV LOC FRM FSZ GR EXK A16 ALO ARS ATR AB47 INB PKC AL RM1 RM2 RM3 ND SPD16 PC0 LA LBL NL LR V REL WF CH SCR HP CB AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR SYS SB MEMI ST AUX GZ l0 j4 l1 j8 l2 u L0 U0 L2 m1 U1 MU1 WM1 MI1 ST1 V1 MC1 slot e y13 y14 y15 y16 m2 d2 c2 MC2 pv A0R SL EE HK HPN HPA P0 U2 MU2 WM2 PR2 PCB DH2 OB2 PC2 MF2 LA2 LBL2 NL2 LR2 V2 REL2 WF2 CH2 SCR2 HP2 CB2 AEF2 SO2 P PAY2 CFG2 IB12 IB22 IB32 ERR2 UP2 UR2 SYS2 SB2 MEMI2 ST2 AUX2 GZ2 E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 E15 E16 E17 E18 E19 E20 E21 E22 E23 E24 E25 E26 HSR2 E27 E28 WP2 WPL2 WCUR2 WHL2 WFC2 U8P2 PAYP2 PAYT2 m3 z12 pc3 c3 V3 MI3 MU3 WM3 PB3 WFc2 ALc2 VPc2 VBc2 PLc2 PCFE2 FEPL2 PPc2 SEPc2 PCM3 PCB3 d3 STV3 MC3 MF3 E3' E5' DP3 WP3 U8P3 P3 m4 z11 z12' pc4 c4 V4 MI4 MU4 WM4 PB4 WFc3 ALc3 VPc3 VBc3 PLc3 PCFE3 FEPL3 PPc3 SEPc3 PCM4 WFd3 REL3 PCB4 d4 STV4 MC4 MF4 WFd4 REL4 DP4 U8P4 mag UA16 c5 d5 UR16 UW16 UK16 y11 y12' y13' y14' m5 MU5 WM5 MI5 V5 PB5 WFc4 ALc4 VPc4 VBc4 PLc4 PCFE4 FEPL4 PPc4 SEPc4 MAGR PC5R PS5 KP KC KFE KH KT KA KB KS KN KOB KOW KDG KTE STV5 MC5 PC4' MF5 MF05 TR25 TR05 SV5 L05 L25 PRV PR012 PR05 U5 LA5 LBL5 NL5 LR5 V5' REL5 WF5 CH5 SCR5 HP5 CB5 AEF5 SO5 PAY5 CFG5 IB15 IB25 IB35 ERR5 UP5 UR5 SYS5 SB5 MEMI5 ST5 AUX5 GZ5 WHL5 WH5 DH5 KE KG EN EIN KGZ g HPG HREP HHI HIH W1 W2 whz c6 WHR C6R off QQ x1' x10' x11' x12' x13' x14' x15' x16' CUR0 DI5 EXK5 LOC5X AN5 RMT PRE0 BP5 LBR5 ND5 NB5 GIH OFFR WA5 RUN gs1 es1 r g1 RR1 LG1 SC1 CF1 EV1 TK1 NT1 RQ1 PK1 REL1 d6 st6 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 F6 fc6 m6 LBL6 GPOST GREP6 GIH6 RD6 WR6 FPK6 LK6 ZX TK SOx RF RR GM1 XT1 TKR TKE XIN NL6 PRA6 MAG6 FC6 ND6 IDS6 ER6.
       
      unfold ZArmsGen.hstore.
      apply PA_fr_lib.implMD_modify_bind. cbv beta.
      set (HE7 := {| h_kind := K_GZ; h_p := Some (ZO_gz g1); h_n := h_n e |} : handle DslZlibS.zobj).
      set (d7 := sd_h d6 (set_nthN slot (d_h d6) HE7)).
      pose proof RF as (Fr & nb & INC & DB & DH6 & PERM6 & ND6' & NBF).
      pose proof GPOST as (DP6 & XP6 & NDB6 & IDB6).
      pose proof DP6 as (MI6 & STK6 & RAUX6 & RH6 & LBR6 & RP6 & SYS6 & ERR6 & SCH6 & KL6).
      assert (NB6 : List.NoDup (map blk_id LBL6)).
      { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ RH6) as NDA. rewrite !map_app in NDA.
        exact (NoDup_app_remove_l _ _ NDA). }
      destruct (ZliftSRefileP.refile_lbl d5 d6 Fr nb LBL5 LBL6 DB LBR5 LBR6 ND5 NDB6 NB6 LK6) as (NLr & ELBL & LRNL).
      assert (SELF5 : GzStateP.blk_is (LibBlkMap.bmap (d_blocks d5) LBL5) (GzStateS.gz_self g) pv 248).
      { destruct HREP as (pa & ma' & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                          SBx & _). exact SBx. }
      destruct (@GzRefileMachS.refile_mach rc hp F d5 d6 st st6 m5 m6 c5 LA5 LBL5 LBL6 (ac_sp F - 336) fc6 slot g g1 0
                  AOK ltac:(unfold GzArmCallP.gzarm_sp, S_DS_FRAME; lia) NL5 GPOST SL ltac:(rewrite EN; exact HPG) SELF5 BP5 ND5
                  LBR5 RF) as (M2 & M3).
       
      assert (HINV7 : GzStateP.gz_handle_inv psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC m6
                        (LibBlkMap.bmap (d_blocks d7) LBL6) pv g1).
      { change (d_blocks d7) with (d_blocks d6).
        split; [exact GREP6|]. split.
        - intros HR1. assert (HR0 : GzStateS.gz_mode g = GzStateS.GZ_READ) by (rewrite <- GM1; exact HR1).
          pose proof (HHI HR0) as HH0. unfold GzRepsC.gz_rhinvC in HH0 |- *.
          destruct HH0 as (H0 & WQ0 & UI0 & WB0 & CP0 & ZE0).
          destruct (XT1 (conj WQ0 (conj UI0 (conj WB0 CP0)))) as (WQ1 & UI1 & WB1 & CP1).
          pose proof (seek_xtra50z _ _ g off whz _ _ (r, g1) RR1 ZE0) as ZE1. cbn [snd] in ZE1.
          exact (conj (RD6 HR1) (conj WQ1 (conj UI1 (conj WB1 (conj CP1 ZE1))))).
        - intros HW1. exact (WR6 HW1). }
      pose proof (f_equal d_t ZX) as DT6. pose proof (f_equal d_arena ZX) as DA6. pose proof (f_equal d_h ZX) as DHX.
      cbn in DT6, DA6, DHX.
       
      assert (ZT7 : ZtInvU.ztinv d7).
      { pose proof (LR_ZTINV _ _ _ _ _ LR5) as Z5.
        pose proof (ztinv_t50 d5 (zt_sys (d_t d6)) (zt_errno (d_t d6)) Z5 ER6) as Z5t.
        apply (HStoreKitS.ztinv_refile37 _ d7 slot HE7 Z5t).
        - unfold d7. cbn [d_t sd_h sd_t]. exact DT6.
        - unfold d7. cbn [d_h sd_h sd_t]. rewrite DHX. reflexivity.
        - intros z ds H. discriminate H.
        - intros z st0 H. discriminate H.
        - intros g0 Hp. unfold HE7 in Hp |- *. cbn [h_p h_n] in Hp |- *. injection Hp as Eg0. subst g0.
          rewrite GM1.
          pose proof Z5 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZSM & _).
          destruct (ZSM e g EIN HPG) as [[M N]|[M N]]; [left | right]; (split; [exact M | exact N]). }
       
      assert (LR7 : librep m6 d7 (pws c5) LA5 LBL6).
      { refine (LR_REFILE_GZ m5 m6 d5 d7 (pws c5) LA5 LBL5 LBL6 slot g g1 (zt_sys (d_t d6)) (zt_errno (d_t d6)) Fr nb NLr
                  LR5 SL _ _ _ _ INC DB ELBL LRNL ND5 NDB6 _ ZT7 HINV7 M2 M3).
        - rewrite EN. exact HPG.
        - unfold d7. cbn [d_h sd_h]. rewrite DHX, EN. reflexivity.
        - unfold d7. cbn [d_t sd_h]. exact DT6.
        - unfold d7. cbn [d_arena sd_h]. exact DA6.
        - unfold d7. cbn [d_h d_blocks sd_h]. rewrite DHX.
          unfold ZliftSRefileP.gz_refile_h in PERM6. rewrite EN in PERM6. exact PERM6. }
       
      pose proof GR as (STV0 & GRM).
      assert (BG : GzBoundS.gz_runU (d_steps d - 1) g) by (apply (GRM slot g SL); rewrite <- EE; exact HPG).
      assert (STP : 0 <= d_steps d - 1 <= GzBoundS.GZ_STEPS_MAX).
      { pose proof (di_wf _ DI) as WFd. pose proof (vw_steps _ WFd) as WS1. pose proof (vw_budget _ WFd) as WS2.
        pose proof (vw_step_max _ WFd) as WS3. unfold GzBoundS.GZ_STEPS_MAX. clear - STV0 WS1 WS2 WS3. lia. }
      pose proof (GzBoundS_proof.gz_runU_bnd _ g STP BG) as BND.
      pose proof (GzqRepCellsP.gzrep_bounds psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m5 _ pv g HREP) as (_ & _ & GRG).
      pose proof GRG as (HVR & _). unfold GzStateS.gz_u32 in HVR.
      assert (GENT : GzGrowS.gz_entry g).
      { split.
        - apply (GzCloseHinvP.GZ_HINV_CLOSEOK_C m5 (LibBlkMap.bmap (d_blocks d5) LBL5) pv g (conj HREP (conj HHI HIH))).
          pose proof (proj1 GIH) as NDg. first [exact NDg | exact (proj1 (NoDup_ListNoDup _) NDg)].
        - intros HR0. pose proof (HHI HR0) as HH0. unfold GzRepsC.gz_rhinvC in HH0.
          destruct HH0 as (_ & WQ0 & UI0 & WB0 & _). exact (conj WQ0 (conj UI0 WB0)). }
      assert (WH0 : GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzStateS.gz_have g = 0) by (intros HW; exact (proj1 (HIH HW))).
      pose proof (GzGrowS_proof.gzseek64_grow g off whz (ZHooksS.gs0 d5) (r, g1) gs1 GENT BND WH0 OFFR RR1) as GROW.
      assert (OFFC : Z.abs off <= 16 * mag \/ GzSeekM.gzseek64_plan g off whz = GzSeekM.SkRefuse)
        by exact (offc50 g (h_n e) whz c6 mag C6R ltac:(clear - MAGR; lia) BND ltac:(clear - HVR; lia)).
      pose proof (GzGrowArmsS_proof.gz_seek_arm_cap g off whz mag MAGR OFFC) as CAP.
      destruct (GROW (proj1 BG)) as (LOW1 & SUM1).
      assert (BG1 : GzBoundS.gz_runU (d_steps d) g1).
      { split; [exact LOW1|]. destruct BG as (_ & SB0). change GzBoundS.GZ_STEP with 2097152 in *.
        cbn [snd] in SUM1. lia. }
      assert (SS5 : d_steps d5 = d_steps d).
      { pose proof PS5 as (pp & rr & EPS & _). rewrite EPS. unfold d4, d3, d2. destruct d; reflexivity. }
      assert (SS6 : d_steps d6 = d_steps d) by (rewrite <- SS5; exact (f_equal d_steps ZX)).
       
      pose proof NL6 as (V6 & REL6 & WF6 & _).
      pose proof WF6 as WF60. destruct WF60 as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ WHL6 WH6 _ _ _ _].
      assert (EIN6 : In e (d_h d6)) by (rewrite DHX; exact EIN).
      assert (HSR6 : hs_rel hp (d_h d6) (mv_h c5)).
      { pose proof REL6 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                            & _ & _ & H & _). exact H. }
      set (HS7 := set_nthN slot (d_h d6) HE7).
      assert (HSR7 : hs_rel hp HS7 (mv_h c5)).
      { unfold HS7. rewrite set_nthN_set_nth. apply (HStoreKitS.hs_rel_set_nth37 hp _ _ _ HE7 h_empty HSR6).
        intros [[k p] n] HR. rewrite <- nthN_nth, DHX, EN in HR. unfold HE7. cbn in HR |- *.
        destruct HR as (Hk & Hhp & Hp & Hn). rewrite HPG in Hhp. pose proof (LR_HP_NZ _ _ Hhp) as PNZ7.
        split; [rewrite Hk; exact HK|]. split; [apply LR_HP_SOME; clear - PNZ7 Hp; lia|]. split; [exact Hp | exact Hn]. }
      assert (WF7 : vm_wf (sd_h d6 HS7)).
      { apply HStoreKitS.vm_wf_sd_h37; [exact WF6 | unfold HS7; rewrite length_set_nthN; exact WHL6 |].
        unfold HS7. rewrite set_nthN_set_nth. apply LibInvD.Forall_set_nth; [exact WH6 |].
        pose proof (proj1 (Forall_forall _ _) WH6 e EIN6) as (Wa & Wb). cbv beta in Wa, Wb |- *. unfold HE7.
        cbn [h_kind h_n]. rewrite <- HK. split; [exact Wa | exact Wb]. }
       
      pose proof NL6 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & G6 & _).
      assert (GZ7 : forall i g0, (i < 16)%N -> h_p (nthN i (d_h (sd_h d6 HS7)) h_empty) = Some (ZO_gz g0) ->
                      GzBoundS.gz_runU (d_steps (sd_h d6 HS7)) g0).
      { intros i g0 Hi Hg. change (d_h (sd_h d6 HS7)) with HS7 in Hg. change (d_steps (sd_h d6 HS7)) with (d_steps d6).
        unfold HS7 in Hg.
        destruct (BudKeepD.nthN_set_nthN_cases (d_h d6) slot i HE7 h_empty) as [E|E]; rewrite E in Hg.
        - unfold HE7 in Hg. cbn [h_p] in Hg. assert (Eg : g0 = g1) by congruence. subst g0.
          rewrite SS6. exact BG1.
        - exact (G6 i g0 Hi Hg). }
      pose proof (HStoreKitS.minvnl_hstore37 hp F d6 HS7 st6 m6 m6 c5 LA5 LBL6 _ [] AOK NL6 (munch_refl [] m6)
                    (wmono_refl psegsS m6) MI6 (Forall_nil _) (HStoreKitS.vm_rel_sd_h37 _ _ _ _ _ _ REL6 HSR7) WF7 GZ7) as NL7.
      change (sd_h d6 HS7) with d7 in NL7.
      assert (MC7 : MemInvSc librep hp F d7 st6 m6 c5)
        by (apply MemInvSc_NL; exists LA5, LBL6; split; [exact NL7 | exact LR7]).
       
      rewrite (ret_pc_even S50_RET_SEEK) by (unfold S50_RET_SEEK; vm_compute; first [reflexivity | split; [discriminate | reflexivity]]).
       
      assert (AG6 : forall A cs, rw_cells psegsS m5 A cs -> ac_sp F - 336 <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F ->
                      rw_cells psegsS m6 A cs).
      { intros A cs RC HA HB. apply (GzRepsCFrame.rw_cells_agree_pw m5 m6 _ _ RC). intros a Ha. apply MAG6; first [ (clear - HA HB Ha; lia) | lia ]. }
      pose proof (AG6 _ _ L05 ltac:(lia) ltac:(cbn; lia)) as L06. pose proof (AG6 _ _ U5 ltac:(lia) ltac:(cbn; lia)) as U6.
      pose proof (AG6 _ _ L25 ltac:(lia) ltac:(cbn; lia)) as L26.
      pose proof (AG6 _ _ SV5 ltac:(unfold S_DS_SAVES_OFF; lia) ltac:(rewrite cells_size_map_C8G, LSV; unfold S_DS_SAVES_OFF; lia))
        as SV6.
      pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) L06) as [LA06 LB06]. cbn [cells_size csize Nat.add] in LB06.
      pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) LB06) as [J46 LC06]. cbn [cells_size csize Nat.add] in LC06.
      replace (ac_sp F - 336 + Z.of_nat 64) with (ac_sp F - 336 + 64) in J46 by lia.
      replace (ac_sp F - 336 + Z.of_nat 64 + Z.of_nat 4) with (ac_sp F - 336 + 68) in LC06 by lia.
      destruct (GzqLocalsP.rw_cells_CB4_C4 psegsS m6 (ac_sp F - 336 + 64) j4 J46) as (w4 & EC6).
      apply PA_fr_lib.implM_prefix'.
      eapply (s50_err _ (ac_sp F - 336) w4 m6 F6 fc6); [exact EC6| exact MI6|].
      intros m7 CQ7 MU7 WM7 MI7.
       
      assert (PVR : pv + 248 <= ATOP /\ (pv + 248 <= AddrPS.img_lo \/ AddrPS.img_hi <= pv)).
      { destruct HREP as (pa & ma' & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                          (k & Hk & HA & Hn) & _).
        pose proof (LibBlkMap.bmap_In _ _ _ _ Hk) as KIN.
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP5
                      ltac:(apply in_or_app; right; apply in_or_app; right; exact KIN)) as (_ & _ & _ & R4 & R5).
        clear - HA Hn R4 R5. lia. }
      assert (TRH7 : forall A cs, rw_cells psegsS m6 A cs -> A + Z.of_nat (cells_size cs) <= ATOP -> rw_cells psegsS m7 A cs).
      { intros A cs RC HA1. eapply (rw_cells_transport psegsS); [exact RC| exact MU7| exact WM7|].
        cbn [disjoint_from]. split; [lia| exact I]. }
      assert (GMODE : GzStateS.gz_mode g = GzStateS.GZ_READ \/ GzStateS.gz_mode g = GzStateS.GZ_WRITE).
      { destruct HREP as (pa & ma' & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                          _ & _ & _ & _ & _ & _ & _ & _ & _ & GMx & _). exact GMx. }
      assert (GV : GzqS.gz_valid g = true).
      { unfold GzqS.gz_valid. destruct GMODE as [Ex|Ex]; rewrite Ex; reflexivity. }
      assert (VALID1 : GzqLeaf.gz_mode_ok (GzStateS.gz_mode g1) = true) by (rewrite GM1; exact GV).
      pose proof (GzqRepCellsP.gzrep_bounds psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m6 _ pv g1 GREP6) as (_ & _ & GR6).
      destruct (GzqLocalsP.gzrep_gzerror_cells psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m6 _ pv g1 GREP6 P0) as (ma & GE).
      destruct GE as (GE1 & GE2 & GE3 & GE4 & GE5 & GE6 & GE7 & GE8).
      eapply (InspectPlain.error _ pv (ac_sp F - 336 + 64) (GzStateS.gz_mode g1) (GzStateS.gz_err g1) ma m7 F6 fc6).
      { exact MI7. }
      { right. split; [exact GE1|]. split; [exact GE2|]. split; [exact GE3|]. split; [exact GE4|]. split; [exact GE5|].
        split; [apply TRH7; [exact GE6| cbn [cells_size csize]; clear - PVR; lia]|].
        split; [apply TRH7; [exact GE7| cbn [cells_size csize]; clear - PVR; lia]|].
        apply TRH7; [exact GE8| cbn [cells_size csize]; clear - PVR; lia]. }
      { right. split; [lia|]. split; [lia|]. split; [exists (Z_to_bv 64 0); exact CQ7|]. right.
        clear - PVR AL ALO ARS. lia. }
      { intros y11'' y12'' y13'' NS. exfalso. unfold GzqLeaf.gzerror_stores in NS.
        rewrite VALID1, (proj2 (Z.eqb_neq pv 0)), (proj2 (Z.eqb_neq (ac_sp F - 336 + 64) 0)) in NS by lia. discriminate. }
      intros m8 y11'' y12'' y13'' STO CQ8 MU8 WM8 MI8.
      rewrite (ret_pc_even S50_RET_ERR) by (unfold S50_RET_ERR; vm_compute; first [reflexivity | split; [discriminate | reflexivity]]).
      exact (s50_noteH F d st ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m AOK c MC DI ROOM NB0 LSV SV LOC FRM FSZ GR EXK A16 ALO ARS ATR AB47 INB PKC AL RM1 RM2 RM3 ND SPD16 PC0 LA LBL NL LR V REL WF CH SCR HP CB AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR SYS SB MEMI ST AUX GZ L0 U0 L2 m1 U1 MU1 WM1 MI1 ST1 V1 MC1 slot e y13 y14 y15 y16 m2 MC2 A0R SL EE HK HPN HPA P0 U2 MU2 WM2 PR2 PCB DH2 OB2 PC2 MF2 LA2 LBL2 NL2 LR2 V2 REL2 WF2 CH2 SCR2 HP2 CB2 AEF2 SO2 PAY2 CFG2 IB12 IB22 IB32 ERR2 UP2 UR2 SYS2 SB2 MEMI2 ST2 AUX2 GZ2 E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 E15 E16 E17 E18 E19 E20 E21 E22 E23 E24 E25 E26 HSR2 E27 E28 WP2 WPL2 WCUR2 WHL2 WFC2 U8P2 PAYP2 PAYT2 m3 z12 V3 MI3 MU3 WM3 PB3 WFc2 ALc2 VPc2 VBc2 PLc2 PCFE2 FEPL2 PPc2 SEPc2 PCM3 PCB3 STV3 MC3 MF3 E3' E5' DP3 WP3 U8P3 P3 m4 z11 z12' V4 MI4 MU4 WM4 PB4 WFc3 ALc3 VPc3 VBc3 PLc3 PCFE3 FEPL3 PPc3 SEPc3 PCM4 WFd3 REL3 PCB4 STV4 MC4 MF4 WFd4 REL4 DP4 U8P4 UA16 UR16 UW16 UK16 y11 y12' y13' y14' m5 MU5 WM5 MI5 V5 PB5 WFc4 ALc4 VPc4 VBc4 PLc4 PCFE4 FEPL4 PPc4 SEPc4 MAGR PC5R PS5 KP KC KFE KH KT KA KB KS KN KOB KOW KDG KTE STV5 MC5 PC4' MF5 MF05 TR25 TR05 SV5 L05 L25 PRV PR012 PR05 U5 LA5 LBL5 NL5 LR5 V5' REL5 WF5 CH5 SCR5 HP5 CB5 AEF5 SO5 PAY5 CFG5 IB15 IB25 IB35 ERR5 UP5 UR5 SYS5 SB5 MEMI5 ST5 AUX5 GZ5 WHL5 WH5 DH5 KE KG EN EIN KGZ g HPG HREP HHI HIH W1 W2 WHR C6R x1' x10' x11' x12' x13' x14' x15' x16' CUR0 DI5 EXK5 LOC5X AN5 RMT PRE0 BP5 LBR5 ND5 NB5 GIH OFFR WA5 RUN gs1 es1 r g1 RR1 LG1 SC1 CF1 EV1 TK1 NT1 RQ1 PK1 REL1 d6 st6 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 F6 fc6 m6 LBL6 GPOST GREP6 GIH6 RD6 WR6 FPK6 LK6 ZX TK SOx RF RR GM1 XT1 TKR TKE XIN NL6 PRA6 MAG6 FC6 ND6 IDS6 Fr nb INC DB DH6 PERM6 ND6' NBF DP6 XP6 NDB6 IDB6 MI6 STK6 RAUX6 RH6 LBR6 RP6 SYS6 ERR6 SCH6 KL6 NB6 NLr ELBL LRNL SELF5 M2 M3 HINV7 DT6 DA6 DHX ZT7 LR7 STV0 GRM BG STP BND GRG HVR GENT WH0 GROW OFFC CAP LOW1 SUM1 BG1 SS5 SS6 V6 REL6 WF6 WHL6 WH6 EIN6 HSR6 HSR7 WF7 G6 GZ7 NL7 MC7 AG6 L06 U6 L26 SV6 LA06 LB06 J46 LC06 w4 EC6 m7 CQ7 MU7 WM7 MI7 PVR TRH7 GMODE GV VALID1 GR6 ma GE1 GE2 GE3 GE4 GE5 GE6 GE7 GE8 m8 y11'' y12'' y13'' STO CQ8 MU8 WM8 MI8).
  Qed.
   
  Lemma s50_seekH :
    forall (F : actxS),
    forall (d : dstate bptr zt zobj),
    forall (st : PState),
    forall (ra : bv 64),
    forall (t0 : bv 64),
    forall (t1 : bv 64),
    forall (t2 : bv 64),
    forall (a0 : bv 64),
    forall (a1 : bv 64),
    forall (a2 : bv 64),
    forall (a3 : bv 64),
    forall (a4 : bv 64),
    forall (a5 : bv 64),
    forall (a6 : bv 64),
    forall (a7 : bv 64),
    forall (s2 : bv 64),
    forall (s3 : bv 64),
    forall (s4 : bv 64),
    forall (s5 : bv 64),
    forall (s6 : bv 64),
    forall (s7 : bv 64),
    forall (s8 : bv 64),
    forall (s9 : bv 64),
    forall (s10 : bv 64),
    forall (s11 : bv 64),
    forall (t3 : bv 64),
    forall (t4 : bv 64),
    forall (t5 : bv 64),
    forall (t6 : bv 64),
    forall (sv : list (bv 64)),
    forall (loc : list (bv 8)),
    forall (FR : bvmap 5 (bv 64)),
    forall (fc : bv 32),
    forall (m : forall _ : bv 64, option (bv 8)),
    forall (AOK : @sactx_ok rc F),
    forall (c : vmc),
    forall (MC : @MemInvSc rc librep hp F d st m c),
    forall (DI : dinv d),
    forall (ROOM : arm_room d),
    forall (NB0 : @eq Z (@d_nbits bptr zt zobj d) 0),
    forall (LSV : @eq nat (@Datatypes.length (bv 64) sv) 13%nat),
    forall (SV : rw_cells psegsS m (Z.add (Z.sub (ac_sp F) 336) S_DS_SAVES_OFF) (@map (bv 64) cell C8 sv)),
    forall (LOC : rw_cells psegsS m (Z.sub (ac_sp F) 336) (@cons cell (Cells.CB 232 loc) (@nil cell))),
    forall (FRM : frm0 fc),
    forall (FSZ : forall _ : N.le 28 50, Z.le (SysState.sysm_file_size (zt_sys (@d_t bptr zt zobj d))) SysState.FILE_MAX),
    forall (GR : gz_roomS d),
    forall (EXK : ExitKitP.exit_kitP m),
    forall (A16 : @eq Z (Z.modulo (ac_sp F) 16) 0),
    forall (ALO : Z.le (@ATOP rc) (ac_lo F)),
    forall (ARS : Z.le (Z.add (ac_lo F) 65536) (Z.sub (ac_sp F) 336)),
    forall (ATR : Z.le (Z.add (ac_sp F) 1232) (ac_ab F)),
    forall (AB47 : Z.le (ac_ab F) (Z.pow 2 47)),
    forall (INB : @In block (ac_buf F) (ac_lb F)),
    forall (PKC : @eq Z (pk_cfg (ac_k F)) (ac_cfg F)),
    forall (AL : Z.le 140735332483072 (@ATOP rc)),
    forall (RM1 : Z.le (@d_pc bptr zt zobj d) (@d_fe bptr zt zobj d)),
    forall (RM2 : Z.lt (Z.add (@d_alloc_n bptr zt zobj d) 64) (Z.pow 2 31)),
    forall (RM3 : Z.lt (Z.add (@d_out_bytes bptr zt zobj d) (Z.mul 239 64)) (Z.pow 2 62)),
    forall (ND : Z.le S_VNOTE_DEPTH 65536),
    forall (SPD16 : @eq Z (Z.modulo (Z.sub (ac_sp F) 336) 16) 0),
    forall (PC0 : Z.le (@d_pc bptr zt zobj d) (@d_fe bptr zt zobj d)),
    forall (LA : list block),
    forall (LBL : list block),
    forall (NL : @MemInvScNL rc hp F d st m c LA LBL (Z_to_bv 64 (zt_errno (@d_t bptr zt zobj d)))),
    forall (LR : librep m d (pws c) LA LBL),
    forall (V : VAT psegsS m (Z.add (ac_sp F) S_V_OFF) c),
    forall (REL : @vm_rel zt zobj hp (ac_pay F) (ac_cfg F) d c),
    forall (WF : @vm_wf zt zobj d),
    forall (CH : arena_chain psegsS m (mv_arena c) (@d_arena bptr zt zobj d) LA),
    forall (SCR : scratch_ok m d LA),
    forall (HP : @RHEAP rc st (@app block (ac_lb F) (@app block LA LBL)) m),
    forall (CB : not (@eq Malloc.brkstate (Malloc.c_brk (Malloc.s_ctx (ps_m st))) Malloc.BrkUntried)),
    forall (AEF : @aef_cells zt zobj psegsS PAEF_BLOCK PAEF_EXT m d),
    forall (SO : stdout_file m (ps_so st)),
    forall (PAY : bytes_at psegsS m (ac_pay F) (to_bytes (@d_prog bptr zt zobj d))),
    forall (CFG : bytes_at psegsS m (ac_cfg F) (to_bytes (@d_cfg bptr zt zobj d))),
    forall (IB1 : Z.le (blk_addr (ac_buf F)) (ac_cfg F)),
    forall (IB2 : Z.le (Z.add (ac_cfg F) (@zlength Z (@d_cfg bptr zt zobj d))) (ac_pay F)),
    forall (IB3 : Z.le (Z.add (ac_pay F) (@zlength Z (@d_prog bptr zt zobj d))) (Z.add (blk_addr (ac_buf F)) (blk_size (ac_buf F)))),
    forall (ERR : rw_cells psegsS m RERRNO (@cons cell (C4 (Z_to_bv 64 (zt_errno (@d_t bptr zt zobj d)))) (@nil cell))),
    forall (UP : stdout_ptr_cells m),
    forall (UR : prelro_cells0 m),
    forall (SYS : TrampSysStmtS.sys_cells m (zt_sys (@d_t bptr zt zobj d))),
    forall (SB : sbufs_cellsS m),
    forall (MEMI : mem_inv psegsS m),
    forall (ST : stk psegsS m (ac_lo F) (ac_sp F)),
    forall (AUX : @rauxv_ok rc m (ac_ab F)),
    forall (GZ : forall (i : N) (g : GzStateS.gzst) (_ : N.lt i 16) (_ : @eq (option zobj) (@h_p zobj (@nthN (handle zobj) i (@d_h bptr zt zobj d) (@h_empty zobj))) (@Some zobj (ZO_gz g))), GzBoundS.gz_runU (@d_steps bptr zt zobj d) g),
    forall (l0 : list (bv 8) := @firstn (bv 8) 64 loc),
    forall (j4 : list (bv 8) := @firstn (bv 8) 4 (@skipn (bv 8) 64 loc)),
    forall (l1 : list (bv 8) := @firstn (bv 8) 44 (@skipn (bv 8) 4 (@skipn (bv 8) 64 loc))),
    forall (j8 : list (bv 8) := @firstn (bv 8) 8 (@skipn (bv 8) 44 (@skipn (bv 8) 4 (@skipn (bv 8) 64 loc)))),
    forall (l2 : list (bv 8) := @firstn (bv 8) 112 (@skipn (bv 8) 8 (@skipn (bv 8) 44 (@skipn (bv 8) 4 (@skipn (bv 8) 64 loc))))),
    forall (u : bv 64 := Z_to_bv 64 (zjunk (@firstn (bv 8) 8 j8))),
    forall (L0 : rw_cells psegsS m (Z.sub (ac_sp F) 336) (@cons cell (Cells.CB 64 l0) (@cons cell (Cells.CB 4 j4) (@cons cell (Cells.CB 44 l1) (@nil cell))))),
    forall (U0 : rw_cells psegsS m (Z.add (Z.sub (ac_sp F) 336) 112) (@cons cell (C8 u) (@nil cell))),
    forall (L2 : rw_cells psegsS m (Z.add (Z.sub (ac_sp F) 336) 120) (@cons cell (Cells.CB 112 l2) (@nil cell))),
    forall (m1 : forall _ : bv 64, option (bv 8)),
    forall (U1 : rw_cells psegsS m1 (Z.add (Z.sub (ac_sp F) 336) 112) (@cons cell (C8 (Z_to_bv 64 0)) (@nil cell))),
    forall (MU1 : munch (@cons (prod Z Z) (@pair Z Z (Z.add (Z.sub (ac_sp F) 336) 112) (Z.add (Z.sub (ac_sp F) 336) 120)) (@nil (prod Z Z))) m m1),
    forall (WM1 : wmono psegsS m m1),
    forall (MI1 : mem_inv psegsS m1),
    forall (ST1 : stk psegsS m1 (ac_lo F) (ac_sp F)),
    forall (V1 : VAT psegsS m1 (Z.add (ac_sp F) S_V_OFF) c),
    forall (MC1 : @MemInvSc rc librep hp F d st m1 c),
    forall (slot : N),
    forall (e : handle zobj),
    forall (y13 : bv 64),
    forall (y14 : bv 64),
    forall (y15 : bv 64),
    forall (y16 : bv 64),
    forall (m2 : forall _ : bv 64, option (bv 8)),
    forall (d2 : dstate bptr zt zobj := @sd_pc bptr zt zobj d (hget0_siteS.hget0_pcS d)),
    forall (c2 : vmc := set_pc c (hget0_siteS.hget0_pcS d)),
    forall (MC2 : @MemInvSc rc librep hp F d2 st m2 c2),
    forall (pv : Z := hget0_siteS.hget0_a0S c (@Some (prod N (handle zobj)) (@pair N (handle zobj) slot e))),
    forall (A0R : and (Z.le 0 pv) (Z.lt pv (Z.pow 2 64))),
    forall (SL : N.lt slot 16),
    forall (EE : @eq (handle zobj) e (@nthN (handle zobj) slot (@d_h bptr zt zobj d) (@h_empty zobj))),
    forall (HK : @eq Z (@h_kind zobj e) K_GZ),
    forall (HPN : not (@eq (option zobj) (@h_p zobj e) (@None zobj))),
    forall (HPA : hp (@h_p zobj e) pv),
    forall (P0 : Z.lt 0 pv),
    forall (U2 : rw_cells psegsS m2 (Z.add (Z.sub (ac_sp F) 336) 112) (@cons cell (C8 (Z_to_bv 64 (@h_n zobj e))) (@nil cell))),
    forall (MU2 : munch (@cons (prod Z Z) (@pair Z Z (Z.add (Z.add (ac_sp F) S_V_OFF) 16) (Z.add (Z.add (ac_sp F) S_V_OFF) 24)) (@cons (prod Z Z) (@pair Z Z (Z.add (Z.sub (ac_sp F) 336) 112) (Z.add (Z.add (Z.sub (ac_sp F) 336) 112) 8)) (@nil (prod Z Z)))) m1 m2),
    forall (WM2 : wmono psegsS m1 m2),
    forall (PR2 : presS F (winArmS F) m1 m2),
    forall (PCB : and (Z.le (@d_pc bptr zt zobj d) (hget0_siteS.hget0_pcS d)) (Z.le (hget0_siteS.hget0_pcS d) (@d_fe bptr zt zobj d))),
    forall (DH2 : @eq (list (handle zobj)) (@d_h bptr zt zobj d2) (@d_h bptr zt zobj d)),
    forall (OB2 : @eq Z (@d_out_bytes bptr zt zobj d2) (@d_out_bytes bptr zt zobj d)),
    forall (PC2 : Z.le (@d_pc bptr zt zobj d2) (@d_fe bptr zt zobj d2)),
    forall (MF2 : mf 0 d d2),
    forall (LA2 : list block),
    forall (LBL2 : list block),
    forall (NL2 : @MemInvScNL rc hp F d2 st m2 c2 LA2 LBL2 (Z_to_bv 64 (zt_errno (@d_t bptr zt zobj d2)))),
    forall (LR2 : librep m2 d2 (pws c2) LA2 LBL2),
    forall (V2 : VAT psegsS m2 (Z.add (ac_sp F) S_V_OFF) c2),
    forall (REL2 : @vm_rel zt zobj hp (ac_pay F) (ac_cfg F) d2 c2),
    forall (WF2 : @vm_wf zt zobj d2),
    forall (CH2 : arena_chain psegsS m2 (mv_arena c2) (@d_arena bptr zt zobj d2) LA2),
    forall (SCR2 : scratch_ok m2 d2 LA2),
    forall (HP2 : @RHEAP rc st (@app block (ac_lb F) (@app block LA2 LBL2)) m2),
    forall (CB2 : not (@eq Malloc.brkstate (Malloc.c_brk (Malloc.s_ctx (ps_m st))) Malloc.BrkUntried)),
    forall (AEF2 : @aef_cells zt zobj psegsS PAEF_BLOCK PAEF_EXT m2 d2),
    forall (SO2 : stdout_file m2 (ps_so st)),
    forall (P : list (bv 8) := to_bytes (@d_prog bptr zt zobj d2)),
    forall (PAY2 : bytes_at psegsS m2 (ac_pay F) P),
    forall (CFG2 : bytes_at psegsS m2 (ac_cfg F) (to_bytes (@d_cfg bptr zt zobj d2))),
    forall (IB12 : Z.le (blk_addr (ac_buf F)) (ac_cfg F)),
    forall (IB22 : Z.le (Z.add (ac_cfg F) (@zlength Z (@d_cfg bptr zt zobj d2))) (ac_pay F)),
    forall (IB32 : Z.le (Z.add (ac_pay F) (@zlength Z (@d_prog bptr zt zobj d2))) (Z.add (blk_addr (ac_buf F)) (blk_size (ac_buf F)))),
    forall (ERR2 : rw_cells psegsS m2 RERRNO (@cons cell (C4 (Z_to_bv 64 (zt_errno (@d_t bptr zt zobj d2)))) (@nil cell))),
    forall (UP2 : stdout_ptr_cells m2),
    forall (UR2 : prelro_cells0 m2),
    forall (SYS2 : TrampSysStmtS.sys_cells m2 (zt_sys (@d_t bptr zt zobj d2))),
    forall (SB2 : sbufs_cellsS m2),
    forall (MEMI2 : mem_inv psegsS m2),
    forall (ST2 : stk psegsS m2 (ac_lo F) (ac_sp F)),
    forall (AUX2 : @rauxv_ok rc m2 (ac_ab F)),
    forall (GZ2 : forall (i : N) (g : GzStateS.gzst) (_ : N.lt i 16) (_ : @eq (option zobj) (@h_p zobj (@nthN (handle zobj) i (@d_h bptr zt zobj d2) (@h_empty zobj))) (@Some zobj (ZO_gz g))), GzBoundS.gz_runU (@d_steps bptr zt zobj d2) g),
    forall (E1 : @eq Z (mv_prog c2) (ac_pay F)),
    forall (E2 : @eq Z (mv_prog_len c2) (@zlength Z (@d_prog bptr zt zobj d2))),
    forall (E3 : @eq Z (mv_pc c2) (@d_pc bptr zt zobj d2)),
    forall (E4 : @eq Z (mv_op_off c2) (@d_op_off bptr zt zobj d2)),
    forall (E5 : @eq Z (mv_frame_end c2) (@d_fe bptr zt zobj d2)),
    forall (E6 : @eq Z (mv_cfg c2) (ac_cfg F)),
    forall (E7 : @eq Z (mv_cfg_len c2) (@zlength Z (@d_cfg bptr zt zobj d2))),
    forall (E8 : @eq Z (mv_repeats c2) (@d_repeats bptr zt zobj d2)),
    forall (E9 : @eq Z (mv_terse c2) (zb (@d_terse bptr zt zobj d2))),
    forall (E10 : @eq Z (mv_step_max c2) (@d_step_max bptr zt zobj d2)),
    forall (E11 : @eq Z (mv_budget c2) (@d_budget bptr zt zobj d2)),
    forall (E12 : @eq Z (mv_steps c2) (@d_steps bptr zt zobj d2)),
    forall (E13 : @eq Z (mv_n_ok c2) (@d_n_ok bptr zt zobj d2)),
    forall (E14 : @eq Z (mv_n_liberr c2) (@d_n_liberr bptr zt zobj d2)),
    forall (E15 : @eq Z (mv_n_skip c2) (@d_n_skip bptr zt zobj d2)),
    forall (E16 : @eq Z (mv_saw_liberr c2) (zb (@d_saw_liberr bptr zt zobj d2))),
    forall (E17 : @eq Z (mv_last_rc c2) (@d_last_rc bptr zt zobj d2)),
    forall (E18 : @eq Z (mv_n_chk c2) (@d_n_chk bptr zt zobj d2)),
    forall (E19 : @eq Z (mv_n_fail c2) (@d_n_fail bptr zt zobj d2)),
    forall (E20 : @eq Z (mv_failed c2) (zb (@d_failed bptr zt zobj d2))),
    forall (E21 : @eq Z (mv_alloc_base c2) (@d_alloc_base bptr zt zobj d2)),
    forall (E22 : @eq Z (mv_out_bytes c2) (@d_out_bytes bptr zt zobj d2)),
    forall (E23 : @eq Z (mv_out_written c2) (@d_out_written bptr zt zobj d2)),
    forall (E24 : @eq Z (mv_digest c2) (@d_digest bptr zt zobj d2)),
    forall (E25 : @eq Z (mv_rng c2) (@d_rng bptr zt zobj d2)),
    forall (E26 : @eq Z (mv_live c2) (@d_live bptr zt zobj d2)),
    forall (HSR2 : @hs_rel zobj hp (@d_h bptr zt zobj d2) (mv_h c2)),
    forall (E27 : @eq Z (mv_bits c2) (@d_bits bptr zt zobj d2)),
    forall (E28 : @eq Z (mv_nbits c2) (@d_nbits bptr zt zobj d2)),
    forall (WP2 : @Forall Z (fun b : Z => and (Z.le 0 b) (Z.lt b 256)) (@d_prog bptr zt zobj d2)),
    forall (WPL2 : Z.lt (@zlength Z (@d_prog bptr zt zobj d2)) (Z.pow 2 27)),
    forall (WCUR2 : and (and (Z.le 0 (@d_op_off bptr zt zobj d2)) (Z.le (@d_op_off bptr zt zobj d2) (@d_pc bptr zt zobj d2))) (and (Z.le (@d_pc bptr zt zobj d2) (@d_fe bptr zt zobj d2)) (Z.le (@d_fe bptr zt zobj d2) (@zlength Z (@d_prog bptr zt zobj d2))))),
    forall (WHL2 : @eq nat (@Datatypes.length (handle zobj) (@d_h bptr zt zobj d2)) 16%nat),
    forall (WFC2 : vmc_wf c2),
    forall (U8P2 : P_aflag.u8_pre (Z.add (ac_sp F) S_V_OFF) c2 P),
    forall (PAYP2 : Z.lt 0 (ac_pay F)),
    forall (PAYT2 : Z.le (Z.add (ac_pay F) (@zlength Z (@d_prog bptr zt zobj d2))) (@ATOP rc)),
    forall (m3 : forall _ : bv 64, option (bv 8)),
    forall (z12 : bv 64),
    forall (pc3 : Z := P_aflag.u8_pc c2),
    forall (c3 : vmc := set_pc c2 pc3),
    forall (V3 : VAT psegsS m3 (Z.add (ac_sp F) S_V_OFF) c3),
    forall (MI3 : mem_inv psegsS m3),
    forall (MU3 : munch (@cons (prod Z Z) (@pair Z Z (Z.add (Z.add (ac_sp F) S_V_OFF) 16) (Z.add (Z.add (ac_sp F) S_V_OFF) 24)) (@nil (prod Z Z))) m2 m3),
    forall (WM3 : wmono psegsS m2 m3),
    forall (PB3 : u8ro psegsS m3 (mv_prog c2) P),
    forall (WFc2 : vmc_wf c2),
    forall (ALc2 : @eq Z (Z.modulo (Z.add (ac_sp F) S_V_OFF) 8) 0),
    forall (VPc2 : Z.lt 0 (Z.add (ac_sp F) S_V_OFF)),
    forall (VBc2 : Z.le (Z.add (Z.add (ac_sp F) S_V_OFF) VSIZE) (Z.pow 2 64)),
    forall (PLc2 : @eq Z (Z.of_nat (@Datatypes.length (bv 8) P)) (mv_prog_len c2)),
    forall (PCFE2 : Z.le (mv_pc c2) (mv_frame_end c2)),
    forall (FEPL2 : Z.le (mv_frame_end c2) (mv_prog_len c2)),
    forall (PPc2 : Z.lt 0 (mv_prog c2)),
    forall (SEPc2 : or (Z.le (Z.add (mv_prog c2) (mv_prog_len c2)) (Z.add (ac_sp F) S_V_OFF)) (Z.le (Z.add (Z.add (ac_sp F) S_V_OFF) VSIZE) (mv_prog c2))),
    forall (PCM3 : and (Z.le (mv_pc c2) pc3) (Z.le pc3 (mv_frame_end c2))),
    forall (PCB3 : and (Z.le (@d_op_off bptr zt zobj d2) pc3) (Z.le pc3 (@d_fe bptr zt zobj d2))),
    forall (d3 : dstate bptr zt zobj := @sd_pc bptr zt zobj d2 pc3),
    forall (STV3 : stk psegsS m3 (ac_lo F) (ac_sp F)),
    forall (MC3 : @MemInvSc rc librep hp F d3 st m3 c3),
    forall (MF3 : mf 0 d2 d3),
    forall (E3' : @eq Z (mv_pc c3) (@d_pc bptr zt zobj d3)),
    forall (E5' : @eq Z (mv_frame_end c3) (@d_fe bptr zt zobj d3)),
    forall (DP3 : @eq (list Z) (@d_prog bptr zt zobj d3) (@d_prog bptr zt zobj d2)),
    forall (WP3 : @Forall Z (fun b : Z => and (Z.le 0 b) (Z.lt b 256)) (@d_prog bptr zt zobj d3)),
    forall (U8P3 : P_aflag.u8_pre (Z.add (ac_sp F) S_V_OFF) c3 P),
    forall (P3 : Z.le 0 (@d_pc bptr zt zobj d3)),
    forall (m4 : forall _ : bv 64, option (bv 8)),
    forall (z11 : bv 64),
    forall (z12' : bv 64),
    forall (pc4 : Z := P_aflag.u8_pc c3),
    forall (c4 : vmc := set_pc c3 pc4),
    forall (V4 : VAT psegsS m4 (Z.add (ac_sp F) S_V_OFF) c4),
    forall (MI4 : mem_inv psegsS m4),
    forall (MU4 : munch (@cons (prod Z Z) (@pair Z Z (Z.add (Z.add (ac_sp F) S_V_OFF) 16) (Z.add (Z.add (ac_sp F) S_V_OFF) 24)) (@nil (prod Z Z))) m3 m4),
    forall (WM4 : wmono psegsS m3 m4),
    forall (PB4 : u8ro psegsS m4 (mv_prog c3) P),
    forall (WFc3 : vmc_wf c3),
    forall (ALc3 : @eq Z (Z.modulo (Z.add (ac_sp F) S_V_OFF) 8) 0),
    forall (VPc3 : Z.lt 0 (Z.add (ac_sp F) S_V_OFF)),
    forall (VBc3 : Z.le (Z.add (Z.add (ac_sp F) S_V_OFF) VSIZE) (Z.pow 2 64)),
    forall (PLc3 : @eq Z (Z.of_nat (@Datatypes.length (bv 8) P)) (mv_prog_len c3)),
    forall (PCFE3 : Z.le (mv_pc c3) (mv_frame_end c3)),
    forall (FEPL3 : Z.le (mv_frame_end c3) (mv_prog_len c3)),
    forall (PPc3 : Z.lt 0 (mv_prog c3)),
    forall (SEPc3 : or (Z.le (Z.add (mv_prog c3) (mv_prog_len c3)) (Z.add (ac_sp F) S_V_OFF)) (Z.le (Z.add (Z.add (ac_sp F) S_V_OFF) VSIZE) (mv_prog c3))),
    forall (PCM4 : and (Z.le (mv_pc c3) pc4) (Z.le pc4 (mv_frame_end c3))),
    forall (WFd3 : @vm_wf zt zobj d3),
    forall (REL3 : @vm_rel zt zobj hp (ac_pay F) (ac_cfg F) d3 c3),
    forall (PCB4 : and (Z.le (@d_op_off bptr zt zobj d3) pc4) (Z.le pc4 (@d_fe bptr zt zobj d3))),
    forall (d4 : dstate bptr zt zobj := @sd_pc bptr zt zobj d3 pc4),
    forall (STV4 : stk psegsS m4 (ac_lo F) (ac_sp F)),
    forall (MC4 : @MemInvSc rc librep hp F d4 st m4 c4),
    forall (MF4 : mf 0 d3 d4),
    forall (WFd4 : @vm_wf zt zobj d4),
    forall (REL4 : @vm_rel zt zobj hp (ac_pay F) (ac_cfg F) d4 c4),
    forall (DP4 : @eq (list Z) (@d_prog bptr zt zobj d4) (@d_prog bptr zt zobj d2)),
    forall (U8P4 : P_aflag.u8_pre (Z.add (ac_sp F) S_V_OFF) c4 P),
    forall (mag : Z := @fst Z Z (P_u16_u64.u16_fun (mv_frame_end c4) P (mv_pc c4))),
    forall (UA16 : @eq Z (@fst Z (dstate bptr zt zobj) (A26D.u16D d4)) mag),
    forall (c5 : vmc := set_pc c4 (@snd Z Z (P_u16_u64.u16_fun (mv_frame_end c4) P (mv_pc c4)))),
    forall (d5 : dstate bptr zt zobj := @snd Z (dstate bptr zt zobj) (A26D.u16D d4)),
    forall (UR16 : @vm_rel zt zobj hp (ac_pay F) (ac_cfg F) d5 c5),
    forall (UW16 : @vm_wf zt zobj d5),
    forall (UK16 : PA_model.dkeep d4 d5),
    forall (y11 : bv 64),
    forall (y12' : bv 64),
    forall (y13' : bv 64),
    forall (y14' : bv 64),
    forall (m5 : forall _ : bv 64, option (bv 8)),
    forall (MU5 : munch (@cons (prod Z Z) (@pair Z Z (Z.add (Z.add (ac_sp F) S_V_OFF) 16) (Z.add (Z.add (ac_sp F) S_V_OFF) 24)) (@nil (prod Z Z))) m4 m5),
    forall (WM5 : wmono psegsS m4 m5),
    forall (MI5 : mem_inv psegsS m5),
    forall (V5 : VAT psegsS m5 (Z.add (ac_sp F) S_V_OFF) c5),
    forall (PB5 : u8ro psegsS m5 (mv_prog c4) P),
    forall (WFc4 : vmc_wf c4),
    forall (ALc4 : @eq Z (Z.modulo (Z.add (ac_sp F) S_V_OFF) 8) 0),
    forall (VPc4 : Z.lt 0 (Z.add (ac_sp F) S_V_OFF)),
    forall (VBc4 : Z.le (Z.add (Z.add (ac_sp F) S_V_OFF) VSIZE) (Z.pow 2 64)),
    forall (PLc4 : @eq Z (Z.of_nat (@Datatypes.length (bv 8) P)) (mv_prog_len c4)),
    forall (PCFE4 : Z.le (mv_pc c4) (mv_frame_end c4)),
    forall (FEPL4 : Z.le (mv_frame_end c4) (mv_prog_len c4)),
    forall (PPc4 : Z.lt 0 (mv_prog c4)),
    forall (SEPc4 : or (Z.le (Z.add (mv_prog c4) (mv_prog_len c4)) (Z.add (ac_sp F) S_V_OFF)) (Z.le (Z.add (Z.add (ac_sp F) S_V_OFF) VSIZE) (mv_prog c4))),
    forall (MAGR : and (Z.le 0 mag) (Z.lt mag 65536)),
    forall (PC5R : and (Z.le (mv_pc c4) (@snd Z Z (P_u16_u64.u16_fun (mv_frame_end c4) P (mv_pc c4)))) (Z.le (@snd Z Z (P_u16_u64.u16_fun (mv_frame_end c4) P (mv_pc c4))) (mv_frame_end c4))),
    forall (PS5 : PA_model.prstep d4 d5),
    forall (KP : @eq (list Z) (@d_prog bptr zt zobj d5) (@d_prog bptr zt zobj d4)),
    forall (KC : @eq (list Z) (@d_cfg bptr zt zobj d5) (@d_cfg bptr zt zobj d4)),
    forall (KFE : @eq Z (@d_fe bptr zt zobj d5) (@d_fe bptr zt zobj d4)),
    forall (KH : @eq (list (handle zobj)) (@d_h bptr zt zobj d5) (@d_h bptr zt zobj d4)),
    forall (KT : @eq zt (@d_t bptr zt zobj d5) (@d_t bptr zt zobj d4)),
    forall (KA : @eq (list (prod bptr Z)) (@d_arena bptr zt zobj d5) (@d_arena bptr zt zobj d4)),
    forall (KB : @eq (list (prod N (prod bptr Z))) (@d_blocks bptr zt zobj d5) (@d_blocks bptr zt zobj d4)),
    forall (KS : @eq Z (@d_sched32 bptr zt zobj d5) (@d_sched32 bptr zt zobj d4)),
    forall (KN : @eq Z (@d_alloc_n bptr zt zobj d5) (@d_alloc_n bptr zt zobj d4)),
    forall (KOB : @eq Z (@d_out_bytes bptr zt zobj d5) (@d_out_bytes bptr zt zobj d4)),
    forall (KOW : @eq Z (@d_out_written bptr zt zobj d5) (@d_out_written bptr zt zobj d4)),
    forall (KDG : @eq Z (@d_digest bptr zt zobj d5) (@d_digest bptr zt zobj d4)),
    forall (KTE : @eq bool (@d_terse bptr zt zobj d5) (@d_terse bptr zt zobj d4)),
    forall (STV5 : stk psegsS m5 (ac_lo F) (ac_sp F)),
    forall (MC5 : @MemInvSc rc librep hp F d5 st m5 c5),
    forall (PC4' : Z.le (@d_pc bptr zt zobj d4) (@d_fe bptr zt zobj d4)),
    forall (MF5 : mf 0 d4 d5),
    forall (MF05 : mf 0 d d5),
    forall (TR25 : forall (A : Z) (cs : list cell) (_ : rw_cells psegsS m2 A cs) (_ : Z.le (Z.add A (Z.of_nat (cells_size cs))) (ac_sp F)), rw_cells psegsS m5 A cs),
    forall (TR05 : forall (A : Z) (cs : list cell) (_ : rw_cells psegsS m A cs) (_ : Z.le (Z.add A (Z.of_nat (cells_size cs))) (ac_sp F)) (_ : or (Z.le (Z.add A (Z.of_nat (cells_size cs))) (Z.add (Z.sub (ac_sp F) 336) 112)) (Z.le (Z.add (Z.sub (ac_sp F) 336) 120) A)), rw_cells psegsS m5 A cs),
    forall (SV5 : rw_cells psegsS m5 (Z.add (Z.sub (ac_sp F) 336) S_DS_SAVES_OFF) (@map (bv 64) cell C8 sv)),
    forall (L05 : rw_cells psegsS m5 (Z.sub (ac_sp F) 336) (@cons cell (Cells.CB 64 l0) (@cons cell (Cells.CB 4 j4) (@cons cell (Cells.CB 44 l1) (@nil cell))))),
    forall (L25 : rw_cells psegsS m5 (Z.add (Z.sub (ac_sp F) 336) 120) (@cons cell (Cells.CB 112 l2) (@nil cell))),
    forall (PRV : forall (ma mb : forall _ : bv 64, option (bv 8)) (_ : munch (@cons (prod Z Z) (@pair Z Z (Z.add (Z.add (ac_sp F) S_V_OFF) 16) (Z.add (Z.add (ac_sp F) S_V_OFF) 24)) (@nil (prod Z Z))) ma mb) (_ : wmono psegsS ma mb), presS F (winArmS F) ma mb),
    forall (PR012 : presS F (winArmS F) m m2),
    forall (PR05 : presS F (winArmS F) m m5),
    forall (U5 : rw_cells psegsS m5 (Z.add (Z.sub (ac_sp F) 336) 112) (@cons cell (C8 (Z_to_bv 64 (@h_n zobj e))) (@nil cell))),
    forall (LA5 : list block),
    forall (LBL5 : list block),
    forall (NL5 : @MemInvScNL rc hp F d5 st m5 c5 LA5 LBL5 (Z_to_bv 64 (zt_errno (@d_t bptr zt zobj d5)))),
    forall (LR5 : librep m5 d5 (pws c5) LA5 LBL5),
    forall (V5' : VAT psegsS m5 (Z.add (ac_sp F) S_V_OFF) c5),
    forall (REL5 : @vm_rel zt zobj hp (ac_pay F) (ac_cfg F) d5 c5),
    forall (WF5 : @vm_wf zt zobj d5),
    forall (CH5 : arena_chain psegsS m5 (mv_arena c5) (@d_arena bptr zt zobj d5) LA5),
    forall (SCR5 : scratch_ok m5 d5 LA5),
    forall (HP5 : @RHEAP rc st (@app block (ac_lb F) (@app block LA5 LBL5)) m5),
    forall (CB5 : not (@eq Malloc.brkstate (Malloc.c_brk (Malloc.s_ctx (ps_m st))) Malloc.BrkUntried)),
    forall (AEF5 : @aef_cells zt zobj psegsS PAEF_BLOCK PAEF_EXT m5 d5),
    forall (SO5 : stdout_file m5 (ps_so st)),
    forall (PAY5 : bytes_at psegsS m5 (ac_pay F) (to_bytes (@d_prog bptr zt zobj d5))),
    forall (CFG5 : bytes_at psegsS m5 (ac_cfg F) (to_bytes (@d_cfg bptr zt zobj d5))),
    forall (IB15 : Z.le (blk_addr (ac_buf F)) (ac_cfg F)),
    forall (IB25 : Z.le (Z.add (ac_cfg F) (@zlength Z (@d_cfg bptr zt zobj d5))) (ac_pay F)),
    forall (IB35 : Z.le (Z.add (ac_pay F) (@zlength Z (@d_prog bptr zt zobj d5))) (Z.add (blk_addr (ac_buf F)) (blk_size (ac_buf F)))),
    forall (ERR5 : rw_cells psegsS m5 RERRNO (@cons cell (C4 (Z_to_bv 64 (zt_errno (@d_t bptr zt zobj d5)))) (@nil cell))),
    forall (UP5 : stdout_ptr_cells m5),
    forall (UR5 : prelro_cells0 m5),
    forall (SYS5 : TrampSysStmtS.sys_cells m5 (zt_sys (@d_t bptr zt zobj d5))),
    forall (SB5 : sbufs_cellsS m5),
    forall (MEMI5 : mem_inv psegsS m5),
    forall (ST5 : stk psegsS m5 (ac_lo F) (ac_sp F)),
    forall (AUX5 : @rauxv_ok rc m5 (ac_ab F)),
    forall (GZ5 : forall (i : N) (g : GzStateS.gzst) (_ : N.lt i 16) (_ : @eq (option zobj) (@h_p zobj (@nthN (handle zobj) i (@d_h bptr zt zobj d5) (@h_empty zobj))) (@Some zobj (ZO_gz g))), GzBoundS.gz_runU (@d_steps bptr zt zobj d5) g),
    forall (WHL5 : @eq nat (@Datatypes.length (handle zobj) (@d_h bptr zt zobj d5)) 16%nat),
    forall (WH5 : @Forall (handle zobj) (fun e : handle zobj => and (and (Z.le 0 (@h_kind zobj e)) (Z.le (@h_kind zobj e) 64)) (and (Z.le 0 (@h_n zobj e)) (Z.lt (@h_n zobj e) (Z.pow 2 64)))) (@d_h bptr zt zobj d5)),
    forall (DH5 : @eq (list (handle zobj)) (@d_h bptr zt zobj d5) (@d_h bptr zt zobj d)),
    forall (KE : forall (e : handle zobj) (_ : @In (handle zobj) e (@d_h bptr zt zobj d5)), and (iff (@eq Z (@h_kind zobj e) K_DEF) (@ex zstrm (fun z : zstrm => @ex deflate_state (fun ds : deflate_state => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_def z ds)))))) (and (iff (@eq Z (@h_kind zobj e) K_INF) (@ex zstrm (fun z : zstrm => @ex inflate_state (fun st : inflate_state => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_inf z st)))))) (and (forall _ : @eq Z (@h_kind zobj e) 0, @eq (option zobj) (@h_p zobj e) (@None zobj)) (and (@ex Z (fun pv : Z => and (hp (@h_p zobj e) pv) (and (Z.le 0 pv) (Z.lt pv (Z.pow 2 64))))) (and (iff (@eq Z (@h_kind zobj e) K_RAW) (@ex (list Z) (fun bs : list Z => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_raw bs))))) (and (iff (@eq Z (@h_kind zobj e) K_ZBUF) (@ex (list Z) (fun bs : list Z => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_zbuf bs))))) (and (iff (@eq Z (@h_kind zobj e) K_GZ) (@ex GzStateS.gzst (fun g : GzStateS.gzst => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_gz g))))) (iff (@eq Z (@h_kind zobj e) K_FD) (@ex Z (fun fd : Z => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_fd fd)))))))))))),
    forall (KG : forall (i : N) (g : GzStateS.gzst) (_ : N.lt i 16) (_ : @eq (option zobj) (@h_p zobj (@nthN (handle zobj) i (@d_h bptr zt zobj d5) (@h_empty zobj))) (@Some zobj (ZO_gz g))), GzStateP.gz_handle_inv psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC m5 (LibBlkMap.bmap (@d_blocks bptr zt zobj d5) LBL5) (@nthN Z i (pws c5) 0) g),
    forall (EN : @eq (handle zobj) (@nthN (handle zobj) slot (@d_h bptr zt zobj d5) (@h_empty zobj)) e),
    forall (EIN : @In (handle zobj) e (@d_h bptr zt zobj d5)),
    forall (KGZ : iff (@eq Z (@h_kind zobj e) K_GZ) (@ex GzStateS.gzst (fun g : GzStateS.gzst => @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_gz g))))),
    forall (g : GzStateS.gzst),
    forall (HPG : @eq (option zobj) (@h_p zobj e) (@Some zobj (ZO_gz g))),
    forall (HREP : GzStateP.gzrep psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m5 (LibBlkMap.bmap (@d_blocks bptr zt zobj d5) LBL5) pv g),
    forall (HHI : forall _ : @eq Z (GzStateS.gz_mode g) GzStateS.GZ_READ, GzRepsC.gz_rhinvC m5 (LibBlkMap.bmap (@d_blocks bptr zt zobj d5) LBL5) pv g),
    forall (HIH : forall _ : @eq Z (GzStateS.gz_mode g) GzStateS.GZ_WRITE, and (@eq Z (GzStateS.gz_have g) 0) (GzRepsC.gz_whinvC m5 (LibBlkMap.bmap (@d_blocks bptr zt zobj d5) LBL5) pv g)),
    forall (W1 : and (Z.le 0 (@h_kind zobj e)) (Z.le (@h_kind zobj e) 64)),
    forall (W2 : and (Z.le 0 (@h_n zobj e)) (Z.lt (@h_n zobj e) (Z.pow 2 64))),
    forall (whz : Z := Z.modulo (P_aflag.u8_val c2 P) 4),
    forall (c6 : Z := Z.modulo (P_aflag.u8_val c3 P) 6),
    forall (WHR : and (Z.le 0 whz) (Z.lt whz 4)),
    forall (C6R : and (Z.le 0 c6) (Z.lt c6 6)),
    forall (off : Z := ArmsGz4951S.gz_seek_off (@h_n zobj e) whz (Z.to_N c6) mag (GzqS.gztell_m g)),
    forall (QQ : forall _ : machine_state, Prop := fun ms' : machine_state => @implM PState psegsS (prod Z (dstate bptr zt zobj)) (@bindD PState bptr zt zobj (prod Z GzStateS.gzst) Z (@ZHooksS.zliftS PState bptr raw_malloc raw_free (prod Z GzStateS.gzst) ZHooksD.G0 (fun hk : ZHooksS.gzhooks ZHooksS.zgS => @GzSeekM.gzseek_m ZHooksS.zgS hk g off whz)) (fun '(@pair _ _ r g') => @bindD PState bptr zt zobj unit Z (@ZArmsGen.hstore PState bptr slot K_GZ (ZO_gz g') (@h_n zobj e)) (fun _ : unit => @bindD PState bptr zt zobj unit Z (@znote PState bptr ps_so set_so_ps (@app Z (s "gz_seek whence=") (@app Z (sdecZ whz) (@app Z (s " off=") (@app Z (sdecZ off) (@app Z (s " rc=") (@app Z (sdecZ r) (@app Z (s " err=") (@app Z (sdecZ (GzqS.gz_errnum g')) (@cons Z 10 (@nil Z))))))))))) (fun _ : unit => @ret PState bptr zt zobj Z (if Z.ltb r 0 then DSL_LIBERR else DSL_OK)))) d5) st (@arm_postS rc librep hp F 50 d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms'),
    forall (x1' : bv 64),
    forall (x10' : bv 64),
    forall (x11' : bv 64),
    forall (x12' : bv 64),
    forall (x13' : bv 64),
    forall (x14' : bv 64),
    forall (x15' : bv 64),
    forall (x16' : bv 64),
    evt psegsS QQ (MS (mkR x1' (Z_to_bv 64 (Z.sub (ac_sp F) 336)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) t0 t1 t2 (Z_to_bv 64 (Z.add (ac_sp F) S_V_OFF)) (Z_to_bv 64 pv) x10' x11' x12' x13' x14' x15' x16' a7 (Z_to_bv 64 whz) (Z_to_bv 64 off) (Z_to_bv 64 c6) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (Z_to_bv 64 S50_SEEK) fc (@None (bv 64)) m5 (seg_rom psegsS)).
  Proof.
    intros F d st ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m AOK c MC DI ROOM NB0 LSV SV LOC FRM FSZ GR EXK A16 ALO ARS ATR AB47 INB PKC AL RM1 RM2 RM3 ND SPD16 PC0 LA LBL NL LR V REL WF CH SCR HP CB AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR SYS SB MEMI ST AUX GZ l0 j4 l1 j8 l2 u L0 U0 L2 m1 U1 MU1 WM1 MI1 ST1 V1 MC1 slot e y13 y14 y15 y16 m2 d2 c2 MC2 pv A0R SL EE HK HPN HPA P0 U2 MU2 WM2 PR2 PCB DH2 OB2 PC2 MF2 LA2 LBL2 NL2 LR2 V2 REL2 WF2 CH2 SCR2 HP2 CB2 AEF2 SO2 P PAY2 CFG2 IB12 IB22 IB32 ERR2 UP2 UR2 SYS2 SB2 MEMI2 ST2 AUX2 GZ2 E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 E15 E16 E17 E18 E19 E20 E21 E22 E23 E24 E25 E26 HSR2 E27 E28 WP2 WPL2 WCUR2 WHL2 WFC2 U8P2 PAYP2 PAYT2 m3 z12 pc3 c3 V3 MI3 MU3 WM3 PB3 WFc2 ALc2 VPc2 VBc2 PLc2 PCFE2 FEPL2 PPc2 SEPc2 PCM3 PCB3 d3 STV3 MC3 MF3 E3' E5' DP3 WP3 U8P3 P3 m4 z11 z12' pc4 c4 V4 MI4 MU4 WM4 PB4 WFc3 ALc3 VPc3 VBc3 PLc3 PCFE3 FEPL3 PPc3 SEPc3 PCM4 WFd3 REL3 PCB4 d4 STV4 MC4 MF4 WFd4 REL4 DP4 U8P4 mag UA16 c5 d5 UR16 UW16 UK16 y11 y12' y13' y14' m5 MU5 WM5 MI5 V5 PB5 WFc4 ALc4 VPc4 VBc4 PLc4 PCFE4 FEPL4 PPc4 SEPc4 MAGR PC5R PS5 KP KC KFE KH KT KA KB KS KN KOB KOW KDG KTE STV5 MC5 PC4' MF5 MF05 TR25 TR05 SV5 L05 L25 PRV PR012 PR05 U5 LA5 LBL5 NL5 LR5 V5' REL5 WF5 CH5 SCR5 HP5 CB5 AEF5 SO5 PAY5 CFG5 IB15 IB25 IB35 ERR5 UP5 UR5 SYS5 SB5 MEMI5 ST5 AUX5 GZ5 WHL5 WH5 DH5 KE KG EN EIN KGZ g HPG HREP HHI HIH W1 W2 whz c6 WHR C6R off QQ x1' x10' x11' x12' x13' x14' x15' x16'.
       
      apply s50_seek. apply evt_done. unfold QQ.
       
      pose proof (vw_cur _ WF) as CUR0.
      assert (DI5 : dinv d5).
      { assert (DI2 : dinv d2) by (unfold d2; apply dinv_sd_pc50; [exact DI| lia]).
        assert (DI3 : dinv d3) by (unfold d3; apply dinv_sd_pc50; [exact DI2| exact PCB3]).
        assert (DI4 : dinv d4) by (unfold d4; apply dinv_sd_pc50; [exact DI3| exact PCB4]).
        exact (PA_model.prstep_dinv _ _ PS5 PC4' DI4). }
      assert (EXK5 : ExitKitP.exit_kitP m5).
      { assert (XK1 : ExitKitP.exit_kitP m1).
        { eapply ExitKitP.exit_kitP_munch; [exact MU1| exact WM1| | exact EXK].
          intros a Ha. destruct (ExitKitP.exit_kit_cells_imgP a Ha) as (H1 & _). cbn [outside].
          unfold S_V_OFF, ATOP_MIN in *. repeat (split; [lia|]). exact I. }
        assert (XK2 : ExitKitP.exit_kitP m2).
        { eapply ExitKitP.exit_kitP_munch; [exact MU2| exact WM2| | exact XK1].
          intros a Ha. destruct (ExitKitP.exit_kit_cells_imgP a Ha) as (H1 & _). cbn [outside].
          unfold S_V_OFF, ATOP_MIN in *. repeat (split; [lia|]). exact I. }
        assert (XK3 : ExitKitP.exit_kitP m3).
        { eapply ExitKitP.exit_kitP_munch; [exact MU3| exact WM3| | exact XK2].
          intros a Ha. destruct (ExitKitP.exit_kit_cells_imgP a Ha) as (H1 & _). cbn [outside].
          unfold S_V_OFF, ATOP_MIN in *. repeat (split; [lia|]). exact I. }
        assert (XK4 : ExitKitP.exit_kitP m4).
        { eapply ExitKitP.exit_kitP_munch; [exact MU4| exact WM4| | exact XK3].
          intros a Ha. destruct (ExitKitP.exit_kit_cells_imgP a Ha) as (H1 & _). cbn [outside].
          unfold S_V_OFF, ATOP_MIN in *. repeat (split; [lia|]). exact I. }
        eapply ExitKitP.exit_kitP_munch; [exact MU5| exact WM5| | exact XK4].
        intros a Ha. destruct (ExitKitP.exit_kit_cells_imgP a Ha) as (H1 & _). cbn [outside].
        unfold S_V_OFF, ATOP_MIN in *. repeat (split; [lia|]). exact I. }
      assert (LOC5X : GzLocaleP.LOCALE_OK psegsS m5 (Z_to_bv 64 RATP)) by exact (proj2 (proj2 EXK5)).
      assert (AN5 : d_alloc_n d5 = d_alloc_n d) by (rewrite KN; unfold d4, d3, d2; destruct d; reflexivity).
      assert (RMT : d_alloc_n d5 + GzSeekPS.GZSEEK_TICKS < 2^31) by (rewrite AN5; unfold GzSeekPS.GZSEEK_TICKS; lia).
      pose proof (@GzArmCallP.minv_gz_call_pre_room rc librep hp F d5 st m5 c5 LA5 LBL5 (ac_sp F - 336)
                    8240 GzSeekPS.GZSEEK_TICKS (Z_to_bv 64 S50_RET_SEEK) fc AOK NL5 LR5 LR_BLKS DI5 RMT) as PRE0.
      pose proof (LR_BLKS m5 _ (pws c5) LA5 LBL5 LR5) as (BP5 & LBR5).
      assert (ND5 : List.NoDup (map fst (d_blocks d5))) by (pose proof (di_ids _ DI5) as [_ X]; exact X).
      assert (NB5 : List.NoDup (map blk_id LBL5)).
      { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP5) as NDA. rewrite !map_app in NDA.
        exact (NoDup_app_remove_l _ _ (NoDup_app_remove_l _ _ NDA)). }
      pose proof (GzInHeapS.gz_in_heap_slotS d5 [] LBL5 slot g ltac:(rewrite EN; exact HPG) ND5 BP5 LBR5 NB5) as GIH.
      cbn [app] in GIH.
       
      assert (OFFR : -2^63 <= off < 2^63)
        by exact (offr50 (h_n e) whz c6 mag (GzqS.gztell_m g) C6R ltac:(clear - MAGR; lia)).
      pose proof (vw_alloc_n _ WF5) as WA5.
      pose proof (GzSeekRun.gzseek_run_nowf ZHooksD.G0 g off whz _ (Permutation_refl _)) as RUN.
      destruct (RUN (ZHooksS.gs0 d5)) as (ga1 & gs1 & es1 & RR1 & LG1 & SC1 & CF1 & EV1 & TK1 & NT1 & RQ1 & PK1 & REL1).
      eapply implMD_bind.
      { eapply (ZliftSRefileP.zliftS_refile_nowf raw_malloc raw_free psegsS _ ZHooksD.G0
                  (fun hk => GzSeekM.gzseek_m hk g off whz) snd GzSeekRun.gzseek_rel 0 0 d5 slot g st).
        - exact RUN.
        - intros a kept RPm. exact RPm.
        - rewrite EN. exact HPG.
        - exact BP5.
        - exact ND5.
        - pose proof (di_ids _ DI5) as [X _]. first [exact X | (unfold ids_ok in X; exact X)].
        - lia.
        - lia.
        - eapply (ZliftSExitErrnoP.zliftS_exit_implM_errno psegsS _ ZHooksD.G0 _ d5 ga1 gs1 st); [exact RR1|].
          change (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzSeekM.gzseek_m hk g off whz) d5)
            with (GzSeekPS.gzseek_z g off whz d5).
          eapply GZSEEK.
          + apply bv_signed_lit50. exact OFFR.
          + apply bv_signed_lit50. lia.
          + unfold GzStateS.gz_s32. lia.
          + unfold GzSeekPS.gz_seek_pre.
            split; [rewrite unsigned_lit; [reflexivity| lia]|].
            split; [lia|]. split; [exact HREP|]. split; [exact GIH|].
            split; [intros HR; exact (proj1 (HHI HR))|]. split; [intros HW; exact (HIH HW)|].
            apply PRE0; [ lia | lia | (unfold GzArmCallP.gzarm_sp, S_DS_FRAME; lia) | exact SPD16
                        | (unfold GzSeekPS.GZSEEK_TICKS, ARM_TICKS_MAX; lia)
                        | (unfold S50_RET_SEEK; vm_compute; reflexivity) | exact FRM | exact LOC5X ]. }
      cbv beta. intros r1 d6 st6 ms6 ((POST & ER1 & ZX & TK & SOx & EZ6) & RF).
      destruct r1 as [r g1]. cbn [fst snd] in ER1, ZX, TK, RF, EZ6. subst ga1.
       
      assert (ER6 : GzRdErrno.erange (zt_errno (d_t d6))).
      { rewrite EZ6. refine (GzWrErrno.gzseek64_m_errno ZHooksD.G0 g off whz (ZHooksS.gs0 d5) _ gs1 _ RR1).
        pose proof (LR_ZTINV _ _ _ _ _ LR5) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZE5). exact ZE5. }
      unfold GzSeekPSK.gz_seek_postK in POST.
      destruct POST as (u0 & u1 & u2 & u3 & u4 & u5 & u6 & u7 & u8 & u9 & u10 & u11 & u12 & u13 & F6 & fc6 & m6 & LBL6 & -> &
                        GPOST & GREP6 & GIH6 & RD6 & WR6 & FPK6 & LK6).
      pose proof (seek_res50 _ _ g off whz _ _ (r, g1) RR1) as (RR & GM1 & XT1). cbn [fst snd] in RR, GM1, XT1.
      assert (TKR : 0 <= d_alloc_n d6 < 2^31).
      { rewrite TK, TK1. unfold GzRunFacts.gz_tick_end. cbn [ZHooksS.gs_tick ZHooksS.gs0].
        assert (NZ : GzRunS.gz_ntick es1 = 0%nat) by lia.
        rewrite NZ, (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq 0 (d_alloc_n d5)) by lia. lia. }
      assert (TKE : d_alloc_n d6 = d_alloc_n d5).
      { rewrite TK, TK1. unfold GzRunFacts.gz_tick_end. cbn [ZHooksS.gs_tick ZHooksS.gs0].
        assert (NZ : GzRunS.gz_ntick es1 = 0%nat) by lia.
        rewrite NZ, (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq 0 (d_alloc_n d5)) by lia. lia. }
      assert (XIN : forall a, GzStateP.gzfp (LibBlkMap.bmap (d_blocks d5) LBL5) pv g a -> in_block LBL5 a).
      { intros a [Ha|(b & k & _ & _ & Hk & Hr)].
        - destruct HREP as (pa & ma' & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                            (k & Hk & HA & Hn) & _).
          exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Hk)| lia].
        - exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Hk)| exact Hr]. }
      pose proof (@GzArmCallPf.minv_of_gz_call_post rc hp F d5 d6 st st6 m5 m6 c5 LA5 LBL5 LBL6 _ (ac_sp F - 336) _
                    AOK ltac:(unfold GzArmCallP.gzarm_sp, S_DS_FRAME; lia) NL5 GPOST XIN ZX TKR SOx)
        as (NL6 & PRA6 & MAG6 & FC6 & ND6 & IDS6).
      exact (s50_refileH F d st ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m AOK c MC DI ROOM NB0 LSV SV LOC FRM FSZ GR EXK A16 ALO ARS ATR AB47 INB PKC AL RM1 RM2 RM3 ND SPD16 PC0 LA LBL NL LR V REL WF CH SCR HP CB AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR SYS SB MEMI ST AUX GZ L0 U0 L2 m1 U1 MU1 WM1 MI1 ST1 V1 MC1 slot e y13 y14 y15 y16 m2 MC2 A0R SL EE HK HPN HPA P0 U2 MU2 WM2 PR2 PCB DH2 OB2 PC2 MF2 LA2 LBL2 NL2 LR2 V2 REL2 WF2 CH2 SCR2 HP2 CB2 AEF2 SO2 PAY2 CFG2 IB12 IB22 IB32 ERR2 UP2 UR2 SYS2 SB2 MEMI2 ST2 AUX2 GZ2 E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 E15 E16 E17 E18 E19 E20 E21 E22 E23 E24 E25 E26 HSR2 E27 E28 WP2 WPL2 WCUR2 WHL2 WFC2 U8P2 PAYP2 PAYT2 m3 z12 V3 MI3 MU3 WM3 PB3 WFc2 ALc2 VPc2 VBc2 PLc2 PCFE2 FEPL2 PPc2 SEPc2 PCM3 PCB3 STV3 MC3 MF3 E3' E5' DP3 WP3 U8P3 P3 m4 z11 z12' V4 MI4 MU4 WM4 PB4 WFc3 ALc3 VPc3 VBc3 PLc3 PCFE3 FEPL3 PPc3 SEPc3 PCM4 WFd3 REL3 PCB4 STV4 MC4 MF4 WFd4 REL4 DP4 U8P4 UA16 UR16 UW16 UK16 y11 y12' y13' y14' m5 MU5 WM5 MI5 V5 PB5 WFc4 ALc4 VPc4 VBc4 PLc4 PCFE4 FEPL4 PPc4 SEPc4 MAGR PC5R PS5 KP KC KFE KH KT KA KB KS KN KOB KOW KDG KTE STV5 MC5 PC4' MF5 MF05 TR25 TR05 SV5 L05 L25 PRV PR012 PR05 U5 LA5 LBL5 NL5 LR5 V5' REL5 WF5 CH5 SCR5 HP5 CB5 AEF5 SO5 PAY5 CFG5 IB15 IB25 IB35 ERR5 UP5 UR5 SYS5 SB5 MEMI5 ST5 AUX5 GZ5 WHL5 WH5 DH5 KE KG EN EIN KGZ g HPG HREP HHI HIH W1 W2 WHR C6R x1' x10' x11' x12' x13' x14' x15' x16' CUR0 DI5 EXK5 LOC5X AN5 RMT PRE0 BP5 LBR5 ND5 NB5 GIH OFFR WA5 RUN gs1 es1 r g1 RR1 LG1 SC1 CF1 EV1 TK1 NT1 RQ1 PK1 REL1 d6 st6 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 F6 fc6 m6 LBL6 GPOST GREP6 GIH6 RD6 WR6 FPK6 LK6 ZX TK SOx RF RR GM1 XT1 TKR TKE XIN NL6 PRA6 MAG6 FC6 ND6 IDS6 ER6).
  Qed.
  Theorem s50_core : arm_stmtSx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 50%N.
  Proof.
    unfold arm_stmtSx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MC] DI ROOM NB0 LSV SV LOC -> -> FRM FSZ0 GR EXK.
     
    assert (FSZ : (28 <= 50)%N -> SysState.sysm_file_size (zt_sys (d_t d)) <= SysState.FILE_MAX)
      by (intros HF; exact (proj1 (FSZ0 HF))).
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    unfold ARM_STACK_S, S_TR_FRAME, S_DS_FRAME in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in RM2, RM3.
    cbn [dtD_step zlib_targetSP zlib_targetS zlib_targetS_e]. unfold z_stepS.
    change ((50 =? 27)%N) with false. change ((28 <=? 50)%N) with true. cbv iota.
    apply PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    rewrite (proj2 (Z.ltb_ge _ _) (FSZ ltac:(lia))).
    rewrite Z50S. unfold ArmsGz4951S.op_gz_seek.
    rewrite <- S50_ENTRY_arm. unfold wz in *.
    assert (ND : (S_VNOTE_DEPTH <=? 65536) = true) by (vm_compute; reflexivity). apply Z.leb_le in ND.
    assert (SPD16 : (ac_sp F - 336) mod 16 = 0) by (rewrite Zminus_mod, A16; reflexivity).
    assert (PC0 : d_pc d <= d_fe d) by exact RM1.
     
    destruct (proj1 (MemInvSc_NL librep hp F d st m c) MC) as (LA & LBL & NL & LR).
    pose proof NL as (V & REL & WF & CH & SCR & HP & CB & AEF & SO & PAY & CFG & IB1 & IB2 & IB3
                      & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & GZ & _).
     
    pose proof (rw_cells_split_CB psegsS m (ac_sp F - 336) [] 232 loc [] [64; 4; 44; 8; 112]%nat LOC ltac:(reflexivity)) as LS.
    cbn [mk_CB_cells app] in LS.
    lazymatch type of LS with rw_cells _ _ _ (Cells.CB 64 ?b0 :: Cells.CB 4 ?b1 :: Cells.CB 44 ?b2 :: Cells.CB 8 ?b3
                                              :: Cells.CB 112 ?b4 :: _) =>
      set (l0 := b0) in LS; set (j4 := b1) in LS; set (l1 := b2) in LS; set (j8 := b3) in LS; set (l2 := b4) in LS end.
    pose proof (rw_cells_cb_wordsS m (ac_sp F - 336) [Cells.CB 64 l0; Cells.CB 4 j4; Cells.CB 44 l1] 1 j8 [Cells.CB 112 l2] LS)
      as LS2. clear LS.
    cbn [zcells zjunks app map] in LS2.
    lazymatch type of LS2 with rw_cells _ _ _ (_ :: _ :: _ :: C8 ?w0 :: _) => set (u := w0) in LS2 end.
    pose proof (proj1 (rw_cells_app psegsS _ _ [_; _; _] _) LS2) as [L0 LS3]. cbn [cells_size csize Nat.add] in LS3. clear LS2.
    pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) LS3) as [U0 L2]. cbn [cells_size csize Nat.add] in L2. clear LS3.
    replace (ac_sp F - 336 + Z.of_nat 112) with (ac_sp F - 336 + 112) in U0 by lia.
    replace (ac_sp F - 336 + Z.of_nat 112 + Z.of_nat 8) with (ac_sp F - 336 + 120) in L2 by lia.
     
    apply PA_fr_lib.implM_prefix'.
    eapply (s50_s0 _ (ac_sp F - 336) m FR fc u); [lia| lia| exact U0| exact MEMI|].
    intros m1 U1 MU1 WM1 MI1.
    assert (ST1 : stk psegsS m1 (ac_lo F) (ac_sp F)).
    { eapply (stk_over_cells50 m m1 _ _ (ac_sp F - 336 + 112) [C8 (Z_to_bv 64 0)]); [exact ST| lia| cbn; lia| | exact WM1| exact U1].
      cbn [cells_size csize]. replace (ac_sp F - 336 + 112 + Z.of_nat 8) with (ac_sp F - 336 + 120) by lia. exact MU1. }
    assert (V1 : VAT psegsS m1 (ac_sp F + S_V_OFF) c).
    { unfold VAT in *. eapply (rw_cells_transport psegsS); [exact V| exact MU1| exact WM1|].
      cbn [disjoint_from]. unfold S_V_OFF. split; [lia| exact I]. }
    assert (MC1 : MemInvSc librep hp F d st m1 c).
    { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d d st m m1 [(ac_sp F - 336 + 112, ac_sp F - 336 + 120)] c c);
        try reflexivity;
        first [ exact AOK| exact MC| exact MU1| exact WM1| exact MI1| exact ST1| exact V1| exact REL| exact WF
              | apply Z.le_refl
              | (unfold PA_fr_lib.wbelow; repeat constructor; cbn [fst snd]; unfold S_V_OFF; lia) ]. }
    apply evt_done.
     
    eapply implMD_bind.
    { unfold hget0_siteS.S_DSL_HGET0 in *.
      eapply (hgetN_siteS_proof.hgetN_siteS_proof GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC
                librep hp LR_FRAME LR_VM LR_KINDS LR_HP_NZ F d st m1 c K_GZ (ac_sp F - 336 + 112) (Z_to_bv 64 0));
        first [ exact AOK| exact MC1| exact U1| (cbn; tauto) | (unfold S_DS_FRAME, S_DS_SAVES_OFF; lia)
              | (match goal with |- ?G => idtac "S50_HG_LEFT" G end; fail 1) ]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (y13 & y14 & y15 & y16 & m2 & -> & -> & ED & MC2 & A0R & FOUND & MU2 & WM2 & PR2).
    cbn [snd] in ED, MC2. cbn [fst] in A0R, FOUND. subst d2.
    rewrite (ret_pc_even S50_RET_HGET) by (unfold S50_RET_HGET; vm_compute; first [reflexivity | split; [discriminate | reflexivity]]).
    unfold wz in *.
    assert (PCB : d_pc d <= hget0_siteS.hget0_pcS d <= d_fe d).
    { unfold hget0_siteS.hget0_pcS. destruct (Z.ltb_spec (d_pc d) (d_fe d)); lia. }
    set (d2 := sd_pc d (hget0_siteS.hget0_pcS d)) in *.
    set (c2 := set_pc c (hget0_siteS.hget0_pcS d)) in *.
    set (pv := hget0_siteS.hget0_a0S c w) in *.
    assert (DH2 : d_h d2 = d_h d) by (unfold d2; destruct d; reflexivity).
    assert (OB2 : d_out_bytes d2 = d_out_bytes d) by (unfold d2; destruct d; reflexivity).
    assert (PC2 : d_pc d2 <= d_fe d2) by (unfold d2; destruct d; cbn in *; lia).
    assert (MF2 : mf 0 d d2) by (apply mf_sd_pcG; exact PCB).
     
    destruct (proj1 (MemInvSc_NL librep hp F d2 st m2 c2) MC2) as (LA2 & LBL2 & NL2 & LR2).
    pose proof NL2 as (V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & CB2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32
                       & ERR2 & UP2 & UR2 & SYS2 & SB2 & MEMI2 & ST2 & AUX2 & GZ2 & _).
    pose proof REL2 as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19
                        & E20 & E21 & E22 & E23 & E24 & E25 & E26 & HSR2 & E27 & E28).
    pose proof WF2 as WF20. destruct WF20 as [WP2 _ WPL2 _ WCUR2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ WHL2 _ _ _ _ _].
    pose proof (PA_lib.u8_pre_ofA hp F d2 st m2 c2 LA2 LBL2 AOK V2 REL2 WF2 CH2 HP2 IB12 IB22 IB32) as (WFC2 & U8P2 & PAYP2 & PAYT2).
     
    eapply (PA_lib.implMD_run_bind _ (A26D.choiceD 4)); [intros st0; apply A26D.dsl_choice_run|].
    rewrite (choice_model50 d2 c2 4 E3 E5 WP2 ltac:(lia) ltac:(lia)).
    cbn [fst snd].
    apply PA_fr_lib.implM_prefix'.
    eapply (s50_c4 _ pv (ac_sp F + S_V_OFF) c2 (to_bytes (d_prog d2)) m2 FR fc);
      [exact A0R| exact V2| (unfold u8ro; rewrite E1; exact PAY2)| exact MEMI2| exact U8P2|].
    intros m3 z12 V3 MI3 MU3 WM3 PB3.
    pose proof U8P2 as (WFc2 & ALc2 & VPc2 & VBc2 & PLc2 & PCFE2 & FEPL2 & PPc2 & SEPc2).
    pose proof (P_aflag.u8_pc_mono c2 PCFE2) as PCM3.
    set (pc3 := P_aflag.u8_pc c2) in *.
    assert (PCB3 : d_op_off d2 <= pc3 <= d_fe d2).
    { pose proof (vw_cur _ WF2) as CUR2. lia. }
    set (d3 := sd_pc d2 pc3) in *. set (c3 := set_pc c2 pc3) in *.
    assert (STV3 : stk psegsS m3 (ac_lo F) (ac_sp F)).
    { eapply (stk_transport_disjoint psegsS); [exact ST2| exact MU3| exact WM3| cbn; unfold S_V_OFF; split; [lia| exact I]]. }
    assert (MC3 : MemInvSc librep hp F d3 st m3 c3).
    { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d2 d3 st m2 m3 [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24)] c2 c3);
        first [ exact AOK| exact MC2| exact MU3| exact WM3| exact MI3| exact STV3| exact V3
              | (apply vm_rel_sd_pc50; exact REL2) | (apply vm_wf_sd_pc50; [exact WF2| exact PCB3])
              | reflexivity | (unfold d3; destruct d2; reflexivity) | apply Z.le_refl
              | (unfold PA_fr_lib.wbelow; repeat constructor; cbn; unfold S_V_OFF; lia)
              | (match goal with |- ?G => idtac "C4_MC3_LEFT" G end; fail 1) ]. }
    assert (MF3 : mf 0 d2 d3) by (apply mf_sd_pcG; lia).
    assert (E3' : mv_pc c3 = d_pc d3) by (unfold c3, d3; rewrite mv_pc_set_pc50, d_pc_sd_pc50; reflexivity).
    assert (E5' : mv_frame_end c3 = d_fe d3) by (unfold c3, d3; rewrite mv_fe_set_pc50, d_fe_sd_pc50; exact E5).
    assert (DP3 : d_prog d3 = d_prog d2) by (unfold d3; apply d_prog_sd_pc50).
    assert (WP3 : Forall (fun b => 0 <= b < 256) (d_prog d3)) by (rewrite DP3; exact WP2).
    assert (U8P3 : P_aflag.u8_pre (ac_sp F + S_V_OFF) c3 (to_bytes (d_prog d2))) by (apply P_aflag.u8_pre_next; exact U8P2).
    apply evt_done.
     
    eapply (PA_lib.implMD_run_bind _ (A26D.choiceD 6)); [intros st0; apply A26D.dsl_choice_run|].
    assert (P3 : 0 <= d_pc d3) by (rewrite <- E3'; unfold c3; rewrite mv_pc_set_pc50; pose proof (vw_cur _ WF2); lia).
    rewrite (choice_model50 d3 c3 6 E3' E5' WP3 P3 ltac:(lia)).
    cbn [fst snd]. rewrite DP3.
    apply PA_fr_lib.implM_prefix'.
    eapply (s50_c6 _ (ac_sp F + S_V_OFF) c3 (to_bytes (d_prog d2)) m3 FR fc);
      [exact V3| (unfold c3; rewrite mv_prog_set_pc50; exact PB3)| exact MI3| exact U8P3|].
    intros m4 z11 z12' V4 MI4 MU4 WM4 PB4.
    pose proof U8P3 as (WFc3 & ALc3 & VPc3 & VBc3 & PLc3 & PCFE3 & FEPL3 & PPc3 & SEPc3).
    pose proof (P_aflag.u8_pc_mono c3 PCFE3) as PCM4.
    set (pc4 := P_aflag.u8_pc c3) in *.
    assert (WFd3 : vm_wf d3) by (unfold d3; apply vm_wf_sd_pc50; [exact WF2| exact PCB3]).
    assert (REL3 : vm_rel hp (ac_pay F) (ac_cfg F) d3 c3) by (unfold d3, c3; apply vm_rel_sd_pc50; exact REL2).
    assert (PCB4 : d_op_off d3 <= pc4 <= d_fe d3).
    { pose proof (vw_cur _ WFd3) as CUR3. rewrite <- E3' in CUR3. rewrite <- E5'. lia. }
    set (d4 := sd_pc d3 pc4) in *. set (c4 := set_pc c3 pc4) in *.
    assert (STV4 : stk psegsS m4 (ac_lo F) (ac_sp F)).
    { eapply (stk_transport_disjoint psegsS); [exact STV3| exact MU4| exact WM4| cbn; unfold S_V_OFF; split; [lia| exact I]]. }
    assert (MC4 : MemInvSc librep hp F d4 st m4 c4).
    { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d3 d4 st m3 m4 [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24)] c3 c4);
        first [ exact AOK| exact MC3| exact MU4| exact WM4| exact MI4| exact STV4| exact V4
              | (apply vm_rel_sd_pc50; exact REL3) | (apply vm_wf_sd_pc50; [exact WFd3| exact PCB4])
              | reflexivity | (unfold d4; destruct d3; reflexivity) | apply Z.le_refl
              | (unfold PA_fr_lib.wbelow; repeat constructor; cbn; unfold S_V_OFF; lia)
              | (match goal with |- ?G => idtac "C6_MC4_LEFT" G end; fail 1) ]. }
    assert (MF4 : mf 0 d3 d4) by (apply mf_sd_pcG; rewrite <- E3', <- E5' in *; lia).
    assert (WFd4 : vm_wf d4) by (unfold d4; apply vm_wf_sd_pc50; [exact WFd3| exact PCB4]).
    assert (REL4 : vm_rel hp (ac_pay F) (ac_cfg F) d4 c4) by (unfold d4, c4; apply vm_rel_sd_pc50; exact REL3).
    assert (DP4 : d_prog d4 = d_prog d2) by (unfold d4; rewrite d_prog_sd_pc50; exact DP3).
    assert (U8P4 : P_aflag.u8_pre (ac_sp F + S_V_OFF) c4 (to_bytes (d_prog d2))) by (apply P_aflag.u8_pre_next; exact U8P3).
    apply evt_done.
     
    eapply (PA_lib.implMD_run_bind _ A26D.u16D); [intros st0; apply A26D.dsl_u16_run|].
    pose proof (PA_mut.u16_sim hp (ac_pay F) (ac_cfg F) d4 c4 REL4 WFd4) as (UA16 & UR16 & UW16 & UK16).
    rewrite DP4 in UA16, UR16. rewrite UA16.
    apply PA_fr_lib.implM_prefix'.
    eapply evt_cut.
    { eapply (P_u16_u64.P_dsl_u16_spec (ac_sp F + S_V_OFF) c4 (to_bytes (d_prog d2)) m4 FR fc);
        [exact V4| (unfold c4, c3; rewrite !mv_prog_set_pc50; exact PB4)| exact MI4| apply P_stage.opnd_of_u8_pre'; exact U8P4]. }
    cbv beta. intros ms' PO. unfold P_u16_u64.P_dsl_u16_post in PO.
    destruct PO as (y11 & y12' & y13' & y14' & m5 & -> & MU5 & WM5 & MI5 & V5 & PB5).
    rewrite (ret_pc_even S50_RET_U16) by (unfold S50_RET_U16; vm_compute; first [reflexivity | split; [discriminate | reflexivity]]).
    set (P := to_bytes (d_prog d2)) in *.
    pose proof U8P4 as (WFc4 & ALc4 & VPc4 & VBc4 & PLc4 & PCFE4 & FEPL4 & PPc4 & SEPc4).
    pose proof (P_u16_u64.u16_bounds (mv_frame_end c4) P (mv_pc c4) PCFE4) as [MAGR PC5R].
    set (mag := fst (P_u16_u64.u16_fun (mv_frame_end c4) P (mv_pc c4))) in *.
    set (c5 := set_pc c4 (snd (P_u16_u64.u16_fun (mv_frame_end c4) P (mv_pc c4)))) in *.
    change (PA_mut.u16_val c4 P) with mag in *.
    change (set_pc c4 (PA_mut.u16_pc c4 P)) with c5 in *.
    set (d5 := snd (A26D.u16D d4)) in *.
    pose proof (PA_mut.u16D_prstep d4) as PS5. change (snd (A26D.u16D d4)) with d5 in PS5.
    pose proof UK16 as (KP & KC & KFE & KH & KT & KA & KB & KS & KN & KOB & KOW & KDG & KTE).
    assert (STV5 : stk psegsS m5 (ac_lo F) (ac_sp F)).
    { eapply (stk_transport_disjoint psegsS); [exact STV4| exact MU5| exact WM5| cbn; unfold S_V_OFF; split; [lia| exact I]]. }
    assert (MC5 : MemInvSc librep hp F d5 st m5 c5).
    { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d4 d5 st m4 m5 [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24)] c4 c5);
        first [ exact AOK | exact MC4 | exact MU5 | exact WM5 | exact MI5 | exact STV5 | exact V5 | exact UR16 | exact UW16
              | reflexivity
              | exact KP | exact KC | exact KFE | exact KH | exact KT | exact KA | exact KB | exact KS | exact KN
              | (unfold PA_fr_lib.wbelow; repeat constructor; cbn [fst snd]; unfold S_V_OFF; lia)
              | (let pp := fresh "pp" in let rr := fresh "rr" in let EPS := fresh "EPS" in
                 destruct PS5 as (pp & rr & EPS & _); rewrite EPS; apply Z.le_refl)
              | (match goal with |- ?G => idtac "U16_MC5_LEFT" G end; fail 1) ]. }
    assert (PC4' : d_pc d4 <= d_fe d4) by (unfold d4; rewrite d_pc_sd_pc50, d_fe_sd_pc50; lia).
    assert (MF5 : mf 0 d4 d5) by exact (PA_model.prstep_mf _ _ PS5 PC4').
    assert (MF05 : mf 0 d d5).
    { change 0 with (0 + 0). eapply mf_trans; [exact MF2| | lia| lia].
      change 0 with (0 + 0). eapply mf_trans; [exact MF3| | lia| lia].
      change 0 with (0 + 0). eapply mf_trans; [exact MF4| exact MF5| lia| lia]. }
     
    assert (TR25 : forall A cs, rw_cells psegsS m2 A cs -> A + Z.of_nat (cells_size cs) <= ac_sp F -> rw_cells psegsS m5 A cs).
    { intros A cs RC HA.
      assert (DJ : disjoint_from [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24)] A (Z.of_nat (cells_size cs)))
        by (cbn [disjoint_from]; unfold S_V_OFF; split; [lia| exact I]).
      eapply (rw_cells_transport psegsS); [| exact MU5| exact WM5| exact DJ].
      eapply (rw_cells_transport psegsS); [| exact MU4| exact WM4| exact DJ].
      eapply (rw_cells_transport psegsS); [exact RC| exact MU3| exact WM3| exact DJ]. }
    assert (TR05 : forall A cs, rw_cells psegsS m A cs -> A + Z.of_nat (cells_size cs) <= ac_sp F ->
                     (A + Z.of_nat (cells_size cs) <= ac_sp F - 336 + 112 \/ ac_sp F - 336 + 120 <= A) -> rw_cells psegsS m5 A cs).
    { intros A cs RC HA HO. apply TR25; [| exact HA].
      eapply (rw_cells_transport psegsS); [| exact MU2| exact WM2|].
      - eapply (rw_cells_transport psegsS); [exact RC| exact MU1| exact WM1|].
        cbn [disjoint_from]. split; [lia| exact I].
      - cbn [disjoint_from]. unfold S_V_OFF. split; [lia| split; [lia| exact I]]. }
    assert (SV5 : rw_cells psegsS m5 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
    { apply TR05; [exact SV| rewrite cells_size_map_C8G, LSV; unfold S_DS_SAVES_OFF; lia|].
      right. unfold S_DS_SAVES_OFF. lia. }
    assert (L05 : rw_cells psegsS m5 (ac_sp F - 336) [Cells.CB 64 l0; Cells.CB 4 j4; Cells.CB 44 l1]).
    { apply TR05; [exact L0| cbn; lia| left; cbn; lia]. }
    assert (L25 : rw_cells psegsS m5 (ac_sp F - 336 + 120) [Cells.CB 112 l2]).
    { apply TR05; [exact L2| cbn; lia| right; lia]. }
     
    assert (PRV : forall ma mb, munch [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24)] ma mb -> wmono psegsS ma mb ->
                    presS F (winArmS F) ma mb).
    { intros ma mb MUab WMab. apply (presS_of_munch_out50 F _ _ ma mb MUab WMab). intros a Ha HC. cbn [outside].
      unfold pclientS in HC. destruct HC as [[H1 H2]|[(b & Hb & Hr)|[H1 H2]]].
      - clear - H1 H2. unfold winArmS, winVS, winDS, S_DS_FRAME, S_DS_SAVES_OFF, S_V_OFF in *. split; [lia| exact I].
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (Q1 & _ & _ & Q4 & Q5).
        clear - Hr Q1 Q4 Q5 AL ALO ARS. unfold S_V_OFF. split; [lia| exact I].
      - clear - H1 AL ALO ARS. unfold PRELRO_LO, GLOBALS_TOP, S_V_OFF in *. split; [lia| exact I]. }
    assert (PR012 : presS F (winArmS F) m m2).
    { eapply PA_fr_lib.presS_trans; [| exact PR2].
      apply (presS_of_munch_out50 F _ _ m m1 MU1 WM1). intros a Ha HC. cbn [outside].
      unfold pclientS in HC. destruct HC as [[H1 H2]|[(b & Hb & Hr)|[H1 H2]]].
      - split; [| exact I]. destruct (Z_lt_le_dec a (ac_sp F - 336 + 120)) as [LT|GE]; [| lia].
        destruct (Z_lt_le_dec a (ac_sp F - 336 + 112)) as [LT'|GE']; [lia|].
        exfalso. apply H2. right. unfold winDS, S_DS_FRAME, S_DS_SAVES_OFF. lia.
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (R1 & _ & _ & R4 & R5).
        split; [lia| exact I].
      - split; [| exact I]. unfold PRELRO_LO, GLOBALS_TOP in H1. lia. }
    assert (PR05 : presS F (winArmS F) m m5).
    { eapply PA_fr_lib.presS_trans; [exact PR012|]. eapply PA_fr_lib.presS_trans; [exact (PRV _ _ MU3 WM3)|].
      eapply PA_fr_lib.presS_trans; [exact (PRV _ _ MU4 WM4)| exact (PRV _ _ MU5 WM5)]. }
    destruct w as [[slot e]|].
    2: {  
      assert (PV0 : pv = 0) by reflexivity. rewrite PV0.
      apply s50_null. apply evt_done.
      cbv beta iota. apply implMD_ret. apply evt_done.
      assert (U5 : rw_cells psegsS m5 (ac_sp F - 336 + 112) [C8 (Z_to_bv 64 0)]) by (apply TR25; [exact FOUND| cbn; lia]).
      assert (LOC5 : exists loc', rw_cells psegsS m5 (ac_sp F - 336) [Cells.CB 232 loc']).
      { assert (X : rw_cells psegsS m5 (ac_sp F - 336)
                      ([Cells.CB 64 l0; Cells.CB 4 j4; Cells.CB 44 l1] ++ [C8 (Z_to_bv 64 0)] ++ [Cells.CB 112 l2])).
        { apply (proj2 (rw_cells_app psegsS _ _ _ _)). split; [exact L05|]. cbn [cells_size csize Nat.add].
          apply (proj2 (rw_cells_app psegsS _ _ _ _)).
          replace (ac_sp F - 336 + Z.of_nat 112) with (ac_sp F - 336 + 112) by lia. split; [exact U5|].
          cbn [cells_size csize Nat.add]. replace (ac_sp F - 336 + 112 + Z.of_nat 8) with (ac_sp F - 336 + 120) by lia. exact L25. }
        pose proof (rw_cells_merge psegsS m5 (ac_sp F - 336) [] _ [] (ltac:(rewrite app_nil_r; exact X))) as Y.
        cbn [app cells_size csize Nat.add] in Y. eexists. exact Y. }
      destruct LOC5 as (loc' & LOC5).
      unfold arm_postS.
      do 31 eexists. split; [reflexivity|].
      split; [exact FRM|]. split; [unfold DSL_SKIP; lia|].
      split; [eexists; exact MC5|].
      split; [exact SV5|]. split; [exact LOC5|]. split; [exact PR05|].
      eapply mf_arm_frame; [exact MF05| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]. }
     
    destruct FOUND as (SL & EE & HK & HPN & HPA & P0 & U2).
    assert (U5 : rw_cells psegsS m5 (ac_sp F - 336 + 112) [C8 (Z_to_bv 64 (h_n e))]) by (apply TR25; [exact U2| cbn; lia]).
    destruct (proj1 (MemInvSc_NL librep hp F d5 st m5 c5) MC5) as (LA5 & LBL5 & NL5 & LR5).
    pose proof NL5 as (V5' & REL5 & WF5 & CH5 & SCR5 & HP5 & CB5 & AEF5 & SO5 & PAY5 & CFG5 & IB15 & IB25 & IB35
                       & ERR5 & UP5 & UR5 & SYS5 & SB5 & MEMI5 & ST5 & AUX5 & GZ5 & _).
    pose proof WF5 as WF50. destruct WF50 as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ WHL5 WH5 _ _ _ _].
    assert (DH5 : d_h d5 = d_h d) by (rewrite KH; unfold d4, d3, d2; destruct d; reflexivity).
    destruct (LR_KINDS m5 d5 (pws c5) LA5 LBL5 LR5) as (KE & KG & _).
    assert (EN : nthN slot (d_h d5) h_empty = e) by (rewrite DH5; symmetry; exact EE).
    assert (EIN : In e (d_h d5)).
    { rewrite <- EN. rewrite nthN_nth. apply nth_In. rewrite WHL5. lia. }
    pose proof (KE e EIN) as (_ & _ & _ & _ & _ & _ & KGZ & _).
    destruct (proj1 KGZ HK) as (g & HPG).
    pose proof (KG slot g SL ltac:(rewrite EN; exact HPG)) as (HREP & HHI & HIH).
    change (pws c5) with (pws c) in HREP, HHI, HIH.
    change (nthN slot (pws c) 0) with pv in HREP, HHI, HIH.
    pose proof (proj1 (Forall_forall _ _) WH5 e EIN) as (W1 & W2).
     
    rewrite HPG. cbv iota.
    change (Z.of_N 4) with 4. change (Z.of_N 6) with 6.
    rewrite Z2N.id by (apply Z.mod_pos_bound; lia).
    set (whz := P_aflag.u8_val c2 P mod 4) in *.
    set (c6 := P_aflag.u8_val c3 P mod 6) in *.
    assert (WHR : 0 <= whz < 4) by (unfold whz; apply Z.mod_pos_bound; lia).
    assert (C6R : 0 <= c6 < 6) by (unfold c6; apply Z.mod_pos_bound; lia).
    set (off := ArmsGz4951S.gz_seek_off (h_n e) whz (Z.to_N c6) mag (GzqS.gztell_m g)) in *.
    lazymatch goal with |- evt _ ?Q0 _ => set (QQ := Q0) end.
    assert (TAIL : forall (x1' x10' x11' x12' x13' x14' x15' x16' x19' : word), x19' = Z_to_bv 64 off ->
              evt psegsS QQ (MS (mkR x1' (Z_to_bv 64 (ac_sp F - 336)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) t0 t1 t2
                                     (Z_to_bv 64 (ac_sp F + S_V_OFF)) (Z_to_bv 64 pv) x10' x11' x12' x13' x14' x15' x16' a7
                                     (Z_to_bv 64 whz) x19' (Z_to_bv 64 c6) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                FR (Z_to_bv 64 S50_SEEK) fc None m5 (seg_rom psegsS))).
    { intros x1' x10' x11' x12' x13' x14' x15' x16' x19' EX19. subst x19'.
      exact (s50_seekH F d st ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m AOK c MC DI ROOM NB0 LSV SV LOC FRM FSZ GR EXK A16 ALO ARS ATR AB47 INB PKC AL RM1 RM2 RM3 ND SPD16 PC0 LA LBL NL LR V REL WF CH SCR HP CB AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR SYS SB MEMI ST AUX GZ L0 U0 L2 m1 U1 MU1 WM1 MI1 ST1 V1 MC1 slot e y13 y14 y15 y16 m2 MC2 A0R SL EE HK HPN HPA P0 U2 MU2 WM2 PR2 PCB DH2 OB2 PC2 MF2 LA2 LBL2 NL2 LR2 V2 REL2 WF2 CH2 SCR2 HP2 CB2 AEF2 SO2 PAY2 CFG2 IB12 IB22 IB32 ERR2 UP2 UR2 SYS2 SB2 MEMI2 ST2 AUX2 GZ2 E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 E15 E16 E17 E18 E19 E20 E21 E22 E23 E24 E25 E26 HSR2 E27 E28 WP2 WPL2 WCUR2 WHL2 WFC2 U8P2 PAYP2 PAYT2 m3 z12 V3 MI3 MU3 WM3 PB3 WFc2 ALc2 VPc2 VBc2 PLc2 PCFE2 FEPL2 PPc2 SEPc2 PCM3 PCB3 STV3 MC3 MF3 E3' E5' DP3 WP3 U8P3 P3 m4 z11 z12' V4 MI4 MU4 WM4 PB4 WFc3 ALc3 VPc3 VBc3 PLc3 PCFE3 FEPL3 PPc3 SEPc3 PCM4 WFd3 REL3 PCB4 STV4 MC4 MF4 WFd4 REL4 DP4 U8P4 UA16 UR16 UW16 UK16 y11 y12' y13' y14' m5 MU5 WM5 MI5 V5 PB5 WFc4 ALc4 VPc4 VBc4 PLc4 PCFE4 FEPL4 PPc4 SEPc4 MAGR PC5R PS5 KP KC KFE KH KT KA KB KS KN KOB KOW KDG KTE STV5 MC5 PC4' MF5 MF05 TR25 TR05 SV5 L05 L25 PRV PR012 PR05 U5 LA5 LBL5 NL5 LR5 V5' REL5 WF5 CH5 SCR5 HP5 CB5 AEF5 SO5 PAY5 CFG5 IB15 IB25 IB35 ERR5 UP5 UR5 SYS5 SB5 MEMI5 ST5 AUX5 GZ5 WHL5 WH5 DH5 KE KG EN EIN KGZ g HPG HREP HHI HIH W1 W2 WHR C6R x1' x10' x11' x12' x13' x14' x15' x16'). }
     
    eapply (s50_sel _ (ac_sp F - 336) pv mag (h_n e) c6 m5 FR fc); [lia| lia| exact C6R| lia| exact U5| exact MI5| |].
    - intros OS3 q10 q11 q19 EZ. apply TAIL. rewrite EZ. unfold off. rewrite (off_model50 _ _ _ _ _ C6R).
      rewrite (proj2 (Z.eqb_neq _ 3) OS3). reflexivity.
    - intros OS3 q10 q11.
      eapply (s50_tab3 _ whz m5 FR fc); [exact WHR| |].
      + intros WN1 q10'. apply TAIL. unfold off. rewrite (off_model50 _ _ _ _ _ C6R). rewrite OS3.
        rewrite (proj2 (Z.eqb_neq whz 1) WN1). reflexivity.
      + intros WH1.
         
        pose proof (GzqRepCellsP.gzrep_gztell_cells psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m5 _ pv g HREP P0) as GC.
        set (v := GzqS.gztell_m g) in *.
        assert (VR : -2^63 <= v < 2^63).
        { unfold v, GzqS.gztell_m. destruct (GzqS.gz_valid g); [apply SysStateBody.s64_range| lia]. }
        assert (EV : Z_to_bv 64 (GzqLeaf.gztell_val pv (GzStateS.gz_mode g) (GzStateS.gz_past g) (GzStateS.gz_pos g)
                                   (GzStateS.gz_skip g)) = Z_to_bv 64 v).
        { unfold GzqLeaf.gztell_val, v, GzqS.gztell_m, GzqS.gz_valid, GzqLeaf.gz_mode_ok.
          rewrite (proj2 (Z.eqb_neq pv 0)) by lia.
          destruct ((GzStateS.gz_mode g =? GzStateS.GZ_READ) || (GzStateS.gz_mode g =? GzStateS.GZ_WRITE)); cbn [negb]; [|reflexivity].
          rewrite <- (Z_to_bv_mod64 (SysState.s64 _)), <- (Z_to_bv_mod64 (GzStateS.gz_pos g + _)). rewrite s64_mod64_50. reflexivity. }
        eapply (InspectPlain.tell _ pv (GzStateS.gz_mode g) (GzStateS.gz_past g) (GzStateS.gz_pos g)
                  (GzStateS.gz_skip g) m5 FR fc); [exact MEMI5| right; exact GC|].
        intros y11'' y12'' y13''. rewrite EV.
        rewrite (ret_pc_even S50_RET_TELL) by (unfold S50_RET_TELL; vm_compute; first [reflexivity | split; [discriminate | reflexivity]]).
        eapply (s50_tell _ v m5 FR fc); [exact VR| |].
        * intros VLE. replace (Z_to_bv 64 1) with (Z_to_bv 64 whz) by (rewrite WH1; reflexivity).
          apply TAIL. unfold off. rewrite (off_model50 _ _ _ _ _ C6R). rewrite OS3. rewrite WH1.
          change (GzqS.gztell_m g) with v. rewrite (proj2 (Z.ltb_ge 0 v) VLE). reflexivity.
        * intros VGT q10'' q19'' EZ. replace (Z_to_bv 64 1) with (Z_to_bv 64 whz) by (rewrite WH1; reflexivity).
          apply TAIL. rewrite EZ. unfold off. rewrite (off_model50 _ _ _ _ _ C6R). rewrite OS3. rewrite WH1.
          change (GzqS.gztell_m g) with v. rewrite (proj2 (Z.ltb_lt 0 v) VGT). reflexivity.
  Qed.

   
  Theorem S_A50_proof : S_A50.S_A50_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof.
    unfold S_A50.S_A50_stmt.
    exact (ArmBudS.arm_stmtSxB_of0 zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 50%N
             s50_core BK50S BKK50S).
  Qed.
End Arm50S.
