(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
Import -(notations) GzStateS.
From Stdlib Require Import Strings.String.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From Stdlib Require Import Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP ExitKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame ArmStmtS ArmBudS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzRepsC GzCallConcP GzSetparamsS GzCloseS GzqStmtPS GzLocaleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require StrError GzErrorS GzWriteRun GzqLeaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require note_siteGS hget0_siteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzCfgArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A38.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_aflag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require P_vnote.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_fr_lib PA_model PA_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import HStoreKitS S_A38_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzRunFacts GzSetparamsM GzSetparamsRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompRunPf GzBoundS GzBoundS_proof GzWriteRunPf GzErrorRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSRefileP ZliftSExitP SysCellsP GzInHeapS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdErrno GzWrErrno.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSExitErrnoP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzArmCallP GzArmCallPf GzRefileMachS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DinvKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudLift BlkLift LibInvD ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap GzRunFacts ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSExitP ZliftSRefileP SysCellsP GzStateP GzCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Step Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPutArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzErrorS StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCloseS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP GzInHeapS GzStrKeptRoP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqLeaf GzPutRun GzWriteRun GzWriteRunPf GzPut_m GzWrite_m GzBoundS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWriteGrowth GzWriteGrowthPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require stage_consts_S stage_siteS_stmt flag_siteS GzPutStmtPS GzqStmtPS GzCallConcP GzRepsC GzCloseS Seg_S_A45 ExitKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require note_siteGS hget0_siteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPutRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPutArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_printf_iface GzArmCallP GzArmCallPf GzRefileMachS GzqLocalsP GzPutArmSitesP S_A45_note.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_fr_lib PA_model P_stage P_aflag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_A45_walk S_A45_walk2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzWriteS GzWriteDS.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.


 
Lemma locals_C4 : forall segs (m : word -> option byte) A (bs : list byte), rw_cells segs m A [CB 232 bs] ->
  exists x y w, length x = 112%nat /\ length y = 116%nat /\ rw_cells segs m A [CB 112 x; C4 w; CB 116 y].
Proof.
  intros segs m A bs H.
  pose proof (proj1 (proj1 H)) as WF. cbn [cells_wf cell_wf] in WF. destruct WF as [LB _].
  pose proof (Step.rw_cells_cb_split segs m A [CB 232 bs] _ 112 4 H eq_refl eq_refl) as H2. cbn in H2.
  assert (L4 : length (firstn 4 (skipn 112 bs)) = 4%nat) by (rewrite length_firstn, length_skipn; lia).
  destruct (firstn 4 (skipn 112 bs)) as [|b0 [|b1 [|b2 [|b3 [|b4 r]]]]] eqn:EB; cbn in L4; try discriminate L4.
  destruct (RDriver_kit.le4_of_bytes b0 b1 b2 b3) as [w Hw4].
  exists (firstn 112 bs), (skipn 116 bs), w.
  split; [rewrite length_firstn; lia|]. split; [rewrite length_skipn; lia|].
  destruct H2 as [[Wf Hb] Hw]. split; [split|].
  - cbn in Wf |- *. tauto.
  - cbn [cells_bytes cbytes] in Hb |- *. rewrite Hw4. exact Hb.
  - cbn [cells_size csize] in Hw |- *. exact Hw.
Qed.

Lemma locals_merge : forall segs (m : word -> option byte) A x y w, length x = 112%nat -> length y = 116%nat ->
  rw_cells segs m A [CB 112 x; C4 w; CB 116 y] -> rw_cells segs m A [CB 232 (x ++ le4 w ++ y)].
Proof.
  intros segs m A x y w Lx Ly [[Wf Hb] Hw]. split; [split|].
  - cbn [cells_wf cell_wf]. split; [rewrite !length_app, Mem.length_le4, Lx, Ly; reflexivity| exact I].
  - cbn [cells_bytes cbytes] in Hb |- *. rewrite !app_nil_r in *. exact Hb.
  - cbn [cells_size csize] in Hw |- *. exact Hw.
Qed.

 
Lemma In_set_nth38 : forall {A : Type} (l : list A) n v x, In x (set_nth n l v) -> x = v \/ In x l.
Proof.
  intros A l. induction l as [|a l IH]; intros [|n] v x H; cbn in H |- *; try tauto.
  - destruct H as [<-|H]; [left; reflexivity | right; right; exact H].
  - destruct H as [<-|H]; [right; left; reflexivity|].
    destruct (IH n v x H) as [E|E]; [left; exact E | right; right; exact E].
Qed.

Lemma ztinv_refileU : forall (d d' : DS) i e' s er, ZtInvU.ztinv d ->
  d_t d' = DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d) s) er -> d_h d' = set_nthN i (d_h d) e' ->
  (forall z ds, h_p e' <> Some (ZO_def z ds)) -> (forall z st, h_p e' <> Some (ZO_inf z st)) ->
  (forall g0, h_p e' = Some (ZO_gz g0) -> (GzStateS.gz_mode g0 = GzStateS.GZ_READ /\ h_n e' = DslZlibS.GZ_R)
                                          \/ (GzStateS.gz_mode g0 = GzStateS.GZ_WRITE /\ h_n e' = DslZlibS.GZ_W)) ->
  GzRdErrno.erange er ->
  ZtInvU.ztinv d'.
Proof.
  intros d d' i e' s er ZI ET EH ND NI NG ER.
  first [ destruct ZI as (Z1 & Z2 & Z3 & Z4 & Z5 & Z6 & Z7 & Z8 & Z9 & Z10 & Z11 & Z12 & Z13) | destruct ZI as (Z1 & Z2 & Z3 & Z4 & Z5 & Z6 & Z7 & Z8 & Z9 & Z10 & Z11 & Z12) ].
  assert (IN : forall e, In e (d_h d') -> e = e' \/ In e (d_h d)).
  { intros e He. rewrite EH, set_nthN_set_nth in He. exact (In_set_nth38 _ _ _ _ He). }
  destruct Z1 as [Z1a Z1b]. destruct Z8 as [Z8a Z8b]. destruct Z10 as [Z10a Z10b].
  unfold ZtInvU.ztinv, ZtInvU.HDR_IDS_FRESH, ZtInvU.IBUF_IDS, ZtInvU.DEF_GZHEAD_NUL, ZtInvU.INF_HEAD_IDS, ZtInvU.IHDR_VIEW,
    ZtInvU.INF_HEAD_FIT, ZtInvU.DEF_GZHEAD_XLEN, ZtInvU.HEAD_ROLES, ZtInvU.INF_CAR, ZtInvU.WIN_BYTES, ZtInvU.DEF_HDRP,
    ZtInvU.GZ_SLOT_MODE, ZtInvU.def_hdr_ok in *.
  rewrite ET. set (t0 := d_t d) in *. clearbody t0. destruct t0. cbn [DslZlibS.zt_set_errno DslZlibS.zt_set_sys] in *.
  repeat match goal with |- _ /\ _ => split end.
  all: first [ assumption
             | (intros e g0 He Hp; destruct (IN e He) as [->|He']; [exact (NG g0 Hp) | exact (Z12 e g0 He' Hp)])
             | intros e z x He Hp; destruct (IN e He) as [->|He'];
               [ exfalso; first [exact (ND z x Hp) | exact (NI z x Hp)]
               | first [ exact (Z3 e z x He' Hp) | exact (Z4 e z x He' Hp) | exact (Z6 e z x He' Hp)
                       | exact (Z7 e z x He' Hp) | exact (Z8a e z x He' Hp) | exact (Z8b e z x He' Hp)
                       | exact (Z9 e z x He' Hp) | exact (Z11 e z x He' Hp) ] ]
             | (intros e z x He Hp Hn; destruct (IN e He) as [->|He'];
                [ exfalso; first [exact (ND z x Hp) | exact (NI z x Hp)]
                | first [ exact (Z6 e z x He' Hp Hn) | exact (Z7 e z x He' Hp Hn) ] ])
             | (hnf; rewrite ET; cbn; unfold GzRdErrno.erange in ER; first [exact ER | lia])
             | (match goal with |- ?G => idtac "ZTINV_LEFT" G end; fail 1) ].
Qed.

 
Lemma zlift_exit_fields38 : forall (d d' : DS), GzArmCallP.zlift_exit d d' ->
  d_h d' = d_h d /\ d_arena d' = d_arena d /\ d_steps d' = d_steps d
  /\ d_t d' = DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d) (DslZlibS.zt_sys (d_t d'))) (DslZlibS.zt_errno (d_t d')).
Proof.
  intros d d' H. unfold GzArmCallP.zlift_exit in H.
  split; [rewrite H; reflexivity|]. split; [rewrite H; reflexivity|]. split; [rewrite H; reflexivity|].
  rewrite H at 1. reflexivity.
Qed.

 
Lemma hs_rel_set_nth38 : forall (hp : option DslZlibS.zobj -> Z -> Prop) (hs : list (handle DslZlibS.zobj)) cs i e' e0,
  hs_rel hp hs cs -> (forall c, h_rel hp (nth i hs e0) c -> h_rel hp e' c) -> hs_rel hp (set_nth i hs e') cs.
Proof.
  intros hp hs. induction hs as [|e hs IH]; intros [|c cs] [|i] e' e0 R K; cbn in R |- *; try tauto.
  - destruct R as [R1 R2]. split; [apply K; exact R1 | exact R2].
  - destruct R as [R1 R2]. split; [exact R1 | exact (IH cs i e' e0 R2 K)].
Qed.

Lemma vm_wf_sd_h38 : forall (d : DS) hs, vm_wf d -> length hs = 16%nat ->
  Forall (fun e => 0 <= h_kind e <= 64 /\ 0 <= h_n e < 2^64) hs -> vm_wf (sd_h d hs).
Proof. intros d hs W L F. destruct d. destruct W. constructor; cbn in *; assumption. Qed.

Lemma vm_rel_sd_h38 : forall hp PAY CFG (d : DS) hs c,
  vm_rel hp PAY CFG d c -> hs_rel hp hs (mv_h c) -> vm_rel hp PAY CFG (sd_h d hs) c.
Proof. intros hp PAY CFG d hs c R H. destruct d. unfold vm_rel in *. cbn in *. tauto. Qed.

Lemma set_nth_length38 : forall {A : Type} (l : list A) i v, length (set_nth i l v) = length l.
Proof. intros A l. induction l as [|a l IH]; intros [|i] v; cbn; try reflexivity. rewrite IH. reflexivity. Qed.

Lemma cells_size_C4_38 : forall w, Z.of_nat (cells_size [C4 w]) = 4.
Proof. intros w. reflexivity. Qed.


Lemma sp45_lor1_nz : forall x, Z.lor 1 x <> 0.
Proof.
  intros x E.
  assert (T : Z.testbit (Z.lor 1 x) 0 = Z.testbit 0 0) by (rewrite E; reflexivity).
  rewrite Z.lor_spec in T. cbn in T. discriminate T.
Qed.

Lemma sp45_lor1_lt : forall x, 0 <= x < 2^64 -> 0 < Z.lor 1 x < 2^64.
Proof.
  intros x X.
  assert (NN : 0 <= Z.lor 1 x) by (apply Z.lor_nonneg; lia).
  pose proof (sp45_lor1_nz x) as NZ.
  split; [lia|].
  apply Z.log2_lt_pow2; [lia|].
  rewrite Z.log2_lor by lia.
  apply Z.max_lub_lt; [cbn; lia|].
  destruct (Z.eq_dec x 0) as [->|XN]; [cbn; lia|].
  apply Z.log2_lt_pow2; lia.
Qed.

Lemma sp45_land_snez : forall sz ni, 0 <= sz -> 0 <= ni ->
  Z.land (Z.b2z (0 <? sz)) (Z.b2z (0 <? ni)) = if negb (sz =? 0) && negb (ni =? 0) then 1 else 0.
Proof.
  intros sz ni S N.
  destruct (Z.eqb_spec sz 0) as [E1|SZ]; destruct (Z.eqb_spec ni 0) as [E2|NZ]; cbn [negb andb];
    [ subst sz ni; reflexivity
    | subst sz; reflexivity
    | subst ni; rewrite (proj2 (Z.ltb_lt 0 sz)) by lia; reflexivity
    | rewrite (proj2 (Z.ltb_lt 0 sz)), (proj2 (Z.ltb_lt 0 ni)) by lia; reflexivity ].
Qed.

Lemma sp45_exit : forall (Q : machine_state -> Prop) (SP f rcz sz ni : Z) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= f <= 1 -> 0 <= rcz < 2^64 -> 0 <= sz -> 0 <= ni < 2^64 ->
  (forall y10 : word,
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8
                       (Z_to_bv 64 (if (rcz =? 0) && ((f =? 1) || (negb (sz =? 0) && negb (ni =? 0))) then 1 else 0))
                       y10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 ni) x20 x21 (Z_to_bv 64 (Z.b2z (0 <? sz)))
                       (Z_to_bv 64 (Z.lor f rcz)) x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S45_EXIT) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) x10 x11 x12 x13 x14 x15 x16 x17 x18
                    (Z_to_bv 64 ni) x20 x21 (Z_to_bv 64 (Z.b2z (0 <? sz))) (Z_to_bv 64 (Z.lor f rcz)) x24 x25 x26 x27 x28
                    x29 x30 x31)
       F (Z_to_bv 64 S45_RET_NOTE) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros FB RB SB NB K.
  destruct (Z.eq_dec f 0) as [FZ|FNZ].
  - subst f. rewrite Z.lor_0_l in *.
    destruct (Z.eq_dec rcz 0) as [RZ|RNZ].
    + subst rcz.
      eapply (s_a45_d4b Q ni (Z.b2z (0 <? sz))); [lia| destruct (0 <? sz); [right|left]; reflexivity|].
      rewrite (sp45_land_snez sz ni) by lia.
      apply K.
    + eapply (s_a45_d4a Q rcz rcz); [lia| lia|].
      rewrite (proj2 (Z.ltb_ge rcz 1)) by lia.
      specialize (K x10). rewrite (proj2 (Z.eqb_neq rcz 0) RNZ) in K.
      exact K.
  - assert (F1 : f = 1) by lia. subst f.
    eapply (s_a45_d4a Q rcz (Z.lor 1 rcz)); [lia| exact (sp45_lor1_lt rcz RB)|].
    specialize (K x10).
    replace (Z.b2z (rcz <? 1)) with (if (rcz =? 0) && ((1 =? 1) || (negb (sz =? 0) && negb (ni =? 0))) then 1 else 0);
      [exact K|].
    destruct (Z.eqb_spec rcz 0) as [->|NZ]; [reflexivity|].
    rewrite (proj2 (Z.ltb_ge rcz 1)) by lia. reflexivity.
Qed.


Lemma sp45_rd : forall (Q : machine_state -> Prop) (vA : Z) (v : vmc) (payload : list byte) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegsS m vA v -> u8ro psegsS m (mv_prog v) payload -> mem_inv psegsS m -> u8_pre vA v payload ->
  (forall (m' : word -> option byte) (RA : Z) (y11 y12 w21 : word),
     munch [(vA + 16, vA + 24)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     VAT psegsS m' vA (set_pc v (u8_pc v)) ->
     ((RA = S45_RET_FLAG /\ w21 = Z_to_bv 64 (u8_val v payload mod 17))
      \/ (RA = S45_RET_FLAG0 /\ u8_val v payload mod 17 = 0)) ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 RA) x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 (Z_to_bv 64 vA) y11 y12 x13 x14 x15 x16 x17
                           x18 x10 x20 w21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (Z_to_bv 64 AddrPS.f_dsl_flag) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                        x25 x26 x27 x28 x29 x30 x31)
         F (Z_to_bv 64 S45_RET_STAGE) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros V PB MI PRE K.
  destruct (Z.lt_ge_cases (mv_pc v) (mv_frame_end v)) as [LT|GE].
  - eapply (s_a45_c2b Q vA v payload); [exact V| exact PB| exact MI| exact PRE| exact LT|].
    intros m' y11 y12 MU WM MI' V'.
    eapply (K m' S45_RET_FLAG y11 y12); [exact MU| exact WM| exact MI'| exact V'| left; split; reflexivity].
  - eapply (s_a45_c2z Q vA v payload); [exact V| exact PRE| exact GE|].
    apply s_a45_r0.
    assert (U0 : u8_val v payload = 0)
      by (unfold u8_val; rewrite (proj2 (Z.ltb_ge _ _) GE); reflexivity).
    eapply (K m S45_RET_FLAG0 _ _ x21);
      [apply munch_refl| apply wmono_refl| exact MI| | right; split; [reflexivity| rewrite U0; reflexivity]].
    replace (set_pc v (u8_pc v)) with v; [exact V|].
    unfold u8_pc. rewrite (proj2 (Z.ltb_ge _ _) GE). destruct v; reflexivity.
Qed.

Lemma sp45_fl : forall (Q : machine_state -> Prop) (pv n sz f RA : Z) (w21 : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 -> 0 <= n < 2^64 -> 0 <= sz < 17 -> 0 <= f <= 1 ->
  ((RA = S45_RET_FLAG /\ w21 = Z_to_bv 64 sz) \/ (RA = S45_RET_FLAG0 /\ sz = 0)) ->
  (pv = 0 ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 f) x11 x12 x13 x14 x15 x16 x17
                           (Z_to_bv 64 pv) (Z_to_bv 64 (if sz =? 0 then n else n / sz)) (Z_to_bv 64 f) (Z_to_bv 64 sz)
                           (Z_to_bv 64 (Z.b2z (0 <? sz))) x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (Z_to_bv 64 S45_EXIT) fc None m (seg_rom psegsS))) ->
  (pv <> 0 ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S45_RET_FWRITE) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 S45_SC_IO)
                           (Z_to_bv 64 (if f =? 0 then sz else 4294967297))
                           (Z_to_bv 64 (if f =? 0 then (if sz =? 0 then n else n / sz) else 4294967296))
                           (Z_to_bv 64 pv) x14 x15 x16 x17
                           (Z_to_bv 64 pv) (Z_to_bv 64 (if sz =? 0 then n else n / sz)) (Z_to_bv 64 f) (Z_to_bv 64 sz)
                           (Z_to_bv 64 (Z.b2z (0 <? sz))) x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (Z_to_bv 64 AddrPS.f_gzfwrite) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 f) x11 x12 x13 x14 x15 x16 x17
                        (Z_to_bv 64 pv) (Z_to_bv 64 n) x20 w21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
         F (Z_to_bv 64 RA) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros PV NB SB FB PATH K0 KC.
  assert (AT_D1 : evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 f) x11 x12 x13 x14 x15 x16 x17
                                   (Z_to_bv 64 pv) (Z_to_bv 64 (if sz =? 0 then n else n / sz)) (Z_to_bv 64 f)
                                   (Z_to_bv 64 sz) (Z_to_bv 64 (Z.b2z (0 <? sz))) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                               F (Z_to_bv 64 S45_D1) fc None m (seg_rom psegsS))).
  { destruct (Z.eq_dec pv 0) as [PZ|PNZ].
    - subst pv. apply s_a45_d1n. exact (K0 eq_refl).
    - destruct (Z.eq_dec f 0) as [FZ|FNZ].
      + subst f. eapply (s_a45_d1v Q pv); [lia|]. exact (KC PNZ).
      + assert (F1 : f = 1) by lia. subst f. eapply (s_a45_d1o Q pv 1); [lia| lia|]. exact (KC PNZ). }
  destruct PATH as [[-> ->]|[-> SZ0]].
  - destruct (Z.eq_dec sz 0) as [SZ|SZ].
    + subst sz. apply s_a45_c3z. apply s_a45_d0. exact AT_D1.
    + eapply (s_a45_c3d Q n sz); [lia| lia|].
      rewrite (proj2 (Z.eqb_neq sz 0) SZ), (proj2 (Z.ltb_lt 0 sz)) in AT_D1 by lia. exact AT_D1.
  - subst sz. apply s_a45_r1. exact AT_D1.
Qed.


Lemma sp45_fw_room_any : forall E, 0 <= E <= GzWriteS.GZWRITE_STACK_S ->
  0 <= GzPutStmtPS.GZFWRITE_STACK_S E <= ARM_STACK_S.
Proof.
  intros E HE. unfold GzPutStmtPS.GZFWRITE_STACK_S, GzWriteS.GZWRITE_STACK_S, ARM_STACK_S in *. lia.
Qed.

Lemma sp45_fw_room_witness : 0 <= GzPutStmtPS.GZFWRITE_STACK_S GzWriteDS.GZERROR_DEPTH_P <= ARM_STACK_S.
Proof. split; apply Z.leb_le; vm_compute; reflexivity. Qed.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

Lemma S45_ENTRY_arm : S_ARM_ENTRY 45 = S45_ENTRY.
Proof. vm_compute. reflexivity. Qed.

Lemma mf_sd_pc45 : forall (d : DS) x, d_pc d <= x <= d_fe d -> mf 0 d (sd_pc d x).
Proof. intros d x R. destruct d; constructor; cbn in *; try reflexivity; try lia; try (exists []; reflexivity). Qed.
Lemma vm_wf_sd_pc45 : forall (d : DS) x, vm_wf d -> d_op_off d <= x <= d_fe d -> vm_wf (sd_pc d x).
Proof. intros d x W R. destruct d. destruct W. constructor; cbn in *; try assumption; lia. Qed.
Lemma dinv_sd_pc45 : forall (d : DS) x, dinv d -> d_op_off d <= x <= d_fe d -> dinv (sd_pc d x).
Proof.
  intros d x DI R. destruct DI as [W L A H0 B I]. constructor.
  - apply vm_wf_sd_pc45; [exact W| exact R].
  - destruct d; exact L.
  - destruct d; exact A.
  - destruct d; exact H0.
  - destruct d; exact B.
  - destruct d; exact I.
Qed.
Lemma sd_pc_h45 : forall (d : DS) x, d_h (sd_pc d x) = d_h d.
Proof. intros d x. destruct d. reflexivity. Qed.
Lemma cells_size_map_C8_45 : forall (l : list word), Z.of_nat (cells_size (map C8 l)) = 8 * Z.of_nat (length l).
Proof.
  induction l as [|x l IH]; [reflexivity|]. cbn [map cells_size length]. rewrite Nat2Z.inj_add, IH. cbn [csize]. lia.
Qed.
Lemma choice_val45 : forall b (n : N), 0 <= b -> Z.of_N (Z.to_N b mod n) = b mod Z.of_N n.
Proof. intros b n B. rewrite N2Z.inj_mod, Z2N.id by lia. reflexivity. Qed.

 
Lemma lfr_fwrite45 : forall garb g a src size nitems,
  GzRunFacts.gz_lfr garb (fun hk => GzPut_m.gzfwrite_m hk g a src size nitems).
Proof.
  intros garb g a src size nitems. unfold GzPut_m.gzfwrite_m.
  GzWriteRunPf.lfrK ltac:(first [apply GzWriteRunPf.lfr_error_h | apply GzWriteRunPf.lfr_write]).
Qed.

Section ArmS45.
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
   
  Variable GZERROR_STACK_S : Z.

  Hypothesis LR_FRAME : LR_FRAME_lawS librep.
  Hypothesis LR_VM : LR_VM_lawS librep.
  Hypothesis LR_KINDS : LR_KINDS_lawS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC librep hp.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawS hp.
  Hypothesis LR_HP_SOME : LR_HP_SOME_lawS hp.
  Hypothesis LR_REFILE_GZ : LR_REFILE_GZ_lawS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC librep.
  Hypothesis LR_ZTINV : LR_ZTINV_lawS librep.
  Hypothesis LR_BLKS : LR_BLKS_lawS librep.
  Hypothesis Z45S : zstepS 45%N = GzPutArmsS.op_gz_fwrite raw_malloc raw_free ps_so set_so_ps
                                    (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.stageD PState bptr)
                                    AddrPS.d_sc_io.
  Hypothesis BK45S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 45%N.
  Hypothesis BKK45S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 45%N.
  Hypothesis HGET0 : hget0_siteS.hget0_siteS_stmt.
  Hypothesis STAGE_IO : stage_siteS_stmt.stage_siteS_io_stmt librep hp.
  Hypothesis FLAG : flag_siteS.P_dsl_flag_S_stmt.
  Hypothesis NOTE : note_siteGS.note_siteGS_stmt.
   
  Hypothesis TW : F_printf_iface.towrite_stmt.
  Hypothesis GZE : GzqStmtPS.gzerror_stmtPS.
   
  Hypothesis GZFWRITE : forall F LA, @GzPutStmtPS.gzfwrite_stmtPS rc GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres
      GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok
      (GzCallConcP.gzc_str_out F LA) GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 GzCallConcP.gzc_rclient
      GzCallConcP.gzc_bmap GzRepsC.gz_defrepC GzRepsC.gz_infrepC GZERROR_STACK_S.
  Hypothesis GZFW_LE : 0 <= GzPutStmtPS.GZFWRITE_STACK_S GZERROR_STACK_S <= ARM_STACK_S.
  Hypothesis GZFW_RUN : GzPutRun.gzfwrite_run_stmt.
   
  Lemma presS_of_munchG45 : forall F (Wp : Z -> Prop) (Wl : list (Z * Z)) (m m' : mem),
    (forall b a, In b (ac_lb F) -> blk_addr b <= a < blk_addr b + blk_size b -> a < ac_sp F - S_DS_FRAME) ->
    GLOBALS_TOP <= ac_sp F - S_DS_FRAME ->
    munch Wl m m' -> wmono psegsS m m' ->
    Forall (fun iv : Z * Z => forall a, fst iv <= a < snd iv -> Wp a /\ ac_sp F - S_DS_FRAME <= a) Wl ->
    presS F Wp m m'.
  Proof.
    intros F Wp Wl m m' KB GT MU WM FW a Ha HC. split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    assert (OUT : forall x, (~ Wp x \/ x < ac_sp F - S_DS_FRAME) -> outside Wl x).
    { intros x Hx. clear MU. induction Wl as [|[l h] Wr IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
      split; [| apply IH; exact F2]. intros R. destruct (F1 x R) as [F1a F1b]. destruct Hx as [Hx|Hx]; [apply Hx; exact F1a| lia]. }
    apply OUT. unfold pclientS in HC.
    destruct HC as [[H1 H2]|[HC|[HC NU]]]; [left; exact H2| right| right].
    - destruct HC as (b & Hb & Hr). exact (KB b a Hb Hr).
    - unfold PRELRO_LO in HC. lia.
  Qed.

  Lemma presS_monoG45 : forall F (W W' : Z -> Prop) (m m' : mem), presS F W m m' -> (forall a, W a -> W' a) -> presS F W' m m'.
  Proof using.
    intros F W W' m m' P H a Ha HC. apply P; [exact Ha|].
    unfold pclientS in *. destruct HC as [[H1 H2]|HC]; [left; split; [exact H1| intros X; apply H2, H, X]| right; exact HC].
  Qed.

  

  Lemma sp45_found_call :
    forall (F : actxS)
      (d : DS)
      (st : PState)
      (s6 : word)
      (s7 : word)
      (s8 : word)
      (s9 : word)
      (s10 : word)
      (s11 : word)
      (sv : list word)
      (loc : list byte)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (m : mem)
      (AOK : @sactx_ok rc F)
      (c : vmc)
      (NB0 : @d_nbits bptr zt zobj d = 0)
      (LSV : @length word sv = 13%nat)
      (FRM : frm0 fc)
      (FSZ : (28 <= 45)%N -> SysState.sysm_file_size (zt_sys (@d_t bptr zt zobj d)) <= SysState.FILE_MAX)
      (GR1 : 1 <= @d_steps bptr zt zobj d)
      (GR2 : forall (i : N) (g : GzStateS.gzst), (i < 16)%N -> @h_p zobj (@nthN (handle zobj) i (@d_h bptr zt zobj d) (@h_empty zobj)) = @Some zobj (ZO_gz g) -> GzBoundS.gz_runU (@d_steps bptr zt zobj d - 1) g)
      (XK : ExitKitP.exit_kitP m)
      (A16 : ac_sp F mod 16 = 0)
      (ALO : @ATOP rc <= ac_lo F)
      (ARS : ac_lo F + ARM_STACK_S <= ac_sp F - S_DS_FRAME)
      (ATR : ac_sp F + S_TR_FRAME <= ac_ab F)
      (AB47 : ac_ab F <= 2 ^ 47)
      (PKC : pk_cfg (ac_k F) = ac_cfg F)
      (slot : N)
      (e : handle zobj)
      (d2 : DS := @sd_pc bptr zt zobj d (if @d_pc bptr zt zobj d <? @d_fe bptr zt zobj d then @d_pc bptr zt zobj d + 1 else @d_pc bptr zt zobj d))
      (pv : Z := @nthN Z slot (pws c) 0)
      (A0R : 0 <= pv < 2 ^ 64)
      (SL : (slot < 16)%N)
      (EE : e = @nthN (handle zobj) slot (@d_h bptr zt zobj d) (@h_empty zobj))
      (HK : @h_kind zobj e = K_GZ)
      (HPN : @h_p zobj e <> @None zobj)
      (P0 : 0 < pv)
      (MF2 : mf 0 d d2)
      (CB2 : Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried)
      (IB12 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB22 : ac_cfg F + @zlength Z (@d_cfg bptr zt zobj d2) <= ac_pay F)
      (IB32 : ac_pay F + @zlength Z (@d_prog bptr zt zobj d2) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (G232 : forall (i : N) (g : GzStateS.gzst), (i < 16)%N -> @h_p zobj (@nthN (handle zobj) i (@d_h bptr zt zobj d2) (@h_empty zobj)) = @Some zobj (ZO_gz g) -> GzBoundS.gz_runU (@d_steps bptr zt zobj d2) g)
      (inb : list Z)
      (d3 : DS)
      (y5 : word)
      (y6 : word)
      (y7 : word)
      (z14 : word)
      (z15 : word)
      (z16 : word)
      (z17 : word)
      (z28 : word)
      (z29 : word)
      (z30 : word)
      (z31 : word)
      (c3 : vmc)
      (MF23 : mf 0 d2 d3)
      (n : Z := @zlength Z inb)
      (ILEN : n <= Z.of_N SC_IO)
      (IBY : @Forall Z (fun b : Z => 0 <= b < 256) inb)
      (CB3 : Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried)
      (IB13 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB23 : ac_cfg F + @zlength Z (@d_cfg bptr zt zobj d3) <= ac_pay F)
      (IB33 : ac_pay F + @zlength Z (@d_prog bptr zt zobj d3) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (G233 : forall (i : N) (g : GzStateS.gzst), (i < 16)%N -> @h_p zobj (@nthN (handle zobj) i (@d_h bptr zt zobj d3) (@h_empty zobj)) = @Some zobj (ZO_gz g) -> GzBoundS.gz_runU (@d_steps bptr zt zobj d3) g)
      (PPOS3 : 0 < ac_pay F)
      (PTOP3 : ac_pay F + @zlength Z (@d_prog bptr zt zobj d3) <= @ATOP rc)
      (E31 : mv_prog c3 = ac_pay F)
      (E32 : mv_prog_len c3 = @zlength Z (@d_prog bptr zt zobj d3))
      (E33 : mv_pc c3 = @d_pc bptr zt zobj d3)
      (E34 : mv_op_off c3 = @d_op_off bptr zt zobj d3)
      (E35 : mv_frame_end c3 = @d_fe bptr zt zobj d3)
      (b : Z := (A26D.u8D d3).1)
      (UB4 : b = u8_val c3 (to_bytes (@d_prog bptr zt zobj d3)))
      (d4 : DS := (A26D.u8D d3).2)
      (c4 : vmc := set_pc c3 (u8_pc c3))
      (CH4 : A26D.choiceD 17 d3 = ((Z.to_N b mod 17)%N, d4))
      (BR : 0 <= b < 256)
      (PC3 : @d_pc bptr zt zobj d3 <= @d_fe bptr zt zobj d3)
      (MF4 : mf 0 d3 (A26D.u8D d3).2)
      (DST4 : @d_steps bptr zt zobj d4 = @d_steps bptr zt zobj d3)
      (KP4 : @d_prog bptr zt zobj d4 = @d_prog bptr zt zobj d3)
      (KC4 : @d_cfg bptr zt zobj d4 = @d_cfg bptr zt zobj d3)
      (KFE4 : @d_fe bptr zt zobj d4 = @d_fe bptr zt zobj d3)
      (KH4 : @d_h bptr zt zobj d4 = @d_h bptr zt zobj d3)
      (KT4 : @d_t bptr zt zobj d4 = @d_t bptr zt zobj d3)
      (KA4 : @d_arena bptr zt zobj d4 = @d_arena bptr zt zobj d3)
      (KB4 : @d_blocks bptr zt zobj d4 = @d_blocks bptr zt zobj d3)
      (KS4 : @d_sched32 bptr zt zobj d4 = @d_sched32 bptr zt zobj d3)
      (KN4 : @d_alloc_n bptr zt zobj d4 = @d_alloc_n bptr zt zobj d3)
      (KOB4 : @d_out_bytes bptr zt zobj d4 = @d_out_bytes bptr zt zobj d3)
      (KOW4 : @d_out_written bptr zt zobj d4 = @d_out_written bptr zt zobj d3)
      (KDG4 : @d_digest bptr zt zobj d4 = @d_digest bptr zt zobj d3)
      (KTE4 : @d_terse bptr zt zobj d4 = @d_terse bptr zt zobj d3)
      (CB4 : Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried)
      (P4 : list byte := to_bytes (@d_prog bptr zt zobj d4))
      (IB14 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB24 : ac_cfg F + @zlength Z (@d_cfg bptr zt zobj d4) <= ac_pay F)
      (IB34 : ac_pay F + @zlength Z (@d_prog bptr zt zobj d4) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (G234 : forall (i : N) (g : GzStateS.gzst), (i < 16)%N -> @h_p zobj (@nthN (handle zobj) i (@d_h bptr zt zobj d4) (@h_empty zobj)) = @Some zobj (ZO_gz g) -> GzBoundS.gz_runU (@d_steps bptr zt zobj d4) g)
      (PPOS4 : 0 < ac_pay F)
      (PTOP4 : ac_pay F + @zlength Z (@d_prog bptr zt zobj d4) <= @ATOP rc)
      (E41 : mv_prog c4 = ac_pay F)
      (E42 : mv_prog_len c4 = @zlength Z (@d_prog bptr zt zobj d4))
      (E43 : mv_pc c4 = @d_pc bptr zt zobj d4)
      (E44 : mv_op_off c4 = @d_op_off bptr zt zobj d4)
      (E45 : mv_frame_end c4 = @d_fe bptr zt zobj d4)
      (EB4 : mv_bits c4 = @d_bits bptr zt zobj d4)
      (ENB4 : mv_nbits c4 = @d_nbits bptr zt zobj d4)
      (wb : bool := (PA_model.flagD d4).1)
      (FV : Z.b2z wb = P_aflag.flag_val c4 (to_bytes (@d_prog bptr zt zobj d4)))
      (d5 : DS := (PA_model.flagD d4).2)
      (MF5 : mf 0 d4 d5)
      (DI5 : dinv d5)
      (m5 : mem)
      (c5 : vmc := P_aflag.flag_vmc c4 P4)
      (DST5 : @d_steps bptr zt zobj d5 = @d_steps bptr zt zobj d4)
      (KP : @d_prog bptr zt zobj d5 = @d_prog bptr zt zobj d4)
      (KC : @d_cfg bptr zt zobj d5 = @d_cfg bptr zt zobj d4)
      (KFE : @d_fe bptr zt zobj d5 = @d_fe bptr zt zobj d4)
      (KH : @d_h bptr zt zobj d5 = @d_h bptr zt zobj d4)
      (KT : @d_t bptr zt zobj d5 = @d_t bptr zt zobj d4)
      (KA : @d_arena bptr zt zobj d5 = @d_arena bptr zt zobj d4)
      (KB : @d_blocks bptr zt zobj d5 = @d_blocks bptr zt zobj d4)
      (KS : @d_sched32 bptr zt zobj d5 = @d_sched32 bptr zt zobj d4)
      (KN : @d_alloc_n bptr zt zobj d5 = @d_alloc_n bptr zt zobj d4)
      (KOB : @d_out_bytes bptr zt zobj d5 = @d_out_bytes bptr zt zobj d4)
      (KOW : @d_out_written bptr zt zobj d5 = @d_out_written bptr zt zobj d4)
      (KDG : @d_digest bptr zt zobj d5 = @d_digest bptr zt zobj d4)
      (KTE : @d_terse bptr zt zobj d5 = @d_terse bptr zt zobj d4)
      (ESC : Z.of_N SC_IO = 32768)
      (SCIO_LO : S_SC_IO + 32769 <= ac_lo F)
      (SV5 : rw_cells psegsS m5 (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (@map word cell C8 sv))
      (LOC5 : rw_cells psegsS m5 (ac_sp F - S_DS_FRAME) [CB 232 loc])
      (PRA5 : presS F (winArmS F) m m5)
      (NR : 0 <= n <= 32768)
      (sz17 : Z := b mod 17)
      (SZR : 0 <= sz17 < 17)
      (PNZ : pv <> 0)
      (PVE : pv = @nthN Z slot (pws c) 0)
      (KH23 : @d_h bptr zt zobj d3 = @d_h bptr zt zobj d2)
      (KT23 : @d_t bptr zt zobj d3 = @d_t bptr zt zobj d2)
      (KA23 : @d_arena bptr zt zobj d3 = @d_arena bptr zt zobj d2)
      (KB23 : @d_blocks bptr zt zobj d3 = @d_blocks bptr zt zobj d2)
      (KN23 : @d_alloc_n bptr zt zobj d3 = @d_alloc_n bptr zt zobj d2)
      (KOB23 : @d_out_bytes bptr zt zobj d3 = @d_out_bytes bptr zt zobj d2)
      (DH2 : @d_h bptr zt zobj d2 = @d_h bptr zt zobj d)
      (DB2 : @d_blocks bptr zt zobj d2 = @d_blocks bptr zt zobj d)
      (DN2 : @d_alloc_n bptr zt zobj d2 = @d_alloc_n bptr zt zobj d)
      (DO2 : @d_out_bytes bptr zt zobj d2 = @d_out_bytes bptr zt zobj d)
      (DS2 : @d_steps bptr zt zobj d2 = @d_steps bptr zt zobj d)
      (DH5 : @d_h bptr zt zobj d5 = @d_h bptr zt zobj d)
      (DB5 : @d_blocks bptr zt zobj d5 = @d_blocks bptr zt zobj d)
      (DN5 : @d_alloc_n bptr zt zobj d5 = @d_alloc_n bptr zt zobj d)
      (DO5 : @d_out_bytes bptr zt zobj d5 = @d_out_bytes bptr zt zobj d)
      (DS5 : @d_steps bptr zt zobj d5 = @d_steps bptr zt zobj d)
      (MH5 : mv_h c5 = mv_h c)
      (PWS5 : pws c5 = pws c)
      (LAc : list block)
      (LBLc : list block)
      (MNLc : @MemInvScNL rc hp F d5 st m5 c5 LAc LBLc (Z_to_bv 64 (zt_errno (@d_t bptr zt zobj d5))))
      (LRc : librep m5 d5 (pws c5) LAc LBLc)
      (HPc : @RHEAP rc st (ac_lb F ++ LAc ++ LBLc) m5)
      (BRKc : Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried)
      (B1c : blk_addr (ac_buf F) <= ac_cfg F)
      (B2c : ac_cfg F + @zlength Z (@d_cfg bptr zt zobj d5) <= ac_pay F)
      (B3c : ac_pay F + @zlength Z (@d_prog bptr zt zobj d5) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (GZBc : forall (i : N) (g : GzStateS.gzst), (i < 16)%N -> @h_p zobj (@nthN (handle zobj) i (@d_h bptr zt zobj d5) (@h_empty zobj)) = @Some zobj (ZO_gz g) -> GzBoundS.gz_runU (@d_steps bptr zt zobj d5) g)
      (KEc : forall e : handle zobj, @In (handle zobj) e (@d_h bptr zt zobj d5) -> (@h_kind zobj e = K_DEF <-> exists (z : zstrm) (ds : deflate_state), @h_p zobj e = @Some zobj (ZO_def z ds)) /\ (@h_kind zobj e = K_INF <-> exists (z : zstrm) (st : inflate_state), @h_p zobj e = @Some zobj (ZO_inf z st)) /\ (@h_kind zobj e = 0 -> @h_p zobj e = @None zobj) /\ (exists pv : Z, hp (@h_p zobj e) pv /\ 0 <= pv < 2 ^ 64) /\ (@h_kind zobj e = K_RAW <-> exists bs : list Z, @h_p zobj e = @Some zobj (ZO_raw bs)) /\ (@h_kind zobj e = K_ZBUF <-> exists bs : list Z, @h_p zobj e = @Some zobj (ZO_zbuf bs)) /\ (@h_kind zobj e = K_GZ <-> exists g : GzStateS.gzst, @h_p zobj e = @Some zobj (ZO_gz g)) /\ (@h_kind zobj e = K_FD <-> exists fd : Z, @h_p zobj e = @Some zobj (ZO_fd fd)))
      (KGc : forall (i : N) (g : GzStateS.gzst), (i < 16)%N -> @h_p zobj (@nthN (handle zobj) i (@d_h bptr zt zobj d5) (@h_empty zobj)) = @Some zobj (ZO_gz g) -> GzStateP.gz_handle_inv psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC m5 (LibBlkMap.bmap (@d_blocks bptr zt zobj d5) LBLc) (@nthN Z i (pws c5) 0) g)
      (EIN : @In (handle zobj) e (@d_h bptr zt zobj d5))
      (KGZ : @h_kind zobj e = K_GZ <-> exists g : GzStateS.gzst, @h_p zobj e = @Some zobj (ZO_gz g))
      (g : GzStateS.gzst)
      (HPG : @h_p zobj e = @Some zobj (ZO_gz g))
      (HPGc : @h_p zobj (@nthN (handle zobj) slot (@d_h bptr zt zobj d5) (@h_empty zobj)) = @Some zobj (ZO_gz g))
      (HPGd : @h_p zobj (@nthN (handle zobj) slot (@d_h bptr zt zobj d) (@h_empty zobj)) = @Some zobj (ZO_gz g))
      (HINVc : GzStateP.gz_handle_inv psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC m5 (LibBlkMap.bmap (@d_blocks bptr zt zobj d5) LBLc) pv g)
      (PTR : 0 < pv /\ pv mod 8 = 0)
      (ROOMc : arm_room d5)
      (PERMc : @Permutation N (@map (N * (bptr * Z)) N (@fst N (bptr * Z)) (@d_blocks bptr zt zobj d5)) (Spec.DslSpec.LibInvD.slots_blks (@d_h bptr zt zobj d5)))
      (LBLRc : LibBlkMap.lbl_rel (@d_blocks bptr zt zobj d5) LBLc)
      (NDc : @List.NoDup N (@map (N * (bptr * Z)) N (@fst N (bptr * Z)) (@d_blocks bptr zt zobj d5)))
      (GIH : GzStateP.gz_in_heap (LibBlkMap.bmap (@d_blocks bptr zt zobj d5) LBLc) g ([] ++ LBLc))
      (RUNg : GzBoundS.gz_runU (@d_steps bptr zt zobj d - 1) g)
      (STPc : 0 <= @d_steps bptr zt zobj d5 <= @d_budget bptr zt zobj d5)
      (BUDc : 0 <= @d_budget bptr zt zobj d5 <= @d_step_max bptr zt zobj d5)
      (SMXc : @d_step_max bptr zt zobj d5 = 1024 \/ @d_step_max bptr zt zobj d5 = 4096 \/ @d_step_max bptr zt zobj d5 = 16384 \/ @d_step_max bptr zt zobj d5 = 65536)
      (SUM62 : GzBoundS.gz_sum g < 2 ^ 62)
      (szA : Z := if wb then 4294967297 else sz17)
      (ni17 : Z := if sz17 =? 0 then n else n / sz17)
      (niA : Z := if wb then 4294967296 else ni17)
      (EA1 : (if Z.b2z wb =? 0 then sz17 else 4294967297) = szA)
      (EA2 : (if Z.b2z wb =? 0 then ni17 else 4294967296) = niA)
      (NID : 0 <= ni17 <= n)
      (SZA : 0 <= szA < 2 ^ 64)
      (NIA : 0 <= niA < 2 ^ 64)
      (DJ : szA = 0 \/ 2 ^ 64 <= szA * niA \/ szA * niA < 2 ^ 31)
      (LEN : 0 < szA * niA < 2 ^ 31 -> szA * niA <= n)
      (INC : 0 <= GzPutRun.gzfwrite_inc szA niA <= 32768)
      (WOKW : GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWriteRun.gz_wokw g)
      (SRCR : 0 < szA * niA < 2 ^ 31 -> szA * niA <= GzWrite_m.zlen inb /\ GzWrite_m.byte_list inb)
      (RUNS : @GzRunS.gz_runS (Z * GzStateS.gzst) 8 8 ZHooksD.G0 (fun hk : ZHooksS.gzhooks ZHooksS.zgS => @GzPut_m.gzfwrite_m ZHooksS.zgS hk g S45_SC_IO inb szA niA) (GzStateS.gz_blks g) (fun (r : Z * GzStateS.gzst) (kept : list N) => (GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWriteRun.wrel g r kept) /\ (GzStateS.gz_mode g <> GzStateS.GZ_WRITE -> r = (0, g) /\ @Permutation N (GzStateS.gz_blks g) kept) /\ 0 <= r.1 <= niA /\ (GzStateS.gz_posbound g -> GzStateS.gz_u32 (GzStateS.gz_have g) -> GzStateS.gz_pos g + GzStateS.gz_skip g + GzStateS.gz_have g + GzPutRun.gzfwrite_inc szA niA <= GzStateS.GZ_OFF_MAX -> GzStateS.gz_posbound r.2)))
      (RUNL : @GzRunFacts.gz_runL (Z * GzStateS.gzst) 8 8 ZHooksD.G0 (fun hk : ZHooksS.gzhooks ZHooksS.zgS => @GzPut_m.gzfwrite_m ZHooksS.zgS hk g S45_SC_IO inb szA niA) (GzStateS.gz_blks g) (fun (r : Z * GzStateS.gzst) (kept : list N) => (GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWriteRun.wrel g r kept) /\ (GzStateS.gz_mode g <> GzStateS.GZ_WRITE -> r = (0, g) /\ @Permutation N (GzStateS.gz_blks g) kept) /\ 0 <= r.1 <= niA /\ (GzStateS.gz_posbound g -> GzStateS.gz_u32 (GzStateS.gz_have g) -> GzStateS.gz_pos g + GzStateS.gz_skip g + GzStateS.gz_have g + GzPutRun.gzfwrite_inc szA niA <= GzStateS.GZ_OFF_MAX -> GzStateS.gz_posbound r.2)))
      (SWFc : SysState.sys_wf (zt_sys (@d_t bptr zt zobj d5)))
      (a0' : Z * GzStateS.gzst)
      (gh' : ZHooksS.zgS)
      (EQR : @GzPut_m.gzfwrite_m ZHooksS.zgS (ZHooksS.hooksS ZHooksD.G0) g S45_SC_IO inb szA niA (@ZHooksS.gs0 bptr d5) = @Prog.MRet (Z * GzStateS.gzst * ZHooksS.zgS) (a0', gh'))
      (S32R : ZHooksS.gs_sched32 gh' = ZHooksS.gs_sched32 (@ZHooksS.gs0 bptr d5))
      (CFGR : ZHooksS.gs_cfg gh' = ZHooksS.gs_cfg (@ZHooksS.gs0 bptr d5))
      (TKS : ZHooksS.gs_tick gh' = @d_alloc_n bptr zt zobj d5 + Z.of_nat (GzRunS.gz_ntick (ZHooksS.gs_log gh')))
      (NTR : Z.of_nat (GzRunS.gz_ntick (ZHooksS.gs_log gh')) <= 8)
      (PKR : GzRunS.gz_peak 0 (@rev ZHooksD.zev (ZHooksS.gs_log gh')) <= 8)
      (RR : (GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWriteRun.wrel g a0' (GzRunS.gz_kept (GzStateS.gz_blks g) (@rev ZHooksD.zev (ZHooksS.gs_log gh')))) /\ (GzStateS.gz_mode g <> GzStateS.GZ_WRITE -> a0' = (0, g) /\ @Permutation N (GzStateS.gz_blks g) (GzRunS.gz_kept (GzStateS.gz_blks g) (@rev ZHooksD.zev (ZHooksS.gs_log gh')))) /\ 0 <= a0'.1 <= niA /\ (GzStateS.gz_posbound g -> GzStateS.gz_u32 (GzStateS.gz_have g) -> GzStateS.gz_pos g + GzStateS.gz_skip g + GzStateS.gz_have g + GzPutRun.gzfwrite_inc szA niA <= GzStateS.GZ_OFF_MAX -> GzStateS.gz_posbound a0'.2))
      (ANc : 0 <= @d_alloc_n bptr zt zobj d5 < 2 ^ 31)
      (EN : n = Z.of_nat (@length Z inb))
      (SPR : ac_lo F + (GzPutStmtPS.GZFWRITE_STACK_S GZERROR_STACK_S) <= ac_sp F - S_DS_FRAME)
      (SP16 : (ac_sp F - S_DS_FRAME) mod 16 = 0)
      (XIN : forall a : Z, GzStateP.gzfp (LibBlkMap.bmap (@d_blocks bptr zt zobj d5) LBLc) pv g a -> in_block LBLc a)
      (IOB5 : bytes_at psegsS m5 S_SC_IO (to_bytes inb))
      (NOTFP : forall x : Z, S_SC_IO <= x < S_SC_IO + 32768 -> ~ GzStateP.gzfp (LibBlkMap.bmap (@d_blocks bptr zt zobj d5) LBLc) pv g x)
      (SCP : 0 < S_SC_IO /\ S_SC_IO + 32768 < 2 ^ 64),
    @implM PState psegsS (Z * DS) ((' (r, g') <- @ZHooksS.zliftS PState bptr raw_malloc raw_free (Z * GzStateS.gzst) ZHooksD.G0 (fun hk : ZHooksS.gzhooks ZHooksS.zgS => @GzPut_m.gzfwrite_m ZHooksS.zgS hk g AddrPS.d_sc_io inb szA niA);; @GzPutArmsS.gz_hstore PState bptr slot K_GZ (ZO_gz g') (@h_n zobj e);;; @znote PState bptr ps_so set_so_ps (s (String.String (Ascii.Ascii true true true false false true true false) (String.String (Ascii.Ascii false true false true true true true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii false true true false false true true false) (String.String (Ascii.Ascii true true true false true true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true false false true true true false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true false true true true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))))))))))))) ++ udecZ sz17 ++ s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))) ++ udecZ ni17 ++ s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii false true true false true true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))) ++ sdecZ (if wb then 1 else 0) ++ s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))) ++ udecZ r ++ s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))) ++ sdecZ (GzPutArmsS.gz_errS g') ++ [10]);;; @ret PState bptr zt zobj Z (if (r =? 0) && (wb || negb (sz17 =? 0) && negb (ni17 =? 0)) then DSL_LIBERR else DSL_OK)) d5) st (@arm_postS rc librep hp F 45 d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) (MS (mkR (Z_to_bv 64 S45_RET_FWRITE) (Z_to_bv 64 (ac_sp F - S_DS_FRAME)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) y5 y6 y7 (Z_to_bv 64 (ac_sp F + S_V_OFF)) (Z_to_bv 64 2) (Z_to_bv 64 S45_SC_IO) (Z_to_bv 64 szA) (Z_to_bv 64 niA) (Z_to_bv 64 pv) z14 z15 z16 z17 (Z_to_bv 64 pv) (Z_to_bv 64 ni17) (Z_to_bv 64 (Z.b2z wb)) (Z_to_bv 64 sz17) (Z_to_bv 64 (Z.b2z (0 <? sz17))) s7 s8 s9 s10 s11 z28 z29 z30 z31) FR (Z_to_bv 64 AddrPS.f_gzfwrite) fc (@None word) m5 (seg_rom psegsS)).
  Proof.
    intros F d st s6 s7 s8 s9 s10 s11 sv loc FR fc m AOK c NB0 LSV FRM FSZ GR1 GR2 XK A16 ALO ARS ATR AB47 PKC slot e d2 pv A0R SL EE HK HPN P0 MF2 CB2 IB12 IB22 IB32 G232 inb d3 y5 y6 y7 z14 z15 z16 z17 z28 z29 z30 z31 c3 MF23 n ILEN IBY CB3 IB13 IB23 IB33 G233 PPOS3 PTOP3 E31 E32 E33 E34 E35 b UB4 d4 c4 CH4 BR PC3 MF4 DST4 KP4 KC4 KFE4 KH4 KT4 KA4 KB4 KS4 KN4 KOB4 KOW4 KDG4 KTE4 CB4 P4 IB14 IB24 IB34 G234 PPOS4 PTOP4 E41 E42 E43 E44 E45 EB4 ENB4 wb FV d5 MF5 DI5 m5 c5 DST5 KP KC KFE KH KT KA KB KS KN KOB KOW KDG KTE ESC SCIO_LO SV5 LOC5 PRA5 NR sz17 SZR PNZ PVE KH23 KT23 KA23 KB23 KN23 KOB23 DH2 DB2 DN2 DO2 DS2 DH5 DB5 DN5 DO5 DS5 MH5 PWS5 LAc LBLc MNLc LRc HPc BRKc B1c B2c B3c GZBc KEc KGc EIN KGZ g HPG HPGc HPGd HINVc PTR ROOMc PERMc LBLRc NDc GIH RUNg STPc BUDc SMXc SUM62 szA ni17 niA EA1 EA2 NID SZA NIA DJ LEN INC WOKW SRCR RUNS RUNL SWFc a0' gh' EQR S32R CFGR TKS NTR PKR RR ANc EN SPR SP16 XIN IOB5 NOTFP SCP.
      

      eapply implMD_bind.
      { eapply (ZliftSExitErrnoP.zliftS_exit_implM_errno _ _ ZHooksD.G0 _ d5 a0' gh' st _ _ EQR).
        eapply (ZliftSRefileP.zliftS_refile raw_malloc raw_free _ _ ZHooksD.G0 _ snd _ 8 8 d5 slot g st _ _ RUNL).
        - intros a kept (RW & RN & _). destruct (Z.eq_dec (GzStateS.gz_mode g) GzStateS.GZ_WRITE) as [WM|WM].
          + exact (proj1 (proj2 (RW WM))).
          + destruct (RN WM) as [-> P]. exact P.
        - exact SWFc.
        - exact HPGc.
        - exact PERMc.
        - exact NDc.
        - exact (proj1 (di_ids _ DI5)).
        - lia.
        - destruct ROOMc as (_ & RM42 & _). unfold ARM_TICKS_MAX in RM42. lia.
        -  
          lazymatch goal with
          | |- Monad.implM _ _ _ _ (MS (mkR ?w1 ?w2 ?w3 ?w4 ?w5 ?w6 ?w7 ?w8 ?w9 ?w10 ?w11 ?w12 ?w13 ?w14 ?w15 ?w16 ?w17 ?w18
                                          ?w19 ?w20 ?w21 ?w22 ?w23 ?w24 ?w25 ?w26 ?w27 ?w28 ?w29 ?w30 ?w31) _ _ _ _ _ _) =>
              eapply (GZFWRITE F LAc w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24
                        w25 w26 w27 w28 w29 w30 w31 FR fc m5 st d5 (ac_lb F ++ LAc) LBLc pv g S45_SC_IO szA niA inb
                        (ac_lo F) (ac_ab F))
          end.
          + apply unsigned_lit. exact A0R.
          + exact (proj1 PTR).
          + apply unsigned_lit. change S45_SC_IO with S_SC_IO. clear - SCP. lia.
          + apply unsigned_lit. exact SZA.
          + apply unsigned_lit. exact NIA.
          + exact (proj1 HINVc).
          + exact GIH.
          + exact (proj2 (proj2 HINVc)).
          + intros RM. exact (proj1 (proj1 (proj2 HINVc) RM)).
          + unfold GzStateS.GZ_OFF_MAX. unfold GzBoundS.gz_sum in SUM62.
            first [ (clear - SUM62 INC; lia) | (match goal with |- ?G => idtac "SP45_OFF" G end; lia) ].
          + exact DJ.
          + intros PS. pose proof (LEN PS) as LN. change S45_SC_IO with S_SC_IO.
            assert (LN2 : 0 < szA * niA <= 32768) by (clear - PS LN NR; lia).
            split; [exact IOB5|]. split; [exact IBY|]. split; [rewrite <- EN; exact LN|].
             
            split; [split; [apply GzPutArmSitesP.scio_kept_P; first [ (clear - NR EN; lia) | (clear - LN2; lia) ]
                           | intros x Hx; apply NOTFP; first [ (clear - Hx NR EN; lia) | (clear - Hx LN2; lia) ]]|].
            assert (E63 : Z.ltb (S_SC_IO + 2 ^ 31) (2 ^ 63) = true) by (vm_compute; reflexivity).
            apply Z.ltb_lt in E63. clear - E63 PS; lia.
          +  
            intros _. change S45_SC_IO with S_SC_IO. exact (proj1 SCP).
          + split; [intros m' MI'; exact (GzPutArmSitesP.sizet_cstr F LAc m' MI')| intros LBs sp'; apply GzPutArmSitesP.sizet_kept_ro].
          + eapply (GzArmCallP.minv_gz_call_pre librep hp F d5 st m5 c5 LAc LBLc (ac_sp F - S_DS_FRAME)
                      (GzPutStmtPS.GZFWRITE_STACK_S GZERROR_STACK_S) GzPutStmtPS.GZFWRITE_TICKS_S);
              first [ exact AOK | exact MNLc | exact LRc | exact LR_BLKS | exact DI5 | exact ROOMc | exact FRM
                    | exact (GzPutArmSitesP.loc_presS F m m5 XK PRA5)
                    | exact SPR | exact SP16
                    | (unfold GzArmCallP.gzarm_sp; apply Z.le_refl)
                    | (apply Z.leb_le; vm_compute; reflexivity)
                    | (split; apply Z.leb_le; vm_compute; reflexivity)
                    | (vm_compute; reflexivity)
                    | (match goal with |- ?G => idtac "SP45_PRE_LIA" G end; lia)
                    | (match goal with |- ?G => idtac "SP45_PRE_LEFT" G end; fail 1) ]. }
      cbv beta. intros [r g'] d6 st6 ms6 ((PO6 & RF6) & EA6 & ZX6 & AN6 & SO6 & ZE6).
      cbn [fst snd] in EA6, ZX6, AN6, RF6, ZE6.
      unfold GzPutStmtPS.gzput_post in PO6. cbv beta iota in PO6.
      destruct PO6 as (q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & q8 & q9 & q10 & q11 & q12 & q13 & F6 & fc6 & m6 & LBL6
                       & -> & POST6 & LK6 & GZR6 & GIH6 & HW6 & HR6).
       
      pose proof EQR as EQ6. rewrite <- EA6 in EQ6.
      pose proof HINVc as ((pa7 & ma7 & ia7 & oa7 & nx7 & st7 & jk7 & hw7 & ef7 & rs7 & fn7 & ni7 & no7 & ao7 & pd17 & pd27
                            & zr17 & zr27 & BI4 & _ & _ & _ & _ & _ & RG4 & _) & _).
      destruct (GzWriteGrowthPf.gzfwrite_growth g S45_SC_IO inb szA niA (ZHooksS.gs0 d5) gh' r g' WOKW SZA NIA DJ SRCR (proj1 RG4) (proj1 RUNg)
                  ltac:(clear - SUM62 INC; unfold GzBoundS.GZ_OFF_MAX; lia) SWFc EQ6) as (LOWg' & SUMg' & MODEg').
       
      assert (HR6c : GzStateS.gz_mode g' = GzStateS.GZ_READ ->
                     GzRepsC.gz_rhinvC m6 (LibBlkMap.bmap (d_blocks d6) LBL6) pv g').
      { intros RM6. split; [exact (HR6 RM6)|].
        assert (RMg : GzStateS.gz_mode g = GzStateS.GZ_READ) by (rewrite <- MODEg'; exact RM6).
        assert (NWg : GzStateS.gz_mode g <> GzStateS.GZ_WRITE)
          by (intros WM; rewrite RMg in WM; vm_compute in WM; discriminate WM).
        pose proof RR as RR6. rewrite <- EA6 in RR6. destruct RR6 as (_ & RN6 & _).
        destruct (RN6 NWg) as [EQg _]. injection EQg as _ EQg'. rewrite EQg'.
        exact (proj2 (proj1 (proj2 HINVc) RMg)). }
       
      assert (AN69 : d_alloc_n d5 <= d_alloc_n d6 <= d_alloc_n d5 + 8 /\ d_alloc_n d6 < 2^31).
      { rewrite AN6, TKS.
        destruct ROOMc as (_ & RM42 & _). unfold ARM_TICKS_MAX in RM42.
        first [ (clear - RM42 ANc NTR; lia) | (idtac "SP45_SLOW_AN69"; lia) ]. }
      assert (AN6R : 0 <= d_alloc_n d6 < 2^31) by (clear - AN69 ANc; lia).
       
      destruct (GzArmCallPf.minv_of_gz_call_post hp F d5 d6 st st6 m5 m6 c5 LAc LBLc LBL6
                  (GzStateP.gzfp (LibBlkMap.bmap (d_blocks d5) LBLc) pv g) (ac_sp F - S_DS_FRAME) fc6 AOK
                  ltac:(unfold GzArmCallP.gzarm_sp; unfold ARM_STACK_S, S_DS_FRAME in *; lia) MNLc POST6 XIN ZX6 AN6R SO6)
        as (MNL6 & PRS6 & MAG6 & FRM6 & NDB6 & IDS6).
      pose proof MNL6 as (V6 & REL6 & WF6 & CH6 & SCR6 & HP6 & BRK6 & AEF6 & SO6' & PAY6 & CFG6 & B16 & B26 & B36 & ERR6
                          & SOP6 & PRE6 & SYS6 & SB6 & MEMI6 & ST6 & AUX6 & GZB6).
      lazymatch type of GZB6 with _ /\ _ => destruct GZB6 as [GZB6 ASTR6] | _ => idtac end.
      rewrite (ret_pc_even S45_RET_FWRITE) by (unfold S45_RET_FWRITE; cbn; lia).
       
      unfold GzPutArmsS.gz_hstore.
      apply PA_fr_lib.implMD_modify_bind. cbv beta.
      set (d7 := sd_h d6 (set_nthN slot (d_h d6) {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n e |})) in *.
       
      assert (LOC6 : rw_cells psegsS m6 (ac_sp F - S_DS_FRAME) [CB 232 loc]).
      { eapply (DrvAgree.rw_cells_magree psegsS _ m5 m6); [exact MAG6| exact LOC5|].
        cbn [cells_size csize]. intros a Ha. lia. }
      destruct (locals_C4 psegsS m6 _ loc LOC6) as (lx & ly & lw & Llx & Lly & SPL6).
      assert (CW6 : rw_cells psegsS m6 (ac_sp F - S_DS_FRAME + 112) [C4 lw]).
      { pose proof (GzqRepCellsP.rw_cells_slice psegsS m6 _ _ 1 1 SPL6) as X. cbn in X. exact X. }
       
      assert (HINV6 : GzStateP.gz_handle_inv psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC
                        m6 (LibBlkMap.bmap (d_blocks d6) LBL6) pv g')
        by (split; [exact GZR6| split; [exact HR6c| exact HW6]]).
      destruct (GzqLocalsP.gzrep_gzerror_cells psegsS _ _ m6 _ pv g' GZR6 ltac:(lia)) as (msg & GEC6).
      assert (MODE6 : GzqLeaf.gz_mode_ok (GzStateS.gz_mode g') = true).
      { destruct GZR6 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                          & _ & _ & _ & _ & _ & _ & _ & _ & _ & MD & _).
        unfold GzqLeaf.gz_mode_ok. destruct MD as [-> | ->]; [reflexivity| apply orb_true_r]. }
       
      assert (PHI : pv + 248 <= ac_sp F - S_DS_FRAME + 112).
      { destruct GZR6 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                          & BI & _). destruct BI as (k & Lk & Ak & Sk).
        pose proof (LibBlkMap.bmap_In _ _ _ _ Lk) as KIN.
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP6
                      (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror KIN))))) as (R1 & R2 & R3 & R4 & _).
        pose proof ATOP_lo as ATL.
        first [ (clear - R1 R2 R3 R4 Ak Sk ATL A16 ALO ARS ATR AB47 SPR; unfold ARM_STACK_S, S_DS_FRAME in *; lia)
              | (idtac "SP45_SLOW_PHI"; unfold ARM_STACK_S, S_DS_FRAME in *; lia) ]. }
       
      assert (RCR : 0 <= r < 2^64).
      { rewrite <- EA6 in RR. cbn [fst] in RR. destruct RR as (_ & _ & R1). clear - R1 NIA. lia. }
       
      apply PA_fr_lib.implM_prefix'.
      eapply (s_a45_d2 _ (ac_sp F - S_DS_FRAME) r (Z.b2z wb) lw m6 F6 fc6);
        [pose proof ATOP_lo as ATL0; unfold ARM_STACK_S, S_DS_FRAME in *; lia| pose proof ATOP_hi as ATH0; pose proof ATOP_lo as ATL0; unfold ARM_STACK_S, S_TR_FRAME, S_DS_FRAME in *; lia| exact RCR| destruct wb; cbn; lia| exact MEMI6| exact CW6|].
      intros m7 CW7 MU7 WM7 MI7.
      assert (GEC7 : GzqLeaf.gzerror_cells psegsS m7 pv (GzStateS.gz_mode g') (GzStateS.gz_err g') msg).
      { destruct GEC6 as (G1 & G2 & G3 & G4 & G5 & C1 & C2 & C3).
        split; [exact G1|]. split; [exact G2|]. split; [exact G3|]. split; [exact G4|]. split; [exact G5|].
        split; [eapply (rw_cells_transport psegsS); [exact C1| exact MU7| exact WM7| cbn [disjoint_from cells_size csize]; lia]|].
        split; [eapply (rw_cells_transport psegsS); [exact C2| exact MU7| exact WM7| cbn [disjoint_from cells_size csize]; lia]|].
        eapply (rw_cells_transport psegsS); [exact C3| exact MU7| exact WM7| cbn [disjoint_from cells_size csize]; lia]. }
      eapply (GZE _ pv (ac_sp F - S_DS_FRAME + 112) (GzStateS.gz_mode g') (GzStateS.gz_err g') msg
                m7 F6 fc6).
      { exact MI7. }
      { right. exact GEC7. }
      { right. pose proof ATOP_lo as ATL. pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
        split; [first [ (clear - ATL AR A16 ALO ARS ATR AB47 SPR SP16; unfold ARM_STACK_S, S_DS_FRAME in *; lia)
                      | (idtac "SP45_SLOW_GE1"; unfold ARM_STACK_S, S_DS_FRAME in *; lia) ]|].
        split; [first [ (clear - ATL AR A16 ALO ARS ATR AB47 SPR SP16; unfold S_DS_FRAME, S_TR_FRAME in *; lia)
                      | (idtac "SP45_SLOW_GE2"; unfold S_DS_FRAME, S_TR_FRAME in *; lia) ]|].
        split; [exists (Z_to_bv 64 0); exact CW7| right; first [ (clear - PHI; lia) | (idtac "SP45_SLOW_GE4"; lia) ]]. }
      { intros e11 e12 e13 NS. exfalso. unfold GzqLeaf.gzerror_stores in NS. rewrite MODE6 in NS.
        rewrite (proj2 (Z.eqb_neq pv 0)) in NS by (clear - PTR; lia).
        rewrite (proj2 (Z.eqb_neq (ac_sp F - S_DS_FRAME + 112) 0)) in NS
          by (pose proof ATOP_lo as ATL; clear - PHI PTR; lia).
        cbn in NS. discriminate NS. }
      intros m8 e11 e12 e13 STO CE8 MU8 WM8 MI8.
       
      rewrite (ret_pc_even S45_RET_GZERR) by (unfold S45_RET_GZERR; cbn; lia).
      pose proof GEC7 as (_ & _ & _ & ER7 & _). unfold GzStateS.gz_s32 in ER7.
      eapply (s_a45_d3 _ (ac_sp F - S_DS_FRAME) (GzStateS.gz_err g')); [pose proof ATOP_lo as ATL0; unfold ARM_STACK_S, S_DS_FRAME in *; lia| pose proof ATOP_hi as ATH0; pose proof ATOP_lo as ATL0; unfold ARM_STACK_S, S_TR_FRAME, S_DS_FRAME in *; lia| exact ER7| exact CE8|].
      apply evt_done.
       
      assert (MCI8 : MemInvSc librep hp F d7 st6 m8 c5).
      {  
        destruct (zlift_exit_fields38 d5 d6 ZX6) as (XH6 & XA6 & XS6 & XT6).
         
        pose proof RF6 as RF6c. destruct RF6 as (FR7 & nb & FINC & DB6 & DH6r & PERM7 & NDB6r & NBF).
        pose proof POST6 as ((_ & _ & _ & _ & LBR6 & _) & _).
        assert (NDL6 : List.NoDup (map blk_id LBL6)).
        { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP6) as ND. rewrite !map_app in ND.
          apply NoDup_app_remove_l in ND. apply NoDup_app_remove_l in ND. exact ND. }
        assert (LKEEP : ZliftSRefileP.gz_lkeep d5 d6 LBLc LBL6) by exact LK6.    
        destruct (ZliftSRefileP.refile_lbl d5 d6 FR7 nb LBLc LBL6 DB6 LBLRc LBR6 NDc NDB6r NDL6 LKEEP) as (NL & ELBL & LRNL).
         
        assert (PV5 : pv = nthN slot (pws c5) 0) by (rewrite PWS5; exact PVE).
        pose proof POST6 as POST6c. rewrite PV5 in POST6c.
        pose proof BI4 as BI4c. try rewrite PV5 in BI4c.
        destruct (GzRefileMachS.refile_mach hp F d5 d6 st st6 m5 m6 c5 LAc LBLc LBL6 (ac_sp F - S_DS_FRAME) fc6 slot g g' 8
                    AOK ltac:(unfold GzArmCallP.gzarm_sp; unfold ARM_STACK_S, S_DS_FRAME in *; lia) MNLc POST6c SL HPGc
                    BI4c PERMc NDc LBLRc RF6c) as (M2 & M3).
         
        assert (DH7 : d_h d7 = set_nthN slot (d_h d5)
                        {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n (nthN slot (d_h d5) h_empty) |}).
        { change (d_h d7) with (set_nthN slot (d_h d6) {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n e |}).
          rewrite XH6, DH5, <- EE. reflexivity. }
         
        assert (LR7 : librep m6 d7 (pws c5) LAc LBL6).
        { pose proof (LR_ZTINV _ _ _ _ _ LRc) as ZTI4.
          pose proof ZTI4 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & GSM4 & ER4).
          eapply (LR_REFILE_GZ m5 m6 d5 d7 (pws c5) LAc LBLc LBL6 slot g g' (DslZlibS.zt_sys (d_t d6))
                    (DslZlibS.zt_errno (d_t d6)) FR7 nb NL);
            [ exact LRc | exact SL | exact HPGc | exact DH7 | exact XT6 | exact XA6 | exact FINC | exact DB6 | exact ELBL
            | exact LRNL | exact NDc | exact NDB6r | (rewrite DH7; exact PERM7) | idtac | (rewrite <- PV5; exact HINV6) | exact M2
            | exact M3 ].
          eapply (ztinv_refileU d5 d7 slot _ (DslZlibS.zt_sys (d_t d6)) (DslZlibS.zt_errno (d_t d6)) ZTI4 XT6 DH7).
          - intros z ds E. cbn in E. discriminate E.
          - intros z s0 E. cbn in E. discriminate E.
          - intros g0 E. cbn in E. injection E as <-. cbn [h_n]. rewrite MODEg', DH5, <- EE. exact (GSM4 e g EIN HPG).
          -  
            refine (eq_ind_r GzRdErrno.erange (GzWrErrno.gzfwrite_m_errno ZHooksD.G0 _ _ _ _ _ (ZHooksS.gs0 d5) _ gh' _ EQR) ZE6).
            exact ER4. }
         
        assert (E6x : nth (N.to_nat slot) (d_h d6) h_empty = e).
        { rewrite XH6, DH5, <- nthN_nth. symmetry. exact EE. }
        assert (HS7 : hs_rel hp (set_nthN slot (d_h d6) {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n e |})
                        (mv_h c5)).
        { assert (HS6 : hs_rel hp (d_h d6) (mv_h c5)) by (clear - REL6; unfold vm_rel in REL6; tauto).
          rewrite set_nthN_set_nth. apply (hs_rel_set_nth38 hp _ _ _ _ h_empty HS6).
          rewrite E6x. intros [[k7 p7] n7] (Hk & Hp & Hr & Hn). unfold h_rel. cbn [h_kind h_p h_n].
          rewrite HPG in Hp. pose proof (LR_HP_NZ _ _ Hp) as PNZ7.
          split; [rewrite Hk; exact HK|]. split; [apply LR_HP_SOME; lia|]. split; [exact Hr | exact Hn]. }
        assert (WF7 : vm_wf d7).
        { apply vm_wf_sd_h38;
            [exact WF6 | rewrite set_nthN_set_nth, set_nth_length38; exact (vw_h_len _ WF6) |].
          pose proof (vw_h _ WF6) as FH6. rewrite set_nthN_set_nth. apply Forall_forall. intros x Hx.
          destruct (In_set_nth38 _ _ _ _ Hx) as [->|Hx'].
          - assert (EIN6 : In e (d_h d6)) by (rewrite XH6; exact EIN).
            pose proof (proj1 (Forall_forall _ _) FH6 e EIN6) as (K1 & N1). cbn [h_kind h_n]. rewrite <- HK.
            split; [exact K1 | exact N1].
          - exact (proj1 (Forall_forall _ _) FH6 x Hx'). }
        assert (REL7 : vm_rel hp (ac_pay F) (ac_cfg F) d7 c5) by (apply vm_rel_sd_h38; [exact REL6 | exact HS7]).
         
        assert (GZB7 : forall i g0, (i < 16)%N -> h_p (nthN i (d_h d7) h_empty) = Some (ZO_gz g0) ->
                         GzBoundS.gz_runU (d_steps d7) g0).
        { intros i g0 Hi Hg. change (d_steps d7) with (d_steps d6).
          change (d_h d7) with (set_nthN slot (d_h d6) {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n e |}) in Hg.
          rewrite nthN_nth, set_nthN_set_nth in Hg.
          destruct (N.eq_dec i slot) as [->|NEi].
          - rewrite nth_set_nth_same in Hg by (rewrite (vw_h_len _ WF6); lia).
            cbn in Hg. injection Hg as <-. rewrite XS6, DS5.
            replace (d_steps d) with (d_steps d - 1 + 1) by lia.
            apply (GzBoundS_proof.gz_runU_step (d_steps d - 1) g g');
              [ first [ (clear - STPc DS5 GR1; lia) | (idtac "SP45_SLOW_RS1"; lia) ]
              | exact RUNg| exact LOWg'
              | unfold GzBoundS.GZ_STEP; first [ (clear - SUMg' INC; lia) | (idtac "SP45_SLOW_RS2"; lia) ] ].
          - rewrite nth_set_nth_other in Hg by (clear - NEi; lia).
            rewrite <- nthN_nth in Hg. exact (GZB6 i g0 Hi Hg). }
        assert (MNL7 : MemInvScNL hp F d7 st6 m6 c5 LAc LBL6 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d7)))).
        { split; [exact V6|]. split; [exact REL7|]. split; [exact WF7|]. split; [exact CH6|]. split; [exact SCR6|].
          split; [exact HP6|]. split; [exact BRK6|]. split; [exact AEF6|]. split; [exact SO6'|]. split; [exact PAY6|].
          split; [exact CFG6|]. split; [exact B16|]. split; [exact B26|]. split; [exact B36|]. split; [exact ERR6|].
          split; [exact SOP6|]. split; [exact PRE6|]. split; [exact SYS6|]. split; [exact SB6|]. split; [exact MEMI6|].
          split; [exact ST6|]. split; [exact AUX6 | first [ exact GZB7 | split; [ exact GZB7 | exact ASTR6 ] ] ]. }
        assert (MCI6 : MemInvSc librep hp F d7 st6 m6 c5).
        { apply (proj2 (MemInvSc_NL librep hp F d7 st6 m6 c5)). exists LAc, LBL6. split; [exact MNL7 | exact LR7]. }
         
        replace (ac_sp F - S_DS_FRAME + 112 + 4) with (ac_sp F - S_DS_FRAME + 116) in MU8 by lia.
        assert (MU68 : munch [(ac_sp F - S_DS_FRAME + 112, ac_sp F - S_DS_FRAME + 116)] m6 m8)
          by (eapply munch_trans; [exact MU7 | exact MU8]).
        assert (WM68 : wmono psegsS m6 m8) by (eapply wmono_trans; [exact WM7 | exact WM8]).
        assert (ST8 : stk psegsS m8 (ac_lo F) (ac_sp F)).
        { destruct (stk_split psegsS m6 (ac_lo F) (ac_sp F - S_DS_FRAME + 112) (ac_sp F) ST6
                      ltac:(unfold ARM_STACK_S, S_DS_FRAME in *; lia)) as [SA8 SB8].
          destruct (stk_split psegsS m6 (ac_sp F - S_DS_FRAME + 112) (ac_sp F - S_DS_FRAME + 116) (ac_sp F) SB8
                      ltac:(unfold ARM_STACK_S, S_DS_FRAME in *; lia)) as [_ SC8].
          pose proof (stk_of_rw_cells psegsS m8 _ _ CE8) as SM8. rewrite cells_size_C4_38 in SM8.
          replace (ac_sp F - S_DS_FRAME + 112 + 4) with (ac_sp F - S_DS_FRAME + 116) in SM8 by lia.
          eapply (stk_merge psegsS m8 (ac_lo F) (ac_sp F - S_DS_FRAME + 112) (ac_sp F));
            [ eapply (stk_transport_disjoint psegsS); [exact SA8 | exact MU68 | exact WM68 | cbn [disjoint_from]; lia]
            | eapply (stk_merge psegsS m8 _ (ac_sp F - S_DS_FRAME + 116) (ac_sp F));
                [ exact SM8
                | eapply (stk_transport_disjoint psegsS); [exact SC8 | exact MU68 | exact WM68 | cbn [disjoint_from]; lia]
                | unfold ARM_STACK_S, S_DS_FRAME in *; lia ]
            | unfold ARM_STACK_S, S_DS_FRAME in *; lia ]. }
        assert (V8 : VAT psegsS m8 (ac_sp F + S_V_OFF) c5).
        { unfold VAT in *. eapply (rw_cells_transport psegsS); [exact V6 | exact MU68 | exact WM68 |].
          rewrite vcells_size. cbn [disjoint_from]. unfold S_V_OFF, S_DS_FRAME in *; lia. }
        eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d7 d7 st6 m6 m8
                  [(ac_sp F - S_DS_FRAME + 112, ac_sp F - S_DS_FRAME + 116)] c5 c5);
          first [ exact AOK | exact MCI6 | exact MU68 | exact WM68 | exact MI8 | exact ST8 | exact V8 | exact REL7
                | exact WF7 | reflexivity | apply Z.le_refl
                | (unfold PA_fr_lib.wbelow; repeat constructor; cbn; unfold ARM_STACK_S, S_DS_FRAME, S_V_OFF in *; lia)
                | (match goal with |- ?G => idtac "MCI7_LEFT" G end; fail 1) ]. }
       
      assert (LX8 : rw_cells psegsS m8 (ac_sp F - S_DS_FRAME) [CB 112 lx]).
      { pose proof (GzqRepCellsP.rw_cells_slice psegsS m6 _ _ 0 1 SPL6) as X. cbn in X. rewrite ?Z.add_0_r in X.
        eapply (rw_cells_transport psegsS); [| exact MU8| exact WM8| cbn [cells_size csize disjoint_from]; lia].
        eapply (rw_cells_transport psegsS); [exact X| exact MU7| exact WM7| cbn [cells_size csize disjoint_from]; lia]. }
      assert (LY8 : rw_cells psegsS m8 (ac_sp F - S_DS_FRAME + 116) [CB 116 ly]).
      { pose proof (GzqRepCellsP.rw_cells_slice psegsS m6 _ _ 2 1 SPL6) as X. cbn in X.
        eapply (rw_cells_transport psegsS); [| exact MU8| exact WM8| cbn [cells_size csize disjoint_from]; lia].
        eapply (rw_cells_transport psegsS); [exact X| exact MU7| exact WM7| cbn [cells_size csize disjoint_from]; lia]. }
      assert (LOC8 : rw_cells psegsS m8 (ac_sp F - S_DS_FRAME) [CB 232 (lx ++ le4 (Z_to_bv 64 (GzStateS.gz_err g')) ++ ly)]).
      { apply locals_merge; [exact Llx| exact Lly|].
        apply (proj2 (Startup_kit.rw_cells_app psegsS m8 _ [CB 112 lx] [C4 (Z_to_bv 64 (GzStateS.gz_err g')); CB 116 ly])).
        split; [exact LX8|].
        apply (proj2 (Startup_kit.rw_cells_app psegsS m8 _ [C4 (Z_to_bv 64 (GzStateS.gz_err g'))] [CB 116 ly])).
        split.
        - match goal with |- rw_cells _ _ ?A _ => replace A with (ac_sp F - S_DS_FRAME + 112) by (cbn; lia) end. exact CE8.
        - match goal with |- rw_cells _ _ ?A _ => replace A with (ac_sp F - S_DS_FRAME + 116) by (cbn; lia) end. exact LY8. }
      assert (SV8 : rw_cells psegsS m8 (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv)).
      { pose proof (cells_size_map_C8_45 sv) as CS. rewrite LSV in CS.
        eapply (rw_cells_transport psegsS); [| exact MU8| exact WM8| cbn [disjoint_from]; unfold S_DS_SAVES_OFF; lia].
        eapply (rw_cells_transport psegsS); [| exact MU7| exact WM7| cbn [disjoint_from]; unfold S_DS_SAVES_OFF; lia].
        eapply (DrvAgree.rw_cells_magree psegsS _ m5 m6); [exact MAG6| exact SV5|].
        intros a Ha. unfold S_DS_SAVES_OFF in *. lia. }
      assert (FR8 : rw_cells psegsS m8 (ac_sp F - S_DS_FRAME)
                      ([CB 232 (lx ++ le4 (Z_to_bv 64 (GzStateS.gz_err g')) ++ ly)] ++ map C8 sv)).
      { apply (proj2 (Startup_kit.rw_cells_app psegsS m8 _ _ _)). split; [exact LOC8|].
        match goal with |- rw_cells _ _ ?A _ =>
          replace A with (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) by (cbn [cells_size csize]; unfold S_DS_SAVES_OFF; lia) end.
        exact SV8. }
       
      assert (ERR7 : -2^31 <= GzStateS.gz_err g' < 2^31) by (clear - ER7; lia).
      assert (OVR : 0 <= Z.b2z wb <= 1) by (destruct wb; cbn; lia).
      assert (OB7 : d_out_bytes d7 + 239 < 2^63).
      { assert (E : d_out_bytes d7 = d_out_bytes d5) by (subst d7; rewrite ZX6; reflexivity).
        destruct ROOMc as (_ & _ & RM43). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM43.
        first [ (clear - E RM43; lia) | (idtac "SP45_SLOW_OB7"; lia) ]. }
       
      eapply implMD_bind.
      { eapply (NOTE librep hp LR_FRAME LR_VM TW F (ac_sp F - S_DS_FRAME) d7 st6 m8 c5
                  S_A45_note.ZF_gz_fwrite45
                  (S_A45_note.fw45_line sz17 ni17 (Z.b2z wb) r
                     (GzStateS.gz_err g'))
                  (S_A45_note.fw45_args sz17 ni17 (Z.b2z wb) r
                     (GzStateS.gz_err g'))
                  S45_FMT [] ([CB 232 (lx ++ le4 (Z_to_bv 64 (GzStateS.gz_err g')) ++ ly)] ++ map C8 sv));
          [ exact AOK
          | exact MCI8
          | exact FR8
          | pose proof (cells_size_map_C8_45 sv) as CS; rewrite LSV in CS; cbn [cells_size app csize];
            first [ (clear - CS; unfold S_DS_FRAME in *; lia) | (idtac "SP45_SLOW_N1"; unfold S_DS_FRAME in *; lia) ]
          | unfold S_DS_FRAME; clear - A16; lia
          | first [ (clear - A16 ALO ARS ATR AB47 SPR SP16; lia) | (idtac "SP45_SLOW_N3"; lia) ]
          | first [ (clear - A16 ALO ARS ATR AB47 SPR SP16; unfold S_VNOTE_DEPTH, ARM_STACK_S in *; lia)
                  | (idtac "SP45_SLOW_N4"; unfold S_VNOTE_DEPTH, ARM_STACK_S in *; lia) ]
          | cbn [u64s map app concat]; apply bytes_at_nil;
            pose proof ATOP_lo as ATL; pose proof (@ATOP_range rc) as AR; unfold ATOP_MIN, ATOP_MAX in AR;
            first [ (clear - ATL AR A16 ALO ARS ATR AB47 SPR SP16; unfold S_DS_FRAME, S_TR_FRAME, ARM_STACK_S in *; lia)
                  | (idtac "SP45_SLOW_N5"; unfold S_DS_FRAME, S_TR_FRAME, ARM_STACK_S in *; lia) ]
          | exact S_A45_note.fw45_fmt_static
          | apply S_A45_note.fw45_args_static; clear - SZR NID NR OVR RCR ERR7; lia
          | apply S_A45_note.fw45_renders; clear - SZR NID NR OVR RCR ERR7; lia
          | apply S_A45_note.fw45_fp_calls
          | apply S_A45_note.fw45_line_len
          | apply S_A45_note.fw45_line_bytes
          | unfold zlength; cbn [length Z.of_nat]; unfold S_V_OFF, S_DS_FRAME;
            first [ (clear - A16 ALO ARS ATR AB47 SPR SP16; lia) | (idtac "SP45_SLOW_N6"; lia) ]
          | exact OB7
          | exact FRM6 ]. }
      cbv beta. intros [] d9 st9 ms9 PO9.
      destruct PO9 as (o0 & o1 & o2 & p0 & p1 & p2 & p3 & p4 & p5 & p6 & p7 & o3 & o4 & o5 & o6 & FR9 & fc9 & m9 & -> & FC9 & Ed9
                       & MC9 & FRM9 & PR89 & MU9 & WM9).
      cbn [snd] in Ed9. subst d9. cbn [snd] in MC9.
      

      assert (PCc : d_pc d5 <= d_fe d5) by (destruct ROOMc as (RP & _); exact RP).
      assert (PC6 : d_pc d6 <= d_fe d6) by (rewrite ZX6; cbn; exact PCc).
      assert (MF56 : mf 8 d5 d6).
      { clear - ZX6 AN69 PCc. clearbody d5. rewrite ZX6. constructor; cbn; try reflexivity; try lia; try (exists []; reflexivity). }
      assert (MF67 : mf 0 d6 d7).
      { clear - PC6. subst d7. constructor; cbn; try reflexivity; try lia; try (exists []; reflexivity). }
      assert (PC7 : d_pc d7 <= d_fe d7) by (subst d7; cbn; exact PC6).
      set (ln45 := S_A45_note.fw45_line sz17 ni17 (Z.b2z wb) r
                     (GzStateS.gz_err g')) in *.
      pose proof (S_A45_note.fw45_line_len sz17 ni17 (Z.b2z wb) r
                    (GzStateS.gz_err g')) as LL1. fold ln45 in LL1.
      assert (MF79 : mf 1 d7 (PA_model.vnote_d true ln45 d7))
        by (apply PA_model.vnote_d_mf; [first [ (clear - LL1; lia) | lia ]| exact PC7]).
      assert (MF09 : mf (0 + 0 + 0 + 0 + 8 + 0 + 1) d (PA_model.vnote_d true ln45 d7)).
      { clear - MF2 MF23 MF4 MF5 MF56 MF67 MF79.
        eapply mf_trans; [| exact MF79| lia| lia].
        eapply mf_trans; [| exact MF67| lia| lia].
        eapply mf_trans; [| exact MF56| lia| lia].
        eapply mf_trans; [| exact MF5| lia| lia].
        eapply mf_trans; [| exact MF4| lia| lia].
        eapply mf_trans; [exact MF2| exact MF23| lia| lia]. }
      assert (AF9 : arm_frame d (PA_model.vnote_d true ln45 d7))
        by (clear - MF09; eapply mf_arm_frame; [exact MF09| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
       
      assert (KB9 : forall b a, In b (ac_lb F) -> blk_addr b <= a < blk_addr b + blk_size b -> a < ac_sp F - S_DS_FRAME).
      { intros bk a9 Hb Hr. pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HPc (in_or_app _ _ _ (or_introl Hb)))
          as (_ & _ & _ & R4 & _). pose proof ATOP_lo as ATL.
        first [ (clear - R4 Hr ATL A16 ALO ARS ATR AB47 SPR; unfold ARM_STACK_S, S_DS_FRAME in *; lia)
              | (idtac "SP45_SLOW_KB9"; unfold ARM_STACK_S, S_DS_FRAME in *; lia) ]. }
      assert (GT9 : GLOBALS_TOP <= ac_sp F - S_DS_FRAME).
      { pose proof ATOP_lo as ATL.
        first [ (clear - ATL A16 ALO ARS ATR AB47 SPR SCIO_LO; unfold GLOBALS_TOP, ARM_STACK_S, S_DS_FRAME in *; lia)
              | (idtac "SP45_SLOW_GT9"; unfold GLOBALS_TOP, ARM_STACK_S, S_DS_FRAME in *; lia) ]. }
      assert (PR67 : presS F (winArmS F) m6 m7).
      { eapply presS_of_munchG45; [exact KB9| exact GT9| exact MU7| exact WM7|].
        apply Forall_cons; [| apply Forall_nil]. cbn [fst snd]. intros q Hq. clear - Hq.
        split; [right; unfold winDS, S_DS_SAVES_OFF; lia| lia]. }
      assert (PR78 : presS F (winArmS F) m7 m8).
      { eapply presS_of_munchG45; [exact KB9| exact GT9| exact MU8| exact WM8|].
        apply Forall_cons; [| apply Forall_nil]. cbn [fst snd]. intros q Hq. clear - Hq.
        split; [right; unfold winDS, S_DS_SAVES_OFF; lia| lia]. }
      assert (PR09 : presS F (winArmS F) m m9).
      { eapply PA_fr_lib.presS_trans; [| eapply presS_monoG45; [exact PR89| intros q X; left; exact X]].
        eapply PA_fr_lib.presS_trans; [| exact PR78].
        eapply PA_fr_lib.presS_trans; [| exact PR67].
        eapply PA_fr_lib.presS_trans; [exact PRA5| exact PRS6]. }
       
      pose proof (proj1 (Startup_kit.rw_cells_app psegsS _ _ [_] _) FRM9) as [LO9 SV9].
      match type of SV9 with rw_cells _ _ ?A _ =>
        replace A with (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) in SV9
          by (clear - A16; cbn [cells_size csize]; unfold S_DS_SAVES_OFF; lia) end.
       
      rewrite (ret_pc_even S45_RET_NOTE) by (unfold S45_RET_NOTE; cbn; lia).
      apply implMD_ret.
      eapply (sp45_exit _ (ac_sp F - S_DS_FRAME) (Z.b2z wb) r sz17 ni17
                m9 FR9 fc9); [exact OVR| exact RCR| clear - SZR; lia| clear - NID NR; lia|].
      intros y10.
      apply evt_done.
       
      assert (EQRC : (if (r =? 0) && ((Z.b2z wb =? 1) || negb (sz17 =? 0) && negb (ni17 =? 0)) then 1 else 0)
                     = (if (r =? 0) && (wb || negb (sz17 =? 0) && negb (ni17 =? 0)) then DSL_LIBERR else DSL_OK))
        by (destruct wb; reflexivity).
      rewrite EQRC.
      unfold arm_postS. cbv beta iota.
      do 31 eexists.
      split; [reflexivity|].
      split; [exact FC9|].
      split; [destruct ((r =? 0) && (wb || negb (sz17 =? 0) && negb (ni17 =? 0))); cbv [DSL_OK DSL_LIBERR]; lia|].
      split; [eexists; exact MC9|].
      split; [exact SV9|].
      split; [exact LO9|].
      split; [exact PR09| exact AF9].
  Qed.

  Theorem sp45_core : arm_stmtSx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 45%N.
  Proof.
    unfold arm_stmtSx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MC] DI ROOM NB0 LSV SV LOC -> -> FRM FSZ GR XK.
     
    assert (FSZ0 : (28 <= 45)%N -> SysState.sysm_file_size (zt_sys (d_t d)) <= SysState.FILE_MAX).
    { intros H. first [ exact (FSZ H) | exact (proj1 (FSZ H)) ]. }
    clear FSZ. rename FSZ0 into FSZ.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC).
     
    cbn [dtD_step zlib_targetSP zlib_targetS zlib_targetS_e]. unfold z_stepS.
    change ((45 =? 27)%N) with false. change ((28 <=? 45)%N) with true. cbv iota.
    apply PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    rewrite (proj2 (Z.ltb_ge _ _) (FSZ ltac:(lia))).
    rewrite Z45S. unfold GzPutArmsS.op_gz_fwrite.
    rewrite S45_ENTRY_arm.
     
    apply PA_fr_lib.implM_prefix'. apply s_a45_c0. apply evt_done.
    eapply implMD_bind.
    { unfold wz.
      eapply (HGET0 GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC librep hp LR_FRAME LR_VM
                LR_KINDS LR_HP_NZ F d st m c K_GZ);
        first [ exact AOK | exact MC | (cbn; tauto) | (unfold ARM_STACK_S, S_DS_FRAME in *; lia)
              | (match goal with |- ?G => idtac "SP45_HG_LEFT" G end; fail 1) ]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (y13 & y14 & y15 & y16 & m2 & -> & -> & ED & MC2 & A0R & FOUND & MU2 & WM2 & PR2).
    cbn [snd] in ED, MC2. cbn [fst] in A0R, FOUND. subst d2. cbn [fst snd].
    unfold hget0_siteS.hget0_a0S, hget0_siteS.hget0_pcS in *.
    set (pv := match w with Some (slot, _) => nthN slot (pws c) 0 | None => 0 end) in *.
    set (d2 := sd_pc d (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d)) in *.
    set (c2 := set_pc c (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d)) in *.
    assert (MF2 : mf 0 d d2).
    { apply mf_sd_pc45. pose proof (vw_cur _ (di_wf _ DI)) as CUR. destruct (Z.ltb_spec (d_pc d) (d_fe d)); lia. }
    rewrite (ret_pc_even S45_RET_HGET) by (unfold S45_RET_HGET; cbn; lia).
     
    apply PA_fr_lib.implM_prefix'. apply s_a45_c1. apply evt_done.
    pose proof MC2 as (LA2 & LBL2 & V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & CB2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22
                       & IB32 & ERR2 & UP2 & UR2 & SYS2 & SB2 & MEMI2 & ST2 & AUX2 & G232).
    lazymatch type of G232 with _ /\ _ => destruct G232 as [G232 ASTR2] | _ => idtac end.
    destruct SB2 as ((io & IO2) & _).
    assert (DI2 : dinv d2).
    { apply dinv_sd_pc45; [exact DI|]. pose proof (vw_cur _ (di_wf _ DI)) as CUR.
      destruct (Z.ltb_spec (d_pc d) (d_fe d)); lia. }
    eapply implMD_bind.
    { unfold S45_SC_IO.
      eapply (STAGE_IO F d2 st m2 c2 (ac_sp F - S_DS_FRAME) io FR fc).
      all: first [ exact AOK | exact MC2 | exact DI2 | exact IO2
                 | (unfold stage_consts_S.STAGE_DEPTHP, ARM_STACK_S, S_DS_FRAME in *; lia)
                 | lia
                 | (unfold S_DS_FRAME; clear - A16; Z.div_mod_to_equations; lia)
                 | (idtac "UNSOLVED-STAGEIO"; match goal with |- ?G => idtac G end; fail 1) ]. }
    cbv beta. intros inb d3 st3 ms3 PO3. unfold stage_siteS_stmt.stageP_post in PO3. cbv beta iota in PO3.
    destruct PO3 as (y5 & y6 & y7 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31 & m3 & c3 & -> & -> & MC3
                     & EH3 & EA3 & K23 & MF23 & DI3 & ILEN & IBY & IOB3 & MU3 & WM3 & PR23).
    change (Z.of_N stage_consts_S.SC_IO_CAP) with (Z.of_N SC_IO) in *.
    rewrite (ret_pc_even S45_RET_STAGE) by (unfold S45_RET_STAGE; cbn; lia).
     
    pose proof MC3 as (LA3 & LBL3 & V3 & REL3 & WF3 & CH3 & SCR3 & HP3 & CB3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23
                       & IB33 & ERR3 & UP3 & UR3 & SYS3 & SB3 & MEMI3 & ST3 & AUX3 & G233).
    lazymatch type of G233 with _ /\ _ => destruct G233 as [G233 ASTR3] | _ => idtac end.
    pose proof (PA_lib.u8_pre_ofA hp F d3 st m3 c3 LA3 LBL3 AOK V3 REL3 WF3 CH3 HP3 IB13 IB23 IB33) as (WFC3 & PRE3 & PPOS3 & PTOP3).
    pose proof REL3 as (E31 & E32 & E33 & E34 & E35 & _).
    set (P3 := to_bytes (d_prog d3)) in *.
    assert (PB3 : u8ro psegsS m3 (mv_prog c3) P3) by (rewrite E31; exact PAY3).
    pose proof (PA_model.u8_sim hp (ac_pay F) (ac_cfg F) d3 c3 REL3 WF3) as (UB4 & REL4 & WF4 & K4).
    eapply (PA_lib.implMD_run_bind _ (A26D.choiceD 17)); [intros st0; apply A26D.dsl_choice_run|].
    assert (CH4 : A26D.choiceD 17 d3 = ((Z.to_N (fst (A26D.u8D d3)) mod 17)%N, snd (A26D.u8D d3)))
      by (unfold A26D.choiceD; destruct (A26D.u8D d3); reflexivity).
    rewrite CH4. cbn [fst snd].
    set (b := fst (A26D.u8D d3)) in *. set (d4 := snd (A26D.u8D d3)) in *.
    apply PA_fr_lib.implM_prefix'.
    eapply (sp45_rd _ (ac_sp F + S_V_OFF) c3 P3 m3); [exact V3| exact PB3| exact MEMI3| exact PRE3|].
    intros m4 RA4 y11' y12' w21 MU4 WM4 MI4 V4 PATH4.
    unfold P3 in PATH4. rewrite <- UB4 in PATH4.
    apply evt_done.
    set (c4 := set_pc c3 (P_aflag.u8_pc c3)) in *.
    assert (BR : 0 <= b < 256) by (rewrite UB4; apply P_aflag.u8_val_range).
    assert (PC3 : d_pc d3 <= d_fe d3) by (pose proof (mf_pc _ _ _ MF23); pose proof (mf_fe _ _ _ MF23); lia).
    pose proof (PA_model.u8D_prstep d3) as PS4.
    pose proof (PA_model.prstep_mf _ _ PS4 PC3) as MF4.
    pose proof (PA_model.prstep_dinv _ _ PS4 PC3 DI3) as DI4.
    assert (ST4 : stk psegsS m4 (ac_lo F) (ac_sp F)).
    { eapply stk_transport_disjoint; [exact ST3| exact MU4| exact WM4| cbn; split; [unfold S_V_OFF; lia| exact I]]. }
    assert (DST4 : d_steps d4 = d_steps d3)
      by exact (af_steps _ _ (mf_arm_frame 0 d3 d4 MF4 ltac:(first [ (unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia) | (vm_compute; discriminate) ]))).
    pose proof K4 as (KP4 & KC4 & KFE4 & KH4 & KT4 & KA4 & KB4 & KS4 & KN4 & KOB4 & KOW4 & KDG4 & KTE4).
    assert (MC4 : MemInvSc librep hp F d4 st m4 c4).
    { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d3 d4 st m3 m4 _ c3 c4 AOK MC3 MU4 WM4);
        try first [exact MI4| exact ST4| exact V4| exact REL4| exact WF4| exact KA4| exact KH4| exact KT4| exact KB4| exact KP4
                  | exact KC4| exact KS4| exact KN4| exact DST4| exact (Z.eq_le_incl _ _ (eq_sym DST4))| reflexivity].
      unfold PA_fr_lib.wbelow.
      apply Forall_cons; [cbn [fst snd]; unfold S_V_OFF, S_DS_FRAME, ARM_STACK_S in *; lia|].
      apply Forall_nil. }
     
    pose proof MC4 as (LA4 & LBL4 & V4m & REL4m & WF4m & CH4m & SCR4 & HP4 & CB4 & LR4 & AEF4 & SO4 & PAY4 & CFG4 & IB14 & IB24
                       & IB34 & ERR4 & UP4 & UR4 & SYS4 & SB4 & MEMI4 & ST4m & AUX4 & G234).
    lazymatch type of G234 with _ /\ _ => destruct G234 as [G234 ASTR4] | _ => idtac end.
    pose proof (PA_lib.u8_pre_ofA hp F d4 st m4 c4 LA4 LBL4 AOK V4m REL4m WF4m CH4m HP4 IB14 IB24 IB34) as (WFC4 & PRE4 & PPOS4 & PTOP4).
    pose proof REL4m as (E41 & E42 & E43 & E44 & E45 & _).
    pose proof REL4m as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EB4 & ENB4).
    set (P4 := to_bytes (d_prog d4)) in *.
    assert (PB4' : u8ro psegsS m4 (mv_prog c4) P4) by (rewrite E41; exact PAY4).
    assert (FOK4 : P_aflag.flag_ok c4).
    { pose proof (vw_bits _ WF4m) as RB. pose proof (vw_nbits _ WF4m) as RNB. unfold P_aflag.flag_ok. rewrite EB4, ENB4. lia. }
    destruct (stk_split _ _ _ (ac_sp F - S_DS_FRAME) _ ST4m ltac:(unfold S_DS_FRAME, ARM_STACK_S in *; lia)) as [STlo4 SThi4].
    pose proof (PA_model.flag_sim hp (ac_pay F) (ac_cfg F) d4 c4 REL4m WF4m) as (FV & REL5 & WF5 & DK5).
    pose proof (PA_model.flagD_mf d4 (DinvKeepD.dinv_pc d4 DI4)) as MF5. pose proof (PA_model.flagD_dinv d4 DI4) as DI5.
    eapply (PA_lib.implMD_run_bind _ PA_model.flagD); [intros st0; apply PA_model.dsl_flag_run|].
    set (wb := fst (PA_model.flagD d4)) in *. set (d5 := snd (PA_model.flagD d4)) in *.
    apply PA_fr_lib.implM_prefix'.
    eapply evt_cut.
    { eapply (FLAG (ac_sp F - S_DS_FRAME) (ac_sp F + S_V_OFF) c4 P4 m4 FR fc);
        [exact V4m| exact PB4'| exact MEMI4| exact PRE4| exact FOK4]. }
    cbv beta. intros ms5 (y51 & y511 & y512 & y513 & y514 & m5 & -> & MU5 & WM5 & MI5 & V5 & PB5).
    assert (STlo5 : stk psegsS m5 (ac_lo F) (ac_sp F - S_DS_FRAME))
      by (eapply stk_transport_disjoint; [exact STlo4| exact MU5| exact WM5| cbn; unfold S_V_OFF, S_DS_FRAME, ARM_STACK_S in *; lia]).
    rewrite (ret_pc_even RA4) by (destruct PATH4 as [[-> _]|[-> _]]; [unfold S45_RET_FLAG| unfold S45_RET_FLAG0]; cbn; lia).
    rewrite <- FV. unfold wz.
    set (c5 := P_aflag.flag_vmc c4 P4) in *.
    assert (ST5 : stk psegsS m5 (ac_lo F) (ac_sp F))
      by (eapply stk_merge; [exact STlo5| eapply stk_transport_disjoint; [exact SThi4| exact MU5| exact WM5| cbn; unfold S_V_OFF, S_DS_FRAME, ARM_STACK_S in *; lia]
          | unfold S_DS_FRAME, ARM_STACK_S in *; lia]).
    assert (DST5 : d_steps d5 = d_steps d4)
      by exact (af_steps _ _ (mf_arm_frame 0 d4 d5 MF5 ltac:(first [ (unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia) | (vm_compute; discriminate) ]))).
    pose proof DK5 as (KP & KC & KFE & KH & KT & KA & KB & KS & KN & KOB & KOW & KDG & KTE).
    assert (MC5 : MemInvSc librep hp F d5 st m5 c5).
    { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d4 d5 st m4 m5 _ c4 c5 AOK MC4 MU5 WM5);
        try first [exact MI5| exact ST5| exact V5| exact REL5| exact WF5| exact KA| exact KH| exact KT| exact KB| exact KP| exact KC
                  | exact KS| exact KN| exact DST5| exact (Z.eq_le_incl _ _ (eq_sym DST5))
                  | (subst c5; unfold P_aflag.flag_vmc; vmcbn; reflexivity)].
      unfold PA_fr_lib.wbelow.
      apply Forall_cons; [cbn [fst snd]; unfold S_V_OFF, S_DS_FRAME, ARM_STACK_S in *; lia|].
      apply Forall_cons; [cbn [fst snd]; unfold S_V_OFF, S_DS_FRAME, ARM_STACK_S in *; lia|].
      apply Forall_nil. }
     
    assert (ESC : Z.of_N SC_IO = 32768) by reflexivity.
    assert (SCIO_LO : S_SC_IO + 32769 <= ac_lo F).
    { pose proof ATOP_range as (AR1 & _).
      assert (E : (S_SC_IO + 32769 <=? ATOP_MIN) = true) by (vm_compute; reflexivity). apply Z.leb_le in E. lia. }
    assert (SV5 : rw_cells psegsS m5 (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv)).
    { pose proof (cells_size_map_C8_45 sv) as CS. rewrite LSV in CS.
      eapply (rw_cells_transport psegsS); [| exact MU5| exact WM5
        | rewrite CS; cbn [disjoint_from]; unfold S_V_OFF, S_DS_FRAME, S_DS_SAVES_OFF, ARM_STACK_S in *; lia].
      eapply (rw_cells_transport psegsS); [| exact MU4| exact WM4
        | rewrite CS; cbn [disjoint_from]; unfold S_V_OFF, S_DS_FRAME, S_DS_SAVES_OFF, ARM_STACK_S in *; lia].
      eapply (rw_cells_transport psegsS); [| exact MU3| exact WM3
        | rewrite CS; cbn [disjoint_from]; unfold S_V_OFF, S_DS_FRAME, S_DS_SAVES_OFF, ARM_STACK_S in *; lia].
      eapply (rw_cells_transport psegsS); [exact SV| exact MU2| exact WM2
        | rewrite CS; cbn [disjoint_from]; unfold S_V_OFF, S_DS_FRAME, S_DS_SAVES_OFF, ARM_STACK_S in *; lia]. }
    assert (LOC5 : rw_cells psegsS m5 (ac_sp F - S_DS_FRAME) [CB 232 loc]).
    { eapply (rw_cells_transport psegsS); [| exact MU5| exact WM5
        | cbn [cells_size csize disjoint_from]; unfold S_V_OFF, S_DS_FRAME, ARM_STACK_S in *; lia].
      eapply (rw_cells_transport psegsS); [| exact MU4| exact WM4
        | cbn [cells_size csize disjoint_from]; unfold S_V_OFF, S_DS_FRAME, ARM_STACK_S in *; lia].
      eapply (rw_cells_transport psegsS); [| exact MU3| exact WM3
        | cbn [cells_size csize disjoint_from]; unfold S_V_OFF, S_DS_FRAME, ARM_STACK_S in *; lia].
      eapply (rw_cells_transport psegsS); [exact LOC| exact MU2| exact WM2
        | cbn [cells_size csize disjoint_from]; unfold S_V_OFF, S_DS_FRAME, ARM_STACK_S in *; lia]. }
    assert (PRA34 : presS F (winArmS F) m3 m4).
    { eapply (PA_minv.presS_arm F st LA3 LBL3 m3 m4 _ []); [exact HP3| exact AOK| exact MU4| exact WM4| | intros iv []].
      apply PA_minv.wpres_cons_V; [unfold S_V_OFF in *; lia| unfold S_V_OFF in *; lia|].
      apply PA_minv.wpres_nil. }
    assert (PRA45 : presS F (winArmS F) m4 m5).
    { eapply (PA_minv.presS_arm F st LA4 LBL4 m4 m5 _ []); [exact HP4| exact AOK| exact MU5| exact WM5| | intros iv []].
      apply PA_minv.wpres_cons_V; [unfold S_V_OFF in *; lia| unfold S_V_OFF in *; lia|].
      apply PA_minv.wpres_cons_V; [unfold S_V_OFF in *; lia| unfold S_V_OFF in *; lia|].
      apply PA_minv.wpres_nil. }
    assert (PRA5 : presS F (winArmS F) m m5).
    { eapply PA_fr_lib.presS_trans; [eapply presS_monoG45; [exact PR2| intros q X; left; exact X]|].
      eapply PA_fr_lib.presS_trans; [eapply presS_monoG45; [exact PR23| intros q X; left; exact X]|].
      eapply PA_fr_lib.presS_trans; [exact PRA34| exact PRA45]. }
    assert (MFA : arm_frame d d5).
    { assert (M3 : mf (0 + 0) d d3) by (apply (mf_trans 0 0 d d2 d3); [exact MF2| exact MF23| lia| lia]).
      assert (M4 : mf (0 + 0 + 0) d d4) by (apply (mf_trans (0 + 0) 0 d d3 d4); [exact M3| exact MF4| lia| lia]).
      assert (M5 : mf (0 + 0 + 0 + 0) d d5) by (apply (mf_trans (0 + 0 + 0) 0 d d4 d5); [exact M4| exact MF5| lia| lia]).
      apply (mf_arm_frame (0 + 0 + 0 + 0) d d5 M5). unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia. }
    assert (NR : 0 <= zlength inb <= 32768) by (rewrite ESC in ILEN; unfold zlength in *; lia).
    assert (SZR : 0 <= b mod 17 < 17) by (apply Z.mod_pos_bound; lia).
    rewrite (choice_val45 b 17) by lia. change (Z.of_N 17) with 17.
     
    eapply (sp45_fl _ pv (zlength inb) (b mod 17) (Z.b2z wb) RA4 w21 m5 FR fc);
      [exact A0R| clear - NR; lia| exact SZR| destruct wb; cbn; lia| exact PATH4| |].
    -  
      intros PZ. apply evt_done.
      destruct w as [[slot e]|].
      + exfalso. destruct FOUND as (_ & _ & _ & _ & _ & P0). unfold pv in PZ. lia.
      + cbn [GzPutArmsS.gz_of]. cbv iota. apply implMD_ret. apply evt_done.
        unfold arm_postS.
        do 31 eexists. split; [reflexivity|].
        split; [exact FRM|]. split; [unfold DSL_SKIP; lia|].
        split; [exists c5; exact MC5|].
        split; [exact SV5|]. split; [exact LOC5|]. split; [exact PRA5| exact MFA].
    -  
      intros PNZ.
      destruct w as [[slot e]|]; [| exfalso; apply PNZ; reflexivity].
      assert (PVE : pv = nthN slot (pws c) 0) by reflexivity.
      destruct FOUND as (SL & EE & HK & HPN & HPA & P0). try rewrite <- PVE in HPA; try rewrite <- PVE in P0.
       
      pose proof K23 as (_ & _ & _ & KH23 & KT23 & KA23 & KB23 & _ & KN23 & KOB23 & _).
      assert (DF2 : d_h d2 = d_h d /\ d_blocks d2 = d_blocks d /\ d_alloc_n d2 = d_alloc_n d
                    /\ d_out_bytes d2 = d_out_bytes d /\ d_steps d2 = d_steps d).
      { unfold d2. destruct d; cbn; repeat split. }
      destruct DF2 as (DH2 & DB2 & DN2 & DO2 & DS2).
      assert (DH5 : d_h d5 = d_h d) by (rewrite KH, KH4, KH23; exact DH2).
      assert (DB5 : d_blocks d5 = d_blocks d) by (rewrite KB, KB4, KB23; exact DB2).
      assert (DN5 : d_alloc_n d5 = d_alloc_n d) by (rewrite KN, KN4, KN23; exact DN2).
      assert (DO5 : d_out_bytes d5 = d_out_bytes d) by (rewrite KOB, KOB4, KOB23; exact DO2).
      assert (DS5 : d_steps d5 = d_steps d) by (rewrite DST5, DST4, (mf_steps _ _ _ MF23); exact DS2).
      assert (MH5 : mv_h c5 = mv_h c).
      { transitivity (mv_h c3); [unfold c5, c4, P_aflag.flag_vmc; vmcbn; reflexivity|].
        rewrite EH3. unfold c2. reflexivity. }
      assert (PWS5 : pws c5 = pws c) by (unfold pws; rewrite MH5; reflexivity).
      cbn [GzPutArmsS.gz_of].
      apply evt_done.
       
      destruct (proj1 (MemInvSc_NL librep hp F d5 st m5 c5) MC5) as (LAc & LBLc & MNLc & LRc).
      pose proof MNLc as (Vc & RELc & WFc & CHc & SCRc & HPc & BRKc & AEFc & SOc & PAYc & CFGc & B1c & B2c & B3c & ERRc
                          & SOPc & PREc & SYSc & SBc & MEMIc & STc & AUXc & GZBc).
      lazymatch type of GZBc with _ /\ _ => destruct GZBc as [GZBc ASTRc] | _ => idtac end.
      destruct (LR_KINDS m5 d5 (pws c5) LAc LBLc LRc) as (KEc & KGc & _).
      assert (EIN : In e (d_h d5)).
      { rewrite DH5, EE. rewrite nthN_nth. apply nth_In. pose proof (vw_h_len _ WFc) as HL. rewrite DH5 in HL. lia. }
      pose proof (KEc e EIN) as (_ & _ & _ & _ & _ & _ & KGZ & _).
      destruct (proj1 KGZ HK) as (g & HPG).
      rewrite HPG. cbv iota.
      assert (HPGc : h_p (nthN slot (d_h d5) h_empty) = Some (ZO_gz g)) by (rewrite DH5, <- EE; exact HPG).
      assert (HPGd : h_p (nthN slot (d_h d) h_empty) = Some (ZO_gz g)) by (rewrite <- EE; exact HPG).
      pose proof (KGc slot g SL HPGc) as HINVc. rewrite PWS5, <- PVE in HINVc.
      assert (PTR : 0 < pv /\ pv mod 8 = 0).
      { split; [lia|].
        destruct HINVc as ((pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                            & BI & _) & _).
        destruct BI as (k & Lk & Ak & Sk).
        pose proof (LibBlkMap.bmap_In _ _ _ _ Lk) as KIN.
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HPc
                      (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror KIN))))) as (R1 & R2 & _).
        rewrite <- Ak. Z.div_mod_to_equations. lia. }
      assert (ROOMc : arm_room d5).
      { pose proof (vw_cur _ WFc) as CURc. destruct ROOM as (_ & RM2 & RM3). split; [lia|]. rewrite DN5, DO5. split; assumption. }
      destruct (LR_BLKS _ _ _ _ _ LRc) as [PERMc LBLRc].
      assert (NDLc : List.NoDup (map blk_id LBLc)).
      { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HPc) as ND. rewrite !map_app in ND.
        apply NoDup_app_remove_l in ND. apply NoDup_app_remove_l in ND. exact ND. }
      assert (NDc : List.NoDup (map fst (d_blocks d5))) by exact (proj2 (di_ids _ DI5)).
      pose proof (GzInHeapS.gz_in_heap_slotS d5 [] LBLc slot g HPGc NDc PERMc LBLRc NDLc) as GIH.
       
      destruct GR as (GR1 & GR2).
      pose proof (GR2 slot g SL HPGd) as RUNg.
      pose proof (vw_steps _ WFc) as STPc. pose proof (vw_budget _ WFc) as BUDc. pose proof (vw_step_max _ WFc) as SMXc.
      assert (SUM62 : GzBoundS.gz_sum g < 2^62).
      { destruct RUNg as (_ & SUMg). unfold GzBoundS.GZ_STEP in SUMg. rewrite DS5 in STPc.
        destruct SMXc as [SX|[SX|[SX|SX]]]; rewrite SX in BUDc; lia. }
       
      set (n := zlength inb) in *.
      change (Z.of_nat (length inb)) with n.
      set (szA := if wb then 4294967297 else b mod 17).
      set (niA := if wb then 4294967296 else if b mod 17 =? 0 then n else n / (b mod 17)).
      assert (EA1 : (if Z.b2z wb =? 0 then b mod 17 else 4294967297) = szA) by (unfold szA; destruct wb; reflexivity).
      assert (EA2 : (if Z.b2z wb =? 0 then (if b mod 17 =? 0 then n else n / (b mod 17)) else 4294967296) = niA)
        by (unfold niA; destruct wb; reflexivity).
      rewrite EA1, EA2.
      assert (NID : 0 <= (if b mod 17 =? 0 then n else n / (b mod 17)) <= n).
      { assert (N0 : 0 <= n <= 32768) by (clear - NR; lia).
        destruct (Z.eqb_spec (b mod 17) 0) as [Z0|Z0]; [clear - N0; lia|].
        assert (SZP : 0 < b mod 17) by (clear - SZR Z0; lia).
        split; [apply Z.div_pos; [apply N0| exact SZP]| apply Z.div_le_upper_bound; [exact SZP| clear - SZP N0; nia]]. }
      assert (SZA : 0 <= szA < 2^64) by (unfold szA; destruct wb; lia).
      assert (NIA : 0 <= niA < 2^64) by (unfold niA; destruct wb; [clear; lia| clear - NID NR; lia]).
      assert (DJ : szA = 0 \/ 2^64 <= szA * niA \/ szA * niA < 2^31).
      { unfold szA, niA. destruct wb; [right; left; lia|].
        destruct (Z.eqb_spec (b mod 17) 0) as [Z0|Z0]; [left; exact Z0| right; right].
        pose proof (Z.mul_div_le n (b mod 17) ltac:(clear - SZR Z0; lia)) as MDL. cbv beta iota. clear - MDL NR; lia. }
      assert (LEN : 0 < szA * niA < 2^31 -> szA * niA <= n).
      { unfold szA, niA. destruct wb; [lia|]. intros _.
        destruct (Z.eqb_spec (b mod 17) 0) as [Z0|Z0]; [rewrite Z0; lia|]. apply Z.mul_div_le. lia. }
      assert (INC : 0 <= GzPutRun.gzfwrite_inc szA niA <= 32768).
      { unfold GzPutRun.gzfwrite_inc. destruct (negb (szA =? 0) && (GzPut_m.SIZE_T_MOD <=? szA * niA)) eqn:OV; [lia|].
        apply andb_false_iff in OV. unfold GzPut_m.SIZE_T_MOD in OV.
        destruct OV as [OV|OV]; [apply negb_false_iff, Z.eqb_eq in OV; rewrite OV; lia|].
        apply Z.leb_gt in OV. destruct DJ as [DJ|[DJ|DJ]]; [rewrite DJ; lia| lia|].
        assert (PSN : 0 <= szA * niA) by (apply Z.mul_nonneg_nonneg; lia).
        destruct (Z.eq_dec (szA * niA) 0) as [E0|E0]; [rewrite E0; lia|].
        pose proof (LEN ltac:(clear - DJ PSN E0; lia)) as LN. clear - LN PSN NR; lia. }
       
      set (sz17 := b mod 17) in *.
      set (ni17 := if sz17 =? 0 then n else n / sz17) in *.
       
      assert (WOKW : GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWriteRun.gz_wokw g).
      { intros WM. destruct HINVc as (_ & _ & HW). exact (proj1 (proj2 (HW WM))). }
      assert (SRCR : 0 < szA * niA < 2^31 -> szA * niA <= GzWrite_m.zlen inb /\ GzWrite_m.byte_list inb).
      { intros LR. split; [unfold GzWrite_m.zlen; exact (LEN LR)| exact IBY]. }
      pose proof (GZFW_RUN g S45_SC_IO inb szA niA WOKW SZA NIA DJ SRCR) as RUNS.
      pose proof (GzRunFacts.gz_runL_of_runS_lfr _ _ _ _ _ _ RUNS (lfr_fwrite45 _ _ _ _ _ _)) as RUNL.
      pose proof (SysCellsP.sys_cells_wf _ _ _ _ SYSc) as SWFc.
      destruct (RUNS (ZHooksS.gs0 d5) eq_refl SWFc) as (a0' & gh' & EQR & S32R & CFGR & EVR & TKR & NTR & RQR & PKR & SWR & RR).
      pose proof (vw_alloc_n _ WFc) as ANc.
       
      change (Z.of_nat (length inb)) with n.
      assert (EN : n = Z.of_nat (length inb)) by reflexivity.
      pose proof (GzArmCallP.gzarm_sp_room F (GzPutStmtPS.GZFWRITE_STACK_S GZERROR_STACK_S) AOK
                    ltac:(clear - GZFW_LE; lia)) as (SPR & SP16).
      unfold GzArmCallP.gzarm_sp in SPR, SP16.
       
      assert (XIN : forall a, GzStateP.gzfp (LibBlkMap.bmap (d_blocks d5) LBLc) pv g a -> in_block LBLc a).
      { intros a [Ha|(b0 & k & Hb & _ & Lk & Hr)].
        - destruct HINVc as ((pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                              & BI & _) & _).
          destruct BI as (k & Lk & Ak & Sk). exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Lk)|].
          first [ (clear - Ha Ak Sk; lia) | lia ].
        - exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Lk)| exact Hr]. }
       
      assert (IOB5 : bytes_at psegsS m5 S_SC_IO (to_bytes inb)).
      { assert (LB : Z.of_nat (length (to_bytes inb)) <= 32768).
        { unfold to_bytes. rewrite length_map. rewrite <- EN. clear - NR. lia. }
        eapply (bytes_at_transport psegsS); [| exact MU5| cbn [disjoint_from]].
        2: first [ (clear - SCIO_LO LB A16 ALO ARS ATR AB47; unfold S_V_OFF, S_DS_FRAME, ARM_STACK_S in *; lia)
                 | (match goal with |- ?G => idtac "SP45_DJ5" G end; unfold S_V_OFF, S_DS_FRAME, ARM_STACK_S in *; lia) ].
        eapply (bytes_at_transport psegsS); [exact IOB3| exact MU4| cbn [disjoint_from]].
        first [ (clear - SCIO_LO LB A16 ALO ARS ATR AB47; unfold S_V_OFF, S_DS_FRAME, ARM_STACK_S in *; lia)
              | (match goal with |- ?G => idtac "SP45_DJ4" G end; unfold S_V_OFF, S_DS_FRAME, ARM_STACK_S in *; lia) ]. }
      assert (NOTFP : forall x, S_SC_IO <= x < S_SC_IO + 32768 ->
                        ~ GzStateP.gzfp (LibBlkMap.bmap (d_blocks d5) LBLc) pv g x).
      { intros x Hx FP. apply XIN in FP. destruct FP as (k & Hk & Hr).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HPc
                      (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror Hk))))) as RG.
        exact (GzPutArmSitesP.scio_apart_block _ _ x RG Hx Hr). }
      assert (SCP : 0 < S_SC_IO /\ S_SC_IO + 32768 < 2^64).
      { assert (E : ((0 <? S_SC_IO) && (S_SC_IO + 32768 <? 2^64))%bool = true) by (vm_compute; reflexivity).
        apply andb_true_iff in E. destruct E as [E1 E2]. apply Z.ltb_lt in E1. apply Z.ltb_lt in E2. lia. }
       
      assert (TKS : ZHooksS.gs_tick gh' = d_alloc_n d5 + Z.of_nat (GzRunS.gz_ntick (ZHooksS.gs_log gh'))).
      { rewrite TKR. cbn [ZHooksS.gs_tick ZHooksS.gs0].
        assert (TSM : forall k t, 0 <= t -> t + Z.of_nat k < 2^32 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks k t = t + Z.of_nat k).
        { clear. induction k as [|k IH]; intros t H0 H1; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks]; [lia|].
          rewrite IH by lia. rewrite ZliftSRefileP.rf_m32_small by lia. lia. }
        first [ (apply TSM; clear - ANc NTR; lia) | (idtac "SP45_SLOW_TKS"; apply TSM; lia) ]. }
      exact (sp45_found_call F d st s6 s7 s8 s9 s10 s11 sv loc FR fc m AOK c NB0 LSV FRM FSZ GR1 GR2 XK A16 ALO ARS ATR AB47 PKC slot e A0R SL EE HK HPN P0 MF2 CB2 IB12 IB22 IB32 G232 inb d3 y5 y6 y7 y514 z15 z16 z17 z28 z29 z30 z31 c3 MF23 ILEN IBY CB3 IB13 IB23 IB33 G233 PPOS3 PTOP3 E31 E32 E33 E34 E35 UB4 CH4 BR PC3 MF4 DST4 KP4 KC4 KFE4 KH4 KT4 KA4 KB4 KS4 KN4 KOB4 KOW4 KDG4 KTE4 CB4 IB14 IB24 IB34 G234 PPOS4 PTOP4 E41 E42 E43 E44 E45 EB4 ENB4 FV MF5 DI5 m5 DST5 KP KC KFE KH KT KA KB KS KN KOB KOW KDG KTE ESC SCIO_LO SV5 LOC5 PRA5 NR SZR PNZ PVE KH23 KT23 KA23 KB23 KN23 KOB23 DH2 DB2 DN2 DO2 DS2 DH5 DB5 DN5 DO5 DS5 MH5 PWS5 LAc LBLc MNLc LRc HPc BRKc B1c B2c B3c GZBc KEc KGc EIN KGZ g HPG HPGc HPGd HINVc PTR ROOMc PERMc LBLRc NDc GIH RUNg STPc BUDc SMXc SUM62 EA1 EA2 NID SZA NIA DJ LEN INC WOKW SRCR RUNS RUNL SWFc a0' gh' EQR S32R CFGR TKS NTR PKR RR ANc EN SPR SP16 XIN IOB5 NOTFP SCP).
  Qed.

  Theorem S_A45_proof : Seg_S_A45.S_A45_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof.
    unfold Seg_S_A45.S_A45_stmt. eapply arm_stmtSxB_of0; [exact sp45_core | exact BK45S | exact BKK45S].
  Qed.
End ArmS45.
