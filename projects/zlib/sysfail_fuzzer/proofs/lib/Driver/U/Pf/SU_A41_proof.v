(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
Import -(notations) GzStateS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSExitP ZliftSRefileP SysCellsP GzStateP GzCallP GzReadP GzRdOpsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRdOpsSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzRdOpsNrSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP GzInHeapS GzCloseS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib PA_model LocalePresSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudLift BlkLift LibInvD OIdef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP ExitKitUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap GzRunFacts ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Step Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RDriver_kit GzqStmtSU GzHandleSU GzReadFrameHU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzqLeafPfU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqLeaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require StrError GzErrorS GzReadM GzReadFuel GzRdOpsM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdSFuel GzRdWBridge GzReadRun GzCloseRunS GzEAKeepLoad GzReadSzPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzRdArmsS GzRdRunW GzRdDinvS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU GzRepsC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzArmCallSU GzArmCallSUf GzRefileMachSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS GzBoundS_proof GzGrowS GzGrowS_proof SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysAbsentOk GzArmRdF2 GzRdErrno.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A41_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A41_note SU_A41_H.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require HStoreKitSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.      
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require hget0_siteSU hget0_siteSU_proof u8_pre_ofA_r2 u8_pre_ofA_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require note_siteGSU towrite_proof_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A41.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).


Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

Lemma S41_ENTRY_arm : SU_ARM_ENTRY 41 = S41_ENTRY.
Proof. vm_compute. reflexivity. Qed.

 
 
 

 
Definition chb_m41 (d : DS) : Z := if d_fe d <=? d_pc d then 0 else znth (d_prog d) (d_pc d).
Definition chd_m41 (d : DS) : DS := if d_fe d <=? d_pc d then d else sd_pc d (d_pc d + 1).

Lemma sd_pc_same41 : forall (d : DS), sd_pc d (d_pc d) = d.
Proof. intros d. destruct d. reflexivity. Qed.
Lemma sd_pc_sd_pc41 : forall (d : DS) x y, sd_pc (sd_pc d x) y = sd_pc d y.
Proof. intros d x y. destruct d. reflexivity. Qed.
Lemma sd_pc_fields41 : forall (d : DS) y, d_pc (sd_pc d y) = y /\ d_fe (sd_pc d y) = d_fe d /\ d_h (sd_pc d y) = d_h d
  /\ d_steps (sd_pc d y) = d_steps d /\ d_out_bytes (sd_pc d y) = d_out_bytes d.
Proof. intros d y. destruct d. repeat split. Qed.
Lemma sd_h_fields41 : forall (d : DS) hs, d_pc (sd_h d hs) = d_pc d /\ d_fe (sd_h d hs) = d_fe d
  /\ d_out_bytes (sd_h d hs) = d_out_bytes d /\ d_steps (sd_h d hs) = d_steps d.
Proof. intros d hs. destruct d. repeat split. Qed.
Lemma vm_rel_sd_pc41 : forall hp PAY CFG (d : DS) c x, vm_rel hp PAY CFG d c -> vm_rel hp PAY CFG (sd_pc d x) (set_pc c x).
Proof. intros hp PAY CFG d c x R. destruct d. unfold vm_rel in *. cbn in *. tauto. Qed.
Lemma vm_wf_sd_pc41 : forall (d : DS) x, vm_wf d -> d_op_off d <= x <= d_fe d -> vm_wf (sd_pc d x).
Proof. intros d x W R. destruct d. destruct W. constructor; cbn in *; try assumption; lia. Qed.

Lemma chb_m41_range : forall d, vm_wf d -> 0 <= chb_m41 d < 256.
Proof.
  intros d WF. pose proof (vw_prog _ WF) as WP. unfold chb_m41. destruct (d_fe d <=? d_pc d); [lia|].
  unfold znth. destruct (Z.ltb_spec (d_pc d) 0); [lia|].
  destruct (nth_error (d_prog d) (Z.to_nat (d_pc d))) eqn:EN.
  - rewrite (nth_error_nth _ _ _ EN). exact (proj1 (Forall_forall _ _) WP _ (nth_error_In _ _ EN)).
  - rewrite nth_overflow by (apply nth_error_None; exact EN). lia.
Qed.

Lemma u8_val_model41 : forall (d : DS) c, mv_pc c = d_pc d -> mv_frame_end c = d_fe d ->
  Forall (fun b => 0 <= b < 256) (d_prog d) -> 0 <= d_pc d -> u8_val c (to_bytes (d_prog d)) = chb_m41 d.
Proof.
  intros d c E1 E2 FB PC. unfold u8_val, chb_m41. rewrite E1, E2.
  destruct (Z.ltb_spec (d_pc d) (d_fe d)); destruct (Z.leb_spec (d_fe d) (d_pc d)); try lia; try reflexivity.
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.zbyte_at_to_bytes; assumption.
Qed.

Lemma vm_rel_chd41 : forall hp PAY CFG (d : DS) c, vm_rel hp PAY CFG d c -> vm_rel hp PAY CFG (chd_m41 d) (set_pc c (u8_pc c)).
Proof.
  intros hp PAY CFG d c R. pose proof R as (E1 & E2 & E3 & E4 & E5 & _). unfold chd_m41, u8_pc. rewrite E3, E5.
  destruct (Z.leb_spec (d_fe d) (d_pc d)); destruct (Z.ltb_spec (d_pc d) (d_fe d)); try lia.
  - pose proof (vm_rel_sd_pc41 hp PAY CFG d c (d_pc d) R) as R'. rewrite sd_pc_same41 in R'. exact R'.
  - apply vm_rel_sd_pc41. exact R.
Qed.

Lemma vm_wf_chd41 : forall (d : DS), vm_wf d -> vm_wf (chd_m41 d).
Proof.
  intros d WF. pose proof (vw_cur _ WF) as CUR. unfold chd_m41. destruct (Z.leb_spec (d_fe d) (d_pc d)); [exact WF|].
  apply vm_wf_sd_pc41; [exact WF| lia].
Qed.

Lemma mf_sd_pc41 : forall (d : DS) x, d_pc d <= x <= d_fe d -> mf 0 d (sd_pc d x).
Proof. intros d x R. destruct d; constructor; cbn in *; try reflexivity; try lia; try (exists []; reflexivity). Qed.

Lemma mf_chd41 : forall (d : DS), d_pc d <= d_fe d -> mf 0 d (chd_m41 d).
Proof.
  intros d H. unfold chd_m41. destruct (Z.leb_spec (d_fe d) (d_pc d)); [apply mf_refl; lia| apply mf_sd_pc41; lia].
Qed.

Lemma chd_sd41 : forall (d : DS), exists x, chd_m41 d = sd_pc d x /\ d_pc d <= x <= Z.max (d_pc d) (d_fe d).
Proof.
  intros d. unfold chd_m41. destruct (Z.leb_spec (d_fe d) (d_pc d)).
  - exists (d_pc d). split; [symmetry; apply sd_pc_same41| lia].
  - exists (d_pc d + 1). split; [reflexivity| lia].
Qed.

Lemma choice_val41 : forall b (n : N), 0 <= b -> Z.of_N (Z.to_N b mod n) = b mod Z.of_N n.
Proof. intros b n H. rewrite N2Z.inj_mod, Z2N.id by lia. reflexivity. Qed.

Lemma cells_size_map_C8L41 : forall (l : list word), Z.of_nat (cells_size (map C8 l)) = 8 * Z.of_nat (length l).
Proof.
  induction l as [|x l IH]; [reflexivity|]. cbn [map cells_size length]. rewrite Nat2Z.inj_add, IH. cbn [csize]. lia.
Qed.

Lemma cells_size_C4_41 : forall w, Z.of_nat (cells_size [C4 w]) = 4.
Proof. intros w. reflexivity. Qed.

 
Lemma locals_C4_41 : forall segs (m : word -> option byte) A (bs : list byte), rw_cells segs m A [CB 248 bs] ->
  exists x y w, length x = 128%nat /\ length y = 116%nat /\ rw_cells segs m A [CB 128 x; C4 w; CB 116 y].
Proof.
  intros segs m A bs H.
  pose proof (proj1 (proj1 H)) as WF. cbn [cells_wf cell_wf] in WF. destruct WF as [LB _].
  pose proof (Step.rw_cells_cb_split segs m A [CB 248 bs] _ 128 4 H eq_refl eq_refl) as H2. cbn in H2.
  assert (L4 : length (firstn 4 (skipn 128 bs)) = 4%nat) by (rewrite length_firstn, length_skipn; lia).
  destruct (firstn 4 (skipn 128 bs)) as [|b0 [|b1 [|b2 [|b3 [|b4 r]]]]] eqn:EB; cbn in L4; try discriminate L4.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RDriver_kit.le4_of_bytes b0 b1 b2 b3) as [w Hw4].
  exists (firstn 128 bs), (skipn 132 bs), w.
  split; [rewrite length_firstn; lia|]. split; [rewrite length_skipn; lia|].
  destruct H2 as [[Wf Hb] Hw]. split; [split|].
  - cbn in Wf |- *. tauto.
  - cbn [cells_bytes cbytes] in Hb |- *. rewrite Hw4. exact Hb.
  - cbn [cells_size csize] in Hw |- *. exact Hw.
Qed.

Lemma locals_merge41 : forall segs (m : word -> option byte) A x y w, length x = 128%nat -> length y = 116%nat ->
  rw_cells segs m A [CB 128 x; C4 w; CB 116 y] -> rw_cells segs m A [CB 248 (x ++ le4 w ++ y)].
Proof.
  intros segs m A x y w Lx Ly [[Wf Hb] Hw]. split; [split|].
  - cbn [cells_wf cell_wf]. split; [rewrite !length_app, Mem.length_le4, Lx, Ly; reflexivity| exact I].
  - cbn [cells_bytes cbytes] in Hb |- *. rewrite !app_nil_r in *. exact Hb.
  - cbn [cells_size csize] in Hw |- *. exact Hw.
Qed.

 
Lemma gzrep_gzerror_cells41 : forall segs gz_defrep gz_infrep (m : word -> option byte) L p g,
  GzStateP.gzrep segs gz_defrep gz_infrep m L p g -> 0 < p ->
  exists msg, GzqLeaf.gzerror_cells segs m p (GzStateS.gz_mode g) (GzStateS.gz_err g) msg.
Proof.
  intros segs gz_defrep gz_infrep m L p g HR P0.
  pose proof (GzqRepCellsP.gzrep_bounds segs gz_defrep gz_infrep m L p g HR) as (B0 & B1 & Hr).
  destruct HR as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                  Hs & Hc & L1 & L2 & L3 & L4 & _).
  unfold GzStateS.gz_ranges in Hr. exists (bv_unsigned (Z_to_bv 64 ma)).
  unfold GzqLeaf.gzerror_cells.
  split; [exact P0|]. split; [exact B1|]. split; [tauto|]. split; [tauto|].
  split; [pose proof (bv_unsigned_in_range 64 (Z_to_bv 64 ma)) as R; unfold bv_modulus in R; exact R|].
  split; [pose proof (GzqRepCellsP.rw_cells_slice segs m p _ 4 1 Hc) as X; cbn in X; exact X|].
  split; [pose proof (GzqRepCellsP.rw_cells_slice segs m p _ 23 1 Hc) as X; cbn in X; exact X|].
  pose proof (GzqRepCellsP.rw_cells_slice segs m p _ 25 1 Hc) as X; cbn in X. rewrite Z_to_bv_bv_unsigned. exact X.
Qed.

 
Lemma errno_addr_tp41 : errno_addr (Z_to_bv 64 RATP) = RERRNO.
Proof. first [unfold errno_addr| idtac]. rewrite (unsigned_lit RATP) by (unfold RATP; lia). unfold RATP, RERRNO. reflexivity. Qed.

Lemma dinv_sd_pc41 : forall (d : DS) x, dinv d -> vm_wf (sd_pc d x) -> dinv (sd_pc d x).
Proof. intros d x [W L A H B I] W'. destruct d. constructor; cbn in *; assumption. Qed.
Lemma arm_room_sd_pc41 : forall (d : DS) x, arm_room d -> x <= d_fe d -> arm_room (sd_pc d x).
Proof. intros d x R X. destruct d. unfold arm_room in *. cbn in *. lia. Qed.

 
Lemma zliftS_at41 : forall {A} (m1 m2 : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) (d : DS),
  m1 (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) = m2 (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) ->
  ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m1 d = ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m2 d.
Proof.
  intros A m1 m2 d H. unfold ZHooksS.zliftS, bindD, getD, Monad.mbind, Monad.mret.
  cbn [ebind ITree.bind fst snd]. rewrite H. reflexivity.
Qed.

 
Lemma zliftS_exit_nolog41 : forall (segs : list Segment) {A} (garb : Z -> Z -> Z)
    (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) (d0 : DS) (a : A) (g : ZHooksS.zgS) (s0 : PState)
    (Q : A * DS -> PState -> machine_state -> Prop) (ms : machine_state),
  m (ZHooksS.hooksS garb) (ZHooksS.gs0 d0) = Prog.MRet (a, g) -> ZHooksS.gs_log g = [] ->
  implM segs (@ZHooksS.zliftS PState bptr raw_malloc raw_free A garb m d0) s0 Q ms ->
  implM segs (@ZHooksS.zliftS PState bptr raw_malloc raw_free A garb m d0) s0
    (fun r s' ms' => Q r s' ms' /\ d_blocks (snd r) = d_blocks d0) ms.
Proof.
  intros segs A garb m d0 a g s0 Q ms E L H.
  pose proof (ZliftSExitP.implMD_tallP segs _ (@ZHooksS.zliftS PState bptr raw_malloc raw_free A garb m) d0 s0 _ Q ms H
                (ZliftSExitP.zliftS_exit A garb m d0 a g s0 E)) as H2.
  eapply implM_mono; [exact H2|]. intros [a' d'] s' ms' [HQ (_ & (ps & _ & Ed) & _)]. cbn [fst snd] in *.
  split; [exact HQ|]. rewrite Ed, L. reflexivity.
Qed.

 
Lemma zliftS_exit_errno41 : forall (segs : list Segment) {A} (garb : Z -> Z -> Z)
    (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) (d0 : DS) (a : A) (g : ZHooksS.zgS) (s0 : PState)
    (Q : A * DS -> PState -> machine_state -> Prop) (ms : machine_state),
  m (ZHooksS.hooksS garb) (ZHooksS.gs0 d0) = Prog.MRet (a, g) ->
  implM segs (@ZHooksS.zliftS PState bptr raw_malloc raw_free A garb m d0) s0 Q ms ->
  implM segs (@ZHooksS.zliftS PState bptr raw_malloc raw_free A garb m d0) s0
    (fun r s' ms' => Q r s' ms' /\ DslZlibS.zt_errno (d_t (snd r)) = ZHooksS.gs_errno g) ms.
Proof.
  intros segs A garb m d0 a g s0 Q ms E H.
  pose proof (ZliftSExitP.implMD_tallP segs _ (@ZHooksS.zliftS PState bptr raw_malloc raw_free A garb m) d0 s0 _ Q ms H
                (ZliftSExitP.zliftS_exit A garb m d0 a g s0 E)) as H2.
  eapply implM_mono; [exact H2|]. intros [a' d'] s' ms' [HQ (_ & (ps & _ & Ed) & _)]. cbn [fst snd] in *.
  split; [exact HQ|]. rewrite Ed. destruct d0. reflexivity.
Qed.

 
Lemma ztinv_t41 : forall (d : DS) sy e, ZtInvU.ztinv d -> - 2 ^ 31 <= e < 2 ^ 31 ->
  ZtInvU.ztinv (sd_t d (DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d) sy) e)).
Proof.
  intros d sy e Z ER. destruct d. destruct d_t.
  unfold ZtInvU.ztinv in Z |- *.
  lazymatch goal with
  | |- _ /\ _ /\ _ /\ _ /\ _ /\ _ /\ _ /\ _ /\ _ /\ _ /\ _ /\ _ /\ _ =>
      destruct Z as (Z1 & Z2 & Z3 & Z4 & Z5 & Z6 & Z7 & Z8 & Z9 & Z10 & Z11 & Z12 & _);
      exact (conj Z1 (conj Z2 (conj Z3 (conj Z4 (conj Z5 (conj Z6 (conj Z7 (conj Z8 (conj Z9 (conj Z10 (conj Z11
               (conj Z12 ER))))))))))))
  | |- _ => exact Z
  end.
Qed.

 
Lemma ztinv_gsm41 : forall (d : DS), ZtInvU.ztinv d -> ZtInvU.GZ_SLOT_MODE d.
Proof.
  intros d Z. unfold ZtInvU.ztinv in Z.
  destruct Z as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Z).
  lazymatch type of Z with
  | _ /\ _ => exact (proj1 Z)
  | _ => exact Z
  end.
Qed.

 
Lemma mf_zexit41 : forall (d d' : DS) hs k, ZliftSExitP.zexit_shape d d' ->
  d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + k -> d_pc d <= d_fe d -> 0 <= k -> mf k d (sd_h d' hs).
Proof.
  intros d d' hs k E A P K. rewrite E. destruct d. cbn in *.
  constructor; cbn; try reflexivity; try lia; try (exists []; reflexivity).
Qed.



Lemma runU_refile41 : forall (d0 d' : DS) (slot : N) (he : handle DslZlibS.zobj) (g1 : GzStateS.gzst),
  d_h d' = d_h d0 -> d_steps d' = d_steps d0 -> (slot < 16)%N -> length (d_h d') = 16%nat ->
  (forall i g, (i < 16)%N -> h_p (nthN i (d_h d0) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d0) g) ->
  h_p he = Some (ZO_gz g1) -> GzBoundS.gz_runU (d_steps d0) g1 ->
  forall i g, (i < 16)%N -> h_p (nthN i (d_h (sd_h d' (set_nthN slot (d_h d') he))) h_empty) = Some (ZO_gz g) ->
    GzBoundS.gz_runU (d_steps (sd_h d' (set_nthN slot (d_h d') he))) g.
Proof.
  intros d0 d' slot he g1 DH DS SL LN GB HP1 GB1 i g Hi Hg.
  change (d_h (sd_h d' (set_nthN slot (d_h d') he))) with (set_nthN slot (d_h d') he) in Hg.
  change (d_steps (sd_h d' (set_nthN slot (d_h d') he))) with (d_steps d').
  rewrite DS. rewrite set_nthN_set_nth, nthN_nth in Hg.
  destruct (N.eq_dec i slot) as [->|NE].
  - rewrite nth_set_nth_same in Hg by (rewrite LN; clear - SL; lia).
    rewrite HP1 in Hg. injection Hg as E1. subst g. exact GB1.
  - rewrite nth_set_nth_other in Hg by (intros HH; apply NE; apply N2Nat.inj; exact HH).
    rewrite <- nthN_nth, DH in Hg. exact (GB i g Hi Hg).
Qed.

 
Lemma runU_take1_41 : forall s g, 0 <= s <= GzBoundS.GZ_STEPS_MAX -> GzBoundS.gz_runU s g ->
  0 < GzStateS.gz_have g < 2 ^ 32 -> GzBoundS.gz_runU s (GzRdOpsM.gz_take1 g).
Proof.
  intros s g S (L & B) H. unfold GzBoundS.gz_lowU, GzBoundS.gz_sum, GzBoundS.GZ_STEP, GzBoundS.GZ_STEPS_MAX in *.
  unfold GzRdOpsM.gz_take1, GzStateS.gz_set_x, GzStateS.gz_set_pos, GzStateS.gz_set_next, GzStateS.gz_set_have.
  unfold GzBoundS.gz_runU, GzBoundS.gz_lowU, GzBoundS.gz_sum, GzBoundS.GZ_STEP.
  cbn [GzStateS.gz_pos GzStateS.gz_skip GzStateS.gz_have].
  rewrite SU_A41_H.s64_small41U by lia. lia.
Qed.



Lemma gzgetc_sz41 : forall garb (f : nat) fuel sfuel ffuel g, GzReadSzPf.SZ0 g -> 0 < GzStateS.gz_want g ->
  GzReadSzPf.pk (fun r => GzReadSzPf.SZ0 (snd r))
    (GzRdOpsM.gzgetc_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
       (@GzReadFuel.rd_decomp StrError.strerror_m f) (ZHooksS.hooksS garb) fuel sfuel ffuel g).
Proof.
  intros garb f fuel sfuel ffuel g Z0 W. unfold GzRdOpsM.gzgetc_m.
  match goal with |- GzReadSzPf.pk _ (if ?c then _ else _) => destruct c end;
    [apply GzReadSzPf.pk_ret; exact Z0|].
  match goal with |- GzReadSzPf.pk _ (if ?c then _ else _) => destruct c end;
    [apply GzReadSzPf.pk_ret; exact Z0|].
  apply (GzReadSzPf.pk_bind (fun g1 => GzReadSzPf.SZ0 g1 /\ 0 < GzStateS.gz_want g1)).
  - unfold GzRdOpsM.gz_again_clear.
    match goal with |- GzReadSzPf.pk _ (if ?c then _ else _) => destruct c end.
    + eapply GzReadSzPf.pk_mono; [apply GzReadSzPf.er_fr4 |].
      intros g1 ((S1 & W1) & H1 & A1). unfold GzReadSzPf.SZ0 in *.
      split; [rewrite S1, H1, A1; exact Z0 | rewrite W1; exact W].
    + apply GzReadSzPf.pk_ret. split; [exact Z0 | exact W].
  - intros g1 (Z1 & W1).
    match goal with |- GzReadSzPf.pk _ (if ?c then _ else _) => destruct c end.
    + apply GzReadSzPf.pk_ret. exact Z1.
    + apply (GzReadSzPf.pk_bind (fun r => GzReadSzPf.szr g1 (snd r))); [apply GzReadSzPf.read_sz; [exact Z1 | exact W1] |].
      intros r (Zr & _). destruct (fst r) as [|b t]; apply GzReadSzPf.pk_ret; exact Zr.
Qed.



Lemma rhinvC_of_rdW41 : forall m L p g, GzReadM.gz_rhinv g -> GzReadRun.gz_rdW g ->
  (GzStateS.gz_how g = GzStateS.COPY -> GzStateS.gz_avail_in g = 0) ->
  (GzStateS.gz_size g = 0 -> GzStateS.gz_how g = GzStateS.LOOK /\ GzStateS.gz_again g = 0) ->
  GzEAKeepLoad.gz_ea g -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC m L p g.
Proof.
  intros m L p g RH (WB & WQ & UI) CP0 SZ0 EA. cbv [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC].
  repeat (apply conj; [assumption |]). assumption.
Qed.



Lemma rhinvC_parts41 : forall m L p g, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC m L p g ->
  GzReadM.gz_rhinv g /\ OIdef.WQ g /\ OIdef.GzUI g /\ OIdef.GzWB g
  /\ (GzStateS.gz_how g = GzStateS.COPY -> GzStateS.gz_avail_in g = 0).
Proof. intros m L p g H. cbv [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC] in H. tauto. Qed.

 
Lemma msgok_of_rep41 : forall segs gd gi (m : word -> option byte) L p g, GzStateP.gzrep segs gd gi m L p g ->
  GzReadRun.gz_msgok g.
Proof.
  intros segs gd gi m L p g HR.
  destruct HR as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                  _ & _ & _ & _ & _ & _ & _ & (_ & _ & Hmsg & _) & _).
  unfold GzReadRun.gz_msgok. intros E. unfold GzStateP.msg_ok in Hmsg.
  destruct (GzStateS.gz_msg g) as [|b s]; [reflexivity| destruct Hmsg as (He & _); contradiction].
Qed.

Section SU41.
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
   
  Variable GZGETC_DEPTH_SU : Z.

   
  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
  Hypothesis LR_KINDS : LR_KINDS_lawSU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC librep hp.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawSU hp.
  Hypothesis LR_HP_SOME : LR_HP_SOME_lawSU hp.
  Hypothesis LR_REFILE_GZ : LR_REFILE_GZ_lawSU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC librep.
  Hypothesis LR_ZTINV : LR_ZTINV_lawSU librep.
  Hypothesis LR_BLKS : LR_BLKS_lawSU librep.
   
  Hypothesis Z41S : zstepS 41%N = @GzRdArmsS.op_gz_getc PState bptr raw_malloc raw_free ps_so set_so_ps StrError.strerror_m
                                    (@GzErrorS.gz_error_h) (fun G => @GzReadFuel.rd_look StrError.strerror_m G)
                                    (fun G => @GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL G).
  Hypothesis BK41S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 41%N.
  Hypothesis BKK41S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 41%N.
   
  Hypothesis NOTE : note_siteGSU.note_siteGSU_stmt.
  Hypothesis GZGETC_LE : 32 <= GZGETC_DEPTH_SU <= GzCloseS.GZCLOSE_STACK_S.
   
  Hypothesis GZG : @GzRdOpsSU.gzgetc_stmtW2_U rc GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU
                     GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU
                     GzCallConcU.gzc_prelro0U GzCallConcU.gzc_bmapU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC GZGETC_DEPTH_SU.
   
  Hypothesis RUNK : GzRdRunW.gzgetc_runK_stmt.
   
  Hypothesis GZEA : forall m L p g, GzStateP.gz_handle_inv psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC
                      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC m L p g -> GzStateS.gz_mode g = GzStateS.GZ_READ ->
                      (GzStateS.gz_how g <> GzStateS.COPY -> GzStateS.gz_eof g <> 0 ->
                       GzStateS.gz_again g = 0 \/ GzStateS.gz_avail_in g = 0).
   
  Hypothesis GZOK : forall m L p g, GzStateP.gz_handle_inv psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC
                      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC m L p g -> List.NoDup (GzStateS.gz_blks g) -> GzCloseRunS.gzclose_ok g.
   
  Hypothesis GZSZ0 : forall m L p g, GzStateP.gz_handle_inv psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC
                       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC m L p g -> GzStateS.gz_mode g = GzStateS.GZ_READ ->
                       (GzStateS.gz_size g = 0 -> GzStateS.gz_how g = GzStateS.LOOK /\ GzStateS.gz_again g = 0).
   
  Hypothesis ZTERR41 : forall (d : DS), ZtInvU.ztinv d -> - 2^31 <= DslZlibS.zt_errno (d_t d) < 2^31.

   
  Lemma presSU_monoG41 : forall F (W W' : Z -> Prop) (m m' : mem), presSU F W m m' -> (forall a, W a -> W' a) -> presSU F W' m m'.
  Proof using.
    intros F W W' m m' P H a Ha HC. apply P; [exact Ha|].
    unfold pclientSU in *. destruct HC as [[H1 H2]|HC]; [left; split; [exact H1| intros X; apply H2, H, X]| right; exact HC].
  Qed.

   
  Lemma presSU_V_of_munch41 : forall F st L (Wl : list (Z * Z)) (m m' : mem),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP st (ac_lb F ++ L) m -> ATOP <= ac_sp F - SU_DS_FRAME ->
    munch Wl m m' -> wmono psegsUS m m' -> Forall (fun iv : Z * Z => forall a, fst iv <= a < snd iv -> winVSU F a) Wl ->
    presSU F (winVSU F) m m'.
  Proof using.
    intros F st L Wl m m' HP SPA MU WM FW a Ha HC. pose proof ATOP_lo as AL. split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    assert (OUT : forall x, ~ winVSU F x -> outside Wl x).
    { intros x Hx. clear MU. induction Wl as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
      split; [| apply IH; exact F2]. intros R. apply Hx. apply F1. exact R. }
    apply OUT. unfold pclientSU, winVSU, PRELRO_LO, GLOBALS_TOP, SU_V_OFF, SU_DS_FRAME in *.
    destruct HC as [[H1 H2]|[HC|[HC NU]]]; [exact H2| |].
    - destruct HC as (b & Hb & Hr). pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (_ & _ & _ & R4 & _). lia.
    - lia.
  Qed.

   
  Lemma presSU_of_munchG41 : forall F (Wp : Z -> Prop) (Wl : list (Z * Z)) (m m' : mem),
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

  

  Lemma tail41U : forall F (d : DS) (m : mem) sv (loc : list byte) fc FR s (d4 : DS) (m3 : mem) c2 pv g' c0 (v : N) (k : Z)
      (x1 t0 t1 t2 x10 x11 x12 x13 x14 x15 x16 x17 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    suactx_ok F -> frm0 fc -> length sv = 13%nat ->
    MemInvSUc librep hp F d4 s m3 c2 -> mem_inv psegsUS m3 ->
    (exists L, GzStateP.gzrep psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m3 L pv g') ->
    0 < pv -> pv mod 8 = 0 -> pv + 248 <= ATOP ->
    rw_cells psegsUS m3 (ac_sp F - SU_DS_FRAME) [CB 248 loc] ->
    rw_cells psegsUS m3 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv) ->
    presSU F (winArmSU F) m m3 ->
    mf k d d4 -> 0 <= k <= 9 -> d_pc d4 <= d_fe d4 -> d_out_bytes d4 + 239 < 2^63 ->
    -2^31 <= c0 < 2^31 -> (v = 0%N \/ v = 1%N) ->
    implM psegsUS
      ((znote ps_so set_so_ps (SU_A41_note.gc41_line v c0 (GzRdArmsS.gz_errS g') (GzRdArmsS.gz_eofS g'));;;
        ret (if c0 <? 0 then DSL_LIBERR else DSL_OK)) d4)
      s (arm_postSU librep hp F 41 d m sv (wz (ac_gp F)) (wz RATP))
      (MS (mkR x1 (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 (Z_to_bv 64 (ac_sp F + SU_V_OFF))
              (Z_to_bv 64 (Z.of_N v)) x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 pv) (Z_to_bv 64 c0)
              s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (Z_to_bv 64 S41_JOIN) fc None m3 (seg_rom psegsUS)).
  Proof using LR_FRAME LR_VM NOTE.
    intros F d m sv loc fc FR s d4 m3 c2 pv g' c0 v k x1 t0 t1 t2 x10 x11 x12 x13 x14 x15 x16 x17 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6 AOK FC LSV MC3 MI3 [L4 GR4] POS PAL PVA LOC3 SV3 PRA3 MF4 KB PC4 OB CR VB.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC).
    pose proof ATOP_lo as AL.
    destruct (proj1 (MemInvSUc_NL librep hp F d4 s m3 c2) MC3) as (LA4 & LBL4 & MNL4 & LR4).
    pose proof MNL4 as (V4 & REL4 & WF4 & CH4 & SCR4 & HP4 & BRK4 & AEF4 & SO4 & PAY4 & CFG4 & B14 & B24 & B34 & ERR4
                        & SOP4 & PRE4 & SYS4 & SB4 & MEMI4 & ST4 & AUX4 & GZB4).
    assert (SPA : ATOP <= ac_sp F - SU_DS_FRAME) by (unfold ARM_STACK_SU in ARS; lia).
     
    destruct (locals_C4_41 psegsUS m3 _ loc LOC3) as (lx & ly & lw & Llx & Lly & SPL3).
    assert (CW3 : rw_cells psegsUS m3 (ac_sp F - SU_DS_FRAME + 128) [C4 lw]).
    { pose proof (GzqRepCellsP.rw_cells_slice psegsUS m3 _ _ 1 1 SPL3) as X. cbn in X. exact X. }
     
    destruct (gzrep_gzerror_cells41 psegsUS _ _ m3 _ pv g' GR4 POS) as (msg & GEC3).
    assert (MODE3 : GzqLeaf.gz_mode_ok (GzStateS.gz_mode g') = true).
    { destruct GR4 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & _ & _ & _ & _ & _ & _ & _ & _ & _ & MD & _).
      unfold GzqLeaf.gz_mode_ok. destruct MD as [-> | ->]; [reflexivity| apply orb_true_r]. }
    pose proof (GzqRepCellsP.gzrep_gzeof_cells psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m3 _ pv g' GR4
                  ltac:(lia)) as (EF1 & EF2 & EF3 & EF4 & EF5 & EF6).
     
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
    eapply (ss41_join _ (ac_sp F - SU_DS_FRAME) lw m3 FR fc); [exact MI3| exact CW3|].
    intros m4 CW4 MU4 WM4 MI4.
    assert (TR34 : forall A cs, rw_cells psegsUS m3 A cs -> A + Z.of_nat (cells_size cs) <= pv + 248 ->
                   rw_cells psegsUS m4 A cs).
    { intros A cs HC HB. eapply (rw_cells_transport psegsUS); [exact HC | exact MU4 | exact WM4 |].
      cbn [disjoint_from]. split; [| exact I]. left. lia. }
    assert (GEC4 : GzqLeaf.gzerror_cells psegsUS m4 pv (GzStateS.gz_mode g') (GzStateS.gz_err g') msg).
    { destruct GEC3 as (G1 & G2 & G3 & G4 & G5 & C1 & C2 & C3).
      split; [exact G1|]. split; [exact G2|]. split; [exact G3|]. split; [exact G4|]. split; [exact G5|].
      split; [eapply (rw_cells_transport psegsUS); [exact C1| exact MU4| exact WM4| cbn [disjoint_from cells_size csize]; lia]|].
      split; [eapply (rw_cells_transport psegsUS); [exact C2| exact MU4| exact WM4| cbn [disjoint_from cells_size csize]; lia]|].
      eapply (rw_cells_transport psegsUS); [exact C3| exact MU4| exact WM4| cbn [disjoint_from cells_size csize]; lia]. }
    eapply (GzqLeafPfU.gzerror_stmtSU_proof _ pv (ac_sp F - SU_DS_FRAME + 128) (GzStateS.gz_mode g') (GzStateS.gz_err g') msg
              m4 FR fc).
    { exact MI4. }
    { right. split; [exact GEC4| unfold GzHandleSU.gz_ptrU; split; lia]. }
    { right. pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
      split; [lia|]. split; [unfold SU_DS_FRAME, SU_TR_FRAME in *; lia|].
      split; [unfold SU_DS_FRAME; Z.div_mod_to_equations; lia|].
      split; [exists (Z_to_bv 64 0); exact CW4| right; lia]. }
    { intros e11 e12 e13 NS. exfalso. unfold GzqLeaf.gzerror_stores in NS. rewrite MODE3 in NS.
      rewrite (proj2 (Z.eqb_neq pv 0)) in NS by lia.
      rewrite (proj2 (Z.eqb_neq (ac_sp F - SU_DS_FRAME + 128) 0)) in NS by lia.
      cbn in NS. discriminate NS. }
    intros m5 e11 e12 e13 STO CE5 MU5 WM5 MI5.
     
    rewrite (ret_pc_even S41_RET_GZERR) by (unfold S41_RET_GZERR; cbn; lia).
    pose proof GEC4 as (_ & _ & _ & ER4 & _). unfold GzStateS.gz_s32 in ER4.
    eapply (ss41_err _ (ac_sp F - SU_DS_FRAME) (GzStateS.gz_err g')); [exact ER4| exact MI5| exact CE5|].
    replace (ac_sp F - SU_DS_FRAME + 128 + 4) with (ac_sp F - SU_DS_FRAME + 132) in MU5 by lia.
    assert (MU35 : munch [(ac_sp F - SU_DS_FRAME + 128, ac_sp F - SU_DS_FRAME + 132)] m3 m5)
      by (eapply munch_trans; [exact MU4 | exact MU5]).
    assert (WM35 : wmono psegsUS m3 m5) by (eapply wmono_trans; [exact WM4 | exact WM5]).
    assert (TR35 : forall A cs, rw_cells psegsUS m3 A cs -> A + Z.of_nat (cells_size cs) <= pv + 248 ->
                   rw_cells psegsUS m5 A cs).
    { intros A cs HC HB. eapply (rw_cells_transport psegsUS); [exact HC | exact MU35 | exact WM35 |].
      cbn [disjoint_from]. split; [| exact I]. left. lia. }
    eapply (GzqLeafPfU.gzeof_stmtSU_proof _ pv (GzStateS.gz_mode g') (GzStateS.gz_past g') m5).
    { exact MI5. }
    { right. split; [| unfold GzHandleSU.gz_ptrU; split; lia].
      unfold GzqLeaf.gzeof_cells. split; [exact EF1|]. split; [exact EF2|]. split; [exact EF3|]. split; [exact EF4|].
      split; [exact (TR35 _ _ EF5 ltac:(cbn [cells_size csize]; lia)) | exact (TR35 _ _ EF6 ltac:(cbn [cells_size csize]; lia))]. }
    intros y11 y12.
     
    rewrite (ret_pc_even S41_RET_GZEOF) by (unfold S41_RET_GZEOF; cbn; lia).
    eapply ss41_note. apply evt_done. cbv beta.
     
    unfold GzRdArmsS.gz_errS, GzRdArmsS.gz_eofS.
    set (ef := if GzStateS.gz_mode g' =? GzStateS.GZ_READ then GzStateS.gz_past g' else 0).
    assert (EOFV : GzqLeaf.gzeof_val pv (GzStateS.gz_mode g') (GzStateS.gz_past g') = ef)
      by (unfold GzqLeaf.gzeof_val, ef; rewrite (proj2 (Z.eqb_neq pv 0)) by lia; reflexivity).
    rewrite EOFV.
    assert (EFR : -2^31 <= ef < 2^31) by (unfold ef; destruct (GzStateS.gz_mode g' =? GzStateS.GZ_READ); [exact EF4 | lia]).
     
    assert (ST5 : stk psegsUS m5 (ac_lo F) (ac_sp F)).
    { destruct (stk_split psegsUS m3 (ac_lo F) (ac_sp F - SU_DS_FRAME + 128) (ac_sp F) ST4
                  ltac:(unfold ARM_STACK_SU, SU_DS_FRAME in *; lia)) as [SA5 SB5].
      destruct (stk_split psegsUS m3 (ac_sp F - SU_DS_FRAME + 128) (ac_sp F - SU_DS_FRAME + 132) (ac_sp F) SB5
                  ltac:(unfold ARM_STACK_SU, SU_DS_FRAME in *; lia)) as [_ SC5].
      pose proof (stk_of_rw_cells psegsUS m5 _ _ CE5) as SM5. rewrite cells_size_C4_41 in SM5.
      replace (ac_sp F - SU_DS_FRAME + 128 + 4) with (ac_sp F - SU_DS_FRAME + 132) in SM5 by lia.
      eapply (stk_merge psegsUS m5 (ac_lo F) (ac_sp F - SU_DS_FRAME + 128) (ac_sp F));
        [ eapply (stk_transport_disjoint psegsUS); [exact SA5 | exact MU35 | exact WM35 | cbn [disjoint_from]; lia]
        | eapply (stk_merge psegsUS m5 _ (ac_sp F - SU_DS_FRAME + 132) (ac_sp F));
            [ exact SM5
            | eapply (stk_transport_disjoint psegsUS); [exact SC5 | exact MU35 | exact WM35 | cbn [disjoint_from]; lia]
            | unfold ARM_STACK_SU, SU_DS_FRAME in *; lia ]
        | unfold ARM_STACK_SU, SU_DS_FRAME in *; lia ]. }
    assert (V5 : VAT psegsUS m5 (ac_sp F + SU_V_OFF) c2).
    { unfold VAT in *. eapply (rw_cells_transport psegsUS); [exact V4 | exact MU35 | exact WM35 |].
      rewrite vcells_size. cbn [disjoint_from]. unfold SU_V_OFF, SU_DS_FRAME in *; lia. }
    assert (MC5 : MemInvSUc librep hp F d4 s m5 c2).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d4 d4 s m3 m5
                [(ac_sp F - SU_DS_FRAME + 128, ac_sp F - SU_DS_FRAME + 132)] c2 c2);
        first [ exact AOK | exact MC3 | exact MU35 | exact WM35 | exact MI5 | exact ST5 | exact V5 | exact REL4
              | exact WF4 | reflexivity | apply Z.le_refl
              | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow; repeat constructor; cbn; unfold ARM_STACK_SU, SU_DS_FRAME, SU_V_OFF in *; lia)
              | lia
              | (match goal with |- ?G => idtac "MC5_LEFT" G end; fail 1) ]. }
     
    assert (LX5 : rw_cells psegsUS m5 (ac_sp F - SU_DS_FRAME) [CB 128 lx]).
    { pose proof (GzqRepCellsP.rw_cells_slice psegsUS m3 _ _ 0 1 SPL3) as X. cbn in X. rewrite ?Z.add_0_r in X.
      eapply (rw_cells_transport psegsUS); [exact X| exact MU35| exact WM35| cbn [cells_size csize disjoint_from]; lia]. }
    assert (LY5 : rw_cells psegsUS m5 (ac_sp F - SU_DS_FRAME + 132) [CB 116 ly]).
    { pose proof (GzqRepCellsP.rw_cells_slice psegsUS m3 _ _ 2 1 SPL3) as X. cbn in X.
      eapply (rw_cells_transport psegsUS); [exact X| exact MU35| exact WM35| cbn [cells_size csize disjoint_from]; lia]. }
    assert (LOC5 : rw_cells psegsUS m5 (ac_sp F - SU_DS_FRAME) [CB 248 (lx ++ le4 (Z_to_bv 64 (GzStateS.gz_err g')) ++ ly)]).
    { apply locals_merge41; [exact Llx| exact Lly|].
      apply (proj2 (Startup_kit.rw_cells_app psegsUS m5 _ [CB 128 lx] [C4 (Z_to_bv 64 (GzStateS.gz_err g')); CB 116 ly])).
      split; [exact LX5|].
      apply (proj2 (Startup_kit.rw_cells_app psegsUS m5 _ [C4 (Z_to_bv 64 (GzStateS.gz_err g'))] [CB 116 ly])).
      split.
      - match goal with |- rw_cells _ _ ?A _ => replace A with (ac_sp F - SU_DS_FRAME + 128) by (cbn; lia) end. exact CE5.
      - match goal with |- rw_cells _ _ ?A _ => replace A with (ac_sp F - SU_DS_FRAME + 132) by (cbn; lia) end. exact LY5. }
    assert (SV5 : rw_cells psegsUS m5 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv)).
    { pose proof (cells_size_map_C8L41 sv) as CS. rewrite LSV in CS.
      eapply (rw_cells_transport psegsUS); [exact SV3| exact MU35| exact WM35| cbn [disjoint_from]; unfold SU_DS_SAVES_OFF; lia]. }
    assert (FR5 : rw_cells psegsUS m5 (ac_sp F - SU_DS_FRAME)
                    ([CB 248 (lx ++ le4 (Z_to_bv 64 (GzStateS.gz_err g')) ++ ly)] ++ map C8 sv)).
    { apply (proj2 (Startup_kit.rw_cells_app psegsUS m5 _ _ _)). split; [exact LOC5|].
      match goal with |- rw_cells _ _ ?A _ =>
        replace A with (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) by (cbn [cells_size csize]; unfold SU_DS_SAVES_OFF; lia) end.
      exact SV5. }
    destruct (SU_A41_note.gc41_udec v VB) as (UL & UB).
     
    eapply implMD_bind.
    { eapply (NOTE librep hp LR_FRAME LR_VM towrite_proof_r2_proof.towrite_proof_r2 F (ac_sp F - SU_DS_FRAME) d4 s m5 c2
                SU_A41_note.ZF_gz_getc41
                (SU_A41_note.gc41_line v c0 (GzStateS.gz_err g') ef)
                (SU_A41_note.gc41_args v c0 (GzStateS.gz_err g') ef)
                S41_FMT [] ([CB 248 (lx ++ le4 (Z_to_bv 64 (GzStateS.gz_err g')) ++ ly)] ++ map C8 sv));
        [ exact AOK
        | exact MC5
        | exact FR5
        | pose proof (cells_size_map_C8L41 sv) as CS; rewrite LSV in CS; cbn [cells_size app csize]; unfold SU_DS_FRAME in *; lia
        | unfold SU_DS_FRAME; clear - A16; lia
        | lia
        | unfold SU_VNOTE_DEPTH, ARM_STACK_SU in *; lia
        | cbn [u64s map app concat]; apply bytes_at_nil; unfold SU_DS_FRAME, SU_TR_FRAME, ARM_STACK_SU in *; lia
        | exact SU_A41_note.gc41_fmt_static
        | apply SU_A41_note.gc41_args_static; assumption
        | apply SU_A41_note.gc41_renders_args; [destruct VB as [-> | ->]; cbn; lia | assumption | assumption | assumption]
        | apply SU_A41_note.gc41_fp_calls_args
        | apply SU_A41_note.gc41_line_len; exact UL
        | apply SU_A41_note.gc41_line_bytes; exact UB
        | unfold zlength; cbn [length Z.of_nat]; unfold SU_V_OFF, SU_DS_FRAME; lia
        | exact OB
        | exact FC ]. }
    cbv beta. intros [] d8 st8 ms8 PO8.
    destruct PO8 as (o0 & o1 & o2 & p0 & p1 & p2 & p3 & p4 & p5 & p6 & p7 & o3 & o4 & o5 & o6 & FR8 & fc8 & m8 & -> & FC8 & Ed8
                     & MC8 & FRM8 & PR58 & MU8 & WM8).
    cbn [snd] in Ed8. subst d8. cbn [snd] in MC8.
     
    pose proof (SU_A41_note.gc41_line_len v c0 (GzStateS.gz_err g') ef UL) as LL1.
    assert (MF48 : mf 1 d4 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true (SU_A41_note.gc41_line v c0 (GzStateS.gz_err g') ef) d4))
      by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d_mf; [lia| exact PC4]).
    assert (MF08 : mf (k + 1) d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true (SU_A41_note.gc41_line v c0 (GzStateS.gz_err g') ef) d4))
      by (eapply mf_trans; [exact MF4| exact MF48| lia| lia]).
    assert (AF8 : arm_frame d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true (SU_A41_note.gc41_line v c0 (GzStateS.gz_err g') ef) d4))
      by (eapply mf_arm_frame; [exact MF08| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
     
    assert (KBL : forall b a, In b (ac_lb F) -> blk_addr b <= a < blk_addr b + blk_size b -> a < ac_sp F - SU_DS_FRAME).
    { intros b a Hb Hr. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP4 (in_or_app _ _ _ (or_introl Hb)))
        as (_ & _ & _ & R4 & _). unfold ARM_STACK_SU, SU_DS_FRAME in *. lia. }
    assert (GT : GLOBALS_TOP <= ac_sp F - SU_DS_FRAME) by (unfold GLOBALS_TOP, ARM_STACK_SU, SU_DS_FRAME in *; lia).
    assert (PR35 : presSU F (winArmSU F) m3 m5).
    { eapply presSU_of_munchG41; [exact KBL| exact GT| exact MU35| exact WM35|].
      apply Forall_cons; [| apply Forall_nil]. cbn [fst snd]. intros q Hq.
      split; [right; unfold winDSU, SU_DS_SAVES_OFF; lia| lia]. }
    assert (PR08 : presSU F (winArmSU F) m m8).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [| eapply presSU_monoG41; [exact PR58| intros q X; left; exact X]].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PRA3| exact PR35]. }
     
    pose proof (proj1 (Startup_kit.rw_cells_app psegsUS _ _ [_] _) FRM8) as [LO8 SV8].
    match type of SV8 with rw_cells _ _ ?A _ =>
      replace A with (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) in SV8 by (cbn [cells_size csize]; unfold SU_DS_SAVES_OFF; lia) end.
     
    rewrite (ret_pc_even S41_RET_NOTE) by (unfold S41_RET_NOTE; cbn; lia).
    apply implMD_ret.
    eapply (ss41_tail _ c0 m8 FR8 fc8); [exact CR|].
    apply evt_done.
    unfold arm_postSU. cbv beta iota.
    do 31 eexists.
    split; [reflexivity|].
    split; [exact FC8|].
    split; [destruct (c0 <? 0); cbv [DSL_OK DSL_LIBERR]; lia|].
    split; [eexists; exact MC8|].
    split; [exact SV8|].
    split; [exact LO8|].
    split; [exact PR08| exact AF8].
  Qed.


  

  Lemma gzgetc_nr41X : forall p g,
    @GzRdOpsP.rdo_contractX rc psegsUS AddrUS.d_fabsent GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU
      GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
      GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U GzCallConcU.gzc_bmapU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC _
      (fun _ _ LBL LBL' => LBL' = LBL) GZGETC_DEPTH_SU 0 AddrUS.f_gzgetc
      (fun hk => GzRdOpsM.gzgetc_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
                   (@GzReadFuel.rd_decomp StrError.strerror_m 0) hk 0 0 0 g) fst p g
      (GzRdOpsP.no_args3 p) (fun g0 => GzHandleSU.gz_ptrU p /\ gz_mode g0 <> GZ_READ) (fun _ _ _ => True) GzReadP.no_buf
      (GzRdOpsP.rdo_nrpost psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC (-1, g) snd p g).
  Proof using GZGETC_LE.
    pose proof GZGETC_LE as HDG.
    intros p g. unfold GzRdOpsP.rdo_contractX.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc lo B Hargs Hpre Hrep HIH Hm _ _.
    unfold GzRdOpsP.no_args3 in Hargs. destruct Hm as (HPU & Hm).
    pose proof (bv_unsigned_in_range _ a0) as A0R. unfold bv_modulus in A0R. cbn in A0R. rewrite Hargs in A0R.
    set (L := GzCallConcU.gzc_bmapU (DState.d_blocks d) LBL) in *.
    pose proof (GzRdOpsNrSU.nr_modeU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC _ _ _ _ Hrep Hm) as HW.
    apply GzRdOpsNrSU.nr_implMU with (r := (-1, g)).
    { unfold GzRdOpsM.gzgetc_m. destruct (gz_mode g =? GZ_READ) eqn:E.
      - apply Z.eqb_eq in E. contradiction.
      - reflexivity. }
    pose proof Hrep as Hrep0. unfold GzReadP.rep, GzStateP.gzrep in Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & _ & Hc & L1 & L2 & L3 & L4 & _).
    pose proof Hpre as Hpre0. destruct Hpre0 as (Hdpre & _).
    destruct Hdpre as (HR & _ & _ & _ & _ & HSYSP & _ & _ & HATOP & _).
    destruct HSYSP as (_ & HSTK & HLOD & HMI & _ & _).
    pose proof (GzRdOpsNrSU.nr_belowU GzCallConcU.gzc_RHEAPU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC
                  GzCallConcU.gzc_rheap_belowU _ _ _ _ _ _ Hrep HR HIH) as HPB.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR. cbn in SPR.
    set (q := bv_unsigned sp) in *.
    assert (Esp : sp = Z_to_bv 64 q) by (subst q; symmetry; apply Z_to_bv_bv_unsigned).
    rewrite Esp.
    apply (GzRdOpsNrSU.gzgetc_nr_machineU ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6 F fc m q lo p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 _ Hargs HPU HW Hc
             L1 L2 L3 L4 HSTK ltac:(lia) ltac:(lia) ltac:(lia) HMI).
    intros m' a0' a1' a2' a3' MU WM MI' ST' Hc' Ha0'. subst a0'. cbv beta iota.
    rewrite <- Esp.
    assert (Uq : forall x : word, (bv_unsigned x < q - 32 \/ q <= bv_unsigned x) -> m' x = m x)
      by (intros x Hx; exact (GzRdOpsNrSU.munch1_wordU m m' (q - 32) q x MU Hx)).
    pose proof (GzRdOpsNrSU.magree_of_munch1U m m' (q - 32) q MU WM) as MA.
    exists t0, t1, t2, a1', a2', a3', a4, a5, a6, a7, t3, t4, t5, t6, F, fc, m', LBL.
    split; [reflexivity|].
    split; [exact (GzRdOpsNrSU.nr_callpost GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU
                     GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU
                     GzCallConcU.gzc_prelro0U GzCallConcU.gzc_rheap_frameU GzCallConcU.gzc_rheap_belowU
                     GzCallConcU.gzc_rpres_stkU GzCallConcU.gzc_rauxv_frameU GzCallConcU.gzc_sched_frameU
                     GzCallConcU.gzc_sched_belowU GZGETC_DEPTH_SU 0 32 m m' st d LB LBL ra sp tp fc lo B q _ eq_refl
                     ltac:(lia) Hpre Uq MA WM MI' ST')|].
    split; [reflexivity|].
    unfold GzRdOpsP.rdo_nrpost. split; [reflexivity|]. split; [reflexivity|].
    exact (GzRdOpsNrSU.nr_reppost GzCallConcU.gzc_RHEAPU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC GzCallConcU.gzc_rheap_belowU
             GzReadFrameHU.gz_defrepC_heap_frame GzReadFrameHU.gz_infrepC_heap_frame
             m m' L p g st (LB ++ LBL) lo q 32 ltac:(lia) ltac:(lia) HATOP ltac:(lia) ltac:(lia) HR HIH Hrep Uq MA WM).
  Qed.

  

  Lemma call41U : forall F (d : DS) (m : mem) sv (loc : list byte) fc FR s (d2 : DS) (m2 : mem) c2 (slot : N)
      (e : handle DslZlibS.zobj) g (v : N)
      (x11 x12 x13 x14 x15 x16 x17 x19 s4 s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 t3 t4 t5 t6 : word),
    suactx_ok F -> frm0 fc -> length sv = 13%nat -> dinv d -> arm_room d ->
    SysState.sysm_file_size (DslZlibS.zt_sys (d_t d)) <= SysState.FILE_MAX
      /\ SysAbsentOk.sys_absent_ok (DslZlibS.zt_sys (d_t d)) -> gz_roomSU d ->
    (exists x, d2 = sd_pc d x /\ d_pc d <= x <= d_fe d) ->
    MemInvSUc librep hp F d2 s m2 c2 -> ExitKitUS.exit_kitSU m ->
    rw_cells psegsUS m2 (ac_sp F - SU_DS_FRAME) [CB 248 loc] ->
    rw_cells psegsUS m2 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv) ->
    presSU F (winArmSU F) m m2 ->
    (slot < 16)%N -> nthN slot (d_h d2) h_empty = e -> h_kind e = K_GZ -> h_p e = Some (ZO_gz g) ->
    0 < nthN slot (pws c2) 0 -> (v = 0%N \/ v = 1%N) ->
    implM psegsUS
      ((' (c, g') <-
          ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
            (fun hk => GzRdOpsM.gzgetc_m StrError.strerror_m (@GzErrorS.gz_error_h)
                         (fun G => @GzReadFuel.rd_look StrError.strerror_m G)
                         (fun G => @GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL G)
                         hk GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL g);;
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hstore slot K_GZ (ZO_gz g') (h_n e);;;
        znote ps_so set_so_ps (SU_A41_note.gc41_line v c (GzRdArmsS.gz_errS g') (GzRdArmsS.gz_eofS g'));;;
        ret (if c <? 0 then DSL_LIBERR else DSL_OK)) d2)
      s (arm_postSU librep hp F 41 d m sv (wz (ac_gp F)) (wz RATP))
      (MS (mkR (Z_to_bv 64 S41_RET_GZGETC) (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) (wz (ac_gp F)) (wz RATP) t0 t1 t2
              (Z_to_bv 64 (ac_sp F + SU_V_OFF)) (Z_to_bv 64 (Z.of_N v)) (Z_to_bv 64 (nthN slot (pws c2) 0))
              x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 (nthN slot (pws c2) 0)) x19 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (Z_to_bv 64 AddrUS.f_gzgetc) fc None m2 (seg_rom psegsUS)).
  Proof using GZEA GZG GZGETC_LE GZOK GZSZ0 LR_BLKS LR_FRAME LR_HP_NZ LR_HP_SOME LR_KINDS LR_REFILE_GZ LR_VM LR_ZTINV
              NOTE RUNK ZTERR41.
    intros F d m sv loc fc FR s d2 m2 c2 slot e g v x11 x12 x13 x14 x15 x16 x17 x19 s4 s5 s6 s7 s8 s9 s10 s11
      t0 t1 t2 t3 t4 t5 t6 AOK FC LSV DI AR FS GZROOM (xx & ED2 & PCB) MC2 XK LOC2 SV2 PRA2 SL EN EK HPG POS VB.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC).
    pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof AR as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in RM2, RM3.
    set (pv := nthN slot (pws c2) 0) in *.
    assert (DT2 : d_t d2 = d_t d) by (rewrite ED2; destruct d; reflexivity).
    assert (DH2 : d_h d2 = d_h d) by (rewrite ED2; destruct d; reflexivity).
    assert (SS2 : d_steps d2 = d_steps d) by (rewrite ED2; destruct d; reflexivity).
     
    assert (FS2 : SysState.sysm_file_size (DslZlibS.zt_sys (d_t d2)) <= SysState.FILE_MAX) by (rewrite DT2; exact (proj1 FS)).
    assert (SAO2 : SysAbsentOk.sys_absent_ok (DslZlibS.zt_sys (d_t d2))) by (rewrite DT2; exact (proj2 FS)).
    destruct (proj1 (MemInvSUc_NL librep hp F _ s m2 c2) MC2) as (LA2 & LBL2 & NL2 & LR2).
    pose proof NL2 as (V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & CB2 & AEF2 & SO2 & PAY2 & CFG2 & IB21 & IB22 & IB23 & ERR2
                       & UP2 & UR2 & SYS2 & SB2 & MEMI2 & ST2 & AUX2 & GB2).
    lazymatch type of GB2 with _ /\ _ => destruct GB2 as [GB2 ASTR2] | _ => idtac end.
    pose proof (vw_h_len _ WF2) as WHL2. pose proof (vw_h _ WF2) as WH2.
    assert (EIN : In e (d_h d2)) by (rewrite <- EN, nthN_nth; apply nth_In; rewrite WHL2; lia).
    assert (HPG2 : h_p (nthN slot (d_h d2) h_empty) = Some (ZO_gz g)) by (rewrite EN; exact HPG).
     
    assert (STP : 0 <= d_steps d - 1 <= GzBoundS.GZ_STEPS_MAX).
    { pose proof (di_wf _ DI) as WFd. pose proof (vw_steps _ WFd) as STV1. pose proof (vw_budget _ WFd) as STV2.
      pose proof (vw_step_max _ WFd) as STV3. destruct GZROOM as (STV0 & _).
      unfold GzBoundS.GZ_STEPS_MAX. clear - STV0 STV1 STV2 STV3. lia. }
    destruct (LR_KINDS m2 _ (pws c2) LA2 LBL2 LR2) as (KE & KG & _).
    pose proof (KG slot g SL HPG2) as GHI.
    pose proof GHI as (GR & GRD & GWR).
    pose proof (HStoreKitSU.gzrep_cells37U OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m2 _ pv g GR)
      as (CM & CS & CW & CE & (ma & CMSG) & BIS & P0 & P248 & GRG & GMODE).
    pose proof BIS as (k0 & Hk0 & HA0 & Hn0).
    assert (K0L : In k0 LBL2) by exact (LibBlkMap.bmap_In _ _ _ _ Hk0).
    assert (K0F : In k0 (ac_lb F ++ LA2 ++ LBL2)) by (apply in_or_app; right; apply in_or_app; right; exact K0L).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 K0F) as (KR1 & KR2 & KR3 & KR4 & KR5).
    assert (PVA : pv + 248 <= ATOP) by (clear - KR4 HA0 Hn0; lia).
    assert (PTR : 0 < pv /\ pv mod 8 = 0) by (split; [exact POS| rewrite <- HA0; clear - KR2; Z.div_mod_to_equations; lia]).
    assert (SPA : ATOP <= ac_sp F - SU_DS_FRAME) by (clear - ALO ARS; unfold ARM_STACK_SU in ARS; lia).
    pose proof (LR_BLKS m2 _ (pws c2) LA2 LBL2 LR2) as (PB2 & LBR2).
    assert (DI2 : dinv d2) by (rewrite ED2; apply dinv_sd_pc41; [exact DI | rewrite <- ED2; exact WF2]).
    pose proof (di_ids _ DI2) as [LT2 ND2].
    assert (AR2 : arm_room d2) by (rewrite ED2; apply arm_room_sd_pc41; [exact AR | lia]).
    assert (NDL2 : List.NoDup (map blk_id LBL2)).
    { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP2) as ND. rewrite !map_app in ND.
      exact (HStoreKitSU.nodup_app_r37U _ _ (HStoreKitSU.nodup_app_r37U _ _ ND)). }
    assert (SW2 : SysState.sys_wf (DslZlibS.zt_sys (d_t d2))) by exact (SysCellsP.sys_cells_wf _ _ _ _ SYS2).
    assert (DR : 0 <= GZGETC_DEPTH_SU <= ARM_STACK_SU)
      by (clear - GZGETC_LE; unfold GzCloseS.GZCLOSE_STACK_S, ARM_STACK_SU in *; lia).
    destruct (GzArmCallSU.gzarm_sp_roomU F GZGETC_DEPTH_SU AOK DR) as (DLO & SP16).
    unfold GzArmCallSU.gzarm_spU in DLO, SP16.
    pose proof (LocalePresSU.LOCALE_OK_presSU F (winArmSU F) m m2 PRA2 (proj2 (proj2 XK))) as LOCK2.
    assert (RAE : bv_unsigned (Z_to_bv 64 S41_RET_GZGETC) mod 2 = 0)
      by (unfold S41_RET_GZGETC; rewrite unsigned_lit by (cbn; lia); cbn; reflexivity).
    assert (EAT : errno_addr (Z_to_bv 64 RATP) mod 4 = 0) by (rewrite errno_addr_tp41; vm_compute; reflexivity).
    assert (SPR : ac_lo F <= ac_sp F - SU_DS_FRAME <= GzArmCallSU.gzarm_spU F)
      by (unfold GzArmCallSU.gzarm_spU; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia).
    destruct GMODE as [MR|MW].
    2: {  
      assert (MNR : gz_mode g <> GZ_READ) by (rewrite MW; unfold GZ_READ, GZ_WRITE; discriminate).
      assert (MNRb : (gz_mode g =? GZ_READ) = false) by (apply Z.eqb_neq; exact MNR).
      assert (NDG : List.NoDup (gz_blks g)).
      { pose proof (Permutation_NoDup PB2 ND2) as NDS.
        unfold LibInvD.slots_blks in NDS.
        pose proof (GzInHeapS.nodup_flat_map_in _ _ (fun e0 => LibInvD.obj_blks (h_p e0)) _ e EIN NDS) as H.
        cbv beta in H. rewrite HPG in H. exact H. }
      pose proof (GZOK m2 _ pv g GHI NDG) as OKG.
      assert (ENT : GzRdDinvS.rd_entry g) by (split; [exact OKG | intros MR'; exfalso; exact (MNR MR')]).
      destruct (RUNK g ENT) as (j & RUNL).
      destruct (RUNL (ZHooksS.gs0 d2) SW2) as (a & gh' & es & E & _ & _ & _ & _ & TK & NT & _ & _ & _ & HR).
      cbv beta in E, HR. unfold GzRdDinvS.GZGETC_RUN_TICKS in NT.
      assert (RNR : a = (-1, g) /\ gh' = ZHooksS.gs0 d2).
      { pose proof E as E'. unfold GzRdOpsM.gzgetc_m in E'. rewrite MNRb in E'. cbn [negb] in E'.
        unfold ZIface.sret in E'. injection E' as E1 E2. split; symmetry; assumption. }
      destruct RNR as [-> ->].
      eapply implMD_bind.
      { refine (@ZliftSRefileP.zliftS_refile _ raw_malloc raw_free psegsUS _ ZHooksD.G0 _ snd
                  (fun r kept => Permutation (gz_blks (snd r)) kept) 9 j d2 slot g s _ _ RUNL _ SW2 HPG2 PB2 ND2 LT2 _ _ _).
        - intros ax kept PK. exact PK.
        - pose proof (vw_alloc_n _ WF2) as WA. lia.
        - destruct AR2 as (_ & AR22 & _). unfold ARM_TICKS_MAX in AR22. lia.
        - refine (zliftS_exit_errno41 psegsUS ZHooksD.G0 _ d2 (-1, g) (ZHooksS.gs0 d2) s _ _ E _).
          refine (ZliftSExitP.zliftS_exit_implM psegsUS _ ZHooksD.G0 _ d2 (-1, g) (ZHooksS.gs0 d2) s _ _ E _).
          eapply (zliftS_exit_nolog41 psegsUS ZHooksD.G0 _ d2 (-1, g) (ZHooksS.gs0 d2) s); [exact E | reflexivity |].
          erewrite (zliftS_at41 _
            (fun hk => GzRdOpsM.gzgetc_m StrError.strerror_m (@GzErrorS.gz_error_h)
                         (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m 0) hk 0 0 0 g) d2)
            by (cbv beta; unfold GzRdOpsM.gzgetc_m; rewrite MNRb; reflexivity).
          refine (gzgetc_nr41X pv g d2 s (ac_lb F ++ LA2) LBL2 m2
                    _ _ _ _ _ _ _ _ _ _  _ _ _ _ _ _ _ _ _ _  _ _ _ _ _ _ _ _ _ _  _
                    FR fc (ac_lo F) (ac_ab F) _ _ _ _ _ _ _).
          + apply unsigned_lit. lia.
          + refine (GzArmCallSU.minv_gz_call_preU librep hp F d2 s m2 c2 LA2 LBL2 (ac_sp F - SU_DS_FRAME) GZGETC_DEPTH_SU 0
                      (Z_to_bv 64 S41_RET_GZGETC) fc AOK NL2 LR2 LR_BLKS DI2 AR2 (proj1 DR) DLO _ SP16 _ RAE FC LOCK2).
            * unfold GzArmCallSU.gzarm_spU. apply Z.le_refl.
            * unfold ARM_TICKS_MAX. lia.
          + exact GR.
          + exact (GzInHeapS.gz_in_heap_slotS d2 (ac_lb F ++ LA2) LBL2 slot g HPG2 ND2 PB2 LBR2 NDL2).
          + split; [unfold GzHandleSU.gz_ptrU; exact PTR | exact MNR].
          + exact I.
          + intros a0 []. }
       
      intros [c0 g'] d' s' ms' ((((POST & DB0) & FA & ZX & TKD & SO') & ERD) & RF).
      cbn [fst snd] in FA, ZX, TKD, RF, DB0, ERD.
      injection FA as -> ->.
       
      assert (ER' : - 2 ^ 31 <= DslZlibS.zt_errno (d_t d') < 2 ^ 31)
        by (rewrite ERD; exact (ZTERR41 d2 (LR_ZTINV _ _ _ _ _ LR2))).
      cbv beta iota in POST |- *.
      destruct POST as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & m' & LBL'
                        & -> & GPOST & ELB & _ & _ & REP' & WK').
      cbn [fst snd] in REP', WK'.
      pose proof GPOST as ((MI' & STK' & AUX' & RH'' & LRB' & RP' & SYSC' & ERRC' & SCH' & KEEP') & XP' & NDB' & IDS').
      assert (ALN : 0 <= d_alloc_n d' < 2^31).
      { rewrite TKD, TK. unfold GzRunFacts.gz_tick_end. cbn [ZHooksS.gs_tick ZHooksS.gs0].
        pose proof (vw_alloc_n _ WF2) as WA. destruct AR2 as (_ & AR22 & _). unfold ARM_TICKS_MAX in AR22.
        clear - WA AR22 NT.
        rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq by lia. lia. }
      assert (XIN : forall a, (GzStateP.gzfp (LibBlkMap.bmap (d_blocks d2) LBL2) pv g a \/ GzReadP.no_buf a) ->
                              in_block LBL2 a).
      { intros a [[Ha|(b & k & Hb & _ & Hk & Hr)]|[]].
        - exists k0. split; [exact K0L | clear - Ha HA0 Hn0; lia].
        - exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Hk) | exact Hr]. }
      destruct (GzArmCallSUf.minv_of_gz_call_postU hp F d2 d' s s' m2 m' c2 LA2 LBL2 LBL' _ (ac_sp F - SU_DS_FRAME) fc'
                  AOK SPR NL2 GPOST XIN ZX ALN SO') as (NL' & PRC & MAG & FRM' & NDB'' & IDS'').
      cbn [snd] in RF.
      pose proof RF as (FB & nb & INCF & EB' & DH' & PERM' & NDB3 & FRESH).
      match type of GPOST with
      | GzCallP.gz_call_post ?s1 ?s2 ?s3 ?s4 ?s5 ?s6 ?s7 ?s8 ?sp ?tp ?LB ?LBL _ ?lo ?mm ?st ?dd ?mm' ?LL ?ff ?BB =>
          assert (GPOST2 : GzCallP.gz_call_post s1 s2 s3 s4 s5 s6 s7 s8 sp tp LB LBL
                             (GzStateP.gzfp (LibBlkMap.bmap (d_blocks d2) LBL2) pv g) lo mm st dd mm' LL ff BB)
      end.
      { destruct GPOST as ((G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10) & G11 & G12 & G13).
        refine (conj (conj G1 (conj G2 (conj G3 (conj G4 (conj G5 (conj _ (conj G7 (conj G8 (conj G9 _)))))))))
                     (conj G11 (conj G12 G13))).
        - eapply USpPres.rpres_weaken; [exact G6 | apply Z.le_refl | intros b0 Hb0; exact Hb0 |].
          intros a [[Ha|[]]|Ha]; [left; exact Ha | right; exact Ha].
        - intros k Hk. destruct (G10 k Hk) as [Hk'|Hk']; [left; exact Hk' | right].
          intros a Ha. destruct (Hk' a Ha) as [Hx|[]]. exact Hx. }
      destruct (GzRefileMachSU.refile_machU hp F d2 d' s s' m2 m' c2 LA2 LBL2 LBL' (ac_sp F - SU_DS_FRAME) fc' slot g g 9
                  AOK SPR NL2 GPOST2 SL HPG2 BIS PB2 ND2 LBR2 RF) as (M2 & M3).
      set (HE4 := {| h_kind := K_GZ; h_p := Some (ZO_gz g); h_n := h_n e |} : handle DslZlibS.zobj).
      set (HS4 := set_nthN slot (d_h d') HE4).
      set (d4 := sd_h d' HS4).
      assert (ET' : d_t d' = DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d2) (DslZlibS.zt_sys (d_t d')))
                                                   (DslZlibS.zt_errno (d_t d'))) by exact (f_equal d_t ZX).
      assert (EA' : d_arena d' = d_arena d2) by exact (f_equal d_arena ZX).
      assert (OB' : d_out_bytes d' = d_out_bytes d2) by exact (f_equal d_out_bytes ZX).
      assert (PC4 : d_pc d4 <= d_fe d4).
      { change (d_pc d4 <= d_fe d4) with (d_pc d' <= d_fe d'). rewrite ZX. exact (proj1 AR2). }
      assert (ALB : d_alloc_n d2 <= d_alloc_n d' <= d_alloc_n d2 + 9).
      { rewrite TKD, TK. unfold GzRunFacts.gz_tick_end. cbn [ZHooksS.gs_tick ZHooksS.gs0].
        pose proof (vw_alloc_n _ WF2) as WA. destruct AR2 as (_ & AR22 & _). unfold ARM_TICKS_MAX in AR22.
        clear - WA AR22 NT.
        rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq by lia. lia. }
      assert (EN' : nthN slot (d_h d') h_empty = e) by (rewrite DH'; exact EN).
      assert (ZT4 : ZtInvU.ztinv d4).
      { pose proof (ztinv_t41 d2 (DslZlibS.zt_sys (d_t d')) (DslZlibS.zt_errno (d_t d')) (LR_ZTINV _ _ _ _ _ LR2) ER') as ZT3.
        refine (HStoreKitSU.ztinv_refile37U _ d4 slot HE4 ZT3 _ _ _ _ _).
        - change (d_t d4) with (d_t d'). rewrite ET'. reflexivity.
        - change (d_h d4) with HS4. unfold HS4. rewrite DH'. reflexivity.
        - intros z ds H. unfold HE4 in H. discriminate H.
        - intros z st0 H. unfold HE4 in H. discriminate H.
        - intros g0 Hp. unfold HE4 in Hp. cbn [h_p] in Hp. injection Hp as Eg0. subst g0.
          unfold HE4. cbn [h_n].
          pose proof (ztinv_gsm41 _ (LR_ZTINV _ _ _ _ _ LR2)) as ZSM.
          destruct (ZSM e g EIN HPG) as [[MM NN]|[MM NN]]; [left | right]; (split; [exact MM | exact NN]). }
      assert (HINV : GzStateP.gz_handle_inv psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC
                       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC m' (LibBlkMap.bmap (d_blocks d4) LBL') pv g).
      { split; [exact REP'|]. split.
        - intros MR'. exfalso. exact (MNR MR').
        - intros _. destruct (GWR MW) as (HV0 & WH0). split; [exact HV0 | exact (WK' WH0)]. }
      assert (LR4 : librep m' d4 (pws c2) LA2 LBL').
      { refine (LR_REFILE_GZ m2 m' d2 d4 (pws c2) LA2 LBL2 LBL' slot g g (DslZlibS.zt_sys (d_t d'))
                  (DslZlibS.zt_errno (d_t d')) [] [] [] LR2 SL HPG2 _ _ _ _ _ _ _ ND2 NDB' _ ZT4 HINV M2 M3).
        - change (d_h d4) with HS4. unfold HS4, HE4. rewrite DH', EN. reflexivity.
        - change (d_t d4) with (d_t d'). exact ET'.
        - change (d_arena d4) with (d_arena d'). exact EA'.
        - intros ? [].
        - change (d_blocks d4) with (d_blocks d'). rewrite DB0. reflexivity.
        - rewrite ELB. reflexivity.
        - first [exact I | constructor | reflexivity].
        - change (d_blocks d4) with (d_blocks d'). change (d_h d4) with HS4.
          unfold HS4, HE4. rewrite DH'. unfold ZliftSRefileP.gz_refile_h in PERM'. rewrite EN in PERM'. exact PERM'. }
      pose proof NL' as (V' & REL' & WF' & _ & _ & HP' & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI' & ST' & _).
      pose proof (vw_h_len _ WF') as WHL'. pose proof (vw_h _ WF') as WH'.
      assert (HSR' : hs_rel hp (d_h d') (mv_h c2)) by (clear - REL'; unfold vm_rel in REL'; tauto).
      assert (HSR4 : hs_rel hp HS4 (mv_h c2)).
      { unfold HS4. rewrite set_nthN_set_nth. apply (HStoreKitSU.hs_rel_set_nth37U hp _ _ _ HE4 h_empty HSR').
        intros [[k p] n] HRS. rewrite <- nthN_nth, EN' in HRS. unfold HE4. cbn in HRS |- *.
        destruct HRS as (Hk & Hhp & Hp & Hn). rewrite HPG in Hhp. pose proof (LR_HP_NZ _ _ Hhp) as PNZ.
        split; [rewrite Hk; exact EK|]. split; [apply LR_HP_SOME; clear - PNZ Hp; lia|]. split; [exact Hp | exact Hn]. }
      assert (WF4 : vm_wf d4).
      { apply HStoreKitSU.vm_wf_sd_h37U; [exact WF' | unfold HS4; rewrite length_set_nthN; exact WHL' |].
        unfold HS4. rewrite set_nthN_set_nth.
        apply LibInvD.Forall_set_nth; [exact WH' |].
        assert (EIN' : In e (d_h d')) by (rewrite DH'; exact EIN).
        pose proof (proj1 (Forall_forall _ _) WH' e EIN') as (W1 & W2). cbv beta in W1, W2 |- *. unfold HE4.
        cbn [h_kind h_n]. rewrite <- EK. split; [exact W1 | exact W2]. }
      assert (GB4 : forall i g0, (i < 16)%N -> h_p (nthN i (d_h (sd_h d' HS4)) h_empty) = Some (ZO_gz g0) ->
                      GzBoundS.gz_runU (d_steps (sd_h d' HS4)) g0)
        by exact (runU_refile41 d2 d' slot HE4 g DH' (f_equal d_steps ZX) SL WHL' GB2 eq_refl (GB2 slot g SL HPG2)).
      pose proof (HStoreKitSU.minvnl_hstore37U hp F d' HS4 s' m' m' c2 LA2 LBL' _ [] AOK NL' (munch_refl [] m')
                    (wmono_refl psegsUS m') MEMI' (Forall_nil _) (HStoreKitSU.vm_rel_sd_h37U _ _ _ _ _ _ REL' HSR4) WF4 GB4)
        as NL4.
      assert (MC4 : MemInvSUc librep hp F d4 s' m' c2)
        by (apply MemInvSUc_NL; exists LA2, LBL'; split; [exact NL4 | exact LR4]).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implMD_modify_bind. cbv beta.
      change (sd_h d' (set_nthN slot (d_h d') HE4)) with d4.
      assert (LOC' : rw_cells psegsUS m' (ac_sp F - SU_DS_FRAME) [CB 248 loc]).
      { eapply (DrvAgree.rw_cells_magree psegsUS _ m2 m'); [exact MAG | exact LOC2 |]. cbn [cells_size csize].
        intros a Ha. lia. }
      assert (SVM : rw_cells psegsUS m' (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv)).
      { eapply (DrvAgree.rw_cells_magree psegsUS _ m2 m'); [exact MAG | exact SV2 |]. intros a Ha.
        unfold SU_DS_SAVES_OFF in *. lia. }
      assert (PRA3 : presSU F (winArmSU F) m m') by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans F (winArmSU F) m m2 m' PRA2 PRC).
      assert (MF2 : mf 0 d d2) by (rewrite ED2; apply mf_sd_pc41; exact PCB).
      pose proof (mf_trans 0 9 _ _ _ MF2 (mf_zexit41 d2 d' HS4 9 ZX ALB (proj1 AR2) ltac:(clear; lia))
                    ltac:(clear; lia) ltac:(clear; lia)) as MF4.
      assert (OB4 : d_out_bytes d4 + 239 < 2^63).
      { change (d_out_bytes d4) with (d_out_bytes d'). rewrite OB', ED2. clear - RM3. destruct d. cbn in *. lia. }
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
      rewrite (ret_pc_even S41_RET_GZGETC) by (unfold S41_RET_GZGETC; cbn; lia).
      eapply ss41_back. apply evt_done.
      eapply (tail41U F d m sv loc fc' F' s' d4 m' c2 pv g (-1) v 9);
        [exact AOK | exact FRM' | exact LSV | exact MC4 | exact MI' | eexists; exact REP' | exact POS | exact (proj2 PTR)
        | exact PVA | exact LOC' | exact SVM | exact PRA3 | exact MF4 | lia | exact PC4 | exact OB4 | lia | exact VB]. }
     
    destruct (rhinvC_parts41 _ _ _ _ (GRD MR)) as (RH & RWQ & UI & WB & CP0).
    pose proof (GZEA m2 _ pv g GHI MR) as EAQ.
    assert (NDG : List.NoDup (gz_blks g)).
    { pose proof (Permutation_NoDup PB2 ND2) as NDS.
      unfold LibInvD.slots_blks in NDS.
      pose proof (GzInHeapS.nodup_flat_map_in _ _ (fun e0 => LibInvD.obj_blks (h_p e0)) _ e EIN NDS) as H.
      cbv beta in H. rewrite HPG in H. exact H. }
    pose proof (GZOK m2 _ pv g GHI NDG) as OKG.
    pose proof (msgok_of_rep41 _ _ _ _ _ _ _ GR) as MSGOK.
    pose proof (GzRdWBridge.gz_rdW_of_oi g RWQ UI WB) as RDW.
    assert (ENT : GzRdDinvS.rd_entry g) by (split; [exact OKG | intros _; exact (conj RWQ (conj UI WB))]).
    destruct (RUNK g ENT) as (j & RUNL).
    destruct (RUNL (ZHooksS.gs0 d2) SW2) as (a & gh' & es & E & _ & _ & _ & _ & TK & NT & _ & _ & _ & HR).
    cbv beta in E, HR. unfold GzRdDinvS.GZGETC_RUN_TICKS in NT.
    destruct a as [c0 g'].
     
    assert (BG : GzBoundS.gz_runU (d_steps d - 1) g).
    { destruct GZROOM as (_ & GRM). apply (GRM slot g SL). rewrite <- DH2, EN. exact HPG. }
    pose proof (GzBoundS_proof.gz_runU_bnd _ g STP BG) as BNDG.
    pose proof (GzGrowS_proof.gzgetc_grow g GzReadM.GZ_RD_FUEL GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g)
                  (ZHooksS.gs0 d2) (c0, g') gh' ENT BNDG SW2 E) as GRW.
    destruct (GRW (proj1 BG)) as (LW' & SM').
    assert (GB1 : GzBoundS.gz_runU (d_steps d2) g').
    { rewrite SS2. replace (d_steps d) with (d_steps d - 1 + 1) by lia.
      apply (GzBoundS_proof.gz_runU_step (d_steps d - 1) g g'); [lia | exact BG | exact LW' |].
      cbn [snd] in SM'. unfold GzGrowS.GZ_B2, GzBoundS.GZ_STEP in *. lia. }
    eapply implMD_bind.
    { refine (@ZliftSRefileP.zliftS_refile _ raw_malloc raw_free psegsUS _ ZHooksD.G0 _ snd
                (fun r kept => Permutation (gz_blks (snd r)) kept) 9 j d2 slot g s _ _ RUNL _ SW2 HPG2 PB2 ND2 LT2 _ _ _).
      - intros ax kept PK. exact PK.
      - pose proof (vw_alloc_n _ WF2) as WA. lia.
      - destruct AR2 as (_ & AR22 & _). unfold ARM_TICKS_MAX in AR22. lia.
      - refine (zliftS_exit_errno41 psegsUS ZHooksD.G0 _ d2 (c0, g') gh' s _ _ E _).
        refine (ZliftSExitP.zliftS_exit_implM psegsUS _ ZHooksD.G0 _ d2 (c0, g') gh' s _ _ E _).
        refine (GZG pv g GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) (le_n _) (le_n _) d2 s (ac_lb F ++ LA2) LBL2 m2
                  _ _ _ _ _ _ _ _ _ _  _ _ _ _ _ _ _ _ _ _  _ _ _ _ _ _ _ _ _ _  _
                  FR fc (ac_lo F) (ac_ab F) _ _ _ _ _ (conj (GzArmRdF2.rd_f2_of_guard _ (GzStateS.gz_fd g) FS2 SAO2) (conj SW2 (ZTERR41 d2 (LR_ZTINV _ _ _ _ _ LR2)))) _ _).
        + apply unsigned_lit. lia.
        + refine (GzArmCallSU.minv_gz_call_preU librep hp F d2 s m2 c2 LA2 LBL2 (ac_sp F - SU_DS_FRAME) GZGETC_DEPTH_SU
                    GzRdOpsP.GZGETC_TICKS_W (Z_to_bv 64 S41_RET_GZGETC) fc AOK NL2 LR2 LR_BLKS DI2 AR2 (proj1 DR) DLO _ SP16 _
                    RAE FC LOCK2).
          * unfold GzArmCallSU.gzarm_spU. apply Z.le_refl.
          * unfold GzRdOpsP.GZGETC_TICKS_W, ARM_TICKS_MAX. lia.
        + exact GR.
        + exact (GzInHeapS.gz_in_heap_slotS d2 (ac_lb F ++ LA2) LBL2 slot g HPG2 ND2 PB2 LBR2 NDL2).
        + split; [unfold GzHandleSU.gz_ptrU; exact PTR|].
          split; [exact RH|]. split; [exact RDW|]. split; [exact MSGOK|]. split; [exact CP0|]. split; [exact EAQ|].
          split; [exact (GZSZ0 m2 _ pv g GHI MR) | exact BNDG].
        + exact EAT.
        + intros a0 [].
    }
     
    intros rg d' s' ms' (((POST & FA & ZX & TKD & SO') & ERD) & RF).
    cbn [fst snd] in FA, ZX, TKD, RF, ERD. subst rg.
     
    assert (ER' : - 2 ^ 31 <= DslZlibS.zt_errno (d_t d') < 2 ^ 31).
    { rewrite ERD.
      refine (GzRdErrno.gzgetc_errno ZHooksD.G0 GzReadM.GZ_RD_FUEL GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g)
                GzReadM.GZ_RD_FUEL g (ZHooksS.gs0 d2) (c0, g') gh' _ E).
      exact (ZTERR41 d2 (LR_ZTINV _ _ _ _ _ LR2)). }
    cbv beta iota in POST |- *.
    destruct POST as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & m' & LBL'
                      & -> & GPOST & LK & (REP' & RH' & RDW' & CP0') & CR).
    cbn [fst snd] in REP', RH', RDW', CP0', CR.
    pose proof GPOST as ((MI' & STK' & AUX' & RH'' & LRB' & RP' & SYSC' & ERRC' & SCH' & KEEP') & XP' & NDB' & IDS').
    assert (ALN : 0 <= d_alloc_n d' < 2^31).
    { rewrite TKD, TK. unfold GzRunFacts.gz_tick_end. cbn [ZHooksS.gs_tick ZHooksS.gs0].
      pose proof (vw_alloc_n _ WF2) as WA. destruct AR2 as (_ & AR22 & _). unfold ARM_TICKS_MAX in AR22.
      clear - WA AR22 NT.
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq by lia. lia. }
    assert (XIN : forall a, (GzStateP.gzfp (LibBlkMap.bmap (d_blocks d2) LBL2) pv g a \/ GzReadP.no_buf a) ->
                            in_block LBL2 a).
    { intros a [[Ha|(b & k & Hb & _ & Hk & Hr)]|[]].
      - exists k0. split; [exact K0L | clear - Ha HA0 Hn0; lia].
      - exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Hk) | exact Hr]. }
    destruct (GzArmCallSUf.minv_of_gz_call_postU hp F d2 d' s s' m2 m' c2 LA2 LBL2 LBL' _ (ac_sp F - SU_DS_FRAME) fc'
                AOK SPR NL2 GPOST XIN ZX ALN SO') as (NL' & PRC & MAG & FRM' & NDB'' & IDS'').
    cbn [snd] in RF.
    pose proof RF as (FB & nb & INCF & EB' & DH' & PERM' & NDB3 & FRESH).
    assert (NDL' : List.NoDup (map blk_id LBL')).
    { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ RH'') as ND. rewrite !map_app in ND.
      exact (HStoreKitSU.nodup_app_r37U _ _ ND). }
    destruct (ZliftSRefileP.refile_lbl d2 d' FB nb LBL2 LBL' EB' LBR2 LRB' ND2 NDB' NDL' LK) as (NL & EL' & LRNB).
    match type of GPOST with
    | GzCallP.gz_call_post ?s1 ?s2 ?s3 ?s4 ?s5 ?s6 ?s7 ?s8 ?sp ?tp ?LB ?LBL _ ?lo ?mm ?st ?dd ?mm' ?LL ?ff ?BB =>
        assert (GPOST2 : GzCallP.gz_call_post s1 s2 s3 s4 s5 s6 s7 s8 sp tp LB LBL
                           (GzStateP.gzfp (LibBlkMap.bmap (d_blocks d2) LBL2) pv g) lo mm st dd mm' LL ff BB)
    end.
    { destruct GPOST as ((G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10) & G11 & G12 & G13).
      refine (conj (conj G1 (conj G2 (conj G3 (conj G4 (conj G5 (conj _ (conj G7 (conj G8 (conj G9 _)))))))))
                   (conj G11 (conj G12 G13))).
      - eapply USpPres.rpres_weaken; [exact G6 | apply Z.le_refl | intros b0 Hb0; exact Hb0 |].
        intros a [[Ha|[]]|Ha]; [left; exact Ha | right; exact Ha].
      - intros k Hk. destruct (G10 k Hk) as [Hk'|Hk']; [left; exact Hk' | right].
        intros a Ha. destruct (Hk' a Ha) as [Hx|[]]. exact Hx. }
    destruct (GzRefileMachSU.refile_machU hp F d2 d' s s' m2 m' c2 LA2 LBL2 LBL' (ac_sp F - SU_DS_FRAME) fc' slot g g' 9
                AOK SPR NL2 GPOST2 SL HPG2 BIS PB2 ND2 LBR2 RF) as (M2 & M3).
    set (HE4 := {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n e |} : handle DslZlibS.zobj).
    set (HS4 := set_nthN slot (d_h d') HE4).
    set (d4 := sd_h d' HS4).
    assert (ET' : d_t d' = DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d2) (DslZlibS.zt_sys (d_t d')))
                                                 (DslZlibS.zt_errno (d_t d'))) by exact (f_equal d_t ZX).
    assert (EA' : d_arena d' = d_arena d2) by exact (f_equal d_arena ZX).
    assert (OB' : d_out_bytes d' = d_out_bytes d2) by exact (f_equal d_out_bytes ZX).
    assert (PC4 : d_pc d4 <= d_fe d4).
    { change (d_pc d4 <= d_fe d4) with (d_pc d' <= d_fe d'). rewrite ZX. exact (proj1 AR2). }
    assert (ALB : d_alloc_n d2 <= d_alloc_n d' <= d_alloc_n d2 + 9).
    { rewrite TKD, TK. unfold GzRunFacts.gz_tick_end. cbn [ZHooksS.gs_tick ZHooksS.gs0].
      pose proof (vw_alloc_n _ WF2) as WA. destruct AR2 as (_ & AR22 & _). unfold ARM_TICKS_MAX in AR22.
      clear - WA AR22 NT.
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq by lia. lia. }
    assert (EN' : nthN slot (d_h d') h_empty = e) by (rewrite DH'; exact EN).
    assert (GM : gz_mode g' = gz_mode g) by (rewrite MR; exact (proj1 RH')).
     
    pose proof (gzgetc_sz41 ZHooksD.G0 GzReadM.GZ_RD_FUEL GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL g
                  (GZSZ0 m2 _ pv g GHI MR) (GzReadSzPf.rhinv_want g RH) _ _ _ E) as SZR.
    cbn [snd] in SZR.
    pose proof (GzEAKeepLoad.gzgetc_m_ear GzStateS.GZ_READ StrError.strerror_m GzReadM.GZ_RD_FUEL (ZHooksS.hooksS ZHooksD.G0)
                  GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL g _ _ _ (fun _ => EAQ) E (proj1 RH'))
      as EAR.
    cbn [snd] in EAR.
    assert (ZT4 : ZtInvU.ztinv d4).
    { pose proof (ztinv_t41 d2 (DslZlibS.zt_sys (d_t d')) (DslZlibS.zt_errno (d_t d')) (LR_ZTINV _ _ _ _ _ LR2) ER') as ZT3.
      refine (HStoreKitSU.ztinv_refile37U _ d4 slot HE4 ZT3 _ _ _ _ _).
      - change (d_t d4) with (d_t d'). rewrite ET'. reflexivity.
      - change (d_h d4) with HS4. unfold HS4. rewrite DH'. reflexivity.
      - intros z ds H. unfold HE4 in H. discriminate H.
      - intros z st0 H. unfold HE4 in H. discriminate H.
      - intros g0 Hp. unfold HE4 in Hp. cbn [h_p] in Hp. injection Hp as Eg0. subst g0.
        unfold HE4. cbn [h_n].
        pose proof (ztinv_gsm41 _ (LR_ZTINV _ _ _ _ _ LR2)) as ZSM.
        destruct (ZSM e g EIN HPG) as [[MM NN]|[MM NN]]; [left | right]; (split; [rewrite GM; exact MM | exact NN]). }
    assert (LR4 : librep m' d4 (pws c2) LA2 LBL').
    { refine (LR_REFILE_GZ m2 m' d2 d4 (pws c2) LA2 LBL2 LBL' slot g g' (DslZlibS.zt_sys (d_t d'))
                (DslZlibS.zt_errno (d_t d')) FB nb NL LR2 SL HPG2 _ _ _ INCF _ EL' LRNB ND2 _ _ ZT4 _ M2 M3).
      - change (d_h d4) with HS4. unfold HS4, HE4. rewrite DH', EN. reflexivity.
      - change (d_t d4) with (d_t d'). exact ET'.
      - change (d_arena d4) with (d_arena d'). exact EA'.
      - change (d_blocks d4) with (d_blocks d'). exact EB'.
      - change (d_blocks d4) with (d_blocks d'). exact NDB'.
      - change (d_blocks d4) with (d_blocks d'). change (d_h d4) with HS4.
        unfold HS4, HE4. rewrite DH'. unfold ZliftSRefileP.gz_refile_h in PERM'. rewrite EN in PERM'. exact PERM'.
      - split; [exact REP'|]. split.
        + intros _. exact (rhinvC_of_rdW41 _ _ _ _ RH' RDW' CP0' SZR EAR).
        + intros MW'. exfalso. change (gz_mode g' = GZ_WRITE) in MW'. rewrite (proj1 RH') in MW'.
          unfold GZ_READ, GZ_WRITE in MW'. discriminate MW'. }
    pose proof NL' as (V' & REL' & WF' & _ & _ & HP' & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI' & ST' & _).
    pose proof (vw_h_len _ WF') as WHL'. pose proof (vw_h _ WF') as WH'.
    assert (HSR' : hs_rel hp (d_h d') (mv_h c2)) by (clear - REL'; unfold vm_rel in REL'; tauto).
    assert (HSR4 : hs_rel hp HS4 (mv_h c2)).
    { unfold HS4. rewrite set_nthN_set_nth. apply (HStoreKitSU.hs_rel_set_nth37U hp _ _ _ HE4 h_empty HSR').
      intros [[k p] n] HRS. rewrite <- nthN_nth, EN' in HRS. unfold HE4. cbn in HRS |- *.
      destruct HRS as (Hk & Hhp & Hp & Hn). rewrite HPG in Hhp. pose proof (LR_HP_NZ _ _ Hhp) as PNZ.
      split; [rewrite Hk; exact EK|]. split; [apply LR_HP_SOME; clear - PNZ Hp; lia|]. split; [exact Hp | exact Hn]. }
    assert (WF4 : vm_wf d4).
    { apply HStoreKitSU.vm_wf_sd_h37U; [exact WF' | unfold HS4; rewrite length_set_nthN; exact WHL' |].
      unfold HS4. rewrite set_nthN_set_nth.
      apply LibInvD.Forall_set_nth; [exact WH' |].
      assert (EIN' : In e (d_h d')) by (rewrite DH'; exact EIN).
      pose proof (proj1 (Forall_forall _ _) WH' e EIN') as (W1 & W2). cbv beta in W1, W2 |- *. unfold HE4.
      cbn [h_kind h_n]. rewrite <- EK. split; [exact W1 | exact W2]. }
    assert (GB4 : forall i g0, (i < 16)%N -> h_p (nthN i (d_h (sd_h d' HS4)) h_empty) = Some (ZO_gz g0) ->
                    GzBoundS.gz_runU (d_steps (sd_h d' HS4)) g0)
      by exact (runU_refile41 d2 d' slot HE4 g' DH' (f_equal d_steps ZX) SL WHL' GB2 eq_refl GB1).
    pose proof (HStoreKitSU.minvnl_hstore37U hp F d' HS4 s' m' m' c2 LA2 LBL' _ [] AOK NL' (munch_refl [] m')
                  (wmono_refl psegsUS m') MEMI' (Forall_nil _) (HStoreKitSU.vm_rel_sd_h37U _ _ _ _ _ _ REL' HSR4) WF4 GB4)
      as NL4.
    assert (MC4 : MemInvSUc librep hp F d4 s' m' c2)
      by (apply MemInvSUc_NL; exists LA2, LBL'; split; [exact NL4 | exact LR4]).
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implMD_modify_bind. cbv beta.
    change (sd_h d' (set_nthN slot (d_h d') HE4)) with d4.
    assert (LOC' : rw_cells psegsUS m' (ac_sp F - SU_DS_FRAME) [CB 248 loc]).
    { eapply (DrvAgree.rw_cells_magree psegsUS _ m2 m'); [exact MAG | exact LOC2 |]. cbn [cells_size csize].
      intros a Ha. lia. }
    assert (SVM : rw_cells psegsUS m' (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv)).
    { eapply (DrvAgree.rw_cells_magree psegsUS _ m2 m'); [exact MAG | exact SV2 |]. intros a Ha.
      unfold SU_DS_SAVES_OFF in *. lia. }
    assert (PRA3 : presSU F (winArmSU F) m m') by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans F (winArmSU F) m m2 m' PRA2 PRC).
    assert (MF2 : mf 0 d d2) by (rewrite ED2; apply mf_sd_pc41; exact PCB).
    pose proof (mf_trans 0 9 _ _ _ MF2 (mf_zexit41 d2 d' HS4 9 ZX ALB (proj1 AR2) ltac:(clear; lia))
                  ltac:(clear; lia) ltac:(clear; lia)) as MF4.
    assert (OB4 : d_out_bytes d4 + 239 < 2^63).
    { change (d_out_bytes d4) with (d_out_bytes d'). rewrite OB', ED2. clear - RM3. destruct d. cbn in *. lia. }
     
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
    rewrite (ret_pc_even S41_RET_GZGETC) by (unfold S41_RET_GZGETC; cbn; lia).
    eapply ss41_back. apply evt_done.
    eapply (tail41U F d m sv loc fc' F' s' d4 m' c2 pv g' c0 v 9);
      [exact AOK | exact FRM' | exact LSV | exact MC4 | exact MI' | eexists; exact REP' | exact POS | exact (proj2 PTR)
      | exact PVA | exact LOC' | exact SVM | exact PRA3 | exact MF4 | lia | exact PC4 | exact OB4 | clear - CR; lia
      | exact VB].
  Qed.


  

  Lemma choice_stepSU41 : forall (n : N) {B : Type} (k : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj B)
      (F : actxSU) (d : DS) st (m : mem) c (Q : B * DS -> PState -> machine_state -> Prop) (sp : Z)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    suactx_ok F -> MemInvSUc librep hp F d st m c ->
    (forall (m' : mem) (y11 y12 y13 : word),
       MemInvSUc librep hp F (chd_m41 d) st m' (set_pc c (u8_pc c)) ->
       munch [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24)] m m' -> wmono psegsUS m m' ->
       presSU F (winVSU F) m m' -> 0 <= chb_m41 d < 256 -> mf 0 d (chd_m41 d) ->
       implM psegsUS (k (if (n =? 0)%N then 0%N else (Z.to_N (chb_m41 d) mod n)%N) (chd_m41 d)) st Q
         (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (chb_m41 d)) y11 y12 y13 x14 x15 x16 x17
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
    pose proof (chb_m41_range d WF) as B0R.
    match goal with |- implM _ _ _ _ ?ms0 => set (MS0 := ms0) end.
    eapply implMD_bind with (Q1 := fun r s' ms' => r = ((if (n =? 0)%N then 0%N else (Z.to_N (chb_m41 d) mod n)%N), chd_m41 d)
                                                  /\ s' = st /\ ms' = MS0).
    { unfold dsl_choice.
      eapply implMD_bind with (Q1 := fun r s' ms' => r = (chb_m41 d, chd_m41 d) /\ s' = st /\ ms' = MS0).
      - unfold dsl_u8. apply implMD_pure. apply evt_done. split; [| split; reflexivity].
        unfold chb_m41, chd_m41. destruct (d_fe d <=? d_pc d); reflexivity.
      - intros a d' s' ms' (EA & -> & ->). injection EA as -> ->.
        apply implMD_ret. apply evt_done. split; [reflexivity| split; reflexivity]. }
    intros a d' s' ms' (EA & -> & ->). injection EA as -> ->.
    destruct (u8_pre_ofA_r2_proof.u8_pre_ofA_r2_proof hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3)
      as (WFC & UPRE & PAY0 & PAYT).
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'. unfold MS0, wz, U_DSL_U8.
    eapply evt_mono.
    { apply (dsl_u8_spec (ac_sp F + SU_V_OFF) c (to_bytes (d_prog d)) m FR fc x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9
               x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31);
        [exact V| (unfold u8ro; rewrite E1; exact PAY)| exact MEMI| exact UPRE]. }
    intros ms' (y11 & y12 & y13 & m' & -> & MU & WM & MI' & V' & U8R).
    rewrite (u8_val_model41 d c E3 E5 WP ltac:(lia)).
    assert (WBW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24)] (ac_lo F) (ac_sp F + SU_V_OFF + 648)).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow. repeat constructor; cbn; unfold ARM_STACK_SU, SU_DS_FRAME, SU_V_OFF in *; lia. }
    apply K.
    - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d (chd_m41 d) st m m' _ c (set_pc c (u8_pc c)));
        first [ exact AOK| exact MC| exact MU| exact WM| exact WBW| exact MI'| exact V'
              | (apply vm_rel_chd41; exact REL) | (apply vm_wf_chd41; exact WF)
              | (unfold chd_m41; destruct (d_fe d <=? d_pc d); reflexivity)
              | (unfold chd_m41; destruct (d_fe d <=? d_pc d); [lia| cbn; lia])
              | reflexivity | assumption | lia | idtac ].
      eapply (stk_transport_disjoint psegsUS); [exact ST| exact MU| exact WM|].
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow_disjoint _ (ac_sp F + SU_V_OFF + 16) (ac_sp F + SU_V_OFF + 24));
        [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow; repeat constructor; cbn; lia| unfold SU_V_OFF; lia].
    - exact MU.
    - exact WM.
    - eapply presSU_V_of_munch41; [exact HP| unfold ARM_STACK_SU, SU_DS_FRAME in *; lia| exact MU| exact WM|].
      apply Forall_cons; [| apply Forall_nil]. cbn. intros q Hq. unfold winVSU, SU_V_OFF in *. lia.
    - exact B0R.
    - apply mf_chd41. lia.
  Qed.

  Theorem su41_core : arm_stmtSUx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 41%N.
  Proof using GZEA GZG GZGETC_LE GZOK GZSZ0 LR_BLKS LR_FRAME LR_HP_NZ LR_HP_SOME LR_KINDS LR_REFILE_GZ LR_VM
              LR_ZTINV NOTE RUNK Z41S ZTERR41.
    unfold arm_stmtSUx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MC] DI ROOM NB0 LSV SV LOC -> -> FRM FSZ GR XK.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC).
    pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
     
    cbn [dtD_step zlib_targetSP zlib_targetS zlib_targetS_e]. unfold z_stepS.
    change ((41 =? 27)%N) with false. change ((28 <=? 41)%N) with true. cbv iota.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    rewrite (proj2 (Z.ltb_ge _ _) (proj1 (FSZ ltac:(lia)))).
    rewrite Z41S. unfold GzRdArmsS.op_gz_getc.
    rewrite S41_ENTRY_arm.
     
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'. apply ss41_s0. apply evt_done.
    eapply implMD_bind.
    { unfold wz.
      eapply (hget0_siteSU_proof.hget0_siteSU_proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC librep hp LR_FRAME LR_VM
                LR_KINDS LR_HP_NZ F d st m c K_GZ (ac_sp F - SU_DS_FRAME));
        first [ exact AOK | exact MC | (cbn; tauto) | (unfold ARM_STACK_SU, SU_DS_FRAME in *; lia)
              | (match goal with |- ?G => idtac "SU41_HG_LEFT" G end; fail 1) ]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (y1 & y11 & y12 & y13 & y14 & y15 & m2 & -> & -> & ED & MC2 & A0R & FOUND & MU2 & WM2 & PR2).
    cbn [snd] in ED, MC2. cbn [fst] in A0R, FOUND. subst d2. cbn [fst snd].
    set (pv := match w with Some (slot, _) => nthN slot (pws c) 0 | None => 0 end) in *.
    set (x2 := if d_pc d <? d_fe d then d_pc d + 1 else d_pc d) in *.
    set (d2 := sd_pc d x2) in *.
    set (c2 := set_pc c x2) in *.
    assert (WF0 : vm_wf d) by (pose proof MC as (LA0 & LBL0 & _ & _ & W0 & _); exact W0).
    pose proof (vw_cur _ WF0) as CUR0.
    assert (X2R : d_pc d <= x2 <= d_fe d) by (unfold x2; destruct (Z.ltb_spec (d_pc d) (d_fe d)); lia).
    assert (MF2 : mf 0 d d2) by (apply mf_sd_pc41; exact X2R).
    rewrite (ret_pc_even S41_RET_HGET) by (unfold S41_RET_HGET; cbn; lia).
     
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'. apply ss41_s1. apply evt_done.
    eapply (choice_stepSU41 2%N _ F d2 st m2 c2 _ (ac_sp F - SU_DS_FRAME)); [exact AOK| exact MC2|].
    intros m3 z11 z12 z13 MC3 MU3 WM3 PR3 B1R MF3. cbv beta.
    rewrite (ret_pc_even S41_RET_U8) by (unfold S41_RET_U8; cbn; lia).
    set (c3 := set_pc c2 (u8_pc c2)) in *.
    set (d3 := chd_m41 d2) in *.
    change ((2 =? 0)%N) with false. cbv iota.
     
    assert (SV3 : rw_cells psegsUS m3 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv)).
    { pose proof (cells_size_map_C8L41 sv) as CS. rewrite LSV in CS.
      eapply (rw_cells_transport psegsUS); [| exact MU3| exact WM3| rewrite CS; cbn [disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF; lia].
      eapply (rw_cells_transport psegsUS); [exact SV| exact MU2| exact WM2| rewrite CS; cbn [disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF; lia]. }
    assert (LOC3 : rw_cells psegsUS m3 (ac_sp F - SU_DS_FRAME) [CB 248 loc]).
    { eapply (rw_cells_transport psegsUS); [| exact MU3| exact WM3| cbn [cells_size csize disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME; lia].
      eapply (rw_cells_transport psegsUS); [exact LOC| exact MU2| exact WM2| cbn [cells_size csize disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME; lia]. }
    assert (PRA3 : presSU F (winArmSU F) m m3).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [eapply presSU_monoG41; [exact PR2| intros q X; left; exact X]|].
      eapply presSU_monoG41; [exact PR3| intros q X; left; exact X]. }
    assert (MF03 : mf 0 d d3) by (apply (mf_trans 0 0 d d2 d3); [exact MF2| exact MF3| lia| lia]).
    destruct (chd_sd41 d2) as (x3 & E3 & X3R).
    assert (ED3 : d3 = sd_pc d x3) by (unfold d3; rewrite E3; unfold d2; apply sd_pc_sd_pc41).
    destruct (sd_pc_fields41 d x3) as (R31 & R32 & R33 & R34 & R35).
    assert (X3R' : d_pc d <= x3 <= d_fe d).
    { assert (A1 : d_pc d2 = x2) by exact (proj1 (sd_pc_fields41 d x2)).
      assert (A2 : d_fe d2 = d_fe d) by exact (proj1 (proj2 (sd_pc_fields41 d x2))).
      rewrite A1, A2 in X3R. lia. }
    assert (DH3 : d_h d3 = d_h d) by (rewrite ED3; exact R33).
     
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'. unfold wz in *.
    eapply (ss41_s2 _ (ac_sp F - SU_DS_FRAME) pv (chb_m41 d2)); [exact A0R| exact B1R| | |].
    -  
      intros PZ. apply evt_done.
      destruct w as [[slot e]|].
      + exfalso. destruct FOUND as (_ & _ & _ & _ & _ & P0). unfold pv in PZ. lia.
      + unfold GzRdArmsS.gz_of. cbv iota. apply implMD_ret. apply evt_done.
        unfold arm_postSU.
        do 31 eexists. split; [reflexivity|].
        split; [exact FRM|]. split; [unfold DSL_SKIP; lia|].
        split; [exists c3; exact MC3|].
        split; [exact SV3|]. split; [exact LOC3|]. split; [exact PRA3|].
        eapply mf_arm_frame; [exact MF03| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia].
    -  
      intros PNZ VB1.
      destruct w as [[slot e]|]; [| exfalso; apply PNZ; reflexivity].
      destruct FOUND as (SL & EE & EK & HPN & HPA & POS).
      assert (EN : nthN slot (d_h d3) h_empty = e) by (rewrite DH3; symmetry; exact EE).
      destruct (proj1 (MemInvSUc_NL librep hp F d3 st m3 c3) MC3) as (LA3 & LBL3 & NL3 & LR3).
      pose proof NL3 as (V3 & REL3 & WF3 & _).
      assert (EIN : In e (d_h d3)) by (rewrite <- EN, nthN_nth; apply nth_In; rewrite (vw_h_len _ WF3); lia).
      destruct (LR_KINDS m3 _ (pws c3) LA3 LBL3 LR3) as (KE & KG & _).
      pose proof (KE e EIN) as (_ & _ & _ & _ & _ & _ & KGZ & _).
      destruct (proj1 KGZ EK) as (g & HPG).
      unfold GzRdArmsS.gz_of. cbv iota. rewrite HPG. cbv iota zeta.
      assert (VN1 : (Z.to_N (chb_m41 d2) mod 2 =? 0)%N = false).
      { apply N.eqb_neq. intros HE. apply (f_equal Z.of_N) in HE. rewrite N2Z.inj_mod, Z2N.id in HE by lia.
        cbn in HE. lia. }
      rewrite VN1. cbv beta iota.
      assert (VZ1 : (Z.to_N (chb_m41 d2) mod 2)%N = 1%N) by (apply N2Z.inj; rewrite N2Z.inj_mod, Z2N.id by lia; exact VB1).
      rewrite VZ1.
      eapply ss41_call. apply evt_done.
      eapply (call41U F d m sv loc fc FR st d3 m3 c3 slot e g 1%N);
        [exact AOK | exact FRM | exact LSV | exact DI | exact ROOM | exact (FSZ ltac:(lia)) | exact GR
        | exists x3; split; [exact ED3 | exact X3R'] | exact MC3 | exact XK | exact LOC3 | exact SV3 | exact PRA3
        | exact SL | exact EN | exact EK | exact HPG | exact POS | right; reflexivity].
    -  
      intros PNZ VB0.
      destruct w as [[slot e]|]; [| exfalso; apply PNZ; reflexivity].
      destruct FOUND as (SL & EE & EK & HPN & HPA & POS).
      assert (EN : nthN slot (d_h d3) h_empty = e) by (rewrite DH3; symmetry; exact EE).
      destruct (proj1 (MemInvSUc_NL librep hp F d3 st m3 c3) MC3) as (LA3 & LBL3 & NL3 & LR3).
      pose proof NL3 as (V3 & REL3 & WF3 & CH3 & SCR3 & HP3 & CB3 & AEF3 & SO3 & PAY3 & CFG3 & IB31 & IB32 & IB33 & ERR3
                         & UP3 & UR3 & SYS3 & SB3 & MEMI3 & ST3 & AUX3 & GB3).
      lazymatch type of GB3 with _ /\ _ => destruct GB3 as [GB3 ASTR3] | _ => idtac end.
      pose proof (vw_h_len _ WF3) as WHL3. pose proof (vw_h _ WF3) as WH3.
      assert (SS3 : d_steps d3 = d_steps d) by (rewrite ED3; exact R34).
      assert (EIN : In e (d_h d3)) by (rewrite <- EN, nthN_nth; apply nth_In; rewrite WHL3; lia).
      destruct (LR_KINDS m3 _ (pws c3) LA3 LBL3 LR3) as (KE & KG & _).
      pose proof (KE e EIN) as (_ & _ & _ & _ & _ & _ & KGZ & _).
      destruct (proj1 KGZ EK) as (g & HPG).
      assert (HPG3 : h_p (nthN slot (d_h d3) h_empty) = Some (ZO_gz g)) by (rewrite EN; exact HPG).
      pose proof (KG slot g SL HPG3) as GHI.
      change (pws c3) with (pws c) in GHI.
      change (nthN slot (pws c) 0) with pv in GHI.
      pose proof GHI as (GR3 & GRD & GWR).
      pose proof (HStoreKitSU.gzrep_cells37U OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m3 _ pv g GR3)
        as (CM & CS & CW & CE & (ma & CMSG) & BIS & P0 & P248 & GRG & GMODE).
      pose proof BIS as (k0 & Hk0 & HA0 & Hn0).
      assert (K0L : In k0 LBL3) by exact (LibBlkMap.bmap_In _ _ _ _ Hk0).
      assert (K0F : In k0 (ac_lb F ++ LA3 ++ LBL3)) by (apply in_or_app; right; apply in_or_app; right; exact K0L).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 K0F) as (KR1 & KR2 & KR3 & KR4 & KR5).
      assert (PAL : pv mod 8 = 0) by (rewrite <- HA0; clear - KR2; Z.div_mod_to_equations; lia).
       
      unfold GzRdArmsS.gz_of. cbv iota. rewrite HPG. cbv iota zeta.
      assert (VN0 : (Z.to_N (chb_m41 d2) mod 2 =? 0)%N = true).
      { apply N.eqb_eq. apply N2Z.inj. rewrite N2Z.inj_mod, Z2N.id by lia. exact VB0. }
      assert (VZ0 : (Z.to_N (chb_m41 d2) mod 2)%N = 0%N) by (apply N.eqb_eq; exact VN0).
      rewrite VN0. unfold GzRdOpsM.gzgetc_macro_m. cbv beta iota.
      destruct (Z.eqb_spec (gz_have g) 0) as [H0|H0].
      {  
        cbn [negb]. rewrite VZ0.
        pose proof (SU_A41_H.have_cell41U _ _ _ _ _ _ GR3) as HC0. rewrite H0 in HC0.
        eapply (ss41_mac0 _ pv m3); [exact PAL | lia | exact HC0 |]. intros zh0.
        eapply ss41_call. apply evt_done.
        eapply (call41U F d m sv loc fc FR st d3 m3 c3 slot e g 0%N);
          [exact AOK | exact FRM | exact LSV | exact DI | exact ROOM | exact (FSZ ltac:(lia)) | exact GR
          | exists x3; split; [exact ED3 | exact X3R'] | exact MC3 | exact XK | exact LOC3 | exact SV3 | exact PRA3
          | exact SL | exact EN | exact EK | exact HPG | exact POS | left; reflexivity]. }
       
      assert (MR : gz_mode g = GZ_READ) by (destruct GMODE as [MR|MW]; [exact MR | exfalso; exact (H0 (proj1 (GWR MW)))]).
      destruct (rhinvC_parts41 _ _ _ _ (GRD MR)) as (RH & RWQ & UI & WB & CP0).
      assert (RDW1 : GzReadRun.gz_rdW (GzRdOpsM.gz_take1 g)) by exact (GzRdWBridge.gz_rdW_of_oi g RWQ UI WB).
      assert (CP01 : gz_how (GzRdOpsM.gz_take1 g) = COPY -> gz_avail_in (GzRdOpsM.gz_take1 g) = 0) by exact CP0.
      assert (SZ01 : gz_size (GzRdOpsM.gz_take1 g) = 0 ->
                     gz_how (GzRdOpsM.gz_take1 g) = LOOK /\ gz_again (GzRdOpsM.gz_take1 g) = 0)
        by exact (GZSZ0 m3 _ pv g GHI MR).
      assert (EA01 : GzEAKeepLoad.gz_ea (GzRdOpsM.gz_take1 g)) by exact (GZEA m3 _ pv g GHI MR).
      assert (HRB : forall b k, In b (gz_blks g) -> LibBlkMap.bmap (d_blocks d3) LBL3 b = Some k ->
                    0 < blk_addr k /\ blk_addr k + blk_size k < 2^64).
      { intros b k _ Hk. pose proof (LibBlkMap.bmap_In _ _ _ _ Hk) as KL.
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3
                      (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror KL))))) as (R1 & _ & R3 & R4 & _).
        clear - R1 R3 R4 AH. lia. }
      assert (HPOS : 0 < gz_have g) by (destruct RH as (_ & _ & _ & RH4 & _); lia).
      destruct (SU_A41_H.mac41U_rep _ _ m3 _ pv g GzReadFrameHU.gz_defrepC_heap_frame GzReadFrameHU.gz_infrepC_heap_frame
                  GR3 RH HPOS HRB) as (HV31 & PSR & MH & MP & nxv & MN & MB & MDJ & NXR & MREP).
      pose proof (SU_A41_H.out_byte41U g (gz_next g) (SU_A41_H.ranges_bytes41U g GRG)) as CR.
      cbn [negb].
       
      eapply (ss41_mac _ pv (gz_have g) nxv (gz_pos g) (Z_to_bv 8 (GzRdOpsM.gz_out_at g (gz_next g))) m3);
        [exact PAL | lia | exact MH | exact MN | exact MP | exact MB | exact MDJ | lia | exact PSR | exact NXR | exact MEMI3
        | intros E; exfalso; lia |].
      intros _ m4 w10 w11 w12 w13 H1 H2 H3 MU4 WM4 MI4.
      rewrite (SU_A41_H.u8_small41U _ CR).
      apply evt_done.
       
      set (c0 := GzRdOpsM.gz_out_at g (gz_next g)) in *.
      set (g' := GzRdOpsM.gz_take1 g) in *.
      match goal with |- implM _ _ _ _ ?MS0 =>
        eapply implMD_bind with (Q1 := fun r s' ms' => r = ((c0, g'), d3) /\ s' = st /\ ms' = MS0);
        [ apply (GzRdOpsNrSU.nr_implMU _ _ (c0, g')); [reflexivity | apply evt_done; split; [reflexivity | split; reflexivity]]
        | ] end.
      intros r0 d4' s4' ms4 (ER & -> & ->). injection ER as -> ->. cbv beta iota zeta.
       
      set (HE4 := {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n e |} : handle DslZlibS.zobj).
      set (HS4 := set_nthN slot (d_h d3) HE4).
      set (d4 := sd_h d3 HS4).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implMD_modify_bind. cbv beta.
      change (sd_h d3 (set_nthN slot (d_h d3) HE4)) with d4.
       
      pose proof (LR_BLKS m3 _ (pws c3) LA3 LBL3 LR3) as (PB3 & LBR3).
      assert (DI3 : dinv d3) by (rewrite ED3; apply dinv_sd_pc41; [exact DI | rewrite <- ED3; exact WF3]).
      pose proof (di_ids _ DI3) as [LT3 ND3].
      assert (APA : forall a, GzStateP.gzfp (LibBlkMap.bmap (d_blocks d3) LBL3) pv g a ->
                    ~ in_block (LibBlkMap.lrems (gz_blks g) (d_blocks d3) LBL3) a /\ ~ in_block (lib_arena LA3) a
                    /\ ~ (PDSL_STATICS <= a < PDSL_STATICS + 88))
        by exact (SU_A41_H.refile41U_apart st (ac_lb F) LA3 LBL3 m3 (d_blocks d3) pv g HP3 LBR3 ND3 BIS).
      assert (M2 : forall a, in_block (LibBlkMap.lrems (gz_blks g) (d_blocks d3) LBL3) a \/ in_block (lib_arena LA3) a
                      \/ (PDSL_STATICS <= a < PDSL_STATICS + 88) -> m4 (wa a) = m3 (wa a)).
      { intros a HA. pose proof (SU_A41_H.refile41U_range st (ac_lb F) LA3 LBL3 m3 (d_blocks d3) g a HP3 LBR3 HA) as RA.
        assert (NX : ~ (pv <= a < pv + 248)).
        { intros R. destruct (APA a (or_introl R)) as (N1 & N2 & N3).
          destruct HA as [HA|[HA|HA]]; [exact (N1 HA) | exact (N2 HA) | exact (N3 HA)]. }
        apply MU4. rewrite wa_unsigned by lia. cbn [outside]. split; [lia | split; [lia | exact I]]. }
      assert (GR4 : GzStateP.gzrep psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m4 (LibBlkMap.bmap (d_blocks d3) LBL3) pv g')
        by exact (MREP m4 MU4 WM4 H1 H2 H3).
      assert (GHI4 : GzStateP.gz_handle_inv psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC
                       m4 (LibBlkMap.bmap (d_blocks d4) LBL3) pv g').
      { split; [exact GR4|]. split.
        - intros _. exact (rhinvC_of_rdW41 _ _ _ _ (SU_A41_H.rhinv_take1_41U g RH HPOS) RDW1 CP01 SZ01 EA01).
        - intros MW. exfalso. change (gz_mode g = GZ_WRITE) in MW. rewrite MR in MW. unfold GZ_READ, GZ_WRITE in MW.
          discriminate MW. }
      assert (PERM4 : Permutation (map fst (d_blocks d4)) (LibInvD.slots_blks (d_h d4))).
      { change (d_blocks d4) with (d_blocks d3). change (d_h d4) with HS4.
        unfold HS4, LibInvD.slots_blks.
        rewrite set_nthN_set_nth. rewrite (SU_A41_H.flat_map_set_nth41U _ (d_h d3) (N.to_nat slot) HE4 h_empty).
        - exact PB3.
        - rewrite WHL3. lia.
        - rewrite <- nthN_nth, EN. unfold HE4. cbn [h_p]. rewrite HPG. reflexivity. }
      assert (ZT4 : ZtInvU.ztinv d4).
      { refine (HStoreKitSU.ztinv_refile37U _ d4 slot HE4 (LR_ZTINV _ _ _ _ _ LR3) _ _ _ _ _).
        - reflexivity.
        - reflexivity.
        - intros z ds H. unfold HE4 in H. discriminate H.
        - intros z st0 H. unfold HE4 in H. discriminate H.
        - intros g0 Hp. unfold HE4 in Hp. cbn [h_p] in Hp. injection Hp as Eg0. subst g0.
          unfold HE4. cbn [h_n].
          pose proof (ztinv_gsm41 _ (LR_ZTINV _ _ _ _ _ LR3)) as ZSM.
          destruct (ZSM e g EIN HPG) as [[MM NN]|[MM NN]]; [left | right]; (split; [exact MM | exact NN]). }
      assert (LR4 : librep m4 d4 (pws c3) LA3 LBL3).
      { refine (LR_REFILE_GZ m3 m4 d3 d4 (pws c3) LA3 LBL3 LBL3 slot g g' (DslZlibS.zt_sys (d_t d3))
                  (DslZlibS.zt_errno (d_t d3)) [] [] [] LR3 SL HPG3 _ _ _ (incl_nil_l _) _ _ _ ND3 ND3 PERM4 ZT4 _ M2 _).
        - change (d_h d4) with HS4. unfold HS4, HE4. rewrite EN. reflexivity.
        - change (d_t d4) with (d_t d3). symmetry. apply HStoreKitSU.zt_eta37U.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - first [exact I | reflexivity | constructor].
        - change (pws c3) with (pws c). exact GHI4.
        - intros a Ha. exact (APA a Ha). }
       
      assert (HSR3 : hs_rel hp (d_h d3) (mv_h c3)) by (clear - REL3; unfold vm_rel in REL3; tauto).
      assert (HSR4 : hs_rel hp HS4 (mv_h c3)).
      { unfold HS4. rewrite set_nthN_set_nth. apply (HStoreKitSU.hs_rel_set_nth37U hp _ _ _ HE4 h_empty HSR3).
        intros [[k p] n] HR. rewrite <- nthN_nth, EN in HR. unfold HE4. cbn in HR |- *.
        destruct HR as (Hk & Hhp & Hp & Hn). rewrite HPG in Hhp. pose proof (LR_HP_NZ _ _ Hhp) as PNZ'.
        split; [rewrite Hk; exact EK|]. split; [apply LR_HP_SOME; clear - PNZ' Hp; lia|]. split; [exact Hp | exact Hn]. }
      assert (WF4 : vm_wf d4).
      { apply HStoreKitSU.vm_wf_sd_h37U; [exact WF3 | unfold HS4; rewrite length_set_nthN; exact WHL3 |].
        unfold HS4. rewrite set_nthN_set_nth. apply LibInvD.Forall_set_nth; [exact WH3 |].
        pose proof (proj1 (Forall_forall _ _) WH3 e EIN) as (W1 & W2). cbv beta in W1, W2 |- *. unfold HE4.
        cbn [h_kind h_n]. rewrite <- EK. split; [exact W1 | exact W2]. }
      assert (FW : Forall (fun iv : Z * Z => exists k, In k LBL3 /\ blk_addr k <= fst iv /\ snd iv <= blk_addr k + blk_size k)
                     [(pv, pv + 4); (pv + 8, pv + 24)]).
      { apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]; cbv beta; exists k0;
          (split; [exact K0L|]); cbn [fst snd]; clear - HA0 Hn0; lia. }
       
      assert (STP3 : 0 <= d_steps d3 <= GzBoundS.GZ_STEPS_MAX).
      { rewrite SS3. pose proof (di_wf _ DI) as WFd. pose proof (vw_steps _ WFd) as STV1. pose proof (vw_budget _ WFd) as STV2.
        pose proof (vw_step_max _ WFd) as STV3. destruct GR as (STV0 & _).
        unfold GzBoundS.GZ_STEPS_MAX. clear - STV0 STV1 STV2 STV3. lia. }
      assert (HU32 : 0 < gz_have g < 2 ^ 32).
      { pose proof GRG as (GU & _). unfold GzStateS.gz_u32 in GU. clear - GU HPOS. lia. }
      pose proof (runU_take1_41 (d_steps d3) g STP3 (GB3 slot g SL HPG3) HU32) as GB1.
      assert (GB4 : forall i g0, (i < 16)%N -> h_p (nthN i (d_h (sd_h d3 HS4)) h_empty) = Some (ZO_gz g0) ->
                      GzBoundS.gz_runU (d_steps (sd_h d3 HS4)) g0)
        by exact (runU_refile41 d3 d3 slot HE4 g' eq_refl eq_refl SL WHL3 GB3 eq_refl GB1).
      pose proof (HStoreKitSU.minvnl_hstore37U hp F d3 HS4 st m3 m4 c3 LA3 LBL3 _ _ AOK NL3 MU4 WM4 MI4 FW
                    (HStoreKitSU.vm_rel_sd_h37U _ _ _ _ _ _ REL3 HSR4) WF4 GB4) as NL4.
      assert (MC4 : MemInvSUc librep hp F d4 st m4 c3)
        by (apply MemInvSUc_NL; exists LA3, LBL3; split; [exact NL4 | exact LR4]).
       
      assert (PVA : pv + 248 <= ATOP) by (clear - KR4 HA0 Hn0; lia).
      assert (SPA : ATOP <= ac_sp F - SU_DS_FRAME) by (clear - ALO ARS; unfold ARM_STACK_SU in ARS; lia).
      assert (TR34 : forall A cs, rw_cells psegsUS m3 A cs -> pv + 24 <= A -> rw_cells psegsUS m4 A cs).
      { intros A cs H HA. eapply (rw_cells_transport psegsUS); [exact H | exact MU4 | exact WM4 |].
        cbn [disjoint_from]. split; [right; lia | split; [right; lia | exact I]]. }
      assert (LOC4 : rw_cells psegsUS m4 (ac_sp F - SU_DS_FRAME) [CB 248 loc])
        by (apply TR34; [exact LOC3 | clear - PVA SPA; lia]).
      assert (SV4 : rw_cells psegsUS m4 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv))
        by (apply TR34; [exact SV3 | clear - PVA SPA; unfold SU_DS_SAVES_OFF; lia]).
       
      assert (PRA4 : presSU F (winArmSU F) m m4).
      { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans F (winArmSU F) m m3 m4); [exact PRA3|].
        exact (HStoreKitSU.presS_heap37U F (winArmSU F) st LA3 LBL3 m3 m4 _ HP3 AOK MU4 WM4 FW). }
      assert (MF4 : mf 0 d d4) by (unfold d4; rewrite ED3; apply HStoreKitSU.mf_sd_pc_h37U; exact X3R').
      destruct (sd_h_fields41 d3 HS4) as (Q41 & Q42 & Q43 & _).
      assert (PC4 : d_pc d4 <= d_fe d4) by (unfold d4; rewrite Q41, Q42, ED3, R31, R32; lia).
      assert (OB : d_out_bytes d4 + 239 < 2^63).
      { pose proof ROOM as (_ & _ & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3.
        unfold d4; rewrite Q43, ED3, R35; lia. }
      rewrite VZ0.
      eapply (tail41U F d m sv loc fc FR st d4 m4 c3 pv g' c0 0%N 0);
        [exact AOK | exact FRM | exact LSV | exact MC4 | exact MI4 | eexists; exact GR4 | exact POS | exact PAL | exact PVA
        | exact LOC4 | exact SV4 | exact PRA4 | exact MF4 | lia | exact PC4 | exact OB | clear - CR; lia | left; reflexivity].
  Qed.

  Theorem SU_A41_proof : SU_A41.SU_A41_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using BK41S BKK41S GZEA GZG GZGETC_LE GZOK GZSZ0 LR_BLKS LR_FRAME LR_HP_NZ LR_HP_SOME LR_KINDS LR_REFILE_GZ
              LR_VM LR_ZTINV NOTE RUNK Z41S ZTERR41.
    unfold SU_A41.SU_A41_stmt. eapply arm_stmtSUxB_of0; [exact su41_core | exact BK41S | exact BKK41S].
  Qed.

End SU41.
