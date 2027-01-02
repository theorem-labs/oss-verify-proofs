(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState DeflateApi2.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudLift BlkLift LibInvD ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP ExitKitUS RHeapTailU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP GzInHeapS TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap GzSetparamsRun GzRunFacts GzWriteRun ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzSetparamsM GzBufferS GzReadM GzOpenM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSExitP ZliftSRefileP SysCellsP GzStateP GzCallP GzBufferStmtP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Step Mem MonadX.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RDriver_kit GzqStmtSU GzReadFrameHU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqLeaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzOpenArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzErrorS StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCloseS GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRepsC RF_mallocE TrampSysStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzArmCallSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS SysState GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.      
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require cstr_siteG_SU cstr_siteG_SU_proof build_mode_siteSU build_mode_siteSU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require hput_siteSU hput_siteSU_proof kill_stmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require HdropModelS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require u8_pre_ofA_r2 u8_pre_ofA_r2_proof zalloc_siteA_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require LibRepGrant_r2 dsl_zalloc_spec_r2 strlen_spec_r2 strlen_spec_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require note_siteGSU note_siteGDSU towrite_proof_r2_proof gzdopen_siteOSU gzopen_siteOSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A36_lib SU_A35_lib SU_A35_note.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require U2Kit.             
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require F_fmt_fp_lib.      
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A17_proof.   
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A35_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A35.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib U_u32 PA_minvT PA_zsite LocalePresSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdErrno.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
 
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

Lemma S35_ENTRY_arm : SU_ARM_ENTRY 35 = S35_ENTRY.
Proof. vm_compute. reflexivity. Qed.

Lemma gz_rw_range35 : forall s, 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.gz_rw s <= 2.
Proof.
  intros s. rewrite SU_A36_lib.gz_rw_fold36.
  assert (G : forall l acc, 0 <= acc <= 2 -> 0 <= fold_left SU_A36_lib.rw_step36 l acc <= 2).
  { induction l as [|ch l IH]; intros acc A; cbn [fold_left]; [exact A|]. apply IH.
    unfold SU_A36_lib.rw_step36, DslZlibS.GZ_R, DslZlibS.GZ_W.
    destruct (ch =? 114); [lia|]. destruct ((ch =? 119) || (ch =? 97)); lia. }
  apply G. lia.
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
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.zbyte_at_to_bytes; assumption.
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

Lemma signed_lit : forall z, -2^63 <= z < 2^63 -> bv_signed (Z_to_bv 64 z) = z.
Proof.
  intros z R. rewrite Z_to_bv_signed. apply bv_swrap_small.
  assert (H : bv_half_modulus 64 = 2^63) by (vm_compute; reflexivity). rewrite H. lia.
Qed.

 
Lemma locals_C4 : forall segs (m : word -> option byte) A (bs : list byte), rw_cells segs m A [CB 248 bs] ->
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

Lemma locals_merge : forall segs (m : word -> option byte) A x y w, length x = 128%nat -> length y = 116%nat ->
  rw_cells segs m A [CB 128 x; C4 w; CB 116 y] -> rw_cells segs m A [CB 248 (x ++ le4 w ++ y)].
Proof.
  intros segs m A x y w Lx Ly [[Wf Hb] Hw]. split; [split|].
  - cbn [cells_wf cell_wf]. split; [rewrite !length_app, Mem.length_le4, Lx, Ly; reflexivity| exact I].
  - cbn [cells_bytes cbytes] in Hb |- *. rewrite !app_nil_r in *. exact Hb.
  - cbn [cells_size csize] in Hw |- *. exact Hw.
Qed.

 
Lemma gzrep_gzerror_cells : forall segs gz_defrep gz_infrep (m : word -> option byte) L p g,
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

Lemma ticks_small : forall k t, 0 <= t -> t + Z.of_nat k < 2^32 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.ticks k t = t + Z.of_nat k.
Proof.
  induction k as [|k IH]; intros t H0 H1; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.ticks]; [lia|].
  rewrite IH by lia. rewrite ZliftSRefileP.rf_m32_small by lia. lia.
Qed.

Lemma choice_val : forall b (n : N), 0 <= b -> Z.of_N (Z.to_N b mod n) = b mod Z.of_N n.
Proof. intros b n H. rewrite N2Z.inj_mod, Z2N.id by lia. reflexivity. Qed.

Lemma chd_sd : forall (d : DS), exists x, chd_m d = sd_pc d x.
Proof.
  intros d. unfold chd_m. destruct (d_fe d <=? d_pc d); [exists (d_pc d); symmetry; apply sd_pc_same| eexists; reflexivity].
Qed.

Lemma cells_size_map_C8L : forall (l : list word), Z.of_nat (cells_size (map C8 l)) = 8 * Z.of_nat (length l).
Proof.
  induction l as [|x l IH]; [reflexivity|]. cbn [map cells_size length]. rewrite Nat2Z.inj_add, IH. cbn [csize]. lia.
Qed.

 
Lemma mbind_ret_inv38 : forall {A B} (m : Prog.M A) (f : A -> Prog.M B) b,
  Prog.mbind m f = Prog.MRet b -> exists a, m = Prog.MRet a /\ f a = Prog.MRet b.
Proof.
  intros A B m f b H. destruct m as [a| bs k| c| k]; cbn in H;
    [exists a; split; [reflexivity| exact H]| discriminate H| discriminate H| discriminate H].
Qed.

Lemma gzsp_rc_cases : forall {G} hk gzerr strerr g lv st (s s' : G) r g',
  GzSetparamsM.gzsetparams_m hk gzerr strerr g lv st s = Prog.MRet ((r, g'), s') ->
  r = Z_OK \/ r = Z_STREAM_ERROR \/ r = GzStateS.gz_err g'.
Proof.
  intros G hk gzerr strerr g lv st s s' r g' H. unfold GzSetparamsM.gzsetparams_m in H.
  match type of H with context [if ?c then _ else _] => destruct c end.
  { cbv [ZIface.sret] in H. injection H as E1 E2 E3. subst. right; left; reflexivity. }
  cbv [ZIface.sbind] in H. apply mbind_ret_inv38 in H as ([g1 s1] & _ & H). cbn [fst snd] in H.
  match type of H with context [if ?c then _ else _] => destruct c end.
  { cbv [ZIface.sret] in H. injection H as E1 E2 E3. subst. left; reflexivity. }
  apply mbind_ret_inv38 in H as ([[r1 g2] s2] & _ & H). cbn [fst snd] in H.
  destruct (r1 =? -1).
  { cbv [ZIface.sret] in H. injection H as E1 E2 E3. subst. right; right; reflexivity. }
  apply mbind_ret_inv38 in H as ([[r2 g3] s3] & _ & H). cbn [fst snd] in H.
  destruct (r2 =? -1); cbv [ZIface.sret] in H; injection H as E1 E2 E3; subst; [right; right; reflexivity| left; reflexivity].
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

Lemma mf_chd : forall (d : DS), d_pc d <= d_fe d -> mf 0 d (chd_m d).
Proof.
  intros d H. unfold chd_m. destruct (Z.leb_spec (d_fe d) (d_pc d)); [apply mf_refl; lia| apply mf_sd_pc; lia].
Qed.



Lemma zlift_exit_fields38 : forall (d d' : DS), GzArmCallSU.zlift_exitU d d' ->
  d_h d' = d_h d /\ d_arena d' = d_arena d /\ d_steps d' = d_steps d
  /\ d_t d' = DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d) (DslZlibS.zt_sys (d_t d'))) (DslZlibS.zt_errno (d_t d')).
Proof.
  intros d d' H. unfold GzArmCallSU.zlift_exitU in H.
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


 
Lemma locals_C8_35 : forall segs (m : word -> option byte) A (bs : list byte), rw_cells segs m A [CB 248 bs] ->
  exists x y w, length x = 128%nat /\ length y = 112%nat /\ rw_cells segs m A [CB 128 x; C8 w; CB 112 y].
Proof.
  intros segs m A bs H.
  pose proof (proj1 (proj1 H)) as WF. cbn [cells_wf cell_wf] in WF. destruct WF as [LB _].
  pose proof (Step.rw_cells_cb_split segs m A [CB 248 bs] _ 128 8 H eq_refl eq_refl) as H2. cbn in H2.
  assert (L8 : length (firstn 8 (skipn 128 bs)) = 8%nat) by (rewrite length_firstn, length_skipn; lia).
  pose proof (SUSpFrame.junk8_C8 _ L8) as J8.
  exists (firstn 128 bs), (skipn 136 bs), (Z_to_bv 64 (zjunk (firstn 8 (skipn 128 bs)))).
  split; [rewrite length_firstn; lia|]. split; [rewrite length_skipn; lia|].
  destruct H2 as [[Wf Hb] Hw]. split; [split|].
  - cbn in Wf |- *. tauto.
  - cbn [cells_bytes cbytes] in Hb, J8 |- *. rewrite app_nil_r in J8. rewrite J8. exact Hb.
  - cbn [cells_size csize] in Hw |- *. exact Hw.
Qed.

 
Lemma sd_pc_sd_pc35 : forall (d : DS) x y, sd_pc (sd_pc d x) y = sd_pc d y.
Proof. intros d x y. destruct d; reflexivity. Qed.

Lemma nthN_znth35 : forall (l : list Z) c (n : N), 0 <= c -> (0 < n)%N ->
  nthN (Z.to_N c mod n)%N l 0 = znth l (c mod Z.of_N n).
Proof.
  intros l c n Hc Hn. rewrite nthN_nth. unfold znth.
  rewrite (proj2 (Z.ltb_ge _ _)) by (apply Z.mod_pos_bound; lia).
  f_equal. rewrite <- Z_N_nat. rewrite Z2N.inj_mod by lia. rewrite N2Z.id. reflexivity.
Qed.

Lemma nat_mod35 : forall c (n : N), 0 <= c -> (0 < n)%N -> N.to_nat (Z.to_N c mod n)%N = Z.to_nat (c mod Z.of_N n).
Proof. intros c n Hc Hn. rewrite <- Z_N_nat. rewrite Z2N.inj_mod by lia. rewrite N2Z.id. reflexivity. Qed.

Lemma sd_pc_fe35 : forall (d : DS) x, d_fe (sd_pc d x) = d_fe d.
Proof. reflexivity. Qed.
Lemma sd_pc_prog35 : forall (d : DS) x, d_prog (sd_pc d x) = d_prog d.
Proof. reflexivity. Qed.
Lemma sd_pc_pc35 : forall (d : DS) x, d_pc (sd_pc d x) = x.
Proof. reflexivity. Qed.

Lemma implM_u8_bind35 : forall {B} (k : Z -> MD PState bptr DslZlibS.zt DslZlibS.zobj B) (d : DS) st Q ms,
  Forall (fun b => 0 <= b < 256) (d_prog d) -> 0 <= d_pc d ->
  implM psegsUS (k (fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.obyte (d_fe d) (to_bytes (d_prog d)) (d_pc d)))
                   (sd_pc d (snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.obyte (d_fe d) (to_bytes (d_prog d)) (d_pc d))))) st Q ms ->
  implM psegsUS (bindD dsl_u8 k d) st Q ms.
Proof.
  intros B k d st Q ms R P H. unfold dsl_u8. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implMD_pure_bind.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.obyte in H.
  destruct (Z.ltb_spec (d_pc d) (d_fe d)) as [L|L]; cbn [fst snd] in H |- *.
  - rewrite (proj2 (Z.leb_gt (d_fe d) (d_pc d)) L). cbn [fst snd].
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.zbyte_at_to_bytes in H by assumption. exact H.
  - rewrite (proj2 (Z.leb_le (d_fe d) (d_pc d)) L). cbn [fst snd]. rewrite sd_pc_same in H. exact H.
Qed.

Lemma implM_choice_bind35 : forall {B} (n : N) (k : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj B) (d : DS) st Q ms,
  Forall (fun b => 0 <= b < 256) (d_prog d) -> 0 <= d_pc d ->
  implM psegsUS (k (if (n =? 0)%N then 0%N else (Z.to_N (fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.obyte (d_fe d) (to_bytes (d_prog d)) (d_pc d))) mod n)%N)
                   (sd_pc d (snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.obyte (d_fe d) (to_bytes (d_prog d)) (d_pc d))))) st Q ms ->
  implM psegsUS (bindD (dsl_choice n) k d) st Q ms.
Proof.
  intros B n k d st Q ms R P H. unfold dsl_choice.
  eapply implMD_bind with
    (Q1 := fun p s' ms' => p = ((if (n =? 0)%N then 0%N
                                 else (Z.to_N (fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.obyte (d_fe d) (to_bytes (d_prog d)) (d_pc d))) mod n)%N),
                                sd_pc d (snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.obyte (d_fe d) (to_bytes (d_prog d)) (d_pc d))))
                           /\ s' = st /\ ms' = ms).
  - apply implM_u8_bind35; [exact R| exact P|]. cbv beta. apply implMD_ret. apply evt_done. auto.
  - intros a d' s' ms' (E & -> & ->). inversion E; subst. exact H.
Qed.

Lemma implM_extras_bind35 : forall (kk : nat) {B} (k : list Z -> MD PState bptr DslZlibS.zt DslZlibS.zobj B) (d : DS) st Q ms,
  Forall (fun b => 0 <= b < 256) (d_prog d) -> 0 <= d_pc d <= d_fe d ->
  implM psegsUS (k (fst (build_mode_siteSU.bm_extrasU (d_fe d) (to_bytes (d_prog d)) (d_pc d) kk))
                   (sd_pc d (snd (build_mode_siteSU.bm_extrasU (d_fe d) (to_bytes (d_prog d)) (d_pc d) kk)))) st Q ms ->
  implM psegsUS (bindD (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.gz_extrasD kk) k d) st Q ms.
Proof.
  induction kk as [|kk IH]; intros B k d st Q ms R P H.
  - cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.gz_extrasD build_mode_siteSU.bm_extrasU fst snd] in H |- *. rewrite sd_pc_same in H.
    eapply implMD_bind with (Q1 := fun p s' ms' => p = ([], d) /\ s' = st /\ ms' = ms).
    + apply implMD_ret. apply evt_done. auto.
    + intros a d' s' ms' (E & -> & ->). inversion E; subst. exact H.
  - revert H. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.gz_extrasD build_mode_siteSU.bm_extrasU].
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.obyte_range (d_fe d) (to_bytes (d_prog d)) (d_pc d) ltac:(lia)) as OR.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.obyte (d_fe d) (to_bytes (d_prog d)) (d_pc d)) as [c pc1] eqn:EO. cbn [fst snd] in OR.
    destruct (build_mode_siteSU.bm_extrasU (d_fe d) (to_bytes (d_prog d)) pc1 kk) as [rest pc2] eqn:EX.
    cbn [fst snd]. intros H.
    eapply implMD_bind with
      (Q1 := fun p s' ms' => p = (Prelim.znth OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.GZ_EXTRA (c mod 21) :: rest, sd_pc d pc2) /\ s' = st /\ ms' = ms).
    + apply implM_choice_bind35; [exact R| lia|]. rewrite EO. cbn [fst snd].
      change ((21 =? 0)%N) with false. cbv iota beta.
      apply IH; [rewrite sd_pc_prog35; exact R| rewrite sd_pc_pc35, sd_pc_fe35; lia|].
      rewrite sd_pc_fe35, sd_pc_prog35, sd_pc_pc35, EX. cbn [fst snd].
      apply implMD_ret. apply evt_done. split; [| auto].
      rewrite sd_pc_sd_pc35. rewrite (nthN_znth35 _ c 21) by lia. reflexivity.
    + intros a d' s' ms' (E & -> & ->). inversion E; subst. exact H.
Qed.

 
Lemma implM_gz_modeD35 : forall {B} (k : list Z * Z -> MD PState bptr DslZlibS.zt DslZlibS.zobj B) (d : DS) st Q ms,
  Forall (fun b => 0 <= b < 256) (d_prog d) -> 0 <= d_pc d <= d_fe d ->
  implM psegsUS (k (fst (fst (build_mode_siteSU.build_mode_funU (d_fe d) (to_bytes (d_prog d)) (d_pc d))),
                    snd (fst (build_mode_siteSU.build_mode_funU (d_fe d) (to_bytes (d_prog d)) (d_pc d))))
                   (sd_pc d (snd (build_mode_siteSU.build_mode_funU (d_fe d) (to_bytes (d_prog d)) (d_pc d))))) st Q ms ->
  implM psegsUS (bindD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.gz_modeD k d) st Q ms.
Proof.
  intros B k d st Q ms R P. unfold build_mode_siteSU.build_mode_funU.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.obyte_range (d_fe d) (to_bytes (d_prog d)) (d_pc d) ltac:(lia)) as OR0.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.obyte (d_fe d) (to_bytes (d_prog d)) (d_pc d)) as [b pc1] eqn:E0. cbn [fst snd] in OR0.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.obyte_range (d_fe d) (to_bytes (d_prog d)) pc1 ltac:(lia)) as OR1.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.obyte (d_fe d) (to_bytes (d_prog d)) pc1) as [nx pc2] eqn:E1. cbn [fst snd] in OR1.
  destruct (build_mode_siteSU.bm_extrasU (d_fe d) (to_bytes (d_prog d)) pc2 (Z.to_nat (nx mod 7))) as [ex pc3] eqn:E2.
  cbv beta iota zeta. cbn [fst snd]. intros H.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.gz_modeD.
  set (S := (if Prelim.znth OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.GZ_BASE (b mod 5) =? 0 then [] else [Prelim.znth OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.GZ_BASE (b mod 5)]) ++ ex) in *.
  eapply implMD_bind with (Q1 := fun p s' ms' => p = ((S, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.gz_rw S), sd_pc d pc3) /\ s' = st /\ ms' = ms).
  - apply implM_choice_bind35; [exact R| lia|]. rewrite E0. cbn [fst snd]. change ((5 =? 0)%N) with false. cbv iota beta.
    apply implM_choice_bind35; [rewrite sd_pc_prog35; exact R| rewrite sd_pc_pc35; lia|].
    rewrite sd_pc_fe35, sd_pc_prog35, sd_pc_pc35, E1. cbn [fst snd]. change ((7 =? 0)%N) with false. cbv iota beta.
    rewrite (nat_mod35 nx 7) by lia. change (Z.of_N 7) with 7.
    apply implM_extras_bind35; [rewrite sd_pc_prog35; exact R| rewrite sd_pc_sd_pc35, sd_pc_pc35, sd_pc_fe35; lia|].
    rewrite sd_pc_sd_pc35, sd_pc_fe35, sd_pc_prog35, sd_pc_pc35, E2. cbn [fst snd].
    cbv beta zeta. apply implMD_ret. apply evt_done. split; [| auto].
    rewrite sd_pc_sd_pc35. rewrite (nthN_znth35 _ b 5) by lia. reflexivity.
  - intros a d' s' ms' (E & -> & ->). inversion E; subst. exact H.
Qed.

 
Lemma gz_extra_byte35 : forall i, 0 <= i < 21 -> 0 < Prelim.znth OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.GZ_EXTRA i < 256.
Proof.
  intros i R.
  assert (E : i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8 \/ i = 9 \/ i = 10 \/ i = 11 \/
              i = 12 \/ i = 13 \/ i = 14 \/ i = 15 \/ i = 16 \/ i = 17 \/ i = 18 \/ i = 19 \/ i = 20) by lia.
  repeat destruct E as [-> | E]; try (subst i); vm_compute; split; reflexivity.
Qed.

Lemma gz_base_byte35 : forall i, 0 <= i < 5 -> Prelim.znth OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.GZ_BASE i = 0 \/ 0 < Prelim.znth OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.GZ_BASE i < 256.
Proof.
  intros i R. assert (E : i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4) by lia.
  repeat destruct E as [-> | E]; try (subst i); vm_compute; [right; split; reflexivity| right; split; reflexivity
                                                           | right; split; reflexivity| left; reflexivity| right; split; reflexivity].
Qed.

Lemma bm_extras35 : forall fe pay pc k, pc <= fe ->
  pc <= snd (build_mode_siteSU.bm_extrasU fe pay pc k) <= fe
  /\ length (fst (build_mode_siteSU.bm_extrasU fe pay pc k)) = k
  /\ Forall (fun b => 0 < b < 256) (fst (build_mode_siteSU.bm_extrasU fe pay pc k)).
Proof.
  intros fe pay pc k. revert pc. induction k as [|k IH]; intros pc P.
  - cbn. split; [lia|]. split; [reflexivity| constructor].
  - cbn [build_mode_siteSU.bm_extrasU].
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.obyte_range fe pay pc P) as OR.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.obyte fe pay pc) as [c pc1]. cbn [fst snd] in OR.
    pose proof (IH pc1 ltac:(lia)) as (H1 & H2 & H3).
    destruct (build_mode_siteSU.bm_extrasU fe pay pc1 k) as [rest pc2]. cbn [fst snd] in *.
    split; [lia|]. split; [cbn; lia|].
    constructor; [apply gz_extra_byte35; apply Z.mod_pos_bound; lia| exact H3].
Qed.

Lemma bm_fun35 : forall fe pay pc, pc <= fe ->
  pc <= snd (build_mode_siteSU.build_mode_funU fe pay pc) <= fe
  /\ (length (fst (fst (build_mode_siteSU.build_mode_funU fe pay pc))) <= 7)%nat
  /\ Forall (fun b => 0 < b < 256) (fst (fst (build_mode_siteSU.build_mode_funU fe pay pc))).
Proof.
  intros fe pay pc P. unfold build_mode_siteSU.build_mode_funU.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.obyte_range fe pay pc P) as OR0.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.obyte fe pay pc) as [b pc1]. cbn [fst snd] in OR0.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.obyte_range fe pay pc1 ltac:(lia)) as OR1.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.obyte fe pay pc1) as [nx pc2]. cbn [fst snd] in OR1.
  pose proof (bm_extras35 fe pay pc2 (Z.to_nat (nx mod 7)) ltac:(lia)) as (X1 & X2 & X3).
  destruct (build_mode_siteSU.bm_extrasU fe pay pc2 (Z.to_nat (nx mod 7))) as [ex pc3]. cbn [fst snd] in *.
  assert (NX : (Z.to_nat (nx mod 7) <= 6)%nat) by (pose proof (Z.mod_pos_bound nx 7 ltac:(lia)); lia).
  pose proof (gz_base_byte35 (b mod 5) ltac:(apply Z.mod_pos_bound; lia)) as BB.
  split; [lia|].
  destruct (Z.eqb_spec (Prelim.znth OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.GZ_BASE (b mod 5)) 0) as [EZ|NZ]; cbn [app length].
  - split; [lia| exact X3].
  - split; [lia|]. constructor; [lia| exact X3].
Qed.

Lemma dinv_sd_pc35 : forall (d : DS) x, dinv d -> d_op_off d <= x <= d_fe d -> dinv (sd_pc d x).
Proof.
  intros d x [W L A H0 B I] R. constructor; [apply vm_wf_sd_pc; [exact W| exact R]| exact L| exact A| exact H0| exact B| exact I].
Qed.

Lemma dinv_chd35 : forall (d : DS), dinv d -> dinv (chd_m d).
Proof.
  intros d DI. pose proof (vw_cur _ (di_wf _ DI)) as CUR. unfold chd_m.
  destruct (Z.leb_spec (d_fe d) (d_pc d)); [exact DI| apply dinv_sd_pc35; [exact DI| lia]].
Qed.

Lemma implMD_assoc35 : forall {A B C} (m : MD PState bptr DslZlibS.zt DslZlibS.zobj A)
    (g : A -> MD PState bptr DslZlibS.zt DslZlibS.zobj B) (f : B -> MD PState bptr DslZlibS.zt DslZlibS.zobj C) (d : DS) st Q ms,
  implM psegsUS (bindD m (fun a => bindD (g a) f) d) st Q ms -> implM psegsUS (bindD (bindD m g) f d) st Q ms.
Proof. intros A B C m g f d st Q ms H. unfold bindD in *. apply MonadX.implM_bind_assoc. exact H. Qed.

 
Lemma zlift_mf35 : forall (d d' : DS) k, GzArmCallSU.zlift_exitU d d' -> 0 <= k ->
  d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + k -> d_pc d <= d_fe d -> mf k d d'.
Proof.
  intros d d' k H K TK P. unfold GzArmCallSU.zlift_exitU in H. rewrite H.
  constructor; cbn; try reflexivity; try lia; try (exists []; reflexivity).
Qed.

Lemma dinv_zlift35 : forall (d d' : DS), dinv d -> GzArmCallSU.zlift_exitU d d' ->
  ids_ok (d_blocks d') (d_alloc_n d') -> 0 <= d_alloc_n d' < 2^31 -> dinv d'.
Proof.
  intros d d' [W L A H0 B I] H IDS AN. unfold GzArmCallSU.zlift_exitU in H. rewrite H.
  constructor; cbn; try assumption.
  destruct W; constructor; cbn; assumption.
Qed.

 
Lemma hput_mf35 : forall (d dk : DS) slot hs, kill_frame_gz (hclr slot (snd (HdropModelS.u8DS d))) dk ->
  d_pc d <= d_fe d -> mf GZCLOSE_TICKS_S d (sd_h dk hs).
Proof.
  intros d dk slot hs [EQ SUB TK] P. rewrite EQ.
  unfold HdropModelS.u8DS, hclr, GZCLOSE_TICKS_S in *.
  destruct (Z.leb_spec (d_fe d) (d_pc d)); cbn in TK; cbn [snd].
  - constructor; cbn; try reflexivity; try lia; try (exists []; reflexivity).
  - constructor; cbn; try reflexivity; try lia; try (exists []; reflexivity).
Qed.

Lemma bm_rw35 : forall fe pay pc,
  snd (fst (build_mode_siteSU.build_mode_funU fe pay pc)) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.gz_rw (fst (fst (build_mode_siteSU.build_mode_funU fe pay pc))).
Proof.
  intros fe pay pc. unfold build_mode_siteSU.build_mode_funU.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.obyte fe pay pc) as [b pc1]. destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.obyte fe pay pc1) as [nx pc2].
  destruct (build_mode_siteSU.bm_extrasU fe pay pc2 (Z.to_nat (nx mod 7))) as [ex pc3]. reflexivity.
Qed.

 
Lemma rw_cb_of_bytes35 : forall (m : word -> option byte) lo hi A (bs : list byte), bytes_at psegsUS m A bs ->
  stk psegsUS m lo hi -> lo <= A -> A + Z.of_nat (length bs) <= hi ->
  rw_cells psegsUS m A [CB (length bs) bs].
Proof.
  intros m lo hi A bs BA (S1 & S2 & S) L1 L2. pose proof BA as (B0 & B1 & B2).
  split; [split|].
  - cbn. split; [reflexivity| exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact BA.
  - cbn [cells_size csize]. rewrite Nat.add_0_r. split; [exact B0|]. split; [exact B1|].
    intros i Hi. apply (S (A + i)). lia.
Qed.

 
Lemma rw_cells_sub_keep35 : forall (m m' : word -> option byte) A (n : nat) bs B cs,
  rw_cells psegsUS m A [CB n bs] -> rw_cells psegsUS m' A [CB n bs] -> rw_cells psegsUS m B cs ->
  A <= B -> B + Z.of_nat (cells_size cs) <= A + Z.of_nat n -> rw_cells psegsUS m' B cs.
Proof.
  intros m m' A n bs B cs [[W1 B1] _] [[_ B2] Wr2] [[Wc Bc] Wrc] L1 L2.
  pose proof (cells_bytes_length cs Wc) as LC.
  cbn [cells_bytes cbytes] in B1, B2. rewrite app_nil_r in B1, B2.
  cbn [cells_wf cell_wf] in W1. destruct W1 as [LB _].
  destruct B1 as (_ & _ & B1). destruct B2 as (_ & _ & B2). destruct Bc as (Bc0 & Bc1 & Bc).
  destruct Wr2 as (_ & _ & Wr2). destruct Wrc as (Wc0 & Wc1 & _). cbn [cells_size csize] in Wr2. rewrite Nat.add_0_r in Wr2.
  split; [split; [exact Wc|]|].
  - split; [exact Bc0|]. split; [exact Bc1|]. intros i Hi. rewrite <- (Bc i Hi).
    rewrite LC in Hi.
    replace (B + Z.of_nat i) with (A + Z.of_nat (Z.to_nat (B - A) + i)) by lia.
    rewrite (B1 (Z.to_nat (B - A) + i)%nat) by lia. rewrite (B2 (Z.to_nat (B - A) + i)%nat) by lia. reflexivity.
  - split; [exact Wc0|]. split; [exact Wc1|]. intros i Hi.
    replace (B + i) with (A + (B - A + i)) by lia. apply Wr2. lia.
Qed.

 
Lemma bytes_sub35 : forall (m : word -> option byte) A (n : nat) bs B (k : nat),
  rw_cells psegsUS m A [CB n bs] -> A <= B -> B + Z.of_nat k <= A + Z.of_nat n ->
  exists ys, length ys = k /\ bytes_at psegsUS m B ys.
Proof.
  intros m A n bs B k H L1 L2. pose proof (stk_of_rw_cells psegsUS m A _ H) as S. cbn [cells_size csize] in S.
  rewrite Nat.add_0_r in S.
  destruct (stk_split psegsUS m A (B + Z.of_nat k) (A + Z.of_nat n) S ltac:(lia)) as [S1 _].
  destruct (stk_split psegsUS m A B (B + Z.of_nat k) S1 ltac:(lia)) as [_ S2].
  destruct (stk_bytes psegsUS m B (B + Z.of_nat k) S2 ltac:(lia)) as (ys & Ly & Bys).
  exists ys. split; [lia| exact Bys].
Qed.

 
Lemma strslack35 : forall (m : word -> option byte) A lc (s : list Z), rw_cells psegsUS m A [CB 248 lc] ->
  bytes_at psegsUS m (A + 128) (to_bytes (s ++ [0])) -> (length s <= 7)%nat -> A mod 8 = 0 ->
  GzLocaleP.STRSLACK_OK psegsUS m (A + 128) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.F_fmt_fp_lib.zb s).
Proof.
  intros m A lc s H BS LS AM.
  destruct (bytes_sub35 m A 248 lc (A + 128 + Z.of_nat (length s) + 1) (7 - length s) H ltac:(lia) ltac:(lia))
    as (ys & Ly & Bys).
  exists ys. split.
  - assert (E : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.F_fmt_fp_lib.zb s ++ Z_to_bv 8 0 :: ys = to_bytes (s ++ [0]) ++ ys).
    { unfold to_bytes, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.F_fmt_fp_lib.zb. rewrite map_app. cbn [map].
      rewrite <- app_assoc. reflexivity. }
    rewrite E. apply (proj2 (bytes_at_app psegsUS m (A + 128) _ _)). split; [exact BS|].
    replace (A + 128 + Z.of_nat (length (to_bytes (s ++ [0])))) with (A + 128 + Z.of_nat (length s) + 1)
      by (unfold to_bytes; rewrite length_map, length_app; cbn [length]; lia).
    exact Bys.
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.F_fmt_fp_lib.zb. rewrite length_map, Ly. Z.div_mod_to_equations. lia.
Qed.

 
Lemma stk_wmono35 : forall (m m' : word -> option byte) lo hi, stk psegsUS m lo hi -> wmono psegsUS m m' ->
  AddrUS.img_hi <= lo -> hi <= 2^64 -> stk psegsUS m' lo hi.
Proof.
  intros m m' lo hi (H1 & H2 & H) WM L1 L2. split; [lia|]. split; [lia|].
  intros a Ha. destruct (H a Ha) as [Hw _]. pose proof (WM _ Hw) as Hw'. split; [exact Hw'|].
  rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.U2Kit.wview_above m' a) in Hw' by lia.
  destruct (m' (wa a)) as [b|] eqn:E; [| contradiction].
  exists b. unfold mrd. rewrite E. reflexivity.
Qed.

 
Lemma stk_cb35 : forall (m : word -> option byte) lo A top (n : nat), stk psegsUS m lo top -> lo <= A -> A + Z.of_nat n <= top ->
  exists bs, length bs = n /\ rw_cells psegsUS m A [CB n bs].
Proof.
  intros m lo A top n ST L1 L2.
  destruct (stk_split psegsUS m lo (A + Z.of_nat n) top ST ltac:(lia)) as [S1 _].
  destruct (stk_split psegsUS m lo A (A + Z.of_nat n) S1 ltac:(lia)) as [_ S2].
  destruct (stk_carve psegsUS m A (A + Z.of_nat n) n S2 ltac:(lia)) as [_ (junk & J)].
  replace (A + Z.of_nat n - Z.of_nat n) with A in J by lia.
  exists junk. split; [| exact J].
  destruct J as [[W _] _]. cbn [cells_wf cell_wf] in W. tauto.
Qed.

 
Lemma le8_small35 : forall z, 0 <= z < 2^32 -> le8 (Z_to_bv 64 z) = le4 (Z_to_bv 64 z) ++ le4 (Z_to_bv 64 0).
Proof.
  intros z Hz. unfold le8, le4, word_to_le_bytes. rewrite !unsigned_lit by lia.
  cbn [Z_to_le_bytes app]. rewrite !Z.shiftr_shiftr by lia.
  change (8+8) with 16. change (16+8) with 24. change (24+8) with 32. change (32+8) with 40. change (40+8) with 48. change (48+8) with 56.
  assert (E : forall k, 32 <= k -> Z.shiftr z k = 0).
  { intros k Hk. destruct (Z.eq_dec z 0) as [->|]; [apply Z.shiftr_0_l|]. apply Z.shiftr_eq_0; [lia|].
    apply Z.lt_le_trans with 32; [apply Z.log2_lt_pow2; lia| lia]. }
  rewrite (E 32), (E 40), (E 48), (E 56) by lia. rewrite !Z.shiftr_0_l. reflexivity.
Qed.

Lemma c8_c4_35 : forall (m : word -> option byte) A z, rw_cells psegsUS m A [C8 (Z_to_bv 64 z)] -> 0 <= z < 2^32 ->
  rw_cells psegsUS m A [C4 (Z_to_bv 64 z); C4 (Z_to_bv 64 0)].
Proof.
  intros m A z H R. eapply rw_cells_recast; [exact H| cbn; tauto| | reflexivity].
  cbn [cells_bytes cbytes]. rewrite !app_nil_r. rewrite le8_small35 by exact R. reflexivity.
Qed.

 
Lemma locals_carve35 : forall (m : word -> option byte) lo A top, stk psegsUS m lo top -> lo <= A -> A + 248 <= top ->
  exists bs, rw_cells psegsUS m A [CB 248 bs].
Proof.
  intros m lo A top ST L1 L2.
  destruct (stk_split psegsUS m lo (A + 248) top ST ltac:(lia)) as [S1 _].
  destruct (stk_split psegsUS m lo A (A + 248) S1 ltac:(lia)) as [_ S2].
  destruct (stk_carve psegsUS m A (A + 248) 248 S2 ltac:(lia)) as [_ (junk & J)].
  exists junk. replace (A + 248 - Z.of_nat 248) with A in J by lia. exact J.
Qed.


 
Lemma zgrant_mf35 : forall (d : DS) p t, d_pc d <= d_fe d ->
  mf 0 d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_zalloc_spec_r2.zgrant d p t).
Proof.
  intros d p t LE. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_zalloc_spec_r2.zgrant. destruct d; cbn in *.
  constructor; cbn; try reflexivity; try lia; [exists []; reflexivity| exists [(p, t)]; reflexivity].
Qed.

 
Lemma cb_prefix35 : forall (m : word -> option byte) A (l1 l2 : list byte),
  rw_cells psegsUS m A [CB (length (l1 ++ l2)) (l1 ++ l2)] -> rw_cells psegsUS m A [CB (length l1) l1].
Proof.
  intros m A l1 l2 H. pose proof (stk_of_rw_cells psegsUS m A _ H) as S. cbn [cells_size csize] in S.
  rewrite Nat.add_0_r, length_app in S.
  destruct H as [[_ BA] _]. cbn [cells_bytes cbytes] in BA. rewrite app_nil_r in BA.
  apply (proj1 (bytes_at_app psegsUS m A l1 l2)) in BA. destruct BA as [B1 _].
  apply (rw_cb_of_bytes35 m A (A + Z.of_nat (length l1 + length l2)) A l1 B1 S); lia.
Qed.

 
Lemma str_ne35 : forall (path : list Z), Forall (fun b => 0 < b < 256) path -> ~ In (Z_to_bv 8 0) (map (Z_to_bv 8) path).
Proof.
  intros path F H. apply in_map_iff in H. destruct H as (x & E & Hx). rewrite Forall_forall in F. specialize (F x Hx).
  apply (f_equal bv_unsigned) in E. rewrite !Z_to_bv_unsigned in E. unfold bv_wrap in E.
  change (bv_modulus 8) with 256 in E. rewrite (Z.mod_small x 256) in E by lia. rewrite (Z.mod_small 0 256) in E by lia. lia.
Qed.

 
Lemma munch_swap35 : forall (a b : Z * Z) (m m' : word -> option byte), munch [a; b] m m' -> munch [b; a] m m'.
Proof. intros [a1 a2] [b1 b2] m m' H x Hx. apply H. cbn in *. tauto. Qed.

 
Lemma path_split35 : forall (bs : list Z), In 0 bs ->
  map (Z_to_bv 8) bs = map (Z_to_bv 8) (firstn (DeflateApi2.zstrlen bs) bs ++ [0])
                       ++ map (Z_to_bv 8) (skipn (S (DeflateApi2.zstrlen bs)) bs)
  /\ (length (firstn (DeflateApi2.zstrlen bs) bs) + 1 <= length bs)%nat.
Proof.
  intros bs H. pose proof (SU_A35_lib.zstrlen_split35 bs H) as E. split.
  - rewrite <- map_app, <- app_assoc. cbn [app]. rewrite <- E. reflexivity.
  - pose proof (f_equal (@length Z) E) as L. rewrite length_app in L. cbn [length] in L. lia.
Qed.

Section SU35.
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
   
  Variable GZCLOSE_STACK_SU : Z.
   
  Variable GZOPEN_STACK_SU : Z.
   
  #[local] Abbreviation KD := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_def raw_malloc raw_free).
  #[local] Abbreviation KI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_inf raw_malloc raw_free).
  #[local] Abbreviation KG := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_gz raw_malloc raw_free).

   
  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
  Hypothesis LR_HP_NONE : LR_HP_NONE_lawSU hp.
  Hypothesis LR_HP_SOME : LR_HP_SOME_lawSU hp.
   
  Hypothesis LR_ARENA : LR_ARENA_lawSU librep.
   
  Hypothesis LR_FRAME_S : LR_FRAME_S_lawSU librep.
   
  Hypothesis GZS_LE : 0 <= GZCLOSE_STACK_SU <= GzCloseS.GZCLOSE_STACK_S.
  Hypothesis GZO_LE : 0 <= GZOPEN_STACK_SU <= GzCloseS.GZCLOSE_STACK_S.
   
  Hypothesis Z35S : zstepS 35%N = GzOpenArmS.op_gz_open raw_malloc raw_free ps_so set_so_ps.
  Hypothesis BK35S : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 35%N.
  Hypothesis BKK35S : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 35%N.
   
  Hypothesis GZOPEN_SITE : gzopen_siteOSU.gzopen_siteOSU_stmt KD KI KG
                             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC librep hp
                             GZCLOSE_STACK_SU GZOPEN_STACK_SU.
   
  Hypothesis NOTE_D : note_siteGDSU.note_siteGDSU_stmt.
   
  Hypothesis NFDS : TrampSysStmtSU.tramp_sysm_nfdsSU_stmt.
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
    - destruct HC as (b & Hb & Hr). pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (_ & _ & _ & R4 & _). lia.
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
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'. unfold MS0, wz, U_DSL_U8.
    eapply evt_mono.
    { apply (dsl_u8_spec (ac_sp F + SU_V_OFF) c (to_bytes (d_prog d)) m FR fc x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9
               x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31);
        [exact V| (unfold u8ro; rewrite E1; exact PAY)| exact MEMI| exact UPRE]. }
    intros ms' (y11 & y12 & y13 & m' & -> & MU & WM & MI' & V' & U8R).
    rewrite (u8_val_model d c E3 E5 WP ltac:(lia)).
    pose proof (chd_fields d) as (FA & FH & FT & FB & FP & FC & FS & FN & FST & FO & FFE & FOO).
    assert (WBW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24)] (ac_lo F) (ac_sp F + SU_V_OFF + 648)).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow. repeat constructor; cbn; unfold ARM_STACK_SU, SU_DS_FRAME, SU_V_OFF in *; lia. }
    apply K.
    - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d (chd_m d) st m m' _ c (set_pc c (u8_pc c)));
        first [ exact AOK| exact MC| exact MU| exact WM| exact WBW| exact MI'| exact V'
              | (apply vm_rel_chd; exact REL) | (apply vm_wf_chd; exact WF)
              | reflexivity | assumption | lia | idtac ].
      eapply (stk_transport_disjoint psegsUS); [exact ST| exact MU| exact WM|].
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow_disjoint _ (ac_sp F + SU_V_OFF + 16) (ac_sp F + SU_V_OFF + 24));
        [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow; repeat constructor; cbn; lia| unfold SU_V_OFF; lia].
    - exact MU.
    - exact WM.
    - eapply presSU_V_of_munch; [exact HP| unfold ARM_STACK_SU, SU_DS_FRAME in *; lia| exact MU| exact WM|].
      apply Forall_cons; [| apply Forall_nil]. cbn. intros q Hq. unfold winVSU, SU_V_OFF in *. lia.
    - exact B0R.
    - apply mf_chd. lia.
  Qed.


   
  Definition k35 : option (list Z) -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z :=
    ltac:(let t := eval cbv beta delta [GzOpenArmS.op_gz_open] in
            (GzOpenArmS.op_gz_open (St:=PState) (ptr:=bptr) raw_malloc raw_free ps_so set_so_ps) in
          lazymatch t with
          | bindD _ ?K => exact K
          end).

  Lemma implMD_ret_bind35 : forall {A B} (a : A) (k : A -> MD PState bptr DslZlibS.zt DslZlibS.zobj B) (d : DS) st Q ms,
    implM psegsUS (k a d) st Q ms -> implM psegsUS (bindD (ret a) k d) st Q ms.
  Proof using.
    intros A B a k d st Q ms H.
    eapply implMD_bind with (Q1 := fun p s' ms' => p = (a, d) /\ s' = st /\ ms' = ms).
    - apply implMD_ret. apply evt_done. auto.
    - intros a' d' s' ms' (E & -> & ->). inversion E; subst. exact H.
  Qed.

   
  Lemma minvc_ungrant35 : forall F (d : DS) st m c,
    MemInvSUc (LibRepGrant_r2.librepG librep) hp F d st m c -> MemInvSUc librep hp F d st m c.
  Proof using LR_ARENA.
    intros F d st m c H. apply MemInvSUc_NL in H. destruct H as (LA & LBL & NL & LG).
    apply MemInvSUc_NL. exists LA, LBL. split; [exact NL|].
    destruct LG as (p & A & n & LA0 & b & -> & E1 & E2 & E3 & E4 & LB).
    exact (LR_ARENA _ _ _ _ _ _ _ _ _ E1 E2 E3 E4 LB).
  Qed.

  

  Lemma presSU_tsys35 : forall F (W : Z -> Prop) (m m' : mem) (sp : Z),
    (forall b a, In b (ac_lb F) -> blk_addr b <= a < blk_addr b + blk_size b -> a < AddrUS.img_lo \/ AddrUS.img_hi <= a) ->
    TrampSysStmt.SYS_END AddrUS.d_fabsent <= ac_sp F - SU_DS_FRAME ->
    munch [(sp - 0, sp); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minvT.TSYS_IV] m m' -> wmono psegsUS m m' -> presSU F W m m'.
  Proof using.
    intros F W m m' sp KB SE MU WM a Ha HC. split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    cbn [outside]. split; [lia|]. split; [| exact I].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minvT.TSYS_IV, TrampSysStmt.PLAN_TAB. unfold TrampSysStmt.SYS_END in *. intros R.
    unfold pclientSU in HC. destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - lia.
    - destruct HC as (b & Hb & Hr). destruct (KB b a Hb Hr); lia.
    - apply NU. left. unfold PLIB_W_LO, PLIB_W_HI. lia.
  Qed.

  

  Lemma presSU_of_munch35 : forall F (Wp : Z -> Prop) (Wl : list (Z * Z)) (m m' : mem),
    (forall b a, In b (ac_lb F) -> blk_addr b <= a < blk_addr b + blk_size b -> a < ac_lo F) ->
    GLOBALS_TOP <= ac_lo F -> ac_lo F <= ac_sp F - SU_DS_FRAME ->
    munch Wl m m' -> wmono psegsUS m m' ->
    Forall (fun iv : Z * Z => forall a, fst iv <= a < snd iv ->
              (Wp a /\ ac_sp F - SU_DS_FRAME <= a) \/ (ac_lo F <= a < ac_sp F - SU_DS_FRAME)) Wl ->
    presSU F Wp m m'.
  Proof using.
    intros F Wp Wl m m' KB GT LS MU WM FW a Ha HC. split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    assert (OUT : forall x, (~ Wp x /\ ac_sp F - SU_DS_FRAME <= x) \/ x < ac_lo F -> outside Wl x).
    { intros x Hx. clear MU. induction Wl as [|[l h] Wr IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
      split; [| apply IH; exact F2]. intros R. destruct (F1 x R) as [[F1a F1b]|F1c].
      - destruct Hx as [[Hx1 Hx2]|Hx]; [apply Hx1; exact F1a| lia].
      - destruct Hx as [[Hx1 Hx2]|Hx]; lia. }
    apply OUT. unfold pclientSU in HC.
    destruct HC as [[H1 H2]|[HC|[HC NU]]]; [left; split; [exact H2| exact H1]| right| right].
    - destruct HC as (b & Hb & Hr). exact (KB b a Hb Hr).
    - unfold PRELRO_LO in HC. lia.
  Qed.


  

  Lemma tail35 : forall (F : actxSU) (d0 : DS) (m0 : mem) (sv : list word) (bs : list Z) (p : bptr) (A : Z)
      (ar : list (bptr * Z)) (d : DS) (st : PState) (m : mem) (c : vmc)
      (x1 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    suactx_ok F -> MemInvSUc librep hp F d st m c -> dinv d -> mf 0 d0 d -> arm_room d0 ->
    presSU F (winArmSU F) m0 m -> ExitKitUS.exit_kitSU m0 ->
    length sv = 13%nat -> rw_cells psegsUS m (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv) ->
    frm0 fc ->
    d_arena d = (p, 16 + zlength bs) :: ar -> mv_arena c = A -> rblock_range A (16 + zlength bs) ->
    rw_cells psegsUS m (A + 16) [CB (length bs) (map (Z_to_bv 8) bs)] ->
    1 <= zlength bs <= 256 -> Forall (fun v => 0 <= v < 256) bs -> In 0 bs ->
    implM psegsUS (k35 (Some bs) d) st
      (arm_postSU librep hp F 35%N d0 m0 sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP))
      (MS (mkR x1 (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7
               (Z_to_bv 64 (ac_sp F + SU_V_OFF)) x9 (Z_to_bv 64 (A + 16)) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 S35_RET_CSTR) fc None m (seg_rom psegsUS)).
  Proof using GZOPEN_SITE GZO_LE GZS_LE LR_FRAME LR_FRAME_S LR_HP_NONE LR_HP_SOME LR_VM NFDS NOTE_D.
    intros F d0 m0 sv bs p A ar d st m c x1 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
           x27 x28 x29 x30 x31 FR fc AOK MC DI MF0 ROOM PR0 XK0 LSV SV FRM ARN MVA RBR CBS BSL BSB BS0.
    unfold k35. cbv beta iota zeta.
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CBK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX & G23).
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & _).
    pose proof (vw_prog _ WF) as WP. pose proof (vw_cur _ WF) as CUR.
    pose proof ATOP_lo as AL. pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl INB))) as (BR1 & _ & _ & BR4 & _).
    assert (PRG : ac_pay F + zlength (d_prog d) <= ac_lo F) by (clear - IB3 BR4 ALO; lia).
    pose proof RBR as (RB1 & RB2 & RB3 & RB4 & RB5).
    destruct (path_split35 bs BS0) as [BSP PLEN].
    pose proof (SU_A35_lib.zstrlen_bytes35 bs BSB) as PBY.
    set (path := firstn (DeflateApi2.zstrlen bs) bs) in *.
    assert (IMGH : AddrUS.img_hi <= ac_lo F) by (clear - ALO AR; lia).
    assert (HEAPLO : A + 16 + zlength bs <= ac_lo F) by (clear - RB4 ALO; lia).
     
    apply implM_gz_modeD35; [exact WP| lia|].
    destruct (build_mode_siteSU.build_mode_funU (d_fe d) (to_bytes (d_prog d)) (d_pc d)) as [[s rw] pc'] eqn:EB.
    cbn [fst snd]. cbv beta iota.
     
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
    eapply (ss35_c _ (ac_sp F - SU_DS_FRAME) (A + 16) m); [clear - RB1 RB4 AR BSL; lia| intros RZ; exfalso; clear - RB1 RZ; lia|].
    intros _.
    destruct (stk_cb35 m (ac_lo F) (ac_sp F - SU_DS_FRAME + 128) (ac_sp F) 8 ST
                ltac:(unfold ARM_STACK_SU, SU_DS_FRAME in *; lia) ltac:(unfold SU_DS_FRAME; cbn; lia)) as (mb & Lmb & CMB).
    destruct (stk_cb35 m (ac_lo F) (ac_sp F - SU_DS_FRAME + 80) (ac_sp F) 4 ST
                ltac:(unfold ARM_STACK_SU, SU_DS_FRAME in *; lia) ltac:(unfold SU_DS_FRAME; cbn; lia)) as (rb & Lrb & CRB).
    pose proof (SU_A17_proof.rw_cells_cb4_c4_SU17 m (ac_sp F - SU_DS_FRAME + 80) [] rb [] CRB) as CRW. cbn [app] in CRW.
    destruct (u8_pre_ofA_r2_proof.u8_pre_ofA_r2_proof hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3)
      as (WFC & UPRE & PAY0 & PAYT).
    destruct (stk_split psegsUS m (ac_lo F) (ac_sp F - SU_DS_FRAME) (ac_sp F) ST
                ltac:(unfold ARM_STACK_SU, SU_DS_FRAME in *; lia)) as [STL STH].
    eapply evt_mono.
    { eapply (build_mode_siteSU_proof.U_build_mode_SU_proof (ac_sp F - SU_DS_FRAME) (ac_sp F + SU_V_OFF)
                (ac_sp F - SU_DS_FRAME + 128) (ac_sp F - SU_DS_FRAME + 80) (ac_lo F) c (to_bytes (d_prog d)) m _ _ mb
                (Z_to_bv 64 (zjunk rb)));
        first [ exact V | (unfold u8ro; rewrite E1; exact PAY) | exact MEMI | exact UPRE | exact Lmb | exact CMB | exact CRW
              | exact STL
              | (rewrite ?E1, ?E2; unfold zlength in *; unfold ARM_STACK_SU, SU_DS_FRAME, SU_V_OFF, VSIZE in *;
                 unfold SU_TR_FRAME in *; clear - A16 ALO ARS ATR AB47 AL AR PRG; Z.div_mod_to_equations; lia)
              | (match goal with |- ?G => idtac "BM35_LEFT" G end; fail 1) ]. }
    intros ms' PO. cbv beta.
    destruct PO as (y1 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & m2 & PO).
    rewrite E5, E3, EB in PO.
    destruct PO as (-> & MU2 & WM2 & MI2 & ST2 & V2 & U82 & BM2 & RW2).
    rewrite (ret_pc_even S35_RET_BM) by (unfold S35_RET_BM; cbn; lia).
    pose proof (bm_fun35 (d_fe d) (to_bytes (d_prog d)) (d_pc d) ltac:(lia)) as BMF. rewrite EB in BMF.
    cbn [fst snd] in BMF. destruct BMF as (PCB & SLEN & SBYT).
    assert (STK2 : stk psegsUS m2 (ac_lo F) (ac_sp F))
      by (eapply stk_wmono35; [exact ST| exact WM2| exact IMGH| unfold SU_TR_FRAME in *; clear - ATR AB47; lia]).
    assert (MC2 : MemInvSUc librep hp F (sd_pc d pc') st m2 (set_pc c pc')).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d (sd_pc d pc') st m m2 _ c (set_pc c pc'));
        first [ exact AOK | exact MC | exact MU2 | exact WM2 | exact MI2 | exact V2 | exact STK2 | reflexivity
              | apply Z.le_refl
              | (apply vm_rel_sd_pc; exact REL) | (apply vm_wf_sd_pc; [exact WF| lia])
              | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow; repeat constructor; cbn; unfold ARM_STACK_SU, SU_DS_FRAME, SU_V_OFF in *;
                 clear - ARS; lia)
              | lia
              | (match goal with |- ?G => idtac "MC2_LEFT" G end; fail 1) ]. }
     
    assert (PC2 : rw_cells psegsUS m2 (A + 16) [CB (length path + 1) (map (Z_to_bv 8) (path ++ [0]))]).
    { assert (X : rw_cells psegsUS m2 (A + 16) [CB (length bs) (map (Z_to_bv 8) bs)]).
      { eapply (rw_cells_transport psegsUS); [exact CBS| exact MU2| exact WM2|].
        cbn [cells_size csize disjoint_from]. unfold zlength in *.
        unfold ARM_STACK_SU, SU_DS_FRAME, SU_V_OFF in *. clear - HEAPLO ARS BSL. lia. }
      rewrite BSP in X.
      replace (length bs) with (length (map (Z_to_bv 8) (path ++ [0]) ++ map (Z_to_bv 8) (skipn (S (DeflateApi2.zstrlen bs)) bs)))
        in X by (rewrite <- BSP, length_map; reflexivity).
      pose proof (cb_prefix35 m2 (A + 16) _ _ X) as Y. rewrite length_map, length_app in Y. cbn [length] in Y. exact Y. }
     
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'. apply ss35_bm. apply evt_done.
    pose proof ROOM as (RPC & RT & RO).
    pose proof (vw_alloc_n _ WF) as ALN.
    destruct (locals_carve35 m2 (ac_lo F) (ac_sp F - SU_DS_FRAME) (ac_sp F) STK2
                ltac:(unfold ARM_STACK_SU, SU_DS_FRAME in *; lia) ltac:(unfold SU_DS_FRAME; lia)) as (lc2 & LC2).
    assert (SV2 : rw_cells psegsUS m2 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv)).
    { pose proof (cells_size_map_C8L sv) as CSV. rewrite LSV in CSV.
      eapply (rw_cells_transport psegsUS); [exact SV| exact MU2| exact WM2|].
      rewrite CSV. cbn [disjoint_from]. unfold SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF. clear; lia. }
    assert (FR2 : rw_cells psegsUS m2 (ac_sp F - SU_DS_FRAME) ([CB 248 lc2] ++ map C8 sv)).
    { apply (proj2 (Startup_kit.rw_cells_app psegsUS m2 _ _ _)). split; [exact LC2|].
      match goal with |- rw_cells _ _ ?A _ =>
        replace A with (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) by (cbn [cells_size csize]; unfold SU_DS_SAVES_OFF; clear; lia) end.
      exact SV2. }
    assert (MD2 : rw_cells psegsUS m2 (ac_sp F - SU_DS_FRAME + 128) [CB (length s + 1) (map (Z_to_bv 8) (s ++ [0]))]).
    { assert (LTB : length (to_bytes (s ++ [0])) = (length s + 1)%nat)
        by (unfold to_bytes; rewrite length_map, length_app; reflexivity).
      pose proof (rw_cb_of_bytes35 m2 (ac_lo F) (ac_sp F) _ _ BM2 STK2
                    ltac:(unfold ARM_STACK_SU, SU_DS_FRAME in *; lia)
                    ltac:(rewrite LTB; unfold SU_DS_FRAME; lia)) as X.
      rewrite LTB in X. exact X. }
    assert (DI2 : dinv (sd_pc d pc')) by (apply dinv_sd_pc35; [exact DI| lia]).
     
    assert (LOC2 : GzLocaleP.LOCALE_OK psegsUS m2 (Z_to_bv 64 RATP)).
    { assert (KB0 : forall b a, In b (ac_lb F) -> blk_addr b <= a < blk_addr b + blk_size b -> a < ac_lo F).
      { intros b a Hb Hr. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb)))
          as (_ & _ & _ & R4 & _). clear - R4 Hr ALO. lia. }
      assert (GT0 : GLOBALS_TOP <= ac_lo F) by (clear - ALO AL AR; unfold GLOBALS_TOP; lia).
      assert (PRb0 : presSU F (winArmSU F) m m2).
      { eapply presSU_of_munch35; [exact KB0| exact GT0| unfold ARM_STACK_SU in *; clear - ARS; lia| exact MU2| exact WM2|].
        repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd]; intros q Hq;
          unfold winArmSU, winVSU, winDSU, SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF, ARM_STACK_SU in *; clear - Hq ARS; lia. }
      apply (LocalePresSU.LOCALE_OK_presSU F (winArmSU F) m0 m2); [| exact (proj2 (proj2 XK0))].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PR0| exact PRb0]. }
    eapply implMD_bind.
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudLift.implM_tall_and.
      - eapply (GZOPEN_SITE F (sd_pc d pc') st m2 (set_pc c pc') path (A + 16) s (ac_sp F - SU_DS_FRAME + 128)
                  (ac_sp F - SU_DS_FRAME) ([CB 248 lc2] ++ map C8 sv));
          first [ exact AOK | exact MC2 | exact DI2 | exact FR2 | exact PC2 | exact PBY | exact MD2 | exact SBYT | exact FRM
                | exact LOC2
                | (exists p, (16 + zlength bs), ar; split; [cbn [d_arena sd_pc]; exact ARN|];
                   split; [change (mv_arena (set_pc c pc')) with (mv_arena c); rewrite MVA; reflexivity|];
                   unfold zlength in *; clear - PLEN BSL; lia)
                | (unfold S35_RET_GZO; cbn; clear; lia)
                | reflexivity
                | (pose proof (cells_size_map_C8L sv) as CSV; rewrite LSV in CSV; cbn [cells_size app csize];
                   unfold SU_DS_FRAME in *; clear - CSV; lia)
                | (unfold SU_DS_FRAME; clear - A16; Z.div_mod_to_equations; lia)
                | (unfold GzCloseS.GZCLOSE_STACK_S, ARM_STACK_SU, SU_DS_FRAME in *; clear - ARS GZO_LE; lia)
                | (cbn [d_alloc_n sd_pc]; clear - ALN; lia)
                | (destruct MF0; cbn [d_alloc_n sd_pc]; unfold GzOpenS.GZOPEN_TICKS, ARM_TICKS_MAX in *;
                   clear - RT mf_alloc_n; lia)
                | (unfold SU_DS_FRAME; clear; lia)
                | (unfold SU_DS_FRAME; clear - SLEN; lia)
                | (match goal with |- ?G => idtac "GZO_LEFT" G end; fail 1) ].
      - apply SU_A35_lib.zlift_gzopen_slot35. }
    cbv beta. intros r d3 st3 ms3 [PO3 SL3].
    pose proof (bm_rw35 (d_fe d) (to_bytes (d_prog d)) (d_pc d)) as RWE. rewrite EB in RWE. cbn [fst snd] in RWE.
    unfold gzopen_siteOSU.gzopen_postSU in PO3. cbv beta iota in PO3.
    destruct PO3 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR3 & fc3 & m3 & p'
                     & -> & FC3 & ZX3 & TK3 & ND3 & IDS3 & PR3 & FRM3 & PC3 & RES3).
    cbn [fst] in SL3.
     
    assert (RX : exists R : mem -> DS -> list Z -> list block -> list block -> Prop,
                   LR_FRAME_lawSU R /\ LR_VM_lawSU R /\ LR_FRAME_S_lawSU R
                   /\ MemInvSUc R hp F d3 st3 m3 (set_pc c pc') /\ 0 <= p' < 2^64
                   /\ (r = None -> R = librep /\ p' = 0)
                   /\ (forall g, r = Some g -> 0 < p' < 2^64 /\ p' mod 8 = 0 /\ GzBoundS.gz_lowU g /\ GzBoundS.gz_sum g = 0
                         /\ hput_siteSU.pend_lawsSU KD KI KG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC
                              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC librep hp GZCLOSE_STACK_SU R K_GZ (ZO_gz g) p'
                              (if rw =? 0 then DslZlibS.GZ_R else rw))).
    { destruct r as [g|].
      - destruct RES3 as (P1 & P2 & LW & SM & P & PL & PFS & MP).
        pose proof (PL _ (SL3 g eq_refl)) as PLS. rewrite <- RWE in PLS.
        pose proof PLS as [PV PF PVM PK PCL PKL PFL].
        exists P. split; [exact PF|]. split; [exact PVM|]. split; [exact PFS|]. split; [exact MP|]. split; [lia|].
        split; [intros E; discriminate E|].
        intros g' E. injection E as <-. split; [exact P1|]. split; [exact P2|]. split; [exact LW|]. split; [exact SM| exact PLS].
      - destruct RES3 as (-> & MN). exists librep.
        split; [exact LR_FRAME|]. split; [exact LR_VM|]. split; [exact LR_FRAME_S|]. split; [exact MN|]. split; [lia|].
        split; [intros _; split; reflexivity| intros g' E; discriminate E]. }
    destruct RX as (R & LRF & LRV & LRFS & MC3 & PR' & RN & RS).
    assert (OKE : Z.b2z (0 <? p') = (match r with Some _ => 1 | None => 0 end)).
    { destruct r as [g|].
      - destruct (RS g eq_refl) as ((P1 & _) & _). rewrite (proj2 (Z.ltb_lt 0 p') P1). reflexivity.
      - destruct (RN eq_refl) as [_ ->]. reflexivity. }
    pose proof MC3 as (LA3 & LBL3 & V3 & REL3 & WF3 & CH3 & SCR3 & HP3 & CBK3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23
                       & IB33 & ERR3 & UP3 & UR3 & SYS3 & SB3 & MEMI3 & ST3 & AUX3 & G233).
     
    assert (ARN3 : d_arena d3 = (p, 16 + zlength bs) :: ar).
    { pose proof ZX3 as Z3. unfold GzArmCallSU.zlift_exitU in Z3. rewrite Z3. exact ARN. }
    rewrite ARN3 in CH3.
    destruct LA3 as [|[[b3 A3] n3] LA3']; [cbn in CH3; contradiction|].
    cbn [arena_chain] in CH3. destruct CH3 as (Eb3 & En3 & EA3 & _). subst b3 n3.
    assert (EA : A3 = A) by (rewrite <- EA3; change (mv_arena (set_pc c pc')) with (mv_arena c); exact MVA).
    rewrite EA in HP3.
    destruct (RHeapTailU.RHEAP_rd_upto8 st3 _ m3 (p, A, 16 + zlength bs) (A + 16 + Z.of_nat (length path) + 1) HP3
                ltac:(apply in_or_app; right; apply in_or_app; left; left; reflexivity)
                ltac:(cbn; unfold zlength in *; clear - PLEN; lia)) as (slk & BSL3 & LSL3 & _).
    cbn in LSL3.
    rewrite (ret_pc_even S35_RET_GZO) by (unfold S35_RET_GZO; cbn; lia).
     
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'. apply ss35_go.
    pose proof strlen_spec_r2_proof.strlen_spec_r2 as SLN. unfold strlen_spec_r2.strlen_spec_r2_stmt in SLN.
    assert (UA : bv_unsigned (Z_to_bv 64 (A + 16)) = A + 16).
    { rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64). apply Z.mod_small. clear - RB1 RB4 AR BSL. lia. }
    eapply evt_mono.
    { eapply SLN with (str := map (Z_to_bv 8) path) (slack := slk).
      - rewrite UA. replace (map (Z_to_bv 8) path ++ Z_to_bv 8 0 :: slk) with (map (Z_to_bv 8) (path ++ [0]) ++ slk)
          by (rewrite map_app, <- app_assoc; reflexivity).
        apply (proj2 (bytes_at_app psegsUS m3 (A + 16) _ _)). split.
        + destruct PC3 as [[_ X] _]. cbn [cells_bytes cbytes] in X. rewrite app_nil_r in X. exact X.
        + rewrite length_map, length_app. cbn [length].
          replace (A + 16 + Z.of_nat (length path + 1)) with (A + 16 + Z.of_nat (length path) + 1) by lia. exact BSL3.
      - exact (str_ne35 path PBY).
      - rewrite UA, length_map. unfold zlength in *. clear - LSL3 PLEN RB2. Z.div_mod_to_equations. lia.
      - exact MEMI3. }
    intros ms4 PO4. destruct PO4 as (u0 & u1 & u2 & ua1 & ua2 & ua3 & ua4 & ua5 & ua6 & ua7 & u3 & u4 & u5 & u6 & m4
                                     & -> & MU4 & WM4 & MI4 & BY4).
    rewrite (ret_pc_even S35_RET_SL) by (unfold S35_RET_SL; cbn; lia).
    assert (STK4 : stk psegsUS m4 (ac_lo F) (ac_sp F))
      by (eapply stk_wmono35; [exact ST3| exact WM4| exact IMGH| unfold SU_TR_FRAME in *; clear - ATR AB47; lia]).
    assert (V4 : VAT psegsUS m4 (ac_sp F + SU_V_OFF) (set_pc c pc')).
    { unfold VAT in *. eapply (rw_cells_transport psegsUS); [exact V3| exact MU4| exact WM4| cbn; exact I]. }
    assert (MC4 : MemInvSUc R hp F d3 st3 m4 (set_pc c pc')).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.minvc_step R hp LRF LRV F d3 d3 st3 m3 m4 [] (set_pc c pc') (set_pc c pc'));
        first [ exact AOK | exact MC3 | exact MU4 | exact WM4 | exact MI4 | exact STK4 | exact V4 | exact REL3 | exact WF3
              | reflexivity | apply Z.le_refl | constructor | lia
              | (match goal with |- ?G => idtac "MC4_LEFT" G end; fail 1) ]. }
     
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'. eapply (ss35_sl _ (ac_sp F - SU_DS_FRAME) p'); [exact PR'|].
    pose proof NFDS as NF.
    unfold TrampSysStmtSU.tramp_sysm_nfdsSU_stmt, TrampSysStmt.tramp_sysm_nfds_stmt, TrampSysStmt.sysm_getter_stmt in NF.
    assert (USP : bv_unsigned (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) = ac_sp F - SU_DS_FRAME).
    { rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64). apply Z.mod_small.
      unfold SU_DS_FRAME, SU_TR_FRAME, ARM_STACK_SU in *. clear - ALO ARS ATR AB47 AL AR. lia. }
    eapply evt_mono.
    { eapply NF with (m := m4) (s := DslZlibS.zt_sys (d_t d3)) (lo := ac_lo F).
      unfold TrampSysStmt.sys_pre. rewrite USP.
      split; [| split; [| split; [| split; [| split]]]].
      - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.sys_cells_frame m3 m4 [] _ 0); [exact SYS3| exact MU4| exact WM4| apply Forall_nil| apply Z.le_refl].
      - destruct (stk_split psegsUS m4 (ac_lo F) (ac_sp F - SU_DS_FRAME) (ac_sp F) STK4
                    ltac:(unfold ARM_STACK_SU, SU_DS_FRAME in *; lia)) as [S4 _]. exact S4.
      - unfold ARM_STACK_SU, SU_DS_FRAME in *. lia.
      - exact MI4.
      - left. unfold TrampSysStmt.SYS_END. unfold ARM_STACK_SU, SU_DS_FRAME in *.
        clear - IMGH ARS. lia.
      - unfold RATP. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64).
        rewrite Z.mod_small by lia. lia. }
    intros ms5 PO5. unfold TrampSysStmt.sys_post in PO5.
    destruct PO5 as (w0 & w1 & w2 & wa1 & wa2 & wa3 & wa4 & wa5 & wa6 & wa7 & w3 & w4 & w5 & w6 & m5
                     & -> & MU5 & WM5 & MI5 & ST5 & SYS5).
    rewrite USP in MU5. cbn [app] in MU5.
    rewrite (ret_pc_even S35_RET_NFDS) by (unfold S35_RET_NFDS; cbn; lia).
    assert (DTS : forall A0 n0, A0 + n0 <= ac_lo F -> 0 <= n0 ->
                  disjoint_from [(ac_sp F - SU_DS_FRAME - 0, ac_sp F - SU_DS_FRAME); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minvT.TSYS_IV] A0 n0 \/ True).
    { intros; right; exact I. }
    clear DTS.
    assert (STK5 : stk psegsUS m5 (ac_lo F) (ac_sp F))
      by (eapply stk_wmono35; [exact STK4| exact WM5| exact IMGH| unfold SU_TR_FRAME in *; clear - ATR AB47; lia]).
    assert (TSYSB : TrampSysStmt.SYS_END AddrUS.d_fabsent <= ac_lo F).
    { unfold TrampSysStmt.SYS_END. clear - IMGH. lia. }
    assert (V5 : VAT psegsUS m5 (ac_sp F + SU_V_OFF) (set_pc c pc')).
    { unfold VAT in *. eapply (rw_cells_transport psegsUS); [exact V4| exact MU5| exact WM5|].
      rewrite vcells_size. cbn [disjoint_from]. unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *. clear - TSYSB ARS. lia. }
    assert (MC5 : MemInvSUc R hp F d3 st3 m5 (set_pc c pc')).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minvT.minvc_step_tsys R hp LRFS LRV F d3 d3 st3 m4 m5
                [(ac_sp F - SU_DS_FRAME - 0, ac_sp F - SU_DS_FRAME)] (set_pc c pc') (set_pc c pc'));
        first [ exact AOK | exact MC4 | exact WM5 | exact MI5 | exact STK5 | exact SYS5 | exact V5 | exact REL3 | exact WF3
              | reflexivity
              | apply Z.le_refl
              | (apply munch_swap35; exact MU5)
              | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow; repeat constructor; cbn; unfold ARM_STACK_SU, SU_DS_FRAME, SU_V_OFF in *;
                 clear - ARS; lia)
              | lia
              | (match goal with |- ?G => idtac "MC5_LEFT" G end; fail 1) ]. }
     
    assert (FRM5 : rw_cells psegsUS m5 (ac_sp F - SU_DS_FRAME) ([CB 248 lc2] ++ map C8 sv)).
    { eapply (rw_cells_transport psegsUS); [| exact MU5| exact WM5|].
      - eapply (rw_cells_transport psegsUS); [exact FRM3| exact MU4| exact WM4| cbn; exact I].
      - pose proof (cells_size_map_C8L sv) as CSV. rewrite LSV in CSV. cbn [cells_size app csize].
        cbn [disjoint_from]. unfold SU_DS_FRAME in *. clear - CSV TSYSB ARS. unfold ARM_STACK_SU in *. lia. }
     
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'. apply ss35_nf. apply evt_done.
    unfold tget. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    pose proof (proj1 (Startup_kit.rw_cells_app psegsUS _ _ [_] _) FRM5) as [LC5 _].
    assert (MD5 : rw_cells psegsUS m5 (ac_sp F - SU_DS_FRAME + 128) [CB (length s + 1) (map (Z_to_bv 8) (s ++ [0]))]).
    { eapply (rw_cells_sub_keep35 m2 m5 (ac_sp F - SU_DS_FRAME) 248 lc2); [exact LC2| exact LC5| exact MD2| clear; lia|].
      cbn [cells_size csize]. clear - SLEN; lia. }
    assert (BM5 : bytes_at psegsUS m5 (ac_sp F - SU_DS_FRAME + 128) (to_bytes (s ++ [0]))).
    { destruct MD5 as [[_ X] _]. cbn [cells_bytes cbytes] in X. rewrite app_nil_r in X. exact X. }
    assert (SLK5 : GzLocaleP.STRSLACK_OK psegsUS m5 (ac_sp F - SU_DS_FRAME + 128)
                     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.F_fmt_fp_lib.zb s)).
    { apply (strslack35 m5 (ac_sp F - SU_DS_FRAME) lc2 s LC5 BM5 SLEN).
      unfold SU_DS_FRAME; clear - A16; Z.div_mod_to_equations; lia. }
    assert (MF3 : mf GzOpenS.GZOPEN_TICKS (sd_pc d pc') d3).
    { apply zlift_mf35; [exact ZX3| unfold GzOpenS.GZOPEN_TICKS; clear; lia| exact TK3|].
      cbn [d_pc d_fe sd_pc]. lia. }
    assert (ZO3 : d_out_bytes d3 = d_out_bytes d)
      by (pose proof ZX3 as Z3; unfold GzArmCallSU.zlift_exitU in Z3; rewrite Z3; reflexivity).
    assert (OB3 : d_out_bytes d3 + 239 < 2^63).
    { destruct MF0. unfold ARM_OUT_MAX, ARM_NOTES_MAX in RO. rewrite ZO3. clear - RO mf_out_bytes. lia. }
    set (ok := match r with Some _ => 1 | None => 0 end) in *.
    set (nfds := SysState.sysm_nfds (DslZlibS.zt_sys (d_t d3))) in *.
    assert (OKR : -2^31 <= ok < 2^31) by (unfold ok; destruct r; clear; lia).
    assert (NFR : -2^31 <= nfds < 2^31)
      by (pose proof (SU_A35_lib.nfds_range35 (DslZlibS.zt_sys (d_t d3))) as NR; unfold nfds; unfold SysState.NFD in NR;
          clear - NR; lia).
    assert (ARGS : note_siteGDSU.args_dynN_SU m5 F (ac_sp F - SU_DS_FRAME)
                     ([Z_to_bv 64 (ac_sp F - SU_DS_FRAME + 128); Z_to_bv 64 (Z.of_nat (length (map (Z_to_bv 8) path)));
                       Z_to_bv 64 (Z.b2z (0 <? p')); Z_to_bv 64 nfds; wa6; wa7] ++ [])
                     (SU_A35_note.go35_args s (Z.of_nat (length path)) ok nfds)).
    { cbn [app SU_A35_note.go35_args note_siteGDSU.args_dynN_SU note_siteGDSU.arg_dynN_SU].
      replace (bv_unsigned (Z_to_bv 64 (ac_sp F - SU_DS_FRAME + 128))) with (ac_sp F - SU_DS_FRAME + 128)
        by (rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2^64); symmetry; apply Z.mod_small;
            unfold SU_DS_FRAME, SU_TR_FRAME, ARM_STACK_SU in *; clear - ALO ARS ATR AB47 AL AR; lia).
      assert (PADB : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.snprintf_c_proof_r2.str_pad
                            (ac_sp F - SU_DS_FRAME + 128) s < 8)
        by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.snprintf_c_proof_r2.str_pad; apply Z.mod_pos_bound; clear; lia).
      split; [split|].
      - unfold SnprintfDynSU.str_dyn. split; [unfold SU_DS_FRAME, ARM_STACK_SU in *; clear - ALO ARS AL AR; lia|].
        split; [unfold zlength, SU_DS_FRAME, SU_TR_FRAME in *; clear - ATR AB47 SLEN PADB; lia|].
        split; [exact SBYT| exact SLK5].
      - intros x Hx. unfold SnprintfDynSU.str_dyn_fp in Hx. unfold note_siteGSU.noteW_GSU.
        repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd]; intros HX;
          unfold zlength, SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; clear - Hx HX ALO ARS AL AR SLEN PADB; lia.
      - rewrite length_map. split; [apply SU_A35_note.arg_lu35; unfold zlength in *; clear - PLEN BSL; lia|].
        split; [rewrite OKE; apply SU_A35_note.arg_i35; exact OKR|].
        split; [apply SU_A35_note.arg_i35; exact NFR| exact I]. }
    eapply implMD_bind.
    { eapply (NOTE_D R hp LRF LRV towrite_proof_r2_proof.towrite_proof_r2 F (ac_sp F - SU_DS_FRAME) d3 st3 m5 (set_pc c pc')
                SU_A35_note.ZF_gz_open35 (SU_A35_note.go35_line s (Z.of_nat (length path)) ok nfds)
                (SU_A35_note.go35_args s (Z.of_nat (length path)) ok nfds)
                S35_FMT [] ([CB 248 lc2] ++ map C8 sv));
        first [ exact AOK | exact MC5 | exact FRM5 | exact FC3
              | (pose proof (cells_size_map_C8L sv) as CSV; rewrite LSV in CSV; cbn [cells_size app csize];
                 unfold SU_DS_FRAME in *; clear - CSV; lia)
              | (unfold SU_DS_FRAME; clear - A16; Z.div_mod_to_equations; lia)
              | (unfold SU_DS_FRAME; clear; lia)
              | (unfold SU_VNOTE_DEPTH, ARM_STACK_SU, SU_DS_FRAME in *; clear - ARS; lia)
              | (cbn [u64s map app concat]; apply bytes_at_nil; unfold SU_DS_FRAME, SU_TR_FRAME, ARM_STACK_SU in *;
                 clear - ALO ARS ATR AB47 AL AR; lia)
              | exact SU_A35_note.go35_fmt_static
              | exact ARGS
              | (apply SU_A35_note.go35_renders_args;
                 [unfold zlength in *; clear - PLEN BSL; lia| exact OKR| exact NFR| unfold zlength; clear - SLEN; lia])
              | apply SU_A35_note.go35_fp_calls_args
              | (apply SU_A35_note.go35_line_len; unfold zlength; clear - SLEN; lia)
              | (apply SU_A35_note.go35_line_bytes; eapply Forall_impl; [| exact SBYT]; cbv beta; intros; lia)
              | (unfold zlength; cbn [length Z.of_nat]; unfold SU_V_OFF, SU_DS_FRAME; clear; lia)
              | exact OB3
              | (match goal with |- ?G => idtac "NOTE35_LEFT" G end; fail 1) ]. }
    cbv beta. intros [] d4 st4 ms4' PO6.
    destruct PO6 as (h0 & h1 & h2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & h3 & h4 & h5 & h6 & FR6 & fc6 & m6
                     & -> & FC6 & ED6 & MC6 & FRM6 & PR6 & MU6 & WM6).
    cbn [snd] in ED6, MC6. subst d4.
    pose proof (proj1 (Startup_kit.rw_cells_app psegsUS _ _ [_] _) FRM6) as [LC6 SV6].
    match type of SV6 with rw_cells _ _ ?A _ =>
      replace A with (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) in SV6 by (cbn [cells_size csize]; unfold SU_DS_SAVES_OFF; clear; lia) end.
    pose proof MC6 as (LA6 & LBL6 & V6 & REL6 & WF6 & CH6 & SCR6 & HP6 & CBK6 & LR6 & AEF6 & SO6 & PAY6 & CFG6 & IB16 & IB26
                       & IB36 & ERR6 & UP6 & UR6 & SYS6 & SB6 & MEMI6 & ST6 & AUX6 & G236).
     
    assert (RW6 : rw_cells psegsUS m6 (ac_sp F - SU_DS_FRAME + 80) [C4 (Z_to_bv 64 rw)]).
    { eapply (rw_cells_sub_keep35 m2 m6 (ac_sp F - SU_DS_FRAME) 248 lc2); [exact LC2| exact LC6| exact RW2| clear; lia|
                                                                           cbn [cells_size csize]; clear; lia]. }
    assert (RWR : 0 <= rw < 2^31) by (rewrite RWE; pose proof (gz_rw_range35 s); clear - H; lia).
    assert (KB : forall b a, In b (ac_lb F) -> blk_addr b <= a < blk_addr b + blk_size b -> a < ac_lo F).
    { intros b a Hb Hr. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb)))
        as (_ & _ & _ & R4 & _). clear - R4 Hr ALO. lia. }
    assert (GT : GLOBALS_TOP <= ac_lo F) by (clear - ALO AL AR; unfold GLOBALS_TOP; lia).
    assert (PRb : presSU F (winArmSU F) m m2).
    { eapply presSU_of_munch35; [exact KB| exact GT| unfold ARM_STACK_SU in *; clear - ARS; lia| exact MU2| exact WM2|].
      repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd]; intros q Hq;
        unfold winArmSU, winVSU, winDSU, SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF, ARM_STACK_SU in *; clear - Hq ARS; lia. }
    assert (PR45 : presSU F (winArmSU F) m3 m5).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans F (winArmSU F) m3 m4 m5).
      - eapply presSU_of_munch35; [exact KB| exact GT| unfold ARM_STACK_SU in *; clear - ARS; lia| exact MU4| exact WM4|].
        apply Forall_nil.
      - eapply (presSU_tsys35 F (winArmSU F) m4 m5 (ac_sp F - SU_DS_FRAME)); [| | exact MU5| exact WM5].
        + intros b a Hb Hr. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb)))
            as (_ & _ & _ & _ & R5). clear - R5 Hr. lia.
        + unfold ARM_STACK_SU, SU_DS_FRAME in *. clear - TSYSB ARS. lia. }
    assert (PR06 : presSU F (winArmSU F) m0 m6).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [| eapply presSU_monoG; [exact PR6| intros q X; left; exact X]].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [| exact PR45].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [| exact PR3].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PR0| exact PRb]. }
    assert (MF36 : mf 1 d3 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true (SU_A35_note.go35_line s (Z.of_nat (length path)) ok nfds) d3)).
    { apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d_mf; [pose proof (SU_A35_note.go35_line_len s (Z.of_nat (length path)) ok nfds
                                               ltac:(unfold zlength; clear - SLEN; lia));
                                  clear - H; lia|].
      destruct MF3. cbn [d_pc d_fe sd_pc] in *. clear - mf_pc mf_fe PCB. lia. }
    assert (MFb : mf (0 + 0) d0 (sd_pc d pc'))
      by (apply (mf_trans 0 0 d0 d (sd_pc d pc')); [exact MF0| apply mf_sd_pc; clear - PCB; lia| clear; lia| clear; lia]).
    assert (MFc : mf (0 + 0 + GzOpenS.GZOPEN_TICKS) d0 d3)
      by (apply (mf_trans (0 + 0) GzOpenS.GZOPEN_TICKS d0 (sd_pc d pc') d3);
          [exact MFb| exact MF3| clear; lia| unfold GzOpenS.GZOPEN_TICKS; clear; lia]).
    assert (AF6 : arm_frame d0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true (SU_A35_note.go35_line s (Z.of_nat (length path)) ok nfds) d3)).
    { apply (mf_arm_frame (0 + 0 + GzOpenS.GZOPEN_TICKS + 1)).
      - apply (mf_trans (0 + 0 + GzOpenS.GZOPEN_TICKS) 1 d0 d3); [exact MFc| exact MF36| | clear; lia].
        unfold GzOpenS.GZOPEN_TICKS; clear; lia.
      - unfold GzOpenS.GZOPEN_TICKS, ARM_OUT_MAX, ARM_NOTES_MAX; clear; lia. }
     
    rewrite (ret_pc_even S35_RET_NOTE) by (unfold S35_RET_NOTE; cbn; lia).
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
    eapply (ss35_n _ (ac_sp F - SU_DS_FRAME) p' rw m6); [exact PR'| exact RWR| exact MEMI6| exact RW6| |].
    -  
      intros PZ. destruct r as [g|]; [exfalso; destruct (RS g eq_refl) as ((P1 & _) & _); clear - P1 PZ; lia|].
      destruct (RN eq_refl) as [-> _].
      apply evt_done. cbv beta iota. apply implMD_ret. apply evt_done.
      unfold arm_postSU. do 31 eexists.
      split; [reflexivity|]. split; [exact FC6|]. split; [cbv [DSL_LIBERR]; clear; lia|].
      split; [eexists; exact MC6|]. split; [exact SV6|]. split; [exact LC6|]. split; [exact PR06| exact AF6].
    -  
      intros PNZ. destruct r as [g|]; [| exfalso; destruct (RN eq_refl) as [_ PZ]; clear - PZ PNZ; lia].
      destruct (RS g eq_refl) as (P1 & P2 & LW & SM & PLS).
      assert (NE : rw + Z.b2z (rw <? 1) = (if rw =? 0 then DslZlibS.GZ_R else rw)).
      { destruct (Z.eqb_spec rw 0) as [->|NZ]; [reflexivity|].
        rewrite (proj2 (Z.ltb_ge rw 1)) by (clear - RWR NZ; lia). cbn [Z.b2z]. clear; lia. }
      rewrite NE. set (n := if rw =? 0 then DslZlibS.GZ_R else rw) in *.
      assert (NR : 0 <= n < 2^64) by (unfold n, DslZlibS.GZ_R; destruct (rw =? 0); clear - RWR; lia).
      assert (DI3 : dinv d3).
      { eapply dinv_zlift35; [exact DI2| exact ZX3| exact IDS3|].
        destruct MF0. cbn [d_alloc_n sd_pc] in TK3. unfold GzOpenS.GZOPEN_TICKS, ARM_TICKS_MAX in *.
        clear - TK3 RT mf_alloc_n ALN. lia. }
      assert (DI6 : dinv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true (SU_A35_note.go35_line s (Z.of_nat (length path)) ok nfds) d3)).
      { apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d_dinv; [| exact OB3| exact DI3].
        pose proof (SU_A35_note.go35_line_len s (Z.of_nat (length path)) ok nfds ltac:(unfold zlength; clear - SLEN; lia)).
        clear - H; lia. }
      apply evt_done. cbv iota.
       
      assert (LOC6 : GzLocaleP.LOCALE_OK psegsUS m6 (Z_to_bv 64 RATP))
        by exact (LocalePresSU.LOCALE_OK_presSU F (winArmSU F) m0 m6 PR06 (proj2 (proj2 XK0))).
      assert (TK6 : d_alloc_n (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true
                                 (SU_A35_note.go35_line s (Z.of_nat (length path)) ok nfds) d3)
                    + GzCloseM.GZCLOSE_TICKS_S < 2^31).
      { assert (MF06 : mf (0 + 0 + GzOpenS.GZOPEN_TICKS + 1) d0
                          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true
                             (SU_A35_note.go35_line s (Z.of_nat (length path)) ok nfds) d3)).
        { apply (mf_trans (0 + 0 + GzOpenS.GZOPEN_TICKS) 1 d0 d3); [exact MFc| exact MF36| | clear; lia].
          unfold GzOpenS.GZOPEN_TICKS; clear; lia. }
        destruct MF06. unfold GzOpenS.GZOPEN_TICKS, GzCloseM.GZCLOSE_TICKS_S, ARM_TICKS_MAX in *.
        clear - RT mf_alloc_n. lia. }
       
      eapply implMD_bind.
      { eapply (hput_siteSU_proof.hput_siteSU_gen KD KI KG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC librep hp GZCLOSE_STACK_SU LR_FRAME LR_VM LR_HP_NONE LR_HP_SOME R F _ st4 m6 _ K_GZ
                  (ZO_gz g) p' n (ac_sp F - SU_DS_FRAME) ([CB 248 lc2] ++ map C8 sv));
          first [ exact PLS | exact AOK | exact MC6 | exact DI6 | exact FRM6 | exact FC6 | exact LOC6 | exact TK6
                | reflexivity | exact NR
                | (pose proof (cells_size_map_C8L sv) as CSV; rewrite LSV in CSV; cbn [cells_size app csize];
                   unfold SU_DS_FRAME in *; clear - CSV; lia)
                | (unfold SU_DS_FRAME; clear - A16; Z.div_mod_to_equations; lia)
                | (unfold SU_DS_FRAME; clear; lia)
                | (unfold hput_siteSU.HPUT_DEPTH_SU, kill_stmtSU.KILL_STACK_SU, GzCloseS.GZCLOSE_STACK_S, ARM_STACK_SU,
                          SU_DS_FRAME in *; clear - ARS GZS_LE; lia)
                | (intros g0 E; injection E as <-; unfold GzBoundS.gz_runU; split; [exact LW|];
                   rewrite SM; pose proof (vw_steps _ (di_wf _ DI6)) as VS; unfold GzBoundS.GZ_STEP; clear - VS; lia)
                | (unfold S35_RET_HPUT; cbn; clear; lia)
                | (intros bs0 [E|E]; discriminate E)
                | (match goal with |- ?G => idtac "HPUT35_LEFT" G end; fail 1) ]. }
      cbv beta. intros slot d5 st5 ms5' PO7.
      destruct PO7 as (ra5 & v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & FR7 & fc7 & m7 & dk & c7
                       & -> & FC7 & MC7 & FRM7 & PR7 & SLOT & KF & DIK & ED7 & DI7 & SL16 & PWS).
      pose proof (proj1 (Startup_kit.rw_cells_app psegsUS _ _ [_] _) FRM7) as [LC7 SV7].
      match type of SV7 with rw_cells _ _ ?A _ =>
        replace A with (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) in SV7 by (cbn [cells_size csize]; unfold SU_DS_SAVES_OFF; clear; lia) end.
      assert (PR07 : presSU F (winArmSU F) m0 m7).
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PR06| eapply presSU_monoG; [exact PR7| intros q X; left; exact X]]. }
      assert (MF67 : mf GZCLOSE_TICKS_S (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true (SU_A35_note.go35_line s (Z.of_nat (length path)) ok nfds) d3) d5).
      { rewrite ED7. eapply hput_mf35; [exact KF|]. pose proof (vw_cur _ (di_wf _ DI6)) as CU6. clear - CU6; lia. }
      assert (AF7 : arm_frame d0 d5).
      { apply (mf_arm_frame (0 + 0 + GzOpenS.GZOPEN_TICKS + 1 + GZCLOSE_TICKS_S)).
        - apply (mf_trans (0 + 0 + GzOpenS.GZOPEN_TICKS + 1) GZCLOSE_TICKS_S d0
                   (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true (SU_A35_note.go35_line s (Z.of_nat (length path)) ok nfds) d3) d5);
            [| exact MF67| unfold GzOpenS.GZOPEN_TICKS; clear; lia| unfold GZCLOSE_TICKS_S; clear; lia].
          apply (mf_trans (0 + 0 + GzOpenS.GZOPEN_TICKS) 1 d0 d3); [exact MFc| exact MF36| | clear; lia].
          unfold GzOpenS.GZOPEN_TICKS; clear; lia.
        - unfold GzOpenS.GZOPEN_TICKS, GZCLOSE_TICKS_S, ARM_OUT_MAX, ARM_NOTES_MAX; clear; lia. }
       
      rewrite (ret_pc_even S35_RET_HPUT) by (unfold S35_RET_HPUT; cbn; lia).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'. apply ss35_hp. apply evt_done.
      cbv beta. apply implMD_ret. apply evt_done.
      unfold arm_postSU. do 31 eexists.
      split; [reflexivity|]. split; [exact FC7|]. split; [cbv [DSL_OK]; clear; lia|].
      split; [eexists; exact MC7|]. split; [exact SV7|]. split; [exact LC7|]. split; [exact PR07| exact AF7].
  Qed.


   
  Lemma granted35 : forall (F : actxSU) (d : DS) (m m1 : mem) (sv : list word) (bs : list Z) (p : bptr) (A : Z)
      (dt : DS) (ct : vmc) (st1 : PState)
      (x1 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    suactx_ok F -> dinv dt -> mf 0 d dt -> arm_room d -> presSU F (winArmSU F) m m1 -> ExitKitUS.exit_kitSU m ->
    length sv = 13%nat -> rw_cells psegsUS m1 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv) -> frm0 fc ->
    rblock_range A (16 + zlength bs) -> d_live dt + (16 + zlength bs) <= 4194304 ->
    MemInvSUc (LibRepGrant_r2.librepG librep) hp F (dsl_zalloc_spec_r2.zgrant dt p (16 + zlength bs)) st1 m1
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.zalloc_siteA_r2.zgrow_c ct A (16 + zlength bs)) ->
    rw_cells psegsUS m1 (A + 16) [CB (length bs) (map (fun v => Z_to_bv 8 v) bs)] ->
    1 <= zlength bs <= 256 -> Forall (fun v => 0 <= v < 256) bs -> In 0 bs ->
    implM psegsUS (k35 (Some bs) (dsl_zalloc_spec_r2.zgrant dt p (16 + zlength bs))) st1
      (arm_postSU librep hp F 35%N d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP))
      (MS (mkR x1 (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7
               (Z_to_bv 64 (ac_sp F + SU_V_OFF)) x9 (Z_to_bv 64 (A + 16)) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 S35_RET_CSTR) fc None m1 (seg_rom psegsUS)).
  Proof using GZOPEN_SITE GZO_LE GZS_LE LR_ARENA LR_FRAME LR_FRAME_S LR_HP_NONE LR_HP_SOME LR_VM NFDS NOTE_D.
    intros F d m m1 sv bs p A dt ct st1 x1 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
           x27 x28 x29 x30 x31 FR fc AOK DIt MF1 ROOM PRA1 XKm LSV SV1 FRM RBR LIVE MCG CBS BSL BSB BS0.
    pose proof (minvc_ungrant35 F _ st1 m1 _ MCG) as MC1.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_zsite.zgrant_fields dt p (16 + zlength bs)) as (ZA & _).
    assert (DI1 : dinv (dsl_zalloc_spec_r2.zgrant dt p (16 + zlength bs)))
      by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_zsite.zgrant_dinv; [exact DIt| unfold zlength in *; lia| exact LIVE]).
    assert (MF1' : mf (0 + 0) d (dsl_zalloc_spec_r2.zgrant dt p (16 + zlength bs))).
    { apply (mf_trans 0 0 d dt _); [exact MF1| | clear; lia| clear; lia].
      apply zgrant_mf35. pose proof (vw_cur _ (di_wf _ DIt)). lia. }
    eapply (tail35 F d m sv bs p A (d_arena dt));
      first [ exact AOK | exact MC1 | exact DI1 | exact MF1' | exact ROOM | exact PRA1 | exact XKm | exact LSV | exact SV1
            | exact FRM
            | exact ZA | reflexivity | exact RBR | exact CBS | exact BSL | exact BSB | exact BS0
            | (match goal with |- ?G => idtac "TAIL_LEFT" G end; fail 1) ].
  Qed.

   
  Lemma refused35 : forall (F : actxSU) (d dt : DS) (m m1 : mem) (ct : vmc) (sv : list word) (loc' : list byte)
      (st1 : PState)
      (x1 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    mf 0 d dt -> presSU F (winArmSU F) m m1 -> MemInvSUc librep hp F dt st1 m1 ct ->
    rw_cells psegsUS m1 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv) ->
    rw_cells psegsUS m1 (ac_sp F - SU_DS_FRAME) [CB 248 loc'] -> frm0 fc ->
    implM psegsUS (k35 None dt) st1 (arm_postSU librep hp F 35%N d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP))
      (MS (mkR x1 (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7
               (Z_to_bv 64 (ac_sp F + SU_V_OFF)) x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 S35_RET_CSTR) fc None m1 (seg_rom psegsUS)).
  Proof using.
    intros F d dt m m1 ct sv loc' st1 x1 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
           x27 x28 x29 x30 x31 FR fc MF1 PRA1 MC1 SV1 LC1 FRM.
    unfold k35. cbv beta iota.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
    eapply (ss35_c _ (ac_sp F - SU_DS_FRAME) 0 m1); [clear; lia| intros _| intros N; exfalso; apply N; reflexivity].
    apply evt_done. apply implMD_ret. apply evt_done.
    unfold arm_postSU. do 31 eexists.
    split; [reflexivity|]. split; [exact FRM|]. split; [cbv [DSL_SKIP]; clear; lia|].
    split; [eexists; exact MC1|]. split; [exact SV1|]. split; [exact LC1|]. split; [exact PRA1|].
    apply (mf_arm_frame 0); [exact MF1| unfold ARM_OUT_MAX, ARM_NOTES_MAX; clear; lia].
  Qed.

  Theorem su35_core : arm_stmtSUx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 35%N.
  Proof using GZOPEN_SITE GZO_LE GZS_LE LR_ARENA LR_FRAME LR_FRAME_S LR_HP_NONE LR_HP_SOME LR_VM NFDS NOTE_D Z35S.
    unfold arm_stmtSUx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MC] DI ROOM NB0 LSV SV LOC -> -> FRM FSZ GR XK.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC).
    cbn [dtD_step zlib_targetSP zlib_targetS zlib_targetS_e]. unfold z_stepS.
    change ((35 =? 27)%N) with false. change ((28 <=? 35)%N) with true. cbv iota.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    first [ rewrite (proj2 (Z.ltb_ge _ _) (proj1 (FSZ ltac:(lia))))
          | rewrite (proj2 (Z.ltb_ge _ _) (FSZ ltac:(lia))) ].
    rewrite Z35S. unfold GzOpenArmS.op_gz_open.
    rewrite S35_ENTRY_arm.
     
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'. apply ss35_s0. apply evt_done.
    assert (FR0 : rw_cells psegsUS m (ac_sp F - SU_DS_FRAME) ([CB 248 loc] ++ map C8 sv)).
    { apply (proj2 (Startup_kit.rw_cells_app psegsUS m _ _ _)). split; [exact LOC|].
      match goal with |- rw_cells _ _ ?A _ =>
        replace A with (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) by (cbn [cells_size csize]; unfold SU_DS_SAVES_OFF; clear; lia) end.
      exact SV. }
     
    match goal with |- implM ?S _ ?ST ?Q ?MS =>
      change (implM S (bindD (DslPrimD.dsl_cstr raw_malloc DslZlib.Lz 255%N) k35 d) ST Q MS) end.
    eapply implMD_bind.
    { eapply (cstr_siteG_SU_proof.cstr_siteG_SU_gen librep hp LR_FRAME LR_VM LR_ARENA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_mallocE.rmalloc_spec_e
                towrite_proof_r2_proof.towrite_proof_r2 (zalloc_siteA_r2_proof.zalloc_siteA_r2_proof librep hp)
                F 255%N d st m c (ac_sp F - SU_DS_FRAME) ([CB 248 loc] ++ map C8 sv));
        first [ exact AOK | exact MC | exact DI | exact FR0 | exact FRM
              | (clear; lia)
              | (pose proof (cells_size_map_C8L sv) as CSV; rewrite LSV in CSV; cbn [cells_size app csize];
                 unfold SU_DS_FRAME in *; clear - CSV; lia)
              | (unfold SU_DS_FRAME; clear - A16; Z.div_mod_to_equations; lia)
              | (unfold SU_DS_FRAME; clear; lia)
              | (unfold cstr_siteG_SU.CSTR_DEPTH_SU, dsl_zalloc_spec_r2.ZALLOC_STACK, RMALLOC_STACK, ARM_STACK_SU,
                        SU_DS_FRAME in *; clear - ARS; lia)
              | (unfold S35_RET_CSTR; cbn; clear; lia)
              | (unfold S35_RET_CSTR; vm_compute; reflexivity)
              | (match goal with |- ?G => idtac "CSTR_LEFT" G end; fail 1) ]. }
    cbv beta. intros r d1 st1 ms1 PO1.
    unfold cstr_siteG_SU.cstrSU_post in PO1. cbv beta iota zeta in PO1.
    destruct PO1 as (z0 & z1 & z2 & za0 & za1 & za2 & za3 & za4 & za5 & za6 & za7 & z3 & z4 & z5 & z6 & m1
                     & -> & SO1 & FRM1 & PR1 & RP1 & DK1 & MF1 & DIt & RES1).
    rewrite (ret_pc_even S35_RET_CSTR) by (unfold S35_RET_CSTR; cbn; lia).
    pose proof (proj1 (Startup_kit.rw_cells_app psegsUS _ _ [_] _) FRM1) as [LC1 SV1].
    match type of SV1 with rw_cells _ _ ?A _ =>
      replace A with (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) in SV1 by (cbn [cells_size csize]; unfold SU_DS_SAVES_OFF; clear; lia) end.
    assert (PRA1 : presSU F (winArmSU F) m m1) by (eapply presSU_monoG; [exact PR1| intros q X; left; exact X]).
    destruct r as [bs|].
    - destruct RES1 as (p & A & -> & -> & RBR & LIVE & MCG & CBS & BSL & BSB & BS0).
      eapply (granted35 F d m m1 sv bs p A);
        first [ exact AOK | exact DIt | exact MF1 | exact ROOM | exact PRA1 | exact XK | exact LSV | exact SV1 | exact FRM
              | exact RBR
              | exact LIVE | exact MCG | exact CBS | exact BSL | exact BSB | exact BS0
              | (match goal with |- ?G => idtac "GRANTED_LEFT" G end; fail 1) ].
    - destruct RES1 as (-> & -> & MC1).
      eapply (refused35 F d _ m m1);
        first [ exact MF1 | exact PRA1 | exact MC1 | exact SV1 | exact LC1 | exact FRM
              | (match goal with |- ?G => idtac "REFUSED_LEFT" G end; fail 1) ].
  Qed.

  Theorem SU_A35_proof : SU_A35.SU_A35_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using BK35S BKK35S GZOPEN_SITE GZO_LE GZS_LE LR_ARENA LR_FRAME LR_FRAME_S LR_HP_NONE LR_HP_SOME LR_VM NFDS NOTE_D Z35S.
    unfold SU_A35.SU_A35_stmt. eapply arm_stmtSUxB_of0; [exact su35_core | exact BK35S | exact BKK35S].
  Qed.
End SU35.
