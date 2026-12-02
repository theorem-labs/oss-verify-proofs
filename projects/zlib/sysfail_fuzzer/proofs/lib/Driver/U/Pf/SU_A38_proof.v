(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib LocalePresSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzSetparamsRunPf GzCompRunPf GzSetparamsBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudLift BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP ExitKitUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP GzInHeapS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap GzSetparamsRun GzRunFacts GzWriteRun ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzSetparamsM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSExitP ZliftSRefileP SysCellsP GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Step Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RDriver_kit GzqStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzqLeafPfU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqLeaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzCfgArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzErrorS StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCloseS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzSetparamsSU GzCallConcU GzRepsC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzArmCallSU GzArmCallSUf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzRefileMachSU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A38_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A38_note.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.      
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require hget0_siteSU u8_pre_ofA_r2 u8_pre_ofA_r2_proof minvc_reframe_hSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require note_siteGSU towrite_proof_r2_proof.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A38.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdErrno GzWrErrno.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).


Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

Lemma S38_ENTRY_arm : SU_ARM_ENTRY 38 = S38_ENTRY.
Proof. vm_compute. reflexivity. Qed.

 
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
  destruct (RDriver_kit.le4_of_bytes b0 b1 b2 b3) as [w Hw4].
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

 
Lemma tick_end_small38 : forall t es, 0 <= t -> t + Z.of_nat (GzRunS.gz_ntick es) < 2^32 ->
  GzRunFacts.gz_tick_end t es = t + Z.of_nat (GzRunS.gz_ntick es).
Proof.
  intros t es. unfold GzRunFacts.gz_tick_end. generalize (GzRunS.gz_ntick es) as k. intros k. revert t.
  induction k as [|k IH]; intros t H0 H1; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks]; [lia|].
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

 
Lemma zapplyS_t38 : forall l ps g (d : DS),
  d_t (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftSFacts.zapplyS l ps g d)
  = DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d) (ZHooksS.gs_sys g)) (ZHooksS.gs_errno g).
Proof. intros l ps g d. destruct d; reflexivity. Qed.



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

Section SU38.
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
  Variable GZSETPARAMS_STACK_SU : Z.

  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
  Hypothesis LR_KINDS : LR_KINDS_lawSU GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC librep hp.
  Hypothesis LR_REFILE_GZ : LR_REFILE_GZ_lawSU GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC librep.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawSU hp.
  Hypothesis Z38S : zstepS 38%N = GzCfgArmsS.op_gz_setparams raw_malloc raw_free ps_so set_so_ps StrError.strerror_m
                                    (@GzErrorS.gz_error_h).
  Hypothesis BK38S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 38%N.
  Hypothesis BKK38S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 38%N.
  Hypothesis GZSP : @GzSetparamsSU.gzsetparams_stmtU rc GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
                      GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
                      GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U
                      GzCallConcU.gzc_bmapU GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC StrError.strerror_m
                      AddrUS.f_gzsetparams
                      GZSETPARAMS_STACK_SU.
  Hypothesis GZSP_LE : 0 <= GZSETPARAMS_STACK_SU <= GzCloseS.GZCLOSE_STACK_S.
  Hypothesis HGET0 : hget0_siteSU.hget0_siteSU_stmt.
  Hypothesis NOTE : note_siteGSU.note_siteGSU_stmt.                                              
  Hypothesis LR_BLKS : LR_BLKS_lawSU librep.
  Hypothesis LR_ZTINV : LR_ZTINV_lawSU librep.
   
  Hypothesis LR_HP_SOME : LR_HP_SOME_lawSU hp.

   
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
              | reflexivity | assumption | lia | idtac ].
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

  Theorem su38_core : arm_stmtSUx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 38%N.
  Proof using GZSP GZSP_LE HGET0 LR_BLKS LR_FRAME LR_HP_NZ LR_HP_SOME LR_KINDS LR_REFILE_GZ LR_VM LR_ZTINV NOTE Z38S.
    unfold arm_stmtSUx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MC] DI ROOM NB0 LSV SV LOC -> -> FRM FSZ GR XK.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC).
     
    cbn [dtD_step zlib_targetSP zlib_targetS zlib_targetS_e]. unfold z_stepS.
    change ((38 =? 27)%N) with false. change ((28 <=? 38)%N) with true. cbv iota.
    apply PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    first [ rewrite (proj2 (Z.ltb_ge _ _) (proj1 (FSZ ltac:(lia))))
          | rewrite (proj2 (Z.ltb_ge _ _) (FSZ ltac:(lia))) ].
    rewrite Z38S. unfold GzCfgArmsS.op_gz_setparams.
    rewrite S38_ENTRY_arm.
     
    apply PA_fr_lib.implM_prefix'. apply ss38_s0. apply evt_done.
    eapply implMD_bind.
    { unfold wz.
      eapply (HGET0 GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC librep hp LR_FRAME LR_VM
                LR_KINDS LR_HP_NZ F d st m c K_GZ
                (ac_sp F - SU_DS_FRAME));
        first [ exact AOK | exact MC | (cbn; tauto) | (unfold ARM_STACK_SU, SU_DS_FRAME in *; lia)
              | (match goal with |- ?G => idtac "SU38_HG_LEFT" G end; fail 1) ]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (y1 & y11 & y12 & y13 & y14 & y15 & m2 & -> & -> & ED & MC2 & A0R & FOUND & MU2 & WM2 & PR2).
    cbn [snd] in ED, MC2. cbn [fst] in A0R, FOUND. subst d2. cbn [fst snd].
    set (pv := match w with Some (slot, _) => nthN slot (pws c) 0 | None => 0 end) in *.
    set (d2 := sd_pc d (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d)) in *.
    set (c2 := set_pc c (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d)) in *.
    assert (MF2 : mf 0 d d2).
    { apply mf_sd_pc. pose proof MC as (LA0 & LBL0 & _ & _ & WF0 & _). pose proof (vw_cur _ WF0).
      destruct (Z.ltb_spec (d_pc d) (d_fe d)); lia. }
    rewrite (ret_pc_even S38_RET_HGET) by (unfold S38_RET_HGET; cbn; lia).
     
    apply PA_fr_lib.implM_prefix'. apply ss38_s1. apply evt_done.
    eapply (choice_stepSU 14%N _ F d2 st m2 c2 _ (ac_sp F - SU_DS_FRAME)); [exact AOK| exact MC2|].
    intros m3 z11 z12 z13 MC3 MU3 WM3 PR3 B1R MF3. cbv beta.
    rewrite (ret_pc_even S38_RET_U8A) by (unfold S38_RET_U8A; cbn; lia).
     
    apply PA_fr_lib.implM_prefix'. apply ss38_s2. apply evt_done.
    eapply (choice_stepSU 9%N _ F (chd_m d2) st m3 (set_pc c2 (u8_pc c2)) _ (ac_sp F - SU_DS_FRAME)); [exact AOK| exact MC3|].
    intros m4 u11 u12 u13 MC4 MU4 WM4 PR4 B2R MF4. cbv beta.
    rewrite (ret_pc_even S38_RET_U8B) by (unfold S38_RET_U8B; cbn; lia).
    set (c4 := set_pc (set_pc c2 (u8_pc c2)) (u8_pc (set_pc c2 (u8_pc c2)))) in *.
    set (d4 := chd_m (chd_m d2)) in *.
     
    assert (SV4 : rw_cells psegsUS m4 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv)).
    { pose proof (cells_size_map_C8L sv) as CS. rewrite LSV in CS.
      eapply (rw_cells_transport psegsUS); [| exact MU4| exact WM4| rewrite CS; cbn [disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF; lia].
      eapply (rw_cells_transport psegsUS); [| exact MU3| exact WM3| rewrite CS; cbn [disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF; lia].
      eapply (rw_cells_transport psegsUS); [exact SV| exact MU2| exact WM2| rewrite CS; cbn [disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF; lia]. }
    assert (LOC4 : rw_cells psegsUS m4 (ac_sp F - SU_DS_FRAME) [CB 248 loc]).
    { eapply (rw_cells_transport psegsUS); [| exact MU4| exact WM4| cbn [cells_size csize disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME; lia].
      eapply (rw_cells_transport psegsUS); [| exact MU3| exact WM3| cbn [cells_size csize disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME; lia].
      eapply (rw_cells_transport psegsUS); [exact LOC| exact MU2| exact WM2| cbn [cells_size csize disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME; lia]. }
    assert (PRA4 : presSU F (winArmSU F) m m4).
    { eapply PA_fr_lib.presSU_trans; [| eapply presSU_monoG; [exact PR4| intros q X; left; exact X]].
      eapply PA_fr_lib.presSU_trans; [eapply presSU_monoG; [exact PR2| intros q X; left; exact X]|].
      eapply presSU_monoG; [exact PR3| intros q X; left; exact X]. }
    assert (MFA : arm_frame d d4).
    { assert (M3 : mf (0 + 0) d (chd_m d2)) by (apply (mf_trans 0 0 d d2 (chd_m d2)); [exact MF2| exact MF3| lia| lia]).
      assert (M4 : mf (0 + 0 + 0) d d4) by (apply (mf_trans (0 + 0) 0 d (chd_m d2) d4); [exact M3| exact MF4| lia| lia]).
      apply (mf_arm_frame (0 + 0 + 0) d d4 M4). unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia. }
     
    apply PA_fr_lib.implM_prefix'. unfold wz in *.
    eapply (ss38_s3 _ (ac_sp F - SU_DS_FRAME) pv (chb_m d2) (chb_m (chd_m d2))); [exact A0R| exact B1R| exact B2R| |].
    -  
      intros PZ. apply evt_done.
      destruct w as [[slot e]|].
      + exfalso. destruct FOUND as (_ & _ & _ & _ & _ & P0). unfold pv in PZ. lia.
      + cbv iota. apply implMD_ret. apply evt_done.
        unfold arm_postSU.
        do 31 eexists. split; [reflexivity|].
        split; [exact FRM|]. split; [unfold DSL_SKIP; lia|].
        split; [exists c4; exact MC4|].
        split; [exact SV4|]. split; [exact LOC4|]. split; [exact PRA4| exact MFA].
    -  
      intros PNZ y13'.
      destruct w as [[slot e]|]; [| exfalso; apply PNZ; reflexivity].
      assert (PVE : pv = nthN slot (pws c) 0) by reflexivity.
      destruct FOUND as (SL & EE & HK & HPN & HPA & P0). rewrite <- PVE in HPA, P0.
      apply evt_done.
       
      destruct (chd_sd d2) as [x3 E3]. destruct (chd_sd (chd_m d2)) as [x4 E4].
      assert (DF : d_h d4 = d_h d /\ d_t d4 = d_t d /\ d_blocks d4 = d_blocks d /\ d_arena d4 = d_arena d
                   /\ d_alloc_n d4 = d_alloc_n d /\ d_steps d4 = d_steps d /\ d_live d4 = d_live d
                   /\ d_out_bytes d4 = d_out_bytes d /\ d_sched32 d4 = d_sched32 d /\ d_cfg d4 = d_cfg d
                   /\ d_prog d4 = d_prog d).
      { unfold d4. rewrite E4, E3. unfold d2. destruct d; cbn; repeat split. }
      destruct DF as (DH4 & DT4 & DB4 & DA4 & DN4 & DS4 & DL4 & DO4 & DSC4 & DC4 & DP4).
       
      destruct (proj1 (MemInvSUc_NL librep hp F d4 st m4 c4) MC4) as (LA4 & LBL4 & MNL4 & LR4).
      pose proof MNL4 as (V4 & REL4 & WF4 & CH4 & SCR4 & HP4 & BRK4 & AEF4 & SO4 & PAY4 & CFG4 & B14 & B24 & B34 & ERR4
                          & SOP4 & PRE4 & SYS4 & SB4 & MEMI4 & ST4 & AUX4 & GZB4).
      lazymatch type of GZB4 with _ /\ _ => destruct GZB4 as [GZB4 ASTRm4] | _ => idtac end.
       
       
      destruct (LR_KINDS m4 d4 (pws c4) LA4 LBL4 LR4) as (KE & KG & _).
      assert (EIN : In e (d_h d4)).
      { rewrite DH4, EE. rewrite nthN_nth. apply nth_In. pose proof (vw_h_len _ WF4) as HL. rewrite DH4 in HL. lia. }
      pose proof (KE e EIN) as (_ & _ & _ & _ & _ & _ & KGZ & _).
      destruct (proj1 KGZ HK) as (g & HPG).
      assert (HPG4 : h_p (nthN slot (d_h d4) h_empty) = Some (ZO_gz g)) by (rewrite DH4, <- EE; exact HPG).
      pose proof (KG slot g SL HPG4) as HINV.
      change (pws c4) with (pws c) in HINV. rewrite <- PVE in HINV.
       
      assert (PTR : 0 < pv /\ pv mod 8 = 0).
      { split; [lia|].
        destruct HINV as ((pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                           & BI & _) & _).
        destruct BI as (k & Lk & Ak & Sk).
        pose proof (LibBlkMap.bmap_In _ _ _ _ Lk) as KIN.
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP4
                      (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror KIN))))) as (R1 & R2 & _).
        rewrite <- Ak. Z.div_mod_to_equations. lia. }
       
      cbv iota. rewrite HPG. cbv iota.
      change ((14 =? 0)%N) with false. change ((9 =? 0)%N) with false. cbv iota.
      rewrite (choice_val (chb_m d2) 14) by lia. rewrite (choice_val (chb_m (chd_m d2)) 9) by lia.
      change (Z.of_N 14) with 14. change (Z.of_N 9) with 9.
      pose proof (Z.mod_pos_bound (chb_m d2) 14 ltac:(lia)) as M14.
      pose proof (Z.mod_pos_bound (chb_m (chd_m d2)) 9 ltac:(lia)) as M9.
       
      assert (DI4 : dinv d4).
      { destruct DI as [DW DLV DAR DH0 DBY DID]. constructor.
        - exact WF4.
        - rewrite DL4, DA4. exact DLV.
        - rewrite DA4. exact DAR.
        - rewrite DH4. exact DH0.
        - rewrite DH4. exact DBY.
        - rewrite DB4, DN4. exact DID. }
      assert (ROOM4 : arm_room d4).
      { pose proof (vw_cur _ WF4) as CUR4. destruct ROOM as (_ & RM2 & RM3). split; [lia|]. rewrite DN4, DO4. split; assumption. }
      destruct (LR_BLKS _ _ _ _ _ LR4) as [PERM4 LBLR4].
      assert (NDL4 : List.NoDup (map blk_id LBL4)).
      { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP4) as ND. rewrite !map_app in ND.
        apply NoDup_app_remove_l in ND. apply NoDup_app_remove_l in ND. exact ND. }
      assert (ND4 : List.NoDup (map fst (d_blocks d4))) by (rewrite DB4; exact (proj2 (di_ids _ DI))).
      pose proof (GzInHeapS.gz_in_heap_slotS d4 [] LBL4 slot g HPG4 ND4 PERM4 LBLR4 NDL4) as GIH.
      pose proof (GzArmCallSU.gzarm_sp_roomU F GZSETPARAMS_STACK_SU AOK
                    ltac:(unfold GzCloseS.GZCLOSE_STACK_S, ARM_STACK_SU in *; lia)) as (SPR & SP16).
      unfold GzArmCallSU.gzarm_spU in SPR, SP16.
      

      assert (WOKW : GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWriteRun.gz_wokw g).
      { intros WM. destruct HINV as (_ & _ & HW). exact (proj1 (proj2 (HW WM))). }
      pose proof (GzSetparamsRunPf.gzsetparams_run GzCompRunPf.gz_zero_run_fine GzCompRunPf.gz_comp_run_bufs
                    g (chb_m d2 mod 14 - 2) (chb_m (chd_m d2) mod 9 - 2) WOKW) as RUN.
      pose proof (SysCellsP.sys_cells_wf _ _ _ _ SYS4) as SWF4.
      destruct (RUN (ZHooksS.gs0 d4) SWF4) as (a0' & gh' & es & EQR & LOGR & S32R & CFGR & EVR & TKR & NTR & RQR & PKR & SWR & RR).
      pose proof (vw_alloc_n _ WF4) as AN4.
      

      eapply implMD_bind.
      {  
        eapply (ZliftSExitP.implMD_tallP _ _ _ d4 st);
          [| exact (ZliftSExitP.zliftS_exit _ ZHooksD.G0 _ d4 a0' gh' st EQR)].
        eapply (ZliftSExitP.zliftS_exit_implM _ _ ZHooksD.G0 _ d4 a0' gh' st _ _ EQR).
        eapply (ZliftSRefileP.zliftS_refile raw_malloc raw_free _ _ ZHooksD.G0 _ snd (GzSetparamsRun.sprel g) 9 9 d4 slot g st _ _
                  RUN).
        - intros a kept SP. exact (proj1 SP).
        - exact SWF4.
        - exact HPG4.
        - exact PERM4.
        - exact ND4.
        - rewrite DB4, DN4. exact (proj1 (di_ids _ DI)).
        - lia.
        - unfold ARM_TICKS_MAX in ROOM4. destruct ROOM4 as (_ & RM42 & _). lia.
        - eapply (GZSP _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc m4 st d4 (ac_lb F ++ LA4) LBL4 pv g
                  (chb_m d2 mod 14 - 2) (chb_m (chd_m d2) mod 9 - 2) (ac_lo F) (ac_ab F)).
          + apply unsigned_lit. exact A0R.
          + exact PTR.
          + apply signed_lit. lia.
          + unfold GzStateS.gz_s32. lia.
          + apply signed_lit. lia.
          + unfold GzStateS.gz_s32. lia.
          + split; [exact HINV| exact GIH].
          + eapply (GzArmCallSU.minv_gz_call_preU librep hp F d4 st m4 c4 LA4 LBL4 (ac_sp F - SU_DS_FRAME)
                      GZSETPARAMS_STACK_SU GzSetparamsS.GZSETPARAMS_TICKS);
              first [ exact AOK | exact MNL4 | exact LR4 | exact LR_BLKS | exact DI4 | exact ROOM4 | exact FRM
                    | exact (LocalePresSU.LOCALE_OK_presSU F (winArmSU F) m m4 PRA4 (proj2 (proj2 XK)))
                    | (unfold GzArmCallSU.gzarm_spU; lia) | lia
                    | (unfold GzSetparamsS.GZSETPARAMS_TICKS, ARM_TICKS_MAX; lia)
                    | (vm_compute; reflexivity)
                    | (match goal with |- ?G => idtac "SU38_PRE_LEFT" G end; fail 1) ]. }
      cbv beta. intros [r g'] d5 st5 ms5 [((PO5 & RF5) & EA5 & ZX5 & AN5 & SO5) (_ & (psZ5 & _ & EdZ5) & _)].
      cbn [fst snd] in EdZ5.
      cbn [fst snd] in EA5, ZX5, AN5, RF5.
      unfold GzSetparamsS.gzsetparams_post in PO5. cbv beta iota in PO5.
      destruct PO5 as (q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & q8 & q9 & q10 & q11 & q12 & q13 & F5 & fc5 & m5 & LBL5
                       & -> & POST5 & BK5 & LK5 & HND5).
       
      assert (AN5R : 0 <= d_alloc_n d5 < 2^31).
      { rewrite AN5, TKR. cbn [ZHooksS.gs_tick ZHooksS.gs0].
        destruct ROOM4 as (_ & RM42 & _). unfold ARM_TICKS_MAX in RM42.
        rewrite tick_end_small38 by lia. lia. }
       
      assert (XIN : forall a, GzStateP.gzfp (LibBlkMap.bmap (d_blocks d4) LBL4) pv g a -> in_block LBL4 a).
      { intros a [Ha|(b & k & Hb & _ & Lk & Hr)].
        - destruct HINV as ((pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                             & BI & _) & _).
          destruct BI as (k & Lk & Ak & Sk). exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Lk)| lia].
        - exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Lk)| exact Hr]. }
       
      destruct (GzArmCallSUf.minv_of_gz_call_postU hp F d4 d5 st st5 m4 m5 c4 LA4 LBL4 LBL5
                  (GzStateP.gzfp (LibBlkMap.bmap (d_blocks d4) LBL4) pv g) (ac_sp F - SU_DS_FRAME) fc5 AOK
                  ltac:(unfold GzArmCallSU.gzarm_spU; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia) MNL4 POST5 XIN ZX5 AN5R SO5)
        as (MNL5 & PRS5 & MAG5 & FRM5 & NDB5 & IDS5).
      pose proof MNL5 as (V5 & REL5 & WF5 & CH5 & SCR5 & HP5 & BRK5 & AEF5 & SO5' & PAY5 & CFG5 & B15 & B25 & B35 & ERR5
                          & SOP5 & PRE5 & SYS5 & SB5 & MEMI5 & ST5 & AUX5 & GZB5).
      lazymatch type of GZB5 with _ /\ _ => destruct GZB5 as [GZB5 ASTRm5] | _ => idtac end.
      rewrite (ret_pc_even S38_RET_GZSP) by (unfold S38_RET_GZSP; cbn; lia).
       
      apply PA_fr_lib.implMD_modify_bind. cbv beta.
      set (d6 := sd_h d5 (set_nthN slot (d_h d5) {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n e |})) in *.
       
      assert (LOC5 : rw_cells psegsUS m5 (ac_sp F - SU_DS_FRAME) [CB 248 loc]).
      { eapply (DrvAgree.rw_cells_magree psegsUS _ m4 m5); [exact MAG5| exact LOC4|].
        cbn [cells_size csize]. intros a Ha. lia. }
      destruct (locals_C4 psegsUS m5 _ loc LOC5) as (lx & ly & lw & Llx & Lly & SPL5).
      assert (CW5 : rw_cells psegsUS m5 (ac_sp F - SU_DS_FRAME + 128) [C4 lw]).
      { pose proof (GzqRepCellsP.rw_cells_slice psegsUS m5 _ _ 1 1 SPL5) as X. cbn in X. exact X. }
       
      destruct HND5 as (HINV5 & GIH5).
      pose proof HINV5 as (GZR5 & _ & _).
      destruct (gzrep_gzerror_cells psegsUS _ _ m5 _ pv g' GZR5 ltac:(lia)) as (msg & GEC5).
      assert (MODE5 : GzqLeaf.gz_mode_ok (GzStateS.gz_mode g') = true).
      { destruct GZR5 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                          & _ & _ & _ & _ & _ & _ & _ & _ & _ & MD & _).
        unfold GzqLeaf.gz_mode_ok. destruct MD as [-> | ->]; [reflexivity| apply orb_true_r]. }
       
      assert (PHI : pv + 248 <= ac_sp F - SU_DS_FRAME + 128).
      { destruct GZR5 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                          & BI & _). destruct BI as (k & Lk & Ak & Sk).
        pose proof (LibBlkMap.bmap_In _ _ _ _ Lk) as KIN.
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP5
                      (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror KIN))))) as (R1 & R2 & R3 & R4 & _).
        pose proof ATOP_lo. unfold ARM_STACK_SU, SU_DS_FRAME in *. lia. }
       
      apply PA_fr_lib.implM_prefix'.
      eapply (ss38_s4 _ (ac_sp F - SU_DS_FRAME) _ _ lw m5 F5 fc5); [exact MEMI5| exact CW5|].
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
      { right. pose proof ATOP_lo. pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
        split; [unfold ARM_STACK_SU, SU_DS_FRAME in *; lia|]. split; [unfold SU_DS_FRAME, SU_TR_FRAME in *; lia|].
        split; [unfold SU_DS_FRAME; Z.div_mod_to_equations; lia|].
        split; [exists (Z_to_bv 64 0); exact CW6| right; lia]. }
      { intros e11 e12 e13 NS. exfalso. unfold GzqLeaf.gzerror_stores in NS. rewrite MODE5 in NS.
        rewrite (proj2 (Z.eqb_neq pv 0)) in NS by lia.
        rewrite (proj2 (Z.eqb_neq (ac_sp F - SU_DS_FRAME + 128) 0)) in NS by (unfold ARM_STACK_SU, SU_DS_FRAME in *; pose proof ATOP_lo; lia).
        cbn in NS. discriminate NS. }
      intros m7 e11 e12 e13 STO CE7 MU7 WM7 MI7.
       
      rewrite (ret_pc_even S38_RET_GZERR) by (unfold S38_RET_GZERR; cbn; lia).
      pose proof GEC6 as (_ & _ & _ & ER6 & _). unfold GzStateS.gz_s32 in ER6.
      eapply (ss38_s5 _ (ac_sp F - SU_DS_FRAME) (GzStateS.gz_err g')); [exact ER6| exact MI7| exact CE7|].
      apply evt_done.
       
      assert (MCI7 : MemInvSUc librep hp F d6 st5 m7 c4).
      {  
        destruct (zlift_exit_fields38 d4 d5 ZX5) as (XH5 & XA5 & XS5 & XT5).
        pose proof EQR as EQ5. rewrite <- EA5 in EQ5. cbv beta in EQ5.
        pose proof (GZB4 slot g SL HPG4) as (LOWg & SUMg).
        pose proof HINV as ((pa7 & ma7 & ia7 & oa7 & nx7 & st7 & jk7 & hw7 & ef7 & rs7 & fn7 & ni7 & no7 & ao7 & pd17 & pd27
                             & zr17 & zr27 & BI4 & _ & _ & _ & _ & _ & RG4 & _) & _).
        pose proof (vw_steps _ WF4) as STP4. pose proof (vw_budget _ WF4) as BUD4. pose proof (vw_step_max _ WF4) as SMX4.
        assert (SUM62 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.gz_sum g < 2^62).
        { pose proof SUMg as SUMg2. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.GZ_STEP in SUMg2.
          destruct SMX4 as [SX|[SX|[SX|SX]]]; rewrite SX in BUD4; lia. }
        destruct (GzSetparamsBoundS.gzsp_bound GzCompRunPf.gz_zero_run_fine_b GzCompRunPf.gz_comp_run_L_b
                    g _ _ (ZHooksS.gs0 d4) gh' r g' (proj1 RG4) WOKW LOWg SUM62 SWF4 EQ5)
          as (LOWg' & SUMg' & MODEg').
         
        pose proof RF5 as RF5c. destruct RF5 as (FR6 & nb & FINC & DB5 & DH5r & PERM6 & NDB5r & NBF).
        pose proof POST5 as ((_ & _ & _ & _ & LBR5 & _) & _).
        assert (NDL5 : List.NoDup (map blk_id LBL5)).
        { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP5) as ND. rewrite !map_app in ND.
          apply NoDup_app_remove_l in ND. apply NoDup_app_remove_l in ND. exact ND. }
        assert (LKEEP : ZliftSRefileP.gz_lkeep d4 d5 LBL4 LBL5) by exact LK5.    
        destruct (ZliftSRefileP.refile_lbl d4 d5 FR6 nb LBL4 LBL5 DB5 LBLR4 LBR5 ND4 NDB5r NDL5 LKEEP) as (NL & ELBL & LRNL).
         
        destruct (GzRefileMachSU.refile_machU hp F d4 d5 st st5 m4 m5 c4 LA4 LBL4 LBL5 (ac_sp F - SU_DS_FRAME) fc5 slot g g' 9
                    AOK ltac:(unfold GzArmCallSU.gzarm_spU; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia) MNL4 POST5 SL HPG4
                    BI4 PERM4 ND4 LBLR4 RF5c) as (M2 & M3).
         
        assert (DH6 : d_h d6 = set_nthN slot (d_h d4)
                        {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n (nthN slot (d_h d4) h_empty) |}).
        { change (d_h d6) with (set_nthN slot (d_h d5) {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n e |}).
          rewrite XH5, DH4, <- EE. reflexivity. }
         
        assert (LR6 : librep m5 d6 (pws c4) LA4 LBL5).
        { pose proof (LR_ZTINV _ _ _ _ _ LR4) as ZTI4.
          pose proof ZTI4 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & GSM4 & ZR4).
          eapply (LR_REFILE_GZ m4 m5 d4 d6 (pws c4) LA4 LBL4 LBL5 slot g g' (DslZlibS.zt_sys (d_t d5))
                    (DslZlibS.zt_errno (d_t d5)) FR6 nb NL);
            [ exact LR4 | exact SL | exact HPG4 | exact DH6 | exact XT5 | exact XA5 | exact FINC | exact DB5 | exact ELBL
            | exact LRNL | exact ND4 | exact NDB5r | (rewrite DH6; exact PERM6) | idtac | exact HINV5 | exact M2
            | exact M3 ].
          eapply (ztinv_refileU d4 d6 slot _ (DslZlibS.zt_sys (d_t d5)) (DslZlibS.zt_errno (d_t d5)) ZTI4 XT5 DH6).
          - intros z ds E. cbn in E. discriminate E.
          - intros z s0 E. cbn in E. discriminate E.
          - intros g0 E. cbn in E. injection E as <-. cbn [h_n]. rewrite MODEg', DH4, <- EE. exact (GSM4 e g EIN HPG).
          -  
            assert (ET5 : DslZlibS.zt_errno (d_t d5) = ZHooksS.gs_errno gh').
            { rewrite EdZ5, zapplyS_t38. destruct (d_t d4); reflexivity. }
            rewrite ET5.
            exact (GzWrErrno.gzsetparams_m_errno ZHooksD.G0 g _ _ (ZHooksS.gs0 d4) _ gh' ZR4 EQR). }
         
        assert (E5x : nth (N.to_nat slot) (d_h d5) h_empty = e).
        { rewrite XH5, DH4, <- nthN_nth. symmetry. exact EE. }
        assert (HS6 : hs_rel hp (set_nthN slot (d_h d5) {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n e |})
                        (mv_h c4)).
        { assert (HS5 : hs_rel hp (d_h d5) (mv_h c4)) by (clear - REL5; unfold vm_rel in REL5; tauto).
          rewrite set_nthN_set_nth. apply (hs_rel_set_nth38 hp _ _ _ _ h_empty HS5).
          rewrite E5x. intros [[k p] n] (Hk & Hp & Hr & Hn). unfold h_rel. cbn [h_kind h_p h_n].
          rewrite HPG in Hp. pose proof (LR_HP_NZ _ _ Hp) as PNZ7.
          split; [rewrite Hk; exact HK|]. split; [apply LR_HP_SOME; lia|]. split; [exact Hr | exact Hn]. }
        assert (WF6 : vm_wf d6).
        { apply vm_wf_sd_h38; [exact WF5 | rewrite set_nthN_set_nth, set_nth_length38; exact (vw_h_len _ WF5) |].
          pose proof (vw_h _ WF5) as FH5. rewrite set_nthN_set_nth. apply Forall_forall. intros x Hx.
          destruct (In_set_nth38 _ _ _ _ Hx) as [->|Hx'].
          - assert (EIN5 : In e (d_h d5)) by (rewrite XH5; exact EIN).
            pose proof (proj1 (Forall_forall _ _) FH5 e EIN5) as (K1 & N1). cbn [h_kind h_n]. rewrite <- HK.
            split; [exact K1 | exact N1].
          - exact (proj1 (Forall_forall _ _) FH5 x Hx'). }
        assert (REL6 : vm_rel hp (ac_pay F) (ac_cfg F) d6 c4) by (apply vm_rel_sd_h38; [exact REL5 | exact HS6]).
        assert (GZB6 : forall i g0, (i < 16)%N -> h_p (nthN i (d_h d6) h_empty) = Some (ZO_gz g0) ->
                         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.gz_runU (d_steps d6) g0).
        { intros i g0 Hi Hg. change (d_steps d6) with (d_steps d5).
          change (d_h d6) with (set_nthN slot (d_h d5) {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n e |}) in Hg.
          rewrite nthN_nth, set_nthN_set_nth in Hg.
          destruct (N.eq_dec i slot) as [->|NEi].
          - rewrite nth_set_nth_same in Hg by (rewrite (vw_h_len _ WF5); lia).
            cbn in Hg. injection Hg as <-. rewrite XS5.
            split; [exact LOWg'| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.GZ_STEP in *; lia].
          - rewrite nth_set_nth_other in Hg by lia.
            rewrite <- nthN_nth in Hg. exact (GZB5 i g0 Hi Hg). }
        assert (MNL6 : MemInvSUcNL hp F d6 st5 m5 c4 LA4 LBL5 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d6)))).
        { split; [exact V5|]. split; [exact REL6|]. split; [exact WF6|]. split; [exact CH5|]. split; [exact SCR5|].
          split; [exact HP5|]. split; [exact BRK5|]. split; [exact AEF5|]. split; [exact SO5'|]. split; [exact PAY5|].
          split; [exact CFG5|]. split; [exact B15|]. split; [exact B25|]. split; [exact B35|]. split; [exact ERR5|].
          split; [exact SOP5|]. split; [exact PRE5|]. split; [exact SYS5|]. split; [exact SB5|]. split; [exact MEMI5|].
          split; [exact ST5|]. split; [exact AUX5 | first [ exact GZB6 | split; [ exact GZB6 | exact ASTRm5 ] ] ]. }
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
          pose proof (stk_of_rw_cells psegsUS m7 _ _ CE7) as SM7. rewrite cells_size_C4_38 in SM7.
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
                | lia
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
      { apply locals_merge; [exact Llx| exact Lly|].
        apply (proj2 (Startup_kit.rw_cells_app psegsUS m7 _ [CB 128 lx] [C4 (Z_to_bv 64 (GzStateS.gz_err g')); CB 116 ly])).
        split; [exact LX7|].
        apply (proj2 (Startup_kit.rw_cells_app psegsUS m7 _ [C4 (Z_to_bv 64 (GzStateS.gz_err g'))] [CB 116 ly])).
        split.
        - match goal with |- rw_cells _ _ ?A _ => replace A with (ac_sp F - SU_DS_FRAME + 128) by (cbn; lia) end. exact CE7.
        - match goal with |- rw_cells _ _ ?A _ => replace A with (ac_sp F - SU_DS_FRAME + 132) by (cbn; lia) end. exact LY7. }
      assert (SV7 : rw_cells psegsUS m7 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv)).
      { pose proof (cells_size_map_C8L sv) as CS. rewrite LSV in CS.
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
       
      assert (LVR : -2^31 <= chb_m d2 mod 14 - 2 < 2^31) by lia.
      assert (STR : -2^31 <= chb_m (chd_m d2) mod 9 - 2 < 2^31) by lia.
      assert (RCR : -2^31 <= r < 2^31).
      { assert (RC3 : r = Z_OK \/ r = Z_STREAM_ERROR \/ r = GzStateS.gz_err g').
        { subst a0'. cbv beta in EQR. exact (gzsp_rc_cases _ _ _ _ _ _ _ _ _ _ EQR). }
        assert (ZO : Z_OK = 0) by reflexivity. assert (ZS : Z_STREAM_ERROR = -2) by reflexivity. lia. }
      assert (OB6 : d_out_bytes d6 + 239 < 2^63).
      { assert (E : d_out_bytes d6 = d_out_bytes d4) by (subst d6; rewrite ZX5; reflexivity).
        destruct ROOM4 as (_ & _ & RM43). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM43. lia. }
       
      eapply implMD_bind.
      { eapply (NOTE librep hp LR_FRAME LR_VM towrite_proof_r2_proof.towrite_proof_r2 F (ac_sp F - SU_DS_FRAME) d6 st5 m7 c4
                  SU_A38_note.ZF_gz_setparams38
                  (SU_A38_note.sp38_line (chb_m d2 mod 14 - 2) (chb_m (chd_m d2) mod 9 - 2) r (GzStateS.gz_err g'))
                  (SU_A38_note.sp38_args (chb_m d2 mod 14 - 2) (chb_m (chd_m d2) mod 9 - 2) r (GzStateS.gz_err g'))
                  S38_FMT [] ([CB 248 (lx ++ le4 (Z_to_bv 64 (GzStateS.gz_err g')) ++ ly)] ++ map C8 sv));
           
          [ exact AOK
          | exact MCI7
          | exact FR7
          | pose proof (cells_size_map_C8L sv) as CS; rewrite LSV in CS; cbn [cells_size app csize]; unfold SU_DS_FRAME in *; lia
          | unfold SU_DS_FRAME; clear - A16; lia
          | lia
          | unfold SU_VNOTE_DEPTH, ARM_STACK_SU in *; lia
          | cbn [u64s map app concat]; apply bytes_at_nil; unfold SU_DS_FRAME, SU_TR_FRAME, ARM_STACK_SU in *; lia
          | exact SU_A38_note.sp38_fmt_static
          | apply SU_A38_note.sp38_args_static; assumption
          | apply SU_A38_note.sp38_renders_args; assumption
          | apply SU_A38_note.sp38_fp_calls_args
          | apply SU_A38_note.sp38_line_len
          | apply SU_A38_note.sp38_line_bytes
          | unfold zlength; cbn [length Z.of_nat]; unfold SU_V_OFF, SU_DS_FRAME; lia
          | exact OB6
          | exact FRM5 ]. }
      cbv beta. intros [] d8 st8 ms8 PO8.
      destruct PO8 as (o0 & o1 & o2 & p0 & p1 & p2 & p3 & p4 & p5 & p6 & p7 & o3 & o4 & o5 & o6 & FR8 & fc8 & m8 & -> & FC8 & Ed8
                       & MC8 & FRM8 & PR78 & MU8 & WM8).
      cbn [snd] in Ed8. subst d8. cbn [snd] in MC8.
       
      assert (PC4 : d_pc d4 <= d_fe d4) by (destruct ROOM4 as (RP & _); exact RP).
      assert (AN59 : d_alloc_n d4 <= d_alloc_n d5 <= d_alloc_n d4 + 9).
      { rewrite AN5, TKR. cbn [ZHooksS.gs_tick ZHooksS.gs0].
        destruct ROOM4 as (_ & RM42 & _). unfold ARM_TICKS_MAX in RM42. rewrite tick_end_small38 by lia. lia. }
      assert (PC5 : d_pc d5 <= d_fe d5) by (rewrite ZX5; cbn; exact PC4).
      assert (MF45 : mf 9 d4 d5).
      { rewrite ZX5. constructor.
        all: cbn. all: try reflexivity. all: try (exists []; reflexivity).
        1: lia. 1: lia. 1: lia. 1: lia. }
      assert (MF56 : mf 0 d5 d6).
      { subst d6. constructor.
        all: cbn. all: try reflexivity. all: try (exists []; reflexivity).
        1: lia. 1: lia. 1: lia. 1: lia. }
      assert (PC6 : d_pc d6 <= d_fe d6) by (subst d6; cbn; exact PC5).
      pose proof (SU_A38_note.sp38_line_len (chb_m d2 mod 14 - 2) (chb_m (chd_m d2) mod 9 - 2) r (GzStateS.gz_err g')) as LL1.
      assert (MF68 : mf 1 d6 (PA_model.vnote_d true
                               (SU_A38_note.sp38_line (chb_m d2 mod 14 - 2) (chb_m (chd_m d2) mod 9 - 2) r (GzStateS.gz_err g')) d6))
        by (apply PA_model.vnote_d_mf; [lia| exact PC6]).
      assert (MF08 : mf (0 + 0 + 0 + 9 + 0 + 1) d (PA_model.vnote_d true
                               (SU_A38_note.sp38_line (chb_m d2 mod 14 - 2) (chb_m (chd_m d2) mod 9 - 2) r (GzStateS.gz_err g')) d6)).
      { eapply mf_trans; [| exact MF68| lia| lia].
        eapply mf_trans; [| exact MF56| lia| lia].
        eapply mf_trans; [| exact MF45| lia| lia].
        eapply mf_trans; [| exact MF4| lia| lia].
        eapply mf_trans; [exact MF2| exact MF3| lia| lia]. }
      assert (AF8 : arm_frame d (PA_model.vnote_d true
                               (SU_A38_note.sp38_line (chb_m d2 mod 14 - 2) (chb_m (chd_m d2) mod 9 - 2) r (GzStateS.gz_err g')) d6))
        by (eapply mf_arm_frame; [exact MF08| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
       
      assert (KB : forall b a, In b (ac_lb F) -> blk_addr b <= a < blk_addr b + blk_size b -> a < ac_sp F - SU_DS_FRAME).
      { intros b a Hb Hr. pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP4 (in_or_app _ _ _ (or_introl Hb)))
          as (_ & _ & _ & R4 & _). pose proof ATOP_lo. unfold ARM_STACK_SU, SU_DS_FRAME in *. lia. }
      assert (GT : GLOBALS_TOP <= ac_sp F - SU_DS_FRAME) by (pose proof ATOP_lo; unfold GLOBALS_TOP, ARM_STACK_SU, SU_DS_FRAME in *; lia).
      assert (PR56 : presSU F (winArmSU F) m5 m6).
      { eapply presSU_of_munchG; [exact KB| exact GT| exact MU6| exact WM6|].
        apply Forall_cons; [| apply Forall_nil]. cbn [fst snd]. intros q Hq.
        split; [right; unfold winDSU, SU_DS_SAVES_OFF; lia| lia]. }
      assert (PR67 : presSU F (winArmSU F) m6 m7).
      { eapply presSU_of_munchG; [exact KB| exact GT| exact MU7| exact WM7|].
        apply Forall_cons; [| apply Forall_nil]. cbn [fst snd]. intros q Hq.
        split; [right; unfold winDSU, SU_DS_SAVES_OFF; lia| lia]. }
      assert (PR08 : presSU F (winArmSU F) m m8).
      { eapply PA_fr_lib.presSU_trans; [| eapply presSU_monoG; [exact PR78| intros q X; left; exact X]].
        eapply PA_fr_lib.presSU_trans; [| exact PR67].
        eapply PA_fr_lib.presSU_trans; [| exact PR56].
        eapply PA_fr_lib.presSU_trans; [exact PRA4| exact PRS5]. }
       
      pose proof (proj1 (Startup_kit.rw_cells_app psegsUS _ _ [_] _) FRM8) as [LO8 SV8].
      match type of SV8 with rw_cells _ _ ?A _ =>
        replace A with (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) in SV8 by (cbn [cells_size csize]; unfold SU_DS_SAVES_OFF; lia) end.
       
      rewrite (ret_pc_even S38_RET_NOTE) by (unfold S38_RET_NOTE; cbn; lia).
      apply implMD_ret.
      eapply (ss38_s6 _ (ac_sp F - SU_DS_FRAME) r m8 FR8 fc8); [exact RCR|].
      apply evt_done.
      unfold arm_postSU. cbv beta iota.
      do 31 eexists.
      split; [reflexivity|].
      split; [exact FC8|].
      split; [destruct (r =? Z_OK); cbv [DSL_OK DSL_LIBERR]; lia|].
      split; [eexists; exact MC8|].
      split; [exact SV8|].
      split; [exact LO8|].
      split; [exact PR08| exact AF8].
  Qed.
  Theorem SU_A38_proof : SU_A38.SU_A38_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using BK38S BKK38S GZSP GZSP_LE HGET0 LR_BLKS LR_FRAME LR_HP_NZ LR_HP_SOME LR_KINDS LR_REFILE_GZ LR_VM LR_ZTINV NOTE Z38S.
    unfold SU_A38.SU_A38_stmt. eapply arm_stmtSUxB_of0; [exact su38_core | exact BK38S | exact BKK38S].
  Qed.
End SU38.
