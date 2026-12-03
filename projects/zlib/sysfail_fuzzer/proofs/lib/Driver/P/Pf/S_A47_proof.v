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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_fr_lib PA_lib PA_model PA_minv PA_zsite PA_mut.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DinvKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudLift BlkLift LibInvD ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP ExitKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap GzRunFacts ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSExitP ZliftSRefileP SysCellsP GzStateP GzCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Step Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RDriver_kit GzqStmtPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqLeafPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPutArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzErrorS StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCloseS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallConcP GzRepsC GzRheapLawsP RF_mallocE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzArmCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_A47_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require hget0_siteS note_siteGS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require LibRepGrant_r2 dsl_zalloc_spec_r2 zalloc_siteAS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require zinl_mallocO_r2 zinl_grantO_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require TakeModelS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require strlen_spec_r2 strlen_spec_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require cstr_siteG_S cstr_siteG_S_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP GzInHeapS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqLeaf GzPutRun GzWriteRun GzWriteRunPf GzPut_m GzWrite_m GzBoundS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzArmCallPf GzRefileMachS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require towrite_proof_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A47_note S_A47_lib GzPutArmSitesP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPutsAddr47S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzPutStmtPS GzWriteDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWriteGrowth GzWriteGrowthPf GzPutRunPf GzWritePf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Seg_S_A47.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdErrno GzWrErrno.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSExitErrnoP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmBudS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

Lemma S47_ENTRY_arm : S_ARM_ENTRY 47 = S47_ENTRY.
Proof. vm_compute. reflexivity. Qed.

Lemma mf_sd_pc47 : forall (d : DS) x, d_pc d <= x <= d_fe d -> mf 0 d (sd_pc d x).
Proof. intros d x R. destruct d; constructor; cbn in *; try reflexivity; try lia; try (exists []; reflexivity). Qed.
Lemma vm_wf_sd_pc47 : forall (d : DS) x, vm_wf d -> d_op_off d <= x <= d_fe d -> vm_wf (sd_pc d x).
Proof. intros d x W R. destruct d. destruct W. constructor; cbn in *; try assumption; lia. Qed.
Lemma dinv_sd_pc47 : forall (d : DS) x, dinv d -> d_op_off d <= x <= d_fe d -> dinv (sd_pc d x).
Proof.
  intros d x DI R. destruct DI as [W L A H0 B I]. constructor.
  - apply vm_wf_sd_pc47; [exact W| exact R].
  - destruct d; exact L.
  - destruct d; exact A.
  - destruct d; exact H0.
  - destruct d; exact B.
  - destruct d; exact I.
Qed.
Lemma sd_pc_h47 : forall (d : DS) x, d_h (sd_pc d x) = d_h d.
Proof. intros d x. destruct d. reflexivity. Qed.
Lemma cells_size_map_C8_47 : forall (l : list word), Z.of_nat (cells_size (map C8 l)) = 8 * Z.of_nat (length l).
Proof.
  induction l as [|x l IH]; [reflexivity|]. cbn [map cells_size length]. rewrite Nat2Z.inj_add, IH. cbn [csize]. lia.
Qed.
Lemma zgrant_steps47 : forall (d : DS) p t,
  d_steps (zinl_mallocO_r2.zgrant d p t) = d_steps d /\ d_nbits (zinl_mallocO_r2.zgrant d p t) = d_nbits d.
Proof. intros d p t. unfold zinl_mallocO_r2.zgrant. destruct d. split; reflexivity. Qed.

 
Lemma lfr_puts47 : forall garb g a str, GzRunFacts.gz_lfr garb (fun hk => GzPut_m.gzputs_m hk g a str).
Proof.
  intros garb g a str. unfold GzPut_m.gzputs_m.
  GzWriteRunPf.lfrK ltac:(first [apply GzWriteRunPf.lfr_error_h | apply GzWriteRunPf.lfr_write]).
Qed.



Lemma zlift_puts_addr47 : forall segs g a a' str (d : DS) (st : PState) Q ms,
  Monad.implM segs (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzPut_m.gzputs_m hk g a str) d) st Q ms ->
  Monad.implM segs (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzPut_m.gzputs_m hk g a' str) d) st Q ms.
Proof.
  intros segs g a a' str d st Q ms H.
  unfold Monad.implM, ZHooksS.zliftS, bindD, getD in *. cbv beta in H |- *.
  rewrite Monad.mbind_mret in H. rewrite Monad.mbind_mret. cbv beta in H |- *. cbn [fst snd] in H |- *.
  destruct (GzPutsAddr47S.mrel47_eq_cases _ _ (GzPutsAddr47S.gzputs_addr_rel47 _ (ZHooksS.hooksS ZHooksD.G0) g a a' str
              (ZHooksS.gs0 d))) as [(x & E1 & E2)|(N1 & N2)].
  - rewrite E1 in H. rewrite E2. exact H.
  - revert H.
    destruct (GzPut_m.gzputs_m (ZHooksS.hooksS ZHooksD.G0) g a str (ZHooksS.gs0 d)) as [x| | |] eqn:E1;
      [exfalso; exact (N1 x eq_refl)| | |];
    destruct (GzPut_m.gzputs_m (ZHooksS.hooksS ZHooksD.G0) g a' str (ZHooksS.gs0 d)) as [y| | |] eqn:E2;
      try (exfalso; exact (N2 y eq_refl)); intros H; exact H.
Qed.


 

 
Lemma locals_C4_47 : forall segs (m : word -> option byte) A (bs : list byte), rw_cells segs m A [CB 232 bs] ->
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

Lemma locals_merge47 : forall segs (m : word -> option byte) A x y w, length x = 112%nat -> length y = 116%nat ->
  rw_cells segs m A [CB 112 x; C4 w; CB 116 y] -> rw_cells segs m A [CB 232 (x ++ le4 w ++ y)].
Proof.
  intros segs m A x y w Lx Ly [[Wf Hb] Hw]. split; [split|].
  - cbn [cells_wf cell_wf]. split; [rewrite !length_app, Mem.length_le4, Lx, Ly; reflexivity| exact I].
  - cbn [cells_bytes cbytes] in Hb |- *. rewrite !app_nil_r in *. exact Hb.
  - cbn [cells_size csize] in Hw |- *. exact Hw.
Qed.

 
Lemma gzrep_gzerror_cells47 : forall segs gz_defrep gz_infrep (m : word -> option byte) L p g,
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

Lemma In_set_nth47 : forall {A : Type} (l : list A) n v x, In x (set_nth n l v) -> x = v \/ In x l.
Proof.
  intros A l. induction l as [|a l IH]; intros [|n] v x H; cbn in H |- *; try tauto.
  - destruct H as [<-|H]; [left; reflexivity | right; right; exact H].
  - destruct H as [<-|H]; [right; left; reflexivity|].
    destruct (IH n v x H) as [E|E]; [left; exact E | right; right; exact E].
Qed.



Lemma ztinv_refile47u : forall (d d' : DS) i e' s er, ZtInvU.ztinv d ->
  d_t d' = DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d) s) er -> d_h d' = set_nthN i (d_h d) e' ->
  (forall z ds, h_p e' <> Some (ZO_def z ds)) -> (forall z st, h_p e' <> Some (ZO_inf z st)) ->
  (forall g0, h_p e' = Some (ZO_gz g0) -> (GzStateS.gz_mode g0 = GzStateS.GZ_READ /\ h_n e' = DslZlibS.GZ_R)
                                          \/ (GzStateS.gz_mode g0 = GzStateS.GZ_WRITE /\ h_n e' = DslZlibS.GZ_W)) ->
  GzRdErrno.erange er -> ZtInvU.ztinv d'.
Proof.
  intros d d' i e' s er (Z1 & Z2 & Z3 & Z4 & Z5 & Z6 & Z7 & Z8 & Z9 & Z10 & Z11 & Z12 & Z13) ET EH ND NI NG ER.
  assert (IN : forall e, In e (d_h d') -> e = e' \/ In e (d_h d)).
  { intros e He. rewrite EH, set_nthN_set_nth in He. exact (In_set_nth47 _ _ _ _ He). }
  destruct Z1 as [Z1a Z1b]. destruct Z8 as [Z8a Z8b]. destruct Z10 as [Z10a Z10b].
  unfold ZtInvU.ztinv, ZtInvU.HDR_IDS_FRESH, ZtInvU.IBUF_IDS, ZtInvU.DEF_GZHEAD_NUL, ZtInvU.INF_HEAD_IDS, ZtInvU.IHDR_VIEW,
    ZtInvU.INF_HEAD_FIT, ZtInvU.DEF_GZHEAD_XLEN, ZtInvU.HEAD_ROLES, ZtInvU.INF_CAR, ZtInvU.WIN_BYTES, ZtInvU.DEF_HDRP,
    ZtInvU.GZ_SLOT_MODE, ZtInvU.ZT_ERRNO_RANGE, ZtInvU.def_hdr_ok, GzRdErrno.erange in *.
  rewrite ET. set (t0 := d_t d) in *. clearbody t0. destruct t0. cbn [DslZlibS.zt_set_errno DslZlibS.zt_set_sys] in *.
  destruct ER as [ER1 ER2]. repeat match goal with |- _ /\ _ => split end.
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
             | (match goal with |- ?G => idtac "ZTINV_LEFT" G end; fail 1) ].
Qed.

 
Lemma zlift_exit_fields47 : forall (d d' : DS), GzArmCallP.zlift_exit d d' ->
  d_h d' = d_h d /\ d_arena d' = d_arena d /\ d_steps d' = d_steps d
  /\ d_t d' = DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d) (DslZlibS.zt_sys (d_t d'))) (DslZlibS.zt_errno (d_t d')).
Proof.
  intros d d' H. unfold GzArmCallP.zlift_exit in H.
  split; [rewrite H; reflexivity|]. split; [rewrite H; reflexivity|]. split; [rewrite H; reflexivity|].
  rewrite H at 1. reflexivity.
Qed.

 
Lemma hs_rel_set_nth47 : forall (hp : option DslZlibS.zobj -> Z -> Prop) (hs : list (handle DslZlibS.zobj)) cs i e' e0,
  hs_rel hp hs cs -> (forall c, h_rel hp (nth i hs e0) c -> h_rel hp e' c) -> hs_rel hp (set_nth i hs e') cs.
Proof.
  intros hp hs. induction hs as [|e hs IH]; intros [|c cs] [|i] e' e0 R K; cbn in R |- *; try tauto.
  - destruct R as [R1 R2]. split; [apply K; exact R1 | exact R2].
  - destruct R as [R1 R2]. split; [exact R1 | exact (IH cs i e' e0 R2 K)].
Qed.

Lemma vm_wf_sd_h47 : forall (d : DS) hs, vm_wf d -> length hs = 16%nat ->
  Forall (fun e => 0 <= h_kind e <= 64 /\ 0 <= h_n e < 2^64) hs -> vm_wf (sd_h d hs).
Proof. intros d hs W L F. destruct d. destruct W. constructor; cbn in *; assumption. Qed.

Lemma vm_rel_sd_h47 : forall hp PAY CFG (d : DS) hs c,
  vm_rel hp PAY CFG d c -> hs_rel hp hs (mv_h c) -> vm_rel hp PAY CFG (sd_h d hs) c.
Proof. intros hp PAY CFG d hs c R H. destruct d. unfold vm_rel in *. cbn in *. tauto. Qed.

Lemma set_nth_length47 : forall {A : Type} (l : list A) i v, length (set_nth i l v) = length l.
Proof. intros A l. induction l as [|a l IH]; intros [|i] v; cbn; try reflexivity. rewrite IH. reflexivity. Qed.

Lemma cells_size_C4_47 : forall w, Z.of_nat (cells_size [C4 w]) = 4.
Proof. intros w. reflexivity. Qed.

 
Lemma zgrant_mf47 : forall (d : DS) p t, d_pc d <= d_fe d -> mf 0 d (zinl_mallocO_r2.zgrant d p t).
Proof.
  intros d p t LE. unfold zinl_mallocO_r2.zgrant. destruct d; cbn in *.
  constructor; cbn; try reflexivity; try lia; [exists []; reflexivity| exists [(p, t)]; reflexivity].
Qed.

 
Lemma str_ne47 : forall (path : list Z), Forall (fun b => 0 < b < 256) path -> ~ In (Z_to_bv 8 0) (map (Z_to_bv 8) path).
Proof.
  intros path F H. apply in_map_iff in H. destruct H as (x & E & Hx). rewrite Forall_forall in F. specialize (F x Hx).
  apply (f_equal bv_unsigned) in E. rewrite !Z_to_bv_unsigned in E. unfold bv_wrap in E.
  change (bv_modulus 8) with 256 in E. rewrite (Z.mod_small x 256) in E by lia. rewrite (Z.mod_small 0 256) in E by lia. lia.
Qed.

Section S47.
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

  Hypothesis LR_FRAME : LR_FRAME_lawS librep.
  Hypothesis LR_VM : LR_VM_lawS librep.
  Hypothesis LR_KINDS : LR_KINDS_lawS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC librep hp.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawS hp.
  Hypothesis LR_HP_SOME : LR_HP_SOME_lawS hp.
  Hypothesis LR_REFILE_GZ : LR_REFILE_GZ_lawS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC librep.
  Hypothesis LR_ZTINV : LR_ZTINV_lawS librep.
  Hypothesis LR_BLKS : LR_BLKS_lawS librep.
  Hypothesis LR_ARENA : LR_ARENA_lawS librep.
  Hypothesis Z47S : zstepS 47%N = GzPutArmsS.op_gz_puts raw_malloc raw_free ps_so set_so_ps.
  Hypothesis BK47S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 47%N.
  Hypothesis BKK47S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 47%N.
  Hypothesis HGET0 : hget0_siteS.hget0_siteS_stmt.
  Hypothesis NOTE : note_siteGS.note_siteGS_stmt.
   
  Hypothesis GZPUTS : forall F LA, @GzPutStmtPS.gzputs_stmtPS rc GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres
      GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok
      (GzCallConcP.gzc_str_out F LA) GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 GzCallConcP.gzc_rclient
      GzCallConcP.gzc_bmap GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzWriteDS.GZERROR_DEPTH_P 0.

   
  Lemma minvc_ungrant47 : forall F (d : DS) st m c,
    MemInvSc (LibRepGrant_r2.librepG librep) hp F d st m c -> MemInvSc librep hp F d st m c.
  Proof using LR_ARENA.
    intros F d st m c H. apply MemInvSc_NL in H. destruct H as (LA & LBL & NL & LG).
    apply MemInvSc_NL. exists LA, LBL. split; [exact NL|].
    destruct LG as (p & A & n & LA0 & b & -> & E1 & E2 & E3 & E4 & LB).
    exact (LR_ARENA _ _ _ _ _ _ _ _ _ E1 E2 E3 E4 LB).
  Qed.

   
  Lemma presS_of_munchG47 : forall F (Wp : Z -> Prop) (Wl : list (Z * Z)) (m m' : mem),
    (forall b a, In b (ac_lb F) -> blk_addr b <= a < blk_addr b + blk_size b -> a < ac_sp F - S_DS_FRAME) ->
    GLOBALS_TOP <= ac_sp F - S_DS_FRAME ->
    munch Wl m m' -> wmono psegsS m m' ->
    Forall (fun iv : Z * Z => forall a, fst iv <= a < snd iv -> Wp a /\ ac_sp F - S_DS_FRAME <= a) Wl ->
    presS F Wp m m'.
  Proof using.
    intros F Wp Wl m m' KB GT MU WM FW a Ha HC. split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    assert (OUT : forall x, (~ Wp x \/ x < ac_sp F - S_DS_FRAME) -> outside Wl x).
    { intros x Hx. clear MU. induction Wl as [|[l h] Wr IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
      split; [| apply IH; exact F2]. intros R. destruct (F1 x R) as [F1a F1b]. destruct Hx as [Hx|Hx]; [apply Hx; exact F1a| lia]. }
    apply OUT. unfold pclientS in HC.
    destruct HC as [[H1 H2]|[HC|[HC NU]]]; [left; exact H2| right| right].
    - destruct HC as (b & Hb & Hr). exact (KB b a Hb Hr).
    - unfold PRELRO_LO in HC. lia.
  Qed.

  Lemma presS_monoG47 : forall F (W W' : Z -> Prop) (m m' : mem), presS F W m m' -> (forall a, W a -> W' a) -> presS F W' m m'.
  Proof using.
    intros F W W' m m' P H a Ha HC. apply P; [exact Ha|].
    unfold pclientS in *. destruct HC as [[H1 H2]|HC]; [left; split; [exact H1| intros X; apply H2, H, X]| right; exact HC].
  Qed.

  

  Lemma s47_tail47 :
    forall (F : actxS),
    forall (d : DS),
    forall (st : PState),
    forall (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    forall (sv : list word),
    forall (loc : list byte),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (m : mem),
    forall (AOK : @sactx_ok rc F),
    forall (c : vmc),
    forall (MC : @MemInvSc rc librep hp F d st m c),
    forall (DI : dinv d),
    forall (ROOM : arm_room d),
    forall (NB0 : @d_nbits bptr zt zobj d = 0),
    forall (LSV : @length word sv = 13%nat),
    forall (SV : rw_cells psegsS m (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (@map word cell C8 sv)),
    forall (LOC : rw_cells psegsS m (ac_sp F - S_DS_FRAME) [CB 232 loc]),
    forall (FRM : frm0 fc),
    forall (FSZ : (28 <= 47)%N → SysState.sysm_file_size (zt_sys (@d_t bptr zt zobj d)) <= SysState.FILE_MAX),
    forall (GR1 : 1 <= @d_steps bptr zt zobj d),
    forall (GR2 : ∀ (i : N) (g : GzStateS.gzst), (i < 16)%N → @h_p zobj (@nthN (handle zobj) i (@d_h bptr zt zobj d) (@h_empty zobj)) = @Some zobj (ZO_gz g) → GzBoundS.gz_runU (@d_steps bptr zt zobj d - 1) g),
    forall (XK : ExitKitP.exit_kitP m),
    forall (A16 : ac_sp F mod 16 = 0),
    forall (ALO : @ATOP rc <= ac_lo F),
    forall (ARS : ac_lo F + ARM_STACK_S <= ac_sp F - S_DS_FRAME),
    forall (ATR : ac_sp F + S_TR_FRAME <= ac_ab F),
    forall (AB47 : ac_ab F <= 2 ^ 47),
    forall (INB : @In block (ac_buf F) (ac_lb F)),
    forall (PKC : pk_cfg (ac_k F) = ac_cfg F),
    forall (AL : 140735332483072 <= @ATOP rc),
    forall (AR : 140735332483072 <= @ATOP rc <= 140737479966720),
    forall (slot : N),
    forall (e : handle zobj),
    forall (y13 y14 y15 y16 : word),
    forall (m2 : mem),
    let d2 : DS := @sd_pc bptr zt zobj d (if @d_pc bptr zt zobj d <? @d_fe bptr zt zobj d then @d_pc bptr zt zobj d + 1 else @d_pc bptr zt zobj d) in
    let c2 : vmc := set_pc c (if @d_pc bptr zt zobj d <? @d_fe bptr zt zobj d then @d_pc bptr zt zobj d + 1 else @d_pc bptr zt zobj d) in
    forall (MC2 : @MemInvSc rc librep hp F d2 st m2 c2),
    let pv : Z := @nthN Z slot (pws c) 0 in
    forall (A0R : 0 <= pv < 2 ^ 64),
    forall (SL : (slot < 16)%N),
    forall (EE : e = @nthN (handle zobj) slot (@d_h bptr zt zobj d) (@h_empty zobj)),
    forall (HK : @h_kind zobj e = K_GZ),
    forall (HPN : @h_p zobj e ≠ @None zobj),
    forall (HPA : hp (@h_p zobj e) pv),
    forall (P0 : 0 < pv),
    forall (MU2 : munch [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24)] m m2),
    forall (WM2 : wmono psegsS m m2),
    forall (PR2 : presS F (winVS F) m m2),
    forall (MF2 : mf 0 d d2),
    forall (DI2 : dinv d2),
    forall (SV2 : rw_cells psegsS m2 (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (@map word cell C8 sv)),
    forall (LOC2 : rw_cells psegsS m2 (ac_sp F - S_DS_FRAME) [CB 232 loc]),
    forall (FR0 : rw_cells psegsS m2 (ac_sp F - S_DS_FRAME) ([CB 232 loc] ++ @map word cell C8 sv)),
    forall (bs : list Z),
    forall (st1 : PState),
    forall (z0 z1 z2 za1 za2 za3 za4 za5 za6 za7 z3 z4 z5 z6 : word),
    forall (m1 : mem),
    forall (SO1 : ps_so st1 = ps_so st),
    forall (FRM1 : rw_cells psegsS m1 (ac_sp F - S_DS_FRAME) ([CB 232 loc] ++ @map word cell C8 sv)),
    forall (PR1 : presS F (winVS F) m2 m1),
    forall (RP1 : rpres (ac_lb F) (ac_sp F - S_DS_FRAME) (winVS F) m2 m1),
    let dt : DS := (Spec.ArmD.A26D.takeD 4096 d2).2 in
    forall (DK1 : PA_model.dkeep d2 dt),
    forall (MF1 : mf 0 d2 dt),
    forall (DIt : dinv dt),
    forall (p : bptr),
    forall (A : Z),
    forall (RBR : @rblock_range rc A (16 + @zlength Z bs)),
    forall (LIVE : @d_live bptr zt zobj dt + (16 + @zlength Z bs) <= 4194304),
    let dg : DS := @zinl_mallocO_r2.zgrant zt zobj dt p (16 + @zlength Z bs) in
    let cg : vmc := zinl_grantO_r2.zgrow_c (TakeModelS.take_vmc c2 (to_bytes (@d_prog bptr zt zobj d2)) (Z.of_N 4096)) A (16 + @zlength Z bs) in
    forall (MCG : @MemInvSc rc (LibRepGrant_r2.librepG librep) hp F dg st1 m1 cg),
    forall (CBS : rw_cells psegsS m1 (A + 16) [CB (@length Z bs) (@map Z byte (λ v : Z, Z_to_bv 8 v) bs)]),
    forall (BSL : 1 <= @zlength Z bs <= Z.of_N 4096 + 1),
    forall (BSB : @Forall Z (λ v : Z, 0 <= v < 256) bs),
    forall (BS0 : @In Z 0 bs),
    forall (LC1 : rw_cells psegsS m1 (ac_sp F - S_DS_FRAME) [CB 232 loc]),
    forall (SV1 : rw_cells psegsS m1 (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (@map word cell C8 sv)),
    forall (PRA1 : presS F (winArmS F) m m1),
    forall (MFt : mf (0 + 0) d dt),
    forall (RB1 : 0 < A),
    forall (RB2 : A mod 16 = 0),
    forall (RB3 : 0 <= 16 + @zlength Z bs),
    forall (RB4 : A + (16 + @zlength Z bs) <= @ATOP rc),
    forall (RB5 : A + (16 + @zlength Z bs) <= 65536 ∨ AddrPS.img_hi <= A),
    forall (BSL' : 1 <= @zlength Z bs <= 4097),
    forall (ZA : @d_arena bptr zt zobj dg = (p, 16 + @zlength Z bs) :: @d_arena bptr zt zobj dt),
    forall (ZH : @d_h bptr zt zobj dg = @d_h bptr zt zobj dt),
    forall (ZT : @d_t bptr zt zobj dg = @d_t bptr zt zobj dt),
    forall (ZB : @d_blocks bptr zt zobj dg = @d_blocks bptr zt zobj dt),
    forall (ZP : @d_prog bptr zt zobj dg = @d_prog bptr zt zobj dt),
    forall (ZC : @d_cfg bptr zt zobj dg = @d_cfg bptr zt zobj dt),
    forall (ZS32 : @d_sched32 bptr zt zobj dg = @d_sched32 bptr zt zobj dt),
    forall (ZN : @d_alloc_n bptr zt zobj dg = @d_alloc_n bptr zt zobj dt),
    forall (ZL : @d_live bptr zt zobj dg = @d_live bptr zt zobj dt + (16 + @zlength Z bs)),
    forall (ZPC : @d_pc bptr zt zobj dg = @d_pc bptr zt zobj dt),
    forall (ZFE : @d_fe bptr zt zobj dg = @d_fe bptr zt zobj dt),
    forall (ZOB : @d_out_bytes bptr zt zobj dg = @d_out_bytes bptr zt zobj dt),
    forall (ZR : @d_rng bptr zt zobj dg = @d_rng bptr zt zobj dt),
    forall (MC1 : @MemInvSc rc librep hp F dg st1 m1 cg),
    forall (DIg : dinv dg),
    forall (MFg : mf (0 + 0 + 0) d dg),
    forall (AFg : arm_frame d dg),
    forall (PNZ : pv ≠ 0),
    forall (PVE : pv = @nthN Z slot (pws c) 0),
    forall (KHt : @d_h bptr zt zobj dt = @d_h bptr zt zobj d2),
    forall (DH3 : @d_h bptr zt zobj dg = @d_h bptr zt zobj d),
    forall (PWS3 : pws cg = pws c),
    forall (LA3 LBL3 : list block),
    forall (WF3' : @vm_wf zt zobj dg),
    forall (HP3 : @RHEAP rc st1 (ac_lb F ++ LA3 ++ LBL3) m1),
    forall (LR3 : librep m1 dg (pws cg) LA3 LBL3),
    forall (KE : ∀ e : handle zobj, @In (handle zobj) e (@d_h bptr zt zobj dg) → (@h_kind zobj e = K_DEF ↔ ∃ (z : zstrm) (ds : deflate_state), @h_p zobj e = @Some zobj (ZO_def z ds)) ∧ (@h_kind zobj e = K_INF ↔ ∃ (z : zstrm) (st : inflate_state), @h_p zobj e = @Some zobj (ZO_inf z st)) ∧ (@h_kind zobj e = 0 → @h_p zobj e = @None zobj) ∧ (∃ pv : Z, hp (@h_p zobj e) pv ∧ 0 <= pv < 2 ^ 64) ∧ (@h_kind zobj e = K_RAW ↔ ∃ bs : list Z, @h_p zobj e = @Some zobj (ZO_raw bs)) ∧ (@h_kind zobj e = K_ZBUF ↔ ∃ bs : list Z, @h_p zobj e = @Some zobj (ZO_zbuf bs)) ∧ (@h_kind zobj e = K_GZ ↔ ∃ g : GzStateS.gzst, @h_p zobj e = @Some zobj (ZO_gz g)) ∧ (@h_kind zobj e = K_FD ↔ ∃ fd : Z, @h_p zobj e = @Some zobj (ZO_fd fd))),
    forall (KG : ∀ (i : N) (g : GzStateS.gzst), (i < 16)%N → @h_p zobj (@nthN (handle zobj) i (@d_h bptr zt zobj dg) (@h_empty zobj)) = @Some zobj (ZO_gz g) → GzStateP.gz_handle_inv psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC m1 (LibBlkMap.bmap (@d_blocks bptr zt zobj dg) LBL3) (@nthN Z i (pws cg) 0) g),
    forall (EIN : @In (handle zobj) e (@d_h bptr zt zobj dg)),
    forall (KGZ : @h_kind zobj e = K_GZ ↔ ∃ g : GzStateS.gzst, @h_p zobj e = @Some zobj (ZO_gz g)),
    forall (g : GzStateS.gzst),
    forall (HPG : @h_p zobj e = @Some zobj (ZO_gz g)),
    forall (HPG3 : @h_p zobj (@nthN (handle zobj) slot (@d_h bptr zt zobj dg) (@h_empty zobj)) = @Some zobj (ZO_gz g)),
    let str : list Z := GzPutArmsS.cstr_before_nul bs in
    forall (LA4' LBL4 : list block),
    forall (LR4 : librep m1 dg (pws cg) ((p, mv_arena cg, 16 + @zlength Z bs) :: LA4') LBL4),
    forall (MNL4 : @MemInvScNL rc hp F dg st1 m1 cg ((p, mv_arena cg, 16 + @zlength Z bs) :: LA4') LBL4 (Z_to_bv 64 (zt_errno (@d_t bptr zt zobj dg)))),
    forall (V4 : VAT psegsS m1 (ac_sp F + S_V_OFF) cg),
    forall (REL4 : @vm_rel zt zobj hp (ac_pay F) (ac_cfg F) dg cg),
    forall (WF4 : @vm_wf zt zobj dg),
    forall (HP4 : @RHEAP rc st1 (ac_lb F ++ ((p, mv_arena cg, 16 + @zlength Z bs) :: LA4') ++ LBL4) m1),
    forall (SCR4 : scratch_ok m1 dg ((p, mv_arena cg, 16 + @zlength Z bs) :: LA4')),
    forall (BRK4 : Malloc.c_brk (Malloc.s_ctx (ps_m st1)) ≠ Malloc.BrkUntried),
    forall (AEF4 : @aef_cells zt zobj psegsS PAEF_BLOCK PAEF_EXT m1 dg),
    forall (SO4 : stdout_file m1 (ps_so st1)),
    forall (PAY4 : bytes_at psegsS m1 (ac_pay F) (to_bytes (@d_prog bptr zt zobj dg))),
    forall (CFG4 : bytes_at psegsS m1 (ac_cfg F) (to_bytes (@d_cfg bptr zt zobj dg))),
    forall (B14 : blk_addr (ac_buf F) <= ac_cfg F),
    forall (B24 : ac_cfg F + @zlength Z (@d_cfg bptr zt zobj dg) <= ac_pay F),
    forall (B34 : ac_pay F + @zlength Z (@d_prog bptr zt zobj dg) <= blk_addr (ac_buf F) + blk_size (ac_buf F)),
    forall (ERR4 : rw_cells psegsS m1 RERRNO [C4 (Z_to_bv 64 (zt_errno (@d_t bptr zt zobj dg)))]),
    forall (SOP4 : stdout_ptr_cells m1),
    forall (PRE4 : prelro_cells0 m1),
    forall (SYS4 : TrampSysStmtS.sys_cells m1 (zt_sys (@d_t bptr zt zobj dg))),
    forall (SB4 : sbufs_cellsS m1),
    forall (MEMI4 : mem_inv psegsS m1),
    forall (ST4 : stk psegsS m1 (ac_lo F) (ac_sp F)),
    forall (AUX4 : @rauxv_ok rc m1 (ac_ab F)),
    forall (GZB4 : (∀ (i : N) (g : GzStateS.gzst), (i < 16)%N → @h_p zobj (@nthN (handle zobj) i (@d_h bptr zt zobj dg) (@h_empty zobj)) = @Some zobj (ZO_gz g) → GzBoundS.gz_runU (@d_steps bptr zt zobj dg) g) /\ ArmStmtS.astr_okS m1),
    forall (EA : mv_arena cg = A),
    let blk0 : block := ((p, A, 16 + @zlength Z bs) : block) in
    forall (KG4 : ∀ (i : N) (g : GzStateS.gzst), (i < 16)%N → @h_p zobj (@nthN (handle zobj) i (@d_h bptr zt zobj dg) (@h_empty zobj)) = @Some zobj (ZO_gz g) → GzStateP.gz_handle_inv psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC m1 (LibBlkMap.bmap (@d_blocks bptr zt zobj dg) LBL4) (@nthN Z i (pws cg) 0) g),
    forall (HINV4 : GzStateP.gz_handle_inv psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC m1 (LibBlkMap.bmap (@d_blocks bptr zt zobj dg) LBL4) pv g),
    forall (HPGd : @h_p zobj (@nthN (handle zobj) slot (@d_h bptr zt zobj d) (@h_empty zobj)) = @Some zobj (ZO_gz g)),
    forall (KTt : @d_t bptr zt zobj dt = @d_t bptr zt zobj d2),
    forall (KAt : @d_arena bptr zt zobj dt = @d_arena bptr zt zobj d2),
    forall (KBt : @d_blocks bptr zt zobj dt = @d_blocks bptr zt zobj d2),
    forall (KSt : @d_sched32 bptr zt zobj dt = @d_sched32 bptr zt zobj d2),
    forall (KNt : @d_alloc_n bptr zt zobj dt = @d_alloc_n bptr zt zobj d2),
    forall (KOBt : @d_out_bytes bptr zt zobj dt = @d_out_bytes bptr zt zobj d2),
    forall (DT2 : @d_t bptr zt zobj d2 = @d_t bptr zt zobj d),
    forall (DB2 : @d_blocks bptr zt zobj d2 = @d_blocks bptr zt zobj d),
    forall (DN2 : @d_alloc_n bptr zt zobj d2 = @d_alloc_n bptr zt zobj d),
    forall (DO2 : @d_out_bytes bptr zt zobj d2 = @d_out_bytes bptr zt zobj d),
    forall (DB3 : @d_blocks bptr zt zobj dg = @d_blocks bptr zt zobj d),
    forall (DN3 : @d_alloc_n bptr zt zobj dg = @d_alloc_n bptr zt zobj d),
    forall (DO3 : @d_out_bytes bptr zt zobj dg = @d_out_bytes bptr zt zobj d),
    forall (DS3 : @d_steps bptr zt zobj dg = @d_steps bptr zt zobj d),
    forall (PTR : 0 < pv ∧ pv mod 8 = 0),
    forall (ROOM4 : arm_room dg),
    forall (PERM4 : @Permutation N (@map (N * (bptr * Z)) N (@fst N (bptr * Z)) (@d_blocks bptr zt zobj dg)) (Spec.DslSpec.LibInvD.slots_blks (@d_h bptr zt zobj dg))),
    forall (LBLR4 : LibBlkMap.lbl_rel (@d_blocks bptr zt zobj dg) LBL4),
    forall (NDL4 : @List.NoDup bptr (@map block bptr blk_id LBL4)),
    forall (ND4 : @List.NoDup N (@map (N * (bptr * Z)) N (@fst N (bptr * Z)) (@d_blocks bptr zt zobj dg))),
    forall (GIH : GzStateP.gz_in_heap (LibBlkMap.bmap (@d_blocks bptr zt zobj dg) LBL4) g ([] ++ LBL4)),
    forall (SPR : ac_lo F + (GzPutStmtPS.GZPUTS_STACK_S GzWriteDS.GZERROR_DEPTH_P 0) <= ac_sp F - S_DS_FRAME),
    forall (SP16 : (ac_sp F - S_DS_FRAME) mod 16 = 0),
    forall (RUNg : GzBoundS.gz_runU (@d_steps bptr zt zobj d - 1) g),
    forall (STP4 : 0 <= @d_steps bptr zt zobj dg <= @d_budget bptr zt zobj dg),
    forall (BUD4 : 0 <= @d_budget bptr zt zobj dg <= @d_step_max bptr zt zobj dg),
    forall (SMX4 : @d_step_max bptr zt zobj dg = 1024 ∨ @d_step_max bptr zt zobj dg = 4096 ∨ @d_step_max bptr zt zobj dg = 16384 ∨ @d_step_max bptr zt zobj dg = 65536),
    forall (SUM62 : GzBoundS.gz_sum g < 2 ^ 62),
    forall (rest : list Z),
    forall (BSE : bs = GzPutArmsS.cstr_before_nul bs ++ 0 :: rest),
    forall (STRB : @Forall Z (λ v : Z, 0 < v < 256) str),
    forall (STRL : (@length Z str + 1 ≤ @length Z bs)%nat),
    forall (BLS : GzWrite_m.byte_list str),
    forall (SLEN : Z.of_nat (@length Z str) + 1 <= @zlength Z bs),
    forall (BYS : bytes_at psegsS m1 (A + 16) (@map Z byte (Z_to_bv 8) (str ++ [0]))),
    forall (SR : 0 < A + 16 ∧ A + 16 + Z.of_nat (@length Z str) + 1 <= A + 16 + @zlength Z bs < 2 ^ 64),
    forall (INB0 : @In block blk0 ((ac_lb F ++ blk0 :: LA4') ++ LBL4)),
    forall (INH0 : @In block blk0 (ac_lb F ++ (blk0 :: LA4') ++ LBL4)),
    forall (RX0 : ∀ x : Z, A + 16 <= x < A + 16 + Z.of_nat (@length Z str) + 1 → blk_addr blk0 <= x < blk_addr blk0 + blk_size blk0),
    forall (XS0 : ∀ x : Z, A + 16 <= x < A + 16 + Z.of_nat (@length Z str) + 1 → ¬ GzCallP.gz_xsys AddrPS.d_fabsent SchedRepS.sched_fpS (Z_to_bv 64 RATP) x),
    forall (XIN : ∀ a : Z, GzStateP.gzfp (LibBlkMap.bmap (@d_blocks bptr zt zobj dg) LBL4) pv g a → in_block LBL4 a),
    forall (NOTFP : ∀ x : Z, A + 16 <= x < A + 16 + Z.of_nat (@length Z str) + 1 → ¬ GzStateP.gzfp (LibBlkMap.bmap (@d_blocks bptr zt zobj dg) LBL4) pv g x),
    forall (WOKW : GzStateS.gz_mode g = GzStateS.GZ_WRITE → GzWriteRun.gz_wokw g),
    forall (RUNS : @GzRunS.gz_runS (Z * GzStateS.gzst) 8 8 ZHooksD.G0 (λ hk : ZHooksS.gzhooks ZHooksS.zgS, @GzPut_m.gzputs_m ZHooksS.zgS hk g (A + 16) str) (GzStateS.gz_blks g) (λ (r : Z * GzStateS.gzst) (kept : list N), (GzStateS.gz_mode g = GzStateS.GZ_WRITE → GzWriteRun.wrel g r kept) ∧ (GzStateS.gz_mode g ≠ GzStateS.GZ_WRITE → r = (-1, g) ∧ @Permutation N (GzStateS.gz_blks g) kept) ∧ (r.1 = -1 ∨ 0 <= r.1 <= GzWrite_m.zlen str) ∧ (GzStateS.gz_posbound g → GzStateS.gz_u32 (GzStateS.gz_have g) → GzStateS.gz_pos g + GzStateS.gz_skip g + GzStateS.gz_have g + GzWrite_m.zlen str <= GzStateS.GZ_OFF_MAX → GzStateS.gz_posbound r.2))),
    forall (RUNL : @GzRunFacts.gz_runL (Z * GzStateS.gzst) 8 8 ZHooksD.G0 (λ hk : ZHooksS.gzhooks ZHooksS.zgS, @GzPut_m.gzputs_m ZHooksS.zgS hk g (A + 16) str) (GzStateS.gz_blks g) (λ (r : Z * GzStateS.gzst) (kept : list N), (GzStateS.gz_mode g = GzStateS.GZ_WRITE → GzWriteRun.wrel g r kept) ∧ (GzStateS.gz_mode g ≠ GzStateS.GZ_WRITE → r = (-1, g) ∧ @Permutation N (GzStateS.gz_blks g) kept) ∧ (r.1 = -1 ∨ 0 <= r.1 <= GzWrite_m.zlen str) ∧ (GzStateS.gz_posbound g → GzStateS.gz_u32 (GzStateS.gz_have g) → GzStateS.gz_pos g + GzStateS.gz_skip g + GzStateS.gz_have g + GzWrite_m.zlen str <= GzStateS.GZ_OFF_MAX → GzStateS.gz_posbound r.2))),
    forall (SWF4 : SysState.sys_wf (zt_sys (@d_t bptr zt zobj dg))),
    forall (a0' : Z * GzStateS.gzst),
    forall (gh' : ZHooksS.zgS),
    forall (EQR : @GzPut_m.gzputs_m ZHooksS.zgS (ZHooksS.hooksS ZHooksD.G0) g (A + 16) str (@ZHooksS.gs0 bptr dg) = @Prog.MRet (Z * GzStateS.gzst * ZHooksS.zgS) (a0', gh')),
    forall (S32R : ZHooksS.gs_sched32 gh' = ZHooksS.gs_sched32 (@ZHooksS.gs0 bptr dg)),
    forall (CFGR : ZHooksS.gs_cfg gh' = ZHooksS.gs_cfg (@ZHooksS.gs0 bptr dg)),
    forall (EVR : GzRunS.gz_events_ok (ZHooksS.gs_tick (@ZHooksS.gs0 bptr dg)) (GzStateS.gz_blks g) [] (@rev ZHooksD.zev (ZHooksS.gs_log gh'))),
    forall (TKR : ZHooksS.gs_tick gh' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks (GzRunS.gz_ntick (ZHooksS.gs_log gh')) (ZHooksS.gs_tick (@ZHooksS.gs0 bptr dg))),
    forall (NTR : Z.of_nat (GzRunS.gz_ntick (ZHooksS.gs_log gh')) <= 8),
    forall (RQR : @Forall ZHooksD.zev OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.req_okT (ZHooksS.gs_log gh')),
    forall (PKR : GzRunS.gz_peak 0 (@rev ZHooksD.zev (ZHooksS.gs_log gh')) <= 8),
    forall (SWR : SysState.sys_wf (ZHooksS.gs_sys gh')),
    forall (RR : (GzStateS.gz_mode g = GzStateS.GZ_WRITE → GzWriteRun.wrel g a0' (GzRunS.gz_kept (GzStateS.gz_blks g) (@rev ZHooksD.zev (ZHooksS.gs_log gh')))) ∧ (GzStateS.gz_mode g ≠ GzStateS.GZ_WRITE → a0' = (-1, g) ∧ @Permutation N (GzStateS.gz_blks g) (GzRunS.gz_kept (GzStateS.gz_blks g) (@rev ZHooksD.zev (ZHooksS.gs_log gh')))) ∧ (a0'.1 = -1 ∨ 0 <= a0'.1 <= GzWrite_m.zlen str) ∧ (GzStateS.gz_posbound g → GzStateS.gz_u32 (GzStateS.gz_have g) → GzStateS.gz_pos g + GzStateS.gz_skip g + GzStateS.gz_have g + GzWrite_m.zlen str <= GzStateS.GZ_OFF_MAX → GzStateS.gz_posbound a0'.2)),
    forall (AN4 : 0 <= @d_alloc_n bptr zt zobj dg < 2 ^ 31),
    forall (r : Z),
    forall (g' : GzStateS.gzst),
    forall (d5 : DS),
    forall (st5 : PState),
    forall (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 : word),
    forall (F5 : bvmap 5 word),
    forall (fc5 : bv 32),
    forall (m5 : mem),
    forall (LBL5 : list block),
    forall (POST5 : GzCallP.gz_call_post psegsS AddrPS.d_fabsent (@RHEAP rc) rpres LibBlkMap.lbl_rel (@SchedRepS.sched_repS zt zobj) SchedRepS.sched_fpS (@rauxv_ok rc) (Z_to_bv 64 (ac_sp F - S_DS_FRAME)) (wz RATP) (ac_lb F ++ blk0 :: LA4') LBL4 (GzStateP.gzfp (LibBlkMap.bmap (@d_blocks bptr zt zobj dg) LBL4) pv g) (ac_lo F) m1 st5 d5 m5 LBL5 fc5 (ac_ab F)),
    forall (LKEEP5 : GzCallP.gz_lkeep LibBlkMap.bmap dg d5 LBL4 LBL5),
    forall (GZR5 : GzStateP.gzrep psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m5 (LibBlkMap.bmap (@d_blocks bptr zt zobj d5) LBL5) pv g'),
    forall (GIH5 : GzStateP.gz_in_heap (LibBlkMap.bmap (@d_blocks bptr zt zobj d5) LBL5) g' LBL5),
    forall (HW5 : GzStateS.gz_mode g' = GzStateS.GZ_WRITE → GzStateS.gz_have g' = 0 ∧ GzCallP.gz_whinv psegsS m5 (LibBlkMap.bmap (@d_blocks bptr zt zobj d5) LBL5) pv g'),
    forall (HR5 : GzStateS.gz_mode g' = GzStateS.GZ_READ → GzReadM.gz_rhinv g'),
    forall (RF5 : ZliftSRefileP.gz_refile_facts dg d5 slot g g' 8),
    forall (EA5 : (r, g') = a0'),
    forall (ZX5 : ZliftSExitP.zexit_shape dg d5),
    forall (AN5 : @d_alloc_n bptr zt zobj d5 = ZHooksS.gs_tick gh'),
    forall (SO5 : ps_so st5 = ps_so st1),
    forall (ZE5 : zt_errno (@d_t bptr zt zobj d5) = ZHooksS.gs_errno gh'),
    forall (pa7 ma7 ia7 oa7 nx7 st7 jk7 hw7 ef7 rs7 fn7 ni7 no7 ao7 : Z),
    forall (pd17 pd27 zr17 zr27 : list byte),
    forall (BI4 : GzStateP.blk_is (LibBlkMap.bmap (@d_blocks bptr zt zobj dg) LBL4) (GzStateS.gz_self g) pv 248),
    forall (RG4 : GzStateS.gz_ranges g),
    forall (EQ5 : @GzPut_m.gzputs_m ZHooksS.zgS (ZHooksS.hooksS ZHooksD.G0) g (A + 16) str (@ZHooksS.gs0 bptr dg) = @Prog.MRet (Z * GzStateS.gzst * ZHooksS.zgS) (r, g', gh')),
    forall (LOWg' : GzBoundS.gz_lowU g'),
    forall (SUMg' : GzBoundS.gz_sum g' <= GzBoundS.gz_sum g + GzWriteGrowth.gzwrite_inc (GzWrite_m.zlen str)),
    forall (MODEg' : GzStateS.gz_mode g' = GzStateS.gz_mode g),
    forall (HR5' : GzStateS.gz_mode g' = GzStateS.GZ_READ → GzRepsC.gz_rhinvC m5 (LibBlkMap.bmap (@d_blocks bptr zt zobj d5) LBL5) pv g'),
    forall (AN59 : @d_alloc_n bptr zt zobj dg <= @d_alloc_n bptr zt zobj d5 <= @d_alloc_n bptr zt zobj dg + 8 ∧ @d_alloc_n bptr zt zobj d5 < 2 ^ 31),
    forall (AN5R : 0 <= @d_alloc_n bptr zt zobj d5 < 2 ^ 31),
    forall (RP5 : rpres ((ac_lb F ++ blk0 :: LA4') ++ LBL4) (@bv_unsigned 64 (Z_to_bv 64 (ac_sp F - S_DS_FRAME))) (λ a : Z, GzStateP.gzfp (LibBlkMap.bmap (@d_blocks bptr zt zobj dg) LBL4) pv g a ∨ GzCallP.gz_xsys AddrPS.d_fabsent SchedRepS.sched_fpS (wz RATP) a) m1 m5),
    forall (BYS5 : bytes_at psegsS m5 (A + 16) (@map Z byte (Z_to_bv 8) str ++ [Z_to_bv 8 0])),
    forall (MNL5 : @MemInvScNL rc hp F d5 st5 m5 cg (blk0 :: LA4') LBL5 (Z_to_bv 64 (zt_errno (@d_t bptr zt zobj d5)))),
    forall (PRS5 : presS F (winArmS F) m1 m5),
    forall (MAG5 : DrvAgree.magree psegsS (λ a : Z, ac_sp F - S_DS_FRAME <= a) m1 m5),
    forall (FRM5 : frm0 fc5),
    forall (NDB5 : @List.NoDup N (@map (N * (bptr * Z)) N (@fst N (bptr * Z)) (@d_blocks bptr zt zobj d5))),
    forall (IDS5 : ids_ok (@d_blocks bptr zt zobj d5) (@d_alloc_n bptr zt zobj d5)),
    forall (V5 : VAT psegsS m5 (ac_sp F + S_V_OFF) cg),
    forall (REL5 : @vm_rel zt zobj hp (ac_pay F) (ac_cfg F) d5 cg),
    forall (WF5 : @vm_wf zt zobj d5),
    forall (CH5 : arena_chain psegsS m5 (mv_arena cg) (@d_arena bptr zt zobj d5) (blk0 :: LA4')),
    forall (SCR5 : scratch_ok m5 d5 (blk0 :: LA4')),
    forall (HP5 : @RHEAP rc st5 (ac_lb F ++ (blk0 :: LA4') ++ LBL5) m5),
    forall (BRK5 : Malloc.c_brk (Malloc.s_ctx (ps_m st5)) ≠ Malloc.BrkUntried),
    forall (AEF5 : @aef_cells zt zobj psegsS PAEF_BLOCK PAEF_EXT m5 d5),
    forall (SO5' : stdout_file m5 (ps_so st5)),
    forall (PAY5 : bytes_at psegsS m5 (ac_pay F) (to_bytes (@d_prog bptr zt zobj d5))),
    forall (CFG5 : bytes_at psegsS m5 (ac_cfg F) (to_bytes (@d_cfg bptr zt zobj d5))),
    forall (B15 : blk_addr (ac_buf F) <= ac_cfg F),
    forall (B25 : ac_cfg F + @zlength Z (@d_cfg bptr zt zobj d5) <= ac_pay F),
    forall (B35 : ac_pay F + @zlength Z (@d_prog bptr zt zobj d5) <= blk_addr (ac_buf F) + blk_size (ac_buf F)),
    forall (ERR5 : rw_cells psegsS m5 RERRNO [C4 (Z_to_bv 64 (zt_errno (@d_t bptr zt zobj d5)))]),
    forall (SOP5 : stdout_ptr_cells m5),
    forall (PRE5 : prelro_cells0 m5),
    forall (SYS5 : TrampSysStmtS.sys_cells m5 (zt_sys (@d_t bptr zt zobj d5))),
    forall (SB5 : sbufs_cellsS m5),
    forall (MEMI5 : mem_inv psegsS m5),
    forall (ST5 : stk psegsS m5 (ac_lo F) (ac_sp F)),
    forall (AUX5 : @rauxv_ok rc m5 (ac_ab F)),
    forall (GZB5 : (∀ (i : N) (g : GzStateS.gzst), (i < 16)%N → @h_p zobj (@nthN (handle zobj) i (@d_h bptr zt zobj d5) (@h_empty zobj)) = @Some zobj (ZO_gz g) → GzBoundS.gz_runU (@d_steps bptr zt zobj d5) g) /\ ArmStmtS.astr_okS m5),
    let d6 : DS := @sd_h bptr zt zobj d5 (@set_nthN (handle zobj) slot (@d_h bptr zt zobj d5) {| h_kind := K_GZ; h_p := @Some zobj (ZO_gz g'); h_n := @h_n zobj e |}) in
    forall (LOC5 : rw_cells psegsS m5 (ac_sp F - S_DS_FRAME) [CB 232 loc]),
    forall (HINV5 : GzStateP.gz_handle_inv psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC m5 (LibBlkMap.bmap (@d_blocks bptr zt zobj d5) LBL5) pv g'),
    forall (msg : Z),
    forall (GEC5 : GzqLeaf.gzerror_cells psegsS m5 pv (GzStateS.gz_mode g') (GzStateS.gz_err g') msg),
    forall (MODE5 : GzqLeaf.gz_mode_ok (GzStateS.gz_mode g') = true),
    forall (PHI : pv + 248 <= ac_sp F - S_DS_FRAME + 112),
    forall (slk : list byte),
    forall (BSL5 : bytes_at psegsS m5 (A + 16) (@map Z byte (Z_to_bv 8) str ++ Z_to_bv 8 0 :: slk)),
    forall (LSL5 : - (A + 16 + Z.of_nat (@length byte (@map Z byte (Z_to_bv 8) str)) + 1) mod 8 <= Z.of_nat (@length byte slk)),
    forall (UA : @bv_unsigned 64 (Z_to_bv 64 (A + 16)) = A + 16),
    forall (u0 u1 u2 ua1 ua2 ua3 ua4 ua5 ua6 ua7 u3 u4 u5 u6 : word),
    forall (m5s : mem),
    forall (MUS : munch [] m5 m5s),
    forall (WMS : wmono psegsS m5 m5s),
    forall (MIS : mem_inv psegsS m5s),
    forall (BYS6 : bytes_at psegsS m5s (@bv_unsigned 64 (Z_to_bv 64 (A + 16))) (@map Z byte (Z_to_bv 8) str ++ Z_to_bv 8 0 :: slk)),
    @implM PState psegsS (Z * DS) ((@znote PState bptr ps_so set_so_ps (s (String.String (Ascii.Ascii true true true false false true true false) (String.String (Ascii.Ascii false true false true true true true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii true false true false true true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii true true false false true true true false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))))))))) ++ udecZ (Z.of_nat (@length Z str)) ++ s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))) ++ sdecZ r ++ s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))) ++ sdecZ (GzPutArmsS.gz_errS g') ++ [10]);;; @ret PState bptr zt zobj Z (if r <? 0 then DSL_LIBERR else DSL_OK)) d6) st5 (@arm_postS rc librep hp F 47 d m sv (wz (ac_gp F)) (wz RATP)) (MS (mkR (Z_to_bv 64 S47_RET_STRLEN) (Z_to_bv 64 (ac_sp F - S_DS_FRAME)) (Z_to_bv 64 (ac_gp F)) (wz RATP) u0 u1 u2 (Z_to_bv 64 (ac_sp F + S_V_OFF)) (Z_to_bv 64 r) (Z_to_bv 64 (Z.of_nat (@length Z str))) ua1 ua2 ua3 ua4 ua5 ua6 ua7 (Z_to_bv 64 pv) (Z_to_bv 64 (A + 16)) s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6) F5 (Z_to_bv 64 S47_RET_STRLEN) fc5 (@None word) m5s (seg_rom psegsS)).
  Proof using GZPUTS HGET0 LR_ARENA LR_BLKS LR_FRAME LR_HP_NZ LR_HP_SOME LR_KINDS LR_REFILE_GZ LR_VM LR_ZTINV NOTE Z47S.
    intros F d st ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m AOK c MC DI ROOM NB0 LSV SV LOC FRM FSZ GR1 GR2 XK A16 ALO ARS ATR AB47 INB PKC AL AR slot e y13 y14 y15 y16 m2 d2 c2 MC2 pv A0R SL EE HK HPN HPA P0 MU2 WM2 PR2 MF2 DI2 SV2 LOC2 FR0 bs st1 z0 z1 z2 za1 za2 za3 za4 za5 za6 za7 z3 z4 z5 z6 m1 SO1 FRM1 PR1 RP1 dt DK1 MF1 DIt p A RBR LIVE dg cg MCG CBS BSL BSB BS0 LC1 SV1 PRA1 MFt RB1 RB2 RB3 RB4 RB5 BSL' ZA ZH ZT ZB ZP ZC ZS32 ZN ZL ZPC ZFE ZOB ZR MC1 DIg MFg AFg PNZ PVE KHt DH3 PWS3 LA3 LBL3 WF3' HP3 LR3 KE KG EIN KGZ g HPG HPG3 str LA4' LBL4 LR4 MNL4 V4 REL4 WF4 HP4 SCR4 BRK4 AEF4 SO4 PAY4 CFG4 B14 B24 B34 ERR4 SOP4 PRE4 SYS4 SB4 MEMI4 ST4 AUX4 GZB4 EA blk0 KG4 HINV4 HPGd KTt KAt KBt KSt KNt KOBt DT2 DB2 DN2 DO2 DB3 DN3 DO3 DS3 PTR ROOM4 PERM4 LBLR4 NDL4 ND4 GIH SPR SP16 RUNg STP4 BUD4 SMX4 SUM62 rest BSE STRB STRL BLS SLEN BYS SR INB0 INH0 RX0 XS0 XIN NOTFP WOKW RUNS RUNL SWF4 a0' gh' EQR S32R CFGR EVR TKR NTR RQR PKR SWR RR AN4 r g' d5 st5 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 F5 fc5 m5 LBL5 POST5 LKEEP5 GZR5 GIH5 HW5 HR5 RF5 EA5 ZX5 AN5 SO5 ZE5 pa7 ma7 ia7 oa7 nx7 st7 jk7 hw7 ef7 rs7 fn7 ni7 no7 ao7 pd17 pd27 zr17 zr27 BI4 RG4 EQ5 LOWg' SUMg' MODEg' HR5' AN59 AN5R RP5 BYS5 MNL5 PRS5 MAG5 FRM5 NDB5 IDS5 V5 REL5 WF5 CH5 SCR5 HP5 BRK5 AEF5 SO5' PAY5 CFG5 B15 B25 B35 ERR5 SOP5 PRE5 SYS5 SB5 MEMI5 ST5 AUX5 GZB5 d6 LOC5 HINV5 msg GEC5 MODE5 PHI slk BSL5 LSL5 UA u0 u1 u2 ua1 ua2 ua3 ua4 ua5 ua6 ua7 u3 u4 u5 u6 m5s MUS WMS MIS BYS6.
     
    assert (LOC5s : rw_cells psegsS m5s (ac_sp F - S_DS_FRAME) [CB 232 loc]).
    { eapply (rw_cells_transport psegsS); [exact LOC5| exact MUS| exact WMS| cbn; exact I]. }
    destruct (locals_C4_47 psegsS m5s _ loc LOC5s) as (lx & ly & lw & Llx & Lly & SPL5).
    assert (CW5 : rw_cells psegsS m5s (ac_sp F - S_DS_FRAME + 112) [C4 lw]).
    { pose proof (GzqRepCellsP.rw_cells_slice psegsS m5s _ _ 1 1 SPL5) as X. cbn in X. exact X. }
     
    apply PA_fr_lib.implM_prefix'.
    eapply (ss47_s4 _ (ac_sp F - S_DS_FRAME) _ _ lw m5s F5 fc5); [exact MIS| exact CW5|].
    intros m6 CW6 MU6 WM6 MI6.
    assert (MU56 : munch [(ac_sp F - S_DS_FRAME + 112, ac_sp F - S_DS_FRAME + 116)] m5 m6).
    { eapply munch_trans; [| exact MU6]. eapply munch_weaken; [| exact MUS]. intros x _. exact I. }
    assert (WM56 : wmono psegsS m5 m6) by (eapply wmono_trans; [exact WMS| exact WM6]).
    assert (GEC6 : GzqLeaf.gzerror_cells psegsS m6 pv (GzStateS.gz_mode g') (GzStateS.gz_err g') msg).
    { destruct GEC5 as (G1 & G2 & G3 & G4 & G5 & C1 & C2 & C3).
      split; [exact G1|]. split; [exact G2|]. split; [exact G3|]. split; [exact G4|]. split; [exact G5|].
      split; [eapply (rw_cells_transport psegsS); [exact C1| exact MU56| exact WM56| cbn [disjoint_from cells_size csize]; lia]|].
      split; [eapply (rw_cells_transport psegsS); [exact C2| exact MU56| exact WM56| cbn [disjoint_from cells_size csize]; lia]|].
      eapply (rw_cells_transport psegsS); [exact C3| exact MU56| exact WM56| cbn [disjoint_from cells_size csize]; lia]. }
    eapply (GzqLeafPf.gzerror_stmtPS_proof _ pv (ac_sp F - S_DS_FRAME + 112) (GzStateS.gz_mode g') (GzStateS.gz_err g') msg
              m6 F5 fc5).
    { exact MI6. }
    { right. exact GEC6. }
    { right. pose proof (@ATOP_range rc) as AR'. unfold ATOP_MIN, ATOP_MAX in AR'.
      split; [first [ (clear - ALO ARS AL AR ATR AB47 A16; unfold ARM_STACK_S, S_DS_FRAME in *; lia) | (unfold ARM_STACK_S, S_DS_FRAME in *; lia) ]|].
      split; [first [ (clear - ALO ARS AL AR ATR AB47 A16 AR'; unfold S_DS_FRAME, S_TR_FRAME in *; lia) | (unfold S_DS_FRAME, S_TR_FRAME in *; lia) ]|].
      split; [exists (Z_to_bv 64 0); exact CW6| right; first [ (clear - ALO ARS AL AR ATR AB47 A16 AR'; lia) | lia ] ]. }
    { intros e11 e12 e13 NS. exfalso. unfold GzqLeaf.gzerror_stores in NS. rewrite MODE5 in NS.
      rewrite (proj2 (Z.eqb_neq pv 0)) in NS by (clear - PTR; lia).
      rewrite (proj2 (Z.eqb_neq (ac_sp F - S_DS_FRAME + 112) 0)) in NS
        by first [ (clear - ALO ARS AL AR ATR AB47 A16; unfold ARM_STACK_S, S_DS_FRAME in *; lia) | (unfold ARM_STACK_S, S_DS_FRAME in *; lia) ].
      cbn in NS. discriminate NS. }
    intros m7 e11 e12 e13 STO CE7 MU7 WM7 MI7.
     
    rewrite (ret_pc_even S47_RET_GZERR) by (unfold S47_RET_GZERR; cbn; lia).
    pose proof GEC6 as (_ & _ & _ & ER6 & _). unfold GzStateS.gz_s32 in ER6.
    eapply (ss47_s5 _ (ac_sp F - S_DS_FRAME) (GzStateS.gz_err g')); [exact ER6| exact MI7| exact CE7|].
    apply evt_done.
     
    assert (MCI7 : MemInvSc librep hp F d6 st5 m7 cg).
    { destruct (zlift_exit_fields47 dg d5 ZX5) as (XH5 & XA5 & XS5 & XT5).
      pose proof RF5 as RF5c. destruct RF5 as (FR6 & nb & FINC & DB5 & DH5r & PERM6 & NDB5r & NBF).
      pose proof POST5 as ((_ & _ & _ & _ & LBR5 & _) & _).
      assert (NDL5 : List.NoDup (map blk_id LBL5)).
      { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP5) as ND. rewrite !map_app in ND.
        apply NoDup_app_remove_l in ND. apply NoDup_app_remove_l in ND. exact ND. }
      assert (LKEEP : ZliftSRefileP.gz_lkeep dg d5 LBL4 LBL5) by exact LKEEP5.
      destruct (ZliftSRefileP.refile_lbl dg d5 FR6 nb LBL4 LBL5 DB5 LBLR4 LBR5 ND4 NDB5r NDL5 LKEEP) as (NL & ELBL & LRNL).
      destruct (GzRefileMachS.refile_mach hp F dg d5 st1 st5 m1 m5 cg (blk0 :: LA4') LBL4 LBL5 (ac_sp F - S_DS_FRAME) fc5
                  slot g g' 8 AOK ltac:(unfold GzArmCallP.gzarm_sp; unfold ARM_STACK_S, S_DS_FRAME in *; lia) MNL4 POST5
                  SL HPG3 BI4 PERM4 ND4 LBLR4 RF5c) as (M2 & M3).
      assert (DH6 : d_h d6 = set_nthN slot (d_h dg)
                      {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n (nthN slot (d_h dg) h_empty) |}).
      { change (d_h d6) with (set_nthN slot (d_h d5) {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n e |}).
        rewrite XH5, DH3, <- EE. reflexivity. }
      assert (LR6 : librep m5 d6 (pws cg) (blk0 :: LA4') LBL5).
      { pose proof (LR_ZTINV _ _ _ _ _ LR4) as ZTI4.
        first [ pose proof ZTI4 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & GSM4 & ER4)
                  | pose proof ZTI4 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & GSM4) ].
        eapply (LR_REFILE_GZ m1 m5 dg d6 (pws cg) (blk0 :: LA4') LBL4 LBL5 slot g g' (DslZlibS.zt_sys (d_t d5))
                  (DslZlibS.zt_errno (d_t d5)) FR6 nb NL);
          [ exact LR4 | exact SL | exact HPG3 | exact DH6 | exact XT5 | exact XA5 | exact FINC | exact DB5 | exact ELBL
          | exact LRNL | exact ND4 | exact NDB5r | (rewrite DH6; exact PERM6) | idtac | exact HINV5 | exact M2
          | exact M3 ].
        eapply (ztinv_refile47u dg d6 slot _ (DslZlibS.zt_sys (d_t d5)) (DslZlibS.zt_errno (d_t d5)) ZTI4 XT5 DH6).
        1: intros z ds E; cbn in E; discriminate E.
        1: intros z s0 E; cbn in E; discriminate E.
        1: intros g0 E; cbn in E; injection E as <-; cbn [h_n]; rewrite MODEg', DH3, <- EE; exact (GSM4 e g EIN HPG).
         
        all: refine (eq_ind_r GzRdErrno.erange (GzWrErrno.gzputs_m_errno ZHooksD.G0 _ _ _ (ZHooksS.gs0 dg) _ gh' _ EQR) ZE5);
             exact ER4. }
      assert (E5x : nth (N.to_nat slot) (d_h d5) h_empty = e).
      { rewrite XH5, DH3, <- nthN_nth. symmetry. exact EE. }
      assert (HS6 : hs_rel hp (set_nthN slot (d_h d5) {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n e |})
                      (mv_h cg)).
      { assert (HS5 : hs_rel hp (d_h d5) (mv_h cg)) by (clear - REL5; unfold vm_rel in REL5; tauto).
        rewrite set_nthN_set_nth. apply (hs_rel_set_nth47 hp _ _ _ _ h_empty HS5).
        rewrite E5x. intros [[k p0] n] (Hk & Hp & Hr & Hn). unfold h_rel. cbn [h_kind h_p h_n].
        rewrite HPG in Hp. pose proof (LR_HP_NZ _ _ Hp) as PNZ7.
        split; [rewrite Hk; exact HK|]. split; [apply LR_HP_SOME; lia|]. split; [exact Hr | exact Hn]. }
      assert (WF6 : vm_wf d6).
      { apply vm_wf_sd_h47;
          [exact WF5 | rewrite set_nthN_set_nth, set_nth_length47; exact (vw_h_len _ WF5) |].
        pose proof (vw_h _ WF5) as FH5. rewrite set_nthN_set_nth. apply Forall_forall. intros x Hx.
        destruct (In_set_nth47 _ _ _ _ Hx) as [->|Hx'].
        - assert (EIN5 : In e (d_h d5)) by (rewrite XH5; exact EIN).
          pose proof (proj1 (Forall_forall _ _) FH5 e EIN5) as (K1 & N1). cbn [h_kind h_n]. rewrite <- HK.
          split; [exact K1 | exact N1].
        - exact (proj1 (Forall_forall _ _) FH5 x Hx'). }
      assert (REL6 : vm_rel hp (ac_pay F) (ac_cfg F) d6 cg) by (apply vm_rel_sd_h47; [exact REL5 | exact HS6]).
      assert (GZB6 : forall i g0, (i < 16)%N -> h_p (nthN i (d_h d6) h_empty) = Some (ZO_gz g0) ->
                       GzBoundS.gz_runU (d_steps d6) g0).
      { intros i g0 Hi Hg. change (d_steps d6) with (d_steps d5).
        change (d_h d6) with (set_nthN slot (d_h d5) {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n e |}) in Hg.
        rewrite nthN_nth, set_nthN_set_nth in Hg.
        destruct (N.eq_dec i slot) as [->|NEi].
        - rewrite nth_set_nth_same in Hg by (rewrite (vw_h_len _ WF5); lia).
          cbn in Hg. injection Hg as <-. rewrite XS5, DS3.
          replace (d_steps d) with (d_steps d - 1 + 1) by lia.
          apply (GzBoundS_proof.gz_runU_step (d_steps d - 1) g g'); [lia| exact RUNg| exact LOWg'|].
          unfold GzBoundS.GZ_STEP. unfold GzWriteGrowth.gzwrite_inc, GzWrite_m.zlen in SUMg'.
          rewrite (proj2 (Z.ltb_lt _ _)) in SUMg' by (clear - SLEN BSL'; lia). clear - SUMg' SLEN BSL'; lia.
        - rewrite nth_set_nth_other in Hg by (clear - NEi; lia).
          rewrite <- nthN_nth in Hg. exact (proj1 GZB5 i g0 Hi Hg). }
      assert (MNL6 : MemInvScNL hp F d6 st5 m5 cg (blk0 :: LA4') LBL5 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d6)))).
      { split; [exact V5|]. split; [exact REL6|]. split; [exact WF6|]. split; [exact CH5|]. split; [exact SCR5|].
        split; [exact HP5|]. split; [exact BRK5|]. split; [exact AEF5|]. split; [exact SO5'|]. split; [exact PAY5|].
        split; [exact CFG5|]. split; [exact B15|]. split; [exact B25|]. split; [exact B35|]. split; [exact ERR5|].
        split; [exact SOP5|]. split; [exact PRE5|]. split; [exact SYS5|]. split; [exact SB5|]. split; [exact MEMI5|].
        split; [exact ST5|]. split; [exact AUX5 | exact (conj GZB6 (proj2 GZB5))]. }
      assert (MCI5 : MemInvSc librep hp F d6 st5 m5 cg).
      { apply (proj2 (MemInvSc_NL librep hp F d6 st5 m5 cg)). exists (blk0 :: LA4'), LBL5. split; [exact MNL6 | exact LR6]. }
      replace (ac_sp F - S_DS_FRAME + 112 + 4) with (ac_sp F - S_DS_FRAME + 116) in MU7 by lia.
      assert (MU57 : munch [(ac_sp F - S_DS_FRAME + 112, ac_sp F - S_DS_FRAME + 116)] m5 m7)
        by (eapply munch_trans; [exact MU56 | exact MU7]).
      assert (WM57 : wmono psegsS m5 m7) by (eapply wmono_trans; [exact WM56 | exact WM7]).
      assert (ST7 : stk psegsS m7 (ac_lo F) (ac_sp F)).
      { destruct (stk_split psegsS m5 (ac_lo F) (ac_sp F - S_DS_FRAME + 112) (ac_sp F) ST5
                    ltac:(first [ (clear - ALO ARS AL AR ATR AB47 A16; unfold ARM_STACK_S, S_DS_FRAME in *; lia) | (unfold ARM_STACK_S, S_DS_FRAME in *; lia) ])) as [SA7 SB7].
        destruct (stk_split psegsS m5 (ac_sp F - S_DS_FRAME + 112) (ac_sp F - S_DS_FRAME + 116) (ac_sp F) SB7
                    ltac:(first [ (clear - ALO ARS AL AR ATR AB47 A16; unfold ARM_STACK_S, S_DS_FRAME in *; lia) | (unfold ARM_STACK_S, S_DS_FRAME in *; lia) ])) as [_ SC7].
        pose proof (stk_of_rw_cells psegsS m7 _ _ CE7) as SM7. rewrite cells_size_C4_47 in SM7.
        replace (ac_sp F - S_DS_FRAME + 112 + 4) with (ac_sp F - S_DS_FRAME + 116) in SM7 by lia.
        eapply (stk_merge psegsS m7 (ac_lo F) (ac_sp F - S_DS_FRAME + 112) (ac_sp F));
          [ eapply (stk_transport_disjoint psegsS); [exact SA7 | exact MU57 | exact WM57 | cbn [disjoint_from]; first [ (clear - ALO ARS AL AR ATR AB47 A16; lia) | lia ] ]
          | eapply (stk_merge psegsS m7 _ (ac_sp F - S_DS_FRAME + 116) (ac_sp F));
              [ exact SM7
              | eapply (stk_transport_disjoint psegsS); [exact SC7 | exact MU57 | exact WM57 | cbn [disjoint_from]; first [ (clear - ALO ARS AL AR ATR AB47 A16; lia) | lia ] ]
              | first [ (clear - ALO ARS AL AR ATR AB47 A16; unfold ARM_STACK_S, S_DS_FRAME in *; lia) | (unfold ARM_STACK_S, S_DS_FRAME in *; lia) ] ]
          | first [ (clear - ALO ARS AL AR ATR AB47 A16; unfold ARM_STACK_S, S_DS_FRAME in *; lia) | (unfold ARM_STACK_S, S_DS_FRAME in *; lia) ] ]. }
      assert (V7 : VAT psegsS m7 (ac_sp F + S_V_OFF) cg).
      { unfold VAT in *. eapply (rw_cells_transport psegsS); [exact V5 | exact MU57 | exact WM57 |].
        rewrite vcells_size. cbn [disjoint_from]. unfold S_V_OFF, S_DS_FRAME in *; lia. }
      eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d6 d6 st5 m5 m7
                [(ac_sp F - S_DS_FRAME + 112, ac_sp F - S_DS_FRAME + 116)] cg cg);
        first [ exact AOK | exact MCI5 | exact MU57 | exact WM57 | exact MI7 | exact ST7 | exact V7 | exact REL6
              | exact WF6 | reflexivity | apply Z.le_refl
              | (unfold PA_fr_lib.wbelow; repeat constructor; cbn; unfold ARM_STACK_S, S_DS_FRAME, S_V_OFF in *; lia)
              | (match goal with |- ?G => idtac "MCI7_LEFT" G end; fail 1) ]. }
     
    assert (LX7 : rw_cells psegsS m7 (ac_sp F - S_DS_FRAME) [CB 112 lx]).
    { pose proof (GzqRepCellsP.rw_cells_slice psegsS m5s _ _ 0 1 SPL5) as X. cbn in X. rewrite ?Z.add_0_r in X.
      eapply (rw_cells_transport psegsS); [| exact MU7| exact WM7| cbn [cells_size csize disjoint_from]; lia].
      eapply (rw_cells_transport psegsS); [exact X| exact MU6| exact WM6| cbn [cells_size csize disjoint_from]; lia]. }
    assert (LY7 : rw_cells psegsS m7 (ac_sp F - S_DS_FRAME + 116) [CB 116 ly]).
    { pose proof (GzqRepCellsP.rw_cells_slice psegsS m5s _ _ 2 1 SPL5) as X. cbn in X.
      eapply (rw_cells_transport psegsS); [| exact MU7| exact WM7| cbn [cells_size csize disjoint_from]; lia].
      eapply (rw_cells_transport psegsS); [exact X| exact MU6| exact WM6| cbn [cells_size csize disjoint_from]; lia]. }
    assert (LOC7 : rw_cells psegsS m7 (ac_sp F - S_DS_FRAME) [CB 232 (lx ++ le4 (Z_to_bv 64 (GzStateS.gz_err g')) ++ ly)]).
    { apply locals_merge47; [exact Llx| exact Lly|].
      apply (proj2 (Startup_kit.rw_cells_app psegsS m7 _ [CB 112 lx] [C4 (Z_to_bv 64 (GzStateS.gz_err g')); CB 116 ly])).
      split; [exact LX7|].
      apply (proj2 (Startup_kit.rw_cells_app psegsS m7 _ [C4 (Z_to_bv 64 (GzStateS.gz_err g'))] [CB 116 ly])).
      split.
      - match goal with |- rw_cells _ _ ?A _ => replace A with (ac_sp F - S_DS_FRAME + 112) by (cbn; lia) end. exact CE7.
      - match goal with |- rw_cells _ _ ?A _ => replace A with (ac_sp F - S_DS_FRAME + 116) by (cbn; lia) end. exact LY7. }
    assert (SV7 : rw_cells psegsS m7 (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv)).
    { pose proof (cells_size_map_C8_47 sv) as CS. rewrite LSV in CS.
      eapply (rw_cells_transport psegsS); [| exact MU7| exact WM7| cbn [disjoint_from]; unfold S_DS_SAVES_OFF; lia].
      eapply (rw_cells_transport psegsS); [| exact MU6| exact WM6| cbn [disjoint_from]; unfold S_DS_SAVES_OFF; lia].
      eapply (rw_cells_transport psegsS); [| exact MUS| exact WMS| cbn; exact I].
      eapply (DrvAgree.rw_cells_magree psegsS _ m1 m5); [exact MAG5| exact SV1|].
      intros a Ha. unfold S_DS_SAVES_OFF in *. lia. }
    assert (FR7 : rw_cells psegsS m7 (ac_sp F - S_DS_FRAME)
                    ([CB 232 (lx ++ le4 (Z_to_bv 64 (GzStateS.gz_err g')) ++ ly)] ++ map C8 sv)).
    { apply (proj2 (Startup_kit.rw_cells_app psegsS m7 _ _ _)). split; [exact LOC7|].
      match goal with |- rw_cells _ _ ?A _ =>
        replace A with (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) by (cbn [cells_size csize]; unfold S_DS_SAVES_OFF; lia) end.
      exact SV7. }
     
    assert (NR : 0 <= Z.of_nat (length str) < 2^64) by (clear - SLEN BSL'; unfold zlength in *; lia).
    assert (RCR : -2^31 <= r < 2^31).
    { rewrite <- EA5 in RR. cbn [fst] in RR. destruct RR as (_ & _ & [R1|R1] & _); unfold GzWrite_m.zlen in R1; clear - R1 SLEN BSL'; lia. }
    assert (OB6 : d_out_bytes d6 + 239 < 2^63).
    { assert (E : d_out_bytes d6 = d_out_bytes dg) by (subst d6; rewrite ZX5; reflexivity).
      destruct ROOM4 as (_ & _ & RM43). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM43. clear - E RM43; lia. }
     
    eapply implMD_bind.
    { eapply (NOTE librep hp LR_FRAME LR_VM towrite_proof_r2_proof.towrite_proof_r2 F (ac_sp F - S_DS_FRAME) d6 st5 m7 cg
                S_A47_note.ZF_gz_puts47
                (S_A47_note.ps47_line (Z.of_nat (length str)) r (GzStateS.gz_err g'))
                (S_A47_note.ps47_args (Z.of_nat (length str)) r (GzStateS.gz_err g'))
                S47_FMT [] ([CB 232 (lx ++ le4 (Z_to_bv 64 (GzStateS.gz_err g')) ++ ly)] ++ map C8 sv));
        [ exact AOK
        | exact MCI7
        | exact FR7
        | pose proof (cells_size_map_C8_47 sv) as CS; rewrite LSV in CS; cbn [cells_size app csize]; unfold S_DS_FRAME in *;
          clear - CS; lia
        | unfold S_DS_FRAME; clear - A16; lia
        | first [ (clear; lia) | lia ]
        | first [ (clear - ALO ARS AL AR ATR AB47 A16; unfold S_VNOTE_DEPTH, ARM_STACK_S in *; lia) | (unfold S_VNOTE_DEPTH, ARM_STACK_S in *; lia) ]
        | cbn [u64s map app concat]; apply bytes_at_nil;
          first [ (clear - ALO ARS AL AR ATR AB47 A16; unfold S_DS_FRAME, S_TR_FRAME, ARM_STACK_S in *; lia)
                | (unfold S_DS_FRAME, S_TR_FRAME, ARM_STACK_S in *; lia) ]
        | exact S_A47_note.ps47_fmt_static
        | apply S_A47_note.ps47_args_static; assumption
        | apply S_A47_note.ps47_renders_args; assumption
        | apply S_A47_note.ps47_fp_calls_args
        | apply S_A47_note.ps47_line_len
        | apply S_A47_note.ps47_line_bytes
        | unfold zlength; cbn [length Z.of_nat]; unfold S_V_OFF, S_DS_FRAME; clear; lia
        | exact OB6
        | exact FRM5 ]. }
    cbv beta. intros [] d8 st8 ms8 PO8.
    destruct PO8 as (o0 & o1 & o2 & p0' & p1 & p2 & p3 & p4 & p5 & p6 & p7 & o3 & o4 & o5 & o6 & FR8 & fc8 & m8 & -> & FC8 & Ed8
                     & MC8 & FRM8 & PR78 & MU8 & WM8).
    cbn [snd] in Ed8. subst d8. cbn [snd] in MC8.
     
    assert (PC3 : d_pc dg <= d_fe dg) by (destruct ROOM4 as (RP & _); exact RP).
    assert (PC5 : d_pc d5 <= d_fe d5) by (rewrite ZX5; cbn; exact PC3).
    assert (MF35 : mf 8 dg d5).
    { clear - ZX5 AN59 PC3. clearbody dg. rewrite ZX5. constructor; cbn; try reflexivity; try lia; try (exists []; reflexivity). }
    assert (MF56 : mf 0 d5 d6).
    { clear - PC5. subst d6. constructor; cbn; try reflexivity; try lia; try (exists []; reflexivity). }
    assert (PC6 : d_pc d6 <= d_fe d6) by (subst d6; cbn; exact PC5).
    pose proof (S_A47_note.ps47_line_len (Z.of_nat (length str)) r (GzStateS.gz_err g')) as LL1.
    assert (MF68 : mf 1 d6 (PA_model.vnote_d true (S_A47_note.ps47_line (Z.of_nat (length str)) r (GzStateS.gz_err g')) d6))
      by (apply PA_model.vnote_d_mf; [lia| exact PC6]).
    assert (MF08 : mf (0 + 0 + 0 + 8 + 0 + 1) d
                     (PA_model.vnote_d true (S_A47_note.ps47_line (Z.of_nat (length str)) r (GzStateS.gz_err g')) d6)).
    { eapply mf_trans; [| exact MF68| lia| lia].
      eapply mf_trans; [| exact MF56| lia| lia].
      eapply mf_trans; [exact MFg| exact MF35| lia| lia]. }
    assert (AF8 : arm_frame d (PA_model.vnote_d true (S_A47_note.ps47_line (Z.of_nat (length str)) r (GzStateS.gz_err g')) d6))
      by (eapply mf_arm_frame; [exact MF08| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
     
    assert (KB8 : forall b a, In b (ac_lb F) -> blk_addr b <= a < blk_addr b + blk_size b -> a < ac_sp F - S_DS_FRAME).
    { intros b a Hb Hr. pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP4 (in_or_app _ _ _ (or_introl Hb)))
        as (_ & _ & _ & R4 & _).
      first [ (clear - R4 Hr ALO ARS AL AR ATR AB47 A16; unfold ARM_STACK_S, S_DS_FRAME in *; lia) | (unfold ARM_STACK_S, S_DS_FRAME in *; lia) ]. }
    assert (GT8 : GLOBALS_TOP <= ac_sp F - S_DS_FRAME)
      by first [ (clear - ALO ARS AL AR ATR AB47 A16; unfold GLOBALS_TOP, ARM_STACK_S, S_DS_FRAME in *; lia)
               | (unfold GLOBALS_TOP, ARM_STACK_S, S_DS_FRAME in *; lia) ].
    assert (PR55 : presS F (winArmS F) m5 m5s).
    { eapply presS_of_munchG47; [exact KB8| exact GT8| exact MUS| exact WMS| apply Forall_nil]. }
    assert (PR56 : presS F (winArmS F) m5s m6).
    { eapply presS_of_munchG47; [exact KB8| exact GT8| exact MU6| exact WM6|].
      apply Forall_cons; [| apply Forall_nil]. cbn [fst snd]. intros q Hq.
      split; [right; unfold winDS, S_DS_SAVES_OFF; lia| lia]. }
    assert (PR67 : presS F (winArmS F) m6 m7).
    { eapply presS_of_munchG47; [exact KB8| exact GT8| exact MU7| exact WM7|].
      apply Forall_cons; [| apply Forall_nil]. cbn [fst snd]. intros q Hq.
      split; [right; unfold winDS, S_DS_SAVES_OFF; lia| lia]. }
    assert (PR08 : presS F (winArmS F) m m8).
    { eapply PA_fr_lib.presS_trans; [| eapply presS_monoG47; [exact PR78| intros q X; left; exact X]].
      eapply PA_fr_lib.presS_trans; [| exact PR67].
      eapply PA_fr_lib.presS_trans; [| exact PR56].
      eapply PA_fr_lib.presS_trans; [| exact PR55].
      eapply PA_fr_lib.presS_trans; [exact PRA1| exact PRS5]. }
     
    pose proof (proj1 (Startup_kit.rw_cells_app psegsS _ _ [_] _) FRM8) as [LO8 SV8].
    match type of SV8 with rw_cells _ _ ?A _ =>
      replace A with (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) in SV8 by (cbn [cells_size csize]; unfold S_DS_SAVES_OFF; lia) end.
     
    rewrite (ret_pc_even S47_RET_NOTE) by (unfold S47_RET_NOTE; cbn; lia).
    apply implMD_ret.
    eapply (ss47_s6 _ (ac_sp F - S_DS_FRAME) r m8 FR8 fc8); [exact RCR|].
    apply evt_done.
    unfold arm_postS. cbv beta iota.
    do 31 eexists.
    split; [reflexivity|].
    split; [exact FC8|].
    split; [destruct (r <? 0); cbv [DSL_OK DSL_LIBERR]; lia|].
    split; [eexists; exact MC8|].
    split; [exact SV8|].
    split; [exact LO8|].
    split; [exact PR08| exact AF8].
  Qed.

  Theorem s47_core : arm_stmtSx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 47%N.
  Proof using GZPUTS HGET0 LR_ARENA LR_BLKS LR_FRAME LR_HP_NZ LR_HP_SOME LR_KINDS
    LR_REFILE_GZ LR_VM LR_ZTINV NOTE Z47S.
    unfold arm_stmtSx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MC] DI ROOM NB0 LSV SV LOC -> -> FRM FSZ0 GR XK.
     
    first [ pose proof (fun HK => proj1 (FSZ0 HK)) as FSZ | pose proof FSZ0 as FSZ ].
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC).
    pose proof ATOP_lo as AL. pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
     
    cbn [dtD_step zlib_targetSP zlib_targetS zlib_targetS_e]. unfold z_stepS.
    change ((47 =? 27)%N) with false. change ((28 <=? 47)%N) with true. cbv iota.
    apply PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    first [ rewrite (proj2 (Z.ltb_ge _ _) (proj1 (FSZ ltac:(lia))))    
          | rewrite (proj2 (Z.ltb_ge _ _) (FSZ ltac:(lia))) ].
    rewrite Z47S. unfold GzPutArmsS.op_gz_puts.
    rewrite S47_ENTRY_arm.
     
    apply PA_fr_lib.implM_prefix'. apply ss47_s0. apply evt_done.
    eapply implMD_bind.
    { unfold wz.
      eapply (HGET0 GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC librep hp LR_FRAME LR_VM
                LR_KINDS LR_HP_NZ F d st m c K_GZ);
        first [ exact AOK | exact MC | (cbn; tauto) | (unfold ARM_STACK_S, S_DS_FRAME in *; lia)
              | (match goal with |- ?G => idtac "S47_HG_LEFT" G end; fail 1) ]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (y13 & y14 & y15 & y16 & m2 & -> & -> & ED & MC2 & A0R & FOUND & MU2 & WM2 & PR2).
    unfold hget0_siteS.hget0_a0S, hget0_siteS.hget0_pcS in *.
    cbn [snd] in ED, MC2. cbn [fst] in A0R, FOUND. subst d2. cbn [fst snd].
    set (pv := match w with Some (slot, _) => nthN slot (pws c) 0 | None => 0 end) in *.
    set (d2 := sd_pc d (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d)) in *.
    set (c2 := set_pc c (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d)) in *.
    assert (MF2 : mf 0 d d2).
    { apply mf_sd_pc47. pose proof (vw_cur _ (di_wf _ DI)) as CUR. destruct (Z.ltb_spec (d_pc d) (d_fe d)); lia. }
    assert (DI2 : dinv d2).
    { apply dinv_sd_pc47; [exact DI|]. pose proof (vw_cur _ (di_wf _ DI)) as CUR.
      destruct (Z.ltb_spec (d_pc d) (d_fe d)); lia. }
    rewrite (ret_pc_even S47_RET_HGET) by (unfold S47_RET_HGET; cbn; lia).
     
    assert (SV2 : rw_cells psegsS m2 (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv)).
    { pose proof (cells_size_map_C8_47 sv) as CS. rewrite LSV in CS.
      eapply (rw_cells_transport psegsS); [exact SV| exact MU2| exact WM2
        | rewrite CS; cbn [disjoint_from]; unfold S_V_OFF, S_DS_FRAME, S_DS_SAVES_OFF, ARM_STACK_S in *; lia]. }
    assert (LOC2 : rw_cells psegsS m2 (ac_sp F - S_DS_FRAME) [CB 232 loc]).
    { eapply (rw_cells_transport psegsS); [exact LOC| exact MU2| exact WM2
        | cbn [cells_size csize disjoint_from]; unfold S_V_OFF, S_DS_FRAME, ARM_STACK_S in *; lia]. }
    assert (FR0 : rw_cells psegsS m2 (ac_sp F - S_DS_FRAME) ([CB 232 loc] ++ map C8 sv)).
    { apply (proj2 (Startup_kit.rw_cells_app psegsS m2 _ _ _)). split; [exact LOC2|].
      match goal with |- rw_cells _ _ ?A _ =>
        replace A with (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) by (cbn [cells_size csize]; unfold S_DS_SAVES_OFF; lia) end.
      exact SV2. }
     
    apply PA_fr_lib.implM_prefix'. apply ss47_s1. apply evt_done.
    eapply implMD_bind.
    { eapply (cstr_siteG_S_proof.cstr_siteG_S_gen librep hp LR_FRAME LR_VM LR_ARENA RF_mallocE.rmalloc_spec_e
                towrite_proof_r2_proof.towrite_proof_r2 (zalloc_siteAS_proof.zalloc_siteAS_proof librep hp)
                F 4096%N d2 st m2 c2 (ac_sp F - S_DS_FRAME) ([CB 232 loc] ++ map C8 sv));
        first [ exact AOK | exact MC2 | exact DI2 | exact FR0 | exact FRM
              | (clear; lia)
              | (pose proof (cells_size_map_C8_47 sv) as CSV; rewrite LSV in CSV; cbn [cells_size app csize];
                 unfold S_DS_FRAME in *; clear - CSV; lia)
              | (unfold S_DS_FRAME; clear - A16; Z.div_mod_to_equations; lia)
              | (unfold S_DS_FRAME; clear; lia)
              | (unfold cstr_siteG_S.CSTR_DEPTH_S, dsl_zalloc_spec_r2.P_ZALLOC_STACK, RMALLOC_STACK, ARM_STACK_S,
                        S_DS_FRAME in *; clear - ARS; lia)
              | (unfold S47_RET_CSTR; vm_compute; reflexivity)
              | (match goal with |- ?G => idtac "S47_CSTR_LEFT" G end; fail 1) ]. }
    cbv beta. intros r d1 st1 ms1 PO1.
    unfold cstr_siteG_S.cstrS_post in PO1. cbv beta iota zeta in PO1.
    destruct PO1 as (z0 & z1 & z2 & za0 & za1 & za2 & za3 & za4 & za5 & za6 & za7 & z3 & z4 & z5 & z6 & m1
                     & -> & SO1 & FRM1 & PR1 & RP1 & DK1 & MF1 & DIt & RES1).
    rewrite (ret_pc_even S47_RET_CSTR) by (unfold S47_RET_CSTR; cbn; lia).
    pose proof (proj1 (Startup_kit.rw_cells_app psegsS _ _ [_] _) FRM1) as [LC1 SV1].
    match type of SV1 with rw_cells _ _ ?A _ =>
      replace A with (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) in SV1 by (cbn [cells_size csize]; unfold S_DS_SAVES_OFF; lia) end.
    assert (PRA1 : presS F (winArmS F) m m1).
    { eapply PA_fr_lib.presS_trans; [eapply presS_monoG47; [exact PR2| intros q X; left; exact X]|].
      eapply presS_monoG47; [exact PR1| intros q X; left; exact X]. }
    assert (MFt : mf (0 + 0) d (snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.takeD 4096%N d2))).
    { apply (mf_trans 0 0 d d2 _); [exact MF2| exact MF1| lia| lia]. }
    apply PA_fr_lib.implM_prefix'.
    destruct r as [bs|].
    -  
      destruct RES1 as (p & A & -> & -> & RBR & LIVE & MCG & CBS & BSL & BSB & BS0).
      pose proof RBR as (RB1 & RB2 & RB3 & RB4 & RB5).
      assert (BSL' : 1 <= zlength bs <= 4097) by (change (Z.of_N 4096) with 4096 in BSL; lia).
      set (dt := snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.takeD 4096%N d2)) in *.
      pose proof (PA_zsite.zgrant_fields dt p (16 + zlength bs)) as (ZA & ZH & ZT & ZB & ZP & ZC & ZS32 & ZN & ZL & ZPC & ZFE & ZOB & ZR).
      set (dg := zinl_mallocO_r2.zgrant dt p (16 + zlength bs)) in *.
      pose proof (minvc_ungrant47 F dg st1 m1 _ MCG) as MC1.
      assert (DIg : dinv dg)
        by (apply PA_zsite.zgrant_dinv; [exact DIt| unfold zlength in *; lia| exact LIVE]).
      assert (MFg : mf (0 + 0 + 0) d dg).
      { apply (mf_trans (0 + 0) 0 d dt _); [exact MFt| | lia| lia].
        apply zgrant_mf47. pose proof (vw_cur _ (di_wf _ DIt)). lia. }
      assert (AFg : arm_frame d dg) by (apply (mf_arm_frame (0 + 0 + 0) d dg MFg); unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia).
      eapply (ss47_s2 _ (ac_sp F - S_DS_FRAME) pv (A + 16) m1 FR fc); [exact A0R| lia| | |].
      +  
        intros PZ. apply evt_done.
        destruct w as [[slot e]|].
        * exfalso. destruct FOUND as (_ & _ & _ & _ & _ & P0). unfold pv in PZ. lia.
        * cbn [GzPutArmsS.gz_of]. cbv iota. apply implMD_ret. apply evt_done.
          unfold arm_postS. do 31 eexists.
          split; [reflexivity|]. split; [exact FRM|]. split; [unfold DSL_SKIP; lia|].
          split; [eexists; exact MC1|]. split; [exact SV1|]. split; [exact LC1|]. split; [exact PRA1| exact AFg].
      + intros _ SZ. exfalso. lia.
      +  
        intros PNZ _.
        destruct w as [[slot e]|]; [| exfalso; apply PNZ; reflexivity].
        assert (PVE : pv = nthN slot (pws c) 0) by reflexivity.
        destruct FOUND as (SL & EE & HK & HPN & HPA & P0). try rewrite <- PVE in HPA. try rewrite <- PVE in P0.
        pose proof DK1 as (_ & _ & _ & KHt & _).
        assert (DH3 : d_h dg = d_h d) by (rewrite ZH, KHt; unfold d2; apply sd_pc_h47).
        match type of MC1 with MemInvSc _ _ _ _ _ _ ?cc => set (cg := cc) in * end.
        assert (PWS3 : pws cg = pws c) by (unfold pws; reflexivity).
        pose proof MC1 as (LA3 & LBL3 & _ & _ & WF3' & _ & _ & HP3 & _ & LR3 & _).
        destruct (LR_KINDS m1 dg (pws cg) LA3 LBL3 LR3) as (KE & KG & _).
        assert (EIN : In e (d_h dg)).
        { rewrite DH3, EE. rewrite nthN_nth. apply nth_In. pose proof (vw_h_len _ WF3') as HL. rewrite DH3 in HL. lia. }
        pose proof (KE e EIN) as (_ & _ & _ & _ & _ & _ & KGZ & _).
        destruct (proj1 KGZ HK) as (g & HPG).
        assert (HPG3 : h_p (nthN slot (d_h dg) h_empty) = Some (ZO_gz g)) by (rewrite DH3, <- EE; exact HPG).
        apply evt_done.
        cbn [GzPutArmsS.gz_of]. rewrite HPG. cbv iota zeta.
        set (str := GzPutArmsS.cstr_before_nul bs) in *.
         
        destruct (proj1 (MemInvSc_NL librep hp F dg st1 m1 cg) MC1) as (LA4 & LBL4 & MNL4 & LR4).
        pose proof MNL4 as (V4 & REL4 & WF4 & CH4 & SCR4 & HP4 & BRK4 & AEF4 & SO4 & PAY4 & CFG4 & B14 & B24 & B34 & ERR4
                            & SOP4 & PRE4 & SYS4 & SB4 & MEMI4 & ST4 & AUX4 & GZB4).
        rewrite ZA in CH4.
        destruct LA4 as [|[[b0 A0] n0] LA4']; [cbn in CH4; contradiction|].
        cbn [arena_chain] in CH4. destruct CH4 as (Eb0 & En0 & EA0 & _). subst b0 n0.
        assert (EA : A0 = A) by (rewrite <- EA0; reflexivity). subst A0.
        set (blk0 := (p, A, 16 + zlength bs) : block) in *.
        destruct (LR_KINDS m1 dg (pws cg) _ LBL4 LR4) as (_ & KG4 & _).
        pose proof (KG4 slot g SL HPG3) as HINV4. rewrite PWS3, <- PVE in HINV4.
        assert (HPGd : h_p (nthN slot (d_h d) h_empty) = Some (ZO_gz g)) by (rewrite <- EE; exact HPG).
        pose proof DK1 as (_ & _ & _ & _ & KTt & KAt & KBt & KSt & KNt & KOBt & _).
        assert (DF2 : d_t d2 = d_t d /\ d_blocks d2 = d_blocks d /\ d_alloc_n d2 = d_alloc_n d /\ d_out_bytes d2 = d_out_bytes d).
        { unfold d2. destruct d; cbn; repeat split. }
        destruct DF2 as (DT2 & DB2 & DN2 & DO2).
        assert (DB3 : d_blocks dg = d_blocks d) by (rewrite ZB, KBt; exact DB2).
        assert (DN3 : d_alloc_n dg = d_alloc_n d) by (rewrite ZN, KNt; exact DN2).
        assert (DO3 : d_out_bytes dg = d_out_bytes d) by (rewrite ZOB, KOBt; exact DO2).
        assert (DS3 : d_steps dg = d_steps d) by exact (af_steps _ _ AFg).
        assert (PTR : 0 < pv /\ pv mod 8 = 0).
        { split; [lia|].
          destruct HINV4 as ((pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                              & BI & _) & _).
          destruct BI as (k & Lk & Ak & Sk).
          pose proof (LibBlkMap.bmap_In _ _ _ _ Lk) as KIN.
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP4
                        (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror KIN))))) as (R1 & R2 & _).
          rewrite <- Ak. Z.div_mod_to_equations. lia. }
        assert (ROOM4 : arm_room dg).
        { pose proof (vw_cur _ WF4) as CUR4. destruct ROOM as (_ & RM2 & RM3). split; [lia|]. rewrite DN3, DO3. split; assumption. }
        destruct (LR_BLKS _ _ _ _ _ LR4) as [PERM4 LBLR4].
        assert (NDL4 : List.NoDup (map blk_id LBL4)).
        { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP4) as ND. rewrite !map_app in ND.
          apply NoDup_app_remove_l in ND. apply NoDup_app_remove_l in ND. exact ND. }
        assert (ND4 : List.NoDup (map fst (d_blocks dg))) by exact (proj2 (di_ids _ DIg)).
        pose proof (GzInHeapS.gz_in_heap_slotS dg [] LBL4 slot g HPG3 ND4 PERM4 LBLR4 NDL4) as GIH.
        pose proof (GzArmCallP.gzarm_sp_room F (GzPutStmtPS.GZPUTS_STACK_S GzWriteDS.GZERROR_DEPTH_P 0) AOK
                      ltac:(split; apply Z.leb_le; vm_compute; reflexivity)) as (SPR & SP16).
        unfold GzArmCallP.gzarm_sp in SPR, SP16.
         
        destruct GR as (GR1 & GR2).
        pose proof (GR2 slot g SL HPGd) as RUNg.
        pose proof (vw_steps _ WF4) as STP4. pose proof (vw_budget _ WF4) as BUD4. pose proof (vw_step_max _ WF4) as SMX4.
        assert (SUM62 : GzBoundS.gz_sum g < 2^62).
        { destruct RUNg as (_ & SUMg). unfold GzBoundS.GZ_STEP in SUMg. rewrite DS3 in STP4.
          destruct SMX4 as [SX|[SX|[SX|SX]]]; rewrite SX in BUD4; lia. }
         
        destruct (S_A47_lib.cstr_split47 bs BS0) as (rest & BSE).
        pose proof (S_A47_lib.cstr_bytes47 bs BSB) as STRB. fold str in STRB.
        pose proof (S_A47_lib.cstr_len47 bs BS0) as STRL. fold str in STRL.
        assert (BLS : GzWrite_m.byte_list str).
        { unfold GzWrite_m.byte_list. refine (Forall_impl _ _ STRB). intros v Hv. cbv beta in *. lia. }
        assert (SLEN : Z.of_nat (length str) + 1 <= zlength bs) by (unfold zlength; lia).
        assert (BYS : bytes_at psegsS m1 (A + 16) (map (Z_to_bv 8) (str ++ [0]))).
        { destruct CBS as [[_ X] _]. cbn [cells_bytes cbytes] in X. rewrite app_nil_r in X.
          replace (map (fun v => Z_to_bv 8 v) bs) with (map (Z_to_bv 8) (str ++ [0]) ++ map (Z_to_bv 8) rest) in X
            by (rewrite <- map_app, <- app_assoc; cbn [app]; rewrite <- BSE; reflexivity).
          exact (proj1 (proj1 (bytes_at_app psegsS m1 (A + 16) _ _) X)). }
        assert (SR : 0 < A + 16 /\ A + 16 + Z.of_nat (length str) + 1 <= A + 16 + zlength bs /\ A + 16 + zlength bs < 2^64).
        { unfold zlength in *. lia. }
        assert (INB0 : In blk0 ((ac_lb F ++ blk0 :: LA4') ++ LBL4)).
        { apply in_or_app. left. apply in_or_app. right. left. reflexivity. }
        assert (INH0 : In blk0 (ac_lb F ++ (blk0 :: LA4') ++ LBL4)).
        { apply in_or_app. right. apply in_or_app. left. left. reflexivity. }
        assert (RX0 : forall x, A + 16 <= x < A + 16 + Z.of_nat (length str) + 1 ->
                        blk_addr blk0 <= x < blk_addr blk0 + blk_size blk0).
        { intros x Hx. unfold blk0. cbn. lia. }
        assert (XS0 : forall x, A + 16 <= x < A + 16 + Z.of_nat (length str) + 1 ->
                        ~ GzCallP.gz_xsys AddrPS.d_fabsent GzCallConcP.gzc_sched_fp (Z_to_bv 64 RATP) x).
        { intros x Hx. unfold GzCallP.gz_xsys.
          exact (GzRheapLawsP.gz_heap_apart_xsys_P st1 _ m1 x HP4 (ex_intro _ blk0 (conj INH0 (RX0 x Hx)))). }
         
        assert (XIN : forall a, GzStateP.gzfp (LibBlkMap.bmap (d_blocks dg) LBL4) pv g a -> in_block LBL4 a).
        { intros a [Ha|(b & k & Hb & _ & Lk & Hr)].
          - destruct HINV4 as ((pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                                & BI & _) & _).
            destruct BI as (k & Lk & Ak & Sk). exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Lk)| lia].
          - exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Lk)| exact Hr]. }
        assert (NOTFP : forall x, A + 16 <= x < A + 16 + Z.of_nat (length str) + 1 ->
                          ~ GzStateP.gzfp (LibBlkMap.bmap (d_blocks dg) LBL4) pv g x).
        { intros x Hx FP. apply XIN in FP. destruct FP as (k & Hk & Hr).
          assert (NDA : List.NoDup (map blk_id ((blk0 :: LA4') ++ LBL4))).
          { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP4) as ND. rewrite map_app in ND.
            apply NoDup_app_remove_l in ND. exact ND. }
          pose proof (S_A47_lib.nodup_app_ne47 _ _ blk0 k NDA (or_introl eq_refl) Hk) as NE.
          pose proof (RX0 x Hx) as R0.
          destruct (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ blk0 k HP4 INH0
                      (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror Hk)))) NE) as [DJ|DJ]; lia. }
         
        assert (WOKW : GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWriteRun.gz_wokw g).
        { intros WM. destruct HINV4 as (_ & _ & HW). exact (proj1 (proj2 (HW WM))). }
        pose proof (GzPutRunPf.gzputs_run GzWritePf.gz_write_run_pb GzWriteRunPf.gz_write_lfr g (A + 16) str WOKW BLS) as RUNS.
        pose proof (GzRunFacts.gz_runL_of_runS_lfr _ _ _ _ _ _ RUNS (lfr_puts47 _ _ _ _)) as RUNL.
        pose proof (SysCellsP.sys_cells_wf _ _ _ _ SYS4) as SWF4.
        destruct (RUNS (ZHooksS.gs0 dg) eq_refl SWF4) as (a0' & gh' & EQR & S32R & CFGR & EVR & TKR & NTR & RQR & PKR & SWR & RR).
        pose proof (vw_alloc_n _ WF4) as AN4.
        

        eapply implMD_bind.
        { eapply (zlift_puts_addr47 psegsS g (A + 16) GzPutArmsS.GZ_ADDR_ANY str dg st1 _ _).
          eapply (ZliftSExitErrnoP.zliftS_exit_implM_errno _ _ ZHooksD.G0 _ dg a0' gh' st1 _ _ EQR).
          eapply (ZliftSRefileP.zliftS_refile raw_malloc raw_free _ _ ZHooksD.G0 _ snd _ 8 8 dg slot g st1 _ _ RUNL).
          - intros a kept (RW & RN & _). destruct (Z.eq_dec (GzStateS.gz_mode g) GzStateS.GZ_WRITE) as [WM|WM].
            + exact (proj1 (proj2 (RW WM))).
            + destruct (RN WM) as [-> P]. exact P.
          - exact SWF4.
          - exact HPG3.
          - exact PERM4.
          - exact ND4.
          - exact (proj1 (di_ids _ DIg)).
          - lia.
          - destruct ROOM4 as (_ & RM42 & _). unfold ARM_TICKS_MAX in RM42. lia.
          - lazymatch goal with
            | |- Monad.implM _ _ _ _ (MS (mkR ?w1 ?w2 ?w3 ?w4 ?w5 ?w6 ?w7 ?w8 ?w9 ?w10 ?w11 ?w12 ?w13 ?w14 ?w15 ?w16 ?w17 ?w18
                                            ?w19 ?w20 ?w21 ?w22 ?w23 ?w24 ?w25 ?w26 ?w27 ?w28 ?w29 ?w30 ?w31) _ _ _ _ _ _) =>
                eapply (GZPUTS F (blk0 :: LA4') w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21
                          w22 w23 w24 w25 w26 w27 w28 w29 w30 w31 FR fc m1 st1 dg (ac_lb F ++ blk0 :: LA4') LBL4 pv (A + 16)
                          g str (ac_lo F) (ac_ab F))
            end.
            

            all: first
              [ (apply unsigned_lit; first [ exact A0R | (clear - SR; lia) ])
              | exact (proj1 PTR)
              | exact (proj1 HINV4)
              | exact GIH
              | exact (proj2 (proj2 HINV4))
              | (intros RM; exact (proj1 (proj1 (proj2 HINV4) RM)))
              | (intros _; exact (proj1 RUNg))
              | (unfold GzStateP.zbytes; exact BYS)
              | (exists blk0; split; [exact INB0|]; unfold blk0; cbn; clear - SR; lia)
              | (exists blk0; split; [apply in_or_app; right; left; reflexivity|]; unfold blk0; cbn; clear - SR; lia)
              | exact STRB
              | (split;
                 [ intros x Hx; assert (Hx' : A + 16 <= x < A + 16 + Z.of_nat (length str) + 1) by (clear - Hx; lia);
                   split; [| exact (XS0 x Hx')];
                   right; right; exists blk0; split;
                     [first [exact INB0 | (apply in_or_app; right; left; reflexivity)]| exact (RX0 x Hx')]
                 | intros x Hx; assert (Hx' : A + 16 <= x < A + 16 + Z.of_nat (length str) + 1) by (clear - Hx; lia);
                   exact (NOTFP x Hx') ])
              | (split; [intros m' MI'; exact (S_A47_lib.strint_cstr47 F (blk0 :: LA4') m' MI')|];
                 intros LBs sp'; apply S_A47_lib.strint_kept_ro47)
              | (clear - SR; lia)
              | (clear - SR RB4 AR; lia)
              | (unfold GzWrite_m.zlen; unfold GzBoundS.gz_sum in SUM62; clear - SUM62 SLEN BSL';
                 first [ (unfold GzStateS.GZ_OFF_MAX; lia) | (unfold GzBoundS.GZ_OFF_MAX; lia) ])
              | (eapply (GzArmCallP.minv_gz_call_pre librep hp F dg st1 m1 cg (blk0 :: LA4') LBL4 (ac_sp F - S_DS_FRAME)
                          (GzPutStmtPS.GZPUTS_STACK_S GzWriteDS.GZERROR_DEPTH_P 0) GzPutStmtPS.GZPUTS_TICKS_S);
                  first [ exact AOK | exact MNL4 | exact LR4 | exact LR_BLKS | exact DIg | exact ROOM4 | exact FRM
                        | exact (GzPutArmSitesP.loc_presS F m m1 XK PRA1)
                        | exact SPR | exact SP16
                        | (unfold GzArmCallP.gzarm_sp; apply Z.le_refl)
                        | (apply Z.leb_le; vm_compute; reflexivity)
                        | (split; apply Z.leb_le; vm_compute; reflexivity)
                        | (vm_compute; reflexivity)
                        | lia ])
              | (match goal with |- ?G => idtac "S47_GZPUTS_LEFT" G end; fail 1) ]. }
        cbv beta. intros [r g'] d5 st5 ms5 ((PO5 & RF5) & EA5 & ZX5 & AN5 & SO5 & ZE5).
        cbn [fst snd] in EA5, ZX5, AN5, RF5, ZE5.
        unfold GzPutStmtPS.gzput_post in PO5. cbv beta iota in PO5.
        destruct PO5 as (q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & q8 & q9 & q10 & q11 & q12 & q13 & F5 & fc5 & m5 & LBL5
                         & -> & POST5 & LKEEP5 & GZR5 & GIH5 & HW5 & HR5).
         
        pose proof HINV4 as ((pa7 & ma7 & ia7 & oa7 & nx7 & st7 & jk7 & hw7 & ef7 & rs7 & fn7 & ni7 & no7 & ao7 & pd17 & pd27
                              & zr17 & zr27 & BI4 & _ & _ & _ & _ & _ & RG4 & _) & _).
        pose proof EQR as EQ5. rewrite <- EA5 in EQ5.
        destruct (GzWriteGrowthPf.gzputs_growth g _ str (ZHooksS.gs0 dg) gh' r g' WOKW BLS (proj1 RG4) (proj1 RUNg)
                    ltac:(clear - SUM62 SLEN BSL'; unfold GzWriteGrowth.gzwrite_inc, GzWrite_m.zlen, GzBoundS.GZ_OFF_MAX;
                          rewrite (proj2 (Z.ltb_lt _ _)) by lia; lia) SWF4 EQ5) as (LOWg' & SUMg' & MODEg').
         
        assert (HR5' : GzStateS.gz_mode g' = GzStateS.GZ_READ ->
                         GzRepsC.gz_rhinvC m5 (LibBlkMap.bmap (d_blocks d5) LBL5) pv g').
        { intros RM. rewrite MODEg' in RM.
          pose proof RR as RR'. rewrite <- EA5 in RR'. destruct RR' as (_ & RN & _).
          destruct (RN ltac:(rewrite RM; unfold GzStateS.GZ_READ, GzStateS.GZ_WRITE; lia)) as [EG _].
          injection EG as _ ->. pose proof (proj1 (proj2 HINV4) RM) as X. unfold GzRepsC.gz_rhinvC in *. exact X. }
         
        assert (AN59 : d_alloc_n dg <= d_alloc_n d5 <= d_alloc_n dg + 8 /\ d_alloc_n d5 < 2^31).
        { rewrite AN5, TKR. cbn [ZHooksS.gs_tick ZHooksS.gs0].
          destruct ROOM4 as (_ & RM42 & _). unfold ARM_TICKS_MAX in RM42.
          clear - NTR AN4 RM42.
           
          lazymatch goal with
          | |- context [?TK (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunS.gz_ntick ?l) ?t0] =>
              assert (TSM : forall k t, 0 <= t -> t + Z.of_nat k < 2^32 -> TK k t = t + Z.of_nat k)
                by (clear; induction k as [|k IH]; intros t H0 H1; cbn [TK]; [lia|];
                    rewrite IH by lia; rewrite ZliftSRefileP.rf_m32_small by lia; lia)
          end.
          rewrite TSM by lia. lia. }
        assert (AN5R : 0 <= d_alloc_n d5 < 2^31) by (clear - AN59 AN4; lia).
         
        pose proof POST5 as ((_ & _ & _ & _ & _ & RP5 & _) & _).
        assert (BYS5 : bytes_at psegsS m5 (A + 16) (map (Z_to_bv 8) (str ++ [0]))).
        { apply (S_A47_lib.bytes_at_keep47 psegsS m1 m5 _ _ BYS). intros i Hi.
          rewrite length_map, length_app in Hi. cbn [length] in Hi.
          assert (Rx : A + 16 <= A + 16 + Z.of_nat i < A + 16 + Z.of_nat (length str) + 1) by lia.
          refine (proj1 (RP5 (A + 16 + Z.of_nat i) _ _ _)).
          - clear - SR Hi; lia.
          - right; right. exists blk0. split; [exact INB0| exact (RX0 _ Rx)].
          - intros [Xa|Xs]; [exact (NOTFP _ Rx Xa)| exact (XS0 _ Rx Xs)]. }
         
        destruct (GzArmCallPf.minv_of_gz_call_post hp F dg d5 st1 st5 m1 m5 cg (blk0 :: LA4') LBL4 LBL5
                    (GzStateP.gzfp (LibBlkMap.bmap (d_blocks dg) LBL4) pv g) (ac_sp F - S_DS_FRAME) fc5 AOK
                    ltac:(unfold GzArmCallP.gzarm_sp; unfold ARM_STACK_S, S_DS_FRAME in *; lia) MNL4 POST5 XIN ZX5 AN5R SO5)
          as (MNL5 & PRS5 & MAG5 & FRM5 & NDB5 & IDS5).
        pose proof MNL5 as (V5 & REL5 & WF5 & CH5 & SCR5 & HP5 & BRK5 & AEF5 & SO5' & PAY5 & CFG5 & B15 & B25 & B35 & ERR5
                            & SOP5 & PRE5 & SYS5 & SB5 & MEMI5 & ST5 & AUX5 & GZB5).
        rewrite (ret_pc_even S47_RET_GZPS) by (unfold S47_RET_GZPS; cbn; lia).
         
        unfold GzPutArmsS.gz_hstore.
        apply PA_fr_lib.implMD_modify_bind. cbv beta.
        set (d6 := sd_h d5 (set_nthN slot (d_h d5) {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n e |})) in *.
         
        assert (LOC5 : rw_cells psegsS m5 (ac_sp F - S_DS_FRAME) [CB 232 loc]).
        { eapply (DrvAgree.rw_cells_magree psegsS _ m1 m5); [exact MAG5| exact LC1|].
          cbn [cells_size csize]. intros a Ha. lia. }
         
        assert (HINV5 : GzStateP.gz_handle_inv psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC
                          m5 (LibBlkMap.bmap (d_blocks d5) LBL5) pv g')
          by (split; [exact GZR5| split; [exact HR5'| exact HW5]]).
        destruct (gzrep_gzerror_cells47 psegsS _ _ m5 _ pv g' GZR5 ltac:(lia)) as (msg & GEC5).
        assert (MODE5 : GzqLeaf.gz_mode_ok (GzStateS.gz_mode g') = true).
        { destruct GZR5 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                            & _ & _ & _ & _ & _ & _ & _ & _ & _ & MD & _).
          unfold GzqLeaf.gz_mode_ok. destruct MD as [-> | ->]; [reflexivity| apply orb_true_r]. }
         
        assert (PHI : pv + 248 <= ac_sp F - S_DS_FRAME + 112).
        { destruct GZR5 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                            & BI & _). destruct BI as (k & Lk & Ak & Sk).
          pose proof (LibBlkMap.bmap_In _ _ _ _ Lk) as KIN.
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP5
                        (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror KIN))))) as (R1 & R2 & R3 & R4 & _).
          first [ (clear - R1 R2 R3 R4 Ak Sk ALO ARS AL AR ATR AB47 A16; unfold ARM_STACK_S, S_DS_FRAME, S_TR_FRAME in *; lia)
                | (unfold ARM_STACK_S, S_DS_FRAME in *; lia) ]. }
         
        apply PA_fr_lib.implM_prefix'.
        eapply (ss47_s3 _ (ac_sp F - S_DS_FRAME) _ _ m5 F5 fc5).
        rewrite map_app in BYS5. cbn [map] in BYS5.
        destruct (GzRheapLawsP.gz_rheap_slack_P st5 _ m5 blk0 (A + 16) (map (Z_to_bv 8) str) HP5
                    ltac:(apply in_or_app; right; apply in_or_app; left; left; reflexivity) BYS5
                    ltac:(unfold blk0; cbn; lia) ltac:(unfold blk0; cbn; rewrite length_map; lia)) as (slk & BSL5 & LSL5).
        pose proof strlen_spec_r2_proof.strlen_spec_r2 as SLN. unfold strlen_spec_r2.strlen_spec_r2_stmt in SLN.
        assert (UA : bv_unsigned (Z_to_bv 64 (A + 16)) = A + 16) by (apply unsigned_lit; clear - SR; lia).
        eapply evt_mono.
        { eapply SLN with (str := map (Z_to_bv 8) str) (slack := slk).
          - rewrite UA. exact BSL5.
          - exact (str_ne47 str STRB).
          - rewrite UA. exact LSL5.
          - exact MEMI5. }
        intros ms6 PO6.
        destruct PO6 as (u0 & u1 & u2 & ua1 & ua2 & ua3 & ua4 & ua5 & ua6 & ua7 & u3 & u4 & u5 & u6 & m5s
                         & -> & MUS & WMS & MIS & BYS6).
        rewrite length_map.
        rewrite (ret_pc_even S47_RET_STRLEN) by (unfold S47_RET_STRLEN; cbn; lia).
        exact (s47_tail47 F d st ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m AOK c MC DI ROOM NB0 LSV SV LOC FRM FSZ GR1 GR2 XK A16 ALO ARS ATR AB47 INB PKC AL AR slot e y13 y14 y15 y16 m2 MC2 A0R SL EE HK HPN HPA P0 MU2 WM2 PR2 MF2 DI2 SV2 LOC2 FR0 bs st1 z0 z1 z2 za1 za2 za3 za4 za5 za6 za7 z3 z4 z5 z6 m1 SO1 FRM1 PR1 RP1 DK1 MF1 DIt p A RBR LIVE MCG CBS BSL BSB BS0 LC1 SV1 PRA1 MFt RB1 RB2 RB3 RB4 RB5 BSL' ZA ZH ZT ZB ZP ZC ZS32 ZN ZL ZPC ZFE ZOB ZR MC1 DIg MFg AFg PNZ PVE KHt DH3 PWS3 LA3 LBL3 WF3' HP3 LR3 KE KG EIN KGZ g HPG HPG3 LA4' LBL4 LR4 MNL4 V4 REL4 WF4 HP4 SCR4 BRK4 AEF4 SO4 PAY4 CFG4 B14 B24 B34 ERR4 SOP4 PRE4 SYS4 SB4 MEMI4 ST4 AUX4 GZB4 EA KG4 HINV4 HPGd KTt KAt KBt KSt KNt KOBt DT2 DB2 DN2 DO2 DB3 DN3 DO3 DS3 PTR ROOM4 PERM4 LBLR4 NDL4 ND4 GIH SPR SP16 RUNg STP4 BUD4 SMX4 SUM62 rest BSE STRB STRL BLS SLEN BYS SR INB0 INH0 RX0 XS0 XIN NOTFP WOKW RUNS RUNL SWF4 a0' gh' EQR S32R CFGR EVR TKR NTR RQR PKR SWR RR AN4 r g' d5 st5 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 F5 fc5 m5 LBL5 POST5 LKEEP5 GZR5 GIH5 HW5 HR5 RF5 EA5 ZX5 AN5 SO5 ZE5 pa7 ma7 ia7 oa7 nx7 st7 jk7 hw7 ef7 rs7 fn7 ni7 no7 ao7 pd17 pd27 zr17 zr27 BI4 RG4 EQ5 LOWg' SUMg' MODEg' HR5' AN59 AN5R RP5 BYS5 MNL5 PRS5 MAG5 FRM5 NDB5 IDS5 V5 REL5 WF5 CH5 SCR5 HP5 BRK5 AEF5 SO5' PAY5 CFG5 B15 B25 B35 ERR5 SOP5 PRE5 SYS5 SB5 MEMI5 ST5 AUX5 GZB5 LOC5 HINV5 msg GEC5 MODE5 PHI slk BSL5 LSL5 UA u0 u1 u2 ua1 ua2 ua3 ua4 ua5 ua6 ua7 u3 u4 u5 u6 m5s MUS WMS MIS BYS6).
    -  
      destruct RES1 as (-> & -> & MC1).
      assert (AFt : arm_frame d (snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.takeD 4096%N d2)))
        by (apply (mf_arm_frame (0 + 0)); [exact MFt| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
      eapply (ss47_s2 _ (ac_sp F - S_DS_FRAME) pv 0 m1 FR fc); [exact A0R| lia| | |].
      + intros _. apply evt_done.
        destruct (GzPutArmsS.gz_of w) as [[[slot hn] g]|]; cbv iota; apply implMD_ret; apply evt_done;
          unfold arm_postS; do 31 eexists;
          (split; [reflexivity|]); (split; [exact FRM|]); (split; [unfold DSL_SKIP; lia|]);
          (split; [eexists; exact MC1|]); (split; [exact SV1|]); (split; [exact LC1|]); (split; [exact PRA1| exact AFt]).
      + intros _ _. apply evt_done.
        destruct (GzPutArmsS.gz_of w) as [[[slot hn] g]|]; cbv iota; apply implMD_ret; apply evt_done;
          unfold arm_postS; do 31 eexists;
          (split; [reflexivity|]); (split; [exact FRM|]); (split; [unfold DSL_SKIP; lia|]);
          (split; [eexists; exact MC1|]); (split; [exact SV1|]); (split; [exact LC1|]); (split; [exact PRA1| exact AFt]).
      + intros _ SZ. exfalso. apply SZ. reflexivity.
  Qed.

  Theorem S_A47_proof : Seg_S_A47.S_A47_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using BK47S BKK47S GZPUTS HGET0 LR_ARENA LR_BLKS LR_FRAME LR_HP_NZ LR_HP_SOME
    LR_KINDS LR_REFILE_GZ LR_VM LR_ZTINV NOTE Z47S.
    unfold Seg_S_A47.S_A47_stmt.
    exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmBudS.arm_stmtSxB_of0 zstepS zkill_def zkill_inf zkill_gz zser_def
             zser_inf zser_gz zser_fd librep hp 47%N s47_core BK47S BKK47S).
  Qed.
End S47.
