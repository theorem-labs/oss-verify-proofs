(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Deflate DeflateApi2 GzHeader DeflateGz.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiDefU ZdRdiStmtU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdRdiBlkDefU ZdNoGuardU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen BlkDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_fr_lib PA_lib PA_model PA_hnO PA_minv P_u16_u64 P_aflag P_vnote P_stage ZdStmt2DP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A10_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Sites Require LibRepDef_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require HdNewT.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_A04_kit S_A04_bwalk S_A04_mid.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import LibRepCurDef_r2 LibRepDef2_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import deflateParams_siteOS deflatePending_siteOS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import report_siteGPS note_siteGS note_msg_siteOS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).
 
#[local] Abbreviation dinvS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.dinv.
#[local] Abbreviation di_wfS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.di_wf.
#[local] Abbreviation dblkS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkDef.dblk.
#[local] Abbreviation dblk_slotS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkDef.dblk_slot.
#[local] Abbreviation blk_d2_falseS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdRdiBlkDefU.blk_d2_false.
#[local] Abbreviation blk_c1_falseS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdRdiBlkDefU.blk_c1_false.
#[local] Abbreviation rdi_deflate_bad_falseS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdNoGuardU.rdi_deflate_bad_false.

 
 
 
Lemma rw_cells_nil4 : forall m A, 0 <= A <= 2^64 -> rw_cells psegsS m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.

Lemma cells_size_map_C8_4 : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|w l IH]; [reflexivity|]. cbn [map cells_size csize length]. rewrite IH. lia. Qed.

 
Lemma locals_close4 : forall m A l0 w1 l1 w l2 w2,
  rw_cells psegsS m A [CB 64 l0] -> rw_cells psegsS m (A + 64) [C4 w1] -> rw_cells psegsS m (A + 68) [CB 44 l1] ->
  rw_cells psegsS m (A + 112) [C8 w] -> rw_cells psegsS m (A + 120) [CB 108 l2] -> rw_cells psegsS m (A + 228) [C4 w2] ->
  exists loc', rw_cells psegsS m A [CB 232 loc'].
Proof.
  intros m A l0 w1 l1 w l2 w2 H0 H1 H2 H3 H4 H5.
  assert (H45 : rw_cells psegsS m (A + 120) ([CB 108 l2] ++ [C4 w2])).
  { apply (proj2 (rw_cells_app psegsS m (A + 120) [CB 108 l2] [C4 w2])). split; [exact H4|].
    cbn [cells_size csize]. replace (A + 120 + Z.of_nat 108) with (A + 228) by lia. exact H5. }
  assert (H345 : rw_cells psegsS m (A + 112) ([C8 w] ++ [CB 108 l2] ++ [C4 w2])).
  { apply (proj2 (rw_cells_app psegsS m (A + 112) [C8 w] _)). split; [exact H3|].
    cbn [cells_size csize]. replace (A + 112 + Z.of_nat 8) with (A + 120) by lia. exact H45. }
  assert (H2345 : rw_cells psegsS m (A + 68) ([CB 44 l1] ++ [C8 w] ++ [CB 108 l2] ++ [C4 w2])).
  { apply (proj2 (rw_cells_app psegsS m (A + 68) [CB 44 l1] _)). split; [exact H2|].
    cbn [cells_size csize]. replace (A + 68 + Z.of_nat 44) with (A + 112) by lia. exact H345. }
  assert (H12345 : rw_cells psegsS m (A + 64) ([C4 w1] ++ [CB 44 l1] ++ [C8 w] ++ [CB 108 l2] ++ [C4 w2])).
  { apply (proj2 (rw_cells_app psegsS m (A + 64) [C4 w1] _)). split; [exact H1|].
    cbn [cells_size csize]. replace (A + 64 + Z.of_nat 4) with (A + 68) by lia. exact H2345. }
  assert (H012345 : rw_cells psegsS m A ([CB 64 l0] ++ [C4 w1] ++ [CB 44 l1] ++ [C8 w] ++ [CB 108 l2] ++ [C4 w2])).
  { apply (proj2 (rw_cells_app psegsS m A [CB 64 l0] _)). split; [exact H0|].
    cbn [cells_size csize]. replace (A + Z.of_nat 64) with (A + 64) by lia. exact H12345. }
  destruct (rw_cells_forget psegsS m A _ H012345) as (junk & J). exists junk. exact J.
Qed.

 
Lemma locals_split4 : forall m A l0 w1 l1 w l2 w2,
  rw_cells psegsS m A [CB 64 l0; C4 w1; CB 44 l1; C8 w; CB 108 l2; C4 w2] ->
  rw_cells psegsS m A [CB 64 l0] /\ rw_cells psegsS m (A + 64) [C4 w1] /\ rw_cells psegsS m (A + 68) [CB 44 l1] /\
  rw_cells psegsS m (A + 112) [C8 w] /\ rw_cells psegsS m (A + 120) [CB 108 l2] /\ rw_cells psegsS m (A + 228) [C4 w2].
Proof.
  intros m A l0 w1 l1 w l2 w2 H.
  change [CB 64 l0; C4 w1; CB 44 l1; C8 w; CB 108 l2; C4 w2]
    with ([CB 64 l0] ++ [C4 w1] ++ [CB 44 l1] ++ [C8 w] ++ [CB 108 l2] ++ [C4 w2]) in H.
  apply rw_cells_app in H as [H0 H]. cbn [cells_size csize] in H.
  apply rw_cells_app in H as [H1 H]. cbn [cells_size csize] in H.
  apply rw_cells_app in H as [H2 H]. cbn [cells_size csize] in H.
  apply rw_cells_app in H as [H3 H]. cbn [cells_size csize] in H.
  apply rw_cells_app in H as [H4 H5]. cbn [cells_size csize] in H5.
  match type of H1 with rw_cells _ _ ?X _ => replace X with (A + 64) in H1 by lia end.
  match type of H2 with rw_cells _ _ ?X _ => replace X with (A + 68) in H2 by lia end.
  match type of H3 with rw_cells _ _ ?X _ => replace X with (A + 112) in H3 by lia end.
  match type of H4 with rw_cells _ _ ?X _ => replace X with (A + 120) in H4 by lia end.
  match type of H5 with rw_cells _ _ ?X _ => replace X with (A + 228) in H5 by lia end.
  split; [exact H0|]. split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4| exact H5].
Qed.

Lemma pws_set_pc4 : forall (c : vmc) p, pws (set_pc c p) = pws c.
Proof. intros [] p. reflexivity. Qed.

Lemma presS_mono4 : forall {rc : runConstT} F (W W' : Z -> Prop) m m', (forall a, W a -> W' a) -> presS F W m m' -> presS F W' m m'.
Proof.
  intros rc F W W' m m' HW P a Ha HC. apply P; [exact Ha|].
  destruct HC as [[H1 H2]|HC]; [left; split; [exact H1| intros X; apply H2; apply HW; exact X]| right; exact HC].
Qed.

 
Lemma pend_err14_4 : forall ds rc p b, DeflateApi2.deflatePending14_m ds = (rc, p, b) -> rc = Z_STREAM_ERROR -> p = 0 /\ b = 0.
Proof.
  intros ds rc p b E R. unfold DeflateApi2.deflatePending14_m in E.
  destruct (Deflate.deflateStateCheck ds); [injection E as _ <- <-; split; reflexivity|].
  lazymatch type of E with (if ?cnd then _ else _) = _ => destruct cnd end; injection E as E1 _ _; subst rc;
    unfold Z_BUF_ERROR, Z_STREAM_ERROR, Z_OK in *; discriminate.
Qed.

Lemma pws_vnote4 : forall fold l v n e, pws (P_vnote.vnote_vmc_f fold l v n e) = pws v.
Proof. intros fold l v n e. unfold pws, P_vnote.vnote_vmc_f. destruct v; reflexivity. Qed.

Lemma nm_line4_len : forall z, zlength (nm_linePS z) <= 239.
Proof.
  intros z. unfold nm_linePS. destruct (zs_msg z =? MSG_NULL).
  - vm_compute. discriminate.
  - unfold zlength. rewrite length_firstn. lia.
Qed.

Lemma rc_okZ_eq4 : forall r, ZArmsD.rc_okZ r = (if r =? 0 then 0 else 1).
Proof. intros r. unfold ZArmsD.rc_okZ, Z_OK, DSL_OK, DSL_LIBERR. reflexivity. Qed.

Lemma implMD_ret_bind4 : forall {A B} (a : A) (k : A -> MD PState bptr DslZlibS.zt DslZlibS.zobj B) (d : DS) st Q ms,
  implM psegsS (k a d) st Q ms -> implM psegsS (bindD (ret a) k d) st Q ms.
Proof.
  intros A B a k d st Q ms H0.
  eapply implMD_bind with (Q1 := fun p s' ms' => p = (a, d) /\ s' = st /\ ms' = ms).
  - apply implMD_ret. apply evt_done. auto.
  - intros a' d' s' ms' (E & -> & ->). inversion E; subst. exact H0.
Qed.

 
Lemma rw_cells_C8_eq4 : forall m A (x y : word), rw_cells psegsS m A [C8 x] -> rw_cells psegsS m A [C8 y] -> x = y.
Proof.
  intros m A x y R1 R2.
  pose proof (rw_cells_bytes_at _ _ _ _ R1) as (_ & _ & H1). pose proof (rw_cells_bytes_at _ _ _ _ R2) as (_ & _ & H2).
  cbn [cells_bytes cbytes] in H1, H2. rewrite !app_nil_r in H1, H2.
  assert (E : le8 x = le8 y).
  { apply List.nth_error_ext. intros i. pose proof (length_le8 x) as Lx. pose proof (length_le8 y) as Ly.
    destruct (Nat.lt_ge_cases i 8) as [LT|GE].
    - rewrite <- (H1 i ltac:(lia)), <- (H2 i ltac:(lia)). reflexivity.
    - rewrite (proj2 (nth_error_None (le8 x) i)) by lia. rewrite (proj2 (nth_error_None (le8 y) i)) by lia. reflexivity. }
  rewrite <- (le_bytes_to_word_le8 x), <- (le_bytes_to_word_le8 y), E. reflexivity.
Qed.

Lemma land_lor_self4 : forall a b, Z.land (Z.lor a b) b = b.
Proof. intros a b. apply Z.bits_inj. intros i. rewrite Z.land_spec, Z.lor_spec. destruct (Z.testbit a i), (Z.testbit b i); reflexivity. Qed.

 
Lemma d_h_sd_h4 : forall (d : DS) h, d_h (sd_h d h) = h.
Proof. intros [] h. reflexivity. Qed.
Lemma nthN_set_nthN_same4 : forall {A} i (l : list A) v dflt, (N.to_nat i < length l)%nat -> nthN i (set_nthN i l v) dflt = v.
Proof. intros A i l v dflt H. rewrite nthN_nth, set_nthN_set_nth. apply nth_set_nth_same. exact H. Qed.
Lemma def_slot_set_nth4 : forall (d : DS) slot z ds n, (N.to_nat slot < length (d_h d))%nat ->
  nthN slot (d_h (LibRepDef_r2.def_slot_set d slot z ds n)) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := n |}.
Proof. intros d slot z ds n L. unfold LibRepDef_r2.def_slot_set. rewrite d_h_sd_h4. apply nthN_set_nthN_same4. exact L. Qed.

 
Lemma hstore_mf0_4 : forall k (d0 d : DS) hs, mf k d0 d -> mf 0 d (sd_h d hs).
Proof.
  intros k d0 d hs F. pose proof (mf_pc _ _ _ F). pose proof (mf_fe _ _ _ F).
  destruct d; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.

Section Arm4Body.
  Context {rc : runConstT}.
  Variable librep    : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp        : option DslZlibS.zobj -> Z -> Prop.
   
  Variable srep_def  : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable trep      : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp       : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Prop.

   
  Hypothesis LR_FRAME : LR_FRAME_lawS librep.
  Hypothesis LR_VM : LR_VM_lawS librep.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawS hp.
  Hypothesis LR_HP_SOME : LR_HP_SOME_lawS hp.
  Hypothesis LR_ZSTRM : LR_ZSTRM_lawS librep.
  Hypothesis LR_BLKS : LR_BLKS_lawS librep.
  Hypothesis LR_ZTINV : LR_ZTINV_lawS librep.
   
  Hypothesis LibRepCur_def_cells_r2 : LibRepCur_def_cells_r2_stmt librep hp.
  Hypothesis LibRepCur_def_frame_r2 : LibRepCur_def_frame_r2_stmt librep hp.
  Hypothesis LibRepCur_def_rdi_r2 : LibRepCur_def_rdi_r2_stmt librep hp.
  Hypothesis LR_DEF_MSG : LR_DEF_MSG_stmt librep.
   
  Hypothesis LR_SLOT_DEFHDR_ZS : HdNewT.LR_SLOT_DEFHDR_ZS_lawS librep srep_def trep tfp.
  Hypothesis TREP_FP : HdNewT.TREP_FP_T trep tfp.
  Hypothesis TREP_FRAME : HdNewT.TREP_FRAME_T trep tfp.
  Hypothesis ZD2 : ZdStmt2DP.zd_lib2DP srep_def trep.
  Hypothesis SREP_RDI : forall m L HA pv z ds, srep_def m L HA pv z ds -> ZdRdiDefU.dsk_rdi ds z.
  Hypothesis SREP_R4 : forall m L HA pv z ds, srep_def m L HA pv z ds ->
    ZdRdiStmtU.rdi_r4 ds /\ 0 <= zs_total_in z < 2^64 /\ 0 <= zs_total_out z < 2^64 /\ -2^31 <= zs_data_type z < 2^31.
  Hypothesis TREP_EXTRA : forall m t LA HA g, trep m t LA HA ->
    Forall (fun b => 0 <= b < 256) (match GzHeader.gzh_extra (hd_lookup (DslZlibS.zt_heads t) g) with Some l => l | None => [] end).
   
  Hypothesis TW : towrite_stmt.
  Hypothesis DPAR : deflateParams_siteOS_stmt.
  Hypothesis DPEND : deflatePending_siteOS_stmt librep hp.
  Hypothesis NOTE : note_siteGS_stmt.
  Hypothesis REPORT : report_siteGPS_stmt.
  Hypothesis NMSG : note_msg_siteOS_stmt.

   
  Lemma exit4 : forall F (d d' : DS) (m m' : mem) (sv : list word) (gp tp : word) (st' : PState) (rcv : Z)
      (l0 l1 l2 : list byte) (jp hw jb : word)
      (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32),
    frm0 fc' -> 0 <= rcv <= 2 -> MemInvS librep hp F d' st' m' ->
    rw_cells psegsS m' (ac_sp F - S_DS_FRAME) [CB 64 l0] -> rw_cells psegsS m' (ac_sp F - S_DS_FRAME + 64) [C4 jp] ->
    rw_cells psegsS m' (ac_sp F - S_DS_FRAME + 68) [CB 44 l1] -> rw_cells psegsS m' (ac_sp F - S_DS_FRAME + 112) [C8 hw] ->
    rw_cells psegsS m' (ac_sp F - S_DS_FRAME + 120) [CB 108 l2] -> rw_cells psegsS m' (ac_sp F - S_DS_FRAME + 228) [C4 jb] ->
    rw_cells psegsS m' (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv) ->
    presS F (winArmS F) m m' -> arm_frame d d' ->
    arm_postS librep hp F 4%N d m sv gp tp (rcv, d') st'
      (MS (mkR ra (Z_to_bv 64 (ac_sp F - S_DS_FRAME)) gp tp t0 t1 t2 s0 (Z_to_bv 64 rcv) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6) FR' (Z_to_bv 64 S_DEPI) fc' None m' (seg_rom psegsS)).
  Proof using.
    intros until fc'. intros FC RR MS L0 P64 L1 HN L2 P228 SV PR AF.
    destruct (locals_close4 m' (ac_sp F - S_DS_FRAME) l0 jp l1 hw l2 jb L0 P64 L1 HN L2 P228) as (loc' & LOC).
    unfold arm_postS. cbv beta iota.
    exists ra, t0, t1, t2, s0, a0, a1, a2, a3, a4, a5, a6, a7, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, t3, t4, t5, t6, FR', fc', m', loc'.
    split; [reflexivity|]. split; [exact FC|]. split; [exact RR|]. split; [exact MS|].
    split; [exact SV|]. split; [exact LOC|]. split; [exact PR| exact AF].
  Qed.

   
  Lemma lib_not_client4 : forall F st (LA LBL : list block) (m : mem) b, RHEAP st (ac_lb F ++ LA ++ LBL) m -> In b LA ->
    forall a, blk_addr b <= a < blk_addr b + blk_size b -> ~ in_block (ac_lb F) a.
  Proof using.
    intros F st LA LBL m b HP Hb a Ha (b' & Hb' & Hr).
    assert (INb : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
    assert (Hb'L : In b' (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb').
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
    assert (NE : blk_id b' <> blk_id b).
    { exact (PA_minv.nodup_map_split blk_id (ac_lb F) (LA ++ LBL) b' b ND Hb' ltac:(apply in_or_app; left; exact Hb)). }
    pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP Hb'L INb NE) as DJ. clear - DJ Ha Hr. lia.
  Qed.

   
  Lemma presS_libblk4 : forall F st (LA LBL : list block) (m m' : mem) (W : Z -> Prop) (b : block) (IV : list (Z * Z)),
    sactx_ok F -> RHEAP st (ac_lb F ++ LA ++ LBL) m -> In b LA ->
    Forall (fun iv : Z * Z => blk_addr b <= fst iv /\ snd iv <= blk_addr b + blk_size b) IV ->
    munch IV m m' -> wmono psegsS m m' -> presS F W m m'.
  Proof using.
    intros F st LA LBL m m' W b IV AOK HP Hb FI MU WM a Ha HC.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof (@ATOP_lo rc) as AL. unfold ARM_STACK_S, S_DS_FRAME in ALS.
    assert (INb : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INb) as (R1 & R2 & R3 & R4 & R5).
    assert (NB : ~ (blk_addr b <= a < blk_addr b + blk_size b)).
    { intros Hin. unfold pclientS in HC. destruct HC as [[HS _]|[HC|[HC _]]].
      - unfold S_DS_FRAME in HS. clear - HS Hin R4 ALO ALS. lia.
      - exact (lib_not_client4 F st LA LBL m b HP Hb a Hin HC).
      - unfold PRELRO_LO, GLOBALS_TOP in HC. cbn in HC, R5. clear - HC Hin R5. lia. }
    split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia.
    clear - FI NB. induction FI as [|[l h] IV' X FI' IH]; cbn [outside]; [exact I|]. cbn [fst snd] in X.
    split; [intros R; apply NB; lia| exact IH].
  Qed.

   
  Lemma strm_blk4 : forall F (D : DS) st (m : mem) c (slot : N) (z : zstrm) (ds : deflate_state),
    sactx_ok F -> MemInvSc librep hp F D st m c -> (slot < 16)%N -> h_p (nthN slot (d_h D) h_empty) = Some (ZO_def z ds) ->
    exists LA LBL b, RHEAP st (ac_lb F ++ LA ++ LBL) m /\ In b LA /\ nthN slot (pws c) 0 = blk_addr b + 16
      /\ nthN slot (pws c) 0 + 112 <= blk_addr b + blk_size b /\ blk_addr b + blk_size b <= ATOP /\ 0 < blk_addr b
      /\ blk_addr b mod 16 = 0 /\ (blk_addr b + blk_size b <= AddrPS.img_lo \/ AddrPS.img_hi <= blk_addr b).
  Proof using LR_ZSTRM.
    intros F D st m c slot z ds AOK MC SLT HPS.
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CBK & LR & _).
    destruct (LR_ZSTRM m D (pws c) LA LBL slot _ LR SLT HPS ltac:(left; exists z, ds; reflexivity)) as (p & A & t & IN & E16 & E112).
    apply PA_fr_lib.In_lib_arena in IN.
    assert (INb : In (p, A, t) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact IN).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INb) as (R1 & R2 & R3 & R4 & R5).
    exists LA, LBL, (p, A, t). cbn [blk_addr blk_size fst snd] in *.
    split; [exact HP|]. split; [exact IN|]. split; [exact E16|]. split; [exact E112|]. split; [exact R4|].
    split; [exact R1|]. split; [exact R2| exact R5].
  Qed.

   
   
   
  Lemma msg_tail4 : forall F (d : DS) (m : mem) (sv : list word) (st : PState) (k : Z) (D : DS) (mN : mem) (c : vmc)
      (slot : N) (z : zstrm) (ds' : deflate_state) (hn' pv rcz : Z)
      (l0 l1 l2 : list byte) (jp hw jb : word)
      (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    sactx_ok F -> arm_room d -> length sv = 13%nat -> mf k d D -> 0 <= k -> 239 * (k + 1) <= ARM_OUT_MAX ->
    MemInvSc librep hp F D st mN c -> (slot < 16)%N ->
    nthN slot (d_h D) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds'); h_n := hn' |} -> nthN slot (pws c) 0 = pv ->
    -2^31 <= rcz < 2^31 ->
    rw_cells psegsS mN (ac_sp F - S_DS_FRAME) [CB 64 l0] -> rw_cells psegsS mN (ac_sp F - S_DS_FRAME + 64) [C4 jp] ->
    rw_cells psegsS mN (ac_sp F - S_DS_FRAME + 68) [CB 44 l1] -> rw_cells psegsS mN (ac_sp F - S_DS_FRAME + 112) [C8 hw] ->
    rw_cells psegsS mN (ac_sp F - S_DS_FRAME + 120) [CB 108 l2] -> rw_cells psegsS mN (ac_sp F - S_DS_FRAME + 228) [C4 jb] ->
    rw_cells psegsS mN (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv) ->
    presS F (winArmS F) m mN -> frm0 fc ->
    implM psegsS (bindD (ZArmsGen.note_msg ps_so set_so_ps z) (fun _ => ret (ZArmsD.rc_okZ rcz)) D) st
      (arm_postS librep hp F 4%N d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP))
      (MS (mkR y1 (Z_to_bv 64 (ac_sp F - S_DS_FRAME)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) y5 y6 y7 (Z_to_bv 64 (ac_sp F + S_V_OFF))
               (Z_to_bv 64 rcz) y10 y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 pv) y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          FR (Z_to_bv 64 S4_MSG) fc None mN (seg_rom psegsS)).
  Proof using LR_FRAME LR_VM LR_ZSTRM LibRepCur_def_cells_r2 LibRepCur_def_frame_r2 LR_DEF_MSG TW NMSG.
    intros until fc. intros AOK ROOM LSV MFD K0 KB MC SLT NTH PWS RCR L0 P64 L1 HN L2 P228 SV PR FC.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_S, S_TR_FRAME, S_DS_FRAME in *. pose proof PA_fr_lib.S_V_OFF_val as EVO.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in *.
    assert (ND : (S_VNOTE_DEPTH <=? 16384) = true) by (vm_compute; reflexivity). apply Z.leb_le in ND.
    assert (SPD16 : (ac_sp F - 336) mod 16 = 0) by (rewrite Zminus_mod, A16; reflexivity).
    assert (PCD : d_pc D <= d_fe D) by exact (PA_model.mf_pcfe _ _ _ MFD).
    assert (OBD : d_out_bytes D + 239 < 2^63).
    { pose proof (mf_out_bytes _ _ _ MFD) as OBm. clear - OBm RM3 KB K0. lia. }
    assert (HPS : h_p (nthN slot (d_h D) h_empty) = Some (ZO_def z ds')) by (rewrite NTH; reflexivity).
    destruct (LibRepCur_def_cells_r2 F D st mN c slot z ds' AOK MC SLT HPS) as (PVP & PVT & _).
    rewrite PWS in PVP, PVT.
    pose proof MC as (LA & LBL & V0 & REL & WF & CH & SCR & HP & CBK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & GZB).
    destruct (LR_DEF_MSG mN D (pws c) LA LBL slot z ds' hn' LR SLT NTH) as (ma & ZM & MSG & PV8). rewrite PWS in MSG, PV8.
     
    apply PA_fr_lib.implM_prefix'.
    eapply b_s5. apply evt_done.
    eapply implMD_bind.
    { eapply (NMSG librep hp LR_FRAME LR_VM TW F (ac_sp F - 336) D st mN c z pv ma []);
        [ exact AOK | exact MC | apply rw_cells_nil4; lia | cbn [cells_size Z.of_nat]; unfold S_DS_FRAME; lia | exact SPD16
        | unfold S_DS_FRAME; lia | lia | exact ZM | exact MSG | exact PV8 | lia | lia | exact OBD | exact FC ]. }
    cbv beta. intros [] dN stN msN PON.
    destruct PON as (o0 & o1 & o2 & h0 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & o3 & o4 & o5 & o6 & FRN & fcN & mM & -> & FCN & EdN & MCN
                     & FRMN & PRN & MUN & WMN).
    cbn [snd] in EdN, MCN. subst dN.
    set (lN := nm_linePS z) in *.
    set (DN := PA_model.vnote_d true lN D) in *.
    set (cN := P_vnote.vnote_vmc_f true lN c (zlength lN) (P_vnote.vnote_emitted c (zlength lN))) in *.
    assert (LLN : zlength lN <= 239) by (subst lN; apply nm_line4_len).
    pose proof (PA_model.vnote_d_same true lN D) as (VA & VH & VT & VB & VP & VC & VS & VN & VPC & VFE & VL).
    assert (PWSN : nthN slot (pws cN) 0 = pv) by (subst cN; rewrite pws_vnote4; exact PWS).
    assert (HPSN : h_p (nthN slot (d_h DN) h_empty) = Some (ZO_def z ds')) by (subst DN; rewrite VH; exact HPS).
    pose proof (PA_model.vnote_d_mf true lN D LLN PCD) as MFN.
    pose proof (mf_trans _ _ _ _ _ MFD MFN K0 ltac:(lia)) as MF1.
    rewrite (ret_pc_even S4_RET_MSG) by (unfold S4_RET_MSG; cbn; lia).
    apply implMD_ret.
     
    destruct (LibRepCur_def_cells_r2 F DN stN mM cN slot z ds' AOK MCN SLT HPSN) as (_ & _ & ni & ai & no & ao & CUR).
    rewrite PWSN in CUR. unfold zs_curwR in CUR. destruct CUR as (CNI & CAI & CNO & CAO).
    change AddrPS.o_z_stream__next_in with 0 in CNI. rewrite Z.add_0_r in CNI.
    change AddrPS.o_z_stream__avail_in with 8 in CAI.
    change AddrPS.o_z_stream__next_out with 24 in CNO.
    change AddrPS.o_z_stream__avail_out with 32 in CAO.
    destruct (strm_blk4 F DN stN mM cN slot z ds' AOK MCN SLT HPSN) as (LAz & LBLz & bz & HPz & INz & E16 & E112 & EZT & BZ0 & BZ16 & BZI).
    rewrite PWSN in E16, E112.
    pose proof MCN as (LAN & LBLN & _ & _ & _ & _ & _ & HPN & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMIN & _).
    eapply (b_s6 _ (ac_sp F - 336) (ac_sp F + S_V_OFF) pv rcz no ao mM); [lia| lia| exact RCR| exact MEMIN| exact CNO| exact CAO|].
    intros mF MUF WMF MIF C24 C32.
    rewrite <- rc_okZ_eq4.
     
    assert (MCF : MemInvSc librep hp F DN stN mF cN).
    { eapply (LibRepCur_def_frame_r2 F DN stN mM mF cN slot z ds' ni ai (Z_to_bv 64 0) (Z_to_bv 64 0) AOK MCN SLT HPSN);
        [| exact WMF| exact MIF|].
      - rewrite PWSN. intros x Ox. apply MUF. unfold cur_ivlsR in Ox. cbn [outside] in Ox |- *.
        change AddrPS.o_z_stream__next_in with 0 in Ox. change AddrPS.o_z_stream__avail_in with 8 in Ox.
        change AddrPS.o_z_stream__next_out with 24 in Ox. change AddrPS.o_z_stream__avail_out with 32 in Ox.
        destruct Ox as (O1 & O2 & _). repeat split; try exact I; lia.
      - rewrite PWSN. unfold zs_curwR.
        change AddrPS.o_z_stream__next_in with 0. change AddrPS.o_z_stream__avail_in with 8.
        change AddrPS.o_z_stream__next_out with 24. change AddrPS.o_z_stream__avail_out with 32. rewrite Z.add_0_r.
        split; [eapply rw_cells_transport; [exact CNI| exact MUF| exact WMF| cbn; repeat split; try exact I; lia]|].
        split; [eapply rw_cells_transport; [exact CAI| exact MUF| exact WMF| cbn; repeat split; try exact I; lia]|].
        split; [exact C24| exact C32]. }
     
    assert (KEEPN : forall A cs, rw_cells psegsS mN A cs -> ac_sp F - 336 <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F + S_V_OFF ->
                      rw_cells psegsS mF A cs).
    { intros A cs H HA HB.
      assert (HM : rw_cells psegsS mM A cs).
      { eapply PA_hnO.rw_cells_presS_keepO; [exact H| exact PRN| unfold S_DS_FRAME; lia| lia|].
        intros a Ha X. unfold winVS in X. lia. }
      eapply rw_cells_transport; [exact HM| exact MUF| exact WMF| cbn; repeat split; try exact I; lia]. }
    pose proof (KEEPN _ _ L0 ltac:(lia) ltac:(cbn; lia)) as L0F. pose proof (KEEPN _ _ P64 ltac:(lia) ltac:(cbn; lia)) as P64F.
    pose proof (KEEPN _ _ L1 ltac:(lia) ltac:(cbn; lia)) as L1F. pose proof (KEEPN _ _ HN ltac:(lia) ltac:(cbn; lia)) as HNF.
    pose proof (KEEPN _ _ L2 ltac:(lia) ltac:(cbn; lia)) as L2F. pose proof (KEEPN _ _ P228 ltac:(lia) ltac:(cbn; lia)) as P228F.
    pose proof (KEEPN _ _ SV ltac:(unfold S_DS_SAVES_OFF; lia) ltac:(rewrite cells_size_map_C8_4, LSV; unfold S_DS_SAVES_OFF; lia)) as SVF.
    clear KEEPN.
    assert (PRF : presS F (winArmS F) m mF).
    { eapply PA_fr_lib.presS_trans; [exact PR|].
      eapply PA_fr_lib.presS_trans; [eapply presS_mono4; [| exact PRN]; intros a X; left; exact X|].
      eapply (presS_libblk4 F stN LAz LBLz mM mF (winArmS F) bz [(pv + 24, pv + 36)]); [exact AOK| exact HPz| exact INz| | exact MUF| exact WMF].
      repeat constructor; cbn [fst snd]; lia. }
    apply evt_done. change (Z_to_bv 64 S4_EXIT) with (Z_to_bv 64 S_DEPI).
    eapply exit4; [exact FCN| rewrite rc_okZ_eq4; destruct (rcz =? 0); lia| exists cN; exact MCF| exact L0F| exact P64F| exact L1F| exact HNF| exact L2F
      | exact P228F| exact SVF| exact PRF|].
    eapply mf_arm_frame; [exact MF1| unfold ARM_OUT_MAX, ARM_NOTES_MAX; clear - KB; lia].
  Qed.

   
   
   
  Definition note_tail4_stmt : Prop :=
    forall F (d : DS) (m : mem) (sv : list word) (st : PState) (k : Z) (D : DS) (mP : mem) (c : vmc)
      (slot : N) (z : zstrm) (ds' : deflate_state) (hn' pv sout oc ao A2 lvl stg rcz pend bits : Z) (outl : list Z)
      (l0 l1 l2 : list byte) (hw : word)
      (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    sactx_ok F -> arm_room d -> length sv = 13%nat -> mf k d D -> 0 <= k -> 239 * (k + 3) <= ARM_OUT_MAX ->
    MemInvSc librep hp F D st mP c -> (slot < 16)%N ->
    nthN slot (d_h D) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds'); h_n := hn' |} -> nthN slot (pws c) 0 = pv ->
    -1 <= lvl <= 9 -> 0 <= stg <= 4 -> -2^31 <= rcz < 2^31 -> 0 <= pend < 2^32 -> -2^31 <= bits < 2^31 ->
    0 <= oc <= 16384 -> zlength outl <= oc -> ao = oc - zlength outl -> Forall (fun b => 0 <= b < 256) outl ->
    sout = A2 + 16 -> 0 < A2 -> A2 + 16400 <= ATOP -> (A2 + 16400 <= AddrPS.img_lo \/ AddrPS.img_hi <= A2) ->
    bytes_at psegsS mP sout (to_bytes outl) ->
    rw_cells psegsS mP (pv + 32) [C4 (Z_to_bv 64 ao)] -> rw_cells psegsS mP AddrPS.d_sc_out [C8 (Z_to_bv 64 sout)] ->
    rw_cells psegsS mP (ac_sp F - S_DS_FRAME) [CB 64 l0] -> rw_cells psegsS mP (ac_sp F - S_DS_FRAME + 64) [C4 (Z_to_bv 64 pend)] ->
    rw_cells psegsS mP (ac_sp F - S_DS_FRAME + 68) [CB 44 l1] -> rw_cells psegsS mP (ac_sp F - S_DS_FRAME + 112) [C8 hw] ->
    rw_cells psegsS mP (ac_sp F - S_DS_FRAME + 120) [CB 108 l2] -> rw_cells psegsS mP (ac_sp F - S_DS_FRAME + 228) [C4 (Z_to_bv 64 bits)] ->
    rw_cells psegsS mP (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv) ->
    presS F (winArmS F) m mP -> frm0 fc ->
    implM psegsS (bindD (znote ps_so set_so_ps (params_line4S lvl stg rcz pend bits))
                   (fun _ => bindD (match outl with [] => DslPrimD.ret tt | o :: os => zreport ps_so set_so_ps (DslBytes.s "  out") rcz (o :: os) end)
                   (fun _ => bindD (ZArmsGen.note_msg ps_so set_so_ps z)
                   (fun _ => DslPrimD.ret (ZArmsD.rc_okZ rcz)))) D) st
      (arm_postS librep hp F 4%N d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP))
      (MS (mkR y1 (Z_to_bv 64 (ac_sp F - S_DS_FRAME)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) y5 y6 y7 (Z_to_bv 64 (ac_sp F + S_V_OFF))
               (Z_to_bv 64 rcz) y10 y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 pv) (Z_to_bv 64 lvl) (Z_to_bv 64 stg)
               (Z_to_bv 64 S4_STATICS) (Z_to_bv 64 oc) y23 y24 y25 y26 y27 y28 y29 y30 y31)
          FR (Z_to_bv 64 S4_RET_PEND) fc None mP (seg_rom psegsS)).

  Lemma note_tail4 : note_tail4_stmt.
  Proof using LR_FRAME LR_VM LR_ZSTRM LibRepCur_def_cells_r2 LibRepCur_def_frame_r2 LR_DEF_MSG TW NOTE REPORT NMSG.
    unfold note_tail4_stmt.
    intros until fc. intros AOK ROOM LSV MFD K0 KB MC SLT NTH PWS LVR STR RCR PDR PBR OCR OLEN EAO OUTB ESO A2P A2T A2I OUT
           CAO CSO L0 P64 L1 HN L2 P228 SV PR FC.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_S, S_TR_FRAME, S_DS_FRAME in *. pose proof PA_fr_lib.S_V_OFF_val as EVO.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in *.
    assert (ND : (S_VNOTE_DEPTH <=? 16384) = true) by (vm_compute; reflexivity). apply Z.leb_le in ND.
    assert (SPD16 : (ac_sp F - 336) mod 16 = 0) by (rewrite Zminus_mod, A16; reflexivity).
    assert (PCD : d_pc D <= d_fe D) by exact (PA_model.mf_pcfe _ _ _ MFD).
    assert (OBD : d_out_bytes D + 239 < 2^63).
    { pose proof (mf_out_bytes _ _ _ MFD) as OBm. clear - OBm RM3 KB K0. lia. }
    assert (HPS : h_p (nthN slot (d_h D) h_empty) = Some (ZO_def z ds')) by (rewrite NTH; reflexivity).
    destruct (strm_blk4 F D st mP c slot z ds' AOK MC SLT HPS) as (LAz & LBLz & bz & HPz & INz & E16 & E112 & EZT & BZ0 & BZ16 & BZI).
    rewrite PWS in E16, E112.
    assert (SCA : AddrPS.img_lo <= AddrPS.d_sc_out /\ AddrPS.d_sc_out + 8 <= AddrPS.img_hi) by (cbn; lia).
    assert (IMGT : AddrPS.img_hi <= ATOP) by (clear - AL; cbn; lia).
    pose proof MC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI & _).
     
    apply PA_fr_lib.implM_prefix'.
    eapply (b_s3 _ (ac_sp F - 336) (ac_sp F + S_V_OFF) pv pend bits); [lia| lia| exact MEMI| exact P64| exact P228|].
    apply evt_done.
    eapply implMD_bind.
    { eapply (NOTE librep hp LR_FRAME LR_VM TW F (ac_sp F - 336) D st mP c ZF_def_params_lvl _
                [PA_i lvl; PA_i stg; PA_i rcz; PA_u pend; PA_i bits] S4_FMT_PARAMS [] []).
      - exact AOK.
      - exact MC.
      - apply rw_cells_nil4; lia.
      - unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia.
      - exact SPD16.
      - unfold S_DS_FRAME; lia.
      - lia.
      - change (u64s []) with (cells_bytes []); apply rw_cells_bytes_at; apply rw_cells_nil4; lia.
      - vm_compute; reflexivity.
      - cbn [Pf_iface.args_static app].
        split; [apply S_A15_lib.arg_i_ofS; lia|].
        split; [apply S_A15_lib.arg_i_ofS; lia|].
        split; [apply S_A15_lib.arg_i_ofS; exact RCR|].
        split; [split; [exact PDR| apply sx32_u32_low4S; exact PDR]|].
        split; [split; [exact PBR| apply sx32_i32_low4S; exact PBR]| exact I].
      - apply zline_def_params4S; lia.
      - vm_compute; reflexivity.
      - exact (params_line4S_len lvl stg rcz pend bits).
      - exact (params_line4S_bytes lvl stg rcz pend bits).
      - match goal with |- context [zlength ?l] => change (zlength l) with 0 end; lia.
      - exact OBD.
      - exact FC. }
    cbv beta. intros [] d3 st3 ms3 PO3.
    destruct PO3 as (o0 & o1 & o2 & h0 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & o3 & o4 & o5 & o6 & FR3 & fc3 & m3 & -> & FC3 & Ed3 & MC3
                     & FRM3 & PR3 & MU3 & WM3).
    cbn [snd] in Ed3, MC3. subst d3.
    set (l1n := params_line4S lvl stg rcz pend bits) in *.
    set (D3 := PA_model.vnote_d true l1n D) in *.
    set (c3 := P_vnote.vnote_vmc_f true l1n c (zlength l1n) (P_vnote.vnote_emitted c (zlength l1n))) in *.
    pose proof (params_line4S_len lvl stg rcz pend bits) as LL1. fold l1n in LL1.
    pose proof (PA_model.vnote_d_same true l1n D) as (_ & VH3 & _).
    assert (PWS3 : nthN slot (pws c3) 0 = pv) by (subst c3; rewrite pws_vnote4; exact PWS).
    assert (NTH3 : nthN slot (d_h D3) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds'); h_n := hn' |}) by (subst D3; rewrite VH3; exact NTH).
    pose proof (PA_model.vnote_d_mf true l1n D ltac:(lia) PCD) as MFN3.
    pose proof (mf_trans _ _ _ _ _ MFD MFN3 K0 ltac:(lia)) as MF3.
    rewrite (ret_pc_even S4_RET_NOTE) by (unfold S4_RET_NOTE; cbn; lia).
     
    assert (KEEP3 : forall A cs, rw_cells psegsS mP A cs -> ac_sp F - 336 <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F + S_V_OFF ->
                      rw_cells psegsS m3 A cs).
    { intros A cs H HA HB. eapply PA_hnO.rw_cells_presS_keepO; [exact H| exact PR3| unfold S_DS_FRAME; lia| lia|].
      intros a Ha X. unfold winVS in X. lia. }
    pose proof (KEEP3 _ _ L0 ltac:(lia) ltac:(cbn; lia)) as L03. pose proof (KEEP3 _ _ P64 ltac:(lia) ltac:(cbn; lia)) as P643.
    pose proof (KEEP3 _ _ L1 ltac:(lia) ltac:(cbn; lia)) as L13. pose proof (KEEP3 _ _ HN ltac:(lia) ltac:(cbn; lia)) as HN3.
    pose proof (KEEP3 _ _ L2 ltac:(lia) ltac:(cbn; lia)) as L23. pose proof (KEEP3 _ _ P228 ltac:(lia) ltac:(cbn; lia)) as P2283.
    pose proof (KEEP3 _ _ SV ltac:(unfold S_DS_SAVES_OFF; lia) ltac:(rewrite cells_size_map_C8_4, LSV; unfold S_DS_SAVES_OFF; lia)) as SV3.
    clear KEEP3.
    assert (CAO3 : rw_cells psegsS m3 (pv + 32) [C4 (Z_to_bv 64 ao)]).
    { eapply rw_cells_transport; [exact CAO| exact MU3| exact WM3|].
      unfold note_siteGS.noteW_GS; cbn; repeat split; try exact I; lia. }
    assert (CSO3 : rw_cells psegsS m3 AddrPS.d_sc_out [C8 (Z_to_bv 64 sout)]).
    { eapply rw_cells_transport; [exact CSO| exact MU3| exact WM3|].
      unfold note_siteGS.noteW_GS; cbn; repeat split; try exact I; lia. }
    assert (OUT3 : bytes_at psegsS m3 sout (to_bytes outl)).
    { eapply bytes_at_transport; [exact OUT| exact MU3|].
      unfold note_siteGS.noteW_GS. rewrite PA_fr_lib.to_bytes_length. unfold zlength in OLEN.
      cbn; repeat split; try exact I; lia. }
    pose proof MC3 as (LA3 & LBL3 & _ & _ & _ & _ & _ & HP3 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI3 & _).
    assert (PR03 : presS F (winArmS F) m m3).
    { eapply PA_fr_lib.presS_trans; [exact PR| eapply presS_mono4; [| exact PR3]; intros a X; left; exact X]. }
    assert (OLN : 0 <= zlength outl) by (unfold zlength; lia).
     
    apply PA_fr_lib.implM_prefix'.
    eapply (b_s4 _ (ac_sp F - 336) (ac_sp F + S_V_OFF) pv oc ao sout _ m3);
      [ lia | lia | lia | exact MEMI3 | exact CAO3 | exact CSO3 | intros GE y10' | intros LT ].
    -  
      destruct outl as [|ob obs]; [| exfalso; unfold zlength in *; cbn [length] in *; lia].
      apply evt_done. cbn iota. apply implMD_ret_bind4.
      eapply (msg_tail4 F d m sv st3 (k + 1) D3 m3 c3 slot z ds' hn' pv rcz l0 l1 l2 _ hw _);
        [ exact AOK | exact ROOM | exact LSV | exact MF3 | lia | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia | exact MC3 | exact SLT | exact NTH3
        | exact PWS3 | exact RCR | exact L03 | exact P643 | exact L13 | exact HN3 | exact L23 | exact P2283 | exact SV3 | exact PR03 | exact FC3 ].
    -  
      destruct outl as [|ob obs]; [exfalso; unfold zlength in *; cbn [length] in *; lia|].
      replace (oc - ao) with (zlength (ob :: obs)) by lia.
      apply evt_done. cbn iota.
      assert (OB3 : d_out_bytes D3 + 239 < 2^63).
      { subst D3. pose proof (mf_out_bytes _ _ _ MF3) as OBm. clear - OBm RM3 KB K0. lia. }
      assert (PC3 : d_pc D3 <= d_fe D3) by exact (PA_model.mf_pcfe _ _ _ MF3).
      eapply implMD_bind.
      { eapply (REPORT librep hp LR_FRAME LR_VM TW F (ac_sp F - 336) D3 st3 m3 c3 (DslBytes.s "  out") (ob :: obs) S4_STR_OUT sout rcz []);
          [ exact AOK | exact MC3 | apply rw_cells_nil4; lia | unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia | exact SPD16
          | unfold S_DS_FRAME; lia | lia | vm_compute; reflexivity | cbn; lia | exact RCR | exact OUTB | exact OUT3 | lia
          | unfold zlength in *; lia | exact OB3 | exact FC3 ]. }
      cbv beta. intros [] d4 st4 ms4 PO4.
      destruct PO4 as (q0 & q1 & q2 & g0 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & q3 & q4 & q5 & q6 & FR4 & fc4 & m4 & -> & FC4 & Ed4 & MC4
                       & FRM4 & PR4 & MU4 & WM4).
      cbn [snd] in Ed4, MC4. subst d4.
      set (l2n := firstn 239 (report_line (DslBytes.s "  out") rcz (ob :: obs))) in *.
      set (D4 := PA_model.vnote_d true l2n D3) in *.
      set (c4 := P_vnote.vnote_vmc_f true l2n c3 (zlength l2n) (P_vnote.vnote_emitted c3 (zlength l2n))) in *.
      assert (LL2 : zlength l2n <= 239) by (subst l2n; unfold zlength; rewrite length_firstn; lia).
      pose proof (PA_model.vnote_d_same true l2n D3) as (_ & VH4 & _).
      assert (PWS4 : nthN slot (pws c4) 0 = pv) by (subst c4; rewrite pws_vnote4; exact PWS3).
      assert (NTH4 : nthN slot (d_h D4) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds'); h_n := hn' |}) by (subst D4; rewrite VH4; exact NTH3).
      pose proof (PA_model.vnote_d_mf true l2n D3 LL2 PC3) as MFN4.
      pose proof (mf_trans _ _ _ _ _ MF3 MFN4 ltac:(lia) ltac:(lia)) as MF4.
      rewrite (ret_pc_even S4_MSG) by (unfold S4_MSG; cbn; lia).
      assert (KEEP4 : forall A cs, rw_cells psegsS m3 A cs -> ac_sp F - 336 <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F + S_V_OFF ->
                        rw_cells psegsS m4 A cs).
      { intros A cs H HA HB. eapply PA_hnO.rw_cells_presS_keepO; [exact H| exact PR4| unfold S_DS_FRAME; lia| lia|].
        intros a Ha X. unfold winVS in X. lia. }
      pose proof (KEEP4 _ _ L03 ltac:(lia) ltac:(cbn; lia)) as L04. pose proof (KEEP4 _ _ P643 ltac:(lia) ltac:(cbn; lia)) as P644.
      pose proof (KEEP4 _ _ L13 ltac:(lia) ltac:(cbn; lia)) as L14. pose proof (KEEP4 _ _ HN3 ltac:(lia) ltac:(cbn; lia)) as HN4.
      pose proof (KEEP4 _ _ L23 ltac:(lia) ltac:(cbn; lia)) as L24. pose proof (KEEP4 _ _ P2283 ltac:(lia) ltac:(cbn; lia)) as P2284.
      pose proof (KEEP4 _ _ SV3 ltac:(unfold S_DS_SAVES_OFF; lia) ltac:(rewrite cells_size_map_C8_4, LSV; unfold S_DS_SAVES_OFF; lia)) as SV4.
      clear KEEP4.
      assert (PR04 : presS F (winArmS F) m m4).
      { eapply PA_fr_lib.presS_trans; [exact PR03| eapply presS_mono4; [| exact PR4]; intros a X; left; exact X]. }
      eapply (msg_tail4 F d m sv st4 (k + 1 + 1) D4 m4 c4 slot z ds' hn' pv rcz l0 l1 l2 _ hw _);
        [ exact AOK | exact ROOM | exact LSV | exact MF4 | lia | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia | exact MC4 | exact SLT | exact NTH4
        | exact PWS4 | exact RCR | exact L04 | exact P644 | exact L14 | exact HN4 | exact L24 | exact P2284 | exact SV4 | exact PR04 | exact FC4 ].
  Qed.

   
   
   
  Lemma par_tail4 : forall F (d : DS) (m : mem) (sv : list word) (st : PState) (k : Z) (dB : DS) (mB : mem) (c : vmc)
      (slot : N) (z : zstrm) (ds : deflate_state) (hn' pv sout A2 u lvl stg : Z) (jao : word)
      (l0 l1 l2 : list byte) (hw : word)
      (y1 y5 y6 y7 y9 y11 y12 y13 y14 y15 y16 y17 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    sactx_ok F -> arm_room d -> length sv = 13%nat -> mf k d dB -> 0 <= k -> 239 * (k + 3) <= ARM_OUT_MAX ->
    MemInvSc librep hp F dB st mB c -> dinvS dB -> dblkS dB -> (slot < 16)%N ->
    nthN slot (d_h dB) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn' |} -> Z.land hn' DEF_USED <> 0 ->
    nthN slot (pws c) 0 = pv ->
    0 <= u < 2^16 -> -1 <= lvl <= 9 -> 0 <= stg <= 4 ->
    sout = A2 + 16 -> 0 < A2 -> A2 + 16400 <= ATOP -> (A2 + 16400 <= AddrPS.img_lo \/ AddrPS.img_hi <= A2) ->
    zs_curwR mB pv (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 sout) jao ->
    rw_cells psegsS mB AddrPS.d_sc_out [C8 (Z_to_bv 64 sout)] ->
    rw_cells psegsS mB (ac_sp F - S_DS_FRAME) [CB 64 l0] -> rw_cells psegsS mB (ac_sp F - S_DS_FRAME + 64) [C4 (Z_to_bv 64 0)] ->
    rw_cells psegsS mB (ac_sp F - S_DS_FRAME + 68) [CB 44 l1] -> rw_cells psegsS mB (ac_sp F - S_DS_FRAME + 112) [C8 hw] ->
    rw_cells psegsS mB (ac_sp F - S_DS_FRAME + 120) [CB 108 l2] -> rw_cells psegsS mB (ac_sp F - S_DS_FRAME + 228) [C4 (Z_to_bv 64 0)] ->
    rw_cells psegsS mB (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv) ->
    presS F (winArmS F) m mB -> frm0 fc ->
    implM psegsS
      ((let '(ds', zr) := DeflateGz.deflateParams_pm (hd_lookup (DslZlibS.zt_heads (d_t dB)) (ds_gzhead ds)) ds (mkZCall [] (u mod 16385) z) lvl stg in
        let '(_, pending, bits) := DeflateApi2.deflatePending14_m ds' in
        bindD (ZArmsGen.hstore slot K_DEF (ZO_def (zr_strm zr) ds') hn')
          (fun _ => bindD (znote ps_so set_so_ps (params_line4S lvl stg (zr_rc zr) pending bits))
          (fun _ => bindD (match zr_output zr with [] => DslPrimD.ret tt | o :: os => zreport ps_so set_so_ps (DslBytes.s "  out") (zr_rc zr) (o :: os) end)
          (fun _ => bindD (ZArmsGen.note_msg ps_so set_so_ps (zr_strm zr))
          (fun _ => DslPrimD.ret (ZArmsD.rc_okZ (zr_rc zr))))))) dB) st
      (arm_postS librep hp F 4%N d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP))
      (MS (mkR y1 (Z_to_bv 64 (ac_sp F - S_DS_FRAME)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) y5 y6 y7 (Z_to_bv 64 (ac_sp F + S_V_OFF))
               y9 (Z_to_bv 64 u) y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 pv) (Z_to_bv 64 lvl) (Z_to_bv 64 stg)
               (Z_to_bv 64 S4_STATICS) y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          FR (Z_to_bv 64 S4_RET_U16) fc None mB (seg_rom psegsS)).
  Proof using LR_FRAME LR_VM LR_ZSTRM LR_BLKS LR_ZTINV LR_HP_SOME LR_HP_NZ LibRepCur_def_cells_r2 LibRepCur_def_frame_r2
              LibRepCur_def_rdi_r2 LR_DEF_MSG LR_SLOT_DEFHDR_ZS TREP_FP TREP_FRAME ZD2 SREP_RDI SREP_R4 TREP_EXTRA TW DPAR DPEND
              NOTE REPORT NMSG.
    intros until fc. intros AOK ROOM LSV MFD K0 KB MC DI BLK SLT NTH HNU PWS UR LVR STR ESO A2P A2T A2I CUR SCB
           L0 P64 L1 HN L2 P228 SV PR FC.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_S, S_TR_FRAME, S_DS_FRAME in *. pose proof PA_fr_lib.S_V_OFF_val as EVO.
    unfold ARM_OUT_MAX, ARM_NOTES_MAX in KB.
    assert (SPD16 : (ac_sp F - 336) mod 16 = 0) by (rewrite Zminus_mod, A16; reflexivity).
    assert (SCA : AddrPS.img_lo <= AddrPS.d_sc_out /\ AddrPS.d_sc_out + 8 <= AddrPS.img_hi) by (cbn; lia).
    assert (IMGT : AddrPS.img_hi <= ATOP) by (clear - AL; cbn; lia).
    assert (DD : (DEFLATEPARAMS_DEPTH_S <=? 65536) = true) by (vm_compute; reflexivity). apply Z.leb_le in DD.
    assert (HPS : h_p (nthN slot (d_h dB) h_empty) = Some (ZO_def z ds)) by (rewrite NTH; reflexivity).
    assert (HL : length (d_h dB) = 16%nat) by exact (vw_h_len _ (di_wfS _ DI)).
    destruct (strm_blk4 F dB st mB c slot z ds AOK MC SLT HPS) as (LAz & LBLz & bz & HPz & INz & E16 & E112 & EZT & BZ0 & BZ16 & BZI).
    rewrite PWS in E16, E112.
    pose proof MC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI & _).
    unfold zs_curwR in CUR. destruct CUR as (CNI & CAI & CNO & CAO).
    change AddrPS.o_z_stream__next_in with 0 in CNI. rewrite Z.add_0_r in CNI.
    change AddrPS.o_z_stream__avail_in with 8 in CAI.
    change AddrPS.o_z_stream__next_out with 24 in CNO.
    change AddrPS.o_z_stream__avail_out with 32 in CAO.
     
    pose proof (dblk_slotS dB slot z ds BLK HPS) as DBK.
    pose proof (LibRepCur_def_rdi_r2 F dB st mB c slot z ds AOK MC SLT HPS) as RDI.
     
    apply PA_fr_lib.implM_prefix'.
    eapply (b_s1 _ (ac_sp F - 336) (ac_sp F + S_V_OFF) pv u jao mB); [exact UR| lia| lia| exact MEMI| exact CAO|].
    intros m7 MU7 WM7 MI7 C327.
    set (oc := u mod 16385) in *.
    assert (OCR : 0 <= oc <= 16384) by (subst oc; pose proof (Z.mod_pos_bound u 16385 ltac:(lia)); lia).
    assert (T7 : forall A cs, rw_cells psegsS mB A cs -> (A + Z.of_nat (cells_size cs) <= pv + 32 \/ pv + 36 <= A) -> rw_cells psegsS m7 A cs).
    { intros A cs H HD. eapply rw_cells_transport; [exact H| exact MU7| exact WM7| cbn; split; [lia| exact I]]. }
    pose proof (T7 _ _ CNI ltac:(cbn; lia)) as CNI7. pose proof (T7 _ _ CAI ltac:(cbn; lia)) as CAI7.
    pose proof (T7 _ _ CNO ltac:(cbn; lia)) as CNO7.
    assert (MC7 : MemInvSc librep hp F dB st m7 c).
    { eapply (LibRepCur_def_frame_r2 F dB st mB m7 c slot z ds (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 sout) (Z_to_bv 64 oc) AOK MC SLT HPS);
        [| exact WM7| exact MI7|].
      - rewrite PWS. intros x Ox. apply MU7. unfold cur_ivlsR in Ox. cbn [outside] in Ox |- *.
        change AddrPS.o_z_stream__next_in with 0 in Ox. change AddrPS.o_z_stream__avail_in with 8 in Ox.
        change AddrPS.o_z_stream__next_out with 24 in Ox. change AddrPS.o_z_stream__avail_out with 32 in Ox.
        destruct Ox as (O1 & O2 & _). repeat split; try exact I; lia.
      - rewrite PWS. unfold zs_curwR.
        change AddrPS.o_z_stream__next_in with 0. change AddrPS.o_z_stream__avail_in with 8.
        change AddrPS.o_z_stream__next_out with 24. change AddrPS.o_z_stream__avail_out with 32. rewrite Z.add_0_r.
        split; [exact CNI7|]. split; [exact CAI7|]. split; [exact CNO7| exact C327]. }
    pose proof (T7 _ _ L0 ltac:(cbn; lia)) as L07. pose proof (T7 _ _ P64 ltac:(cbn; lia)) as P647.
    pose proof (T7 _ _ L1 ltac:(cbn; lia)) as L17. pose proof (T7 _ _ HN ltac:(cbn; lia)) as HN7.
    pose proof (T7 _ _ L2 ltac:(cbn; lia)) as L27. pose proof (T7 _ _ P228 ltac:(cbn; lia)) as P2287.
    pose proof (T7 _ _ SV ltac:(rewrite cells_size_map_C8_4, LSV; unfold S_DS_SAVES_OFF; lia)) as SV7.
    pose proof (T7 _ _ SCB ltac:(cbn in SCA |- *; lia)) as SC7.
    clear T7.
    assert (PR7 : presS F (winArmS F) m m7).
    { eapply PA_fr_lib.presS_trans; [exact PR|].
      eapply (presS_libblk4 F st LAz LBLz mB m7 (winArmS F) bz [(pv + 32, pv + 36)]); [exact AOK| exact HPz| exact INz| | exact MU7| exact WM7].
      repeat constructor; cbn [fst snd]; lia. }
    destruct (DeflateGz.deflateParams_pm (hd_lookup (DslZlibS.zt_heads (d_t dB)) (ds_gzhead ds)) ds (mkZCall [] oc z) lvl stg) as [ds' zr] eqn:EP.
    destruct (DeflateApi2.deflatePending14_m ds') as [[prc pend] pbits] eqn:EPD.
    cbv beta iota.
    rewrite <- PWS.
    eapply evt_cut.
    { eapply (DPAR librep hp srep_def trep tfp LR_FRAME LR_SLOT_DEFHDR_ZS TREP_FP TREP_FRAME LR_BLKS LR_ZTINV LR_HP_SOME LR_HP_NZ LR_ZSTRM
                ZD2 SREP_RDI SREP_R4 TREP_EXTRA F dB st m7 c slot z ds hn' lvl stg oc sout (ac_sp F - 336) []).
      - exact AOK.
      - exact MC7.
      - exact DI.
      - exact BLK.
      - apply rw_cells_nil4; lia.
      - unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia.
      - exact SPD16.
      - unfold S_DS_FRAME; lia.
      - lia.
      - exact SLT.
      - exact NTH.
      - exact HNU.
      - first [exact SC7| unfold PDSL_STATICS; exact SC7].
      - rewrite PWS. unfold zs_curwR.
        change AddrPS.o_z_stream__next_in with 0. change AddrPS.o_z_stream__avail_in with 8.
        change AddrPS.o_z_stream__next_out with 24. change AddrPS.o_z_stream__avail_out with 32. rewrite Z.add_0_r.
        split; [exact CNI7|]. split; [exact CAI7|]. split; [exact CNO7| exact C327].
      - lia.
      - exact OCR.
      - exact LVR.
      - exact STR.
      - exact (blk_d2_falseS ds lvl stg DBK).
      - right; exact (rdi_deflate_bad_falseS _ ds z _ _ _ RDI).
      - exact (blk_c1_falseS ds lvl stg DBK).
      - unfold S4_RET_PARAMS. vm_compute. reflexivity.
      - exact FC. }
    intros ms8 PO8. unfold dpar_postS in PO8. rewrite EP in PO8.
    destruct PO8 as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fc8 & m8 & -> & FC8 & RCR & MC8 & DI8
                     & CUR8 & OLEN & OUTB & OUT8 & SC8 & PR78 & FRM8).
    rewrite (ret_pc_even S4_RET_PARAMS) by (unfold S4_RET_PARAMS; cbn; lia).
    rewrite PWS in CUR8 |- *.
    set (dK := LibRepDef_r2.def_slot_set dB slot (zr_strm zr) ds' hn') in *.
    assert (NTHK : nthN slot (d_h dK) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := hn' |})
      by (subst dK; apply def_slot_set_nth4; rewrite HL; lia).
    assert (KEEP8 : forall A cs, rw_cells psegsS m7 A cs -> ac_sp F - 336 <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F + S_V_OFF ->
                      rw_cells psegsS m8 A cs).
    { intros A cs H HA HB. eapply PA_hnO.rw_cells_presS_keepO; [exact H| exact PR78| unfold S_DS_FRAME; lia| lia|].
      intros a Ha X. unfold winVS in X. lia. }
    pose proof (KEEP8 _ _ L07 ltac:(lia) ltac:(cbn; lia)) as L08. pose proof (KEEP8 _ _ P647 ltac:(lia) ltac:(cbn; lia)) as P648.
    pose proof (KEEP8 _ _ L17 ltac:(lia) ltac:(cbn; lia)) as L18. pose proof (KEEP8 _ _ HN7 ltac:(lia) ltac:(cbn; lia)) as HN8.
    pose proof (KEEP8 _ _ L27 ltac:(lia) ltac:(cbn; lia)) as L28. pose proof (KEEP8 _ _ P2287 ltac:(lia) ltac:(cbn; lia)) as P2288.
    pose proof (KEEP8 _ _ SV7 ltac:(unfold S_DS_SAVES_OFF; lia) ltac:(rewrite cells_size_map_C8_4, LSV; unfold S_DS_SAVES_OFF; lia)) as SV8.
    clear KEEP8.
    assert (PR8 : presS F (winArmS F) m m8).
    { eapply PA_fr_lib.presS_trans; [exact PR7| eapply presS_mono4; [| exact PR78]; intros a X; left; exact X]. }
     
    eapply b_s2.
    rewrite <- PWS.
    eapply evt_cut.
    { eapply (DPEND F (ac_sp F - 336) dK st m8 c [] slot (zr_strm zr) ds' hn' (Z_to_bv 64 0) (Z_to_bv 64 0)).
      - exact AOK.
      - exact MC8.
      - apply rw_cells_nil4; lia.
      - cbn; unfold DPD_PEND_OFF_S; lia.
      - unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia.
      - unfold DPD_BITS_OFF_S; lia.
      - exact SPD16.
      - unfold S_DS_FRAME; lia.
      - unfold DPD_DEPTH_S; lia.
      - exact SLT.
      - exact NTHK.
      - unfold DPD_PEND_OFF_S; exact P648.
      - unfold DPD_BITS_OFF_S; exact P2288.
      - unfold S4_RET_PEND. vm_compute. reflexivity.
      - exact FC8. }
    intros ms9 PO9. unfold dpd_postOS in PO9. rewrite EPD in PO9.
    destruct PO9 as (e0 & e1 & e2 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & e3 & e4 & e5 & e6 & fc9 & m9 & -> & FC9 & RCR9 & PDR & PBR
                     & MC9 & PC9 & BC9 & PR89 & MU9 & WM9 & FRM9).
    rewrite (ret_pc_even S4_RET_PEND) by (unfold S4_RET_PEND; cbn; lia).
    rewrite PWS.
    unfold DPD_PEND_OFF_S, DPD_BITS_OFF_S in PC9, BC9, PR89, MU9.
    assert (PC9' : rw_cells psegsS m9 (ac_sp F - 336 + 64) [C4 (Z_to_bv 64 pend)]).
    { revert PC9. destruct (prc =? Z_STREAM_ERROR) eqn:EQ; intros PC9; [| exact PC9].
      apply Z.eqb_eq in EQ. destruct (pend_err14_4 ds' prc pend pbits EPD EQ) as [E1 _]. rewrite E1. exact PC9. }
    assert (BC9' : rw_cells psegsS m9 (ac_sp F - 336 + 228) [C4 (Z_to_bv 64 pbits)]).
    { revert BC9. destruct (prc =? Z_STREAM_ERROR) eqn:EQ; intros BC9; [| exact BC9].
      apply Z.eqb_eq in EQ. destruct (pend_err14_4 ds' prc pend pbits EPD EQ) as [_ E2]. rewrite E2. exact BC9. }
    clear PC9 BC9.
    assert (T9 : forall A cs, rw_cells psegsS m8 A cs -> (A + Z.of_nat (cells_size cs) <= ac_sp F - 336 + 64 \/
                   (ac_sp F - 336 + 68 <= A /\ A + Z.of_nat (cells_size cs) <= ac_sp F - 336 + 228) \/ ac_sp F - 336 + 232 <= A) ->
                   ac_sp F - 336 <= A \/ A + Z.of_nat (cells_size cs) <= ac_lo F -> rw_cells psegsS m9 A cs).
    { intros A cs H HD HA. eapply rw_cells_transport; [exact H| exact MU9| exact WM9| cbn; split; [lia| split; [lia| split; [lia| exact I]]]]. }
    pose proof (T9 _ _ L08 ltac:(cbn; lia) ltac:(lia)) as L09. pose proof (T9 _ _ L18 ltac:(cbn; lia) ltac:(lia)) as L19.
    pose proof (T9 _ _ HN8 ltac:(cbn; lia) ltac:(lia)) as HN9. pose proof (T9 _ _ L28 ltac:(cbn; lia) ltac:(lia)) as L29.
    pose proof (T9 _ _ SV8 ltac:(unfold S_DS_SAVES_OFF; lia) ltac:(unfold S_DS_SAVES_OFF; lia)) as SV9.
    unfold zs_curwR in CUR8. destruct CUR8 as (_ & _ & _ & CAO8).
    change AddrPS.o_z_stream__avail_out with 32 in CAO8.
    pose proof (T9 _ _ CAO8 ltac:(cbn; lia) ltac:(cbn; lia)) as CAO9.
    assert (SC8' : rw_cells psegsS m8 AddrPS.d_sc_out [C8 (Z_to_bv 64 sout)]) by (first [exact SC8| unfold PDSL_STATICS in SC8; exact SC8]).
    pose proof (T9 _ _ SC8' ltac:(cbn in SCA |- *; lia) ltac:(cbn in SCA |- *; lia)) as SC9.
    clear T9.
    assert (OUT9 : bytes_at psegsS m9 sout (to_bytes (zr_output zr))).
    { eapply bytes_at_transport; [exact OUT8| exact MU9|]. rewrite PA_fr_lib.to_bytes_length. unfold zlength in OLEN.
      cbn; repeat split; try exact I; lia. }
    assert (PR9 : presS F (winArmS F) m m9).
    { eapply PA_fr_lib.presS_trans; [exact PR8| eapply presS_mono4; [| exact PR89]].
      intros a Ha. right. unfold winDS, S_DS_FRAME, S_DS_SAVES_OFF in *. lia. }
     
    apply evt_done.
    unfold ZArmsGen.hstore. apply PA_fr_lib.implMD_modify_bind. cbn beta.
    change (sd_h dB (set_nthN slot (d_h dB) {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := hn' |})) with dK.
    pose proof (mf_trans _ _ _ _ _ MFD (hstore_mf0_4 _ _ _ (set_nthN slot (d_h dB) {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := hn' |}) MFD) K0 ltac:(lia)) as MFK.
    eapply (note_tail4 F d m sv st (k + 0) dK m9 c slot (zr_strm zr) ds' hn' pv sout oc (oc - zlength (zr_output zr)) A2 lvl stg
              (zr_rc zr) pend pbits (zr_output zr) l0 l1 l2 hw);
      [ exact AOK | exact ROOM | exact LSV | exact MFK | lia | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia | exact MC9 | exact SLT | exact NTHK
      | exact PWS | exact LVR | exact STR | exact RCR | exact PDR | exact PBR | exact OCR | exact OLEN | reflexivity | exact OUTB
      | exact ESO | exact A2P | exact A2T | exact A2I | exact OUT9 | exact CAO9 | exact SC9 | exact L09 | exact PC9' | exact L19
      | exact HN9 | exact L29 | exact BC9' | exact SV9 | exact PR9 | exact FC9 ].
  Qed.

   
   
   
  Theorem s4_body : s4_body_stmt librep hp.
  Proof using LR_FRAME LR_VM LR_ZSTRM LR_BLKS LR_ZTINV LR_HP_SOME LR_HP_NZ LibRepCur_def_cells_r2 LibRepCur_def_frame_r2
              LibRepCur_def_rdi_r2 LR_DEF_MSG LR_SLOT_DEFHDR_ZS TREP_FP TREP_FRAME ZD2 SREP_RDI SREP_R4 TREP_EXTRA TW DPAR DPEND
              NOTE REPORT NMSG.
    unfold s4_body_stmt.
    intros F d m sv gp tp d4 st4 m4 c4 slot hn z ds level strategy pv scv l0a l0b l2a
           x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc.
    intros AOK ROOM NB0 LSV EGP ETP FC MC4 DI4 BLK4 MF4 SLT NTH HNR EPV PVR LVR STR SCO SCNZ LOC SV PR.
    subst gp tp.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_S, S_TR_FRAME, S_DS_FRAME in *. pose proof PA_fr_lib.S_V_OFF_val as EVO.
    assert (SCA : AddrPS.img_lo <= AddrPS.d_sc_out /\ AddrPS.d_sc_out + 8 <= AddrPS.img_hi) by (cbn; lia).
    assert (IMGT : AddrPS.img_hi <= ATOP) by (clear - AL; cbn; lia).
    assert (HPS : h_p (nthN slot (d_h d4) h_empty) = Some (ZO_def z ds)) by (rewrite NTH; reflexivity).
     
    pose proof MC4 as (LA4 & LBL4 & V4 & REL4 & WF4 & CH4 & SCR4 & HP4 & CBK4 & LR4 & AEF4 & SO4 & PAY4 & CFG4 & IB14 & IB24 & IB34
                       & ERR4 & UP4 & UR4 & SYS4 & SB4 & MEMI4 & ST4 & AUX4 & GZ4).
    destruct SCR4 as (ZI4 & ZO4 & ZD4 & ZW4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
    pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) SCC) as [_ SCC2']. cbn [cells_size csize Nat.add] in SCC2'.
    pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) SCC2') as [SO16 _]. cbn [cells_size csize Nat.add] in SO16.
    assert (ESCV : wz scv = Z_to_bv 64 (A2 + 16)).
    { eapply rw_cells_C8_eq4; [exact SCO|].
      first [exact SO16| unfold PDSL_STATICS in SO16; exact SO16
            | match type of SO16 with rw_cells _ _ ?X _ => replace AddrPS.d_sc_out with X by (unfold PDSL_STATICS; cbn; lia) end; exact SO16]. }
    clear SCC SCC2' SO16.
    rewrite ESCV in SCO.
    assert (IN2 : In (p2, A2, 16400) (ac_lb F ++ LA4 ++ LBL4)).
    { apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto. }
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP4 IN2) as (Y1 & Y2 & Y3 & Y4 & Y5).
    cbn [blk_addr blk_size fst snd] in Y1, Y2, Y3, Y4, Y5.
     
    destruct (strm_blk4 F d4 st4 m4 c4 slot z ds AOK MC4 SLT HPS) as (LAz & LBLz & bz & HPz & INz & E16 & E112 & EZT & BZ0 & BZ16 & BZI).
    rewrite <- EPV in E16, E112.
    destruct (LibRepCur_def_cells_r2 F d4 st4 m4 c4 slot z ds AOK MC4 SLT HPS) as (_ & _ & ni & ai & no & ao & CUR).
    rewrite <- EPV in CUR. unfold zs_curwR in CUR. destruct CUR as (CNI & CAI & CNO & CAO).
    change AddrPS.o_z_stream__next_in with 0 in CNI. rewrite Z.add_0_r in CNI.
    change AddrPS.o_z_stream__avail_in with 8 in CAI.
    change AddrPS.o_z_stream__next_out with 24 in CNO.
    change AddrPS.o_z_stream__avail_out with 32 in CAO.
     
    destruct (locals_split4 m4 (ac_sp F - 336) l0a (wz 0) l0b (wz hn) l2a (wz 0) LOC) as (L0 & P64 & L1 & HN & L2 & P228).
    clear LOC.
     
    rewrite ESCV. unfold wz.
    change (Z_to_bv 64 S4_BODY) with (Z_to_bv 64 S4_BODYw).
    apply PA_fr_lib.implM_prefix'.
    eapply (b_s0 _ (ac_sp F - 336) (ac_sp F + S_V_OFF) pv (A2 + 16) ni ai no m4); [lia| lia| lia| exact MEMI4| exact CNI| exact CAI| exact CNO|].
    intros m1 MU1 WM1 MI1 D0 D8 D24.
    assert (T1 : forall A cs, rw_cells psegsS m4 A cs -> (A + Z.of_nat (cells_size cs) <= pv \/ pv + 32 <= A) -> rw_cells psegsS m1 A cs).
    { intros A cs H HD. eapply rw_cells_transport; [exact H| exact MU1| exact WM1| cbn; repeat split; try exact I; lia]. }
    pose proof (T1 _ _ CAO ltac:(cbn; lia)) as CAO1.
    assert (MC1 : MemInvSc librep hp F d4 st4 m1 c4).
    { eapply (LibRepCur_def_frame_r2 F d4 st4 m4 m1 c4 slot z ds (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 (A2 + 16)) ao AOK MC4 SLT HPS);
        [| exact WM1| exact MI1|].
      - rewrite <- EPV. intros x Ox. apply MU1. unfold cur_ivlsR in Ox. cbn [outside] in Ox |- *.
        change AddrPS.o_z_stream__next_in with 0 in Ox. change AddrPS.o_z_stream__avail_in with 8 in Ox.
        change AddrPS.o_z_stream__next_out with 24 in Ox. change AddrPS.o_z_stream__avail_out with 32 in Ox.
        destruct Ox as (O1 & O2 & _). repeat split; try exact I; lia.
      - rewrite <- EPV. unfold zs_curwR.
        change AddrPS.o_z_stream__next_in with 0. change AddrPS.o_z_stream__avail_in with 8.
        change AddrPS.o_z_stream__next_out with 24. change AddrPS.o_z_stream__avail_out with 32. rewrite Z.add_0_r.
        split; [exact D0|]. split; [exact D8|]. split; [exact D24| exact CAO1]. }
    pose proof (T1 _ _ L0 ltac:(cbn; lia)) as L01. pose proof (T1 _ _ P64 ltac:(cbn; lia)) as P641.
    pose proof (T1 _ _ L1 ltac:(cbn; lia)) as L11. pose proof (T1 _ _ HN ltac:(cbn; lia)) as HN1.
    pose proof (T1 _ _ L2 ltac:(cbn; lia)) as L21. pose proof (T1 _ _ P228 ltac:(cbn; lia)) as P2281.
    pose proof (T1 _ _ SV ltac:(rewrite cells_size_map_C8_4, LSV; unfold S_DS_SAVES_OFF; lia)) as SV1.
    pose proof (T1 _ _ SCO ltac:(cbn in SCA |- *; lia)) as SC1.
    clear T1.
    assert (PR1 : presS F (winArmS F) m m1).
    { eapply PA_fr_lib.presS_trans; [exact PR|].
      eapply (presS_libblk4 F st4 LAz LBLz m4 m1 (winArmS F) bz [(pv, pv + 12); (pv + 24, pv + 32)]);
        [exact AOK| exact HPz| exact INz| | exact MU1| exact WM1].
      repeat constructor; cbn [fst snd]; lia. }
     
    pose proof MC1 as (LA1 & LBL1 & V1 & REL1 & WF1 & CH1 & SCR1 & HP1 & CB1 & LR1 & AEF1 & SO1 & PAY1 & CFG1 & IB11 & IB21 & IB31
                       & ERR1 & UP1 & UR1 & SYS1 & SB1 & MEMI1 & ST1 & AUX1 & GZ1).
    pose proof (PA_lib.u8_pre_ofA hp F d4 st4 m1 c4 LA1 LBL1 AOK V1 REL1 WF1 CH1 HP1 IB11 IB21 IB31) as (WFC1 & PRE1 & PPOS1 & PTOP1).
    pose proof REL1 as (G1 & G2 & G3 & G4 & G5 & Grest).
    eapply evt_cut; [eapply (P_u16_u64.P_dsl_u16_spec (ac_sp F + S_V_OFF) c4 (to_bytes (d_prog d4)) m1);
                     [exact V1| rewrite G1; unfold u8ro; exact PAY1| exact MEMI1| exact (P_stage.opnd_of_u8_pre' _ _ _ PRE1)]|].
    intros ms5 PO5. unfold P_u16_u64.P_dsl_u16_post in PO5.
    destruct PO5 as (w11 & w12 & w13 & w14 & m5 & -> & MU5 & WM5 & MI5 & V5 & PB5).
    rewrite (ret_pc_even S4_RET_U16) by (unfold S4_RET_U16; cbn; lia).
    pose proof PRE1 as (_ & _ & _ & _ & PL1 & PCFE1 & FEPL1 & _ & _).
    pose proof (P_u16_u64.u16_bounds (mv_frame_end c4) (to_bytes (d_prog d4)) (mv_pc c4) PCFE1) as [U16R _].
    set (u16v := fst (P_u16_u64.u16_fun (mv_frame_end c4) (to_bytes (d_prog d4)) (mv_pc c4))) in *.
    set (u16p := snd (P_u16_u64.u16_fun (mv_frame_end c4) (to_bytes (d_prog d4)) (mv_pc c4))) in *.
    apply evt_done.
     
    unfold s4_rest.
    eapply (PA_lib.implMD_run_bind _ (A26D.boundedD SC_OUT)); [intros st0; apply A26D.dsl_bounded_run|].
    cbv beta zeta.
    pose proof (S_A10_proof.bounded_simS10 hp (ac_pay F) (ac_cfg F) d4 c4 REL1 WF1) as (OCV & RELb & WFb & Kb).
    fold u16v in OCV. fold u16p in RELb.
    pose proof (S_A10_proof.bounded_prstepS10 SC_OUT d4) as PSB.
    set (dB := snd (A26D.boundedD SC_OUT d4)) in *.
    pose proof Kb as (KbP & KbC & KbF & KbH & KbT & KbA & KbB & KbS & KbN & KbO & KbW & KbD & KbTE).
    assert (ST5 : stk psegsS m5 (ac_lo F) (ac_sp F)).
    { eapply stk_transport_disjoint; [exact ST1| exact MU5| exact WM5|]. cbn. lia. }
    assert (MC5 : MemInvSc librep hp F dB st4 m5 (set_pc c4 u16p)).
    { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d4 dB st4 m1 m5
                [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24)] c4 (set_pc c4 u16p));
        first [ exact AOK | exact MC1 | exact MU5 | exact WM5 | exact MI5 | exact ST5 | exact V5 | exact RELb | exact WFb
              | (apply Z.eq_le_incl; symmetry; apply S_A10_proof.prstep_steps10P; exact PSB)
              | (destruct c4; reflexivity)
              | assumption
              | (repeat constructor; cbn; lia) ]. }
    assert (PR5 : presS F (winArmS F) m m5).
    { eapply PA_fr_lib.presS_trans; [exact PR1|].
      eapply (S_A10_proof.presS_store10 F st4 (LA1 ++ LBL1) m1 m5 (winArmS F) (ac_sp F + S_V_OFF + 16) (ac_sp F + S_V_OFF + 24));
        [exact HP1| exact AOK| unfold S_DS_FRAME; lia| exact MU5| exact WM5|].
      intros a Ha. left. unfold winVS. lia. }
    assert (T5 : forall A cs, rw_cells psegsS m1 A cs -> A + Z.of_nat (cells_size cs) <= ac_sp F + S_V_OFF + 16 -> rw_cells psegsS m5 A cs).
    { intros A cs H HD. eapply rw_cells_transport; [exact H| exact MU5| exact WM5| cbn; split; [lia| exact I]]. }
    pose proof (T5 _ _ L01 ltac:(cbn; lia)) as L05. pose proof (T5 _ _ P641 ltac:(cbn; lia)) as P645.
    pose proof (T5 _ _ L11 ltac:(cbn; lia)) as L15. pose proof (T5 _ _ HN1 ltac:(cbn; lia)) as HN5.
    pose proof (T5 _ _ L21 ltac:(cbn; lia)) as L25. pose proof (T5 _ _ P2281 ltac:(cbn; lia)) as P2285.
    pose proof (T5 _ _ SV1 ltac:(rewrite cells_size_map_C8_4, LSV; unfold S_DS_SAVES_OFF; lia)) as SV5.
    pose proof (T5 _ _ SC1 ltac:(cbn in SCA |- *; lia)) as SC5.
    pose proof (T5 _ _ D0 ltac:(cbn; lia)) as D05. pose proof (T5 _ _ D8 ltac:(cbn; lia)) as D85.
    pose proof (T5 _ _ D24 ltac:(cbn; lia)) as D245. pose proof (T5 _ _ CAO1 ltac:(cbn; lia)) as CAO5.
    clear T5.
     
    apply S_A10_proof.implMD_hd_getS10. cbv beta.
    rewrite OCV.
     
    assert (PC4 : d_pc d4 <= d_fe d4) by exact (PA_model.mf_pcfe _ _ _ MF4).
    pose proof (PA_model.prstep_mf d4 dB PSB PC4) as MFB.
    pose proof (PA_model.prstep_dinv d4 dB PSB PC4 DI4) as DIB.
    assert (MFBk : mf (6 + GzCloseM.GZCLOSE_TICKS_S + 0) d dB).
    { eapply mf_trans; [exact MF4| exact MFB| unfold GzCloseM.GZCLOSE_TICKS_S; lia| lia]. }
    assert (BLKB : dblkS dB) by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkDef.dblk_eqh d4 dB BLK4 KbH).
    assert (NTHB : nthN slot (d_h dB) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := Z.lor hn DEF_USED |})
      by (rewrite KbH; exact NTH).
    assert (PWSB : nthN slot (pws (set_pc c4 u16p)) 0 = pv) by (rewrite pws_set_pc4; symmetry; exact EPV).
    eapply (par_tail4 F d m sv st4 (6 + GzCloseM.GZCLOSE_TICKS_S + 0) dB m5 (set_pc c4 u16p) slot z ds (Z.lor hn DEF_USED) pv
              (A2 + 16) A2 u16v level strategy ao l0a l0b l2a (Z_to_bv 64 hn));
      [ exact AOK | exact ROOM | exact LSV | exact MFBk | unfold GzCloseM.GZCLOSE_TICKS_S; lia
      | unfold ARM_OUT_MAX, ARM_NOTES_MAX, GzCloseM.GZCLOSE_TICKS_S; lia | exact MC5 | exact DIB | exact BLKB | exact SLT | exact NTHB
      | rewrite land_lor_self4; unfold DEF_USED; lia | exact PWSB | lia | exact LVR | exact STR | reflexivity | exact Y1 | exact Y4 | exact Y5
      | | exact SC5 | exact L05 | exact P645 | exact L15 | exact HN5 | exact L25 | exact P2285 | exact SV5 | exact PR5 | exact FC ].
    unfold zs_curwR.
    change AddrPS.o_z_stream__next_in with 0. change AddrPS.o_z_stream__avail_in with 8.
    change AddrPS.o_z_stream__next_out with 24. change AddrPS.o_z_stream__avail_out with 32. rewrite Z.add_0_r.
    split; [exact D05|]. split; [exact D85|]. split; [exact D245| exact CAO5].
  Qed.

End Arm4Body.
