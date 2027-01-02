(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst Frame InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMallocE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require TrampSysStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP SpinePure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require HdNewTU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres PA_fr_lib PA_sites H_keepP PA_supd PA_supdS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_zsite A_wviewU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import dsl_zalloc_spec_r2 zalloc_siteA_r2 LibRepGrant_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import KillFrameS HdropModelS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import kill_stmtSU hput_siteSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import keep_capSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import keep_siteOSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require LocalePresSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import hput_siteSUK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import LibRepCurDef_r2 keep_cur_infOSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require LibRepCurInf_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRepsC LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).
Ltac zlenS := cbv beta delta [ZIface.zlength Prelim.zlength] in *.




Lemma keep_copy_eqSU : forall (bs : list Z), Forall (fun b => 0 <= b < 256) bs ->
  map byte_of (ltakeN DslZlib.KEEP_MAX bs) ++ repeatN 0 0 = firstn (Z.to_nat (keep_nP (zlength bs))) bs.
Proof.
  intros bs FB. rewrite repeatN_repeat. cbn [N.to_nat repeat]. rewrite app_nil_r.
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.map_byte_of_id by (apply bytes_ok_ltakeN; exact FB).
  rewrite ltakeN_firstn. unfold keep_nP, KEEP_MAXZP, zlength. change (N.to_nat DslZlib.KEEP_MAX) with (Z.to_nat 8192).
  destruct (Z_le_dec (Z.of_nat (length bs)) 8192) as [LE|GT].
  - rewrite Z.min_l by lia. rewrite Nat2Z.id. rewrite !firstn_all2 by lia. reflexivity.
  - rewrite Z.min_r by lia. reflexivity.
Qed.

Lemma keep_copy_lengthSU : forall (bs : list Z), length (firstn (Z.to_nat (keep_nP (zlength bs))) bs) = Z.to_nat (keep_nP (zlength bs)).
Proof. intros bs. rewrite length_firstn. unfold keep_nP, KEEP_MAXZP, zlength. lia. Qed.

Lemma lengthN_keepSU : forall (bs : list Z), (lengthN (ltakeN DslZlib.KEEP_MAX bs) + 0)%N = Z.to_N (keep_nP (zlength bs)).
Proof.
  intros bs. rewrite N.add_0_r, lengthN_length, ltakeN_firstn, length_firstn. unfold keep_nP, KEEP_MAXZP, zlength.
  change (N.to_nat DslZlib.KEEP_MAX) with (Z.to_nat 8192). lia.
Qed.


Lemma obj_of_kind_casesSU : forall (kind : Z) (bs : list Z), (kind = K_RAW \/ kind = K_ZBUF) ->
  (kind = K_RAW /\ DslZlibS.obj_of_kind kind bs = ZO_raw bs) \/ (kind = K_ZBUF /\ DslZlibS.obj_of_kind kind bs = ZO_zbuf bs).
Proof. intros kind bs [-> | ->]; [left| right]; split; reflexivity. Qed.

Section KeepBSU.
  Context {rc : runConstT}.


  Lemma fresh_apartSU : forall st (LB LA LBL : list block) (b b' : block) m,
    RHEAP st (LB ++ (b :: LA) ++ LBL) m -> In b' (LB ++ LA ++ LBL) ->
    blk_addr b + blk_size b <= blk_addr b' \/ blk_addr b' + blk_size b' <= blk_addr b.
  Proof using rc.
    intros st LB LA LBL b b' m HP Hb'.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
    assert (ND' : List.NoDup (map blk_id (b :: (LB ++ LA ++ LBL)))).
    { eapply Permutation_NoDup; [| exact ND]. apply Permutation_map. apply Permutation_sym. apply Permutation_middle. }
    cbn [map] in ND'. inversion ND' as [|x l NI ND'']; subst.
    assert (NE : blk_id b <> blk_id b') by (intros E; apply NI; rewrite E; apply in_map; exact Hb').
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP); [apply in_or_app; right; left; reflexivity| | exact NE].
    apply in_app_or in Hb'. destruct Hb' as [H|H]; [apply in_or_app; left; exact H|]. apply in_or_app; right; right; exact H.
  Qed.


  Lemma kp_presSU_stk : forall F st LA LBL m m' lo hi,
    RHEAP st (ac_lb F ++ LA ++ LBL) m -> suactx_ok F -> munch [(lo, hi)] m m' -> wmono psegsUS m m' ->
    ac_lo F <= lo -> hi <= ac_sp F - SU_DS_FRAME -> presSU F (winVSU F) m m'.
  Proof using rc.
    intros F st LA LBL m m' lo hi HP AOK MU WM LO HI a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). unfold SU_TR_FRAME, ARM_STACK_SU in *.
    split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    unfold pclientSU, winVSU, plib_wSU, GLOBALS_TOP, PRELRO_LO, PRELRO_HI, PLIB_W_LO, PLIB_W_HI, SU_V_OFF, SU_DS_FRAME in *.
    cbn [outside]. split; [| exact I].
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - lia.
    - destruct HC as (b & Hb & Hr). assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & _ & _ & Q4 & Q5). lia.
    - lia.
  Qed.

  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.



  Lemma pieces_belowSU : forall (F : actxSU) (d : DS) (st : PState) (m m' : mem) (W : list (Z * Z)) (c : vmc) (LA LBL : list block)
      (errv : word) (hi : Z),
    suactx_ok F ->
    VAT psegsUS m (ac_sp F + SU_V_OFF) c -> arena_chain psegsUS m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA ->
    RHEAP st (ac_lb F ++ LA ++ LBL) m -> librep m d (pws c) LA LBL ->
    aef_cells psegsUS PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->
    bytes_at psegsUS m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegsUS m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    rw_cells psegsUS m RERRNO [C4 errv] -> stdout_ptr_cells m -> prelro_cells0 m ->
    TrampSysStmtSU.sys_cells m (DslZlibS.zt_sys (d_t d)) -> sbufs_cellsSU m -> rauxv_ok m (ac_ab F) ->
    munch W m m' -> wmono psegsUS m m' -> wbelow W (ac_lo F) hi -> hi <= ac_sp F + SU_V_OFF ->
    VAT psegsUS m' (ac_sp F + SU_V_OFF) c /\ arena_chain psegsUS m' (mv_arena c) (d_arena d) LA /\ scratch_ok m' d LA
    /\ RHEAP st (ac_lb F ++ LA ++ LBL) m' /\ librep m' d (pws c) LA LBL /\ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' d
    /\ stdout_file m' (ps_so st)
    /\ bytes_at psegsUS m' (ac_pay F) (to_bytes (d_prog d)) /\ bytes_at psegsUS m' (ac_cfg F) (to_bytes (d_cfg d))
    /\ rw_cells psegsUS m' RERRNO [C4 errv] /\ stdout_ptr_cells m' /\ prelro_cells0 m'
    /\ TrampSysStmtSU.sys_cells m' (DslZlibS.zt_sys (d_t d)) /\ sbufs_cellsSU m' /\ rauxv_ok m' (ac_ab F).
  Proof using rc librep LR_FRAME.
    intros F d st m m' W c LA LBL errv hi AOK V CH SCR HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR SYS SB AUX MU WM WB0 HHI.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold SU_TR_FRAME, ARM_STACK_SU, SU_V_OFF in *.
    assert (WB : wbelow W (ac_lo F) (ac_sp F + 1080)) by (eapply wbelow_weaken; [exact WB0| lia| lia]).
    assert (ABO : arena_blocks_of d LA) by (eapply arena_chain_blocks_of; exact CH).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    split. { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM| rewrite vcells_size; unfold VSIZE; eapply wbelow_disjoint; [exact WB0| lia]]. }
    split. { eapply (arena_chain_frame st (ac_lb F ++ LA ++ LBL)); [exact CH| exact HP| | exact MU| exact WM| exact WB| exact CE].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply (scratch_ok_frame st (ac_lb F ++ LA ++ LBL)); [exact SCR| reflexivity| exact HP| | exact MU| exact WM| eapply wbelow_scratchW; [exact WB| exact CE]].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
             eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. left. cbn in *. lia. }
    split. { apply (LR_FRAME m m' d (pws c) LA LBL LR); [| exact ABO]. intros a Ha. apply MU.
             assert (R : 0 <= a < ATOP \/ (PLIB_W_LO <= a < PLIB_W_HI)).
             { destruct Ha as [Ha|[Ha|Ha]]; [| | right; exact Ha]; left.
               - destruct Ha as (b & Hb & Hr).
                 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (Q1 & _ & _ & Q4 & _). lia.
               - destruct Ha as (b & Hb & Hr). apply In_lib_arena in Hb.
                 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (Q1 & _ & _ & Q4 & _). lia. }
             unfold PLIB_W_LO, PLIB_W_HI in R. rewrite wa_unsigned by lia. eapply wbelow_outside; [exact WB| lia]. }
    split; [eapply aef_cells_frame; [exact AEF| exact MU| exact WM| exact WB| lia]|].
    split; [eapply stdout_file_frame; [exact SO| exact MU| exact WM| exact WB| lia]|].
    split. { eapply (bytes_at_block_frame st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact PAY| exact HP| zlenS; lia| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    split. { eapply (bytes_at_block_frame st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact CFG| exact HP| exact IB1| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    split. { unfold RERRNO, RATP in *. eapply rw_cells_transport; [exact ERR| exact MU| exact WM| eapply wbelow_disjoint; [exact WB| cbn; lia]]. }
    split; [eapply stdout_ptr_cells_frame; [exact UP| exact MU| exact WM| exact WB| lia]|].
    split; [eapply prelro_cells0_frame; [exact UR| exact MU| exact WB| lia]|].
    split; [eapply sys_cells_frame; [exact SYS| exact MU| exact WM| exact WB| lia]|].
    split; [eapply sbufs_cellsSU_frame; [exact SB| exact MU| exact WM| exact WB| lia]|].
    eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
    eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. cbn in *. unfold RAUXV_CELL. lia.
  Qed.
End KeepBSU.


Lemma stk_presSU : forall (m m' : mem) lo hi, stk psegsUS m lo hi ->
  (forall a, lo <= a < hi -> m' (wa a) = m (wa a) /\ (wview psegsUS m (wa a) <> None -> wview psegsUS m' (wa a) <> None)) ->
  stk psegsUS m' lo hi.
Proof.
  intros m m' lo hi (H1 & H2 & H) P. split; [lia|]. split; [lia|].
  intros a Ha. destruct (H a Ha) as [Hw (b & Hb)]. destruct (P a Ha) as [E W]. split; [apply W; exact Hw|].
  exists b. unfold mrd in *. rewrite E. exact Hb.
Qed.


Lemma zgrant_mfKU : forall (d : DS) p t, d_pc d <= d_fe d -> mf 0 d (zgrant d p t).
Proof.
  intros d p t LE. unfold zgrant. destruct d; cbn in *. constructor; cbn; try reflexivity; try lia; [exists []; reflexivity| exists [(p, t)]; reflexivity].
Qed.

Lemma zgrant_dinvKU : forall (d : DS) p t, dinv d -> vm_wf (zgrant d p t) -> 16 <= t <= 16 + 65536 -> dinv (zgrant d p t).
Proof.
  intros d p t [W L A H0 HB HI] W' T.
  constructor; [exact W'| | | exact H0| exact HB| exact HI].
  - change (d_live (zgrant d p t)) with (d_live d + t). change (d_arena (zgrant d p t)) with ((p, t) :: d_arena d). rewrite L.
    change (arena_total ((p, t) :: d_arena d)) with (snd (p, t) + arena_total (d_arena d)). cbn [snd]. lia.
  - change (d_arena (zgrant d p t)) with ((p, t) :: d_arena d). constructor; [cbn; lia| exact A].
Qed.

Lemma u8DS_mfKU : forall (d : DS), d_pc d <= d_fe d -> mf 0 d (snd (u8DS d)).
Proof.
  intros d LE. unfold u8DS. destruct (d_fe d <=? d_pc d) eqn:E; cbn [snd].
  - apply mf_refl; lia.
  - apply Z.leb_gt in E. destruct d; cbn in *. constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.

Lemma kill_gz_mfKU : forall (X dk : DS), kill_frame_gz X dk -> d_pc X <= d_fe X -> mf GZCLOSE_TICKS_S X dk.
Proof.
  intros X dk [E _ T] LE. rewrite E. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.GZCLOSE_TICKS_S, GzCloseM.GZCLOSE_TICKS_S in *.
  constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.

Lemma sd_h_mfKU : forall k (d dd : DS) h, mf k d dd -> mf k d (sd_h dd h).
Proof. intros k d dd h M. destruct M. destruct dd. constructor; cbn in *; assumption. Qed.

Section KeepHeapWU.
  Context {rc : runConstT}.

  Lemma presSU_heap_writeK : forall (F : actxSU) st (LB L2 : list block) (b : block) m m' (q n : Z),
    suactx_ok F -> RHEAP st (ac_lb F ++ (b :: LB) ++ L2) m ->
    blk_addr b <= q -> q + n <= blk_addr b + blk_size b ->
    munch [(q, q + n)] m m' -> wmono psegsUS m m' -> presSU F (winVSU F) m m'.
  Proof using rc.
    intros F st LB L2 b m m' q n AOK HP B1 B2 MU WM a Ha HC.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold SU_TR_FRAME, ARM_STACK_SU in *.
    assert (INbL : In b (ac_lb F ++ (b :: LB) ++ L2)) by (apply in_or_app; right; left; reflexivity).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INbL) as (Q1 & Q2 & Q3 & Q4 & Q5).
    split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia. cbn [outside]. split; [| exact I].
    unfold pclientSU, winVSU, plib_wSU, GLOBALS_TOP, PRELRO_LO, PRELRO_HI, PLIB_W_LO, PLIB_W_HI, SU_V_OFF, SU_DS_FRAME in HC.
    unfold SU_DS_FRAME in ALO.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - lia.
    - destruct HC as (b' & Hb' & Hr'). pose proof (fresh_apartSU st (ac_lb F) LB L2 b b' m HP ltac:(apply in_or_app; left; exact Hb')) as D.
      clear - D Hr' B1 B2. lia.
    - lia.
  Qed.
End KeepHeapWU.

 
Lemma nthN_set_nthN_otherK : forall {A} (l : list A) i j (a d0 : A), j <> i -> nthN j (set_nthN i l a) d0 = nthN j l d0.
Proof. intros A l i j a d0 NE. rewrite !nthN_nth, set_nthN_set_nth. apply nth_set_nth_other. lia. Qed.

Module LRP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.
Module LRS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.

 
 
 
Section CurCellsSU.
  Context {rc : runConstT}.

  Lemma rw_C4_of_wviewSU : forall (m : mem) A, 0 <= A -> A + 4 <= 2^64 -> (A + 4 <= AddrUS.img_lo \/ AddrUS.img_hi <= A) ->
    (forall a, A <= a < A + 4 -> wview psegsUS m (wa a) <> None) -> exists w, rw_cells psegsUS m A [C4 w].
  Proof using.
    intros m A H0 H1 HR W. destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.A_wviewU.rw_cb_of_wview m A 4 H0 H1 HR W) as (bs & [[Hwf Hb] Hw]).
    exists (le_bytes_to_word bs). destruct Hwf as [HL _]. cbn in HL.
    split; [split|].
    - cbn. tauto.
    - cbn [cells_bytes cbytes] in Hb |- *. rewrite app_nil_r in Hb |- *.
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.F_fmt_fp_lib.le4_of_bytes by exact HL. exact Hb.
    - cbn [cells_size csize] in Hw |- *. exact Hw.
  Qed.

  Lemma cur_offsSU : AddrUS.o_z_stream__next_in = 0 /\ AddrUS.o_z_stream__avail_in = 8
                    /\ AddrUS.o_z_stream__next_out = 24 /\ AddrUS.o_z_stream__avail_out = 32.
  Proof using. repeat split; vm_compute; reflexivity. Qed.

   
  Lemma curw_of_wviewSU : forall (m : mem) pv, 0 <= pv -> pv + 36 <= 2^64 -> (pv + 36 <= AddrUS.img_lo \/ AddrUS.img_hi <= pv) ->
    (forall a, pv <= a < pv + 12 \/ pv + 24 <= a < pv + 36 -> wview psegsUS m (wa a) <> None) ->
    exists ni ai no ao : Z, zs_curwR m pv (Z_to_bv 64 ni) (Z_to_bv 64 ai) (Z_to_bv 64 no) (Z_to_bv 64 ao).
  Proof using.
    intros m pv H0 H1 HR W. pose proof cur_offsSU as (O1 & O2 & O3 & O4). unfold zs_curwR.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.A_wviewU.rw_C8_of_wview m (pv + AddrUS.o_z_stream__next_in) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(intros a Ha; apply W; lia)) as (ni & Rni).
    destruct (rw_C4_of_wviewSU m (pv + AddrUS.o_z_stream__avail_in) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(intros a Ha; apply W; lia)) as (ai & Rai).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.A_wviewU.rw_C8_of_wview m (pv + AddrUS.o_z_stream__next_out) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(intros a Ha; apply W; lia)) as (no & Rno).
    destruct (rw_C4_of_wviewSU m (pv + AddrUS.o_z_stream__avail_out) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(intros a Ha; apply W; lia)) as (ao & Rao).
    exists (bv_unsigned ni), (bv_unsigned ai), (bv_unsigned no), (bv_unsigned ao).
    rewrite !MState.Z_to_bv_bv_unsigned. auto.
  Qed.

   
  Lemma wview_of_curwSU : forall (m : mem) pv ni ai no ao, zs_curwR m pv ni ai no ao ->
    forall a, pv <= a < pv + 12 \/ pv + 24 <= a < pv + 36 -> wview psegsUS m (wa a) <> None.
  Proof using.
    intros m pv ni ai no ao (R1 & R2 & R3 & R4) a Ha. pose proof cur_offsSU as (O1 & O2 & O3 & O4).
    assert (G : forall A cs, rw_cells psegsUS m A cs -> A <= a < A + Z.of_nat (cells_size cs) -> wview psegsUS m (wa a) <> None).
    { intros A cs [_ (_ & _ & Hw)] Ra. replace a with (A + (a - A)) by lia. apply Hw. lia. }
    destruct Ha as [Ha|Ha].
    - destruct (Z_lt_le_dec a (pv + 8)) as [L|L]; [exact (G _ _ R1 ltac:(cbn; lia))| exact (G _ _ R2 ltac:(cbn; lia))].
    - destruct (Z_lt_le_dec a (pv + 32)) as [L|L]; [exact (G _ _ R3 ltac:(cbn; lia))| exact (G _ _ R4 ltac:(cbn; lia))].
  Qed.

   
  Lemma cur_munch4SU : forall (m m' : mem) pv,
    munch [(pv, pv + 8); (pv + 8, pv + 12); (pv + 24, pv + 32); (pv + 32, pv + 36)] m m' -> munch (cur_ivlsR pv) m m'.
  Proof using.
    intros m m' pv MU. pose proof cur_offsSU as (O1 & O2 & O3 & O4). unfold cur_ivlsR.
    unfold munch in *. intros w Hw. apply MU. cbn [outside] in Hw |- *. repeat split; lia.
  Qed.

   
  Lemma presSU_munch20SU : forall F (W : Z -> Prop) (WS : list (Z * Z)) m m',
    munch WS m m' -> wmono psegsUS m m' ->
    (forall a, 0 <= a < 2^64 -> pclientSU F W a -> outside WS a) ->
    presSU F W m m'.
  Proof using.
    intros F W WS m m' MU WM HO a Ha HC.
    split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia. apply HO; assumption.
  Qed.

   
  Lemma presSU_heap_munchSU : forall F (W : Z -> Prop) st LA LBL (B : block) (WS : list (Z * Z)) m m',
    suactx_ok F -> RHEAP st (ac_lb F ++ LA ++ LBL) m -> In B LA ->
    Forall (fun iv : Z * Z => blk_addr B <= fst iv /\ snd iv <= blk_addr B + blk_size B) WS ->
    munch WS m m' -> wmono psegsUS m m' -> presSU F W m m'.
  Proof using.
    intros F W st LA LBL B WS m m' AOK HP INB FW MU WM.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INBF & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    assert (INBL : In B (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact INB).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INBL) as (Q1 & Q2 & Q3 & Q4 & Q5).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as NDA.
    apply (presSU_munch20SU F W WS m m' MU WM).
    intros a Ha HC.
    assert (OUTZ : a < blk_addr B \/ blk_addr B + blk_size B <= a -> outside WS a).
    { intros X. clear - X FW. induction WS as [|[l h] WS IH]; cbn; [exact I|].
      inversion FW as [|iv W' F1 F2]; subst. cbn in F1. split; [lia| apply IH; exact F2]. }
    apply OUTZ. unfold pclientSU in HC.
    destruct HC as [[H1 _]|[H2|[H3 _]]].
    - clear - H1 Q4 AL CE ALO. unfold SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *. lia.
    - destruct H2 as (bb & Hbb & Hrr).
      assert (INB2 : In B (LA ++ LBL)) by (apply in_or_app; left; exact INB).
      pose proof (LRP.ids_apart_parts [] (ac_lb F) (LA ++ LBL) bb B NDA Hbb INB2) as NE.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ bb B HP (in_or_app _ _ _ (or_introl Hbb)) INBL NE) as D.
      clear - D Hrr. lia.
    - assert (IG : AddrUS.img_lo <= PRELRO_LO /\ GLOBALS_TOP <= AddrUS.img_hi)
        by (split; apply Zle_bool_imp_le; vm_compute; reflexivity).
      clear - H3 IG Q5 Q4. lia.
  Qed.
End CurCellsSU.

Section CurKitSU.
  Context {rc : runConstT}.
   
  Lemma arena_chain_uniqCU : forall m head ar LA1 LA2,
    arena_chain psegsUS m head ar LA1 -> arena_chain psegsUS m head ar LA2 -> LA1 = LA2.
  Proof using.
    intros m head ar. revert head.
    induction ar as [|[b t] ar IH]; intros head [|[[b1 A1] s1] L1] [|[[b2 A2] s2] L2] C1 C2; cbn in C1, C2;
      try contradiction; try reflexivity.
    destruct C1 as (E1 & F1 & H1 & P1 & T1 & n1 & R1 & C1').
    destruct C2 as (E2 & F2 & H2 & P2 & T2 & n2 & R2 & C2').
    subst b1 b2 s1 s2 A1 A2.
    assert (EN : Z_to_bv 64 n1 = Z_to_bv 64 n2).
    { destruct R1 as [CA1 _]. destruct R2 as [CA2 _].
      pose proof (Cells.cells_at_read psegsUS m head _ 0 _ CA1 eq_refl) as X1.
      pose proof (Cells.cells_at_read psegsUS m head _ 0 _ CA2 eq_refl) as X2.
      cbn [Cells.csize Cells.cbytes] in X1, X2. rewrite X1 in X2.
      apply (f_equal (fun o => match o with Some l => le_bytes_to_word l | None => Z_to_bv 64 0 end)) in X2.
      cbv beta iota in X2. rewrite !Mem.le_bytes_to_word_le8 in X2. exact X2. }
    assert (NE : n1 = n2).
    { destruct ar as [|[b' t'] ar'].
      - destruct L1; destruct L2; cbn in C1', C2'; try contradiction. lia.
      - destruct L1 as [|[[c1 B1] z1] L1]; [cbn in C1'; contradiction|].
        destruct L2 as [|[[c2 B2] z2] L2]; [cbn in C2'; contradiction|].
        cbn in C1', C2'.
        destruct C1' as (_ & _ & HN1 & _ & _ & k1 & RR1 & _). destruct C2' as (_ & _ & HN2 & _ & _ & k2 & RR2 & _).
        pose proof (Step.rw_cells_bound psegsUS _ _ _ RR1) as BD1. pose proof (Step.rw_cells_bound psegsUS _ _ _ RR2) as BD2.
        cbn [Cells.cells_size Cells.csize Nat.add] in BD1, BD2. subst B1 B2.
        apply (f_equal bv_unsigned) in EN. rewrite !unsigned_lit in EN by lia. exact EN. }
    subst n2. f_equal. eapply IH; eassumption.
  Qed.

   
  Lemma arena_chain_sz16CU : forall m head ar LA, arena_chain psegsUS m head ar LA -> forall b, In b LA -> 16 <= blk_size b.
  Proof using.
    intros m head ar. revert head.
    induction ar as [|[b t] ar IH]; intros head LA0 C bb Hb; destruct LA0 as [|[[b1 A1] s1] L1]; cbn in C;
      try contradiction; try solve [destruct Hb].
    destruct C as (E1 & F1 & H1 & P1 & T1 & n1 & R1 & C1').
    destruct Hb as [<-|Hb]; [cbn; lia| eapply IH; [exact C1'| exact Hb]].
  Qed.

   
  Lemma rauxv_ok_frameCU : forall (m m' : mem) B,
    rauxv_ok m B ->
    (forall a, (B <= a < 2^64 \/ RAUXV_CELL <= a < RAUXV_CELL + 8) ->
       m' (wa a) = m (wa a) /\ (wview psegsUS m (wa a) <> None -> wview psegsUS m' (wa a) <> None)) ->
    rauxv_ok m' B.
  Proof using.
    intros m m' B (av & vs & r & rnd & C & BA & BS & R1 & R2 & R3 & R4 & R5 & R6) AG.
    exists av, vs, r, rnd. split; [| split; [| split]].
    - eapply rw_cells_agree'; [exact C|]. intros a Ha. apply AG. right. cbn in Ha. lia.
    - eapply bytes_at_agree'; [exact BA|]. intros a Ha. apply AG. left.
      rewrite u64s_length in Ha. lia.
    - eapply bytes_at_agree'; [exact BS|]. intros a Ha. apply AG. left. rewrite length_le8 in Ha. cbn in Ha. lia.
    - exact (conj R1 (conj R2 (conj R3 (conj R4 (conj R5 R6))))).
  Qed.
End CurKitSU.

 
 
 
Section KeepCurInfHU.
  Context {rc : runConstT}.
   
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Hypothesis srep_def_frame : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, LRS.fp_strm pv a \/ LRS.fp_blks L (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) a ->
         m' (wa a) = m (wa a)) -> srep_def m' L HA pv z ds.
  Hypothesis srep_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, LRS.fp_strm pv a \/ LRS.fp_blks L (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks st) a ->
         m' (wa a) = m (wa a)) -> srep_inf m' L HA pv z st.
  Hypothesis trep_frame : forall m m' t LA HA, trep m t LA HA ->
      (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
  Hypothesis trep_fp : forall m t LA HA a, trep m t LA HA -> tfp t LA HA a -> LRP.ihdr_range a \/ in_block (lib_arena LA) a.
  Variable HA : Z -> option Z.
  #[local] Abbreviation LH := (LRP.librepPH srep_def srep_inf trep tfp HA).
  Hypothesis CUR_CELLS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepCurInf_r2.LibRepCur_inf4_cells_r2_stmt LH LRS.hpP.
  Hypothesis CUR_FRAME : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepCurInf_r2.LibRepCur_inf4_frame_r2_stmt LH LRS.hpP.

  

  Lemma cur_clear_deadSU : forall F (d : DS) st m m'' c LA (B : block) pv,
    suactx_ok F -> MemInvSUc LH LRS.hpP F d st m c ->
    arena_chain psegsUS m (mv_arena c) (d_arena d) LA ->
    In B (lib_arena LA) -> pv = blk_addr B + 16 -> pv + 112 <= blk_addr B + blk_size B ->
    (forall a, pv <= a < pv + 112 -> tfp (d_t d) LA HA a -> False) ->
    (forall j, (j < 16)%nat -> h_p (nth j (d_h d) h_empty) <> None -> nth j (pws c) 0 <> pv) ->
    munch (cur_ivlsR pv) m m'' -> wmono psegsUS m m'' -> mem_inv psegsUS m'' ->
    MemInvSUc LH LRS.hpP F d st m'' c.
  Proof using srep_def_frame srep_inf_frame trep_fp trep_frame.
    intros F d st m m'' c LA B pv AOK MC CHL INB EPV BSZ NT DEAD MU WM MI''.
    pose proof cur_offsSU as (O1 & O2 & O3 & O4).
    pose proof MC as (LA0 & LBL & V & REL & WF & CH & SCR & HP & CB & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3
                      & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & GZ).
    assert (ELA : LA0 = LA) by (eapply arena_chain_uniqCU; [exact CH| exact CHL]). subst LA0.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INBF & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    assert (LOSP : ac_lo F <= ac_sp F - SU_DS_FRAME) by (unfold ARM_STACK_SU in ALO; lia).
    set (Lall := ac_lb F ++ LA ++ LBL) in *.
    assert (INBA : In B LA) by (apply In_lib_arena; exact INB).
    assert (INBL : In B Lall) by (unfold Lall; apply in_or_app; right; apply in_or_app; left; exact INBA).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INBL) as (Q1 & Q2 & Q3 & Q4 & Q5).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as NDH.
    assert (IMG_LO : AddrUS.img_hi <= ac_lo F) by lia.
    assert (PSB : 0 <= PDSL_STATICS /\ PDSL_STATICS + 88 <= 2^64)
      by (unfold PDSL_STATICS; split; apply Zle_bool_imp_le; vm_compute; reflexivity).
    assert (EIV : cur_ivlsR pv = [(pv, pv + 12); (pv + 24, pv + 36)]).
    { unfold cur_ivlsR.
      replace (pv + AddrUS.o_z_stream__next_in) with pv by lia.
      replace (pv + AddrUS.o_z_stream__avail_in + 4) with (pv + 12) by lia.
      replace (pv + AddrUS.o_z_stream__next_out) with (pv + 24) by lia.
      replace (pv + AddrUS.o_z_stream__avail_out + 4) with (pv + 36) by lia. reflexivity. }
    rewrite EIV in MU.
    set (XL := fun a => pv <= a < pv + 12 \/ pv + 24 <= a < pv + 36).
    assert (OUTW : forall a, 0 <= a < 2^64 -> ~ XL a -> m'' (wa a) = m (wa a)).
    { intros a Ha NX. apply MU. rewrite wa_unsigned by exact Ha. cbn [outside]. unfold XL in NX. repeat split; lia. }
     
    assert (LR'' : LH m'' d (pws c) LA LBL).
    { unfold LRP.librepPH in LR |- *.
      apply (LRP.lrx_frame_fine srep_def srep_inf trep srep_def_frame srep_inf_frame tfp trep_frame m m'' d (pws c) LA LBL HA LR).
      intros a Ha.
      pose proof (LRP.lib_fp_sub srep_def srep_inf trep tfp trep_fp m d (pws c) LA LBL HA a LR Ha) as SUB.
      assert (Ra : 0 <= a < 2^64).
      { destruct SUB as [(b & Hb & Rb)|[(b & Hb & Rb)|Rs]].
        - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP
                        ltac:(unfold Lall; apply in_or_app; right; apply in_or_app; right; exact Hb)) as (R1 & _ & _ & R4 & _). lia.
        - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP
                        ltac:(unfold Lall; apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact Hb))
            as (R1 & _ & _ & R4 & _). lia.
        - lia. }
      apply OUTW; [exact Ra|]. intros XA.
      assert (XB : blk_addr B + 16 <= a < blk_addr B + blk_size B) by (unfold XL in XA; lia).
      unfold LRP.lib_fp in Ha. destruct Ha as [Hs|[Ht|(j & Hj & Hsj)]].
      - exact (LRP.rheap_not_statics st Lall m B a HP INBL ltac:(lia) ltac:(lia)).
      - exact (NT a ltac:(unfold XL in XA; lia) Ht).
      - pose proof (LRP.slot_fp_some _ _ _ _ Hsj) as SOME.
        pose proof (DEAD j Hj SOME) as NW.
        pose proof (LRP.lux_slot_rep LR j Hj) as SR.
        destruct (LRP.slot_fp_split srep_def srep_inf m _ HA LA _ _ a SR Hsj) as [(blk & n & Hblk & Epj & Rn & Hn & Ra')|FB].
        + assert (HblkL : In blk Lall) by (unfold Lall; apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact Hblk).
          apply (LRP.rheap_apart st Lall m B blk a HP INBL HblkL); [| lia| lia].
          apply (LRP.ids_apart_vals Lall B blk NDH INBL HblkL). intros <-. apply NW. lia.
        + destruct FB as (b' & B' & Hb' & EB' & Ra'').
          assert (HB'L : In B' LBL) by (eapply LRP.bmap_In; exact EB').
          apply (LRP.rheap_apart st Lall m B B' a HP INBL
                   ltac:(unfold Lall; apply in_or_app; right; apply in_or_app; right; exact HB'L)); [| lia| exact Ra''].
          exact (LRP.ids_apart_parts (ac_lb F) LA LBL B B' NDH INBA HB'L). }
     
    assert (XDOM : libdom LA LBL XL).
    { intros a XA. right. exists B. split; [exact INB| unfold XL in XA; lia]. }
    assert (PR : rpres Lall (ac_sp F - SU_DS_FRAME) (lupX (ac_lo F) (ac_sp F) XL) m m'').
    { eapply (rpres_of_munch st Lall (ac_sp F - SU_DS_FRAME) (ac_lo F) _ _ m m'' HP MU WM); [| exact CE| exact IMG_LO].
      constructor; [left; intros a Ha; right; unfold XL; cbn [fst snd] in Ha; lia|].
      constructor; [left; intros a Ha; right; unfold XL; cbn [fst snd] in Ha; lia| constructor]. }
    assert (ST2 : stk psegsUS m'' (ac_lo F) (ac_sp F)).
    { eapply stk_transport_disjoint; [exact ST| exact MU| exact WM|]. cbn. lia. }
    assert (HP' : RHEAP st Lall m'').
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_frame_proof st Lall m m'' _ HP MU WM).
      constructor; [right; right; exists B; split; [exact INBL| cbn [fst snd]; lia]|].
      constructor; [right; right; exists B; split; [exact INBL| cbn [fst snd]; lia]| constructor]. }
    assert (ERR' : rw_cells psegsUS m'' RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d)))]).
    { eapply rw_cells_transport; [exact ERR| exact MU| exact WM|]. cbn [cells_size]. unfold RERRNO in *. cbn. lia. }
    assert (AUX' : rauxv_ok m'' (ac_ab F)).
    { assert (RXB : AddrUS.img_lo <= RAUXV_CELL /\ RAUXV_CELL + 8 <= AddrUS.img_hi)
        by (unfold RAUXV_CELL; split; apply Zle_bool_imp_le; vm_compute; reflexivity).
      assert (IMB : 0 <= AddrUS.img_lo /\ AddrUS.img_hi <= 2^64) by (split; apply Zle_bool_imp_le; vm_compute; reflexivity).
      apply (rauxv_ok_frameCU m m'' (ac_ab F) AUX). intros a Ha. split; [| intros X; apply WM; exact X].
      assert (ABB : blk_addr B + blk_size B < ac_ab F)
        by (clear - Q4 CE ALO AAB; unfold SU_TR_FRAME, ARM_STACK_SU, SU_DS_FRAME in *; lia).
      assert (AB0 : 0 <= ac_ab F) by (clear - Q1 ABB Q3; lia).
      destruct Ha as [Ha|Ha].
      - apply OUTW; [clear - Ha AB0; lia| unfold XL; clear - Ha ABB EPV BSZ; lia].
      - apply OUTW; [clear - Ha RXB IMB; lia| unfold XL; clear - Ha RXB Q5 EPV BSZ; lia]. }
    assert (SCR' : scratch_ok m'' d LA)
      by exact (scratch_ok_L (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m'' HP XDOM CE LOSP PR d d SCR eq_refl).
    assert (V' : VAT psegsUS m'' (ac_sp F + SU_V_OFF) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM|]. rewrite vcells_size. unfold VSIZE, SU_V_OFF. cbn.
      clear - Q4 CE ALO EPV BSZ. unfold ARM_STACK_SU, SU_DS_FRAME in *. lia. }
    eapply (minvc_close_supdS LH LRS.hpP F d d st m m'' XL c c LA LBL);
      [ exact V | exact REL | exact WF | exact CH | exact HP | exact AEF | exact PAY | exact CFG | exact IB1 | exact IB2 | exact IB3
      | exact UP | exact UR | exact SO | exact SYS | exact SB | exact AOK | exact PR | exact (libdomS_of_libdom _ _ _ XDOM)
      | exact MI'' | exact ST2 | exact HP' | exact CB | exact ERR' | exact AUX' | exact LR'' | exact SCR' | exact V' | exact REL
      | exact WF | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | exact GZ ].
  Qed.

   
  Lemma cur_post_aliveSU : forall F (d : DS) st m0 m c slot z ist pv,
    suactx_ok F -> MemInvSUc LH LRS.hpP F d st m c ->
    (slot < 16)%N -> h_p (nthN slot (d_h d) h_empty) = Some (ZO_inf z ist) -> nthN slot (pws c) 0 = pv ->
    presSU F (winVSU F) m0 m ->
    (exists ni ai no ao : Z, zs_curwR m pv (Z_to_bv 64 ni) (Z_to_bv 64 ai) (Z_to_bv 64 no) (Z_to_bv 64 ao))
    /\ (forall m'' : mem, munch [(pv, pv + 8); (pv + 8, pv + 12); (pv + 24, pv + 32); (pv + 32, pv + 36)] m m'' ->
          wmono psegsUS m m'' -> mem_inv psegsUS m'' ->
          zs_curwR m'' pv (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) ->
          MemInvSUc LH LRS.hpP F d st m'' c /\ presSU F (winVSU F) m0 m'').
  Proof using CUR_CELLS CUR_FRAME.
    intros F d st m0 m c slot z ist pv AOK MC SLT HPS EPV PR0.
    split.
    - destruct (CUR_CELLS F d st m c slot z ist AOK MC SLT HPS) as (_ & _ & ni & ai & no & ao & CW). rewrite EPV in CW.
      exists (bv_unsigned ni), (bv_unsigned ai), (bv_unsigned no), (bv_unsigned ao). rewrite !MState.Z_to_bv_bv_unsigned. exact CW.
    - intros m'' MU WM MI'' CUR. pose proof cur_offsSU as (O1 & O2 & O3 & O4).
      split.
      + apply (CUR_FRAME F d st m m'' c slot z ist (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) AOK MC SLT HPS);
          [rewrite EPV; apply cur_munch4SU; exact MU| exact WM| exact MI''| rewrite EPV; exact CUR].
      + eapply presSU_trans; [exact PR0|].
        destruct MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CB & LR & _).
        assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
        pose proof (LRP.lux_slot_rep LR (N.to_nat slot) SLT') as (_ & _ & R).
        rewrite <- (nthN_nth slot (d_h d) h_empty), HPS, <- (nthN_nth slot (pws c) 0), EPV in R.
        destruct R as [(blk & Hblk & E & Rn) _].
        apply (presSU_heap_munchSU F (winVSU F) st LA LBL blk [(pv, pv + 8); (pv + 8, pv + 12); (pv + 24, pv + 32); (pv + 32, pv + 36)]
                 m m'' AOK HP
                 ltac:(apply In_lib_arena; apply LRP.pay_arena_sub; exact Hblk)); [| exact MU| exact WM].
        change (Z.of_N SIZEOF_z_stream) with 112 in Rn.
        repeat constructor; cbn [fst snd]; lia.
  Qed.

   
  Hypothesis trep_arena : forall m t LA HA blk, trep m t LA HA -> (3 <= length LA)%nat ->
      trep m t (blk :: LA) HA /\ (forall a, tfp t (blk :: LA) HA a -> tfp t LA HA a).
  Hypothesis tfp_t : forall t t' LA HA a, zt_win t' = zt_win t -> zt_ihdr t' = zt_ihdr t ->
      zt_heads t' = zt_heads t -> zt_ibufs t' = zt_ibufs t -> tfp t' LA HA a -> tfp t LA HA a.
  #[local] Abbreviation KD := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_def raw_malloc raw_free).
  #[local] Abbreviation KI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_inf raw_malloc raw_free).
  #[local] Abbreviation KG := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_gz raw_malloc raw_free).
  Variable GZCLOSE_STACK_SU : Z.
  Hypothesis ZB : zalloc_siteA_r2_body LH LRS.hpP.
  Hypothesis SLOTW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.HdNewTU.SLOTW_T LH.
  Hypothesis HPUTK : hput_siteSU_stmtK KD KI KG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC
                       LH LRS.hpP GZCLOSE_STACK_SU.
   
  Hypothesis FILE : forall (kind : Z) (bs : list Z) (pv : Z), (kind = K_RAW \/ kind = K_ZBUF) -> 0 < pv < 2^64 ->
      pend_lawsSU KD KI KG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC LH LRS.hpP GZCLOSE_STACK_SU
        (keep_viewSU LH bs pv) kind (DslZlibS.obj_of_kind kind bs) pv (Z.of_N (lengthN bs)).

  Theorem keep_cur_infOSU_H : keep_cur_infOSU_stmt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC
                                LH LRS.hpP GZCLOSE_STACK_SU.
  Proof using CUR_CELLS CUR_FRAME FILE GZCLOSE_STACK_SU HPUTK SLOTW ZB srep_def_frame srep_inf_frame tfp_t trep_arena trep_fp trep_frame.
    intros KILL HPUT F sp frame d st m c LA LBL kind bs psrc bsrc slot z ist hn pv
           x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK V REL WF CH SCR HP CB LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR SYS SB MEMI ST AUX GZ
           FRM FSZ SP16 SPV3 SPLO DI PCFE KO FB BL63 PBS INS BS1 BS2 RA2 FRM0 SLT NTH PWSL LOCE TKE.
     
    assert (LR_FRAME : LR_FRAME_lawSU LH).
    { intros m0 m0' d0 ps0 LA0 LBL0 H0 AG0 AB0. eapply LRP.lrH_frame; eassumption. }
     
    assert (HPS : h_p (nthN slot (d_h d) h_empty) = Some (ZO_inf z ist)) by (rewrite NTH; reflexivity).
    assert (MC0 : MemInvSUc LH LRS.hpP F d st m c).
    { exists LA, LBL.
      split; [exact V|]. split; [exact REL|]. split; [exact WF|]. split; [exact CH|]. split; [exact SCR|]. split; [exact HP|].
      split; [exact CB|]. split; [exact LR|]. split; [exact AEF|]. split; [exact SO|]. split; [exact PAY|]. split; [exact CFG|].
      split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|]. split; [exact ERR|]. split; [exact UP|]. split; [exact UR|].
      split; [exact SYS|]. split; [exact SB|]. split; [exact MEMI|]. split; [exact ST|]. split; [exact AUX| exact GZ]. }
    destruct (CUR_CELLS F d st m c slot z ist AOK MC0 SLT HPS) as (PV0 & PV1 & ni0 & ai0 & no0 & ao0 & CW0).
    rewrite PWSL in PV0, PV1, CW0.
    pose proof (wview_of_curwSU m pv _ _ _ _ CW0) as W0.
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    pose proof LR as LX0. unfold LRP.librepPH in LX0.
    pose proof (LRP.lux_slot_rep LX0 (N.to_nat slot) SLT') as (_ & _ & R0).
    rewrite <- (nthN_nth slot (d_h d) h_empty), HPS, <- (nthN_nth slot (pws c) 0), PWSL in R0.
    destruct R0 as [(B & HBp & EB & RB) _]. change (Z.of_N SIZEOF_z_stream) with 112 in RB.
    assert (HBl : In B (lib_arena LA)) by (apply LRP.pay_arena_sub; exact HBp).
    assert (NT0 : forall a, pv <= a < pv + 112 -> tfp (d_t d) LA HA a -> False).
    { intros a Ra Ht. apply (LRP.lux_strm_tfp LX0 (N.to_nat slot) a SLT'); [| | exact Ht].
      - right. exists z, ist. rewrite <- (nthN_nth slot (d_h d) h_empty). exact HPS.
      - rewrite <- (nthN_nth slot (pws c) 0), PWSL. unfold LRS.fp_strm. change (Z.of_N SIZEOF_z_stream) with 112. lia. }
    pose proof (LRP.lux_trep LX0) as TR0. pose proof (LRP.lux_la3 LX0) as LA30.
    pose proof (LRP.lux_words_apart srep_def srep_inf trep tfp m d (pws c) LA LBL HA LX0) as WAP0.
     
    set (librep := LH) in *. set (hp := LRS.hpP) in *.
    lazymatch type of GZ with _ /\ _ => destruct GZ as [GZ ASTRm] | _ => idtac end.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    assert (RZ : ac_lo F + 48 + ZALLOC_STACK <= sp) by (unfold KEEP_DEPTH_SU in SPLO; lia).
    assert (RH : ac_lo F + HPUT_DEPTH_SU GZCLOSE_STACK_SU <= sp) by (unfold KEEP_DEPTH_SU in SPLO; lia).
    assert (PZ0 : 0 <= ZALLOC_STACK) by (unfold ZALLOC_STACK, RMALLOC_STACK; lia).
    clear SPLO.
    unfold SU_TR_FRAME, ARM_STACK_SU, SU_V_OFF, SU_DS_FRAME, P_KEEP_SU in *. unfold wz in *.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INS) as (S1 & S2 & S3 & S4 & S5).
    pose proof (bytes_at_bound _ _ _ _ PBS) as PBB. rewrite to_bytes_length in PBB.
    pose proof (rw_cells_bound _ _ _ _ FRM) as FRB.
    assert (ZL : 0 <= zlength bs) by (unfold zlength; lia).
    assert (KZ : zu64 kind) by (destruct KO as [-> | ->]; unfold zu64, K_RAW, K_ZBUF; lia).
    destruct (stk_split _ _ _ sp _ ST ltac:(lia)) as [STlo SThi].
    apply implM_prefix'.
    eapply (keep_enterP x1 (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
              FR fc sp (ac_sp F + 432) kind psrc (zlength bs) (ac_lo F) ltac:(unfold zu64; lia) ltac:(lia) _ m STlo MEMI).
    -
      intros N0 m1 MU1 WM1 MI1 ST1.
      assert (Ebs : bs = []) by (destruct bs; [reflexivity| exfalso; unfold zlength in N0; cbn in N0; lia]). subst bs.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.keepD. apply implMD_ret. apply evt_done.
      destruct (pieces_belowSU librep LR_FRAME F d st m m1 [(sp - 48, sp)] c LA LBL _ sp AOK V CH SCR HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR SYS SB AUX
                  MU1 WM1 ltac:(unfold wbelow; repeat constructor; cbn; lia) ltac:(unfold SU_V_OFF; lia))
        as (V1 & CH1 & SCR1 & HP1 & LR1 & AEF1 & SO1 & PAY1 & CFG1 & ERR1 & UP1 & UR1 & SYS1 & SB1 & AUX1).
      assert (SH1 : stk psegsUS m1 sp (ac_sp F)) by (eapply stk_transport_disjoint; [exact SThi| exact MU1| exact WM1| cbn; lia]).
      pose proof (stk_merge _ _ _ _ _ ST1 SH1 ltac:(lia)) as STF1.
      assert (MC1 : MemInvSUc librep hp F d st m1 c).
      { exists LA, LBL.
        split; [exact V1|]. split; [exact REL|]. split; [exact WF|]. split; [exact CH1|]. split; [exact SCR1|]. split; [exact HP1|].
        split; [exact CB|]. split; [exact LR1|]. split; [exact AEF1|]. split; [exact SO1|]. split; [exact PAY1|]. split; [exact CFG1|].
        split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|]. split; [exact ERR1|]. split; [exact UP1|]. split; [exact UR1|].
        split; [exact SYS1|]. split; [exact SB1|]. split; [exact MI1|]. split; [exact STF1|].
        split; [exact AUX1| first [ exact GZ | split; [ exact GZ |
           
          destruct ASTRm as (saK & CK & AOKK); exists saK; split; [| exact AOKK]; unfold SU_SC_ASTR in CK |- *;
          eapply rw_cells_transport; [exact CK| exact MU1| exact WM1|];
          eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow_disjoint _ (ac_lo F) sp); [unfold wbelow; repeat constructor; cbn; lia|];
          left; replace (Z.of_nat (cells_size [Cells.CB 40001 saK])) with 40001 by (vm_compute; reflexivity); lia ] ] ]. }
      assert (PR1 : presSU F (winVSU F) m m1)
        by exact (kp_presSU_stk F st LA LBL m m1 (sp - 48) sp HP AOK MU1 WM1 ltac:(lia) ltac:(unfold SU_DS_FRAME; lia)).
      destruct (cur_post_aliveSU F d st m m1 c slot z ist pv AOK MC1 SLT HPS PWSL PR1) as [CA1 CB1].
      eexists _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, FR, fc, m1, c.
      split; [reflexivity|]. split; [exact FRM0|]. split; [exact MC1|].
      split; [eapply rw_cells_transport; [exact FRM| exact MU1| exact WM1| cbn; lia]|].
      split; [exact PR1|].
      cbn [snd]. split; [exact DI|]. split; [apply mf_refl; [unfold GZCLOSE_TICKS_S; lia| exact PCFE]|]. split; [exact CA1| exact CB1].
    -  
      intros Nn m1 MU1 WM1 MI1 ST1 KF1.
      set (n' := keep_nP (zlength bs)) in *.
      pose proof (keep_nP_range (zlength bs) ltac:(clear - ZL Nn; lia)) as NR. fold n' in NR.
      destruct bs as [|b0 bs0]; [exfalso; apply Nn; reflexivity|].
      cbv beta iota delta [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.keepD]. set (bs := b0 :: bs0) in *. clearbody bs.
      apply evt_done. apply implMD_bind_cps. unfold DslPrimD.dsl_dup. change (DSL_BUF_MAX DslZlib.Lz) with 65536%N. cbv zeta.
      assert (LENF : lengthN (ltakeN DslZlib.KEEP_MAX bs) = Z.to_N n').
      { pose proof (lengthN_keepSU bs) as X. rewrite N.add_0_r in X. exact X. }
      rewrite LENF, N.add_0_r. change (65536 <? 0)%N with false. rewrite orb_false_r, orb_diag.
      replace (65536 <? Z.to_N n')%N with false by (symmetry; apply N.ltb_ge; clear - NR; lia).
      apply implMD_bind_cps.
      destruct (pieces_belowSU librep LR_FRAME F d st m m1 [(sp - 48, sp)] c LA LBL _ sp AOK V CH SCR HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR SYS SB AUX
                  MU1 WM1 ltac:(unfold wbelow; repeat constructor; cbn; lia) ltac:(unfold SU_V_OFF; lia))
        as (V1 & CH1 & SCR1 & HP1 & LR1 & AEF1 & SO1 & PAY1 & CFG1 & ERR1 & UP1 & UR1 & SYS1 & SB1 & AUX1).
      assert (SH1 : stk psegsUS m1 sp (ac_sp F)) by (eapply stk_transport_disjoint; [exact SThi| exact MU1| exact WM1| cbn; lia]).
      assert (FRM1 : rw_cells psegsUS m1 sp frame) by (eapply rw_cells_transport; [exact FRM| exact MU1| exact WM1| cbn; lia]).
      assert (PBS1 : bytes_at psegsUS m1 psrc (to_bytes bs)).
      { eapply bytes_at_transport; [exact PBS| exact MU1|]. rewrite to_bytes_length. cbn. clear - S4 CE ALO BS1 BS2 PBB RZ PZ0. zlenS. lia. }
      pose proof (kp_presSU_stk F st LA LBL m m1 (sp - 48) sp HP AOK MU1 WM1 ltac:(lia) ltac:(unfold SU_DS_FRAME; lia)) as PR01.

      eapply implMD_mono.
      { eapply (ZB F d st m1 c LA LBL (sp + -48) n' FR fc);
          first [ exact AOK| exact V1| exact REL| exact WF| exact CH1| exact SCR1| exact HP1| exact CB| exact LR1| exact AEF1| exact SO1
                | exact PAY1| exact CFG1| exact IB1| exact IB2| exact IB3| exact ERR1| exact UP1| exact UR1| exact SYS1| exact SB1| exact MI1
                | exact AUX1| exact FRM0| exact ST1 | idtac ].
        all: try (clear - RZ PZ0; lia).
        all: try (clear - SP16 SPV3; unfold SU_DS_FRAME in *; lia).
        all: try (clear - SP16; Z.div_mod_to_equations; lia).
        all: try (clear - NR; lia).
        all: fail "zalloc side". }
      cbv beta. intros [ok d1] st1 ms1 PO.
      destruct PO as (q0 & q1 & q2 & ra0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & q3 & q4 & q5 & q6 & m2 & -> & ZC & CB2 & CASE).
      apply implMD_ret. apply evt_done. cbn [fst snd].
      rewrite (ret_pc_even P_KEEP_RET1) by (unfold P_KEEP_RET1; cbn; lia).
      pose proof ZC as (MI2 & ST2 & ERR2 & AUX2 & SOE2 & AEF2 & SO2 & PAY2 & CFG2 & UP2 & UR2 & SYS2 & SB2 & FRK2 & PR12 & ZP2).
      assert (KF2 : keep_frameP x1 x8 x9 x18 x19 x20 sp m2).
      { unfold keep_frameP in *. apply (FRK2 _ _ KF1); [lia| unfold SU_V_OFF; cbn; lia]. }
      assert (FRM2 : rw_cells psegsUS m2 sp frame) by (apply (FRK2 _ _ FRM1); [lia| unfold SU_V_OFF; lia]).
      assert (SH2 : stk psegsUS m2 sp (ac_sp F)).
      { pose proof SThi as (SQ0 & SQ1 & _). eapply stk_presSU; [exact SH1|]. intros a Ha. apply ZP2; [lia| left; lia| unfold vwin_al, SU_V_OFF; lia]. }
      destruct ok.
      2:{
        destruct CASE as (Ed1 & Ea0 & V2 & CH2 & SCR2 & HP2 & LR2). subst d1 ra0.
        apply implM_prefix'.
        eapply (keep_nullP x1 (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                  FR fc sp (ac_sp F + 432) kind psrc (ac_lo F) ltac:(lia)); [exact ST2| exact KF2| exact MI2|].
        intros m3 -> ST3. apply implMD_ret. apply evt_done.
        pose proof (stk_merge _ _ _ _ _ ST3 SH2 ltac:(lia)) as STF2.
        assert (MC2 : MemInvSUc librep hp F d st1 m2 c).
        { exists LA, LBL.
          split; [exact V2|]. split; [exact REL|]. split; [exact WF|]. split; [exact CH2|]. split; [exact SCR2|]. split; [exact HP2|].
          split; [exact CB2|]. split; [exact LR2|]. split; [exact AEF2|]. split; [exact SO2|]. split; [exact PAY2|]. split; [exact CFG2|].
          split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|]. split; [exact ERR2|]. split; [exact UP2|]. split; [exact UR2|].
          split; [exact SYS2|]. split; [exact SB2|]. split; [exact MI2|]. split; [exact STF2|].
          split; [exact AUX2| first [ exact GZ | split; [ exact GZ |
             
            destruct ASTRm as (saK & CK & AOKK); exists saK; split; [| exact AOKK]; unfold SU_SC_ASTR in CK |- *;
            eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.USpPres.rpres_rw_cells _ _ _ m1 m2);
            [ exact ZP2
            | eapply rw_cells_transport; [exact CK| exact MU1| exact WM1|];
              eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow_disjoint _ (ac_lo F) sp); [unfold wbelow; repeat constructor; cbn; lia|];
              left; replace (Z.of_nat (cells_size [Cells.CB 40001 saK])) with 40001 by (vm_compute; reflexivity); lia
            | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rclient_range; right; left; replace (Z.of_nat (cells_size [Cells.CB 40001 saK])) with 40001 by (vm_compute; reflexivity);
              unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RLIBC, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RCTX,
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RERRNO, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RSSP_GUARD,
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RGOT_SSP; lia
            | intros a Ha; replace (Z.of_nat (cells_size [Cells.CB 40001 saK])) with 40001 in Ha by (vm_compute; reflexivity);
              unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_zalloc_spec_r2.vwin_al; try (unfold SU_V_OFF); lia ] ] ] ]. }
        assert (PR02 : presSU F (winVSU F) m m2) by (eapply presSU_trans; [exact PR01| exact PR12]).
        destruct (cur_post_aliveSU F d st1 m m2 c slot z ist pv AOK MC2 SLT HPS PWSL PR02) as [CA2 CB2'].
        eexists _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, FR, fc, m2, c.
        split; [reflexivity|]. split; [exact FRM0|]. split; [exact MC2|].
        split; [exact FRM2|].
        split; [exact PR02|].
        cbn [snd]. split; [exact DI|]. split; [apply mf_refl; [unfold GZCLOSE_TICKS_S; lia| exact PCFE]|]. split; [exact CA2| exact CB2']. }
       
      destruct CASE as (p & A & Ed1 & Ea0 & BR & LOK & V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & LR2 & BP2). subst ra0 d1.
      unfold SU_V_OFF in *.
      pose proof BR as (BA1 & BA2 & BA3 & BA4 & BA5).
      set (COPY := firstn (Z.to_nat n') bs) in *.
      assert (ECOPY : map byte_of (ltakeN DslZlib.KEEP_MAX bs) ++ repeatN 0 0 = COPY) by (subst COPY n'; apply keep_copy_eqSU; exact FB).
      rewrite ECOPY.
      assert (LCOPY : length COPY = Z.to_nat n') by (subst COPY n'; apply keep_copy_lengthSU).
      assert (ZLC : zlength COPY = n') by (unfold zlength; rewrite LCOPY; clear - NR; lia).
      assert (FBC : Forall (fun b => 0 <= b < 256) COPY) by (subst COPY; apply bytes_ok_firstn; exact FB).
      assert (PBS2 : bytes_at psegsUS m2 psrc (to_bytes bs)).
      { eapply rpres_bytes_at; [exact ZP2| exact PBS1| right; right; exists bsrc; split; [exact INS| rewrite to_bytes_length; zlenS; lia]|].
        unfold vwin_al. rewrite to_bytes_length. intros a Ha. clear - Ha S4 CE ALO BS1 BS2 PBB. zlenS. lia. }
      assert (SRC2 : bytes_at psegsUS m2 psrc (to_bytes COPY)).
      { pose proof (firstn_skipn (Z.to_nat n') (to_bytes bs)) as E. rewrite <- E in PBS2.
        apply (proj1 (bytes_at_app _ _ _ _ _)) in PBS2. destruct PBS2 as [X _].
        subst COPY. unfold to_bytes in X |- *. rewrite firstn_map in X. exact X. }
      pose proof (fresh_apartSU st1 (ac_lb F) LA LBL (p, A, 16 + n') bsrc m2 HP2 INS) as APART. cbn [blk_addr blk_size fst snd] in APART.

      apply implM_prefix'.
      eapply (keep_copyP x1 (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                FR fc sp (ac_sp F + 432) kind psrc (ac_lo F) ltac:(unfold zu64; lia) ltac:(lia)
                _ m2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ (A + 16) n' (to_bytes COPY) (repeat (Z_to_bv 8 0) (Z.to_nat n')));
        [exact ST2| exact KF2| exact MI2| clear - BA1; lia| clear - BA4 AH; lia| exact NR
        | clear - PBB BS2 S4 AH NR; unfold zlength in *; subst n'; unfold keep_nP, KEEP_MAXZP; lia
        | exact SRC2| rewrite to_bytes_length; exact LCOPY| exact BP2| | left; clear - BA4 CE; lia|].
      { subst n'. clear - APART BS1 BS2 ZL. unfold keep_nP, KEEP_MAXZP in *. zlenS. lia. }
      intros m3 z5 z6 z7 z14 z15 z16 z17 z28 z29 z30 z31 MU23 WM23 MI3 ST3 DST3 SRC3.

      set (c2 := zgrow_c c A (16 + n')) in *.
      assert (EAR2 : mv_arena c2 = A) by (subst c2; unfold zgrow_c; first [vmcbn; reflexivity| reflexivity| cbn; reflexivity]).
      assert (EHV2 : mv_h c2 = mv_h c) by (subst c2; unfold zgrow_c; first [vmcbn; reflexivity| reflexivity| cbn; reflexivity]).
      assert (PWS2 : pws c2 = pws c) by (unfold pws; rewrite EHV2; reflexivity).
      set (dz := zgrant d p (16 + n')) in *.
      assert (V3 : VAT psegsUS m3 (ac_sp F + 432) c2).
      { unfold VAT in *. eapply rw_cells_transport; [exact V2| exact MU23| exact WM23| rewrite vcells_size; unfold VSIZE; cbn; clear - BA4 CE ALO; lia]. }
      assert (SH3 : stk psegsUS m3 sp (ac_sp F)) by (eapply stk_transport_disjoint; [exact SH2| exact MU23| exact WM23| cbn; lia]).
      pose proof (stk_merge _ _ _ _ _ ST3 SH3 ltac:(lia)) as STF3.
      assert (FRM3 : rw_cells psegsUS m3 sp frame) by (eapply rw_cells_transport; [exact FRM2| exact MU23| exact WM23| cbn; lia]).
      assert (NL3 : MemInvSUcNL hp F dz st1 m3 c2 ((p, A, 16 + n') :: LA) LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t dz)))).
      { abstract (eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_zsite.minvc_close_growP_NL hp F d dz st st1 m1 m2 m3 [(A + 16, A + 16 + n')] c c2 LA LBL p A n' (sp + -48));
          first [ exact AOK| exact IB1| exact IB2| exact IB3| exact ZC| exact CH2| exact SCR2| exact HP2| exact CB2| exact BR| exact SYS2| exact SB2
                | exact MU23| exact WM23| exact MI3| exact STF3| exact V3| exact REL2| exact WF2| exact EAR2| exact EHV2| exact GZ
                | split; [ exact GZ |
                   
                  destruct ASTRm as (saK & CK & AOKK); exists saK; split; [| exact AOKK]; unfold SU_SC_ASTR in CK |- *;
                  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.USpPres.rpres_rw_cells _ _ _ m1 m2);
                  [ exact ZP2
                  | eapply rw_cells_transport; [exact CK| exact MU1| exact WM1|];
                    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow_disjoint _ (ac_lo F) sp); [unfold wbelow; repeat constructor; cbn; lia|];
                    left; replace (Z.of_nat (cells_size [Cells.CB 40001 saK])) with 40001 by (vm_compute; reflexivity); lia
                  | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rclient_range; right; left; replace (Z.of_nat (cells_size [Cells.CB 40001 saK])) with 40001 by (vm_compute; reflexivity);
                    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RLIBC, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RCTX,
                      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RERRNO, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RSSP_GUARD,
                      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RGOT_SSP; lia
                  | intros a Ha; replace (Z.of_nat (cells_size [Cells.CB 40001 saK])) with 40001 in Ha by (vm_compute; reflexivity);
                    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_zalloc_spec_r2.vwin_al; try (unfold SU_V_OFF); lia ] ]
                | reflexivity| idtac ];
          try lia;
          try (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_zsite.wgrow; constructor; [cbn; right; right; lia| constructor])). }

      assert (LR3 : librep m3 d (pws c) LA LBL).
      { abstract (apply (LR_FRAME m2 m3 d (pws c) LA LBL LR2); [| eapply arena_chain_blocks_of; exact CH1];
        intros a Ha; apply MU23;
        assert (R : 0 <= a < 2^64 /\ (a < A + 16 \/ A + 16 + n' <= a))
          by (destruct Ha as [Ha|[Ha|Ha]];
              [ destruct Ha as (b & Hb & Hr); assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact Hb);
                pose proof (fresh_apartSU st1 (ac_lb F) LA LBL (p, A, 16 + n') b m2 HP2 HbL) as D; cbn [blk_addr blk_size fst snd] in D;
                pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP1 HbL) as (Q1 & _ & _ & Q4 & _); clear - D Hr Q1 Q4; lia
              | destruct Ha as (b & Hb & Hr); apply In_lib_arena in Hb;
                assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb);
                pose proof (fresh_apartSU st1 (ac_lb F) LA LBL (p, A, 16 + n') b m2 HP2 HbL) as D; cbn [blk_addr blk_size fst snd] in D;
                pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP1 HbL) as (Q1 & _ & _ & Q4 & _); clear - D Hr Q1 Q4; lia
              | unfold PLIB_W_LO, PLIB_W_HI in Ha; lia ]);
        rewrite wa_unsigned by lia; cbn [outside]; split; [lia| exact I]). }
      assert (VIEW : keep_viewSU librep COPY (A + 16) m3 dz (pws c2) ((p, A, 16 + n') :: LA) LBL).
      { abstract (split; [| split];
        [ exists p, A, (16 + n'), LA, d; split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|];
          split; [reflexivity|]; rewrite PWS2; exact LR3
        | pose proof (rw_cells_bytes_at _ _ _ _ DST3) as X; cbn [cells_bytes cbytes app] in X; rewrite app_nil_r in X; exact X
        | exists p, A, (16 + n'), LA; split; [reflexivity|]; split; [reflexivity|]; split; [rewrite ZLC; lia|];
          split; [rewrite ZLC; clear - NR; lia|];
          split;
          [ intros a Ha; rewrite ZLC in Ha; split;
            [ unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.DUSImg.PDSL_STATICS; clear - Ha BA1 BA4 BA5 AH; lia
            | intros (b & Hb & Hr); apply In_lib_arena in Hb;
              assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb);
              pose proof (fresh_apartSU st1 (ac_lb F) LA LBL (p, A, 16 + n') b m2 HP2 HbL) as D;
              cbn [blk_addr blk_size fst snd] in D; clear - Ha Hr D; lia ]
          | intros j Hj Hocc; rewrite PWS2; rewrite !nthN_nth in *;
            pose proof (SLOTW m2 d (pws c) LA LBL st1 (ac_lb F) (p, A, 16 + n') m2 LR2 HP2 ltac:(cbn; clear - NR; lia) ltac:(cbn; clear - NR; lia)
                          (N.to_nat j) ltac:(clear - Hj; lia)) as X;
            cbn [blk_addr fst] in X; apply X; exact Hocc ] ]). }
      assert (MC3 : MemInvSUc (keep_viewSU librep COPY (A + 16)) hp F dz st1 m3 c2).
      { apply (proj2 (MemInvSUc_NL (keep_viewSU librep COPY (A + 16)) hp F dz st1 m3 c2)).
        exists ((p, A, 16 + n') :: LA), LBL. split; [exact NL3| exact VIEW]. }
      assert (DI1 : dinv dz) by (apply zgrant_dinvKU; [exact DI| exact WF2| clear - NR; lia]).
      assert (PR23 : presSU F (winVSU F) m2 m3).
      { eapply (presSU_heap_writeK F st1 LA LBL (p, A, 16 + n') m2 m3 (A + 16) n'); [exact AOK| exact HP2| cbn; lia| cbn; lia| exact MU23| exact WM23]. }

      assert (HBO : hbytes_ok (hput_eS kind (DslZlibS.obj_of_kind kind COPY) (Z.of_N (lengthN COPY)))).
      { intros bs1 Hb. destruct (obj_of_kind_casesSU kind COPY KO) as [[_ E]|[_ E]]; rewrite E in Hb; cbn in Hb.
        all: destruct Hb as [Hb|Hb]; inversion Hb.
        all: exact FBC. }


      assert (PR03 : presSU F (winVSU F) m m3) by (eapply presSU_trans; [exact PR01|]; eapply presSU_trans; [exact PR12| exact PR23]).
      pose proof (LocalePresSU.LOCALE_OK_presSU F (winVSU F) m m3 PR03 LOCE) as LOC3.
      assert (TKZ : d_alloc_n dz + GzCloseM.GZCLOSE_TICKS_S < 2^31).
      { pose proof (mf_alloc_n _ _ _ (zgrant_mfKU d p (16 + n') PCFE)) as AN. fold dz in AN. clear - AN TKE. lia. }
      apply evt_done. apply implMD_bind_cps.
      replace (Z_to_bv 64 n') with (Z_to_bv 64 (Z.of_N (lengthN COPY))) by (rewrite lengthN_length; f_equal; unfold zlength in ZLC; lia).
      change (Z_to_bv 64 P_KEEP_HPUT') with (Z_to_bv 64 SU_DSL_HPUT).
      eapply implMD_mono.
      { eapply (HPUTK (keep_viewSU librep COPY (A + 16)) F dz st1 m3 c2 kind (DslZlibS.obj_of_kind kind COPY) (A + 16) (Z.of_N (lengthN COPY)) sp frame);
          [ exact (FILE kind COPY (A + 16) KO ltac:(lia))| exact AOK| exact MC3| exact DI1| exact FRM3| exact FSZ| exact SP16| exact SPV3
          | clear - RH; lia
          | destruct (obj_of_kind_casesSU kind COPY KO) as [[-> E]|[-> E]]; rewrite E; reflexivity
          | intros g Eg; destruct (obj_of_kind_casesSU kind COPY KO) as [[_ E]|[_ E]]; rewrite E in Eg; discriminate Eg
          | rewrite lengthN_length; lia
          | exact RA2| exact FRM0| exact HBO| exact LOC3| exact TKZ ]. }
      cbv beta. intros [k d2] st2 ms2 PO2.
      destruct PO2 as (ra4 & u0 & u1 & u2 & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & u3 & u4 & u5 & u6 & FR4 & fc4 & m4 & dk & c4
                       & -> & FRM04 & MC4 & FRc4 & PR34 & Eslot & KFG & DIK & Ed2 & DI2 & SLTk & PWv & K1 & K2 & K3 & K4).
      apply implMD_ret. apply evt_done. cbn [snd].
       
      assert (MF : mf GZCLOSE_TICKS_S d d2).
      { abstract (assert (PCZ : d_pc dz <= d_fe dz) by exact PCFE;
        pose proof (zgrant_mfKU d p (16 + n') PCFE) as M1; fold dz in M1;
        pose proof (u8DS_mfKU dz PCZ) as M2;
        assert (PC1 : d_pc (snd (u8DS dz)) <= d_fe (snd (u8DS dz))) by (rewrite (mf_fe _ _ _ M2); exact (proj2 (mf_pc _ _ _ M2)));
        assert (M3' : mf 0 (snd (u8DS dz)) (hclr k (snd (u8DS dz)))) by (unfold hclr; apply sd_h_mfKU; apply mf_refl; [lia| exact PC1]);
        pose proof (kill_gz_mfKU (hclr k (snd (u8DS dz))) dk KFG PC1) as M3;
        rewrite Ed2; apply sd_h_mfKU;
        assert (MT : mf (0 + (0 + (0 + GzCloseM.GZCLOSE_TICKS_S))) d dk)
          by (eapply mf_trans; [exact M1| | lia| unfold GzCloseM.GZCLOSE_TICKS_S; lia];
              eapply mf_trans; [exact M2| | lia| unfold GzCloseM.GZCLOSE_TICKS_S; lia];
              eapply mf_trans; [exact M3'| exact M3| lia| unfold GzCloseM.GZCLOSE_TICKS_S; lia]);
        eapply mf_mono; [exact MT| unfold GzCloseM.GZCLOSE_TICKS_S, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.GZCLOSE_TICKS_S; lia]). }
      assert (PR04 : presSU F (winVSU F) m m4).
      { eapply presSU_trans; [exact PR01|]. eapply presSU_trans; [exact PR12|]. eapply presSU_trans; [exact PR23| exact PR34]. }
       
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_zsite.zgrant_fields d p (16 + n')) as (ZA & ZH & ZT & _). fold dz in ZA, ZH, ZT.
      assert (U8 : d_h (snd (u8DS dz)) = d_h d /\ d_t (snd (u8DS dz)) = d_t d).
      { unfold u8DS. destruct (d_fe dz <=? d_pc dz); cbn; split; assumption. }
      destruct U8 as [U8H U8T].
      assert (DHK : d_h dk = set_nthN k (d_h d) h_empty).
      { rewrite (kg_eq _ _ KFG) at 1. rewrite <- U8H. reflexivity. }
      assert (DTK : d_t dk = DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d) (DslZlibS.zt_sys (d_t dk))) (DslZlibS.zt_errno (d_t dk))).
      { rewrite (kg_eq _ _ KFG) at 1. rewrite <- U8T. reflexivity. }
      assert (DH2 : forall j, (j < 16)%N -> j <> k -> nthN j (d_h d2) h_empty = nthN j (d_h d) h_empty).
      { intros j Hj Hne. rewrite Ed2. cbn [d_h sd_h]. rewrite nthN_set_nthN_otherK by exact Hne.
        rewrite DHK, nthN_set_nthN_otherK by exact Hne. reflexivity. }
      assert (W2 : forall j, (j < 16)%N -> j <> k -> nthN j (pws c4) 0 = nthN j (pws c) 0).
      { intros j Hj Hne. rewrite (K1 j Hj Hne), PWS2. reflexivity. }
      destruct (N.eq_dec slot k) as [EK|NEK].
      2:{  
        assert (HPS2 : h_p (nthN slot (d_h d2) h_empty) = Some (ZO_inf z ist)) by (rewrite (DH2 slot SLT NEK); exact HPS).
        assert (PW4 : nthN slot (pws c4) 0 = pv) by (rewrite (W2 slot SLT NEK); exact PWSL).
        destruct (cur_post_aliveSU F d2 st2 m m4 c4 slot z ist pv AOK MC4 SLT HPS2 PW4 PR04) as [CA4 CB4].
        eexists ra4, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, FR4, fc4, m4, c4.
        split; [reflexivity|]. split; [exact FRM04|]. split; [exact MC4|]. split; [exact FRc4|].
        split; [exact PR04|]. split; [exact DI2|]. split; [exact MF|]. split; [exact CA4| exact CB4]. }
       
      rewrite <- EK in K1, K3, PWv, DH2, W2, DHK.
      set (LAv := (p, A, 16 + n') :: LA) in *.
      pose proof NL3 as (V3' & REL3' & WF3' & CH3 & SCR3' & HP3 & _).
      assert (INBv : In B LAv) by (right; apply In_lib_arena; exact HBl).
      assert (HBlv : In B (lib_arena LAv)) by (apply LRP.lib_arena_cons_in; [exact LA30| exact HBl]).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP3) as NDH3.
      assert (INB3 : In B (ac_lb F ++ LAv ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact INBv).
       
      assert (CH4 : arena_chain psegsUS m4 (mv_arena c4) (d_arena d2) LAv).
      { abstract (apply (K3 LAv CH3); intros b a Hb Ra Rv; rewrite PWS2, PWSL in Rv;
        destruct (Z.eq_dec (blk_addr b) (blk_addr B)) as [EAb|NEb];
        [ clear - EAb Ra Rv EB; lia
        | assert (Hb3 : In b (ac_lb F ++ LAv ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb);
          pose proof (arena_chain_sz16CU m3 _ _ _ CH3 b Hb) as S16;
          apply (LRP.rheap_apart st1 (ac_lb F ++ LAv ++ LBL) m3 b B a HP3 Hb3 INB3); [| clear - Ra S16; lia| clear - Rv EB RB; lia];
          apply (LRP.ids_apart_vals _ b B NDH3 Hb3 INB3); intros <-; apply NEb; reflexivity ]). }
       
      assert (DEADv : forall j, (j < 16)%nat -> h_p (nth j (d_h d2) h_empty) <> None -> nth j (pws c4) 0 <> pv).
      { abstract (intros j Hj Hl Ew;
        destruct (N.eq_dec (N.of_nat j) slot) as [Ej|NEj];
        [ rewrite <- (Nat2N.id j), <- nthN_nth, Ej, PWv in Ew;
          pose proof (fresh_apartSU st1 (ac_lb F) LA LBL (p, A, 16 + n') B m2 HP2
                        ltac:(apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact HBl)) as D;
          cbn [blk_addr blk_size fst snd] in D; clear - D Ew EB RB NR; lia
        | assert (Hj' : (N.of_nat j < 16)%N) by lia;
          pose proof (DH2 (N.of_nat j) Hj' NEj) as Ehj;
          rewrite !nthN_nth in Ehj; rewrite !Nat2N.id in Ehj;
          assert (Ewj : nth j (pws c4) 0 = nth j (pws c) 0)
            by (pose proof (W2 (N.of_nat j) Hj' NEj) as X; rewrite <- (Nat2N.id j); rewrite <- !nthN_nth; exact X);
          rewrite Ehj in Hl; rewrite Ewj in Ew;
          assert (NE' : j <> N.to_nat slot) by (intros ->; apply NEj; lia);
          apply (WAP0 j (N.to_nat slot) Hj SLT' NE' Hl);
          first [ solve [ rewrite <- (nthN_nth slot (d_h d) h_empty), HPS; discriminate ]
                | solve [ intros [_ [fd Efd]]; rewrite <- (nthN_nth slot (d_h d) h_empty), HPS in Efd; discriminate ]
                | solve [ rewrite Ew, <- (nthN_nth slot (pws c) 0), PWSL; reflexivity ] ] ]). }
       
      assert (NT4 : forall a, pv <= a < pv + 112 -> tfp (d_t d2) LAv HA a -> False).
      { abstract (intros a Ra Ht; apply (NT0 a Ra);
        assert (ET2 : d_t d2 = d_t dk) by (rewrite Ed2; reflexivity);
        rewrite ET2, DTK in Ht;
        assert (Ht0 : tfp (d_t d) LAv HA a)
          by (apply (tfp_t (d_t d) (DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d) (DslZlibS.zt_sys (d_t dk))) (DslZlibS.zt_errno (d_t dk)))
                   LAv HA a); [destruct (d_t d); reflexivity .. | exact Ht]);
        exact (proj2 (trep_arena m (d_t d) LA HA (p, A, 16 + n') TR0 LA30) a Ht0)). }
       
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP
                    ltac:(apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact HBl)) as (QB1 & QB2 & QB3 & QB4 & QB5).
      pose proof ATOP_hi as AH0.
      assert (RA64 : forall a, pv <= a < pv + 36 -> 0 <= a < 2^64) by (intros a Ra; clear - Ra QB1 QB4 EB RB AH0; lia).
      assert (WV4 : forall a, pv <= a < pv + 12 \/ pv + 24 <= a < pv + 36 -> wview psegsUS m4 (wa a) <> None).
      { abstract (intros a Ra;
        assert (Rb : blk_addr B <= a < blk_addr B + blk_size B) by (clear - Ra EB RB; lia);
        assert (Ra64 : 0 <= a < 2^64) by (apply RA64; clear - Ra; lia);
        assert (W1a : wview psegsUS m1 (wa a) <> None) by (apply WM1; apply W0; exact Ra);
        assert (W2a : wview psegsUS m2 (wa a) <> None)
          by (refine (proj2 (ZP2 a Ra64 _ _) W1a);
              [ right; right; exists B; split; [apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact HBl| exact Rb]
              | unfold vwin_al, SU_V_OFF; clear - Rb QB4 CE ALO; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia ]);
        apply (K4 LAv a CH3 Ra64); [| apply WM23; exact W2a];
        exists B; split; [apply in_or_app; right; exact INBv| exact Rb]). }
      assert (BRB : 0 <= pv /\ pv + 36 <= 2^64 /\ (pv + 36 <= AddrUS.img_lo \/ AddrUS.img_hi <= pv)).
      { clear - QB1 QB4 QB5 EB RB AH0. lia. }
      assert (RB' : pv + 112 <= blk_addr B + blk_size B) by (clear - EB RB; lia).
      destruct BRB as (BR1 & BR2 & BR3).
      destruct (curw_of_wviewSU m4 pv BR1 BR2 BR3 WV4) as (ni4 & ai4 & no4 & ao4 & CW4).
      eexists ra4, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, FR4, fc4, m4, c4.
      split; [reflexivity|]. split; [exact FRM04|]. split; [exact MC4|]. split; [exact FRc4|].
      split; [exact PR04|]. split; [exact DI2|]. split; [exact MF|].
      split; [exists ni4, ai4, no4, ao4; exact CW4|].
      intros m'' MU WM MI'' CUR.
      split.
      + apply (cur_clear_deadSU F d2 st2 m4 m'' c4 LAv B pv AOK MC4 CH4 HBlv EB RB' NT4 DEADv); [apply cur_munch4SU; exact MU| exact WM| exact MI''].
      + eapply presSU_trans; [exact PR04|].
        pose proof MC4 as (LA4 & LBL4 & _ & _ & _ & CH4' & _ & HP4 & _).
        assert (ELA4 : LA4 = LAv) by (eapply arena_chain_uniqCU; [exact CH4'| exact CH4]). subst LA4.
        apply (presSU_heap_munchSU F (winVSU F) st2 LAv LBL4 B [(pv, pv + 8); (pv + 8, pv + 12); (pv + 24, pv + 32); (pv + 32, pv + 36)]
                 m4 m'' AOK HP4 INBv); [| exact MU| exact WM].
        clear - EB RB'. repeat constructor; cbn [fst snd]; lia.
  Qed.

End KeepCurInfHU.
