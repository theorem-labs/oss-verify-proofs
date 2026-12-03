(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import PA_fr_lib PA_minv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require TrampSysStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).



Definition armX (lo sp : Z) (S : list (Z * Z)) (a : Z) : Prop :=
  (lo <= a < sp - SU_DS_FRAME + SU_DS_SAVES_OFF \/ sp + SU_V_OFF <= a < sp + SU_V_OFF + 648)
  \/ (exists iv, In iv S /\ fst iv <= a < snd iv) \/ (PAEF_BLOCK + 8 <= a < PAEF_BLOCK + 12).

Section AMinvR.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Hypothesis LR_FRAME_S : LR_FRAME_S_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.

  Section TransportsR.
    Variables (lo hi sp : Z) (S : list (Z * Z)) (st : PState) (LB LA LBL : list block) (m m' : mem).
    Let L := LB ++ LA ++ LBL.
    Hypothesis HP : RHEAP st L m.
    Hypothesis SI : scr_ivs LA S.
    Hypothesis CE : ATOP <= lo.
    Hypothesis LOHI : lo <= hi.
    Hypothesis PR : rpres L sp (armX lo hi S) m m'.
    Let SF := scr_facts_of st LB LA LBL S m HP SI.    

    Lemma pr_img : forall a, AddrUS.img_lo <= a < AddrUS.img_hi -> AddrUS.seg2_lo <= a -> ~ ralloc_static a -> ~ (PAEF_BLOCK + 8 <= a < PAEF_BLOCK + 12) ->
      m' (wa a) = m (wa a) /\ (wview psegsUS m (wa a) <> None -> wview psegsUS m' (wa a) <> None).
     
  Proof.
      intros a Ha H35 NS NP. pose proof ATOP_lo as AL. apply PR; [Lia.lia| right; left; split; [Lia.lia| exact NS]|].
      intros [X|[X|X]]; [unfold SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF in *; Lia.lia| | exact (NP X)].
      destruct X as (iv & Hiv & R). destruct (sf_img _ _ _ SF iv Hiv) as (X1 & X2 & X3 & X4). Lia.lia.
    Qed.

    Lemma pr_blk : forall b a, In b L -> ~ In b (scr_tail LA) -> blk_addr b <= a < blk_addr b + blk_size b ->
      m' (wa a) = m (wa a) /\ (wview psegsUS m (wa a) <> None -> wview psegsUS m' (wa a) <> None).
     
  Proof.
      intros b a Hb NT Ha. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb) as (R1 & R2 & R3 & R4 & R5).
      apply PR; [Lia.lia| right; right; exists b; split; [exact Hb| exact Ha]|].
      intros [X|[X|X]]; [unfold SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF in *; Lia.lia| | unfold PAEF_BLOCK in X; Lia.lia].
      destruct X as (iv & Hiv & R). destruct (sf_blk _ _ _ SF iv b Hiv Hb NT). all: Lia.lia.
    Qed.

    Lemma pr_hdr : forall b a, In b LA -> blk_addr b <= a < blk_addr b + 16 -> 16 <= blk_size b ->
      m' (wa a) = m (wa a) /\ (wview psegsUS m (wa a) <> None -> wview psegsUS m' (wa a) <> None).
     
  Proof.
      intros b a Hb Ha SZ. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
      assert (HbL : In b L) by (unfold L; apply in_or_app; right; apply in_or_app; left; exact Hb).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (R1 & R2 & R3 & R4 & R5).
      apply PR; [Lia.lia| right; right; exists b; split; [exact HbL| Lia.lia]|].
      intros [X|[X|X]]; [unfold SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF in *; Lia.lia| | unfold PAEF_BLOCK in X; Lia.lia].
      destruct X as (iv & Hiv & R). destruct (sf_hdr _ _ _ SF iv b Hiv Hb); Lia.lia.
    Qed.

    Lemma rw_cells_agree' : forall A cs,
      rw_cells psegsUS m A cs ->
      (forall a, A <= a < A + Z.of_nat (cells_size cs) -> m' (wa a) = m (wa a) /\ (wview psegsUS m (wa a) <> None -> wview psegsUS m' (wa a) <> None)) ->
      rw_cells psegsUS m' A cs.
    Proof.
      intros A cs [[Hwf HB] HW] AG. split; [split; [exact Hwf|]|].
      - destruct HB as (B0 & B1 & BB). split; [exact B0|]. split; [exact B1|]. intros i Hi. rewrite <- (BB i Hi). unfold mrd.
        rewrite cells_bytes_length in Hi by assumption. destruct (AG (A + Z.of_nat i) ltac:(Lia.lia)) as [E _]. rewrite E. reflexivity.
      - destruct HW as (W0 & W1 & WW). split; [exact W0|]. split; [exact W1|]. intros i Hi. destruct (AG (A + i) ltac:(Lia.lia)) as [_ W]. apply W, WW, Hi.
    Qed.

    Lemma bytes_at_agree' : forall A bs,
      bytes_at psegsUS m A bs -> (forall a, A <= a < A + Z.of_nat (length bs) -> m' (wa a) = m (wa a)) -> bytes_at psegsUS m' A bs.
    Proof.
      intros A bs (H0 & H1 & HB) AG. split; [exact H0|]. split; [exact H1|]. intros i Hi. rewrite <- (HB i Hi). unfold mrd.
      rewrite (AG (A + Z.of_nat i) ltac:(Lia.lia)). reflexivity.
    Qed.

    Lemma arena_chain_R : forall head ar LA', arena_chain psegsUS m head ar LA' -> (forall b, In b LA' -> In b LA) -> arena_chain psegsUS m' head ar LA'.
     
  Proof.
      intros head ar. revert head. induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA'] CH SUB; cbn in CH |- *; try exact CH.
      destruct CH as (E1 & E2 & E3 & A0 & TR & next & CELLS & CH'). repeat (split; [assumption|]).
      exists next. split.
      - eapply rw_cells_agree'; [exact CELLS|]. cbn [cells_size csize Nat.add]. intros a Ha.
        apply (pr_hdr (b', A, sz)); [apply SUB; left; reflexivity| cbn; Lia.lia| cbn; Lia.lia].
      - apply IH; [exact CH'|]. intros b0 Hb0. apply SUB. right. exact Hb0.
    Qed.

    Lemma librep_R : forall d ps, librep m d ps LA LBL -> arena_blocks_of d LA -> librep m' d ps LA LBL.
     
  Proof.
      intros d ps LR ABO. pose proof ATOP_lo as AL. apply (LR_FRAME_S m m' d ps LA LBL LR); [| exact ABO]. intros a Ha.
      destruct Ha as [Ha|[Ha|Ha]].
      - destruct Ha as (b & Hb & Hr). apply (pr_blk b); [unfold L; apply in_or_app; right; apply in_or_app; right; exact Hb| exact (lbl_not_tail st LB LA LBL m b HP Hb)| exact Hr].
      - destruct Ha as (b & Hb & Hr). apply (pr_blk b); [unfold L; apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact Hb| exact (lib_arena_not_tail st LB LA LBL m b HP Hb)| exact Hr].
      - unfold PDSL_STATICS in Ha. apply pr_img; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, PAEF_BLOCK; Lia.lia.
    Qed.

    Lemma statics_ptrs_R : forall cs, rw_cells psegsUS m (PDSL_STATICS + 8) cs -> Z.of_nat (cells_size cs) <= 80 -> rw_cells psegsUS m' (PDSL_STATICS + 8) cs.
     
  Proof.
      intros cs RW SZ. eapply rw_cells_agree'; [exact RW|]. intros a Ha. unfold PDSL_STATICS in Ha.
      apply pr_img; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, PAEF_BLOCK; Lia.lia.
    Qed.

    Lemma stdout_ptr_cells_R : stdout_ptr_cells m -> stdout_ptr_cells m'.
     
  Proof.
      intros [U1 U2]. split.
      - eapply rw_cells_agree'; [exact U1|]. cbn [cells_size csize Nat.add]. intros a Ha. unfold PGOT_STDOUT in Ha.
        apply pr_img; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, PAEF_BLOCK; Lia.lia.
      - eapply rw_cells_agree'; [exact U2|]. cbn [cells_size csize Nat.add]. intros a Ha. unfold PSTDOUT_CONST in Ha.
        apply pr_img; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, PAEF_BLOCK; Lia.lia.
    Qed.

    Lemma prelro_cells0_R : prelro_cells0 m -> prelro_cells0 m'.
     
  Proof.
      intros UR a Ha. unfold PRELRO_LO, PRELRO_HI in *.
      destruct (pr_img a ltac:(Lia.lia) ltac:(Lia.lia) ltac:(unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; Lia.lia) ltac:(unfold PAEF_BLOCK; Lia.lia)) as [E _].
      unfold wa in E. unfold wz in UR |- *. rewrite E. apply UR. exact Ha.
    Qed.

     
    Lemma sys_cells_R : forall (z : SysState.sysS), TrampSysStmtSU.sys_cells m z -> TrampSysStmtSU.sys_cells m' z.
    Proof.
       
      

      intros z SC. unfold TrampSysStmtSU.sys_cells, TrampSysStmt.sys_cells in *.
      destruct SC as (S1 & S2 & S3 & S4 & (junk & S5) & WF).
      pose proof WF as (_ & _ & LF & _ & _ & LL & LP & LC & _).
      assert (C4L : forall l, cells_size (map (fun v => C4 (Z_to_bv 64 v)) l) = (4 * length l)%nat).
      { induction l as [|x l IH]; cbn; [reflexivity| rewrite IH; Lia.lia]. }
      assert (CDL : forall l, cells_size (concat (map TrampSysStmt.desc_cells l)) = (24 * length l)%nat).
      { induction l as [|x l IH]; cbn; [reflexivity|]. rewrite IH. Lia.lia. }
      unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.FBYTES, TrampSysStmt.SINK in *.
      split; [| split; [| split; [| split; [| split]]]].
      - eapply rw_cells_agree'; [exact S1|]. intros a Ha. cbn [cells_size csize Nat.add] in Ha.
        apply pr_img; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, PAEF_BLOCK; cbn in Ha |- *; Lia.lia.
      - eapply rw_cells_agree'; [exact S2|]. intros a Ha.
        rewrite !cells_size_app, !C4L, CDL, LF, LL, LP, LC in Ha. unfold SysState.NFD in Ha.
        apply pr_img; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, PAEF_BLOCK; cbn in Ha |- *; Lia.lia.
      - eapply rw_cells_agree'; [exact S3|]. intros a Ha.
        replace (Z.of_nat (cells_size [CB 1536 (map (Z_to_bv 8) (concat (SysState.s_tab z)))])) with 1536 in Ha by reflexivity.
        apply pr_img; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, PAEF_BLOCK; cbn in Ha |- *; Lia.lia.
      - eapply rw_cells_agree'; [exact S4|]. intros a Ha.
        replace (Z.of_nat (cells_size [CB 1048576 (map (Z_to_bv 8) (SysState.s_bytes z))])) with 1048576 in Ha by (vm_compute; reflexivity).
        apply pr_img; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, PAEF_BLOCK; cbn in Ha |- *; Lia.lia.
      - exists junk. eapply rw_cells_agree'; [exact S5|]. intros a Ha.
        replace (Z.of_nat (cells_size [CB 4096 junk])) with 4096 in Ha by reflexivity.
        apply pr_img; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, PAEF_BLOCK; cbn in Ha |- *; Lia.lia.
      - exact WF.
    Qed.
    Lemma sbufs_cellsSU_R : sbufs_cellsSU m -> sbufs_cellsSU m'.
    Proof.
       
      intros ((io & B1) & (fb & B2) & (sa & B3) & (sw & B4)). unfold sbufs_cellsSU. unfold SU_SC_IO, SU_SC_FILE, SU_SC_ASTR, SU_SER_WIN in *.
       
      split; [| split; [| split]].
      - exists io. eapply rw_cells_agree'; [exact B1|]. intros a Ha.
        replace (Z.of_nat (cells_size [CB 32769 io])) with 32769 in Ha by (vm_compute; reflexivity).
        apply pr_img; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, PAEF_BLOCK; Lia.lia.
      - exists fb. eapply rw_cells_agree'; [exact B2|]. intros a Ha.
        replace (Z.of_nat (cells_size [CB 65536 fb])) with 65536 in Ha by (vm_compute; reflexivity).
        apply pr_img; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, PAEF_BLOCK; Lia.lia.
      - exists sa. eapply rw_cells_agree'; [exact B3|]. intros a Ha.
        replace (Z.of_nat (cells_size [CB 40001 sa])) with 40001 in Ha by (vm_compute; reflexivity).
        apply pr_img; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, PAEF_BLOCK; Lia.lia.
      - exists sw. eapply rw_cells_agree'; [exact B4|]. intros a Ha.
        replace (Z.of_nat (cells_size [CB 32768 sw])) with 32768 in Ha by (vm_compute; reflexivity).
        apply pr_img; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, PAEF_BLOCK; Lia.lia.
    Qed.

    Lemma bytes_at_blk_R : forall b A bs, In b L -> ~ In b (scr_tail LA) -> blk_addr b <= A -> A + Z.of_nat (length bs) <= blk_addr b + blk_size b ->
      bytes_at psegsUS m A bs -> bytes_at psegsUS m' A bs.
     
  Proof.
      intros b A bs Hb NT LOb HIb BA. eapply bytes_at_agree'; [exact BA|]. intros a Ha. apply (pr_blk b); [exact Hb| exact NT| Lia.lia].
    Qed.

    Lemma rw_cells_blk_R : forall b A cs, In b L -> ~ In b (scr_tail LA) -> blk_addr b <= A -> A + Z.of_nat (cells_size cs) <= blk_addr b + blk_size b ->
      rw_cells psegsUS m A cs -> rw_cells psegsUS m' A cs.
     
  Proof.
      intros b A cs Hb NT LOb HIb RW. eapply rw_cells_agree'; [exact RW|]. intros a Ha. apply (pr_blk b); [exact Hb| exact NT| Lia.lia].
    Qed.

    Lemma stdout_file_R : forall so, stdout_file m so -> stdout_file m' so.
     
  Proof.
      intros so (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6).
      exists flags, mode, tail, bufbytes. split; [| split; [exact F2| split; [| auto]]].
      - eapply rw_cells_agree'; [exact F1|]. intros a Ha. pose proof (rw_cells_bound _ _ _ _ F1) as B. unfold file_cells in Ha, B. cbn in Ha, B.
        apply pr_img; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, PAEF_BLOCK; Lia.lia.
      - eapply rw_cells_agree'; [exact F3|]. intros a Ha. cbn in Ha.
        apply pr_img; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, PAEF_BLOCK; Lia.lia.
    Qed.

    Lemma astr_okSU_R : astr_okSU m -> astr_okSU m'.
     
    Proof.
      intros (saK & CK & AOKK). exists saK. split; [| exact AOKK]. unfold SU_SC_ASTR in *.
      eapply rw_cells_agree'; [exact CK|]. intros a Ha.
      replace (Z.of_nat (cells_size [Cells.CB 40001 saK])) with 40001 in Ha by (vm_compute; reflexivity).
      apply pr_img; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.ralloc_static, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RLIBC, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RCTX, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RERRNO, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RSSP_GUARD, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RGOT_SSP, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.DUSImg.PAEF_BLOCK; Lia.lia.
    Qed.
  End TransportsR.

   
  Lemma minvc_close_lib : forall F (d d' : DS) st st' m m' S (c c' : vmc) LA LBL,
     
    VAT psegsUS m (ac_sp F + SU_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegsUS m (mv_arena c) (d_arena d) LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m -> librep m d (pws c) LA LBL ->
    bytes_at psegsUS m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegsUS m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    stdout_ptr_cells m -> prelro_cells0 m -> stdout_file m (ps_so st) ->
    TrampSysStmtSU.sys_cells m (DslZlibS.zt_sys (d_t d)) -> sbufs_cellsSU m ->
    ((forall i g, (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d) g) /\ astr_okSU m) ->    
    suactx_ok F ->
     
    rpres (ac_lb F ++ LA ++ LBL) (ac_sp F - SU_DS_FRAME) (armX (ac_lo F) (ac_sp F) S) m m' -> scr_ivs LA S ->
    mem_inv psegsUS m' -> stk psegsUS m' (ac_lo F) (ac_sp F) -> ps_so st' = ps_so st ->
    RHEAP st' (ac_lb F ++ LA ++ LBL) m' -> Malloc.c_brk (Malloc.s_ctx (ps_m st')) <> Malloc.BrkUntried ->
    aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' d' ->
    rw_cells psegsUS m' RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d)))] -> rauxv_ok m' (ac_ab F) ->
    scratch_ok m' d' LA ->
    VAT psegsUS m' (ac_sp F + SU_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_steps d' = d_steps d ->    
    MemInvSUc librep hp F d' st' m' c'.
   
  Proof.
    intros F d d' st st' m m' S c c' LA LBL V REL WF CH HP LR PAY CFG IB1 IB2 IB3 UP UR SO SYS SB G23
           AOK PR SI MI' ST' HSO HP' CB' AEF' ERR' AUX' SCR' V' REL' WF' EAR EHV EA EH ET EB EP EC EST.
    destruct G23 as [G23 ASTRK].
     
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold SU_TR_FRAME, ARM_STACK_SU, SU_DS_FRAME in *.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    pose proof (lb_not_tail st (ac_lb F) LA LBL m (ac_buf F) HP INB) as BNT.
    assert (INBL : In (ac_buf F) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact INB).
    exists LA, LBL.
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|].
    split. { rewrite EAR, EA. eapply (arena_chain_R (ac_lo F) (ac_sp F) (ac_sp F - SU_DS_FRAME) S st (ac_lb F) LA LBL m m' HP SI CE ltac:(Lia.lia) PR); [exact CH| intros b Hb; exact Hb]. }
    split; [exact SCR'|].
    split; [exact HP'|].
    split; [exact CB'|].
    split. { unfold pws. rewrite EHV. apply (LR_VM m' d d' (pws c) LA LBL); [| exact EH| exact ET| exact EB| exact EA].
             eapply (librep_R (ac_lo F) (ac_sp F) (ac_sp F - SU_DS_FRAME) S st (ac_lb F) LA LBL m m' HP SI CE ltac:(Lia.lia) PR); [exact LR| eapply arena_chain_blocks_of; exact CH]. }
    split; [exact AEF'|].
    split; [rewrite HSO; eapply (stdout_file_R (ac_lo F) (ac_sp F) (ac_sp F - SU_DS_FRAME) S st (ac_lb F) LA LBL m m' HP SI CE ltac:(Lia.lia) PR); exact SO|].
    split. { rewrite EP. eapply (bytes_at_blk_R (ac_lo F) (ac_sp F) (ac_sp F - SU_DS_FRAME) S st (ac_lb F) LA LBL m m' HP SI CE ltac:(Lia.lia) PR (ac_buf F));
               [exact INBL| exact BNT| unfold zlength in *; Lia.lia| unfold zlength in *; rewrite to_bytes_length; Lia.lia| exact PAY]. }
    split. { rewrite EC. eapply (bytes_at_blk_R (ac_lo F) (ac_sp F) (ac_sp F - SU_DS_FRAME) S st (ac_lb F) LA LBL m m' HP SI CE ltac:(Lia.lia) PR (ac_buf F));
               [exact INBL| exact BNT| exact IB1| unfold zlength in *; rewrite to_bytes_length; Lia.lia| exact CFG]. }
    rewrite EP, EC.
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split; [rewrite ET; exact ERR'|].
    split; [eapply (stdout_ptr_cells_R (ac_lo F) (ac_sp F) (ac_sp F - SU_DS_FRAME) S st (ac_lb F) LA LBL m m' HP SI CE ltac:(Lia.lia) PR); exact UP|].
    split; [eapply (prelro_cells0_R (ac_lo F) (ac_sp F) (ac_sp F - SU_DS_FRAME) S st (ac_lb F) LA LBL m m' HP SI CE ltac:(Lia.lia) PR); exact UR|].
    split; [rewrite ET; eapply (sys_cells_R (ac_lo F) (ac_sp F) (ac_sp F - SU_DS_FRAME) S st (ac_lb F) LA LBL m m' HP SI CE ltac:(Lia.lia) PR); exact SYS|].
    split; [eapply (sbufs_cellsSU_R (ac_lo F) (ac_sp F) (ac_sp F - SU_DS_FRAME) S st (ac_lb F) LA LBL m m' HP SI CE ltac:(Lia.lia) PR); exact SB|].
    split; [exact MI'|]. split; [exact ST'|]. split; [exact AUX'|].
    split. { rewrite EH, EST. exact G23. }    
    eapply (astr_okSU_R (ac_lo F) (ac_sp F) (ac_sp F - SU_DS_FRAME) S st (ac_lb F) LA LBL m m' HP SI CE ltac:(Lia.lia) PR); exact ASTRK.    
  Qed.

   
  Lemma presSU_armR : forall F st LA LBL m m' S,
    RHEAP st (ac_lb F ++ LA ++ LBL) m -> suactx_ok F -> rpres (ac_lb F ++ LA ++ LBL) (ac_sp F - SU_DS_FRAME) (armX (ac_lo F) (ac_sp F) S) m m' ->
    scr_ivs LA S -> (forall iv, In iv S -> True) ->
    presSU F (winArmSU F) m m'.
   
  Proof.
    intros F st LA LBL m m' S HP AOK PR SI _ a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). unfold SU_TR_FRAME, ARM_STACK_SU in *.
     
    pose proof (scr_facts_of st (ac_lb F) LA LBL S m HP SI) as SF.
    unfold pclientSU, winArmSU, winVSU, winDSU, plib_wSU, GLOBALS_TOP, PRELRO_LO, PLIB_W_LO, PLIB_W_HI in HC.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - apply PR; [exact Ha| left; Lia.lia|]. intros [X|[X|X]]; [unfold SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF in *; Lia.lia| | unfold PAEF_BLOCK in X; Lia.lia].
      destruct X as (iv & Hiv & R). destruct (sf_img _ _ _ SF iv Hiv) as (X1 & X2 & X3 & X4). Lia.lia.
    - destruct HC as (b & Hb & Hr). assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & _ & _ & Q4 & Q5).
      apply PR; [exact Ha| right; right; exists b; split; [exact HbL| exact Hr]|].
      intros [X|[X|X]]; [unfold SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF in *; Lia.lia| | unfold PAEF_BLOCK in X; Lia.lia].
      destruct X as (iv & Hiv & R). destruct (sf_blk _ _ _ SF iv b Hiv HbL (lb_not_tail st (ac_lb F) LA LBL m b HP Hb)); Lia.lia.
    - apply PR; [exact Ha| right; left; split; [Lia.lia| intros R; apply NU; right; left; exact R]|].
      intros [X|[X|X]]; [unfold SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF in *; Lia.lia| | apply NU; left; unfold PAEF_BLOCK in X; Lia.lia].
      destruct X as (iv & Hiv & R). destruct (sf_img _ _ _ SF iv Hiv) as (X1 & X2 & X3 & X4). Lia.lia.
  Qed.
End AMinvR.
