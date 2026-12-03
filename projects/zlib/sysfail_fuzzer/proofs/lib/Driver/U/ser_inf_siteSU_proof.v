(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import DslBytes.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslRun DslLemmas.
Import -(notations) DslState DslRun.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface GzHeader InflateState DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateCarrier.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZApiMisc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS DslZlibDS ZSerDI GzBoundS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DslSpec Require ZSerPub.    
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres PA_fr_lib ZRepU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZiStmtDU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZiStmt2DUE.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require TrampSysStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep VmCells DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require LibRepP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ser_kindsSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ser_inf_raw_SU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_serkdTSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_serkinfTSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).
#[local] Notation RBR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof (only parsing).
#[local] Notation SERWU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_serkdTSU.SERWU (only parsing).

 
Local Lemma rw_cells_agreeSU : forall (m m' : mem) A cs,
  rw_cells psegsUS m A cs ->
  (forall a, A <= a < A + Z.of_nat (cells_size cs) -> m' (wa a) = m (wa a) /\ (wview psegsUS m (wa a) <> None -> wview psegsUS m' (wa a) <> None)) ->
  rw_cells psegsUS m' A cs.
Proof.
  intros m m' A cs [[Hwf HB] HW] AG. split; [split; [exact Hwf|]|].
  - destruct HB as (B0 & B1 & BB). split; [exact B0|]. split; [exact B1|]. intros i Hi. rewrite <- (BB i Hi). unfold mrd.
    rewrite cells_bytes_length in Hi by assumption. destruct (AG (A + Z.of_nat i) ltac:(Lia.lia)) as [E _]. rewrite E. reflexivity.
  - destruct HW as (W0 & W1 & WW). split; [exact W0|]. split; [exact W1|]. intros i Hi. destruct (AG (A + i) ltac:(Lia.lia)) as [_ W]. apply W, WW, Hi.
Qed.

Local Lemma bytes_at_agreeSU : forall (m m' : mem) A bs,
  bytes_at psegsUS m A bs -> (forall a, A <= a < A + Z.of_nat (length bs) -> m' (wa a) = m (wa a)) -> bytes_at psegsUS m' A bs.
Proof.
  intros m m' A bs (H0 & H1 & HB) AG. split; [exact H0|]. split; [exact H1|]. intros i Hi. rewrite <- (HB i Hi). unfold mrd.
  rewrite (AG (A + Z.of_nat i) ltac:(Lia.lia)). reflexivity.
Qed.

 
Local Ltac csz H v := match type of H with context [Z.of_nat (cells_size ?cs)] => change (Z.of_nat (cells_size cs)) with v in H end.

Section CloseSerSU.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Hypothesis LR_FRAME_S : LR_FRAME_S_lawSU librep.

  Section TransportsSerSU.
    Variables (lo sp : Z) (st : PState) (LB LA LBL : list block) (m m' : mem).
    Let L := LB ++ LA ++ LBL.
    Hypothesis HP : RHEAP st L m.
    Hypothesis CE : ATOP <= lo.
    Hypothesis LOSP : lo <= sp.
    Hypothesis PR : rpres L sp (kinf_XSU sp lo (sp + SU_S_OFF)) m m'.

     
    Local Lemma pr_img_serSU : forall a, AddrUS.img_lo <= a < AddrUS.img_hi -> AddrUS.seg2_lo <= a -> ~ ralloc_static a ->
      ~ (SERWU <= a < SERWU + 32768) ->
      m' (wa a) = m (wa a) /\ (wview psegsUS m (wa a) <> None -> wview psegsUS m' (wa a) <> None).
    Proof using HP CE LOSP PR.
      intros a Ha H35 NS NW. pose proof ATOP_lo as AL. apply PR; [Lia.lia| right; left; split; [Lia.lia| exact NS]|].
      unfold kinf_XSU. intros [X|[X|X]]; [Lia.lia| unfold SU_S_OFF in X; Lia.lia| exact (NW X)].
    Qed.

     
    Local Lemma pr_blk_serSU : forall b a, In b L -> blk_addr b <= a < blk_addr b + blk_size b ->
      m' (wa a) = m (wa a) /\ (wview psegsUS m (wa a) <> None -> wview psegsUS m' (wa a) <> None).
    Proof using HP CE LOSP PR.
      intros b a Hb Ha. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
      pose proof (RBR _ _ _ _ HP Hb) as (R1 & R2 & R3 & R4 & R5).
      apply PR; [Lia.lia| right; right; exists b; split; [exact Hb| exact Ha]|].
      unfold kinf_XSU. intros [X|[X|X]]; [Lia.lia| unfold SU_S_OFF in X; Lia.lia| unfold SERWU in X; Lia.lia].
    Qed.

     
    Local Lemma pr_stk_serSU : forall a, sp <= a < 2^64 -> ~ (sp + SU_S_OFF <= a < sp + SU_S_OFF + 20) ->
      m' (wa a) = m (wa a) /\ (wview psegsUS m (wa a) <> None -> wview psegsUS m' (wa a) <> None).
    Proof using HP CE LOSP PR.
      intros a Ha NS. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH. apply PR; [Lia.lia| left; Lia.lia|].
      unfold kinf_XSU. intros [X|[X|X]]; [Lia.lia| exact (NS X)| unfold SERWU in X; Lia.lia].
    Qed.

    Local Lemma arena_chain_serSU : forall head ar LA', arena_chain psegsUS m head ar LA' -> (forall b, In b LA' -> In b LA) ->
      arena_chain psegsUS m' head ar LA'.
    Proof using HP CE LOSP PR.
      intros head ar. revert head. induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA'] CH SUB; cbn in CH |- *; try exact CH.
      destruct CH as (E1 & E2 & E3 & A0 & TR & next & CELLS & CH'). repeat (split; [assumption|]).
      exists next. split.
      - eapply rw_cells_agreeSU; [exact CELLS|]. cbn [cells_size csize Nat.add]. intros a Ha.
        apply (pr_blk_serSU (b', A, sz)); [unfold L; apply in_or_app; right; apply in_or_app; left; apply SUB; left; reflexivity| cbn; Lia.lia].
      - apply IH; [exact CH'|]. intros b0 Hb0. apply SUB. right. exact Hb0.
    Qed.

    Local Lemma librep_serSU : forall d ps, librep m d ps LA LBL -> arena_blocks_of d LA -> librep m' d ps LA LBL.
    Proof using HP CE LOSP PR LR_FRAME_S.
      intros d ps LR ABO. pose proof ATOP_lo as AL. apply (LR_FRAME_S m m' d ps LA LBL LR); [| exact ABO]. intros a Ha.
      destruct Ha as [Ha|[Ha|Ha]].
      - destruct Ha as (b & Hb & Hr). apply (pr_blk_serSU b); [unfold L; apply in_or_app; right; apply in_or_app; right; exact Hb| exact Hr].
      - destruct Ha as (b & Hb & Hr). apply (pr_blk_serSU b); [unfold L; apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact Hb| exact Hr].
      - unfold PDSL_STATICS in Ha. apply pr_img_serSU; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, SERWU; Lia.lia.
    Qed.

    Local Lemma scratch_ok_serSU : forall d, scratch_ok m d LA -> scratch_ok m' d LA.
    Proof using HP CE LOSP PR.
      intros d (F1 & F2 & F3 & F4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & C0 & C1 & C2 & C3).
      assert (INL : forall b, In b [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] -> In b L)
        by (intros b Hb; unfold L; apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; exact Hb).
      split; [exact F1|]. split; [exact F2|]. split; [exact F3|]. split; [exact F4|].
      exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact ELA|].
      split. { eapply rw_cells_agreeSU; [exact C0|]. cbn [cells_size csize Nat.add]. intros a Ha. unfold PDSL_STATICS in Ha.
               apply pr_img_serSU; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, SERWU; Lia.lia. }
      split. { eapply rw_cells_agreeSU; [exact C1|]. intros a Ha. csz Ha 8192.
               apply (pr_blk_serSU (p1, A1, 8208)); [apply INL; right; right; right; left; reflexivity| cbn; Lia.lia]. }
      split. { eapply rw_cells_agreeSU; [exact C2|]. intros a Ha. csz Ha 16384.
               apply (pr_blk_serSU (p2, A2, 16400)); [apply INL; right; right; left; reflexivity| cbn; Lia.lia]. }
      eapply rw_cells_agreeSU; [exact C3|]. intros a Ha. csz Ha 32768.
      apply (pr_blk_serSU (p3, A3, 32784)); [apply INL; right; left; reflexivity| cbn; Lia.lia].
    Qed.

    Local Lemma aef_cells_serSU : forall d : DS, aef_cells psegsUS PAEF_BLOCK PAEF_EXT m d -> aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' d.
    Proof using HP CE LOSP PR.
      intros d (E1 & E2 & E3 & (rest & ER & E4)).
      assert (IMG : forall a, PAEF_EXT <= a < PAEF_BLOCK + 24 -> m' (wa a) = m (wa a) /\ (wview psegsUS m (wa a) <> None -> wview psegsUS m' (wa a) <> None))
        by (intros a Ha; unfold PAEF_EXT, PAEF_BLOCK in Ha; apply pr_img_serSU; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, SERWU; Lia.lia).
      split; [eapply rw_cells_agreeSU; [exact E1|]; cbn [cells_size csize Nat.add]; intros a Ha; apply IMG; unfold PAEF_EXT, PAEF_BLOCK in *; Lia.lia|].
      split; [eapply rw_cells_agreeSU; [exact E2|]; cbn [cells_size csize Nat.add]; intros a Ha; apply IMG; unfold PAEF_EXT, PAEF_BLOCK in *; Lia.lia|].
      split; [eapply rw_cells_agreeSU; [exact E3|]; cbn [cells_size csize Nat.add]; intros a Ha; apply IMG; unfold PAEF_EXT, PAEF_BLOCK in *; Lia.lia|].
      exists rest. split; [exact ER|].
      eapply rw_cells_agreeSU; [exact E4|]. intros a Ha. csz Ha 4096. apply IMG. unfold PAEF_EXT, PAEF_BLOCK in *. Lia.lia.
    Qed.

    Local Lemma vat_serSU : forall c, VAT psegsUS m (sp + SU_V_OFF) c -> sp + SU_V_OFF + 648 <= 2^64 -> VAT psegsUS m' (sp + SU_V_OFF) c.
    Proof using HP CE LOSP PR.
      intros c V SPB. unfold SU_V_OFF in SPB. unfold VAT in *. eapply rw_cells_agreeSU; [exact V|]. rewrite vcells_size. intros a Ha.
      unfold SU_V_OFF, VSIZE in Ha. apply pr_stk_serSU; unfold SU_S_OFF; Lia.lia.
    Qed.

    Local Lemma stdout_ptr_cells_serSU : stdout_ptr_cells m -> stdout_ptr_cells m'.
    Proof using HP CE LOSP PR.
      intros [U1 U2]. split.
      - eapply rw_cells_agreeSU; [exact U1|]. cbn [cells_size csize Nat.add]. intros a Ha. unfold PGOT_STDOUT in Ha.
        apply pr_img_serSU; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, SERWU; Lia.lia.
      - eapply rw_cells_agreeSU; [exact U2|]. cbn [cells_size csize Nat.add]. intros a Ha. unfold PSTDOUT_CONST in Ha.
        apply pr_img_serSU; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, SERWU; Lia.lia.
    Qed.

    Local Lemma prelro_cells0_serSU : prelro_cells0 m -> prelro_cells0 m'.
    Proof using HP CE LOSP PR.
      intros UR a Ha. unfold PRELRO_LO, PRELRO_HI in *.
      destruct (pr_img_serSU a ltac:(Lia.lia) ltac:(Lia.lia) ltac:(unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; Lia.lia)
                  ltac:(unfold SERWU; Lia.lia)) as [E _].
      unfold wa in E. unfold wz in UR |- *. rewrite E. apply UR. exact Ha.
    Qed.

     
    Local Lemma sys_cells_serSU : forall (z : SysState.sysS), TrampSysStmtSU.sys_cells m z -> TrampSysStmtSU.sys_cells m' z.
    Proof using HP CE LOSP PR.
      intros z SC. unfold TrampSysStmtSU.sys_cells, TrampSysStmt.sys_cells in *.
      destruct SC as (S1 & S2 & S3 & S4 & (junk & S5) & WF).
      pose proof WF as (_ & _ & LF & _ & _ & LL & LP & LC & _).
      assert (C4L : forall l, cells_size (map (fun v => C4 (Z_to_bv 64 v)) l) = (4 * length l)%nat).
      { induction l as [|x l IH]; cbn; [reflexivity| rewrite IH; Lia.lia]. }
      assert (CDL : forall l, cells_size (concat (map TrampSysStmt.desc_cells l)) = (24 * length l)%nat).
      { induction l as [|x l IH]; cbn; [reflexivity|]. rewrite IH. Lia.lia. }
      unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.FBYTES, TrampSysStmt.SINK in *.
      split; [| split; [| split; [| split; [| split]]]].
      - eapply rw_cells_agreeSU; [exact S1|]. intros a Ha. cbn [cells_size csize Nat.add] in Ha.
        apply pr_img_serSU; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, SERWU; cbn in Ha |- *; Lia.lia.
      - eapply rw_cells_agreeSU; [exact S2|]. intros a Ha.
        rewrite !cells_size_app, !C4L, CDL, LF, LL, LP, LC in Ha. unfold SysState.NFD in Ha.
        apply pr_img_serSU; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, SERWU; cbn in Ha |- *; Lia.lia.
      - eapply rw_cells_agreeSU; [exact S3|]. intros a Ha.
        replace (Z.of_nat (cells_size [CB 1536 (map (Z_to_bv 8) (concat (SysState.s_tab z)))])) with 1536 in Ha by reflexivity.
        apply pr_img_serSU; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, SERWU; cbn in Ha |- *; Lia.lia.
      - eapply rw_cells_agreeSU; [exact S4|]. intros a Ha.
        replace (Z.of_nat (cells_size [CB 1048576 (map (Z_to_bv 8) (SysState.s_bytes z))])) with 1048576 in Ha by (vm_compute; reflexivity).
        apply pr_img_serSU; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, SERWU; cbn in Ha |- *; Lia.lia.
      - exists junk. eapply rw_cells_agreeSU; [exact S5|]. intros a Ha.
        replace (Z.of_nat (cells_size [CB 4096 junk])) with 4096 in Ha by reflexivity.
        apply pr_img_serSU; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, SERWU; cbn in Ha |- *; Lia.lia.
      - exact WF.
    Qed.

     
    Local Lemma sbufs_cellsSU_serSU : sbufs_cellsSU m -> (exists sw, rw_cells psegsUS m' SU_SER_WIN [CB 32768 sw]) -> sbufs_cellsSU m'.
    Proof using HP CE LOSP PR.
      intros ((io & B1) & (fb & B2) & (sa & B3) & _) SW'. unfold sbufs_cellsSU. unfold SU_SC_IO, SU_SC_FILE, SU_SC_ASTR in *.
      split; [| split; [| split; [| exact SW']]].
      - exists io. eapply rw_cells_agreeSU; [exact B1|]. intros a Ha.
        replace (Z.of_nat (cells_size [CB 32769 io])) with 32769 in Ha by (vm_compute; reflexivity).
        apply pr_img_serSU; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, SERWU; Lia.lia.
      - exists fb. eapply rw_cells_agreeSU; [exact B2|]. intros a Ha.
        replace (Z.of_nat (cells_size [CB 65536 fb])) with 65536 in Ha by (vm_compute; reflexivity).
        apply pr_img_serSU; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, SERWU; Lia.lia.
      - exists sa. eapply rw_cells_agreeSU; [exact B3|]. intros a Ha.
        replace (Z.of_nat (cells_size [CB 40001 sa])) with 40001 in Ha by (vm_compute; reflexivity).
        apply pr_img_serSU; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, SERWU; Lia.lia.
    Qed.

    Local Lemma bytes_at_blk_serSU : forall b A bs, In b L -> blk_addr b <= A -> A + Z.of_nat (length bs) <= blk_addr b + blk_size b ->
      bytes_at psegsUS m A bs -> bytes_at psegsUS m' A bs.
    Proof using HP CE LOSP PR.
      intros b A bs Hb LOb HIb BA. eapply bytes_at_agreeSU; [exact BA|]. intros a Ha. apply (pr_blk_serSU b); [exact Hb| Lia.lia].
    Qed.

    Local Lemma stdout_file_serSU : forall so, stdout_file m so -> stdout_file m' so.
    Proof using HP CE LOSP PR.
      intros so (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6).
      exists flags, mode, tail, bufbytes. split; [| split; [exact F2| split; [| auto]]].
      - eapply rw_cells_agreeSU; [exact F1|]. intros a Ha. pose proof (rw_cells_bound _ _ _ _ F1) as B. unfold file_cells in Ha, B. cbn in Ha, B.
        apply pr_img_serSU; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, SERWU; Lia.lia.
      - eapply rw_cells_agreeSU; [exact F3|]. intros a Ha. cbn in Ha.
        apply pr_img_serSU; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, SERWU; Lia.lia.
    Qed.
  End TransportsSerSU.

   
  Local Lemma minvc_close_serSU : forall F (d : DS) st m m' (c : vmc) LA LBL,
    VAT psegsUS m (ac_sp F + SU_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegsUS m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried ->
    librep m d (pws c) LA LBL -> aef_cells psegsUS PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->
    bytes_at psegsUS m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegsUS m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    stdout_ptr_cells m -> prelro_cells0 m -> TrampSysStmtSU.sys_cells m (DslZlibS.zt_sys (d_t d)) -> sbufs_cellsSU m ->
    (forall i g, (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d) g) ->    
    suactx_ok F ->
     
    rpres (ac_lb F ++ LA ++ LBL) (ac_sp F) (kinf_XSU (ac_sp F) (ac_lo F) (ac_sp F + SU_S_OFF)) m m' ->
    mem_inv psegsUS m' -> stk psegsUS m' (ac_lo F) (ac_sp F) -> RHEAP st (ac_lb F ++ LA ++ LBL) m' ->
    rw_cells psegsUS m' RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d)))] -> rauxv_ok m' (ac_ab F) ->
    (exists sw, rw_cells psegsUS m' SU_SER_WIN [CB 32768 sw]) ->
    MemInvSUc librep hp F d st m c ->    
    MemInvSUc librep hp F d st m' c.
  Proof using LR_FRAME_S.
    intros F d st m m' c LA LBL V REL WF CH SCR HP BRK LR AEF SO PAY CFG IB1 IB2 IB3 UP UR SYS SB G23 AOK PR MI' ST' HP' ERR' AUX' SW' MCm.
    destruct MCm as (LAm & LBLm & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & G23m).
    lazymatch type of G23m with _ /\ _ => destruct G23m as [G23m ASTRm] | _ => idtac end.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold SU_TR_FRAME, ARM_STACK_SU, SU_DS_FRAME in ALO, AAB.
    pose proof (RBR _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    assert (INBL : In (ac_buf F) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact INB).
    assert (LOSP : ac_lo F <= ac_sp F) by Lia.lia.
    exists LA, LBL.
    split; [eapply (vat_serSU (ac_lo F) (ac_sp F) st (ac_lb F) LA LBL m m' HP CE LOSP PR); [exact V| unfold SU_V_OFF; Lia.lia]|].
    split; [exact REL|]. split; [exact WF|].
    split; [eapply (arena_chain_serSU (ac_lo F) (ac_sp F) st (ac_lb F) LA LBL m m' HP CE LOSP PR); [exact CH| intros b Hb; exact Hb]|].
    split; [eapply (scratch_ok_serSU (ac_lo F) (ac_sp F) st (ac_lb F) LA LBL m m' HP CE LOSP PR); exact SCR|].
    split; [exact HP'|]. split; [exact BRK|].
    split; [eapply (librep_serSU (ac_lo F) (ac_sp F) st (ac_lb F) LA LBL m m' HP CE LOSP PR); [exact LR| eapply arena_chain_blocks_of; exact CH]|].
    split; [eapply (aef_cells_serSU (ac_lo F) (ac_sp F) st (ac_lb F) LA LBL m m' HP CE LOSP PR); exact AEF|].
    split; [eapply (stdout_file_serSU (ac_lo F) (ac_sp F) st (ac_lb F) LA LBL m m' HP CE LOSP PR); exact SO|].
    split. { eapply (bytes_at_blk_serSU (ac_lo F) (ac_sp F) st (ac_lb F) LA LBL m m' HP CE LOSP PR (ac_buf F));
               [exact INBL| unfold zlength in *; Lia.lia| unfold zlength in *; rewrite to_bytes_length; Lia.lia| exact PAY]. }
    split. { eapply (bytes_at_blk_serSU (ac_lo F) (ac_sp F) st (ac_lb F) LA LBL m m' HP CE LOSP PR (ac_buf F));
               [exact INBL| exact IB1| unfold zlength in *; rewrite to_bytes_length; Lia.lia| exact CFG]. }
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split; [exact ERR'|].
    split; [eapply (stdout_ptr_cells_serSU (ac_lo F) (ac_sp F) st (ac_lb F) LA LBL m m' HP CE LOSP PR); exact UP|].
    split; [eapply (prelro_cells0_serSU (ac_lo F) (ac_sp F) st (ac_lb F) LA LBL m m' HP CE LOSP PR); exact UR|].
    split; [eapply (sys_cells_serSU (ac_lo F) (ac_sp F) st (ac_lb F) LA LBL m m' HP CE LOSP PR); exact SYS|].
    split; [eapply (sbufs_cellsSU_serSU (ac_lo F) (ac_sp F) st (ac_lb F) LA LBL m m' HP CE LOSP PR); [exact SB| exact SW']|].
    split; [exact MI'|]. split; [exact ST'|]. split; [exact AUX'|].
    lazymatch goal with
    | |- _ /\ _ =>
        split; [ exact G23
               | destruct ASTRm as (saK & CK & AOKK); exists saK; split; [| exact AOKK];
                 unfold SU_SC_ASTR in CK |- *; eapply rw_cells_agreeSU; [exact CK|]; intros a Ha;
                 replace (Z.of_nat (cells_size [CB 40001 saK])) with 40001 in Ha by (vm_compute; reflexivity);
                 apply (pr_img_serSU (ac_lo F) (ac_sp F) st (ac_lb F) LA LBL m m' HP CE LOSP PR);
                 unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, SERWU; Lia.lia ]
    | |- _ => exact G23
    end.
  Qed.

   
  Local Lemma presSU_ser_closeSU : forall F st LA LBL m m',
    RHEAP st (ac_lb F ++ LA ++ LBL) m -> suactx_ok F ->
    rpres (ac_lb F ++ LA ++ LBL) (ac_sp F) (kinf_XSU (ac_sp F) (ac_lo F) (ac_sp F + SU_S_OFF)) m m' ->
    presSU F (fun a => winVSU F a \/ (ac_sp F + SU_S_OFF <= a < ac_sp F + SU_S_OFF + 20) \/ winTRSU F a) m m'.
  Proof using Type.
    intros F st LA LBL m m' HP AOK PR a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). unfold SU_TR_FRAME, ARM_STACK_SU, SU_DS_FRAME in ALO, AAB.
    unfold pclientSU, winVSU, winTRSU, plib_wSU, GLOBALS_TOP, PRELRO_LO, PLIB_W_LO, PLIB_W_HI in HC. cbv beta in HC.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - assert (SPA : ac_sp F <= a) by (apply Z.nlt_ge; intros X; apply H2; right; right; exact X).
      apply PR; [exact Ha| left; exact SPA|].
      unfold kinf_XSU. intros [X|[X|X]]; [Lia.lia| apply H2; right; left; exact X| unfold SERWU in X; Lia.lia].
    - destruct HC as (b & Hb & Hr). assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
      pose proof (RBR _ _ _ _ HP HbL) as (Q1 & _ & _ & Q4 & Q5).
      apply PR; [exact Ha| right; right; exists b; split; [exact HbL| exact Hr]|].
      unfold kinf_XSU. intros [X|[X|X]]; [Lia.lia| unfold SU_S_OFF in X; Lia.lia| unfold SERWU in X; Lia.lia].
    - apply PR; [exact Ha| right; left; split; [Lia.lia| intros R; apply NU; right; left; exact R]|].
      unfold kinf_XSU. intros [X|[X|X]]; [Lia.lia| unfold SU_S_OFF in X; Lia.lia| apply NU; left; unfold SERWU in X; Lia.lia].
  Qed.
End CloseSerSU.

Section SerInfSU.
  Context {rc : runConstT}.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  #[local] Abbreviation LIB := (librepP srep_def srep_inf trep tfp).
   
  Hypothesis LR_FRAME_S : LR_FRAME_S_lawSU LIB.
   
  Hypothesis srep_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, fp_strm pv a \/ fp_blks L (inf_blks st) a -> m' (wa a) = m (wa a)) -> srep_inf m' L HA pv z st.
   
  Hypothesis SREP_INF_ZS : forall m L HA pv z st, srep_inf m L HA pv z st -> exists S, zsrep m pv S z.
   
  Hypothesis ZI : zi_libDU srep_inf.
  Hypothesis MARK : ZiStmt2DUE.inflateMark_stmtU_e srep_inf.

  Theorem ser_inf_siteSU_gen : ser_inf_stmtSU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZSerDI.zser_infS LIB
                                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.hpP.
  Proof using LR_FRAME_S srep_inf_frame SREP_INF_ZS ZI MARK.
    unfold ser_inf_stmtSU, ser_stmtSU.
    intros F d s c i o n stream ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m
           AOK MC DI S0 Hi NTH SF -> -> -> RA -> -> -> -> FRM.
    assert (OI : exists z ist, o = ZO_inf z ist /\ stream = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZSerDI.zser_infS (d_t d) n z ist)
      by (destruct o; cbn in SF; try discriminate SF; injection SF as <-; eauto).
    destruct OI as (z & ist & -> & ->).
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & BRK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX & G23).
    lazymatch type of G23 with _ /\ _ => destruct G23 as [G23 _] | _ => idtac end.    
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold SU_TR_FRAME, ARM_STACK_SU, SU_DS_FRAME in ALO, AAB.
    pose proof SB as (_ & _ & _ & (junk & SW0)).
    assert (SW : rw_cells psegsUS m SERWU [CB (Z.to_nat 32768) junk]) by exact SW0.
    assert (RAE : bv_unsigned ra mod 2 = 0) by (destruct RA as [-> | ->]; reflexivity).
     
    set (e := nthN i (d_h d) h_empty) in *.
    assert (INE : In e (d_h d)) by (unfold e; rewrite nthN_nth; apply nth_In; rewrite (vw_h_len _ WF); lia).
    assert (NR : 0 <= n < 2^64)
      by (pose proof (proj1 (Forall_forall _ _) (vw_h _ WF) e INE) as (_ & X); rewrite NTH in X; exact X).
    pose proof LR as (HA & LRX).
    pose proof LRX as ((_ & _) & (TR & SLR) & _ & _ & _ & _ & _ & _ & _ & ZTI & _).
    destruct ZTI as (_ & _ & _ & _ & _ & _ & _ & _ & ZCAR & _).    
    pose proof (SLR (N.to_nat i) ltac:(lia)) as SRi. rewrite <- !nthN_nth in SRi. fold e in SRi. rewrite NTH in SRi.
    set (pv := nthN i (pws c) 0) in *.
    set (L := bmap (d_blocks d) LBL) in *.
    destruct SRi as (_ & HPV & (blk & Hblk & EPV & SZ0) & SREP).
    assert (HPV' : 0 < pv < 2^64) by exact HPV.
    assert (SZ : 16 + 112 <= blk_size blk) by exact SZ0.
    set (LB := ac_lb F ++ LA ++ LBL) in *.
    assert (INBLK : In blk LB)
      by (unfold LB; apply in_or_app; right; apply in_or_app; left;
          apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lib_arena_sub;
          exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.pay_arena_sub _ _ Hblk)).
    pose proof (RBR _ _ _ _ HP INBLK) as (B1 & B2 & B3 & B4 & B5).
     
    assert (LBLH : forall a, in_block LBL a -> 0 < a < ATOP /\ (a < AddrUS.img_lo \/ AddrUS.img_hi <= a)).
    { intros a (b & Hb & Hr). assert (HbL : In b LB) by (unfold LB; apply in_or_app; right; apply in_or_app; right; exact Hb).
      pose proof (RBR _ _ _ _ HP HbL) as (Q1 & Q2 & Q3 & Q4 & Q5). lia. }
     
    destruct (SREP_INF_ZS m L HA pv z ist SREP) as (Sz & ZS).
    assert (FPLO : forall a, fp_strm pv a \/ fp_blks L (inf_blks ist) a -> 0 <= a < ac_lo F).
    { intros a [Ha|Ha].
      - assert (Ha' : pv <= a < pv + 112) by exact Ha. clear - Ha' EPV SZ B1 B4 CE. lia.
      - pose proof (LBLH a ltac:(eapply fp_blks_in_block; exact Ha)) as LH. clear - LH CE. lia. }
    assert (WH32 : is_whave ist <= 32768)
      by exact (proj2 (InflateCarrier.car_whave _ (proj1 (ZCAR e z ist INE ltac:(rewrite NTH; reflexivity))))).
     
    assert (EQS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZSerDI.zser_infS (d_t d) n z ist
                  = ([] ++ ser_inf_raw_SU.ki_out1SU n z) ++
                    (DslState.ser_i64 (InflateApi2.inflateMark_m ist) ++ DslZlib.ser_window (InflateApi2.inflateGetDictionary_m ist))).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZSerDI.zser_infS, ZSerPub.ser_inf_pub, ZSerPub.ser_zhead, ser_inf_raw_SU.ki_out1SU.
      cbn [app]. rewrite <- ?app_assoc. reflexivity. }
    unfold wz in *. unfold PS_cells0SU in S0.
    epose proof (ser_inf_raw_SU.ki_s1SU _ (ac_sp F) (ac_lo F) (ac_sp F + SU_S_OFF) pv n Sz z [] m FR fc) as HEAD.
    eapply evt_mono.
    { eapply HEAD.
      - exact MEMI.
      - exact ST.
      - clear - ALO. lia.
      - exact A16.
      - exact RAE.
      - clear - A16. unfold SU_S_OFF. Z.div_mod_to_equations. lia.
      - unfold SU_S_OFF. lia.
      - clear - AAB AB47. unfold SU_S_OFF. lia.
      - unfold SU_S_OFF. lia.
      - exact S0.
      - clear - HPV'. lia.
      - rewrite EPV. clear - B2. Z.div_mod_to_equations. lia.
      - clear - EPV SZ B4 CE. lia.
      - clear - CE AL. lia.
      - exact ZS.
      - exact NR.
      - intros m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 j1 j2 MI' ST' FR' SC' MU' WM'.
         
        assert (SREP' : srep_inf m' L HA pv z ist)
          by (eapply srep_inf_frame; [exact SREP|]; intros a Ha; pose proof (FPLO a Ha) as Hal; apply MU'; rewrite wa_unsigned by lia; cbn; unfold SU_S_OFF; lia).
        assert (HP' : RHEAP s LB m')
          by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU'| exact WM'|];
              apply Forall_forall; intros iv Hiv; repeat (destruct Hiv as [<-|Hiv]; [left; cbn; unfold SU_S_OFF; lia|]); destruct Hiv).
        assert (ERR' : rw_cells psegsUS m' RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d)))])
          by (eapply rw_cells_transport; [exact ERR| exact MU'| exact WM'| cbn; unfold RERRNO, SU_S_OFF in *; lia]).
        assert (AUX' : rauxv_ok m' (ac_ab F))
          by (eapply rauxv_ok_frame; [exact AUX| exact MU'| exact WM'|];
              apply Forall_forall; intros iv Hiv; repeat (destruct Hiv as [<-|Hiv]; [cbn; unfold RAUXV_CELL, SU_S_OFF in *; lia|]); destruct Hiv).
        assert (SW' : rw_cells psegsUS m' SERWU [CB (Z.to_nat 32768) junk])
          by (eapply rw_cells_transport; [exact SW| exact MU'| exact WM'| cbn; unfold U_serkdTSU.SERWU, SU_S_OFF in *; lia]).
        assert (PRA : rpres LB (ac_sp F) (kinf_XSU (ac_sp F) (ac_lo F) (ac_sp F + SU_S_OFF)) m m').
        { eapply (rpres_of_munch s LB (ac_sp F) (ac_lo F) _ _ m m' HP MU' WM'); [| exact CE| clear - CE AL; lia].
          apply Forall_cons; [right; cbn [fst snd]; lia|]. apply Forall_cons; [| apply Forall_nil].
          left. intros a Ha. cbn [fst snd] in Ha. unfold kinf_XSU. lia. }
        eapply (ki_tailSU srep_inf srep_inf_frame (zi_getdict _ ZI) MARK)
          with (SPF := ac_sp F) (lo := ac_lo F) (ab := ac_ab F) (A := ac_sp F + SU_S_OFF) (pv := pv) (st := s) (LB := LB) (L := L)
               (HA := HA) (z := z) (ist := ist) (m0 := m) (m := m') (errv := Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) (junk := junk).
        + exact MI'.
        + exact ST'.
        + exact CE.
        + clear - CE AL. lia.
        + unfold ZI_STACK_U. clear - ALO. lia.
        + exact A16.
        + clear - AAB. unfold SU_S_OFF. lia.
        + exact AB47.
        + exact FRM.
        + exact RAE.
        + clear - A16. unfold SU_S_OFF. Z.div_mod_to_equations. lia.
        + unfold SU_S_OFF. lia.
        + clear - AAB AB47. unfold SU_S_OFF. lia.
        + unfold SU_S_OFF. lia.
        + exact FR'.
        + exact SC'.
        + exact SREP'.
        + exact HP'.
        + exact ERR'.
        + exact AUX'.
        + clear - HPV'. lia.
        + rewrite EPV. clear - B2. Z.div_mod_to_equations. lia.
        + right; right. exists blk. split; [exact INBLK|]. unfold ZSTRM_SIZE'. lia.
        + intros b blk' _ Hb. unfold LB. apply in_or_app; right; apply in_or_app; right.
          exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.bmap_In _ _ _ _ Hb).
        + exact FPLO.
        + exact SW'.
        + unfold U_serkdTSU.SERWU. lia.
        + unfold U_serkdTSU.SERWU in *. lia.
        + unfold U_serkdTSU.SERWU. clear - EPV SZ B1 B4 B5 HPV' AL CE. lia.
        + intros a Ha. pose proof (LBLH a ltac:(eapply fp_blks_in_block; exact Ha)). unfold U_serkdTSU.SERWU. lia.
        + exact WH32.
        + exact PRA. }
    intros ms' PO.
    destruct PO as (x5 & x6 & x7 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x28 & x29 & x30 & x31 & fc' & m'' & -> & FRM'
                    & PRA' & MI'' & ST'' & HP'' & ERR'' & AUX'' & (jw & SWj) & SC'').
    unfold ser_postSU. exists x5, x6, x7, x11, x12, x13, x14, x15, x16, x17, x28, x29, x30, x31, FR, fc', m''.
    split; [reflexivity|]. split; [exact FRM'|].
    split.
    { exists c. eapply (minvc_close_serSU LIB OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.hpP LR_FRAME_S F d s m m'' c LA LBL);
        [exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact BRK| exact LR| exact AEF| exact SO| exact PAY| exact CFG
        | exact IB1| exact IB2| exact IB3| exact UP| exact UR| exact SYS| exact SB| exact G23| exact AOK| exact PRA'| exact MI''| exact ST''
        | exact HP''| exact ERR''| exact AUX''| exists jw; exact SWj| exact MC]. }
    split; [rewrite EQS; unfold PS_cellsNSU, wz; cbv zeta; exact SC''|].
    exact (presSU_ser_closeSU F s LA LBL m m'' HP AOK PRA').
  Qed.
End SerInfSU.
