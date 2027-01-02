(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzReadM GzPut_m GzWriteRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP AddrPS GzPutStmtPS GzDpostSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzPutcWalkP G_gzrep_fields G_put_nr G_put_post G_put_fw.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
Local Notation wz z := (Z_to_bv 64 z).

Section PutcErr.
  Context {rc : runConstT}.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Hypothesis L1 : GzCallP.GZ_RHEAP_FRAME DPSImg.psegsS RHEAP.
  Hypothesis L2 : GzCallP.GZ_RHEAP_BELOW RHEAP.
  Hypothesis RPS : GzCallP.GZ_RPRES_STK DPSImg.psegsS rpresS.
  Hypothesis L4 : GzCallP.GZ_RAUXV_FRAME DPSImg.psegsS rauxv_okS.
  Hypothesis L5 : GzCallP.GZ_SCHED_FRAME DPSImg.psegsS sched_rep sched_fp.
  Hypothesis L6 : GzCallP.GZ_SCHED_BELOW sched_fp.
  Hypothesis BIN : GzCallP.BMAP_IN bmapS.
  Hypothesis FDH : GzStateP.GZ_DEFREP_HEAP_FRAME DPSImg.psegsS gz_defrep.
  Hypothesis FIH : GzStateP.GZ_INFREP_HEAP_FRAME DPSImg.psegsS gz_infrep.

  Theorem gzputc_err : forall (ra gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                                 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p c : Z) (g : gzst)
      (D TICKS lo B SP : Z),
    0 <= SP < 2^64 -> 32 <= D ->
    GzPut_m.gz_guard_w g = false -> gz_mode g = GZ_WRITE ->
    bv_unsigned a0 = p -> 0 < p ->
    gzrep DPSImg.psegsS gz_defrep gz_infrep m (bmapS (DState.d_blocks d) LBL) p g ->
    gz_in_heap (bmapS (DState.d_blocks d) LBL) g LBL ->
    (gz_mode g = GZ_WRITE -> gz_have g = 0 /\ GzCallP.gz_whinv DPSImg.psegsS m (bmapS (DState.d_blocks d) LBL) p g) ->
    (gz_mode g = GZ_READ -> GzReadM.gz_rhinv g) ->
    @GzCallP.gz_call_pre rc DPSImg.psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S D TICKS m st d
      LB LBL ra (wz SP) tp fc lo B ->
    implM DPSImg.psegsS (GzPutStmtPS.gzputc_z g (bv_unsigned (wz SP) - 32 + 7) c d) st
      (GzPutStmtPS.gzput_post RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS gz_defrep gz_infrep
         ra (wz SP) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 d LB LBL lo p B g m)
      (MS (mkR ra (wz SP) gp tp t0 t1 t2 s0 s1 a0 (wz c) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrPS.f_gzputc) fc None m (seg_rom DPSImg.psegsS)).
  Proof.
    intros until SP. intros SPR DGE HG HM Ha0 P0 Hrep Hheap Hw Hr Hpre.
    assert (A0 : a0 = wz p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned). subst a0.
    apply G_put_nr.put_nr_implM with (r := (-1, g)).
    { cbv beta. unfold GzPut_m.gzputc_m. rewrite HG. reflexivity. }
    assert (ATOP0 : 0 <= ATOP) by (pose proof (@ATOP_lo rc) as AT; lia).
    assert (USP : bv_unsigned (wz SP) = SP) by (apply unsigned_lit; lia).
    pose proof Hpre as Hpre0.
    destruct Hpre as (Hdpre & Hxpre).
    destruct Hdpre as (HR & _ & _ & _ & _ & (_ & HSTK & HLO & HMI & _) & _ & _ & HATOP & _).
    rewrite USP in HSTK, HLO.
    pose proof (G_put_nr.gzrep_bounds _ _ _ _ _ _ Hrep) as (P0' & PB).
    destruct (G_gzrep_fields.gzrep_wfields gz_defrep gz_infrep _ _ _ _ Hrep) as (CM & CS & CA & CK & CE & CI & CP & RG).
    unfold gz_ranges, gz_s32 in RG.
    set (L := bmapS (DState.d_blocks d) LBL) in *.
    assert (FPB : forall x, gzfp L p g x -> 0 <= x < ATOP)
      by (apply (G_put_fw.fp_below RHEAP gz_defrep gz_infrep L2 st (LB ++ LBL) m L p g LBL HR
                   (incl_appr LB (incl_refl LBL)) Hrep Hheap)).
    assert (PAT : p + 248 <= ATOP) by (pose proof (FPB (p + 247) ltac:(left; lia)); lia).
     
    unfold GzPut_m.gz_guard_w in HG. rewrite HM, Z.eqb_refl in HG. cbn [andb] in HG.
    apply orb_false_iff in HG. destruct HG as (HE & HA).
    apply Z.eqb_neq in HE. rewrite negb_false_iff, Z.eqb_eq in HA.
    rewrite HM in CM. unfold GZ_WRITE in CM. rewrite HA in CA. unfold Z_OK in HE.
    apply (GzPutcWalkP.putc_pass _ p); [exact P0 | exact PB | exact CM |].
    apply (GzPutcWalkP.putc_proE _ p c SP lo (gz_err g)); [exact P0 | exact PB | lia | exact HE | exact HMI | exact HSTK
                                                          | lia | lia | exact CE | exact CA |].
    intros m1 j MU1 WM1 MI1 ST1 FR1.
    apply (GzPutcWalkP.putc_epi _ SP lo j ra s0 s1 m1); [exact MI1 | exact ST1 | lia | exact FR1 |].
    intros ST4. apply evt_done. unfold GzPutStmtPS.gzput_post. cbv beta iota.
    assert (KEEP1 : forall x, gzfp L p g x -> m1 (wa x) = m (wa x))
      by (apply (G_put_fw.fp_kept m m1 L p g lo (SP + -32) SP MU1 HATOP ltac:(lia) ltac:(lia) ltac:(lia) FPB)).
    assert (REP1 : gzrep DPSImg.psegsS gz_defrep gz_infrep m1 L p g)
      by exact (G_put_fw.rep_agree gz_defrep gz_infrep FDH FIH m m1 L L p g Hrep WM1 (fun _ _ => eq_refl) KEEP1).
    do 14 eexists. exists F, fc, m1, LBL.
    split; [reflexivity |].
    split.
    { apply (GzDpostSeqP.gz_call_post_frame DPSImg.psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
               rauxv_okS RATPS prelro0S L1 L2 RPS L4 L5 L6 D TICKS m st d LB LBL ra (wz SP) tp fc lo B (SP + -32) m1 _
               Hpre0).
      - rewrite USP. lia.
      - rewrite USP. exact MU1.
      - exact WM1.
      - exact MI1.
      - rewrite USP. exact ST4. }
    split; [intros x e k _ _ Hk; exact (BIN _ _ _ _ Hk) |].
    split; [exact REP1 |].
    split; [exact Hheap |].
    split.
    - intros _. destruct (Hw HM) as (HH & HWI). split; [exact HH |].
      set (P48 := fun a => p + 48 <= a < p + 56 \/ p + 136 <= a < p + 144).
      assert (KP : magree DPSImg.psegsS P48 m m1).
      { intros a Ha Pa. apply (magree_of_munch DPSImg.psegsS _ _ _ MU1 WM1 a Ha). cbn [Frame.outside].
        unfold P48 in Pa. split; [lia | exact I]. }
      exact (G_put_post.whinv_keep gz_defrep gz_infrep m m1 L L p g g HWI Hrep REP1 eq_refl eq_refl eq_refl
               (proj1 HWI) KP).
    - intros HRd. exfalso. rewrite HM in HRd. unfold GZ_WRITE, GZ_READ in HRd. discriminate HRd.
  Qed.
End PutcErr.
