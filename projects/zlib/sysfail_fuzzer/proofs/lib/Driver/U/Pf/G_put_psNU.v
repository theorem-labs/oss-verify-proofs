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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzReadM GzPut_m GzWriteRun GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzDpostSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS GzPutSUw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzPutsWalkU G_gzrep_fieldsU G_put_nrU G_put_postU G_put_fwU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
Local Notation wz z := (Z_to_bv 64 z).

Section PutPsN.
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
  Hypothesis L1 : GzCallP.GZ_RHEAP_FRAME DUSImg.psegsUS RHEAP.
  Hypothesis L2 : GzCallP.GZ_RHEAP_BELOW RHEAP.
  Hypothesis RPS : GzCallP.GZ_RPRES_STK DUSImg.psegsUS rpresS.
  Hypothesis L4 : GzCallP.GZ_RAUXV_FRAME DUSImg.psegsUS rauxv_okS.
  Hypothesis L5 : GzCallP.GZ_SCHED_FRAME DUSImg.psegsUS sched_rep sched_fp.
  Hypothesis L6 : GzCallP.GZ_SCHED_BELOW sched_fp.
  Hypothesis BIN : GzCallP.BMAP_IN bmapS.
  Hypothesis FDH : GzStateP.GZ_DEFREP_HEAP_FRAME DUSImg.psegsUS gz_defrep.
  Hypothesis FIH : GzStateP.GZ_INFREP_HEAP_FRAME DUSImg.psegsUS gz_infrep.

  Theorem gzputs_nr : forall (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                                 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p s : Z) (g : gzst)
      (str : list Z) (D TICKS lo B SP : Z),
    0 <= SP < 2^64 -> 48 <= D ->
    GzPut_m.gz_guard_w g = false ->
    bv_unsigned a0 = p -> 0 < p -> p mod 8 = 0 ->
    gzrep DUSImg.psegsUS gz_defrep gz_infrep m (bmapS (DState.d_blocks d) LBL) p g ->
    gz_in_heap (bmapS (DState.d_blocks d) LBL) g LBL ->
    (gz_mode g = GZ_WRITE -> gz_have g = 0 /\ GzCallP.gz_whinv DUSImg.psegsUS m (bmapS (DState.d_blocks d) LBL) p g) ->
    (gz_mode g = GZ_READ -> GzReadM.gz_rhinv g) ->
    @GzCallP.gz_call_pre rc DUSImg.psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S D TICKS m st d
      LB LBL ra (wz SP) tp fc lo B ->
    implM DUSImg.psegsUS (GzPutSUw.gzputs_zU g s str d) st
      (GzPutSUw.gzput_postU RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS gz_defrep gz_infrep
         ra (wz SP) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 d LB LBL lo p B g m)
      (MS (mkR ra (wz SP) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrUS.f_gzputs) fc None m (seg_rom DUSImg.psegsUS)).
  Proof.
    intros until SP. intros SPR D48 HG Ha0 P0 P8 Hrep Hheap Hw Hr Hpre.
    assert (A0 : a0 = wz p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned). subst a0.
    assert (USP : bv_unsigned (wz SP) = SP) by (apply unsigned_lit; lia).
    pose proof Hpre as Hpre0.
    destruct Hpre as (Hdpre & Hxpre).
    destruct Hdpre as (HR & _ & _ & _ & _ & (_ & HSTK & HLO & HMI & HSYS & _) & (_ & HEW & _) & _ & HATOP & _).
    destruct Hxpre as (HTP & _).
    rewrite USP in HSTK, HLO, HSYS, HEW.
    assert (LOS : lo <= SP + -48) by (clear - HLO D48; lia).
    pose proof (G_put_nrU.gzrep_bounds _ _ _ _ _ _ Hrep) as (P0' & PB).
    set (L := bmapS (DState.d_blocks d) LBL) in *.
    assert (FPB : forall x, gzfp L p g x -> 0 <= x < ATOP)
      by (apply (G_put_fwU.fp_below RHEAP gz_defrep gz_infrep L2 st (LB ++ LBL) m L p g LBL HR
                   (incl_appr LB (incl_refl LBL)) Hrep Hheap)).
    assert (PAT : p + 248 <= ATOP) by (pose proof (FPB (p + 247) ltac:(left; lia)); lia).
    destruct (G_gzrep_fieldsU.gzrep_wfields gz_defrep gz_infrep _ _ _ _ Hrep) as (CM & CS & CA & CK & CE & CI & CP & RG).
    unfold gz_ranges, gz_s32 in RG.
    unfold GzPutSUw.gzputs_zU.
    apply G_put_nrU.put_nr_implM with (r := (-1, g)).
    { cbv beta. unfold GzPut_m.gzputs_m. rewrite HG. reflexivity. }
    apply (GzPutsWalkU.ps_pro _ SP lo); [exact HMI | exact HSTK | clear - LOS; lia |].
    intros m1 j MU1 WM1 MI1 ST1 FR1.
    assert (TR1 : forall A cs, p <= A -> A + Z.of_nat (cells_size cs) <= p + 248 -> rw_cells DUSImg.psegsUS m A cs ->
                    rw_cells DUSImg.psegsUS m1 A cs).
    { intros A cs HA1 HA2 RC. eapply Frame.rw_cells_transport; [exact RC | exact MU1 | exact WM1 |].
      cbn [Frame.disjoint_from]. split; [clear - HA2 PAT HATOP LOS; lia | exact I]. }
    assert (KEEP1 : forall x, gzfp L p g x -> m1 (wa x) = m (wa x))
      by (apply (G_put_fwU.fp_kept m m1 L p g lo (SP + -48) SP MU1 HATOP ltac:(lia) ltac:(lia) ltac:(lia) FPB)).
    assert (REP1 : gzrep DUSImg.psegsUS gz_defrep gz_infrep m1 L p g)
      by exact (G_put_fwU.rep_agree gz_defrep gz_infrep FDH FIH m m1 L L p g Hrep WM1 (fun _ _ => eq_refl) KEEP1).
    assert (KP1 : magree DUSImg.psegsUS (fun a => p + 48 <= a < p + 56 \/ p + 136 <= a < p + 144) m m1).
    { intros a Ha Pa. apply (magree_of_munch DUSImg.psegsUS _ _ _ MU1 WM1 a Ha). cbn [Frame.outside].
      split; [clear - Pa PAT HATOP LOS; lia | exact I]. }
    assert (HWC : gz_mode g = GZ_WRITE -> gz_have g = 0 /\ GzCallP.gz_whinv DUSImg.psegsUS m1 L p g).
    { intros HM. destruct (Hw HM) as (HH & HWI). split; [exact HH |].
      exact (G_put_postU.whinv_keep gz_defrep gz_infrep m m1 L L p g g HWI Hrep REP1 eq_refl eq_refl eq_refl
               (proj1 HWI) KP1). }
    match goal with |- evt _ ?P _ =>
      assert (KA8 : forall (x12 x13 : word),
        evt DUSImg.psegsUS P
          (MS (mkR ra (wz (SP + -48)) gp tp t0 t1 t2 s0 s1 (wz p) a1 x12 x13 a4 a5 a6 a7 s2 (wz (-1)) s4 s5 s6 s7 s8 s9
                   s10 s11 t3 t4 t5 t6)
              F (wz GzPutsWalkU.PS_b0) fc None m1 (seg_rom DUSImg.psegsUS)))
    end.
    { intros x12 x13.
      apply (GzPutsWalkU.ps_epi _ SP lo (-1) j ra s0 s1 s2 s3 m1); [clear - LOS; lia | exact MI1 | exact ST1 | exact LOS
                                                                   | exact FR1 |].
      intros ST5.
      assert (CPF : @GzCallP.gz_call_post DUSImg.psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                      rauxv_okS (wz SP) tp LB LBL (gzfp L p g) lo m st d m1 LBL fc B).
      { eapply (GzDpostSeqP.gz_call_post_frame DUSImg.psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                  rauxv_okS RATPS prelro0S L1 L2 RPS L4 L5 L6 D TICKS m st d LB LBL ra (wz SP) tp fc lo B (SP + -48) m1).
        - exact Hpre0.
        - rewrite USP. clear - D48; lia.
        - rewrite USP. exact MU1.
        - exact WM1.
        - exact MI1.
        - rewrite USP. exact ST5. }
      apply evt_done. unfold GzPutSUw.gzput_postU. cbv beta iota.
      do 14 eexists. exists F, fc, m1, LBL.
      split; [reflexivity |].
      split; [exact CPF |].
      split; [intros x e k _ _ Hk; exact (BIN _ _ _ _ Hk) |].
      split; [exact REP1 |].
      split; [exact Hheap |].
      split; [exact HWC | exact Hr]. }
    assert (CM1 : rw_cells DUSImg.psegsUS m1 (p + 24) [C4 (wz (gz_mode g))])
      by (apply TR1; [lia | cbn [cells_size csize]; lia | exact CM]).
    assert (CE1 : rw_cells DUSImg.psegsUS m1 (p + 120) [C4 (wz (gz_err g))])
      by (apply TR1; [lia | cbn [cells_size csize]; lia | exact CE]).
    assert (CA1 : rw_cells DUSImg.psegsUS m1 (p + 76) [C4 (wz (gz_again g))])
      by (apply TR1; [lia | cbn [cells_size csize]; lia | exact CA]).
    unfold GzPut_m.gz_guard_w in HG.
    destruct (gz_mode g =? GZ_WRITE) eqn:MW.
    -
      apply Z.eqb_eq in MW. cbn [andb] in HG. apply orb_false_iff in HG. destruct HG as (HE & HA).
      apply Z.eqb_neq in HE. rewrite negb_false_iff, Z.eqb_eq in HA.
      rewrite MW in CM1. rewrite HA in CA1. unfold GZ_WRITE in CM1. unfold Z_OK in HE.
      apply (GzPutsWalkU.ps_errE _ p (gz_err g)); try assumption; try lia.
      all: first [apply KA8 | (unfold GZ_WRITE in *; assumption) | lia].
    -
      apply Z.eqb_neq in MW.
      apply (GzPutsWalkU.ps_mode _ p (gz_mode g)); try assumption; try lia.
      all: first [apply KA8 | (unfold GZ_WRITE in *; assumption) | lia].
  Qed.
End PutPsN.
