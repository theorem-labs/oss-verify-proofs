(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require A_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_flag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_uwbodyFS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_updwinFS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_iendFS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_rkKitAS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_irkStmtS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_irStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Notation mem := (word -> option byte).
Local Notation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA.
Local Notation AM_STK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK.

Local Ltac sh_back E X B a k :=
  try (replace (X + k) with (Z.shiftr a 3 + 2147450880) in *
         by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; apply (shb_off B); [lia | lia | exact E' | lia | lia])).

Local Ltac ir_tail E X Z0 HM HT HV FR ST b sp :=

  sh_rd Z0 1; zstep; rewrite ?(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_flag.sxb_small 0) by lia;
  zstep; if_false; zstep; zstep; zstep;
  unhide HM; unhide HT; unhide HV; zstep;
  rk_stores E X Z0 b;
  hide HM; hide HT; hide HV;

  zstep; do 14 zstep; release_frame FR ST sp; zstep;
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.

Local Ltac retr1 H MU WM :=
  unfold id in H;
  lazymatch type of MU with munch ?W ?m0 ?m1 =>
  lazymatch type of H with
  | rw_cells ?segs m0 ?A ?cs =>
      let H' := fresh "H" in
      pose proof (rw_cells_transport segs W m0 m1 A cs H MU WM
                    ltac:(cbn [disjoint_from cells_size csize Nat.add length]; repeat split; try exact I; lia)) as H';
      clear H; rename H' into H
  end end.

Local Ltac retr8 H MU WM :=
  unfold id in H;
  lazymatch type of MU with munch ?W ?m0 ?m1 =>
  lazymatch type of H with
  | u8ro ?segs m0 ?A ?bs =>
      let H' := fresh "H" in
      pose proof (u8ro_transport segs W m0 m1 A bs H MU
                    ltac:(rewrite ?repeat_length; cbn [disjoint_from]; repeat split; try exact I; lia)) as H';
      clear H; rename H' into H
  end end.

Local Lemma z16_cells : forall (m : word -> option byte) A (w1 w2 : word) rest, w1 = Z_to_bv 64 0 -> w2 = Z_to_bv 64 0 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m A (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 w1 :: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 w2 :: rest) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m A (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 16 (repeat (Z_to_bv 8 0) 16) :: rest).
Proof.
  intros m A w1 w2 rest E1 E2 H. subst w1 w2. eapply InitMem.rw_cells_recast; [exact H| | |].
  - destruct H as [[Hwf _] _]. cbn [cells_wf cell_wf] in Hwf |- *. split; [reflexivity| tauto].
  - cbn [cells_bytes]. rewrite app_assoc. f_equal; vm_compute; reflexivity.
  - reflexivity.
Qed.

Local Ltac clear_rds := repeat match goal with H : ov_read_bytes _ _ _ _ = Some _ |- _ => clear H end.

Section Walk.
Context {rc : runConstT}.

Definition airA_tail : Prop :=
  forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (jk : list byte)
         (tin tout msg zah zfh opq dt adl : Z) (mode last wrap hd fl dm tot head hold bits lc dc nx sane back : Z)
         (rqw rqb wsz whv wnx W : Z)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y8 y11 y12 y13 y14 y15 y17 y20 y21 y22 y28 y29 y30 y31 : word),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irStmtS.airA_geo sp lo pv S -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irStmtS.airA_fp RNG sp pv S ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m lo (sp - 144) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (sp - 144) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (sp - 144) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 40 jk; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x27; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x26; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x25; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x24; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x23; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x22; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x21; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x20; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x19;
                                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x18; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x9; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x8; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x1] ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irStmtS.airA_cells m pv S tin tout msg zah zfh opq dt adl mode last wrap hd fl dm tot head hold bits lc dc nx sane back
      rqw rqb rqb wsz whv wnx W ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irStmtS.airA_vals tin tout msg zah zfh opq adl mode rqw rqb rqb W ->
    (forall (m' : mem) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(sp - 144 - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK, sp); (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (sp - 144 - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (sp - 144)); (pv + 16, pv + 24);
              (pv + 40, pv + 56); (pv + 88, pv + 92); (pv + 96, pv + 104); (S + 8, S + 20); (S + 24, S + 36);
              (S + 48, S + 64); (S + 72, S + 84); (S + 96, S + 108); (S + 120, S + 136); (S + 160, S + 168);
              (S + 7160, S + 7168)] m m' ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m m' ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' lo sp ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' (sp - 144) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irStmtS.airA_cells1 m' pv S zah zfh opq adl rqw rqb W ->
       Q (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 (Z_to_bv 64 sp) y3 y4 t0 t1 t2 x8 x9 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc x1) fc None m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS))) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR y1 (Z_to_bv 64 (sp - 144)) y3 y4 y5 y6 y7 y8 (Z_to_bv 64 (pv + 64))
               (Z_to_bv 64 pv) y11 y12 y13 y14 y15 (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irStmtS.A_IR_K) y17
               (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 56)) y20 y21 y22 (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB)
               (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 64)))
               (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 72))) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 56))) (Z_to_bv 64 S) y28 y29 y30 y31)
          F (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irStmtS.A_IR + 0x1d0)) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).

Lemma airA_tail_ok : airA_tail.
Proof.
  unfold airA_tail.
  intros RNG F fc sp lo pv S Q m jk tin tout msg zah zfh opq dt adl mode last wrap hd fl dm tot head hold bits lc dc
    nx sane back rqw rqb wsz whv wnx W
    x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    y1 y3 y4 y5 y6 y7 y8 y11 y12 y13 y14 y15 y17 y20 y21 y22 y28 y29 y30 y31
    GEO FP ST MI RT SZ0 FR CELLS VALS K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & S0 & S8 & SM & SST & SI & SPV & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  destruct CELLS as (TI & TOZS & AD & SZP & AW & S0C & RQW & RQB & WIN & SZS).
  destruct S0C as (SB1 & SB2 & SB3 & SB4 & SB5 & SB6 & SB7).
  destruct VALS as (ZA & ZF & TI0 & TO0 & MS0 & OP0 & AD0 & MR & RQWR & RQBR & WBR & WR).
  clear AW.
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in GOT, SHV.
  unfold A_IR, A_IR_K, airA_cells1, airk_state1, airk_state0 in *.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in *. unfold HIGHMEM_LO in SPL.

  destruct (shStkF 144 sp ltac:(lia) ltac:(lia) SP16 ltac:(lia) SPH) as (NSTK & ESTK & SKB1 & SKB2).
  assert (N512 : nshz (sp - 144 - 4096) 4096 = 512%nat) by lia.
  unfold stk_shz0, shz0 in SZ0. rewrite N512 in SZ0.
  pose proof (sh_apart_stkF 144 pv 112 sp ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) SP16 ltac:(lia)
                ltac:(clear - PVA LO; lia)) as SHPK.
  pose proof (sh_apart_stkF 144 S 7176 sp ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) SP16 ltac:(lia)
                ltac:(clear - SST LO; lia)) as SHSK.
  rewrite (nshz_al pv 112 PV8 ltac:(clear - PV0; lia) eq_refl eq_refl) in SHPK.
  rewrite (nshz_al S 7176 S8 ltac:(clear - S0; lia) eq_refl eq_refl) in SHSK.
  change (Z.of_nat (Z.to_nat (112 / 8))) with 14 in SHPK. change (Z.of_nat (Z.to_nat (7176 / 8))) with 897 in SHSK.
  set (SSTK := shadow_of (sp - 144 - 4096)) in *.
  assert (ESSTK : id (SSTK = shadow_of (sp - 144 - 4096))) by reflexivity. clearbody SSTK.
  rewrite ESTK in K.
  unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 7176 <= 2 ^ 47) by (clear - S0 SM; lia).
  unfold shz0 in SZP, SZS. rewrite (nshz_al pv 112 PV8 ltac:(clear - PV0; lia) eq_refl eq_refl) in SZP.
  rewrite (nshz_al S 7176 S8 ltac:(clear - S0; lia) eq_refl eq_refl) in SZS.
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (7176 / 8)) with 897%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS, SHPK, SHSK |- *. unfold SHB in SZP, SZS, RPVS, RSS, SHPK, SHSK, SHV |- *.
  clear GOT SHV.
  change (7176 / 8) with 897 in RSS.
  assert (SPS : 0 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= sp - 4240)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SSS : 0 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 897 <= sp - 4240)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SVPB : 2147450880 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= 17594333495296)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SVSB : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 897 <= 17594333495296)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897) by (rewrite repeat_length; reflexivity).
  assert (HN512 : Z.of_nat (length (repeat (Z_to_bv 8 0) 512)) = 512) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.

  sh_atx ESVP SVP pv (pv + 64) 8. sh_atx ESVP SVP pv (pv + 72) 9. sh_atx ESVP SVP pv (pv + 56) 7.
  pose proof (munch_refl [(sp - 144 - 4096, sp); (SSTK, SSTK + 512); (pv + 16, pv + 24); (pv + 40, pv + 56);
                          (pv + 88, pv + 92); (pv + 96, pv + 104); (S + 8, S + 20); (S + 24, S + 36);
                          (S + 48, S + 64); (S + 72, S + 84); (S + 96, S + 108); (S + 120, S + 136);
                          (S + 160, S + 168); (S + 7160, S + 7168)] m) as MU.
  pose proof (wmono_refl psegsAUS m) as WM.

  pose proof (land7_mod8 S ltac:(lia) S8) as S7.
  hide SHPK. hide SHSK.

  pose proof (munch_refl [(S + 16, S + 20); (S + 72, S + 84); (S + 48, S + 56); (pv + 16, pv + 24); (pv + 40, pv + 56);
                         (pv + 88, pv + 92)] m)
    as MUP.
  pose proof (wmono_refl psegsAUS m) as WMP.
  hide FR. hide AD. hide SB2. hide SB4. hide SB5. hide SB6. hide SB7. hide WIN.
  hide SZ0.
  hide PVM. hide SM. hide PVA. hide SST. hide SPV.

  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 20) 2. sh_rd SZS 2. zstep. rewrite ?(sxb_small 0) by lia.
  zstep. if_false.
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 16) 2. zstep. rewrite ?(sxb_small 0) by lia.
  zstep. rewrite (sx32_small rqw) by lia. zstep. if_false.
  unhide SM. unhide SST. unhide SPV. zstep. hide SM. hide SST. hide SPV.

  unhide SM. unhide SST. unhide SPV.
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 72) 9. sh_rd SZS 9. zstep. rewrite ?(sxb_small 0) by lia.
  zstep. if_false. zstep.
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 76) 9. sh_rd SZS 9. zstep. rewrite ?(sxb_small 0) by lia.
  zstep. if_false. zstep.
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 80) 10. sh_rd SZS 10. zstep. rewrite ?(sxb_small 0) by lia.
  zstep. if_false. zstep.
  hide SM. hide SST. hide SPV.

  sh_rd SZP 8. zstep. zstep. if_false. zstep. zstep. brF_f K6. clear K6.
  sh_rd SZP 9. zstep. zstep. if_false. zstep. zstep. brF_f K7. clear K7.
  sh_rd SZP 7. zstep. zstep. if_false. zstep. zstep. brF_f K8. clear K8.

  zstep. zstep. brF_f KTa. clear KTa.

  zstep. zstep. replace (Z.shiftr S 3 + 2147450880) with (SVS + 0) by (unfold id in ESVS; rewrite ESVS; lia).
  sh_rd SZS 0. zstep. zstep. if_false. zstep. zstep. brF_f K9. clear K9.

  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 8) 1. sh_rd SZS 1. zstep. rewrite ?(sxb_small 0) by lia.
  zstep. if_false.
  zstep. zstep. zstep. zstep.
  rewrite (mode_chk mode) by lia. brF_f K10. clear K10.

  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 48) 6. sh_rd SZS 6. zstep. zstep. if_false.
  unhide SM. unhide SST. unhide SPV. zstep. hide SM. hide SST. hide SPV.

  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 40) 5. sh_rd SZP 5. zstep. zstep. if_false.
  unhide PVM. unhide PVA. unhide SPV. zstep. hide PVM. hide PVA. hide SPV.

  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 16) 2. sh_rd SZP 2. zstep. zstep. if_false.
  unhide PVM. unhide PVA. unhide SPV. zstep. hide PVM. hide PVA. hide SPV.

  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 48) 6. sh_rd SZP 6. zstep. zstep. if_false.
  unhide PVM. unhide PVA. unhide SPV. zstep. hide PVM. hide PVA. hide SPV.

  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 88) 11. sh_rd SZP 11. zstep. rewrite ?(sxb_small 0) by lia.
  zstep. if_false.
  unhide PVM. unhide PVA. unhide SPV. zstep. hide PVM. hide PVA. hide SPV.

  unhide PVM. unhide SM. unhide PVA. unhide SST. unhide SPV.
  retr1 FR MUP WMP. retr1 AD MUP WMP. retr1 SB2 MUP WMP. retr1 SB4 MUP WMP. retr1 SB5 MUP WMP.
  retr1 SB6 MUP WMP. retr1 SB7 MUP WMP. retr1 WIN MUP WMP. retr8 SZ0 MUP WMP. clear MUP WMP.
  hide PVM. hide SM. hide PVA. hide SST. hide SPV.

  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 16) 2. sh_rd SZS 2. zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false.
  zstep. zstep. rewrite (zx32_lit rqw) by lia.
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:KW; zify_cond KW end.

  2: zstep. 2: zstep. 2: zstep. 2: sh_atx ESVP SVP pv (pv + 96) 12. 2: sh_rd SZP 12. 2: zstep. 2: zstep. 2: if_false.
  2: zstep.

  2: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
       pose proof (munch_refl [(pv + 96, pv + 104)] mc) as MUA; pose proof (wmono_refl psegsAUS mc) as WMA end.
  2: hide SZP. 2: hide SZS. 2: hide SZ0.
  2: unhide PVM. 2: unhide PVA. 2: unhide SPV. 2: zstep.
  2: retr8 SZP MUA WMA. 2: retr8 SZS MUA WMA. 2: retr8 SZ0 MUA WMA. 2: clear MUA WMA.
  2: hide PVM. 2: hide PVA. 2: hide SPV.

  all: lazymatch type of AD with rw_cells _ ?mm _ _ =>
         assert (ADW : rw_cells psegsAUS mm (pv + 96) [C8 (Z_to_bv 64 (if rqw =? 0 then adl else Z.land rqw 1))])
           by (first [ replace (rqw =? 0) with true by (symmetry; apply Z.eqb_eq; exact KW)
                     | replace (rqw =? 0) with false by (symmetry; apply Z.eqb_neq; exact KW) ]; exact AD)
       end; clear AD KW.

  1: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.A_u16.shz_rd SZS 1. 2: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.A_u16.shz_rd SZS 1.
  1: zstep. 2: zstep.
  1: rewrite ?(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_flag.sxb_small 0) by lia. 2: rewrite ?(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_flag.sxb_small 0) by lia.
  1: zstep. 2: zstep.
  1: if_false. 2: if_false.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.

  1: clear_rds.
  1: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
       pose proof (munch_refl [(S + 8, S + 20); (S + 24, S + 36); (S + 48, S + 64); (S + 96, S + 108); (S + 120, S + 136);
                         (S + 160, S + 168); (S + 7160, S + 7168)] mc) as MUT; pose proof (wmono_refl psegsAUS mc) as WMT end.
  1: hide TI. 1: hide TOZS. 1: hide ADW. 1: hide FR. 1: hide RQW. 1: hide RQB. 1: hide WIN. 1: hide SZP. 1: hide SZ0.
  1: unfold id in SM.
  2: clear_rds.
  2: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
       pose proof (munch_refl [(S + 8, S + 20); (S + 24, S + 36); (S + 48, S + 64); (S + 96, S + 108); (S + 120, S + 136);
                         (S + 160, S + 168); (S + 7160, S + 7168)] mc) as MUT; pose proof (wmono_refl psegsAUS mc) as WMT end.
  2: hide TI. 2: hide TOZS. 2: hide ADW. 2: hide FR. 2: hide RQW. 2: hide RQB. 2: hide WIN. 2: hide SZP. 2: hide SZ0.
  2: unfold id in SM.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.
  1: (replace (Z.shiftr (S + 12) 3 + 2147450880) with (SVS + 1) by (let E' := fresh "E'" in pose proof ESVS as E'; unfold id in E'; symmetry; apply (shb_off S); [lia | lia | exact E' | lia | lia])). 2: (replace (Z.shiftr (S + 12) 3 + 2147450880) with (SVS + 1) by (let E' := fresh "E'" in pose proof ESVS as E'; unfold id in E'; symmetry; apply (shb_off S); [lia | lia | exact E' | lia | lia])).
  1: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.A_u16.shz_rd SZS 1. 2: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.A_u16.shz_rd SZS 1.
  1: zstep. 2: zstep.
  1: rewrite ?(sxb_small 0) by lia. 2: rewrite ?(sxb_small 0) by lia.
  1: zstep. 2: zstep.
  1: if_false. 2: if_false.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.
  1: (replace (Z.shiftr (S + 24) 3 + 2147450880) with (SVS + 3) by (let E' := fresh "E'" in pose proof ESVS as E'; unfold id in E'; symmetry; apply (shb_off S); [lia | lia | exact E' | lia | lia])). 2: (replace (Z.shiftr (S + 24) 3 + 2147450880) with (SVS + 3) by (let E' := fresh "E'" in pose proof ESVS as E'; unfold id in E'; symmetry; apply (shb_off S); [lia | lia | exact E' | lia | lia])).
  1: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.A_u16.shz_rd SZS 3. 2: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.A_u16.shz_rd SZS 3.
  1: zstep. 2: zstep.
  1: rewrite ?(sxb_small 0) by lia. 2: rewrite ?(sxb_small 0) by lia.
  1: zstep. 2: zstep.
  1: if_false. 2: if_false.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.
  1: (replace (Z.shiftr (S + 28) 3 + 2147450880) with (SVS + 3) by (let E' := fresh "E'" in pose proof ESVS as E'; unfold id in E'; symmetry; apply (shb_off S); [lia | lia | exact E' | lia | lia])). 2: (replace (Z.shiftr (S + 28) 3 + 2147450880) with (SVS + 3) by (let E' := fresh "E'" in pose proof ESVS as E'; unfold id in E'; symmetry; apply (shb_off S); [lia | lia | exact E' | lia | lia])).
  1: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.A_u16.shz_rd SZS 3. 2: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.A_u16.shz_rd SZS 3.
  1: zstep. 2: zstep.
  1: rewrite ?(sxb_small 0) by lia. 2: rewrite ?(sxb_small 0) by lia.
  1: zstep. 2: zstep.
  1: if_false. 2: if_false.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.
  1: (replace (Z.shiftr (S + 32) 3 + 2147450880) with (SVS + 4) by (let E' := fresh "E'" in pose proof ESVS as E'; unfold id in E'; symmetry; apply (shb_off S); [lia | lia | exact E' | lia | lia])). 2: (replace (Z.shiftr (S + 32) 3 + 2147450880) with (SVS + 4) by (let E' := fresh "E'" in pose proof ESVS as E'; unfold id in E'; symmetry; apply (shb_off S); [lia | lia | exact E' | lia | lia])).
  1: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.A_u16.shz_rd SZS 4. 2: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.A_u16.shz_rd SZS 4.
  1: zstep. 2: zstep.
  1: rewrite ?(sxb_small 0) by lia. 2: rewrite ?(sxb_small 0) by lia.
  1: zstep. 2: zstep.
  1: if_false. 2: if_false.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.
  1: (replace (Z.shiftr (S + 56) 3 + 2147450880) with (SVS + 7) by (let E' := fresh "E'" in pose proof ESVS as E'; unfold id in E'; symmetry; apply (shb_off S); [lia | lia | exact E' | lia | lia])). 2: (replace (Z.shiftr (S + 56) 3 + 2147450880) with (SVS + 7) by (let E' := fresh "E'" in pose proof ESVS as E'; unfold id in E'; symmetry; apply (shb_off S); [lia | lia | exact E' | lia | lia])).
  1: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.A_u16.shz_rd SZS 7. 2: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.A_u16.shz_rd SZS 7.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.
  1: if_false. 2: if_false.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.
  1: (replace (Z.shiftr (S + 96) 3 + 2147450880) with (SVS + 12) by (let E' := fresh "E'" in pose proof ESVS as E'; unfold id in E'; symmetry; apply (shb_off S); [lia | lia | exact E' | lia | lia])). 2: (replace (Z.shiftr (S + 96) 3 + 2147450880) with (SVS + 12) by (let E' := fresh "E'" in pose proof ESVS as E'; unfold id in E'; symmetry; apply (shb_off S); [lia | lia | exact E' | lia | lia])).
  1: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.A_u16.shz_rd SZS 12. 2: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.A_u16.shz_rd SZS 12.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.
  1: if_false. 2: if_false.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.
  1: (replace (Z.shiftr (S + 104) 3 + 2147450880) with (SVS + 13) by (let E' := fresh "E'" in pose proof ESVS as E'; unfold id in E'; symmetry; apply (shb_off S); [lia | lia | exact E' | lia | lia])). 2: (replace (Z.shiftr (S + 104) 3 + 2147450880) with (SVS + 13) by (let E' := fresh "E'" in pose proof ESVS as E'; unfold id in E'; symmetry; apply (shb_off S); [lia | lia | exact E' | lia | lia])).
  1: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.A_u16.shz_rd SZS 13. 2: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.A_u16.shz_rd SZS 13.
  1: zstep. 2: zstep.
  1: rewrite ?(sxb_small 0) by lia. 2: rewrite ?(sxb_small 0) by lia.
  1: zstep. 2: zstep.
  1: if_false. 2: if_false.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.
  1: (replace (Z.shiftr (S + 160) 3 + 2147450880) with (SVS + 20) by (let E' := fresh "E'" in pose proof ESVS as E'; unfold id in E'; symmetry; apply (shb_off S); [lia | lia | exact E' | lia | lia])). 2: (replace (Z.shiftr (S + 160) 3 + 2147450880) with (SVS + 20) by (let E' := fresh "E'" in pose proof ESVS as E'; unfold id in E'; symmetry; apply (shb_off S); [lia | lia | exact E' | lia | lia])).
  1: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.A_u16.shz_rd SZS 20. 2: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.A_u16.shz_rd SZS 20.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.
  1: if_false. 2: if_false.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.
  1: (replace (Z.shiftr (S + 128) 3 + 2147450880) with (SVS + 16) by (let E' := fresh "E'" in pose proof ESVS as E'; unfold id in E'; symmetry; apply (shb_off S); [lia | lia | exact E' | lia | lia])). 2: (replace (Z.shiftr (S + 128) 3 + 2147450880) with (SVS + 16) by (let E' := fresh "E'" in pose proof ESVS as E'; unfold id in E'; symmetry; apply (shb_off S); [lia | lia | exact E' | lia | lia])).
  1: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.A_u16.shz_rd SZS 16. 2: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.A_u16.shz_rd SZS 16.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.
  1: if_false. 2: if_false.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.
  1: (replace (Z.shiftr (S + 120) 3 + 2147450880) with (SVS + 15) by (let E' := fresh "E'" in pose proof ESVS as E'; unfold id in E'; symmetry; apply (shb_off S); [lia | lia | exact E' | lia | lia])). 2: (replace (Z.shiftr (S + 120) 3 + 2147450880) with (SVS + 15) by (let E' := fresh "E'" in pose proof ESVS as E'; unfold id in E'; symmetry; apply (shb_off S); [lia | lia | exact E' | lia | lia])).
  1: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.A_u16.shz_rd SZS 15. 2: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.A_u16.shz_rd SZS 15.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.
  1: if_false. 2: if_false.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.
  1: (replace (Z.shiftr (S + 7160) 3 + 2147450880) with (SVS + 895) by (let E' := fresh "E'" in pose proof ESVS as E'; unfold id in E'; symmetry; apply (shb_off S); [lia | lia | exact E' | lia | lia])). 2: (replace (Z.shiftr (S + 7160) 3 + 2147450880) with (SVS + 895) by (let E' := fresh "E'" in pose proof ESVS as E'; unfold id in E'; symmetry; apply (shb_off S); [lia | lia | exact E' | lia | lia])).
  1: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.A_u16.shz_rd SZS 895. 2: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.A_u16.shz_rd SZS 895.
  1: zstep. 2: zstep.
  1: rewrite ?(sxb_small 0) by lia. 2: rewrite ?(sxb_small 0) by lia.
  1: zstep. 2: zstep.
  1: if_false. 2: if_false.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.
  1: (replace (Z.shiftr (S + 7164) 3 + 2147450880) with (SVS + 895) by (let E' := fresh "E'" in pose proof ESVS as E'; unfold id in E'; symmetry; apply (shb_off S); [lia | lia | exact E' | lia | lia])). 2: (replace (Z.shiftr (S + 7164) 3 + 2147450880) with (SVS + 895) by (let E' := fresh "E'" in pose proof ESVS as E'; unfold id in E'; symmetry; apply (shb_off S); [lia | lia | exact E' | lia | lia])).
  1: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.A_u16.shz_rd SZS 895. 2: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.A_u16.shz_rd SZS 895.
  1: zstep. 2: zstep.
  1: rewrite ?(sxb_small 0) by lia. 2: rewrite ?(sxb_small 0) by lia.
  1: zstep. 2: zstep.
  1: if_false. 2: if_false.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.
  1: unfold id in SST. 1: unfold id in SPV.
  1: retr1 TI MUT WMT. 1: retr1 TOZS MUT WMT. 1: retr1 ADW MUT WMT. 1: retr1 FR MUT WMT. 1: retr1 RQW MUT WMT. 1: retr1 RQB MUT WMT. 1: retr1 WIN MUT WMT. 1: retr8 SZP MUT WMT. 1: retr8 SZ0 MUT WMT. 1: clear MUT WMT.
  1: let T := type of SM in change (id T) in SM. 1: let T := type of SST in change (id T) in SST. 1: let T := type of SPV in change (id T) in SPV.
  2: unfold id in SST. 2: unfold id in SPV.
  2: retr1 TI MUT WMT. 2: retr1 TOZS MUT WMT. 2: retr1 ADW MUT WMT. 2: retr1 FR MUT WMT. 2: retr1 RQW MUT WMT. 2: retr1 RQB MUT WMT. 2: retr1 WIN MUT WMT. 2: retr8 SZP MUT WMT. 2: retr8 SZ0 MUT WMT. 2: clear MUT WMT.
  2: let T := type of SM in change (id T) in SM. 2: let T := type of SST in change (id T) in SST. 2: let T := type of SPV in change (id T) in SPV.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.
  1: zstep. 2: zstep.
  1: release_frame FR ST sp. 2: release_frame FR ST sp.
  1: zstep. 2: zstep.
  1: apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. 2: apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
  all: replace (sp - 144 + 144) with sp by lia.
  all: lazymatch goal with |- _ (MS _ _ _ _ _ ?mf _) =>
    assert (SZ0f : stk_shz0 psegsAUS mf (sp - 144) 4096)
      by (unfold stk_shz0, shz0; rewrite N512; unfold id in ESSTK; rewrite <- ESSTK; exact SZ0);
    assert (SZPf : shz0 psegsAUS mf pv 112)
      by (unfold shz0; rewrite (nshz_al pv 112 PV8 ltac:(clear - PV0; lia) eq_refl eq_refl); change (Z.to_nat (112 / 8)) with 14%nat;
          unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP);
    assert (SZSf : shz0 psegsAUS mf S 7176)
      by (unfold shz0; rewrite (nshz_al S 7176 S8 ltac:(clear - S0; lia) eq_refl eq_refl); change (Z.to_nat (7176 / 8)) with 897%nat;
          unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS);
    assert (RTf : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA mf)
      by (apply (rt_cellsA_eq_on m mf RT); intros xx Hxx; apply MU; cbn [outside];
          unhide PVM; unhide SM; repeat split; try exact I; clear - Hxx PI LI LO SKB1 S0 SI; lia);
    assert (TOZSf : rw_cells psegsAUS mf (pv + 40) [CB 16 (repeat (Z_to_bv 8 0) 16); C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 zah);
                                                 C8 (Z_to_bv 64 zfh); C8 (Z_to_bv 64 opq); C4 (Z_to_bv 64 0)])
      by (eapply z16_cells; [| | exact TOZS]; first [reflexivity | vm_compute; reflexivity])
  end.
  all: eapply K; [exact MU | exact WM | exact MI | exact RTf | exact ST | exact SZ0f | ].
  all: refine (conj TI (conj TOZSf (conj ADW (conj SZPf (conj _ (conj RQW (conj RQB (conj WIN SZSf)))))))).
  all: refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))); assumption.
Qed.

Lemma airA_fr_ok : airA_fr.
Proof.
  unfold airA_fr.
  intros RNG F fc sp lo pv S Q m tin tout msg zah zfh opq dt adl mode last wrap hd fl dm tot head hold bits lc dc nx sane back
    rqw rqb wb wsz whv wnx W
    x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    GEO FP ST MI RT CELLS VALS ZF2 NEQ WNZ K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & S0 & S8 & SM & SST & SI & SPV & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  destruct CELLS as (TI & TOZS & AD & SZP & AW & S0C & RQW & RQB & WIN & SZS).
  destruct S0C as (SB1 & SB2 & SB3 & SB4 & SB5 & SB6 & SB7).
  destruct VALS as (ZA & ZF & TI0 & TO0 & MS0 & OP0 & AD0 & MR & RQWR & RQBR & WBR & WR).
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in GOT, SHV.
  unfold A_IR, A_IR_RA_ZF, A_IR_K, airA_frame, airA_cells, airk_state0 in *.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in *. unfold HIGHMEM_LO in SPL.
  unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 7176 <= 2 ^ 47) by (clear - S0 SM; lia).
  unfold shz0 in SZP, SZS. rewrite (nshz_al pv 112 PV8 ltac:(clear - PV0; lia) eq_refl eq_refl) in SZP.
  rewrite (nshz_al S 7176 S8 ltac:(clear - S0; lia) eq_refl eq_refl) in SZS.
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (7176 / 8)) with 897%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS |- *. unfold SHB in SZP, SZS, RPVS, RSS, SHV |- *.
  change (7176 / 8) with 897 in RSS.
  assert (SPS : 0 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= sp - 4240)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SSS : 0 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 897 <= sp - 4240)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  pose proof (munch_refl [(sp - 144, sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.

  pose proof (land7_mod8 pv ltac:(lia) PV8) as PV7. pose proof (land7_mod8 S ltac:(lia) S8) as S7.

  zstep. carve_frame 144%nat ST.
  hide TI. hide TOZS. hide AD. hide RQW. hide RQB. hide WIN. hide SB1. hide SB2. hide SB3. hide SB4. hide SB5. hide SB6. hide SB7.
  hide SZP. hide SZS.
  hide PVM. hide SM. hide PVA. hide SST. hide SPV.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  unhide PVM. unhide SM. unhide PVA. unhide SST. unhide SPV.
  retr1 TI MU WM. retr1 TOZS MU WM. retr1 AD MU WM. retr1 RQW MU WM. retr1 RQB MU WM. retr1 WIN MU WM.
  retr1 SB1 MU WM. retr1 SB2 MU WM. retr1 SB3 MU WM. retr1 SB4 MU WM. retr1 SB5 MU WM. retr1 SB6 MU WM. retr1 SB7 MU WM.
  retr8 SZP MU WM. retr8 SZS MU WM.
  hide PVM. hide SM. hide PVA. hide SST. hide SPV.
  zstep. zstep. brF_f K0. clear K0.
  zstep. zstep. brF_f KTa. clear KTa.

  zstep. zstep. zstep. zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 64) 8. sh_rd SZP 8.
  clear GOT SHV.
  zstep. zstep. if_false. zstep. zstep. brF_f K1. clear K1.

  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 72) 9. sh_rd SZP 9.
  zstep. zstep. if_false. zstep. zstep. brF_f K2. clear K2.

  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 56) 7. sh_rd SZP 7.
  zstep. zstep. if_false. zstep. zstep. brF_f K3. clear K3.

  zstep. zstep. brF_f KTb. clear KTb.

  zstep. zstep. replace (Z.shiftr S 3 + 2147450880) with (SVS + 0) by (unfold id in ESVS; rewrite ESVS; lia).
  sh_rd SZS 0. zstep. zstep. if_false. zstep. zstep. brF_f K4. clear K4.

  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 8) 1. sh_rd SZS 1. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false.
  zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite (mode_chk mode) by lia. brF_f K5. clear K5.

  zstep. zstep. if_false. zstep.
  zstep. brF_f KTc. clear KTc. zstep. zstep. brF_f KTd. clear KTd.

  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 68) 8. sh_rd SZS 8. zstep. rewrite ?(sxb_small 0) by lia.
  zstep. if_false.

  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 64) 8. zstep. rewrite ?(sxb_small 0) by lia.
  zstep. rewrite (sx32_small wb) by lia. zstep. if_false. zstep. rewrite (sx32_small rqb) by lia.
  zstep. brF_f KQ. clear KQ.

  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 88) 11. sh_rd SZS 11. zstep. zstep. if_false.
  zstep. zstep. brF_f KW. clear KW.

  sh_rd SZP 9. zstep. zstep. if_false.

  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
    pose proof (munch_refl [(sp - 144, sp)] mc) as MUS; pose proof (wmono_refl psegsAUS mc) as WMS end.
  clear_rds.
  hide TI. hide TOZS. hide AD. hide RQW. hide RQB. hide WIN. hide SB1. hide SB2. hide SB3. hide SB4. hide SB5. hide SB6. hide SB7.
  hide SZP. hide SZS.
  unhide PVM. unhide SM. unhide PVA. unhide SST. unhide SPV.
  zstep. zstep. zstep. zstep. zstep.
  retr1 TI MUS WMS. retr1 TOZS MUS WMS. retr1 AD MUS WMS. retr1 RQW MUS WMS. retr1 RQB MUS WMS. retr1 WIN MUS WMS.
  retr1 SB1 MUS WMS. retr1 SB2 MUS WMS. retr1 SB3 MUS WMS. retr1 SB4 MUS WMS. retr1 SB5 MUS WMS. retr1 SB6 MUS WMS. retr1 SB7 MUS WMS.
  retr8 SZP MUS WMS. retr8 SZS MUS WMS. clear MUS WMS.
  hide PVM. hide SM. hide PVA. hide SST. hide SPV.

  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 80) 10. sh_rd SZP 10. zstep. zstep. if_false.
  zstep. zstep. zstep.
  rewrite ret_pc_even by lia.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (SZPf : shz0 psegsAUS mm pv 112)
      by (unfold shz0; rewrite (nshz_al pv 112 PV8 ltac:(clear - PV0; lia) eq_refl eq_refl); change (Z.to_nat (112 / 8)) with 14%nat;
          unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP);
    assert (SZSf : shz0 psegsAUS mm S 7176)
      by (unfold shz0; rewrite (nshz_al S 7176 S8 ltac:(clear - S0; lia) eq_refl eq_refl); change (Z.to_nat (7176 / 8)) with 897%nat;
          unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS);
    assert (RT1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA mm)
      by (apply (rt_cellsA_eq_on m mm RT); intros xx Hxx; apply MU; cbn [outside]; repeat split; try exact I; lia);
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_uwbodyFS.asan_win_wmono m mm (pv + 40) 16 AW WM) as AWf
  end.
  sh_back ESVP SVP pv (pv + 64) 8. sh_back ESVP SVP pv (pv + 72) 9. sh_back ESVP SVP pv (pv + 56) 7.
  sh_back ESVS SVS S (S + 64) 8. sh_back ESVS SVS S (S + 88) 11.

  assert (E68 : shadow_of (S + 68) = shadow_of (S + 64))
    by (unfold shadow_of; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  rewrite E68 in K.

  replace (Z_to_bv 64 (-16180)) with (Z_to_bv 64 18446744073709535436) by (apply bv_eq; vm_compute; reflexivity).
  eapply K; [exact MU | exact WM | exact MI | exact RT1 | exact ST | exact FR | ].
  refine (conj TI (conj TOZS (conj AD (conj SZPf (conj AWf (conj _ (conj RQW (conj RQB (conj WIN SZSf))))))))).
  refine (conj SB1 (conj SB2 (conj SB3 (conj SB4 (conj SB5 (conj SB6 SB7)))))).
Qed.

Lemma airA_ok : airA.
Proof.
  unfold airA.
  intros MSETF RNG F fc sp lo pv S Q m tin tout msg zah zfh opq dt adl mode last wrap hd fl dm tot head hold bits lc dc nx
    sane back rqw rqb wb wsz whv wnx W
    x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    GEO FP ST MI RT SZ0 WSR CELLS VALS DISJ K.
  clear MSETF WSR.
  pose proof GEO as GEO0. pose proof FP as FP0.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & S0 & S8 & SM & SST & SI & SPV & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  destruct CELLS as (TI & TOZS & AD & SZP & AW & S0C & RQW & RQB & WIN & SZS).
  destruct S0C as (SB1 & SB2 & SB3 & SB4 & SB5 & SB6 & SB7).
  destruct VALS as (ZA & ZF & TI0 & TO0 & MS0 & OP0 & AD0 & MR & RQWR & RQBR & WBR & WR).
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in GOT, SHV.
  unfold A_IR in *.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in *. unfold HIGHMEM_LO in SPL.

  destruct (shStkF 144 sp ltac:(lia) ltac:(lia) SP16 ltac:(lia) SPH) as (NSTK & ESTK & SKB1 & SKB2).
  assert (N512 : nshz (sp - 144 - 4096) 4096 = 512%nat) by lia.
  unfold stk_shz0, shz0 in SZ0. rewrite N512 in SZ0.
  pose proof (sh_apart_stkF 144 pv 112 sp ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) SP16 ltac:(lia)
                ltac:(clear - PVA LO; lia)) as SHPK.
  pose proof (sh_apart_stkF 144 S 7176 sp ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) SP16 ltac:(lia)
                ltac:(clear - SST LO; lia)) as SHSK.
  rewrite (nshz_al pv 112 PV8 ltac:(clear - PV0; lia) eq_refl eq_refl) in SHPK.
  rewrite (nshz_al S 7176 S8 ltac:(clear - S0; lia) eq_refl eq_refl) in SHSK.
  change (Z.of_nat (Z.to_nat (112 / 8))) with 14 in SHPK. change (Z.of_nat (Z.to_nat (7176 / 8))) with 897 in SHSK.
  set (SSTK := shadow_of (sp - 144 - 4096)) in *.
  assert (ESSTK : id (SSTK = shadow_of (sp - 144 - 4096))) by reflexivity. clearbody SSTK.
  rewrite ESTK in K.
  unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 7176 <= 2 ^ 47) by (clear - S0 SM; lia).
  unfold shz0 in SZP, SZS. rewrite (nshz_al pv 112 PV8 ltac:(clear - PV0; lia) eq_refl eq_refl) in SZP.
  rewrite (nshz_al S 7176 S8 ltac:(clear - S0; lia) eq_refl eq_refl) in SZS.
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (7176 / 8)) with 897%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS, SHPK, SHSK |- *. unfold SHB in SZP, SZS, RPVS, RSS, SHPK, SHSK, SHV |- *.
  change (7176 / 8) with 897 in RSS.
  assert (SPS : 0 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= sp - 4240)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SSS : 0 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 897 <= sp - 4240)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).

  assert (SVPB : 2147450880 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= 17594333495296)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SVSB : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 897 <= 17594333495296)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897) by (rewrite repeat_length; reflexivity).
  assert (HN512 : Z.of_nat (length (repeat (Z_to_bv 8 0) 512)) = 512) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  pose proof (munch_refl [(sp - 144 - 4096, sp); (SSTK, SSTK + 512); (pv + 16, pv + 24); (pv + 40, pv + 56);
                          (pv + 88, pv + 92); (pv + 96, pv + 104); (S + 8, S + 20); (S + 24, S + 36);
                          (S + 48, S + 64); (S + 68, S + 84); (S + 96, S + 108); (S + 120, S + 136);
                          (S + 160, S + 168); (S + 7160, S + 7168)] m) as MU.
  pose proof (wmono_refl psegsAUS m) as WM.

  pose proof (land7_mod8 pv ltac:(lia) PV8) as PV7. pose proof (land7_mod8 S ltac:(lia) S8) as S7.
  hide SHPK. hide SHSK.

  pose proof (munch_refl [(sp - 144, sp)] m) as MUF. pose proof (wmono_refl psegsAUS m) as WMF.

  zstep. carve_frame 144%nat ST.
  hide TI. hide TOZS. hide AD. hide RQW. hide RQB. hide WIN. hide SB1. hide SB2. hide SB3. hide SB4. hide SB5. hide SB6. hide SB7.
  hide SZP. hide SZS. hide SZ0.
  hide PVM. hide SM. hide PVA. hide SST. hide SPV.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  unhide PVM. unhide SM. unhide PVA. unhide SST. unhide SPV.
  retr1 TI MUF WMF. retr1 TOZS MUF WMF. retr1 AD MUF WMF. retr1 RQW MUF WMF. retr1 RQB MUF WMF. retr1 WIN MUF WMF.
  retr1 SB1 MUF WMF. retr1 SB2 MUF WMF. retr1 SB3 MUF WMF. retr1 SB4 MUF WMF. retr1 SB5 MUF WMF. retr1 SB6 MUF WMF. retr1 SB7 MUF WMF.
  retr8 SZP MUF WMF. retr8 SZS MUF WMF. retr8 SZ0 MUF WMF.
  clear MUF WMF.
  hide PVM. hide SM. hide PVA. hide SST. hide SPV.
  zstep. zstep. brF_f K0. clear K0.
  zstep. zstep. brF_f KTa. clear KTa.

  zstep. zstep. zstep. zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 64) 8. sh_rd SZP 8.
  clear GOT SHV.
  zstep. zstep. if_false. zstep. zstep. brF_f K1. clear K1.
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 72) 9. sh_rd SZP 9.
  zstep. zstep. if_false. zstep. zstep. brF_f K2. clear K2.
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 56) 7. sh_rd SZP 7.
  zstep. zstep. if_false. zstep. zstep. brF_f K3. clear K3.
  zstep. zstep. brF_f KTb. clear KTb.
  zstep. zstep. replace (Z.shiftr S 3 + 2147450880) with (SVS + 0) by (unfold id in ESVS; rewrite ESVS; lia).
  sh_rd SZS 0. zstep. zstep. if_false. zstep. zstep. brF_f K4. clear K4.
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 8) 1. sh_rd SZS 1. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false.
  zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite (mode_chk mode) by lia. brF_f K5. clear K5.

  zstep. zstep. if_false. zstep.
  zstep. brF_f KTc. clear KTc. zstep. zstep. brF_f KTd. clear KTd.

  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 68) 8. sh_rd SZS 8. zstep. rewrite ?(sxb_small 0) by lia.
  zstep. if_false.

  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 64) 8. zstep. rewrite ?(sxb_small 0) by lia.
  zstep. rewrite (sx32_small wb) by lia. zstep. if_false. zstep. rewrite (sx32_small rqb) by lia.
  zstep.
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:KQ; zify_cond KQ end.

  2: assert (W0 : W = 0) by (destruct DISJ as [DD|DD]; [exfalso; lia| exact DD]). 2: zstep. 2: zstep. 2: zstep.
  2: sh_atx ESVS SVS S (S + 88) 11. 2: sh_rd SZS 11. 2: zstep. 2: zstep. 2: if_false. 2: zstep. 2: zstep. 2: brF_t KW.
  2: clear KW. 2: sh_rd SZS 8. 2: zstep. 2: rewrite ?(sxb_small 0) by lia. 2: zstep. 2: if_false. 2: zstep.
  2: rewrite ?(sxb_small 0) by lia. 2: zstep. 2: rewrite (sx32_small rqb) by lia. 2: zstep. 2: if_false. 2: unhide SM.
  2: unhide SST. 2: unhide SPV. 2: zstep. 2: hide SM. 2: hide SST. 2: hide SPV.

  1: (assert (EWB : wb = rqb) by lia; subst wb).

  all: replace (sp + -144) with (sp - 144) in * by lia.
  all: sh_back ESVP SVP pv (pv + 64) 8; sh_back ESVP SVP pv (pv + 72) 9; sh_back ESVP SVP pv (pv + 56) 7.

  all: replace (Z_to_bv 64 (-16180)) with (Z_to_bv 64 18446744073709535436) by (apply bv_eq; vm_compute; reflexivity).
  all: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (SZPf : shz0 psegsAUS mm pv 112)
      by (unfold shz0; rewrite (nshz_al pv 112 PV8 ltac:(clear - PV0; lia) eq_refl eq_refl); change (Z.to_nat (112 / 8)) with 14%nat;
          unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP);
    assert (SZSf : shz0 psegsAUS mm S 7176)
      by (unfold shz0; rewrite (nshz_al S 7176 S8 ltac:(clear - S0; lia) eq_refl eq_refl); change (Z.to_nat (7176 / 8)) with 897%nat;
          unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS);
    assert (RT1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA mm)
      by (apply (rt_cellsA_eq_on m mm RT); intros xx Hxx; apply MU; cbn [outside];
          unhide PVM; unhide SM; repeat split; try exact I; clear - Hxx PI LI LO SKB1 S0 SI; lia);
    assert (SZ0f : stk_shz0 psegsAUS mm (sp - 144) 4096)
      by (unfold stk_shz0, shz0; rewrite N512; unfold id in ESSTK; rewrite <- ESSTK; exact SZ0);
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_uwbodyFS.asan_win_wmono m mm (pv + 40) 16 AW WM) as AWf
  end.
  all: eapply (airA_tail_ok RNG F fc sp lo pv S Q _ _ tin tout msg zah zfh opq dt adl mode last wrap hd fl dm tot head
                 hold bits lc dc nx sane back rqw rqb wsz whv wnx W);
    [ exact GEO0 | exact FP0 | exact ST | exact MI | exact RT1 | exact SZ0f | exact FR
    | refine (conj TI (conj TOZS (conj AD (conj SZPf (conj AWf (conj _ (conj RQW (conj RQB (conj WIN SZSf)))))))));
      refine (conj SB1 (conj SB2 (conj SB3 (conj SB4 (conj SB5 (conj SB6 SB7))))))
    | unfold airA_vals; repeat split; lia
    | ].
  all: intros m' t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 MU' WM' MI' RT' ST'' SZ' C1.
  all: eapply K; [ | exact (wmono_trans psegsAUS _ _ _ WM WM') | exact MI' | exact RT' | exact ST'' | exact SZ' | exact C1 ].
  all: eapply munch_trans; [exact MU|]; eapply munch_weaken; [| exact MU'];
       unfold sub_fp; intros xx Hxx; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK; cbn [outside] in *;
       destruct Hxx as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & _);
       unfold id in ESSTK; repeat split; try exact I;
       clear - H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 ESSTK ESTK; lia.
Qed.

Lemma airA_zf_ok : airA_zf.
Proof.
  unfold airA_zf.
  intros MSETF RNG F fc sp lo pv S Q m tin tout msg zah zfh opq dt adl mode last wrap hd fl dm tot head hold bits lc dc
    nx sane back rqw rqb wb wsz whv wnx W
    x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31
    GEO FP ST MI RT SZ0 WSR FR CELLS VALS K.
  clear MSETF WSR.
  pose proof GEO as GEO0. pose proof FP as FP0.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & S0 & S8 & SM & SST & SI & SPV & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  destruct CELLS as (TI & TOZS & AD & SZP & AW & S0C & RQW & RQB & WIN & SZS).
  destruct S0C as (SB1 & SB2 & SB3 & SB4 & SB5 & SB6 & SB7).
  destruct VALS as (ZA & ZF & TI0 & TO0 & MS0 & OP0 & AD0 & MR & RQWR & RQBR & WBR & WR).
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in GOT, SHV.
  unfold A_IR, A_IR_RA_ZF, A_IR_K, airA_frame in *.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in *. unfold HIGHMEM_LO in SPL.
  destruct (shStkF 144 sp ltac:(lia) ltac:(lia) SP16 ltac:(lia) SPH) as (NSTK & ESTK & SKB1 & SKB2).
  assert (N512 : nshz (sp - 144 - 4096) 4096 = 512%nat) by lia.
  unfold stk_shz0, shz0 in SZ0. rewrite N512 in SZ0.
  pose proof (sh_apart_stkF 144 pv 112 sp ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) SP16 ltac:(lia)
                ltac:(clear - PVA LO; lia)) as SHPK.
  pose proof (sh_apart_stkF 144 S 7176 sp ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) SP16 ltac:(lia)
                ltac:(clear - SST LO; lia)) as SHSK.
  rewrite (nshz_al pv 112 PV8 ltac:(clear - PV0; lia) eq_refl eq_refl) in SHPK.
  rewrite (nshz_al S 7176 S8 ltac:(clear - S0; lia) eq_refl eq_refl) in SHSK.
  change (Z.of_nat (Z.to_nat (112 / 8))) with 14 in SHPK. change (Z.of_nat (Z.to_nat (7176 / 8))) with 897 in SHSK.
  set (SSTK := shadow_of (sp - 144 - 4096)) in *.
  assert (ESSTK : id (SSTK = shadow_of (sp - 144 - 4096))) by reflexivity. clearbody SSTK.
  rewrite ESTK in K.
  unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 7176 <= 2 ^ 47) by (clear - S0 SM; lia).
  unfold shz0 in SZP, SZS. rewrite (nshz_al pv 112 PV8 ltac:(clear - PV0; lia) eq_refl eq_refl) in SZP.
  rewrite (nshz_al S 7176 S8 ltac:(clear - S0; lia) eq_refl eq_refl) in SZS.
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (7176 / 8)) with 897%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS, SHPK, SHSK, FR |- *.
  unfold SHB in SZP, SZS, RPVS, RSS, SHPK, SHSK, SHV, FR |- *.
  clear GOT SHV.
  change (7176 / 8) with 897 in RSS.

  assert (SVPB : 2147450880 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= 17594333495296)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SVSB : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 897 <= 17594333495296)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SPS : 0 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= sp - 4240)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SSS : 0 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 897 <= sp - 4240)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897) by (rewrite repeat_length; reflexivity).
  assert (HN512 : Z.of_nat (length (repeat (Z_to_bv 8 0) 512)) = 512) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.

  sh_atx ESVP SVP pv (pv + 64) 8. sh_atx ESVP SVP pv (pv + 72) 9. sh_atx ESVP SVP pv (pv + 56) 7.
  sh_atx ESVS SVS S (S + 64) 8.
  pose proof (munch_refl [(sp - 144 - 4096, sp); (SSTK, SSTK + 512); (pv + 16, pv + 24); (pv + 40, pv + 56);
                          (pv + 88, pv + 92); (pv + 96, pv + 104); (S + 8, S + 20); (S + 24, S + 36);
                          (S + 48, S + 64); (S + 68, S + 84); (S + 88, S + 108); (S + 120, S + 136);
                          (S + 160, S + 168); (S + 7160, S + 7168)] m) as MU.
  pose proof (wmono_refl psegsAUS m) as WM.
  hide SHPK. hide SHSK.
  hide PVM. hide SM. hide PVA. hide SST. hide SPV.

  zstep. sh_atx ESVS SVS S (S + 88) 11. sh_rd SZS 11. zstep. zstep. if_false.

  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
    pose proof (munch_refl [(S + 88, S + 96); (S + 68, S + 72)] mc) as MUZ; pose proof (wmono_refl psegsAUS mc) as WMZ end.
  clear_rds.
  hide TI. hide TOZS. hide AD. hide SZP. hide SZ0.
  zstep. unhide SM. unhide SST. unhide SPV. zstep. hide SM. hide SST. hide SPV.

  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 68) 8.

  sh_rd SZS 8. zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false. zstep. rewrite ?(sxb_small 0) by lia.
  zstep. rewrite (sx32_small rqb) by lia. zstep. if_false.
  unhide SM. unhide SST. unhide SPV. zstep.
  unhide PVM. unhide PVA.
  retr1 TI MUZ WMZ. retr1 TOZS MUZ WMZ. retr1 AD MUZ WMZ. retr8 SZP MUZ WMZ. retr8 SZ0 MUZ WMZ. clear MUZ WMZ.
  hide PVM. hide PVA.
  hide SM. hide SST. hide SPV.

  lazymatch type of FR with
  | rw_cells _ ?mm ?A (?c1 :: ?c2 :: ?c3 :: ?c4 :: ?c5 :: ?post) =>
      pose proof (rw_cells_merge psegsAUS mm A [] [c1; c2; c3; c4; c5] post FR) as FRm;
      cbn [app cells_size csize Nat.add] in FRm
  end.
  sh_back ESVP SVP pv (pv + 64) 8. sh_back ESVP SVP pv (pv + 72) 9. sh_back ESVP SVP pv (pv + 56) 7.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (SZPf : shz0 psegsAUS mm pv 112)
      by (unfold shz0; rewrite (nshz_al pv 112 PV8 ltac:(clear - PV0; lia) eq_refl eq_refl); change (Z.to_nat (112 / 8)) with 14%nat;
          unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP);
    assert (SZSf : shz0 psegsAUS mm S 7176)
      by (unfold shz0; rewrite (nshz_al S 7176 S8 ltac:(clear - S0; lia) eq_refl eq_refl); change (Z.to_nat (7176 / 8)) with 897%nat;
          unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS);
    assert (RT1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA mm)
      by (apply (rt_cellsA_eq_on m mm RT); intros xx Hxx; apply MU; cbn [outside];
          unhide PVM; unhide SM; repeat split; try exact I; clear - Hxx PI LI LO SKB1 S0 SI; lia);
    assert (SZ0f : stk_shz0 psegsAUS mm (sp - 144) 4096)
      by (unfold stk_shz0, shz0; rewrite N512; unfold id in ESSTK; rewrite <- ESSTK; exact SZ0);
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_uwbodyFS.asan_win_wmono m mm (pv + 40) 16 AW WM) as AWf
  end.
  eapply (airA_tail_ok RNG F fc sp lo pv S Q _ _ tin tout msg zah zfh opq dt adl mode last wrap hd fl dm tot head
            hold bits lc dc nx sane back rqw rqb wsz whv wnx 0);
    [ exact GEO0 | exact FP0 | exact ST | exact MI | exact RT1 | exact SZ0f | exact FRm
    | refine (conj TI (conj TOZS (conj AD (conj SZPf (conj AWf (conj _ (conj RQW (conj RQB (conj WIN SZSf)))))))));
      refine (conj SB1 (conj SB2 (conj SB3 (conj SB4 (conj SB5 (conj SB6 SB7))))))
    | unfold airA_vals; repeat split; lia
    | ].
  intros m' t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 MU' WM' MI' RT' ST'' SZ' C1.
  eapply K; [ | exact (wmono_trans psegsAUS _ _ _ WM WM') | exact MI' | exact RT' | exact ST'' | exact SZ' | exact C1 ].
  eapply munch_trans; [exact MU|]. eapply munch_weaken; [| exact MU'].
  unfold sub_fp. intros xx Hxx. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK. cbn [outside] in *.
  destruct Hxx as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & _).
  unfold id in ESSTK. repeat split; try exact I.
  all: clear - H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 ESSTK ESTK; lia.
Qed.
End Walk.
