(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface InflateState Inflate InflateCarDef InflateCarrier.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require AsanCalleeR6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_sitesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ZLiftSplitA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_ir2StmtS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_i2StmtS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_irStmtS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_irkStmtS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_iinitStmtS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_i2FS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_ir2W. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookFWS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_i2ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_initRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiInitCellA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_i2wStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_i2wKitA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_i2wKeepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_i2wSrepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmKeepKitSAU.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

Local Ltac uncons H C a :=
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_initRepA.rw_cells_cons2A in H; destruct H as (C & H);
  cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.csize Z.of_nat Pos.of_succ_nat Pos.succ] in H;
  match type of H with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells _ _ ?x _ => first [constr_eq x a | replace x with a in H by ring | replace x with a in H by (clear; lia)
                   | replace x with a in H by lia] end.
Local Ltac w8 C := let H := fresh in pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.CellBridge.rw_cells_C8_cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS _ _ _ C) as H;
                   rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit in H by lia; exact H.
Local Ltac w4 C v := let H := fresh in pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.CellBridge.rw_cells_C4_cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS _ _ _ C) as H;
                     rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit in H by lia;
                     apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_initRepA.cell_eqm32A _ _ _ v H); reflexivity.
Local Ltac w4n C v := let H := fresh in pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.CellBridge.rw_cells_C4_cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS _ _ _ C) as H;
                      apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_initRepA.cell_eqm32A _ _ _ v H); reflexivity.
Local Ltac jzZ JZ AG o n := apply (JZ o n); [reflexivity| lia| lia| lia| lia| lia
                                        | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx; apply AG; lia].

Lemma init_rep2zA : forall (mb m' : word -> option byte) S pv b (g : Z -> Z) (iwr iw : Z),
  0 <= iwr < 2^31 -> 0 <= iw < 2^31 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS mb S (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.ai2_zstate pv) ->
  (forall x, S + 36 <= x < S + 48 \/ S + 108 <= x < S + 120 \/ S + 136 <= x < S + 160 \/ S + 168 <= x < S + 7160
             \/ S + 7168 <= x < S + 7176 -> m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa x) = mb (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa x)) ->
  0 <= S -> S + 7176 <= 2^64 -> 0 <= pv < 2^64 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irkStmtS.airk_state1 m' pv S iwr ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' (S + 20) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 iwr)] ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' (S + 64) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 iw); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 iw); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 0); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 0);
                              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 0)] ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' (S + 88) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 0)] ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S.ISLayout.isl_scalars OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.LENFIX_A OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.DISTFIX_A m' S (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S.ISLayout.ISP pv 0)
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iset_head (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2ModelA.init_st2A g b iwr iw) 0)
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m'
       (S + 168) 2 2 320 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_lens (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2ModelA.init_st2A g b iwr iw)))
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m'
       (S + 808) 2 2 288 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_work (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2ModelA.init_st2A g b iwr iw)))
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m'
       (S + 1384) 4 4 1444 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_codes (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2ModelA.init_st2A g b iwr iw)))
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.isk_rangesA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2ModelA.init_st2A g b iwr iw).
Proof.
  intros mb m' S pv b g iwr iw IWRR IWR B AG S0 SH PVR K1 C20 K64 W88.

  assert (JZ : forall (o n f : Z) (w : nat),
            cell_at (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.ai2_zstate pv) (Z.to_nat o)
              = Some (CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))) ->
            0 <= o -> 0 <= n -> o <= f -> f + Z.of_nat w <= o + n -> o + n <= 7176 ->
            (forall x, S + f <= x < S + f + Z.of_nat w -> m' (Mem.wa x) = mb (Mem.wa x)) ->
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell psegsAUS m' (S + f) w 0).
  { intros o n f w C O0 N0 F0 F1 F2 Ag.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_initRepA.cell_agreeA; [| exact Ag| lia| lia].
    replace (S + f) with (S + Z.of_nat (Z.to_nat o + Z.to_nat (f - o))) by lia.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_initRepA.zpiece_cellA mb S _ (Z.to_nat o) (Z.to_nat n)
              (Z.to_nat (f - o)) w B C); [lia| exact S0| lia]. }

  destruct K1 as (K0 & K24 & K48 & K96 & K120 & K160 & K7160).
  uncons K0 c0 (S + 8). uncons K0 c8 (S + 12). uncons K0 c12 (S + 16).
  uncons K24 c24 (S + 28). uncons K24 c28 (S + 32).
  uncons K48 c48 (S + 56).
  uncons K96 c96 (S + 104).
  uncons K120 c120 (S + 128).
  uncons K7160 c7160 (S + 7164).
  uncons K64 c64 (S + 68). uncons K64 c68 (S + 72). uncons K64 c72 (S + 76). uncons K64 c76 (S + 80).
  rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_initRepA.init_st2A_eq.
  split; [|split; [|split; [|split]]].
  -
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_initRepA.ist2A. cbn.
    split; [rewrite Z.add_0_r; w8 c0|].
    split; [w4 c8 HEAD|]. split; [w4 c12 0|]. split; [w4 K0 iwr|]. split; [w4 c24 0|].
    split; [w4n c28 (-1)|]. split; [w4 K24 32768|].
    split; [jzZ JZ AG 24 40|].
    split; [w8 c48|]. split; [w8 K48|]. split; [w4 c68 iw|]. split; [w4 c72 0|].
    split; [w4 c76 0|]. split; [w4 K64 0|]. split; [w8 W88|]. split; [w8 c96|]. split; [w4 K96 0|].
    split; [jzZ JZ AG 72 96|]. split; [jzZ JZ AG 72 96|]. split; [jzZ JZ AG 72 96|].
    split; [rewrite Z.mul_0_r, Z.add_0_r; w8 c120|]. split; [rewrite Z.mul_0_r, Z.add_0_r; w8 K120|].
    split; [jzZ JZ AG 72 96|]. split; [jzZ JZ AG 72 96|]. split; [jzZ JZ AG 72 96|].
    split; [jzZ JZ AG 72 96|]. split; [jzZ JZ AG 72 96|]. split; [jzZ JZ AG 72 96|].
    split; [rewrite Z.mul_0_r, Z.add_0_r; w8 K160|].
    split; [w4 c7160 1|]. split; [w4n K7160 (-1)|].
    split; [jzZ JZ AG 7160 16|].
    split; [w4 C20 iwr|]. split; [w4 c64 iw| exact I].
  -
    intros i Hi. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_initRepA.ist2A; cbn [is_lens].
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_initRepA.arr16_zeroA.
    replace (S + 168 + 2 * i) with (S + (168 + 2 * i)) by lia. jzZ JZ AG 168 640.
  - intros i Hi. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_initRepA.ist2A; cbn [is_work].
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_initRepA.arr16_zeroA.
    replace (S + 808 + 2 * i) with (S + (808 + 2 * i)) by lia. jzZ JZ AG 808 576.
  - intros i Hi. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_initRepA.ist2A; cbn [is_codes].
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_initRepA.arr32_zeroA.
    replace (S + 1384 + 4 * i) with (S + (1384 + 4 * i)) by lia.
    destruct (Z_lt_le_dec i 722) as [HL|HG]; [jzZ JZ AG 1384 2888| jzZ JZ AG 4272 2888].
  -
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.isk_rangesA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_initRepA.ist2A.
    cbn [is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_wbits is_wsize is_whave is_wnext
         is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits is_ncode is_nlen
         is_ndist is_have is_next is_sane is_back is_was is_lens is_work is_codes is_window].
    unfold HEAD, SYNC.
    repeat match goal with |- _ /\ _ => split end; try
      first [ lia
            | intros i Hi; first [rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_initRepA.arr16_zeroA
                                 | rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_initRepA.arr32_zeroA]; lia
            | intros i Hi; rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len_make in Hi; lia
            | intros i Hi; cbn in Hi; lia
            | cbn; lia ].
Qed.

Local Ltac arith_kind T :=
  lazymatch T with
  | @eq Z _ _ => idtac
  | @eq nat _ _ => idtac
  | @eq N _ _ => idtac
  | @eq positive _ _ => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  | le _ _ => idtac
  | lt _ _ => idtac
  | _ /\ _ => idtac
  | _ \/ _ => idtac
  | ~ _ => idtac
  end.
Local Ltac arith_only :=
  let rec go :=
    match goal with
    | H : ?T |- _ =>
        tryif arith_kind T then (revert H; go; intro H)
        else (tryif clear H then go else (revert H; go; intro H))
    | _ => idtac
    end in
  go.

Local Ltac at_addr X := match type of X with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells _ _ ?a _ => match goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells _ _ ?g _ =>
                    replace g with a by lia; exact X end end.

Local Ltac tr3 X m' MU WM := match type of X with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells ?sg _ ?a ?cs =>
  let Y := fresh X "_3" in
  assert (Y : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells sg m' a cs)
    by abstract (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport; [exact X| exact MU| exact WM|
          cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from fst snd OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_size OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
          repeat split; try exact I; lia]) end.
Local Ltac tr4 X m' MU WM := match type of X with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells ?sg _ ?a ?cs =>
  let Y := fresh X "_4" in
  assert (Y : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells sg m' a cs)
    by abstract (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport; [exact X| exact MU| exact WM|
          cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from fst snd OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_size OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK;
          rewrite ?Z.shiftr_div_pow2 by lia; arith_only; Z.div_mod_to_equations; repeat split; try exact I; lia]) end.

Local Ltac tr3s X m' MU WM := match type of X with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells ?sg _ ?a ?cs =>
  let Y := fresh X "_3" in
  assert (Y : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells sg m' a cs)
    by abstract (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport; [exact X| exact MU| exact WM|
          cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from fst snd OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_size OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK;
          rewrite ?Z.shiftr_div_pow2 by lia; arith_only; Z.div_mod_to_equations; repeat split; try exact I; lia]) end.

Local Ltac ung H F a :=
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2wKitA.unglueA in H; destruct H as [F H]; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.csize Z.of_nat Pos.of_succ_nat Pos.succ] in H;
  match type of H with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells _ _ ?x _ => first [constr_eq x a | replace x with a in H by ring | replace x with a in H by (clear; lia)
                   | replace x with a in H by lia] end.

Local Ltac zrecast H := eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Stdio_pure.rw_cells_recast; [exact H| cbn; repeat split; reflexivity| cbn; reflexivity
                                                           | cbn; reflexivity].

Local Ltac gl X := eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2wKitA.glueA; [at_addr X| reflexivity| cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.csize Z.of_nat Pos.of_succ_nat Pos.succ]].

Local Ltac crange b0 Hb0 PB1 PB2 p A :=
  try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK;
  first [ left; left; lia
        | right; left; exists (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p) A (32 + 1 * 7176));
          split; [left; reflexivity| cbn; lia]
        | right; left; exists (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock b0);
          split; [apply in_or_app; right; apply in_or_app; left; apply in_map; exact Hb0| cbn; lia]
        | right; right; left;
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF,
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK;
          rewrite !Z.shiftr_div_pow2 by lia; arith_only; Z.div_mod_to_equations; lia ].

Local Ltac outK := cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside fst snd]; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK;
             rewrite ?Z.shiftr_div_pow2 by lia; arith_only; Z.div_mod_to_equations; repeat split; try exact I; lia.

Local Ltac trH X m' AI PR b0 Hb0 := match type of X with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells ?sg _ ?a ?cs =>
  let Y := fresh X "_5" in
  assert (Y : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells sg m' a cs)
    by (eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2wKitA.hpres_rw_cellsA AI _ _ (fun _ => False)); [let a := fresh in let Ha := fresh in let HC := fresh in
                                                              intros a Ha HC _; exact (PR a Ha HC)| exact X|];
        intros x Hx; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_size OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx;
        split; [right; right; left; exists (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock b0);
                split; [apply in_or_app; left; apply in_map; exact Hb0| cbn; lia]| intros []]) end.

Section I2wA2.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  Hypothesis MSETF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.asan_memset_run6aF.

  Lemma inflateInit2_A_acc :
    forall (L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout),
    forall (RNG : footprint),
    forall (d : DS),
    forall (s : PStateA),
    forall (LB LBL : list ablk3),
    forall (FK : list ablock),
    forall (HA : Z → option Z),
    forall (m : mem),
    forall (ra gp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (lo pv wb : Z),
    forall (HP : AHEAPa L RNG (psa_m s) (map to_ablock (LB ++ LBL) ++ FK) m),
    forall (RV : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok L RESV),
    forall (HCI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.hook_ciA CI),
    forall (LREL : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lbl_relA (d_blocks d) LBL),
    forall (AEF : aef_cells psegsAUS PAEF_BLOCK PAEF_EXT m d),
    forall (SCH : 0 <= d_sched32 d < 2 ^ 32),
    forall (AN0 : 0 <= d_alloc_n d),
    forall (AN1 : d_alloc_n d + 1 < 2 ^ 31),
    forall (CFG : Forall (λ b : Z, 0 <= b < 256) (d_cfg d)),
    forall (IDS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ids_ok (d_blocks d) (d_alloc_n d)),
    forall (MI : mem_inv psegsAUS m),
    forall (RT : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m),
    forall (spZ : Z),
    forall (ST : stk psegsAUS m lo spZ),
    forall (LOA : ATOP + 4096 <= lo),
    forall (LOH : 17594333495296 <= lo),
    forall (LOS : lo + (80 + 8192) <= spZ),
    forall (SPT : spZ <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L),
    forall (SP16 : spZ mod 16 = 0),
    forall (SZ0 : stk_shz0 psegsAUS m spZ (80 + 8192)),
    forall (RA2 : bv_unsigned ra mod 2 = 0),
    forall (FRM0 : frm0 fc),
    forall (U2 : In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.A_HOOK_MRA] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U L)),
    forall (U1 : In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U L)),
    forall (UF : ¬ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_ir2StmtS.ir2_ok wb → In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_PC; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.A_I2_RA_ZF] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U L)),
    forall (VER : bytes_at psegsAUS m A_i2wStmt.A_ZLIB_VERSION_A [Z_to_bv 8 49]),
    forall (vk : Z),
    forall (VSK : u8ro psegsAUS m (shadow_of A_i2wStmt.A_ZLIB_VERSION_A) [Z_to_bv 8 vk]),
    forall (VOK : addr_ok A_i2wStmt.A_ZLIB_VERSION_A vk),
    forall (VKR : 0 <= vk < 256),
    forall (ZS0 : rw_cells psegsAUS m pv [CB 48 (repeat (Z_to_bv 8 0) 48)]),
    forall (ZSW : rw_cells psegsAUS m (pv + 48) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_iinitStmtS.aii_strm 0 0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_fa_zalloc_hook OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_fa_zfree_hook 0)),
    forall (ZS88 : rw_cells psegsAUS m (pv + 88) [CB 24 (repeat (Z_to_bv 8 0) 24)]),
    forall (PV8 : pv mod 8 = 0),
    forall (PV0 : 0 < pv),
    forall (SHZ : shz0 psegsAUS m pv 112),
    forall (PVR : amem_rng pv 112),
    forall (PVI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= pv),
    forall (PVS : pv + 112 <= lo ∨ spZ <= pv),
    forall (b0 : ablk3),
    forall (Hb0 : In b0 (LB ++ LBL)),
    forall (PB1 : b0.1.2 <= pv),
    forall (PB2 : pv + 112 <= b0.1.2 + b0.2),
    forall (FSTK : rng RNG lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L - lo)),
    forall (FSTKS : rng RNG (shadow_of lo) (shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L) - shadow_of lo)),
    forall (FIMG : rng RNG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo)),
    forall (FIMGS : rng RNG (shadow_of OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo) (shadow_of OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi - shadow_of OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo)),
    forall (FPV : rng RNG pv 112),
    forall (FPVS : rng RNG (shadow_of pv) (Z.of_nat (nshz pv 112))),
    forall (WBR : - 2 ^ 31 <= wb < 2 ^ 31),
    forall (AL : 140735332483072 <= ATOP),
    forall (AH : ATOP <= 140737479966720),
    forall (TOP47 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L <= 2 ^ 47),
    forall (FIMG' : rng RNG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo)),
    forall (NZP : Z.of_nat (nshz pv 112) = 14),
    forall (FPVS' : rng RNG (shadow_of pv) 14),
    forall (FVS : rng RNG (shadow_of A_i2wStmt.A_ZLIB_VERSION_A) 1),
    forall (GEO : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.ai2A_geo spZ lo pv),
    forall (FP0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.ai2A_fp RNG spZ pv),
    forall (m1 : mem),
    forall (a5' : word),
    forall (MU1 : munch [(spZ - 80, spZ); (pv + 48, pv + 56)] m m1),
    forall (WM1 : wmono psegsAUS m m1),
    forall (MI1 : mem_inv psegsAUS m1),
    forall (RT1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m1),
    forall (ST1 : stk psegsAUS m1 lo (spZ - 80)),
    forall (FRM1 : rw_cells psegsAUS m1 (spZ - 80) [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]),
    forall (ZSW1 : rw_cells psegsAUS m1 (pv + 48) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_iinitStmtS.aii_strm 0 0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_fa_zalloc_hook OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_fa_zfree_hook 0)),
    forall (SHZ1 : shz0 psegsAUS m1 pv 112),
    forall (HP1 : AHEAPa L RNG (psa_m s) (map to_ablock (LB ++ LBL) ++ FK) m1),
    forall (AEF1 : aef_cells psegsAUS PAEF_BLOCK PAEF_EXT m1 d),
    forall (b : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.blk),
    forall (gr : Z → Z),
    forall (d1 : DS),
    forall (st1 : PStateA),
    forall (RNG1 : footprint),
    forall (FPLE1 : ITreeAU2.fp_le RNG RNG1),
    forall (t0' t1' t2' a1' a2' a3' a4'' a5'' a6'' a7' t3' t4' t5' t6' : word),
    forall (m2 : mem),
    forall (p : aptrA),
    forall (ED1 : d1 = sd_alloc_n (sd_blocks d ([(b, (p, 32 + 1 * 7176))] ++ d_blocks d)) (m32 (d_alloc_n d + 1))),
    forall (EB : b = Z.to_N (d_alloc_n d)),
    forall (A : Z),
    forall (HP2 : AHEAPa L RNG1 (psa_m st1) ([{| OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_kind := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr := A; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size := 32 + 1 * 7176 |}] ++ map to_ablock (LB ++ LBL) ++ FK) m2),
    forall (PSO : psa_so st1 = psa_so s),
    forall (HBLK : ∀ blk : ablock, In blk [{| OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_kind := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr := A; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size := 32 + 1 * 7176 |}] → rw_cells psegsAUS m2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr blk) [C8 (wz (1 * 7176))] ∧ (∃ body : list byte, rw_cells psegsAUS m2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr blk + 32) [CB (Z.to_nat (1 * 7176)) body]) ∧ rng RNG1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr blk) (32 + 1 * 7176) ∧ rng RNG1 (AsanEmbed.shad (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr blk)) (AsanEmbed.shlen (32 + 1 * 7176 + 7))),
    forall (AEF2 : aef_cells psegsAUS PAEF_BLOCK PAEF_EXT m2 d1),
    forall (MI2 : mem_inv psegsAUS m2),
    forall (ST2 : stk psegsAUS m2 lo (spZ - 80)),
    forall (RT2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m2),
    forall (HPR : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.hpresA CI (map to_ablock (LB ++ LBL) ++ FK) (spZ - 80) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.hook_XA m1 m2),
    forall (FRM2 : rw_cells psegsAUS m2 (spZ - 80) [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]),
    forall (FP1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.ai2A_fp RNG1 spZ pv),
    forall (USP : bv_unsigned (wz spZ) = spZ),
    forall (UZA : ret_pc (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.A_I2_RA_ZA) = wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.A_I2_RA_ZA),
    forall (KEEP2 : ∀ a : Z, 0 <= a < 2 ^ 64 → OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FK) spZ a → ¬ A_i2wStmt.i2wX pv a → m2 (wa a) = m (wa a) ∧ (wview psegsAUS m (wa a) ≠ None → wview psegsAUS m2 (wa a) ≠ None)),
    forall (SZ02 : stk_shz0 psegsAUS m2 spZ (80 + 8192)),
    forall (ZS0_2 : rw_cells psegsAUS m2 pv [CB 48 (repeat (Z_to_bv 8 0) 48)]),
    forall (ZSW_2 : rw_cells psegsAUS m2 (pv + 48) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_iinitStmtS.aii_strm 0 0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_fa_zalloc_hook OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_fa_zfree_hook 0)),
    forall (ZS88_2 : rw_cells psegsAUS m2 (pv + 88) [CB 24 (repeat (Z_to_bv 8 0) 24)]),
    forall (HDR : rw_cells psegsAUS m2 A [C8 (wz (1 * 7176))]),
    forall (body : list byte),
    forall (S : Z),
    forall (ES : S = A + 32),
    forall (BODY : rw_cells psegsAUS m2 S [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D7 (Decimal.D6 Decimal.Nil)))))) body]),
    forall (FRB : rng RNG1 A (32 + 1 * 7176)),
    forall (FRBS : rng RNG1 (AsanEmbed.shad A) (AsanEmbed.shlen (32 + 1 * 7176 + 7))),
    forall (NB : 1 <= 32 + 1 * 7176 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AREQMAX),
    forall (ABK : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= A ∧ A + (32 + 1 * 7176) <= 2147446784 ∨ 17594333495296 <= A ∧ A + (32 + 1 * 7176) <= ATOP),
    forall (N0 : 0 <= 32 + 1 * 7176),
    forall (ATP : A + (32 + 1 * 7176) <= ATOP),
    forall (A16 : A mod 16 = 0),
    forall (R1 : rng RNG1 A (32 + 1 * 7176)),
    forall (R2 : rng RNG1 (AsanEmbed.shad A) (AsanEmbed.shlen (32 + 1 * 7176 + 7))),
    forall (ASH : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock_shadow m2 A (32 + 1 * 7176)),
    forall (WRA : wr_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs m2 A (32 + 1 * 7176)),
    forall (CHK : ∃ ch : AsanCtrl.achunk, AsanCtrl.a_live (psa_m st1) !! p = Some ch ∧ AsanCtrl.chunk_size ch = 32 + 1 * 7176 ∧ (AsanCtrl.is_primary (32 + 1 * 7176) = false → A = AsanCtrl.chunk_user_beg ch)),
    forall (RRG : ∃ RLO RHI : Z, RLO mod 4096 = 0 ∧ RHI mod 4096 = 0 ∧ RLO + 64 <= A ∧ A + (32 + 1 * 7176) + 64 <= RHI ∧ rng RNG1 (AsanEmbed.shad RLO) (AsanEmbed.shlen (RHI - RLO)) ∧ wr_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs m2 (AsanEmbed.shad RLO) (AsanEmbed.shlen (RHI - RLO))),
    forall (APV : pv + 112 <= A ∨ A + 7208 <= pv),
    forall (LBODY : length body = Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D7 (Decimal.D6 Decimal.Nil)))))),
    forall (PVR' : 0 <= pv ∧ pv + 112 <= 2147450880 ∨ 17594333495296 <= pv ∧ pv + 112 <= 2 ^ 47),
    forall (SHS : shz0 psegsAUS m2 S 7176),
    forall (SHZ2 : shz0 psegsAUS m2 pv 112),
    forall (AWS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m2 S 7176),
    forall (WSS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG1 S 7176),
    forall (STA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.ai2A_state RNG1 spZ pv S),
    forall (SZH2 : stk_shz0 psegsAUS m2 (spZ - 80) (144 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK)),
    forall (BLK0 : ∃ RLO RHI : Z, RLO mod 4096 = 0 ∧ RHI mod 4096 = 0 ∧ RLO + 64 <= b0.1.2 ∧ b0.1.2 + b0.2 + 64 <= RHI ∧ rng RNG1 (AsanEmbed.shad RLO) (AsanEmbed.shlen (RHI - RLO)) ∧ wr_at psegsAUS m2 (AsanEmbed.shad RLO) (AsanEmbed.shlen (RHI - RLO))),
    forall (WRA0 : wr_at psegsAUS m2 b0.1.2 b0.2),
    forall (NEWX : ∀ a : Z, A <= a < A + 7208 → ¬ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FK) spZ a),
    forall (m3 : mem),
    forall (t0x t1x t2x a4x a5x a6x a7x t3x t4x t5x t6x : word),
    forall (MU3 : munch [(spZ - 80 - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK, spZ); (shadow_of (spZ - 80 - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK), shadow_of (spZ - 80)); (pv + 56, pv + 64); (S, S + 7176)] m2 m3),
    forall (WM3 : wmono psegsAUS m2 m3),
    forall (MI3 : mem_inv psegsAUS m3),
    forall (RT3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m3),
    forall (ST3 : stk psegsAUS m3 lo (spZ - 80)),
    forall (SZH3 : stk_shz0 psegsAUS m3 (spZ - 80) (144 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK)),
    forall (FRM3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.ai2A_frame spZ m3 ra s0 s1 s2 s3 s4 s5 s6 s7 s8),
    forall (ZSW3 : rw_cells psegsAUS m3 (pv + 48) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_iinitStmtS.aii_strm 0 S OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_fa_zalloc_hook OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_fa_zfree_hook 0)),
    forall (SHZ3 : shz0 psegsAUS m3 pv 112),
    forall (F0 : rw_cells psegsAUS m3 S [C8 (wz pv)]),
    forall (F8 : rw_cells psegsAUS m3 (S + 8) [C4 (wz 16180)]),
    forall (F12 : rw_cells psegsAUS m3 (S + 12) [CB 4 (repeat (Z_to_bv 8 0) 4)]),
    forall (F16 : rw_cells psegsAUS m3 (S + 16) [CB 4 (repeat (Z_to_bv 8 0) 4)]),
    forall (F20 : rw_cells psegsAUS m3 (S + 20) [CB 4 (repeat (Z_to_bv 8 0) 4)]),
    forall (F24 : rw_cells psegsAUS m3 (S + 24) [CB 40 (repeat (Z_to_bv 8 0) 40)]),
    forall (F64 : rw_cells psegsAUS m3 (S + 64) [CB 4 (repeat (Z_to_bv 8 0) 4)]),
    forall (F68 : rw_cells psegsAUS m3 (S + 68) [CB 4 (repeat (Z_to_bv 8 0) 4)]),
    forall (F72 : rw_cells psegsAUS m3 (S + 72) [CB 96 (repeat (Z_to_bv 8 0) 96)]),
    forall (F168 : rw_cells psegsAUS m3 (S + 168) [CB 640 (repeat (Z_to_bv 8 0) 640)]),
    forall (F808 : rw_cells psegsAUS m3 (S + 808) [CB 576 (repeat (Z_to_bv 8 0) 576)]),
    forall (F1384 : rw_cells psegsAUS m3 (S + 1384) [CB 2888 (repeat (Z_to_bv 8 0) 2888)]),
    forall (F4272 : rw_cells psegsAUS m3 (S + 4272) [CB 2888 (repeat (Z_to_bv 8 0) 2888)]),
    forall (SC : rw_cells psegsAUS m3 (S + 7160) [CB 16 (repeat (Z_to_bv 8 0) 16)]),
    forall (SHS3 : shz0 psegsAUS m3 S 7176),
    forall (HP3 : AHEAPa L RNG1 (psa_m st1) ([{| OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_kind := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr := A; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size := 32 + 1 * 7176 |}] ++ map to_ablock (LB ++ LBL) ++ FK) m3),
    forall (Z0 : rw_cells psegsAUS m2 pv [C8 z64]),
    forall (Z8 : rw_cells psegsAUS m2 (pv + 8) [C4 z64]),
    forall (Z16 : rw_cells psegsAUS m2 (pv + 16) [C8 z64]),
    forall (Z24 : rw_cells psegsAUS m2 (pv + 24) [C8 z64]),
    forall (Z32 : rw_cells psegsAUS m2 (pv + 32) [C4 z64]),
    forall (Z40 : rw_cells psegsAUS m2 (pv + 40) [C8 z64]),
    forall (Z88 : rw_cells psegsAUS m2 (pv + 88) [C4 z64]),
    forall (Z96 : rw_cells psegsAUS m2 (pv + 88 + 8) [C8 z64]),
    forall (Z104 : rw_cells psegsAUS m2 (pv + 88 + 16) [C8 z64]),
    forall (Z0_3 : rw_cells psegsAUS m3 pv [C8 z64]),
    forall (Z8_3 : rw_cells psegsAUS m3 (pv + 8) [C4 z64]),
    forall (Z16_3 : rw_cells psegsAUS m3 (pv + 16) [C8 z64]),
    forall (Z24_3 : rw_cells psegsAUS m3 (pv + 24) [C8 z64]),
    forall (Z32_3 : rw_cells psegsAUS m3 (pv + 32) [C4 z64]),
    forall (Z40_3 : rw_cells psegsAUS m3 (pv + 40) [C8 z64]),
    forall (Z88_3 : rw_cells psegsAUS m3 (pv + 88) [C4 z64]),
    forall (Z96_3 : rw_cells psegsAUS m3 (pv + 88 + 8) [C8 z64]),
    forall (Z104_3 : rw_cells psegsAUS m3 (pv + 88 + 16) [C8 z64]),
    forall (ZS0_2_3 : rw_cells psegsAUS m3 pv [CB 48 (repeat (Z_to_bv 8 0) 48)]),
    forall (ZS88_2_3 : rw_cells psegsAUS m3 (pv + 88) [CB 24 (repeat (Z_to_bv 8 0) 24)]),
    forall (W48 : rw_cells psegsAUS m3 (pv + 48) [C8 z64]),
    forall (W56 : rw_cells psegsAUS m3 (pv + 48 + 8) [C8 (wz S)]),
    forall (W64 : rw_cells psegsAUS m3 (pv + 48 + 16) [C8 (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_fa_zalloc_hook)]),
    forall (W72 : rw_cells psegsAUS m3 (pv + 48 + 24) [C8 (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_fa_zfree_hook)]),
    forall (W80 : rw_cells psegsAUS m3 (pv + 48 + 32) [C8 z64]),
    forall (SCf : rw_cells psegsAUS m3 S (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.ai2_zstate pv)),
    forall (F12c : rw_cells psegsAUS m3 (S + 12) [C4 z64]),
    forall (F16c : rw_cells psegsAUS m3 (S + 16) [C4 z64]),
    forall (F20c : rw_cells psegsAUS m3 (S + 20) [C4 z64]),
    forall (F64c : rw_cells psegsAUS m3 (S + 64) [C4 z64]),
    forall (F68c : rw_cells psegsAUS m3 (S + 68) [C4 z64]),
    forall (H24 : rw_cells psegsAUS m3 (S + 24) [C4 z64]),
    forall (H28 : rw_cells psegsAUS m3 (S + 28) [C4 z64]),
    forall (H32 : rw_cells psegsAUS m3 (S + 32) [C4 z64]),
    forall (H36 : rw_cells psegsAUS m3 (S + 36) [CB 12 (repeat (Z_to_bv 8 0) 12)]),
    forall (F24c : rw_cells psegsAUS m3 (S + 48) [C8 z64; C8 z64]),
    forall (G72 : rw_cells psegsAUS m3 (S + 72) [C4 z64]),
    forall (G76 : rw_cells psegsAUS m3 (S + 76) [C4 z64]),
    forall (G80 : rw_cells psegsAUS m3 (S + 80) [C4 z64]),
    forall (G84 : rw_cells psegsAUS m3 (S + 84) [CB 4 (repeat (Z_to_bv 8 0) 4)]),
    forall (G88 : rw_cells psegsAUS m3 (S + 88) [C8 z64]),
    forall (G96 : rw_cells psegsAUS m3 (S + 96) [C8 z64]),
    forall (G104 : rw_cells psegsAUS m3 (S + 104) [C4 z64]),
    forall (G108 : rw_cells psegsAUS m3 (S + 108) [CB 12 (repeat (Z_to_bv 8 0) 12)]),
    forall (G120 : rw_cells psegsAUS m3 (S + 120) [C8 z64]),
    forall (G128 : rw_cells psegsAUS m3 (S + 128) [C8 z64]),
    forall (G136 : rw_cells psegsAUS m3 (S + 136) [CB 24 (repeat (Z_to_bv 8 0) 24)]),
    forall (F72c : rw_cells psegsAUS m3 (S + 160) [C8 z64]),
    forall (H7160 : rw_cells psegsAUS m3 (S + 7160) [C4 z64]),
    forall (H7164 : rw_cells psegsAUS m3 (S + 7164) [C4 z64]),
    forall (F7160c : rw_cells psegsAUS m3 (S + 7168) [CB 8 (repeat (Z_to_bv 8 0) 8)]),
    forall (BWP : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m3 (pv + 40) 16 ∧ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG1 (pv + 40) 16),
    forall (SZ3' : stk_shz0 psegsAUS m3 spZ (80 + 8192)),
    forall (UIR : ret_pc (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.A_I2_RA_IR) = wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.A_I2_RA_IR),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_ir2StmtS.ir2_ok wb → ∀ (m' : mem) (t7 t8 t9 a1 a2 a3 a0 a8 a9 a10 t10 t11 t12 t13 : word), munch [(spZ - 80 - 144 - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK, spZ - 80); (shadow_of (spZ - 80 - 144 - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK), shadow_of (spZ - 80 - 144)); (pv + 16, pv + 24); (pv + 40, pv + 56); (pv + 88, pv + 92); (pv + 96, pv + 104); (S + 8, S + 24); (S + 24, S + 36); (S + 48, S + 64); (S + 64, S + 84); (S + 96, S + 108); (S + 120, S + 136); (S + 160, S + 168); (S + 7160, S + 7168)] m3 m' → wmono psegsAUS m3 m' → mem_inv psegsAUS m' → OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m' → stk psegsAUS m' lo (spZ - 80) → stk_shz0 psegsAUS m' (spZ - 80 - 144) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK → OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irStmtS.airA_cells1 m' pv S OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_fa_zalloc_hook OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_fa_zfree_hook 0 0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_ir2StmtS.ir2_wrap wb) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_ir2StmtS.ir2_bits wb) 0 → evtF psegsAUS RNG1 (λ ms' : machine_state, implMDA RNG1 ((replayD (amallocD RESV) afreeD (rev (A_i2ModelA.i2k_log wb (Some (b, gr)) ++ []));;; modifyD (λ d0 : DS, sd_alloc_n d0 (d_alloc_n d1));;; retD (A_i2ModelA.i2k_res wb (Some (b, gr)))) d1) st1 (A_i2wStmt.i2w_postA AI ra (wz spZ) gp (wz RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK HA lo pv m) ms') (MS (mkR (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.A_I2_RA_IR) (wz (spZ - 80)) gp (wz RATP_A) t7 t8 t9 (wz (pv + 80)) (wz (pv + 72)) z64 a1 a2 a3 a0 a8 a9 a10 (wz (pv + 56)) (wz S) (wz wb) (wz SHB) (wz (shadow_of (pv + 72))) (wz (shadow_of (pv + 80))) (wz (shadow_of (pv + 56))) s9 s10 s11 t10 t11 t12 t13) FR (ret_pc (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.A_I2_RA_IR)) fc None m' (seg_rom psegsAUS)).
  Proof using MSETF.
    intros L RNG d s LB LBL FK HA m ra gp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo pv wb HP RV HCI LREL AEF SCH AN0 AN1 CFG IDS MI RT spZ ST LOA LOH LOS SPT SP16 SZ0 RA2 FRM0 U2 U1 UF VER vk VSK VOK VKR ZS0 ZSW ZS88 PV8 PV0 SHZ PVR PVI PVS b0 Hb0 PB1 PB2 FSTK FSTKS FIMG FIMGS FPV FPVS WBR AL AH TOP47 FIMG' NZP FPVS' FVS GEO FP0 m1 a5' MU1 WM1 MI1 RT1 ST1 FRM1 ZSW1 SHZ1 HP1 AEF1 b gr d1 st1 RNG1 FPLE1 t0' t1' t2' a1' a2' a3' a4'' a5'' a6'' a7' t3' t4' t5' t6' m2 p ED1 EB A HP2 PSO HBLK AEF2 MI2 ST2 RT2 HPR FRM2 FP1 USP UZA KEEP2 SZ02 ZS0_2 ZSW_2 ZS88_2 HDR body S ES BODY FRB FRBS NB ABK N0 ATP A16 R1 R2 ASH WRA CHK RRG APV LBODY PVR' SHS SHZ2 AWS WSS STA SZH2 BLK0 WRA0 NEWX m3 t0x t1x t2x a4x a5x a6x a7x t3x t4x t5x t6x MU3 WM3 MI3 RT3 ST3 SZH3 FRM3 ZSW3 SHZ3 F0 F8 F12 F16 F20 F24 F64 F68 F72 F168 F808 F1384 F4272 SC SHS3 HP3 Z0 Z8 Z16 Z24 Z32 Z40 Z88 Z96 Z104 Z0_3 Z8_3 Z16_3 Z24_3 Z32_3 Z40_3 Z88_3 Z96_3 Z104_3 ZS0_2_3 ZS88_2_3 W48 W56 W64 W72 W80 SCf F12c F16c F20c F64c F68c H24 H28 H32 H36 F24c G72 G76 G80 G84 G88 G96 G104 G108 G120 G128 G136 F72c H7160 H7164 F7160c BWP SZ3' UIR.

      intros OK m4 t0y t1y t2y b1 b2 b3 b4 b5 b6 b7 t3y t4y t5y t6y MU4 WM4 MI4 RT4 ST4 SZ4
             (TI4 & TO4 & AD4 & SP4 & AS4 & RQ4 & W644 & W884 & SS4).
      assert (OKB : A_i2ModelA.ir2_okb wb = true) by (apply A_i2ModelA.ir2_okb_iff; exact OK).
      pose proof (ir2_ok_rangesA wb OK) as (WRR & WR).

      assert (STK4 : stk_shz0 psegsAUS m4 spZ (80 + 8192)).
      { replace (spZ - 80 - 144) with (spZ - 224) in SZ4 by lia.
        eapply (stk_shz0_patchA _ m3 m4 spZ (80 + 8192) 224
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK SZ3' MU4 SZ4);
          try (lazymatch goal with |- forall _, _ => fail | _ => idtac end;
               unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK; arith_only; Z.div_mod_to_equations; lia).
        intros x Hx. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in Hx. outK. }

      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.ai2A_frame in FRM3. tr4 FRM3 m4 MU4 WM4.
      rewrite UIR.
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2FS.ai2A_ir_ok RNG1 FR fc spZ lo pv _ m4 ra s0 s1 s2 s3 s4 s5 s6 s7 s8);
        [exact GEO| exact FP1| exact ST4| exact MI4| exact FRM3_4|].
      intros STF. cbv beta.
      cbn [A_i2ModelA.i2k_log A_i2ModelA.i2k_res]. rewrite OKB. cbn [app rev].
      apply (implMDA_nolog_retA RESV). cbv beta iota.
      apply evtF_done.

      unfold A_i2wStmt.i2w_postA. cbv beta iota zeta. rewrite USP.
      split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_of_le _ _ _ FPLE1)|].
      do 14 eexists. exists FR, fc, m4, [(b, (p, 32 + 1 * 7176))], [(p, A, 32 + 1 * 7176)].
      split; [reflexivity|].
      split; [exact FRM0|].
      split; [subst d1; reflexivity|].
      split; [subst d1; cbn [d_alloc_n sd_alloc_n]; rewrite m32_smallA by lia; lia|].
      split.
      { intros b' Hb'. cbn [map fst In] in Hb'. destruct Hb' as [<-|[]]. rewrite EB. subst d1. cbn [d_alloc_n sd_alloc_n].
        rewrite m32_smallA by lia. rewrite Z2N.id by lia. lia. }
      split; [cbn [map fst]; constructor; [intros []| constructor]|].
      split; [cbn; repeat split|].
      split.
      {
        assert (HP4 : AHEAPa L RNG1 (psa_m st1)
                        ([OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p) A (32 + 1 * 7176)]
                         ++ map to_ablock (LB ++ LBL) ++ FK) m4).
        { refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m3 m4 _ HP3 MU4 WM4 _).

          apply Forall_cons; [cbn [fst snd]; try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK; left; left; lia|].
          apply Forall_cons; [cbn [fst snd]; try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK; right; right; left; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK;
            rewrite !Z.shiftr_div_pow2 by lia; arith_only; Z.div_mod_to_equations; lia|].
          do 4 (apply Forall_cons; [cbn [fst snd]; try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK; right; left; exists (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock b0);
            split; [apply in_or_app; right; apply in_or_app; left; apply in_map; exact Hb0| cbn; lia]|]).
          do 8 (apply Forall_cons; [cbn [fst snd]; try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK; right; left; exists (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p) A (32 + 1 * 7176));
            split; [left; reflexivity| cbn; lia]|]).
          apply Forall_nil. }
        refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_perm AI _ _ _ _ _ _ _ HP4).
        rewrite !map_app. cbn [map app]. rewrite <- !app_assoc. cbn [app]. apply Permutation_middle. }
      split; [exact PSO|].
      split.
      { eapply aef_cells_munchA; [eapply aef_cells_munchA; [exact AEF2| exact MU3| exact WM3|]| exact MU4| exact WM4|].
        - intros X n HX. unfold PAEF_BLOCK, PAEF_EXT in HX. cbn [disjoint_from fst snd].
          unfold shadow_of, SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK. rewrite ?Z.shiftr_div_pow2 by lia.
          arith_only; Z.div_mod_to_equations; repeat split; try exact I; lia.
        - intros X n HX. unfold PAEF_BLOCK, PAEF_EXT in HX. cbn [disjoint_from fst snd].
          unfold shadow_of, SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK. rewrite ?Z.shiftr_div_pow2 by lia.
          arith_only; Z.div_mod_to_equations; repeat split; try exact I; lia. }
      split; [exact MI4|]. split; [exact RT4|]. split; [exact STF|].
      split; [unfold A_i2wStmt.I2W_STACK_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_STACK; exact STK4|].
      split.
      {
        intros a Ha HC NX. destruct (KEEP2 a Ha HC NX) as [E2 W2].
        split; [| intros X; apply WM4, WM3, W2, X].
        pose proof (aclient_splitA AI _ _ _ _ _ _ _ HP HC) as SPL.
        assert (NA : ~ (A <= a < A + 7208)) by (intros R; exact (NEWX a R HC)).
        assert (NP : ~ (pv <= a < pv + 112)) by (intros X; apply NX; left; exact X).
        assert (SZ0' : shz0 psegsAUS m (spZ - 8272) 8272) by exact SZ0.
        assert (STK4' : shz0 psegsAUS m4 (spZ - 8272) 8272) by exact STK4.
        destruct (Z_le_gt_dec (shadow_of (spZ - 8272)) a) as [L1|L1];
          [destruct (Z_lt_ge_dec a (shadow_of spZ)) as [L2|L2]|].
        - assert (AI0 : AddrAUS.img_hi <= a < 2^64)
            by (unfold shadow_of, SHB in L1; rewrite Z.shiftr_div_pow2 in L1 by lia;
                match type of L1 with context [?x / ?y] => pose proof (Z.div_mod x y ltac:(cbv; discriminate));
                  pose proof (Z.mod_pos_bound x y ltac:(cbv; reflexivity)) end; lia).
          rewrite (shz0_byteA m4 _ _ a STK4'), (shz0_byteA m _ _ a SZ0'); [reflexivity| | exact AI0| | exact AI0];
            rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.nshz_val by lia;
            unfold shadow_of, SHB in L1, L2 |- *;
            repeat rewrite Z.shiftr_div_pow2 in L1 by lia; repeat rewrite Z.shiftr_div_pow2 in L2 by lia;
            repeat rewrite Z.shiftr_div_pow2 by lia; arith_only; Z.div_mod_to_equations; lia.
        - unfold shadow_of, SHB in L1, L2. rewrite Z.shiftr_div_pow2 in L1 by lia. rewrite Z.shiftr_div_pow2 in L2 by lia.
          transitivity (m3 (Mem.wa a));
            [apply (munch_keepA _ _ _ _ MU4 Ha); cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside fst snd]; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK;
             rewrite ?Z.shiftr_div_pow2 by lia; arith_only; Z.div_mod_to_equations; repeat split; try exact I;
             first [clear - NA ES; lia | lia]|].
          transitivity (m2 (Mem.wa a)); [apply (munch_keepA _ _ _ _ MU3 Ha); outK| exact E2].
        - unfold shadow_of, SHB in L1. rewrite Z.shiftr_div_pow2 in L1 by lia.
          transitivity (m3 (Mem.wa a));
            [apply (munch_keepA _ _ _ _ MU4 Ha); cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside fst snd]; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK;
             rewrite ?Z.shiftr_div_pow2 by lia; arith_only; Z.div_mod_to_equations; repeat split; try exact I;
             first [clear - NA ES; lia | lia]|].
          transitivity (m2 (Mem.wa a)); [apply (munch_keepA _ _ _ _ MU3 Ha); outK| exact E2]. }
      split; [cbv [zr_rc zret0 Z_OK]; lia|].
      cbn [zr_rc zr_strm zret0].
      split; [reflexivity|].
      split.
      { cbn [map fst]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.inf_blksA. rewrite A_i2ModelA.init_st2A_self, A_i2ModelA.init_st2A_wblk.
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.oblkA app]. apply Permutation_refl. }
      split.
      {
        assert (AG : forall x, S + 36 <= x < S + 48 \/ S + 108 <= x < S + 120 \/ S + 136 <= x < S + 160
                               \/ S + 168 <= x < S + 7160 \/ S + 7168 <= x < S + 7176 -> m4 (Mem.wa x) = m3 (Mem.wa x)).
        { intros x Hx. assert (X0 : 0 <= x < 2^64) by lia. apply (munch_keepA _ _ _ _ MU4 X0); outK. }
        destruct (init_rep2zA m3 m4 S pv b gr (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_ir2StmtS.ir2_wrap wb) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_ir2StmtS.ir2_bits wb)
                    ltac:(lia) ltac:(lia) SCf AG ltac:(lia) ltac:(lia) ltac:(lia) AS4 RQ4 W644 W884)
          as (IS1 & IS2 & IS3 & IS4 & IS5).
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.srep_infA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.srep_infA_hz, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.srep_infA_x_hz.
        exists (A_i2ModelA.init_st2A gr b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_ir2StmtS.ir2_wrap wb) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_ir2StmtS.ir2_bits wb)).
        split; [apply A_i2ModelA.seqr_init2A; lia|].
        exists S, 0, 0. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.srep_infA_at_hz.
        split.
        {
          ung TO4 T40 (pv + 56). ung TO4 T56 (pv + 64). ung TO4 T64 (pv + 72). ung TO4 T72 (pv + 80).
          ung TO4 T80 (pv + 88).
          destruct (z16_cellsA m4 (pv + 40) T40) as [T40' T48].
          tr4 Z0_3 m4 MU4 WM4. tr4 Z8_3 m4 MU4 WM4. tr4 Z24_3 m4 MU4 WM4. tr4 Z32_3 m4 MU4 WM4. tr4 Z104_3 m4 MU4 WM4.
          assert (LA : 0 <= Z.land (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_ir2StmtS.ir2_wrap wb) 1 <= 1)
            by (pose proof (Z.land_ones (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_ir2StmtS.ir2_wrap wb) 1 ltac:(lia)) as E; change (Z.ones 1) with 1 in E; rewrite E;
                pose proof (Z.mod_pos_bound (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_ir2StmtS.ir2_wrap wb) (2^1) ltac:(lia)); lia).
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.zsrepA. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.hka_za OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.hka_zf OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.HKA_FA zs_total_in zs_total_out zs_data_type zs_adler zs_msg].
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.A_FA_ZALLOC, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.A_FA_ZFREE.
          split; [at_addr T56|]. split; [at_addr T64|]. split; [at_addr T72|]. split; [at_addr T80|].
          split; [at_addr TI4|]. split; [at_addr T40'|]. split; [at_addr TO4|]. split; [at_addr AD4|].
          split; [exists 0; split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.zmsg_infA; left; split; reflexivity| at_addr T48]|].
          split; [exists (Z_to_bv 64 0), (Z_to_bv 64 0), (Z_to_bv 64 0), (Z_to_bv 64 0), (Z_to_bv 64 0);
                  split; [at_addr Z0_3_4| split; [at_addr Z8_3_4| split; [at_addr Z24_3_4| split; [at_addr Z32_3_4| at_addr Z104_3_4]]]]|].
          destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_ir2StmtS.ir2_wrap wb =? 0); repeat split; lia. }
        split; [rewrite A_i2ModelA.init_st2A_head; exact eq_refl|].
        split; [exact IS1|]. split; [exact IS2|]. split; [exact IS3|]. split; [exact IS4|].
        split; [intros H0; exfalso; apply H0; reflexivity|].
        split; [exact IS5|].
        split.
        { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.isk_blocksA. rewrite A_i2ModelA.init_st2A_self, A_i2ModelA.init_st2A_wblk. split; [| reflexivity].
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.grant_atA. exists (p, A, 32 + 1 * 7176).
          split; [cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA app]; rewrite N.eqb_refl; reflexivity|].
          cbn [fst snd OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.hka_hdr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.HKA_FA]. cbv [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.HOOK_HDR_A OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.IS_SIZE_A ISLayout.isl_SIZE]. lia. }
        split.
        { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.isk_wrA. cbv [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.IS_SIZE_A ISLayout.isl_SIZE].
          split; [| split; [intros H0; exfalso; apply H0; reflexivity|]].
          - eapply wr_at_transport; [eapply wr_at_transport; [| exact WM3]| exact WM4].
            change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs with psegsAUS in WRA. destruct WRA as (W0 & W1 & W).
            split; [lia|]. split; [lia|]. intros i Hi. replace (S + i) with (A + (32 + i)) by lia. apply W. lia.
          - eapply wr_at_transport; [eapply wr_at_transport; [| exact WM3]| exact WM4].
            destruct WRA0 as (W0 & W1 & W).
            split; [lia|]. split; [lia|]. intros i Hi. replace (pv + i) with (snd (fst b0) + (pv - snd (fst b0) + i)) by lia.
            apply W. lia. }
        split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.isk_apartA; cbv [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.IS_SIZE_A ISLayout.isl_SIZE];
                split; [lia| intros H0; exfalso; apply H0; reflexivity]|].
        split.
        { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.isk_invA. rewrite A_i2ModelA.init_st2A_wblk, A_i2ModelA.init_st2A_wsize.
          cbv [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.IS_SIZE_A ISLayout.isl_SIZE].
          split; [(Z.div_mod_to_equations; lia)|]. split; [lia|]. split; [lia|]. split; [unfold amem_rng, HIGHMEM_LO, SHB; lia|].
          split; [lia|]. split; [exact PVR|]. split; [split; intros _; reflexivity|].
          split; [intros H0; exfalso; apply H0; reflexivity|]. split; [left; reflexivity|].
          split; intros H0; exfalso; apply H0; reflexivity. }
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.isk_shA. split; [exact SP4| split; [exact SS4| intros H0; exfalso; apply H0; reflexivity]]. }
      split; [apply A_i2ModelA.init_st2A_head| apply car_init2A; exact OKB].
  Qed.

  Lemma inflateInit2_A_ref :
    forall (L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout),
    forall (RNG : footprint),
    forall (d : DS),
    forall (s : PStateA),
    forall (LB LBL : list ablk3),
    forall (FK : list ablock),
    forall (HA : Z → option Z),
    forall (m : mem),
    forall (ra gp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (lo pv wb : Z),
    forall (HP : AHEAPa L RNG (psa_m s) (map to_ablock (LB ++ LBL) ++ FK) m),
    forall (RV : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok L RESV),
    forall (HCI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.hook_ciA CI),
    forall (LREL : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lbl_relA (d_blocks d) LBL),
    forall (AEF : aef_cells psegsAUS PAEF_BLOCK PAEF_EXT m d),
    forall (SCH : 0 <= d_sched32 d < 2 ^ 32),
    forall (AN0 : 0 <= d_alloc_n d),
    forall (AN1 : d_alloc_n d + 1 < 2 ^ 31),
    forall (CFG : Forall (λ b : Z, 0 <= b < 256) (d_cfg d)),
    forall (IDS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ids_ok (d_blocks d) (d_alloc_n d)),
    forall (MI : mem_inv psegsAUS m),
    forall (RT : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m),
    forall (spZ : Z),
    forall (ST : stk psegsAUS m lo spZ),
    forall (LOA : ATOP + 4096 <= lo),
    forall (LOH : 17594333495296 <= lo),
    forall (LOS : lo + (80 + 8192) <= spZ),
    forall (SPT : spZ <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L),
    forall (SP16 : spZ mod 16 = 0),
    forall (SZ0 : stk_shz0 psegsAUS m spZ (80 + 8192)),
    forall (RA2 : bv_unsigned ra mod 2 = 0),
    forall (FRM0 : frm0 fc),
    forall (U2 : In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.A_HOOK_MRA] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U L)),
    forall (U1 : In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U L)),
    forall (UF : ¬ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_ir2StmtS.ir2_ok wb → In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_PC; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.A_I2_RA_ZF] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U L)),
    forall (VER : bytes_at psegsAUS m A_i2wStmt.A_ZLIB_VERSION_A [Z_to_bv 8 49]),
    forall (vk : Z),
    forall (VSK : u8ro psegsAUS m (shadow_of A_i2wStmt.A_ZLIB_VERSION_A) [Z_to_bv 8 vk]),
    forall (VOK : addr_ok A_i2wStmt.A_ZLIB_VERSION_A vk),
    forall (VKR : 0 <= vk < 256),
    forall (ZS0 : rw_cells psegsAUS m pv [CB 48 (repeat (Z_to_bv 8 0) 48)]),
    forall (ZSW : rw_cells psegsAUS m (pv + 48) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_iinitStmtS.aii_strm 0 0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_fa_zalloc_hook OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_fa_zfree_hook 0)),
    forall (ZS88 : rw_cells psegsAUS m (pv + 88) [CB 24 (repeat (Z_to_bv 8 0) 24)]),
    forall (PV8 : pv mod 8 = 0),
    forall (PV0 : 0 < pv),
    forall (SHZ : shz0 psegsAUS m pv 112),
    forall (PVR : amem_rng pv 112),
    forall (PVI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= pv),
    forall (PVS : pv + 112 <= lo ∨ spZ <= pv),
    forall (b0 : ablk3),
    forall (Hb0 : In b0 (LB ++ LBL)),
    forall (PB1 : b0.1.2 <= pv),
    forall (PB2 : pv + 112 <= b0.1.2 + b0.2),
    forall (FSTK : rng RNG lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L - lo)),
    forall (FSTKS : rng RNG (shadow_of lo) (shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L) - shadow_of lo)),
    forall (FIMG : rng RNG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo)),
    forall (FIMGS : rng RNG (shadow_of OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo) (shadow_of OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi - shadow_of OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo)),
    forall (FPV : rng RNG pv 112),
    forall (FPVS : rng RNG (shadow_of pv) (Z.of_nat (nshz pv 112))),
    forall (WBR : - 2 ^ 31 <= wb < 2 ^ 31),
    forall (AL : 140735332483072 <= ATOP),
    forall (AH : ATOP <= 140737479966720),
    forall (TOP47 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L <= 2 ^ 47),
    forall (FIMG' : rng RNG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo)),
    forall (NZP : Z.of_nat (nshz pv 112) = 14),
    forall (FPVS' : rng RNG (shadow_of pv) 14),
    forall (FVS : rng RNG (shadow_of A_i2wStmt.A_ZLIB_VERSION_A) 1),
    forall (GEO : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.ai2A_geo spZ lo pv),
    forall (FP0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.ai2A_fp RNG spZ pv),
    forall (m1 : mem),
    forall (a5' : word),
    forall (MU1 : munch [(spZ - 80, spZ); (pv + 48, pv + 56)] m m1),
    forall (WM1 : wmono psegsAUS m m1),
    forall (MI1 : mem_inv psegsAUS m1),
    forall (RT1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m1),
    forall (ST1 : stk psegsAUS m1 lo (spZ - 80)),
    forall (FRM1 : rw_cells psegsAUS m1 (spZ - 80) [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]),
    forall (ZSW1 : rw_cells psegsAUS m1 (pv + 48) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_iinitStmtS.aii_strm 0 0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_fa_zalloc_hook OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_fa_zfree_hook 0)),
    forall (SHZ1 : shz0 psegsAUS m1 pv 112),
    forall (HP1 : AHEAPa L RNG (psa_m s) (map to_ablock (LB ++ LBL) ++ FK) m1),
    forall (AEF1 : aef_cells psegsAUS PAEF_BLOCK PAEF_EXT m1 d),
    forall (b : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.blk),
    forall (gr : Z → Z),
    forall (d1 : DS),
    forall (st1 : PStateA),
    forall (RNG1 : footprint),
    forall (FPLE1 : ITreeAU2.fp_le RNG RNG1),
    forall (t0' t1' t2' a1' a2' a3' a4'' a5'' a6'' a7' t3' t4' t5' t6' : word),
    forall (m2 : mem),
    forall (p : aptrA),
    forall (ED1 : d1 = sd_alloc_n (sd_blocks d ([(b, (p, 32 + 1 * 7176))] ++ d_blocks d)) (m32 (d_alloc_n d + 1))),
    forall (EB : b = Z.to_N (d_alloc_n d)),
    forall (A : Z),
    forall (HP2 : AHEAPa L RNG1 (psa_m st1) ([{| OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_kind := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr := A; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size := 32 + 1 * 7176 |}] ++ map to_ablock (LB ++ LBL) ++ FK) m2),
    forall (PSO : psa_so st1 = psa_so s),
    forall (HBLK : ∀ blk : ablock, In blk [{| OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_kind := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr := A; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size := 32 + 1 * 7176 |}] → rw_cells psegsAUS m2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr blk) [C8 (wz (1 * 7176))] ∧ (∃ body : list byte, rw_cells psegsAUS m2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr blk + 32) [CB (Z.to_nat (1 * 7176)) body]) ∧ rng RNG1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr blk) (32 + 1 * 7176) ∧ rng RNG1 (AsanEmbed.shad (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr blk)) (AsanEmbed.shlen (32 + 1 * 7176 + 7))),
    forall (AEF2 : aef_cells psegsAUS PAEF_BLOCK PAEF_EXT m2 d1),
    forall (MI2 : mem_inv psegsAUS m2),
    forall (ST2 : stk psegsAUS m2 lo (spZ - 80)),
    forall (RT2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m2),
    forall (HPR : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.hpresA CI (map to_ablock (LB ++ LBL) ++ FK) (spZ - 80) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.hook_XA m1 m2),
    forall (FRM2 : rw_cells psegsAUS m2 (spZ - 80) [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]),
    forall (FP1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.ai2A_fp RNG1 spZ pv),
    forall (USP : bv_unsigned (wz spZ) = spZ),
    forall (UZA : ret_pc (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.A_I2_RA_ZA) = wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.A_I2_RA_ZA),
    forall (KEEP2 : ∀ a : Z, 0 <= a < 2 ^ 64 → OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FK) spZ a → ¬ A_i2wStmt.i2wX pv a → m2 (wa a) = m (wa a) ∧ (wview psegsAUS m (wa a) ≠ None → wview psegsAUS m2 (wa a) ≠ None)),
    forall (SZ02 : stk_shz0 psegsAUS m2 spZ (80 + 8192)),
    forall (ZS0_2 : rw_cells psegsAUS m2 pv [CB 48 (repeat (Z_to_bv 8 0) 48)]),
    forall (ZSW_2 : rw_cells psegsAUS m2 (pv + 48) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_iinitStmtS.aii_strm 0 0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_fa_zalloc_hook OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_fa_zfree_hook 0)),
    forall (ZS88_2 : rw_cells psegsAUS m2 (pv + 88) [CB 24 (repeat (Z_to_bv 8 0) 24)]),
    forall (HDR : rw_cells psegsAUS m2 A [C8 (wz (1 * 7176))]),
    forall (body : list byte),
    forall (S : Z),
    forall (ES : S = A + 32),
    forall (BODY : rw_cells psegsAUS m2 S [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D7 (Decimal.D6 Decimal.Nil)))))) body]),
    forall (FRB : rng RNG1 A (32 + 1 * 7176)),
    forall (FRBS : rng RNG1 (AsanEmbed.shad A) (AsanEmbed.shlen (32 + 1 * 7176 + 7))),
    forall (NB : 1 <= 32 + 1 * 7176 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AREQMAX),
    forall (ABK : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= A ∧ A + (32 + 1 * 7176) <= 2147446784 ∨ 17594333495296 <= A ∧ A + (32 + 1 * 7176) <= ATOP),
    forall (N0 : 0 <= 32 + 1 * 7176),
    forall (ATP : A + (32 + 1 * 7176) <= ATOP),
    forall (A16 : A mod 16 = 0),
    forall (R1 : rng RNG1 A (32 + 1 * 7176)),
    forall (R2 : rng RNG1 (AsanEmbed.shad A) (AsanEmbed.shlen (32 + 1 * 7176 + 7))),
    forall (ASH : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock_shadow m2 A (32 + 1 * 7176)),
    forall (WRA : wr_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs m2 A (32 + 1 * 7176)),
    forall (CHK : ∃ ch : AsanCtrl.achunk, AsanCtrl.a_live (psa_m st1) !! p = Some ch ∧ AsanCtrl.chunk_size ch = 32 + 1 * 7176 ∧ (AsanCtrl.is_primary (32 + 1 * 7176) = false → A = AsanCtrl.chunk_user_beg ch)),
    forall (RRG : ∃ RLO RHI : Z, RLO mod 4096 = 0 ∧ RHI mod 4096 = 0 ∧ RLO + 64 <= A ∧ A + (32 + 1 * 7176) + 64 <= RHI ∧ rng RNG1 (AsanEmbed.shad RLO) (AsanEmbed.shlen (RHI - RLO)) ∧ wr_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs m2 (AsanEmbed.shad RLO) (AsanEmbed.shlen (RHI - RLO))),
    forall (APV : pv + 112 <= A ∨ A + 7208 <= pv),
    forall (LBODY : length body = Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D7 (Decimal.D6 Decimal.Nil)))))),
    forall (PVR' : 0 <= pv ∧ pv + 112 <= 2147450880 ∨ 17594333495296 <= pv ∧ pv + 112 <= 2 ^ 47),
    forall (SHS : shz0 psegsAUS m2 S 7176),
    forall (SHZ2 : shz0 psegsAUS m2 pv 112),
    forall (AWS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m2 S 7176),
    forall (WSS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG1 S 7176),
    forall (STA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.ai2A_state RNG1 spZ pv S),
    forall (SZH2 : stk_shz0 psegsAUS m2 (spZ - 80) (144 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK)),
    forall (BLK0 : ∃ RLO RHI : Z, RLO mod 4096 = 0 ∧ RHI mod 4096 = 0 ∧ RLO + 64 <= b0.1.2 ∧ b0.1.2 + b0.2 + 64 <= RHI ∧ rng RNG1 (AsanEmbed.shad RLO) (AsanEmbed.shlen (RHI - RLO)) ∧ wr_at psegsAUS m2 (AsanEmbed.shad RLO) (AsanEmbed.shlen (RHI - RLO))),
    forall (WRA0 : wr_at psegsAUS m2 b0.1.2 b0.2),
    forall (NEWX : ∀ a : Z, A <= a < A + 7208 → ¬ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FK) spZ a),
    forall (m3 : mem),
    forall (t0x t1x t2x a4x a5x a6x a7x t3x t4x t5x t6x : word),
    forall (MU3 : munch [(spZ - 80 - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK, spZ); (shadow_of (spZ - 80 - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK), shadow_of (spZ - 80)); (pv + 56, pv + 64); (S, S + 7176)] m2 m3),
    forall (WM3 : wmono psegsAUS m2 m3),
    forall (MI3 : mem_inv psegsAUS m3),
    forall (RT3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m3),
    forall (ST3 : stk psegsAUS m3 lo (spZ - 80)),
    forall (SZH3 : stk_shz0 psegsAUS m3 (spZ - 80) (144 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK)),
    forall (FRM3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.ai2A_frame spZ m3 ra s0 s1 s2 s3 s4 s5 s6 s7 s8),
    forall (ZSW3 : rw_cells psegsAUS m3 (pv + 48) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_iinitStmtS.aii_strm 0 S OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_fa_zalloc_hook OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_fa_zfree_hook 0)),
    forall (SHZ3 : shz0 psegsAUS m3 pv 112),
    forall (F0 : rw_cells psegsAUS m3 S [C8 (wz pv)]),
    forall (F8 : rw_cells psegsAUS m3 (S + 8) [C4 (wz 16180)]),
    forall (F12 : rw_cells psegsAUS m3 (S + 12) [CB 4 (repeat (Z_to_bv 8 0) 4)]),
    forall (F16 : rw_cells psegsAUS m3 (S + 16) [CB 4 (repeat (Z_to_bv 8 0) 4)]),
    forall (F20 : rw_cells psegsAUS m3 (S + 20) [CB 4 (repeat (Z_to_bv 8 0) 4)]),
    forall (F24 : rw_cells psegsAUS m3 (S + 24) [CB 40 (repeat (Z_to_bv 8 0) 40)]),
    forall (F64 : rw_cells psegsAUS m3 (S + 64) [CB 4 (repeat (Z_to_bv 8 0) 4)]),
    forall (F68 : rw_cells psegsAUS m3 (S + 68) [CB 4 (repeat (Z_to_bv 8 0) 4)]),
    forall (F72 : rw_cells psegsAUS m3 (S + 72) [CB 96 (repeat (Z_to_bv 8 0) 96)]),
    forall (F168 : rw_cells psegsAUS m3 (S + 168) [CB 640 (repeat (Z_to_bv 8 0) 640)]),
    forall (F808 : rw_cells psegsAUS m3 (S + 808) [CB 576 (repeat (Z_to_bv 8 0) 576)]),
    forall (F1384 : rw_cells psegsAUS m3 (S + 1384) [CB 2888 (repeat (Z_to_bv 8 0) 2888)]),
    forall (F4272 : rw_cells psegsAUS m3 (S + 4272) [CB 2888 (repeat (Z_to_bv 8 0) 2888)]),
    forall (SC : rw_cells psegsAUS m3 (S + 7160) [CB 16 (repeat (Z_to_bv 8 0) 16)]),
    forall (SHS3 : shz0 psegsAUS m3 S 7176),
    forall (HP3 : AHEAPa L RNG1 (psa_m st1) ([{| OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_kind := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr := A; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size := 32 + 1 * 7176 |}] ++ map to_ablock (LB ++ LBL) ++ FK) m3),
    forall (Z0 : rw_cells psegsAUS m2 pv [C8 z64]),
    forall (Z8 : rw_cells psegsAUS m2 (pv + 8) [C4 z64]),
    forall (Z16 : rw_cells psegsAUS m2 (pv + 16) [C8 z64]),
    forall (Z24 : rw_cells psegsAUS m2 (pv + 24) [C8 z64]),
    forall (Z32 : rw_cells psegsAUS m2 (pv + 32) [C4 z64]),
    forall (Z40 : rw_cells psegsAUS m2 (pv + 40) [C8 z64]),
    forall (Z88 : rw_cells psegsAUS m2 (pv + 88) [C4 z64]),
    forall (Z96 : rw_cells psegsAUS m2 (pv + 88 + 8) [C8 z64]),
    forall (Z104 : rw_cells psegsAUS m2 (pv + 88 + 16) [C8 z64]),
    forall (Z0_3 : rw_cells psegsAUS m3 pv [C8 z64]),
    forall (Z8_3 : rw_cells psegsAUS m3 (pv + 8) [C4 z64]),
    forall (Z16_3 : rw_cells psegsAUS m3 (pv + 16) [C8 z64]),
    forall (Z24_3 : rw_cells psegsAUS m3 (pv + 24) [C8 z64]),
    forall (Z32_3 : rw_cells psegsAUS m3 (pv + 32) [C4 z64]),
    forall (Z40_3 : rw_cells psegsAUS m3 (pv + 40) [C8 z64]),
    forall (Z88_3 : rw_cells psegsAUS m3 (pv + 88) [C4 z64]),
    forall (Z96_3 : rw_cells psegsAUS m3 (pv + 88 + 8) [C8 z64]),
    forall (Z104_3 : rw_cells psegsAUS m3 (pv + 88 + 16) [C8 z64]),
    forall (ZS0_2_3 : rw_cells psegsAUS m3 pv [CB 48 (repeat (Z_to_bv 8 0) 48)]),
    forall (ZS88_2_3 : rw_cells psegsAUS m3 (pv + 88) [CB 24 (repeat (Z_to_bv 8 0) 24)]),
    forall (W48 : rw_cells psegsAUS m3 (pv + 48) [C8 z64]),
    forall (W56 : rw_cells psegsAUS m3 (pv + 48 + 8) [C8 (wz S)]),
    forall (W64 : rw_cells psegsAUS m3 (pv + 48 + 16) [C8 (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_fa_zalloc_hook)]),
    forall (W72 : rw_cells psegsAUS m3 (pv + 48 + 24) [C8 (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_fa_zfree_hook)]),
    forall (W80 : rw_cells psegsAUS m3 (pv + 48 + 32) [C8 z64]),
    forall (SCf : rw_cells psegsAUS m3 S (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.ai2_zstate pv)),
    forall (F12c : rw_cells psegsAUS m3 (S + 12) [C4 z64]),
    forall (F16c : rw_cells psegsAUS m3 (S + 16) [C4 z64]),
    forall (F20c : rw_cells psegsAUS m3 (S + 20) [C4 z64]),
    forall (F64c : rw_cells psegsAUS m3 (S + 64) [C4 z64]),
    forall (F68c : rw_cells psegsAUS m3 (S + 68) [C4 z64]),
    forall (H24 : rw_cells psegsAUS m3 (S + 24) [C4 z64]),
    forall (H28 : rw_cells psegsAUS m3 (S + 28) [C4 z64]),
    forall (H32 : rw_cells psegsAUS m3 (S + 32) [C4 z64]),
    forall (H36 : rw_cells psegsAUS m3 (S + 36) [CB 12 (repeat (Z_to_bv 8 0) 12)]),
    forall (F24c : rw_cells psegsAUS m3 (S + 48) [C8 z64; C8 z64]),
    forall (G72 : rw_cells psegsAUS m3 (S + 72) [C4 z64]),
    forall (G76 : rw_cells psegsAUS m3 (S + 76) [C4 z64]),
    forall (G80 : rw_cells psegsAUS m3 (S + 80) [C4 z64]),
    forall (G84 : rw_cells psegsAUS m3 (S + 84) [CB 4 (repeat (Z_to_bv 8 0) 4)]),
    forall (G88 : rw_cells psegsAUS m3 (S + 88) [C8 z64]),
    forall (G96 : rw_cells psegsAUS m3 (S + 96) [C8 z64]),
    forall (G104 : rw_cells psegsAUS m3 (S + 104) [C4 z64]),
    forall (G108 : rw_cells psegsAUS m3 (S + 108) [CB 12 (repeat (Z_to_bv 8 0) 12)]),
    forall (G120 : rw_cells psegsAUS m3 (S + 120) [C8 z64]),
    forall (G128 : rw_cells psegsAUS m3 (S + 128) [C8 z64]),
    forall (G136 : rw_cells psegsAUS m3 (S + 136) [CB 24 (repeat (Z_to_bv 8 0) 24)]),
    forall (F72c : rw_cells psegsAUS m3 (S + 160) [C8 z64]),
    forall (H7160 : rw_cells psegsAUS m3 (S + 7160) [C4 z64]),
    forall (H7164 : rw_cells psegsAUS m3 (S + 7164) [C4 z64]),
    forall (F7160c : rw_cells psegsAUS m3 (S + 7168) [CB 8 (repeat (Z_to_bv 8 0) 8)]),
    forall (BWP : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m3 (pv + 40) 16 ∧ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG1 (pv + 40) 16),
    forall (SZ3' : stk_shz0 psegsAUS m3 spZ (80 + 8192)),
    forall (UIR : ret_pc (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.A_I2_RA_IR) = wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.A_I2_RA_IR),
    ¬ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_ir2StmtS.ir2_ok wb → ∀ (m' : mem) (a1 a2 a3 a0 a8 a9 a10 : word), munch [(spZ - 80 - 80, spZ - 80)] m3 m' → wmono psegsAUS m3 m' → mem_inv psegsAUS m' → OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m' → stk psegsAUS m' lo (spZ - 80) → evtF psegsAUS RNG1 (λ ms' : machine_state, implMDA RNG1 ((replayD (amallocD RESV) afreeD (rev (A_i2ModelA.i2k_log wb (Some (b, gr)) ++ []));;; modifyD (λ d0 : DS, sd_alloc_n d0 (d_alloc_n d1));;; retD (A_i2ModelA.i2k_res wb (Some (b, gr)))) d1) st1 (A_i2wStmt.i2w_postA AI ra (wz spZ) gp (wz RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK HA lo pv m) ms') (MS (mkR (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.A_I2_RA_IR) (wz (spZ - 80)) gp (wz RATP_A) t0x t1x t2x (wz (pv + 80)) (wz (pv + 72)) (wz (-2)) a1 a2 a3 a0 a8 a9 a10 (wz (pv + 56)) (wz S) (wz wb) (wz SHB) (wz (shadow_of (pv + 72))) (wz (shadow_of (pv + 80))) (wz (shadow_of (pv + 56))) s9 s10 s11 t3x t4x t5x t6x) FR (ret_pc (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.A_I2_RA_IR)) fc None m' (seg_rom psegsAUS)).
  Proof using MSETF.
    intros L RNG d s LB LBL FK HA m ra gp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo pv wb HP RV HCI LREL AEF SCH AN0 AN1 CFG IDS MI RT spZ ST LOA LOH LOS SPT SP16 SZ0 RA2 FRM0 U2 U1 UF VER vk VSK VOK VKR ZS0 ZSW ZS88 PV8 PV0 SHZ PVR PVI PVS b0 Hb0 PB1 PB2 FSTK FSTKS FIMG FIMGS FPV FPVS WBR AL AH TOP47 FIMG' NZP FPVS' FVS GEO FP0 m1 a5' MU1 WM1 MI1 RT1 ST1 FRM1 ZSW1 SHZ1 HP1 AEF1 b gr d1 st1 RNG1 FPLE1 t0' t1' t2' a1' a2' a3' a4'' a5'' a6'' a7' t3' t4' t5' t6' m2 p ED1 EB A HP2 PSO HBLK AEF2 MI2 ST2 RT2 HPR FRM2 FP1 USP UZA KEEP2 SZ02 ZS0_2 ZSW_2 ZS88_2 HDR body S ES BODY FRB FRBS NB ABK N0 ATP A16 R1 R2 ASH WRA CHK RRG APV LBODY PVR' SHS SHZ2 AWS WSS STA SZH2 BLK0 WRA0 NEWX m3 t0x t1x t2x a4x a5x a6x a7x t3x t4x t5x t6x MU3 WM3 MI3 RT3 ST3 SZH3 FRM3 ZSW3 SHZ3 F0 F8 F12 F16 F20 F24 F64 F68 F72 F168 F808 F1384 F4272 SC SHS3 HP3 Z0 Z8 Z16 Z24 Z32 Z40 Z88 Z96 Z104 Z0_3 Z8_3 Z16_3 Z24_3 Z32_3 Z40_3 Z88_3 Z96_3 Z104_3 ZS0_2_3 ZS88_2_3 W48 W56 W64 W72 W80 SCf F12c F16c F20c F64c F68c H24 H28 H32 H36 F24c G72 G76 G80 G84 G88 G96 G104 G108 G120 G128 G136 F72c H7160 H7164 F7160c BWP SZ3' UIR.

      intros NOK m4 b1 b2 b3 b4 b5 b6 b7 MU4 WM4 MI4 RT4 ST4.
      assert (OKB : A_i2ModelA.ir2_okb wb = false).
      { destruct (A_i2ModelA.ir2_okb wb) eqn:E; [| reflexivity]. exfalso. apply NOK. apply A_i2ModelA.ir2_okb_iff. exact E. }
      rewrite UIR.

      assert (ZSW4 : rw_cells psegsAUS m4 (pv + 48)
                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_iinitStmtS.aii_strm 0 S AddrAUS.f_fa_zalloc_hook AddrAUS.f_fa_zfree_hook 0)).
      { eapply rw_cells_transport; [exact ZSW3| exact MU4| exact WM4|].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_iinitStmtS.aii_strm. cbn [disjoint_from fst snd cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
        repeat split; try exact I; lia. }
      assert (SHZ4 : shz0 psegsAUS m4 pv 112).
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepLawsA.shz0_keepK; [lia| exact PV8| lia| exact SHZ3|].
        intros a Ha. apply (munch_keepA _ _ _ _ MU4);
          [unfold shadow_of, SHB; rewrite Z.shiftr_div_pow2 by lia;
           first [arith_only; Z.div_mod_to_equations; lia | Z.div_mod_to_equations; lia]| outK]. }
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2FS.ai2A_r2e_ok RNG1 FR fc spZ lo pv S (-2) _ m4 0 S AddrAUS.f_fa_zalloc_hook AddrAUS.f_fa_zfree_hook 0);
        [exact GEO| exact FP1| exact MI4| exact ZSW4| exact SHZ4| lia| reflexivity| lia| lia| lia| ].
      apply evtF_done. cbv beta.
      cbn [A_i2ModelA.i2k_log A_i2ModelA.i2k_res]. rewrite OKB. cbn [app rev].

      assert (HP4 : AHEAPa L RNG1 (psa_m st1)
                      ([OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p) A (32 + 1 * 7176)]
                       ++ map to_ablock (LB ++ LBL) ++ FK) m4).
      { refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m3 m4 _ HP3 MU4 WM4 _).
        repeat (apply Forall_cons; [cbn [fst snd]; crange b0 Hb0 PB1 PB2 p A|]). apply Forall_nil. }
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP
                    (in_or_app _ _ _ (or_introl (in_map to_ablock _ _ Hb0)))) as (_ & _ & BB0).
      cbn in BB0.
      tr3 ZS0_2_3 m4 MU4 WM4. tr3 ZS88_2_3 m4 MU4 WM4.
      tr3 W48 m4 MU4 WM4. tr3 W56 m4 MU4 WM4. tr3 W64 m4 MU4 WM4. tr3 W72 m4 MU4 WM4. tr3 W80 m4 MU4 WM4.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.ai2A_frame in FRM3. tr3 FRM3 m4 MU4 WM4.

      assert (SZ4 : shz0 psegsAUS m4 (spZ - 8272) 8272).
      { assert (SZ3 : shz0 psegsAUS m3 (spZ - 8272) 8272) by exact SZ3'.
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepLawsA.shz0_keepK; [lia| (Z.div_mod_to_equations; lia)| lia| exact SZ3|].
        intros a Ha. apply (munch_keepA _ _ _ _ MU4);
          [unfold shadow_of, SHB; rewrite Z.shiftr_div_pow2 by lia;
           first [arith_only; Z.div_mod_to_equations; lia | Z.div_mod_to_equations; lia]| outK]. }

      rewrite ES.
      eapply (implMDA_retswapA RESV).
      { apply (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ZLiftSplitA.zliftD_runA (amallocD RESV) afreeD req_fa G0
                        (fun hk : zhooks zghost => zfree hk b) d1 tt (mkG (d_alloc_n d1) (d_sched32 d1) (d_cfg d1) [ZF b])
                        RNG1 st1 _ _ eq_refl)).
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookFWS.zfree_hookA_ok AI RESV G0) as ZFH. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmtS.zfree_hookA in ZFH.
        eapply (ZFH L RNG1 d1 st1 _ m4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                  (spZ - 80) lo A (32 + 1 * 7176) (32 + 1 * 7176) b p []).
        - exact HP4.
        - left. reflexivity.
        - rewrite ED1. cbn [d_blocks sd_alloc_n sd_blocks app blk_lookup]. rewrite N.eqb_refl. reflexivity.
        - exact MI4.
        - exact ST4.
        - exact LOA.
        - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_STACK. lia.
        - (Z.div_mod_to_equations; lia).
        - lia.
        - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aunw. left.
          rewrite !unsigned_lit by (try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.A_I2_RA_ZF; lia).
          split; [lia|].
          split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.uc_stop; intros (X & _); lia|].
          split; [cbn; lia|]. split; [exact (UF NOK)|].
          exact (ITreeAU2.rng_fp_le _ _ _ _ FPLE1 FSTK).
        - rewrite unsigned_lit by lia. lia.
        - rewrite unsigned_lit by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.A_I2_RA_ZF; lia). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.A_I2_RA_ZF. lia.
        - rewrite unsigned_lit by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.A_I2_RA_ZF; lia).
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.A_I2_RA_ZF, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_PC. lia.
        - exact RT4.
        - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact (ITreeAU2.rng_fp_le _ _ _ _ FPLE1 FSTK)| lia| lia].
        - exact (proj1 FP1). }
      intros d' s' RNG' ms' HQ.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmtS.zfree_hook_postA in HQ. cbv beta iota in HQ.
      destruct HQ as (FPLE2 & z0 & z1 & z2 & za0 & za1 & za2 & za3 & za4 & za5 & za6 & za7 & z3 & z4 & z5 & z6 & m5
                      & EMS5 & ED5 & HP5 & PSO5 & MI5 & ST5 & RT5 & PRES5).
      subst ms'.
      assert (URZ : ret_pc (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.A_I2_RA_ZF) = wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.A_I2_RA_ZF)
        by (apply ret_pc_even; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.A_I2_RA_ZF; (Z.div_mod_to_equations; lia)).
      rewrite URZ.

      assert (NPF : ~ In p (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.hb_ids (map to_ablock (LB ++ LBL) ++ FK))).
      { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_hb_ids AI _ _ _ _ _ HP2) as HID.
        change (List.NoDup (p :: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.hb_ids (map to_ablock (LB ++ LBL) ++ FK))) in HID.
        apply List.NoDup_cons_iff in HID. exact (proj1 HID). }
      assert (ELB : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.lb_remove p
                      ([OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p) A (32 + 1 * 7176)]
                       ++ map to_ablock (LB ++ LBL) ++ FK) = map to_ablock (LB ++ LBL) ++ FK).
      { change ([OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                   (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p) A (32 + 1 * 7176)]
                ++ map to_ablock (LB ++ LBL) ++ FK)
          with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p) A (32 + 1 * 7176)
                :: (map to_ablock (LB ++ LBL) ++ FK)).
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.lb_remove.
        rewrite stdpp.list_basics.list.filter_cons_False; [exact (lb_remove_noneA p _ NPF)|].
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_kind OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.abkind_eqb].
        rewrite N.eqb_refl. intros []. }
      rewrite ELB in HP5, PRES5.

      assert (FRM5 : rw_cells psegsAUS m5 (spZ - 80)
                       [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
      { eapply (hpres_rw_cellsA AI _ _ (fun _ => False)); [intros a Ha HC _; exact (PRES5 a Ha HC)| exact FRM3_3|].
        intros x Hx. cbn [cells_size csize Nat.add Z.of_nat] in Hx. split; [left; lia| intros []]. }
      trH W48_3 m5 AI PRES5 b0 Hb0. trH W56_3 m5 AI PRES5 b0 Hb0. trH W64_3 m5 AI PRES5 b0 Hb0.
      trH W72_3 m5 AI PRES5 b0 Hb0. trH W80_3 m5 AI PRES5 b0 Hb0.
      trH ZS0_2_3_3 m5 AI PRES5 b0 Hb0. trH ZS88_2_3_3 m5 AI PRES5 b0 Hb0.
      assert (SHZ5 : shz0 psegsAUS m5 pv 112).
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepLawsA.shz0_keepK; [lia| exact PV8| lia| exact SHZ4|].
        intros a Ha. destruct b0 as [[p0 A0] n0]. cbn [fst snd] in PB1, PB2.
        exact (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmKeepKitSAU.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p0 A0 n0 a HP4
                        (or_intror (in_or_app _ _ _ (or_introl (in_map to_ablock _ _ Hb0))))
                        HP5 (in_or_app _ _ _ (or_introl (in_map to_ablock _ _ Hb0))) ltac:(lia))). }
      assert (SZ5 : shz0 psegsAUS m5 (spZ - 8272) 8272).
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepLawsA.shz0_keepK; [lia| (Z.div_mod_to_equations; lia)| lia| exact SZ4|].
        intros a Ha. apply (PRES5 (shadow_of a)).
        - unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia.
          first [arith_only; Z.div_mod_to_equations; lia | Z.div_mod_to_equations; lia].
        - apply (shadow_clientA AI). lia. }

      assert (FP5 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.ai2A_fp RNG' spZ pv).
      { destruct b0 as [[p0 A0] n0]. cbn [fst snd] in PB1, PB2.
        destruct (blk_fpkA AI L RNG' (psa_m s') _ m5 p0 A0 n0 pv 14 HP5
                   (in_or_app _ _ _ (or_introl (in_map to_ablock _ _ Hb0))) ltac:(lia) ltac:(lia) ltac:(lia)) as (ZA & ZS).
        exact (ai2A_fp_fpkA L _ _ spZ pv FPLE2 ltac:(unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in *; lia)
                 ZA ZS FP1). }
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2FS.ai2A_zf_ok RNG' FR fc spZ lo pv (-2) _ m5 S ra s0 s1 s2 s3 s4 s5 s6 s7 s8);
        [exact GEO| exact FP5| exact ST5| exact MI5| exact FRM5| at_addr W56_3_5| exact SHZ5|].
      intros m6 MU6 WM6 MI6 ST6 Z56_6 SHZ6.
      assert (HP6 : AHEAPa L RNG' (psa_m s') (map to_ablock (LB ++ LBL) ++ FK) m6).
      { refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m5 m6 _ HP5 MU6 WM6 _).
        apply Forall_cons; [| apply Forall_nil]. cbn [fst snd]. right; left. exists (to_ablock b0).
        split; [apply in_or_app; left; apply in_map; exact Hb0| cbn; lia]. }

      unfold A_i2wStmt.i2w_postA. cbv beta iota zeta. rewrite USP.
      split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_le_l _ _ _ _ FPLE1 FPLE2)|].
      do 14 eexists. exists FR, fc, m6, [], [].
      split; [reflexivity|].
      split; [exact FRM0|].
      split; [rewrite ED5; subst d1; cbn [d_blocks sd_blocks sd_alloc_n app blk_remove]; rewrite N.eqb_refl; reflexivity|].
      split; [rewrite ED5; subst d1; cbn [d_alloc_n d_blocks sd_alloc_n sd_blocks]; rewrite m32_smallA by lia; lia|].
      split; [intros b' []|]. split; [constructor|]. split; [exact I|].
      split; [exact HP6|].
      split; [rewrite PSO5; exact PSO|].
      split.
      { rewrite ED5. eapply aef_cells_munchA; [| exact MU6| exact WM6|].
        - eapply (aef_cells_presA AI _ _ m4 m5); [| exact HCI| exact PRES5].
          eapply aef_cells_munchA; [| exact MU4| exact WM4|].
          + eapply aef_cells_munchA; [exact AEF2| exact MU3| exact WM3|].
            intros X n HX. unfold PAEF_BLOCK, PAEF_EXT in HX. cbn [disjoint_from fst snd].
            unfold shadow_of, SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK. rewrite ?Z.shiftr_div_pow2 by lia.
            arith_only; Z.div_mod_to_equations; repeat split; try exact I; lia.
          + intros X n HX. unfold PAEF_BLOCK, PAEF_EXT in HX. cbn [disjoint_from fst snd]. repeat split; try exact I; lia.
        - intros X n HX. unfold PAEF_BLOCK, PAEF_EXT in HX. cbn [disjoint_from fst snd]. repeat split; try exact I; lia. }
      split; [exact MI6|].
      split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HP HP6 RT)|].
      split; [exact ST6|].
      split.
      { unfold stk_shz0, A_i2wStmt.I2W_STACK_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_STACK.
        replace (spZ - (80 + 8192)) with (spZ - 8272) by lia. replace (80 + 8192) with 8272 by lia.
        eapply (shz0_munch_amemA _ m5 m6); [exact SZ5| exact MU6| | lia| (Z.div_mod_to_equations; lia)| lia| lia].
        apply Forall_cons; [| apply Forall_nil]. cbn [fst snd]. unfold amem_rng, HIGHMEM_LO, SHB. lia. }
      split.
      { intros a Ha HC NX. destruct (KEEP2 a Ha HC NX) as [E2 W2].
        pose proof (aclient_splitA AI _ _ _ _ _ _ _ HP HC) as SPL.
        assert (NA : ~ (A <= a < A + 7208)) by (intros R; exact (NEWX a R HC)).
        assert (NP : ~ (pv <= a < pv + 112)) by (intros X; apply NX; left; exact X).
        destruct (PRES5 a Ha (aclient_lowerA AI _ spZ (spZ - 80) a ltac:(lia) HC)) as [E5 W5].
        split; [| intros X; apply WM6, W5, WM4, WM3, W2, X].
        transitivity (m5 (Mem.wa a)); [apply (munch_keepA _ _ _ _ MU6 Ha); outK|]. rewrite E5.
        transitivity (m3 (Mem.wa a)); [apply (munch_keepA _ _ _ _ MU4 Ha); outK|].

        assert (SZ0' : shz0 psegsAUS m (spZ - 8272) 8272) by exact SZ0.
        assert (SZ3 : shz0 psegsAUS m3 (spZ - 8272) 8272) by exact SZ3'.
        destruct (Z_le_gt_dec (shadow_of (spZ - 8272)) a) as [L1|L1];
          [destruct (Z_lt_ge_dec a (shadow_of spZ)) as [L2|L2]|].
        + assert (AI0 : AddrAUS.img_hi <= a < 2^64)
            by (unfold shadow_of, SHB in L1; rewrite Z.shiftr_div_pow2 in L1 by lia;
                match type of L1 with context [?x / ?y] => pose proof (Z.div_mod x y ltac:(cbv; discriminate));
                  pose proof (Z.mod_pos_bound x y ltac:(cbv; reflexivity)) end; lia).
          rewrite (shz0_byteA m3 _ _ a SZ3), (shz0_byteA m _ _ a SZ0'); [reflexivity| | exact AI0| | exact AI0];
            rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.nshz_val by lia;
            unfold shadow_of, SHB in L1, L2 |- *;
            repeat rewrite Z.shiftr_div_pow2 in L1 by lia; repeat rewrite Z.shiftr_div_pow2 in L2 by lia;
            repeat rewrite Z.shiftr_div_pow2 by lia; arith_only; Z.div_mod_to_equations; lia.
        + unfold shadow_of, SHB in L1, L2. rewrite Z.shiftr_div_pow2 in L1 by lia. rewrite Z.shiftr_div_pow2 in L2 by lia.
          transitivity (m2 (Mem.wa a)); [apply (munch_keepA _ _ _ _ MU3 Ha); outK| exact E2].
        + unfold shadow_of, SHB in L1. rewrite Z.shiftr_div_pow2 in L1 by lia.
          transitivity (m2 (Mem.wa a)); [apply (munch_keepA _ _ _ _ MU3 Ha); outK| exact E2]. }
      split; [cbv [zr_rc zret0 Z_STREAM_ERROR]; lia|].
      cbn [zr_rc zr_strm zret0].
      split; [cbv [Z_STREAM_ERROR Z_OK]; lia|]. split; [reflexivity|]. split; [reflexivity|].
      split; [| reflexivity].
      tr3 ZS0_2_3_3_5 m6 MU6 WM6. tr3 ZS88_2_3_3_5 m6 MU6 WM6. tr3 W48_3_5 m6 MU6 WM6. tr3 W64_3_5 m6 MU6 WM6.
      tr3 W72_3_5 m6 MU6 WM6. tr3 W80_3_5 m6 MU6 WM6.
      apply fresh_splitA. split; [exact ZS0_2_3_3_5_3| split; [| exact ZS88_2_3_3_5_3]].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_iinitStmtS.aii_strm. gl W48_3_5_3. gl Z56_6. gl W64_3_5_3. gl W72_3_5_3. at_addr W80_3_5_3.
  Qed.

  Lemma inflateInit2_A_tail :
    forall (L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout),
    forall (RNG : footprint),
    forall (d : DS),
    forall (s : PStateA),
    forall (LB LBL : list ablk3),
    forall (FK : list ablock),
    forall (HA : Z → option Z),
    forall (m : mem),
    forall (ra gp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (lo pv wb : Z),
    forall (HP : AHEAPa L RNG (psa_m s) (@map ablk3 ablock to_ablock (LB ++ LBL) ++ FK) m),
    forall (RV : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok L RESV),
    forall (HCI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.hook_ciA CI),
    forall (LREL : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lbl_relA (@d_blocks aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj d) LBL),
    forall (AEF : @aef_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj psegsAUS PAEF_BLOCK PAEF_EXT m d),
    forall (SCH : 0 <= @d_sched32 aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj d < 2 ^ 32),
    forall (AN0 : 0 <= @d_alloc_n aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj d),
    forall (AN1 : @d_alloc_n aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj d + 1 < 2 ^ 31),
    forall (CFG : @Forall Z (λ b : Z, 0 <= b < 256) (@d_cfg aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj d)),
    forall (IDS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ids_ok (@d_blocks aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj d) (@d_alloc_n aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj d)),
    forall (MI : mem_inv psegsAUS m),
    forall (RT : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m),
    forall (spZ : Z),
    forall (ST : stk psegsAUS m lo spZ),
    forall (LOA : @ATOP rc + 4096 <= lo),
    forall (LOH : 17594333495296 <= lo),
    forall (LOS : lo + (80 + 8192) <= spZ),
    forall (SPT : spZ <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L),
    forall (SP16 : spZ mod 16 = 0),
    forall (SZ0 : stk_shz0 psegsAUS m spZ (80 + 8192)),
    forall (RA2 : @bv_unsigned 64 ra mod 2 = 0),
    forall (FRM0 : frm0 fc),
    forall (U2 : @In (list Z) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.A_HOOK_MRA] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U L)),
    forall (U1 : @In (list Z) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U L)),
    forall (UF : ¬ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_ir2StmtS.ir2_ok wb → @In (list Z) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_PC; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.A_I2_RA_ZF] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U L)),
    forall (VER : bytes_at psegsAUS m A_i2wStmt.A_ZLIB_VERSION_A [Z_to_bv 8 49]),
    forall (vk : Z),
    forall (VSK : u8ro psegsAUS m (shadow_of A_i2wStmt.A_ZLIB_VERSION_A) [Z_to_bv 8 vk]),
    forall (VOK : addr_ok A_i2wStmt.A_ZLIB_VERSION_A vk),
    forall (VKR : 0 <= vk < 256),
    forall (ZS0 : rw_cells psegsAUS m pv [CB 48 (@repeat byte (Z_to_bv 8 0) 48)]),
    forall (ZSW : rw_cells psegsAUS m (pv + 48) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_iinitStmtS.aii_strm 0 0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_fa_zalloc_hook OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_fa_zfree_hook 0)),
    forall (ZS88 : rw_cells psegsAUS m (pv + 88) [CB 24 (@repeat byte (Z_to_bv 8 0) 24)]),
    forall (PV8 : pv mod 8 = 0),
    forall (PV0 : 0 < pv),
    forall (SHZ : shz0 psegsAUS m pv 112),
    forall (PVR : amem_rng pv 112),
    forall (PVI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= pv),
    forall (PVS : pv + 112 <= lo ∨ spZ <= pv),
    forall (b0 : ablk3),
    forall (Hb0 : @In ablk3 b0 (LB ++ LBL)),
    forall (PB1 : b0.1.2 <= pv),
    forall (PB2 : pv + 112 <= b0.1.2 + b0.2),
    forall (FSTK : rng RNG lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L - lo)),
    forall (FSTKS : rng RNG (shadow_of lo) (shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L) - shadow_of lo)),
    forall (FIMG : rng RNG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo)),
    forall (FIMGS : rng RNG (shadow_of OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo) (shadow_of OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi - shadow_of OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo)),
    forall (FPV : rng RNG pv 112),
    forall (FPVS : rng RNG (shadow_of pv) (Z.of_nat (nshz pv 112))),
    forall (WBR : - 2 ^ 31 <= wb < 2 ^ 31),
    forall (AL : 140735332483072 <= @ATOP rc),
    forall (AH : @ATOP rc <= 140737479966720),
    forall (TOP47 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L <= 2 ^ 47),
    forall (FIMG' : rng RNG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo)),
    forall (NZP : Z.of_nat (nshz pv 112) = 14),
    forall (FPVS' : rng RNG (shadow_of pv) 14),
    forall (FVS : rng RNG (shadow_of A_i2wStmt.A_ZLIB_VERSION_A) 1),
    forall (GEO : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.ai2A_geo spZ lo pv),
    forall (FP0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.ai2A_fp RNG spZ pv),
    forall (m1 : mem),
    forall (a5' : word),
    forall (MU1 : munch [(spZ - 80, spZ); (pv + 48, pv + 56)] m m1),
    forall (WM1 : wmono psegsAUS m m1),
    forall (MI1 : mem_inv psegsAUS m1),
    forall (RT1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m1),
    forall (ST1 : stk psegsAUS m1 lo (spZ - 80)),
    forall (FRM1 : rw_cells psegsAUS m1 (spZ - 80) [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]),
    forall (ZSW1 : rw_cells psegsAUS m1 (pv + 48) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_iinitStmtS.aii_strm 0 0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_fa_zalloc_hook OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_fa_zfree_hook 0)),
    forall (SHZ1 : shz0 psegsAUS m1 pv 112),
    forall (HP1 : AHEAPa L RNG (psa_m s) (@map ablk3 ablock to_ablock (LB ++ LBL) ++ FK) m1),
    forall (AEF1 : @aef_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj psegsAUS PAEF_BLOCK PAEF_EXT m1 d),
    forall (b : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.blk),
    forall (gr : Z → Z),
    forall (d1 : DS),
    forall (st1 : PStateA),
    forall (RNG1 : footprint),
    forall (FPLE1 : ITreeAU2.fp_le RNG RNG1),
    forall (t0' t1' t2' a1' a2' a3' a4'' a5'' a6'' a7' t3' t4' t5' t6' : word),
    forall (m2 : mem),
    forall (p : aptrA),
    forall (ED1 : d1 = @sd_alloc_n aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj (@sd_blocks aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj d ([(b, (p, 32 + 1 * 7176))] ++ @d_blocks aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj d)) (m32 (@d_alloc_n aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj d + 1))),
    forall (EB : b = Z.to_N (@d_alloc_n aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj d)),
    forall (A : Z),
    forall (HP2 : AHEAPa L RNG1 (psa_m st1) ([{| OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_kind := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr := A; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size := 32 + 1 * 7176 |}] ++ @map ablk3 ablock to_ablock (LB ++ LBL) ++ FK) m2),
    forall (PSO : psa_so st1 = psa_so s),
    forall (HBLK : ∀ blk : ablock, @In ablock blk [{| OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_kind := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr := A; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size := 32 + 1 * 7176 |}] → rw_cells psegsAUS m2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr blk) [C8 (wz (1 * 7176))] ∧ (∃ body : list byte, rw_cells psegsAUS m2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr blk + 32) [CB (Z.to_nat (1 * 7176)) body]) ∧ rng RNG1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr blk) (32 + 1 * 7176) ∧ rng RNG1 (AsanEmbed.shad (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr blk)) (AsanEmbed.shlen (32 + 1 * 7176 + 7))),
    forall (AEF2 : @aef_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj psegsAUS PAEF_BLOCK PAEF_EXT m2 d1),
    forall (MI2 : mem_inv psegsAUS m2),
    forall (ST2 : stk psegsAUS m2 lo (spZ - 80)),
    forall (RT2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m2),
    forall (HPR : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.hpresA rc CI (@map ablk3 ablock to_ablock (LB ++ LBL) ++ FK) (spZ - 80) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.hook_XA m1 m2),
    forall (FRM2 : rw_cells psegsAUS m2 (spZ - 80) [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]),
    forall (FP1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.ai2A_fp RNG1 spZ pv),
    forall (USP : @bv_unsigned 64 (wz spZ) = spZ),
    forall (UZA : ret_pc (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.A_I2_RA_ZA) = wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.A_I2_RA_ZA),
    forall (KEEP2 : ∀ a : Z, 0 <= a < 2 ^ 64 → @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr rc CI (@map ablk3 ablock to_ablock (LB ++ LBL) ++ FK) spZ a → ¬ A_i2wStmt.i2wX pv a → m2 (wa a) = m (wa a) ∧ (wview psegsAUS m (wa a) ≠ @None byte → wview psegsAUS m2 (wa a) ≠ @None byte)),
    forall (SZ02 : stk_shz0 psegsAUS m2 spZ (80 + 8192)),
    forall (ZS0_2 : rw_cells psegsAUS m2 pv [CB 48 (@repeat byte (Z_to_bv 8 0) 48)]),
    forall (ZSW_2 : rw_cells psegsAUS m2 (pv + 48) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_iinitStmtS.aii_strm 0 0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_fa_zalloc_hook OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_fa_zfree_hook 0)),
    forall (ZS88_2 : rw_cells psegsAUS m2 (pv + 88) [CB 24 (@repeat byte (Z_to_bv 8 0) 24)]),
    forall (HDR : rw_cells psegsAUS m2 A [C8 (wz (1 * 7176))]),
    forall (body : list byte),
    forall (S : Z),
    forall (ES : S = A + 32),
    forall (BODY : rw_cells psegsAUS m2 S [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D7 (Decimal.D6 Decimal.Nil)))))) body]),
    forall (FRB : rng RNG1 A (32 + 1 * 7176)),
    forall (FRBS : rng RNG1 (AsanEmbed.shad A) (AsanEmbed.shlen (32 + 1 * 7176 + 7))),
    forall (NB : 1 <= 32 + 1 * 7176 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AREQMAX),
    forall (ABK : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= A ∧ A + (32 + 1 * 7176) <= 2147446784 ∨ 17594333495296 <= A ∧ A + (32 + 1 * 7176) <= @ATOP rc),
    forall (N0 : 0 <= 32 + 1 * 7176),
    forall (ATP : A + (32 + 1 * 7176) <= @ATOP rc),
    forall (A16 : A mod 16 = 0),
    forall (R1 : rng RNG1 A (32 + 1 * 7176)),
    forall (R2 : rng RNG1 (AsanEmbed.shad A) (AsanEmbed.shlen (32 + 1 * 7176 + 7))),
    forall (ASH : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock_shadow m2 A (32 + 1 * 7176)),
    forall (WRA : wr_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs m2 A (32 + 1 * 7176)),
    forall (CHK : ∃ ch : AsanCtrl.achunk, AsanCtrl.a_live (psa_m st1) !! p = @Some AsanCtrl.achunk ch ∧ AsanCtrl.chunk_size ch = 32 + 1 * 7176 ∧ (AsanCtrl.is_primary (32 + 1 * 7176) = false → A = AsanCtrl.chunk_user_beg ch)),
    forall (RRG : ∃ RLO RHI : Z, RLO mod 4096 = 0 ∧ RHI mod 4096 = 0 ∧ RLO + 64 <= A ∧ A + (32 + 1 * 7176) + 64 <= RHI ∧ rng RNG1 (AsanEmbed.shad RLO) (AsanEmbed.shlen (RHI - RLO)) ∧ wr_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs m2 (AsanEmbed.shad RLO) (AsanEmbed.shlen (RHI - RLO))),
    forall (APV : pv + 112 <= A ∨ A + 7208 <= pv),
    forall (LBODY : @length byte body = Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D7 (Decimal.D6 Decimal.Nil)))))),
    forall (PVR' : 0 <= pv ∧ pv + 112 <= 2147450880 ∨ 17594333495296 <= pv ∧ pv + 112 <= 2 ^ 47),
    forall (SHS : shz0 psegsAUS m2 S 7176),
    forall (SHZ2 : shz0 psegsAUS m2 pv 112),
    forall (AWS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m2 S 7176),
    forall (WSS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG1 S 7176),
    forall (STA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.ai2A_state RNG1 spZ pv S),
    forall (SZH2 : stk_shz0 psegsAUS m2 (spZ - 80) (144 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK)),
    forall (BLK0 : ∃ RLO RHI : Z, RLO mod 4096 = 0 ∧ RHI mod 4096 = 0 ∧ RLO + 64 <= b0.1.2 ∧ b0.1.2 + b0.2 + 64 <= RHI ∧ rng RNG1 (AsanEmbed.shad RLO) (AsanEmbed.shlen (RHI - RLO)) ∧ wr_at psegsAUS m2 (AsanEmbed.shad RLO) (AsanEmbed.shlen (RHI - RLO))),
    forall (WRA0 : wr_at psegsAUS m2 b0.1.2 b0.2),
    forall (NEWX : ∀ a : Z, A <= a < A + 7208 → ¬ @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr rc CI (@map ablk3 ablock to_ablock (LB ++ LBL) ++ FK) spZ a),
    forall (m3 : mem),
    forall (t0x t1x t2x a4x a5x a6x a7x t3x t4x t5x t6x : word),
    forall (MU3 : munch [(spZ - 80 - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK, spZ); (shadow_of (spZ - 80 - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK), shadow_of (spZ - 80)); (pv + 56, pv + 64); (S, S + 7176)] m2 m3),
    forall (WM3 : wmono psegsAUS m2 m3),
    forall (MI3 : mem_inv psegsAUS m3),
    forall (RT3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m3),
    forall (ST3 : stk psegsAUS m3 lo (spZ - 80)),
    forall (SZH3 : stk_shz0 psegsAUS m3 (spZ - 80) (144 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK)),
    forall (FRM3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.ai2A_frame spZ m3 ra s0 s1 s2 s3 s4 s5 s6 s7 s8),
    forall (ZSW3 : rw_cells psegsAUS m3 (pv + 48) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_iinitStmtS.aii_strm 0 S OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_fa_zalloc_hook OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_fa_zfree_hook 0)),
    forall (SHZ3 : shz0 psegsAUS m3 pv 112),
    forall (SC : rw_cells psegsAUS m3 S (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.ai2_zstate pv)),
    forall (SHS3 : shz0 psegsAUS m3 S 7176),
    forall (HP3 : AHEAPa L RNG1 (psa_m st1) ([{| OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_kind := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr := A; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size := 32 + 1 * 7176 |}] ++ @map ablk3 ablock to_ablock (LB ++ LBL) ++ FK) m3),
    forall (Z0 : rw_cells psegsAUS m2 pv [C8 z64]),
    forall (Z8 : rw_cells psegsAUS m2 (pv + 8) [C4 z64]),
    forall (Z16 : rw_cells psegsAUS m2 (pv + 16) [C8 z64]),
    forall (Z24 : rw_cells psegsAUS m2 (pv + 24) [C8 z64]),
    forall (Z32 : rw_cells psegsAUS m2 (pv + 32) [C4 z64]),
    forall (Z40 : rw_cells psegsAUS m2 (pv + 40) [C8 z64]),
    forall (Z88 : rw_cells psegsAUS m2 (pv + 88) [C4 z64]),
    forall (Z96 : rw_cells psegsAUS m2 (pv + 88 + 8) [C8 z64]),
    forall (Z104 : rw_cells psegsAUS m2 (pv + 88 + 16) [C8 z64]),
    forall (Z0_3 : rw_cells psegsAUS m3 pv [C8 z64]),
    forall (Z8_3 : rw_cells psegsAUS m3 (pv + 8) [C4 z64]),
    forall (Z16_3 : rw_cells psegsAUS m3 (pv + 16) [C8 z64]),
    forall (Z24_3 : rw_cells psegsAUS m3 (pv + 24) [C8 z64]),
    forall (Z32_3 : rw_cells psegsAUS m3 (pv + 32) [C4 z64]),
    forall (Z40_3 : rw_cells psegsAUS m3 (pv + 40) [C8 z64]),
    forall (Z88_3 : rw_cells psegsAUS m3 (pv + 88) [C4 z64]),
    forall (Z96_3 : rw_cells psegsAUS m3 (pv + 88 + 8) [C8 z64]),
    forall (Z104_3 : rw_cells psegsAUS m3 (pv + 88 + 16) [C8 z64]),
    forall (ZS0_2_3 : rw_cells psegsAUS m3 pv [CB 48 (@repeat byte (Z_to_bv 8 0) 48)]),
    forall (ZS88_2_3 : rw_cells psegsAUS m3 (pv + 88) [CB 24 (@repeat byte (Z_to_bv 8 0) 24)]),
    forall (W48 : rw_cells psegsAUS m3 (pv + 48) [C8 z64]),
    forall (W56 : rw_cells psegsAUS m3 (pv + 48 + 8) [C8 (wz S)]),
    forall (W64 : rw_cells psegsAUS m3 (pv + 48 + 16) [C8 (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_fa_zalloc_hook)]),
    forall (W72 : rw_cells psegsAUS m3 (pv + 48 + 24) [C8 (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_fa_zfree_hook)]),
    forall (W80 : rw_cells psegsAUS m3 (pv + 48 + 32) [C8 z64]),
    evtF psegsAUS RNG1 (λ ms' : machine_state, @implMDA (option inflate_state * ZRet * DS) RNG1 ((@replayD PStateA aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj (@amallocD rc RESV) (@afreeD rc) (@rev zev (A_i2ModelA.i2k_log wb (@Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.blk * (Z → Z)) (b, gr)) ++ []));;; @modifyD PStateA aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj (λ d0 : DS, @sd_alloc_n aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj d0 (@d_alloc_n aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj d1));;; @retD PStateA aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj (option inflate_state * ZRet) (A_i2ModelA.i2k_res wb (@Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.blk * (Z → Z)) (b, gr)))) d1) st1 (@A_i2wStmt.i2w_postA rc AI ra (wz spZ) gp (wz RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK HA lo pv m) ms') (MS (mkR (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.A_I2_RA_IR) (wz (spZ - 80)) gp (wz RATP_A) t0x t1x t2x (wz (pv + 80)) (wz (pv + 72)) (wz pv) (wz wb) (wz (S + 8)) (wz 16180) a4x a5x a6x a7x (wz (pv + 56)) (wz S) (wz wb) (wz SHB) (wz (shadow_of (pv + 72))) (wz (shadow_of (pv + 80))) (wz (shadow_of (pv + 56))) s9 s10 s11 t3x t4x t5x t6x) FR (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflateReset2) fc (@None word) m3 (seg_rom psegsAUS)).
  Proof using MSETF.
    intros L RNG d s LB LBL FK HA m ra gp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo pv wb HP RV HCI LREL AEF SCH AN0 AN1 CFG IDS MI RT spZ ST LOA LOH LOS SPT SP16 SZ0 RA2 FRM0 U2 U1 UF VER vk VSK VOK VKR ZS0 ZSW ZS88 PV8 PV0 SHZ PVR PVI PVS b0 Hb0 PB1 PB2 FSTK FSTKS FIMG FIMGS FPV FPVS WBR AL AH TOP47 FIMG' NZP FPVS' FVS GEO FP0 m1 a5' MU1 WM1 MI1 RT1 ST1 FRM1 ZSW1 SHZ1 HP1 AEF1 b gr d1 st1 RNG1 FPLE1 t0' t1' t2' a1' a2' a3' a4'' a5'' a6'' a7' t3' t4' t5' t6' m2 p ED1 EB A HP2 PSO HBLK AEF2 MI2 ST2 RT2 HPR FRM2 FP1 USP UZA KEEP2 SZ02 ZS0_2 ZSW_2 ZS88_2 HDR body S ES BODY FRB FRBS NB ABK N0 ATP A16 R1 R2 ASH WRA CHK RRG APV LBODY PVR' SHS SHZ2 AWS WSS STA SZH2 BLK0 WRA0 NEWX m3 t0x t1x t2x a4x a5x a6x a7x t3x t4x t5x t6x MU3 WM3 MI3 RT3 ST3 SZH3 FRM3 ZSW3 SHZ3 SC SHS3 HP3 Z0 Z8 Z16 Z24 Z32 Z40 Z88 Z96 Z104 Z0_3 Z8_3 Z16_3 Z24_3 Z32_3 Z40_3 Z88_3 Z96_3 Z104_3 ZS0_2_3 ZS88_2_3 W48 W56 W64 W72 W80.
    pose proof SC as SCf.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.ai2_zstate, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.ai2_z in SC.
    ung SC F0 (S + 8). ung SC F8 (S + 12). ung SC F12 (S + 16). ung SC F16 (S + 20). ung SC F20 (S + 24).
    ung SC F24 (S + 64). ung SC F64 (S + 68). ung SC F68 (S + 72). ung SC F72 (S + 168). ung SC F168 (S + 808).
    ung SC F808 (S + 1384). ung SC F1384 (S + 4272). ung SC F4272 (S + 7160).
    assert (F12c : rw_cells psegsAUS m3 (S + 12) [C4 (Z_to_bv 64 0)]) by zrecast F12.
    assert (F16c : rw_cells psegsAUS m3 (S + 16) [C4 (Z_to_bv 64 0)]) by zrecast F16.
    assert (F20c : rw_cells psegsAUS m3 (S + 20) [C4 (Z_to_bv 64 0)]) by zrecast F20.
    assert (F64c : rw_cells psegsAUS m3 (S + 64) [C4 (Z_to_bv 64 0)]) by zrecast F64.
    assert (F68c : rw_cells psegsAUS m3 (S + 68) [C4 (Z_to_bv 64 0)]) by zrecast F68.
    assert (F24c : rw_cells psegsAUS m3 (S + 24)
                     [C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); CB 12 (repeat (Z_to_bv 8 0) 12);
                      C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]) by zrecast F24.
    assert (F72c : rw_cells psegsAUS m3 (S + 72)
                     [C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); CB 4 (repeat (Z_to_bv 8 0) 4);
                      C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); CB 12 (repeat (Z_to_bv 8 0) 12);
                      C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); CB 24 (repeat (Z_to_bv 8 0) 24); C8 (Z_to_bv 64 0)])
      by zrecast F72.
    assert (F7160c : rw_cells psegsAUS m3 (S + 7160)
                       [C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); CB 8 (repeat (Z_to_bv 8 0) 8)]) by zrecast SC.

    ung F24c H24 (S + 28). ung F24c H28 (S + 32). ung F24c H32 (S + 36). ung F24c H36 (S + 48).

    ung F72c G72 (S + 76). ung F72c G76 (S + 80). ung F72c G80 (S + 84). ung F72c G84 (S + 88). ung F72c G88 (S + 96).
    ung F72c G96 (S + 104). ung F72c G104 (S + 108). ung F72c G108 (S + 120). ung F72c G120 (S + 128).
    ung F72c G128 (S + 136). ung F72c G136 (S + 160).

    ung F7160c H7160 (S + 7164). ung F7160c H7164 (S + 7168).

    assert (BWP : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m3 (pv + 40) 16
                  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG1 (pv + 40) 16).
    { destruct BLK0 as (RLO & RHI & RL0 & RH0 & RLA & RHA & RRNG & RWR).
      apply (blk_winA RNG1 m3 (pv + 40) 16 RLO RHI RL0 RH0); [lia| lia| lia| lia| lia| | exact RRNG| ].
      - unfold amem_rng, HIGHMEM_LO, SHB. lia.
      - eapply wr_at_transport; [exact RWR| exact WM3]. }

    assert (SZ3' : stk_shz0 psegsAUS m3 spZ (80 + 8192)).
    { eapply (stk_shz0_patchA _ m2 m3 spZ (80 + 8192) 80
                (144 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK) SZ02 MU3 SZH3);
        try (lazymatch goal with |- forall _, _ => fail | _ => idtac end;
               unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK; arith_only; Z.div_mod_to_equations; lia).
      intros x Hx. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in Hx. outK. }
    assert (UIR : ret_pc (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.A_I2_RA_IR) = wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.A_I2_RA_IR)
      by (apply ret_pc_even; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.A_I2_RA_IR; (Z.div_mod_to_equations; lia)).

    eapply evtF_cut; cycle 1.
    { intros ms' HX. exact HX. }
    eapply (A_ir2W.air2A_nf_ok MSETF RNG1 FR fc (spZ - 80) lo pv S wb _ m3
              0 0 0 AddrAUS.f_fa_zalloc_hook AddrAUS.f_fa_zfree_hook 0 0 0
              16180 0 0 0 0 0 0 0 0 0 0 0 0 0 0
              0 0 0 0 0 0 0).
    - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irStmtS.airA_geo, amem_rng, HIGHMEM_LO, SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK.
      repeat split; (Z.div_mod_to_equations; lia).
    - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irStmtS.airA_fp. pose proof FP1 as (FA1 & FA2 & FA3 & FA4).
      pose proof STA as (_ & _ & _ & _ & _ & _ & FA5 & FA6 & _).
      refine (conj FA1 (conj _ (conj FA3 (conj FA4 (conj FA5 FA6))))).
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FA2| |];
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK; lia.
    - exact ST3.
    - exact MI3.
    - exact RT3.
    - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_ir2StmtS.air2A_cells. split.
      { unfold stk_shz0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in SZH3 |- *.
        eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub psegsAUS m3 (spZ - 80 - (144 + 4096)) (144 + 4096));
          [lia| lia| lia| lia| lia| exact SZH3]. }
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irStmtS.airA_cells.
      split; [exact Z16_3|].
      split; [gl Z40_3; gl W48; gl W56; gl W64; gl W72; gl W80; at_addr Z88_3|].
      split; [at_addr Z96_3|].
      split; [exact SHZ3|].
      split; [exact (proj1 BWP)|].
      split.
      { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irkStmtS.airk_state0.
        split; [gl F0; gl F8; gl F12c; at_addr F16c|].
        split; [gl H24; gl H28; at_addr H32|].
        split; [at_addr F24c|].
        split; [gl G96; at_addr G104|].
        split; [gl G120; at_addr G128|].
        split; [at_addr F72c| gl H7160; at_addr H7164]. }
      split; [at_addr F20c|].
      split; [gl F64c; gl F68c; gl G72; gl G76; at_addr G80|].
      split; [at_addr G88| exact SHS3].
    - exact (proj2 BWP).
    - lia.
    - lia.
    - reflexivity.
    - lia.
    - lia.
    - lia.
    - lia.
    - lia.
    - lia.
    - exact WBR.
    - lia.
    - intros N. exfalso. apply N. reflexivity.
    - lia.
    - left. reflexivity.
    -
      exact (inflateInit2_A_ref L RNG d s LB LBL FK HA m ra gp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo pv wb HP RV HCI LREL AEF SCH AN0 AN1 CFG IDS MI RT spZ ST LOA LOH LOS SPT SP16 SZ0 RA2 FRM0 U2 U1 UF VER vk VSK VOK VKR ZS0 ZSW ZS88 PV8 PV0 SHZ PVR PVI PVS b0 Hb0 PB1 PB2 FSTK FSTKS FIMG FIMGS FPV FPVS WBR AL AH TOP47 FIMG' NZP FPVS' FVS GEO FP0 m1 a5' MU1 WM1 MI1 RT1 ST1 FRM1 ZSW1 SHZ1 HP1 AEF1 b gr d1 st1 RNG1 FPLE1 t0' t1' t2' a1' a2' a3' a4'' a5'' a6'' a7' t3' t4' t5' t6' m2 p ED1 EB A HP2 PSO HBLK AEF2 MI2 ST2 RT2 HPR FRM2 FP1 USP UZA KEEP2 SZ02 ZS0_2 ZSW_2 ZS88_2 HDR body S ES BODY FRB FRBS NB ABK N0 ATP A16 R1 R2 ASH WRA CHK RRG APV LBODY PVR' SHS SHZ2 AWS WSS STA SZH2 BLK0 WRA0 NEWX m3 t0x t1x t2x a4x a5x a6x a7x t3x t4x t5x t6x MU3 WM3 MI3 RT3 ST3 SZH3 FRM3 ZSW3 SHZ3 F0 F8 F12 F16 F20 F24 F64 F68 F72 F168 F808 F1384 F4272 SC SHS3 HP3 Z0 Z8 Z16 Z24 Z32 Z40 Z88 Z96 Z104 Z0_3 Z8_3 Z16_3 Z24_3 Z32_3 Z40_3 Z88_3 Z96_3 Z104_3 ZS0_2_3 ZS88_2_3 W48 W56 W64 W72 W80 SCf F12c F16c F20c F64c F68c H24 H28 H32 H36 F24c G72 G76 G80 G84 G88 G96 G104 G108 G120 G128 G136 F72c H7160 H7164 F7160c BWP SZ3' UIR).

    -
      exact (inflateInit2_A_acc L RNG d s LB LBL FK HA m ra gp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo pv wb HP RV HCI LREL AEF SCH AN0 AN1 CFG IDS MI RT spZ ST LOA LOH LOS SPT SP16 SZ0 RA2 FRM0 U2 U1 UF VER vk VSK VOK VKR ZS0 ZSW ZS88 PV8 PV0 SHZ PVR PVI PVS b0 Hb0 PB1 PB2 FSTK FSTKS FIMG FIMGS FPV FPVS WBR AL AH TOP47 FIMG' NZP FPVS' FVS GEO FP0 m1 a5' MU1 WM1 MI1 RT1 ST1 FRM1 ZSW1 SHZ1 HP1 AEF1 b gr d1 st1 RNG1 FPLE1 t0' t1' t2' a1' a2' a3' a4'' a5'' a6'' a7' t3' t4' t5' t6' m2 p ED1 EB A HP2 PSO HBLK AEF2 MI2 ST2 RT2 HPR FRM2 FP1 USP UZA KEEP2 SZ02 ZS0_2 ZSW_2 ZS88_2 HDR body S ES BODY FRB FRBS NB ABK N0 ATP A16 R1 R2 ASH WRA CHK RRG APV LBODY PVR' SHS SHZ2 AWS WSS STA SZH2 BLK0 WRA0 NEWX m3 t0x t1x t2x a4x a5x a6x a7x t3x t4x t5x t6x MU3 WM3 MI3 RT3 ST3 SZH3 FRM3 ZSW3 SHZ3 F0 F8 F12 F16 F20 F24 F64 F68 F72 F168 F808 F1384 F4272 SC SHS3 HP3 Z0 Z8 Z16 Z24 Z32 Z40 Z88 Z96 Z104 Z0_3 Z8_3 Z16_3 Z24_3 Z32_3 Z40_3 Z88_3 Z96_3 Z104_3 ZS0_2_3 ZS88_2_3 W48 W56 W64 W72 W80 SCf F12c F16c F20c F64c F68c H24 H28 H32 H36 F24c G72 G76 G80 G84 G88 G96 G104 G108 G120 G128 G136 F72c H7160 H7164 F7160c BWP SZ3' UIR).

  Qed.

  Theorem inflateInit2_A : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2wStmt.inflateInit2_stmtA AI RESV.
  Proof using MSETF.
    unfold A_i2wStmt.inflateInit2_stmtA.
    intros L RNG d s LB LBL FK HA m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
           lo pv wb HP RV HCI LREL AEF SCH AN0 AN1 CFG IDS MI RT ST LOA LOH LOS SPT SP16 SZ0 TP RA2 FRM0 U2 U1 UF VER VSH ZSF
           PV8 PV0 SHZ PVR PVI PVS PVB FSTK FSTKS FIMG FIMGS FPV FPVS WBR.

    assert (ESP : sp = wz (bv_unsigned sp)) by (symmetry; apply Z_to_bv_bv_unsigned).
    set (spZ := bv_unsigned sp) in *. clearbody spZ. subst sp tp.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    unfold A_i2wStmt.I2W_STACK_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_STACK in LOS, SZ0.
    unfold A_i2wStmt.ZSTRM_SIZE_A in *.

    change (fun hk : zhooks zghost => Inflate.inflateInit2_m ivar_16 hk (mkZCall [] 0 zstrm0) wb)
      with (fun hk : zhooks zghost => sbind (zalloc hk 1 SIZEOF_inflate_state) (fun r => A_i2ModelA.i2k wb r hk)).
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ZLiftSplitA.zliftD_splitA (amallocD RESV) afreeD req_fa G0
              (fun hk : zhooks zghost => zalloc hk 1 SIZEOF_inflate_state)
              (fun r (hk : zhooks zghost) => A_i2ModelA.i2k wb r hk)).
    { intros t sc cf b g E. cbn in E. destruct (aef_bit sc (sched_ext cf) t); injection E as <- <-; split; reflexivity. }
    { intros b t sc cf l a g E. cbv beta in E |- *. rewrite A_i2ModelA.i2k_runA in E |- *. injection E as <- <-. cbn.
      rewrite app_nil_r. reflexivity. }
    { intros b t sc cf l N a g _. exact (N _ _ (A_i2ModelA.i2k_runA req_fa G0 wb b t sc cf [])). }

    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix.
    apply fresh_splitA in ZSF. destruct ZSF as (ZS0 & ZSW & ZS88).
    destruct VSH as (vk & VSK & VOK & VKR).
    assert (FIMG' : rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo)) by exact FIMG.
    assert (NZP : Z.of_nat (nshz pv 112) = 14)
      by (rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.nshz_val by lia; clear - PV8; Z.div_mod_to_equations; lia).
    assert (FPVS' : rng RNG (shadow_of pv) 14) by (rewrite <- NZP; exact FPVS).
    unfold HIGHMEM_LO in *.
    assert (FVS : rng RNG (shadow_of A_i2wStmt.A_ZLIB_VERSION_A) 1).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FIMGS| |];
        unfold A_i2wStmt.A_ZLIB_VERSION_A, shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia. }
    assert (GEO : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.ai2A_geo spZ lo pv).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.ai2A_geo; refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj PVR (conj PVS (conj _ _)))))))));
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK, HIGHMEM_LO; lia. }
    assert (FP0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.ai2A_fp RNG spZ pv).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.ai2A_fp; refine (conj FIMG' (conj _ (conj FPV FPVS')));
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FSTK| |];
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK; lia. }
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2FS.ai2A_enter_ok RNG FR fc spZ lo pv _ m A_i2wStmt.A_ZLIB_VERSION_A vk 0 0 AddrAUS.f_fa_zalloc_hook
              AddrAUS.f_fa_zfree_hook 0 wb);
      [ exact GEO| exact FP0| exact ST| exact MI| exact RT| exact ZSW| exact SHZ| lia| lia| lia| reflexivity| lia| lia
      | unfold A_i2wStmt.A_ZLIB_VERSION_A; lia| exact VER| exact VSK| exact VOK| exact VKR
      | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FIMG'| unfold A_i2wStmt.A_ZLIB_VERSION_A; lia
                                                                  | unfold A_i2wStmt.A_ZLIB_VERSION_A; lia]
      | exact FVS
      | ].
    intros m1 a5' MU1 WM1 MI1 RT1 ST1 FRM1 ZSW1 SHZ1.
    apply evtF_done.

    assert (HP1 : AHEAPa L RNG (psa_m s) (map to_ablock (LB ++ LBL) ++ FK) m1).
    { refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m m1 _ HP MU1 WM1 _).
      constructor; [| constructor; [| constructor]]; cbn [fst snd].
      - left; left; lia.
      - right; left. destruct PVB as (b0 & Hb0 & B1 & B2). exists (to_ablock b0).
        split; [apply in_or_app; left; apply in_map; exact Hb0|].
        destruct b0 as [[p0 A0] n0]. unfold ab3_addr, ab3_size in B1, B2. cbn in B1, B2 |- *. lia. }
    assert (AEF1 : aef_cells psegsAUS PAEF_BLOCK PAEF_EXT m1 d).
    { eapply aef_cells_munchA; [exact AEF| exact MU1| exact WM1|].
      intros X n HX. unfold PAEF_BLOCK, PAEF_EXT in HX. cbn [disjoint_from fst snd]. repeat split; try exact I; lia. }
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ZLiftSplitA.implMDA_bindD_fwdA.
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookFWS.zalloc_hookA_ok AI RESV G0 L RNG d s (map to_ablock (LB ++ LBL) ++ FK) m1);
        [ exact HP1| exact RV| exact HCI| exact MI1| exact ST1| exact LOA
        | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.HOOK_STACK_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_STACK; lia
        | (Z.div_mod_to_equations; lia)| lia| exact U2| exact U1| exact RT1| exact AEF1| exact SCH| lia| exact CFG| lia| cbv [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_iinitStmtS.II_STATE_SIZE SIZEOF_inflate_state]; lia
        | cbv [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.HOOK_HDR_A OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AREQMAX SIZEOF_inflate_state OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_iinitStmtS.II_STATE_SIZE];
          lia
        | exact FSTK| exact FIMG']. }
    intros o d1 st1 RNG1 ms1 HPOST.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmtS.zalloc_hook_postA in HPOST. cbv beta iota in HPOST.
    destruct HPOST as (FPLE1 & t0' & t1' & t2' & a1' & a2' & a3' & a4'' & a5'' & a6'' & a7' & t3' & t4' & t5' & t6' & m2 & nb & NL
                       & EMS & ED1 & HNB & HP2 & PSO & HBLK & AEF2 & MI2 & ST2 & RT2 & HPR).
    subst ms1.

    apply (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ZLiftSplitA.zliftD_runA (amallocD RESV) afreeD req_fa G0
                    (fun hk : zhooks zghost => A_i2ModelA.i2k wb o hk) d1 _ _ RNG1 st1 _ _
                    (A_i2ModelA.i2k_runA req_fa G0 wb o _ _ _ []))).
    cbn [zg_log zg_tick].

    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.ai2A_frame in FRM1.
    assert (FRM2 : rw_cells psegsAUS m2 (spZ - 80) [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { eapply (hpres_rw_cellsA AI); [exact HPR| exact FRM1|]. intros x Hx. cbn [cells_size csize Nat.add Z.of_nat] in Hx.
      split; [left; lia| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.hook_XA, PAEF_BLOCK; lia]. }
    assert (FP1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.ai2A_fp RNG1 spZ pv) by exact (ai2A_fp_monoA _ _ _ _ FPLE1 FP0).
    assert (USP : bv_unsigned (wz spZ) = spZ) by (apply unsigned_lit; lia).
    assert (UZA : ret_pc (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.A_I2_RA_ZA) = wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.A_I2_RA_ZA)
      by (apply ret_pc_even; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.A_I2_RA_ZA; (Z.div_mod_to_equations; lia)).
    rewrite UZA.

    assert (KEEP2 : forall a, 0 <= a < 2^64 ->
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FK) spZ a ->
              ~ A_i2wStmt.i2wX pv a ->
              m2 (Mem.wa a) = m (Mem.wa a) /\ (wview psegsAUS m (Mem.wa a) <> None -> wview psegsAUS m2 (Mem.wa a) <> None)).
    { intros a Ha HC NX. unfold A_i2wStmt.i2wX, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.fp_strmA in NX.
      assert (O1 : outside [(spZ - 80, spZ); (pv + 48, pv + 56)] a).
      { destruct (aclient_splitA AI _ _ _ _ _ _ _ HP HC) as [X|X]; cbn [outside fst snd]; repeat split; try exact I; lia. }
      destruct (HPR a Ha (aclient_lowerA AI _ spZ (spZ - 80) a ltac:(lia) HC) ltac:(intros X; apply NX; right; exact X))
        as [E2 W2].
      split; [rewrite E2; exact (munch_keepA _ _ _ _ MU1 Ha O1)| intros X; apply W2, WM1, X]. }
    assert (SZ02 : stk_shz0 psegsAUS m2 spZ (80 + 8192)).
    { unfold stk_shz0 in *. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepLawsA.shz0_keepK; [lia| (Z.div_mod_to_equations; lia)| lia| exact SZ0|].
      intros a Ra. pose proof (shadow_clientA AI (map to_ablock (LB ++ LBL) ++ FK) (spZ - 80) a ltac:(lia)) as SC.
      assert (SR : SHB <= shadow_of a < SHB + 2^44) by (unfold shadow_of; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
      destruct (HPR (shadow_of a) ltac:(unfold SHB in SR; lia) SC ltac:(unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.hook_XA, PAEF_BLOCK; unfold SHB in SR; lia))
        as [E2 _].
      rewrite E2. apply (munch_keepA _ _ _ _ MU1); [unfold SHB in SR; lia|].
      pose proof PVR as PVR'. unfold amem_rng, HIGHMEM_LO, SHB in PVR'. cbn [outside fst snd]. unfold SHB in SR.
      repeat split; try exact I; lia. }

    assert (ZS0_2 : rw_cells psegsAUS m2 pv [CB 48 (repeat (Z_to_bv 8 0) 48)]).
    { eapply (hpres_rw_cellsA AI); [exact HPR| eapply rw_cells_transport; [exact ZS0| exact MU1| exact WM1|]|].
      + cbn [disjoint_from fst snd cells_size csize]. repeat split; try exact I; lia.
      + intros x Hx. cbn [cells_size csize] in Hx. destruct PVB as (b0 & Hb0 & B1 & B2).
        split; [right; right; left; exists (to_ablock b0); split; [apply in_or_app; left; apply in_map; exact Hb0|]|].
        * destruct b0 as [[p0 A0] n0]. unfold ab3_addr, ab3_size in B1, B2. cbn in B1, B2 |- *. lia.
        * unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.hook_XA, PAEF_BLOCK. lia. }
    assert (ZSW_2 : rw_cells psegsAUS m2 (pv + 48) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_iinitStmtS.aii_strm 0 0 AddrAUS.f_fa_zalloc_hook AddrAUS.f_fa_zfree_hook 0)).
    { eapply (hpres_rw_cellsA AI); [exact HPR| exact ZSW1|].
      intros x Hx. cbn [cells_size csize OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_iinitStmtS.aii_strm Nat.add] in Hx. destruct PVB as (b0 & Hb0 & B1 & B2).
      split; [right; right; left; exists (to_ablock b0); split; [apply in_or_app; left; apply in_map; exact Hb0|]|].
      * destruct b0 as [[p0 A0] n0]. unfold ab3_addr, ab3_size in B1, B2. cbn in B1, B2 |- *. lia.
      * unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.hook_XA, PAEF_BLOCK. lia. }
    assert (ZS88_2 : rw_cells psegsAUS m2 (pv + 88) [CB 24 (repeat (Z_to_bv 8 0) 24)]).
    { eapply (hpres_rw_cellsA AI); [exact HPR| eapply rw_cells_transport; [exact ZS88| exact MU1| exact WM1|]|].
      + cbn [disjoint_from fst snd cells_size csize]. repeat split; try exact I; lia.
      + intros x Hx. cbn [cells_size csize] in Hx. destruct PVB as (b0 & Hb0 & B1 & B2).
        split; [right; right; left; exists (to_ablock b0); split; [apply in_or_app; left; apply in_map; exact Hb0|]|].
        * destruct b0 as [[p0 A0] n0]. unfold ab3_addr, ab3_size in B1, B2. cbn in B1, B2 |- *. lia.
        * unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.hook_XA, PAEF_BLOCK. lia. }
    destruct o as [[b gr]|].
    2: {

      destruct HNB as [-> ->]. cbn [A_i2ModelA.i2k_log A_i2ModelA.i2k_res app rev].
      apply (implMDA_nolog_retA RESV). cbv beta iota.
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2FS.ai2A_za0_ok RNG1 FR fc spZ lo pv _ m2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8);
        [exact GEO| exact FP1| exact ST2| exact MI2| exact FRM2| ].
      intros STF.
      unfold A_i2wStmt.i2w_postA. cbv beta iota zeta. rewrite USP.
      split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_of_le _ _ _ FPLE1)|].
      do 14 eexists. exists FR, fc, m2, [], [].
      split; [reflexivity|]. split; [exact FRM0|].
      split; [subst d1; reflexivity|].
      split; [subst d1; cbn [d_alloc_n sd_alloc_n]; rewrite m32_smallA by lia; lia|].
      split; [intros b0 []|]. split; [constructor|]. split; [exact I|].
      split; [exact HP2|]. split; [exact PSO|]. split; [exact AEF2|].
      split; [exact MI2|]. split; [exact RT2|]. split; [exact STF|].
      split; [unfold A_i2wStmt.I2W_STACK_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_STACK; exact SZ02|].
      split; [exact KEEP2|].
      split; [cbv [zr_rc zret0 Z_MEM_ERROR]; lia|].
      split; [cbv [zr_rc zret0 Z_MEM_ERROR Z_OK]; lia|]. split; [reflexivity|]. split; [reflexivity|].
      split; [| reflexivity].
      apply fresh_splitA. exact (conj ZS0_2 (conj ZSW_2 ZS88_2)). }

    destruct HNB as (EB & p & A & -> & ->).
    destruct (HBLK _ (or_introl eq_refl)) as (HDR & (body & BODY) & FRB & FRBS).
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr] in HDR, BODY, FRB, FRBS.
    unfold req_fa in *. cbv [SIZEOF_inflate_state OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_iinitStmtS.II_STATE_SIZE] in *.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A (32 + 1 * 7176) HP2 (or_introl eq_refl))
      as (NB & (ABK & N0 & ATP & A16) & R1 & R2 & ASH & WRA & CHK & RRG).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in ABK.

    destruct PVB as (b0 & Hb0 & PB1 & PB2).
    assert (APV : pv + 112 <= A \/ A + 7208 <= pv).
    { assert (I1 : In (to_ablock b0) ([OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                                         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p) A (32 + 1 * 7176)]
                                       ++ map to_ablock (LB ++ LBL) ++ FK))
        by (apply in_or_app; right; apply in_or_app; left; apply in_map; exact Hb0).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP2) as ND.
      assert (NE : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p) A
                     (32 + 1 * 7176) <> to_ablock b0).
      { assert (ND' : List.NoDup (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                               (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p) A (32 + 1 * 7176)
                             :: map to_ablock (LB ++ LBL) ++ FK)) by exact ND.
        apply List.NoDup_cons_iff in ND'. destruct ND' as [NI _]. intros E. apply NI. rewrite E.
        exact (in_or_app _ _ _ (or_introl (in_map _ _ _ Hb0))). }
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP2 (or_introl eq_refl) I1 NE)
        as DJ.
      destruct b0 as [[p0 A0] n0]. unfold ab3_addr, ab3_size in PB1, PB2. cbn in DJ, PB1, PB2. lia. }

    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.HOOK_HDR_A in *.
    change (Z.to_nat (1 * 7176)) with 7176%nat in BODY.
    assert (LBODY : length body = 7176%nat) by (destruct BODY as [[[W _] _] _]; exact W).
    remember (A + 32) as S eqn:ES.
    pose proof PVR as PVR'. unfold amem_rng, HIGHMEM_LO, SHB in PVR'.
    assert (SHS : shz0 psegsAUS m2 S 7176).
    { eapply (shz0_of_ablockA m2 A (32 + 1 * 7176) S 7176 ASH); (Z.div_mod_to_equations; lia). }

    assert (SHZ2 : shz0 psegsAUS m2 pv 112).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepLawsA.shz0_keepK; [lia| exact PV8| lia| exact SHZ1|].
      intros a Ha. destruct b0 as [[p0 A0] n0]. unfold ab3_addr, ab3_size in PB1, PB2. cbn [fst snd] in PB1, PB2.
      exact (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmKeepKitSAU.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p0 A0 n0 a HP1
                      (in_or_app _ _ _ (or_introl (in_map to_ablock _ _ Hb0)))
                      HP2 (or_intror (in_or_app _ _ _ (or_introl (in_map to_ablock _ _ Hb0)))) ltac:(lia))). }

    assert (BWS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m2 S 7176
                  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG1 S 7176).
    { destruct RRG as (RLO & RHI & RL0 & RH0 & RLA & RHA & RRNG & RWR).
      apply (blk_winA RNG1 m2 S 7176 RLO RHI RL0 RH0); [lia| lia| lia| lia| lia| | exact RRNG| exact RWR].
      unfold amem_rng, HIGHMEM_LO, SHB. lia. }
    destruct BWS as [AWS WSS].
    assert (STA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.ai2A_state RNG1 spZ pv S).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.ai2A_state, amem_rng, HIGHMEM_LO, SHB. cbv [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_iinitStmtS.II_STATE_SIZE SIZEOF_inflate_state].
      refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ WSS))))))));
        try (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK; (Z.div_mod_to_equations; lia)).
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FRB| lia| lia].
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FRBS| |];
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen,
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, shadow_of, SHB;
          rewrite !Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia. }

    assert (SZH2 : stk_shz0 psegsAUS m2 (spZ - 80) (144 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK)).
    { unfold stk_shz0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK.
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub psegsAUS m2 (spZ - (80 + 8192)) (80 + 8192));
        [lia| lia| lia| lia| lia| exact SZ02]. }

    assert (BLK0 : exists RLO RHI, RLO mod 4096 = 0 /\ RHI mod 4096 = 0 /\ RLO + 64 <= snd (fst b0)
                     /\ snd (fst b0) + snd b0 + 64 <= RHI
                     /\ rng RNG1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad RLO)
                          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen (RHI - RLO))
                     /\ wr_at psegsAUS m2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad RLO)
                          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen (RHI - RLO))).
    { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ (fst (fst b0)) (snd (fst b0)) (snd b0)
                    HP2 (or_intror (in_or_app _ _ _ (or_introl (in_map to_ablock _ _ Hb0))))) as (_ & _ & _ & _ & _ & _ & _ & X).
      exact X. }
    assert (WRA0 : wr_at psegsAUS m2 (snd (fst b0)) (snd b0)).
    { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ (fst (fst b0)) (snd (fst b0)) (snd b0)
                    HP2 (or_intror (in_or_app _ _ _ (or_introl (in_map to_ablock _ _ Hb0))))) as (_ & _ & _ & _ & _ & X & _).
      exact X. }
    unfold ab3_addr, ab3_size in PB1, PB2.

    assert (NEWX : forall a, A <= a < A + 7208 ->
              ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FK) spZ a).
    { intros a Ha HC. destruct HC as [X|[X|[X|X]]].
      - lia.
      - destruct X as (iv & Hiv & R). pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as B.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in B. lia.
      - destruct X as (bb & Hbb & R).
        assert (NE2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p)
                        A (32 + 1 * 7176) <> bb).
        { intros E. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP2) as ND.
          assert (ND' : List.NoDup (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                                     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p) A (32 + 1 * 7176)
                                   :: map to_ablock (LB ++ LBL) ++ FK)) by exact ND.
          apply List.NoDup_cons_iff in ND'. destruct ND' as [NI _]. apply NI. rewrite E. exact Hbb. }
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP2
                      (or_introl eq_refl) (or_intror Hbb) NE2) as DJ.
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in DJ. lia.
      - destruct X as (a' & Ha' & ->).
        assert (A47 : 0 <= a' < 2^47).
        { destruct Ha' as [Ha'|[(iv & Hiv & R)|(cls & A1 & n1 & Hin & R)]]; [lia| |].
          - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as B.
            pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as B'.
            unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in B. lia.
          - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP Hin) as (B0 & _ & B).
            cbn in B0, B. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in B0. lia. }
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF in Ha.
        rewrite Z.shiftr_div_pow2 in Ha by lia. Z.div_mod_to_equations. lia. }

    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2FS.ai2A_zaS_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.AsanCalleeR6a.asan_memset_run6aR_ok
              RNG1 FR fc spZ lo pv S wb _ m2 0 AddrAUS.f_fa_zalloc_hook AddrAUS.f_fa_zfree_hook 0 body
              ra s0 s1 s2 s3 s4 s5 s6 s7 s8);
      [ exact GEO| exact FP1| exact STA| exact ST2| exact MI2| exact RT2| exact SZH2| exact FRM2| exact ZSW_2
      | exact SHZ2| lia| lia| reflexivity| lia| exact WBR| exact BODY| exact LBODY| exact SHS| exact AWS| ].
    intros m3 t0x t1x t2x a4x a5x a6x a7x t3x t4x t5x t6x MU3 WM3 MI3 RT3 ST3 SZH3 FRM3 ZSW3 SHZ3 SC SHS3.
    cbv [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_iinitStmtS.II_STATE_SIZE] in MU3, SHS3.

    assert (HP3 : AHEAPa L RNG1 (psa_m st1)
                    ([OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p) A (32 + 1 * 7176)]
                     ++ map to_ablock (LB ++ LBL) ++ FK) m3).
    { refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m2 m3 _ HP2 MU3 WM3 _).
      repeat (apply Forall_cons; [cbn [fst snd]; crange b0 Hb0 PB1 PB2 p A|]). apply Forall_nil. }

    destruct (z48_cellsA m2 pv ZS0_2) as (Z0 & Z8 & Z16 & Z24 & Z32 & Z40).
    destruct (z24_cellsA m2 (pv + 88) ZS88_2) as (Z88 & Z96 & Z104).
    tr3s Z0 m3 MU3 WM3. tr3s Z8 m3 MU3 WM3. tr3s Z16 m3 MU3 WM3. tr3s Z24 m3 MU3 WM3. tr3s Z32 m3 MU3 WM3.
    tr3s Z40 m3 MU3 WM3. tr3s Z88 m3 MU3 WM3. tr3s Z96 m3 MU3 WM3. tr3s Z104 m3 MU3 WM3.
    tr3s ZS0_2 m3 MU3 WM3. tr3s ZS88_2 m3 MU3 WM3.
    destruct (aii_cellsA m3 (pv + 48) 0 S AddrAUS.f_fa_zalloc_hook AddrAUS.f_fa_zfree_hook 0 ZSW3)
      as (W48 & W56 & W64 & W72 & W80).

    exact (inflateInit2_A_tail L RNG d s LB LBL FK HA m ra gp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo pv wb HP RV HCI LREL AEF SCH AN0 AN1 CFG IDS MI RT spZ ST LOA LOH LOS SPT SP16 SZ0 RA2 FRM0 U2 U1 UF VER vk VSK VOK VKR ZS0 ZSW ZS88 PV8 PV0 SHZ PVR PVI PVS b0 Hb0 PB1 PB2 FSTK FSTKS FIMG FIMGS FPV FPVS WBR AL AH TOP47 FIMG' NZP FPVS' FVS GEO FP0 m1 a5' MU1 WM1 MI1 RT1 ST1 FRM1 ZSW1 SHZ1 HP1 AEF1 b gr d1 st1 RNG1 FPLE1 t0' t1' t2' a1' a2' a3' a4'' a5'' a6'' a7' t3' t4' t5' t6' m2 p ED1 EB A HP2 PSO HBLK AEF2 MI2 ST2 RT2 HPR FRM2 FP1 USP UZA KEEP2 SZ02 ZS0_2 ZSW_2 ZS88_2 HDR body S ES BODY FRB FRBS NB ABK N0 ATP A16 R1 R2 ASH WRA CHK RRG APV LBODY PVR' SHS SHZ2 AWS WSS STA SZH2 BLK0 WRA0 NEWX m3 t0x t1x t2x a4x a5x a6x a7x t3x t4x t5x t6x MU3 WM3 MI3 RT3 ST3 SZH3 FRM3 ZSW3 SHZ3 SC SHS3 HP3 Z0 Z8 Z16 Z24 Z32 Z40 Z88 Z96 Z104 Z0_3 Z8_3 Z16_3 Z24_3 Z32_3 Z40_3 Z88_3 Z96_3 Z104_3 ZS0_2_3 ZS88_2_3 W48 W56 W64 W72 W80).

  Qed.
End I2wA2.
