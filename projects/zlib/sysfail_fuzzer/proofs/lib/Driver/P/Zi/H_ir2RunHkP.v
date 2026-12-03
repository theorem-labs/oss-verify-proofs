(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require U2Kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zi Require H_reset2U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require Import H_reset2P H_ir2RunP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.    

#[local] Abbreviation mem := (word -> option byte).

Section Ir2PHk.
  Variables (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z).
  Hypothesis LO : lo + 48 <= sp.
  Hypothesis SPH : sp <= 2^47.
  Hypothesis PV : 0 < pv /\ pv mod 8 = 0 /\ pv + 256 <= 2^64.
  Hypothesis SS : 0 < S /\ S mod 8 = 0 /\ S + 7176 <= 2^47.
  Hypothesis PVA : pv + 112 <= lo \/ sp <= pv.
  Hypothesis SA : S + 7176 <= lo.

   
  Lemma ir2_free_call_hk : forall (Q : machine_state -> Prop) (m : word -> option byte) (W w opq zf : Z)
      (x1 x2 x3 x4 x5 x6 x7 x9 x13 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < zf < 2^64 -> zf mod 2 = 0 ->
    rw_cells psegsS m (pv + 80) [C8 (Z_to_bv 64 opq)] ->
    evt psegsS Q
      (MS (mkR (Z_to_bv 64 P_IR2_RA_ZF) x2 x3 x4 x5 x6 x7 (Z_to_bv 64 S) x9 (Z_to_bv 64 opq) (Z_to_bv 64 W) (Z_to_bv 64 W)
               (Z_to_bv 64 opq) (Z_to_bv 64 zf) x15 x16 x17 (Z_to_bv 64 pv) (Z_to_bv 64 w) x20
               x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 zf) fc None m (seg_rom psegsS)) ->
    evt psegsS Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 S) x9 (Z_to_bv 64 pv) (Z_to_bv 64 w) (Z_to_bv 64 W) x13
               (Z_to_bv 64 zf) x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_IR2_FREE) fc None m (seg_rom psegsS)).
  Proof using LO SPH PV SS PVA SA.
    intros until x31. intros ZFB ZFE COP K. unfold P_IR2_FREE, P_IR2_RA_ZF in *.
    destruct PV as (PV0 & PV8 & PVH).
     
    zstep. zstep. zstep. zstep. zstep. zstep.
    first [exact K| rewrite ret_pc_even by (first [reflexivity| cbn; lia| lia]); exact K
          | match goal with |- ?G => idtac "FREECALL" G end].
  Qed.

   
  Lemma ir_free_call_hk : forall (Q : machine_state -> Prop) (m : word -> option byte) (W opq zf : Z)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < zf < 2^64 -> zf mod 2 = 0 ->
    rw_cells psegsS m (pv + 80) [C8 (Z_to_bv 64 opq)] ->
    evt psegsS Q
      (MS (mkR (Z_to_bv 64 P_IR_RA_ZF) x2 x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 opq) (Z_to_bv 64 W)
               (Z_to_bv 64 zf) x13 x14 x15 x16 x17 (Z_to_bv 64 S) x19 x20
               x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 zf) fc None m (seg_rom psegsS)) ->
    evt psegsS Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 x10 (Z_to_bv 64 W) (Z_to_bv 64 zf) x13 x14
               x15 x16 x17 (Z_to_bv 64 S) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_IR_FREE) fc None m (seg_rom psegsS)).
  Proof using LO SPH PV SS PVA SA.
    intros until x31. intros ZFB ZFE COP K. unfold P_IR_FREE, P_IR_RA_ZF in *.
    destruct PV as (PV0 & PV8 & PVH).
     
    zstep. zstep.
    first [exact K| rewrite ret_pc_even by (first [reflexivity| cbn; lia| lia]); exact K
          | match goal with |- ?G => idtac "IRFREECALL" G end].
  Qed.
End Ir2PHk.

Section Ir2RunHk.
  Variables (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z).
  Hypothesis LO : lo + 48 <= sp.
  Hypothesis SPH : sp <= 2^47.
  Hypothesis PV : 0 < pv /\ pv mod 8 = 0 /\ pv + 256 <= 2^64.
  Hypothesis SS : 0 < S /\ S mod 8 = 0 /\ S + 7176 <= 2^47.
  Hypothesis PVA : pv + 112 <= lo \/ sp <= pv.
  Hypothesis SA : S + 7176 <= lo.
  Hypothesis IMG : AddrPS.img_hi <= lo.
  Hypothesis SIMG : S + 7176 <= AddrPS.img_lo \/ AddrPS.img_hi <= S.
  Hypothesis PIMG : pv + 112 <= AddrPS.img_lo \/ AddrPS.img_hi <= pv.
  Hypothesis PVS : pv + 112 <= S \/ S + 7176 <= pv.

   
  Lemma ir_run_to_free_hk : forall (Q : machine_state -> Prop) (m : mem) (W rb wbits za zf mode opq : Z)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    ir2_pre sp lo pv S m za zf mode -> zf mod 2 = 0 ->
    rw_cells psegsS m (S + 64) [C4 (Z_to_bv 64 rb)] -> rw_cells psegsS m (S + 68) [C4 (Z_to_bv 64 wbits)] ->
    rw_cells psegsS m (S + 88) [C8 (Z_to_bv 64 W)] ->
    0 <= W < 2^64 -> 0 <= wbits < 2^31 -> 0 <= rb < 2^31 -> ir_frees W rb wbits ->
    rw_cells psegsS m (pv + 80) [C8 (Z_to_bv 64 opq)] ->
    (forall (m1 : mem) (z13 : word),
       munch [(sp - 32, sp)] m m1 -> wmono psegsS m m1 -> mem_inv psegsS m1 -> stk psegsS m1 lo (sp + -32) ->
       ir_frame sp m1 x1 x8 x9 x18 ->
       evt psegsS Q
         (MS (mkR (Z_to_bv 64 P_IR_RA_ZF) (Z_to_bv 64 (sp + -32)) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 (-16180))
                  (Z_to_bv 64 opq) (Z_to_bv 64 W) (Z_to_bv 64 zf) z13 x14 x15 x16 x17
                  (Z_to_bv 64 S) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 zf) fc None m1 (seg_rom psegsS))) ->
    evt psegsS Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_IR) fc None m (seg_rom psegsS)).
  Proof using LO SPH PV SS PVA SA IMG SIMG PIMG PVS.
    intros until x31. intros PRE ZFE C64 C68 C88 WRG WBR RBR FRE COP K.
    pose proof PRE as (ST0 & MI0 & ZS & ZA & ZF & HC & ZAR & ZFR & MR).
    pose proof SS as (S0 & S8 & SH). pose proof PV as (PV0 & PV8 & PVH).
    assert (LO0 : 0 <= lo) by (destruct ST0 as [? _]; assumption).
    eapply (ir_enter F fc sp lo pv S LO SPH PV SS PVA SA); [exact PRE|].
    intros m1 z11 z13 (MU1 & WM1 & MI1 & ST1 & FR1 & ZS1 & ZA1 & ZF1 & HC1).
    assert (TR1 : forall A cs, rw_cells psegsS m A cs ->
       (S <= A /\ A + Z.of_nat (cells_size cs) <= S + 7176) \/ (pv <= A /\ A + Z.of_nat (cells_size cs) <= pv + 112) ->
       rw_cells psegsS m1 A cs).
    { intros A cs C HA. eapply rw_cells_transport; [exact C| exact MU1| exact WM1|]. cbn [disjoint_from]. lia. }
    assert (C64' : rw_cells psegsS m1 (S + 64) [C4 (Z_to_bv 64 rb)]) by (apply TR1; [exact C64| cbn; left; lia]).
    assert (C68' : rw_cells psegsS m1 (S + 68) [C4 (Z_to_bv 64 wbits)]) by (apply TR1; [exact C68| cbn; left; lia]).
    assert (C88' : rw_cells psegsS m1 (S + 88) [C8 (Z_to_bv 64 W)]) by (apply TR1; [exact C88| cbn; left; lia]).
    assert (COP' : rw_cells psegsS m1 (pv + 80) [C8 (Z_to_bv 64 opq)]) by (apply TR1; [exact COP| cbn; right; lia]).
    eapply (ir_win F fc sp lo pv S LO SPH PV SS PVA SA) with (W := W) (rb := rb) (wbits := wbits);
      [exact C64'| exact C68'| exact C88'| exact WRG| exact WBR| exact RBR| exact MI1| |].
    { intros m2 z11' NF. exfalso. exact (NF FRE). }
    intros _.
    eapply (ir_free_call_hk F fc sp lo pv S LO SPH PV SS PVA SA); [exact ZFR| exact ZFE| exact COP'|].
    apply K; assumption.
  Qed.

   
  Lemma ir2_run_to_free_hk : forall (Q : machine_state -> Prop) (m : mem) (wb wr w W za zf mode wbits opq : Z)
      (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    ir2_pre sp lo pv S m za zf mode -> zf mod 2 = 0 -> -2^31 <= wb < 2^31 -> ir2_wb wb = (false, wr, w) ->
    (w = 0 \/ 8 <= w <= 15) ->
    rw_cells psegsS m (S + 68) [C4 (Z_to_bv 64 wbits)] -> rw_cells psegsS m (S + 88) [C8 (Z_to_bv 64 W)] ->
    0 <= W < 2^64 -> 0 <= wbits < 2^31 -> ir2_frees W w wbits -> rw_cells psegsS m (pv + 80) [C8 (Z_to_bv 64 opq)] ->
    (forall (m1 : mem) (j0 : list byte),
       munch [(sp - 48, sp)] m m1 -> wmono psegsS m m1 -> mem_inv psegsS m1 -> stk psegsS m1 lo (sp + -48) ->
       ir2_frame sp m1 j0 x1 x8 x9 x18 x19 ->
       evt psegsS Q
         (MS (mkR (Z_to_bv 64 P_IR2_RA_ZF) (Z_to_bv 64 (sp + -48)) x3 x4 x5 x6 x7 (Z_to_bv 64 S) (Z_to_bv 64 wr)
                  (Z_to_bv 64 opq) (Z_to_bv 64 W) (Z_to_bv 64 W) (Z_to_bv 64 opq) (Z_to_bv 64 zf) x15 x16 x17
                  (Z_to_bv 64 pv) (Z_to_bv 64 w) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 zf) fc None m1 (seg_rom psegsS))) ->
    evt psegsS Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 wb) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_IR2) fc None m (seg_rom psegsS)).
  Proof using LO SPH PV SS PVA SA IMG SIMG PIMG PVS.
    intros until x31. intros PRE ZFE WR OK WOK C68 C88 WRG WBR FRE COP K.
    pose proof PRE as (ST0 & MI0 & ZS & ZA & ZF & HC & ZAR & ZFR & MR).
    pose proof SS as (S0 & S8 & SH). pose proof PV as (PV0 & PV8 & PVH).
    assert (LO0 : 0 <= lo) by (destruct ST0 as [? _]; assumption).
    eapply (ir2_enter_ok F fc sp lo pv S LO SPH PV SS PVA SA); [exact PRE| exact WR| exact OK| exact WOK|].
    intros m1 j0 z12 z13 (MU1 & WM1 & MI1 & ST1 & FR1 & ZS1 & ZA1 & ZF1 & HC1).
    assert (TR1 : forall A cs, rw_cells psegsS m A cs ->
       (S <= A /\ A + Z.of_nat (cells_size cs) <= S + 7176) \/ (pv <= A /\ A + Z.of_nat (cells_size cs) <= pv + 112) ->
       rw_cells psegsS m1 A cs).
    { intros A cs C HA. eapply rw_cells_transport; [exact C| exact MU1| exact WM1|]. cbn [disjoint_from]. lia. }
    assert (C68' : rw_cells psegsS m1 (S + 68) [C4 (Z_to_bv 64 wbits)]) by (apply TR1; [exact C68| cbn; left; lia]).
    assert (C88' : rw_cells psegsS m1 (S + 88) [C8 (Z_to_bv 64 W)]) by (apply TR1; [exact C88| cbn; left; lia]).
    assert (COP' : rw_cells psegsS m1 (pv + 80) [C8 (Z_to_bv 64 opq)]) by (apply TR1; [exact COP| cbn; right; lia]).
    eapply (ir2_win F fc sp lo pv S LO SPH PV SS PVA SA); [exact C68'| exact C88'| exact WRG| exact WBR| lia| |].
    { intros z13' NF. exfalso. exact (NF FRE). }
    intros z13' _.
    eapply (ir2_free_call_hk F fc sp lo pv S LO SPH PV SS PVA SA); [exact ZFR| exact ZFE| exact COP'|].
    apply (K m1 j0); assumption.
  Qed.
End Ir2RunHk.
