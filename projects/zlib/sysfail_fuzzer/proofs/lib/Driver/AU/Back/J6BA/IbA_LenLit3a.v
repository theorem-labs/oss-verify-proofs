(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require LiaFastL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6BP Require Import IbA_LenSym0p. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6BP Require IbA_LenLit3p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbIn6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbCb6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbOut6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbA_Sto6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbA_DistPre. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbA_LenLit1b. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbA_LenLit1c. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbA_LenLit2a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac keepr :=
  repeat match goal with
  | H : forall q, @?P q -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr ?R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr ?R q |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr ?R' ?r] => rewrite (H r) by reflexivity
  end.
Local Ltac fsl Hfr :=
  apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbLib6a.ib_fslot _ _); [exact Hfr | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.ib_fslots; cbn [In]; repeat (first [left; reflexivity | right])].
Local Ltac mfc :=
  split; [intros ? ?; repeat apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.StoreOk.wbytes_grows; assumption|];
  intros ? ? ? ? ? ? ? ? ?; rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.wbytes_inside; rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.length_Z_to_le_bytes;
  first [reflexivity | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; LiaFastL.lia_fast].
Local Ltac is_arithN T :=
  lazymatch T with
  | ?A /\ ?B => is_arithN A; is_arithN B
  | ?A \/ ?B => is_arithN A; is_arithN B
  | ~ ?A => is_arithN A
  | @eq Z _ _ => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Local Ltac keep_arithN :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif is_arithN T then fail else clear H
         end.
Local Ltac lia_kn := first [ (keep_arithN; lia) | lia ].
Definition hd3 (P : Prop) : Prop := P.
Lemma ll_wbytes_indep : forall bs m m' (addr x : word),
  bv_unsigned addr + Z.of_nat (length bs) <= 2 ^ 64 ->
  bv_unsigned addr <= bv_unsigned x < bv_unsigned addr + Z.of_nat (length bs) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes m addr bs x = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes m' addr bs x.
Proof.
  induction bs as [|b rest IH]; intros m m' addr x Hnw Hx; cbn [length] in *; [lia|].
  cbn [wbytes].
  destruct (Z.eq_dec (bv_unsigned x) (bv_unsigned addr)) as [E|NE].
  - assert (Heq : bv_eqb x addr = true) by (unfold bv_eqb; apply Z.eqb_eq; exact E).
    destruct rest as [|b' rest'].
    + cbn [wbytes]. rewrite Heq. reflexivity.
    + assert (Hu1 : bv_unsigned (addr + 1) = bv_unsigned addr + 1) by (apply u_add1; cbn [length] in Hnw; lia).
      rewrite !wbytes_below by (cbn [length] in *; lia). cbv beta. rewrite Heq. reflexivity.
  - assert (Hu1 : bv_unsigned (addr + 1) = bv_unsigned addr + 1) by (apply u_add1; lia).
    apply IH; lia.
Qed.
Lemma ll_wbytes_swap : forall m (a1 a2 : Z) bs1 bs2 (x : word),
  0 <= a1 < 2 ^ 64 -> a1 + Z.of_nat (length bs1) <= 2 ^ 64 -> 0 <= a2 < 2 ^ 64 -> a2 + Z.of_nat (length bs2) <= 2 ^ 64 ->
  (a1 + Z.of_nat (length bs1) <= a2 \/ a2 + Z.of_nat (length bs2) <= a1) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a1) bs1) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a2) bs2 x = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a2) bs2) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a1) bs1 x.
Proof.
  intros m a1 a2 bs1 bs2 x H1 H2 H3 H4 D.
  assert (U1 : bv_unsigned (zw a1) = a1) by (apply u_zw_small; lia).
  assert (U2 : bv_unsigned (zw a2) = a2) by (apply u_zw_small; lia).
  destruct (Z_le_dec a1 (bv_unsigned x)) as [L1|L1]; [destruct (Z_lt_dec (bv_unsigned x) (a1 + Z.of_nat (length bs1))) as [R1|R1]|].
  - rewrite (wbytes_inside _ a2) by lia. apply ll_wbytes_indep; lia.
  - destruct (Z_le_dec a2 (bv_unsigned x)) as [L2|L2]; [destruct (Z_lt_dec (bv_unsigned x) (a2 + Z.of_nat (length bs2))) as [R2|R2]|].
    + rewrite (wbytes_inside _ a1 bs1) by lia. apply ll_wbytes_indep; lia.
    + rewrite (wbytes_inside _ a2) by lia. rewrite (wbytes_inside _ a1) by lia.
      rewrite (wbytes_inside _ a1) by lia. rewrite (wbytes_inside _ a2) by lia. reflexivity.
    + rewrite (wbytes_inside _ a2) by lia. rewrite (wbytes_inside _ a1) by lia.
      rewrite (wbytes_inside _ a1) by lia. rewrite (wbytes_inside _ a2) by lia. reflexivity.
  - destruct (Z_le_dec a2 (bv_unsigned x)) as [L2|L2]; [destruct (Z_lt_dec (bv_unsigned x) (a2 + Z.of_nat (length bs2))) as [R2|R2]|].
    + rewrite (wbytes_inside _ a1 bs1) by lia. apply ll_wbytes_indep; lia.
    + rewrite (wbytes_inside _ a2) by lia. rewrite (wbytes_inside _ a1) by lia.
      rewrite (wbytes_inside _ a1) by lia. rewrite (wbytes_inside _ a2) by lia. reflexivity.
    + rewrite (wbytes_inside _ a2) by lia. rewrite (wbytes_inside _ a1) by lia.
      rewrite (wbytes_inside _ a1) by lia. rewrite (wbytes_inside _ a2) by lia. reflexivity.
Qed.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Section Flush.
  Variable v : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.ibcv.
  Hypothesis C : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.ibctx v.
  Variable RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbFp6a.IBFP v RNG.
  Local Abbreviation S := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_S v). Local Abbreviation FA := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.fa_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_sp v)). Local Abbreviation CP := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_CP v).
  Local Abbreviation W := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_W v). Local Abbreviation WN := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_WN v). Local Abbreviation CSP := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_CSP v).
  Local Abbreviation NF := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_NF v).
  Lemma ll_arm_lit_flushA : forall (b : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (here : Z),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.IBMEM v b I0 M -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.IBFIXL v R -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbA_Sto6a.IBVARS3S (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b) R -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.code_op here) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 17 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (NF + 32) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 28 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 2 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (S + 108) 4 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.code_val here) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 376) 8 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b))) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 272) 8 ((S + 108) / 2 ^ 3 + 2147450880) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b)) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.LEN -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_length (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b)) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.code_val here -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.code_op here = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.code_val here < 256 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b)) = 0 -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b)) -> 0 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_wsize (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b)) < 2 ^ 31 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b)) <= WN -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_wsize (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b)) <= WN ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_wsize (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b)) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_window (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b))) ->
    (forall j, 0 <= j < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_wsize (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b)) -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_window (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b))) j < 256) ->
    0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ibo_total (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_o b) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.IB_OUT_MAX -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ibo_calls (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_o b) < 2 ^ 62 ->
    0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ibo_h (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_o b) < 2 ^ 64 ->
    exists R' M' pc', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbA_DistPre.ls_E) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.ib_arm_post v (match OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6BP.IbA_LenSym0p.len_k here b with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.BOk _ _ b2 => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.BOk bool true b2 | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.BOut _ b2 => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.BOut bool b2 end)
                     M R' M' pc'.
  Proof using C FP.
    intros b I0 R M here HM HF HV G11 G17 G28 C92 C376 C272 Hm Hlen Hop Hval L0 Hp Hws HpN HwN Hwl Hwb Hto Hca Hhh.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_CP v C) as (CC1 & CC2 & CC3). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_CSP v C) as (CC'1 & CC'2 & CC'3). pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE, IB_NFR in *.
    pose proof (bx_W8 v C) as W8. pose proof (bx_o_S v C) as OS.
    assert (CST : IB_CSTK = 16384) by reflexivity.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (P47 : CP + 48 <= 2 ^ 47) by (clear - Am_P CC1; unfold amem_rng, SHB, HIGHMEM_LO in Am_P; lia).
    assert (W47 : W + WN <= 2 ^ 47) by (clear - Am_W CW1; unfold amem_rng, SHB, HIGHMEM_LO in Am_W; lia).
    assert (AmF : amem_rng FA 504) by (clear - Am_F Fa1 Fa2; unfold amem_rng in *; lia).
    assert (DSC : hd3 (S + 7176 <= CP \/ CP + 48 <= S)) by exact (bx_d_SC v C).
    assert (DCW : hd3 (CP + 48 <= W \/ W + WN <= CP)) by exact (bx_d_CW v C).
    assert (DSW : hd3 (S + 7176 <= W \/ W + WN <= S)) by exact (bx_d_SW v C).
    assert (DSF : S + 7176 <= FA \/ FA + 504 <= S).
    { assert (P : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sS v C x Hx))) as H. lia. }
      pose proof (ptw_iv S 7176 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    assert (DCF : hd3 (CP + 48 <= FA \/ FA + 504 <= CP)).
    { unfold hd3. assert (P : forall x, CP <= x < CP + 48 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sC v C x Hx))) as H. lia. }
      pose proof (ptw_iv CP 48 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    assert (DWF : hd3 (W + WN <= FA \/ FA + 504 <= W)).
    { unfold hd3. assert (P : forall x, W <= x < W + WN -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sW v C x Hx))) as H. lia. }
      pose proof (ptw_iv W WN FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    assert (DCs : hd3 (CSP <= CP \/ CP + 48 <= CSP - 8)).
    { unfold hd3. assert (P : forall x, CP <= x < CP + 48 -> ~ (CSP - 16384 <= x < CSP - 16384 + 16384)).
      { intros x Hx. pose proof (proj1 (bx_d_sC v C x Hx)) as H. lia. }
      pose proof (ptw_iv CP 48 (CSP - 16384) 16384 ltac:(lia) ltac:(lia) P). lia. }
    assert (DWs : hd3 (CSP <= W \/ W + WN <= CSP - 8)).
    { unfold hd3. assert (P : forall x, W <= x < W + WN -> ~ (CSP - 16384 <= x < CSP - 16384 + 16384)).
      { intros x Hx. pose proof (proj1 (bx_d_sW v C x Hx)) as H. lia. }
      pose proof (ptw_iv W WN (CSP - 16384) 16384 ltac:(lia) ltac:(lia) P). lia. }
    pose proof HF as (F2 & F8 & F9 & F23 & F3 & F4).
    pose proof (bm_fr _ _ _ _ HM) as Hfr.
    set (ws := is_wsize (w_s (b_w b))) in *.
    pose proof (bm_sh _ _ _ _ HM) as (G1s & G2s & ZS & ZZ & Zc & Zw & _ & _ & _ & _ & _ & _ & Stk).
    pose proof (bm_wsize _ _ _ _ HM) as Cws. pose proof (bm_window _ _ _ _ HM) as CW.
    pose proof (bm_win _ _ _ _ HM) as Swin.
    pose proof (code_val_range here) as Rv.
    rewrite Hop in G11. rewrite L0 in C376.
    pose proof (ll_flush RNG M R FA S W ws CP F9 G11) as HFL.
    specialize (HFL ltac:(lia)).
    specialize (HFL ltac:(lia) CS3).
    specialize (HFL ltac:(lia)).
    specialize (HFL ltac:(lia)).
    specialize (HFL ltac:(lia) DSF Am_S AmF ZS C376).
    specialize (HFL ltac:(fsl Hfr)).
    specialize (HFL ltac:(fsl Hfr)).
    specialize (HFL ltac:(fsl Hfr)).
    specialize (HFL ltac:(fsl Hfr)).
    specialize (HFL ltac:(fsl Hfr)).
    specialize (HFL ltac:(fsl Hfr)).
    specialize (HFL ltac:(fsl Hfr)).
    specialize (HFL ltac:(fsl Hfr) CW Cws).
    specialize (HFL ltac:(intros x Hx; apply (bm_map_S _ _ _ _ HM); lia)).
    specialize (HFL ltac:(intros x Hx; apply (bm_map_f _ _ _ _ HM); lia)).
    specialize (HFL ltac:(intros x Hx; apply (bm_map_f _ _ _ _ HM); lia) (fp_frame472 v RNG FP C) (fp_S v RNG FP) (fp_shS v RNG FP C)).
    destruct HFL as (R1 & MS1 & R1_10 & R1_11 & R1_12 & R1_1 & FR1).
    set (Mp := wbytes M (zw (FA + 328)) (Z_to_le_bytes 8 W)) in *.
    set (Mpre := wbytes (wbytes Mp (zw (S + 76)) (Z_to_le_bytes 4 ws)) (zw (FA + 376)) (Z_to_le_bytes 8 ws)) in *.
    set (Mb := wbytes Mp (zw (FA + 376)) (Z_to_le_bytes 8 ws)).
    assert (SW : forall x, Mpre x = wbytes Mb (zw (S + 76)) (Z_to_le_bytes 4 ws) x).
    { intros x. subst Mpre Mb. apply ll_wbytes_swap; rewrite ?length_Z_to_le_bytes; lia. }
    assert (CwX : forall a n vv, cell s6a_segs M a n vv -> 0 <= a -> a + Z.of_nat n <= 2 ^ 64 ->
                  (a + Z.of_nat n <= S + 76 \/ S + 80 <= a) -> (a + Z.of_nat n <= FA + 376 \/ FA + 384 <= a) ->
                  (a + Z.of_nat n <= FA + 328 \/ FA + 336 <= a) ->
                  cell s6a_segs Mpre a n vv).
    { intros a n vv Hc H1 H2 H3 H4 H5. subst Mpre Mp.
      apply cell_write_other; [apply cell_write_other; [apply cell_write_other; [exact Hc | ..] | ..] | ..];
        rewrite ?length_Z_to_le_bytes; lia. }
    assert (A1 : agree_out [(FA + 328, 8); (S + 76, 4); (FA + 376, 8)] M Mpre).
    { intros x Hx. cbn [in_franges] in Hx. subst Mpre Mp.
      rewrite (wbytes_inside _ (FA + 376)), (wbytes_inside _ (S + 76)), (wbytes_inside _ (FA + 328));
        rewrite ?length_Z_to_le_bytes; try reflexivity; lia. }
    assert (RET : ret_ok (zw ll_OR)) by exact ll_OR_ret.
    destruct (bm_ctx _ _ _ _ HM) as (Cinp & Cinn & Csrv & Ctot & Ccal & Cstp & Chh).
    assert (Zw0 : shz0 s6a_segs M W WN) by (apply shz_shz0; [lia | lia | exact W8 | exact Zw]).
    assert (ShS : forall y, shadow_of W <= y < shadow_of W + Z.of_nat (nshz W WN) -> ~ (S + 76 <= y < S + 80)).
    { intros y Hy Hin. apply (no_shadow_in S 7176 W WN y Am_S Am_W ltac:(lia) ltac:(lia) Hy). }
    assert (ShC : forall y, shadow_of CP <= y < shadow_of CP + Z.of_nat (nshz CP 48) -> ~ (S + 76 <= y < S + 80)).
    { intros y Hy Hin. apply (no_shadow_in S 7176 CP 48 y Am_S Am_P ltac:(lia) ltac:(lia) Hy). }
    assert (ShSf : forall y, shadow_of W <= y < shadow_of W + Z.of_nat (nshz W WN) -> ~ (FA <= y < FA + 504)).
    { intros y Hy Hin. apply (no_shadow_in FA 504 W WN y AmF Am_W ltac:(lia) ltac:(lia) Hy). }
    assert (ShCf : forall y, shadow_of CP <= y < shadow_of CP + Z.of_nat (nshz CP 48) -> ~ (FA <= y < FA + 504)).
    { intros y Hy Hin. apply (no_shadow_in FA 504 CP 48 y AmF Am_P ltac:(lia) ltac:(lia) Hy). }
    assert (Sc : forall y, shadow_of CP <= y < shadow_of CP + Z.of_nat (nshz CP 48) ->
                  ~ (CSP - 16384 <= y < CSP - 16384 + 16384) /\ ~ (CP <= y < CP + 48)).
    { intros y Hy. split.
      - intros Hin. apply (ShadowSym.shadow_rng_apart (CSP - 16384) 16384 CP 48 Am_C Am_P ltac:(lia) y Hy). left. exact Hin.
      - intros Hin. apply (ShadowSym.shadow_rng_apart CP 48 CP 48 Am_P Am_P ltac:(lia) y Hy). left. exact Hin. }
    assert (Swp' : forall y, shadow_of W <= y < shadow_of W + Z.of_nat (nshz W WN) ->
                  ~ (CSP - 16384 <= y < CSP - 16384 + 16384) /\ ~ (CP <= y < CP + 48)).
    { intros y Hy. split.
      - intros Hin. apply (ShadowSym.shadow_rng_apart (CSP - 16384) 16384 W WN Am_C Am_W ltac:(lia) y Hy). left. exact Hin.
      - intros Hin. apply (ShadowSym.shadow_rng_apart CP 48 W WN Am_P Am_W ltac:(lia) y Hy). left. exact Hin. }
    pose proof (nshz_pos CP 48 ltac:(lia) ltac:(lia)) as NC. pose proof (nshz_pos W WN ltac:(lia) ltac:(lia)) as NW.
    assert (D4' : hd3 (shadow_of CP + Z.of_nat (nshz CP 48) <= CSP - 8 \/ CSP <= shadow_of CP)). unfold hd3.
    { pose proof (ptw_iv (shadow_of CP) (Z.of_nat (nshz CP 48)) (CSP - 16384) 16384 ltac:(lia) ltac:(lia)
                    (fun y Hy => proj1 (Sc y Hy))). lia. }
    assert (D5' : hd3 (shadow_of CP + Z.of_nat (nshz CP 48) <= CP \/ CP + 48 <= shadow_of CP)). unfold hd3.
    { pose proof (ptw_iv (shadow_of CP) (Z.of_nat (nshz CP 48)) CP 48 ltac:(lia) ltac:(lia)
                    (fun y Hy => proj2 (Sc y Hy))). lia. }
    assert (D6' : hd3 (shadow_of W + Z.of_nat (nshz W WN) <= CSP - 8 \/ CSP <= shadow_of W)). unfold hd3.
    { pose proof (ptw_iv (shadow_of W) (Z.of_nat (nshz W WN)) (CSP - 16384) 16384 ltac:(lia) ltac:(lia)
                    (fun y Hy => proj1 (Swp' y Hy))). lia. }
    assert (D7' : hd3 (shadow_of W + Z.of_nat (nshz W WN) <= CP \/ CP + 48 <= shadow_of W)). unfold hd3.
    { pose proof (ptw_iv (shadow_of W) (Z.of_nat (nshz W WN)) CP 48 ltac:(lia) ltac:(lia)
                    (fun y Hy => proj2 (Swp' y Hy))). lia. }
    pose proof (ib_out_run RNG Mpre R1 CSP CP W ws W WN (is_window (w_s (b_w b))) (b_o b) (zw ll_OR) R1_10 R1_11 R1_12 R1_1 RET) as HOR.
    specialize (HOR ltac:(keepr; exact F2)).
    specialize (HOR ltac:(lia) CC3).
    specialize (HOR ltac:(lia)).
    specialize (HOR ltac:(lia)).
    specialize (HOR ltac:(lia)).
    specialize (HOR ltac:(lia)).
    specialize (HOR ltac:(lia) CC'3 Hto Hca Hhh Hwb).
    specialize (HOR ltac:(apply CwX; [exact Ctot | lia | lia | unfold hd3 in DSC; lia | unfold hd3 in DCF; lia
                                 | unfold hd3 in DCF; lia])).
    specialize (HOR ltac:(apply CwX; [exact Ccal | lia | lia | unfold hd3 in DSC; lia | unfold hd3 in DCF; lia
                                 | unfold hd3 in DCF; lia])).
    specialize (HOR ltac:(apply CwX; [exact Cstp | lia | lia | unfold hd3 in DSC; lia | unfold hd3 in DCF; lia
                                 | unfold hd3 in DCF; lia])).
    specialize (HOR ltac:(apply CwX; [exact Chh | lia | lia | unfold hd3 in DSC; lia | unfold hd3 in DCF; lia
                                 | unfold hd3 in DCF; lia])).
    specialize (HOR ltac:(intros j Hj; apply CwX; [apply Swin; lia | lia | lia | unfold hd3 in DSW; lia | unfold hd3 in DWF; lia
                                              | unfold hd3 in DWF; lia])).
    specialize (HOR ltac:(apply CwX; [exact G1s | unfold A_SHGOT; lia | unfold A_SHGOT; lia | unfold A_SHGOT; lia
                                 | unfold A_SHGOT; lia | unfold A_SHGOT; lia])).
    specialize (HOR ltac:(apply CwX; [exact G2s | unfold A_SHVAR; lia | unfold A_SHVAR; lia | unfold A_SHVAR; lia
                                 | unfold A_SHVAR; lia | unfold A_SHVAR; lia])).
    specialize (HOR ltac:(eapply shz0_agree; [exact A1 | intros y Hy Hin; cbn [in_franges] in Hin;
                                          destruct Hin as [Hin|[Hin|[Hin|[]]]];
                                          [exact (ShCf y Hy ltac:(lia)) | exact (ShC y Hy ltac:(lia)) | exact (ShCf y Hy ltac:(lia))]
                                         | exact Zc])).
    specialize (HOR ltac:(lia)).
    specialize (HOR ltac:(lia)).
    specialize (HOR ltac:(lia)).
    specialize (HOR ltac:(lia)).
    specialize (HOR ltac:(lia)).
    specialize (HOR ltac:(eapply shz0_agree; [exact A1 | intros y Hy Hin; cbn [in_franges] in Hin;
                                          destruct Hin as [Hin|[Hin|[Hin|[]]]];
                                          [exact (ShSf y Hy ltac:(lia)) | exact (ShS y Hy ltac:(lia)) | exact (ShSf y Hy ltac:(lia))]
                                         | exact Zw0]) DCs).
    specialize (HOR ltac:(unfold hd3 in DWs; lia)).
    specialize (HOR ltac:(unfold hd3 in DCW; lia) D4' D5' D6' D7').
    specialize (HOR ltac:(intros x Hx; subst Mpre Mp; apply wbytes_grows, wbytes_grows, wbytes_grows, (bm_map_cs _ _ _ _ HM); lia)).
    specialize (HOR ltac:(intros x Hx; subst Mpre Mp; apply wbytes_grows, wbytes_grows, wbytes_grows, (bm_map_C _ _ _ _ HM); lia) (fp_cstk16 v RNG FP C) (fp_CP v RNG FP) (fp_img v RNG FP) (fp_shCP v RNG FP C) (fp_W v RNG FP) (fp_shW v RNG FP)).
    destruct HOR as (R2 & M2 & MS2 & R2_10 & R2_2 & FR2 & Ct2 & Cc2 & Cs2 & Ch2 & G2 & E2).
    cbv zeta in R2_10, Ct2, Cc2, Cs2, Ch2.
    set (o' := fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_out (b_o b) (arr_slice (is_window (w_s (b_w b))) 0 ws))) in *.
    assert (HMb : IBMEM v (bput b 0) I0 Mb).
    { subst Mb Mp. apply (ibmem_f400 v _ I0 _ ws C).
      pose proof (ibmem_put v b I0 M 0 C HM ltac:(lia)) as HP0. rewrite Z.add_0_r in HP0. exact HP0. }
    pose proof (ibmem_room v C b 0 I0 Mb M2 o' HMb ltac:(lia)
                  ltac:(intros x Hx; apply G2; rewrite SW; exact Hx)
                  ltac:(intros x X1 X2 X3; rewrite (E2 x X1 X2 X3); apply SW)
                  Ct2 Cc2 Cs2 Ch2) as HM2.
    assert (MF2 : ib_mframe v M M2).
    { split; [intros x Hx; apply G2; subst Mpre Mp; apply wbytes_grows, wbytes_grows, wbytes_grows, Hx|].
      intros x X1 X2 X3 X4 X5 X6 X7 X8.
      rewrite E2 by (intros H; first [apply X3; unfold IB_CSTK in *; lia | apply X7; left; lia | apply X7; right; exact H]).
      apply A1. cbn [in_franges]. first [ (clear - X1 X5 Fa1; lia) | (clear - X1 X2 X3 X4 X5 X6 X7 X8 Fa1 Fa2 CS1 CS2 CS3 CC1 CC2 CC3 CNF1 CNF2 CNF3 CC'1 CC'2 CC'3 Csp1 Csp2 Csp3 Csp4 CW1 CW2 CW3 CST S47 P47 W47 W8 OS; lia) | (keep_arithN; lia) | (lia) ]. }
    assert (A2 : agree_out [(FA + 328, 8); (S + 76, 4); (FA + 376, 8); (CSP - 8, 8); (CP + 16, 20); (CP + 40, 8)] M M2).
    { intros x Hx. cbn [in_franges] in Hx. rewrite E2 by lia. apply A1. cbn [in_franges]. lia. }
    pose proof (bx_d_fC v C) as DfC. unfold IB_CSTK in DfC.
    assert (C2 : forall a n vv, cell s6a_segs M a n vv -> 0 <= a -> a + Z.of_nat n <= 2 ^ 64 ->
                 ((S <= a /\ a + Z.of_nat n <= S + 7176 /\ (a + Z.of_nat n <= S + 76 \/ S + 80 <= a))
                  \/ (FA <= a /\ a + Z.of_nat n <= FA + 328)
                  \/ (FA + 336 <= a /\ a + Z.of_nat n <= FA + 376)
                  \/ (FA + 384 <= a /\ a + Z.of_nat n <= FA + 504 /\ a + Z.of_nat n <= bc_sp v)) ->
                 cell s6a_segs M2 a n vv).
    { intros a n vv Hc H1 H2 H3. eapply cell_agree_out; [exact A2 | | lia | lia | exact Hc].
      intros x Hx Hin. cbn [in_franges] in Hin. unfold hd3 in DSC, DCF.
      assert (NCs : ~ (CSP - 8 <= x < CSP)).
      { destruct H3 as [H3|[H3|[H3|H3]]].
        - pose proof (proj1 (bx_d_sS v C x ltac:(lia_kn))) as N. unfold IB_CSTK in N. lia_kn.
        - lia_kn.
        - lia_kn.
        - lia_kn. }
      destruct H3 as [H3|[H3|[H3|H3]]]; first [ (clear - H1 H2 H3 NCs Hx Hin DSC DCF DSF; lia) | (clear - H1 H2 H3 NCs Hx Hin DSC DCF DfC DSF Fa1 Fa2 CS1 CS2 CS3 CC1 CC2 CC3 CNF1 CNF2 CNF3 CC'1 CC'2 CC'3 Csp1 Csp2 Csp3 Csp4 CW1 CW2 CW3 CST S47 P47 W47 W8 OS; lia) | (keep_arithN; lia) | (lia) ]. }
    assert (R2_9 : getr R2 9 = zw FA) by (keepr; exact F9).
    assert (C472 : cell s6a_segs M2 (FA + 472) 8 (NF + 32))
      by (apply C2; [fsl Hfr | lia | cbn; lia | right; right; right; cbn; lia]).
    assert (A3 : agree_out [(CSP - 8, 8); (CP + 16, 20); (CP + 40, 8)] Mpre M2)
      by (intros x Hx; cbn [in_franges] in Hx; apply E2; lia).
    assert (C376b : cell s6a_segs M2 (FA + 376) 8 ws).
    { eapply cell_agree_out; [exact A3 | | lia | lia |].
      - intros x Hx Hin. cbn [in_franges] in Hin. unfold hd3 in DCF. cbn in Hx. lia.
      - subst Mpre. apply cell_write_same; lia. }
    assert (C328b : cell s6a_segs M2 (FA + 328) 8 W).
    { eapply cell_agree_out; [exact A3 | | lia | lia |].
      - intros x Hx Hin. cbn [in_franges] in Hin. unfold hd3 in DCF. cbn in Hx. lia.
      - subst Mpre Mp. apply cell_write_other; [apply cell_write_other; [apply cell_write_same; lia | ..] | ..];
          rewrite ?length_Z_to_le_bytes; lia. }
    rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6BP.IbA_LenLit3p.len_k_lit_flush b here Hop L0). cbv zeta. fold ws. fold o'. rewrite Hlen.
    destruct (snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_out (b_o b) (arr_slice (is_window (w_s (b_w b))) 0 ws))) eqn:Est;
      try rewrite Est in R2_10; cbv beta iota.
    -
      destruct (ll_or_stop RNG M2 R2 FA NF 1 R2_10 ltac:(lia) ltac:(lia) R2_9 ltac:(lia) ltac:(lia) C472
                  (fp_frame472 v RNG FP C))
        as (R3 & MS3 & R3_10 & R3_18 & R3_17 & FR3).
      exists R3, M2, pcb_leave.
      split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3))|].
      unfold ib_arm_post.
      split; [exact MF2|]. split; [reflexivity|].
      split; [exists I0, 0; exact (ibmem_ret v _ _ _ I0 _ Z_BUF_ERROR HM2)|].
      split; [unfold IBFIX; keepr; rewrite R2_2; keepr; split; [reflexivity | exact (proj2 HF)]|].
      split.
      { unfold IBVARSL, room_w. cbn [b_w set_ret w_r wset_r irset_ret irset_left irset_put ir_have].
        split; [keepr; exact (proj2 (proj2 HV)) | exact R3_17]. }
      cbn [b_w set_ret room_w w_r wset_r irset_ret irset_left irset_put ir_left ir_ret].
      split; [exact C376b|].
      split; [exact R3_10 | exact R3_18].
    -
      destruct (ll_or_go RNG M2 R2 FA NF R2_10 R2_9 ltac:(lia) ltac:(lia) C472 (fp_frame472 v RNG FP C))
        as (R3 & MS3 & R3_17 & R3_28 & FR3).
      set (b' := mkB (room_w (b_w b)) (b_i b) o') in *.
      assert (HM2' : IBMEM v b' I0 M2).
      { pose proof HM2 as X. change (bput b' 0) with (bput b' (ir_put (w_r (b_w b')))) in X.
        rewrite bput_id in X. exact X. }
      pose proof (bm_fr _ _ _ _ HM2') as Hfr2. pose proof (bm_sh _ _ _ _ HM2') as (_ & _ & ZS2 & _ & _ & ZW2 & _).
      destruct (ll_store M2 R3 FA S W WN W ws (code_val here) RNG
                  ltac:(keepr; exact F9) ltac:(keepr; exact F23) R3_28
                  ltac:(lia) ltac:(lia) CS3 ltac:(lia) ltac:(lia) W47 ltac:(lia) ltac:(lia) ltac:(lia)
                  DSF ltac:(unfold hd3 in DWF; exact DWF) ltac:(unfold hd3 in DSW; exact DSW) AmF Am_S Am_W ZS2 ZW2
                  C328b
                  ltac:(apply C2; [exact C272 | lia | lia | right; left; cbn; lia])
                  ltac:(fsl Hfr2)
                  ltac:(apply C2; [exact C92 | lia | lia | left; cbn; lia])
                  ltac:(fsl Hfr2) C376b ltac:(fsl Hfr2) ltac:(fsl Hfr2)
                  ltac:(intros x Hx; apply (bm_map_W _ _ _ _ HM2'); lia)
                  ltac:(intros x Hx; apply (bm_map_f _ _ _ _ HM2'); lia)
                  ltac:(intros x Hx; apply (bm_map_S _ _ _ _ HM2'); lia)
                  ltac:(intros x Hx; apply (bm_map_f _ _ _ _ HM2'); lia)
                  (fp_frame472 v RNG FP C) (fp_S v RNG FP) (fp_shS v RNG FP C) (fp_W v RNG FP) (fp_shW v RNG FP))
        as (R4 & MS4 & FR4).
      pose proof (ibmem_lit v C b' I0 M2 (code_val here) (ws - 1) HM2' Hm
                    ltac:(lia) ltac:(unfold b'; cbn; lia) ltac:(unfold b'; cbn; lia) ltac:(unfold b'; cbn; lia)) as HM4.
      replace (W + ir_put (w_r (b_w b'))) with W in HM4 by (unfold b'; cbn; lia).
      eexists R4, _, pcb_disp.
      split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2
                       (mstepsF_trans s6a_segs RNG _ _ _ MS3 MS4)))|].
      unfold ll_mem.
      split.
      { apply (ib_mframe_trans v M M2); [exact MF2|].
        split.
        - intros ? ?. repeat apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.StoreOk.wbytes_grows. assumption.
        - intros x N1 N2 N3 N4 N5 N6 N7 N8.
          rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.wbytes_inside.
          all: rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.length_Z_to_le_bytes.
          1: first [reflexivity | cbn [Z.of_nat Pos.of_succ_nat Pos.succ];
                    first [ (clear - N1 N2 N3 N4 N5 N6 N7 N8 Fa1 CW3; lia)
                          | (clear - N1 N2 N3 N4 N5 N6 N7 N8 Fa1 Fa2 CW1 CW2 CW3 CS1 CS2 CS3 CC1 CC2 CC3 CNF1 CNF2 CNF3 CC'1 CC'2 CC'3 Csp1 Csp2 Csp3 Csp4 W8 OS CST S47 P47 W47; lia)
                          | (LiaFastL.lia_fast) ] ].
          1: first [reflexivity | cbn [Z.of_nat Pos.of_succ_nat Pos.succ];
                    first [ (clear - N1 N2 N3 N4 N5 N6 N7 N8 Fa1 CW3; lia)
                          | (clear - N1 N2 N3 N4 N5 N6 N7 N8 Fa1 Fa2 CW1 CW2 CW3 CS1 CS2 CS3 CC1 CC2 CC3 CNF1 CNF2 CNF3 CC'1 CC'2 CC'3 Csp1 Csp2 Csp3 Csp4 W8 OS CST S47 P47 W47; lia)
                          | (LiaFastL.lia_fast) ] ].
          1: first [reflexivity | cbn [Z.of_nat Pos.of_succ_nat Pos.succ];
                    first [ (clear - N1 N2 N3 N4 N5 N6 N7 N8 Fa1 CW3; lia)
                          | (clear - N1 N2 N3 N4 N5 N6 N7 N8 Fa1 Fa2 CW1 CW2 CW3 CS1 CS2 CS3 CC1 CC2 CC3 CNF1 CNF2 CNF3 CC'1 CC'2 CC'3 Csp1 Csp2 Csp3 Csp4 W8 OS CST S47 P47 W47; lia)
                          | (LiaFastL.lia_fast) ] ].
          1: first [reflexivity | cbn [Z.of_nat Pos.of_succ_nat Pos.succ];
                    first [ (clear - N1 N2 N3 N4 N5 N6 N7 N8 Fa1 CW3; lia)
                          | (clear - N1 N2 N3 N4 N5 N6 N7 N8 Fa1 Fa2 CW1 CW2 CW3 CS1 CS2 CS3 CC1 CC2 CC3 CNF1 CNF2 CNF3 CC'1 CC'2 CC'3 Csp1 Csp2 Csp3 Csp4 W8 OS CST S47 P47 W47; lia)
                          | (LiaFastL.lia_fast) ] ].
          1: first [reflexivity | cbn [Z.of_nat Pos.of_succ_nat Pos.succ];
                    first [ (clear - N1 N2 N3 N4 N5 N6 N7 N8 Fa1 CW3; lia)
                          | (clear - N1 N2 N3 N4 N5 N6 N7 N8 Fa1 Fa2 CW1 CW2 CW3 CS1 CS2 CS3 CC1 CC2 CC3 CNF1 CNF2 CNF3 CC'1 CC'2 CC'3 Csp1 Csp2 Csp3 Csp4 W8 OS CST S47 P47 W47; lia)
                          | (LiaFastL.lia_fast) ] ].
          1: first [reflexivity | cbn [Z.of_nat Pos.of_succ_nat Pos.succ];
                    first [ (clear - N1 N2 N3 N4 N5 N6 N7 N8 Fa1 CW3; lia)
                          | (clear - N1 N2 N3 N4 N5 N6 N7 N8 Fa1 Fa2 CW1 CW2 CW3 CS1 CS2 CS3 CC1 CC2 CC3 CNF1 CNF2 CNF3 CC'1 CC'2 CC'3 Csp1 Csp2 Csp3 Csp4 W8 OS CST S47 P47 W47; lia)
                          | (LiaFastL.lia_fast) ] ].
          1: first [reflexivity | cbn [Z.of_nat Pos.of_succ_nat Pos.succ];
                    first [ (clear - N1 N2 N3 N4 N5 N6 N7 N8 Fa1 CW3; lia)
                          | (clear - N1 N2 N3 N4 N5 N6 N7 N8 Fa1 Fa2 CW1 CW2 CW3 CS1 CS2 CS3 CC1 CC2 CC3 CNF1 CNF2 CNF3 CC'1 CC'2 CC'3 Csp1 Csp2 Csp3 Csp4 W8 OS CST S47 P47 W47; lia)
                          | (LiaFastL.lia_fast) ] ].
          1: first [reflexivity | cbn [Z.of_nat Pos.of_succ_nat Pos.succ];
                    first [ (clear - N1 N2 N3 N4 N5 N6 N7 N8 Fa1 CW3; lia)
                          | (clear - N1 N2 N3 N4 N5 N6 N7 N8 Fa1 Fa2 CW1 CW2 CW3 CS1 CS2 CS3 CC1 CC2 CC3 CNF1 CNF2 CNF3 CC'1 CC'2 CC'3 Csp1 Csp2 Csp3 Csp4 W8 OS CST S47 P47 W47; lia)
                          | (LiaFastL.lia_fast) ] ].
          1: first [reflexivity | cbn [Z.of_nat Pos.of_succ_nat Pos.succ];
                    first [ (clear - N1 N2 N3 N4 N5 N6 N7 N8 Fa1 CW3; lia)
                          | (clear - N1 N2 N3 N4 N5 N6 N7 N8 Fa1 Fa2 CW1 CW2 CW3 CS1 CS2 CS3 CC1 CC2 CC3 CNF1 CNF2 CNF3 CC'1 CC'2 CC'3 Csp1 Csp2 Csp3 Csp4 W8 OS CST S47 P47 W47; lia)
                          | (LiaFastL.lia_fast) ] ].
          1: first [reflexivity | cbn [Z.of_nat Pos.of_succ_nat Pos.succ];
                    first [ (clear - N1 N2 N3 N4 N5 N6 N7 N8 Fa1 CW3; lia)
                          | (clear - N1 N2 N3 N4 N5 N6 N7 N8 Fa1 Fa2 CW1 CW2 CW3 CS1 CS2 CS3 CC1 CC2 CC3 CNF1 CNF2 CNF3 CC'1 CC'2 CC'3 Csp1 Csp2 Csp3 Csp4 W8 OS CST S47 P47 W47; lia)
                          | (LiaFastL.lia_fast) ] ].
          1: first [reflexivity | cbn [Z.of_nat Pos.of_succ_nat Pos.succ];
                    first [ (clear - N1 N2 N3 N4 N5 N6 N7 N8 Fa1 CW3; lia)
                          | (clear - N1 N2 N3 N4 N5 N6 N7 N8 Fa1 Fa2 CW1 CW2 CW3 CS1 CS2 CS3 CC1 CC2 CC3 CNF1 CNF2 CNF3 CC'1 CC'2 CC'3 Csp1 Csp2 Csp3 Csp4 W8 OS CST S47 P47 W47; lia)
                          | (LiaFastL.lia_fast) ] ].
          1: first [reflexivity | cbn [Z.of_nat Pos.of_succ_nat Pos.succ];
                    first [ (clear - N1 N2 N3 N4 N5 N6 N7 N8 Fa1 CW3; lia)
                          | (clear - N1 N2 N3 N4 N5 N6 N7 N8 Fa1 Fa2 CW1 CW2 CW3 CS1 CS2 CS3 CC1 CC2 CC3 CNF1 CNF2 CNF3 CC'1 CC'2 CC'3 Csp1 Csp2 Csp3 Csp4 W8 OS CST S47 P47 W47; lia)
                          | (LiaFastL.lia_fast) ] ].
          1: first [reflexivity | cbn [Z.of_nat Pos.of_succ_nat Pos.succ];
                    first [ (clear - N1 N2 N3 N4 N5 N6 N7 N8 Fa1 CW3; lia)
                          | (clear - N1 N2 N3 N4 N5 N6 N7 N8 Fa1 Fa2 CW1 CW2 CW3 CS1 CS2 CS3 CC1 CC2 CC3 CNF1 CNF2 CNF3 CC'1 CC'2 CC'3 Csp1 Csp2 Csp3 Csp4 W8 OS CST S47 P47 W47; lia)
                          | (LiaFastL.lia_fast) ] ].
        }
      unfold hd3 in DWF, DSW.
      split; [reflexivity|].
      split; [exists I0; exact HM4|].
      cbn [b_w bset_w].
      assert (EL : ir_left (w_r (put_byte (IbPull6p.room_w (b_w b)) (code_val here))) = ws - 1).
      { cbn [put_byte IbPull6p.room_w IbPull6a.room_w w_s w_r wset_r wset_s irset_left irset_put ir_left].
        first [rewrite wrap32_id by (subst ws; lia); reflexivity
              | match goal with |- ?G => idtac "ELGOAL" G end; fail]. }
      split.
      { split.
        { unfold IBFIX. keepr. rewrite R2_2. keepr. split; [reflexivity | exact (proj2 HF)]. }
        split; [keepr; exact R3_17 | keepr; exact R3_28]. }
      split.
      { unfold IBVARS. cbv zeta.
        cbn [put_byte IbPull6p.room_w w_r wset_r wset_s irset_left irset_put ir_hold ir_bits ir_have ir_put].
        keepr. destruct HV as (V25 & V21 & V24). split; [exact V25|]. split; [exact V21 | exact V24]. }
      rewrite EL. cthru.
  Qed.
End Flush.
End FXG.
