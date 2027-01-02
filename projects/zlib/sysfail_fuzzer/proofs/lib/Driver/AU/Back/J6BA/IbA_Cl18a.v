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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbA_TabFp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState Inftrees InftreesCoverage InflateFast InflateArms InfBack InflateGarbBase InflateInv InflateInvTab InflateInvDec InfBackClinv InfBackTabs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U Require Callee6i.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require IbA_Sto6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbIn6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbA_Tab0a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbA_TabMa. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbA_Tab1a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbA_Tab3a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbA_Tab6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbA_Tab7a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbA_Tab8a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbA_Tab9a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbA_Tab11a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbA_Tab12a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbA_TabFa. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbA_TabIa. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbA_FrSa. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbA_Tab13a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbA_Tab16a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbA_Cl2a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbA_ClMa. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbA_ClM3a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbA_Cl9a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbA_Cl12a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Strategy opaque [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inftrees.inflate_table].
Local Ltac ckz := cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Section ClTabL.
  Variable v : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.ibcv.
  Hypothesis C : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.ibctx v.
  Variable RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbFp6a.IBFP v RNG.
  Variable HP : (word -> option byte) -> Prop.
  Hypothesis HP_mf : forall M M', HP M -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.ib_mframe v M M' -> HP M'.
  Context {SCR : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.franges}.
  Hypothesis ITC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbA_TabIa.itcall_ib v HP RNG SCR.
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.fa_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_sp v)).
  Local Abbreviation S := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_S v).
  Local Abbreviation CP := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_CP v).
  Local Abbreviation ZP := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_ZP v).
  Definition lrel (bx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) : Prop :=
    let w := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w bx in let s := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s w in let r := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbA_ClM3a.lt_itr w in
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.IBMEM v (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.bset_w bx (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.wset_s w (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iset_work (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iset_codes s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Callee6i.it_tbl r)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Callee6i.it_work r)))) I0 M
    /\ HP M /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.IBFIX v R /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbA_Tab8a.IBVARS3 w R /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbA_Tab13a.tkeepc v w R M /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbA_Tab13a.tfr2 v M /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbA_Tab9a.tcells v s M
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Callee6i.it_ret r) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 18 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 148)
    /\ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Callee6i.it_ret r = 0 \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Callee6i.it_ret r = 1 \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Callee6i.it_ret r = -1)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (S + 160) 8 (S + 1384 + 4 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Callee6i.it_table r)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (S + 136) 4 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Callee6i.it_bits r) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (S + 120) 8 (S + 1384)
    /\ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Callee6i.it_ret r = 0 -> 1 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Callee6i.it_bits r <= 15 /\ 2 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Callee6i.it_table r <= 852).
  Lemma tl_call : forall (bx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbA_Cl9a.cle v HP bx I0 R M ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_nlen (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w bx)) + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_ndist (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w bx)) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_have (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w bx)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_lens (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w bx))) 256 <> 0 ->
    exists R2 M2, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbA_Cl2a.cl_E) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbA_Tab7a.tab_LR) M2 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbA_FrSa.ib_mframeS v SCR M M2 /\ lrel bx I0 R2 M2.
  Proof using C FP HP_mf ITC.
    fp_ctx v C RNG FP.
    intros bx I0 R M HE Hge He1.
    destruct HE as (HM & HPM & HF & HV & TK & T2 & TC & G17 & G28 & G29 & G30 & G31 & C104 & C120 & C144 & Hnx & HI
                    & Hm & Hn & Hz).
    clA_ctx v C HM.
    pose proof (bm_arrs _ _ _ _ HM) as (L1 & L2 & L3 & Cl & Cw & Cc & B1 & B2 & B3 & _).
    pose proof (bm_mode _ _ _ _ HM) as Cmd.
    assert (C432 : cell s6a_segs M (FA + 432) 8 (S + 168)) by tb_fs.
    assert (C16 : cell s6a_segs M (FA + 16) 8 (S + 680)) by tb_fs.
    assert (C232 : cell s6a_segs M (FA + 232) 8 (S + 148)) by tb_fs.
    assert (C80 : cell s6a_segs M (FA + 80) 8 (S + 160)) by tb_fs.
    assert (C48 : cell s6a_segs M (FA + 48) 8 (S + 1384)) by tb_fs.
    assert (C440 : cell s6a_segs M (FA + 440) 8 (S + 136)) by tb_fs.
    assert (C464 : cell s6a_segs M (FA + 464) 8 (S + 120)) by tb_fs.
    assert (C72 : cell s6a_segs M (FA + 72) 8 (S + 808)) by tb_fs.
    assert (C376 : cell s6a_segs M (FA + 392) 8 (S + 8)) by tb_fs.
    assert (ShZ : cell s6a_segs M (shadow_of (ZP + 48)) 1 0)
      by (apply (shz0_cell s6a_segs M ZP 112); [lia | lia | lia | exact ZZ | lia]).
    assert (Sh8 : cell s6a_segs M (shadow_of (S + 8)) 1 0)
      by (apply (shz0_cell s6a_segs M S 7176); [lia | lia | lia | exact ZS | lia]).
    assert (WZ : forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None)
      by (intros y Hy; apply (bm_map_Z _ _ _ _ HM); lia).
    assert (W8 : forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None)
      by (intros y Hy; apply (bm_map_S _ _ _ _ HM); lia).
    assert (WT : forall x : word, S + 120 <= bv_unsigned x < S + 168 -> M x <> None)
      by (intros y Hy; apply (bm_map_S _ _ _ _ HM); lia).
    pose proof HF as (F2 & F8 & F9 & F23 & F3 & F4). pose proof HV as (V25 & V21 & V24).
    pose proof TK as (T27 & T19 & CL & (T88 & T56 & T176 & T112) & Hlf & CPt & Hb & Hh & Hin).
    pose proof T2 as (U8 & U272 & U264).
    pose proof TC as (A128 & A132 & A136 & A140).
    pose proof HI as (Hnl & Hnd & Hhv & _ & _ & Hlb & L15 & _).
    assert (HFA : 0 < FA < 2 ^ 59) by lia. assert (HS : 0 < S < 2 ^ 47) by lia.
    assert (HZ : 0 < ZP < 2 ^ 47) by lia. assert (HFN : 504 <= bc_sp v - FA) by lia.
    assert (AmF : amem_rng FA (bc_sp v - FA)) by (clear - Am_F Fa1 Fa2; unfold amem_rng in *; lia).
    assert (DZF' : ZP + 112 <= FA \/ FA + (bc_sp v - FA) <= ZP) by exact DZF.
    set (w := b_w bx) in *. set (s := w_s w) in *.
    rewrite Hm in Cmd.
    pose proof (Cl 256 ltac:(lia)) as C664. cbv beta in C664. replace (S + 168 + 2 * 256) with (S + 680) in C664 by lia.
    pose proof (B1 256 ltac:(lia)) as He.
    assert (HTab : 0 <= TABLE < 2 ^ 31) by (unfold TABLE; lia). assert (HTab2 : TABLE <> 16209) by (unfold TABLE; lia).
    assert (Hl256 : 0 < arr_get (is_lens s) 256 < 65536) by lia.
    pose proof (tab_e_lens M R FA S ZP (bc_sp v - FA)) as W. clA_feed W.
    specialize (W TABLE (arr_get (is_lens s) 256) (is_nlen s)). clA_feed W.
    destruct W as (R1 & MS1 & R1_10 & R1_11 & R1_12 & R1_13 & R1_14 & R1_15 & R1_1 & R1_18 & FR1).
    clear DZF'.
    clear DZS DZF DSN DSC DfN.
    assert (Hm' : is_mode s <> LEN) by (rewrite Hm; unfold TABLE, LEN; lia).
    pose proof (ibmem_stab_a v C bx I0 M (S + 160) (Z_to_le_bytes 8 (S + 1384)) HM Hm' ltac:(lia) ltac:(tb_len)) as H1.
    pose proof (ibmem_stab_a v C bx I0 _ (S + 120) (Z_to_le_bytes 8 (S + 1384)) H1 Hm' ltac:(lia) ltac:(tb_len)) as H2.
    pose proof (ibmem_stab_a v C bx I0 _ (S + 136) (Z_to_le_bytes 4 9) H2 Hm' ltac:(lia) ltac:(tb_len)) as HM1.
    set (M1 := wbytes (wbytes (wbytes M (zw (S + 160)) (Z_to_le_bytes 8 (S + 1384))) (zw (S + 120))
                              (Z_to_le_bytes 8 (S + 1384))) (zw (S + 136)) (Z_to_le_bytes 4 9)) in *.
    assert (MF1 : ib_mframe v M M1)
      by (subst M1; apply (ib_mframe_trans v _ (wbytes (wbytes M (zw (S + 160)) (Z_to_le_bytes 8 (S + 1384))) (zw (S + 120))
                              (Z_to_le_bytes 8 (S + 1384))) _);
          [apply (ib_mframe_trans v _ (wbytes M (zw (S + 160)) (Z_to_le_bytes 8 (S + 1384))) _) | ]; clA_mfr 3).
    assert (CK1 : forall a k x, 0 <= a -> a + Z.of_nat k <= 2 ^ 64 ->
                    (a + Z.of_nat k <= S + 120 \/ S + 128 <= a) -> (a + Z.of_nat k <= S + 136 \/ S + 140 <= a) ->
                    (a + Z.of_nat k <= S + 160 \/ S + 168 <= a) ->
                    cell s6a_segs M a k x -> cell s6a_segs M1 a k x).
    { intros a k x Ha0 Ha1 D3 D4 D5 Cx. subst M1.
      repeat (apply cell_write_other; [| rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ];
                                          clear - Ha0 Ha1 D3 D4 D5 HS S47; lia ..]).
      exact Cx. }
    assert (C144' : cell s6a_segs M1 (S + 160) 8 (S + 1384 + 4 * 0)).
    { rewrite Z.mul_0_r, Z.add_0_r. subst M1. repeat (apply cell_write_other; [| tb_len ..]).
      apply cell_write_same; lia. }
    assert (C104' : cell s6a_segs M1 (S + 120) 8 (S + 1384)).
    { subst M1. repeat (apply cell_write_other; [| tb_len ..]). apply cell_write_same; lia. }
    assert (C120' : cell s6a_segs M1 (S + 136) 4 9) by (subst M1; apply cell_write_same; lia).
    assert (RET : ret_ok (zw tab_LR)) by (unfold tab_LR, ret_ok, v_jalr, jalr_tgtZ; apply bv_eq; vm_compute; reflexivity).
    destruct (ITC bx I0 M1 R1 LENS 0 (is_nlen s) 0 9 (S + 136) (zw tab_LR) HM1 (HP_mf M M1 HPM MF1)
                ltac:(unfold IBFIX; clA_keepr; exact HF) Hm R1_10
                ltac:(rewrite R1_11; f_equal; lia) R1_12 R1_13 R1_14 R1_15 R1_1 RET ltac:(left; reflexivity)
                C144' C120' ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(intros s0 Hs0; fold w s; pose proof (L15 (0 + s0) ltac:(lia)); lia)
                ltac:(intros E; discriminate E) ltac:(intros E; discriminate E) ltac:(lia) ltac:(lia)
                ltac:(cbn [InftreesCoverage.it_room]; unfold ENOUGH_LENS; lia))
      as (R2 & M2 & MS2 & R2_10 & Hrt & FR2 & HM2 & HP2 & C144'' & C120'' & Hok & MF2 & KP2).
    cbv zeta in Hok, HM2, R2_10, Hrt, C144'', C120''.
    fold w in Hok, HM2, R2_10, Hrt, C144'', C120''. fold s in Hok, HM2, R2_10, Hrt, C144'', C120''.
    change (inflate_table LENS (is_lens s) 0 (is_nlen s) (is_codes s) 0 9 (is_work s)) with (lt_itr w)
      in Hok, HM2, R2_10, Hrt, C144'', C120''.
    assert (CK2 : forall a k x, (FA <= a /\ a + Z.of_nat k <= bc_sp v \/ S <= a /\ a + Z.of_nat k <= S + 7176) ->
                    (a + Z.of_nat k <= S + 808 \/ S + 7176 <= a) -> (a + Z.of_nat k <= S + 160 \/ S + 168 <= a) ->
                    (a + Z.of_nat k <= S + 136 \/ S + 140 <= a) ->
                    cell s6a_segs M1 a k x -> cell s6a_segs M2 a k x).
    { intros a k x Ha D1 D2 D3 Cx. apply (cell_eq_on M1 M2); [clear - Ha HS S47 Fa1 Fa2 Csp1 Csp2 Csp4; lia | clear - Ha HS S47 Fa1 Fa2 Csp1 Csp2 Csp4; lia | | exact Cx].
      intros y Hy. apply KP2; [clear - Ha Hy; lia | cbn [in_franges]; clear - D1 D2 D3 Hy; lia]. }
    assert (Kq : forall q : reg, reg_in q it_clob_ib = false -> reg_in q [1; 10; 11; 12; 13; 14; 15; 18]%bv = false ->
                 getr R2 q = getr R q).
    { intros q Q1 Q2. rewrite (FR2 q Q1). exact (FR1 q Q2). }
    assert (CK : forall a k x, (FA <= a /\ a + Z.of_nat k <= bc_sp v \/ S <= a /\ a + Z.of_nat k <= S + 7176) ->
                   (a + Z.of_nat k <= S + 120 \/ S + 128 <= a) -> (a + Z.of_nat k <= S + 136 \/ S + 140 <= a) ->
                   (a + Z.of_nat k <= S + 160 \/ S + 168 <= a) -> (a + Z.of_nat k <= S + 808 \/ S + 7176 <= a) ->
                   cell s6a_segs M a k x -> cell s6a_segs M2 a k x).
    { intros a k x Ha D3 D4 D5 D6 Cx. apply CK2; [exact Ha | exact D6 | exact D5 | exact D4 |].
      apply CK1; [clear - Ha HS S47 Fa1 Fa2 Csp1 Csp2 Csp4; lia | clear - Ha HS S47 Fa1 Fa2 Csp1 Csp2 Csp4; lia
                 | exact D3 | exact D4 | exact D5 | exact Cx]. }
    exists R2, M2. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
    split; [exact (ib_mframeS_trans_l v SCR _ _ _ MF1 MF2)|].
    unfold lrel. fold w s.
    split; [exact HM2|]. split; [exact HP2|].
    split; [unfold IBFIX; rewrite !Kq by reflexivity; exact HF|].
    split; [unfold IBVARS3; rewrite !Kq by reflexivity; exact HV|].
    split.
    { unfold tkeepc. cbv zeta.
      split; [rewrite Kq by reflexivity; exact T27|]. split; [rewrite Kq by reflexivity; exact T19|].
      split; [apply CK; [ckz .. | exact CL]|].
      split; [split; [|split; [|split]]; (apply CK; [ckz .. | assumption])|].
      split; [exact Hlf|]. split; [apply CK; [ckz .. | exact CPt]|].
      split; [exact Hb|]. split; [exact Hh | exact Hin]. }
    split; [split; [|split]; (apply CK; [ckz .. | assumption])|].
    split; [split; [|split; [|split]]; (apply CK; [ckz .. | assumption])|].
    split; [exact R2_10|].
    split; [rewrite FR2 by reflexivity; exact R1_18|].
    split; [exact Hrt|]. split; [exact C144''|]. split; [exact C120''|].
    split; [apply CK2; [ckz .. | exact C104']|].
    intros Hr0. destruct (Hok Hr0) as (Hlb1 & Hnx1). cbn [InftreesCoverage.it_room] in Hnx1. unfold ENOUGH_LENS in Hnx1.
    lia.
  Qed.
End ClTabL.
End FXG.
