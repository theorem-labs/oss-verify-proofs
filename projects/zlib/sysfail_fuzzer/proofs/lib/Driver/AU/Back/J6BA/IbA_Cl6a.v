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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateGarbBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbA_Tab2a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbA_Cl2a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbA_Cl3a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbA_Cl4a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbA_Cl5a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_32_small by lia; rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap64_small by lia; rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac refold :=
  try (match goal with |- context [?x mod 2 ^ 64 / 2 ^ 3] => rewrite (Z.mod_small x (2 ^ 64)) by lia end);
  try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
         replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end).
Definition cl_K : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflateBack + 0x1290)).
Definition cl_FH : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflateBack + 0x12f4)).
Definition clK_C : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.CFG [] [] [] [cl_K] [].
Definition clFH_C : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.CFG [] [] [] [cl_FH] [].
Definition clFJ_C : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.CFG [] [] [] [cl_FH; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbA_Cl2a.cl_J] [].
Definition tab_msg_rep : Z := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_infback____str__5.
Section Fin.
  Variables (M : word -> option byte) (R : bvmap 5 word) (hold bits c : Z).
  Hypothesis H22 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 22 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (c / 2 ^ 8).
  Hypothesis H19 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 20 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.code_bits c).
  Hypothesis H26 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 25 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw hold.
  Hypothesis H18 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 21 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw bits.
  Hypothesis Hc : 0 <= c < 2 ^ 32.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hhb : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.code_bits c <= 7.
  Variable RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
  Lemma r17_fin : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.code_bits c + 3 <= bits < 64 ->
    exists R', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbA_Cl3a.r17_D) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw cl_K) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 0 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 12 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (hold / 2 ^ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.code_bits c mod 2 ^ 3 + 3)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 25 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (hold / 2 ^ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.code_bits c / 2 ^ 3) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 21 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (bits - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.code_bits c - 3)
      /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [10; 11; 12; 21; 25]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q).
  Proof using H18 H19 H22 H26 Hc Hh Hhb.
    intros Hb. unfold r17_D, cl_K.
    pose proof (Z.div_pos hold (2 ^ code_bits c) ltac:(lia) ltac:(apply Z.pow_pos_nonneg; lia)) as Dp.
    pose proof (Z.div_le_upper_bound hold (2 ^ code_bits c) hold ltac:(apply Z.pow_pos_nonneg; lia)
                  ltac:(pose proof (Z.pow_pos_nonneg 2 (code_bits c) ltac:(lia) ltac:(lia)); nia)) as Du.
    assert (Srl : zalu ALU_SRL hold (c / 2 ^ 8) = hold / 2 ^ code_bits c) by (apply cl_srl_here; lia).
    symexF s6a_segs clK_C 20%nat [true] (@nil (option expr))
      [(22, EShr (EVar 32%nat) 8); (20, EVar 33%nat); (25, EVar 34%nat); (21, EVar 35%nat)]
      [(32%nat, 2^32); (33%nat, 8); (34%nat, 2^64); (35%nat, 64)]
      NoRegions [c; code_bits c; hold; bits] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAUS.f_inflateBack + 0x11c0))) M s6a_rom) R' HR Hfr Hms.
    all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-F17" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-F17" T end; fail]|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; rewrite ?Srl; rewrite ?zalu_srl_small by lia;
            first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G12-F17" G end; fail]|].
    split; [symex_reg HR (25%bv : reg) as A; rewrite A; rewrite ?Srl; rewrite ?zalu_srl_small by lia;
            first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G25-F17" G end; fail]|].
    split; [symex_reg HR (21%bv : reg) as A; rewrite A;
            first [f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G21-F17" G end; fail]
           | fr_done Hfr].
  Qed.
  Lemma r18_fin : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.code_bits c + 7 <= bits < 64 ->
    exists R', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbA_Cl5a.r18_D) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw cl_K) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 0 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 12 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (hold / 2 ^ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.code_bits c mod 2 ^ 7 + 11)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 25 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (hold / 2 ^ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.code_bits c / 2 ^ 7) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 21 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (bits - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.code_bits c - 7)
      /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [10; 11; 12; 21; 25]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q).
  Proof using H18 H19 H22 H26 Hc Hh Hhb.
    intros Hb. unfold r18_D, cl_K.
    pose proof (Z.div_pos hold (2 ^ code_bits c) ltac:(lia) ltac:(apply Z.pow_pos_nonneg; lia)) as Dp.
    pose proof (Z.div_le_upper_bound hold (2 ^ code_bits c) hold ltac:(apply Z.pow_pos_nonneg; lia)
                  ltac:(pose proof (Z.pow_pos_nonneg 2 (code_bits c) ltac:(lia) ltac:(lia)); nia)) as Du.
    assert (Srl : zalu ALU_SRL hold (c / 2 ^ 8) = hold / 2 ^ code_bits c) by (apply cl_srl_here; lia).
    symexF s6a_segs clK_C 20%nat [true] (@nil (option expr))
      [(22, EShr (EVar 32%nat) 8); (20, EVar 33%nat); (25, EVar 34%nat); (21, EVar 35%nat)]
      [(32%nat, 2^32); (33%nat, 8); (34%nat, 2^64); (35%nat, 64)]
      NoRegions [c; code_bits c; hold; bits] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAUS.f_inflateBack + 0x1268))) M s6a_rom) R' HR Hfr Hms.
    all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-F18" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-F18" T end; fail]|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; rewrite ?Srl; rewrite ?zalu_srl_small by lia;
            first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G12-F18" G end; fail]|].
    split; [symex_reg HR (25%bv : reg) as A; rewrite A; rewrite ?Srl; rewrite ?zalu_srl_small by lia;
            first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G25-F18" G end; fail]|].
    split; [symex_reg HR (21%bv : reg) as A; rewrite A;
            first [f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G21-F18" G end; fail]
           | fr_done Hfr].
  Qed.
End Fin.
End FXG.
