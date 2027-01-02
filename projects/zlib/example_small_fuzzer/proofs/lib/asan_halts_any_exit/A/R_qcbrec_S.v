(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/openssl/bndiv/proofs/lib/A/R_qcbrec_S.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, addresses and numbers changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)




From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac ImageA Arr Walk Image.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import MallocKit_AB.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.A Require Import Layout Shadow R_small R_m2s R_thread R_sizeclass R_cache_defs R_prim_defs
  R_asan_defs R_prim_kit R_glue_defs R_depot_defs R_sec_defs R_secgbb R_qdorec R_qcbrec.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_R_qcbrec_S () := "I4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums8positive01I47Corelib4Init9Datatypes6option00I47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib6ImageA5asegsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A<R_cache_defs:i_spacebegK47Corelib4Init9Datatypes4list02I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells4cell00K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells4cell01C45stdpp9bitvector;definitions7Z_to_bvK47Corelib4Init9Datatypes4list01I47Corelib4Init5Logic2or00C56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z3powK47Corelib7Numbers7BinNums1Z02I47Corelib4Init5Logic3and00K47Corelib7Numbers7BinNums1Z01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem7mem_invC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4Exec3evtC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib6MState2MSC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame3mkRC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A<R_cache_defs4INSTK47Corelib4Init9Datatypes6option02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec7seg_romC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast;sf_evt_stepK45stdpp9bitvector;definitions2bv01C45stdpp9bitvector;definitionsDZ_to_bv_obligation_1K4ELinuxProcessSemantics5Riscv5Instr5instr06K4ELinuxProcessSemantics5Riscv5Instr5msize04K47Corelib4Init9Datatypes4bool01K4ELinuxProcessSemantics5Riscv7Prelude4tree02K4ELinuxProcessSemantics5Riscv7Prelude4tree01K47Corelib4Init9Datatypes6option01K47Corelib4Init5Logic2eq01I47Corelib4Init5Logic2eq00C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics:fetch_wordI47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool02C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8is_ecallI47Corelib4Init9Datatypes4prod00I4ELinuxProcessSemantics5Riscv5Instr5instr00K47Corelib4Init9Datatypes4prod01C4ELinuxProcessSemantics5Riscv7DecodeC:decode_anyC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast?sf_install_loadC45stdpp9bitvector;definitions6bv_addC4ELinuxProcessSemantics5Riscv7Prelude4sextK47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01I47Corelib4Init9Datatypes4list00C45stdpp9bitvector;definitions:bv_extractK47Corelib7Numbers7BinNums1N01C4ELinuxProcessSemantics?LinuxProcessSem6BvBase@le_bytes_to_wordK4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result01I4ELinuxProcessSemantics5Riscv3Sem4core00K4ELinuxProcessSemantics5Riscv3Sem4core01C4ELinuxProcessSemantics5Riscv7Prelude9bvmap_setC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast?sf_load8_directC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast=sf_addr_ztobvC56Stdlib6ZArith6BinInt1Z6of_natC47Corelib4Init5Logic8eq_transC45stdpp9bitvector;definitions;bv_unsignedC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec9b_addsextC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4StepDunsigned_Z_to_bv_addC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast6sf_ad4C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast7sf_reflC47Corelib4Init5Logic8eq_ind_rC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec6v_addiC4ELinuxProcessSemantics5Riscv3Sem2w0C45stdpp9bitvector;definitions9bv_signedC4ELinuxProcessSemantics5Riscv3Sem5alu64K4ELinuxProcessSemantics5Riscv5Instr5aluop01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec8alu_addiK4ELinuxProcessSemantics5Riscv5Instr5instr08C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast8sf_congTC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec6v_slliK4ELinuxProcessSemantics5Riscv5Instr5aluop03C4ELinuxProcessSemantics5Riscv7Prelude4zextC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec8alu_slliK4ELinuxProcessSemantics5Riscv5Instr5instr09K4ELinuxProcessSemantics5Riscv5Instr5instr05K4ELinuxProcessSemantics5Riscv5Instr;branch_cond05C4ELinuxProcessSemantics5Riscv7Prelude6bv_ltuC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast8sf_cong1C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast<sf_branch_pcC47Corelib4Init5Logic6eq_symC56Stdlib6ZArith6BinInt1Z3ltbC56Stdlib6ZArith6BinInt1Z6ltb_ltI46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega3Op205K47Corelib4Init9Datatypes4unit01C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib6MState<unsigned_litC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegK46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega7EnvRing5PExpr07C47Corelib4Init5Logic6eq_indC56Stdlib6ZArith6BinInt1Z6ltb_geC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec5v_addC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4StepFunsigned_Z_to_bv_add_rC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec7alu_addK4ELinuxProcessSemantics5Riscv5Instr5instr0:K4ELinuxProcessSemantics5Riscv5Instr;branch_cond06C47Corelib4Init9Datatypes4negbC47Corelib4Init5Logic5proj2C46Stdlib4Bool4Bool=negb_true_iff".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.

Local Ltac arith_goal := lazymatch goal with
  | |- @eq Z _ _ => idtac | |- @eq nat _ _ => idtac | |- Z.le _ _ => idtac | |- Z.lt _ _ => idtac | |- Z.ge _ _ => idtac
  | |- Z.gt _ _ => idtac | |- le _ _ => idtac | |- lt _ _ => idtac | |- _ /\ _ => idtac | |- _ \/ _ => idtac | |- ~ _ => idtac
  | |- False => idtac end.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Definition zal (k x r : Z) : Prop := (x mod k = r)%Z.
Local Lemma zal_ex : forall k x r : Z, (0 < k)%Z -> (x mod k = r)%Z -> exists q, x = (k * q + r)%Z.
Proof. intros k x r Hk H. exists (x / k)%Z. rewrite <- H. apply Z.div_mod. lia. Qed.
Local Ltac zlit x := lazymatch x with Zpos _ => idtac | Z0 => idtac | Zneg _ => idtac end.
Local Ltac zget_mod t :=
  lazymatch type of t with
  | (?x mod ?k = ?r)%Z => let H' := fresh "Hzm" in pose proof t as H'
  | ?A /\ ?B => first [ zget_mod constr:(proj1 t) | zget_mod constr:(proj2 t) ]
  end.
Local Ltac zhide :=
  repeat match goal with
  | H : context [(?x mod ?k)%Z] |- _ => zlit x; zlit k; let v := eval cbv in (x mod k)%Z in change (x mod k)%Z with v in H
  end;
  repeat match goal with
  | H : (?x mod ?k = ?r)%Z |- _ =>
      let q := fresh "zq" in let Hq := fresh "Hzq" in
      destruct (zal_ex k x r (eq_refl : (0 < k)%Z) H) as [q Hq]; change (zal k x r) in H
  | H : context [(?x mod ?k = ?r)%Z] |- _ =>
      lazymatch type of H with (_ mod _ = _)%Z => fail | _ => idtac end;
      (try zget_mod H); change (x mod k = r)%Z with (zal k x r) in H
  end;
  repeat match goal with
  | H : context [(2 ^ ?k)%Z] |- _ => let T := type of H in zify_arith_prop T;
      let v := eval cbv in (2 ^ k)%Z in lazymatch v with Zpos _ => change (2 ^ k)%Z with v in H end
  end.

Local Definition zidle (P : Prop) : Prop := P.
Local Ltac zidle1 H := let T := type of H in change (zidle T) in H.
Local Ltac zidle_nsp H A sp := lazymatch A with context [bv_unsigned sp] => fail | _ => zidle1 H end.
Local Ltac zidle_begin sp n MUz WMz :=
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?m _) =>
    pose proof (munch_refl [(bv_unsigned sp - n, bv_unsigned sp)]%Z m) as MUz; pose proof (wmono_refl segs m) as WMz;
    repeat match goal with
    | H : rw_cells segs m ?A _ |- _ => zidle_nsp H A sp
    | H : ro_cells segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u8arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u32arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u64arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : bytes_at segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u8ro segs m ?A _ |- _ => zidle_nsp H A sp
    end
  end.
Local Ltac zidle_end MUz WMz :=
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
    lazymatch type of MUz with munch _ ?m _ =>
      try unfold zidle in *; transport_after_call segs m mm MUz WMz; clear MUz WMz end end.

Local Ltac zidle_end_m m :=
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    lazymatch goal with MU : munch _ m mm, WM : wmono _ m mm |- _ =>
      unfold zidle in *; transport_after_call asegs m mm MU WM end end.
Open Scope bv_scope.
Notation mem := (word -> option byte).
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.

Definition secdealloc_entry : Z := 0x38104.

Lemma qcbs_j1 : forall (P : machine_state -> Prop) ra sp gp tp t0 t1 t2 s0 a0 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 (F : bvmap 5 word) fc (m : mem) (SB M : Z),
  rw_cells asegs m i_spacebeg [C8 (Z_to_bv 64 SB)] -> (M < SB \/ SB + 2^37 <= M)%Z -> (0 <= M < 2^64)%Z -> (0 <= SB)%Z ->
  (SB + 2^37 < 2^64)%Z -> mem_inv asegs m ->
  (forall a1', evt asegs P (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 M) (Z_to_bv 64 SB) a1' a2 a3 a4 a5 a6 a7 s2 (Z_to_bv 64 INST)
                                   (Z_to_bv 64 (2^37)) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                              F (Z_to_bv 64 0x37ba4) fc None m (seg_rom asegs))) ->
  evt asegs P (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 M) a0 (Z_to_bv 64 M) a2 a3 a4 a5 a6 a7 s2 (Z_to_bv 64 INST) s4 s5 s6 s7 s8
                       s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 0x37b64) fc None m (seg_rom asegs)).
Proof.
  ltac2:(KReplay.run1 (kr_t_R_qcbrec_S ()) [] "p%1p%2p%3p%4p%5p'2g0000S10p-0pB1000g0017S11g001ZS12g0028S13Q13Q13Q13Q13Q13g002]S14O1O1S15O1S16O1O1S17O1S18O1S19O1S1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:g003BQ12g003nS1;Q13Q14O1O1S1<O1S1=Q1:O2Q11Q12Q17O1S1>O1S1?Q1:g004SS1@Q11Q12Q16O1O1S1AO1pB1000S1Bg0055S1CQ1Cg005Sg006jS1Df2g008@g009_S1Eg00:?S1Fg00;US1Gg00<kS1HQ19f1O2O1g00=QS1IQ1FO1O3O4g00>1S1Jg00>KS1Kf1f2O2S1Lg00>gS1Mg00?CS1Nf2g00?`S1Og00@=S1PQ13Q14O1O1S1QQ1PQ1;Q13Q1;Q15O1S1RO1O1S1SO1S1TO2S1UO2f1O2O2g00@[S1VQ1Mg00A6S1Wf2O2Q1Kf2Q1OQ1QQ1PQ18O1S1XO2S1YO2O2S1ZQ1MQ1Wf4O2Q1KQ1Nf5Q1UO2Q1YO2g00ATQ1Df7O2Q1:g00BiS1[Q1DfXg00D;S1\g00ENS1]fWfVfUfTfSfRfQfPQ1HQ19f7O2S1^Q1HQ19f8O2S1_f0fNfMfLfKfJfIfHQ1HQ19g00FaO2S1`Q1HQ19Q1UO2fFfEfDfCfBfAf@f?f>f=f<OOf;Q1HQ19Q1PQ13Q13Q1;Q13Q13Q1;Q13Q1;Q1;Q1;Q13Q1;Q1;Q1;Q1;Q13Q1;Q14O1O1S1aO1S1bO1O1O1O1O1O1S1cO1O1O1O1O1O1O1O1O1S1dO2S1ef:g00H:S1fQ1:O1S1gf9g00H\S1hQ1DO1O7O3i203a1'pB1120g00J9S1iQ1DfXQ1]fWfVfUfTfSfRfQfPQ1^fOQ1^fNfMfLfKfJfIfHQ1HQ19Q1PQ13Q13Q13Q1;Q1;Q13Q13Q1;Q13Q13Q1;Q1;Q13Q13Q13Q13Q13Q1aO1S1jO1O1O1O1O1O1O1O1O1O1S1kO1O1O1O1O1O1O1S1lO2S1mfGfFfEfDfCfBfAf@f?f>f=f<OOf;Q1HQ19Q1PQ13Q13Q1;Q13Q13Q1;Q1;Q13Q1cO1O1O1S1nO1S1oO1O1O1O1O1O2S1pf:Q1gf9Q1hQ1DO1g00KWS1qQ1>Q1PQ1;Q1;Q13Q13Q13Q13Q13Q13Q1;Q13Q1;Q13Q1;Q1;Q13Q1;Q1;Q13Q13Q1;Q17O1O1O1O1O1S1rO1O1O1O1O1O1O1O1S1sO1O1O1O1O1O1O1O1S1tg00L:S1uQ1>Q1tO2O3S1vg00Lmg00MYg00NES1wQ1qQ1=Q1PQ13Q1<O1S1xO1S1yQ1uQ1=Q1PQ1sO1O2O3S1zQ1qQ1=Q1PQ1;Q1RO1O1Q1uQ1=Q1PQ1rO1O2O3Q1qQ12Q1jO1S1{Q1PQ17O1S1|Q1uQ1{Q1|O2O3S1}O5S1~Q1PQ15O1S20Q1\g00NeS21Q1:Q21Q1:Q21Q1:Q21Q1:Q21Q1:Q21Q1:g00ORQ1:O1S22g00P?S23Q1:f<O2Q22O4Q23Q1:fKO2S24Q22O4Q23Q1:fQO2S25Q21Q1:Q22Q23Q1:fDO2Q22O4S26O4Q23Q1:fUO2S27Q21Q1:Q21Q1:Q22Q23Q1:Q1mO2Q22O4S28Q23Q1:Q1^O2S29Q21Q1:Q22Q23Q1:f@O2Q22O4S2:O4O4Q23Q1:fWO2S2;Q21Q1:Q21Q1:Q21Q1:Q22Q23Q1:fIO2Q22O4S2<Q29Q21Q1:Q22Q23Q1:fBO2Q22O4S2=O4Q23Q1:fSO2S2>Q21Q1:Q21Q1:Q22Q23Q1:fFO2Q22O4S2?Q23Q1:fMO2S2@Q21Q1:Q22Q23Q1:f>O2Q22O4S2AO4S2BO4O4Q1gQ21Q1:Q21Q1:Q21Q1:Q21Q1:Q22Q23Q1:fJO2Q22O4S2CQ23Q1:fPO2S2DQ21Q1:Q22Q23Q1:fCO2Q22O4S2EO4Q23Q1:fTO2S2FQ21Q1:Q21Q1:Q22Q23Q1:fGO2Q22O4S2GQ23Q1:fNO2S2HQ21Q1:Q22Q23Q1:f?O2Q22O4S2IO4S2JO4Q23Q1:fVO2S2KQ21Q1:Q21Q1:Q21Q1:Q22Q23Q1:fHO2Q22O4S2LQ23Q1:Q1_O2S2MQ21Q1:Q22Q23Q1:fAO2Q22O4S2NO4Q23Q1:fRO2S2OQ21Q1:Q21Q1:Q22Q23Q1:fEO2Q22O4S2PQ23Q1:fLO2S2QQ21Q1:Q22Q23Q1:f=O2Q22O4S2RO4O4O4O4f;Q1HQ19Q1PQ13Q13Q13Q1;Q1oO1S2SO1O1O1O1O2S2Tf:Q1gf9Q1hQ1DO1O7S2Ug00PaS2VQ1@Q1?O1S2WQ23Q1?Q1vO2S2XO2g00Q;S2YQ2Wg00QUS2ZQ1DQ1pO2Q2XO3dQ2Vg00RWS2[g00S7S2\O2S2]Q2YQ2[g00SWS2^Q1vO1Q2\O3dQ2VQ1@g00TWS2_g00U7S2`Q1CO2S2aO1S2bQ23Q2ag00UcS2cQ2`Q1CQ1~Q20O4O2S2dO2Q2YQ2bg00VCS2eQ1vO1Q2dO3dg00W4Q1DQ1hQ1DO1f9g00XVS2fQ19Q1mg00Y;S2gQ1{Q19Q1}O3O3S2hg00YfS2iQ2iQ2iQ2iQ2iQ2iQ2iQ2ig00ZES2jO1O1O1O1O1O1O1O1g00ZdS2kQ1AO1g00[DQ19g00[mQ19g00\Kf0O1O4i212bspB0121Q1_Q1:g00]KS2lQ2_g00^SS2mQ1BO2Q2cQ2mQ1Bg00_<g00_eQ1=Q1:Q1zf0Q21Q1:Q21Q1:Q21Q1:Q21Q1:Q21Q1:Q2RQ2QQ22O4Q2OQ2PO4Q2KQ21Q1:Q28Q2MQ2NO4O4Q23Q1:fXO2S2nQ21Q1:Q21Q1:Q2CQ2MQ2EO4Q2FQ2JO4O4S2oQ1gQ21Q1:Q21Q1:Q21Q1:Q21Q1:Q22Q24Q22O4S2pQ25Q26O4S2qQ27Q21Q1:Q2LQ23Q1:fOO2S2rQ2:O4S2sO4S2tQ2;Q21Q1:Q21Q1:Q2<Q2DQ2=O4Q2>Q2BO4O4O4O5f<Q2fQ19Q1pQ1HQ19Q20O2S2uO3f;Q1gO5f:O4O2i221xpB0122Q2lQ10Q2UO2S2vg00`UQ1Df9Q1PQ13Q13Q13Q1;Q1;Q1;Q1kO1O1O1O1O1O1O1S2wQ1EQ1FQ1GQ1_O1S2xQ1IQ1FO1O3Q2jQ1_Q2hf6Q2VQ1@Q1FO1Q23Q1FQ2xO2O2g00b7Q2hQ2wQ1NQ2wg00cWQ2jO1O2g00d7Q1:Q2hQ1HQ19Q1Ng00dUS2yQ19Q1mO2Q1|O2O2Q1HQ19Q1NQ1lQ1|O2O2g00e?Q1mQ1{Q1}O3g00f^S2zQ1lQ1|O2O6g00hAQ2wQ2jQ2VQ1CQ1WO2O3O5O:g00iZQ2vO1O;g00k4S2{Q1:g00kRg00lnS2|g00mSQ1{Q1qQ1{Q1PQ14O1Q1uQ1{Q1PQ14O1O2O3S2}O2S2~O2Q1:Q2YQ1:f0Q1HQ19Q1PQ14O1O2S30O3i231bpB0123S31Q2{Q1:Q1HQ19Q1NQ1WQ2~O2O2Q31Q2VQ1:Q30O2Q2YQ1:Q30Q30O3eQ1HQ19Q1NQ2yQ19Q1HQ19Q1WO2O2Q2~O2O2Q2zQ1WQ2~O2O6g00n;S32g00ncS33Q2|Q2gQ1{Q19Q2}O3O3S34g00oOQ2|Q1{Q2}O3O6Q2YQ1:Q34Q30Q1:eO3Q1iQ1DfYQ21Q1:Q2oQ1gQ21Q1:Q2tQ2;Q21Q1:Q21Q1:Q2<Q23Q1:Q1HQ19f9O2S35O2S36Q2=O4Q2>Q2BO4S37O4O4f<Q2Tf;Q1gf:Q1hQ1DO1Q1qQ1>Q1PQ1;Q1;Q13Q13Q1;Q13Q13Q13Q13Q1;Q13Q1;Q13Q13Q18O1O1S38O1O1O1O1O1S39O1O1O1O1O1O1O1O1S3:Q1uQ1>Q3:O2O3S3;g010mQ33Q1qQ1=Q1PQ13Q1xO1S3<O1S3=Q1uQ1=Q1PQ39O1O2O3Q1qQ1=Q1WQ1uQ1=Q1|O2O3Q2}O4S3>Q20Q1\Q21Q1:Q2oQ1gQ21Q1:Q21Q1:Q2qQ27Q21Q1:Q21Q1:Q22Q23Q1:Q30O2Q22O4S3?Q2rQ2:O4O4Q2;Q37O4O4f<Q1HQ19Q1PQ13Q13Q1;Q2SO1O1O1O1O2S3@f;Q1gf:Q1hQ1DO1O7Q2VQ2WQ23Q1?Q3;O2S3AO2Q2YQ2WQ2ZQ1DQ2TO2Q3AO3dQ2]Q2YQ2[Q2^Q3;O1Q2\O3dQ2VQ2bQ23Q2aQ2cQ2`Q1CQ3>Q20O4O2S3BO2Q2YQ2bQ2eQ3;O1Q3BO3dg011YS3CQ1:Q1:Q2lQ10Q1\Q21Q1:Q21Q1:Q21Q1:Q21Q1:Q21Q1:Q2AQ2@Q22O4Q2>Q2?O4Q2;Q21Q1:Q28Q36Q2=O4O4Q23Q1:fYO2S3DQ21Q1:Q21Q1:Q2pQ36Q26O4Q27Q2sO4O4S3EQ1gQ21Q1:Q21Q1:Q21Q1:Q21Q1:Q22Q2QQ22O4S3FQ2OQ2PO4S3GQ2KQ21Q1:Q21Q1:Q22Q23Q1:f0O2S3HQ22O4S3IQ2DQ2NO4O4Q2nQ21Q1:Q21Q1:Q2CQ23Q1:Q1HQ19f:O2S3JO2S3KQ2EO4Q2FQ2JO4S3LO4O4f=Q3@f<Q1gf;Q1hQ1DO1O7O2i241tpB0124Q34Q30f0O5Q2{Q1:g0134Q30Q2yQ12Q1aO1S3MQ1qQ3MQ1TQ1uQ3MQ1TO2O3S3NO2O2Q1:Q2YQ1:f0Q1HQ19Q1PQ13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q38O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S3OO1S3PO2S3QO3pB0123Q2VQ1:Q3QO2Q2YQ1:Q3QQ3QO3eQ32g014PS3RQ30g015<Q3MQ19Q3NO3O3S3Sg015gQ30Q3NO2O6Q2YQ1:Q3SQ3QQ1:eO3Q1iQ1DfZQ21Q1:Q3EQ1gQ21Q1:Q21Q1:Q3GQ2KQ21Q1:Q3?Q2DQ2NO4O4Q2nQ3LO4O4f=Q3@f<Q1gf;Q1hQ1DO1Q1qQ1>Q1PQ1;Q1;Q13Q13Q1;Q13Q13Q13Q13Q1;Q13Q1;Q1;Q13Q13Q13Q13Q1;Q13Q1;Q1SO1O1O1O1O1S3TO1O1O1O1O1O1O1O1S3UO1O1O1O1O1O1O1O1S3VQ1uQ1>Q3VO2O3S3Wg017EQ3RQ1qQ1=Q3=Q1uQ1=Q1PQ3UO1O2O3Q1qQ1=Q3=Q1uQ1=Q1PQ3TO1O2O3Q3NO4S3XQ20Q1\Q21Q1:Q3EQ1gQ21Q1:Q21Q1:Q3GQ2KQ21Q1:Q21Q1:Q22Q23Q1:Q3QO2Q22O4S3YQ2DQ2NO4O4Q2nQ3LO4O4S3Zf=Q1HQ19Q1PQ13Q13Q13Q13Q1;Q1nO1S3[O1S3\O1O1O1O1S3]O2S3^f<Q1gf;Q1hQ1DO1O7Q2VQ2WQ23Q1?Q3WO2S3_O2Q2YQ2WQ2ZQ1DQ3@O2Q3_O3dQ2]Q2YQ2[Q2^Q3WO1Q2\O3dQ2VQ2bQ23Q2aQ2cQ2`Q1CQ3XQ20O4O2S3`O2Q2YQ2bQ2eQ3WO1Q3`O3dQ3CQ1:Q1:Q2lQ10Q1\Q21Q1:Q21Q1:Q21Q1:Q21Q1:Q21Q1:Q2IQ2HQ22O4Q2FQ2GO4Q2nQ21Q1:Q28Q3KQ2EO4O4Q23Q1:fZO2S3aQ21Q1:Q21Q1:Q3FQ3KQ2PO4Q2KQ21Q1:Q2<Q2DQ2NO4O4O4S3bQ1gQ21Q1:Q21Q1:Q21Q1:Q21Q1:Q22Q2@Q22O4S3cQ2>Q2?O4S3dQ2;Q21Q1:Q3IQ25Q2=O4O4Q3DQ21Q1:Q21Q1:Q2pQ23Q1:Q1HQ19f;O2S3eO2Q26O4Q27Q2sO4S3fO4O4f>Q3^f=Q1gf<Q1hQ1DO1O7O2pB0124Q3SQ3Qf0O5Q1iQ1DfZQ3Zf=Q3^f<Q1gf;Q1hQ1DO1Q1qQ1>Q1PQ1;Q1;Q13Q13Q13Q1;Q1;Q13Q13Q1;Q13Q1;Q13Q1;Q1;Q1;Q1;Q13Q1;Q13Q13Q1;Q1xO1S3gO1S3hO1O1O1O1O1S3iO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S3jQ1uQ1>Q3jO2O3S3kg0181S3lg018]Q1qQ1=Q1PQ1;Q1<O1S3mO1S3nQ1uQ1=Q1PQ3iO1O2O3Q1qQ1=Q1yQ1uQ1=Q1PQ3hO1O2O3Q1qQ12Q1bO1S3oQ1PQ13Q13Q1bO1O1O1S3pQ1uQ3oQ3pO2O3S3qO4S3rQ20Q1\Q3Zf=Q2[Q1:g019OS3sQ19Q35Q3JO3S3tQ1eQ1HQ19Q1PQ13Q13Q1;Q3\O1O1O1O1S3uO2S3vn0100000020000S3wf<Q1gf;Q1hQ1DO1O7Q2VQ2WQ23Q1?Q3kO2S3xO2Q2YQ2WQ2ZQ1DQ3^O2Q3xO3dQ2]Q2YQ2[Q2^Q3kO1Q2\O3dQ2VQ2bQ23Q2aQ2cQ2`Q1CQ3rQ20O4O2S3yO2Q2YQ2bQ2eQ3kO1Q3yO3dg01:<S3zQ1:Q2lQ10Q1\Q21Q1:Q3bQ1gQ21Q1:Q21Q1:Q3dQ2;Q21Q1:Q3YQ25Q2=O4O4Q3DQ3fO4O4S3{f>f0f=Q1gf<Q1hQ1DO1O7O2i251ypB0125Q2[Q1:Q3tQ2fQ19Q3^Q2gQ3oQ19Q3qO3O3Q2fQ19Q3^Q2uO3n0100000020101Q3wg01;WS3|Q3tQ3]Q1dQ3uQ20Q3oQ3qQ2VQ1CQ1dO2S3}Q2VQ1CQ3uO2O9O4Q1JQ1Kf9f:O2Q1MQ1Nf:Q3PO2f9O2Q1[Q1Df[Q1\Q3{f>Q2[Q1:Q3sQ19Q3JQ3eO3Q1eQ3vn0100000020000f=Q1gf<Q1hQ1DO1O7O3f7Q1Kf:f;O2g01=6S3~Q2[Q3sQ19Q3eQ1HQ19f<O2S40O3S41Q1wQ2{Q1Cf;Q1CQ2YQ2[g01=RS42f0Q2yQ19Q1HQ19f=O2S43O2S44O2S45Q1wO3i261zpB0126Q2{Q1Cf<Q1CQ2YQ2[Q42f<f0O2S46Q1wO3pB0126Q1CQ1CQ1VQ2YQ2[Q42f1f0O2S47Q1wO3Q1Kf2f1O2S48pB1000Q1Kf1f0O2Q2YQ2[Q42f2f1O2S49Q1wO3pB1000S4:Q48Q2YQ2[Q42f3f2O2S4;Q1wO3pB1000g01=of1f0O2f0n2001000000120000000i271mpB0127i281npB0128Q1CQ1CQ4:pB1127pB1128f0f<f=Q1CQ1CQ1Ig01>OS4<O1Q2kQ4<O1g01?;Q1Cg01?YS4=Q1Cf2O2f1g01@7Q1CO1O4S4>g01@US4?Q1CO1g01A3S4@g01AWS4AQ1CO1g01BBS4Bg01BaS4CQ4Cg01CAS4Dg01CaS4EQ4AQ1CO1Q4BQ4CQ4CQ4Dg01DES4FQ1Cg01E0S4GQ1CQ14O2S4Hg01ESS4IQ4GQ1CQ13Q14O1O2S4JO4g01F:S4KO7S4LQ1fQ4CO1Q4LO8g01FZQ4AQ1CO1Q4DO2S4Mg01G<f0f2Q2VQ2[Q1wO2Q2YQ2[g01Gnf0f2O2Q1wO3dg01HZQ1CQ1Wf1O3O4S4Ni294__ffpB2129i2:8__varmappB212:i2;5__witpB212;i2<4__x1pB012<i2=4__x2pB012=Q1CQ1CQ1Kf0f1O2Q1LpB1000pB112<pB112=f0f>f=f2O3i2>7__arithpB212>O3i2?1HpB212?Q2yQ19Q40O2S4Og01I9S4Pf<g01JVQ1QQ1XO2S4QQ1KQ1WQ1QO2Q1MQ1WQ1XO2Q1KQ1WQ1YO2pB1000pB1000S4RQ1MQ1WQ1QO2S4Sg01K>S4Tg01KZQ1QQ1Xf1O3pB0000i2@2HapB012@S4UQ4SQ4TQ1MQ1WQ1YO2pB1000pB112@S4VQ1CQ1IQ4<O1Q2kQ4<O1Q4=Q1Cf1O2S4WQ4?Q1CO1Q4@Q4AQ1CO1Q4BQ4CQ4CQ4DQ4EQ4AQ1CO1Q4BQ4CQ4CQ4DQ4FQ1Cg01L>Q1CQ4Hg01LaS4XQ1CQ3PO2O3S4YQ4IQ4XQ1CQ1PQ13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q3OO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S4ZO2S4[O4Q4KO7S4\Q1fQ4CO1Q4@Q4AQ1CO1Q4BQ4CQ4CQ4DQ4EQ4AQ1CO1Q4BQ4CQ4CQ4DQ4FQ1CQ4XQ1CQ1WO2S4]g01MDS4^Q4HO4Q4KO7S4_Q1fQ4CO1g01MkS4`Q4AQ1CO1Q4BQ4CQ4CQ4DQ4_Q4EQ4AQ1CO1Q4BQ4CQ4CQ4DQ4FQ1CQ4HQ4Ig01NOQ1CQ4XQ1CQ1QO2Q19O3S4aO4Q4KO7O7S4bO8O8Q4MQ4NpB2129pB212:pB212;pB012<Q1CQ1KQ1Nf0Q3PO2S4cQ4ZO2S4dQ1MQ1Wf1O2S4eQ1ZpB1000pB1000pB112<f0f?f9f:O3pB212>i2A7__sat12pB212Ai2B7__sat13pB212BO2S4fO6Q2yQ19Q3eO2S4gQ4Pf;Q4QQ4RQ4UQ4VQ1CQ1IQ4<O1Q2kQ4<O1Q4WQ4?Q1CO1Q4@Q4AQ1CO1Q4BQ4CQ4CQ4DQ4`Q4AQ1CO1Q4BQ4CQ4CQ4DQ4_Q4EQ4AQ1CO1Q4BQ4CQ4CQ4DQ4FQ1CQ4HQ4IQ4[O4Q4KO7O7Q1fQ4CO1Q4bO8Q4MQ4NpB2129pB212:pB212;pB012<S4hQ1CQ1VQ1MQ1Wf0O2Q1Kf0Q4ZO2O2Q1VQ4eQ1Kf1Q1YO2O2pB1000pB112<S4if0f>f;O2pB212>pB212ApB212BO2S4jO6Q2YQ2[Q42Q4gQ4OO2S4kQ1wO3eQ2YQ2[Q41Q1wO3eO4Q2YQ2[Q1wQ41O3g01O2S4lQ2[Q1wQ2[Q1[Q1Df^Q1\Q21Q1:Q21Q1:Q21Q1:Q21Q1:Q21Q1:Q2=Q25Q22O4Q2;Q2CO4S4mQ23Q1:f[O2S4nQ21Q1:Q28Q23Q1:Q43O2S4oQ2?O4O4Q23Q1:f]O2S4pQ21Q1:Q21Q1:Q21Q1:Q22Q2rQ22O4S4qQ4oQ2LO4Q3DQ21Q1:Q3FQ2>Q26O4S4rO4S4sO4Q1gQ21Q1:Q21Q1:Q21Q1:Q21Q1:Q22Q2DQ22O4S4tQ2KQ2<O4Q3aQ21Q1:Q3YQ2FQ2PO4O4Q23Q1:f\O2S4uQ21Q1:Q21Q1:Q21Q1:Q22Q2HQ22O4S4vQ23Q1:Q1HQ19f>O2S4wO2S4xQ2GO4Q2nQ21Q1:Q2pQ2OQ2EO4S4yO4O4S4zO4S4{fAQ2[Q1:f0Q1eQ3vn0100000020000f@Q1gf?Q1hQ1DO1O7O3pB0123S4|f5Q40O1Q1[Q1Df]Q1\Q21Q1:Q21Q1:Q21Q1:Q21Q1:Q21Q1:Q2NQ2DQ22O4Q2KQ2<O4Q3aQ21Q1:Q28Q23Q1:Q40O2S4}Q2PO4O4Q4uQ21Q1:Q21Q1:Q4vQ4}Q2GO4Q2nQ4yO4O4Q1gQ21Q1:Q21Q1:Q21Q1:Q4qQ27Q2LO4Q3DQ21Q1:Q3YQ2>Q26O4O4Q4nQ21Q1:Q21Q1:Q3cQ4oQ2?O4Q2;Q21Q1:Q2CQ25Q2=O4O4O4O4S4~f@Q1ef?Q1gf>Q1hQ1DO1O7O3eQ3sQ19Q40Q43O3S50f0O6pB212?i2C2HMpB012Cf0O1Q1MQ1Nf;Q3PO2f:O2Q3~Q2[Q41Q2\Q2{Q1Cf;Q1CQ2YQ2[Q45Q2\O3pB0126Q2{Q1Cf<Q1CQ2YQ2[Q46Q2\O3pB0126Q1CQ1CQ1VQ2YQ2[Q47Q2\O3Q1Mf1f2O2S51pB1000Q1Mf0f1O2Q2YQ2[Q49Q2\O3pB1000S52Q51Q2YQ2[Q4;Q2\O3pB1000g01ONf1f0O2f0n2001000000120000000pB0125pB0122S53Q1CQ1CQ52pB1125pB1122S54f0f<f=Q1CQ1CQ1IQ4<O1Q2kQ4<O1Q4>Q4?Q1CO1Q4@Q4AQ1CO1Q4BQ4CQ4CQ4DQ4EQ4AQ1CO1Q4BQ4CQ4CQ4DQ4FQ1CQ4YQ4^Q4JO4Q4KO7S55Q1fQ4CO1Q4EQ4AQ1CO1Q4BQ4CQ4CQ4DQ4FQ1CQ4HQ4^Q4JO4Q4KO7O8Q4MQ4NpB2129pB212:pB212;pB012<pB012=Q1CQ1CQ1MQ4cf1O2S56Q51pB1000pB112<pB112=f0f=f>f2O3pB212>O3pB212?Q4OQ4fO6Q4gQ4jO6Q2YQ2[Q4kQ2\O3eQ2YQ2[Q41Q2\O3eO4Q2YQ2[Q2\Q41O3Q4lQ2[Q2\Q4|Q2{Q1:g01OnQ43Q3QO2Q1:Q2YQ1:f0Q1HQ19Q1Nf>Q3PO2S57O2S58O3pB0123S59Q2{Q1:Q1HQ19Q1Nf=Q2yQ19Q3QO2S5:O2O2S5;Q59Q2{Q1:Q1HQ19Q1Nf=Q3PO2O2S5<Q59Q2VQ1:Q5<O2Q2YQ1:Q5<Q5<O3eQ5;g01QIQ3Pf=O2O6Q1HQ19Q1NQ44Q5:O2O2Q2zf=Q5:O2O6Q32Q33Q43Q3QO3S5=g01RnQ43Q3QO2O6Q2YQ1:Q5=Q5<Q1:eO3Q1iQ1Df^Q4{fAQ3vf@Q1gf?Q1hQ1DO1Q1qQ1>Q1PQ1;Q1;Q13Q13Q1;Q1;Q13Q1;Q1;Q13Q1;Q13Q13Q13Q13Q13Q1;Q13Q1;Q13Q3<O1O1O1O1O1S5>O1O1O1O1O1O1O1O1S5?O1O1O1O1O1O1O1O1S5@Q1uQ1>Q5@O2O3S5Ag01TKQ33Q1qQ1=Q3nQ1uQ1=Q1PQ5?O1O2O3Q1qQ1=Q1yQ1uQ1=Q1PQ5>O1O2O3Q1qQ1=Q3=Q1uQ1=Q3=O2O3O4S5BQ20Q1\Q21Q1:Q21Q1:Q21Q1:Q4mQ4nQ21Q1:Q28Q23Q1:Q58O2Q2?O4O4Q4pQ4sO4Q1gQ4zO4S5CfAQ1HQ19Q1PQ13Q13Q13Q1;Q3[O1S5DO1O1O1O1S5EO2S5Ff@Q1gf?Q1hQ1DO1O7Q2VQ2WQ23Q1?Q5AO2S5GO2Q2YQ2WQ2ZQ1DQ3vO2Q5GO3dQ2]Q2YQ2[Q2^Q5AO1Q2\O3dQ2VQ2bQ23Q2aQ2cQ2`Q1CQ5BQ20O4O2S5HO2Q2YQ2bQ2eQ5AO1Q5HO3dQ3CQ1:Q1:Q2lQ10Q1\Q21Q1:Q21Q1:Q21Q1:Q21Q1:Q21Q1:Q2EQ2OQ22O4Q2nQ2pO4S5IQ4uQ21Q1:Q28Q3HQ2GO4O4Q23Q1:f^O2S5JQ21Q1:Q21Q1:Q4tQ4xQ2<O4Q3aQ21Q1:Q3cQ2FQ2PO4S5KO4S5LO4Q1gQ21Q1:Q21Q1:Q21Q1:Q21Q1:Q22Q25Q22O4S5MQ2;Q2CO4Q4nQ21Q1:Q3YQ27Q2?O4O4Q4pQ21Q1:Q21Q1:Q4qQ23Q1:Q1HQ19f?O2O2S5NQ2LO4Q3DQ4rO4O4S5OO4fBQ5FfAQ1gf@Q1hQ1DO1O7O2pB0124Q32Q33Q4wQ3QO3Q58f0O5Q1iQ1Df^Q5CfAQ5Ff@Q1gf?Q1hQ1DO1Q1qQ1>Q1PQ1;Q1;Q13Q13Q13Q1;Q1;Q13Q13Q1;Q1;Q13Q1;Q1;Q1;Q1;Q13Q13Q1;Q13Q1;Q3gO1S5PO1O1O1O1O1S5QO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S5RQ1uQ1>Q5RO2O3S5SQ3lg01U7Q1qQ1=Q1PQ1RO1Q1uQ1=Q1PQ5QO1O2O3Q1qQ1=Q3nQ1uQ1=Q1PQ5PO1O2O3Q1qQ3oQ1PQ13Q13Q3mO1O1O1S5TQ1uQ3oQ5TO2O3S5UO4S5VQ20Q1\Q5CfAQ2[Q1:g01UiS5WQ3sQ19Q43Q58O3O1S5XQ1eQ1HQ19Q1PQ13Q13Q1;Q5DO1O1O1O1S5YO2S5Zn0100000020000S5[f@Q1gf?Q1hQ1DO1O7Q2VQ2WQ23Q1?Q5SO2S5\O2Q2YQ2WQ2ZQ1DQ5FO2Q5\O3dQ2]Q2YQ2[Q2^Q5SO1Q2\O3dQ2VQ2bQ23Q2aQ2cQ2`Q1CQ5VQ20O4O2S5]O2Q2YQ2bQ2eQ5SO1Q5]O3dQ3zQ1:Q2lQ10Q1\Q21Q1:Q21Q1:Q21Q1:Q5IQ4uQ21Q1:Q28Q23Q1:Q1HQ19Q1Nf?Q3PO2S5^O2S5_O2Q2GO4O4Q5JQ5LO4Q1gQ5OO4S5`fBf0fAQ1gf@Q1hQ1DO1O7O2pB0125Q2[Q1:Q5XQ2fQ19Q5FQ2gQ3oQ19Q5UO3O3Q2fQ19Q5FQ2uO3n0100000020101Q5[Q3|Q5XQ5EQ1dQ5YQ20Q3oQ5UQ3}Q2VQ1CQ5YO2O9O4Q3~Q2[Q5XQ1wQ2{Q1Cf=Q1CQ2YQ2[Q5WQ42f0Q2yQ19Q5_O2O2O1Q1wO3pB0126Q2{Q1CQ57Q1CQ2YQ2[Q5WQ42f>f0O2O1Q1wO3pB0126g01VGQ2YQ2[Q5WQ42f=Q57O2S5aO1Q1wO3Q2YQ2[Q42f>Q5^O2S5bQ2\O3pB1000Q2YQ2[Q5aQ2\O3Q2YQ2[Q5WQ5bO1Q1wO3pB1000g01VbQ5aO1Q53Q54f0f>Q5^Q1CQ1CQ1IQ4<O1Q2kQ4<O1Q4>Q4?Q1CO1Q4@Q4AQ1CO1Q4BQ4CQ4CQ4DQ55Q1fQ4CO1Q55O8Q4MQ4NpB2129pB212:pB212;pB012<pB012=Q1CQ1CQ56Q1MQ1Nf1Q3PO2f2O2pB1000pB112<pB112=f0f?f@f4O3pB212>O3pB212?O4Q2yQ19Q58O2S5cQ4PQ57Q4QQ4RQ4UQ4VQ1CQ1IQ4<O1Q2kQ4<O1Q4WQ4?Q1CO1Q4@Q4AQ1CO1Q4BQ4CQ4CQ4DQ4\Q1fQ4CO1Q4@Q4AQ1CO1Q4BQ4CQ4CQ4DQ4_Q1fQ4CO1Q4`Q4AQ1CO1Q4BQ4CQ4CQ4DQ4EQ4AQ1CO1Q4BQ4CQ4CQ4DQ4FQ1CQ4]Q4^Q4YO4Q4KO7Q4EQ4AQ1CO1Q4BQ4CQ4CQ4DQ4FQ1CQ4YQ4IQ4aO4Q4KO7O7O8O8Q4MQ4NpB2129pB212:pB212;pB012<Q1CQ4dQ4eQ1VQ1MQ1WQ1Nf2Q3PO2S5dO2Q1KQ5dQ1YO2O2pB1000pB1000pB112<f0fAf;f<O3pB212>pB212ApB212BO2O6Q44Q4Pf=Q4QQ4RQ4UQ4VQ4hQ4if0f@f=O2pB212>pB212ApB212BO2O6Q2YQ2[Q5WQ42Q44Q5cO2O1Q1wO3eQ2YQ2[Q5XQ1wO3eO4Q2YQ2[Q1wQ5XO3Q4lQ2[Q1wQ2[Q1[Q1Df`Q1\Q21Q1:Q21Q1:Q21Q1:Q21Q1:Q21Q1:Q26Q2>Q22O4Q3DQ3FO4Q4pQ21Q1:Q28Q23Q1:Q1HQ19Q1Nf@Q3PO2O2O2Q2LO4O4Q23Q1:f_O2Q21Q1:Q21Q1:Q5MQ5NQ2CO4Q4nQ21Q1:Q4vQ27Q2?O4O4O4Q1gQ21Q1:Q21Q1:Q21Q1:Q21Q1:Q22Q2OQ22O4Q2nQ2pO4Q4uQ21Q1:Q3YQ2KQ2GO4O4Q5JQ21Q1:Q21Q1:Q4tQ23Q1:Q1HQ19f@O2O2Q2<O4Q3aQ5KO4O4O4fCQ2[Q1:f0Q1eQ5Zn0100000020000fBQ1gfAQ1hQ1DO1O7O3pB0123f7Q5_O1Q1[Q1Df_Q1\Q5`fBQ1efAQ1gf@Q1hQ1DO1O7O3eQ5WQ3sQ19Q4wQ5_O3O1f0O6pB212?OBOBi2D3sfEpB212DQ1[Q1Df]Q1\Q4~f@Q3vf?Q1gf>Q1hQ1DO1O7O3eQ50f0O6pB212?pB012Cf0O1n201100001021100011000OBOBpB212DOBpB212DOBQ1[Q1DfXQ1\Q1]fWfVfUfTfSfRfQfPQ1^fOQ1^fNfMfLfKfJfIfHQ1`fGfFfEfDfCfBfAf@f?f>f=f<OOf;Q1pf:Q1gf9Q1hQ1DO1O7O3ei2E1KpB012Ei2F2MIpB012Fi2G4HSB1pB012Gi2H4HSB0pB012Hi2I3HM0pB012IpB012Ci2J3SBCpB012Ji2K1MpB012Ki2L2SBpB012LpB0127i2M2fcpB012Mi2N1FpB012Ni2O2t6pB012Oi2P2t5pB012Pi2Q2t4pB012Qi2R2t3pB012Ri2S3s11pB012Si2T3s10pB012Ti2U2s9pB012Ui2V2s8pB012Vi2W2s7pB012Wi2X2s6pB012Xi2Y2s5pB012Yi2Z2s4pB012Zi2[2s2pB012[i2\2a7pB012\i2]2a6pB012]i2^2a5pB012^i2_2a4pB012_i2`2a3pB012`i2a2a2pB012ai2b2a0pB012bi2c2s0pB012ci2d2t2pB012di2e2t1pB012ei2f2t0pB012fi2g2tppB012gi2h2gppB012hi2i2sppB012ii2j2rapB012ji2k1PpB012ko").
Qed.

Lemma qcbs_j2 : forall (P : machine_state -> Prop) ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 (F : bvmap 5 word) fc (m : mem) (SB p : Z),
  rw_cells asegs m i_spacebeg [C8 (Z_to_bv 64 SB)] -> (p < SB \/ SB + 2^37 <= p)%Z -> (0 <= p < 2^64)%Z -> (0 <= SB)%Z ->
  (SB + 2^37 < 2^64)%Z -> mem_inv asegs m ->
  evt asegs P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 SB) (Z_to_bv 64 (SB + 2^37)) a2 a3 a4 a5 a6 a7 (Z_to_bv 64 p)
                       (Z_to_bv 64 INST) (Z_to_bv 64 (2^37)) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 0x37ca4) fc None m (seg_rom asegs)) ->
  evt asegs P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p) a1 a2 a3 a4 a5 a6 a7 s2 (Z_to_bv 64 INST) (Z_to_bv 64 (2^37))
                       s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 0x37bb0) fc None m (seg_rom asegs)).
Proof.
  intros until p. intros SBC HP HP0 HSB0 HSB1 MI K.
  unfold i_spacebeg, INST, g_instance in *. change (789656 + 32)%Z with 789688%Z in SBC.
  zhide.
  zstep. zstep. zstep. zstep.
  destruct HP as [HP|HP].
  - ifF. zstep. exact K.
  - ifT. zstep. ifT. exact K.
Qed.

Lemma qcbs_j3 : forall (P : machine_state -> Prop) ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 (F : bvmap 5 word) fc (m : mem) (SB p : Z),
  rw_cells asegs m i_spacebeg [C8 (Z_to_bv 64 SB)] -> (p < SB \/ SB + 2^37 <= p)%Z -> (0 <= p < 2^64)%Z -> (0 <= SB)%Z ->
  (SB + 2^37 < 2^64)%Z -> mem_inv asegs m ->
  (forall s4', evt asegs P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 SB) a2 a3 a4 a5 a6 a7 (Z_to_bv 64 p) (Z_to_bv 64 INST)
                                   s4' s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                              F (Z_to_bv 64 0x37d40) fc None m (seg_rom asegs))) ->
  evt asegs P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 p) (Z_to_bv 64 INST) (Z_to_bv 64 (2^37))
                       s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 0x37cd4) fc None m (seg_rom asegs)).
Proof.
  intros until p. intros SBC HP HP0 HSB0 HSB1 MI K.
  unfold i_spacebeg, INST, g_instance in *. change (789656 + 32)%Z with 789688%Z in SBC.
  zhide.
  zstep. zstep.
  destruct HP as [HP|HP].
  - ifT. apply K.
  - ifF. zstep. zstep. ifT. apply K.
Qed.

Lemma gbb_mem_frame : forall PAB nres n ws MB MSZ SZ IDX W (m m' : mem), gbb_mem PAB nres n ws MB MSZ SZ IDX m ->
  munch W m m' -> wmono asegs m m' -> disjoint_from W img_hull_lo (img_hull_hi - img_hull_lo) ->
  disjoint_from W PAB (8 * Z.of_nat (length ws)) -> disjoint_from W MB 32 -> gbb_mem PAB nres n ws MB MSZ SZ IDX m'.
Proof.
  intros PAB nres n ws MB MSZ SZ IDX W m m' (PG & (CH & NR & MX) & PAD & ARR & HH) MU WM H1 H2 H3.
  unfold img_hull_lo, img_hull_hi in H1. unfold gbb_mem, sec_page, sec_core, sec_pad, shdr in *.
  change i_sec_mutex with 790336%Z in *. change i_sec_page with 789720%Z in *. change i_sec_chunks with 789728%Z in *.
  change i_sec_nres with 789768%Z in *.
  split; [| split; [split; [| split]| split; [| split]]].
  - apply (rw_cells_transport asegs W m m' _ _ PG MU WM). cbn [cells_size csize Nat.add Z.of_nat]. eapply dep_disj_sub; [exact H1| |]; lia.
  - apply (rw_cells_transport asegs W m m' _ _ CH MU WM). cbn [cells_size csize Nat.add Z.of_nat]. eapply dep_disj_sub; [exact H1| |]; lia.
  - apply (rw_cells_transport asegs W m m' _ _ NR MU WM). cbn [cells_size csize Nat.add Z.of_nat]. eapply dep_disj_sub; [exact H1| |]; lia.
  - apply (rw_cells_transport asegs W m m' _ _ MX MU WM). cbn [cells_size csize Nat.add Z.of_nat]. eapply dep_disj_sub; [exact H1| |]; lia.
  - apply (rw_cells_transport asegs W m m' _ _ PAD MU WM). cbn [cells_size csize Nat.add Z.of_nat length]. eapply dep_disj_sub; [exact H1| |]; lia.
  - apply (u64arr_transport asegs W m m' _ _ ARR MU WM). exact H2.
  - apply (rw_cells_transport asegs W m m' _ _ HH MU WM). exact H3.
Qed.

Lemma qthread_cells_frame2 : forall TCX T W (m m' : mem), thread_cells TCX T m -> munch W m m' -> wmono asegs m m' ->
  disjoint_from W 801632 8 -> disjoint_from W 6255232 8 -> disjoint_from W 6391424 8 -> disjoint_from W (TCX + 0x98) 8 ->
  thread_cells TCX T m'.
Proof.
  intros TCX T W m m' [(KI & K & TS & T0) TT] MU WM H1 H2 H3 H4.
  unfold thread_cells, tsd_cells, g_tsd_key_inited, g_tsd_key, pth_tsd, g_pthread_tsd_main in *.
  split; [split; [| split; [| split]]|].
  - apply (rw_cells_transport asegs W m m' _ _ KI MU WM). cbn [cells_size csize Nat.add]. eapply dep_disj_sub; [exact H1| |]; lia.
  - apply (rw_cells_transport asegs W m m' _ _ K MU WM). cbn [cells_size csize Nat.add]. eapply dep_disj_sub; [exact H1| |]; lia.
  - apply (rw_cells_transport asegs W m m' _ _ TS MU WM). exact H2.
  - apply (rw_cells_transport asegs W m m' _ _ T0 MU WM). exact H3.
  - apply (rw_cells_transport asegs W m m' _ _ TT MU WM). exact H4.
Qed.

Definition qcbrec_sec_W (T sp : Z) : list (Z * Z) := [(i_sec_mutex, i_sec_mutex + 4); (T + 2840, T + 2856); (sp - 80, sp)]%Z.

Definition qcbrec_sec_post (rao sp gp tp s0o s1o s2o s3o s4o s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (p : Z) (W : list (Z * Z)) (lo : Z) (P : mem -> Prop) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0' t1' t2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
    ms' = MS (mkR rao sp gp tp t0' t1' t2' s0o s1o (Z_to_bv 64 SEC) (Z_to_bv 64 GSTAT) (Z_to_bv 64 p) a3' a4' a5' a6' a7'
                  s2o s3o s4o s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F (Z_to_bv 64 secdealloc_entry) fc None m' (seg_rom asegs)
    /\ munch W m m' /\ wmono asegs m m' /\ mem_inv asegs m' /\ P m' /\ stk asegs m' lo (bv_unsigned sp).

Definition qcbs_after (PAB nres n0 : Z) (ws : list word) (MB MSZ SZ IDX M n b1 T rf rfd : Z) (m : mem) : Prop :=
  gbb_mem PAB nres n0 ws MB MSZ SZ IDX m
  /\ rw_cells asegs m M [C1 (Z_to_bv 8 3); C1 (Z_to_bv 8 b1); C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 n)]
  /\ rw_cells asegs m (T + 2840) [C8 (Z_to_bv 64 (rf + 1)); C8 (Z_to_bv 64 (rfd + n))].

Lemma qcbrec_sec_spec : forall ra sp gp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : mem) (ACEIL SB PAB nres n0 : Z) (ws : list word) (MB MSZ SZ IDX M n b1 TCX T rf rfd CBP lo : Z),
  gbb_mem PAB nres n0 ws MB MSZ SZ IDX m ->
  (0 < PAB)%Z -> (PAB + 8 * Z.of_nat (length ws) <= lo)%Z -> hide (PAB + 8 * Z.of_nat (length ws) <= img_hull_lo \/ img_hull_hi <= PAB)%Z ->
  (1 <= n0 <= Z.of_nat (length ws))%Z -> In MB (firstn (Z.to_nat n0) (map bv_unsigned ws)) ->
  Forall (fun ch => ch <= M -> ch <= MB)%Z (firstn (Z.to_nat n0) (map bv_unsigned ws)) ->
  (0 < MB)%Z -> (MB mod 4096 = 0)%Z -> (MB + MSZ <= lo)%Z -> (MB + 4096 <= M)%Z -> (M + 16 <= MB + MSZ)%Z ->
  hide (MB + MSZ <= img_hull_lo \/ img_hull_hi <= MB)%Z -> hide (MB + MSZ <= SB \/ SB + 2^37 <= MB)%Z ->
  (1 <= n < 2^32)%Z -> (0 <= b1 < 256)%Z ->
  rw_cells asegs m M [C1 (Z_to_bv 8 3); C1 (Z_to_bv 8 b1); C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 n)] ->
  rw_cells asegs m i_spacebeg [C8 (Z_to_bv 64 SB)] -> SB_ok ACEIL SB ->
  thread_cells TCX T m -> tsep ACEIL SB T TCX ->
  hide (PAB + 8 * Z.of_nat (length ws) <= T \/ T + 4096 <= PAB)%Z -> hide (MB + MSZ <= T \/ T + 4096 <= MB)%Z ->
  rw_cells asegs m (T + 2840) [C8 (Z_to_bv 64 rf); C8 (Z_to_bv 64 rfd)] ->
  stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 80)%Z -> (ACEIL <= lo)%Z -> (bv_unsigned sp <= 2^47)%Z ->
  mem_inv asegs m ->
  evt asegs (qcbrec_sec_post ra sp gp (Z_to_bv 64 tpA) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (MB + 4096)
               (qcbrec_sec_W T (bv_unsigned sp)) lo (qcbs_after PAB nres n0 ws MB MSZ SZ IDX M n b1 T rf rfd) m)
    (MS (mkR ra sp gp (Z_to_bv 64 tpA) t0 t1 t2 s0 s1 (Z_to_bv 64 CBP) (Z_to_bv 64 M) a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 qcbrec_entry) fc None m (seg_rom asegs)).
Proof.
  intros until lo. intros GM HPAB HPABl HPABs Hn0 HIN HMAX HMB0 HMBal HMBl HM1 HM2 HMBs HMBSB Hn Hb1 HD SBC HSBo TC TSEP HPABT HMBT
    STS ST HLO HAC HSP MI.
  pose proof HSBo as (HSB1 & HSB2 & HSB3 & HSB4). apply box in HSB2. unfold kHighShadowEnd in *.
  pose proof TSEP as (TOK & HTCX0 & HTCXA & HTCXi & HTSB & HTCXSB & HTX & HTs & HTCXs). destruct TOK as (HT0 & HT4k & HTA & HA47 & HTi).
  apply box in HT4k. apply box in HMBal.
  apply box in HTCXi. apply box in HTSB. apply box in HTCXSB. apply box in HTX. apply box in HTs. apply box in HTCXs. apply box in HTi.
  apply box in HIN. apply box in HMAX.
  unfold hide in HPABs, HMBs, HMBSB, HPABT, HMBT. apply box in HPABs. apply box in HMBs. apply box in HMBSB. apply box in HPABT.
  apply box in HMBT.
  apply box in GM. apply box in TC. apply box in HD. apply box in STS.
  unfold i_spacebeg, INST, g_instance, qcbrec_entry in *. change (789656 + 32)%Z with 789688%Z in SBC.
  pose proof (munch_refl (qcbrec_sec_W T (bv_unsigned sp)) m) as MU. pose proof (wmono_refl asegs m) as WM.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp)]%Z m) as MUp.
  unfold qcbrec_sec_W, i_sec_mutex, INST, g_instance in MU. change (789656 + 680)%Z with 790336%Z in MU.
  carve_frame 48%nat ST.
  zhide.
  do 7 zstep. do 4 zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    pose proof (gbb_mem_frame _ _ _ _ _ _ _ _ _ m mm (unbox _ GM) MUp WM ltac:(cbn [disjoint_from]; unfold img_hull_lo, img_hull_hi; lia)
                  ltac:(cbn [disjoint_from]; lia) ltac:(cbn [disjoint_from]; lia)) as GMm;
    pose proof (qthread_cells_frame _ _ _ m mm (unbox _ TC) MUp WM ltac:(cbn [disjoint_from]; unfold img_hull_lo, img_hull_hi; lia)
                  ltac:(cbn [disjoint_from]; lia)) as TCm;
    pose proof (rw_cells_transport asegs _ m mm _ _ (unbox _ HD) MUp WM ltac:(cbn [disjoint_from cells_size csize Nat.add Z.of_nat]; lia))
      as HDm;
    pose proof (rw_cells_transport asegs _ m mm _ _ (unbox _ STS) MUp WM ltac:(cbn [disjoint_from cells_size csize Nat.add Z.of_nat]; lia))
      as STSm end.
  clear MUp GM TC HD STS. apply box in TCm. apply box in HDm. apply box in STSm.
  eapply qcbs_j1; [eassumption| pose proof (unbox _ HMBSB); lia| lia| lia| lia| eassumption|]. intros a1'.
  do 3 zstep.
  sp_facts.
  apply box in SBC. lazymatch goal with H : rw_cells asegs _ (bv_unsigned sp + -48) _ |- _ => apply box in H end.
  eapply evt_cut.
  { eapply (gbb_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ lo PAB nres n0 ws MB MSZ SZ IDX M).
    all: rewrite ?Esp; try eassumption; try (arith_goal; lia); try (unfold kHighShadowEnd; lia). }
  intros ms1 (q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & q8 & q9 & q10 & q11 & q12 & q13 & mg & E1 & MU1 & WM1 & MI1 & ST1 & GM1).
  subst ms1. unfold i_sec_mutex, INST, g_instance in MU1. change (789656 + 680)%Z with 790336%Z in MU1. rewrite Esp in MU1, ST1.
  clear GMm.
  replace (ret_pc (Z_to_bv 64 228272)) with (Z_to_bv 64 228272) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
  lazymatch goal with FRb : boxed (rw_cells asegs _ (bv_unsigned sp + -48) _) |- _ =>
    pose proof (rw_cells_transport asegs _ _ mg _ _ (unbox _ FRb) MU1 WM1 ltac:(cbn [disjoint_from cells_size csize Nat.add Z.of_nat]; lia)) as FR1;
    clear FRb end.
  pose proof (rw_cells_transport asegs _ _ mg _ _ (unbox _ SBC) MU1 WM1 ltac:(cbn [disjoint_from cells_size csize Nat.add Z.of_nat]; lia)) as SBC1.
  pose proof (qthread_cells_frame2 _ _ _ _ mg (unbox _ TCm) MU1 WM1 ltac:(cbn [disjoint_from]; lia) ltac:(cbn [disjoint_from]; lia)
                ltac:(cbn [disjoint_from]; lia) ltac:(pose proof (unbox _ HTCXi) as H0; unfold img_hull_lo, img_hull_hi in H0; cbn [disjoint_from]; lia)) as TC1.
  pose proof (rw_cells_transport asegs _ _ mg _ _ (unbox _ HDm) MU1 WM1
                ltac:(pose proof (unbox _ HMBs) as H0; unfold img_hull_lo, img_hull_hi in H0; cbn [disjoint_from cells_size csize Nat.add Z.of_nat]; lia))
    as HD1.
  pose proof (rw_cells_transport asegs _ _ mg _ _ (unbox _ STSm) MU1 WM1
                ltac:(pose proof (unbox _ HTi) as H0; unfold img_hull_lo, img_hull_hi in H0; cbn [disjoint_from cells_size csize Nat.add Z.of_nat]; lia))
    as STS1.
  clear SBC TCm HDm STSm.
  lazymatch goal with H : munch _ ?m0 mg |- _ => match goal with H' : munch _ m0 m0 |- _ => fail 1 | _ => idtac end end.
  eapply qcbs_j2; [eassumption| pose proof (unbox _ HMBSB); lia| lia| lia| lia| eassumption|].
  apply (munch_trans _ m _ mg) in MU; [| eapply munch_weaken; [| exact MU1]; intros xx Hx; clear - Hx; cbn [outside] in *; lia].
  apply (wmono_trans asegs m _ mg) in WM; [| exact WM1]. clear MU1 WM1.
  pose proof (munch_refl [(T + 2840, T + 2856); (bv_unsigned sp - 80, bv_unsigned sp)]%Z mg) as MUg.
  pose proof (wmono_refl asegs mg) as WMg. apply box in GM1.

  zstep.
  call (gcts_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ TCX T lo).
  all: rewrite ?Esp in *; try (arith_goal; lia); try eassumption.
  clear TC1.

  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    pose proof (munch_refl [(T + 2840, T + 2856)]%Z mm) as MUb; pose proof (wmono_refl asegs mm) as WMb end.
  do 8 zstep.
  apply box in HD1. apply box in SBC1.
  do 2 zstep.
  zstep. ifF.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    match goal with MUb' : munch [(_, _)] ?m3 mm, WMb' : wmono _ ?m3 mm |- _ =>
      pose proof (rw_cells_transport asegs _ m3 mm _ _ (unbox _ HD1) MUb' WMb'
                    ltac:(pose proof (unbox _ HMBT); cbn [disjoint_from cells_size csize Nat.add Z.of_nat]; lia)) as HD2;
      pose proof (rw_cells_transport asegs _ m3 mm _ _ (unbox _ SBC1) MUb' WMb'
                    ltac:(pose proof (unbox _ HTi) as H0; unfold img_hull_lo, img_hull_hi in H0;
                          cbn [disjoint_from cells_size csize Nat.add Z.of_nat]; lia)) as SBC2 end end.
  clear HD1 SBC1 MUb WMb.
  rewrite (Z.mod_small n 4294967296) in * by lia.
  eapply qcbs_j3; [eassumption| pose proof (unbox _ HMBSB); lia| lia| lia| lia| eassumption|]. intros s4'.
  do 11 zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    match goal with H : stk asegs mm _ _ |- _ => match goal with FRx : rw_cells asegs mm (bv_unsigned sp + -48) _ |- _ =>
      release_frame FRx H (bv_unsigned sp) end end end.
  apply evt_done. unfold qcbrec_sec_post, secdealloc_entry.
  do 13 eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [| eassumption].
  unfold qcbs_after. split; [| split; [eassumption|]].
  - lazymatch goal with |- gbb_mem _ _ _ _ _ _ _ _ ?mm => match goal with MUg' : munch [(_, _); (_, _)] ?m3 mm, WMg' : wmono _ ?m3 mm |- _ =>
      apply (gbb_mem_frame _ _ _ _ _ _ _ _ _ m3 mm (unbox _ GM1) MUg' WMg') end end.
    + pose proof (unbox _ HTi) as H0. unfold img_hull_lo, img_hull_hi in *. cbn [disjoint_from]. lia.
    + pose proof (unbox _ HPABT) as H0. cbn [disjoint_from]. lia.
    + pose proof (unbox _ HMBT) as H0. cbn [disjoint_from]. lia.
  - replace (rfd + n)%Z with (n + rfd)%Z by lia. eassumption.
Qed.
