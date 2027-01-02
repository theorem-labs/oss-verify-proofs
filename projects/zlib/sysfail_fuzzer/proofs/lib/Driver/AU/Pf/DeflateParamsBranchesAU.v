(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A13_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst CellBridge Step InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import H_flagP ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateParamsStepsAU.
Definition leave : Z := addr! (AddrAUS.f_dsl_step+0x1110).
Definition load_output : Z := addr! (AddrAUS.f_dsl_step+0xf14).
Definition test_output : Z := addr! (AddrAUS.f_dsl_step+0xf20).
Definition load_handle : Z := addr! (AddrAUS.f_dsl_step+0xf24).
Definition hset_return : Z := addr! (AddrAUS.f_dsl_step+0xf40).
Definition output_page : Z := addr! (AddrAUS.f_dsl_step + 0xf14 + 0x59b000).
Lemma output_address : output_page - 920 = AddrAUS.d_sc_out. Proof. reflexivity. Qed.

Section Branches.
Context {rc : runConstT}.
Variables (FR : bvmap 5 word) (fc : bv 32) (S1 SFB : Z).
  Lemma close_cells : forall (Q : machine_state -> Prop) (RNG : footprint) (b52 b54 : bv 8) (m : mem)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= SFB -> SFB + 64 <= 2^64 -> mem_inv psegsAUS m ->
    rw_cells psegsAUS m (SFB + 52) [C1 b52] -> rw_cells psegsAUS m (SFB + 54) [C1 b54] ->
    rng RNG (SFB + 52) 1 -> rng RNG (SFB + 54) 1 ->
    (forall m', munch [(SFB + 52, SFB + 53); (SFB + 54, SFB + 55)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       rw_cells psegsAUS m' (SFB + 52) [C1 (Z_to_bv 8 (-8))] -> rw_cells psegsAUS m' (SFB + 54) [C1 (Z_to_bv 8 (-8))] ->
       forall y10 : word,
       evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
                              y10 x11 x12 x13 x14 x15 x16 x17 x18 (wz SFB)
                              x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SAU_DEPI) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
                              x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz SFB)
                              x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz leave) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros S0 S1' MI C52 C54 R52 R54 K. unfold leave, SAU_DEPI in *.
    pose proof (munch_refl [(SFB + 52, SFB + 53); (SFB + 54, SFB + 55)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
     
    zstep.
     
    first [ replace (wz (-8)) with (wz 18446744073709551608) by (apply bv_eq; reflexivity) | idtac ].
     
    do 3 zstep.
    assert (E8a : Z_to_bv 8 18446744073709551608 = Z_to_bv 8 (-8)) by (apply bv_eq; reflexivity).
    assert (E8b : Z_to_bv 8 248 = Z_to_bv 8 (-8)) by (apply bv_eq; reflexivity).
    repeat match goal with H : rw_cells psegsAUS _ _ [C1 _] |- _ => first [rewrite E8a in H | rewrite E8b in H] end.
    continue_with_memory K m;eassumption.
  Qed.

Lemma handle_branch Q R pv (m:mem) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  let file:=mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 (wz pv) x23 x24 x25 x26 x27 x28 x29 x30 x31 in
  let at_pc pc:=evtF psegsAUS R Q (MS file FR (wz pc) fc None m (seg_rom psegsAUS)) in
  0<=pv<2^64 -> (pv=0 -> at_pc leave) -> (pv<>0 -> at_pc load_output) -> at_pc params_test_handle.
Proof.
  cbv zeta. intros bound absent present. unfold params_test_handle,leave,load_output in *.
  zstep. destruct (Z.eq_dec pv 0) as [->|nonzero].
  - brF_t B0;exact (absent eq_refl).
  - brF_f B0;exact (present nonzero).
Qed.

Lemma output_branch Q R so (m:mem) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  let file:=mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz so) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 in
  let at_pc pc:=evtF psegsAUS R Q (MS file FR (wz pc) fc None m (seg_rom psegsAUS)) in
  0<=so<2^64 -> (so=0 -> at_pc leave) -> (so<>0 -> at_pc load_handle) -> at_pc test_output.
Proof.
  cbv zeta. intros bound absent present. unfold test_output,leave,load_handle in *.
  zstep. destruct (Z.eq_dec so 0) as [->|nonzero].
  - brF_t B0;exact (absent eq_refl).
  - brF_f B0;exact (present nonzero).
Qed.

Lemma output_load Q R so (m:mem) (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  let file v:=mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) v x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 in
  let mx:=write_to_mem m (wa (S1+80)) (le8 (wz output_page)) in
  0 <= S1 < 2^47 -> S1 mod 8=0 -> mem_inv psegsAUS m ->
  wr_at psegsAUS m (S1+80) 8 -> rng R (S1+80) 8 ->
  mem_inv psegsAUS mx -> rw_cells psegsAUS mx AddrAUS.d_sc_out [C8 (wz so)] -> rng R AddrAUS.d_sc_out 8 ->
  evtF psegsAUS R Q (MS (file (wz so)) FR (wz test_output) fc None mx (seg_rom psegsAUS)) ->
  evtF psegsAUS R Q (MS (file x10) FR (wz load_output) fc None m (seg_rom psegsAUS)).
Proof.
  cbv zeta. intros low aligned mi wr8 rg8 mi2 cell rg done. unfold output_page,test_output,load_output in *.
  pose proof (wr_at_store_ok psegsAUS m (S1+80) 8 0 8 wr8 ltac:(lia) ltac:(lia)) as can.
  rewrite Z.add_0_r in can. change AddrAUS.d_sc_out with 6454848 in cell, rg. unfold wa in cell, mi2. do 3 zstep. exact done.
Qed.
End Branches.
