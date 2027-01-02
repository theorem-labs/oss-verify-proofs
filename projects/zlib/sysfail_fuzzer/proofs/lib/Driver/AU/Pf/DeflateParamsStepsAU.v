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

Definition params_entry : Z := addr! (AddrAUS.f_dsl_step + 0xec0).
Definition params_want_return : Z := addr! (AddrAUS.f_dsl_step + 0xed8).
Definition params_level_return : Z := addr! (AddrAUS.f_dsl_step + 0xee4).
Definition params_strategy_return : Z := addr! (AddrAUS.f_dsl_step + 0xef4).
Definition params_test_handle : Z := addr! (AddrAUS.f_dsl_step + 0xf10).
Lemma entry_address : params_entry = SAU_ARM_ENTRY 4. Proof. reflexivity. Qed.

Ltac continue_with_memory K m :=
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mf _) =>
    lazymatch goal with M : munch _ m mf |- _ =>
      lazymatch goal with W : wmono psegsAUS m mf |- _ =>
        lazymatch goal with I : mem_inv psegsAUS mf |- _ =>
          eapply (K mf); [exact M| exact W| exact I| idtac ..] end end end end.

Section Steps.
  Context {rc : runConstT}.
  Variables (FR : bvmap 5 word) (fc : bv 32).
  Variables (S1 FB SFB : Z).    

  Lemma want_entry : forall (Q : machine_state -> Prop) (RNG : footprint) (w0 : word) (m : mem)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 120 <= 2^64 -> S1 mod 8 = 0 -> mem_inv psegsAUS m -> rw_cells psegsAUS m (S1 + 112) [C8 w0] ->
    rng RNG (S1 + 112) 8 ->
    (forall m', munch [(S1 + 112, S1 + 120)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       rw_cells psegsAUS m' (S1 + 112) [C8 (wz 0)] ->
       evtF psegsAUS RNG Q (MS (mkR (wz params_want_return) x2 x3 x4 x5 x6 x7 x8 (wz S1)
                              x27 (wz (S1 + 112)) x12 x13 x14 x15 x16 x17 (wz FB) x19 x20 x21 x22 (wz (FB+416)) (wz (FB+432)) x25 x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAUS.f_want_def) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1)
                              x10 x11 x12 x13 x14 x15 x16 x17 (wz FB) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz params_entry) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros S0 SB S8 MI C RS K. unfold params_entry, params_want_return in *.
    pose proof (munch_refl [(S1 + 112, S1 + 120)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    do 6 zstep.
    continue_with_memory K m; eassumption.
  Qed.

  Lemma level_entry (Q:machine_state->Prop) (RNG:footprint)  (m:mem) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
    evtF psegsAUS RNG Q (MS (mkR (wz params_level_return) x2 x3 x4 x5 x6 x7 x8 x9
           x27 x11 x12 x13 x14 x15 x16 x17 x18 x19
           x20 x21 x10 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_dsl_u8) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
           x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
           x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz params_want_return) fc None m (seg_rom psegsAUS)).
  Proof. intro K;unfold params_want_return,params_level_return in *;do 3 zstep;exact K. Qed.


  Lemma strategy_entry (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17
       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) :
    0 <= S1 < 2^47 -> S1 mod 8 = 0 -> mem_inv psegsAUS m ->
    wr_at psegsAUS m (S1 + 88) 8 -> rng RNG (S1 + 88) 8 ->
    evtF psegsAUS RNG Q (MS (mkR (wz params_strategy_return) x2 x3 x4 x5 x6 x7 x8 (wz S1)
        x27 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x10 x26 x27 x28 x29 x30 x31)
        FR (wz AddrAUS.f_dsl_u8) fc None (write_to_mem m (wa (S1+88)) (le8 x27)) (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1)
        x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        FR (wz params_level_return) fc None m (seg_rom psegsAUS)).
  Proof.
    intros low align inv cell range K. unfold params_strategy_return, params_level_return in *.
    pose proof (wr_at_store_ok psegsAUS m (S1+88) 8 0 8 cell ltac:(lia) ltac:(lia)) as write.
    rewrite Z.add_0_r in write. do 4 zstep. exact K.
  Qed.
  Lemma open_cells : forall (Q : machine_state -> Prop) (RNG : footprint) (b52 b54 : bv 8) (w1 w2 : word) (m : mem)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= FB -> FB + 512 <= 2^64 -> 0 <= SFB -> SFB + 64 <= 2^64 -> (SFB + 64 <= FB \/ FB + 512 <= SFB) ->
    mem_inv psegsAUS m ->
    rw_cells psegsAUS m (SFB + 52) [C1 b52] -> rw_cells psegsAUS m (FB + 416) [C4 w1] ->
    rw_cells psegsAUS m (SFB + 54) [C1 b54] -> rw_cells psegsAUS m (FB + 432) [C4 w2] ->
    rng RNG (SFB + 52) 1 -> rng RNG (FB + 416) 4 -> rng RNG (SFB + 54) 1 -> rng RNG (FB + 432) 4 ->
    (forall m', munch [(SFB + 52, SFB + 53); (FB + 416, FB + 420); (SFB + 54, SFB + 55); (FB + 432, FB + 436)] m m' ->
       wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       rw_cells psegsAUS m' (SFB + 52) [C1 (Z_to_bv 8 4)] -> rw_cells psegsAUS m' (FB + 416) [C4 (wz 0)] ->
       rw_cells psegsAUS m' (SFB + 54) [C1 (Z_to_bv 8 4)] -> rw_cells psegsAUS m' (FB + 432) [C4 (wz 0)] ->
       evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
                              (wz 4) x11 x12 x13 x14 x15 x16 x17 x18 (wz SFB)
                              x20 (wz 2) x22 (wz (FB + 416)) (wz (FB + 432)) x25 x26 x10 x28 x29 x30 x31)
                            FR (wz params_test_handle) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
                              x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz SFB)
                              x20 x21 x22 (wz (FB + 416)) (wz (FB + 432)) x25 x26 x27 x28 x29 x30 x31)
                         FR (wz params_strategy_return) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros F0 F1 S0 S1' AP MI C52 L1 C54 L2 R52 RL1 R54 RL2 K. unfold params_strategy_return, params_test_handle in *.
    pose proof (munch_refl [(SFB + 52, SFB + 53); (FB + 416, FB + 420); (SFB + 54, SFB + 55); (FB + 432, FB + 436)] m) as MU.
    pose proof (wmono_refl psegsAUS m) as WM.
    do 7 zstep.
    repeat rewrite Z.add_0_r.
    continue_with_memory K m;eassumption.
  Qed.
End Steps.
