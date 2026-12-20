(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-ubsan) *)
(* reloc_lits: moved to the unpatched link (0004-ubsan) *)
(* reloc_lits: moved to the unpatched link (gu-mu) *)
(* kreplay (earlier pass, note): replayed numerals moved to the unpatched link *)
(* reloc_lits (earlier pass, note): moved to the unpatched link (gzio-ubsan5) *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image Arr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import InitMem Z_kit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dview Z_drep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState DeflateLz RefDeflateInitLib.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import Usegs.
(* u2_fix_libimage: t3k-ue-1's Lib.Image.usegs is GzU.Usegs.usegs here (k1r's Lib.Image has no usegs) *)
Ltac2 kr_t_Zg_cfgtab () := "K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00C5ARocqVerifyHarness?AgentSubmission1U6Z_drep;relro_cleanK47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums1Z02K47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC45stdpp9bitvector;definitions7Z_to_bvC5ARocqVerifyHarness?AgentSubmission3Lib5Cells;cells_bytesK5ARocqVerifyHarness?AgentSubmission3Lib5Cells4cell05C45stdpp9bitvector;definitions;bv_unsignedC47Corelib4Init9Datatypes6lengthC56Stdlib6ZArith6BinInt1Z6of_natC56Stdlib6ZArith6BinInt1Z3addK46Stdlib9micromega6VarMap1t01C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7compareK46Stdlib9micromega7EnvRing5PExpr07C56Stdlib6ZArith6BinInt1Z2leI47Corelib4Init5Logic3and00K47Corelib4Init5Logic3and01C5ARocqVerifyHarness?AgentSubmission3Lib5Cells8cells_wfC45stdpp9bitvector;definitionsDZ_to_bv_obligation_1I47Corelib4Init5Logic2eq00C5ARocqVerifyHarness?AgentSubmission3Lib5Cells:cells_sizeC47Corelib4Init5Logic8eq_ind_rK47Corelib4Init9Datatypes4list02K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula06K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula08I47Corelib4Init5Logic2or00C5ARocqVerifyHarness?AgentSubmission1ZARefDeflateInitLib9cfg_chainK5ARocqVerifyHarness?AgentSubmission3Lib5Cells4cell03c5ARocqVerifyHarness?AgentSubmission1U9Zg_cfgtab9cfg_faddrK5ARocqVerifyHarness?AgentSubmission3Lib5Cells4cell01C5ARocqVerifyHarness?AgentSubmission1ZARefDeflateInitLib8cfg_lazyC5ARocqVerifyHarness?AgentSubmission1ZARefDeflateInitLib8cfg_niceC56Stdlib6ZArith6BinInt1Z3mulC5ARocqVerifyHarness?AgentSubmission1ZARefDeflateInitLib8cfg_goodC5ARocqVerifyHarness?AgentSubmission3Lib4Step8rw_cellsK47Corelib4Init9Datatypes3nat02K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega7EnvRing5PExpr03C5ARocqVerifyHarness?AgentSubmission1P7InitMem:rw_bytes_bC5ARocqVerifyHarness?AgentSubmission1P7InitMem?rw_cells_image0K45stdpp9bitvector;definitions2bv01C5ARocqVerifyHarness?AgentSubmission1P7InitMem?rw_cells_recastK47Corelib7Numbers7BinNums1Z01I47Corelib7Numbers7BinNums1Z00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega=RingMicromega3Op201I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01I5ARocqVerifyHarness?AgentSubmission3Lib5Cells4cell00C5ARocqVerifyHarness?AgentSubmission3GzU5Usegs5usegsK46Stdlib9micromega=RingMicromega3Op205I47Corelib4Init5Logic4True00K47Corelib4Init5Logic4True01K47Corelib7Numbers7BinNums8positive03I46Stdlib9micromega:ZMicromega;ZArithProof00K47Corelib4Init9Datatypes3nat01I47Corelib4Init9Datatypes:comparison00I47Corelib4Init9Datatypes3nat00c5ARocqVerifyHarness?AgentSubmission1U9Zg_cfgtab<Z_CFG_TABLEG".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wq := (Z_to_bv 64).

Definition Z_CFG_TABLEG : Z := (symaddr Symbols.Ubsan.s_configuration_table).

Definition cfg_faddr (lv : Z) : Z := if lv =? 0 then (symaddr Symbols.Ubsan.s_deflate_stored) else if lv <=? 3 then (symaddr Symbols.Ubsan.s_deflate_fast) else (symaddr Symbols.Ubsan.s_deflate_slow).

Ltac cfg_row :=
  lazymatch goal with |- rw_cells _ ?m ?a ?cs0 =>
    let cs := fresh "cs" in pose (cs := cs0); change (rw_cells usegs m a cs);
    apply (InitMem.rw_cells_recast usegs m a [CB 16 (cells_bytes cs)] cs);
    [ apply (InitMem.rw_cells_image0 usegs m a (cells_bytes cs));
      [ intros x Hx; match goal with RC : _ |- _ => apply RC end; change (Z.of_nat (length (cells_bytes cs))) with 16 in Hx; lia
      | vm_compute; reflexivity | lia | change (Z.of_nat (length (cells_bytes cs))) with 16; lia ]
    | cbn; repeat split; exact I | vm_compute; reflexivity | reflexivity ]
  end.

Lemma configG_relro : forall m lv, relro_clean m -> 0 <= lv <= 9 ->
  rw_cells usegs m (Z_CFG_TABLEG + 16 * lv)
    [C2 (wq (cfg_good lv)); C2 (wq (cfg_lazy lv)); C2 (wq (cfg_nice lv)); C2 (wq (cfg_chain lv)); C8 (wq (cfg_faddr lv))].
Proof.
  intros m lv RC H.
  unfold relro_clean, RELRO_LO, RELRO_HI in RC. unfold Z_CFG_TABLEG.
  assert (C : lv = 0 \/ lv = 1 \/ lv = 2 \/ lv = 3 \/ lv = 4 \/ lv = 5 \/ lv = 6 \/ lv = 7 \/ lv = 8 \/ lv = 9) by lia.
  destruct C as [->|[->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]]; cfg_row.
Qed.
