(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Canon Stdio ZApi ZHarness ZInst ZApiF ZHarnessF ZHarnessFok ZApiOkF.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout RT_iface D_iface D_defs D_kit D_libiface D_clx L_libA I_lift I_lkit X_atexit
  Zlib_iface Z_cboundA Zh_kit Zf_needs Zf_iface.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Zf_h_fuzz () := "I47Corelib7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03I47Corelib4Init9Datatypes4list00C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums8positive01I47Corelib4Init9Datatypes6option00I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z3powK47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib6ImageA5bsegsC56Stdlib6ZArith6BinInt1Z3addK47Corelib7Numbers7BinNums1Z03K47Corelib4Init9Datatypes4list02I99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib5Cells4cell00K99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib5Cells4cell05K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib5Cells4cell01K47Corelib4Init9Datatypes4list01C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B8Zf_iface:ZHF_DATA_AC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B8Zf_iface=ZHF_DATALEN_AC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib3Mem7mem_invC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B9Zf_h_fuzz:size_testFC56Stdlib6ZArith6BinInt1Z6moduloI47Corelib4Init5Logic2or00C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib4Exec3evtI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00I47Corelib4Init5Logic2ex00I47Corelib4Init5Logic2eq00C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib6MState2MSC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib5Frame3mkRC45stdpp9bitvector;definitions7Z_to_bvK47Corelib4Init9Datatypes6option02C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only6Common8PropExec7seg_romC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib5Frame5munchI47Corelib4Init9Datatypes4prod00K47Corelib4Init9Datatypes4prod01C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib5Frame5wmonoC56Stdlib6ZArith6BinInt1Z6shiftlC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib6MState6ret_pcC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib5Frame:munch_reflC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib5Frame:wmono_reflC47Corelib4Init5Logic6eq_symC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib6MState;ret_pc_evenC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegI46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula05I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega7EnvRing5PExpr07C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC47Corelib4Init5Logic6eq_indC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib6MState<unsigned_litK46Stdlib9micromega6VarMap1t02K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega7EnvRing5PExpr04K46Stdlib9micromega7EnvRing5PExpr03C45stdpp9bitvector;definitions;bv_unsignedC47Corelib4Init5Logic8eq_ind_rC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only6Common8PropExec6v_slliK45stdpp9bitvector;definitions2bv01C45stdpp9bitvector;definitionsDZ_to_bv_obligation_1C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib7ZBridgeBinr64_unsigned_litC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib7ZBridge6zr_litC4ELinuxProcessSemantics5Riscv3Sem5alu64K4ELinuxProcessSemantics5Riscv5Instr5aluop03C4ELinuxProcessSemantics5Riscv7Prelude4zextC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only6Common8PropExec8alu_slliC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib8StepFast;sf_evt_stepK4ELinuxProcessSemantics5Riscv5Instr5instr09K4ELinuxProcessSemantics5Riscv7Prelude4tree02K4ELinuxProcessSemantics5Riscv7Prelude4tree01K47Corelib4Init9Datatypes6option01C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics:fetch_wordK47Corelib4Init9Datatypes4bool02C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8is_ecallI4ELinuxProcessSemantics5Riscv5Instr5instr00C4ELinuxProcessSemantics5Riscv7DecodeC:decode_anyC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib8StepFast8sf_congTK4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result01C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only6Common8PropExec5v_luiC45stdpp9bitvector;definitions9bv_signedC4ELinuxProcessSemantics5Riscv7Prelude4sextC45stdpp9bitvector;definitions9bv_concatC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only6Common8PropExec5b_luiK4ELinuxProcessSemantics5Riscv5Instr5instr01C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only6Common8PropExec6v_addiC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib4StepDunsigned_Z_to_bv_addK4ELinuxProcessSemantics5Riscv5Instr5aluop01C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only6Common8PropExec8alu_addiK4ELinuxProcessSemantics5Riscv5Instr5instr08C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only6Common8PropExec7v_addiwC4ELinuxProcessSemantics5Riscv3Sem5alu32C4ELinuxProcessSemantics5Riscv3Sem5low32C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only6Common8PropExec7w_addiwK4ELinuxProcessSemantics5Riscv5Instr5instr0;C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only6Common8PropExec5v_addC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib4StepFunsigned_Z_to_bv_add_rC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only6Common8PropExec7alu_addK4ELinuxProcessSemantics5Riscv5Instr5instr0:K4ELinuxProcessSemantics5Riscv5Instr5instr07K4ELinuxProcessSemantics5Riscv5Instr5msize04C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics<write_to_memC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib3Mem2waC56Stdlib6ZArith6BinInt1Z6of_natC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib3Mem3le8C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib8StepFast@sf_install_storeC45stdpp9bitvector;definitions6bv_addC4ELinuxProcessSemantics?LinuxProcessSem6BvBase=Z_to_le_bytesI4ELinuxProcessSemantics5Riscv3Sem4core00K4ELinuxProcessSemantics5Riscv3Sem4core01C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib8StepFast@sf_store8_directI47Corelib4Init9Datatypes3nat00C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib8StepFast=sf_addr_ztobvC47Corelib4Init5Logic8eq_transC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only6Common8PropExec9b_addsextC47Corelib4Init5Logic7f_equalC56Stdlib6ZArith6BinInt1Z9add_assocC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib8StepFast6sf_ad1C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib8StepFast7sf_reflC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib4Step7zhandleC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib4Step5zsizeC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib5Cells:cells_sizeC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib4Step>rw_cells_boundC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib3Tac5dfactC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib4StepDmem_inv_store_cbytesK47Corelib4Init5Logic4True01C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib4StepArw_cells_store_okC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib5Cells5csizeC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib5Cells6cbytesC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib4Step>rw_cells_writeC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib5Cells8cell_updC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib4Step4ztgtC47Corelib4Init9Datatypes6lengthC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib3TacAstore_lb_of_boundC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib3TacAstore_ub_of_boundC46Stdlib9micromega;ZifyClasses7rew_iffC46Stdlib9micromega;ZifyClasses5mkrelC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses6mkapp2C46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega8ZifyInst7Inj_Z_ZC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses9and_morphC46Stdlib9micromega;ZifyClasses6eq_iffC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z7div_modC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z=mod_pos_boundI47Corelib4Init9Datatypes:comparison00K47Corelib4Init9Datatypes:comparison02C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib9LiaTuning9zify_doneK46Stdlib9micromega5Tauto8GFormula06K46Stdlib9micromega5Tauto8GFormula03C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib3Tac4zsepC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib3Tac@rw_cells_frame_sC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib3Tac:zsep_storeI47Corelib4Init5Logic5False00C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib5Frame6insideC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib3Tac4zinsC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib9StoreFast=munch_write_nC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib3Tac:zins_storeC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib5Frame;wmono_writeK4ELinuxProcessSemantics5Riscv5Instr5instr05K4ELinuxProcessSemantics5Riscv5Instr;branch_cond05C4ELinuxProcessSemantics5Riscv7Prelude6bv_ltuC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib8StepFast8sf_cong1C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib8StepFast<sf_branch_pcC56Stdlib6ZArith6BinInt1Z3ltbC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib6MStateAunsigned_lit_wrapC56Stdlib6ZArith6BinInt1Z6ltb_ltC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib4Exec8evt_doneK47Corelib4Init5Logic2or01K47Corelib4Init5Logic3and01K47Corelib4Init5Logic2ex01C56Stdlib6ZArith6BinInt1Z6ltb_geC46Stdlib6ZArith:ZArith_dec;Z_lt_le_decI47Corelib4Init6Specif7sumbool00K46Stdlib9micromega6VarMap1t03K47Corelib4Init5Logic2or02C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only6Common8PropExec7v_auipcC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only6Common8PropExec7b_auipcK4ELinuxProcessSemantics5Riscv5Instr5instr02C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib8StepFast6sf_ad4C4ELinuxProcessSemantics5Riscv3Sem2w0K4ELinuxProcessSemantics5Riscv5Instr5instr03C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib8StepFast:sf_transMRC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib8StepFast7sf_btgtC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B9Zf_h_fuzz9fzf_frameC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B8RT_iface8entry_stC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B8RT_iface8e_callocC56Stdlib6ZArith6BinInt1Z7add_0_r".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

(* ---------- pure and static helpers ---------- *)

(* the size test at 0x85600: bltu (n - 1048577), -1048573 *)
Lemma size_testF : forall n, 0 <= n < 67108864 ->
  ((n + -1048577) mod 18446744073709551616 < 18446744073708503043 <-> (n < 4 \/ 1048576 < n)).
Proof.
  intros n Hn. destruct (Z_lt_le_dec n 1048577) as [H|H].
  - replace (n + -1048577) with ((n + 18446744073708503039) + (-1) * 18446744073709551616) by lia.
    rewrite Z_mod_plus_full, Z.mod_small by lia. lia.
  - rewrite Z.mod_small by lia. lia.
Qed.

Definition seg_rw_byteF (SEGS : list Segment) (z : Z) : bool :=
  match find_segment SEGS z 1 with
  | Some s => (seg_writable s && seg_readable s &&
               match segment_byte_at (seg_bytes s) (Z.to_N (z - Z.of_N (seg_base s))) with Some _ => true | None => false end)%bool
  | None => false
  end.
Fixpoint seg_rw_goF (SEGS : list Segment) (a : Z) (fuel : nat) : bool :=
  match fuel with O => true | S f => (seg_rw_byteF SEGS a && seg_rw_goF SEGS (a + 1) f)%bool end.
Definition seg_rw_okF (SEGS : list Segment) (a n : Z) : bool :=
  (Z.leb 0 a && Z.leb 0 n && Z.leb (a + n) (2 ^ 64) && seg_rw_goF SEGS a (Z.to_nat n))%bool.

Lemma seg_rw_goF_sound : forall SEGS f a, seg_rw_goF SEGS a f = true -> forall i, 0 <= i < Z.of_nat f -> seg_rw_byteF SEGS (a + i) = true.
Proof.
  induction f as [|f IH]; intros a H i Hi; [lia|]. cbn [seg_rw_goF] in H. apply andb_prop in H as [H1 H2].
  destruct (Z.eq_dec i 0) as [->|Hne]; [rewrite Z.add_0_r; exact H1|].
  replace (a + i) with ((a + 1) + (i - 1)) by lia. apply (IH _ H2). lia.
Qed.

Lemma seg_rw_byteF_sound : forall (m : mem) z, 0 <= z < 2 ^ 64 -> seg_rw_byteF bsegs z = true ->
  wview bsegs m (wa z) <> None /\ exists b, mrd bsegs m (wa z) = Some b.
Proof.
  intros m z Hz H. unfold seg_rw_byteF in H.
  destruct (find_segment bsegs z 1) as [s|] eqn:F; [|discriminate].
  apply andb_prop in H as [H Hb]. apply andb_prop in H as [Hw Hr].
  destruct (segment_byte_at (seg_bytes s) (Z.to_N (z - Z.of_N (seg_base s)))) as [bb|] eqn:Hby; [|discriminate].
  assert (Hu : bv_unsigned (wa z) = z) by (apply wa_unsigned; exact Hz).
  assert (WV : wview bsegs m (wa z) <> None).
  { unfold wview. destruct (m (wa z)) as [b0|]; [discriminate|].
    match goal with |- context [find_segment bsegs ?x 1] => assert (Ex : x = z) by exact Hu; rewrite Ex end.
    rewrite F, Hw, Hby. discriminate. }
  split; [exact WV| exact (wview_mrd_A m _ WV)].
Qed.

Lemma seg_rw_okF_sound : forall a n, seg_rw_okF bsegs a n = true -> forall m : mem, wr_at bsegs m a n /\ stk bsegs m a (a + n).
Proof.
  intros a n H m. unfold seg_rw_okF in H.
  apply andb_prop in H as [H Hall]. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply Z.leb_le in H1. apply Z.leb_le in H2. apply Z.leb_le in H3.
  assert (G : forall i, 0 <= i < n -> wview bsegs m (wa (a + i)) <> None /\ exists b, mrd bsegs m (wa (a + i)) = Some b).
  { intros i Hi. apply seg_rw_byteF_sound; [lia|]. apply (seg_rw_goF_sound _ _ _ Hall). lia. }
  split.
  - split; [lia|]. split; [lia|]. intros i Hi. exact (proj1 (G i Hi)).
  - split; [lia|]. split; [lia|]. intros x Hx. replace x with (a + (x - a)) by lia. apply G. lia.
Qed.

Lemma seg_rw_dataF : seg_rw_okF bsegs ZHF_DATA_A 8 = true. Proof. vm_compute. reflexivity. Qed.
Lemma seg_rw_datalenF : seg_rw_okF bsegs ZHF_DATALEN_A 8 = true. Proof. vm_compute. reflexivity. Qed.
Lemma zhf_cell_rw : forall a (m : mem), seg_rw_okF bsegs a 8 = true -> exists v, rw_cells bsegs m a [C8 v].
Proof.
  intros a m H. destruct (seg_rw_okF_sound a 8 H m) as [W S].
  destruct (stk_bytes bsegs m a (a + 8) S ltac:(lia)) as (bs & Hl & Hb).
  replace (a + 8 - a) with 8 in Hl by lia. change (Z.to_nat 8) with 8%nat in Hl.
  destruct (le8_of_bytes bs Hl) as (z & _ & Hz).
  exists (wz z). split; [| exact W].
  split; [cbn; tauto|]. cbn [cells_bytes cbytes]. rewrite app_nil_r. rewrite Hz. exact Hb.
Qed.

Lemma outside_app_lF : forall W1 W2 x, outside (W1 ++ W2) x -> outside W1 x.
Proof. induction W1 as [|[lo hi] W1 IH]; intros W2 x H; [exact I|]. cbn [app outside] in *. split; [exact (proj1 H)| exact (IH _ _ (proj2 H))]. Qed.
Lemma outside_app_rF : forall W1 W2 x, outside (W1 ++ W2) x -> outside W2 x.
Proof. induction W1 as [|[lo hi] W1 IH]; intros W2 x H; [exact H|]. cbn [app outside] in H. exact (IH _ _ (proj2 H)). Qed.

Lemma to_bytes_unsignedF : forall bs : list byte, to_bytes (map bv_unsigned bs) = bs.
Proof.
  intros bs. unfold to_bytes. rewrite map_map. rewrite <- (map_id bs) at 2. apply map_ext. intros b. apply bv_eq.
  rewrite Z_to_bv_unsigned. apply bv_wrap_small. apply bv_unsigned_in_range.
Qed.
Lemma to_bytes_zerosF : forall k, to_bytes (zrepeat 0 k) = repeat z8 (Z.to_nat k).
Proof. intros k. unfold to_bytes, zrepeat. apply map_repeat. Qed.
Lemma unsigned_bytesF : forall bs : list byte, Forall (fun c => 0 <= c < 256) (map bv_unsigned bs).
Proof.
  intros bs. apply Forall_forall. intros x Hx. apply in_map_iff in Hx. destruct Hx as (b & <- & _).
  pose proof (bv_unsigned_in_range 8 b) as R. change (bv_modulus 8) with 256 in R. exact R.
Qed.
Lemma norm8_idF : forall l, Forall (fun c => 0 <= c < 256) l -> norm8 l = l.
Proof.
  intros l H. unfold norm8. rewrite <- (map_id l) at 2. apply map_ext_in. intros x Hx.
  rewrite Forall_forall in H. apply Z.mod_small. exact (H x Hx).
Qed.

Lemma live_remove_consF : forall p e l, live_remove p (e :: l) = if fst e =? p then live_remove p l else e :: live_remove p l.
Proof. intros p e l. unfold live_remove. cbn. destruct (fst e =? p); cbn; reflexivity. Qed.
Lemma live_remove_idF : forall p l, (forall q k, In (q, k) l -> q <> p) -> live_remove p l = l.
Proof.
  induction l as [|[q k] l IH]; intros H; [reflexivity|]. rewrite live_remove_consF. cbn [fst].
  destruct (Z.eqb_spec q p) as [E|E]; [exfalso; exact (H q k (or_introl eq_refl) E)|]. f_equal. apply IH. intros q' k' Hin. apply (H q' k'). right. exact Hin.
Qed.
Lemma live_remove_midF : forall p n l1 l2, (forall q k, In (q, k) (l1 ++ l2) -> q <> p) -> live_remove p (l1 ++ (p, n) :: l2) = l1 ++ l2.
Proof.
  induction l1 as [|[q k] l1 IH]; intros l2 H.
  - cbn [app] in *. rewrite live_remove_consF. cbn [fst]. rewrite Z.eqb_refl. apply live_remove_idF. exact H.
  - cbn [app] in *. rewrite live_remove_consF. cbn [fst]. destruct (Z.eqb_spec q p) as [E|E]; [exfalso; exact (H q k (or_introl eq_refl) E)|].
    f_equal. apply IH. intros q' k' Hin. apply (H q' k'). right. exact Hin.
Qed.

(* the credit budget: the two callocs, test_flush and test_sync fit in FUZZ_COST *)
Lemma costs_roomF : forall cl n, 0 <= cl <= 4194404 -> 0 <= n <= 1048576 ->
  0 <= mcost cl /\ 0 <= mcost n /\ mcost cl + mcost n + ZHF_TF_COST + ZHF_TS_COST <= FUZZ_COST /\ 0 <= ZHF_TF_COST /\ 0 <= ZHF_TS_COST.
Proof.
  intros cl n Hc Hn.
  let v := eval vm_compute in ZHF_TF_COST in change ZHF_TF_COST with v.
  let v := eval vm_compute in ZHF_TS_COST in change ZHF_TS_COST with v.
  let v := eval vm_compute in FUZZ_COST in change FUZZ_COST with v.
  unfold mcost. destruct (cl <=? 64512); destruct (n <=? 64512); lia.
Qed.

(* LIB_A reads only the five library tables, all inside LIB_FP and none of them the two statics *)
Lemma LIB_A_statF : forall m m', LIB_A m ->
  agree_on (fun x => in_ranges LIB_FP x /\ ~ (ZHF_DATA_A <= x < ZHF_DATA_A + 8) /\ ~ (ZHF_DATALEN_A <= x < ZHF_DATALEN_A + 8)) m m' -> LIB_A m'.
Proof.
  intros m m' H AG. unfold LIB_A, ZHF_DATA_A, ZHF_DATALEN_A in *. rewrite Forall_forall in *. intros p Hp. specialize (H p Hp).
  apply (ro_cells_agree bsegs m m' _ _ H). intros x Hx. apply AG.
  unfold LIB_RO_CELLS in Hp. cbn [In] in Hp. unfold LIB_FP.
  destruct Hp as [Hp|[Hp|[Hp|[Hp|[Hp|[]]]]]]; subst p; cbn [fst snd] in Hx.
  - change (Z.of_nat (cells_size LIBC_configuration_table)) with 160 in Hx. split; [exists 0xbe260, 0xbe300; split; [left; reflexivity| lia]| lia].
  - change (Z.of_nat (cells_size LIBC_z_errmsg)) with 80 in Hx. split; [exists 0xbe320, 0xbe370; split; [right; left; reflexivity| lia]| lia].
  - change (Z.of_nat (cells_size LIBC_static_l_desc)) with 32 in Hx. split; [exists 0xbe3a0, 0xbe3c0; split; [do 2 right; left; reflexivity| lia]| lia].
  - change (Z.of_nat (cells_size LIBC_static_d_desc)) with 32 in Hx. split; [exists 0xbe3e0, 0xbe400; split; [do 3 right; left; reflexivity| lia]| lia].
  - change (Z.of_nat (cells_size LIBC_static_bl_desc)) with 32 in Hx. split; [exists 0xbe420, 0xbe440; split; [do 4 right; left; reflexivity| lia]| lia].
Qed.

(* ---------- the walks of LLVMFuzzerTestOneInput (0x855c0 .. 0x85680, flush's 1.4 both image) ---------- *)

(* the 48-byte frame: 8 unused bytes, comprLen, s2, s1, s0, ra *)
Definition fzf_frame (m : mem) (usp : Z) (j0 : list byte) (c8 c2 c1 c0 ra : word) : Prop :=
  rw_cells bsegs m (usp + -48) [CB 8 j0; C8 c8; C8 c2; C8 c1; C8 c0; C8 ra].

(* S0: 0x855c0 .. 0x855e0, the prologue up to the call of compressBound *)
Lemma fzf_w0 : forall (usp lo n : Z) (dw ra gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem),
  stk bsegs m lo usp -> lo <= usp - 48 -> 0x7fff7f800000 <= lo -> usp < 2^63 -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m1 : mem) (j0 j8 : list byte),
      ms = entry_st (wz 0x855e4) (wz (usp + -48)) gp tp t0 t1 t2 (wz n) dw (wz n) (wz n) a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_compressBound m1
      /\ munch [(usp - 48, usp)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo (usp + -48)
      /\ rw_cells bsegs m1 (usp + -48) [CB 8 j0; CB 8 j8; C8 s2; C8 s1; C8 s0; C8 ra])
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 dw (wz n) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       t3 t4 t5 t6 F fc e_fuzz m).
Proof.
  intros until m. intros ST LO LOS SPH MI.
  unfold entry_st, e_fuzz, e_compressBound in *.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 48, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  carve_frame 48%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 48 _ [] [8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zhide.
  do 5 lstep.
  xsteps_to 0xa7490%Z.
  apply evt_done. do 3 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST| exact FR].
Qed.

(* S1 + S2: 0x855e4 .. 0x85618, after compressBound (a0 = bd) to the skip (0x85668) or to calloc (1, comprLen) *)
Lemma fzf_w1 : forall (usp n bd : Z) (dw gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (j0 j8 : list byte) (c2 c1 c0 cra v1 v2 : word) F fc (m : mem),
  0 <= bd < 2^64 -> 0 <= n < 67108864 -> 0x7fff7f800000 <= usp - 48 -> usp < 2^63 ->
  rw_cells bsegs m (usp + -48) [CB 8 j0; CB 8 j8; C8 c2; C8 c1; C8 c0; C8 cra] ->
  rw_cells bsegs m ZHF_DATA_A [C8 v1] -> rw_cells bsegs m ZHF_DATALEN_A [C8 v2] -> mem_inv bsegs m ->
  evt bsegs (fun ms =>
      ((n < 4 \/ 1048576 < n) /\ exists (m' : mem) (b0 b1 b2 : word),
         ms = MS (mkR (wz 0x855e4) (wz (usp + -48)) gp tp t0 t1 t2 (wz n) dw b0 b1 b2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                 F (wz 0x85668) fc None m' (seg_rom bsegs)
         /\ munch [(usp - 48, usp); (0x5f9cc0, 0x5f9cc8); (0x5f9ce0, 0x5f9ce8)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
         /\ fzf_frame m' usp j0 (wz (bd ≪ 1 + 100)) c2 c1 c0 cra)
      \/ (4 <= n <= 1048576 /\ exists (m' : mem) (b2 : word),
         ms = entry_st (wz 0x8561c) (wz (usp + -48)) gp tp t0 t1 t2 (wz n) dw (wz 1) (wz (bd ≪ 1 + 100)) b2 a3 a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc RT_iface.e_calloc m'
         /\ munch [(usp - 48, usp); (0x5f9cc0, 0x5f9cc8); (0x5f9ce0, 0x5f9ce8)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
         /\ fzf_frame m' usp j0 (wz (bd ≪ 1 + 100)) c2 c1 c0 cra
         /\ rw_cells bsegs m' ZHF_DATA_A [C8 dw] /\ rw_cells bsegs m' ZHF_DATALEN_A [C8 (wz n)]))
    (MS (mkR (wz 0x855e4) (wz (usp + -48)) gp tp t0 t1 t2 (wz n) dw (wz bd) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (ret_pc (wz 0x855e4)) fc None m (seg_rom bsegs)).
Proof.
  ltac2:(KReplay.run1 (kr_t_Zf_h_fuzz ()) [] "p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p'2p'3g0000S10Q10Q10g000NS11g0011S12g001OS13Q13Q13Q13Q13Q13g0024S14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;g002YS1<Q11Q12Q16O1O1S1=O1S1>Q1>Q1;Q1;Q1;Q1;Q1;Q1;g0039Q12g003eS1?Q13Q14O1O1S1@O1S1AQ1;O2Q11Q12Q18O1S1BO1S1CQ1;g004JS1DQ1=O1pB1000S1Eg004lS1Fg005GS1Gg005cS1HfVO2g006AS1IfVg006]S1Jg007:S1KQ13Q14O1O1S1LQ1KQ19O1S1MO2S1NO2O2Q1FQ1GQ1HfXO2Q1IfXQ1KQ13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q19O1O1O1S1OO1O1O1O1O1O1O1O1O1O1S1PO1S1QO1O1O1O1O1O1S1RO1O2O2Q1GQ1KQ13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q1?Q1?Q1?Q1?Q1?Q1?Q1?Q1?Q13Q1?Q1?Q1?Q1?Q1?Q1?Q1?Q1?Q1?Q1?Q1?Q1?Q1?Q1?Q14O1O1S1SO1O1O1S1TO1O1O1O1O1O1S1UO1O1O1S1VO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1Wg007XS1XfZQ1KQ13Q13Q13Q13Q1?Q14O1O1S1YO1S1ZO1O1S1[O1S1\O2O2Q1If[Q1JQ1LQ1KQ1TO1S1]O2S1^O2g0085S1_g009\S1`f4g00;BS1af\g00;_S1bQ1[O1S1cO2g00<=S1dg00<]S1eg00>CS1fg00?iS1gQ1gQ1gQ1gQ1gQ1gQ1gQ1gg00@HS1hO1O1O1O1O1O1O1O1S1if>O2Q1dQ1eQ1fQ1if=O2Q1dQ1eg00@gS1jf<O1Q1dQ1eQ1jf;O1Q1dQ1eQ1jf:O1Q1dQ1eQ1jf9O1g00BMS1kQ1eO1O3S1lO3O3O3O3O3O4Q1_Q1`f5g00BmS1mQ1lO4Q1_Q1`f6g00DXS1nQ1lO4g00FFS1oQ1`f7O2g00Gkf_f6O2Q1FQ1Ig00IWS1pQ1af_Q1bQ1?Q1PO1O1S1qO2Q1KQ13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q1RO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1rO2Q1KQ1?Q1?Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q1?Q1?Q1?Q1?Q1?Q1?Q1?Q1?Q1?Q1?Q1?Q1?Q1?Q1?Q1?Q1?Q1?Q1?Q1?Q1?Q1?Q1?Q1?Q1?Q1?Q1?Q1?Q1?Q1?Q1VO1O1O1S1sO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1tO2g00J7S1uQ1If`Q1KQ15O1S1vO2Q1IQ1KQ1QO1S1wf`O2O2S1xpB1000Q1uQ1If_Q1vO2Q1IQ1wf_O2O2Q1IQ1pQ1af`Q1qO2Q1rO2Q1tO2S1ypB1000O2Q1FQ1yQ1uQ1IfaQ1vO2Q1IQ1wfaO2O2pB1000Q1xQ1IQ1pQ1afaQ1qO2Q1rO2Q1tO2pB1000g00JQS1zQ1`g00L3S1{Q1uQ1FQ1uQ1IfbQ1vO2Q1IQ1wfbO2O2g00M:S1|Q1EQ1EQ1|Q1;Q1;Q1|Q1;Q1;Q1|Q1;Q1;Q1Fg00MTS1}Q1{f4g00MnS1~g00OQS20g00Q4S21Q1:Q1KQ13Q13Q1?Q13Q13Q1?Q1?Q1?Q1?Q13Q1?Q13Q1?Q13Q1?Q17O1O1O1O1O1S22O1O1O1O1O1S23O1S24O1O1O1O1O1S25O2S26Q21Q1:Q1afgQ1cO2S27O2fcfbfaf`f_Q21Q1:ffO2fdf2f1f0f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJOOfAQ21Q1:Q1KQ13Q13Q13Q1?Q13Q1?Q1?Q13Q13Q1?Q22O1O1O1S28O1O1O1O1O1O1O1O1S29O2S2:f@g00QZS2;Q1;O1S2<f3g00R<S2=Q1`O1O7O3Q1Fg00SiS2>Q1dg00UNS2?Q10Q10O2S2@g00UnS2AQ10Q10Q1XfgQ1\O2fgO4Q1dQ2@Q2AQ10Q10Q1KQ13Q13Q13Q13Q13Q13Q1?Q1?Q13Q13Q1?Q1?Q1?Q13Q13Q1?Q1?Q1?Q1?Q1?Q1@O1S2BO1O1O1O1O1O1O1S2CO1O1O1O1O1O1S2DO1O1S2EO1O1O1O1O1S2FQ1KQ13Q13Q13Q1?Q2EO1O1O1O1O1S2GO4Q1dQ2@Q2AQ10Q10Q1KQ13Q13Q13Q13Q13Q1?Q2DO1O1S2HO1O1O1O1O1S2IQ1KQ13Q13Q13Q1?Q2HO1O1O1O1O1S2JO4Q1kQ2@O1O3O3S2KO3f?f3O3Q1Fg00VNS2LQ1`f?f3O3Q1FQ1oQ1`f3O2S2MQ1_Q1`f3Q27Q1dQ1eQ1fQ1ifIO2Q1dQ1eQ1jQ21Q1:Q1ag00X3S2NfeQ1KQ14O1O2Q1KQ13Q13Q1?Q1ZO1O1O1S2OO1S2PO2O2O1Q1dQ1eQ1jfGO1Q1dQ1eQ1jfFO1Q1dQ1eQ1jfEO1Q1dQ1eQ1jfDO1Q1kQ1eO1O3O3O3O3O3O3O4O2O2O2O2i202b2pB0120O2i212b1pB0121O2i222b0pB0122O2i232m'pB0123O2O2Q1FQ1FQ1GQ1vfbO2Q1GfbQ1wO2O2Q1|Q1EQ1EQ1|Q1;Q1;Q1FQ1}Q1{f2Q1~Q20Q21Q1:Q1KQ13Q13Q1?Q1?Q1?Q13Q13Q28O1O1S2QO1S2RO1S2SO1O1O1O1O2S2TQ21Q1:Q1afeQ1cO2S2UO2S2Vfaf`f_f^f]Q21Q1:fdO2S2WfbQ21Q1:Q1KQ14O1O2S2XQ21Q1:Q1aQ2NfcQ1KQ14O1O2Q2PO2O2S2Yf0fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHOOf?Q21Q1:Q1KQ13Q13Q13Q1?Q1?Q1?Q1?Q13Q1?Q1?Q13Q1?Q13Q1?Q1?Q13Q1@O1S2ZO1S2[O1S2\O1O1O1O1O1O1O1O1O1O1O1O1O1O1S2]O2S2^f>Q2<f1Q2=Q1`O1O7O3Q1FQ2>Q1dQ2@Q2AQ10Q10Q1XfeQ1\O2feO4Q2KO3S2_f=f1O3Q1FQ2LQ1`f=f1O3Q1FQ1oQ1`f1O2S2`Q1FQ1_Q1`f1Q2UQ1dQ1eQ1fQ1ifGO2Q1dQ1eQ1jQ2YO1Q1dQ1eQ1jfEO1Q1dQ1eQ1jfDO1Q1dQ1eQ1jfCO1Q1dQ1eQ1jfBO1Q1kQ1eO1O3O3O3O3O3O3O4Q1FQ1_Q1`f1Q2IQ1dQ1eQ1jfbO1Q1kQ1eO1O3O4Q1_Q1`f1Q2FQ1dQ1eQ1jQ2WO1Q1kQ1eO1O3O4O2O2O2O2O2O2pB0120O2pB0123O2O2O2i242mspB0124Q1~Q20Q26Q21Q1:Q1afbQ1cO2O2f^f]f\f[fZQ21Q1:faO2f_Q21Q1:f`O2fYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEOOf<g00XSQ26O1S2af;Q2<f:Q2=Q1`O1O7O3f0Q1IQ1pQ1afbQ1qO2Q1rO2Q1tO2Q1uQ1IfcQ1vO2Q1IQ1wfcO2O2S2bpB1000Q2bQ1IQ1pQ1afdQ1qO2Q1rO2Q1tO2pB1000g00Z:Q2_f=O2Q2>Q2_f=f=O3g00[dQ1`f>O2Q2LQ1`f>f>O3g00]NS2cQ1;Q2aQ26g00]jQ25g00_VS2dQ1LQ1]O2S2eQ1IQ1HQ1LO2S2fQ1GQ1HQ1]O2Q1IQ1HQ1^O2pB1000pB1000S2gQ1GQ1HQ1LO2S2hg00`>S2ig00`ZS2jQ1LQ1]f1O3pB0000i252HapB0125S2kQ2hQ2iQ1GQ1HQ1^O2pB1000pB1125S2lQ2dQ1LQ1MO2S2mQ2fQ1GQ1HQ1MO2Q1IQ1HQ1NO2pB1000pB1000S2nQ2hQ2iQ2jQ1LQ1Mf1O3pB0000pB0125S2oQ2hQ2iQ1GQ1HQ1NO2pB1000pB1125S2pQ1kg00a>S2qO1Q1<Q2qO1g00ajS2rQ10O1g00bHS2sQ10O1g00bfS2tg00cJS2uQ10O1g00d5S2vg00dTS2wQ2wg00e4S2xg00eTS2yQ2uQ10O1Q2vQ2wQ2wQ2xg00f8S2zQ10g00fcS2{Q10Q1HO2S2|g00gFS2}Q2{Q10Q25O2S2~O4g00gmS30O7Q2yQ2uQ10O1Q2vQ2wQ2wQ2xQ2zQ10Q2~g00hMS31g00i4S32Q10Q2{Q10Q1LO2S33Q1:O3S34O4Q30O7O7g00iWQ2uQ10O1Q2xO2S35g00j9f0f2g00jkS36g00kES37g00keS38O2S39Q1}Q37g00lEf0f2O2Q38O3dg00m1Q10Q1Hf1O3O4S3:i264__ffpB2126i278__varmappB2127i285__witpB2128Q1FQ1GQ1HQ25O2Q1IQ25Q1NO2O2f0i297__arithpB2129i2:7__sat12pB212:i2;7__sat13pB212;i2<7__sat14pB212<i2=7__sat15pB212=Q36Q10Q1HO2S3;O3O4Q1}Q1;Q26Q2aO3g00mPS3<Q1;Q26Q1;Q1zQ1`Q1{Q1uQ1FQ1uQ1IfiQ1vO2Q1IQ1wfiO2O2Q1|Q1EQ1EQ1|Q1;Q1;Q1|Q1;Q1;Q1|Q1;Q1;Q1FQ1}Q1{f4Q1~Q20Q26Q21Q1:Q1afnQ1cO2S3=O2S3>fjfifhfgffQ21Q1:fmO2S3?fkf2f1f0fcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQOOfHQ2:fGQ2<f3Q2=Q1`O1O7O3Q1FQ2>Q1dQ2@Q2AQ10Q10Q1XfnQ1\O2fnO4Q2KO3S3@fFf3O3Q1FQ2LQ1`fFf3O3Q1FQ2MQ1_Q1`f3Q3=Q1dQ1eQ1fQ1ifPO2S3AQ1dQ1eQ1jQ21Q1:Q1aQ2NflQ1KQ14O1O2Q2PO2O2S3BO1Q1dQ1eQ1jfNO1Q1dQ1eQ1jfMO1Q1dQ1eQ1jfLO1Q1dQ1eQ1jfKO1Q1kQ1eO1O3O3O3O3O3O3S3CO4O2O2O2O2pB0120O2pB0121O2pB0122O2pB0123O2O2Q1FQ1FQ1GQ1vfiO2Q1GfiQ1wO2O2Q1|Q1EQ1EQ1|Q1;Q1;Q1FQ1}Q1{f2Q1~Q20Q2TQ21Q1:Q1aflQ1cO2S3DO2S3EfhfgfffefdQ21Q1:fkO2S3FfiQ2XQ21Q1:Q1aQ2NfjQ1KQ14O1O2S3GQ2PO2O2S3Hf0faf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOOOfFQ2^fEQ2<f1Q2=Q1`O1O7O3Q1FQ2>Q1dQ2@Q2AQ10Q10Q1XflQ1\O2flO4Q2KO3fDf1O3Q1FQ2LQ1`fDf1O3Q1FQ2`Q1FQ1_Q1`f1Q3DQ1dQ1eQ1fQ1ifNO2Q1dQ1eQ1jQ3HO1Q1dQ1eQ1jfLO1Q1dQ1eQ1jfKO1Q1dQ1eQ1jfJO1Q1dQ1eQ1jfIO1Q1kQ1eO1O3O3O3O3O3O3O4Q1FQ1_Q1`f1Q2IQ1dQ1eQ1jfiO1Q1kQ1eO1O3S3IO4Q1_Q1`f1Q2FQ1dQ1eQ1jQ3FO1Q1kQ1eO1O3O4O2O2O2O2O2O2pB0120O2pB0123O2O2O2pB0124Q1~Q20Q26Q21Q1:Q1afiQ1cO2O2fefdfcfbfaQ21Q1:fhO2S3JffQ21Q1:fgO2S3Kf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLOOfCf0fBQ2<fAQ2=Q1`O1O7O3i2>1bpB012>g00mlQ1afhQ1cO2S3LQ2eQ2gQ2kQ2lQ2mQ2nQ2oQ2pQ10Q1kQ2qO1Q1<Q2qO1g00oYS3MQ10f1O2S3NQ2sQ10O1g0107S3OQ2uQ10O1Q2vQ2wQ2wQ2xQ2yQ2uQ10O1Q2vQ2wQ2wQ2xQ2zQ10g010[S3PQ10Q14O2S3QQ31Q32Q10Q33Q12Q1TO1O3O4Q30O7Q2;Q2wO1Q3OQ2uQ10O1Q2vQ2wQ2wQ2xQ2yQ2uQ10O1Q2vQ2wQ2wQ2xQ2zQ10Q2{Q10Q1WO2Q2}g011>Q10Q3QQ2{Q10Q1\O2S3RO3S3SO4Q30O7S3TQ2;Q2wO1Q2tQ2uQ10O1Q2vQ2wQ2wQ2xQ2yQ2uQ10O1Q2vQ2wQ2wQ2xQ2zQ10Q2|Q2}g011aS3UQ10Q3QQ2{Q10Q1cO2O3S3VO4Q30O7Q2yQ2uQ10O1Q2vQ2wQ2wQ2xQ2zQ10Q3VQ31Q34O4Q30O7O7O8O8Q35Q3:pB2126pB2127pB2128i2?4__x1pB012?Q10Q1If0Q1^O2Q1GQ1WQ1Xf1Q1\O2O2Q1FQ1GQ1HQ1af2Q1cO2S3WO2Q1IQ3WQ1NO2O2pB1000pB1000pB112?f0fmfAfBO3pB2129pB212:pB212;pB212<pB212=O2Q1}Q10g012DS3XQ1:Q21Q1:Q3LO2O2Q3LO3g012nS3YQ1;g013LQ3KQ3XQ12Q1YO1S3Zg0158S3[Q3ZQ1KQ14O1g015[S3\Q3ZQ1KQ14O1O2O3S3]O2O2Q1;Q1}Q1;f0Q21Q1:Q2NfhQ1KQ14O1O2O2S3^O3pB012>Q3YQ10fgQ10Q1}Q1;Q21Q1:Q2Nf0Q1KQ14O1O2O2Q3^O3i2@1zpB012@Q36Q1;Q21Q1:Q2NfgQ1KQ14O1O2O2S3_O2Q3XQ1:Q3KO2S3`g016Nfgg018Bfgf@O2O2O6Q1}Q1;Q21Q1:Q2NQ3`Q1KQ14O1O2O2Q3_O3eg019jS3ag01:RS3bQ3Kg01;>Q3ZQ1:Q3]O3S3cO3S3dg01;iQ3KQ3]O2O6Q1}Q1;Q3dQ3_Q1;eO3g01=WS3eQ1`Q1{Q1uQ1FQ1uQ1IfjQ1vO2Q1IQ1wfjO2O2Q1|Q1EQ1EQ1|Q1;Q1;Q1|Q1;Q1;Q1|Q1;Q1;Q1FQ1}Q1{f4Q1~Q20Q26Q21Q1:Q1afoQ1cO2S3fO2S3gfkfjfifhfgQ21Q1:fnO2S3hflf2f1f0fdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfROOfIQ2:fHQ2<f3Q2=Q1`O1O7O3Q1FQ2>Q1dQ2@Q2AQ10Q10Q1XfoQ1\O2foO4Q2KO3S3ifGf3O3Q1FQ2LQ1`fGf3O3Q1FQ2MQ1_Q1`f3Q3fQ1dQ1eQ1fQ1ifQO2S3jQ1dQ1eQ1jQ21Q1:Q1aQ2NfmQ1KQ14O1O2Q2PO2O2S3kO1Q1dQ1eQ1jfOO1Q1dQ1eQ1jfNO1Q1dQ1eQ1jfMO1Q1dQ1eQ1jfLO1Q1kQ1eO1O3O3O3O3S3lO3O3S3mO4O2O2O2O2pB0120O2pB0121O2pB0122O2pB0123O2O2Q1FQ1FQ1GQ1vfjO2Q1GfjQ1wO2O2Q1|Q1EQ1EQ1|Q1;Q1;Q1FQ1}Q1{f2Q1~Q20Q2TQ21Q1:Q1afmQ1cO2S3nO2S3ofifhfgfffeQ21Q1:flO2S3pfjQ2XQ21Q1:Q1aQ2NfkQ1KQ14O1O2S3qQ2PO2O2S3rf0fbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPOOfGQ2^fFQ2<f1Q2=Q1`O1O7O3Q1FQ2>Q1dQ2@Q2AQ10Q10Q1XfmQ1\O2fmO4Q2KO3fEf1O3Q1FQ2LQ1`fEf1O3Q1FQ2`Q1FQ1_Q1`f1Q3nQ1dQ1eQ1fQ1ifOO2Q1dQ1eQ1jQ3rO1Q1dQ1eQ1jfMO1Q1dQ1eQ1jfLO1Q1dQ1eQ1jfKO1Q1dQ1eQ1jfJO1Q1kQ1eO1O3O3O3O3O3O3O4Q1FQ1_Q1`f1Q2IQ1dQ1eQ1jfjO1Q1kQ1eO1O3O4Q1_Q1`f1Q2FQ1dQ1eQ1jQ3pO1Q1kQ1eO1O3O4O2O2O2O2O2O2pB0120O2pB0123O2O2O2pB0124Q20Q26Q21Q1:Q1afjQ1cO2O2S3sfffefdfcfbQ21Q1:fiO2S3tfgQ3Jfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMOOfDQ26fCQ2<fBQ2=Q1`O1Q3[Q1BQ1KQ1?Q1?Q13Q13Q1?Q13Q13Q13Q1?Q13Q1?Q13Q1?Q13Q13Q13Q2[O1S3uO1O1O1O1O1O1O1O1S3vO1O1O1O1O1O1O1O1S3wQ3\Q1BQ3wO2O3S3xg01?EQ3bQ3[Q1AQ1KQ2ZO1S3yQ3\Q1AQ1KQ3vO1O2O3Q3[Q1AQ3yQ3\Q1AQ1KQ3uO1O2O3Q3]O4S3zQ1vQ1~g01@1S3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;g01@^Q1;O1S3|g01AKS3}Q1;fMO2Q3|O4Q3}Q1;f]O2S3~Q3|O4Q3}Q1;fbO2S40Q3{Q1;Q3|Q3}Q1;fUO2Q3|O4S41O4Q3}Q1;ffO2S42Q3{Q1;Q3{Q1;Q3|Q3}Q1;fYO2Q3|O4S43Q3}Q1;faO2S44Q3{Q1;Q3|Q3}Q1;fQO2Q3|O4S45O4S46O4Q3}Q1;Q26O2S47Q3{Q1;Q3{Q1;Q3{Q1;Q3|Q3}Q1;f[O2Q3|O4S48Q3}Q1;fgO2S49Q3{Q1;Q3|Q3}Q1;fSO2Q3|O4S4:O4Q3}Q1;fdO2S4;Q3{Q1;Q3{Q1;Q3|Q3}Q1;fWO2Q3|O4S4<Q3}Q1;f_O2S4=Q3{Q1;Q3|Q3}Q1;fOO2Q3|O4S4>O4S4?O4O4Q2<Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q3|Q3}Q1;f\O2Q3|O4S4@Q3}Q1;Q3tO2Q3{Q1;Q3|Q3}Q1;fTO2Q3|O4S4AO4Q3}Q1;feO2S4BQ3{Q1;Q3{Q1;Q3|Q3}Q1;fXO2Q3|O4S4CQ3}Q1;f`O2S4DQ3{Q1;Q3|Q3}Q1;fPO2Q3|O4S4EO4S4FO4Q3}Q1;Q3sO2Q3{Q1;Q3{Q1;Q3{Q1;Q3|Q3}Q1;fZO2Q3|O4S4GQ3}Q1;Q3^O2Q3{Q1;Q3|Q3}Q1;fRO2Q3|O4S4HO4Q3}Q1;fcO2S4IQ3{Q1;Q3{Q1;Q3|Q3}Q1;fVO2Q3|O4S4JQ3}Q1;f^O2S4KQ3{Q1;Q3|Q3}Q1;fNO2Q3|O4S4LO4O4O4O4fDQ21Q1:Q1KQ13Q13Q13Q1?Q24O1S4MO1O1O1O1O2S4NfCQ2<fBQ2=Q1`O1O7Q36Q1DQ1CO1S4OQ3}Q1CQ3xO2S4PO2Q1}Q4Og01AmS4QQ1`Q26O2Q4PO3dQ36Q37g01BoS4RO2S4SQ1}Q37g01COS4TQ3xO1Q4RO3dQ36Q1DQ2?g01DOS4UQ10O2S4VO1S4WQ3}Q4VQ2AQ4UQ10Q3zQ1vO4O2S4XO2Q1}Q4Wg01E;S4YQ3xO1Q4XO3dg01ElS4ZQ1;Q1;g01GWS4[Q1{Q1~Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q4LQ4KQ3|O4Q4IQ4JO4Q49Q3{Q1;Q4GQ40Q4HO4S4\O4Q47Q3{Q1;Q3{Q1;Q4@Q3}Q1;fhO2S4]Q4AO4Q4BQ4FO4O4S4^Q2<Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q3|Q3~Q3|O4S4_Q3}Q1;Q21Q1:fjO2O2Q41O4S4`Q42Q46O4S4aQ3}Q1;Q21Q1:Q1afkQ1cO2O2O2S4bQ3{Q1;Q3{Q1;Q48Q3}Q1;f0O2S4cQ4:O4Q4;Q4?O4O4O4fEQ4NfDQ2<fCQ2=Q1`O1O7O2i2A1tpB012AQ3aQ3bQ3JQ3cO3Q3^f0O5Q3YQ1;g01H_Q2Ng01JJS4dQ12Q13Q2ZO1S4eO1S4fQ3[Q4fQ1KQ13Q13Q13Q13Q13Q13Q13Q13Q1UO1S4gO1O1O1O1O1O1O1S4hO1S4iQ3\Q4fQ4iO2O3S4jO2Q1KQ1ZO1S4kO2O1Q1;Q1}Q1;f0Q21Q1:Q1bQ1QO1O2S4lO3pB012>Q36Q1;Q4lO2Q1}Q1;Q4lQ4lO3eg01K2S4mQ1BQ1:g01K]S4nQ1BQ4fQ12Q1ZO1S4oQ4jQ21Q4oQ1HO2S4pO5O3S4qg01LEQ4jO1O6Q1}Q1;Q4qQ4lQ1;eO3Q3eQ1`Q1{Q1uQ1FQ1uQ1IfkQ1vO2Q1IQ1wfkO2O2Q1|Q1EQ1EQ1|Q1;Q1;Q1|Q1;Q1;Q1|Q1;Q1;Q1FQ1}Q1{f4Q1~Q20Q26Q21Q1:Q1afpQ1cO2S4rO2S4sflfkfjfifhQ21Q1:foO2S4tfmf2f1f0fefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSOOfJQ2:fIQ2<f3Q2=Q1`O1O7O3Q1FQ2>Q1dQ2@Q2AQ10Q10Q1XfpQ1\O2fpO4Q2KO3S4ufHf3O3Q1FQ2LQ1`fHf3O3Q1FQ2MQ1_Q1`f3Q4rQ1dQ1eQ1fQ1ifRO2Q1dQ1eQ1jQ21Q1:Q1aQ2NfnQ1KQ14O1O2Q2PO2O2S4vO1Q1dQ1eQ1jfPO1Q1dQ1eQ1jfOO1Q1dQ1eQ1jfNO1Q1dQ1eQ1jfMO1Q1kQ1eO1O3O3O3O3O3O3S4wO4O2O2O2O2pB0120O2pB0121O2pB0122O2pB0123O2O2Q1FQ1FQ1GQ1vfkO2Q1GfkQ1wO2O2Q1|Q1EQ1EQ1|Q1;Q1;Q1FQ1}Q1{f2Q1~Q20Q2TQ3>fjfifhfgffQ3?fkQ2XQ3Bf0fcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQOOfHQ2^fGQ2<f1Q2=Q1`O1O7O3Q1FQ2>Q3@fFf1O3Q1FQ2LQ1`fFf1O3Q1FQ2`Q1FQ1_Q1`f1Q3=Q3CO4Q1FQ1_Q1`f1Q2IQ1dQ1eQ1jfkO1Q1kQ1eO1O3S4xO4Q1_Q1`f1Q2FQ1dQ1eQ1jQ3?O1Q1kQ1eO1O3O4O2O2O2O2O2O2pB0120O2pB0123O2O2O2pB0124Q3{Q1;Q4^Q2<Q3{Q1;Q4aQ4bQ3{Q1;Q3{Q1;Q48Q3}Q1;Q21Q1:Q2NfiQ1KQ14O1O2S4yO2S4zO2Q4:O4Q4;Q4?O4S4{O4O4fEQ4NfDQ2<fCQ2=Q1`O1Q3[Q1BQ1KQ1?Q1?Q1?Q13Q1?Q1?Q13Q13Q13Q1?Q1?Q13Q4hO1O1O1O1O1S4|O1O1O1O1O1O1O1O1S4}Q3\Q1BQ4}O2O3S4~g01N0Q3[Q1AQ4kQ3\Q1AQ1KQ4|O1O2O3Q4jO2S50Q1vQ1~Q3{Q1;Q4^Q2<Q3{Q1;Q3{Q1;Q4`Q42Q3{Q1;Q43Q3}Q1;Q4lO2S51Q45O4O4Q4bQ4{O4O4fEQ21Q1:Q1KQ13Q13Q1?Q4MO1O1O1O1O2S52fDQ2<fCQ2=Q1`O1O7Q36Q4OQ3}Q1CQ4~O2S53O2Q1}Q4OQ4QQ1`Q4NO2Q53O3dQ4SQ1}Q37Q4TQ4~O1Q4RO3dQ36Q4WQ3}Q4VQ2AQ4UQ10Q50Q1vO4O2S54O2Q1}Q4WQ4YQ4~O1Q54O3dQ4ZQ1;Q1;Q4[Q1{Q1~Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q4>Q4=Q3|O4Q4;Q4<O4S55Q4]Q3{Q1;Q48Q4IQ4:O4S56O4Q47Q3{Q1;Q3{Q1;Q4_Q3}Q1;fiO2S57Q41O4Q42Q46O4S58O4S59Q2<Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q3|Q4KQ3|O4S5:Q3}Q1;Q3FO2Q4JO4S5;Q49Q3{Q1;Q4GQ4cQ4HO4O4Q3}Q1;Q3EO2S5<Q3{Q1;Q3{Q1;Q4@Q3}Q1;Q21Q1:Q3GO2S5=O2Q4AO4Q4BQ4FO4S5>O4O4fFQ52fEQ2<fDQ2=Q1`O1O7O2pB012AQ4qQ4lf0O5Q3YQ1;g01N\S5?Q4zQ4dQ4oQ3[Q4oQ2PQ3\Q4oQ2PO2O3S5@O2S5AO2Q1;Q1}Q1;f0Q3HO3pB012>S5BQ3YQ1;Q21Q1:Q1aQ4yQ5AO2O2Q5BQ36Q1;Q21Q1:Q1aQ4yQ2PO2O2S5CO2Q1}Q1;Q5CQ5CO3eQ21Q1:Q1aQ3XQ1:Q4zO2Q5AO2O2g01PHS5DQ4yQ5AO2O6Q3ag01R;S5EQ4zQ4mQ4oQ1:Q5@O3S5FO3S5Gg01RgS5HQ4zQ4oQ5@O3O6Q1}Q1;Q5GQ5CQ1;eO3Q3eQ1`Q1{Q1uQ1FQ1uQ1IflQ1vO2Q1IQ1wflO2O2Q1|Q1EQ1EQ1|Q1;Q1;Q1|Q1;Q1;Q1|Q1;Q1;Q1FQ1}Q1{f4Q1~Q20Q26Q21Q1:Q1afqQ1cO2S5IO2S5JfmflfkfjfiQ21Q1:fpO2S5Kfnf2f1f0fffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTOOfKQ2:fJQ2<f3Q2=Q1`O1O7O3Q1FQ2>Q1dQ2@Q2AQ10Q10Q1XfqQ1\O2fqO4Q2KO3S5LfIf3O3Q1FQ2LQ1`fIf3O3Q1FQ2MQ1_Q1`f3Q5IQ1dQ1eQ1fQ1ifSO2Q1dQ1eQ1jQ21Q1:Q1aQ2NfoQ1KQ14O1O2Q2PO2O2S5MO1Q1dQ1eQ1jfQO1Q1dQ1eQ1jfPO1Q1dQ1eQ1jfOO1Q1dQ1eQ1jfNO1Q1kQ1eO1O3O3O3O3O3O3S5NO4O2O2O2O2pB0120O2pB0121O2pB0122O2pB0123O2O2Q1FQ1FQ1GQ1vflO2Q1GflQ1wO2O2Q1|Q1EQ1EQ1|Q1;Q1;Q1FQ1}Q1{f2Q1~Q20Q2TQ3gfkfjfifhfgQ3hflQ2XQ3kf0fdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfROOfIQ2^fHQ2<f1Q2=Q1`O1O7O3Q1FQ2>Q3ifGf1O3Q1FQ2LQ1`fGf1O3Q1FQ2`Q1FQ1_Q1`f1Q3fQ3mO4Q1FQ1_Q1`f1Q2IQ1dQ1eQ1jflO1Q1kQ1eO1O3S5OO4Q1_Q1`f1Q2FQ1dQ1eQ1jQ3hO1Q1kQ1eO1O3O4O2O2O2O2O2O2pB0120O2pB0123O2O2O2pB0124Q3{Q1;Q59Q2<Q3{Q1;Q3{Q1;Q5;Q49Q3{Q1;Q4GQ51Q4HO4O4Q5<Q5>O4S5PO4fFQ52fEQ2<fDQ2=Q1`O1Q3[Q1BQ1KQ1?Q1?Q13Q13Q1?Q13Q13Q1?Q1?Q13Q1?Q13Q13Q13Q13Q13Q1?Q13Q1?Q13Q2OO1O1O1O1O1S5QO1O1O1O1O1O1O1O1S5RO1O1O1O1O1O1O1O1S5SQ3\Q1BQ5SO2O3S5Tg01TUS5UQ5EQ3[Q1AQ1KQ2BO1S5VQ3\Q1AQ1KQ5RO1O2O3Q3[Q1AQ3yQ3\Q1AQ1KQ5QO1O2O3Q5@O4S5WQ1vQ1~Q3{Q1;Q3{Q1;Q3{Q1;Q55Q4]Q3{Q1;Q48Q3}Q1;Q3HO2Q4:O4O4Q47Q58O4Q2<Q5PO4fFQ21Q1:Q1KQ13Q13Q13Q13Q1?Q23O1S5XO1S5YO1O1O1O1O2S5ZfEQ2<fDQ2=Q1`O1O7Q36Q4OQ3}Q1CQ5TO2S5[O2Q1}Q4OQ4QQ1`Q52O2Q5[O3dQ4SQ1}Q37Q4TQ5TO1Q4RO3dQ36Q4WQ3}Q4VQ2AQ4UQ10Q5WQ1vO4O2S5\O2Q1}Q4WQ4YQ5TO1Q5\O3dQ4ZQ1;Q1;Q4[Q1{Q1~Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q4EQ4DQ3|O4Q4BQ4CO4S5]Q57Q3{Q1;Q4@Q4cQ4AO4O4Q47Q3{Q1;Q3{Q1;Q5:Q3}Q1;fjO2S5^Q4JO4Q49Q4\O4S5_O4Q2<Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q3|Q4=Q3|O4S5`Q3}Q1;Q3pO2Q4<O4Q4]Q3{Q1;Q48Q51Q4:O4O4S5aQ3}Q1;Q3oO2S5bQ3{Q1;Q3{Q1;Q4_Q3}Q1;Q21Q1:Q3qO2O2Q41O4Q42Q46O4O4S5cO4fGQ5ZfFQ2<fEQ2=Q1`O1O7O2pB012AQ3aQ5EQ5=Q5FO3Q3Hf0O5Q3YQ1;g01UAS5dQ4lQ4dQ4oQ3[Q4oQ1KQ1UO1S5eQ3\Q4oQ5eO2O3S5fO2O2Q1;Q1}Q1;f0Q21Q1:Q1qO2S5gO3pB012>Q36Q1;Q5gO2Q1}Q1;Q5gQ5gO3eQ4mQ1BQ1:g01VnS5hQ5Eg01WVQ4lO1S5iQ4mQ4oQ1BQ5fO3O3O3S5jg01X>S5kQ4lQ5fO2O6Q1}Q1;Q5jQ5gQ1;eO3Q3eQ1`Q1{Q1uQ1FQ1uQ1IfmQ1vO2Q1IQ1wfmO2O2Q1|Q1EQ1EQ1|Q1;Q1;Q1|Q1;Q1;Q1|Q1;Q1;Q1FQ1}Q1{f4Q1~Q20Q26Q21Q1:Q1afrQ1cO2S5lO2S5mfnfmflfkfjQ21Q1:fqO2S5nfof2f1f0fgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUOOfLQ2:fKQ2<f3Q2=Q1`O1O7O3Q1FQ2>Q1dQ2@Q2AQ10Q10Q1XfrQ1\O2frO4Q2KO3S5ofJf3O3Q1FQ2LQ1`fJf3O3Q1FQ2MQ1_Q1`f3Q5lQ1dQ1eQ1fQ1ifTO2S5pQ1dQ1eQ1jQ21Q1:Q1aQ2NfpQ1KQ14O1O2Q2PO2O2S5qO1Q1dQ1eQ1jfRO1Q1dQ1eQ1jfQO1Q1dQ1eQ1jfPO1Q1dQ1eQ1jfOO1Q1kQ1eO1O3O3O3O3O3O3S5rO4O2O2O2O2pB0120O2pB0121O2pB0122O2pB0123O2O2Q1FQ1FQ1GQ1vfmO2Q1GfmQ1wO2O2Q1|Q1EQ1EQ1|Q1;Q1;Q1FQ1}Q1{f2Q1~Q20Q2TQ4sflfkfjfifhQ4tfmQ2XQ4vf0fefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSOOfJQ2^fIQ2<f1Q2=Q1`O1O7O3Q1FQ2>Q4ufHf1O3Q1FQ2LQ1`fHf1O3Q1FQ2`Q1FQ1_Q1`f1Q4rQ4wO4Q1FQ1_Q1`f1Q2IQ1dQ1eQ1jfmO1Q1kQ1eO1O3S5sO4Q1_Q1`f1Q2FQ1dQ1eQ1jQ4tO1Q1kQ1eO1O3O4O2O2O2O2O2O2pB0120O2pB0123O2O2O2pB0124Q3{Q1;Q3{Q1;Q3{Q1;Q5]Q57Q3{Q1;Q4@Q3}Q1;Q3rO2Q4AO4O4Q47Q5_O4S5tQ2<Q5cO4fGQ5ZfFQ2<fEQ2=Q1`O1Q3[Q1BQ1KQ1?Q1?Q13Q1?Q1?Q13Q13Q13Q1?Q13Q1?Q13Q13Q13Q13Q13Q13Q1?Q1?Q4gO1O1O1O1S5uO1O1O1O1O1O1O1O1S5vO1O1O1O1O1O1O1O1S5wQ3\Q1BQ5wO2O3S5xg01YkS5yQ3[Q1AQ3yQ3\Q1AQ1KQ5vO1O2O3Q3[Q1AQ4kQ3\Q1AQ1KQ5uO1O2O3Q5fO3S5zQ1vQ1~Q3{Q1;Q5tQ2<Q3{Q1;Q5aQ5bQ3{Q1;Q3{Q1;Q4_Q3}Q1;Q5gO2S5{Q41O4Q42Q46O4O4O4fGQ21Q1:Q1KQ13Q13Q1?Q5YO1O1O1O1O2S5|fFQ2<fEQ2=Q1`O1O7Q36Q4OQ3}Q1CQ5xO2S5}O2Q1}Q4OQ4QQ1`Q5ZO2Q5}O3dQ4SQ1}Q37Q4TQ5xO1Q4RO3dQ36Q4WQ3}Q4VQ2AQ4UQ10Q5zQ1vO4O2S5~O2Q1}Q4WQ4YQ5xO1Q5~O3dQ4ZQ1;Q1;Q4[Q1{Q1~Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q45Q44Q3|O4Q42Q43O4Q5^Q3{Q1;Q4_Q3}Q1;Q3BO2Q41O4O4Q47Q3{Q1;Q3{Q1;Q5`Q3}Q1;fkO2S60Q4<O4Q4]Q56O4O4S61Q2<Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q3|Q4DQ3|O4S62Q3}Q1;Q3?O2Q4CO4Q57Q3{Q1;Q4@Q51Q4AO4O4S63Q3}Q1;Q3>O2S64Q3{Q1;Q3{Q1;Q5:Q4cQ4JO4S65Q49Q4\O4O4O4fHQ5|fGQ2<fFQ2=Q1`O1O7O2pB012AQ5jQ5gf0O5Q3YQ1;g01ZWQ3pQ5gO2Q1;Q1}Q1;f0Q21Q1:Q1afmQ1qO2O2S66O3pB012>S67Q3YQ1;Q21Q1:Q1aflQ3XQ1:Q5gO2S68O2O2S69Q67Q3YQ1;Q21Q1:Q1aflQ1qO2O2S6:Q67Q36Q1;Q6:O2Q1}Q1;Q6:Q6:O3eQ69g01\BS6;Q1qflO2O6Q21Q1:Q1aQ3XQ1:Q3pO2Q68O2O2Q5DflQ68O2O6Q3aQ5EQ3pQ5gO3S6<g01^7Q3pQ5gO2O6Q1}Q1;Q6<Q6:Q1;eO3Q3eQ1`Q1{Q1uQ1FQ1uQ1IfnQ1vO2Q1IQ1wfnO2O2Q1|Q1EQ1EQ1|Q1;Q1;Q1|Q1;Q1;Q1|Q1;Q1;Q1FQ1}Q1{f4Q1~Q20Q26Q21Q1:Q1afsQ1cO2S6=O2fofnfmflfkQ21Q1:frO2fpf2f1f0fhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVOOfMQ2:fLQ2<f3Q2=Q1`O1O7O3Q1FQ2>Q1dQ2@Q2AQ10Q10Q1XfsQ1\O2fsO4Q2KO3fKf3O3Q1FQ2LQ1`fKf3O3Q1FQ2MQ1_Q1`f3Q6=Q1dQ1eQ1fQ1ifUO2S6>Q1dQ1eQ1jQ21Q1:Q1aQ2NfqQ1KQ14O1O2Q2PO2O2O1S6?Q1dQ1eQ1jfSO1Q1dQ1eQ1jfRO1Q1dQ1eQ1jfQO1Q1dQ1eQ1jfPO1Q1kQ1eO1O3O3O3O3O3O3O4O2O2O2O2pB0120O2pB0121O2pB0122O2pB0123O2O2Q1FQ1FQ1GQ1vfnO2Q1GfnQ1wO2O2Q1|Q1EQ1EQ1|Q1;Q1;Q1FQ1}Q1{f2Q1~Q20Q2TQ5JfmflfkfjfiQ5KfnQ2XQ5Mf0fffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTOOfKQ2^fJQ2<f1Q2=Q1`O1O7O3Q1FQ2>Q5LfIf1O3Q1FQ2LQ1`fIf1O3Q1FQ2`Q1FQ1_Q1`f1Q5IQ5NO4Q1FQ1_Q1`f1Q2IQ1dQ1eQ1jfnO1Q1kQ1eO1O3S6@O4Q1_Q1`f1Q2FQ1dQ1eQ1jQ5KO1Q1kQ1eO1O3O4O2O2O2O2O2O2pB0120O2pB0123O2O2O2pB0124Q3{Q1;Q61Q2<Q3{Q1;Q63Q64Q3{Q1;Q3{Q1;Q5:Q5{Q4JO4Q49Q4\O4O4O4fHQ5|fGQ2<fFQ2=Q1`O1Q3[Q1BQ1KQ1?Q1?Q13Q13Q1?Q1?Q13Q13Q1?Q13Q1?Q13Q13Q13Q13Q13Q13Q13Q1?Q4eO1O1O1O1S6AO1O1O1O1O1O1O1O1S6BO1O1O1O1O1O1O1O1S6CQ3\Q1BQ6CO2O3S6Dg01_dQ5EQ3[Q1AQ3yQ3\Q1AQ1KQ6BO1O2O3Q3[Q1AQ1KQ16O1S6EQ3\Q1AQ1KQ6AO1O2O3Q3[Q1AQ3yQ3\Q1AQ3yO2O3O4S6FQ1vQ1~Q3{Q1;Q61Q2<Q3{Q1;Q63Q64Q3{Q1;Q3{Q1;Q5:Q3}Q1;Q66O2Q4JO4Q49Q4\O4O4O4fHQ21Q1:Q1KQ13Q13Q13Q1?Q5XO1S6GO1O1O1O1O2S6HfGQ2<fFQ2=Q1`O1O7Q36Q4OQ3}Q1CQ6DO2S6IO2Q1}Q4OQ4QQ1`Q5|O2Q6IO3dQ4SQ1}Q37Q4TQ6DO1Q4RO3dQ36Q4WQ3}Q4VQ2AQ4UQ10Q6FQ1vO4O2S6JO2Q1}Q4WQ4YQ6DO1Q6JO3dQ4ZQ1;Q1;Q4[Q1{Q1~Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q4HQ40Q3|O4Q49Q4GO4Q60Q3{Q1;Q5:Q3}Q1;Q3kO2Q4JO4O4Q47Q3{Q1;Q3{Q1;Q62Q3}Q1;flO2S6KQ4CO4Q57Q3{Q1;Q4@Q4;Q4AO4S6LO4O4S6MQ2<Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q3|Q44Q3|O4S6NQ3}Q1;Q3hO2Q43O4S6OQ5^Q3{Q1;Q4_Q51Q41O4O4S6PQ3}Q1;Q3gO2S6QQ3{Q1;Q3{Q1;Q5`Q4cQ4<O4Q4]Q56O4O4O4fIQ6HfHQ2<fGQ2=Q1`O1O7O2pB012AQ3aQ5EQ3?Q5gO3Q66f0O5Q3YQ1;Q5dQ4lQ4dQ4oQ3[Q4oQ1KQ1?Q14O1O1S6RQ3\Q4oQ6RO2O3S6SO2O2Q1;Q1}Q1;f0Q21Q1:Q1bQ1?Q13Q1sO1O1O1O2S6TO3pB012>Q36Q1;Q6TO2Q1}Q1;Q6TQ6TO3eQ4mQ1BQ1:Q5hQ5EQ5iQ4mQ4oQ1BQ6SO3O3O3S6UQ5kQ4lQ6SO2O6Q1}Q1;Q6UQ6TQ1;eO3Q3eQ1`Q1{Q1uQ1FQ1uQ1IfoQ1vO2Q1IQ1wfoO2O2Q1|Q1EQ1EQ1|Q1;Q1;Q1|Q1;Q1;Q1|Q1;Q1;Q1FQ1}Q1{f4Q1~Q20Q26Q21Q1:Q1aftQ1cO2S6VO2fpfofnfmflQ21Q1:fsO2fqf2f1f0fifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWOOfNQ2:fMQ2<f3Q2=Q1`O1O7O3Q1FQ2>Q1dQ2@Q2AQ10Q10Q1XftQ1\O2ftO4Q2KO3fLf3O3Q1FQ2LQ1`fLf3O3Q1FQ2MQ1_Q1`f3Q6VQ1dQ1eQ1fQ1ifVO2Q1dQ1eQ1jQ21Q1:Q1aQ2NfrQ1KQ14O1O2Q2PO2O2O1S6WQ1dQ1eQ1jfTO1Q1dQ1eQ1jfSO1Q1dQ1eQ1jfRO1Q1dQ1eQ1jfQO1Q1kQ1eO1O3O3O3O3O3O3O4O2O2O2O2pB0120O2pB0121O2pB0122O2pB0123O2O2Q1FQ1FQ1GQ1vfoO2Q1GfoQ1wO2O2Q1|Q1EQ1EQ1|Q1;Q1;Q1FQ1}Q1{f2Q1~Q20Q2TQ5mfnfmflfkfjQ5nfoQ2XQ5qf0fgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUOOfLQ2^fKQ2<f1Q2=Q1`O1O7O3Q1FQ2>Q5ofJf1O3Q1FQ2LQ1`fJf1O3Q1FQ2`Q1FQ1_Q1`f1Q5lQ5rO4Q1FQ1_Q1`f1Q2IQ1dQ1eQ1jfoO1Q1kQ1eO1O3S6XO4Q1_Q1`f1Q2FQ1dQ1eQ1jQ5nO1Q1kQ1eO1O3O4O2O2O2O2O2O2pB0120O2pB0123O2O2O2pB0124S6YQ3{Q1;Q6MQ2<Q3{Q1;Q6PQ6QQ3{Q1;Q3{Q1;Q5`Q3}Q1;Q21Q1:Q1afnQ1qO2O2O2Q4<O4Q4]Q56O4S6ZO4O4fIQ6HfHQ2<fGQ2=Q1`O1Q3[Q1BQ1KQ1?Q1?Q13Q1?Q1?Q13Q13Q13Q13Q1?Q1?Q13Q13Q13Q13Q13Q13Q1?Q1?Q1YO1S6[O1O1S6\O1S6]O1S6^O1O1O1O1O1O1O1S6_O1O1O1O1O1O1O1O1S6`Q3\Q1BQ6`O2O3S6aQ5yQ3[Q1AQ4kQ3\Q1AQ1KQ6_O1O2O3Q3[Q1AQ4kQ3\Q1AQ1KQ6]O1O2O3S6bQ6SO3S6cQ1vQ1~Q3{Q1;Q6MQ2<Q3{Q1;Q3{Q1;Q6OQ5^Q3{Q1;Q4_Q3}Q1;Q6TO2S6dQ41O4O4Q6QQ6ZO4O4S6efIQ21Q1:Q1KQ13Q13Q1?Q6GO1O1O1O1O2S6ffHQ2<fGQ2=Q1`O1O7Q36Q4OQ3}Q1CQ6aO2S6gO2Q1}Q4OQ4QQ1`Q6HO2Q6gO3dQ4SQ1}Q37Q4TQ6aO1Q4RO3dQ36Q4WQ3}Q4VQ2AQ4UQ10Q6cQ1vO4O2S6hO2Q1}Q4WQ4YQ6aO1Q6hO3dQ4ZQ1;Q1;Q4[Q1{Q1~Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q4:Q4IQ3|O4Q4]Q48O4Q6KQ3{Q1;Q5`Q3}Q1;Q4vO2Q4<O4O4Q47Q3{Q1;Q3{Q1;Q6NQ3}Q1;fmO2S6iQ43O4Q5^Q3{Q1;Q4_Q4BQ41O4O4O4S6jQ2<Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q3|Q40Q3|O4Q3}Q1;Q4tO2Q4GO4S6kQ60Q65O4Q3}Q1;Q4sO2S6lQ3{Q1;Q3{Q1;Q62Q3}Q1;Q21Q1:Q1afoQ1qO2O2O2Q4CO4Q57Q6LO4S6mO4O4fJQ6ffIQ2<fHQ2=Q1`O1O7O2pB012AQ6UQ6Tf0O5Q3eQ1`Q6YQ6efIQ6ffHQ2<fGQ2=Q1`O1Q3[Q1BQ1KQ1?Q1?Q13Q13Q13Q1?Q13Q13Q13Q13Q1?Q13Q1?Q1?Q13Q13Q1?Q13Q13Q13Q2BO1O1O1O1O1S6nO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S6oQ3\Q1BQ6oO2O3S6pg01`PS6qg01a<S6rQ3[Q1AQ1LQ3\Q1AQ1KQ6nO1O2O3Q3[Q1AQ5VQ3\Q1AQ5VO2O3Q3[Q4oQ6EQ3\Q4oQ6EO2O3S6sO4S6tQ1vQ1~Q6efIQ21Q1:Q1KQ13Q13Q13Q13Q13Q2QO1S6uO1S6vO1O1O1O1S6wO2S6xfHQ2<g01ahS6yfGg01blS6zQ1aQ3fg01dLS6{Q1iO1S6|O2S6}O1g01dlS6~Q3kO1O3S70Q2=Q1`O1O7S71Q36Q4OQ3}Q1CQ6pO2S72O2Q1}Q4OQ4QQ1`Q6fO2Q72O3dQ4SQ1}Q37Q4TQ6pO1Q4RO3dQ36Q4WQ3}Q4VQ2AQ4UQ10Q6tQ1vO4O2S73O2Q1}Q4WQ4YQ6pO1Q73O3dg01fMS74Q1`Q2=Q1`O1fGg01h@S75Q1:Q3gQ4mQ4oQ1:Q6sO3O3S76Q1ig01heS77Q1iQ3XQ1:Q3kO2O2Q70Q1EQ4[Q2?g01ibS78Q1EO2S79Q2AQ78Q1Eg01jKS7:Q3{Q1;Q6jQ2<Q3{Q1;Q3{Q1;Q6kQ60Q3{Q1;Q5:Q6dQ4JO4O4Q6lQ6mO4O4fJQ75Q1:Q6fQ21Q1:Q1vO2S7;O3fIQ2<O5f0O4O2i2B1xpB012BQ4[Q1{Q71O2S7<g01k4S7=Q1`fGQ3fQ1dQ1eQ3jQ1dQ1eQ3AQ3lO3O3S7>Q1iQ3AQ76Q3kfBQ36Q1DQ1eO1Q3}Q1eQ3AO2O2Q36g01lgS7?Q1iO2S7@g01mFS7AQ76Q1afoQ1bQ13Q4eO1O1S7BO2S7CQ6}g01o6S7DQ1;Q76Q21Q1:Q1aQ3fQ6EO2S7EO2S7FQ21Q1:Q7CO2Q7DQ1;Q76Q21Q1:Q1aQ3XQ1:Q3gO2Q6EO2O2Q7Fg01oTS7GQ3gQ4oQ6sO3Q5DQ3fQ6EO2O6g021CQ10Q1;Q21Q1:O1Q7EQ1afoQ1aQ1cQ6EO2O2S7HQ2cQ10Q7HQ7Eg021`foQ1cQ6EO3O4O6O6g022CfoQ7BQ1cQ1iQ36Q10Q7BO2O5O5O<g023lS7IQ7<O1O;g025VS7JQ1<Q1eO1Q7>O2Q1<Q1eO1Q36Q10Q1\O2S7Kg027<S7LQ1<Q1eO1Q4rf0Q6{g028`f0O1O1S7MQ1\O5g02:JS7NQ1`fIQ5If1fDO5g02<7S7OQ1FQ1GQ1HQ5IO2Q1GQ1aQ5IQ6{Q1gQ1gQ1gQ1gQ1gQ1gQ1gQ1gQ1gQ1gQ1gQ1gQ1gQ1gQ1gQ1gQ1gQ1gQ1gQ1gQ1gQ1gQ1gQ1gQ1gQ1gQ1gQ1gQ1gQ1gQ1gQ1gQ1gQ1gQ1gQ1gQ1gQ1gQ1gQ1gQ1iO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S7PO1S7QO2Q1NO2O2O1f0Q1FQ1GQ1HQ5lO2Q1GQ1aQ5lQ7QO2Q1NO2O2S7ReQ7Rg02=ZS7SQ1`fKQ6zQ1aQ6=Q6|O2O1S7TQ6?fCg02?MS7Ug02?iS7VQ1`fKQ6=f3Q1iQ5pg02AYS7WQ6?O1fFQ36Q1DQ1eO1Q3}Q1eQ5pO2O2Q36Q7?Q7WQ5pO1O2O:O7Q1oQ1`Q6yfKQ7Tg02C>S7XQ6?O1O3O2g02DdS7YQ1`fLQ6Vf4Q1iQ6>Q6WfGQ36Q1DQ1eO1Q3}Q1eQ6>O2O2Q7@Q7UO;Q1_Q1`Q6yfLQ6zQ1aQ6VQ6|O2O1Q7XQ6WO1O3Q6Vg02FQS7Zf4Q1iQ6WO3O4Q7JQ1<Q1eO1Q7Zf5Q1iQ1jQ21Q1:Q1aQ2NfsQ1KQ14O1O2Q2PO2O2O1O3O2Q1<Q1eO1Q7KQ7LQ1<Q1eO1Q1afvQ1cO2f0Q7MQ1\O5Q7Ug02H9S7[Q1afwQ1cO2Q1\Q6EO3S7\eQ7\Q36Q10Q6{g02I\S7]Q1=Q7XQ1jQ21Q1:Q1aQ2NfvQ1KQ14O1O2Q2PO2O2O1O1O2O1S7^O2Q1}Q10Q7^Q6EO3g02J<S7_Q1afyQ1cO2S7`Q7QQ6EQ6Ef6Q39O6Q1GQ1HQ1aQ7`Q6|O2O2S7aeQ7ag02KkS7bQ1afzQ1cO2S7cQ7QQ6EQ6Ef7Q39O6Q1GQ1aQ1aQ7cQ6|O2Q6EO2Q1NO2S7deQ7dQ7JQ1<Q1eO1Q1dQ1eQ1jfVO1Q1kQ1eO1O3O2Q1<Q1eO1Q36Q10Q6EO2S7eQ7LQ1<Q1eO1Q2Ff0Q7MQ6EO5S7fg02MZS7gQ1GQ1aQ1aQ1af}Q1cO2S7hQ6|O2S7iQ6EO2S7jQ1NO2Q1GQ1aQ1aQ7hQ6EO2Q6EO2Q1NO2S7kg02NAS7lQ10Q10Q1GQ10f0pB012BQ1GQ10Q10g02NfQ1Gf1f0O2O1i2C1ypB012CpB012BS7mQ7jQ1aQ1aQ7hQ10f0pB012BQ6EO1S7nO2S7oQ6EO2g02ODS7pQ10Q10Q10Q10Q10Q10Q1aQ10f0pB012BQ10f0pB012BQ10f0pB012BQ1aQ10Q10Q36Q10g02OjQ10Q10g02PMQ1af1f0O2O4O2i2D1mpB012Di2E1npB012ES7qQ7iQ7oQ7pQ10Q10Q10Q10Q10Q10Q1aQ10f0pB012BQ10f0pB012BQ10f0pB012BQ1aQ7qQ7hQ7hQ36Q10Q7hO2Q6|Q7ng02Q1S7rQ7?Q10Q10Q10Q6{Q6{Q10f0pB012BQ10f0pB012BQ7?Q36Q10Q6{f0O1O2pB012BS7sQ1iQ6EQ7eO<S7tOBQ6EQ6EQ7eOBQ1NQ1NQ36Q10Q1NO2Q1}Q10Q1NQ1NO3eS7uO<f2O4Q7kQ7gQ1GQ1HQ1aQ1af~Q1cO2S7vQ6|O2S7wO2Q1GQ1HQ1aQ7vQ6EO2O2S7xQ7lQ10Q10Q1GQ10f0pB012BQ1GQ7mQ1HQ1HQ3;Q7wQ1aQ7vQ7nO2Q7pQ10Q10Q10Q10Q10Q10Q1aQ10f0pB012BQ10f0pB012BQ10f0pB012BQ1aQ7qQ7vQ7vQ36Q10Q7vO2Q6|Q7nQ7tOBO<f4O4Q7xQ7gQ1FQ1GQ1HQ1ap+01@Q1cO2S7yO2S7zQ1GQ1aQ7yQ7QO2S7{Q1NO2S7|O2Q1FQ7zQ1GQ1aQ7yQ1\O2Q1NO2O2S7}g02QVS7~Q7zQ7|Q7zQ1GQ1aQ7yQ10f0pB012BQ1\O1S80O2S81Q1NO2g02R?S82Q7zQ7zQ36p-0Q7zO2Q1}p-0Q7zQ7zO3eO3Q7lQ10Q10Q1GQ10f0pB012BQ1GQ7mQ7{Q81Q7pQ10Q10Q10Q10Q10Q10Q1aQ10f0pB012BQ10f0pB012BQ10f0pB012BQ1aQ7qQ7yQ7yQ36Q10Q7yO2Q7QQ80Q7rQ7?Q10Q10Q10Q6{Q6{Q10f0pB012BQ10f0pB012BQ7sQ7PQ1\Q7KO<S83OBQ1NQ1NQ7uO<O6f<O4Q7}g02ReS84Q7]Q1=Q7XQ1jQ21Q1:Q1aQ2Nf~Q1KQ14O1O2Q2PO2O2O1O1O2S85O1Q1GQ1HQ6{Q85O1O2Q2mQ2nQ2oQ2pg02SJS86Q1ap+01CQ1qO2S87Q1rO2Q1GQ1HQ87O2Q1GQ1HQ1rO2S88Q1GQ1HQ1pQ1ap+01EQ1qO2S89Q1rO2S8:O2S8;pB1000pB1000g02T;S8<Q1ap+01DQ1qO2Q1rO2g02T\Q1}Q10Q1rQ1HO3O1S8=Q1}Q10Q89Q1ag02U5S8>Q1rg02URS8?Q89Q1rO2O2Q8:O2O3pB1000g02UoS8@Q89Q1rQ36g02VVg02W<O2Q1IQ1HQ1rO2eS8AO3Q1FQ8;Q1IQ8:Q1rO2O2Q7Ug02WbS8BQ1ap+01FQ1qO2Q1rO2S8CeQ8Cp-0Q10Q1kQ2qO1Q1<Q2qO1Q3NQ2sQ10O1Q3OQ2uQ10O1Q2vQ2wQ2wQ2xQ3TQ2;Q2wO1g02YOS8DQ2uQ10O1Q2vQ2wQ2wQ2xQ2yQ2uQ10O1Q2vQ2wQ2wQ2xQ2zQ10Q3UQ10Q2{Q10Q2FO2S8EQ2{Q10Q6EO2S8FO3S8GQ2}Q3VO4Q30O7S8Hg02Z3S8IQ2uQ10O1Q2vQ2wQ2wQ2xf3O6S8JO7O8Q35Q3:pB2126pB2127pB2128pB012?i2F4__p1pB012Fp-0Q10Q1GQ1WQ1Xf0Q1\O2S8KO2S8LQ1uQ1GQ1aQ2FQ6EO2S8MQ1af1Q1cO2S8NO2S8Of2O2pB1000pB112?pB112Ff0Q1GQ1aQ1ap+01IQ1cO2S8PQ1\O2Q2FO2p+01If]O3pB2129Q1uQ1GQ8MQ1ap+01HQ1cO2S8QO2Q1GQ1aQ8QQ1\O2Q2FO2O2ei2G2H1pB212Gi2H2H0pB212Hi2I1HpB212IpB212:pB212;pB212<i2J4cstrpB212Ji2K3HB0pB212Ki2L6Ha_st0pB212Li2M6Hl_st0pB212MQ1uQ1GQ8MQ7hO2Q1GQ1aQ7hQ1\O2Q2FO2O2eg02ZWS8RQ7hQ1\Q2FQ6EO4S8SeQ8Sg02\9S8TQ1`fVQ7wQ7XQ1jQ21Q1:Q1aQ2Nf|Q1KQ14O1O2Q2PO2O2O1O1S8UQ6EQ2Ff2Q6Ef5f4f3f1fOg02]gS8VQ7vQ1\Q2FQ6EQ6EQ6Ef0Q39O8O>Q1_Q1`Q6yfVQ6zQ7wO1Q8UO3Q2Ff2O4Q7JQ1<Q1eO1Q1dQ1eQ1jf[O1Q1kQ1eO1O3O2Q1<Q1eO1Q7eQ7LQ1<Q1eO1Q2If0Q7MQ6EO5S8WQ7gQ1GQ1aQ1aQ1ap+01BQ1cO2S8XQ6|O2S8YQ6EO2S8ZQ1NO2Q1GQ1aQ1aQ8XQ6EO2Q6EO2Q1NO2S8[Q7lQ10Q10Q1GQ10f0pB012BQ1GQ7mQ8ZQ1aQ1aQ8XQ7nO2S8\Q6EO2Q7pQ10Q10Q10Q10Q10Q10Q1aQ10f0pB012BQ10f0pB012BQ10f0pB012BQ1aQ7qQ8YQ8\Q7pQ10Q10Q10Q10Q10Q10Q1aQ10f0pB012BQ10f0pB012BQ10f0pB012BQ1aQ7qQ8XQ8XQ36Q10Q8XO2Q6|Q7nQ7tOBQ6EQ6EQ7eOBQ1NQ1NQ7uO<f6O4Q8[Q7gQ1GQ1HQ1aQ1ap+01CQ1cO2S8]Q6|O2S8^O2Q1GQ1HQ1aQ8]Q6EO2O2S8_Q7lQ10Q10Q1GQ10f0pB012BQ1GQ7mQ1HQ1HQ3;Q8^Q1aQ8]Q7nO2Q7pQ10Q10Q10Q10Q10Q10Q1aQ10f0pB012BQ10f0pB012BQ10f0pB012BQ1aQ7qQ8]Q8]Q36Q10Q8]O2Q6|Q7nQ7tOBO<f8O4Q8_Q7gQ1FQ1GQ1HQ1ap+01DQ1cO2S8`O2S8aQ1GQ1aQ8`Q7QO2S8bQ1NO2S8cO2Q1FQ8aQ1GQ1aQ8`Q1\O2Q1NO2O2S8dQ7~Q8aQ8cQ8aQ1GQ1aQ8`Q80O2S8eQ1NO2Q82Q8aQ8aQ36p-0Q8aO2Q1}p-0Q8aQ8aO3eO3Q7lQ10Q10Q1GQ10f0pB012BQ1GQ7mQ8bQ8eQ7pQ10Q10Q10Q10Q10Q10Q1aQ10f0pB012BQ10f0pB012BQ10f0pB012BQ1aQ7qQ8`Q8`Q36Q10Q8`O2S8fQ7QQ80Q83OBQ1NQ1NQ7uO<O6f@O4Q8dQ84Q7]Q1=Q7XQ1jQ21Q1:Q1aQ2Np+01CQ1KQ14O1O2Q2PO2O2O1O1S8gO2S8hO1Q1GQ1HQ6{Q8hO1O2Q2mQ2nQ2oQ2pQ86Q1ap+01GQ1qO2S8iQ1rO2Q1GQ1HQ8iO2Q88Q1GQ1HQ1pQ1ap+01IQ1qO2S8jQ1rO2S8kO2S8lpB1000pB1000Q8<Q1ap+01HQ1qO2S8mQ1rO2Q8=Q1}Q10Q8jQ1aQ8>Q1rQ8?Q8jQ1rO2O2Q8kO2O3pB1000Q8@Q8jQ1rQ8AO3Q1FQ8lQ1IQ8kQ1rO2O2Q7UQ8BQ1ap+01JQ1qO2S8nQ1rO2S8oeQ8op-0Q10Q1kQ2qO1Q1<Q2qO1Q3NQ2sQ10O1Q3OQ2uQ10O1Q2vQ2wQ2wQ2xQ3TQ2;Q2wO1Q8DQ2uQ10O1Q2vQ2wQ2wQ2xQ2yQ2uQ10O1Q2vQ2wQ2wQ2xQ2zQ10Q3UQ10Q2{Q10Q2IO2S8pQ8FO3S8qQ2}Q3VO4Q30O7S8rQ8JO7O8Q35Q3:pB2126pB2127pB2128pB012?pB012Fp-0Q10Q8LQ1uQ1GQ1aQ2IQ6EO2S8sQ8NO2S8tf2O2pB1000pB112?pB112Ff0Q1GQ1aQ1ap+01MQ1cO2S8uQ1\O2Q2IO2p+01MfaO3pB2129Q1uQ1GQ8sQ1ap+01LQ1cO2S8vO2Q1GQ1aQ8vQ1\O2Q2IO2O2epB212GpB212HpB212IpB212:pB212;pB212<pB212JpB212KpB212LpB212MQ1uQ1GQ8sQ8XO2Q1GQ1aQ8XQ1\O2Q2IO2O2eQ8RQ8XQ1\Q2IQ6EO4S8weQ8wQ8TQ1`fZQ8^Q7XQ1jQ21Q1:Q1aQ2Np+01AQ1KQ14O1O2Q2PO2O2O1O1S8xQ6EQ2If2Q6Ef9f8f7f1fTQ8VQ8]Q1\Q2IQ6EQ6EQ6Ef0Q39O8O>Q1_Q1`Q6yfZQ6zQ8^O1Q8xO3Q2If2O4Q7gQ1GQ1aQ1aQ8`Q6|O2S8yQ6EO2S8zQ1NO2Q1GQ1aQ1aQ8`Q6EO2Q6EO2Q1NO2S8{Q7lQ10Q10Q1GQ10f0pB012BQ1GQ7mQ8zQ1aQ1aQ8`Q7nO2S8|Q6EO2Q7pQ10Q10Q10Q10Q10Q10Q1aQ10f0pB012BQ10f0pB012BQ10f0pB012BQ1aQ7qQ8yQ8|Q7pQ10Q10Q10Q10Q10Q10Q1aQ10f0pB012BQ10f0pB012BQ10f0pB012BQ1aQ7qQ8`Q8`Q8fQ6|Q7nQ7tOBQ6EQ6EQ7eOBQ1NQ1NQ7uO<f8O4Q8{Q7gQ1GQ1HQ1aQ1ap+01EQ1cO2S8}Q6|O2S8~O2Q1GQ1HQ1aQ8}Q6EO2O2S90Q7lQ10Q10Q1GQ10f0pB012BQ1GQ7mQ1HQ1HQ3;Q8~Q1aQ8}Q7nO2Q7pQ10Q10Q10Q10Q10Q10Q1aQ10f0pB012BQ10f0pB012BQ10f0pB012BQ1aQ7qQ8}Q8}Q36Q10Q8}O2Q6|Q7nQ7tOBO<f:O4Q90Q7gQ1FQ1GQ1HQ1ap+01FQ1cO2S91O2S92Q1GQ1aQ91Q7QO2S93Q1NO2S94O2Q1FQ92Q1GQ1aQ91Q1\O2Q1NO2O2S95Q7~Q92Q94Q92Q1GQ1aQ91Q80O2S96Q1NO2Q82Q92Q92Q36p-0Q92O2Q1}p-0Q92Q92O3eO3Q7lQ10Q10Q1GQ10f0pB012BQ1GQ7mQ93Q96Q7pQ10Q10Q10Q10Q10Q10Q1aQ10f0pB012BQ10f0pB012BQ10f0pB012BQ1aQ7qQ91Q91Q36Q10Q91O2Q7QQ80Q83OBQ1NQ1NQ7uO<O6fBO4Q95Q84Q7]Q1=Q7XQ1jQ21Q1:Q1aQ2Np+01EQ1KQ14O1O2Q2PO2O2O1O1S97O2S98O1Q1GQ1HQ6{Q98O1O2Q2mQ2nQ2oQ2pQ86Q8jQ1rO2Q1GQ1HQ8jO2Q88Q1GQ1HQ1pQ1ap+01KQ1qO2S99Q1rO2S9:O2S9;pB1000pB1000Q8<Q8nQ1rO2Q8=Q1}Q10Q99Q1aQ8>Q1rQ8?Q99Q1rO2O2Q9:O2O3pB1000Q8@Q99Q1rQ8AO3Q1FQ9;Q1IQ9:Q1rO2O2Q7UQ8BQ1ap+01LQ1qO2S9<Q1rO2S9=eQ9=p-0Q10Q1kQ2qO1Q1<Q2qO1Q3NQ2sQ10O1Q8DQ2uQ10O1Q2vQ2wQ2wQ2xQ2tQ2uQ10O1Q2vQ2wQ2wQ2xQ2yQ2uQ10O1Q2vQ2wQ2wQ2xQ2zQ10Q3SQ2}Q3VO4Q30O7Q2yQ2uQ10O1Q2vQ2wQ2wQ2xQ2zQ10Q3UQ10Q3VQ3RO3Q2}Q3QO4Q30O7O7Q8JO7Q35Q3:pB2126pB2127pB2128pB012?pB012Fp-0Q10Q1uQ1FQ1GQ8KQ1af0Q1cO2S9>O2Q1GQ1aQ9>Q1\O2f0O2O2f1O2pB112?pB112Ff0Q1uQ1FQ1GQ2FQ1ap+01OQ1cO2S9?O2Q1GQ1aQ9?Q1\O2S9@Q2GO2O2Q1uQ1FQ1GQ2IQ9?O2Q1GQ9@Q2JO2O2g02_OS9AO2O2p+01OO2pB2129Q1uQ1FQ1GQ1Xp+01NQ1\O2Q1ap+01NQ1cO2S9BO2Q1GQ1aQ9BQ1\O2S9Cp+01NO2O2Q1uQ1FQ1GQ2FQ9BO2Q1GQ9CQ2GO2O2Q1uQ1FQ1GQ2IQ9BO2Q1GQ9CQ2JO2O2Q9AO2O2O2epB212GpB212HpB212IpB212:pB212;pB212<pB212JpB212KpB212LpB212Mg02_lS9DQ1dQ2@Q2AQ10Q10Q1Xp+01DQ1\O2p+01DO4Q2KO3S9EQ8`Q1\O3eg02aRS9FQ9EQ8`Q1\O3S9GeQ9Gg02c4S9HQ1dQ2@Q2AQ10Q10Q1Xp+01EQ1\O2p+01EO4Q2KO3S9If\f\Q8~Q8gQ6Ef;f:f9fNg02deS9JQ9IQ8}Q1\Q6EQ6Ef0Q39O7O;Q2>Q9If\Q6yf\Q6zQ8~O1Q8gO3O3g02fMS9KQ1`f]f]Q6zQ1aQ91Q6|O2O1S9LQ7XQ1jQ21Q1:Q1aQ2Np+01DQ1KQ14O1O2Q2PO2O2O1O1S9MfNO6Q2LQ1`f]Q6yf]Q9LQ9MO3O3Q6yf^Q6zQ1aQ1ap+01GQ1cO2Q6|O2O1Q97O3Q1EQ3eQ1`Q1{Q1uQ1FQ1uQ1Ip+01HQ1vO2Q1IQ1wp+01HO2O2Q1|Q1EQ1EQ1|Q1;Q1;Q1|Q1;Q1;Q1|Q1;Q1;Q1FQ1}Q1{f4Q1~Q20Q26Q21Q1:Q8uO2p+01Ip+01Hp+01Gp+01Fp+01EQ21Q1:p+01LO2p+01Jf2f1f0p+01Bp+01Ap+01@f~f}f|f{fzfyfxfwfvfuftfsfrfqfpfoOOffQ2:feQ2<f3Q2=Q1`O1O7O3Q1FQ2>Q1dQ2@Q2AQ10Q10Q1Xp+01MQ1\O2p+01MO4Q2KO3fdf3O3Q1FQ2LQ1`fdf3O3Q1FQ2MQ1_Q1`f3Q8uQ1dQ1eQ1fQ1ifnO2Q1dQ1eQ1jQ21Q1:Q1aQ2Np+01KQ1KQ14O1O2Q2PO2O2O1Q1dQ1eQ1jflO1Q1dQ1eQ1jfkO1Q1dQ1eQ1jfjO1Q3IO3O3O3O3O3O4O2O2O2O2pB0120O2pB0121O2pB0122O2pB0123O2O2Q1FQ1FQ1GQ1vp+01HO2Q1Gp+01HQ1wO2O2Q1|Q1EQ1EQ1|Q1;Q1;Q1FQ1}Q1{f2Q1~Q20Q2TQ21Q1:Q1ap+01KQ1cO2S9NO2p+01Gp+01Fp+01Ep+01Dp+01CQ21Q1:p+01JO2S9Op+01HQ2XQ21Q1:Q1aQ2Np+01IQ1KQ14O1O2Q2PO2O2S9Pf0p+01@f~f}f|f{fzfyfxfwfvfuftfsfrfqfpfofnfmOOfdQ2^fcQ2<f1Q2=Q1`O1O7O3Q1FQ2>Q1dQ2@Q2AQ10Q10Q1Xp+01KQ1\O2p+01KO4Q2KO3fbf1O3Q1FQ2LQ1`fbf1O3Q1FQ2`Q1FQ1_Q1`f1Q9NQ1dQ1eQ1fQ1iflO2Q1dQ1eQ1jQ9PO1Q1dQ1eQ1jfjO1Q1dQ1eQ1jfiO1Q1dQ1eQ1jfhO1Q1dQ1eQ1jfgO1Q1kQ1eO1O3O3O3O3O3O3O4Q1FQ1_Q1`f1Q2IQ1dQ1eQ1jp+01HO1Q1kQ1eO1O3O4Q1_Q1`f1Q2FQ1dQ1eQ1jQ9OO1Q1kQ1eO1O3O4O2O2O2O2O2O2pB0120O2pB0123O2O2O2pB0124Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q3|Q5^Q3|O4Q3}Q1;fzO2S9QQ3|O4Q3}Q1;p+01@O2S9RQ3{Q1;Q3|Q3}Q1;frO2Q3|O4S9SO4Q3}Q1;p+01DO2S9TQ3{Q1;Q3{Q1;Q3|Q3}Q1;fvO2Q3|O4S9UQ3}Q1;Q21Q1:Q1aQ2Np+01FQ1KQ14O1O2Q2PO2O2O2Q3{Q1;Q3|Q3}Q1;fnO2Q3|O4S9VO4O4Q47Q3{Q1;Q3{Q1;Q3{Q1;Q3|Q3}Q1;fxO2Q3|O4S9WQ3}Q1;p+01EO2S9XQ3{Q1;Q3|Q3}Q1;fpO2Q3|O4S9YO4Q3}Q1;p+01BO2S9ZQ3{Q1;Q3{Q1;Q3|Q3}Q1;ftO2Q3|O4S9[Q3}Q1;f|O2S9\Q3{Q1;Q3|Q6KQ3|O4O4S9]O4O4Q2<Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q3|Q3}Q1;fyO2Q3|O4S9^Q3}Q1;Q21Q1:p+01GO2O2Q3{Q1;Q3|Q3}Q1;fqO2Q3|O4S9_O4Q3}Q1;p+01CO2S9`Q3{Q1;Q3{Q1;Q3|Q3}Q1;fuO2Q3|O4S9aQ6dQ3{Q1;Q3|Q6iQ3|O4S9bO4O4Q3}Q1;Q21Q1:Q8QO2O2Q3{Q1;Q3{Q1;Q3{Q1;Q3|Q3}Q1;fwO2Q3|O4S9cQ3}Q1;Q21Q1:Q8iO2S9dO2Q3{Q1;Q3|Q3}Q1;foO2Q3|O4S9eO4Q3}Q1;p+01AO2S9fQ3{Q1;Q3{Q1;Q3|Q3}Q1;fsO2Q3|O4S9gQ3}Q1;f{O2S9hQ3{Q1;Q3|Q60Q3|O4S9iO4O4O4O4S9jfaQ6xf`Q2<f0Q2=Q1`O1Q3[Q1BQ1KQ1?Q1?Q13Q13Q13Q1?Q1?Q13Q13Q13Q1?Q13Q13Q1?Q1?Q13Q1?Q13Q1?Q6^O1O1O1O1S9kO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S9lQ3\Q1BQ9lO2O3S9mg02h8g02hdQ3[Q1AQ3yQ3\Q1AQ1KQ9kO1O2O3Q6bQ3[Q12Q6[O1S9nQ1KQ13Q13Q13Q6[O1S9oO1O1O1S9pQ3\Q9nQ9pO2O3S9qO4S9rQ1vQ1~Q9jfaQ37Q1;g02iVS9sQ1:Q9dQ6TO3S9tQ2:Q21Q1:Q1KQ13Q13Q1?Q6vO1O1O1O1S9uO2S9vn0100000020000S9wf`Q2<f0Q2=Q1`O1O7Q36Q4OQ3}Q1CQ9mO2S9xO2Q1}Q4OQ4QQ1`Q6xO2Q9xO3dQ4SQ1}Q37Q4TQ9mO1Q4RO3dQ36Q4WQ3}Q4VQ2AQ4UQ10Q9rQ1vO4O2S9yO2Q1}Q4WQ4YQ9mO1Q9yO3dg02jCS9zQ1;Q4[Q1{Q1~Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q9iQ9hQ3|O4Q9fQ9gO4Q9XQ3{Q1;Q9cQ3}Q1;Q21Q1:Q1aQ2Np+01GQ1KQ14O1O2Q2PO2O2O2Q9eO4O4Q47Q3{Q1;Q3{Q1;Q9^Q3}Q1;p+01FO2S9{Q9_O4Q9`Q3{Q1;Q9aQ3}Q1;f}O2S9|Q9bO4O4O4Q2<Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q3|Q9QQ3|O4S9}Q3}Q1;Q21Q1:p+01HO2O2Q9SO4Q9TQ3{Q1;Q9UQ6dQ9VO4O4Q3}Q1;Q21Q1:Q8PO2O2Q3{Q1;Q3{Q1;Q9WQ3}Q1;Q21Q1:Q8mO2S9~O2Q9YO4Q9ZQ9]O4O4O4fbf0faQ2<f1Q2=Q1`O1O7O2pB012CQ37Q1;Q9tQ75Q1:Q6xQ4mQ9nQ1:Q9qO3O3Q75Q1:Q6xQ7;O3n0100000020101Q9wg02knQ9tQ6wQ29Q9uQ1vQ9nQ9qQ36Q10Q29O2Q36Q10Q9uO2O9O4Q9tQ37Q36Q37f0O2Q1}Q37Q9sQ1:Q9~Q6TO3f0O3Q37Q1}Q37Q9sQ1:Q21Q1:Q8nO2Q6TO3f0O3Q1zQ1`Q1{Q1uQ1FQ1uQ1Ip+01LQ1vO2Q1IQ1wp+01LO2O2Q1|Q1EQ1EQ1|Q1;Q1;Q1|Q1;Q1;Q1|Q1;Q1;Q1FQ1}Q1{f4Q1~Q20Q26Q21Q1:Q1ap+01QQ1cO2S:0O2S:1p+01Mp+01Lp+01Kp+01Jp+01IQ21Q1:p+01PO2S:2p+01Nf2f1f0p+01Fp+01Ep+01Dp+01Cp+01Bp+01Ap+01@f~f}f|f{fzfyfxfwfvfuftfsOOfjQ2:fiQ2<f3Q2=Q1`O1O7O3Q1FQ2>Q1dQ2@Q2AQ10Q10Q1Xp+01QQ1\O2p+01QO4Q2KO3S:3fhf3O3Q1FQ2LQ1`fhf3O3Q1FQ2MQ1_Q1`f3Q:0Q1dQ1eQ1fQ1ifrO2Q1dQ1eQ1jQ21Q1:Q1aQ2Np+01OQ1KQ14O1O2Q2PO2O2S:4O1Q1dQ1eQ1jfpO1Q1dQ1eQ1jfoO1Q1dQ1eQ1jfnO1Q5sO3O3O3O3O3S:5O4O2O2O2O2pB0120O2pB0121O2pB0122O2pB0123O2O2Q1FQ1FQ1GQ1vp+01LO2Q1Gp+01LQ1wO2O2Q1|Q1EQ1EQ1|Q1;Q1;Q1FQ1}Q1{f2Q1~Q20Q2TQ21Q1:Q9?O2p+01Kp+01Jp+01Ip+01Hp+01GQ21Q1:p+01NO2S:6p+01LQ2XQ21Q1:Q1aQ2Np+01MQ1KQ14O1O2Q2PO2O2S:7f0p+01Dp+01Cp+01Bp+01Ap+01@f~f}f|f{fzfyfxfwfvfuftfsfrfqOOfhQ2^fgQ2<f1Q2=Q1`O1O7O3Q1FQ2>Q1dQ2@Q2AQ10Q10Q1Xp+01OQ1\O2p+01OO4Q2KO3fff1O3Q1FQ2LQ1`fff1O3Q1FQ2`Q1FQ1_Q1`f1Q9?Q1dQ1eQ1fQ1ifpO2Q1dQ1eQ1jQ:7O1Q1dQ1eQ1jfnO1Q1dQ1eQ1jfmO1Q1dQ1eQ1jflO1Q4xO3O3O3O3O3O4Q1FQ1_Q1`f1Q2IQ1dQ1eQ1jp+01LO1Q1kQ1eO1O3O4Q1_Q1`f1Q2FQ1dQ1eQ1jQ:6O1Q1kQ1eO1O3O4O2O2O2O2O2O2pB0120O2pB0123O2O2O2pB0124Q1~Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q9VQ3}Q1;f~O2S:8Q3|O4Q9TQ9UO4Q3}Q1;p+01HO2S:9Q3{Q1;Q9}Q3}Q1;Q21Q1:Q1aQ2Np+01JQ1KQ14O1O2Q2PO2O2O2Q9SO4O4Q47Q3{Q1;Q3{Q1;Q3{Q1;Q3|Q9\Q3|O4S::Q3}Q1;p+01IO2S:;Q9[O4Q9{Q3{Q1;Q9WQ9fQ9YO4O4O4Q2<Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q3|Q9|Q3|O4S:<Q3}Q1;Q21Q1:p+01KO2O2Q9aO4Q3}Q1;p+01GO2S:=Q3{Q1;Q9^Q6dQ9_O4O4Q3}Q1;Q21Q1:Q8vO2O2Q3{Q1;Q3{Q1;Q3{Q1;Q3|Q9hQ3|O4S:>Q3}Q1;Q21Q1:Q99O2S:?O2Q9gO4Q9XQ3{Q1;Q9cQ9RQ9eO4O4O4O4feQ37Q1;f1Q2:Q9vn0100000020000fdQ2<f4Q2=Q1`O1O7O3i2N1KpB112Nf1Q1}Q37Q9sQ1:Q21Q1:Q8jO2Q6TO3S:@Q38O3Q36Q10Q1tO2Q1}Q10Q1tQ3XQ1:Q6TO2S:AO3S:BdS:CQ:BQ3YQ10Q:AQ10Q1}Q37g02m]S:DQ3XQ1:Q21Q1:Q9<O2O2S:Ef0O2S:FQ38O3pB012@f1Q1tf0O6Q1}Q37Q:DQ3XQ1:Q:?O2Q1tO2S:GQ38O3Q3<Q10Q:EQ10Q1}Q37Q:Df0Q1tO2S:HQ38O3pB012@f0Q1pQ9<Q1NO2S:Ig02n:Q9<O1S:JO6Q1}Q37Q:DQ:IQ1tO2S:KQ38O3Q10Q10Q1FQ1}Q37Q:Df1f0O2S:LQ38O3Q1If2f1O2pB1000S:MQ1If1f0O2Q1}Q37Q:Df2f1O2S:NQ38O3S:OpB1000Q:OQ1If3f2O2pB1000g02olf1f0O2f1n2001000000120000000pB012DpB012EQ10Q10Q:MpB112DpB112Ef0Q1pQ1ap+01NQ1qO2Q1rO2S:PQ1tf1O3S:QQ1IQ:PQ1tO2g030LS:RQ1`Q1{Q1uQ1FQ1uQ1Ip+01PQ1vO2S:SQ1IQ1wp+01PO2O2Q1|Q1EQ1EQ1|Q1;Q1;Q1|Q1;Q1;Q1|Q1;Q1;Q1FQ1}Q1{f4Q1~Q20Q26Q21Q1:Q1ap+01UQ1cO2S:TO2S:Up+01Qp+01Pp+01Op+01Np+01MQ21Q1:p+01TO2S:Vp+01Rf2f1f0p+01Jp+01Ip+01Hp+01Gp+01Fp+01Ep+01Dp+01Cp+01Bp+01Ap+01@f~f}f|f{fzfyfxfwOOfnQ2:fmQ2<f3Q2=Q1`O1O7O3Q1FQ2>Q1dQ2@Q2AQ10Q10Q1Xp+01UQ1\O2p+01UO4Q2KO3S:Wflf3O3Q1FQ2LQ1`flf3O3Q1FQ2MQ1_Q1`f3Q:TQ1dQ1eQ1fQ1ifvO2Q1dQ1eQ1jQ21Q1:Q1aQ2Np+01SQ1KQ14O1O2Q2PO2O2S:XO1Q1dQ1eQ1jftO1Q1dQ1eQ1jfsO1Q1dQ1eQ1jfrO1Q1dQ1eQ1jfqO1Q1kQ1eO1O3O3O3O3O3O3S:YO4O2O2O2O2pB0120O2pB0121O2pB0122O2pB0123O2O2Q1FQ1FQ1GQ1vp+01PO2S:ZQ1Gp+01PQ1wO2O2Q1|Q1EQ1EQ1|Q1;Q1;Q1FQ1}Q1{f2Q1~Q20Q2TQ21Q1:Q1ap+01SQ1cO2S:[O2S:\p+01Op+01Np+01Mp+01Lp+01KQ21Q1:p+01RO2S:]p+01PQ2XQ21Q1:Q1aQ2Np+01QQ1KQ14O1O2Q2PO2O2S:^f0p+01Hp+01Gp+01Fp+01Ep+01Dp+01Cp+01Bp+01Ap+01@f~f}f|f{fzfyfxfwfvfuOOflQ2^fkQ2<f1Q2=Q1`O1O7O3Q1FQ2>Q1dQ2@Q2AQ10Q10Q1Xp+01SQ1\O2p+01SO4Q2KO3S:_fjf1O3Q1FQ2LQ1`fjf1O3Q1FQ2`Q1FQ1_Q1`f1Q:[Q1dQ1eQ1fQ1iftO2Q1dQ1eQ1jQ:^O1Q1dQ1eQ1jfrO1Q1dQ1eQ1jfqO1Q1dQ1eQ1jfpO1Q6XO3O3O3O3O3S:`O4Q1FQ1_Q1`f1Q2IQ1dQ1eQ1jp+01PO1Q1kQ1eO1O3O4Q1_Q1`f1Q2FQ1dQ1eQ1jQ:]O1Q1kQ1eO1O3O4O2O2O2O2O2O2pB0120O2pB0123O2O2O2pB0124Q1~Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q9SQ9`Q3|O4Q:9Q9}O4Q3}Q1;p+01LO2S:aQ3{Q1;Q3{Q1;Q3|Q:8Q3|O4S:bQ3}Q1;Q21Q1:Q1aQ2Np+01NQ1KQ14O1O2Q2PO2O2S:cO2Q9UO4O4Q47Q3{Q1;Q3{Q1;Q3{Q1;Q3|Q9fQ3|O4S:dQ3}Q1;p+01MO2S:eQ9WO4Q3}Q1;p+01JO2S:fQ3{Q1;Q::Q9XQ9[O4S:gO4O4Q2<Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q3|Q9ZQ3|O4S:hQ3}Q1;Q21Q1:p+01OO2S:iO2Q9^O4Q3}Q1;p+01KO2S:jQ3{Q1;Q:<Q6dQ9aO4O4Q3}Q1;Q21Q1:Q1ap+01PQ1cO2S:kO2S:lO2Q3{Q1;Q3{Q1;Q3{Q1;Q3|Q9RQ3|O4S:mQ3}Q1;Q21Q1:Q1ap+01OQ1qO2O2S:nO2Q9cO4Q:;Q3{Q1;Q:>Q9TQ9gO4O4O4O4fiQ2:fhQ2<f8Q2=Q1`O1O7S:og0323S:pQ1FQ1uQ1Ip+01OQ1vO2S:qQ1IQ1wp+01OO2O2S:rQ1|Q1EQ1EQ1|Q1;Q1;Q1|Q1;Q1;Q1|Q1;Q1;Q1FQ1}Q1{Q1~Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q9UQ:=Q3|O4Q:aQ:bO4Q3}Q1;p+01PO2S:sQ3{Q1;Q3{Q1;Q3|Q9`Q3|O4S:tQ3}Q1;Q21Q1:Q1aQ2Np+01RQ1KQ14O1O2Q2PO2O2S:uO2Q9}O4O4Q47Q3{Q1;Q3{Q1;Q3{Q1;Q3|Q9XQ3|O4S:vQ3}Q1;p+01QO2S:wQ::O4Q3}Q1;p+01NO2S:xQ3{Q1;Q:dQ:;Q9WO4O4O4Q2<Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q3|Q9{Q3|O4Q3}Q1;Q21Q1:p+01SO2S:yO2Q:<O4Q3}Q1;p+01OO2S:zQ3{Q1;Q:hQ6dQ9^O4O4Q3}Q1;Q21Q1:Q1ap+01TQ1cO2S:{O2S:|O2Q3{Q1;Q3{Q1;Q3{Q1;Q3|Q9TQ3|O4S:}Q3}Q1;Q21Q1:Q1ap+01SQ1qO2S:~O2O2Q:>O4Q:eQ3{Q1;Q:mQ:9Q9cO4S;0O4O4O4fmQ2:flQ2<f<Q2=Q1`O1O7Q1~Q20Q26Q:|p+01Pp+01Op+01Np+01Mp+01LQ:yp+01Qf2f1f0p+01Ip+01Hp+01Gp+01Fp+01Ep+01Dp+01Cp+01Bp+01Ap+01@f~f}f|f{fzfyfxfwfvOOfmQ2:flQ2<f3Q2=Q1`O1O7O3Q1FQ2>Q1dQ2@Q2AQ10Q10Q1Xp+01TQ1\O2p+01TO4Q2KO3fkf3O3Q1FQ2LQ1`fkf3O3Q1FQ2MQ1_Q1`f3Q:{Q1dQ1eQ1fQ1ifuO2Q1dQ1eQ1jQ:uO1Q1dQ1eQ1jfsO1Q1dQ1eQ1jfrO1Q1dQ1eQ1jfqO1Q1dQ1eQ1jfpO1Q1kQ1eO1O3O3O3O3O3O3O4O2O2O2O2pB0120O2pB0121O2pB0122O2pB0123S;1O2S;2O2Q1FQ1FQ1GQ1vp+01OO2S;3Q1Gp+01OQ1wO2O2S;4Q1|Q1EQ1EQ1|Q1;Q1;Q1FQ1}Q1{Q1~Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q9[Q9XQ3|O4Q:fQ::O4Q:xQ3{Q1;Q:dQ3}Q1;Q21Q1:Q1aQ2Np+01PQ1KQ14O1O2Q2PO2O2S;5O2Q9WO4O4Q47Q3{Q1;Q3{Q1;Q:tQ:zQ9}O4Q:aQ3{Q1;Q:bQ:=Q9UO4S;6O4O4S;7Q2<Q3{Q1;Q3{Q1;Q3{Q1;Q:}Q3}Q1;Q21Q1:p+01QO2S;8O2Q:>O4Q:eQ3{Q1;Q:mQ6dQ9cO4O4S;9Q3}Q1;Q21Q1:Q1ap+01RQ1cO2S;:O2S;;O2S;<Q3{Q1;Q3{Q1;Q:hQ3}Q1;Q21Q1:Q1ap+01QQ1qO2O2S;=O2Q9^O4Q:jQ3{Q1;Q:<Q9{Q9aO4S;>O4O4O4S;?fkQ2:fjQ2<f:Q2=Q1`O1O7S;@Q1~Q20Q2TQ;;p+01Np+01Mp+01Lp+01Kp+01JQ;8p+01OQ2XQ;5f0p+01Gp+01Fp+01Ep+01Dp+01Cp+01Bp+01Ap+01@f~f}f|f{fzfyfxfwfvfuftOOfkQ2^fjQ2<f1Q2=Q1`O1O7O3Q1FQ2>Q1dQ2@Q2AQ10Q10Q1Xp+01RQ1\O2p+01RO4Q2KO3S;Afif1O3Q1FQ2LQ1`fif1O3Q1FQ2`Q1FQ1_Q1`f1Q;:Q1dQ1eQ1fQ1ifsO2Q1dQ1eQ1jQ;5O1Q1dQ1eQ1jfqO1Q1dQ1eQ1jfpO1Q1dQ1eQ1jfoO1Q6@O3O3O3O3O3S;BO4Q1FQ1_Q1`f1Q2IQ1dQ1eQ1jp+01OO1Q1kQ1eO1O3O4Q1_Q1`f1Q2FQ1dQ1eQ1jQ;8O1Q1kQ1eO1O3O4O2O2O2O2O2O2pB0120O2pB0123O2O2g032MS;CQ:rQ;2f[f0O1g032hS;DQ1EQ;1f8Q;DQ1;Q1;Q1|Q1;Q1;Q1|Q1;Q1;Q1FQ1}Q1{Q1~Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q9aQ9{Q3|O4Q:jQ:<O4Q:zQ3{Q1;Q:hQ3}Q1;Q:^O2Q9^O4O4Q47Q3{Q1;Q3{Q1;Q:}Q:sQ:>O4Q:eQ;0O4O4S;EQ2<Q3{Q1;Q3{Q1;Q3{Q1;Q:vQ3}Q1;Q:]O2Q::O4Q:xQ3{Q1;Q:dQ6dQ9WO4O4S;FQ3}Q1;Q:\O2S;GQ3{Q1;Q3{Q1;Q:tQ3}Q1;Q21Q1:Q1ap+01RQ1qO2S;HO2O2Q9}O4Q:aQ;6O4O4O4flQ2:fkQ2<f;Q2=Q1`O1O7Q1~Q20Q26Q:\p+01Op+01Np+01Mp+01Lp+01KQ:]p+01Pf2f1f0p+01Hp+01Gp+01Fp+01Ep+01Dp+01Cp+01Bp+01Ap+01@f~f}f|f{fzfyfxfwfvfuOOflQ2:fkQ2<f;Q2=Q1`O1O7O3Q1FQ2>Q:_fjf;O3Q1FQ2LQ1`fjf;O3Q1FQ1oQ1`f;O2Q1_Q1`f;Q:[Q:`O4O2O2O2O2pB0120O2pB0121O2pB0122Q:nQ;DQ1;Q1;Q1|Q1;Q1;Q1FQ1}Q1{Q;@Q1~Q20Q26Q;;p+01Np+01Mp+01Lp+01Kp+01JQ;8p+01OQ;=f1f0p+01Gp+01Fp+01Ep+01Dp+01Cp+01Bp+01Ap+01@f~f}f|f{fzfyfxfwfvfuftOOfkQ2:fjQ2<f:Q2=Q1`O1O7O3Q1FQ2>Q;Afif:O3Q1FQ2LQ1`fif:O3Q1FQ1oQ1`f:O2Q1_Q1`f:Q;:Q;BO4O2O2O2O2pB0120O2pB0121Q:cQ;DQ1;Q1;Q1FQ1}Q1{Q1~Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q9gQ9TQ3|O4Q:;Q:>O4Q:eQ3{Q1;Q:mQ3}Q1;Q:4O2Q9cO4O4Q47Q3{Q1;Q3{Q1;Q:hQ:xQ9^O4Q:jQ;>O4O4Q2<Q3{Q1;Q3{Q1;Q3{Q1;Q:tQ3}Q1;Q:2O2Q9}O4Q:aQ3{Q1;Q:bQ6dQ9UO4O4Q3}Q1;Q:1O2Q3{Q1;Q3{Q1;Q:dQ3}Q1;Q21Q1:Q1ap+01PQ1qO2O2S;IO2Q9WO4Q:fQ:gO4O4O4fjQ2:fiQ2<f9Q2=Q1`O1O7Q1~Q20Q26Q:1p+01Mp+01Lp+01Kp+01Jp+01IQ:2p+01NQ;IQ:4f0p+01Fp+01Ep+01Dp+01Cp+01Bp+01Ap+01@f~f}f|f{fzfyfxfwfvfuftfsOOfjQ2:fiQ2<f9Q2=Q1`O1O7O3Q1FQ2>Q:3fhf9O3Q1FQ2LQ1`fhf9O3Q1FQ1oQ1`f9O2Q1_Q1`f9Q:0Q:5O4O2O2O2O2pB0120Q6TQ;CQ1}Q1{Q:oQ1~Q20Q26Q:lp+01Lp+01Kp+01Jp+01Ip+01HQ:ip+01MQ:nQ:cQ6Tp+01Ep+01Dp+01Cp+01Bp+01Ap+01@f~f}f|f{fzfyfxfwfvfuftfsfrOOfiQ2:fhQ2<f8Q2=Q1`O1O7S;JO3Q1FQ2>Q1dQ2@Q2AQ10Q10Q1Xp+01PQ1\O2p+01PO4Q2KO3fgf8O3S;KQ1FQ2LQ1`fgf8O3S;LQ1FQ1oQ1`f8O2S;MQ1_Q1`f8Q:kQ1dQ1eQ1fQ1ifqO2Q1dQ1eQ1jQ:cO1Q1dQ1eQ1jfoO1Q1dQ1eQ1jfnO1Q1dQ1eQ1jfmO1Q5OO3O3O3O3O3O4S;NO2S;OO2S;PO2Q36Q1{Q;JO2Q;CQ;KQ;Pf:Q;CQ;LQ;Of9Q;CQ;MQ;NfKfJO4O4O4O4O4O4O4O4O4O3O4pB212NpB212IpB212NpB212NpB212IpB012NQ1}Q37Q:@Q4RO3Q:CQ:BQ3YQ10Q:AQ10Q1}Q37Q:FQ4RO3pB012@f1Q1tf0O6Q1}Q37Q:GQ4RO3Q3<Q10Q:EQ10Q1}Q37Q:HQ4RO3pB012@f0Q:IQ:JO6Q1}Q37Q:KQ4RO3Q10Q10Q1FQ1}Q37Q:LQ4RO3Q1Gf1f2O2pB1000S;QQ1Gf0f1O2Q1}Q37Q:NQ4RO3S;RpB1000Q;RQ1Gf2f3O2pB1000g033Bf1f0O2f1n2001000000120000000pB012CpB012BQ10Q10Q;QpB112CpB112BQ:QQ1GQ1tQ:PO2g033bS;Sp+01OQ1vO2g034IS;TQ:qQ;3O2Q;TQ:SQ:ZQ1FQ1GQ1vp+01QO2S;UQ1Gp+01QQ1wO2O2f0Q1Ip+01QQ1vO2f]Q:pQ1Ip+01RQ1vO2S;VQ1IQ1wp+01RO2S;Wf0O3O1Q1IQ1pQ;HQ1rO2Q1tO2Q86Q:~Q1rO2Q1GQ1HQ:~O2Q88Q1GQ1HQ1pQ1ap+01UQ1qO2S;XQ1rO2S;YO2pB1000pB1000p-0Q10Q10Q1kQ2qO1Q1<Q2qO1g034iS;ZQ10Q2rQ10O1f1Q;ZQ10Q3MQ10f2O2f2Q2rQ10O1O4O4S;[Q2sQ10O1Q3OQ2uQ10O1Q2vQ2wQ2wQ2xQ2yQ2uQ10O1Q2vQ2wQ2wQ2xQ2zQ10Q3PQ10Q1@O2S;\Q31Q2{Q10Q1tO2S;]O4Q30O7S;^Q2;Q2wO1Q3OQ2uQ10O1Q2vQ2wQ2wQ2xQ2yQ2uQ10O1Q2vQ2wQ2wQ2xQ2zQ10Q3QQ31Q2{Q10Q1vO2S;_O4Q30O7Q2;Q2wO1Q3OQ2uQ10O1Q2vQ2wQ2wQ2xQ2yQ2uQ10O1Q2vQ2wQ2wQ2xQ2zQ10Q;]Q2}Q;\O4Q30O7Q2;Q2wO1Q8IQ2uQ10O1Q2vQ2wQ2wQ2xf4O6O8S;`O8O8Q35Q3:pB2126pB2127pB2128pB012?i2O4__x2pB012OpB012Fp-0Q10Q10Q1If1Q1tO2S;aQ1If1Q1vO2Q1GQ1tf3O2f5pB1000S;bpB1000pB1000pB112?pB112OpB112Ff0Q1FQ1GQ1vp+01UO2Q1Gp+01UQ1wO2O2Q;Yp+01Uf2f3f6O6pB2129pB212:pB212Ii2P1XpB012Pf0O1Q;UQ;SQ1wp+01RO2Q;TQ;WQ1Gp+01RQ1wO2S;cO2Q;TQ1IQ1wp+01SO2Q1Gp+01SQ1wO2Q1FQ1GQ1vp+01TO2Q1Gp+01TQ1wO2S;dO2f0Q1IQ1wp+01TO2f`g035GS;eQ1Ip+01UQ1vO2Q1IQ1wp+01UO2f0O3O1Q1IQ;YQ1tO2Q86Q1ap+01VQ1qO2S;fQ1rO2Q1GQ1HQ;fO2Q88Q1GQ1HQ1pQ1ap+01XQ1qO2Q1rO2S;gO2pB1000pB1000p-0Q10Q10Q1kQ2qO1Q1<Q2qO1Q;[Q2sQ10O1Q3OQ2uQ10O1Q2vQ2wQ2wQ2xQ;^Q2;Q2wO1Q3OQ2uQ10O1Q2vQ2wQ2wQ2xQ2yQ2uQ10O1Q2vQ2wQ2wQ2xQ2zQ10Q;_Q2}Q3QO4Q30O7S;hQ2;Q2wO1Q;`O8O8Q35Q3:pB2126pB2127pB2128pB012?pB012OpB012Fp-0Q10Q10Q;aQ1GQ1vf1O2S;iQ;bpB1000pB1000pB112?pB112OpB112Ff0Q1FQ1GQ1vp+01XO2Q1Gp+01XQ1wO2O2Q;gp+01Xf2f6f9O6pB2129pB212:pB212Ii2Q1YpB012Qf0O1Q;dQ86Q;XQ1rO2Q1GQ1HQ;XO2Q88Q1GQ1HQ1pQ1ap+01WQ1qO2Q1rO2O2pB1000pB1000Q10Q1kQ2qO1Q1<Q2qO1Q3NQ2sQ10O1Q3OQ2uQ10O1Q2vQ2wQ2wQ2xQ2yQ2uQ10O1Q2vQ2wQ2wQ2xQ2zQ10Q3QQ2}Q2{Q10Q1wO2O4Q30O7S;jQ2;Q2wO1Q3OQ2uQ10O1Q2vQ2wQ2wQ2xQ;hQ2;Q2wO1Q2tQ2uQ10O1Q2vQ2wQ2wQ2xQ;hQ;jO7O8O8Q35Q3:pB2126pB2127pB2128pB012?Q10Q1Gf0Q1wO2Q;iQ1FQ1GQ1vf2O2Q1Gf2Q1wO2O2pB1000pB1000pB112?f0p+01Wf2f5O3pB2129pB212:pB012Qf0O1i2R1si2S1ln200112R00021112S1112SpB212RpB012Pf0O1n200112R00021112S1112SpB212RQ;4Q3YQ1;g035aS;kQ9vQ2NQ4dQ4fQ3[Q4fQ1KQ13Q13Q1?Q13Q1?Q2\O1O1O1O1O1S;lO1S;mQ3\Q4fQ;mO2O3S;nO2Q4kO2S;oO2Q1;Q1}Q1;f0Q21Q1:Q1KQ13Q13Q1?Q13Q13Q13Q13Q13Q13Q1?Q1?Q13Q2CO1O1O1O1O1O1O1O1S;pO1O1O1O1O1S;qO2S;rO3pB012>S;sQ3YQ1;Q21Q1:Q1aQ;oQ9uO2O2Q;sQ36Q1;Q;rO2Q1}Q1;Q;rQ;rO3eQ21Q1:Q1aQ;oQ3XQ1:Q9vO2O2O2Q6;Q9uQ;oO2O6Q75Q1:Q9vQ4mQ1BQ1:Q4nQ1BQ4fQ4oQ;nQ4pO5O3S;tO3S;ug037NS;vQ9vQ;nO2O6Q1}Q1;Q;uQ;rQ1;eO3Q3eQ1`Q1{Q1uQ1FQ1uQ;VQ;WO2Q1|Q1EQ1EQ1|Q1;Q1;Q1|Q1;Q1;Q1|Q1;Q1;Q1FQ1}Q1{f4Q1~Q20Q26Q21Q1:Q1ap+01WQ1cO2S;wO2p+01Sp+01Rp+01Qp+01Pp+01OQ21Q1:p+01VO2p+01Tf2f1f0p+01Lp+01Kp+01Jp+01Ip+01Hp+01Gp+01Fp+01Ep+01Dp+01Cp+01Bp+01Ap+01@f~f}f|f{fzfyOOfpQ2:foQ2<f3Q2=Q1`O1O7O3Q1FQ2>Q1dQ2@Q2AQ10Q10Q1Xp+01WQ1\O2p+01WO4Q2KO3fnf3O3Q1FQ2LQ1`fnf3O3Q1FQ2MQ1_Q1`f3Q;wQ1dQ1eQ1fQ1ifxO2Q1dQ1eQ1jQ21Q1:Q1aQ2Np+01UQ1KQ14O1O2Q2PO2O2O1Q1dQ1eQ1jfvO1Q1dQ1eQ1jfuO1Q1dQ1eQ1jftO1Q1dQ1eQ1jfsO1Q1kQ1eO1O3O3O3O3O3O3O4O2O2O2O2pB0120O2pB0121O2pB0122O2pB0123O2O2Q1FQ1FQ1GQ1vp+01RO2Q;cO2Q1|Q1EQ1EQ1|Q1;Q1;Q1FQ1}Q1{f2Q1~Q20Q2TQ:Up+01Qp+01Pp+01Op+01Np+01MQ:Vp+01RQ2XQ:Xf0p+01Jp+01Ip+01Hp+01Gp+01Fp+01Ep+01Dp+01Cp+01Bp+01Ap+01@f~f}f|f{fzfyfxfwOOfnQ2^fmQ2<f1Q2=Q1`O1O7O3Q1FQ2>Q:Wflf1O3Q1FQ2LQ1`flf1O3Q1FQ2`Q1FQ1_Q1`f1Q:TQ:YO4Q1FQ1_Q1`f1Q2IQ1dQ1eQ1jp+01RO1Q1kQ1eO1O3O4Q1_Q1`f1Q2FQ1dQ1eQ1jQ:VO1Q1kQ1eO1O3O4O2O2O2O2O2O2pB0120O2pB0123O2O2O2pB0124S;xQ;?fkQ9vfjQ2<f:Q2=Q1`O1Q3[Q1BQ1KQ1?Q1?Q1?Q13Q1?Q13Q13Q13Q1?Q13Q1?Q13Q;lO1O1O1O1O1S;yO1O1O1O1O1O1O1O1S;zQ3\Q1BQ;zO2O3S;{g039;Q3[Q1AQ3yQ3\Q1AQ1KQ;yO1O2O3Q;nO2S;|Q1vQ1~Q3{Q1;Q;7Q2<Q3{Q1;Q;9Q;<Q3{Q1;Q3{Q1;Q:hQ3}Q1;Q;rO2S;}Q9^O4Q:jQ;>O4O4O4S;~fkQ21Q1:Q1KQ13Q13Q13Q1?Q6uO1S<0O1O1O1O1O2S<1fjQ2<f:Q2=Q1`O1O7Q36Q4OQ3}Q1CQ;{O2S<2O2S<3Q1}Q4OQ4QQ1`Q9vO2Q<2O3dQ4SQ1}Q37Q4TQ;{O1Q4RO3dS<4Q36Q4WQ3}Q4VQ2AQ4UQ10Q;|Q1vO4O2S<5O2Q1}Q4WQ4YQ;{O1Q<5O3dS<6Q4ZQ1;Q1;Q4[Q1{Q1~Q3{Q1;Q;EQ2<Q3{Q1;Q;FQ;GQ3{Q1;Q3{Q1;Q:tQ4cQ9}O4Q:aQ;6O4O4O4flQ<1fkQ2<f;Q2=Q1`O1O7O2pB012AQ;uQ;rf0O5Q3eQ1`Q;xQ;~fkQ<1fjQ2<f:Q2=Q1`O1Q3[Q1BQ1KQ1?Q1?Q13Q13Q13Q1?Q13Q13Q13Q1?Q1?Q1?Q1?Q1?Q13Q13Q1?Q13Q1?Q13Q1?Q13Q13Q1?Q6]O1O1O1O1S<7O1O1O1O1O1S<8O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S<9Q3\Q1BQ<9O2O3S<:Q6qQ6rQ3[Q1AQ3yQ3\Q1AQ1KQ<8O1O2O3Q3[Q1AQ1KQ1?Q15O1O1Q3\Q1AQ1KQ<7O1O2O3Q3[Q4oQ1KQ13Q13Q1?Q1?Q1?Q6\O1O1O1O1O1O1S<;Q3\Q4oQ<;O2O3S<<O4S<=Q1vQ1~Q;~fkQ21Q1:Q1KQ13Q13Q1?Q<0O1O1O1O1S<>O2S<?fjQ2<Q6yf:Q6zQ1aQ2IQ6{Q1hO1O2S<@O1S<AQ6~p+01OO1O3S<BQ2=Q1`O1O7S<CQ36Q4OQ3}Q1CQ<:O2S<DO2Q1}Q4OQ4QQ1`Q<1O2Q<DO3dQ4SQ1}Q37Q4TQ<:O1Q4RO3dQ36Q4WQ3}Q4VQ2AQ4UQ10Q<=Q1vO4O2S<EO2Q1}Q4WQ4YQ<:O1Q<EO3dQ74Q1`Q2=Q1`O1f:Q75Q1:Q;rQ4mQ4oQ1:Q<<O3O3S<FQ1iQ77Q1iQ3XQ1:p+01OO2O2Q<BQ1EQ4[Q79Q2AQ78Q1EQ7:Q3{Q1;Q;EQ2<Q3{Q1;Q;FQ;GQ3{Q1;Q3{Q1;Q:tQ;}Q9}O4Q:aQ;6O4O4O4flQ75Q1:Q<1Q7;O3fkQ2<O5f0O4O2pB012BQ4[Q1{Q<CO2S<GQ7=Q1`f:Q2IfAQ1hQ1jfmO1Q<Fp+01Of>Q36Q1DQ1eO1Q3}Q1eQ1jfmO1O2O2Q7@Q7AQ<FQ2IQ<@Q7DQ1;Q<FQ21Q1:Q1aQ3XQ1:Q;rO2Q<;O2O2Q21Q1:Q1aQ;qQ<;O2O2Q7GQ;rQ4oQ<<O3Q5DQ;qQ<;O2O6g039gS<HQ2IQ1hQ3;O3O5O<Q7IQ<GO1O;Q7NQ1`f:Q2IfAf>O5Q7OQ1FQ1GQ1HQ2IO2S<IQ1GQ1aQ2IQ6|O2S<JQ1NO2S<KO2S<LO1f0Q<LeQ<LQ7SQ1`f<Q<AQ1jp+01QO1fOQ7UQ7VQ1`f<Q2IfCQ1hQ1jfoO1Q7WQ1jp+01QO1O1f@Q36Q1DQ1eO1Q3}Q1eQ1jfoO1O2O2Q36Q7?Q7WQ1jfoO1O1O2O:O7Q1oQ1`Q6yf<Q<AQ7XQ1jp+01QO1O1O3O2Q7YQ1`f=Q2IfDQ1hQ1jfpO1Q1jp+01RO1fAQ36Q1DQ1eO1Q3}Q1eQ1jfpO1O2O2Q7@Q7UO;Q1_Q1`Q6yf=Q<AQ7XQ1jp+01RO1O1O3Q2IQ7ZfDQ1hQ1jp+01RO1O3O4Q7JQ1<Q1eO1Q7ZfEQ1hQ1jp+01SO1O3O2Q1<Q1eO1Q7eQ8WQ7UQ7[Q2IQ6EQ1HO3S<MeQ<MQ36Q10Q6{Q7]Q1=Q7XQ1jp+01VO1O1O2O1S<NO2Q1}Q10Q<NQ6EO3Q7_Q2IQ6|Q1HQ6Ef6Q39O6Q1GQ1HQ<@O2S<OeQ<OQ7bQ2IQ6|Q1HQ6Ef7Q39O6Q1GQ1aQ<@Q6EO2S<PQ1NO2S<QeQ<QQ7gQ<QQ1GQ1aQ1aQ2IQ1HO2S<RQ6EO2Q1NO2S<SQ7lQ10Q10Q1GQ10f0pB012BQ1GQ7mQ<PQ1aQ1aQ2IQ10f0pB012BQ1HO1S<TO2S<UQ6EO2Q7pQ10Q10Q10Q10Q10Q10Q1aQ10f0pB012BQ10f0pB012BQ10f0pB012BQ1aQ7qQ<@Q<UQ7pQ10Q10Q10Q10Q10Q10Q1aQ10f0pB012BQ10f0pB012BQ10f0pB012BQ1aQ7qQ2IQ2IQ36Q10Q2IO2S<VQ6{Q1hO1Q<TQ7rQ7?Q10Q10Q10Q6{Q6{Q10f0pB012BQ10f0pB012BQ7sQ1hQ1HQ3;O<S<WOBS<XQ6EQ6EQ7eOBQ1NQ1NQ7uO<S<Yf0O4Q<SQ7gQ<OQ1GQ1HQ<RO2S<ZQ7lQ10Q10Q1GQ10f0pB012BQ1GQ7mQ1HQ1HQ3;Q<@Q<UQ<XO<S<[f2O4Q<ZQ7gQ<LQ1FQ<IQ1GQ8sQ1NO2O2S<\Q7~Q<IQ<KQ<IQ1GQ1aQ2IQ7nO2S<]Q1NO2Q82Q<IQ<IQ36p-0Q<IO2Q1}p-0Q<IQ<IO3eO3Q7lQ10Q10Q1GQ10f0pB012BQ1GQ7mQ<JQ<]Q7pQ10Q10Q10Q10Q10Q10Q1aQ10f0pB012BQ10f0pB012BQ10f0pB012BQ1aQ7qQ2IQ2IQ<VQ6|Q7nQ7tOBQ1NQ1NQ7uO<O6S<^f:O4Q<\Q84Q7]Q1=Q7XQ1jp+01\O1O1S<_O2S<`O1Q1GQ1HQ6{Q<`O1O2Q2mQ2nQ2oQ2pQ86Q1ap+01aQ1qO2S<aQ1rO2Q1GQ1HQ<aO2Q88Q1GQ1HQ1pQ1ap+01cQ1qO2S<bQ1rO2S<cO2S<dpB1000pB1000Q8<Q1ap+01bQ1qO2Q1rO2Q8=Q1}Q10Q<bQ1aQ8>Q1rQ8?Q<bQ1rO2O2Q<cO2O3pB1000Q8@Q<bQ1rQ8AO3Q1FQ<dQ1IQ<cQ1rO2O2Q7UQ8BQ1ap+01dQ1qO2S<eQ1rO2S<feQ<fp-0Q10Q1kQ2qO1Q1<Q2qO1Q3NQ2sQ10O1Q3OQ2uQ10O1Q2vQ2wQ2wQ2xQ3TQ2;Q2wO1Q8DQ2uQ10O1Q2vQ2wQ2wQ2xQ8JQ8rO7O8Q35Q3:pB2126pB2127pB2128pB012?pB012Fp-0Q10Q8LQ1uf2Q8tO2pB1000pB112?pB112Ff0Q1GQ1aQ1ap+01gQ1cO2Q1\O2Q2IO2p+01gf{O3pB2129Q1uQ1GQ1aQ1ap+01fQ1cO2S<gQ1\O2Q2IO2Q1GQ8sQ<gO2O2epB212GpB212HpB212IpB212:pB212;pB212<pB212JpB212KpB212LpB212MQ1uQ1GQ1aQ1ap+01\Q1cO2S<hQ1\O2Q2IO2Q1GQ8sQ<hO2O2eQ8RQ2IQ6EQ<hQ1\O4S<ieQ<iQ8TQ1`fEQ<@Q7XQ1jp+01ZO1O1S<jQ6EQ1ap+01]Q1cO2S<kfVQ1\f3f2f1fUfWQ8VQ2IQ6EQ<kQ1\Q1HQ6Ef0Q39O8O>Q1_Q1`Q6yfEQ<AQ<jO3Q<kfVO4Q7gQ<QQ<SQ<Yf2O4Q<SQ7gQ<OQ<ZQ<[f4O4Q<ZQ7gQ<LQ<\Q<^f<O4Q<\Q84Q7]Q1=Q7XQ1jp+01^O1O1S<lO2S<mO1Q1GQ1HQ6{Q<mO1O2Q2mQ2nQ2oQ2pQ86Q<bQ1rO2Q1GQ1HQ<bO2Q88Q1GQ1HQ1pQ1ap+01eQ1qO2S<nQ1rO2S<oO2S<ppB1000pB1000Q8<Q<eQ1rO2Q8=Q1}Q10Q<nQ1aQ8>Q1rQ8?Q<nQ1rO2O2Q<oO2O3pB1000Q8@Q<nQ1rQ8AO3Q1FQ<pQ1IQ<oQ1rO2O2Q7UQ8BQ1ap+01fQ1qO2S<qQ1rO2S<reQ<rQ1kQ2qO1Q1<Q2qO1Q2rQ10O1Q2sQ10O1Q8DQ2uQ10O1Q2vQ2wQ2wQ2xQ2yQ2uQ10O1Q2vQ2wQ2wQ2xQ2zQ10Q8GQ2}Q8pO4Q30O7S<sQ2yQ2uQ10O1Q2vQ2wQ2wQ2xQ2zQ10Q8qQ2}Q8EO4Q30O7S<tO7Q35Q3:pB2126pB2127pB2128Q1uQ1GQ8MQ2IO2S<uQ1GQ8sQ2FO2S<vO2S<wf0pB2129Q<wepB212GpB212HpB212IpB212:pB212;pB212<pB212JpB212KpB212LpB212MQ<weQ8RQ2IQ6EQ2FQ6EO4S<xeQ<xQ8TQ1`fGQ<@Q<_Q6EQ2FfRQ6Ef5f4f3fQfOQ8VQ2IQ6EQ2FQ6EQ1HQ6Ef0Q39O8O>Q1_Q1`Q6yfGQ<AQ<_O3Q2FfRO4Q7gQ<QQ<SQ<Yf4O4Q<SQ7gQ<OQ<ZQ<[f6O4Q<ZQ7gQ<LQ<\Q<^f>O4Q<\Q84Q7]Q1=Q7XQ1jp+01`O1O1S<yO2S<zO1Q1GQ1HQ6{Q<zO1O2Q2mQ2nQ2oQ2pQ86Q<nQ1rO2Q1GQ1HQ<nO2Q88Q1GQ1HQ1pQ1ap+01gQ1qO2S<{Q1rO2S<|O2S<}pB1000pB1000Q8<Q<qQ1rO2Q8=Q1}Q10Q<{Q1aQ8>Q1rQ8?Q<{Q1rO2O2Q<|O2O3pB1000Q8@Q<{Q1rQ8AO3Q1FQ<}Q1IQ<|Q1rO2O2Q7UQ8BQ1ap+01hQ1qO2Q1rO2S<~eQ<~p-0p-0Q1kQ2qO1Q1<Q2qO1Q2rQ10O1Q2sQ10O1Q8DQ2uQ10O1Q2vQ2wQ2wQ2xQ8IQ2uQ10O1Q2vQ2wQ2wQ2xf2O6S=0Q8DQ2uQ10O1Q2vQ2wQ2wQ2xQ2tQ2uQ10O1Q2vQ2wQ2wQ2xQ2yQ2uQ10O1Q2vQ2wQ2wQ2xQ2zQ10Q8EQ2}Q8pO4Q30O7Q2yQ2uQ10O1Q2vQ2wQ2wQ2xQ2zQ10Q8qQ2}Q2{Q10Q2GO2S=1O4Q30O7O7Q8DQ2uQ10O1Q2vQ2wQ2wQ2xQ2tQ2uQ10O1Q2vQ2wQ2wQ2xQ2yQ2uQ10O1Q2vQ2wQ2wQ2xQ2zQ10Q8pQ2}Q8pO4Q30O7Q2yQ2uQ10O1Q2vQ2wQ2wQ2xQ2zQ10Q8qQ2}Q2{Q10Q2JO2S=2O4Q30O7O7Q8JO7O7O7Q35Q3:pB2126pB2127pB2128pB012Fi2T4__p2pB012Tp-0p-0Q1uf0Q1uQ1FQ1GQ2FQ2IO2Q1GQ8sQ2GO2O2S=3Q1uQ1FQ1GQ2IQ2IO2Q1GQ8sQ2JO2O2S=4f1O2O2O2pB112FpB112Tf0Q9AQ1FQ1GQ1Xp+01kQ1\O2Q2IO2Q1GQ8sp+01kO2O2O2pB2129Q1uQ1FQ1GQ1Xp+01jQ1\O2S=5Q2IO2Q1GQ8sp+01jO2O2Q1uQ=3Q1uQ=4Q9AO2O2O2epB212GpB212HpB212IpB212:pB212;pB212<pB212JpB212KpB212LpB212MQ9DQ1dQ2@Q2AQ10Q10Q1Xp+01`Q1\O2p+01`O4Q2KO3S=6Q2IQ6EO3eQ9FQ=6Q2IQ6EO3S=7eQ=7Q9HQ1dQ2@Q2AQ10Q10Q1Xp+01aQ1\O2p+01aO4Q2KO3S=8fxfIQ<@Q<lQ6Ef7f6f5fKQ9JQ=8Q2IQ6EQ1HQ6Ef0Q39O7O;Q2>Q=8fxQ6yfIQ<AQ<lO3O3Q9KQ1`fyfJQ<AQ7XQ1jp+01_O1O1S=9fKO6Q2LQ1`fyQ6yfJQ<AQ=9O3O3Q6yfKQ<AQ<yO3Q1EQ3YQ1;Q;kQ<?Q;oO2Q1;Q1}Q1;f0Q21Q1:Q1KQ13Q13Q1?Q1?Q;pO1O1O1O1O1S=:O2S=;O3pB012>S=<Q3YQ1;Q21Q1:Q1aQ;oQ<>O2O2Q=<Q36Q1;Q=;O2Q1}Q1;Q=;Q=;O3eQ21Q1:Q1aQ;oQ3XQ1:Q<?O2O2O2Q6;Q<>Q;oO2O6Q75Q1:Q<?Q;tO3S==Q;vQ<?Q;nO2O6Q1}Q1;Q==Q=;Q1;eO3Q3eQ1`Q1{Q1uQ1FQ1uQ1Ip+01eQ1vO2Q1IQ1wp+01eO2O2Q1|Q1EQ1EQ1|Q1;Q1;Q1|Q1;Q1;Q1|Q1;Q1;Q1FQ1}Q1{f4Q1~Q20Q26Q21Q1:Q1ap+01jQ1cO2S=>O2p+01fp+01ep+01dp+01cp+01bQ21Q1:p+01iO2p+01gf2f1f0p+01_p+01^p+01]p+01\p+01[p+01Zp+01Yp+01Xp+01Wp+01Vp+01Up+01Tp+01Sp+01Rp+01Qp+01Pp+01Op+01Np+01MOOp+01DQ2:p+01CQ2<f3Q2=Q1`O1O7O3Q1FQ2>Q1dQ2@Q2AQ10Q10Q=5p+01jO4Q2KO3p+01Bf3O3Q1FQ2LQ1`p+01Bf3O3Q1FQ2MQ1_Q1`f3Q=>Q1dQ1eQ1fQ1ip+01LO2Q1dQ1eQ1jQ21Q1:Q1aQ2Np+01hQ1KQ14O1O2Q2PO2O2O1Q1dQ1eQ1jp+01JO1Q1dQ1eQ1jp+01IO1Q1dQ1eQ1jp+01HO1Q1dQ1eQ1jp+01GO1Q1kQ1eO1O3O3O3O3O3O3O4O2O2O2O2pB0120O2pB0121O2pB0122O2pB0123O2O2Q1FQ1FQ1GQ1vp+01eO2Q1Gp+01eQ1wO2O2Q1|Q1EQ1EQ1|Q1;Q1;Q1FQ1}Q1{f2Q1~Q20Q2TQ21Q1:Q1ap+01hQ1cO2S=?O2p+01dp+01cp+01bp+01ap+01`Q21Q1:p+01gO2S=@p+01eQ2XQ21Q1:Q1aQ2Np+01fQ1KQ14O1O2Q2PO2O2S=Af0p+01]p+01\p+01[p+01Zp+01Yp+01Xp+01Wp+01Vp+01Up+01Tp+01Sp+01Rp+01Qp+01Pp+01Op+01Np+01Mp+01Lp+01KOOp+01BQ2^p+01AQ2<f1Q2=Q1`O1O7O3Q1FQ2>Q1dQ2@Q2AQ10Q10Q1Xp+01hQ1\O2p+01hO4Q2KO3p+01@f1O3Q1FQ2LQ1`p+01@f1O3Q1FQ2`Q1FQ1_Q1`f1Q=?Q1dQ1eQ1fQ1ip+01JO2Q1dQ1eQ1jQ=AO1Q1dQ1eQ1jp+01HO1Q1dQ1eQ1jp+01GO1Q1dQ1eQ1jp+01FO1Q1dQ1eQ1jp+01EO1Q1kQ1eO1O3O3O3O3O3O3O4Q1FQ1_Q1`f1Q2IQ1dQ1eQ1jp+01eO1Q1kQ1eO1O3O4Q1_Q1`f1Q2FQ1dQ1eQ1jQ=@O1S=BQ1kQ1eO1O3O4O2O2O2O2O2O2pB0120O2pB0123O2O2O2pB0124S=CQ3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q3|Q:9Q3|O4Q3}Q1;p+01XO2S=DQ3|O4Q3}Q1;p+01]O2S=EQ3{Q1;Q3|Q:sQ3|O4S=FO4Q3}Q1;p+01aO2S=GQ3{Q1;Q3{Q1;Q3|Q3}Q1;p+01TO2Q3|O4S=HQ3}Q1;Q21Q1:Q1aQ2Np+01cQ1KQ14O1O2Q2PO2O2O2Q3{Q1;Q3|Q:aQ3|O4S=IO4O4Q47Q3{Q1;Q3{Q1;Q3{Q1;Q3|Q3}Q1;p+01VO2Q3|O4S=JQ3}Q1;p+01bO2S=KQ3{Q1;Q3|Q:xQ3|O4S=LO4Q3}Q1;p+01_O2S=MQ3{Q1;Q3{Q1;Q3|Q3}Q1;p+01RO2Q3|O4Q3}Q1;p+01ZO2Q3{Q1;Q3|Q:fQ3|O4O4S=NO4O4S=OQ2<Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q3|Q3}Q1;p+01WO2Q3|O4S=PQ3}Q1;Q21Q1:p+01dO2S=QO2Q3{Q1;Q3|Q:zQ3|O4S=RO4Q3}Q1;p+01`O2S=SQ3{Q1;Q3{Q1;Q3|Q3}Q1;p+01SO2Q3|O4S=TQ6dQ3{Q1;Q3|Q:jQ3|O4S=UO4O4S=VQ3}Q1;Q21Q1:Q1ap+01eQ1cO2O2O2S=WQ3{Q1;Q3{Q1;Q3{Q1;Q3|Q3}Q1;p+01UO2Q3|O4S=XQ;}Q3{Q1;Q3|Q:eQ3|O4S=YO4Q3}Q1;p+01^O2S=ZQ3{Q1;Q3{Q1;Q3|Q:wQ3|O4S=[Q3}Q1;p+01YO2S=\Q3{Q1;Q3|Q:;Q3|O4S=]O4S=^O4O4O4f~Q<?f}Q2<f1Q2=Q1`O1Q;{Q;|Q1vQ1~Q3{Q1;Q=OQ2<Q3{Q1;Q=VQ=WQ3{Q1;Q3{Q1;Q=XQ3}Q1;Q=;O2S=_Q=YO4Q=ZQ=^O4O4O4S=`f~Q21Q1:Q1KQ13Q13Q13Q13Q2RO1S=aO1O1O1O1O2S=bf}Q2<f1Q2=Q1`O1O7Q<3Q1}Q4OQ4QQ1`Q<?O2Q<2O3dQ<4Q<6Q4ZQ1;Q1;Q4[Q1{Q1~Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q=]Q=\Q3|O4Q=ZQ=[O4Q=KQ3{Q1;Q=XQ3}Q1;Q21Q1:Q1aQ2Np+01dQ1KQ14O1O2Q2PO2O2O2Q=YO4O4Q47Q3{Q1;Q3{Q1;Q=PQ3}Q1;p+01cO2S=cQ=RO4Q=SQ3{Q1;Q=TQ3}Q1;p+01[O2S=dQ=UO4O4O4S=eQ2<Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q3|Q=DQ3|O4Q3}Q1;Q21Q1:p+01eO2O2Q=FO4Q=GQ3{Q1;Q=HQ6dQ=IO4O4S=fQ3}Q1;Q21Q1:Q<gO2O2S=gQ3{Q1;Q3{Q1;Q=JQ4cQ=LO4Q=MQ=NO4O4O4p+01@Q=bf~Q2<f2Q2=Q1`O1O7O2pB012AQ==Q=;f0O5Q3eQ1`Q=CQ=`f~Q=bf}Q2<f1Q2=Q1`O1Q3[Q1BQ1KQ1?Q1?Q13Q13Q13Q1?Q13Q13Q13Q1?Q13Q1?Q1?Q1?Q13Q13Q1?Q13Q1?Q13Q13Q13Q13Q1?Q13Q1?Q9oO1S=hO1O1O1O1O1S=iO1O1O1O1O1S=jO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S=kQ3\Q1BQ=kO2O3S=lQ6qQ6rQ3[Q1AQ3yQ3\Q1AQ1KQ=jO1O2O3Q3[Q1AQ6EQ3\Q1AQ1KQ=iO1O2O3Q3[Q4oQ1KQ13Q13Q1?Q13Q1?Q=hO1O1S=mO1O1O1O1S=nQ3\Q4oQ=nO2O3S=oO4S=pQ1vQ1~Q=`f~Q21Q1:Q1KQ13Q13Q1?Q=aO1O1O1O1O2S=qf}Q2<Q6yf1Q6zQ1aQ2FQ6{Q1hO1O2S=rO1S=sQ6~Q=QO1O3S=tQ2=Q1`O1O7S=uQ36Q4OQ3}Q1CQ=lO2S=vO2Q1}Q4OQ4QQ1`Q=bO2Q=vO3dQ4SQ1}Q37Q4TQ=lO1Q4RO3dQ36Q4WQ3}Q4VQ2AQ4UQ10Q=pQ1vO4O2S=wO2Q1}Q4WQ4YQ=lO1Q=wO3dQ74Q1`Q2=Q1`O1f1Q75Q1:Q=;Q4mQ4oQ1:Q=oO3O3S=xQ1iQ77Q1iQ3XQ1:Q=QO2O2Q=tQ1EQ4[Q79Q2AQ78Q1EQ7:Q3{Q1;Q=eQ2<Q3{Q1;Q=fQ=gQ3{Q1;Q3{Q1;Q=JQ=_Q=LO4Q=MQ=NO4O4O4p+01@Q75Q1:Q=bQ7;O3f~Q2<O5f0O4O2pB012BQ4[Q1{Q=uO2S=yQ7=Q1`f1Q2FfXQ1hQ1jp+01@O1Q=xQ=Qf5Q36Q1DQ1eO1Q3}Q1eQ1jp+01@O1O2O2Q7@Q7AQ=xQ2FQ=rQ7DQ1;Q=xQ21Q1:Q1aQ3XQ1:Q=;O2Q=nO2O2Q21Q1:Q1aQ=:Q=nO2O2Q7GQ=;Q4oQ=oO3Q5DQ=:Q=nO2O6Q<HQ2FQ1hQ3;O3O5O<Q7IQ=yO1O;Q7NQ1`f1Q2FfXf5O5Q7OQ1FQ1GQ1HQ2FO2S=zQ1GQ1aQ2FQ6|O2S={Q1NO2S=|O2S=}O1f0Q=}eQ=}Q7SQ1`f3Q=sQ1jQ21Q1:p+01fO2O1S=~fBQ7UQ7VQ1`f3Q2FfZQ1hQ1jp+01BO1Q7WQ=~O1f7Q36Q1DQ1eO1Q3}Q1eQ1jp+01BO1O2O2Q36Q7?Q7WQ1jp+01BO1O1O2O:O7Q1oQ1`Q6yf3Q=sQ7XQ=~O1O3O2Q7YQ1`f4Q2Ff[Q1hQ1jp+01CO1Q=Bf8Q36Q1DQ1eO1Q3}Q1eQ1jp+01CO1O2O2Q7@Q7UO;Q1_Q1`Q6yf4Q=sQ7XQ=BO1O3Q2FQ7Zf[Q1hQ=BO3O4Q7JQ1<Q1eO1Q7Zf\Q1hQ1jQ21Q1:p+01hO2O1O3O2Q1<Q1eO1Q7eQ7fQ7UQ7[Q2FQ6EQ1HO3S>0eQ>0Q36Q10Q6{Q7]Q1=Q7XQ1jQ21Q1:p+01kO2O1O1O2O1S>1O2Q1}Q10Q>1Q6EO3Q7_Q2FQ6|Q1HQ6Ef6Q39O6Q1GQ1HQ=rO2S>2eQ>2Q7bQ2FQ6|Q1HQ6Ef7Q39O6Q1GQ1aQ=rQ6EO2S>3Q1NO2S>4eQ>4Q7gQ>4Q1GQ1aQ1aQ2FQ1HO2S>5Q6EO2Q1NO2S>6Q7lQ10Q10Q1GQ10f0pB012BQ1GQ7mQ>3Q1aQ1aQ2FQ<TO2S>7Q6EO2Q7pQ10Q10Q10Q10Q10Q10Q1aQ10f0pB012BQ10f0pB012BQ10f0pB012BQ1aQ7qQ=rQ>7Q7pQ10Q10Q10Q10Q10Q10Q1aQ10f0pB012BQ10f0pB012BQ10f0pB012BQ1aQ7qQ2FQ2FQ36Q10Q2FO2S>8Q6{Q1hO1Q<TQ<WOBS>9Q6EQ6EQ7eOBQ1NQ1NQ7uO<S>:f0O4Q>6Q7gQ>2Q1GQ1HQ>5O2S>;Q7lQ10Q10Q1GQ10f0pB012BQ1GQ7mQ1HQ1HQ3;Q=rQ>7Q>9O<S><f2O4Q>;Q7gQ=}Q1FQ=zQ1GQ8MQ1NO2O2S>=Q7~Q=zQ=|Q=zQ1GQ1aQ2FQ7nO2S>>Q1NO2Q82Q=zQ=zQ36p-0Q=zO2Q1}p-0Q=zQ=zO3eO3Q7lQ10Q10Q1GQ10f0pB012BQ1GQ7mQ={Q>>Q7pQ10Q10Q10Q10Q10Q10Q1aQ10f0pB012BQ10f0pB012BQ10f0pB012BQ1aQ7qQ2FQ2FQ>8Q6|Q7nQ7tOBQ1NQ1NQ7uO<O6S>?f:O4Q>=Q84Q7]Q1=Q7XQ1jQ21Q1:p+021O2O1O1S>@O2S>AO1Q1GQ1HQ6{Q>AO1O2Q2mQ2nQ2oQ2pQ86Q1ap+024Q1qO2S>BQ1rO2Q1GQ1HQ>BO2Q88Q1GQ1HQ1pQ1ap+026Q1qO2S>CQ1rO2S>DO2S>EpB1000pB1000Q8<Q1ap+025Q1qO2Q1rO2Q8=Q1}Q10Q>CQ1aQ8>Q1rQ8?Q>CQ1rO2O2Q>DO2O3pB1000Q8@Q>CQ1rQ8AO3Q1FQ>EQ1IQ>DQ1rO2O2Q7UQ8BQ1ap+027Q1qO2S>FQ1rO2S>GeQ>GQ1kQ2qO1Q1<Q2qO1Q2rQ10O1Q2sQ10O1Q8DQ2uQ10O1Q2vQ2wQ2wQ2xQ<tQ<sO7Q35Q3:pB2126pB2127pB2128Q1uQ<vQ<uO2S>Hf0pB2129Q>HepB212GpB212HpB212IpB212:pB212;pB212<pB212JpB212KpB212LpB212MQ>HeQ8RQ2FQ6EQ2IQ6EO4S>IeQ>IQ8TQ1`f<Q=rQ7XQ1jQ21Q1:p+01oO2O1O1S>JQ6EQ2IfIQ6Ef3f2f1fHfJQ8VQ2FQ6EQ2IQ6EQ1HQ6Ef0Q39O8O>Q1_Q1`Q6yf<Q=sQ>JO3Q2IfIO4Q7gQ>4Q>6Q>:f2O4Q>6Q7gQ>2Q>;Q><f4O4Q>;Q7gQ=}Q>=Q>?f<O4Q>=Q84Q7]Q1=Q7XQ1jQ21Q1:p+023O2O1O1S>KO2S>LO1Q1GQ1HQ6{Q>LO1O2Q2mQ2nQ2oQ2pQ86Q>CQ1rO2Q1GQ1HQ>CO2Q88Q1GQ1HQ1pQ1ap+028Q1qO2S>MQ1rO2S>NO2S>OpB1000pB1000Q8<Q>FQ1rO2Q8=Q1}Q10Q>MQ1aQ8>Q1rQ8?Q>MQ1rO2O2Q>NO2O3pB1000Q8@Q>MQ1rQ8AO3Q1FQ>OQ1IQ>NQ1rO2O2Q7UQ8BQ1ap+029Q1qO2S>PQ1rO2S>QeQ>Qp-0Q10Q1kQ2qO1Q1<Q2qO1Q3NQ2sQ10O1Q3OQ2uQ10O1Q2vQ2wQ2wQ2xQ3TQ2;Q2wO1Q8DQ2uQ10O1Q2vQ2wQ2wQ2xQ8JQ8HO7O8Q35Q3:pB2126pB2127pB2128pB012?pB012Fp-0Q10Q8LQ1uf2Q8OO2pB1000pB112?pB112Ff0Q1GQ1aQ1ap+02<Q1cO2S>RQ1\O2Q2FO2p+02<p+01QO3pB2129Q1uQ1GQ1aQ1ap+02;Q1cO2S>SQ1\O2Q2FO2Q1GQ8MQ>SO2O2epB212GpB212HpB212IpB212:pB212;pB212<pB212JpB212KpB212LpB212MQ1uQ1GQ1aQ1ap+021Q1cO2S>TQ1\O2Q2FO2Q1GQ8MQ>TO2O2eQ8RQ2FQ6EQ>TQ1\O4S>UeQ>UQ8TQ1`f>Q=rQ>@Q6EQ1ap+022Q1cO2S>VfkQ1\f5f4f3fjfDQ8VQ2FQ6EQ>VQ1\Q1HQ6Ef0Q39O8O>Q1_Q1`Q6yf>Q=sQ>@O3Q>VfkO4Q7gQ>4Q>6Q>:f4O4Q>6Q7gQ>2Q>;Q><f6O4Q>;Q7gQ=}Q>=Q>?f>O4Q>=Q84Q7]Q1=Q7XQ1jQ21Q1:p+025O2O1O1S>WO2S>XO1Q1GQ1HQ6{Q>XO1O2Q2mQ2nQ2oQ2pQ86Q>MQ1rO2Q1GQ1HQ>MO2Q88Q1GQ1HQ1pQ1ap+02:Q1qO2S>YQ1rO2S>ZO2S>[pB1000pB1000Q8<Q>PQ1rO2Q8=Q1}Q10Q>YQ1aQ8>Q1rQ8?Q>YQ1rO2O2Q>ZO2O3pB1000Q8@Q>YQ1rQ8AO3Q1FQ>[Q1IQ>ZQ1rO2O2Q7UQ8BQ1ap+02;Q1qO2Q1rO2S>\eQ>\p-0p-0Q1kQ2qO1Q1<Q2qO1Q2rQ10O1Q2sQ10O1Q8DQ2uQ10O1Q2vQ2wQ2wQ2xQ=0Q8DQ2uQ10O1Q2vQ2wQ2wQ2xQ2tQ2uQ10O1Q2vQ2wQ2wQ2xQ2yQ2uQ10O1Q2vQ2wQ2wQ2xQ2zQ10Q8EQ2}Q8EO4Q30O7Q2yQ2uQ10O1Q2vQ2wQ2wQ2xQ2zQ10Q8GQ2}Q=1O4Q30O7O7Q8DQ2uQ10O1Q2vQ2wQ2wQ2xQ2tQ2uQ10O1Q2vQ2wQ2wQ2xQ2yQ2uQ10O1Q2vQ2wQ2wQ2xQ2zQ10Q8pQ2}Q8EO4Q30O7Q2yQ2uQ10O1Q2vQ2wQ2wQ2xQ2zQ10Q8GQ2}Q=2O4Q30O7O7Q8JO7O7O7Q35Q3:pB2126pB2127pB2128pB012FpB012Tp-0p-0Q1uf0Q1uQ1FQ1GQ2FQ2FO2Q1GQ8MQ2GO2O2S>]Q1uQ1FQ1GQ2IQ2FO2Q1GQ8MQ2JO2O2S>^f1O2O2O2pB112FpB112Tf0Q9AQ1FQ1GQ1Xp+02>Q1\O2S>_Q2FO2Q1GQ8Mp+02>O2O2O2pB2129Q1uQ1FQ1GQ1Xp+02=Q1\O2S>`Q2FO2Q1GQ8Mp+02=O2O2Q1uQ>]Q1uQ>^Q9AO2O2O2epB212GpB212HpB212IpB212:pB212;pB212<pB212JpB212KpB212LpB212MQ9DQ1dQ2@Q2AQ10Q10Q1Xp+023Q1\O2p+023O4Q2KO3S>aQ2FQ6EO3eQ9FQ>aQ2FQ6EO3S>beQ>bQ9HQ1dQ2@Q2AQ10Q10Q1Xp+024Q1\O2p+024O4Q2KO3S>cp+01Lf@Q=rQ>KQ6Ef7f6f5fBQ9JQ>cQ2FQ6EQ1HQ6Ef0Q39O7O;Q2>Q>cp+01LQ6yf@Q=sQ>KO3O3Q9KQ1`p+01MfAQ=sQ7XQ1jQ21Q1:p+024O2O1O1S>dfBO6Q2LQ1`p+01MQ6yfAQ=sQ>dO3O3Q6yfBQ=sQ>WO3Q1EQ3YQ1;Q5?g03;PS>eQ4dQ4oQ3[Q4oQ1KQ14O1Q3\Q4oQ1KQ14O1O2O3S>fO2S>gO2Q1;Q1}Q1;f0Q2XO3pB012>S>hQ3YQ1;Q21Q1:Q1aQ1HQ>gO2O2Q>hQ36Q1;Q2XO2Q1}Q1;Q2XQ2XO3eQ21Q1:Q1aQ3XQ1:Q21Q1:Q1HO2O2Q>gO2O2Q5DQ1HQ>gO2O6Q3aQ5EQ>eQ4mQ4oQ1:Q>fO3O3S>iQ5HQ>eQ4oQ>fO3O6Q1}Q1;Q>iQ2XQ1;eO3Q3eQ1`Q1{Q1uQ1FQ1uQ1Ip+028Q1vO2Q1IQ1wp+028O2O2S>jQ1|Q1EQ1EQ1|Q1;Q1;Q1|Q1;Q1;Q1|Q1;Q1;Q1FQ1}Q1{f4Q1~Q20Q26Q21Q1:Q1ap+02=Q1cO2S>kO2S>lp+029p+028p+027p+026p+025Q21Q1:p+02<O2S>mp+02:f2f1f0p+022p+021p+020p+01op+01np+01mp+01lp+01kp+01jp+01ip+01hp+01gp+01fp+01ep+01dp+01cp+01bp+01ap+01`OOp+01WQ2:p+01VQ2<f3Q2=Q1`O1O7S>nO3Q1FQ2>Q1dQ2@Q2AQ10Q10Q>`p+02=O4Q2KO3p+01Uf3O3Q1FQ2LQ1`p+01Uf3O3Q1FQ2MQ1_Q1`f3Q>kQ1dQ1eQ1fQ1ip+01_O2Q1dQ1eQ1jQ21Q1:Q1aQ2Np+02;Q1KQ14O1O2Q2PO2O2S>oO1Q1dQ1eQ1jp+01]O1Q1dQ1eQ1jp+01\O1Q1dQ1eQ1jp+01[O1Q1dQ1eQ1jp+01ZO1Q1kQ1eO1O3O3O3O3O3O3O4O2O2O2S>pO2pB0120O2pB0121O2pB0122O2pB0123O2O2Q1FQ1FQ1GQ1vp+028O2Q1Gp+028Q1wO2O2S>qQ1|Q1EQ1EQ1|Q1;Q1;Q1FQ1}Q1{f2Q1~Q20Q2TQ21Q1:Q>SO2S>rp+027p+026p+025p+024p+023Q21Q1:p+02:O2S>sp+028Q2XQ21Q1:Q1aQ2Np+029Q1KQ14O1O2Q2PO2O2S>tf0p+020p+01op+01np+01mp+01lp+01kp+01jp+01ip+01hp+01gp+01fp+01ep+01dp+01cp+01bp+01ap+01`p+01_p+01^OOp+01UQ2^p+01TQ2<f1Q2=Q1`O1O7S>uO3Q1FQ2>Q1dQ2@Q2AQ10Q10Q1Xp+02;Q1\O2p+02;O4Q2KO3p+01Sf1O3Q1FQ2LQ1`p+01Sf1O3Q1FQ2`Q1FQ1_Q1`f1Q>SQ1dQ1eQ1fQ1ip+01]O2Q1dQ1eQ1jQ>tO1Q1dQ1eQ1jp+01[O1Q1dQ1eQ1jp+01ZO1Q1dQ1eQ1jp+01YO1Q1dQ1eQ1jp+01XO1Q1kQ1eO1O3O3O3O3O3O3O4Q1FQ1_Q1`f1Q2IQ1dQ1eQ1jp+028O1Q1kQ1eO1O3O4Q1_Q1`f1Q2FQ1dQ1eQ1jQ>sO1Q1kQ1eO1O3O4O2O2O2O2O2S>vO2pB0120O2pB0123O2O2O2pB0124Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q3|Q=dQ3|O4Q3}Q1;p+01kO2S>wQ3|O4Q3}Q1;p+020O2S>xQ3{Q1;Q3|Q=cQ3|O4S>yO4Q3}Q1;p+024O2S>zQ3{Q1;Q3{Q1;Q3|Q3}Q1;p+01gO2Q3|O4S>{Q3}Q1;Q21Q1:Q1aQ2Np+026Q1KQ14O1O2Q2PO2O2O2Q3{Q1;Q3|Q=MQ3|O4S>|O4O4Q47Q3{Q1;Q3{Q1;Q3{Q1;Q3|Q3}Q1;p+01iO2Q3|O4S>}Q3}Q1;p+025O2S>~Q3{Q1;Q3|Q=GQ3|O4S?0O4Q3}Q1;p+022O2S?1Q3{Q1;Q3{Q1;Q3|Q3}Q1;p+01eO2Q3|O4S?2Q3}Q1;p+01mO2S?3Q3{Q1;Q3|Q=EQ3|O4S?4O4S?5O4O4S?6Q2<Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q3|Q3}Q1;p+01jO2Q3|O4S?7Q3}Q1;Q21Q1:p+027O2O2Q3{Q1;Q3|Q=KQ3|O4S?8O4Q3}Q1;p+023O2S?9Q3{Q1;Q3{Q1;Q3|Q3}Q1;p+01fO2Q3|O4S?:Q6dQ3{Q1;Q3|Q=ZQ3|O4S?;O4O4S?<Q3}Q1;Q21Q1:Q1ap+028Q1cO2O2O2S?=Q3{Q1;Q3{Q1;Q3{Q1;Q3|Q3}Q1;p+01hO2Q3|O4S?>Q=_Q3{Q1;Q3|Q=SQ3|O4S??O4Q3}Q1;p+021O2S?@Q3{Q1;Q3{Q1;Q3|Q3}Q1;p+01dO2Q3|O4S?AQ3}Q1;p+01lO2S?BQ3{Q1;Q3|Q3}Q1;p+01\O2Q3|O4S?CO4S?DO4O4O4p+01RQ=qp+01QQ2<f1Q2=Q1`O1Q3[Q1BQ1KQ1?Q1?Q13Q13Q1?Q13Q13Q13Q1?Q13Q1?Q1OO1O1O1O1S?EO1O1O1O1O1O1O1O1S?FQ3\Q1BQ?FO2O3S?GQ5UQ5EQ3[Q1AQ3yQ3\Q1AQ1KQ?EO1O2O3Q3[Q1AQ1HQ3\Q1AQ1KQ18O1O2O3Q>fO4S?HQ1vQ1~Q3{Q1;Q?6Q2<Q3{Q1;Q?<Q?=Q3{Q1;Q3{Q1;Q?>Q3}Q1;Q2XO2S?IQ??O4Q?@Q?DO4O4O4p+01RQ21Q1:Q1KQ13Q13Q13Q2SO1O1O1O1S?JO2S?Kp+01QQ2<f1Q2=Q1`O1O7Q36Q4OQ3}Q1CQ?GO2S?LO2Q1}Q4OQ4QQ1`Q=qO2Q?LO3dQ4SQ1}Q37Q4TQ?GO1Q4RO3dQ36Q4WQ3}Q4VQ2AQ4UQ10Q?HQ1vO4O2S?MO2Q1}Q4WQ4YQ?GO1Q?MO3dQ4ZQ1;Q1;Q4[Q1{Q1~Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q?CQ?BQ3|O4Q?@Q?AO4Q>~Q3{Q1;Q?>Q3}Q1;Q21Q1:Q1aQ2Np+027Q1KQ14O1O2Q2PO2O2S?NO2Q??O4O4S?OQ47Q3{Q1;Q3{Q1;Q?7Q3}Q1;p+026O2S?PQ?8O4Q?9Q3{Q1;Q?:Q3}Q1;p+01nO2S?QQ?;O4S?RO4S?SO4S?TQ2<Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q3|Q>wQ3|O4S?UQ3}Q1;Q21Q1:p+028O2S?VO2Q>yO4Q>zQ3{Q1;Q>{Q6dQ>|O4O4S?WQ3}Q1;Q21Q1:Q1ap+029Q1cO2S?XO2S?YO2S?ZQ3{Q1;Q3{Q1;Q>}Q4cQ?0O4Q?1Q?5O4O4O4p+01SQ?Kp+01RQ2<f2Q2=Q1`O1O7O2pB012AQ>iQ2Xf0O5Q36Q1;Q2TO2Q1}Q1;Q2TQ2TO3eQ1}Q1;Q75Q1:Q?KQ7;O3S?[Q2TQ1;eO3Q3eQ1`Q1{Q1uQ1FQ1uQ1Ip+029Q1vO2Q1IQ1wp+029O2O2Q1|Q1EQ1EQ1|Q1;Q1;Q1|Q1;Q1;Q1|Q1;Q1;Q1FQ1}Q1{f4Q1~Q20Q26Q21Q1:Q1ap+02>Q1cO2S?\O2p+02:p+029p+028p+027p+026Q21Q1:p+02=O2p+02;f2f1f0p+023p+022p+021p+020p+01op+01np+01mp+01lp+01kp+01jp+01ip+01hp+01gp+01fp+01ep+01dp+01cp+01bp+01aOOp+01XQ2:p+01WQ2<f3Q2=Q1`O1O7O3Q1FQ2>Q1dQ2@Q2AQ10Q10Q>_p+02>O4Q2KO3p+01Vf3O3Q1FQ2LQ1`p+01Vf3O3Q1FQ2MQ1_Q1`f3Q?\Q1dQ1eQ1fQ1ip+01`O2Q1dQ1eQ1jQ21Q1:Q1aQ2Np+02<Q1KQ14O1O2Q2PO2O2O1Q1dQ1eQ1jp+01^O1Q1dQ1eQ1jp+01]O1Q1dQ1eQ1jp+01\O1Q1dQ1eQ1jp+01[O1Q1kQ1eO1O3O3O3O3O3O3O4O2O2O2O2pB0120O2pB0121O2pB0122O2pB0123O2O2Q1FQ1FQ1GQ1vp+029O2Q1Gp+029Q1wO2O2Q1|Q1EQ1EQ1|Q1;Q1;Q1FQ1}Q1{f2Q1~Q20Q2TQ21Q1:Q>RO2p+028p+027p+026p+025p+024Q21Q1:p+02;O2S?]p+029Q2XQ21Q1:Q1aQ2Np+02:Q1KQ14O1O2Q2PO2O2S?^f0p+021p+020p+01op+01np+01mp+01lp+01kp+01jp+01ip+01hp+01gp+01fp+01ep+01dp+01cp+01bp+01ap+01`p+01_OOp+01VQ2^p+01UQ2<f1Q2=Q1`O1O7O3Q1FQ2>Q1dQ2@Q2AQ10Q10Q1Xp+02<Q1\O2p+02<O4Q2KO3p+01Tf1O3Q1FQ2LQ1`p+01Tf1O3Q1FQ2`Q1FQ1_Q1`f1Q>RQ1dQ1eQ1fQ1ip+01^O2Q1dQ1eQ1jQ?^O1Q1dQ1eQ1jp+01\O1Q1dQ1eQ1jp+01[O1Q1dQ1eQ1jp+01ZO1Q1dQ1eQ1jp+01YO1Q1kQ1eO1O3O3O3O3O3O3O4Q1FQ1_Q1`f1Q2IQ1dQ1eQ1jp+029O1Q1kQ1eO1O3O4Q1_Q1`f1Q2FQ1dQ1eQ1jQ?]O1Q1kQ1eO1O3O4O2O2O2O2O2O2pB0120O2pB0123O2O2O2pB0124S?_Q3{Q1;Q?TQ2<Q3{Q1;Q?WQ?ZQ3{Q1;Q3{Q1;Q>}Q?IQ?0O4Q?1Q?5O4O4S?`O4p+01SQ?Kp+01RQ2<f2Q2=Q1`O1Q3[Q1BQ1KQ1?Q1?Q1?Q1?Q13Q1?Q1?Q1?Q13Q13Q13Q13Q1?Q13Q13Q13Q1?Q13Q1?Q1?Q13Q13Q13Q13Q=mO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S?aO1O1O1O1O1O1O1O1S?bQ3\Q1BQ?bO2O3S?cg03<5Q3[Q1AQ1KQ14O1Q3\Q1AQ1KQ?aO1O2O3Q3[Q12Q2[O1S?dQ1KQ13Q13Q13Q13Q13Q1?Q1?Q13Q1?Q13Q1?Q13Q1?Q13Q13Q13Q1?Q13Q1SO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S?eQ3\Q?dQ?eO2O3S?fO2S?gQ1vQ1~Q3{Q1;Q3{Q1;Q?OQ3}Q1;Q2TO2S?hQ?SO4Q2<Q?`O4S?ip+01SQ2^p+01RQ2<f2Q2=Q1`O1O7S?jQ36Q4OQ3}Q1CQ?cO2S?kO2Q1}Q4OQ4QQ1`Q?KO2Q?kO3dQ4SQ1}Q37Q4TQ?cO1Q4RO3dQ36Q4WQ3}Q4VQ2AQ4UQ10Q?gQ1vO4O2S?lO2Q1}Q4WQ4YQ?cO1Q?lO3dg03<aQ4[Q1{Q1~Q3{Q1;Q3{Q1;Q?OQ3}Q1;Q?[O2Q?SO4Q2<Q?`O4p+01SQ75Q1:Q?KQ4mQ?dQ1:Q?fO3O3S?mp+01RQ2<f2Q2=Q1`O1O7O2Q4[Q1{Q1~Q?ip+01SQ?mp+01RQ2<f2Q2=Q1`O1O7O2Q4[Q1{Q?jO2Q4ZQ1;Q1;Q4[Q1{Q1~Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q?4Q?3Q3|O4Q?1Q?2O4Q?PQ3{Q1;Q>}Q3}Q1;Q21Q1:Q1aQ2Np+028Q1KQ14O1O2Q2PO2O2S?nO2Q?0O4O4S?oQ4cQ3{Q1;Q3{Q1;Q?UQ3}Q1;p+027O2S?pQ>yO4Q>zQ3{Q1;Q>{Q3}Q1;p+01oO2S?qQ>|O4S?rO4S?sO4Q2<Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q3|Q?BQ3|O4S?tQ3}Q1;Q21Q1:p+029O2S?uO2Q?AO4Q>~Q3{Q1;Q?>Q6dQ??O4O4Q3}Q1;Q21Q1:Q1ap+02:Q1cO2S?vO2S?wO2Q3{Q1;Q3{Q1;Q?7Q?IQ?8O4Q?9Q?RO4O4S?xO4p+01TQ?mp+01SQ2<f3Q2=Q1`O1O7O2pB012AQ?[Q2Tf0O5Q9zQ1;Q4[Q1{Q1~Q3{Q1;Q3{Q1;Q?oQ?hQ?sO4Q2<Q?xO4S?yp+01Tf0p+01SQ2<f3Q2=Q1`O1O7O2pB012CQ?mQ2^g03>NQ?JQ2]Q?dQ?fQ36Q10Q2]O2O5O4O5Q:RQ1`Q?_Q?jQ;eQ1FQ>jQ1|Q1EQ1EQ1|Q1;Q1;Q1|Q1;Q1;Q1|Q1;Q1;Q1FQ1}Q1{Q1~Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q??Q>xQ3|O4Q>~Q?>O4Q3}Q1;p+029O2Q3{Q1;Q?tQ3}Q1;Q>oO2Q?AO4O4Q?hQ3{Q1;Q3{Q1;Q3{Q1;Q3|Q?QQ3|O4Q3}Q1;p+02:O2Q?:O4Q?pQ3{Q1;Q?7Q?1Q?8O4O4O4Q2<Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q3|Q?qQ3|O4Q3}Q1;Q>mO2Q>{O4Q3}Q1;p+028O2S?zQ3{Q1;Q?UQ6dQ>yO4O4Q3}Q1;Q>lO2Q3{Q1;Q3{Q1;Q3{Q1;Q3|Q?3Q3|O4S?{Q?IQ?2O4Q?PQ3{Q1;Q>}Q?@Q?0O4O4O4O4p+01WQ2^p+01VQ2<f6Q2=Q1`O1O7Q>nO3Q>pO2pB0120O2pB0121O2pB0122O2pB0123O2O2Q1FQ>qQ1|Q1EQ1EQ1|Q1;Q1;Q1FQ1}Q1{Q1~Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q3{Q1;Q?;Q?QQ3|O4Q?9Q?:O4Q?pQ3{Q1;Q?7Q3}Q1;Q>tO2Q?8O4O4Q?hQ3{Q1;Q3{Q1;Q?tQ?zQ?AO4Q>~Q3{Q1;Q?>Q>xQ??O4O4O4Q2<Q3{Q1;Q3{Q1;Q3{Q1;Q?{Q3}Q1;Q>sO2Q?2O4Q?PQ3{Q1;Q>}Q6dQ?0O4O4Q3}Q1;Q>rO2Q3{Q1;Q3{Q1;Q?UQ?IQ>yO4Q>zQ?rO4O4O4p+01UQ2^p+01TQ2<f4Q2=Q1`O1O7Q>uO3Q>vO2pB0120O2pB0123S?|O2S?}O2Q;CQ>qQ?}fXQ;DQ1EQ?|f2Q;DQ1;Q1;Q1FQ1}Q1{Q1~Q?yp+01TQ2^p+01SQ2<f3Q2=Q1`O1O7Q1~Q20Q2TQ?wp+026p+025p+024p+023p+022Q?up+027Q2XQ?nf0p+01op+01np+01mp+01lp+01kp+01jp+01ip+01hp+01gp+01fp+01ep+01dp+01cp+01bp+01ap+01`p+01_p+01^p+01]OOp+01TQ2^p+01SQ2<f3Q2=Q1`O1O7O3Q1FQ2>Q1dQ2@Q2AQ10Q10Q1Xp+02:Q1\O2p+02:O4Q2KO3p+01Rf3O3Q1FQ2LQ1`p+01Rf3O3Q1FQ2MQ1FQ1_Q1`f3Q?vQ1dQ1eQ1fQ1ip+01\O2Q1dQ1eQ1jQ?nO1Q1dQ1eQ1jp+01ZO1Q1dQ1eQ1jp+01YO1Q1dQ1eQ1jp+01XO1Q1dQ1eQ1jp+01WO1Q1kQ1eO1O3O3O3O3O3O3O4Q1FQ1_Q1`f3Q2IQ1dQ1eQ1jp+027O1Q1kQ1eO1O3O4Q1_Q1`f3Q2FQ1dQ1eQ1jQ?uO1Q1kQ1eO1O3O4O2O2O2O2O2O2pB0120Q6TQ;CQ1}Q1{Q?jQ1~Q20Q2TQ?Yp+025p+024p+023p+022p+021Q?Vp+026Q2XQ?NQ6Tp+01np+01mp+01lp+01kp+01jp+01ip+01hp+01gp+01fp+01ep+01dp+01cp+01bp+01ap+01`p+01_p+01^p+01]p+01\OOp+01SQ2^p+01RQ2<f2Q2=Q1`O1O7S?~O3Q1FQ2>Q1dQ2@Q2AQ10Q10Q1Xp+029Q1\O2p+029O4Q2KO3p+01Qf2O3S@0Q1FQ2LQ1`p+01Qf2O3S@1Q1FQ1oQ1`f2O2S@2Q1FQ1_Q1`f2Q?XQ1dQ1eQ1fQ1ip+01[O2Q1dQ1eQ1jQ?NO1Q1dQ1eQ1jp+01YO1Q1dQ1eQ1jp+01XO1Q1dQ1eQ1jp+01WO1Q1dQ1eQ1jp+01VO1Q1kQ1eO1O3O3O3O3O3O3O4S@3Q1FQ1_Q1`f2Q2IQ1dQ1eQ1jp+026O1Q1kQ1eO1O3O4S@4Q1_Q1`f2Q2FQ1dQ1eQ1jQ?VO1Q1kQ1eO1O3O4S@5O2S@6O2S@7O2S@8O2S@9O2Q36Q1{Q?~O2Q;CQ@0Q@9f4Q;CQ@1Q@8f3Q;CQ@2Q@7fAQ;CQ@3Q@6f6Q;CQ@4Q@5f8f@O4O4O4O4O4O4O4O4O4O3O4OBi2U3sfEpB212UOBpB212Ui2V2m0pB212Vi2W2WMpB212Wi2X2MUpB212Xi2Y4zhI1pB212Yi2Z2FRpB212Zi2[4zhD4pB212[i2\2DApB212\i2]4zhD3pB212]i2^5Hl_stpB212^i2_5Ha_stpB212_i2`5Hn_stpB212`i2a3zhTpB212ai2b4zhS1pB212bi2c4zhL4pB212ci2d2CHpB212di2e2MIpB212ei2f2HBpB212fi2g4zhB1pB212gOBOBpB212Ui2h2m1pB212hpB212WpB212Xi2i4zhI0pB212ii2j2DLpB212ji2k4zhD2pB212kpB212Zi2l4zhD1pB212lpB212^pB212_pB212`pB212ai2m4zhS2pB212mi2n4zhL3pB212npB212dpB212epB212fi2o4zhB0pB212oOBOBpB212Ui2p3INRpB212ppB212NpB212IpB212NpB212NpB212IpB012Nn0112>01020101f0O1pB212NpB212>OBpB212VpB212WpB212Xi2q3zhIpB212qpB212\i2r4zhD0pB212rpB212bi2s4zhL2pB212spB212ji2t3zhDpB212ti2u3zhSpB212ui2v4zhL1pB212vpB212^pB212_pB212`pB212ai2w4zhS0pB212wi2x4zhL0pB212xpB212dpB212epB212fi2y3zhBpB212ypB212ui2z3zhLpB212zOBOBpB212UOBpB212UOBpB212UOBpB212UOBpB212UOBpB212Ui2{2EUpB212{Q2af0O6pB212IpB212WpB212Xi2|3SZ2pB012|i2}3SZ1pB012}f1f0O2n2111000010121000000i2~1ipB212~Q1zQ1`Q1{Q1uQ1FQ1xQ1|Q1EQ1EQ1|Q1;Q1;Q1|Q1;Q1;Q1|Q1;Q1;Q1FQ1}Q1{f4Q1~Q20Q26Q2Vfaf`f_f^f]Q2Wfbf2f1f0fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHOOf?Q2:f>Q2<f3Q2=Q1`O1O7O3Q1FQ2>Q2_f=f3O3Q1FQ2LQ1`f=f3O3Q1FQ2Mg03@8S@:f3fefGQ2YfEfDfCfBO8O2O2O2O2pB0120O2pB0121O2pB0122O2pB0123O2O2Q1FQ1FQ1GQ1vf`O2Q1Gf`Q1wO2O2Q1|Q1EQ1EQ1|Q1;Q1;Q1FQ1}Q1{f2g03AcQ2TQ21Q1:Q1afcQ1cO2O2f_f^f]f\f[Q21Q1:fbO2S@;f`Q2XQ21Q1:Q1aQ2NfaQ1KQ14O1O2Q2PO2O2S@<f0fXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFf=f<g03CLf1OSO3Q1FQ2>Q1dQ2@Q2AQ10Q10Q1XfcQ1\O2fcO4Q2KO3f;f1O3Q1FQ2LQ1`f;f1O3Q1FQ2`Q1FQ@:f1fcfEQ@<fCfBfAf@O8Q1FQ1_Q1`f1Q1mQ1dQ1eQ1jf`O1Q1kQ1eO1O3O4Q1_Q1`f1Q1nQ1dQ1eQ1jQ@;O1Q1kQ1eO1O3O4O2O2O2O2O2O2pB0120O2pB0123O2O2O2pB0124Q1~Q20Q26Q21Q1:Q1af`Q1cO2O2f\f[fZfYfXQ21Q1:f_O2f]Q21Q1:f^O2fWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCOOf:Q2af9Q2<f8Q2=Q1`O1O7O3epB012epB012jpB012\pB012Zi303SPHpB0130i313LOSpB0131i322N0pB0132i332BDpB0133pB012Di342fcpB0134i351FpB0135i362v2pB0136i372v1pB0137i383crapB0138i392c0pB0139i3:2c1pB013:i3;2c2pB013;i3<2j8pB013<i3=2j0pB013=i3>2t6pB013>i3?2t5pB013?i3@2t4pB013@i3A2t3pB013Ai3B3s11pB013Bi3C3s10pB013Ci3D2s9pB013Di3E2s8pB013Ei3F2s7pB013Fi3G2s6pB013Gi3H2s5pB013Hi3I2s4pB013Ii3J2s3pB013Ji3K2s2pB013Ki3L2a7pB013Li3M2a6pB013Mi3N2a5pB013Ni3O2a4pB013Oi3P2a3pB013Pi3Q2a2pB013Qi3R2a1pB013Ri3S2t2pB013Si3T2t1pB013Ti3U2t0pB013Ui3V2tppB013Vi3W2gppB013Wi3X2dwpB013Xi3Y2bdpB013YpB012Ei3Z3usppB013Zo").
Qed.

(* S3: 0x8561c .. 0x85628, after calloc #1 (a0 = C): mv s2,a0 (no test since #16543), to the call of calloc #2 *)
Lemma fzf_w3 : forall (sp n C : Z) (gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem),
  0 < C < 2^64 ->
  evt bsegs (fun ms => ms = entry_st (wz 0x8562c) (wz sp) gp tp t0 t1 t2 (wz n) s1 (wz 1) (wz n) a2 a3 a4 a5 a6 a7
                             (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc RT_iface.e_calloc m)
    (MS (mkR (wz 0x8561c) (wz sp) gp tp t0 t1 t2 (wz n) s1 (wz C) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (ret_pc (wz 0x8561c)) fc None m (seg_rom bsegs)).
Proof.
  ltac2:(KReplay.run1 (kr_t_Zf_h_fuzz ()) [] "p%1p%2p%3p'2g0000S10Q10Q10g000NS11g0011S12g001OS13Q13Q13Q13Q13Q13g0024S14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;g0039Q12g003eS1<Q13Q14O1O1S1=O1S1>Q1;O2Q11Q12Q18O1S1?O1S1@Q1;g004JS1AQ11Q12Q16O1O1O1pB1000g004lS1Bg006AS1Cg005cS1DfNO2Q1CfNg006]g007:S1EQ13Q14O1O1S1FQ1EQ19O1S1GO2S1HO2O2g00]NQ1;g00XSg00Q4S1IQ1:Q1EQ13Q13Q1<Q1<Q1<Q13Q13Q13Q13Q1<Q1<Q13Q1<Q13Q1<Q17O1O1O1O1O1O1O1O1O1S1JO1O1O1O1O1O1O1S1KO2S1LO1S1MQ1Lg00]jQ1Kg00_VQ1FQ1GO2Q1CQ1DQ1FO2g005GS1NQ1DQ1GO2Q1CQ1DQ1HO2pB1000pB1000Q1NQ1DQ1FO2S1Og00`>S1Pg00`ZQ1FQ1Gf1O3pB0000i202HapB0120Q1OQ1PQ1NQ1DQ1HO2pB1000pB1120g00BMg00a>S1QO1g002YQ1QO1g00ajQ10O1g00bHQ10O1g00bfg00cJS1RQ10O1g00d5S1Sg00dTS1TQ1Tg00e4S1Ug00eTS1VQ1RQ10O1Q1SQ1TQ1TQ1Ug00f8S1WQ10g00fcS1XQ10Q1DO2g00gFQ1XQ10Q1KO2S1YO4g00gmS1ZO7Q1VQ1RQ10O1Q1SQ1TQ1TQ1UQ1WQ10Q1Yg00hMg00i4Q10Q1XQ10Q1FO2Q1:O3O4Q1ZO7O7g00iWQ1RQ10O1Q1UO2g00j9f0f2g00jkS1[g00kES1\g00keS1]O2g00MTS1^Q1\g00lEf0f2O2Q1]O3dg00m1Q10Q1Df1O3O4i214__ffpB2121i228__varmappB2122i235__witpB2123Q1BQ1NQ1DQ1KO2Q1CQ1KQ1HO2O2f0i247__arithpB2124i257__sat12pB2125i267__sat13pB2126Q1[Q10Q1DO2O3O4Q1^Q1;Q1LQ1MO3g00mPQ1;Q1LQ1;g00JQS1_g009\S1`g00L3S1aQ1^Q1af0g00MnS1bg00OQS1cQ1IQ1:Q1EQ13Q13Q1<Q1<Q13Q1<Q1JO1O1S1dO1S1eO1O1O1O1O2S1fQ1IQ1:fTO2S1gfQfPfOfNfMQ1IQ1:fSO2S1hfLQ1IQ1:Q1EQ14O1O2S1iQ1hfJfIfHfGfFfEQ1IQ1:fRO2S1jfCfBfAf@f?f>f=f<f;f:f9f8f7OOf6Q1IQ1:Q1EQ13Q13Q13Q1<Q1<Q1<Q1<Q13Q1<Q1<Q13Q1<Q13Q1<Q1<Q13Q1=O1S1kO1S1lO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1mO2S1nf5g00QZQ1;O1S1of4g00R<S1pQ1`O1O7O3i272mspB0127S1qQ1bQ1cQ1LQ1hfPfOfNfMfLQ1jfKQ1IQ1:fQO2S1rfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6OOS1sf5f0f4Q1of3Q1pQ1`O1O7O3i281bpB0128g012nS1tQ1;g01N\S1uQ1IQ1:fPO2S1vg01JJS1wQ12Q13Q13Q1<Q14O1O1S1xO1O1S1yg0158S1zQ1yQ1Dg015[S1{Q1yQ1DO2O3S1|O2S1}O2Q1;Q1^Q1;f0Q1rO3pB0128S1~Q1tQ1;Q1IQ1:g00;BS20fPQ1}O2O2Q1~Q1tQ10fPQ10Q1^Q1;Q1IQ1:f0O2S21Q1rO3i291zpB0129Q1[Q1;Q1vO2Q1^Q1;Q1vQ1vO3eQ20fPQ1DO2g03E5S22fPO1O6Q1IQ1:Q20g012DS23Q1:Q1vO2Q1}O2O2g01PHS24fPQ1}O2O6g019jS25g01R;S26Q1vg01K2S27Q1yQ1:Q1|O3S28O3S29g01RgS2:Q1vQ1yQ1|O3O6Q1^Q1;Q29Q1vQ1;eO3g01=WS2;Q1`Q1qQ1sf5Q1Lf4Q1of3Q1pQ1`O1Q1zQ1?Q1EQ1<Q1<Q13Q13Q1<Q13Q13Q13Q1<Q13Q13Q1<Q13Q13Q13Q1kO1O1O1O1O1O1O1O1S2<O1O1O1O1O1O1O1O1S2=Q1{Q1?Q2=O2O3S2>g01TUS2?Q26Q1zQ1>Q1EQ13Q1<Q15O1O1O1Q1{Q1>Q1EQ2<O1O2O3Q1zQ1>Q1EQ1kO1S2@Q1{Q1>Q2@O2O3Q1|O4S2AQ1EQ15O1S2BQ1bg01@1S2CQ1;Q2CQ1;Q2CQ1;Q2CQ1;Q2CQ1;Q2CQ1;g01@^Q1;O1S2Dg01AKS2EQ1;f6O2Q2DO4Q2EQ1;fFO2S2FQ2DO4Q2EQ1;fLO2S2GQ2CQ1;Q2DQ2EQ1;f>O2Q2DO4S2HO4Q2EQ1;fPO2S2IQ2CQ1;Q2CQ1;Q2DQ2EQ1;fBO2Q2DO4S2JQ2EQ1;fJO2S2KQ2CQ1;Q2DQ2EQ1;f:O2Q2DO4S2LO4S2MO4Q2EQ1;Q1LO2S2NQ2CQ1;Q2CQ1;Q2CQ1;Q2DQ2EQ1;fDO2Q2DO4S2OQ2EQ1;fKO2S2PQ2CQ1;Q2DQ2EQ1;f<O2Q2DO4S2QO4Q2EQ1;fNO2S2RQ2CQ1;Q2CQ1;Q2DQ2EQ1;f@O2Q2DO4S2SQ2EQ1;fHO2S2TQ2CQ1;Q2DQ2EQ1;f8O2Q2DO4S2UO4S2VO4O4Q1oQ2CQ1;Q2CQ1;Q2CQ1;Q2CQ1;Q2DQ2EQ1;fEO2Q2DO4S2WQ2EQ1;Q1jO2S2XQ2CQ1;Q2DQ2EQ1;f=O2Q2DO4S2YO4Q2EQ1;fOO2S2ZQ2CQ1;Q2CQ1;Q2DQ2EQ1;fAO2Q2DO4S2[Q2EQ1;fIO2S2\Q2CQ1;Q2DQ2EQ1;f9O2Q2DO4S2]O4S2^O4Q2EQ1;Q1hO2S2_Q2CQ1;Q2CQ1;Q2CQ1;Q2DQ2EQ1;Q1rO2S2`Q2DO4Q2`Q2CQ1;Q2DQ2EQ1;f;O2Q2DO4S2aO4Q2EQ1;fMO2S2bQ2CQ1;Q2CQ1;Q2DQ2EQ1;f?O2Q2DO4S2cQ2EQ1;fGO2S2dQ2CQ1;Q2DQ2EQ1;f7O2Q2DO4S2eO4O4O4O4f5Q1IQ1:Q1EQ13Q13Q13Q13Q1dO1S2fO1O1O1O1O2S2gf4Q1of3Q1pQ1`O1O7Q1[Q1AQ1@O1S2hQ2EQ1@Q2>O2S2iO2Q1^Q2hg01AmS2jQ1`Q1LO2Q2iO3dQ1[Q1\g01BoS2kO2S2lQ1^Q1\g01COS2mQ2>O1Q2kO3dQ1[Q1Ag00UNg01DOS2nQ10O2S2oO1S2pQ2EQ2og00UnS2qQ2nQ10Q2AQ2BO4O2S2rO2Q1^Q2pg01E;S2sQ2>O1Q2rO3dg01ElS2tQ1;Q1;g01GWS2uQ1aQ1bQ2CQ1;Q2CQ1;Q2CQ1;Q2CQ1;Q2CQ1;Q2eQ2dQ2DO4Q2bQ2cO4Q2EQ1;fQO2S2vQ2CQ1;Q2CQ1;Q2DQ2EQ1;fCO2Q2DO4Q2PQ2aO4S2wO4Q2NQ2CQ1;Q2CQ1;Q2WQ2GQ2YO4Q2ZQ2^O4O4S2xQ1oQ2CQ1;Q2CQ1;Q2CQ1;Q2CQ1;Q2DQ2FQ2DO4S2yQ2_Q2HO4Q2IQ2MO4S2zQ2EQ1;Q1gO2S2{Q2CQ1;Q2CQ1;Q2CQ1;Q2DQ2EQ1;f0O2S2|Q2DO4Q2XQ2QO4Q2RQ2VO4O4O4f6Q2gf5Q1of4Q1pQ1`O1O7O2i2:1tpB012:Q25Q26Q1rQ28O3Q1rf0O5Q1tQ1;Q1ug03;PS2}Q1wQ1yQ1zQ1yQ1EQ14O1Q1{Q1yQ1EQ14O1O2O3S2~O2S30O2Q1;Q1^Q1;f0Q1iO3pB0128S31Q1tQ1;Q1IQ1:Q20Q1DQ30O2O2Q31Q1[Q1;Q1iO2Q1^Q1;Q1iQ1iO3eQ1IQ1:Q20Q23Q1:Q1IQ1:Q1DO2O2Q30O2O2Q24Q1DQ30O2O6Q25Q26Q2}Q27Q1yQ1:Q2~O3O3S32Q2:Q2}Q1yQ2~O3O6Q1^Q1;Q32Q1iQ1;eO3Q2;Q1`Q1aQ1^Q1af0Q1bQ1cQ1fQ1IQ1:fUO2S33fRfQfPfOfNQ1gfMQ1iQ1gfKfJfIfHfGfFQ1hfDfCfBfAf@f?f>f=f<f;f:f9f8OOf7Q1nf6Q1of5Q1pQ1`O1O7O3pB0127Q2CQ1;Q2xQ1oQ2CQ1;Q2zQ2{Q2CQ1;Q2CQ1;Q2CQ1;Q2DQ2XQ2DO4S34Q2XQ2QO4Q2RQ2VO4O4O4f6Q2gf5Q1of4Q1pQ1`O1Q1zQ1?Q1EQ1<Q1<Q13Q13Q1<Q13Q13Q13Q1<Q13Q1<Q13Q13Q13Q19O1S35O1O1O1O1O1O1S36O1O1O1O1O1O1O1O1S37Q1{Q1?Q37O2O3S38Q2?Q26Q1zQ1>Q2@Q1{Q1>Q1EQ36O1O2O3Q1zQ1>Q1DQ1{Q1>Q1EQ18O1O2O3Q2~O4S39Q2BQ1bQ2CQ1;Q2xQ1oQ2CQ1;Q2zQ2{Q2CQ1;Q2CQ1;Q34Q2EQ1;Q1iO2S3:Q2QO4Q2RQ2VO4O4O4f6Q1IQ1:Q1EQ13Q13Q1<Q2fO1O1O1O1O2S3;f5Q1of4Q1pQ1`O1O7Q1[Q2hQ2EQ1@Q38O2S3<O2Q1^Q2hQ2jQ1`Q2gO2Q3<O3dQ2lQ1^Q1\Q2mQ38O1Q2kO3dQ1[Q2pQ2EQ2oQ2qQ2nQ10Q39Q2BO4O2S3=O2Q1^Q2pQ2sQ38O1Q3=O3dQ2tQ1;Q1;Q2uQ1aQ1bQ2CQ1;Q2CQ1;Q2CQ1;Q2CQ1;Q2CQ1;Q2UQ2TQ2DO4Q2RQ2SO4S3>Q2EQ1;fRO2S3?Q2CQ1;Q2OQ2GQ2QO4S3@O4Q2NQ2CQ1;Q2CQ1;Q2yQ2bQ2HO4Q2IQ2MO4S3AO4S3BQ1oQ2CQ1;Q2CQ1;Q2CQ1;Q2CQ1;Q2DQ2dQ2DO4S3CQ2{Q2cO4Q2vQ2wO4S3DQ2EQ1;Q33O2S3EQ2CQ1;Q2CQ1;Q2CQ1;Q2DQ2_Q2DO4S3FQ2|Q2YO4Q2ZQ2^O4O4O4f7Q3;f6Q1of5Q1pQ1`O1O7O2pB012:Q32Q1if0O5Q1tQ1;Q1uQ1hQ1}O2Q1;Q1^Q1;f0Q1gO3pB0128S3GQ1tQ1;Q1IQ1:Q20fSQ1}O2O2Q3GQ1tQ10fSQ10Q1^Q1;Q21Q1gO3pB0129Q1[Q1;Q1hO2Q1^Q1;Q1hQ1hO3eQ20fSQ1DO2Q22fSO1O6Q1IQ1:Q20Q23Q1:Q1hO2Q1}O2O2Q24fSQ1}O2O6Q25Q26Q1hQ28O3S3HQ2:Q1hQ1yQ1|O3O6Q1^Q1;Q3HQ1hQ1;eO3Q2;Q1`Q1aQ1^Q1af0Q1bQ1cQ1fQ1IQ1:fVO2S3IfSfRfQfPfOQ33fNQ1iQ33fLfKfJfIfHfGQ1gfEfDfCfBfAf@f?f>f=f<f;f:f9OOf8Q1nf7Q1of6Q1pQ1`O1O7S3JO3pB0127Q2CQ1;Q3BQ1oQ2CQ1;Q3DQ3EQ2CQ1;Q2CQ1;Q3FQ3:Q2YO4Q2ZQ2^O4O4S3KO4f7Q3;f6Q1of5Q1pQ1`O1Q1zQ1?Q1EQ1<Q1<Q13Q13Q1<Q13Q13Q1<Q1<Q13Q1<Q35O1O1O1O1S3LO1O1O1O1O1O1O1O1S3MQ1{Q1?Q3MO2O3S3NQ2?Q26Q1zQ1>Q1EQ1<Q1=O1O1Q1{Q1>Q1EQ3LO1O2O3Q1zQ1>Q1EQ16O1S3OQ1{Q1>Q3OO2O3Q1|O4S3PQ2BQ1bQ2CQ1;Q2CQ1;Q2CQ1;Q3>Q3?Q2CQ1;Q2OQ2{Q2QO4O4Q2NQ3AO4Q1oQ3KO4f7Q1IQ1:Q1EQ13Q13Q13Q1eO1O1O1O1S3QO2S3Rf6Q1of5Q1pQ1`O1O7Q1[Q2hQ2EQ1@Q3NO2S3SO2Q1^Q2hQ2jQ1`Q3;O2Q3SO3dQ2lQ1^Q1\Q2mQ3NO1Q2kO3dQ1[Q2pQ2EQ2oQ2qQ2nQ10Q3PQ2BO4O2S3TO2Q1^Q2pQ2sQ3NO1Q3TO3dQ2tQ1;Q1;Q2uQ1aQ1bQ2CQ1;Q2CQ1;Q2CQ1;Q2CQ1;Q2CQ1;Q2]Q2\Q2DO4Q2ZQ2[O4S3UQ2EQ1;fSO2S3VQ2CQ1;Q2WQ2|Q2YO4O4Q2NQ2CQ1;Q2CQ1;Q3CQ2RQ2cO4Q2vQ2wO4S3WO4Q1oQ2CQ1;Q2CQ1;Q2CQ1;Q2CQ1;Q2DQ2TQ2DO4S3XQ3EQ2SO4Q3?Q3@O4Q2EQ1;Q3IO2S3YQ2CQ1;Q2CQ1;Q2CQ1;Q2DQ2{Q2DO4Q3:Q2HO4Q2IQ2MO4O4S3ZO4f8Q3Rf7Q1of6Q1pQ1`O1O7O2pB012:Q25Q26Q1gQ28O3Q1gf0O5Q1[Q1;Q1fO2Q1^Q1;Q1fQ1fO3eQ1^Q1;g01h@S3[Q1:Q3RQ1IQ1:Q2BO2O3S3\Q1fQ1;eO3Q2;Q1`Q1aQ1^Q1af0Q1bQ1cQ1fQ1IQ1:fWO2S3]fTfSfRfQfPQ3IfOQ1iQ3IfMfLfKfJfIfHQ33fFfEfDfCfBfAf@f?f>f=f<f;f:OOf9Q1nf8Q1of7Q1pQ1`O1O7O3pB0127S3^Q2CQ1;Q2CQ1;Q2CQ1;Q3UQ3VQ2CQ1;Q2WQ3EQ2YO4O4S3_Q2NQ3WO4Q1oQ3ZO4f8Q3Rf7Q1of6Q1pQ1`O1Q1zQ1?Q1EQ1<Q1<Q1<Q1<Q13Q1<Q1<Q1<Q13Q13Q13Q13Q1<Q13Q13Q13Q1<Q13Q1<Q1<Q13Q13Q13Q13Q1<Q13Q1<Q13Q1<Q1xO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S3`O1O1O1O1O1O1O1O1S3aQ1{Q1?Q3aO2O3S3bg03<5Q1zQ1>Q1EQ14O1Q1{Q1>Q1EQ3`O1O2O3Q1zQ12Q1lO1S3cQ1EQ13Q13Q13Q13Q1<Q13Q1<Q13Q1<Q13Q1<Q13Q1<Q13Q13Q13Q1<Q13Q1<Q1<Q14O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S3dQ1{Q3cQ3dO2O3S3eO2S3fQ2BQ1bQ2CQ1;Q2CQ1;Q3_Q2EQ1;Q1fO2S3gQ3WO4Q1oQ3ZO4S3hf8Q1nf7Q1of6Q1pQ1`O1O7S3iQ1[Q2hQ2EQ1@Q3bO2S3jO2Q1^Q2hQ2jQ1`Q3RO2Q3jO3dQ2lQ1^Q1\Q2mQ3bO1Q2kO3dQ1[Q2pQ2EQ2oQ2qQ2nQ10Q3fQ2BO4O2S3kO2Q1^Q2pQ2sQ3bO1Q3kO3dg03<aQ2uQ1aQ1bQ2CQ1;Q2CQ1;Q3_Q2EQ1;Q3\O2Q3WO4Q1oQ3ZO4f8Q3[Q1:Q3RQ27Q3cQ1:Q3eO3O3S3lf7Q1of6Q1pQ1`O1O7O2Q2uQ1aQ1bQ3hf8Q3lf7Q1of6Q1pQ1`O1O7O2Q2uQ1aQ3iO2Q2tQ1;Q1;Q2uQ1aQ1bQ2CQ1;Q2CQ1;Q2CQ1;Q2CQ1;Q2CQ1;Q2LQ2KQ2DO4Q2IQ2JO4Q2EQ1;fTO2Q2CQ1;Q2yQ3YQ2HO4O4S3mQ2|Q2CQ1;Q2CQ1;Q3XQ2ZQ2SO4Q3?Q3@O4S3nO4Q1oQ2CQ1;Q2CQ1;Q2CQ1;Q2CQ1;Q2DQ2\Q2DO4Q3YQ2[O4Q3VQ2CQ1;Q2WQ2bQ2YO4O4Q2EQ1;Q3]O2Q2CQ1;Q2CQ1;Q2CQ1;Q2DQ3EQ2DO4Q3:Q2cO4Q2vQ2wO4O4S3oO4f9Q3lf8Q1of7Q1pQ1`O1O7O2pB012:Q3\Q1ff0O5g02jCQ1;Q2uQ1aQ1bQ2CQ1;Q2CQ1;Q3mQ3gQ3nO4Q1oQ3oO4f9f0f8Q1of7Q1pQ1`O1O7O2i2;1ypB012;Q3lQ1ng03>NQ3QQ1mQ3cQ3eQ1[Q10Q1mO2O5O4O5g030LQ1`Q3^Q3iQ1[Q1aQ3JO2O4OBi2<3sfEpB212<OBpB212<OBpB212<OBpB212<Q1Mf0O6i2=1HpB212=Q1_Q1`Q1aQ1^Q1af0g03AcQ1fQ1jfOfNfMfLfKQ1rfJQ1iQ1rfHfGfFfEfDfCQ1vfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3g03CLf2OSO3pB0127Q1bQ1cQ1LQ1rfNfMfLfKfJQ1vfIQ1IQ1:fOO2fHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4OOf3Q1Mf2Q1of1Q1pQ1`O1O7O3ei2>2HCpB012>i2?1mpB012?i2@2fcpB012@i2A1FpB012Ai2B2t6pB012Bi2C2t5pB012Ci2D2t4pB012Di2E2t3pB012Ei2F3s11pB012Fi2G3s10pB012Gi2H2s9pB012Hi2I2s8pB012Ii2J2s7pB012Ji2K2s6pB012Ki2L2s5pB012Li2M2s4pB012Mi2N2s3pB012Ni2O2s2pB012Oi2P2a7pB012Pi2Q2a6pB012Qi2R2a5pB012Ri2S2a4pB012Si2T2a3pB012Ti2U2a2pB012Ui2V2a1pB012Vi2W2s1pB012Wi2X2t2pB012Xi2Y2t1pB012Yi2Z2t0pB012Zi2[2tppB012[i2\2gppB012\i2]1CpB012]i2^1npB012^i2_2sppB012_o").
Qed.

(* S4: 0x8562c .. 0x85640, after calloc #2 (a0 = U): mv s1,a0, the two tests of #16543 (beqz s2, beqz s1), a0 = s2 = compr, to the call of test_flush *)
Lemma fzf_w4 : forall (sp n C U : Z) (gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem),
  0 < C < 2^64 -> 0 < U < 2^64 -> 0 <= sp -> sp + 8 < 2^63 ->
  evt bsegs (fun ms => ms = entry_st (wz 0x85644) (wz sp) gp tp t0 t1 t2 (wz n) (wz U) (wz C) (wz (sp + 8)) a2 a3 a4 a5 a6 a7
                             (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_test_flush m)
    (MS (mkR (wz 0x8562c) (wz sp) gp tp t0 t1 t2 (wz n) s1 (wz U) a1 a2 a3 a4 a5 a6 a7 (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (ret_pc (wz 0x8562c)) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HC HU SP0 SP1. unfold entry_st, e_test_flush.
  replace (ret_pc (wz 0x8562c)) with (wz 0x8562c) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  zhide.
  zstep.
  zstep. if_cases K; zify_cond K; [exfalso; rewrite ?unsigned_lit in K by lia; lia|].
  zstep. if_cases K2; zify_cond K2; [exfalso; rewrite ?unsigned_lit in K2 by lia; lia|].
  xsteps_to 0x84c74%Z.
  apply evt_done. reflexivity.
Qed.

(* S5: 0x85644 .. 0x85654, after test_flush to the call of test_sync *)
Lemma fzf_w5 : forall (sp n C U clen : Z) (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem),
  0 <= sp -> sp + 16 < 2^63 -> rw_cells bsegs m (sp + 8) [C8 (wz clen)] -> mem_inv bsegs m ->
  evt bsegs (fun ms => ms = entry_st (wz 0x85658) (wz sp) gp tp t0 t1 t2 (wz n) (wz U) (wz C) (wz clen) (wz U) (wz n) a4 a5 a6 a7
                             (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_test_sync m)
    (MS (mkR (wz 0x85644) (wz sp) gp tp t0 t1 t2 (wz n) (wz U) a0 a1 a2 a3 a4 a5 a6 a7 (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (ret_pc (wz 0x85644)) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros SP0 SP1 CELL MI. unfold entry_st, e_test_sync.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  replace (ret_pc (wz 0x85644)) with (wz 0x85644) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  zhide.
  lstep.
  xsteps_to 0x85138%Z.
  apply evt_done. reflexivity.
Qed.

(* S6: 0x85658 .. 0x8565c, after test_sync to free (compr) *)
Lemma fzf_w6 : forall (sp n C U : Z) (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem),
  evt bsegs (fun ms => ms = entry_st (wz 0x85660) (wz sp) gp tp t0 t1 t2 (wz n) (wz U) (wz C) a1 a2 a3 a4 a5 a6 a7
                             (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc RT_iface.e_free m)
    (MS (mkR (wz 0x85658) (wz sp) gp tp t0 t1 t2 (wz n) (wz U) a0 a1 a2 a3 a4 a5 a6 a7 (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (ret_pc (wz 0x85658)) fc None m (seg_rom bsegs)).
Proof.
  intros until m. unfold entry_st, RT_iface.e_free.
  replace (ret_pc (wz 0x85658)) with (wz 0x85658) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  xsteps_to 0x56b70%Z.
  apply evt_done. reflexivity.
Qed.

(* S7: 0x85660 .. 0x85664, after free (compr) to free (uncompr) *)
Lemma fzf_w7 : forall (sp n C U : Z) (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem),
  evt bsegs (fun ms => ms = entry_st (wz 0x85668) (wz sp) gp tp t0 t1 t2 (wz n) (wz U) (wz U) a1 a2 a3 a4 a5 a6 a7
                             (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc RT_iface.e_free m)
    (MS (mkR (wz 0x85660) (wz sp) gp tp t0 t1 t2 (wz n) (wz U) a0 a1 a2 a3 a4 a5 a6 a7 (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (ret_pc (wz 0x85660)) fc None m (seg_rom bsegs)).
Proof.
  intros until m. unfold entry_st, RT_iface.e_free.
  replace (ret_pc (wz 0x85660)) with (wz 0x85660) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  xsteps_to 0x56b70%Z.
  apply evt_done. reflexivity.
Qed.

(* S8: 0x85668 .. 0x85680, the epilogue (shared by the skip path) *)
Lemma fzf_w8 : forall (usp lo : Z) (x1 gp tp t0 t1 t2 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (j0 : list byte) (c8 c2 c1 c0 ra : word) F fc (m : mem),
  stk bsegs m lo (usp + -48) -> lo <= usp - 48 -> 0x7fff7f800000 <= lo -> usp < 2^63 ->
  fzf_frame m usp j0 c8 c2 c1 c0 ra -> mem_inv bsegs m ->
  evt bsegs (fun ms => ms = MS (mkR ra (wz usp) gp tp t0 t1 t2 c0 c1 (wz 0) a1 a2 a3 a4 a5 a6 a7 c2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                 F (ret_pc ra) fc None m (seg_rom bsegs)
                       /\ stk bsegs m lo usp)
    (MS (mkR x1 (wz (usp + -48)) gp tp t0 t1 t2 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz 0x85668) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros ST LO LOS SPH FR MI. unfold fzf_frame in FR.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz (usp + -48)) = usp + -48) by (apply unsigned_lit; lia).
  pose proof (stk_release bsegs m lo (usp + -48) _ ST FR ltac:(lia)) as ST2.
  cbn [cells_size csize Nat.add] in ST2. replace (usp + -48 + Z.of_nat 48) with usp in ST2 by lia.
  zhide.
  do 7 lstep.
  apply evt_done. split; [reflexivity| exact ST2].
Qed.

Lemma site_traces_syncF :
  In [ZA_IINIT_RA; ZHF_FZ_TS_RA] SITE_TRACES /\ In [ZA_UPDW_RA; ZHF_TS_INFL1_RA; ZHF_FZ_TS_RA] SITE_TRACES
  /\ In [ZA_UPDW_RA; ZHF_TS_INFL2_RA; ZHF_FZ_TS_RA] SITE_TRACES.
Proof.
  unfold SITE_TRACES.
  repeat split; apply in_or_app; right; cbn [In]; repeat (first [left; reflexivity | right]).
Qed.

(* ---------- the composition: the section of A/Zf_closed r13 (66432532), the A shape, until B/Zf_closed is frozen;
   then its section, verbatim ---------- *)
Section Closed.
Variable za : zapiF.
Hypothesis HMSG : forall payload, harness_msg payload = harness_msgsF za payload.
Hypothesis HEXIT : forall payload, harness_exit payload = None.
Hypothesis HCLEN : zf_clen_ok za.
Hypothesis ZOK : zapiF_ok za.
Hypothesis HZB : forall n, ZF_MIN <= n <= ZF_MAX -> zf_bound za n = z_bound the_zapi n.
Variable RT : rt_sig.
Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.
Variable IO_FP : list (Z * Z).
Hypothesis RC : rt_contracts RT.
Hypothesis AF_DRV : forall Σ m, ART RT Σ m -> drv_consts m.
Hypothesis OUT_loc : forall so, fp_local IO_FP (OUT_rep so).
Hypothesis ERR_loc : fp_local IO_FP ERR_rep.
Hypothesis IO_img : forall x, in_ranges IO_FP x -> client_static x /\ ~ drv_cell x /\ outside LIB_FP x.
Hypothesis NEEDS : zf_needs RT OUT_rep ERR_rep IO_FP.

Hypothesis TFL : rtest_flush_cpsA za RT OUT_rep ERR_rep IO_FP.
Hypothesis TSY : rtest_sync_cpsA za RT OUT_rep ERR_rep IO_FP.

Local Ltac ul := cbv beta; unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK, FUZZ_STACK, ZHF_TEST_STACK, ZA_STACK, ZF_MIN, ZF_MAX, ZHF_DATA_A, ZHF_DATALEN_A in *; lia.

(* carry a stack cell list H across a call whose preservation fact is PR, by the transport lemma STK *)
Local Ltac stkp STK PR H H' :=
  lazymatch type of H with
  | rw_cells _ ?mi ?a ?cs => pose proof (STK _ mi _ a cs PR ltac:(lia) ltac:(cbn [cells_size csize Nat.add]; lia) H) as H'
  end.

Lemma NLIBF : forall x, outside LIB_FP x -> ~ (ZHF_DATA_A <= x < ZHF_DATA_A + 8) /\ ~ (ZHF_DATALEN_A <= x < ZHF_DATALEN_A + 8).
Proof.
  intros x OL. pose proof (not_in_ranges_of_outside _ _ OL) as NL. unfold ZHF_DATA_A, ZHF_DATALEN_A.
  split; intros Hin; apply NL; [exists 0x5f9ce0, 0x5f9ce8| exists 0x5f9cc0, 0x5f9cc8];
    (split; [unfold LIB_FP; first [do 5 right; left; reflexivity| do 6 right; left; reflexivity]| lia]).
Qed.

Theorem fuzz_one_exit_F : forall (XE : mem -> Prop) (XE_FP : list (Z * Z)),
  xe_ok IO_FP XE XE_FP -> ckexit_contract RT OUT_rep ERR_rep XE -> fuzz_one_exit RT OUT_rep ERR_rep LIB_A XE XE_FP.
Proof using HEXIT.
  intros XE XE_FP _ _. unfold fuzz_one_exit. intros. exfalso.
  match goal with H : harness_exit _ = Some _ |- _ => rewrite HEXIT in H; discriminate H end.
Qed.

Theorem fuzz_one_ret_F : fuzz_one_ret RT OUT_rep ERR_rep IO_FP LIB_A.
Proof using za HMSG HEXIT HCLEN ZOK HZB RT OUT_rep ERR_rep IO_FP RC AF_DRV OUT_loc ERR_loc IO_img NEEDS TFL TSY.
  pose proof (rc_facts RT RC) as AF.
  pose proof site_traces_syncF as (TR1 & TR2 & TR3).
  pose proof (zfn_calloc RT OUT_rep ERR_rep IO_FP NEEDS) as CALLOC. unfold calloc_zhf_contract in CALLOC.
  intros Σ F0 fs0 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m d bs lo
    HXN FD2 A0 A1 TP RA D0 NB BD INL FRS LPOS LMAX CRED S0C LIB0 ERR0 SSP0 ART0 MI0 ST0 LOW LOR SPT SPA SP0 T c Hc Hk.
  subst a0 a1. rewrite HMSG.
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R. pose proof (af_sp0_win RT AF Σ m ART0) as SP0W.
  pose proof (PMfd_mat_stable F0 fs0) as MST.
  set (usp := bv_unsigned sp) in *. set (n := Z.of_nat (length bs)) in *.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  assert (NR : 0 <= n < 67108864) by (unfold n; change (2^26) with 67108864 in NB; lia).
  assert (LO1 : 0x7fff7f800000 <= lo) by ul.
  assert (LO2 : lo + 0x40000 <= usp) by ul.
  assert (USP1 : usp < 2^63) by ul.
  assert (LR0 : forall p k, In (p, k) (rt_live RT Σ) -> 0 < p /\ p + k <= lo /\ (p + k <= 0x10000 \/ SEGTOP_A <= p)).
  { intros p k Hin. destruct (af_live_range RT AF Σ m p k ART0 Hin) as (R0 & R1 & R2). split; [exact R0|]. split; [lia| exact R2]. }
  (* an initial client cell is never in the entry's stack window *)
  assert (NFR : forall x, aclient (rt_live RT Σ) [] usp x -> ~ (lo <= x < usp)).
  { intros x Ha. destruct Ha as [H|[H|[(p & k & Hin & H)|[(f & k & [] & _)|(f & k & [] & _)]]]]; [lia| pose proof (client_static_range x H); ul|].
    destruct (LR0 p k Hin) as (_ & A1 & _). lia. }
  assert (IOS : forall x, in_ranges IO_FP x -> client_static x /\ ~ (ZHF_DATA_A <= x < ZHF_DATA_A + 8) /\ ~ (ZHF_DATALEN_A <= x < ZHF_DATALEN_A + 8)).
  { intros x Hx. destruct (IO_img x Hx) as (CS & _ & OL). split; [exact CS| exact (NLIBF x OL)]. }
  (* the end of both paths *)
  set (KF := fun x => aclient (rt_live RT Σ) [] usp x /\ ~ (ZHF_DATA_A <= x < ZHF_DATA_A + 8) /\ ~ (ZHF_DATALEN_A <= x < ZHF_DATALEN_A + 8) /\ outside IO_FP x).
  assert (FIN : forall c' (Σ' : rts RT) (leaked : list (Z * Z)) (Pm : machine_state -> Prop) (m' : mem),
            ASTA RT Σ' (PMfd F0 fs0) Pm c' ->
            (forall ms, Pm ms -> ret_st ra (wz usp) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz 0) m' ms) ->
            ART RT Σ' m' -> mem_inv bsegs m' -> stk bsegs m' lo usp ->
            agree_on KF m m' -> ERR_rep m' -> (forall so, OUT_rep so m -> OUT_rep so m') ->
            rt_live RT Σ' = leaked ++ rt_live RT Σ -> leak_ok leaked -> rt_frames RT Σ' = [] -> rt_sp0 RT Σ' = rt_sp0 RT Σ ->
            rt_credit RT Σ - FUZZ_COST <= rt_credit RT Σ' ->
            rz bsegs c' T).
  { intros c' Σ' leaked Pm m' Hc' RSP ART' MI' ST' AG' ERR' OUT' LV' LK' FRS' SP' CR'.
    apply Hk. exists Σ', leaked. split; [| split; [exact LV'|]; split; [exact LK'|]; split; [exact FRS'|]; split; [exact SP'| exact CR']].
    apply (ASTA_conseq RT Σ' _ _ _ c' Hc'). intros ms HPm. exists m'. pose proof (RSP ms HPm) as RS. rewrite <- ESP in RS.
    split; [exact RS|]. split; [split; [exact ART'|]; split; [exact MI'| exact ST']|].
    split.
    { intros a Ha Ho. apply AG'. rewrite FRS in Ha. split; [exact Ha|].
      pose proof (NLIBF _ (outside_app_lF _ _ _ Ho)) as (N1 & N2). split; [exact N1|]. split; [exact N2|].
      exact (outside_app_rF _ _ _ Ho). }
    split.
    { apply (LIB_A_statF m m' LIB0). eapply agree_sub; [exact AG'|]. intros x (HL & N1 & N2).
      split; [right; left; exact (proj1 (LIB_img x HL))|]. split; [exact N1|]. split; [exact N2|].
      apply outside_of_not_in_ranges'. intros HIO. destruct (IO_img x HIO) as (_ & _ & OL). exact (not_in_ranges_of_outside _ _ OL HL). }
    split; [exact ERR'| exact OUT']. }
  (* S0: the prologue *)
  rewrite ESP in Hc.
  pose proof (fzf_w0 usp lo n (wz d) ra gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                ST0 ltac:(lia) LO1 USP1 MI0) as W.
  to_cps RT AF W c Hc Σ MST. intros c1 Hc1.
  destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (m1 & j0 & j8 & -> & MU1 & WM1 & MI1 & ST1 & FR1) & Hc1'). clear Hc1 Hc.
  pose proof (compressBound_proofA (wz 0x855e4) (wz (usp + -48)) gp tp t0 t1 t2 (wz n) (wz d) (wz n) (wz n) a2 a3 a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 n ltac:(change (2^30) with 1073741824; lia) eq_refl MI1) as W.
  to_cps RT AF W c1 Hc1' Σ MST. intros c2 Hc2.
  destruct (ASTA_unpack RT Σ _ _ c2 Hc2) as (ms2 & (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & -> & BVAL) & Hc2').
  clear Hc2 Hc1'.
  (* S1 + S2: comprLen, the size test, the two statics *)
  destruct (zhf_cell_rw ZHF_DATA_A m1 seg_rw_dataF) as (v1 & DA1). destruct (zhf_cell_rw ZHF_DATALEN_A m1 seg_rw_datalenF) as (v2 & DL1).
  pose proof (bv_unsigned_in_range 64 a0') as BR. change (bv_modulus 64) with (2^64) in BR.
  assert (EA0 : a0' = wz (bv_unsigned a0')) by (symmetry; apply Z_to_bv_bv_unsigned).
  set (bd := bv_unsigned a0') in *. rewrite EA0 in Hc2'.
  pose proof (fzf_w1 usp n bd (wz d) gp tp t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6'
                j0 j8 s2 s1 s0 ra v1 v2 F fc m1 BR NR ltac:(lia) USP1 FR1 DA1 DL1 MI1) as W.
  to_cps RT AF W c2 Hc2' Σ MST. intros c3 Hc3.
  destruct (ASTA_unpack RT Σ _ _ c3 Hc3) as (ms3 & CASE & Hc3'). clear Hc3 Hc2'.
  (* what the entry's own stores (the frame, the two statics) keep *)
  assert (PRE3 : forall m3, munch [(usp - 48, usp); (0x5f9cc0, 0x5f9cc8); (0x5f9ce0, 0x5f9ce8)] m1 m3 -> wmono bsegs m1 m3 ->
            agree_on KF m m3 /\ ERR_rep m3 /\ (forall so, OUT_rep so m -> OUT_rep so m3) /\ ART RT Σ m3 /\ stk bsegs m3 lo (usp + -48)).
  { intros m3 MU3 WM3.
    assert (AG3 : agree_on (fun x => outside [(usp - 48, usp); (0x5f9cc0, 0x5f9cc8); (0x5f9ce0, 0x5f9ce8)] x) m m3).
    { apply (agree_trans _ m m1 m3).
      - apply (agree_of_munch _ _ _ _ MU1). intros x (X1 & _). cbn [outside]. split; [exact X1| exact I].
      - apply (agree_of_munch _ _ _ _ MU3). intros x Hx. exact Hx. }
    assert (STA3 : forall a : word, in_ranges IO_FP (bv_unsigned a) -> m3 a = m a).
    { intros a Ha. apply AG3. destruct (IOS _ Ha) as (CS & N1 & N2). pose proof (client_static_range _ CS). cbn [outside]. ul. }
    split; [eapply agree_sub; [exact AG3|]; intros x (HA & N1 & N2 & _); pose proof (NFR x HA); cbn [outside]; ul|].
    split; [exact (ERR_loc m m3 ERR0 STA3)|]. split; [intros so HO; exact (OUT_loc so m m3 HO STA3)|].
    split.
    - apply (af_frame RT AF Σ m m3 (usp - 48) ART0 ltac:(ul)); [| exact (wmono_trans bsegs _ _ _ WM1 WM3)]. intros a Ha. apply AG3. cbn [outside].
      split; [intros X; apply Ha; left; ul|]. split; [intros X; apply Ha; right; left; apply client_static_intro; lia|].
      split; [intros X; apply Ha; right; left; apply client_static_intro; lia| exact I].
    - apply (stk_agree_nw bsegs m1 m3 _ _ ST1). apply (agree_of_munch _ _ _ _ MU3). intros x Hx. cbn [outside]. ul. }
  destruct CASE as [(OOR & m3 & b0 & b1 & b2 & -> & MU3 & WM3 & MI3 & FR3)|(INR & m3 & b2 & -> & MU3 & WM3 & MI3 & FR3 & DA3 & DL3)].
  - (* the skip path: size <= 3 or size > 1 MiB *)
    destruct (PRE3 m3 MU3 WM3) as (AG3 & ERR3 & OUT3 & ART3 & ST3).
    pose proof (fzf_w8 usp lo (wz 0x855e4) gp tp t0' t1' t2' (wz n) (wz d) b0 b1 b2 a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6'
                  j0 (wz (bd ≪ 1 + 100)) s2 s1 s0 ra F fc m3 ST3 ltac:(lia) LO1 USP1 FR3 MI3) as W.
    to_cps RT AF W c3 Hc3' Σ MST. intros c4 Hc4.
    assert (EM : harness_msgsF za (map bv_unsigned bs) = []).
    { unfold harness_msgsF, zlength. rewrite length_map. fold n.
      replace ((n <? ZF_MIN) || (ZF_MAX <? n))%bool with true; [reflexivity|]. symmetry. apply orb_true_iff. unfold ZF_MIN, ZF_MAX.
      destruct OOR; [left; apply Z.ltb_lt; lia| right; apply Z.ltb_lt; lia]. }
    rewrite EM. change (evw 2 []) with (@nil event).
    assert (R : rz bsegs c4 T).
    2:{ eapply rz_conseq'; [exact R|]. apply t_eq_sym, t_emit_nil_eq. eapply rz_nonempty. exact R. }
    apply (FIN c4 Σ [] _ m3 Hc4).
    + intros ms (-> & _). unfold ret_st. do 16 eexists. reflexivity.
    + exact ART3.
    + exact MI3.
    + destruct (ASTA_unpack RT Σ _ _ c4 Hc4) as (ms4 & (_ & ST4) & _). exact ST4.
    + exact AG3.
    + exact ERR3.
    + exact OUT3.
    + reflexivity.
    + split; [unfold FUZZ_LEAK; cbn; lia| intros p k []].
    + exact FRS.
    + reflexivity.
    + unfold FUZZ_COST. change (2 ^ 34) with 17179869184. lia.
  - (* the in-range path: 4 <= size <= 1 MiB *)
    destruct (PRE3 m3 MU3 WM3) as (AG3 & ERR3 & OUT3 & ART3 & ST3).
    assert (ESP' : bv_unsigned (wz (usp + -48)) = usp + -48) by (apply unsigned_lit; ul).
    (* the model side: comprLen, test_flush's result, the two messages *)
    set (dl := map bv_unsigned bs).
    assert (DLEN : zlength dl = n) by (unfold dl, zlength; rewrite length_map; reflexivity).
    assert (DLB : Forall (fun b => 0 <= b < 256) dl) by exact (unsigned_bytesF bs).
    pose proof (zfo_bound za ZOK n ltac:(ul)) as ZB. unfold ZBF_MAX, ZF_MAX in ZB.
    set (cl := CLENF za n).
    assert (CLR : 104 <= cl <= 4194404) by (unfold cl, CLENF; lia).
    assert (EBD : bd = zf_bound za n).
    { unfold bd. rewrite (BVAL ltac:(unfold ZH_MAX; lia)), <- (HZB n ltac:(ul)). apply unsigned_lit. lia. }
    assert (ECL : bd ≪ 1 + 100 = cl) by (rewrite EBD, Z.shiftl_mul_pow2 by lia; unfold cl, CLENF; change (2 ^ 1) with 2; lia).
    rewrite ECL in Hc3', FR3.
    destruct (test_flush_pure za dl cl) as [[msg1 clen] buf] eqn:ETF.
    pose proof (HCLEN dl ltac:(rewrite DLEN; ul) DLB) as HC. cbv zeta in HC. rewrite DLEN in HC. fold cl in HC. rewrite ETF in HC.
    destruct HC as (CL2 & BUFL & BUFB).
    assert (EMSG : harness_msgsF za dl = msg1 ++ test_sync_pure za buf clen n).
    { unfold harness_msgsF. rewrite DLEN.
      replace ((n <? ZF_MIN) || (ZF_MAX <? n))%bool with false by (symmetry; apply orb_false_iff; split; apply Z.ltb_ge; ul).
      rewrite (norm8_idF dl DLB). fold cl. rewrite ETF. reflexivity. }
    rewrite EMSG, evw_app.
    eapply rz_conseq'; [| apply t_eq_sym, t_emit_app].
    set (T1 := t_emit (evw 2 (test_sync_pure za buf clen n)) T).
    pose proof (costs_roomF cl n ltac:(lia) ltac:(lia)) as (MC1 & MC2 & MCS & TF0 & TS0).
    (* the frame, in three parts: 8 unused bytes, the comprLen cell P, the saved registers *)
    unfold fzf_frame in FR3.
    apply (rw_cells_app m3 (usp + -48) [CB 8 j0] _) in FR3 as [FA3 FR3]. cbn [cells_size csize Nat.add] in FR3.
    apply (rw_cells_app m3 _ [C8 (wz cl)] _) in FR3 as [FP3 FB3]. cbn [cells_size csize Nat.add] in FB3.
    replace (usp + -48 + Z.of_nat 8) with (usp + -40) in FP3, FB3 by lia.
    replace (usp + -40 + Z.of_nat 8) with (usp + -32) in FB3 by lia.
    (* transport kit for the calls *)
    assert (KFC : forall live' x, (forall e, In e (rt_live RT Σ) -> In e live') -> KF x -> aclient live' [] (usp + -48) x).
    { intros live' x HL (HA & _). apply (aclient_mono (rt_live RT Σ) [] usp live' [] (usp + -48) x HA HL); [intros e []| lia]. }
    assert (IOC : forall live' x, in_ranges IO_FP x -> aclient live' [] (usp + -48) x).
    { intros live' x Hx. right; left. exact (proj1 (IOS x Hx)). }
    assert (STEP_P : forall live' mi mj, (forall e, In e (rt_live RT Σ) -> In e live') -> rt_pres live' [] (usp + -48) mi mj ->
              agree_on KF m mi -> ERR_rep mi -> (forall so, OUT_rep so m -> OUT_rep so mi) ->
              agree_on KF m mj /\ ERR_rep mj /\ (forall so, OUT_rep so m -> OUT_rep so mj)).
    { intros live' mi mj HL PR AGi ERRi OUTi.
      assert (STA : forall a : word, in_ranges IO_FP (bv_unsigned a) -> mj a = mi a) by (intros a Ha; apply PR; exact (IOC live' _ Ha)).
      split; [apply (agree_trans _ m mi mj AGi); exact (agree_of_pres _ _ _ _ _ _ PR (fun x Hx => KFC live' x HL Hx))|].
      split; [exact (ERR_loc mi mj ERRi STA)|]. intros so HO. exact (OUT_loc so mi mj (OUTi so HO) STA). }
    assert (STK_P : forall live' mi mj a cs, rt_pres live' [] (usp + -48) mi mj -> usp + -48 <= a -> a + Z.of_nat (cells_size cs) <= usp ->
              rw_cells bsegs mi a cs -> rw_cells bsegs mj a cs).
    { intros live' mi mj a cs PR A1 A2 HC. apply (rw_cells_agree_nw bsegs _ _ _ _ HC). apply (agree_of_pres _ _ _ _ _ _ PR). intros x Hx. left. ul. }
    assert (STAT_P : forall live' mi mj a (v : word), rt_pres live' [] (usp + -48) mi mj -> (a = ZHF_DATA_A \/ a = ZHF_DATALEN_A) ->
              rw_cells bsegs mi a [C8 v] -> rw_cells bsegs mj a [C8 v]).
    { intros live' mi mj a v PR A1 HC. apply (rw_cells_agree_nw bsegs _ _ _ _ HC). apply (agree_of_pres _ _ _ _ _ _ PR). intros x Hx.
      cbn [cells_size csize Nat.add] in Hx. right; left. apply client_static_intro. ul. }
    assert (COK : forall (Σx : rts RT) (mx : mem), stk bsegs mx lo (usp + -48) -> rt_sp0 RT Σx = rt_sp0 RT Σ -> call_ok RT Σx mx (wz (usp + -48)) lo).
    { intros Σx mx A1 A2. unfold call_ok. rewrite ESP', A2. split; [exact A1|]. split; [exact LOW|]. split; [ul|]. split; [ul|].
      clear - SPA. Z.div_mod_to_equations. lia. }
    assert (UNW : forall r, In r ZHF_ALLOC_RAS -> 0 <= r < 2^64 -> zhf_unwind_ok (wz r) (wz n) (wz (usp + -48))).
    { intros r Hr Rr. split; [rewrite unsigned_lit by lia; exact Hr|]. left. rewrite ESP', unsigned_lit by lia. ul. }
    (* calloc (1, comprLen) -> C *)
    pose proof (CALLOC Σ (PMfd F0 fs0) (wz 0x8561c) (wz (usp + -48)) gp tp t0' t1' t2' (wz n) (wz d) (wz 1) (wz cl) b2 a3' a4' a5' a6' a7'
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' F fc m3 1 cl lo (PMfd_fdfs_only _ _) MST
                  ltac:(change (2^32) with 4294967296; lia) ltac:(change (2^32) with 4294967296; lia) ltac:(lia) eq_refl eq_refl TP
                  ltac:(unfold FUZZ_LIVE in LMAX; lia) ltac:(rewrite Z.mul_1_l; lia)
                  ART3 MI3 (COK Σ m3 ST3 eq_refl) (UNW 0x8561c ltac:(left; reflexivity) ltac:(lia))) as CC.
    apply (cps_realizes bsegs _ _ _ c3 CC Hc3'). clear CC.
    intros c4 (Σ1 & C & Hc4 & LV1 & FRS1 & SP1 & CR1 & C0 & C16 & CTOP).
    destruct (ASTA_unpack RT Σ1 _ _ c4 Hc4) as (ms4 & (m4 & RS4 & (ART4 & MI4 & WM4 & ST4) & PR4 & _ & _ & BZ4) & Hc4'). clear Hc4 Hc3'.
    destruct RS4 as (w0 & w1 & w2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 & F4 & fc4 & ->).
    rewrite ESP' in ST4, PR4. rewrite FRS in PR4. rewrite FRS in FRS1. rewrite Z.mul_1_l in LV1, CR1, CTOP, BZ4.
    destruct (STEP_P (rt_live RT Σ) m3 m4 (fun e He => He) PR4 AG3 ERR3 OUT3) as (AG4 & ERR4 & OUT4).
    stkp STK_P PR4 FA3 FA4. stkp STK_P PR4 FP3 FP4. stkp STK_P PR4 FB3 FB4.
    pose proof (STAT_P _ m3 m4 _ _ PR4 (or_introl eq_refl) DA3) as DA4.
    pose proof (STAT_P _ m3 m4 _ _ PR4 (or_intror eq_refl) DL3) as DL4.
    assert (INC1 : In (C, cl) (rt_live RT Σ1)) by (rewrite LV1; left; reflexivity).
    destruct (af_live_range RT AF Σ1 m4 C cl ART4 INC1) as (_ & CHI & CSEG). rewrite SP1 in CHI.
    assert (CDJ : forall p k, In (p, k) (rt_live RT Σ) -> C + cl <= p \/ p + k <= C).
    { intros p k Hin. exact (af_live_disj RT AF Σ1 m4 C cl p k [] (rt_live RT Σ) ART4 LV1 Hin). }
    (* S3, then calloc (1, size) -> U *)
    pose proof (fzf_w3 (usp + -48) n C gp tp w0 w1 w2 (wz d) e1 e2 e3 e4 e5 e6 e7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 w3 w4 w5 w6 F4 fc4 m4 ltac:(ul)) as W.
    to_cps RT AF W c4 Hc4' Σ1 MST. intros c5 Hc5.
    destruct (ASTA_unpack RT Σ1 _ _ c5 Hc5) as (ms5 & -> & Hc5'). clear Hc5 Hc4'.
    pose proof (CALLOC Σ1 (PMfd F0 fs0) (wz 0x8562c) (wz (usp + -48)) gp tp w0 w1 w2 (wz n) (wz d) (wz 1) (wz n) e2 e3 e4 e5 e6 e7
                  (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11 w3 w4 w5 w6 F4 fc4 m4 1 n lo (PMfd_fdfs_only _ _) MST
                  ltac:(change (2^32) with 4294967296; lia) ltac:(change (2^32) with 4294967296; lia) ltac:(lia) eq_refl eq_refl TP
                  ltac:(rewrite LV1; cbn [length]; unfold FUZZ_LIVE in LMAX; lia) ltac:(rewrite Z.mul_1_l, CR1; lia)
                  ART4 MI4 (COK Σ1 m4 ST4 SP1) (UNW 0x8562c ltac:(right; left; reflexivity) ltac:(lia))) as CC.
    apply (cps_realizes bsegs _ _ _ c5 CC Hc5'). clear CC.
    intros c6 (Σ2 & U & Hc6 & LV2 & FRS2 & SP2 & CR2 & U0 & U16 & UTOP).
    destruct (ASTA_unpack RT Σ2 _ _ c6 Hc6) as (ms6 & (m5 & RS5 & (ART5 & MI5 & WM5 & ST5) & PR5 & _ & _ & BZ5) & Hc6'). clear Hc6 Hc5'.
    destruct RS5 as (x0 & x1 & x2 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & x3 & x4 & x5 & x6 & F5 & fc5 & ->).
    rewrite ESP' in ST5, PR5. rewrite FRS1 in PR5, FRS2. rewrite Z.mul_1_l in LV2, CR2, UTOP, BZ5. rewrite LV1 in LV2. rewrite SP1 in SP2.
    assert (HL1 : forall e, In e (rt_live RT Σ) -> In e (rt_live RT Σ1)) by (intros e He; rewrite LV1; right; exact He).
    destruct (STEP_P (rt_live RT Σ1) m4 m5 HL1 PR5 AG4 ERR4 OUT4) as (AG5 & ERR5 & OUT5).
    stkp STK_P PR5 FA4 FA5. stkp STK_P PR5 FP4 FP5. stkp STK_P PR5 FB4 FB5.
    pose proof (STAT_P _ m4 m5 _ _ PR5 (or_introl eq_refl) DA4) as DA5.
    pose proof (STAT_P _ m4 m5 _ _ PR5 (or_intror eq_refl) DL4) as DL5.
    assert (BC5 : bytes_at bsegs m5 C (repeat z8 (Z.to_nat cl))).
    { apply (bytes_at_agree bsegs m4 m5 _ _ BZ4). apply (agree_of_pres _ _ _ _ _ _ PR5). intros x Hx. rewrite repeat_length in Hx.
      right; right; left. exists C, cl. split; [exact INC1| lia]. }
    assert (INU2 : In (U, n) (rt_live RT Σ2)) by (rewrite LV2; left; reflexivity).
    assert (INC2 : In (C, cl) (rt_live RT Σ2)) by (rewrite LV2; right; left; reflexivity).
    destruct (af_live_range RT AF Σ2 m5 U n ART5 INU2) as (_ & UHI & USEG). rewrite SP2 in UHI.
    assert (UDJ : forall p k, In (p, k) ((C, cl) :: rt_live RT Σ) -> U + n <= p \/ p + k <= U).
    { intros p k Hin. exact (af_live_disj RT AF Σ2 m5 U n p k [] ((C, cl) :: rt_live RT Σ) ART5 LV2 Hin). }
    pose proof (UDJ C cl (or_introl eq_refl)) as UC.
    (* what an agreement with the initial memory on KF gives: the payload, the stack-guard cell, LIB_A *)
    destruct INL as [(pd & kd & INd & PD1 & PD2)|EB]; [| exfalso; assert (n = 0) by (unfold n; rewrite EB; reflexivity); lia].
    assert (DATA_K : forall mi, agree_on KF m mi -> bytes_at bsegs mi d bs).
    { intros mi AGi. apply (bytes_at_agree bsegs m mi _ _ BD). eapply agree_sub; [exact AGi|]. intros x Hx. fold n in Hx.
      destruct (LR0 pd kd INd) as (A0 & A1 & A2).
      split; [right; right; left; exists pd, kd; split; [exact INd| lia]|].
      split; [ul|]. split; [ul|].
      apply outside_of_not_in_ranges'. intros HIO. pose proof (client_static_range x (proj1 (IOS x HIO))). ul. }
    assert (SSP_K : forall (Σx : rts RT) mi, ART RT Σx mi -> agree_on KF m mi -> io_ssp mi).
    { intros Σx mi HA AGi. destruct SSP0 as (g & _ & G). exists g. split; [exact (proj2 (af_got_lib RT AF Σx mi HA))|].
      apply (ro_cells_agree bsegs m mi _ _ G). eapply agree_sub; [exact AGi|]. intros x Hx. cbn [cells_size csize Nat.add] in Hx.
      assert (CS : client_static x) by (apply client_static_intro; lia).
      split; [right; left; exact CS|]. split; [ul|]. split; [ul|].
      apply outside_of_not_in_ranges'. intros HIO. apply (proj1 (proj2 (IO_img x HIO))). unfold drv_cell, SSP_GUARD. right; left. lia. }
    assert (LIB_K : forall mi, agree_on KF m mi -> LIB_A mi).
    { intros mi AGi. apply (LIB_A_statF m mi LIB0). eapply agree_sub; [exact AGi|]. intros x (HL & N1 & N2).
      split; [right; left; exact (proj1 (LIB_img x HL))|]. split; [exact N1|]. split; [exact N2|].
      apply outside_of_not_in_ranges'. intros HIO. destruct (IO_img x HIO) as (_ & _ & OL). exact (not_in_ranges_of_outside _ _ OL HL). }
    assert (ENV_K : forall (Σx : rts RT) mx, ART RT Σx mx -> mem_inv bsegs mx -> stk bsegs mx lo (usp + -48) -> rt_sp0 RT Σx = rt_sp0 RT Σ ->
              rt_frames RT Σx = [] -> agree_on KF m mx -> zhf_env RT Σx mx (wz (usp + -48)) lo).
    { intros Σx mx HA HM HS HP HF AGx. unfold zhf_env. rewrite ESP', HP. split; [exact HA|]. split; [exact HM|]. split; [exact HS|].
      split; [exact LOW|]. split; [ul|]. split; [ul|]. split; [clear - SPA; Z.div_mod_to_equations; lia|]. split; [ul|].
      split; [exact HF| exact (SSP_K Σx mx HA AGx)]. }
    (* S4, then test_flush (compr, &comprLen) *)
    pose proof (fzf_w4 (usp + -48) n C U gp tp x0 x1 x2 g1 g2 g3 g4 g5 g6 g7 (wz d) s3 s4 s5 s6 s7 s8 s9 s10 s11 x3 x4 x5 x6 F5 fc5 m5
                  ltac:(ul) ltac:(ul) ltac:(ul) ltac:(ul)) as W.
    to_cps RT AF W c6 Hc6' Σ2 MST. intros c7 Hc7.
    destruct (ASTA_unpack RT Σ2 _ _ c7 Hc7) as (ms7 & -> & Hc7'). clear Hc7 Hc6'.
    replace (usp + -48 + 8) with (usp + -40) in Hc7' by lia.
    assert (CD_DISJ : C + cl <= d \/ d + n <= C) by (destruct (CDJ pd kd INd); lia).
    assert (PC_DISJ : usp + -40 + 8 <= C \/ C + cl <= usp + -40) by (right; ul).
    assert (LIVE5 : Z.of_nat (length (rt_live RT Σ2)) + 5 <= LIVE_MAX) by (rewrite LV2; cbn [length]; unfold FUZZ_LIVE in LMAX; lia).
    assert (CRED5 : ZHF_TF_COST <= rt_credit RT Σ2) by (rewrite CR2, CR1; lia).
    assert (INCH5 : exists p k, In (p, k) (rt_live RT Σ2) /\ p <= d /\ d + n <= p + k)
      by (exists pd, kd; split; [rewrite LV2; right; right; exact INd| split; [exact PD1| exact PD2]]).
    pose proof (TFL Σ2 F0 fs0 (wz 0x85644) (wz (usp + -48)) gp tp x0 x1 x2 (wz n) (wz U) (wz C) (wz (usp + -40)) g2 g3 g4 g5 g6 g7
                  (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11 x3 x4 x5 x6 F5 fc5 m5 C (usp + -40) d n cl dl lo
                  FD2 eq_refl eq_refl TP ltac:(ul) DLEN DLB eq_refl (conj DA5 DL5)
                  ltac:(unfold dl; rewrite to_bytes_unsignedF; exact (DATA_K m5 AG5)) D0
                  INCH5
                  ltac:(rewrite to_bytes_zerosF; exact BC5) C0 INC2
                  ltac:(rewrite ESP'; lia) FP5 (fun Σx mx H => proj1 (AF_DRV Σx mx H))
                  CD_DISJ PC_DISJ ERR5 (ENV_K Σ2 m5 ART5 MI5 ST5 SP2 FRS2 AG5) (LIB_K m5 AG5) LIVE5 CRED5) as CT.
    rewrite ETF in CT.
    apply (CT T1 c7 Hc7'). clear CT.
    intros c8 (Σ3 & lk1 & v8 & Hc8 & LV3 & LK1 & LKP1 & FRS3 & SP3 & CR3).
    destruct (ASTA_unpack RT Σ3 _ _ c8 Hc8) as (ms8 & (m6 & RS6 & (ART6 & MI6 & ST6) & PR6 & BUF6 & FP6 & ERR6 & OUT6') & Hc8'). clear Hc8 Hc7'.
    destruct RS6 as (y0 & y1 & y2 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & y3 & y4 & y5 & y6 & F6 & fc6 & ->).
    rewrite ESP' in ST6, PR6. rewrite FRS2 in PR6. rewrite SP2 in SP3.
    (* transport kit for the two harness calls (footprint W ++ IO_FP) *)
    assert (KF_CH : forall q k x, q + k <= lo -> (q + k <= 0x10000 \/ SEGTOP_A <= q) ->
              (forall p k', In (p, k') (rt_live RT Σ) -> q + k <= p \/ p + k' <= q) -> KF x -> ~ (q <= x < q + k)).
    { intros q k x Q1 Q2 Q3 (HA & _) X.
      destruct HA as [H|[H|[(p & k' & Hin & H)|[(f & k' & [] & _)|(f & k' & [] & _)]]]]; [ul| pose proof (client_static_range x H); ul|].
      destruct (Q3 p k' Hin); lia. }
    assert (STEP_FP : forall live' W mi mj, (forall e, In e (rt_live RT Σ) -> In e live') -> rt_pres_fp live' [] (usp + -48) (W ++ IO_FP) mi mj ->
              (forall x, KF x -> outside W x) -> agree_on KF m mi -> agree_on KF m mj).
    { intros live' W mi mj HL PR HW AGi. apply (agree_trans _ m mi mj AGi). apply (agree_of_pres_fp _ _ _ _ _ _ _ PR).
      intros x Hx. split; [exact (KFC live' x HL Hx)|]. apply outside_app_alib; [exact (HW x Hx)| exact (proj2 (proj2 (proj2 Hx)))]. }
    assert (STK_FP : forall live' W mi mj a cs, rt_pres_fp live' [] (usp + -48) (W ++ IO_FP) mi mj -> usp + -48 <= a -> a + Z.of_nat (cells_size cs) <= usp ->
              (forall x, a <= x < a + Z.of_nat (cells_size cs) -> outside W x) -> rw_cells bsegs mi a cs -> rw_cells bsegs mj a cs).
    { intros live' W mi mj a cs PR A1 A2 HW HC. apply (rw_cells_agree_nw bsegs _ _ _ _ HC). apply (agree_of_pres_fp _ _ _ _ _ _ _ PR).
      intros x Hx. split; [left; ul|]. apply outside_app_alib; [exact (HW x Hx)|].
      apply outside_of_not_in_ranges'. intros HIO. pose proof (client_static_range x (proj1 (IOS x HIO))). ul. }
    assert (HL2 : forall e, In e (rt_live RT Σ) -> In e (rt_live RT Σ2)) by (intros e He; rewrite LV2; right; right; exact He).
    assert (AG6 : agree_on KF m m6).
    { apply (STEP_FP (rt_live RT Σ2) _ m5 m6 HL2 PR6); [| exact AG5]. intros x Hx. cbn [outside].
      split; [exact (KF_CH C cl x ltac:(ul) CSEG CDJ Hx)|]. split; [| exact I]. pose proof (NFR x (proj1 Hx)). ul. }
    pose proof (fun so HO => OUT6' so (OUT5 so HO)) as OUT6.
    assert (FA6 : rw_cells bsegs m6 (usp + -48) [CB 8 j0]).
    { apply (STK_FP _ _ m5 m6 _ _ PR6); [lia| cbn [cells_size csize Nat.add]; lia| | exact FA5].
      intros x Hx. cbn [cells_size csize Nat.add] in Hx. cbn [outside]. ul. }
    assert (FB6 : rw_cells bsegs m6 (usp + -32) [C8 s2; C8 s1; C8 s0; C8 ra]).
    { apply (STK_FP _ _ m5 m6 _ _ PR6); [lia| cbn [cells_size csize Nat.add]; lia| | exact FB5].
      intros x Hx. cbn [cells_size csize Nat.add] in Hx. cbn [outside]. ul. }
    assert (BU6 : bytes_at bsegs m6 U (repeat z8 (Z.to_nat n))).
    { apply (bytes_at_agree bsegs m5 m6 _ _ BZ5). apply (agree_of_pres_fp _ _ _ _ _ _ _ PR6). intros x Hx. rewrite repeat_length in Hx.
      split; [right; right; left; exists U, n; split; [exact INU2| lia]|]. apply outside_app_alib.
      - cbn [outside]. split; [lia|]. split; [ul| exact I].
      - apply outside_of_not_in_ranges'. intros HIO. pose proof (client_static_range x (proj1 (IOS x HIO))). ul. }
    (* S5, then test_sync (compr, comprLen, uncompr, size) *)
    pose proof (fzf_w5 (usp + -48) n C U clen gp tp y0 y1 y2 v8 h1 h2 h3 h4 h5 h6 h7 s3 s4 s5 s6 s7 s8 s9 s10 s11 y3 y4 y5 y6 F6 fc6 m6
                  ltac:(ul) ltac:(ul) ltac:(replace (usp + -48 + 8) with (usp + -40) by lia; exact FP6) MI6) as W.
    to_cps RT AF W c8 Hc8' Σ3 MST. intros c9 Hc9.
    destruct (ASTA_unpack RT Σ3 _ _ c9 Hc9) as (ms9 & -> & Hc9'). clear Hc9 Hc8'.
    assert (INC3 : In (C, cl) (rt_live RT Σ3)) by (rewrite LV3; apply in_or_app; right; exact INC2).
    assert (INU3 : In (U, n) (rt_live RT Σ3)) by (rewrite LV3; apply in_or_app; right; exact INU2).
    assert (LIVE6 : Z.of_nat (length (rt_live RT Σ3)) + 3 <= LIVE_MAX)
      by (rewrite LV3, length_app, LV2; cbn [length]; unfold FUZZ_LIVE in LMAX; lia).
    assert (CRED6 : ZHF_TS_COST <= rt_credit RT Σ3) by (rewrite CR2, CR1 in CR3; lia).
    assert (ULEN : zlength (zrepeat 0 n) = n) by (unfold zlength, zrepeat; rewrite repeat_length; lia).
    pose proof (TSY Σ3 F0 fs0 (wz 0x85658) (wz (usp + -48)) gp tp y0 y1 y2 (wz n) (wz U) (wz C) (wz clen) (wz U) (wz n) h4 h5 h6 h7
                  (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11 y3 y4 y5 y6 F6 fc6 m6 C U cl clen n buf (zrepeat 0 n) lo
                  FD2 eq_refl eq_refl eq_refl eq_refl TP ltac:(ul) eq_refl CL2 BUF6 BUFL BUFB C0 INC3
                  ltac:(rewrite to_bytes_zerosF; exact BU6) ULEN U0 INU3 UC (fun Σx mx H => proj1 (AF_DRV Σx mx H))
                  ERR6 (ENV_K Σ3 m6 ART6 MI6 ST6 SP3 FRS3 AG6)
                  ltac:(rewrite unsigned_lit by lia; exact TR1) ltac:(rewrite unsigned_lit by lia; exact TR2) ltac:(rewrite unsigned_lit by lia; exact TR3)
                  ltac:(rewrite ESP', unsigned_lit by lia; ul) LIVE6 CRED6) as CS.
    apply (CS T c9 Hc9'). clear CS.
    intros c10 (Σ4 & lk2 & v10 & Hc10 & LV4 & LK2 & LKP2 & FRS4 & SP4 & CR4).
    destruct (ASTA_unpack RT Σ4 _ _ c10 Hc10) as (ms10 & (m7 & RS7 & (ART7 & MI7 & ST7) & PR7 & ERR7 & OUT7') & Hc10'). clear Hc10 Hc9'.
    destruct RS7 as (z0 & z1 & z2 & i1 & i2 & i3 & i4 & i5 & i6 & i7 & z3 & z4 & z5 & z6 & F7 & fc7 & ->).
    rewrite ESP' in ST7, PR7. rewrite FRS3 in PR7. rewrite SP3 in SP4.
    assert (HL3 : forall e, In e (rt_live RT Σ) -> In e (rt_live RT Σ3)) by (intros e He; rewrite LV3; apply in_or_app; right; exact (HL2 e He)).
    assert (AG7 : agree_on KF m m7).
    { apply (STEP_FP (rt_live RT Σ3) _ m6 m7 HL3 PR7); [| exact AG6]. intros x Hx. cbn [outside].
      split; [exact (KF_CH U n x ltac:(ul) USEG (fun p k Hin => UDJ p k (or_intror Hin)) Hx)| exact I]. }
    pose proof (fun so HO => OUT7' so (OUT6 so HO)) as OUT7.
    assert (FA7 : rw_cells bsegs m7 (usp + -48) [CB 8 j0]).
    { apply (STK_FP _ _ m6 m7 _ _ PR7); [lia| cbn [cells_size csize Nat.add]; lia| | exact FA6].
      intros x Hx. cbn [cells_size csize Nat.add] in Hx. cbn [outside]. ul. }
    assert (FP7 : rw_cells bsegs m7 (usp + -40) [C8 (wz clen)]).
    { apply (STK_FP _ _ m6 m7 _ _ PR7); [lia| cbn [cells_size csize Nat.add]; lia| | exact FP6].
      intros x Hx. cbn [cells_size csize Nat.add] in Hx. cbn [outside]. ul. }
    assert (FB7 : rw_cells bsegs m7 (usp + -32) [C8 s2; C8 s1; C8 s0; C8 ra]).
    { apply (STK_FP _ _ m6 m7 _ _ PR7); [lia| cbn [cells_size csize Nat.add]; lia| | exact FB6].
      intros x Hx. cbn [cells_size csize Nat.add] in Hx. cbn [outside]. ul. }
    (* S6, then free (compr) *)
    pose proof (fzf_w6 (usp + -48) n C U gp tp z0 z1 z2 v10 i1 i2 i3 i4 i5 i6 i7 s3 s4 s5 s6 s7 s8 s9 s10 s11 z3 z4 z5 z6 F7 fc7 m7) as W.
    to_cps RT AF W c10 Hc10' Σ4 MST. intros c11 Hc11.
    destruct (ASTA_unpack RT Σ4 _ _ c11 Hc11) as (ms11 & -> & Hc11'). clear Hc11 Hc10'.
    assert (LV4' : rt_live RT Σ4 = (lk2 ++ lk1 ++ [(U, n)]) ++ (C, cl) :: rt_live RT Σ) by (rewrite LV4, LV3, LV2, <- !app_assoc; reflexivity).
    assert (POS4 : forall q k, In (q, k) ((lk2 ++ lk1 ++ [(U, n)]) ++ rt_live RT Σ) -> 0 < k).
    { intros q k Hin. apply in_app_or in Hin. destruct Hin as [Hin|Hin]; [| exact (LPOS q k Hin)].
      apply in_app_or in Hin. destruct Hin as [Hin|Hin]; [exact (LKP2 q k Hin)|].
      apply in_app_or in Hin. destruct Hin as [Hin|[E|[]]]; [exact (LKP1 q k Hin)| injection E as <- <-; lia]. }
    assert (NEQC : forall q k, In (q, k) ((lk2 ++ lk1 ++ [(U, n)]) ++ rt_live RT Σ) -> q <> C).
    { intros q k Hin. pose proof (POS4 q k Hin). destruct (af_live_disj RT AF Σ4 m7 C cl q k _ _ ART7 LV4' Hin); lia. }
    pose proof (zfn_free RT OUT_rep ERR_rep IO_FP NEEDS Σ4 (PMfd F0 fs0) (wz 0x85660) (wz (usp + -48)) gp tp z0 z1 z2 (wz n) (wz U) (wz C)
                  i1 i2 i3 i4 i5 i6 i7 (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11 z3 z4 z5 z6 F7 fc7 m7 C cl lo (PMfd_fdfs_only _ _) MST
                  ltac:(rewrite LV4'; apply in_or_app; right; left; reflexivity) eq_refl TP ART7 MI7 (COK Σ4 m7 ST7 SP4)
                  (UNW 0x85660 ltac:(do 2 right; left; reflexivity) ltac:(lia))) as CF.
    apply (cps_realizes bsegs _ _ _ c11 CF Hc11'). clear CF.
    intros c12 (Σ5 & v12 & Hc12 & LV5 & FRS5 & SP5 & CR5).
    destruct (ASTA_unpack RT Σ5 _ _ c12 Hc12) as (ms12 & (m8 & RS8 & (ART8 & MI8 & ST8) & PR8) & Hc12'). clear Hc12 Hc11'.
    destruct RS8 as (q0 & q1 & q2 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & q3 & q4 & q5 & q6 & F8 & fc8 & ->).
    rewrite ESP' in ST8, PR8. rewrite FRS4 in PR8, FRS5. rewrite SP4 in SP5.
    rewrite LV4', (live_remove_midF C cl _ _ NEQC) in LV5.
    assert (HL5 : forall e, In e (rt_live RT Σ) -> In e (rt_live RT Σ5)) by (intros e He; rewrite LV5; apply in_or_app; right; exact He).
    destruct (STEP_P (rt_live RT Σ5) m7 m8 HL5 PR8 AG7 ERR7 OUT7) as (AG8 & ERR8 & OUT8).
    stkp STK_P PR8 FA7 FA8. stkp STK_P PR8 FP7 FP8. stkp STK_P PR8 FB7 FB8.
    (* S7, then free (uncompr) *)
    pose proof (fzf_w7 (usp + -48) n C U gp tp q0 q1 q2 v12 k1 k2 k3 k4 k5 k6 k7 s3 s4 s5 s6 s7 s8 s9 s10 s11 q3 q4 q5 q6 F8 fc8 m8) as W.
    to_cps RT AF W c12 Hc12' Σ5 MST. intros c13 Hc13.
    destruct (ASTA_unpack RT Σ5 _ _ c13 Hc13) as (ms13 & -> & Hc13'). clear Hc13 Hc12'.
    assert (LV5' : rt_live RT Σ5 = (lk2 ++ lk1) ++ (U, n) :: rt_live RT Σ) by (rewrite LV5, <- !app_assoc; reflexivity).
    assert (NEQU : forall q k, In (q, k) ((lk2 ++ lk1) ++ rt_live RT Σ) -> q <> U).
    { intros q k Hin.
      assert (0 < k).
      { apply in_app_or in Hin. destruct Hin as [Hin|Hin]; [| exact (LPOS q k Hin)].
        apply in_app_or in Hin. destruct Hin as [Hin|Hin]; [exact (LKP2 q k Hin)| exact (LKP1 q k Hin)]. }
      destruct (af_live_disj RT AF Σ5 m8 U n q k _ _ ART8 LV5' Hin); lia. }
    pose proof (zfn_free RT OUT_rep ERR_rep IO_FP NEEDS Σ5 (PMfd F0 fs0) (wz 0x85668) (wz (usp + -48)) gp tp q0 q1 q2 (wz n) (wz U) (wz U)
                  k1 k2 k3 k4 k5 k6 k7 (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11 q3 q4 q5 q6 F8 fc8 m8 U n lo (PMfd_fdfs_only _ _) MST
                  ltac:(rewrite LV5'; apply in_or_app; right; left; reflexivity) eq_refl TP ART8 MI8 (COK Σ5 m8 ST8 SP5)
                  (UNW 0x85668 ltac:(do 3 right; left; reflexivity) ltac:(lia))) as CF.
    apply (cps_realizes bsegs _ _ _ c13 CF Hc13'). clear CF.
    intros c14 (Σ6 & v14 & Hc14 & LV6 & FRS6 & SP6 & CR6).
    destruct (ASTA_unpack RT Σ6 _ _ c14 Hc14) as (ms14 & (m9 & RS9 & (ART9 & MI9 & ST9) & PR9) & Hc14'). clear Hc14 Hc13'.
    destruct RS9 as (r0 & r1 & r2 & l1 & l2 & l3 & l4 & l5 & l6 & l7 & r3 & r4 & r5 & r6 & F9 & fc9 & ->).
    rewrite ESP' in ST9, PR9. rewrite FRS5 in PR9, FRS6. rewrite SP5 in SP6.
    rewrite LV5', (live_remove_midF U n _ _ NEQU) in LV6.
    assert (HL6 : forall e, In e (rt_live RT Σ) -> In e (rt_live RT Σ6)) by (intros e He; rewrite LV6; apply in_or_app; right; exact He).
    destruct (STEP_P (rt_live RT Σ6) m8 m9 HL6 PR9 AG8 ERR8 OUT8) as (AG9 & ERR9 & OUT9).
    stkp STK_P PR9 FA8 FA9. stkp STK_P PR9 FP8 FP9. stkp STK_P PR9 FB8 FB9.
    (* S8: the epilogue *)
    assert (FR9 : fzf_frame m9 usp j0 (wz clen) s2 s1 s0 ra).
    { unfold fzf_frame. apply (rw_cells_app m9 (usp + -48) [CB 8 j0] _). split; [exact FA9|]. cbn [cells_size csize Nat.add].
      apply (rw_cells_app m9 _ [C8 (wz clen)] _). split; [replace (usp + -48 + Z.of_nat 8) with (usp + -40) by lia; exact FP9|].
      cbn [cells_size csize Nat.add]. replace (usp + -48 + Z.of_nat 8 + Z.of_nat 8) with (usp + -32) by lia. exact FB9. }
    replace (ret_pc (wz 0x85668)) with (wz 0x85668) in Hc14' by (symmetry; apply ret_pc_even; [lia | reflexivity]).
    pose proof (fzf_w8 usp lo (wz 0x85668) gp tp r0 r1 r2 (wz n) (wz U) v14 l1 l2 l3 l4 l5 l6 l7 (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11 r3 r4 r5 r6
                  j0 (wz clen) s2 s1 s0 ra F9 fc9 m9 ST9 ltac:(lia) LO1 USP1 FR9 MI9) as W.
    to_cps RT AF W c14 Hc14' Σ6 MST. intros c15 Hc15.
    apply (FIN c15 Σ6 (lk2 ++ lk1) _ m9 Hc15).
    + intros ms (-> & _). unfold ret_st. do 16 eexists. reflexivity.
    + exact ART9.
    + exact MI9.
    + destruct (ASTA_unpack RT Σ6 _ _ c15 Hc15) as (ms15 & (_ & ST15) & _). exact ST15.
    + exact AG9.
    + exact ERR9.
    + exact OUT9.
    + exact LV6.
    + split; [rewrite length_app; unfold FUZZ_LEAK; lia|]. intros p k Hin. apply in_app_or in Hin. destruct Hin as [H|H]; [exact (LKP2 p k H)| exact (LKP1 p k H)].
    + exact FRS6.
    + exact SP6.
    + rewrite CR6, CR5. rewrite CR2, CR1 in CR3. lia.
Qed.

(* the closing statement, from the two halves: the theorem B/Zf_closed (zp-both-r1, fca20033) re-exports, under its
   section and its Proof using line *)
Theorem fuzz_one_of_walksF : fuzz_one_cps RT OUT_rep ERR_rep IO_FP LIB_A.
Proof using za HMSG HEXIT HCLEN ZOK HZB RT OUT_rep ERR_rep IO_FP RC AF_DRV OUT_loc ERR_loc IO_img NEEDS TFL TSY.
  split; [exact fuzz_one_ret_F| exact fuzz_one_exit_F].
Qed.

End Closed.
