(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/openssl/bndiv/proofs/lib/A/R_allocate3L.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, addresses and numbers changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)




From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac ImageA Arr Walk Image.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import MallocKit_AB.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.A Require Import Layout Shadow R_small R_m2s R_setshadow R_thread R_cache_defs R_prim_defs
  R_sizeclass R_classid R_leaves F_memset R_depot_defs R_asan_defs R_allocate1 R_allocate2 R_allocate3.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_R_allocate3L () := "I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums8positive01I47Corelib4Init9Datatypes6option00I47Corelib7Numbers7BinNums1Z00I47Corelib4Init9Datatypes4list00I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A;R_asan_defs7needed2C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A5R_m2s;kHighMemEndK47Corelib7Numbers7BinNums1Z01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A;R_allocate1;alloc_frameC45stdpp9bitvector;definitions;bv_unsignedC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib6ImageA5asegsK47Corelib4Init9Datatypes4list02I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells4cell00K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells4cell05K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K47Corelib4Init9Datatypes4list01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A;R_sizeclass7rz_sizeK47Corelib7Numbers7BinNums1Z03K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells4cell04C45stdpp9bitvector;definitions7Z_to_bvK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells4cell03K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells4cell02K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells4cell01C56Stdlib6ZArith6BinInt1Z6to_natC56Stdlib6ZArith6BinInt1Z3minC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A6Layout@g_GOT_asan_flagsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A6Layout<g_asan_flagsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A;R_setshadow?setshadow_cellsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8R_thread3tpAC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A6Layout9g_MFHooksC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame3stkC56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem7mem_invC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A;R_asan_defs=needed2_rangeI47Corelib4Init5Logic2eq00C56Stdlib6ZArith6BinInt1Z6moduloC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A;R_asan_defs:needed2_geC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegI46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega5Tauto8GFormula03K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A;R_asan_defs=rz_size_rangeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame:munch_reflI47Corelib4Init9Datatypes4prod00K47Corelib4Init9Datatypes4prod01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame5munchC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame:wmono_reflC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame5wmonoC47Corelib4Init5Logic5proj2C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A<R_allocate3L6zal_exI47Corelib4Init9Datatypes:comparison00C56Stdlib6ZArith6BinInt1Z7compareI47Corelib4Init5Logic2ex00C56Stdlib6ZArith6BinInt1Z3mulC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4Exec3evtC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A;R_allocate3=allocate_postC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib6MState2MSC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame3mkRC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec7seg_romC47Corelib4Init5Logic8eq_ind_rC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec7v_auipcC56Stdlib6ZArith6BinInt1Z6shiftlC45stdpp9bitvector;definitions9bv_signedK45stdpp9bitvector;definitions2bv01C45stdpp9bitvector;definitionsDZ_to_bv_obligation_1C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4StepFunsigned_Z_to_bv_add_rC45stdpp9bitvector;definitions6bv_addC4ELinuxProcessSemantics5Riscv7Prelude4sextC45stdpp9bitvector;definitions9bv_concatC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec7b_auipcC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast;sf_evt_stepK4ELinuxProcessSemantics5Riscv5Instr5instr02K4ELinuxProcessSemantics5Riscv7Prelude4tree02K4ELinuxProcessSemantics5Riscv7Prelude4tree01K47Corelib4Init9Datatypes6option01C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics:fetch_wordK47Corelib4Init9Datatypes4bool02C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8is_ecallI4ELinuxProcessSemantics5Riscv5Instr5instr00C4ELinuxProcessSemantics5Riscv7DecodeC:decode_anyC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast8sf_congTK4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result01I4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00K4ELinuxProcessSemantics5Riscv5Instr5instr06K4ELinuxProcessSemantics5Riscv5Instr5msize04C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast?sf_install_loadC45stdpp9bitvector;definitions:bv_extractK47Corelib7Numbers7BinNums1N01C4ELinuxProcessSemantics?LinuxProcessSem6BvBase@le_bytes_to_wordI4ELinuxProcessSemantics5Riscv3Sem4core00K4ELinuxProcessSemantics5Riscv3Sem4core01C4ELinuxProcessSemantics5Riscv7Prelude9bvmap_setC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast?sf_load8_directC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast=sf_addr_ztobvC56Stdlib6ZArith6BinInt1Z6of_natC47Corelib4Init5Logic8eq_transC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec9b_addsextC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4StepDunsigned_Z_to_bv_addC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast6sf_ad4C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast7sf_reflC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec6v_addiC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=ov_read_bytesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem4sx32C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells6cbytesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem3le4C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem@sext_extract_le4C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4Step@rw_cells_read_atC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells7cell_atI47Corelib4Init9Datatypes3nat00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells5csizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem2waC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast<sf_load_goalK4ELinuxProcessSemantics5Riscv5Instr5msize03K4ELinuxProcessSemantics5Riscv5Instr5instr05K4ELinuxProcessSemantics5Riscv5Instr;branch_cond01C4ELinuxProcessSemantics5Riscv7Prelude6bv_eqbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast8sf_cong1C4ELinuxProcessSemantics5Riscv3Sem2w0C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast<sf_branch_pcC47Corelib4Init5Logic6eq_symC47Corelib4Init5Logic6eq_indC56Stdlib6ZArith6BinInt1Z3eqbC56Stdlib6ZArith6BinInt1Z7add_0_rC4ELinuxProcessSemantics5Riscv3Sem5alu64K4ELinuxProcessSemantics5Riscv5Instr5aluop01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec8alu_addiK4ELinuxProcessSemantics5Riscv5Instr5instr08K4ELinuxProcessSemantics5Riscv5Instr;branch_cond05C4ELinuxProcessSemantics5Riscv7Prelude6bv_ltuC56Stdlib6ZArith6BinInt1Z8ltb_specI47Corelib4Init9Datatypes8BoolSpec00C56Stdlib6ZArith6BinInt1Z3ltbC56Stdlib6ZArith6BinInt1Z6ltb_ltK46Stdlib9micromega=RingMicromega3Op205C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib6MState<unsigned_litK46Stdlib9micromega7EnvRing5PExpr07C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A<R_allocate3LBallocate_p3b_fillLC56Stdlib6ZArith6BinInt1Z5min_lC56Stdlib6ZArith6BinInt1Z6ltb_geC56Stdlib6ZArith6BinInt1Z5min_rC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A7R_small<sx32_small_AK46Stdlib9micromega6VarMap1t01".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.

Local Ltac arith_goal := lazymatch goal with
  | |- @eq Z _ _ => idtac | |- @eq nat _ _ => idtac | |- Z.le _ _ => idtac | |- Z.lt _ _ => idtac | |- Z.ge _ _ => idtac
  | |- Z.gt _ _ => idtac | |- le _ _ => idtac | |- lt _ _ => idtac | |- _ /\ _ => idtac | |- _ \/ _ => idtac | |- ~ _ => idtac
  | |- False => idtac end.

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

Lemma allocate_p3a_specL : forall sp gp ra0 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 s0v s9v
    fr0 fr1 fr2 fr3 fr4 fr5 fr6 fr7 fr8 fr9 fr10 fr11 fr12
    (F : bvmap 5 word) fc (m : mem) (n AB B TCX T lo : Z) (pb : byte),
  (1 <= n <= 2^31)%Z -> (0x619000 < AB)%Z -> (AB + needed2 n <= kLowMemEnd + 1)%Z ->
  alloc_frame m (bv_unsigned sp) fr0 fr1 fr2 fr3 fr4 fr5 fr6 fr7 fr8 fr9 fr10 fr11 fr12 ->
  m2s_cells m -> rw_cells asegs m g_GOT_asan_flags [C8 (Z_to_bv 64 g_asan_flags)] ->
  rw_cells asegs m (g_asan_flags + 85) [C1 (Z_to_bv 8 1)] -> rw_cells asegs m g_can_poison_memory [C1 (Z_to_bv 8 1)] ->
  (n mod 8 <> 0 -> rw_cells asegs m (shad (AB + rz_size n + size_rd n)) [C1 pb])%Z ->
  thread_cells TCX T m -> (0 < TCX)%Z -> (TCX + 0xa0 <= 0x7fff7000 \/ 0x10007fff8000 <= TCX)%Z ->
  (TCX + 0xa0 <= 0x10000 \/ 0x619000 <= TCX)%Z -> (TCX + 0xa0 <= lo)%Z ->
  (0 < T)%Z -> (T + 4096 <= 0x7fff7000 \/ 0x10007fff8000 <= T)%Z -> (T + 4096 <= 0x10000 \/ 0x619000 <= T)%Z -> (T + 4096 <= lo)%Z ->
  p3_stats m T ->
  stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 32)%Z -> (0x10007fff8000 <= lo)%Z -> (bv_unsigned sp <= 2^63)%Z ->
  mem_inv asegs m ->
  evt asegs (allocate_p3a_post sp gp (Z_to_bv 64 tpA) F fc s0v s9v n AB B T lo m)
    (MS (mkR ra0 sp gp (Z_to_bv 64 tpA) t0 t1 t2 s0v (Z_to_bv 64 n) a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 AB) (Z_to_bv 64 (needed2 n))
             (Z_to_bv 64 (AB + rz_size n)) (Z_to_bv 64 (AB + rz_size n + -16)) (Z_to_bv 64 (size_rd n)) (Z_to_bv 64 B) (Z_to_bv 64 0) s9v
             (Z_to_bv 64 T) (Z_to_bv 64 1) t3 t4 t5 t6)
        F (Z_to_bv 64 0x35ec4) fc None m (seg_rom asegs)).
Proof.
  intros until pb. intros Hn HAB HABl FR M2S GAF PP CP PB TC HTCX HTCXs HTCXi HTCXl HT HTs HTi HTl SC ST HLO HIMG HSP MI.
  pose proof (needed2_range n Hn) as NR. pose proof (needed2_ge n ltac:(lia)) as NG. pose proof (rz_size_range n) as RZR.
  pose proof FR as FR'. unfold alloc_frame in FR'. destruct M2S as (M2a & M2b & M2c). apply box in TC. apply box in SC. apply box in FR'.
  unfold kLowMemEnd, kHighShadowEnd, kHighMemEnd, g_GOT_asan_flags, g_asan_flags, g_can_poison_memory in *.
  unfold SHB in M2b.
  move GAF at bottom. move M2a at bottom. move PP at bottom. move CP at bottom.
  move M2b at bottom. move M2c at bottom.
  change (793336 + 85)%Z with 793421%Z in PP.
  pose proof (munch_refl [(shad (AB + rz_size n + size_rd n), shad (AB + rz_size n + size_rd n) + 1); (T + 2800, T + 2824);
                          (T + 2904, T + 2912 + 256); (bv_unsigned sp - 32, bv_unsigned sp)]%Z m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  assert (RRD : (size_rd n <= n < size_rd n + 8 /\ size_rd n mod 8 = 0)%Z).
  { unfold size_rd. split; [Z.div_mod_to_equations; lia| rewrite Z.mul_comm; apply Z.mod_mul; lia]. }
  zhide.
  zstep.
  destruct (Z.eq_dec n (size_rd n)) as [E0|N0].
  - ifT.
    eapply evt_mono; [eapply allocate_p3a_tail with (TCX := TCX); try exact (unbox _ TC); try exact (unbox _ SC); eassumption || lia|].
    intros ms' P. destruct P as (ra' & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' &
                                 E & MU' & WM' & MI' & SC' & ST').
    unfold allocate_p3a_post. do 17 eexists. exists m'. split; [exact E|].
    assert (Hm0 : (n mod 8 = 0)%Z) by (rewrite E0; unfold size_rd; rewrite Z.mul_comm, Z.mod_mul by lia; reflexivity).
    rewrite (proj2 (Z.eqb_eq (n mod 8) 0) Hm0).
    split; [eapply munch_weaken; [| exact MU']; unfold sub_fp; cbn [outside]; intros; lia|].
    split; [exact WM'| split; [exact MI'| split; [exact SC'| split; [| exact ST']]]].
    intros Hm8. exfalso. apply Hm8. rewrite E0. unfold size_rd. rewrite Z.mul_comm, Z.mod_mul by lia. reflexivity.
  - ifF.
    assert (Nm8 : (n mod 8 <> 0)%Z) by (intro Hm; apply N0; unfold size_rd; Z.div_mod_to_equations; lia).
    pose proof (PB Nm8) as PBC. clear PB.
    pose proof (munch_refl [(shad (AB + rz_size n + size_rd n), shad (AB + rz_size n + size_rd n) + 1)]%Z m) as MUp.
    zstep.
    call (can_poison_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _).
    all: try eassumption.
    zstep. ifF.
    do 9 zstep.
    fold_reg 12%Z. ifT_p (AB + rz_size n + size_rd n)%Z.
    do 8 zstep.
    replace (2147450880 + Z.shiftr (AB + rz_size n + size_rd n) 3)%Z with (shad (AB + rz_size n + size_rd n))
      by (unfold shad, SHB; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3)%Z with 8%Z; lia).
    replace (Z.land (Z.land n 18446744073709551615) 7) with (n mod 8)%Z
      by (change 18446744073709551615%Z with (Z.ones 64); change 7%Z with (Z.ones 3); rewrite !Z.land_ones by lia;
          rewrite (Z.mod_small n (2^64)) by lia; reflexivity).
    remember (shad (AB + rz_size n + size_rd n)) as SPB eqn:ESPB.
    assert (RSPB : (2147450880 <= SPB <= 17594333495295)%Z) by (rewrite ESPB; unfold shad, SHB; Z.div_mod_to_equations; lia).
    zstep. sb_fix.
    let mm := amem in
    pose proof (thread_cells_frame TCX T _ m mm (unbox _ TC) MUp WM ltac:(unfold img_hull_lo, img_hull_hi; cbn [disjoint_from]; lia)
                  ltac:(cbn [disjoint_from]; lia)) as TCm;
    pose proof (p3_stats_frame T _ m mm (unbox _ SC) MUp WM ltac:(cbn [disjoint_from]; lia)) as SCm;
    pose proof (rw_cells_transport asegs _ m mm _ _ (unbox _ FR') MUp WM ltac:(cbn [disjoint_from cells_size csize Nat.add]; lia)) as FRm.
    clear MUp.
    eapply evt_mono; [eapply allocate_p3a_tail with (TCX := TCX); try exact TCm; try exact SCm; try (unfold alloc_frame; exact FRm);
                      eassumption || lia|].
    intros ms' P. destruct P as (ra' & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' &
                                 E & MU' & WM' & MI' & SC' & ST').
    subst SPB.
    unfold allocate_p3a_post. do 17 eexists. exists m'. split; [exact E|].
    rewrite (proj2 (Z.eqb_neq (n mod 8) 0) Nm8).
    split; [eapply munch_trans; [exact MU| eapply munch_weaken; [| exact MU']; unfold sub_fp; cbn [outside]; intros; lia]|].
    split; [eapply wmono_trans; eassumption| split; [exact MI'| split; [exact SC'| split; [| exact ST']]]].
    intros _. lazymatch goal with H : rw_cells asegs ?m1 (shad _) [C1 (Z_to_bv 8 (n mod 8))] |- _ =>
      apply (rw_cells_transport asegs _ m1 m' _ _ H MU' WM'); cbn [disjoint_from cells_size csize Nat.add]; lia end.
Qed.

Lemma allocate_p3b_fillL : forall sp gp ra0 t0 t1 t2 a1 a2v a3 a4 a5 a6 a7 t3 t4 t5 t6 s0v s6v s9v s3v
    fr0 fr1 fr2 fr3 fr4 fr5 fr6 fr7 fr8 fr9 fr10 fr11 fr12
    (F : bvmap 5 word) fc (m : mem) (n AB B T lo b1 : Z) (h0 uj lj j0 : list byte) (ctx : word),
  a2v = Z_to_bv 64 (Z.min n 4096) ->
  (1 <= n <= 2^31)%Z -> (0x619000 < AB)%Z -> (AB + needed2 n <= kHighMemEnd + 1)%Z -> (0 <= b1 < 256)%Z ->
  alloc_frame m (bv_unsigned sp) fr0 fr1 fr2 fr3 fr4 fr5 fr6 fr7 fr8 fr9 fr10 fr11 fr12 -> rw_cells asegs m (bv_unsigned sp) [CB 8 j0] ->
  rw_cells asegs m (AB + rz_size n + -16) [CB 1 h0; C1 (Z_to_bv 8 b1); C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 n); C8 ctx] ->
  rw_cells asegs m (AB + rz_size n) [CB (Z.to_nat (Z.min n 4096)) uj] ->
  (16 < rz_size n -> rw_cells asegs m AB [CB 16 lj])%Z ->
  rw_cells asegs m g_GOT_asan_flags [C8 (Z_to_bv 64 g_asan_flags)] ->
  rw_cells asegs m (g_asan_flags + 44) [C4 (Z_to_bv 64 4096)] -> rw_cells asegs m (g_asan_flags + 52) [C4 (Z_to_bv 64 190)] ->
  setshadow_cells m ->
  rw_cells asegs m 0xbbf48 [C8 (Z_to_bv 64 16)] -> rw_cells asegs m (tpA + 16) [C4 (Z_to_bv 64 0)] ->
  rw_cells asegs m g_MFHooks [C8 (Z_to_bv 64 0)] ->
  stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 32)%Z -> (0x619000 <= lo)%Z -> (bv_unsigned sp + 128 <= 2^63)%Z ->
  (AB + needed2 n <= lo)%Z ->
  mem_inv asegs m ->
  evt asegs (allocate_post fr0 fr1 fr2 fr3 fr4 fr5 fr6 fr7 fr8 fr9 fr10 fr11 fr12 sp gp (Z_to_bv 64 tpA) F fc n AB b1 ctx lo m)
    (MS (mkR ra0 sp gp (Z_to_bv 64 tpA) t0 t1 t2 s0v (Z_to_bv 64 n) (Z_to_bv 64 793336) a1 a2v a3 a4 a5
             a6 a7 (Z_to_bv 64 AB) s3v
             (Z_to_bv 64 (AB + rz_size n)) (Z_to_bv 64 (AB + rz_size n + -16)) s6v (Z_to_bv 64 B) (Z_to_bv 64 0) s9v
             (Z_to_bv 64 T) (Z_to_bv 64 1) t3 t4 t5 t6)
        F (Z_to_bv 64 0x360d4) fc None m (seg_rom asegs)).
Proof.
  intros until ctx. intros Ea2 Hn HAB HABl Hb1 FR FRj HD UJ LJ GAF FL1 FL2 SS GLS TLS MFH ST HLO HIMG HSP HABlo MI. subst a2v.
  pose proof (needed2_range n Hn) as NR. pose proof (needed2_ge n ltac:(lia)) as NG. pose proof (rz_size_range n) as RZR.
  pose proof (rz_size_mod16 n) as RZM.
  unfold alloc_frame in FR. destruct SS as (SS1 & SS2).
  unfold kHighShadowEnd, kHighMemEnd, g_GOT_asan_flags, g_asan_flags, g_MFHooks, tpA, g_got_real_memset, g_real_memset,
    musl_memset_entry in *.
  change (793336 + 44)%Z with 793380%Z in FL1. change (793336 + 52)%Z with 793388%Z in FL2. change (6255320 + 16)%Z with 6255336%Z in TLS.
  move GAF at bottom. move SS1 at bottom. move GLS at bottom. move SS2 at bottom. move FL1 at bottom. move FL2 at bottom.
  move MFH at bottom. move TLS at bottom.
  pose proof (munch_refl [(AB, AB + 16); (AB + rz_size n + -16, AB + rz_size n + Z.min n 4096); (bv_unsigned sp - 32, bv_unsigned sp + 128)]%Z m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  pose proof (munch_refl [(AB + rz_size n + -16, AB + rz_size n + Z.min n 4096); (bv_unsigned sp - 32, bv_unsigned sp + 128)]%Z m) as MU3.
  zhide.
  do 6 zstep. rewrite (sx32_small_A 190) by lia.
  call (memset_callZ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ (AB + rz_size n)%Z 190 (Z.min n 4096) uj).
  all: try (arith_goal; lia); try eassumption.
  do 6 zstep. fold_reg 10%Z.
  zstep.
  do 6 zstep.
  replace (bv_unsigned (Z_to_bv 8 b1)) with b1 by (rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 8) with 256%Z;
                                                   rewrite Z.mod_small by lia; reflexivity).
  zstep. sb_fix.
  zstep. zstep; fix_lit_store.
  zstep.
  destruct (Z.eq_dec (rz_size n) 16) as [R16|R16].
  - ifT. p3b_hooks sp FR FRj ST.
    rewrite R16 in *. lia.
  - ifF.
    pose proof (rw_cells_transport asegs _ m _ AB _ (LJ ltac:(lia)) MU3 WM ltac:(cbn [disjoint_from]; simpl_sizes; slia)) as LJC.
    clear LJ MU3.
    zstep. zstep. ifF.
    let mm := amem in
    let bs := eval vm_compute in (option.default [] (image_bytes asegs 0x10338 8)) in
    assert (RCM : ro_cells asegs mm 0x10338 [CB (length bs) bs])
      by (apply ro_cells_image; [eassumption| vm_compute; reflexivity| lia| cbn; lia]).
    cbn [length] in RCM.
    zstep. zstep. fold_reg 10%Z. clear RCM.
    zstep. zstep. zstep; fix_lit_store.
    p3b_hooks sp FR FRj ST.
    all: try (intros _; eassumption).
Qed.

Lemma allocate_p3b_specL : forall sp gp ra0 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 s0v s6v s9v s3v
    fr0 fr1 fr2 fr3 fr4 fr5 fr6 fr7 fr8 fr9 fr10 fr11 fr12
    (F : bvmap 5 word) fc (m : mem) (n AB B T lo b1 : Z) (h0 uj lj j0 : list byte) (ctx : word),
  (1 <= n <= 2^31)%Z -> (0x619000 < AB)%Z -> (AB + needed2 n <= kHighMemEnd + 1)%Z -> (0 <= b1 < 256)%Z ->
  alloc_frame m (bv_unsigned sp) fr0 fr1 fr2 fr3 fr4 fr5 fr6 fr7 fr8 fr9 fr10 fr11 fr12 -> rw_cells asegs m (bv_unsigned sp) [CB 8 j0] ->
  rw_cells asegs m (AB + rz_size n + -16) [CB 1 h0; C1 (Z_to_bv 8 b1); C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 n); C8 ctx] ->
  rw_cells asegs m (AB + rz_size n) [CB (Z.to_nat (Z.min n 4096)) uj] ->
  (16 < rz_size n -> rw_cells asegs m AB [CB 16 lj])%Z ->
  rw_cells asegs m g_GOT_asan_flags [C8 (Z_to_bv 64 g_asan_flags)] ->
  rw_cells asegs m (g_asan_flags + 44) [C4 (Z_to_bv 64 4096)] -> rw_cells asegs m (g_asan_flags + 52) [C4 (Z_to_bv 64 190)] ->
  setshadow_cells m ->
  rw_cells asegs m 0xbbf48 [C8 (Z_to_bv 64 16)] -> rw_cells asegs m (tpA + 16) [C4 (Z_to_bv 64 0)] ->
  rw_cells asegs m g_MFHooks [C8 (Z_to_bv 64 0)] ->
  stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 32)%Z -> (0x619000 <= lo)%Z -> (bv_unsigned sp + 128 <= 2^63)%Z ->
  (AB + needed2 n <= lo)%Z ->
  mem_inv asegs m ->
  evt asegs (allocate_post fr0 fr1 fr2 fr3 fr4 fr5 fr6 fr7 fr8 fr9 fr10 fr11 fr12 sp gp (Z_to_bv 64 tpA) F fc n AB b1 ctx lo m)
    (MS (mkR ra0 sp gp (Z_to_bv 64 tpA) t0 t1 t2 s0v (Z_to_bv 64 n) a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 AB) s3v
             (Z_to_bv 64 (AB + rz_size n)) (Z_to_bv 64 (AB + rz_size n + -16)) s6v (Z_to_bv 64 B) (Z_to_bv 64 0) s9v
             (Z_to_bv 64 T) (Z_to_bv 64 1) t3 t4 t5 t6)
        F (Z_to_bv 64 0x360b8) fc None m (seg_rom asegs)).
Proof.
  ltac2:(KReplay.run1 (kr_t_R_allocate3L ()) [] "p%1p%2p%3p%4p%5p%6p%7p'2p'3g0000S10g000SS11g0011S12Q12Q12Q12Q12Q12g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:g002;Q11g002gS1;Q12Q13O1O1S1<O1S1=Q1:O2Q10Q11Q17O1S1>O1S1?Q1:g003LS1@Q10Q11Q15O1S1AO1S1BO1pB1000S1Cg003nS1DQ1DQ1DQ1DQ1DQ1Dg004LS1EQ1BO1S1FQ1FQ1FQ1FQ1:g004lS1Gg005GS1Hg005cS1IQ13O1f:O2Q1Hf:g006AS1JQ1IQ12Q13O1O1S1KQ1IQ1;Q1;Q1;Q1;Q13O1O1S1LO1O1S1MO1S1NO2S1OO2O2g006^S1PQ1IQ12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q1;Q12Q12Q1;Q1;Q12Q12Q12Q12Q1;Q13O1O1S1QO1S1RO1S1SO1S1TO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1Uf:O2Q1Hg007:S1Vf;g007WS1Wf<O1O2Q1Vg0092Q1IQ13O1O2O2Q1GQ1Hg00:KS1Xf8O2Q1Pf8Q1IQ12Q12Q18O1S1YO1S1ZO1O2O2g00:if?g00<HS1[Q19fdO2fNfMfLfKfJfIfHfGfFfEfDfCfBO?g00=2S1\g00>IS1]f@Q1[Q19feO2g00?_S1^g00@?S1_g00AUS1`g00BkS1aQ1aQ1aQ1aQ1aQ1aQ1aQ1ag00CJS1bO1O1O1O1S1cO1O1O1O1S1df6O2g00CiS1eQ1_O1O3O4Q1\Q1]fAQ1VQ1Vf?g00DIS1ff@O1O2g00EdQ16O1S1gO2Q1^Q1_Q1`Q1aQ1bO1f:O2Q1^Q1_g00FBg00GXS1hQ1Af;O2O1Q1^Q1_g00H>Q1hQ19Q1XO2S1iO1Q1^Q1_g00ITS1jQ1hQ19f@O2O1Q1^Q1_g00JjS1kf6O1Q1eQ1_O1O3O3O3O3O3O4Q1\Q1]fBQ1Vf@Q1ffAO1O2Q1^Q1_Q1`g00L@g00L`S1lfAQ1IQ12Q12Q12Q12Q1ZO1O1O1S1mO1S1nO1S1oO2O1f:O2Q1eQ1_O1O3O4Q1PQ1IQ16O1S1pQ1ffBO1O2Q1\Q1]fDfBQ1^Q1_Q1`Q1aQ1aQ1aQ1aQ1aQ1aQ1aQ1aQ1dO1O1O1O1O1O1O1O1f;O2Q1eQ1_O1O3O4pB1000Q1\Q1]fDg00M=Q1^Q1_Q1kQ1hQ19g00N\S1qO2O1Q1eQ1_O1O3O4Q1\Q1]fEQ1VQ1qQ1IQ12Q12Q1;Q1<O1S1rO1S1sO1S1tO1S1uO2Q1^Q1_Q1jQ1hQ19Q1oO2S1vO1S1wQ1eQ1_O1O3S1xO4Q1\Q1]fFQ1VQ1qQ1IQ12Q12Q1;Q1QO1S1yO1O1O1O2Q1^Q1_Q1jQ1hQ19Q1IQ12Q1;Q1;Q1;Q1rO1S1zO1O1O1S1{O1O2O1Q1eQ1_O1O3O4g00P7fGO1Q1\Q1]fHQ1IQ12Q12Q12Q1;Q12Q12Q1;Q12Q1;Q1;Q1;Q1;Q1;Q1;Q12Q1zO1O1O1S1|O1O1O1O1O1O1O1O1O1O1O1O1O1Q1^Q1_Q1kQ1hQ19Q1pO2O1Q1eQ1_O1O3O4Q1\Q1]fIQ1Vg00QZS1}Q1pO2Q1^Q1_Q1jQ1iO1Q1eQ1_O1O3O4Q1\Q1]fJg00RnQ1^Q1_Q1kQ1iO1Q1eQ1_O1O3O4g00TFQ1]fKfFQ1[Q19fpO2O4Q1HfGg00UYS1~Q1[Q19fqO2Q1IQ17O1S20O2O2Q1HQ1UfHO2Q1HQ1VQ1[Q19fsO2Q1IQ1YO1S21O2Q1JQ1KQ1IQ1;Q1MO1O1S22O2S23O2Q1HQ1VfMQ1WfNO1O2fJO2g00V6Q1]fPO2g00WKfPfEO2Q1GQ1GQ1HQ1IQ1SO1S24Q1WfPO1O2Q1HQ1WfPO1Q1VQ1VfPQ1IQ1LO1S25O2Q1oO2O2O2g00XlS26Q1Dg00YFS27Q1WfPO1Q1IQ15O1S28O2Q1XO3O2g00YffQg00[DS29Q1KQ22O2Q1PQ1XQ1KO2S2:Q1HQ1XQ22O2Q1PQ1XQ23O2pB1000pB1000Q1HQ1XQ1KO2S2;g00[lS2<g00\HS2=Q1KQ22f1O3pB0000i202HapB0120Q2;Q2<Q1HQ1XQ23O2pB1000pB1120g00\lQ1WfSO1Q28O2Q1HQ1XQ1WfSO1O2Q1HQ1XQ28O2Q1HQ1XQ27Q1WfUO1Q28O2S2>O2pB1000pB1000Q29Q1KQ1NO2S2?Q2:Q1HQ1XQ1NO2Q1PQ1XQ1OO2pB1000pB1000S2@Q2;Q2<Q2=Q1KQ1Nf1O3pB0000pB0120S2AQ2;Q2<Q1HQ1XQ1OO2pB1000pB1120S2Bp-0Q1DQ1eg00]]S2CO1Q1EQ2CO1g00^IQ1Df1O2S2Dg00^gS2EQ1DO1g00_ES2Fg00_iS2GQ1DO1g00`TS2Hg00a3S2IQ2Ig00aSS2Jg00b3S2KQ2GQ1DO1Q2HQ2IQ2IQ2Jg00bWS2LQ2GQ1DO1Q2HQ2IQ2IQ2Jg00c;S2MQ1Dg00cfS2NQ1DQ1IQ13O1O2g00dIS2Og00e0Q1DQ13O2S2PO4g00eSS2QO7S2Rg00f3Q2GQ1DO1Q2HQ2IQ2IQ2Jf3O6O7g00fWS2SQ2IO1Q2RO8g00g9Q2GQ1DO1Q2JO2S2Tg00g[f0f2g00hMS2Ug00hgS2Vg00iGS2WO2Q26Q2Vg00igf0f2O2Q2WO3dg00jSQ1DQ1Xf1O3O4S2Xi214__ffpB2121i228__varmappB2122i235__witpB2123i244__x1pB0124i254__p1pB0125p-0Q1DQ1GQ1HQ1IQ13O1f0O2S2Yf1O2Q1HQ1IQ13O1f1O2pB1000pB1124pB1125f0Q1HfWQ1OO2fWfLO3i267__arithpB2126i277__sat13pB2127i287__sat14pB2128i297__sat15pB2129i2:7__sat16pB212:i2;7__sat17pB212;O2Q1HQ1VfQQ1ffQO1O2Q1WfQO1O2g00k2fRO1Q1GQ1HQ1pQ1ffRO1O2Q1HQ1ffRO1Q1IQ1mO1O2O2g00lSQ1^g00mmS2ZQ1DQ1DO2S2[g00nMS2\Q1DQ1DfRQ1VfRQ1pO2O4Q1^Q2[Q2\Q1DQ1DQ1VQ1VfRQ1ffSO1O2S2]Q1gO2S2^Q1VQ2]Q1lfSQ1oO2O2O4Q1^Q2[Q2\Q1DQ1DQ1~Q1[Q19fyO2S2_Q20O2Q1VQ2_Q21O2O4Q1eQ2[O1O3O3O3S2`fTO2g00nmQ2`fTfTO3g010BQ1]fUO2g011\Q1]fUfUO3g0131Q1GQ1HQ24Q1WfUO1O2Q1HQ1WfUO1Q1VQ1VfUQ25O2Q1oO2O2O2Q26Q1DQ2>Q1XO3S2af4O3Q2ag013LQ28Q1WfVO1Q1XQ2Ug014gg015MQ1XQ28O2O2Q1PQ1XQ28O2ef0O5g015nS2bQ1DQ1DQ26Q1DQ1WfWO1Q1Vg016HQ28f0O2Q1XO2S2cO3i2<1qpB012<O2Q2bQ1DQ1DQ26Q1DQ1WfXO1Q2cO3pB012<g016eS2dQ1]g0187S2efhfgfffefdfcfbfaf`f_f^f]f\f~f}Q1hQ19Q1IQ12Q12Q12Q1;Q1;Q12Q1;Q1;Q12Q1;Q12Q12Q1;Q1;Q1;Q1{O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O2S2ff[fZfXfWfSfNfTfYOHg019XS2gg01:kS2hf|f~f}Q2ff{fzfyflQ1hQ19fXO2fxfwfvfuftfsfrfqQ1hQ19fWO2fiQ1hQ19Q1VfWQ1ffXO1O2S2iO2Q1hQ19Q1VQ2iQ1gO2O2fkQ1hQ19fVO2Q1ifjQ1hQ19fUO2Q1hQ19Q1IQ13O1O2S2jfpfofnfmOOf[Q1hQ19Q1IQ12Q12Q12Q1;Q1;Q1;Q12Q1;Q12Q12Q12Q12Q12Q1;Q1yO1O1O1O1O1O1O1S2kO1O1O1O1S2lO1O1O1O1S2mO2S2nfZQ2SQ1:O1S2ofYg01<>S2pQ1]O1O7O3f0Q1DQ26Q1DQ1WfZO1Q2cO3g01=[S2qQ1:g01>9Q2ng01?Vg01@6S2rQ11Q12Q12Q1<O1S2sO1S2tO1S2ug01@^S2vQ2uQ1IQ1;Q12Q1;Q16O1O1O1S2wO1S2xg01AAS2yQ2uQ2xO2O3S2zO2Q1IQ1RO1S2{O2S2|O2Q1:Q26Q1:f0Q1hQ19Q1IQ12Q12Q12Q1;Q1;Q1;Q12Q1;Q12Q12Q12Q12Q1|O1O1S2}O1O1O1O1O1O1O1O1O1O1O1S2~O2S30O3i2=1bpB012=S31Q2qQ1:Q1hQ19Q1VQ2|Q2mO2O2Q31Q2UQ1:Q30O2Q26Q1:Q30Q30O3eQ1hQ19Q1VQ2|Q1[Q19Q2nO2O2O2g01B4Q2mQ2|O2O6g01CYS32Q19Q2ng01D>S33Q1>Q19g01DiQ1>Q2uQ11Q1RO1S34Q2zQ1hQ34Q1XO2O5O3O3S35g01EQQ2nQ2zO2O6Q26Q1:Q35Q30Q1:eO3g01FnS36Q1]Q2eflfkfjfifhfgfffefdfcfbfaf`p+01Cp+01BQ2ff_f^f\f[fWfRfXf]OHS37Q2hp+01Ap+01Cp+01BQ2fp+01@f~f}fpQ1hQ19f\O2S38f|f{fzfyfxfwfvfuQ1hQ19f[O2S39fmQ1hQ19Q1Vf[Q1ff\O1O2S3:O2S3;Q1hQ19Q1VQ3:Q1gO2O2S3<foQ1hQ19fZO2S3=Q1ifnQ1hQ19fYO2S3>Q2jftfsfrfqOOf_Q2nf^Q2of]Q2pQ1]O1Q2vQ1>Q1IQ1;Q1;Q1;Q12Q1;Q12Q12Q12Q1;Q12Q1;Q12Q2wO1O1O1O1O1S3?O1O1O1O1O1O1O1O1S3@Q2yQ1>Q3@O2O3S3Ag01HLQ2vQ1=Q1IQ2sO1S3BQ2yQ1=Q1IQ3?O1O2O3Q2zO2S3CQ1IQ14O1S3DQ2gg01I8S3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:g01IeQ1:O1S3Fg01JRS3GQ1:fqO2S3HQ3FO4S3IQ3GQ1:fwO2S3JQ3FO4Q3GQ1:f}O2S3KQ3EQ1:Q3FQ3GQ1:Q3=O2Q3FO4S3LO4Q3GQ1:p+01BO2S3MQ3EQ1:Q3EQ1:Q3FQ3GQ1:fmO2Q3FO4Q3GQ1:f{O2S3NQ3EQ1:Q3FQ3GQ1:Q2jO2Q3FO4S3OO4O4Q3GQ1:p+01AO2S3PQ3EQ1:Q3EQ1:Q3EQ1:Q3FQ3GQ1:fuO2Q3FO4S3QQ3GQ1:Q38O2S3RQ3EQ1:Q3FQ3GQ1:fnO2Q3FO4S3SO4Q3GQ1:p+01@O2S3TQ3EQ1:Q3EQ1:Q3FQ3GQ1:Q3<O2Q3FO4Q3GQ1:fyO2S3UQ3EQ1:Q3FQ3GQ1:fsO2S3VQ3FO4S3WO4O4O4S3XQ2oQ3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3FQ3GQ1:fvO2Q3FO4S3YQ3GQ1:fpO2S3ZQ3EQ1:Q3FQ3GQ1:Q1iO2Q3FO4S3[O4Q3GQ1:Q2fO2S3\Q3EQ1:Q3EQ1:Q3FQ3GQ1:Q3;O2Q3FO4Q3GQ1:fzO2S3]Q3EQ1:Q3FQ3GQ1:ftO2S3^Q3FO4S3_O4O4S3`Q3GQ1:p+01CO2S3aQ3EQ1:Q3EQ1:Q3EQ1:Q3FQ3GQ1:Q39O2Q3FO4S3bQ3GQ1:Q30O2S3cQ3EQ1:Q3FQ3GQ1:Q3>O2Q3FO4S3dO4Q3GQ1:f~O2S3eQ3EQ1:Q3EQ1:Q3FQ3GQ1:foO2Q3FO4S3fQ3GQ1:fxO2S3gQ3EQ1:Q3FQ3GQ1:frO2S3hQ3FO4S3iO4S3jO4O4O4S3kf_Q1hQ19Q1IQ12Q12Q1;Q2lO1O1O1O1O2S3lf^Q2of]Q2pQ1]O1O7Q2UQ1@Q1?O1S3mQ3GQ1?Q3AO2S3nO2Q26Q3mg01K4S3oQ1]Q2nO2Q3nO3dQ2UQ2Vg01L6S3pO2S3qQ26Q2Vg01LVS3rQ3AO1Q3pO3dQ2UQ1@Q2Zg01MVS3sQ1DO2S3tO1S3uQ3GQ3tQ2\Q3sQ1DQ3CQ3DO4O2S3vO2Q26Q3ug01NBS3wQ3AO1Q3vO3dg01O3S3xQ1:Q1:g01PNS3yg01QVS3zQ2gQ3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3iQ3gQ3FO4Q3eQ3bO4S3{Q3aQ3EQ1:Q3SQ3GQ1:f|O2S3|Q3OO4O4Q3MQ3EQ1:Q3EQ1:Q3YQ3GQ1:Q1hQ19f]O2O2S3}Q3fO4Q3PQ3EQ1:Q3EQ1:Q3FQ3GQ1:Q1hQ19Q1VQ1Vf\Q1ff]O1O2S3~Q1gO2O2O2Q3FO4Q3]Q3_O4O4S40O4S41Q2oQ3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3FQ3JQ3FO4S42Q3HQ3[O4Q3\Q3EQ1:Q3EQ1:Q3FQ3GQ1:Q1hQ19Q3~O2O2Q3FO4Q3NQ3QO4O4S43Q3GQ1:p+01DO2S44Q3EQ1:Q3EQ1:Q3EQ1:Q3FQ3RQ3FO4S45Q3GQ1:f0O2S46Q3LO4Q3TQ3EQ1:Q3EQ1:Q3FQ3ZQ3FO4S47Q3UQ3WO4S48O4O4O4f`Q3lf_Q2of^Q2pQ1]O1O7O2i2>1tpB012>Q35Q30f0O5Q36Q1]Q37Q3kf_Q3lf^Q2of]Q2pQ1]O1Q2vQ1>Q1IQ1;Q1;Q12Q12Q12Q12Q12Q12Q1;Q12Q1;Q12Q1;Q1;Q12Q12Q1;Q12Q1;Q12Q12Q12Q12Q12Q1;Q1;Q15O1O1O1O1O1O1S49O1O1O1O1O1S4:O1O1O1O1O1O1O1O1S4;O1O1O1O1O1O1O1O1S4<Q2yQ1>Q4<O2O3S4=g01R]S4>g01SIQ2WQ2vQ1=Q3BQ2yQ1=Q1IQ4;O1O2O3S4?Q2vQ1=Q3BQ2yQ1=Q1IQ4:O1O2O3Q2vQ34Q1IQ49O1S4@Q2yQ34Q4@O2O3S4AO5S4BQ3DQ2gQ3EQ1:Q3XQ2oQ3EQ1:Q3`Q3aQ3EQ1:Q3EQ1:Q3bQ3GQ1:Q1hQ19Q1IQ12Q12Q12Q1;Q1;Q1;Q1;Q1;Q12Q1;Q12Q1;Q1;Q12Q1TO1O1O1O1O1S4CO1O1O1O1O1O1O1O1O1O1S4DO2S4EO2S4FQ3dO4Q3eQ3jO4O4O4f_Q1hQ19Q1IQ12Q12Q12Q12Q12Q12Q1;Q2kO1S4GO1S4HO1S4IO1S4JO1O1O1O1O2S4Kf^Q2of]Q2pQ1]O1O7S4LQ2UQ3mQ3GQ1?Q4=O2S4MO2Q26Q3mQ3oQ1]Q3lO2Q4MO3dQ3qQ26Q2VQ3rQ4=O1Q3pO3dQ2UQ3uQ3GQ3tQ2\Q3sQ1DQ4BQ3DO4O2S4NO2Q26Q3uQ3wQ4=O1Q4NO3dg01T5S4OQ1]Q2pQ1]O1f]Q32Q19Q30Q33Q34Q19Q4AO3O3S4PQ1dQ1Fg01UWS4QQ19g01V@S4RQ19g01V^S4Sf0O1O4i2?2bspB012?Q4EQ1:Q3yQ2Zg01W^S4TQ1CO2S4UQ2\Q4TQ1Cg01XGS4Vg01Y0S4WQ1=Q1:Q4?f0Q3EQ1:Q41Q2oQ3EQ1:Q43Q44Q3EQ1:Q3EQ1:Q45Q3cQ3LO4Q3TQ48O4O4O4O5f`Q32Q19Q3lQ1hQ19Q3DO2S4XO3f_Q2oO5f^O4O2i2@1xpB012@Q3yQ3zQ4LO2S4Yg01Y`Q1]f]Q1IQ12Q12Q12Q1;Q12Q1;Q1;Q1;Q12Q1;Q2}O1O1O1O1O1O1O1O1O1O1O1S4ZQ1^Q1_Q1kQ4EO1S4[Q1eQ1_O1O3Q1bQ4EQ4PfHQ2UQ1@Q1_O1Q3GQ1_Q4[O2O2g01[BQ4PQ4ZQ1VQ4Zg01\bS4\Q1bO1O2g01]BQ1:Q4PQ1hQ19Q1VQ1[Q19Q30O2Q4@O2O2Q1hQ19Q1VQ2~Q4@O2O2g01]`S4]Q30Q34Q4AO3g01_?S4^Q2~Q4@O2O6g01`bQ4ZQ1bQ2UQ1DQ1XO2S4_O3O5O:g01b;S4`Q4YO1O;Q2qQ1:g01cUS4aQ4EQ2rQ34Q2vQ34Q1uQ2yQ34Q1uO2O3S4bO2S4cO2Q1:Q26Q1@Q1:O1S4dQ1@Q1FQ4dg01e1S4eQ1]f^f0Q1cO4Q3GQ1:Q33Q1>Q19Q4QQ19Q4RQ1>Q4Sf0O1O4O3S4fO2S4gQ2on10112@00021112?00Q3GQ1:g01f6Q1vO1S4hO2S4iO3pB012=S4jQ2qQ1:Q1hQ19Q1VQ4DQ4cO2O2Q4jQ2qQ1@Q1FO1S4kQ3GQ1Fg01gHQ1wO1O2Q4kQ26Q4dQ1@Q1FQ4df0Q4gQ2on10112@00021112?00Q4iO3i2A1opB012AQ2qQ1:Q4hQ1:Q26Q4dQ46Q4iO3pB012=Q2UQ4dQ4iO2Q26Q4dQ4iQ4iO3eQ33Q1>Q19Q4QQ19Q4RQ1>Q4Sg01h^Q1vO1O1O4O3g01ioQ1vO1O6Q4eQ1]f]Q1hQ19Q1IQ12Q12Q1;Q12Q12Q1;Q12Q12Q1;Q4CO1O1O1O1O1O1O1O1O1O1S4lO2S4mQ1cO4g01kMQ1]f]Q4lQ1xQ1bQ1wQ1cQ4mfGQ2UQ1@Q1_O1Q3GQ1_Q1wO2S4nO2Q26Q1@Q1_O1g01llQ1xQ1bO2Q4nO3eQ2Ug01nCS4oQ1cO2Q26Q4oQ1cg01nbQ1wO1O3eQ2UQ1:g0207Q1VQ4lQ4\Q1bO1O2O1S4pO2Q26Q1:Q4mQ4pO3eO<O6Q1hQ19Q1VQ1[Q19Q4EO2Q4cO2O2Q4^Q4DQ4cO2O6Q32Q19Q4EQ33Q34Q19Q4bO3O3S4qQ4]Q4EQ34Q4bO3O6Q26Q4dg021GQ1]f]Q4qQ1cQ1FQ4fpB012?S4rO5S4sQ4iO3eQ26Q4dQ4sQ4iQ4deO3Q36Q1]Q2efmflfkfjfifhfgfffefdfcfbfap+01Dp+01CQ2ff`f_f]f\fXfSfYf^OHS4tQ3EQ1:Q41Q2oQ3EQ1:Q43Q44Q3EQ1:Q3EQ1:Q45Q4FQ3LO4Q3TQ48O4O4S4uO4f`Q4Kf_Q2of^Q2pQ1]O1Q2vQ1>Q1IQ1;Q1;Q12Q12Q12Q12Q12Q1;Q1;Q12Q1;Q12Q12Q1;Q12Q12Q1;Q12Q1;Q12Q1tO1S4vO1O1O1O1S4wO1O1O1O1O1O1O1O1S4xO1O1O1O1O1O1O1O1S4yQ2yQ1>Q4yO2O3S4zQ4>g022fQ2WQ2vQ1=Q1IQ1rO1S4{Q2yQ1=Q1IQ4xO1O2O3S4|Q2vQ1=Q3BQ2yQ1=Q1IQ4wO1O2O3Q4bO5S4}Q3DQ2gQ3EQ1:Q3EQ1:Q3EQ1:Q3{Q3aQ3EQ1:Q3SQ4iQ3OO4O4Q3MQ40O4Q2oQ4uO4S4~f`Q1hQ19Q1IQ12Q12Q1;Q4JO1O1O1O1S50O2S51f_Q2of^Q2pQ1]O1O7S52Q2UQ3mQ3GQ1?Q4zO2S53O2Q26Q3mQ3oQ1]Q4KO2Q53O3dQ3qQ26Q2VQ3rQ4zO1Q3pO3dQ2UQ3uQ3GQ3tQ2\Q3sQ1DQ4}Q3DO4O2S54O2Q26Q3uQ3wQ4zO1Q54O3dQ4OQ1]Q2pQ1]O1f^Q4qQ1cQ4rQ4hQ1:Q3yQ4UQ2\Q4TQ1CQ4VQ4WQ1=Q1:Q4|f0Q3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3WQ3UQ3FO4Q3TQ45O4S55Q44Q3EQ1:Q3fQ3KQ3OO4O4Q3aQ3EQ1:Q3EQ1:Q42Q3GQ1:Q1hQ19f^O2S56O2S57Q47O4Q3MQ3EQ1:Q3EQ1:Q3FQ3GQ1:Q1hQ19Q1VQ1Vf]Q1ff^O1O2S58Q1gO2O2O2Q3FO4Q3NQ3QO4O4S59O4Q2oQ3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3FQ3gQ3FO4S5:Q3hQ3[O4Q3\Q3EQ1:Q3EQ1:Q3FQ3GQ1:Q1hQ19Q58O2O2Q3FO4Q3|Q3YO4O4Q3GQ1:p+01EO2S5;Q3EQ1:Q3EQ1:Q3EQ1:Q3FQ3}Q3FO4S5<Q4FQ3bO4Q3PQ3EQ1:Q3IQ3]Q3_O4O4O4S5=O4O5faQ32Q19Q4KQ4XO3f`Q2oO5f_O4O2pB012@Q3yQ3zQ52O2S5>f0Q4`Q5>O1O;Q36Q1]Q4tQ4~f`Q51f_Q2of^Q2pQ1]O1Q2vQ1>Q1IQ1;Q1;Q12Q12Q12Q1;Q1;Q12Q12Q12Q1;Q12Q12Q12Q12Q1;Q1;Q12Q1;Q18O1O1O1O1S5?O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S5@Q2yQ1>Q5@O2O3S5Ag023RS5Bg024>Q2vQ1=Q4{Q2yQ1=Q1IQ5?O1O2O3Q2vQ1=Q1XQ2yQ1=Q20O2O3Q2vQ11Q1yO1S5CQ1IQ12Q2tO1O1S5DQ2yQ5CQ5DO2O3S5EO4S5FQ3DQ2gQ4~f`Q2VQ1:g0250S5GQ19Q4hQ1iO3S5HQ1hQ19Q1IQ12Q12Q1;Q1;Q12Q1;Q4GO1O1O1O1O1O1O1S5IO2S5JQ1hQ19Q1IQ12Q12Q12Q1;Q4IO1S5KO1O1O1O1S5LO2S5Mn0100000020000S5Nf_Q2of^Q2pQ1]O1O7Q2UQ3mQ3GQ1?Q5AO2S5OO2Q26Q3mQ3oQ1]Q51O2Q5OO3dQ3qQ26Q2VQ3rQ5AO1Q3pO3dQ2UQ3uQ3GQ3tQ2\Q3sQ1DQ5FQ3DO4O2S5PO2Q26Q3uQ3wQ5AO1Q5PO3dg025]S5QQ1:Q3yQ3zQ2gQ3EQ1:Q3EQ1:Q3EQ1:Q55Q44Q3EQ1:Q3fQ4iQ3OO4O4Q3aQ59O4Q2oQ5=O4S5Rfaf0f`Q2of_Q2pQ1]O1O7O2i2B1ypB012BQ2VQ1:Q5GQ19Q4hg0278O3Q32Q19Q51Q33Q5CQ19Q5EO3O3Q32Q19Q51Q4XO3n0100000020101Q5Ng027]S5SQ5HQ50Q5IQ5LQ3DQ5CQ5EQ2UQ1DQ5IO2Q2UQ1DQ5LO2O9O4g029<S5TQ2VQ5HQ3pQ4_Q26Q1DQ1XQ1[Q19Q1iO2S5UO3S5VdQ5Vg029XS5WQ1DQ1XQ1DQ26Q2Vg02:4S5XQ1[Q19Q4hO2S5Yf0O2Q3pO3i2C1zpB012CQ3qQ5Uf0O6i2D1HpB212DQ26Q2VQ5XQ5YQ5UO2Q3pO3eQ26Q2VQ5HQ3pO3eO4Q26Q2VQ3pQ5HO3Q5WQ2VQ3pQ2VQ2dQ1]Q2efofnfmflfkfjfifhfgfffefdfcp+01Fp+01EQ2ffbfaf_f^fZfUf[f`OHS5ZQ2gQ3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3_Q3]Q3FO4Q3PQ5<O4Q5;Q3EQ1:Q47Q4iQ3OO4O4Q44Q3EQ1:Q3EQ1:Q5:Q3GQ1:Q1hQ19f_O2S5[O2S5\Q3IO4Q3aQ3EQ1:Q3EQ1:Q3FQ3GQ1:Q1hQ19Q1VQ1Vf^Q1ff_O1O2S5]Q1gO2O2O2Q3FO4Q3|Q3YO4O4O4S5^Q2oQ3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3FQ3UQ3FO4S5_Q3VQ3[O4S5`Q3\Q3EQ1:Q3EQ1:Q3FQ3GQ1:Q1hQ19Q5]O2O2Q3FO4S5aQ3KQ42O4O4Q3GQ1:p+01FO2S5bQ3EQ1:Q3EQ1:Q3EQ1:Q3FQ57Q3FO4S5cQ4FQ45O4Q3MQ3EQ1:Q3iQ3NQ3QO4O4S5dO4O4S5efbQ2VQ1:f0Q5JQ5Mn0100000020000faQ2of`Q2pQ1]O1O7O3pB012=Q2qQ1:Q4aQ56Q2rQ34Q2vQ34Q1XQ2yQ34Q1XO2O3S5fO2S5gO2Q1:Q26Q1:f0Q5[O3pB012=S5hQ2qQ1:Q1hQ19Q1Vf^Q5gO2O2Q5hQ2qQ1Df^Q1DQ26Q1:Q1hQ19f0O2S5iQ5[O3pB012CQ2UQ1:Q56O2Q26Q1:Q56Q56O3eQ1Vf^Q1XO2g02:Qf^O1O6Q1hQ19Q1VQ1[Q19Q56O2Q5gO2O2Q4^f^Q5gO2O6g02;2S5jg02;ZS5kQ56Q33Q34Q19Q5fO3S5lO3S5mg02<FS5nQ56Q34Q5fO3O6Q26Q1:Q5mQ56Q1:eO3Q36Q1]Q5ZQ5efbQ5MfaQ2of`Q2pQ1]O1Q2vQ1>Q1IQ1;Q1;Q12Q12Q1;Q12Q12Q12Q12Q1;Q1;Q12Q12Q12Q12Q1;Q14O1S5oO1O1O1O1O1O1O1O1S5pO1O1O1O1O1O1O1O1S5qQ2yQ1>Q5qO2O3S5rg02=dS5sQ5kQ2vQ1=Q2{Q2yQ1=Q1IQ5pO1O2O3Q2vQ1=Q1IQ5oO1S5tQ2yQ1=Q5tO2O3Q5fO4S5uQ3DQ2gQ3EQ1:Q5^Q2oQ3EQ1:Q3EQ1:Q5`Q3\Q3EQ1:Q5aQ5\Q42O4O4Q5bQ5dO4O4S5vfbQ1hQ19Q1IQ12Q12Q1;Q5KO1O1O1O1S5wO2S5xfaQ2of`Q2pQ1]O1O7Q2UQ3mQ3GQ1?Q5rO2S5yO2Q26Q3mQ3oQ1]Q5MO2Q5yO3dQ3qQ26Q2VQ3rQ5rO1Q3pO3dQ2UQ3uQ3GQ3tQ2\Q3sQ1DQ5uQ3DO4O2S5zO2Q26Q3uQ3wQ5rO1Q5zO3dQ3xQ1:Q1:Q3yQ3zQ2gQ3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3QQ3NQ3FO4Q3MQ5cO4S5{Q5bQ3EQ1:Q3IQ4iQ3OO4O4Q5;Q3EQ1:Q3EQ1:Q5_Q3GQ1:Q1hQ19f`O2S5|O2S5}Q3iO4Q44Q3EQ1:Q3EQ1:Q3FQ3GQ1:Q1hQ19Q1VQ1Vf_Q1ff`O1O2S5~Q1gO2O2O2Q3FO4Q3KQ42O4O4S60O4S61Q2oQ3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3FQ3]Q3FO4S62Q3^Q3[O4S63Q3\Q3EQ1:Q3EQ1:Q3FQ3GQ1:Q1hQ19Q5~O2O2Q3FO4S64Q46Q5:O4O4Q3GQ1:p+01GO2S65Q3EQ1:Q3EQ1:Q3EQ1:Q3FQ5\Q3FO4Q4FQ5<O4Q3aQ3EQ1:Q3WQ3|Q3YO4O4S66O4O4fcQ5xfbQ2ofaQ2pQ1]O1O7O2pB012>Q5jQ5kQ5[Q5lO3Q5[f0O5Q36Q1]Q5ZQ5vfbQ5xfaQ2of`Q2pQ1]O1Q2vQ1>Q1IQ1;Q1;Q12Q12Q12Q1;Q1;Q12Q12Q12Q1;Q12Q12Q1;Q1;Q1;Q12Q12Q1;Q1sO1O1O1O1S67O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S68Q2yQ1>Q68O2O3S69Q5Bg02>PQ2vQ1=Q5tQ2yQ1=Q1IQ67O1O2O3Q2vQ1=Q4{Q2yQ1=Q4{O2O3S6:Q2vQ5CQ28Q2yQ5CQ28O2O3S6;O4S6<Q3DQ2gQ5vfbQ2VQ1:g02?BS6=Q19Q5[Q4hO3S6>Q1hQ19Q1IQ12Q12Q1;Q12Q1;Q4HO1O1S6?O1O1O1O1S6@O2S6AQ1hQ19Q1IQ12Q12Q12Q6?O1O1O1O1S6BO2S6Cn0100000020000S6DfaQ2of`Q2pQ1]O1O7Q2UQ3mQ3GQ1?Q69O2S6EO2Q26Q3mQ3oQ1]Q5xO2Q6EO3dQ3qQ26Q2VQ3rQ69O1Q3pO3dQ2UQ3uQ3GQ3tQ2\Q3sQ1DQ6<Q3DO4O2S6FO2Q26Q3uQ3wQ69O1Q6FO3dQ5QQ1:Q3yQ3zQ2gQ3EQ1:Q61Q2oQ3EQ1:Q3EQ1:Q63Q3\Q3EQ1:Q64Q5}Q5:O4O4Q65Q66O4S6GO4fcf0fbQ2ofaQ2pQ1]O1O7O2pB012BQ2VQ1:Q6>Q32Q19Q5xQ33Q5CQ19Q6;O3O3Q32Q19Q5xQ4XO3n0100000020101Q6DQ5SQ6>Q5wQ6@Q6BQ3DQ5CQ6;Q2UQ1DQ6@O2Q2UQ1DQ6BO2O9O4Q2qQ1:Q1vQ1:Q2dQ1]Q2efpfofnfmflfkfjfifhfgfffefdp+01Gp+01FQ2ffcfbf`f_f[fVf\faOHQ2gQ3EQ1:Q3EQ1:Q3EQ1:Q5{Q5bQ3EQ1:Q3IQ46Q3OO4O4Q5;Q60O4Q2oQ6GO4fcQ2VQ1:Q6=Q19Q5|f0O3Q6AQ6Cn0100000020000fbQ2ofaQ2pQ1]O1O7O3pB012=g02?of_Q1oO2g02@QS6HQ1Pf_Q1oO2Q1HQ1of_O2g02A5S6If_Q1oO2O3Q6If`Q1oO2Q2VQ6HQ1PfaQ1oO2Q1HQ1ofaO2Q2dQ1]Q2efsfrfqfpfofnfmflfkfjfifhfgp+01Jp+01IQ2ffffefcfbf^fYf_fdOHQ2gQ3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q5:Q3eQ3FO4Q5;Q3EQ1:Q3FQ3GQ1:Q1hQ19faO2O2Q3FO4S6JO4Q3GQ1:p+01IO2S6KQ3EQ1:Q3_Q3GQ1:Q1vO2S6LQ3OO4O4Q3GQ1:p+01HO2S6MQ3EQ1:Q3EQ1:Q3EQ1:Q3FQ3|Q3FO4S6NQ3GQ1:Q1hQ19fcO2S6OO2S6PQ3QO4Q65Q3EQ1:Q3EQ1:Q3FQ3GQ1:Q1hQ19Q1VQ1VfbQ1ffcO1O2S6QQ1gO2O2O2Q3FO4Q3PQ62O4O4O4Q2oQ3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3FQ3KQ3FO4S6RQ3JQ3[O4Q3\Q3EQ1:Q3EQ1:Q3FQ3GQ1:Q1hQ19Q6QO2O2Q3FO4Q6PQ3EQ1:Q3FQ3NQ3FO4S6SO4O4Q3GQ1:p+01JO2S6TQ3EQ1:Q3EQ1:Q3EQ1:Q3FQ3GQ1:Q1hQ19fbO2O2Q3FO4S6UQ4FQ3EQ1:Q3FQ5}Q3FO4O4Q5bQ3EQ1:Q3YQ3TQ5_O4O4O4O4ffQ2VQ1:Q6=Q19Q6OQ1vO3S6VQ6AQ6Cn0100000020000feQ2ofdQ2pQ1]O1O7O3f1Q1PfbQ1oO2Q5TQ2VQ6VQ2WQ2UQ1DQ1oO2Q26Q1DQ1oQ1[Q19Q1vO2S6WO3S6XdS6YQ6XQ5WQ1DQ1oQ1DQ26Q2VQ6IQ1[Q19Q1hQ19feO2S6ZO2f0O2S6[Q2WO3pB012CQ2qQ1DfdQ1DQ26Q2VQ6If0Q1oO2S6\Q2WO3pB012CQ1DQ1DQ1GQ26Q2VQ6If1f0O2S6]Q2WO3Q1Pf2f1O2S6^pB1000Q1Pf1f0O2Q26Q2VQ6If2f1O2S6_Q2WO3pB1000S6`Q6^Q26Q2VQ6If3f2O2S6aQ2WO3pB1000g02ARf1f0O2f0n2001000000120000000i2E1mpB012Ei2F1npB012FQ1DQ1DQ6`pB112EpB112Ff0feQ1oQ1DQ1eQ2CO1Q1EQ2CO1Q2DQ2EQ1DO1Q2FQ2GQ1DO1Q2HQ2IQ2IQ2JQ2LQ2GQ1DO1Q2HQ2IQ2IQ2JQ2MQ1DQ2Pg02B2S6bQ2NQ1DQ1oO2S6cO4Q2QO7S6dQ2SQ2IO1Q6dO8Q2TQ2XpB2121pB2122pB2123pB0124Q1DQ1Pf0Q1oO2S6eQ1Pf1Q1oO2pB1000pB1124f0fff3O2S6fpB2126O3pB212DQ1[Q19Q1hQ19fdO2S6gO2S6hg02BYfdQ29Q1KQ1IQ18O1S6iO2Q2:Q1HQ1XQ6iO2Q1PQ1XQ1JQ1KQ6iO2S6jO2pB1000pB1000Q2;Q2<Q2=Q1KQ6if1O3pB0000pB0120Q2;Q2<Q1HQ1XQ6jO2pB1000pB1120Q1DQ1eQ2CO1Q1EQ2CO1Q2DQ2EQ1DO1Q2FQ2GQ1DO1Q2HQ2IQ2IQ2JQ2KQ2GQ1DO1Q2HQ2IQ2IQ2JQ2RQ2LQ2GQ1DO1Q2HQ2IQ2IQ2JQ2MQ1DQ2PQ2OQ2NQ1DQ1IQ12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q1nO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S6kO2O4Q2QO7O7Q2SQ2IO1Q2KQ2GQ1DO1Q2HQ2IQ2IQ2JQ2LQ2GQ1DO1Q2HQ2IQ2IQ2JQ2MQ1DQ2NQ1DQ1XO2S6lQ2OQ2PO4Q2QO7Q2LQ2GQ1DO1Q2HQ2IQ2IQ2JQ2MQ1DQ2PQ6bg02D6S6mQ1DQ2NQ1DQ1KO2S6nQ19O3O4Q2QO7O7O8Q2TQ2XpB2121pB2122pB2123pB0124Q1DQ1GQ2YQ1Hf0Q6kO2O2Q1GQ1HQ1Xf1O2Q1Pf1Q6jO2O2pB1000pB1124f0fgf\O2pB2126pB2127pB2128O2S6oO6Q6Wf0O6pB212DQ26Q2VQ6IQ1[Q19Q6OO2Q6WO2S6pQ2WO3eQ26Q2VQ6VQ2WO3eO4Q26Q2VQ2WQ6VO3Q5WQ2VQ2WQ2VQ2dQ1]Q2efuftfsfrfqfpfofnfmflfkfjfip+01Lp+01KQ2ffhfgfefdf`f[faffOHS6qQ2gQ3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q62Q3PQ3FO4Q65Q3EQ1:Q3FQ6PQ3FO4S6rO4Q3GQ1:p+01KO2S6sQ3EQ1:Q3YQ6LQ3OO4O4Q6TQ3EQ1:Q3EQ1:Q3EQ1:Q3FQ3eQ3FO4S6tQ3GQ1:Q6ZO2S6uQ42O4Q6KQ3EQ1:Q3EQ1:Q3FQ3GQ1:Q1hQ19Q1VQ1VfdQ1ffeO1O2S6vQ1gO2O2O2Q3FO4Q3aQ6NO4O4O4S6wQ2oQ3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3FQ3TQ3FO4S6xQ3UQ3[O4S6yQ3\Q3EQ1:Q3EQ1:Q3FQ3GQ1:Q1hQ19Q6vO2O2Q3FO4S6zQ6uQ6RO4O4Q3GQ1:p+01LO2S6{Q3EQ1:Q3EQ1:Q3EQ1:Q3FQ3GQ1:Q6gO2S6|Q3FO4S6}Q4FQ6UO4Q6MQ3EQ1:Q5:Q3MQ6SO4O4S6~O4O4S70fhQ2VQ1:f0Q6AQ6Cn0100000020000fgQ2offQ2pQ1]O1O7O3pB012=S71g02DYS72p+01Kp+01Jp+01Ip+01Hp+01Gp+01FQ1vQ6gp+01Bp+01Ap+01@f~f}f|f{fzfyfxfwfvfuftfsfrfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZQ2qQ1DfdQ1DQ26Q1:Q6ZQ5iO3pB012CQ2UQ1:Q6gO2Q1lfdQ1oO2g02F@fdQ1oQ1DQ1eQ2CO1Q1EQ2CO1Q2DQ2EQ1DO1Q2FQ2GQ1DO1Q2HQ2IQ2IQ2JQ6dQ2SQ2IO1Q2LQ2GQ1DO1Q2HQ2IQ2IQ2JQ2MQ1DQ2PQ2OQ6cO4Q2QO7O8Q2TQ2XpB2121pB2122pB2123pB0124Q1DQ6eQ1Hf1Q1oO2pB1000pB1124f0fef2O2pB2126O3O6fYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDOwQ2dQ1]Q2eftfsfrfqfpfofnfmflfkfjfifhp+01Kp+01JQ2ffgfffdfcf_fZf`feOHS73Q2gQ3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q5_Q3TQ3FO4Q5bQ6UO4Q6TQ3EQ1:Q3QQ6LQ3OO4O4Q6KQ3EQ1:Q3EQ1:Q6RQ6|Q3YO4Q6MQ3EQ1:Q3EQ1:Q3FQ3GQ1:Q1hQ19Q1VQ1VfcQ1ffdO1O2S74Q1gO2O2O2Q3FO4Q3MQ6SO4O4O4Q2oQ3EQ1:Q3EQ1:Q3EQ1:Q6tQ3gQ3[O4Q3\Q3EQ1:Q3EQ1:Q3FQ3GQ1:Q1hQ19Q74O2O2Q3FO4Q6|Q6NO4O4Q6sQ3EQ1:Q3EQ1:Q6rQ4FQ6JO4Q65Q3EQ1:Q42Q3PQ62O4O4O4O4S75fgQ6AffQ2ofeQ2pQ1]O1O7O3eQ6=Q19Q6gQ1vO3S76f0O6pB212Di2G1CpB012Gf0O1Q1HQ1ofbO2Q5TQ2VQ6VQ3pQ6YQ6XQ5WQ1DQ1oQ1DQ26Q2VQ6[Q3pO3pB012CQ2qQ1DfdQ1DQ26Q2VQ6\Q3pO3pB012CQ1DQ1DQ1GQ26Q2VQ6]Q3pO3Q1Hf1f2O2S77pB1000Q1Hf0f1O2Q26Q2VQ6_Q3pO3pB1000S78Q77Q26Q2VQ6aQ3pO3pB1000g02F_f1f0O2f0n2001000000120000000pB012BpB012@Q1DQ1DQ78pB112BpB112@f0feQ1oQ1DQ1eQ2CO1Q1EQ2CO1Q2DQ2EQ1DO1Q2FQ2GQ1DO1Q2HQ2IQ2IQ2JQ2LQ2GQ1DO1Q2HQ2IQ2IQ2JQ2MQ1DQ6cQ2OQ2PO4Q2QO7S79Q2SQ2IO1Q79O8Q2TQ2XpB2121pB2122pB2123pB0124Q1DQ1HQ1of0O2Q1HQ1of1O2pB1000pB1124Q6fpB2126S7:O3pB212DQ6hQ6oO6Q6Wf0O6pB212DQ26Q2VQ6pQ3pO3eQ26Q2VQ6VQ3pO3eO4Q26Q2VQ3pQ6VO3Q5WQ2VQ3pQ71Q2qQ1:Q4aQ1vQ5gO2Q1:Q26Q1:f0Q1vO3pB012=S7;Q2qQ1:Q1hQ19Q1VQ1oQ5gO2O2Q7;Q2UQ1:Q1vO2S7<Q26Q1:Q1vQ1vO3eQ1hQ19Q1VQ6WQ5gO2O2Q4^Q1oQ5gO2O6Q5jQ5kQ1vQ5lO3S7=Q5nQ1vQ34Q5fO3O6Q26Q1:Q7=Q1vQ1:eO3Q36Q1]Q6qQ70fhQ6CfgQ2offQ2pQ1]O1Q2vQ1>Q1IQ1;Q1;Q12Q12Q1;Q12Q12Q12Q12Q1;Q1;Q12Q4vO1O1O1O1O1S7>O1O1O1O1O1O1O1O1S7?Q2yQ1>Q7?O2O3S7@Q5sQ5kQ2vQ1=Q2{Q2yQ1=Q1IQ7>O1O2O3Q6:Q5fO4S7AQ3DQ2gQ3EQ1:Q6wQ2oQ3EQ1:Q3EQ1:Q6yQ3\Q3EQ1:Q6zQ6LQ6RO4O4Q6{Q6~O4O4fhQ6AfgQ2offQ2pQ1]O1O7Q2UQ3mQ3GQ1?Q7@O2S7BO2Q26Q3mQ3oQ1]Q6CO2Q7BO3dQ3qQ26Q2VQ3rQ7@O1Q3pO3dQ2UQ3uQ3GQ3tQ2\Q3sQ1DQ7AQ3DO4O2S7CO2Q26Q3uQ3wQ7@O1Q7CO3dQ3xQ1:Q1:Q3yQ3zQ2gQ3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q6SQ3MQ3FO4Q6MQ6}O4Q6{Q3EQ1:Q42Q6LQ3OO4O4Q6sQ3EQ1:Q3EQ1:Q6xQ3GQ1:Q1hQ19ffO2O2Q5:O4Q6TQ3EQ1:Q3EQ1:Q3FQ3GQ1:Q1hQ19Q1VQ1VfeQ1fffO1O2S7DQ1gO2O2O2Q3FO4Q44Q6RO4O4O4Q2oQ3EQ1:Q3EQ1:Q3EQ1:Q3EQ1:Q3FQ3PQ3FO4Q3]Q3[O4Q3\Q3EQ1:Q3EQ1:Q3FQ3GQ1:Q1hQ19Q7DO2O2Q3FO4Q46Q6tO4O4Q3GQ1:p+01MO2Q3EQ1:Q3EQ1:Q3EQ1:Q3FQ6uQ3FO4Q4FQ6rO4Q6KQ3EQ1:Q5_Q3aQ6NO4O4O4O4fiQ6AfhQ2ofgQ2pQ1]O1O7O2pB012>Q7=Q1vf0O5Q72p+01Lp+01Kp+01Jp+01Ip+01Hp+01GQ1vQ1vp+01Cp+01Bp+01Ap+01@f~f}f|f{fzfyfxfwfvfuftfsfrfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[Q2qQ1DQ1oQ1DQ26Q1:Q1vQ5iO3pB012CQ7<Q1lfeQ1oO2g02G?feQ1oQ7:O3O6fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEOwOBi2H3sfEpB212HQ2dQ1]Q73Q2gQ75fgQ6CffQ2ofeQ2pQ1]O1O7O3eQ76f0O6pB212DpB012Gf0O1n200212=00001021100011000i2I2b0pB212IpB212=Q4hg02G^Q1oQ2?Q2@Q2AQ2BQ1eQ2CO1Q1EQ2CO1g02I:Q1DO1Q2EQ1DO1Q2KQ2GQ1DO1Q2HQ2IQ2IQ2JQ2LQ2GQ1DO1Q2HQ2IQ2IQ2JQ2MQ1DQ6lQ2OQ6cO4Q2QO7Q2LQ2GQ1DO1Q2HQ2IQ2IQ2JQ2MQ1DQ6cQ6bQ6mQ1DQ6nQ11Q1MO1O3O4Q2QO7O7Q2TQ2XpB2121pB2122pB2123Q1GQ1HQ1XQ1oO2Q1PQ1oQ1OO2O2f0pB2126pB2127pB2128O2O6OBOBpB212HQ2dQ1]Q2efnfmflfkfjfifhfgfffefdfcfbp+01Ep+01DQ2ffaf`f^f]fYfTfZf_OHQ2gQ5RfaQ5Mf`Q2of_Q2pQ1]O1O7O3eQ5Hf0O6pB212DOBOBpB212HOBOBpB212Hi2J3HzqpB012Ji2K2zqpB012Kf1f0O2n200100001012112@000i2L1epB212Li2M3HzmpB212Mi2N2WMpB212Ni2O2MUpB212OQ2dQ1]Q2efcfbfaf`f_f^f]f\f[fZfYfXfWfyfxQ1hQ19Q1}O2S7EfVfUfSfRfNfIfOfTOHQ2gQ2hfwfyfxQ7EfvfuftfgQ1hQ19fSO2fsfrfqfpfofnfmflQ1hQ19fRO2fdQ1hQ19Q2]O2Q1hQ19Q2^O2ffQ1hQ19fQO2Q1ifeQ1hQ19fPO2Q2jfkfjfifhOOfVQ2nfUQ2ofTQ2pQ1]O1O7O3ei2P3RZRpB212Pi2Q2NGpB212Qi2R2NRpB212Ri2S2MIpB012Si2T5HABlopB012Ti2U3HSPpB012Ui2V4HIMGpB012Vi2W3HLOpB012Wi2X2STpB012Xi2Y3MFHpB012Yi2Z3TLSpB012Zi2[3GLSpB012[i2\2SSpB012\i2]3FL2pB012]i2^3FL1pB012^i2_3GAFpB012_i2`2LJpB012`i2a2UJpB012ai2b2HDpB012bi2c3FRjpB012ci2d2FRpB012di2e3Hb1pB012ei2f4HABlpB012fi2g3HABpB012gi2h2HnpB012hi2i3ctxpB012ii2j2j0pB012ji2k2ljpB012ki2l2ujpB012li2m2h0pB012mi2n2b1pB012ni2o2lopB012oi2p1TpB012pi2q1BpB012qi2r2ABpB012rpB012FpB012Ei2s2fcpB012si2t1FpB012ti2u4fr12pB012ui2v4fr11pB012vi2w4fr10pB012wi2x3fr9pB012xi2y3fr8pB012yi2z3fr7pB012zi2{3fr6pB012{i2|3fr5pB012|i2}3fr4pB012}i2~3fr3pB012~i303fr2pB0130i313fr1pB0131i323fr0pB0132i333s3vpB0133i343s9vpB0134i353s6vpB0135i363s0vpB0136i372t6pB0137i382t5pB0138i392t4pB0139i3:2t3pB013:i3;2a7pB013;i3<2a6pB013<i3=2a5pB013=i3>2a4pB013>i3?2a3pB013?i3@2a2pB013@i3A2a1pB013Ai3B2a0pB013Bi3C2t2pB013Ci3D2t1pB013Di3E2t0pB013Ei3F3ra0pB013Fi3G2gppB013Gi3H2sppB013Ho").
Qed.
