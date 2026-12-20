(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/bndiv/proofs/lib/B/R_allocate3L.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, addresses and numbers changed; 2 of its 257 lines of code are new or changed and 1 line of the source is left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA Arr Walk Image.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Malloc Require Import MallocKit_AB.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow R_sizeclass.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_small R_m2s R_setshadow R_thread R_cache_defs R_prim_defs R_classid R_leaves F_memset R_depot_defs R_asan_defs R_allocate1 R_allocate2 R_allocate3.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_R_allocate3L () := "I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums8positive01I47Corelib4Init9Datatypes6option00I47Corelib7Numbers7BinNums1Z00I47Corelib4Init9Datatypes4list00I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B;R_asan_defs7needed2C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B5R_m2s;kHighMemEndK47Corelib7Numbers7BinNums1Z01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B;R_allocate1;alloc_frameC45stdpp9bitvector;definitions;bv_unsignedC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib6ImageA5bsegsK47Corelib4Init9Datatypes4list02I99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell00K99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell05K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K47Corelib4Init9Datatypes4list01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1A;R_sizeclass7rz_sizeK47Corelib7Numbers7BinNums1Z03K99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell04C45stdpp9bitvector;definitions7Z_to_bvK99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell03K99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell02K99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell01C56Stdlib6ZArith6BinInt1Z6to_natC56Stdlib6ZArith6BinInt1Z3minC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B6Layout@g_GOT_asan_flagsC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B6Layout<g_asan_flagsC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B;R_setshadow?setshadow_cellsC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8R_thread3tpAC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B6Layout9g_MFHooksC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame3stkC56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem7mem_invC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B;R_asan_defs=needed2_rangeI47Corelib4Init5Logic2eq00C56Stdlib6ZArith6BinInt1Z6moduloC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B;R_asan_defs:needed2_geC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegI46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega5Tauto8GFormula03K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B;R_asan_defs=rz_size_rangeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame:munch_reflI47Corelib4Init9Datatypes4prod00K47Corelib4Init9Datatypes4prod01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame5munchC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame:wmono_reflC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame5wmonoC47Corelib4Init5Logic5proj2C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B<R_allocate3L6zal_exI47Corelib4Init9Datatypes:comparison00C56Stdlib6ZArith6BinInt1Z7compareI47Corelib4Init5Logic2ex00C56Stdlib6ZArith6BinInt1Z3mulC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Exec3evtC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B;R_allocate3=allocate_postC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState2MSC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame3mkRC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7seg_romC47Corelib4Init5Logic8eq_ind_rC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7v_auipcC56Stdlib6ZArith6BinInt1Z6shiftlC45stdpp9bitvector;definitions9bv_signedK45stdpp9bitvector;definitions2bv01C45stdpp9bitvector;definitionsDZ_to_bv_obligation_1C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepFunsigned_Z_to_bv_add_rC45stdpp9bitvector;definitions6bv_addC4ELinuxProcessSemantics5Riscv7Prelude4sextC45stdpp9bitvector;definitions9bv_concatC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7b_auipcC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast;sf_evt_stepK4ELinuxProcessSemantics5Riscv5Instr5instr02K4ELinuxProcessSemantics5Riscv7Prelude4tree02K4ELinuxProcessSemantics5Riscv7Prelude4tree01K47Corelib4Init9Datatypes6option01C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics:fetch_wordK47Corelib4Init9Datatypes4bool02C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8is_ecallI4ELinuxProcessSemantics5Riscv5Instr5instr00C4ELinuxProcessSemantics5Riscv7DecodeC:decode_anyC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast8sf_congTK4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result01I4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00K4ELinuxProcessSemantics5Riscv5Instr5instr06K4ELinuxProcessSemantics5Riscv5Instr5msize04C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast?sf_install_loadC45stdpp9bitvector;definitions:bv_extractK47Corelib7Numbers7BinNums1N01C4ELinuxProcessSemantics?LinuxProcessSem6BvBase@le_bytes_to_wordI4ELinuxProcessSemantics5Riscv3Sem4core00K4ELinuxProcessSemantics5Riscv3Sem4core01C4ELinuxProcessSemantics5Riscv7Prelude9bvmap_setC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast?sf_load8_directC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast=sf_addr_ztobvC56Stdlib6ZArith6BinInt1Z6of_natC47Corelib4Init5Logic8eq_transC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec9b_addsextC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepDunsigned_Z_to_bv_addC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast6sf_ad4C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast7sf_reflC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec6v_addiC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=ov_read_bytesC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem4sx32C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells6cbytesC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem3le4C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem@sext_extract_le4C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step@rw_cells_read_atC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells7cell_atI47Corelib4Init9Datatypes3nat00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells5csizeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem2waC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast<sf_load_goalK4ELinuxProcessSemantics5Riscv5Instr5msize03K4ELinuxProcessSemantics5Riscv5Instr5instr05K4ELinuxProcessSemantics5Riscv5Instr;branch_cond01C4ELinuxProcessSemantics5Riscv7Prelude6bv_eqbC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast8sf_cong1C4ELinuxProcessSemantics5Riscv3Sem2w0C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast<sf_branch_pcC47Corelib4Init5Logic6eq_symC47Corelib4Init5Logic6eq_indC56Stdlib6ZArith6BinInt1Z3eqbC56Stdlib6ZArith6BinInt1Z7add_0_rC4ELinuxProcessSemantics5Riscv3Sem5alu64K4ELinuxProcessSemantics5Riscv5Instr5aluop01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec8alu_addiK4ELinuxProcessSemantics5Riscv5Instr5instr08K4ELinuxProcessSemantics5Riscv5Instr;branch_cond05C4ELinuxProcessSemantics5Riscv7Prelude6bv_ltuC56Stdlib6ZArith6BinInt1Z8ltb_specI47Corelib4Init9Datatypes8BoolSpec00C56Stdlib6ZArith6BinInt1Z3ltbC56Stdlib6ZArith6BinInt1Z6ltb_ltK46Stdlib9micromega=RingMicromega3Op205C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState<unsigned_litK46Stdlib9micromega7EnvRing5PExpr07C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B<R_allocate3LBallocate_p3b_fillLC56Stdlib6ZArith6BinInt1Z5min_lC56Stdlib6ZArith6BinInt1Z6ltb_geC56Stdlib6ZArith6BinInt1Z5min_rC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B7R_small<sx32_small_AK46Stdlib9micromega6VarMap1t01".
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
      unfold zidle in *; transport_after_call bsegs m mm MU WM end end.
Open Scope bv_scope.
Notation mem := (word -> option byte).
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.

Lemma allocate_p3a_specL : forall sp gp ra0 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 s0v s9v
    fr0 fr1 fr2 fr3 fr4 fr5 fr6 fr7 fr8 fr9 fr10 fr11 fr12
    (F : bvmap 5 word) fc (m : mem) (n AB B TCX T lo : Z) (pb : byte),
  (1 <= n <= 2^31)%Z -> (0x61c000 < AB)%Z -> (AB + needed2 n <= kLowMemEnd + 1)%Z ->
  alloc_frame m (bv_unsigned sp) fr0 fr1 fr2 fr3 fr4 fr5 fr6 fr7 fr8 fr9 fr10 fr11 fr12 ->
  m2s_cells m -> rw_cells bsegs m g_GOT_asan_flags [C8 (Z_to_bv 64 g_asan_flags)] ->
  rw_cells bsegs m (g_asan_flags + 85) [C1 (Z_to_bv 8 1)] -> rw_cells bsegs m g_can_poison_memory [C1 (Z_to_bv 8 1)] ->
  (n mod 8 <> 0 -> rw_cells bsegs m (shad (AB + rz_size n + size_rd n)) [C1 pb])%Z ->
  thread_cells TCX T m -> (0 < TCX)%Z -> (TCX + 0xa0 <= 0x7fff7000 \/ 0x10007fff8000 <= TCX)%Z ->
  (TCX + 0xa0 <= 0x10000 \/ 0x61c000 <= TCX)%Z -> (TCX + 0xa0 <= lo)%Z ->
  (0 < T)%Z -> (T + 4096 <= 0x7fff7000 \/ 0x10007fff8000 <= T)%Z -> (T + 4096 <= 0x10000 \/ 0x61c000 <= T)%Z -> (T + 4096 <= lo)%Z ->
  p3_stats m T ->
  stk bsegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 32)%Z -> (0x10007fff8000 <= lo)%Z -> (bv_unsigned sp <= 2^63)%Z ->
  mem_inv bsegs m ->
  evt bsegs (allocate_p3a_post sp gp (Z_to_bv 64 tpA) F fc s0v s9v n AB B T lo m)
    (MS (mkR ra0 sp gp (Z_to_bv 64 tpA) t0 t1 t2 s0v (Z_to_bv 64 n) a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 AB) (Z_to_bv 64 (needed2 n))
             (Z_to_bv 64 (AB + rz_size n)) (Z_to_bv 64 (AB + rz_size n + -16)) (Z_to_bv 64 (size_rd n)) (Z_to_bv 64 B) (Z_to_bv 64 0) s9v
             (Z_to_bv 64 T) (Z_to_bv 64 1) t3 t4 t5 t6)
        F (Z_to_bv 64 0x36180) fc None m (seg_rom bsegs)).
Proof.
  intros until pb. intros Hn HAB HABl FR M2S GAF PP CP PB TC HTCX HTCXs HTCXi HTCXl HT HTs HTi HTl SC ST HLO HIMG HSP MI.
  pose proof (needed2_range n Hn) as NR. pose proof (needed2_ge n ltac:(lia)) as NG. pose proof (rz_size_range n) as RZR.
  pose proof FR as FR'. unfold alloc_frame in FR'. destruct M2S as (M2a & M2b & M2c). apply box in TC. apply box in SC. apply box in FR'.
  unfold kLowMemEnd, kHighShadowEnd, kHighMemEnd, g_GOT_asan_flags, g_asan_flags, g_can_poison_memory in *.
  unfold SHB in M2b.
  move GAF at bottom. move M2a at bottom. move PP at bottom. move CP at bottom.
  move M2b at bottom. move M2c at bottom.
  change (805560 + 85)%Z with 805645%Z in PP.
  pose proof (munch_refl [(shad (AB + rz_size n + size_rd n), shad (AB + rz_size n + size_rd n) + 1); (T + 2800, T + 2824);
                          (T + 2904, T + 2912 + 256); (bv_unsigned sp - 32, bv_unsigned sp)]%Z m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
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
    pose proof (rw_cells_transport bsegs _ m mm _ _ (unbox _ FR') MUp WM ltac:(cbn [disjoint_from cells_size csize Nat.add]; lia)) as FRm.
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
    intros _. lazymatch goal with H : rw_cells bsegs ?m1 (shad _) [C1 (Z_to_bv 8 (n mod 8))] |- _ =>
      apply (rw_cells_transport bsegs _ m1 m' _ _ H MU' WM'); cbn [disjoint_from cells_size csize Nat.add]; lia end.
Qed.

Lemma allocate_p3b_fillL : forall sp gp ra0 t0 t1 t2 a1 a2v a3 a4 a5 a6 a7 t3 t4 t5 t6 s0v s6v s9v s3v
    fr0 fr1 fr2 fr3 fr4 fr5 fr6 fr7 fr8 fr9 fr10 fr11 fr12
    (F : bvmap 5 word) fc (m : mem) (n AB B T lo b1 : Z) (h0 uj lj j0 : list byte) (ctx : word),
  a2v = Z_to_bv 64 (Z.min n 4096) ->
  (1 <= n <= 2^31)%Z -> (0x61c000 < AB)%Z -> (AB + needed2 n <= kHighMemEnd + 1)%Z -> (0 <= b1 < 256)%Z ->
  alloc_frame m (bv_unsigned sp) fr0 fr1 fr2 fr3 fr4 fr5 fr6 fr7 fr8 fr9 fr10 fr11 fr12 -> rw_cells bsegs m (bv_unsigned sp) [CB 8 j0] ->
  rw_cells bsegs m (AB + rz_size n + -16) [CB 1 h0; C1 (Z_to_bv 8 b1); C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 n); C8 ctx] ->
  rw_cells bsegs m (AB + rz_size n) [CB (Z.to_nat (Z.min n 4096)) uj] ->
  (16 < rz_size n -> rw_cells bsegs m AB [CB 16 lj])%Z ->
  rw_cells bsegs m g_GOT_asan_flags [C8 (Z_to_bv 64 g_asan_flags)] ->
  rw_cells bsegs m (g_asan_flags + 44) [C4 (Z_to_bv 64 4096)] -> rw_cells bsegs m (g_asan_flags + 52) [C4 (Z_to_bv 64 190)] ->
  setshadow_cells m ->
  rw_cells bsegs m 0xbf048 [C8 (Z_to_bv 64 16)] -> rw_cells bsegs m (tpA + 16) [C4 (Z_to_bv 64 0)] ->
  rw_cells bsegs m g_MFHooks [C8 (Z_to_bv 64 0)] ->
  stk bsegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 32)%Z -> (0x61c000 <= lo)%Z -> (bv_unsigned sp + 128 <= 2^63)%Z ->
  (AB + needed2 n <= lo)%Z ->
  mem_inv bsegs m ->
  evt bsegs (allocate_post fr0 fr1 fr2 fr3 fr4 fr5 fr6 fr7 fr8 fr9 fr10 fr11 fr12 sp gp (Z_to_bv 64 tpA) F fc n AB b1 ctx lo m)
    (MS (mkR ra0 sp gp (Z_to_bv 64 tpA) t0 t1 t2 s0v (Z_to_bv 64 n) (Z_to_bv 64 805560) a1 a2v a3 a4 a5
             a6 a7 (Z_to_bv 64 AB) s3v
             (Z_to_bv 64 (AB + rz_size n)) (Z_to_bv 64 (AB + rz_size n + -16)) s6v (Z_to_bv 64 B) (Z_to_bv 64 0) s9v
             (Z_to_bv 64 T) (Z_to_bv 64 1) t3 t4 t5 t6)
        F (Z_to_bv 64 0x36390) fc None m (seg_rom bsegs)).
Proof.
  intros until ctx. intros Ea2 Hn HAB HABl Hb1 FR FRj HD UJ LJ GAF FL1 FL2 SS GLS TLS MFH ST HLO HIMG HSP HABlo MI. subst a2v.
  pose proof (needed2_range n Hn) as NR. pose proof (needed2_ge n ltac:(lia)) as NG. pose proof (rz_size_range n) as RZR.
  pose proof (rz_size_mod16 n) as RZM.
  unfold alloc_frame in FR. destruct SS as (SS1 & SS2).
  unfold kHighShadowEnd, kHighMemEnd, g_GOT_asan_flags, g_asan_flags, g_MFHooks, tpA, g_got_real_memset, g_real_memset,
    musl_memset_entry in *.
  change (805560 + 44)%Z with 805604%Z in FL1. change (805560 + 52)%Z with 805612%Z in FL2. change (6267544 + 16)%Z with 6267560%Z in TLS.
  move GAF at bottom. move SS1 at bottom. move GLS at bottom. move SS2 at bottom. move FL1 at bottom. move FL2 at bottom.
  move MFH at bottom. move TLS at bottom.
  pose proof (munch_refl [(AB, AB + 16); (AB + rz_size n + -16, AB + rz_size n + Z.min n 4096); (bv_unsigned sp - 32, bv_unsigned sp + 128)]%Z m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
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
    pose proof (rw_cells_transport bsegs _ m _ AB _ (LJ ltac:(lia)) MU3 WM ltac:(cbn [disjoint_from]; simpl_sizes; slia)) as LJC.
    clear LJ MU3.
    zstep. zstep. ifF.
    let mm := amem in
    let bs := eval vm_compute in (option.default [] (image_bytes bsegs 0x10340 8)) in
    assert (RCM : ro_cells bsegs mm 0x10340 [CB (length bs) bs])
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
  (1 <= n <= 2^31)%Z -> (0x61c000 < AB)%Z -> (AB + needed2 n <= kHighMemEnd + 1)%Z -> (0 <= b1 < 256)%Z ->
  alloc_frame m (bv_unsigned sp) fr0 fr1 fr2 fr3 fr4 fr5 fr6 fr7 fr8 fr9 fr10 fr11 fr12 -> rw_cells bsegs m (bv_unsigned sp) [CB 8 j0] ->
  rw_cells bsegs m (AB + rz_size n + -16) [CB 1 h0; C1 (Z_to_bv 8 b1); C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 n); C8 ctx] ->
  rw_cells bsegs m (AB + rz_size n) [CB (Z.to_nat (Z.min n 4096)) uj] ->
  (16 < rz_size n -> rw_cells bsegs m AB [CB 16 lj])%Z ->
  rw_cells bsegs m g_GOT_asan_flags [C8 (Z_to_bv 64 g_asan_flags)] ->
  rw_cells bsegs m (g_asan_flags + 44) [C4 (Z_to_bv 64 4096)] -> rw_cells bsegs m (g_asan_flags + 52) [C4 (Z_to_bv 64 190)] ->
  setshadow_cells m ->
  rw_cells bsegs m 0xbf048 [C8 (Z_to_bv 64 16)] -> rw_cells bsegs m (tpA + 16) [C4 (Z_to_bv 64 0)] ->
  rw_cells bsegs m g_MFHooks [C8 (Z_to_bv 64 0)] ->
  stk bsegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 32)%Z -> (0x61c000 <= lo)%Z -> (bv_unsigned sp + 128 <= 2^63)%Z ->
  (AB + needed2 n <= lo)%Z ->
  mem_inv bsegs m ->
  evt bsegs (allocate_post fr0 fr1 fr2 fr3 fr4 fr5 fr6 fr7 fr8 fr9 fr10 fr11 fr12 sp gp (Z_to_bv 64 tpA) F fc n AB b1 ctx lo m)
    (MS (mkR ra0 sp gp (Z_to_bv 64 tpA) t0 t1 t2 s0v (Z_to_bv 64 n) a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 AB) s3v
             (Z_to_bv 64 (AB + rz_size n)) (Z_to_bv 64 (AB + rz_size n + -16)) s6v (Z_to_bv 64 B) (Z_to_bv 64 0) s9v
             (Z_to_bv 64 T) (Z_to_bv 64 1) t3 t4 t5 t6)
        F (Z_to_bv 64 0x36374) fc None m (seg_rom bsegs)).
Proof.
  ltac2:(KReplay.run1 (kr_t_R_allocate3L ()) [] "p%1p%2p%3p%4p%5p%6p%7p'2p'3g0000S10g000SS11g0011S12Q12Q12Q12Q12Q12g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:g002;Q11g002gS1;Q12Q13O1O1S1<O1S1=Q1:O2Q10Q11Q17O1S1>O1S1?Q1:g003LS1@Q10Q11Q15O1S1AO1S1BO1pB1000S1Cg003nS1DQ1DQ1DQ1DQ1DQ1Dg004LS1EQ1BO1S1FQ1FQ1FQ1FQ1:g004lS1Gg005GS1Hg005cS1IQ13O1f:O2Q1Hf:g006AS1JQ1IQ12Q13O1O1S1KQ1IQ1;Q1;Q1;Q1;Q13O1O1S1LO1O1S1MO1S1NO2S1OO2O2g006^S1PQ1IQ12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q1;Q1;Q1;Q12Q12Q12Q12Q1;Q13O1O1S1QO1S1RO1S1SO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1Tf:O2Q1Hg007:S1Uf;g007WS1Vf<O1O2Q1Ug0093Q1IQ13O1O2O2Q1GQ1Hg00:MS1Wf8O2Q1Pf8Q1IQ12Q12Q18O1S1XO1S1YO1O2O2g00:kf?g00<KS1ZQ19fdO2fNfMfLfKfJfIfHfGfFfEfDfCfBO?g00=5S1[g00>MS1\f@Q1ZQ19feO2g00?dS1]g00@DS1^g00A[S1_g00C2S1`Q1`Q1`Q1`Q1`Q1`Q1`Q1`g00CQS1aO1O1O1O1S1bO1O1O1O1S1cf6O2g00D0S1dQ1^O1O3O4Q1[Q1\fAQ1UQ1Uf?g00DPS1ef@O1O2g00ElQ16O1S1fO2Q1]Q1^Q1_Q1`Q1aO1f:O2Q1]Q1^g00FJg00GaS1gQ1Af;O2O1Q1]Q1^g00HGQ1gQ19Q1WO2S1hO1Q1]Q1^g00I^S1iQ1gQ19f@O2O1Q1]Q1^g00K5S1jf6O1Q1dQ1^O1O3O3O3O3O3O4Q1[Q1\fBQ1Uf@Q1efAO1O2Q1]Q1^Q1_g00LLg00LlS1kfAQ1IQ12Q12Q12Q12Q1YO1O1O1S1lO1S1mO1S1nO2O1f:O2Q1dQ1^O1O3O4Q1PQ1IQ16O1S1oQ1efBO1O2Q1[Q1\fDfBQ1]Q1^Q1_Q1`Q1`Q1`Q1`Q1`Q1`Q1`Q1`Q1cO1O1O1O1O1O1O1O1f;O2Q1dQ1^O1O3O4pB1000Q1[Q1\fDg00MIQ1]Q1^Q1jQ1gQ19g00NiS1pO2O1Q1dQ1^O1O3O4Q1[Q1\fEQ1UQ1pQ1IQ12Q12Q1;Q1<O1S1qO1S1rO1S1sO1S1tO2Q1]Q1^Q1iQ1gQ19Q1nO2S1uO1S1vQ1dQ1^O1O3S1wO4Q1[Q1\fFQ1UQ1pQ1IQ12Q12Q1;Q1QO1S1xO1O1O1O2Q1]Q1^Q1iQ1gQ19Q1IQ12Q1;Q1;Q1;Q1qO1O1O1S1yO1S1zO1O2O1Q1dQ1^O1O3O4g00PEfGO1Q1[Q1\fHQ1IQ12Q12Q12Q1;Q12Q12Q1;Q12Q12Q12Q12Q12Q1;Q1yO1O1S1{O1O1O1O1O1O1O1O1O1O1O1O1Q1]Q1^Q1jQ1gQ19Q1oO2O1Q1dQ1^O1O3O4Q1[Q1\fIQ1Ug00QiS1|Q1oO2Q1]Q1^Q1iQ1hO1Q1dQ1^O1O3O4Q1[Q1\fJg00S>Q1]Q1^Q1jQ1hO1Q1dQ1^O1O3O4g00TWQ1\fKfFQ1ZQ19fpO2O4Q1HfGg00UkS1}Q1ZQ19fqO2Q1IQ17O1S1~O2O2Q1HQ1TfHO2Q1HQ1UQ1ZQ19fsO2Q1IQ1XO1S20O2Q1JQ1KQ1IQ1;Q1MO1O1S21O2S22O2Q1HQ1UfMQ1VfNO1O2fJO2g00VHQ1\fPO2g00W^fPfEO2Q1GQ1GQ1HQ1IQ1SO1S23Q1VfPO1O2Q1HQ1VfPO1Q1UQ1UfPQ1IQ1LO1S24O2Q1nO2O2O2g00Y@S25Q1Dg00YZS26Q1VfPO1Q1IQ15O1S27O2Q1WO3O2g00Z:fQg00[YS28Q1KQ21O2Q1PQ1WQ1KO2S29Q1HQ1WQ21O2Q1PQ1WQ22O2pB1000pB1000Q1HQ1WQ1KO2S2:g00\AS2;g00\]S2<Q1KQ21f1O3pB0000i202HapB0120Q2:Q2;Q1HQ1WQ22O2pB1000pB1120Q28Q1KQ1NO2S2=Q29Q1HQ1WQ1NO2Q1PQ1WQ1OO2pB1000pB1000S2>Q2:Q2;Q2<Q1KQ1Nf1O3pB0000pB0120S2?Q2:Q2;Q1HQ1WQ1OO2pB1000pB1120S2@g00]AQ1VfUO1Q27O2Q1HQ1WQ1VfUO1O2Q1HQ1WQ27O2Q1HQ1WQ26Q1VfWO1Q27O2O2pB1000pB1000p-0Q1DQ1dg00^2S2AO1Q1EQ2AO1g00^^Q1Df1O2S2Bg00_<S2CQ1DO1g00_ZS2Dg00`>S2EQ1DO1g00`iS2Fg00aHS2GQ2Gg00ahS2Hg00bHS2IQ2EQ1DO1Q2FQ2GQ2GQ2Hg00blS2JQ2EQ1DO1Q2FQ2GQ2GQ2Hg00cPS2KQ1Dg00d;S2LQ1DQ1IQ13O1O2g00d^S2Mg00eEQ1DQ13O2S2NO4g00ehS2OO7S2Pg00fHQ2EQ1DO1Q2FQ2GQ2GQ2Hf3O6O7g00flS2QQ2GO1Q2PO8g00gNQ2EQ1DO1Q2HO2S2Rg00h0f0f2g00hbS2Sg00i<S2Tg00i\S2UO2Q25Q2Tg00j<f0f2O2Q2UO3dg00jhQ1DQ1Wf1O3O4S2Vi214__ffpB2121i228__varmappB2122i235__witpB2123i244__x1pB0124i254__p1pB0125p-0Q1DQ1GQ1HQ1IQ13O1f0O2S2Wf1O2Q1HQ1IQ13O1f1O2pB1000pB1124pB1125f0Q1HfWQ1OO2fWfLO3i267__arithpB2126i277__sat13pB2127i287__sat14pB2128i297__sat15pB2129i2:7__sat16pB212:i2;7__sat17pB212;O2Q1HQ1UfQQ1efQO1O2Q1VfQO1O2g00kGfRO1Q1GQ1HQ1oQ1efRO1O2Q1HQ1efRO1Q1IQ1lO1O2O2g00liQ1]g00nDS2XQ1DQ1DO2S2Yg00ndS2ZQ1DQ1DfRQ1UfRQ1oO2O4Q1]Q2YQ2ZQ1DQ1DQ1UQ1UfRQ1efSO1O2S2[Q1fO2S2\Q1UQ2[Q1kfSQ1nO2O2O4Q1]Q2YQ2ZQ1DQ1DQ1}Q1ZQ19fyO2S2]Q1~O2Q1UQ2]Q20O2O4Q1dQ2YO1O3O3O3S2^fTO2g00oDQ2^fTfTO3g010ZQ1\fUO2g0125Q1\fUfUO3g013KQ1GQ1HQ23Q1VfUO1O2Q1HQ1VfUO1Q1UQ1UfUQ24O2Q1nO2O2O2Q25Q1DQ26Q1VfUO1Q27O2Q1WO3S2_f4O3Q2_g013fQ27Q1VfVO1Q1WQ2Sg015Bg015hQ1WQ27O2O2Q1PQ1WQ27O2ef0O5g016IS2`Q1DQ1DQ25Q1DQ1VfWO1Q1Ug016cQ27f0O2Q1WO2S2aO3i2<1qpB012<O2Q2`Q1DQ1DQ25Q1DQ1VfXO1Q2aO3pB012<g017@S2bQ1\g018SS2cfhfgfffefdfcfbfaf`f_f^f]f\f~f}Q1gQ19Q1IQ12Q12Q12Q1;Q1;Q12Q12Q1;Q12Q1;Q12Q12Q12Q1;Q1{O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O2S2df[fZfXfWfSfNfTfYOHg01:5S2eg01;IS2ff|f~f}Q2df{fzfyflQ1gQ19fXO2fxfwfvfuftfsfrfqQ1gQ19fWO2fiQ1gQ19Q1UfWQ1efXO1O2S2gO2Q1gQ19Q1UQ2gQ1fO2O2fkQ1gQ19fVO2Q1hfjQ1gQ19fUO2Q1gQ19Q1IQ13O1O2S2hfpfofnfmOOf[Q1gQ19Q1IQ12Q12Q1;Q12Q1;Q1;Q1;Q12Q1;Q1;Q12Q12Q12Q1;Q1xO1O1O1O1O1O1S2iO1O1O1O1S2jO1O1O1O1O1S2kO2S2lfZQ2QQ1:O1S2mfYg01<]S2nQ1\O1O7O3f0Q1DQ25Q1DQ1VfZO1Q2aO3g01>;S2oQ1:g01>YQ2lg01@7g01@WS2pQ11Q12Q12Q1<O1S2qO1S2rO1S2sg01A?S2tQ2sQ1IQ12Q12Q12Q1;Q15O1O1O1O1S2uO1S2vg01AbS2wQ2sQ2vO2O3S2xO2Q1IQ1RO1S2yO2S2zO2Q1:Q25Q1:f0Q1gQ19Q1IQ12Q12Q1;Q12Q1;Q1;Q1;Q12Q1;Q1;Q12Q12Q1zO1O1O1O1S2{O1O1O1O1O1O1O1O1O1S2|O2S2}O3i2=1bpB012=S2~Q2oQ1:Q1gQ19Q1UQ2zQ2kO2O2Q2~Q2SQ1:Q2}O2Q25Q1:Q2}Q2}O3eQ1gQ19Q1UQ2zQ1ZQ19Q2lO2O2O2g01BUQ2kQ2zO2O6g01D;S30Q19Q2lg01D`S31Q1>Q19g01EKQ1>Q2sQ11Q1RO1S32Q2xQ1gQ32Q1WO2O5O3O3S33g01F3Q2lQ2xO2O6Q25Q1:Q33Q2}Q1:eO3g01GQS34Q1\Q2cflfkfjfifhfgfffefdfcfbfaf`p+01Cp+01BQ2df_f^f\f[fWfRfXf]OHS35Q2fp+01Ap+01Cp+01BQ2dp+01@f~f}fpQ1gQ19f\O2S36f|f{fzfyfxfwfvfuQ1gQ19f[O2S37fmQ1gQ19Q1Uf[Q1ef\O1O2S38O2S39Q1gQ19Q1UQ38Q1fO2O2S3:foQ1gQ19fZO2S3;Q1hfnQ1gQ19fYO2S3<Q2hftfsfrfqOOf_Q2lf^Q2mf]Q2nQ1\O1Q2tQ1>Q1IQ1;Q1;Q1;Q12Q1;Q12Q12Q12Q1;Q12Q1;Q12Q2uO1O1O1O1O1S3=O1O1O1O1O1O1O1O1S3>Q2wQ1>Q3>O2O3S3?g01I0Q2tQ1=Q1IQ2qO1S3@Q2wQ1=Q1IQ3=O1O2O3Q2xO2S3AQ1IQ14O1S3BQ2eg01I\S3CQ1:Q3CQ1:Q3CQ1:Q3CQ1:Q3CQ1:Q3CQ1:g01JIQ1:O1S3Dg01K6S3EQ1:fqO2S3FQ3DO4S3GQ3EQ1:fwO2S3HQ3DO4Q3EQ1:f}O2S3IQ3CQ1:Q3DQ3EQ1:Q3;O2Q3DO4S3JO4Q3EQ1:p+01BO2S3KQ3CQ1:Q3CQ1:Q3DQ3EQ1:fmO2Q3DO4Q3EQ1:f{O2S3LQ3CQ1:Q3DQ3EQ1:Q2hO2Q3DO4S3MO4O4Q3EQ1:p+01AO2S3NQ3CQ1:Q3CQ1:Q3CQ1:Q3DQ3EQ1:fuO2Q3DO4S3OQ3EQ1:Q36O2S3PQ3CQ1:Q3DQ3EQ1:fnO2Q3DO4S3QO4Q3EQ1:p+01@O2S3RQ3CQ1:Q3CQ1:Q3DQ3EQ1:Q3:O2Q3DO4Q3EQ1:fyO2S3SQ3CQ1:Q3DQ3EQ1:fsO2S3TQ3DO4S3UO4O4O4S3VQ2mQ3CQ1:Q3CQ1:Q3CQ1:Q3CQ1:Q3DQ3EQ1:fvO2Q3DO4S3WQ3EQ1:fpO2S3XQ3CQ1:Q3DQ3EQ1:Q1hO2Q3DO4S3YO4Q3EQ1:Q2dO2S3ZQ3CQ1:Q3CQ1:Q3DQ3EQ1:Q39O2Q3DO4Q3EQ1:fzO2S3[Q3CQ1:Q3DQ3EQ1:ftO2S3\Q3DO4S3]O4O4S3^Q3EQ1:p+01CO2S3_Q3CQ1:Q3CQ1:Q3CQ1:Q3DQ3EQ1:Q37O2Q3DO4S3`Q3EQ1:Q2}O2S3aQ3CQ1:Q3DQ3EQ1:Q3<O2Q3DO4S3bO4Q3EQ1:f~O2S3cQ3CQ1:Q3CQ1:Q3DQ3EQ1:foO2Q3DO4S3dQ3EQ1:fxO2S3eQ3CQ1:Q3DQ3EQ1:frO2S3fQ3DO4S3gO4S3hO4O4O4S3if_Q1gQ19Q1IQ12Q12Q12Q1;Q2jO1S3jO1O1O1O1O2S3kf^Q2mf]Q2nQ1\O1O7Q2SQ1@Q1?O1S3lQ3EQ1?Q3?O2S3mO2Q25Q3lg01KXS3nQ1\Q2lO2Q3mO3dQ2SQ2Tg01LZS3oO2S3pQ25Q2Tg01M:S3qQ3?O1Q3oO3dQ2SQ1@Q2Xg01N:S3rQ1DO2S3sO1S3tQ3EQ3sQ2ZQ3rQ1DQ3AQ3BO4O2S3uO2Q25Q3tg01NfS3vQ3?O1Q3uO3dg01OWS3wQ1:Q1:g01Q3S3xg01R;S3yQ2eQ3CQ1:Q3CQ1:Q3CQ1:Q3CQ1:Q3CQ1:Q3gQ3eQ3DO4Q3cQ3`O4S3zQ3_Q3CQ1:Q3QQ3EQ1:f|O2S3{Q3MO4O4Q3KQ3CQ1:Q3CQ1:Q3WQ3EQ1:Q1gQ19f]O2O2S3|Q3dO4Q3NQ3CQ1:Q3CQ1:Q3DQ3EQ1:Q1gQ19Q1UQ1Uf\Q1ef]O1O2S3}Q1fO2O2O2Q3DO4Q3[Q3]O4O4S3~O4S40Q2mQ3CQ1:Q3CQ1:Q3CQ1:Q3CQ1:Q3DQ3HQ3DO4S41Q3FQ3YO4Q3ZQ3CQ1:Q3CQ1:Q3DQ3EQ1:Q1gQ19Q3}O2O2Q3DO4Q3LQ3OO4O4S42Q3EQ1:p+01DO2S43Q3CQ1:Q3CQ1:Q3CQ1:Q3DQ3PQ3DO4S44Q3EQ1:f0O2S45Q3JO4Q3RQ3CQ1:Q3CQ1:Q3DQ3XQ3DO4S46Q3SQ3UO4S47O4O4O4f`Q3kf_Q2mf^Q2nQ1\O1O7O2i2>1tpB012>Q33Q2}f0O5Q34Q1\Q35Q3if_Q3kf^Q2mf]Q2nQ1\O1Q2tQ1>Q1IQ1;Q1;Q12Q12Q12Q12Q12Q12Q1;Q12Q1;Q12Q1;Q1;Q12Q12Q1;Q12Q1;Q12Q12Q12Q1;Q12Q1LO1O1O1O1S48O1O1O1O1O1S49O1O1O1O1O1O1O1O1S4:O1O1O1O1O1O1O1O1S4;Q2wQ1>Q4;O2O3S4<g01SBS4=g01SnQ2UQ2tQ1=Q3@Q2wQ1=Q1IQ4:O1O2O3S4>Q2tQ1=Q3@Q2wQ1=Q1IQ49O1O2O3Q2tQ32Q1IQ48O1S4?Q2wQ32Q4?O2O3S4@O5S4AQ3BQ2eQ3CQ1:Q3VQ2mQ3CQ1:Q3^Q3_Q3CQ1:Q3CQ1:Q3`Q3EQ1:Q1gQ19Q1IQ12Q12Q12Q1;Q1;Q1;Q12Q1;Q12Q1;Q12Q1;Q12Q12Q1;Q1SO1O1O1O1O1O1O1O1S4BO1O1O1O1O1O1O1O1S4CO2S4DO2S4EQ3bO4Q3cQ3hO4O4O4f_Q1gQ19Q1IQ12Q12Q1;Q3jO1O1O1O1O2S4Ff^Q2mf]Q2nQ1\O1O7S4GQ2SQ3lQ3EQ1?Q4<O2S4HO2Q25Q3lQ3nQ1\Q3kO2Q4HO3dQ3pQ25Q2TQ3qQ4<O1Q3oO3dQ2SQ3tQ3EQ3sQ2ZQ3rQ1DQ4AQ3BO4O2S4IO2Q25Q3tQ3vQ4<O1Q4IO3dg01TZS4JQ1\Q2nQ1\O1f]Q30Q19Q2}Q31Q32Q19Q4@O3O3S4KQ1cQ1Fg01V=S4LQ19g01VfS4MQ19g01WDS4Nf0O1O4i2?2bspB012?Q4DQ1:Q3xQ2Xg01XDS4OQ1CO2S4PQ2ZQ4OQ1Cg01XmS4Qg01YVS4RQ1=Q1:Q4>f0Q3CQ1:Q40Q2mQ3CQ1:Q42Q43Q3CQ1:Q3CQ1:Q44Q3aQ3JO4Q3RQ47O4O4O4O5f`Q30Q19Q3kQ1gQ19Q3BO2S4SO3f_Q2mO5f^O4O2i2@1xpB012@Q3xQ3yQ4GO2S4Tg01ZFQ1\f]Q1IQ12Q12Q12Q1;Q12Q1;Q1;Q1;Q2{O1O1O1O1O1O1O1O1O1S4UQ1]Q1^Q1jQ4DO1S4VQ1dQ1^O1O3Q1aQ4DQ4KfHQ2SQ1@Q1^O1Q3EQ1^Q4VO2O2g01[iQ4KQ4UQ1UQ4Ug01]JS4WQ1aO1O2g01]jQ1:Q4KQ1gQ19Q1UQ1ZQ19Q2}O2Q4?O2O2Q1gQ19Q1UQ2|Q4?O2O2g01^HS4XQ2}Q32Q4@O3g01_hS4YQ2|Q4?O2O6g01aLQ4UQ1aQ2SQ1DQ1WO2S4ZO3O5O:g01bfS4[Q4TO1O;Q2oQ1:g01dAS4\Q4DQ2pQ32Q2tQ32Q1tQ2wQ32Q1tO2O3S4]O2S4^O2Q1:Q25Q1@Q1:O1S4_Q1@Q1FQ4_g01e^S4`Q1\f^f0Q1bO4Q3EQ1:Q31Q1>Q19Q4LQ19Q4MQ1>Q4Nf0O1O4O3S4aO2S4bQ2mn10112@00021112?00Q3EQ1:g01fcQ1uO1S4cO2S4dO3pB012=S4eQ2oQ1:Q1gQ19Q1UQ4CQ4^O2O2Q4eQ2oQ1@Q1FO1S4fQ3EQ1Fg01h6Q1vO1O2Q4fQ25Q4_Q1@Q1FQ4_f0Q4bQ2mn10112@00021112?00Q4dO3i2A1opB012AQ2oQ1:Q4cQ1:Q25Q4_Q45Q4dO3pB012=Q2SQ4_Q4dO2Q25Q4_Q4dQ4dO3eQ31Q1>Q19Q4LQ19Q4MQ1>Q4Ng01iMQ1uO1O1O4O3g01j_Q1uO1O6Q4`Q1\f]Q1gQ19Q1IQ12Q12Q1;Q12Q12Q1;Q1;Q4BO1O1O1O1O1O1O1O1S4gO2S4hQ1bO4g01l>Q1\f]Q4gQ1wQ1aQ1vQ1bQ4hfGQ2SQ1@Q1^O1Q3EQ1^Q1vO2S4iO2Q25Q1@Q1^O1g01m^Q1wQ1aO2Q4iO3eQ2Sg01o6S4jQ1bO2Q25Q4jQ1bg01oUQ1vO1O3eQ2SQ1:g020kQ1UQ4gQ4WQ1aO1O2O1S4kO2Q25Q1:Q4hQ4kO3eO<O6Q1gQ19Q1UQ1ZQ19Q4DO2Q4^O2O2Q4YQ4CQ4^O2O6Q30Q19Q4DQ31Q32Q19Q4]O3O3S4lQ4XQ4DQ32Q4]O3O6Q25Q4_g022<Q1\f]Q4lQ1bQ1FQ4apB012?S4mO5S4nQ4dO3eQ25Q4_Q4nQ4dQ4_eO3Q34Q1\Q2cfmflfkfjfifhfgfffefdfcfbfap+01Dp+01CQ2df`f_f]f\fXfSfYf^OHS4oQ3CQ1:Q40Q2mQ3CQ1:Q42Q43Q3CQ1:Q3CQ1:Q44Q4EQ3JO4Q3RQ47O4O4S4pO4f`Q4Ff_Q2mf^Q2nQ1\O1Q2tQ1>Q1IQ1;Q1;Q12Q12Q12Q12Q12Q1;Q1;Q12Q1;Q12Q12Q1;Q12Q12Q1;Q12Q1;Q12Q1sO1S4qO1O1O1O1S4rO1O1O1O1O1O1O1O1S4sO1O1O1O1O1O1O1O1S4tQ2wQ1>Q4tO2O3S4uQ4=g023\Q2UQ2tQ1=Q1IQ1qO1S4vQ2wQ1=Q1IQ4sO1O2O3S4wQ2tQ1=Q3@Q2wQ1=Q1IQ4rO1O2O3Q4]O5S4xQ3BQ2eQ3CQ1:Q3CQ1:Q3CQ1:Q3zQ3_Q3CQ1:Q3QQ4dQ3MO4O4Q3KQ3~O4Q2mQ4pO4S4yf`Q1gQ19Q1IQ12Q12Q12Q12Q12Q12Q12Q1;Q2iO1O1S4zO1S4{O1S4|O1S4}O1O1O1O1S4~O2S50f_Q2mf^Q2nQ1\O1O7S51Q2SQ3lQ3EQ1?Q4uO2S52O2Q25Q3lQ3nQ1\Q4FO2Q52O3dQ3pQ25Q2TQ3qQ4uO1Q3oO3dQ2SQ3tQ3EQ3sQ2ZQ3rQ1DQ4xQ3BO4O2S53O2Q25Q3tQ3vQ4uO1Q53O3dQ4JQ1\Q2nQ1\O1f^Q4lQ1bQ4mQ4cQ1:Q3xQ4PQ2ZQ4OQ1CQ4QQ4RQ1=Q1:Q4wf0Q3CQ1:Q3CQ1:Q3CQ1:Q3CQ1:Q3CQ1:Q3UQ3SQ3DO4Q3RQ44O4S54Q43Q3CQ1:Q3dQ3IQ3MO4O4Q3_Q3CQ1:Q3CQ1:Q41Q3EQ1:Q1gQ19f^O2S55O2S56Q46O4Q3KQ3CQ1:Q3CQ1:Q3DQ3EQ1:Q1gQ19Q1UQ1Uf]Q1ef^O1O2S57Q1fO2O2O2Q3DO4Q3LQ3OO4O4S58O4Q2mQ3CQ1:Q3CQ1:Q3CQ1:Q3CQ1:Q3DQ3eQ3DO4S59Q3fQ3YO4Q3ZQ3CQ1:Q3CQ1:Q3DQ3EQ1:Q1gQ19Q57O2O2Q3DO4Q3{Q3WO4O4Q3EQ1:p+01EO2S5:Q3CQ1:Q3CQ1:Q3CQ1:Q3DQ3|Q3DO4S5;Q4EQ3`O4Q3NQ3CQ1:Q3GQ3[Q3]O4O4O4S5<O4O5faQ30Q19Q4FQ4SO3f`Q2mO5f_O4O2pB012@Q3xQ3yQ51O2S5=f0Q4[Q5=O1O;Q34Q1\Q4oQ4yf`Q50f_Q2mf^Q2nQ1\O1Q2tQ1>Q1IQ1;Q1;Q12Q12Q12Q1;Q1;Q12Q12Q12Q1;Q12Q12Q12Q12Q1;Q1;Q12Q1;Q18O1O1O1O1S5>O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S5?Q2wQ1>Q5?O2O3S5@g024HS5Ag0254Q2tQ1=Q4vQ2wQ1=Q1IQ5>O1O2O3Q2tQ1=Q1WQ2wQ1=Q1~O2O3Q2tQ11Q1xO1S5BQ1IQ12Q2rO1O1S5CQ2wQ5BQ5CO2O3S5DO4S5EQ3BQ2eQ4yf`Q2TQ1:g025fS5FQ19Q4cQ1hO3S5GQ1gQ19Q1IQ12Q12Q12Q1;Q12Q1;Q4zO1O1O1O1O1O1O1S5HO2S5IQ1gQ19Q1IQ12Q12Q1;Q4}O1O1O1O1S5JO2S5Kn0100000020000S5Lf_Q2mf^Q2nQ1\O1O7Q2SQ3lQ3EQ1?Q5@O2S5MO2Q25Q3lQ3nQ1\Q50O2Q5MO3dQ3pQ25Q2TQ3qQ5@O1Q3oO3dQ2SQ3tQ3EQ3sQ2ZQ3rQ1DQ5EQ3BO4O2S5NO2Q25Q3tQ3vQ5@O1Q5NO3dg026SS5OQ1:Q3xQ3yQ2eQ3CQ1:Q3CQ1:Q3CQ1:Q54Q43Q3CQ1:Q3dQ4dQ3MO4O4Q3_Q58O4Q2mQ5<O4S5Pfaf0f`Q2mf_Q2nQ1\O1O7O2i2B1ypB012BQ2TQ1:Q5FQ19Q4cg027oO3Q30Q19Q50Q31Q5BQ19Q5DO3O3Q30Q19Q50Q4SO3n0100000020101Q5Lg028TS5QQ5GQ4~Q5HQ5JQ3BQ5BQ5DQ2SQ1DQ5HO2Q2SQ1DQ5JO2O9O4g02:4S5RQ2TQ5GQ3oQ4ZQ25Q1DQ1WQ1ZQ19Q1hO2S5SO3S5TdQ5Tg02:PS5UQ1DQ1WQ1DQ25Q2Tg02:lS5VQ1ZQ19Q4cO2S5Wf0O2Q3oO3i2C1zpB012CQ3pQ5Sf0O6i2D1HpB212DQ25Q2TQ5VQ5WQ5SO2Q3oO3eQ25Q2TQ5GQ3oO3eO4Q25Q2TQ3oQ5GO3Q5UQ2TQ3oQ2TQ2bQ1\Q2cfofnfmflfkfjfifhfgfffefdfcp+01Fp+01EQ2dfbfaf_f^fZfUf[f`OHS5XQ2eQ3CQ1:Q3CQ1:Q3CQ1:Q3CQ1:Q3CQ1:Q3]Q3[Q3DO4Q3NQ5;O4Q5:Q3CQ1:Q46Q4dQ3MO4O4Q43Q3CQ1:Q3CQ1:Q59Q3EQ1:Q1gQ19f_O2S5YO2S5ZQ3GO4Q3_Q3CQ1:Q3CQ1:Q3DQ3EQ1:Q1gQ19Q1UQ1Uf^Q1ef_O1O2S5[Q1fO2O2O2Q3DO4Q3{Q3WO4O4O4S5\Q2mQ3CQ1:Q3CQ1:Q3CQ1:Q3CQ1:Q3DQ3SQ3DO4S5]Q3TQ3YO4S5^Q3ZQ3CQ1:Q3CQ1:Q3DQ3EQ1:Q1gQ19Q5[O2O2Q3DO4S5_Q3IQ41O4O4Q3EQ1:p+01FO2S5`Q3CQ1:Q3CQ1:Q3CQ1:Q3DQ56Q3DO4S5aQ4EQ44O4Q3KQ3CQ1:Q3gQ3LQ3OO4O4S5bO4O4S5cfbQ2TQ1:f0Q5IQ5Kn0100000020000faQ2mf`Q2nQ1\O1O7O3pB012=Q2oQ1:Q4\Q55Q2pQ32Q2tQ32Q1WQ2wQ32Q1WO2O3S5dO2S5eO2Q1:Q25Q1:f0Q5YO3pB012=S5fQ2oQ1:Q1gQ19Q1Uf^Q5eO2O2Q5fQ2oQ1Df^Q1DQ25Q1:Q1gQ19f0O2S5gQ5YO3pB012CQ2SQ1:Q55O2Q25Q1:Q55Q55O3eQ1Uf^Q1WO2g02;If^O1O6Q1gQ19Q1UQ1ZQ19Q55O2Q5eO2O2Q4Yf^Q5eO2O6g02;jS5hg02<RS5iQ55Q31Q32Q19Q5dO3S5jO3S5kg02=>S5lQ55Q32Q5dO3O6Q25Q1:Q5kQ55Q1:eO3Q34Q1\Q5XQ5cfbQ5KfaQ2mf`Q2nQ1\O1Q2tQ1>Q1IQ1;Q1;Q12Q12Q1;Q12Q12Q12Q12Q1;Q1;Q12Q12Q12Q12Q1;Q14O1S5mO1O1O1O1O1O1O1O1S5nO1O1O1O1O1O1O1O1S5oQ2wQ1>Q5oO2O3S5pg02>]S5qQ5iQ2tQ1=Q2yQ2wQ1=Q1IQ5nO1O2O3Q2tQ1=Q1IQ5mO1S5rQ2wQ1=Q5rO2O3Q5dO4S5sQ3BQ2eQ3CQ1:Q5\Q2mQ3CQ1:Q3CQ1:Q5^Q3ZQ3CQ1:Q5_Q5ZQ41O4O4Q5`Q5bO4O4S5tfbQ1gQ19Q1IQ12Q12Q12Q1;Q4|O1S5uO1O1O1O1S5vO2S5wfaQ2mf`Q2nQ1\O1O7Q2SQ3lQ3EQ1?Q5pO2S5xO2Q25Q3lQ3nQ1\Q5KO2Q5xO3dQ3pQ25Q2TQ3qQ5pO1Q3oO3dQ2SQ3tQ3EQ3sQ2ZQ3rQ1DQ5sQ3BO4O2S5yO2Q25Q3tQ3vQ5pO1Q5yO3dQ3wQ1:Q1:Q3xQ3yQ2eQ3CQ1:Q3CQ1:Q3CQ1:Q3CQ1:Q3CQ1:Q3OQ3LQ3DO4Q3KQ5aO4S5zQ5`Q3CQ1:Q3GQ4dQ3MO4O4Q5:Q3CQ1:Q3CQ1:Q5]Q3EQ1:Q1gQ19f`O2S5{O2S5|Q3gO4Q43Q3CQ1:Q3CQ1:Q3DQ3EQ1:Q1gQ19Q1UQ1Uf_Q1ef`O1O2S5}Q1fO2O2O2Q3DO4Q3IQ41O4O4S5~O4S60Q2mQ3CQ1:Q3CQ1:Q3CQ1:Q3CQ1:Q3DQ3[Q3DO4S61Q3\Q3YO4S62Q3ZQ3CQ1:Q3CQ1:Q3DQ3EQ1:Q1gQ19Q5}O2O2Q3DO4S63Q45Q59O4O4Q3EQ1:p+01GO2S64Q3CQ1:Q3CQ1:Q3CQ1:Q3DQ5ZQ3DO4Q4EQ5;O4Q3_Q3CQ1:Q3UQ3{Q3WO4O4S65O4O4fcQ5wfbQ2mfaQ2nQ1\O1O7O2pB012>Q5hQ5iQ5YQ5jO3Q5Yf0O5Q34Q1\Q5XQ5tfbQ5wfaQ2mf`Q2nQ1\O1Q2tQ1>Q1IQ1;Q1;Q12Q12Q12Q1;Q1;Q12Q12Q12Q1;Q12Q12Q1;Q1;Q1;Q12Q12Q1;Q1rO1O1O1O1S66O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S67Q2wQ1>Q67O2O3S68Q5Ag02?IQ2tQ1=Q5rQ2wQ1=Q1IQ66O1O2O3Q2tQ1=Q4vQ2wQ1=Q4vO2O3S69Q2tQ5BQ27Q2wQ5BQ27O2O3S6:O4S6;Q3BQ2eQ5tfbQ2TQ1:g02@;S6<Q19Q5YQ4cO3S6=Q1gQ19Q1IQ12Q12Q12Q12Q1;Q4{O1O1O1O1O1O1S6>O2S6?Q1gQ19Q1IQ12Q12Q1;Q5uO1O1O1O1S6@O2S6An0100000020000S6BfaQ2mf`Q2nQ1\O1O7Q2SQ3lQ3EQ1?Q68O2S6CO2Q25Q3lQ3nQ1\Q5wO2Q6CO3dQ3pQ25Q2TQ3qQ68O1Q3oO3dQ2SQ3tQ3EQ3sQ2ZQ3rQ1DQ6;Q3BO4O2S6DO2Q25Q3tQ3vQ68O1Q6DO3dQ5OQ1:Q3xQ3yQ2eQ3CQ1:Q60Q2mQ3CQ1:Q3CQ1:Q62Q3ZQ3CQ1:Q63Q5|Q59O4O4Q64Q65O4S6EO4fcf0fbQ2mfaQ2nQ1\O1O7O2pB012BQ2TQ1:Q6=Q30Q19Q5wQ31Q5BQ19Q6:O3O3Q30Q19Q5wQ4SO3n0100000020101Q6BQ5QQ6=Q5vQ6>Q6@Q3BQ5BQ6:Q2SQ1DQ6>O2Q2SQ1DQ6@O2O9O4Q2oQ1:Q1uQ1:Q2bQ1\Q2cfpfofnfmflfkfjfifhfgfffefdp+01Gp+01FQ2dfcfbf`f_f[fVf\faOHQ2eQ3CQ1:Q3CQ1:Q3CQ1:Q5zQ5`Q3CQ1:Q3GQ45Q3MO4O4Q5:Q5~O4Q2mQ6EO4fcQ2TQ1:Q6<Q19Q5{f0O3Q6?Q6An0100000020000fbQ2mfaQ2nQ1\O1O7O3pB012=g02@hf_Q1nO2g02AJS6FQ1Pf_Q1nO2Q1HQ1nf_O2g02AnS6Gf_Q1nO2O3Q6Gf`Q1nO2Q2TQ6FQ1PfaQ1nO2Q1HQ1nfaO2Q2bQ1\Q2cfsfrfqfpfofnfmflfkfjfifhfgp+01Jp+01IQ2dfffefcfbf^fYf_fdOHQ2eQ3CQ1:Q3CQ1:Q3CQ1:Q3CQ1:Q3CQ1:Q59Q3cQ3DO4Q5:Q3CQ1:Q3DQ3EQ1:Q1gQ19faO2O2Q3DO4S6HO4Q3EQ1:p+01IO2S6IQ3CQ1:Q3]Q3EQ1:Q1uO2S6JQ3MO4O4Q3EQ1:p+01HO2S6KQ3CQ1:Q3CQ1:Q3CQ1:Q3DQ3{Q3DO4S6LQ3EQ1:Q1gQ19fcO2S6MO2S6NQ3OO4Q64Q3CQ1:Q3CQ1:Q3DQ3EQ1:Q1gQ19Q1UQ1UfbQ1efcO1O2S6OQ1fO2O2O2Q3DO4Q3NQ61O4O4O4Q2mQ3CQ1:Q3CQ1:Q3CQ1:Q3CQ1:Q3DQ3IQ3DO4S6PQ3HQ3YO4Q3ZQ3CQ1:Q3CQ1:Q3DQ3EQ1:Q1gQ19Q6OO2O2Q3DO4Q6NQ3CQ1:Q3DQ3LQ3DO4S6QO4O4Q3EQ1:p+01JO2S6RQ3CQ1:Q3CQ1:Q3CQ1:Q3DQ3EQ1:Q1gQ19fbO2O2Q3DO4S6SQ4EQ3CQ1:Q3DQ5|Q3DO4O4Q5`Q3CQ1:Q3WQ3RQ5]O4O4O4O4ffQ2TQ1:Q6<Q19Q6MQ1uO3S6TQ6?Q6An0100000020000feQ2mfdQ2nQ1\O1O7O3f1Q1PfbQ1nO2Q5RQ2TQ6TQ2UQ2SQ1DQ1nO2Q25Q1DQ1nQ1ZQ19Q1uO2S6UO3S6VdS6WQ6VQ5UQ1DQ1nQ1DQ25Q2TQ6GQ1ZQ19Q1gQ19feO2S6XO2f0O2S6YQ2UO3pB012CQ2oQ1DfdQ1DQ25Q2TQ6Gf0Q1nO2S6ZQ2UO3pB012CQ1DQ1DQ1GQ25Q2TQ6Gf1f0O2S6[Q2UO3Q1Pf2f1O2S6\pB1000Q1Pf1f0O2Q25Q2TQ6Gf2f1O2S6]Q2UO3pB1000S6^Q6\Q25Q2TQ6Gf3f2O2S6_Q2UO3pB1000g02BKf1f0O2f0n2001000000120000000i2E1mpB012Ei2F1npB012FQ1DQ1DQ6^pB112EpB112Ff0feQ1nQ1DQ1dQ2AO1Q1EQ2AO1Q2BQ2CQ1DO1Q2DQ2EQ1DO1Q2FQ2GQ2GQ2HQ2JQ2EQ1DO1Q2FQ2GQ2GQ2HQ2KQ1DQ2Ng02BkS6`Q2LQ1DQ1nO2S6aO4Q2OO7S6bQ2QQ2GO1Q6bO8Q2RQ2VpB2121pB2122pB2123pB0124Q1DQ1Pf0Q1nO2S6cQ1Pf1Q1nO2pB1000pB1124f0fff3O2S6dpB2126O3pB212DQ1ZQ19Q1gQ19fdO2S6eO2S6fg02CRfdQ28Q1KQ1IQ18O1S6gO2Q29Q1HQ1WQ6gO2Q1PQ1WQ1JQ1KQ6gO2S6hO2pB1000pB1000Q2:Q2;Q2<Q1KQ6gf1O3pB0000pB0120Q2:Q2;Q1HQ1WQ6hO2pB1000pB1120Q1DQ1dQ2AO1Q1EQ2AO1Q2BQ2CQ1DO1Q2DQ2EQ1DO1Q2FQ2GQ2GQ2HQ2IQ2EQ1DO1Q2FQ2GQ2GQ2HQ2PQ2JQ2EQ1DO1Q2FQ2GQ2GQ2HQ2KQ1DQ2NQ2MQ2LQ1DQ1IQ12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q1mO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S6iO2O4Q2OO7O7Q2QQ2GO1Q2IQ2EQ1DO1Q2FQ2GQ2GQ2HQ2JQ2EQ1DO1Q2FQ2GQ2GQ2HQ2KQ1DQ2LQ1DQ1WO2S6jQ2MQ2NO4Q2OO7Q2JQ2EQ1DO1Q2FQ2GQ2GQ2HQ2KQ1DQ2NQ6`g02E0S6kQ1DQ2LQ1DQ1KO2S6lQ19O3O4Q2OO7O7O8Q2RQ2VpB2121pB2122pB2123pB0124Q1DQ1GQ2WQ1Hf0Q6iO2O2Q1GQ1HQ1Wf1O2Q1Pf1Q6hO2O2pB1000pB1124f0fgf\O2pB2126pB2127pB2128O2S6mO6Q6Uf0O6pB212DQ25Q2TQ6GQ1ZQ19Q6MO2Q6UO2S6nQ2UO3eQ25Q2TQ6TQ2UO3eO4Q25Q2TQ2UQ6TO3Q5UQ2TQ2UQ2TQ2bQ1\Q2cfuftfsfrfqfpfofnfmflfkfjfip+01Lp+01KQ2dfhfgfefdf`f[faffOHS6oQ2eQ3CQ1:Q3CQ1:Q3CQ1:Q3CQ1:Q3CQ1:Q61Q3NQ3DO4Q64Q3CQ1:Q3DQ6NQ3DO4S6pO4Q3EQ1:p+01KO2S6qQ3CQ1:Q3WQ6JQ3MO4O4Q6RQ3CQ1:Q3CQ1:Q3CQ1:Q3DQ3cQ3DO4S6rQ3EQ1:Q6XO2S6sQ41O4Q6IQ3CQ1:Q3CQ1:Q3DQ3EQ1:Q1gQ19Q1UQ1UfdQ1efeO1O2S6tQ1fO2O2O2Q3DO4Q3_Q6LO4O4O4S6uQ2mQ3CQ1:Q3CQ1:Q3CQ1:Q3CQ1:Q3DQ3RQ3DO4S6vQ3SQ3YO4S6wQ3ZQ3CQ1:Q3CQ1:Q3DQ3EQ1:Q1gQ19Q6tO2O2Q3DO4S6xQ6sQ6PO4O4Q3EQ1:p+01LO2S6yQ3CQ1:Q3CQ1:Q3CQ1:Q3DQ3EQ1:Q6eO2S6zQ3DO4S6{Q4EQ6SO4Q6KQ3CQ1:Q59Q3KQ6QO4O4S6|O4O4S6}fhQ2TQ1:f0Q6?Q6An0100000020000fgQ2mffQ2nQ1\O1O7O3pB012=S6~g02ESS70p+01Kp+01Jp+01Ip+01Hp+01Gp+01FQ1uQ6ep+01Bp+01Ap+01@f~f}f|f{fzfyfxfwfvfuftfsfrfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZQ2oQ1DfdQ1DQ25Q1:Q6XQ5gO3pB012CQ2SQ1:Q6eO2Q1kfdQ1nO2g02G;fdQ1nQ1DQ1dQ2AO1Q1EQ2AO1Q2BQ2CQ1DO1Q2DQ2EQ1DO1Q2FQ2GQ2GQ2HQ6bQ2QQ2GO1Q2JQ2EQ1DO1Q2FQ2GQ2GQ2HQ2KQ1DQ2NQ2MQ6aO4Q2OO7O8Q2RQ2VpB2121pB2122pB2123pB0124Q1DQ6cQ1Hf1Q1nO2pB1000pB1124f0fef2O2pB2126O3O6fYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDOwQ2bQ1\Q2cftfsfrfqfpfofnfmflfkfjfifhp+01Kp+01JQ2dfgfffdfcf_fZf`feOHS71Q2eQ3CQ1:Q3CQ1:Q3CQ1:Q3CQ1:Q3CQ1:Q5]Q3RQ3DO4Q5`Q6SO4Q6RQ3CQ1:Q3OQ6JQ3MO4O4Q6IQ3CQ1:Q3CQ1:Q6PQ6zQ3WO4Q6KQ3CQ1:Q3CQ1:Q3DQ3EQ1:Q1gQ19Q1UQ1UfcQ1efdO1O2S72Q1fO2O2O2Q3DO4Q3KQ6QO4O4O4Q2mQ3CQ1:Q3CQ1:Q3CQ1:Q6rQ3eQ3YO4Q3ZQ3CQ1:Q3CQ1:Q3DQ3EQ1:Q1gQ19Q72O2O2Q3DO4Q6zQ6LO4O4Q6qQ3CQ1:Q3CQ1:Q6pQ4EQ6HO4Q64Q3CQ1:Q41Q3NQ61O4O4O4O4S73fgQ6?ffQ2mfeQ2nQ1\O1O7O3eQ6<Q19Q6eQ1uO3S74f0O6pB212Di2G1CpB012Gf0O1Q1HQ1nfbO2Q5RQ2TQ6TQ3oQ6WQ6VQ5UQ1DQ1nQ1DQ25Q2TQ6YQ3oO3pB012CQ2oQ1DfdQ1DQ25Q2TQ6ZQ3oO3pB012CQ1DQ1DQ1GQ25Q2TQ6[Q3oO3Q1Hf1f2O2S75pB1000Q1Hf0f1O2Q25Q2TQ6]Q3oO3pB1000S76Q75Q25Q2TQ6_Q3oO3pB1000g02GZf1f0O2f0n2001000000120000000pB012BpB012@Q1DQ1DQ76pB112BpB112@f0feQ1nQ1DQ1dQ2AO1Q1EQ2AO1Q2BQ2CQ1DO1Q2DQ2EQ1DO1Q2FQ2GQ2GQ2HQ2JQ2EQ1DO1Q2FQ2GQ2GQ2HQ2KQ1DQ6aQ2MQ2NO4Q2OO7S77Q2QQ2GO1Q77O8Q2RQ2VpB2121pB2122pB2123pB0124Q1DQ1HQ1nf0O2Q1HQ1nf1O2pB1000pB1124Q6dpB2126S78O3pB212DQ6fQ6mO6Q6Uf0O6pB212DQ25Q2TQ6nQ3oO3eQ25Q2TQ6TQ3oO3eO4Q25Q2TQ3oQ6TO3Q5UQ2TQ3oQ6~Q2oQ1:Q4\Q1uQ5eO2Q1:Q25Q1:f0Q1uO3pB012=S79Q2oQ1:Q1gQ19Q1UQ1nQ5eO2O2Q79Q2SQ1:Q1uO2S7:Q25Q1:Q1uQ1uO3eQ1gQ19Q1UQ6UQ5eO2O2Q4YQ1nQ5eO2O6Q5hQ5iQ1uQ5jO3S7;Q5lQ1uQ32Q5dO3O6Q25Q1:Q7;Q1uQ1:eO3Q34Q1\Q6oQ6}fhQ6AfgQ2mffQ2nQ1\O1Q2tQ1>Q1IQ1;Q1;Q12Q12Q1;Q12Q12Q12Q12Q1;Q1;Q12Q4qO1O1O1O1O1S7<O1O1O1O1O1O1O1O1S7=Q2wQ1>Q7=O2O3S7>Q5qQ5iQ2tQ1=Q2yQ2wQ1=Q1IQ7<O1O2O3Q69Q5dO4S7?Q3BQ2eQ3CQ1:Q6uQ2mQ3CQ1:Q3CQ1:Q6wQ3ZQ3CQ1:Q6xQ6JQ6PO4O4Q6yQ6|O4O4fhQ6?fgQ2mffQ2nQ1\O1O7Q2SQ3lQ3EQ1?Q7>O2S7@O2Q25Q3lQ3nQ1\Q6AO2Q7@O3dQ3pQ25Q2TQ3qQ7>O1Q3oO3dQ2SQ3tQ3EQ3sQ2ZQ3rQ1DQ7?Q3BO4O2S7AO2Q25Q3tQ3vQ7>O1Q7AO3dQ3wQ1:Q1:Q3xQ3yQ2eQ3CQ1:Q3CQ1:Q3CQ1:Q3CQ1:Q3CQ1:Q6QQ3KQ3DO4Q6KQ6{O4Q6yQ3CQ1:Q41Q6JQ3MO4O4Q6qQ3CQ1:Q3CQ1:Q6vQ3EQ1:Q1gQ19ffO2O2Q59O4Q6RQ3CQ1:Q3CQ1:Q3DQ3EQ1:Q1gQ19Q1UQ1UfeQ1effO1O2S7BQ1fO2O2O2Q3DO4Q43Q6PO4O4O4Q2mQ3CQ1:Q3CQ1:Q3CQ1:Q3CQ1:Q3DQ3NQ3DO4Q3[Q3YO4Q3ZQ3CQ1:Q3CQ1:Q3DQ3EQ1:Q1gQ19Q7BO2O2Q3DO4Q45Q6rO4O4Q3EQ1:p+01MO2Q3CQ1:Q3CQ1:Q3CQ1:Q3DQ6sQ3DO4Q4EQ6pO4Q6IQ3CQ1:Q5]Q3_Q6LO4O4O4O4fiQ6?fhQ2mfgQ2nQ1\O1O7O2pB012>Q7;Q1uf0O5Q70p+01Lp+01Kp+01Jp+01Ip+01Hp+01GQ1uQ1up+01Cp+01Bp+01Ap+01@f~f}f|f{fzfyfxfwfvfuftfsfrfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[Q2oQ1DQ1nQ1DQ25Q1:Q1uQ5gO3pB012CQ7:Q1kfeQ1nO2g02H:feQ1nQ78O3O6fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEOwOBi2H3sfEpB212HQ2bQ1\Q71Q2eQ73fgQ6AffQ2mfeQ2nQ1\O1O7O3eQ74f0O6pB212DpB012Gf0O1n200212=00001021100011000i2I2b0pB212IpB212=Q4cg02HYQ1nQ2=Q2>Q2?Q2@Q1dQ2AO1Q1EQ2AO1g02J6Q1DO1Q2CQ1DO1Q2IQ2EQ1DO1Q2FQ2GQ2GQ2HQ2JQ2EQ1DO1Q2FQ2GQ2GQ2HQ2KQ1DQ6jQ2MQ6aO4Q2OO7Q2JQ2EQ1DO1Q2FQ2GQ2GQ2HQ2KQ1DQ6aQ6`Q6kQ1DQ6lQ11Q1MO1O3O4Q2OO7O7Q2RQ2VpB2121pB2122pB2123Q1GQ1HQ1WQ1nO2Q1PQ1nQ1OO2O2f0pB2126pB2127pB2128O2O6OBOBpB212HQ2bQ1\Q2cfnfmflfkfjfifhfgfffefdfcfbp+01Ep+01DQ2dfaf`f^f]fYfTfZf_OHQ2eQ5PfaQ5Kf`Q2mf_Q2nQ1\O1O7O3eQ5Gf0O6pB212DOBOBpB212HOBOBpB212Hi2J3HzqpB012Ji2K2zqpB012Kf1f0O2n200100001012112@000i2L1epB212Li2M3HzmpB212Mi2N2WMpB212Ni2O2MUpB212OQ2bQ1\Q2cfcfbfaf`f_f^f]f\f[fZfYfXfWfyfxQ1gQ19Q1|O2S7CfVfUfSfRfNfIfOfTOHQ2eQ2ffwfyfxQ7CfvfuftfgQ1gQ19fSO2fsfrfqfpfofnfmflQ1gQ19fRO2fdQ1gQ19Q2[O2Q1gQ19Q2\O2ffQ1gQ19fQO2Q1hfeQ1gQ19fPO2Q2hfkfjfifhOOfVQ2lfUQ2mfTQ2nQ1\O1O7O3ei2P3RZRpB212Pi2Q2NGpB212Qi2R2NRpB212Ri2S2MIpB012Si2T5HABlopB012Ti2U3HSPpB012Ui2V4HIMGpB012Vi2W3HLOpB012Wi2X2STpB012Xi2Y3MFHpB012Yi2Z3TLSpB012Zi2[3GLSpB012[i2\2SSpB012\i2]3FL2pB012]i2^3FL1pB012^i2_3GAFpB012_i2`2LJpB012`i2a2UJpB012ai2b2HDpB012bi2c3FRjpB012ci2d2FRpB012di2e3Hb1pB012ei2f4HABlpB012fi2g3HABpB012gi2h2HnpB012hi2i3ctxpB012ii2j2j0pB012ji2k2ljpB012ki2l2ujpB012li2m2h0pB012mi2n2b1pB012ni2o2lopB012oi2p1TpB012pi2q1BpB012qi2r2ABpB012rpB012FpB012Ei2s2fcpB012si2t1FpB012ti2u4fr12pB012ui2v4fr11pB012vi2w4fr10pB012wi2x3fr9pB012xi2y3fr8pB012yi2z3fr7pB012zi2{3fr6pB012{i2|3fr5pB012|i2}3fr4pB012}i2~3fr3pB012~i303fr2pB0130i313fr1pB0131i323fr0pB0132i333s3vpB0133i343s9vpB0134i353s6vpB0135i363s0vpB0136i372t6pB0137i382t5pB0138i392t4pB0139i3:2t3pB013:i3;2a7pB013;i3<2a6pB013<i3=2a5pB013=i3>2a4pB013>i3?2a3pB013?i3@2a2pB013@i3A2a1pB013Ai3B2a0pB013Bi3C2t2pB013Ci3D2t1pB013Di3E2t0pB013Ei3F3ra0pB013Fi3G2gppB013Gi3H2sppB013Ho").
Qed.
