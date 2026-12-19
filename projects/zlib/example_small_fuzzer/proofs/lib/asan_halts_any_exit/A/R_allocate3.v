(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/bndiv/proofs/lib/A/R_allocate3.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, addresses and numbers changed; 2 of its 561 lines of code are new or changed and 2 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)






From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac ImageA Arr Walk Image.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Malloc Require Import MallocKit_AB.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.A Require Import Layout Shadow R_small R_m2s R_setshadow R_thread R_cache_defs R_prim_defs
  R_sizeclass R_classid R_leaves F_memset R_depot_defs R_asan_defs R_allocate1 R_allocate2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_R_allocate3 () := "I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums8positive01I47Corelib4Init9Datatypes6option00I47Corelib7Numbers7BinNums1Z00I47Corelib4Init9Datatypes4list00I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z2ltC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A5R_m2s>kHighShadowEndC56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A;R_asan_defs7needed2C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A5R_m2s;kHighMemEndK47Corelib7Numbers7BinNums1Z01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A;R_allocate1;alloc_frameC45stdpp9bitvector;definitions;bv_unsignedC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib6ImageA5asegsK47Corelib4Init9Datatypes4list02I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells4cell00K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells4cell05K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K47Corelib4Init9Datatypes4list01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A;R_sizeclass7rz_sizeK47Corelib7Numbers7BinNums1Z03K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells4cell04C45stdpp9bitvector;definitions7Z_to_bvK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells4cell03K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells4cell02K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells4cell01C56Stdlib6ZArith6BinInt1Z6to_natC56Stdlib6ZArith6BinInt1Z3minC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A6Layout@g_GOT_asan_flagsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A6Layout<g_asan_flagsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A;R_setshadow?setshadow_cellsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A8R_thread3tpAC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A6Layout9g_MFHooksC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame3stkC56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem7mem_invC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A;R_asan_defs=needed2_rangeI47Corelib4Init5Logic2eq00C56Stdlib6ZArith6BinInt1Z6moduloC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A;R_asan_defs:needed2_geC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegK47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes:comparison00C56Stdlib6ZArith6BinInt1Z7compareI46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega5Tauto8GFormula03K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundI47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A;R_asan_defs=rz_size_rangeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame:munch_reflI47Corelib4Init9Datatypes4prod00K47Corelib4Init9Datatypes4prod01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame5munchC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame:wmono_reflC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame5wmonoC47Corelib4Init5Logic5proj2C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A;R_allocate36zal_exI47Corelib4Init5Logic2ex00C56Stdlib6ZArith6BinInt1Z3mulC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4Exec3evtC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A;R_allocate3=allocate_postC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib6MState2MSC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Frame3mkRC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec7seg_romC47Corelib4Init5Logic8eq_ind_rC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec7v_auipcC56Stdlib6ZArith6BinInt1Z6shiftlC45stdpp9bitvector;definitions9bv_signedK45stdpp9bitvector;definitions2bv01C45stdpp9bitvector;definitionsDZ_to_bv_obligation_1C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4StepFunsigned_Z_to_bv_add_rC45stdpp9bitvector;definitions6bv_addC4ELinuxProcessSemantics5Riscv7Prelude4sextC45stdpp9bitvector;definitions9bv_concatC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec7b_auipcC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast;sf_evt_stepK4ELinuxProcessSemantics5Riscv5Instr5instr02K4ELinuxProcessSemantics5Riscv7Prelude4tree02K4ELinuxProcessSemantics5Riscv7Prelude4tree01K47Corelib4Init9Datatypes6option01C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics:fetch_wordK47Corelib4Init9Datatypes4bool02C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8is_ecallI4ELinuxProcessSemantics5Riscv5Instr5instr00C4ELinuxProcessSemantics5Riscv7DecodeC:decode_anyC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast8sf_congTK4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result01I4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00K4ELinuxProcessSemantics5Riscv5Instr5instr06K4ELinuxProcessSemantics5Riscv5Instr5msize04C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast?sf_install_loadC45stdpp9bitvector;definitions:bv_extractK47Corelib7Numbers7BinNums1N01C4ELinuxProcessSemantics?LinuxProcessSem6BvBase@le_bytes_to_wordI4ELinuxProcessSemantics5Riscv3Sem4core00K4ELinuxProcessSemantics5Riscv3Sem4core01C4ELinuxProcessSemantics5Riscv7Prelude9bvmap_setC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast?sf_load8_directC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast=sf_addr_ztobvC56Stdlib6ZArith6BinInt1Z6of_natC47Corelib4Init5Logic8eq_transC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec9b_addsextC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4StepDunsigned_Z_to_bv_addC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast6sf_ad4C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast7sf_reflC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec6v_addiC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=ov_read_bytesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem4sx32C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells6cbytesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem3le4C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem@sext_extract_le4C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4Step@rw_cells_read_atC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells7cell_atI47Corelib4Init9Datatypes3nat00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells5csizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem2waC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast<sf_load_goalK4ELinuxProcessSemantics5Riscv5Instr5msize03K4ELinuxProcessSemantics5Riscv5Instr5instr05K4ELinuxProcessSemantics5Riscv5Instr;branch_cond01C4ELinuxProcessSemantics5Riscv7Prelude6bv_eqbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast8sf_cong1C4ELinuxProcessSemantics5Riscv3Sem2w0C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib8StepFast<sf_branch_pcC47Corelib4Init5Logic6eq_symC47Corelib4Init5Logic6eq_indC56Stdlib6ZArith6BinInt1Z3eqbC56Stdlib6ZArith6BinInt1Z7add_0_rC4ELinuxProcessSemantics5Riscv3Sem5alu64K4ELinuxProcessSemantics5Riscv5Instr5aluop01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit6Common8PropExec8alu_addiK4ELinuxProcessSemantics5Riscv5Instr5instr08K4ELinuxProcessSemantics5Riscv5Instr;branch_cond05C4ELinuxProcessSemantics5Riscv7Prelude6bv_ltuC56Stdlib6ZArith6BinInt1Z8ltb_specI47Corelib4Init9Datatypes8BoolSpec00C56Stdlib6ZArith6BinInt1Z3ltbC56Stdlib6ZArith6BinInt1Z6ltb_ltK46Stdlib9micromega=RingMicromega3Op205C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib6MState<unsigned_litK46Stdlib9micromega7EnvRing5PExpr07C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A;R_allocate3Aallocate_p3b_fillC56Stdlib6ZArith6BinInt1Z5min_lC56Stdlib6ZArith6BinInt1Z6ltb_geC56Stdlib6ZArith6BinInt1Z5min_rC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A7R_small<sx32_small_AK46Stdlib9micromega6VarMap1t01".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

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

Local Definition zmin (x y : Z) : Z := Z.min x y.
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
Notation mem := (word -> option byte).
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.

Ltac ifT_p p := lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
  replace c with true; [cbv iota| symmetry; unfold_cond; fold_lit_ux; rewrite (unsigned_lit p) by lia; solve_cond_rec] end.
Ltac ifF_p p := lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
  replace c with false; [cbv iota| symmetry; unfold_cond; fold_lit_ux; rewrite (unsigned_lit p) by lia; solve_cond_rec] end.

Definition p3_stats (m : mem) (T : Z) : Prop :=
  (exists x0 x1 x2 : word, rw_cells asegs m (T + 2800) [C8 x0; C8 x1; C8 x2])
  /\ (exists x13 : word, rw_cells asegs m (T + 2904) [C8 x13])
  /\ (exists mbs : list word, u64arr asegs m (T + 2912) mbs /\ length mbs = 32%nat).

Definition p3_pc (cf : Z) : Z := if cf =? 0 then 0x360ec else 0x360b8.

Definition p3a_tail_post_cf (cf : Z) (sp gp tp : word) (F : bvmap 5 word) (fc : bv 32) (s0v s1v s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v : word)
    (T lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
    ms' = MS (mkR ra' sp gp tp t0' t1' t2' s0v s1v a0' a1' a2' a3' a4' a5' a6' a7' s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v
                  t3' t4' t5' t6') F (Z_to_bv 64 (p3_pc cf)) fc None m' (seg_rom asegs)
    /\ munch [(T + 2800, T + 2824); (T + 2904, T + 2912 + 256); (bv_unsigned sp - 32, bv_unsigned sp)]%Z m m'
    /\ wmono asegs m m' /\ mem_inv asegs m' /\ p3_stats m' T /\ stk asegs m' lo (bv_unsigned sp).

Definition p3a_tail_post (sp gp tp : word) (F : bvmap 5 word) (fc : bv 32) (s0v s1v s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v : word)
    (T lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
    ms' = MS (mkR ra' sp gp tp t0' t1' t2' s0v s1v a0' a1' a2' a3' a4' a5' a6' a7' s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v
                  t3' t4' t5' t6') F (Z_to_bv 64 0x360b8) fc None m' (seg_rom asegs)
    /\ munch [(T + 2800, T + 2824); (T + 2904, T + 2912 + 256); (bv_unsigned sp - 32, bv_unsigned sp)]%Z m m'
    /\ wmono asegs m m' /\ mem_inv asegs m' /\ p3_stats m' T /\ stk asegs m' lo (bv_unsigned sp).

Lemma thread_cells_frame : forall TCX T W (m m' : mem), thread_cells TCX T m -> munch W m m' -> wmono asegs m m' ->
  disjoint_from W img_hull_lo (img_hull_hi - img_hull_lo) -> disjoint_from W (TCX + 0x98) 8 -> thread_cells TCX T m'.
Proof.
  intros TCX T W m m' [(KI & K & TS & T0) TT] MU WM H1 H2. unfold img_hull_lo, img_hull_hi in H1.
  unfold thread_cells, tsd_cells, g_tsd_key_inited, g_tsd_key, pth_tsd, g_pthread_tsd_main in *.
  split; [split; [| split; [| split]]|].
  - apply (rw_cells_transport asegs W m m' _ _ KI MU WM). cbn [cells_size csize Nat.add]. eapply dep_disj_sub; [exact H1| |]; lia.
  - apply (rw_cells_transport asegs W m m' _ _ K MU WM). cbn [cells_size csize Nat.add]. eapply dep_disj_sub; [exact H1| |]; lia.
  - apply (rw_cells_transport asegs W m m' _ _ TS MU WM). cbn [cells_size csize Nat.add]. unfold tpA.
    eapply dep_disj_sub; [exact H1| |]; lia.
  - apply (rw_cells_transport asegs W m m' _ _ T0 MU WM). cbn [cells_size csize Nat.add]. eapply dep_disj_sub; [exact H1| |]; lia.
  - apply (rw_cells_transport asegs W m m' _ _ TT MU WM). exact H2.
Qed.

Lemma p3_stats_frame : forall T W (m m' : mem), p3_stats m T -> munch W m m' -> wmono asegs m m' ->
  disjoint_from W (T + 2800) 368 -> p3_stats m' T.
Proof.
  intros T W m m' ((x0 & x1 & x2 & C0) & (x13 & C13) & (mbs & MB & Hl)) MU WM H. split; [| split].
  - exists x0, x1, x2. apply (rw_cells_transport asegs W m m' _ _ C0 MU WM). cbn [cells_size csize Nat.add].
    eapply dep_disj_sub; [exact H| |]; lia.
  - exists x13. apply (rw_cells_transport asegs W m m' _ _ C13 MU WM). cbn [cells_size csize Nat.add].
    eapply dep_disj_sub; [exact H| |]; lia.
  - exists mbs. split; [| exact Hl]. apply (u64arr_transport asegs W m m' _ _ MB MU WM). rewrite Hl.
    eapply dep_disj_sub; [exact H| |]; lia.
Qed.

Lemma allocate_p3a_tail_cf : forall (cf : Z) sp gp ra0 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 s0v s2v s4v s5v s6v s7v s8v s9v s11v
    fr0 fr1 fr2 fr3 fr4 fr5 fr6 fr7 fr8 fr9 fr10 fr11 fr12
    (F : bvmap 5 word) fc (m : mem) (n TCX T lo : Z),
  (0 <= cf <= 1)%Z -> (1 <= n <= 2^31)%Z ->
  alloc_frame_cf (Z_to_bv 64 cf) m (bv_unsigned sp) fr0 fr1 fr2 fr3 fr4 fr5 fr6 fr7 fr8 fr9 fr10 fr11 fr12 ->
  thread_cells TCX T m -> (0 < TCX)%Z -> (TCX + 0xa0 <= lo)%Z -> (0 < T)%Z -> (T + 4096 <= lo)%Z ->
  p3_stats m T ->
  stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 32)%Z -> (0x619000 <= lo)%Z -> (bv_unsigned sp <= 2^63)%Z ->
  mem_inv asegs m ->
  evt asegs (p3a_tail_post_cf cf sp gp (Z_to_bv 64 tpA) F fc s0v (Z_to_bv 64 n) s2v (Z_to_bv 64 (needed2 n)) s4v s5v s6v s7v s8v s9v
               (Z_to_bv 64 T) s11v T lo m)
    (MS (mkR ra0 sp gp (Z_to_bv 64 tpA) t0 t1 t2 s0v (Z_to_bv 64 n) a0 a1 a2 a3 a4 a5 a6 a7 s2v (Z_to_bv 64 (needed2 n))
             s4v s5v s6v s7v s8v s9v (Z_to_bv 64 T) s11v t3 t4 t5 t6)
        F (Z_to_bv 64 0x35f58) fc None m (seg_rom asegs)).
Proof.
  intros until lo. intros Hcf Hn FR TC HTCX HTCXl HT HTl SC ST HLO HIMG HSP MI.
  pose proof (needed2_range n Hn) as NR. pose proof (needed2_ge n ltac:(lia)) as NG. pose proof (rz_size_range n) as RZR.
  unfold alloc_frame_cf in FR.
  destruct SC as ((st0 & st1 & st2 & SC0) & (st13 & SC13) & (mbs & MBS & Hmbs)).
  pose proof (munch_refl [(T + 2800, T + 2824); (T + 2904, T + 2912 + 256); (bv_unsigned sp - 32, bv_unsigned sp)]%Z m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  assert (Hc : cf = 0%Z \/ cf = 1%Z) by lia. clear Hcf. destruct Hc as [-> | ->].
  {
  zhide.
  zstep.
  call (gcts_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ TCX T lo).
  all: try lia; try eassumption.
  do 12 zstep.
  zstep.
  destruct (Z.ltb_spec (needed2 n) 65537) as [C|C].
  - ifT.
    eapply evt_cut; [apply classid_31fx_spec; [lia| lia| assumption]|].
    intros ms' (a2' & a3' & a4' & a5' & a6' & ->).
    pose proof (ClassID_props (needed2 n) ltac:(lia)) as [Hc _].
    remember (ClassID (needed2 n)) as c eqn:Ec.
    destruct (nth_error mbs (Z.to_nat c)) as [w|] eqn:Hw; [| apply nth_error_None in Hw; lia].
    zstep. rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 3)%Z with 8%Z.
    zstep. replace (T + 2800 + 112 + c * 8)%Z with (T + 2912 + 8 * c)%Z by lia.
    pose proof (u64arr_read asegs _ (T + 2912) mbs c w (Z_to_bv 64 (T + 2912 + 8 * c)) MBS ltac:(exact Hw) ltac:(lia)
                  ltac:(reflexivity)) as RD.
    zstep. clear RD. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      match goal with TB0 : u64arr asegs mm (T + 2912) _ |- _ =>
        pose proof (u64arr_store_ok asegs mm (T + 2912) _ c (Z_to_bv 64 (T + 2912 + 8 * c)) TB0 ltac:(lia) ltac:(unfold wa; f_equal; lia)) as SO;
        zstep;
        pose proof (u64arr_write asegs mm (T + 2912) _ c (Z_to_bv 64 (bv_unsigned w + 1)) TB0 ltac:(lia)) as TB';
        clear TB0 end end.
    store_done.
    zstep. zstep. ifT.
    finish.
    unfold p3_stats. split; [do 3 eexists; eassumption| split; [eexists; eassumption|]].
    eexists. split; [eassumption| rewrite upd_length; exact Hmbs].
  - ifF. do 5 zstep. ifF. zstep.
    finish.
    unfold p3_stats. split; [do 3 eexists; eassumption| split; [eexists; eassumption|]].
    eexists. split; [eassumption| exact Hmbs].
  }
  {
  zhide.
  zstep.
  call (gcts_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ TCX T lo).
  all: try lia; try eassumption.
  do 12 zstep.
  zstep.
  destruct (Z.ltb_spec (needed2 n) 65537) as [C|C].
  - ifT.
    eapply evt_cut; [apply classid_31fx_spec; [lia| lia| assumption]|].
    intros ms' (a2' & a3' & a4' & a5' & a6' & ->).
    pose proof (ClassID_props (needed2 n) ltac:(lia)) as [Hc _].
    remember (ClassID (needed2 n)) as c eqn:Ec.
    destruct (nth_error mbs (Z.to_nat c)) as [w|] eqn:Hw; [| apply nth_error_None in Hw; lia].
    zstep. rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 3)%Z with 8%Z.
    zstep. replace (T + 2800 + 112 + c * 8)%Z with (T + 2912 + 8 * c)%Z by lia.
    pose proof (u64arr_read asegs _ (T + 2912) mbs c w (Z_to_bv 64 (T + 2912 + 8 * c)) MBS ltac:(exact Hw) ltac:(lia)
                  ltac:(reflexivity)) as RD.
    zstep. clear RD. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      match goal with TB0 : u64arr asegs mm (T + 2912) _ |- _ =>
        pose proof (u64arr_store_ok asegs mm (T + 2912) _ c (Z_to_bv 64 (T + 2912 + 8 * c)) TB0 ltac:(lia) ltac:(unfold wa; f_equal; lia)) as SO;
        zstep;
        pose proof (u64arr_write asegs mm (T + 2912) _ c (Z_to_bv 64 (bv_unsigned w + 1)) TB0 ltac:(lia)) as TB';
        clear TB0 end end.
    store_done.
    zstep. zstep. ifF.
    finish.
    unfold p3_stats. split; [do 3 eexists; eassumption| split; [eexists; eassumption|]].
    eexists. split; [eassumption| rewrite upd_length; exact Hmbs].
  - ifF. do 5 zstep. ifT.
    finish.
    unfold p3_stats. split; [do 3 eexists; eassumption| split; [eexists; eassumption|]].
    eexists. split; [eassumption| exact Hmbs].
  }
Qed.

Lemma allocate_p3a_tail : forall sp gp ra0 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 s0v s2v s4v s5v s6v s7v s8v s9v s11v
    fr0 fr1 fr2 fr3 fr4 fr5 fr6 fr7 fr8 fr9 fr10 fr11 fr12
    (F : bvmap 5 word) fc (m : mem) (n TCX T lo : Z),
  (1 <= n <= 2^31)%Z ->
  alloc_frame m (bv_unsigned sp) fr0 fr1 fr2 fr3 fr4 fr5 fr6 fr7 fr8 fr9 fr10 fr11 fr12 ->
  thread_cells TCX T m -> (0 < TCX)%Z -> (TCX + 0xa0 <= lo)%Z -> (0 < T)%Z -> (T + 4096 <= lo)%Z ->
  p3_stats m T ->
  stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 32)%Z -> (0x619000 <= lo)%Z -> (bv_unsigned sp <= 2^63)%Z ->
  mem_inv asegs m ->
  evt asegs (p3a_tail_post sp gp (Z_to_bv 64 tpA) F fc s0v (Z_to_bv 64 n) s2v (Z_to_bv 64 (needed2 n)) s4v s5v s6v s7v s8v s9v
               (Z_to_bv 64 T) s11v T lo m)
    (MS (mkR ra0 sp gp (Z_to_bv 64 tpA) t0 t1 t2 s0v (Z_to_bv 64 n) a0 a1 a2 a3 a4 a5 a6 a7 s2v (Z_to_bv 64 (needed2 n))
             s4v s5v s6v s7v s8v s9v (Z_to_bv 64 T) s11v t3 t4 t5 t6)
        F (Z_to_bv 64 0x35f58) fc None m (seg_rom asegs)).
Proof.
  intros. eapply evt_mono; [eapply (allocate_p3a_tail_cf 1) with (TCX := TCX); try eassumption; lia|].
  intros ms' P. exact P.
Qed.

Definition allocate_p3a_post_cf (cf : Z) (sp gp tp : word) (F : bvmap 5 word) (fc : bv 32) (s0v s9v : word) (n AB B T lo : Z) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists (ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' s6' : word) (m' : mem),
    ms' = MS (mkR ra' sp gp tp t0' t1' t2' s0v (Z_to_bv 64 n) a0' a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 AB) (Z_to_bv 64 (needed2 n))
                  (Z_to_bv 64 (AB + rz_size n)) (Z_to_bv 64 (AB + rz_size n + -16)) s6' (Z_to_bv 64 B) (Z_to_bv 64 0) s9v
                  (Z_to_bv 64 T) (Z_to_bv 64 1) t3' t4' t5' t6') F (Z_to_bv 64 (p3_pc cf)) fc None m' (seg_rom asegs)
    /\ munch [(shad (AB + rz_size n + size_rd n), shad (AB + rz_size n + size_rd n) + (if n mod 8 =? 0 then 0 else 1)); (T + 2800, T + 2824);
             (T + 2904, T + 2912 + 256); (bv_unsigned sp - 32, bv_unsigned sp)]%Z m m'
    /\ wmono asegs m m' /\ mem_inv asegs m' /\ p3_stats m' T
    /\ (n mod 8 <> 0 -> rw_cells asegs m' (shad (AB + rz_size n + size_rd n)) [C1 (Z_to_bv 8 (n mod 8))])%Z
    /\ stk asegs m' lo (bv_unsigned sp).

Definition allocate_p3a_post (sp gp tp : word) (F : bvmap 5 word) (fc : bv 32) (s0v s9v : word) (n AB B T lo : Z) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists (ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' s6' : word) (m' : mem),
    ms' = MS (mkR ra' sp gp tp t0' t1' t2' s0v (Z_to_bv 64 n) a0' a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 AB) (Z_to_bv 64 (needed2 n))
                  (Z_to_bv 64 (AB + rz_size n)) (Z_to_bv 64 (AB + rz_size n + -16)) s6' (Z_to_bv 64 B) (Z_to_bv 64 0) s9v
                  (Z_to_bv 64 T) (Z_to_bv 64 1) t3' t4' t5' t6') F (Z_to_bv 64 0x360b8) fc None m' (seg_rom asegs)
    /\ munch [(shad (AB + rz_size n + size_rd n), shad (AB + rz_size n + size_rd n) + (if n mod 8 =? 0 then 0 else 1)); (T + 2800, T + 2824);
             (T + 2904, T + 2912 + 256); (bv_unsigned sp - 32, bv_unsigned sp)]%Z m m'
    /\ wmono asegs m m' /\ mem_inv asegs m' /\ p3_stats m' T
    /\ (n mod 8 <> 0 -> rw_cells asegs m' (shad (AB + rz_size n + size_rd n)) [C1 (Z_to_bv 8 (n mod 8))])%Z
    /\ stk asegs m' lo (bv_unsigned sp).

Lemma allocate_p3a_spec_cf : forall (cf : Z) sp gp ra0 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 s0v s9v
    fr0 fr1 fr2 fr3 fr4 fr5 fr6 fr7 fr8 fr9 fr10 fr11 fr12
    (F : bvmap 5 word) fc (m : mem) (n AB B TCX T lo : Z) (pb : byte),
  (0 <= cf <= 1)%Z -> (1 <= n <= 2^31)%Z -> (kHighShadowEnd < AB)%Z -> (AB + needed2 n <= kHighMemEnd + 1)%Z ->
  alloc_frame_cf (Z_to_bv 64 cf) m (bv_unsigned sp) fr0 fr1 fr2 fr3 fr4 fr5 fr6 fr7 fr8 fr9 fr10 fr11 fr12 ->
  m2s_cells m -> rw_cells asegs m g_GOT_asan_flags [C8 (Z_to_bv 64 g_asan_flags)] ->
  rw_cells asegs m (g_asan_flags + 85) [C1 (Z_to_bv 8 1)] -> rw_cells asegs m g_can_poison_memory [C1 (Z_to_bv 8 1)] ->
  (n mod 8 <> 0 -> rw_cells asegs m (shad (AB + rz_size n + size_rd n)) [C1 pb])%Z ->
  thread_cells TCX T m -> (0 < TCX)%Z -> (TCX + 0xa0 <= 0x7fff7000 \/ 0x10007fff8000 <= TCX)%Z ->
  (TCX + 0xa0 <= 0x10000 \/ 0x619000 <= TCX)%Z -> (TCX + 0xa0 <= lo)%Z ->
  (0 < T)%Z -> (T + 4096 <= 0x7fff7000 \/ 0x10007fff8000 <= T)%Z -> (T + 4096 <= 0x10000 \/ 0x619000 <= T)%Z -> (T + 4096 <= lo)%Z ->
  p3_stats m T ->
  stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 32)%Z -> (0x10007fff8000 <= lo)%Z -> (bv_unsigned sp <= 2^63)%Z ->
  mem_inv asegs m ->
  evt asegs (allocate_p3a_post_cf cf sp gp (Z_to_bv 64 tpA) F fc s0v s9v n AB B T lo m)
    (MS (mkR ra0 sp gp (Z_to_bv 64 tpA) t0 t1 t2 s0v (Z_to_bv 64 n) a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 AB) (Z_to_bv 64 (needed2 n))
             (Z_to_bv 64 (AB + rz_size n)) (Z_to_bv 64 (AB + rz_size n + -16)) (Z_to_bv 64 (size_rd n)) (Z_to_bv 64 B) (Z_to_bv 64 0) s9v
             (Z_to_bv 64 T) (Z_to_bv 64 1) t3 t4 t5 t6)
        F (Z_to_bv 64 0x35ec4) fc None m (seg_rom asegs)).
Proof.
  intros until pb. intros Hcf Hn HAB HABl FR M2S GAF PP CP PB TC HTCX HTCXs HTCXi HTCXl HT HTs HTi HTl SC ST HLO HIMG HSP MI.
  pose proof (needed2_range n Hn) as NR. pose proof (needed2_ge n ltac:(lia)) as NG. pose proof (rz_size_range n) as RZR.
  pose proof FR as FR'. unfold alloc_frame_cf in FR'. destruct M2S as (M2a & M2b & M2c). apply box in TC. apply box in SC. apply box in FR'.
  unfold kHighShadowEnd, kHighMemEnd, g_GOT_asan_flags, g_asan_flags, g_can_poison_memory in *.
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
    eapply evt_mono; [eapply (allocate_p3a_tail_cf cf) with (TCX := TCX); try exact (unbox _ TC); try exact (unbox _ SC); eassumption || lia|].
    intros ms' P. destruct P as (ra' & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' &
                                 E & MU' & WM' & MI' & SC' & ST').
    unfold allocate_p3a_post_cf. do 17 eexists. exists m'. split; [exact E|].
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
    fold_reg 12%Z. ifF.
    do 8 zstep. ifT_p (AB + rz_size n + size_rd n)%Z.
    do 6 zstep. ifF_p (AB + rz_size n + size_rd n)%Z. zstep. ifF_p (AB + rz_size n + size_rd n)%Z.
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
    eapply evt_mono; [eapply (allocate_p3a_tail_cf cf) with (TCX := TCX); try exact TCm; try exact SCm; try (unfold alloc_frame_cf; exact FRm);
                      eassumption || lia|].
    intros ms' P. destruct P as (ra' & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' &
                                 E & MU' & WM' & MI' & SC' & ST').
    subst SPB.
    unfold allocate_p3a_post_cf. do 17 eexists. exists m'. split; [exact E|].
    rewrite (proj2 (Z.eqb_neq (n mod 8) 0) Nm8).
    split; [eapply munch_trans; [exact MU| eapply munch_weaken; [| exact MU']; unfold sub_fp; cbn [outside]; intros; lia]|].
    split; [eapply wmono_trans; eassumption| split; [exact MI'| split; [exact SC'| split; [| exact ST']]]].
    intros _. lazymatch goal with H : rw_cells asegs ?m1 (shad _) [C1 (Z_to_bv 8 (n mod 8))] |- _ =>
      apply (rw_cells_transport asegs _ m1 m' _ _ H MU' WM'); cbn [disjoint_from cells_size csize Nat.add]; lia end.
Qed.

Lemma allocate_p3a_spec : forall sp gp ra0 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 s0v s9v
    fr0 fr1 fr2 fr3 fr4 fr5 fr6 fr7 fr8 fr9 fr10 fr11 fr12
    (F : bvmap 5 word) fc (m : mem) (n AB B TCX T lo : Z) (pb : byte),
  (1 <= n <= 2^31)%Z -> (kHighShadowEnd < AB)%Z -> (AB + needed2 n <= kHighMemEnd + 1)%Z ->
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
  intros. eapply evt_mono; [eapply (allocate_p3a_spec_cf 1); try eassumption; lia|].
  intros ms' P. exact P.
Qed.

Definition allocate_post (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (sp gp tp : word) (F : bvmap 5 word) (fc : bv 32)
    (n AB b1 : Z) (ctx : word) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
    ms' = MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + 128)) gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (AB + rz_size n)) a1' a2' a3' a4' a5'
                  a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(AB, AB + 16); (AB + rz_size n + -16, AB + rz_size n + Z.min n 4096); (bv_unsigned sp - 32, bv_unsigned sp + 128)]%Z m m'
    /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ rw_cells asegs m' (AB + rz_size n + -16) [C1 (Z_to_bv 8 2); C1 (Z_to_bv 8 (Z.land b1 243)); C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 n); C8 ctx]
    /\ rw_cells asegs m' (AB + rz_size n) [CB (Z.to_nat (Z.min n 4096)) (repeat (Z_to_bv 8 190) (Z.to_nat (Z.min n 4096)))]
    /\ (16 < rz_size n -> rw_cells asegs m' AB [C8 (Z_to_bv 64 K_kAllocBegMagic); C8 (Z_to_bv 64 (AB + rz_size n + -16))])%Z
    /\ stk asegs m' lo (bv_unsigned sp + 128).

Definition allocate_post_nf (uj : list byte) (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (sp gp tp : word) (F : bvmap 5 word) (fc : bv 32)
    (n AB b1 : Z) (ctx : word) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
    ms' = MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + 128)) gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (AB + rz_size n)) a1' a2' a3' a4' a5'
                  a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(AB, AB + 16); (AB + rz_size n + -16, AB + rz_size n + Z.min n 4096); (bv_unsigned sp - 32, bv_unsigned sp + 128)]%Z m m'
    /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ rw_cells asegs m' (AB + rz_size n + -16) [C1 (Z_to_bv 8 2); C1 (Z_to_bv 8 (Z.land b1 243)); C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 n); C8 ctx]
    /\ rw_cells asegs m' (AB + rz_size n) [CB (Z.to_nat (Z.min n 4096)) uj]
    /\ (16 < rz_size n -> rw_cells asegs m' AB [C8 (Z_to_bv 64 K_kAllocBegMagic); C8 (Z_to_bv 64 (AB + rz_size n + -16))])%Z
    /\ stk asegs m' lo (bv_unsigned sp + 128).

Ltac p3b_hooks sp FR FRj ST :=
  do 3 zstep;
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    match goal with H : stk asegs mm _ _ |- _ => carve_frame 32%nat H end end;
  let MUz := fresh "MUz" in let WMz := fresh "WMz" in
  zidle_begin sp 32%Z MUz WMz; zstep; do 4 (zstep; fix_lit_store); zidle_end MUz WMz; do 3 zstep; do 2 zstep; do 3 zstep; ifT;
  do 5 zstep;
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    match goal with H : stk asegs mm _ _ |- _ =>
      match goal with FR0 : rw_cells asegs mm (bv_unsigned sp + -32)%Z _ |- _ => release_frame FR0 H (bv_unsigned sp) end end end;
  zstep;
  do 15 zstep;
  release_frame FRj ST (bv_unsigned sp + 8)%Z;
  release_frame FR ST (bv_unsigned sp + 128)%Z;
  zstep;
  finish.

Lemma allocate_p3b_fill : forall sp gp ra0 t0 t1 t2 a1 a2v a3 a4 a5 a6 a7 t3 t4 t5 t6 s0v s6v s9v s3v
    fr0 fr1 fr2 fr3 fr4 fr5 fr6 fr7 fr8 fr9 fr10 fr11 fr12
    (F : bvmap 5 word) fc (m : mem) (n AB B T lo b1 : Z) (h0 uj lj j0 : list byte) (ctx : word),
  a2v = Z_to_bv 64 (Z.min n 4096) ->
  (1 <= n <= 2^31)%Z -> (kHighShadowEnd < AB)%Z -> (AB + needed2 n <= kHighMemEnd + 1)%Z -> (0 <= b1 < 256)%Z ->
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
  change (Z.min n 4096) with (zmin n 4096) in *.
  assert (Hzmn : (1 <= zmin n 4096 <= 4096 /\ zmin n 4096 <= n)%Z) by (unfold zmin; lia).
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
  all: try lia; try eassumption.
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
    let bs := eval vm_compute in (option.default [] (image_bytes asegs 0x103a0 8)) in
    assert (RCM : ro_cells asegs mm 0x103a0 [CB (length bs) bs])
      by (apply ro_cells_image; [eassumption| vm_compute; reflexivity| lia| cbn; lia]).
    cbn [length] in RCM.
    zstep. zstep. fold_reg 10%Z. clear RCM.
    zstep. zstep. zstep; fix_lit_store.
    p3b_hooks sp FR FRj ST.
    all: try (intros _; eassumption).
Qed.

Lemma allocate_p3b_spec : forall sp gp ra0 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 s0v s6v s9v s3v
    fr0 fr1 fr2 fr3 fr4 fr5 fr6 fr7 fr8 fr9 fr10 fr11 fr12
    (F : bvmap 5 word) fc (m : mem) (n AB B T lo b1 : Z) (h0 uj lj j0 : list byte) (ctx : word),
  (1 <= n <= 2^31)%Z -> (kHighShadowEnd < AB)%Z -> (AB + needed2 n <= kHighMemEnd + 1)%Z -> (0 <= b1 < 256)%Z ->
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
  ltac2:(KReplay.run1 (kr_t_R_allocate3 ()) [] "p%1p%2p%3p%4p%5p%6p%7p'2p'3g0000S10g000SS11g0011S12Q12Q12Q12Q12Q12g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:g002;Q11g002gS1;Q12Q13O1O1S1<O1S1=Q1:O2Q10Q11Q17O1S1>O1S1?Q1:g003LS1@Q10Q11Q15O1S1AO1S1BO1pB1000S1Cg003nS1DQ1DQ1DQ1DQ1DQ1Dg004LS1EQ1BO1S1FQ1FQ1FQ1FQ1:g004lS1Gg005GS1Hg005cS1IQ13O1f:O2Q1Hf:g006AS1JQ1IQ12Q13O1O1S1KQ1IQ1;Q1;Q1;Q1;Q13O1O1S1LO1O1S1MO1S1NO2S1OO2O2g006^S1Pg007:f:O2Q1Hg008VS1Qf;g0093S1Rf<O1O2Q1Qg00:NQ1IQ13O1O2O2Q1GQ1Hg00;gS1Sf8O2Q1Pf8Q1IQ12Q12Q18O1S1TO1S1UO1O2O2g00<Ef?g00=dS1VQ19fdO2fNfMfLfKfJfIfHfGfFfEfDfCfBO?g00>NS1Wg00?eS1Xf@Q1VQ19feO2g00A;S1Yg00A[S1Zg00C1S1[g00DGS1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\g00DfS1]O1O1O1O1S1^O1O1O1O1S1_f6O2g00EES1`Q1ZO1O3O4Q1WQ1XfAQ1QQ1Qf?g00EeS1af@O1O2g00G@Q16O1S1bO2Q1YQ1ZQ1[Q1\Q1]O1f:O2Q1YQ1Zg00G^g00I4S1cQ1Af;O2O1Q1YQ1Zg00IZQ1cQ19Q1SO2S1dO1Q1YQ1Zg00K0S1eQ1cQ19f@O2O1Q1YQ1Zg00LFS1ff6O1Q1`Q1ZO1O3O3O3O3O3O4Q1WQ1XfBQ1Qf@Q1afAO1O2Q1YQ1ZQ1[g00M\g00N<S1gfAQ1IQ12Q12Q12Q12Q1UO1O1O1S1hO1S1iO1S1jO2O1f:O2Q1`Q1ZO1O3O4Q1PQ1IQ16O1S1kQ1afBO1O2Q1WQ1XfDfBQ1YQ1ZQ1[Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1\Q1_O1O1O1O1O1O1O1O1f;O2Q1`Q1ZO1O3O4pB1000Q1WQ1XfDg00NYQ1YQ1ZQ1fQ1cQ19g00P8S1lO2O1Q1`Q1ZO1O3O4Q1WQ1XfEQ1QQ1lQ1IQ12Q12Q1;Q1<O1S1mO1S1nO1S1oO1S1pO2Q1YQ1ZQ1eQ1cQ19Q1jO2S1qO1S1rQ1`Q1ZO1O3S1sO4Q1WQ1XfFQ1QQ1lQ1IQ12Q12Q1;Q12Q1;Q13O1O1S1tO1S1uO1O1O1O2Q1YQ1ZQ1eQ1cQ19Q1IQ12Q1;Q1;Q1;Q1mO1S1vO1O1O1S1wO1O2O1Q1`Q1ZO1O3O4g00QSfGO1Q1WQ1XfHQ1IQ12Q12Q12Q1;Q12Q12Q1;Q12Q1;Q1;Q1;Q1;Q1;Q1;Q12Q1vO1O1O1S1xO1O1O1O1O1O1O1O1O1O1O1O1O1Q1YQ1ZQ1fQ1cQ19Q1kO2O1Q1`Q1ZO1O3O4Q1WQ1XfIQ1Qg00S6S1yQ1kO2Q1YQ1ZQ1eQ1dO1Q1`Q1ZO1O3O4Q1WQ1XfJg00TJQ1YQ1ZQ1fQ1dO1Q1`Q1ZO1O3O4g00UbQ1XfKfFQ1VQ19fpO2O4Q1HfGg00W5S1zQ1VQ19fqO2Q1IQ17O1S1{O2O2Q1HQ1IQ12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q1;Q12Q12Q1;Q1;Q12Q12Q12Q1tO1S1|O1S1}O1S1~O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1fHO2Q1HQ1QQ1VQ19fsO2Q1IQ1TO1S20O2Q1JQ1KQ1IQ1;Q1MO1O1S21O2S22O2Q1HQ1QfMQ1RfNO1O2fJO2g00WRQ1XfPO2g00XgfPfEO2Q1GQ1GQ1HQ1IQ1}O1S23Q1RfPO1O2Q1HQ1RfPO1Q1QQ1QfPQ1IQ1LO1S24O2Q1jO2O2O2g00ZHS25Q1Dg00ZbS26Q1RfPO1Q1IQ15O1S27O2Q1SO3O2g00[BfQg00\`S28Q1KQ21O2Q1PQ1SQ1KO2S29Q1HQ1SQ21O2Q1PQ1SQ22O2pB1000S2:pB1000Q1HQ1SQ1KO2S2;g00]HS2<g00]dS2=Q1KQ21f1O3pB0000i202HapB0120Q2;Q2<Q1HQ1SQ22O2pB1000pB1120g00^HQ1RfSO1Q27O2Q1HQ1SQ1RfSO1O2Q1HQ1SQ27O2Q1HQ1SQ26Q1RfUO1Q27O2S2>O2pB1000pB1000Q28Q1KQ1NO2S2?Q29Q1HQ1SQ1NO2Q1PQ1SQ1OO2pB1000S2@pB1000S2AQ2;Q2<Q2=Q1KQ1Nf1O3pB0000pB0120S2BQ2;Q2<Q1HQ1SQ1OO2pB1000pB1120S2Cf1g00_9S2Dg00_SS2Eg00`9S2FQ1SQ1KO2O2Q29eS2GO1S2HQ2@f5Q2GO1Q2:p-0Q1DQ1`g00`ZS2IO1Q1EQ2IO1g00aFQ1Df1O2S2Jg00adS2KQ1DO1g00bBS2Lg00bfS2MQ1DO1g00cQS2Ng00d0S2OQ2Og00dPS2Pg00e0S2QQ2MQ1DO1Q2NQ2OQ2OQ2Pg00eTS2RQ2MQ1DO1Q2NQ2OQ2OQ2Pg00f8S2SQ1Dg00fcS2TQ1DQ1IQ13O1O2g00gFS2Ug00gmQ1DQ13O2S2VO4g00hPS2WO7S2Xg00i0Q2MQ1DO1Q2NQ2OQ2OQ2Pf3O6O7g00iTS2YQ2OO1Q2XO8g00j6Q2MQ1DO1Q2PO2S2Zg00jXf0f2Q2Dg00kJS2[g00kjS2\O2Q25Q2[g00lJf0f2O2Q2\O3dg00m6Q1DQ1Sf1O3O4S2]i214__ffpB2121i228__varmappB2122i235__witpB2123i244__x1pB0124i254__p1pB0125p-0Q1DQ1GQ1HQ1IQ13O1f0O2S2^f1O2Q1HQ1IQ13O1f1O2pB1000pB1124pB1125f0Q1HfYQ1OO2fYfNO3i267__arithpB2126i277__sat17pB2127i287__sat14pB2128i297__sat13pB2129pB2128i2:7__sat15pB212:i2;7__sat16pB212;pB2127O2Q1HQ1QfQQ1afQO1O2Q1RfQO1O2g00mUfRO1Q1GQ1HQ1kQ1afRO1O2Q1HQ1afRO1Q1IQ1hO1O2O2g00o6Q1Yg010PS2_Q1DQ1DO2S2`g0110S2aQ1DQ1DfRQ1QfRQ1kO2O4Q1YQ2`Q2aQ1DQ1DQ1QQ1QfRQ1afSO1O2S2bQ1bO2S2cQ1QQ2bQ1gfSQ1jO2O2O4Q1YQ2`Q2aQ1DQ1DQ1zQ1VQ19fyO2S2dQ1{O2Q1QQ2dQ20O2O4Q1`Q2`O1O3O3O3S2efTO2g011PQ2efTfTO3g012eQ1XfUO2g014?Q1XfUfUO3g015TQ1GQ1HQ23Q1RfUO1O2Q1HQ1RfUO1Q1QQ1QfUQ24O2Q1jO2O2O2Q25Q1DQ2>Q1SO3S2ff4O3Q2fg015oQ27Q1RfVO1Q1SQ2DQ2EQ2FQ1SQ27O2O2Q1PQ1SQ27O2ef0O5g017IS2gQ1DQ1DQ25Q1DQ1RfWO1Q1Qg017cQ27f0O2Q1SO2S2hO3i2<1qpB012<O2Q2gQ1DQ1DQ25Q1DQ1RfXO1Q2hO3pB012<g018@S2iQ1Xg019RS2jfhfgfffefdfcfbfaf`f_f^f]f\f~f}Q1cQ19Q1IQ12Q12Q12Q1;Q1;Q12Q1;Q1;Q12Q1;Q12Q12Q1;Q1;Q1;Q1wO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O2S2kf[fZfXfWfSfNfTfYOHg01;3S2lg01<FS2mf|f~f}Q2kf{fzfyflQ1cQ19fXO2fxfwfvfuftfsfrfqQ1cQ19fWO2fiQ1cQ19Q1QfWQ1afXO1O2S2nO2Q1cQ19Q1QQ2nQ1bO2O2fkQ1cQ19fVO2Q1dfjQ1cQ19fUO2Q1cQ19Q1IQ13O1O2S2ofpfofnfmOOf[Q1cQ19Q1IQ12Q12Q12Q1;Q1;Q1;Q12Q1;Q12Q12Q12Q12Q12Q1;Q1uO1O1O1O1O1O1O1S2pO1O1O1O1S2qO1O1O1O1S2rO2S2sfZQ2YQ1:O1S2tfYg01=YS2uQ1XO1O7O3f0Q1DQ25Q1DQ1RfZO1Q2hO3g01?6S2vQ1:g01?TQ2sg01A1g01AQS2wQ11Q12Q12Q1<O1S2xO1S2yO1S2zg01B9S2{Q2zQ1IQ1;Q12Q1;Q16O1O1O1S2|O1S2}g01B\S2~Q2zQ2}O2O3S30O2Q1IQ1|O1S31O2S32O2Q1:Q25Q1:f0Q1cQ19Q1IQ12Q12Q12Q1;Q1;Q1;Q12Q1;Q12Q12Q12Q12Q1xO1O1S33O1O1O1O1O1O1O1O1O1O1O1S34O2S35O3i2=1bpB012=S36Q2vQ1:Q1cQ19Q1QQ32Q2rO2O2Q36Q2DQ1:Q35O2Q25Q1:Q35Q35O3eQ1cQ19Q1QQ32Q1VQ19Q2sO2O2O2g01COQ2rQ32O2O6g01E4S37Q19Q2sg01EYS38Q1>Q19g01FDQ1>Q2zQ11Q1|O1S39Q30Q1cQ39Q1SO2O5O3O3S3:g01FlQ2sQ30O2O6Q25Q1:Q3:Q35Q1:eO3g01HIS3;Q1XQ2jflfkfjfifhfgfffefdfcfbfaf`p+01Cp+01BQ2kf_f^f\f[fWfRfXf]OHS3<Q2mp+01Ap+01Cp+01BQ2kp+01@f~f}fpQ1cQ19f\O2S3=f|f{fzfyfxfwfvfuQ1cQ19f[O2S3>fmQ1cQ19Q1Qf[Q1af\O1O2S3?O2S3@Q1cQ19Q1QQ3?Q1bO2O2S3AfoQ1cQ19fZO2S3BQ1dfnQ1cQ19fYO2S3CQ2oftfsfrfqOOf_Q2sf^Q2tf]Q2uQ1XO1Q2{Q1>Q1IQ1;Q1;Q1;Q12Q1;Q12Q12Q12Q1;Q12Q1;Q12Q2|O1O1O1O1O1S3DO1O1O1O1O1O1O1O1S3EQ2~Q1>Q3EO2O3S3Fg01IgQ2{Q1=Q1IQ2xO1S3GQ2~Q1=Q1IQ3DO1O2O3Q30O2S3HQ1IQ14O1S3IQ2lg01JSS3JQ1:Q3JQ1:Q3JQ1:Q3JQ1:Q3JQ1:Q3JQ1:g01K@Q1:O1S3Kg01KmS3LQ1:fqO2S3MQ3KO4S3NQ3LQ1:fwO2S3OQ3KO4Q3LQ1:f}O2S3PQ3JQ1:Q3KQ3LQ1:Q3BO2Q3KO4S3QO4Q3LQ1:p+01BO2S3RQ3JQ1:Q3JQ1:Q3KQ3LQ1:fmO2Q3KO4Q3LQ1:f{O2S3SQ3JQ1:Q3KQ3LQ1:Q2oO2Q3KO4S3TO4O4Q3LQ1:p+01AO2S3UQ3JQ1:Q3JQ1:Q3JQ1:Q3KQ3LQ1:fuO2Q3KO4S3VQ3LQ1:Q3=O2S3WQ3JQ1:Q3KQ3LQ1:fnO2Q3KO4S3XO4Q3LQ1:p+01@O2S3YQ3JQ1:Q3JQ1:Q3KQ3LQ1:Q3AO2Q3KO4Q3LQ1:fyO2S3ZQ3JQ1:Q3KQ3LQ1:fsO2S3[Q3KO4S3\O4O4O4S3]Q2tQ3JQ1:Q3JQ1:Q3JQ1:Q3JQ1:Q3KQ3LQ1:fvO2Q3KO4S3^Q3LQ1:fpO2S3_Q3JQ1:Q3KQ3LQ1:Q1dO2Q3KO4S3`O4Q3LQ1:Q2kO2S3aQ3JQ1:Q3JQ1:Q3KQ3LQ1:Q3@O2Q3KO4Q3LQ1:fzO2S3bQ3JQ1:Q3KQ3LQ1:ftO2S3cQ3KO4S3dO4O4S3eQ3LQ1:p+01CO2S3fQ3JQ1:Q3JQ1:Q3JQ1:Q3KQ3LQ1:Q3>O2Q3KO4S3gQ3LQ1:Q35O2S3hQ3JQ1:Q3KQ3LQ1:Q3CO2Q3KO4S3iO4Q3LQ1:f~O2S3jQ3JQ1:Q3JQ1:Q3KQ3LQ1:foO2Q3KO4S3kQ3LQ1:fxO2S3lQ3JQ1:Q3KQ3LQ1:frO2S3mQ3KO4S3nO4S3oO4O4O4S3pf_Q1cQ19Q1IQ12Q12Q1;Q2qO1O1O1O1O2S3qf^Q2tf]Q2uQ1XO1O7Q2DQ1@Q1?O1S3rQ3LQ1?Q3FO2S3sO2Q25Q3rg01LOS3tQ1XQ2sO2Q3sO3dQ2DQ2[g01MQS3uO2S3vQ25Q2[g01N1S3wQ3FO1Q3uO3dQ2DQ1@Q2_g01O1S3xQ1DO2S3yO1S3zQ3LQ3yQ2aQ3xQ1DQ3HQ3IO4O2S3{O2Q25Q3zg01O]S3|Q3FO1Q3{O3dg01PNS3}Q1:Q1:g01QiS3~g01S1S40Q2lQ3JQ1:Q3JQ1:Q3JQ1:Q3JQ1:Q3JQ1:Q3nQ3lQ3KO4Q3jQ3gO4S41Q3fQ3JQ1:Q3XQ3LQ1:f|O2S42Q3TO4O4Q3RQ3JQ1:Q3JQ1:Q3^Q3LQ1:Q1cQ19f]O2O2S43Q3kO4Q3UQ3JQ1:Q3JQ1:Q3KQ3LQ1:Q1cQ19Q1QQ1Qf\Q1af]O1O2S44Q1bO2O2O2Q3KO4Q3bQ3dO4O4S45O4S46Q2tQ3JQ1:Q3JQ1:Q3JQ1:Q3JQ1:Q3KQ3OQ3KO4S47Q3MQ3`O4Q3aQ3JQ1:Q3JQ1:Q3KQ3LQ1:Q1cQ19Q44O2O2Q3KO4Q3SQ3VO4O4S48Q3LQ1:p+01DO2S49Q3JQ1:Q3JQ1:Q3JQ1:Q3KQ3WQ3KO4S4:Q3LQ1:f0O2S4;Q3QO4Q3YQ3JQ1:Q3JQ1:Q3KQ3_Q3KO4S4<Q3ZQ3\O4S4=O4O4O4f`Q3qf_Q2tf^Q2uQ1XO1O7O2i2>1tpB012>Q3:Q35f0O5Q3;Q1XQ3<Q3pf_Q3qf^Q2tf]Q2uQ1XO1Q2{Q1>Q1IQ1;Q1;Q12Q12Q12Q12Q12Q12Q1;Q12Q1;Q12Q1;Q1;Q12Q12Q1;Q12Q1;Q12Q12Q12Q12Q12Q1;Q1;Q15O1O1O1O1O1O1S4>O1O1O1O1O1S4?O1O1O1O1O1O1O1O1S4@O1O1O1O1O1O1O1O1S4AQ2~Q1>Q4AO2O3S4Bg01T8S4Cg01TdQ2\Q2{Q1=Q3GQ2~Q1=Q1IQ4@O1O2O3S4DQ2{Q1=Q3GQ2~Q1=Q1IQ4?O1O2O3Q2{Q39Q1IQ4>O1S4EQ2~Q39Q4EO2O3S4FO5S4GQ3IQ2lQ3JQ1:Q3]Q2tQ3JQ1:Q3eQ3fQ3JQ1:Q3JQ1:Q3gQ3LQ1:Q1cQ19Q1IQ12Q12Q12Q1;Q1;Q1;Q1;Q1;Q12Q1;Q12Q1;Q1;Q12Q1~O1O1O1O1O1S4HO1O1O1O1O1O1O1O1O1O1S4IO2S4JO2S4KQ3iO4Q3jQ3oO4O4O4f_Q1cQ19Q1IQ12Q12Q12Q12Q12Q12Q1;Q2pO1S4LO1S4MO1S4NO1S4OO1O1O1O1O2S4Pf^Q2tf]Q2uQ1XO1O7S4QQ2DQ3rQ3LQ1?Q4BO2S4RO2Q25Q3rQ3tQ1XQ3qO2Q4RO3dQ3vQ25Q2[Q3wQ4BO1Q3uO3dQ2DQ3zQ3LQ3yQ2aQ3xQ1DQ4GQ3IO4O2S4SO2Q25Q3zQ3|Q4BO1Q4SO3dg01UPS4TQ1XQ2uQ1XO1f]Q37Q19Q35Q38Q39Q19Q4FO3O3S4UQ1_Q1Fg01W2S4VQ19g01W[S4WQ19g01X9S4Xf0O1O4i2?2bspB012?Q4JQ1:Q3~Q2_g01Y9S4YQ1CO2S4ZQ2aQ4YQ1Cg01YbS4[g01ZKS4\Q1=Q1:Q4Df0Q3JQ1:Q46Q2tQ3JQ1:Q48Q49Q3JQ1:Q3JQ1:Q4:Q3hQ3QO4Q3YQ4=O4O4O4O5f`Q37Q19Q3qQ1cQ19Q3IO2S4]O3f_Q2tO5f^O4O2i2@1xpB012@Q3~Q40Q4QO2S4^g01[;Q1Xf]Q1IQ12Q12Q12Q1;Q12Q1;Q1;Q1;Q12Q1;Q33O1O1O1O1O1O1O1O1O1O1O1S4_Q1YQ1ZQ1fQ4JO1S4`Q1`Q1ZO1O3Q1]Q4JQ4UfHQ2DQ1@Q1ZO1Q3LQ1ZQ4`O2O2g01\]Q4UQ4_Q1QQ4_g01^=S4aQ1]O1O2g01^]Q1:Q4UQ1cQ19Q1QQ1VQ19Q35O2Q4EO2O2Q1cQ19Q1QQ34Q4EO2O2g01_;S4bQ35Q39Q4FO3g01`ZS4cQ34Q4EO2O6g01b=Q4_Q1]Q2DQ1DQ1SO2S4dO3O5O:g01cVS4eQ4^O1O;Q2vQ1:g01e0S4fQ4JQ2wQ39Q2{Q39Q1pQ2~Q39Q1pO2O3S4gO2S4hO2Q1:Q25Q1@Q1:O1S4iQ1@Q1FQ4ig01fLS4jQ1Xf^f0Q1^O4Q3LQ1:Q38Q1>Q19Q4VQ19Q4WQ1>Q4Xf0O1O4O3S4kO2S4lQ2tn10112@00021112?00Q3LQ1:g01gQQ1qO1S4mO2S4nO3pB012=S4oQ2vQ1:Q1cQ19Q1QQ4IQ4hO2O2Q4oQ2vQ1@Q1FO1S4pQ3LQ1Fg01hcQ1rO1O2Q4pQ25Q4iQ1@Q1FQ4if0Q4lQ2tn10112@00021112?00Q4nO3i2A1opB012AQ2vQ1:Q4mQ1:Q25Q4iQ4;Q4nO3pB012=Q2DQ4iQ4nO2Q25Q4iQ4nQ4nO3eQ38Q1>Q19Q4VQ19Q4WQ1>Q4Xg01j9Q1qO1O1O4O3g01kJQ1qO1O6Q4jQ1Xf]Q1cQ19Q1IQ12Q12Q1;Q12Q12Q1;Q12Q12Q1;Q4HO1O1O1O1O1O1O1O1O1O1S4qO2S4rQ1^O4g01lhQ1Xf]Q4qQ1sQ1]Q1rQ1^Q4rfGQ2DQ1@Q1ZO1Q3LQ1ZQ1rO2S4sO2Q25Q1@Q1ZO1g01nGQ1sQ1]O2Q4sO3eQ2Dg01o^S4tQ1^O2Q25Q4tQ1^g020=Q1rO1O3eQ2DQ1:g021RQ1QQ4qQ4aQ1]O1O2O1S4uO2Q25Q1:Q4rQ4uO3eO<O6Q1cQ19Q1QQ1VQ19Q4JO2Q4hO2O2Q4cQ4IQ4hO2O6Q37Q19Q4JQ38Q39Q19Q4gO3O3S4vQ4bQ4JQ39Q4gO3O6Q25Q4ig022bQ1Xf]Q4vQ1^Q1FQ4kpB012?S4wO5S4xQ4nO3eQ25Q4iQ4xQ4nQ4ieO3Q3;Q1XQ2jfmflfkfjfifhfgfffefdfcfbfap+01Dp+01CQ2kf`f_f]f\fXfSfYf^OHS4yQ3JQ1:Q46Q2tQ3JQ1:Q48Q49Q3JQ1:Q3JQ1:Q4:Q4KQ3QO4Q3YQ4=O4O4S4zO4f`Q4Pf_Q2tf^Q2uQ1XO1Q2{Q1>Q1IQ1;Q1;Q12Q12Q12Q12Q12Q1;Q1;Q12Q1;Q12Q12Q1;Q12Q12Q1;Q12Q1;Q12Q1oO1S4{O1O1O1O1S4|O1O1O1O1O1O1O1O1S4}O1O1O1O1O1O1O1O1S4~Q2~Q1>Q4~O2O3S50Q4Cg024AQ2\Q2{Q1=Q1IQ1mO1S51Q2~Q1=Q1IQ4}O1O2O3S52Q2{Q1=Q3GQ2~Q1=Q1IQ4|O1O2O3Q4gO5S53Q3IQ2lQ3JQ1:Q3JQ1:Q3JQ1:Q41Q3fQ3JQ1:Q3XQ4nQ3TO4O4Q3RQ45O4Q2tQ4zO4S54f`Q1cQ19Q1IQ12Q12Q1;Q4OO1O1O1O1S55O2S56f_Q2tf^Q2uQ1XO1O7S57Q2DQ3rQ3LQ1?Q50O2S58O2Q25Q3rQ3tQ1XQ4PO2Q58O3dQ3vQ25Q2[Q3wQ50O1Q3uO3dQ2DQ3zQ3LQ3yQ2aQ3xQ1DQ53Q3IO4O2S59O2Q25Q3zQ3|Q50O1Q59O3dQ4TQ1XQ2uQ1XO1f^Q4vQ1^Q4wQ4mQ1:Q3~Q4ZQ2aQ4YQ1CQ4[Q4\Q1=Q1:Q52f0Q3JQ1:Q3JQ1:Q3JQ1:Q3JQ1:Q3JQ1:Q3\Q3ZQ3KO4Q3YQ4:O4S5:Q49Q3JQ1:Q3kQ3PQ3TO4O4Q3fQ3JQ1:Q3JQ1:Q47Q3LQ1:Q1cQ19f^O2S5;O2S5<Q4<O4Q3RQ3JQ1:Q3JQ1:Q3KQ3LQ1:Q1cQ19Q1QQ1Qf]Q1af^O1O2S5=Q1bO2O2O2Q3KO4Q3SQ3VO4O4S5>O4Q2tQ3JQ1:Q3JQ1:Q3JQ1:Q3JQ1:Q3KQ3lQ3KO4S5?Q3mQ3`O4Q3aQ3JQ1:Q3JQ1:Q3KQ3LQ1:Q1cQ19Q5=O2O2Q3KO4Q42Q3^O4O4Q3LQ1:p+01EO2S5@Q3JQ1:Q3JQ1:Q3JQ1:Q3KQ43Q3KO4S5AQ4KQ3gO4Q3UQ3JQ1:Q3NQ3bQ3dO4O4O4S5BO4O5faQ37Q19Q4PQ4]O3f`Q2tO5f_O4O2pB012@Q3~Q40Q57O2S5Cf0Q4eQ5CO1O;Q3;Q1XQ4yQ54f`Q56f_Q2tf^Q2uQ1XO1Q2{Q1>Q1IQ1;Q1;Q12Q12Q12Q1;Q1;Q12Q12Q12Q1;Q12Q12Q12Q12Q1;Q1;Q12Q1;Q18O1O1O1O1S5DO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S5EQ2~Q1>Q5EO2O3S5Fg024mS5Gg025YQ2{Q1=Q51Q2~Q1=Q1IQ5DO1O2O3Q2{Q1=Q1SQ2~Q1=Q1{O2O3Q2{Q11Q1uO1S5HQ1IQ12Q2yO1O1S5IQ2~Q5HQ5IO2O3S5JO4S5KQ3IQ2lQ54f`Q2[Q1:g026KS5LQ19Q4mQ1dO3S5MQ1cQ19Q1IQ12Q12Q1;Q1;Q12Q1;Q4LO1O1O1O1O1O1O1S5NO2S5OQ1cQ19Q1IQ12Q12Q12Q1;Q4NO1S5PO1O1O1O1S5QO2S5Rn0100000020000S5Sf_Q2tf^Q2uQ1XO1O7Q2DQ3rQ3LQ1?Q5FO2S5TO2Q25Q3rQ3tQ1XQ56O2Q5TO3dQ3vQ25Q2[Q3wQ5FO1Q3uO3dQ2DQ3zQ3LQ3yQ2aQ3xQ1DQ5KQ3IO4O2S5UO2Q25Q3zQ3|Q5FO1Q5UO3dg0278S5VQ1:Q3~Q40Q2lQ3JQ1:Q3JQ1:Q3JQ1:Q5:Q49Q3JQ1:Q3kQ4nQ3TO4O4Q3fQ5>O4Q2tQ5BO4S5Wfaf0f`Q2tf_Q2uQ1XO1O7O2i2B1ypB012BQ2[Q1:Q5LQ19Q4mg028SO3Q37Q19Q56Q38Q5HQ19Q5JO3O3Q37Q19Q56Q4]O3n0100000020101Q5Sg0298S5XQ5MQ55Q5NQ5QQ3IQ5HQ5JQ2DQ1DQ5NO2Q2DQ1DQ5QO2O9O4g02:WS5YQ2[Q5MQ3uQ4dQ25Q1DQ1SQ1VQ19Q1dO2S5ZO3S5[dQ5[g02;3S5\Q1DQ1SQ1DQ25Q2[g02;OS5]Q1VQ19Q4mO2S5^f0O2Q3uO3i2C1zpB012CQ3vQ5Zf0O6i2D1HpB212DQ25Q2[Q5]Q5^Q5ZO2Q3uO3eQ25Q2[Q5MQ3uO3eO4Q25Q2[Q3uQ5MO3Q5\Q2[Q3uQ2[Q2iQ1XQ2jfofnfmflfkfjfifhfgfffefdfcp+01Fp+01EQ2kfbfaf_f^fZfUf[f`OHS5_Q2lQ3JQ1:Q3JQ1:Q3JQ1:Q3JQ1:Q3JQ1:Q3dQ3bQ3KO4Q3UQ5AO4Q5@Q3JQ1:Q4<Q4nQ3TO4O4Q49Q3JQ1:Q3JQ1:Q5?Q3LQ1:Q1cQ19f_O2S5`O2S5aQ3NO4Q3fQ3JQ1:Q3JQ1:Q3KQ3LQ1:Q1cQ19Q1QQ1Qf^Q1af_O1O2S5bQ1bO2O2O2Q3KO4Q42Q3^O4O4O4S5cQ2tQ3JQ1:Q3JQ1:Q3JQ1:Q3JQ1:Q3KQ3ZQ3KO4S5dQ3[Q3`O4S5eQ3aQ3JQ1:Q3JQ1:Q3KQ3LQ1:Q1cQ19Q5bO2O2Q3KO4S5fQ3PQ47O4O4Q3LQ1:p+01FO2S5gQ3JQ1:Q3JQ1:Q3JQ1:Q3KQ5<Q3KO4S5hQ4KQ4:O4Q3RQ3JQ1:Q3nQ3SQ3VO4O4S5iO4O4S5jfbQ2[Q1:f0Q5OQ5Rn0100000020000faQ2tf`Q2uQ1XO1O7O3pB012=Q2vQ1:Q4fQ5;Q2wQ39Q2{Q39Q1SQ2~Q39Q1SO2O3S5kO2S5lO2Q1:Q25Q1:f0Q5`O3pB012=S5mQ2vQ1:Q1cQ19Q1Qf^Q5lO2O2Q5mQ2vQ1Df^Q1DQ25Q1:Q1cQ19f0O2S5nQ5`O3pB012CQ2DQ1:Q5;O2Q25Q1:Q5;Q5;O3eQ1Qf^Q1SO2g02;lf^O1O6Q1cQ19Q1QQ1VQ19Q5;O2Q5lO2O2Q4cf^Q5lO2O6g02<MS5og02=5S5pQ5;Q38Q39Q19Q5kO3S5qO3S5rg02=aS5sQ5;Q39Q5kO3O6Q25Q1:Q5rQ5;Q1:eO3Q3;Q1XQ5_Q5jfbQ5RfaQ2tf`Q2uQ1XO1Q2{Q1>Q1IQ1;Q1;Q12Q12Q1;Q12Q12Q12Q12Q1;Q1;Q12Q12Q12Q12Q1;Q14O1S5tO1O1O1O1O1O1O1O1S5uO1O1O1O1O1O1O1O1S5vQ2~Q1>Q5vO2O3S5wg02??S5xQ5pQ2{Q1=Q31Q2~Q1=Q1IQ5uO1O2O3Q2{Q1=Q1IQ5tO1S5yQ2~Q1=Q5yO2O3Q5kO4S5zQ3IQ2lQ3JQ1:Q5cQ2tQ3JQ1:Q3JQ1:Q5eQ3aQ3JQ1:Q5fQ5aQ47O4O4Q5gQ5iO4O4S5{fbQ1cQ19Q1IQ12Q12Q1;Q5PO1O1O1O1S5|O2S5}faQ2tf`Q2uQ1XO1O7Q2DQ3rQ3LQ1?Q5wO2S5~O2Q25Q3rQ3tQ1XQ5RO2Q5~O3dQ3vQ25Q2[Q3wQ5wO1Q3uO3dQ2DQ3zQ3LQ3yQ2aQ3xQ1DQ5zQ3IO4O2S60O2Q25Q3zQ3|Q5wO1Q60O3dQ3}Q1:Q1:Q3~Q40Q2lQ3JQ1:Q3JQ1:Q3JQ1:Q3JQ1:Q3JQ1:Q3VQ3SQ3KO4Q3RQ5hO4S61Q5gQ3JQ1:Q3NQ4nQ3TO4O4Q5@Q3JQ1:Q3JQ1:Q5dQ3LQ1:Q1cQ19f`O2S62O2S63Q3nO4Q49Q3JQ1:Q3JQ1:Q3KQ3LQ1:Q1cQ19Q1QQ1Qf_Q1af`O1O2S64Q1bO2O2O2Q3KO4Q3PQ47O4O4S65O4S66Q2tQ3JQ1:Q3JQ1:Q3JQ1:Q3JQ1:Q3KQ3bQ3KO4S67Q3cQ3`O4S68Q3aQ3JQ1:Q3JQ1:Q3KQ3LQ1:Q1cQ19Q64O2O2Q3KO4S69Q4;Q5?O4O4Q3LQ1:p+01GO2S6:Q3JQ1:Q3JQ1:Q3JQ1:Q3KQ5aQ3KO4Q4KQ5AO4Q3fQ3JQ1:Q3\Q42Q3^O4O4S6;O4O4fcQ5}fbQ2tfaQ2uQ1XO1O7O2pB012>Q5oQ5pQ5`Q5qO3Q5`f0O5Q3;Q1XQ5_Q5{fbQ5}faQ2tf`Q2uQ1XO1Q2{Q1>Q1IQ1;Q1;Q12Q12Q12Q1;Q1;Q12Q12Q12Q1;Q12Q12Q1;Q1;Q1;Q12Q12Q1;Q1nO1O1O1O1S6<O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S6=Q2~Q1>Q6=O2O3S6>Q5Gg02?kQ2{Q1=Q5yQ2~Q1=Q1IQ6<O1O2O3Q2{Q1=Q51Q2~Q1=Q51O2O3S6?Q2{Q5HQ27Q2~Q5HQ27O2O3S6@O4S6AQ3IQ2lQ5{fbQ2[Q1:g02@]S6BQ19Q5`Q4mO3S6CQ1cQ19Q1IQ12Q12Q1;Q12Q1;Q4MO1O1S6DO1O1O1O1S6EO2S6FQ1cQ19Q1IQ12Q12Q12Q6DO1O1O1O1S6GO2S6Hn0100000020000S6IfaQ2tf`Q2uQ1XO1O7Q2DQ3rQ3LQ1?Q6>O2S6JO2Q25Q3rQ3tQ1XQ5}O2Q6JO3dQ3vQ25Q2[Q3wQ6>O1Q3uO3dQ2DQ3zQ3LQ3yQ2aQ3xQ1DQ6AQ3IO4O2S6KO2Q25Q3zQ3|Q6>O1Q6KO3dQ5VQ1:Q3~Q40Q2lQ3JQ1:Q66Q2tQ3JQ1:Q3JQ1:Q68Q3aQ3JQ1:Q69Q63Q5?O4O4Q6:Q6;O4S6LO4fcf0fbQ2tfaQ2uQ1XO1O7O2pB012BQ2[Q1:Q6CQ37Q19Q5}Q38Q5HQ19Q6@O3O3Q37Q19Q5}Q4]O3n0100000020101Q6IQ5XQ6CQ5|Q6EQ6GQ3IQ5HQ6@Q2DQ1DQ6EO2Q2DQ1DQ6GO2O9O4Q2vQ1:Q1qQ1:Q2iQ1XQ2jfpfofnfmflfkfjfifhfgfffefdp+01Gp+01FQ2kfcfbf`f_f[fVf\faOHQ2lQ3JQ1:Q3JQ1:Q3JQ1:Q61Q5gQ3JQ1:Q3NQ4;Q3TO4O4Q5@Q65O4Q2tQ6LO4fcQ2[Q1:Q6BQ19Q62f0O3Q6FQ6Hn0100000020000fbQ2tfaQ2uQ1XO1O7O3pB012=g02AJf_Q1jO2g02AlS6MQ1Pf_Q1jO2Q1HQ1jf_O2g02BPS6Nf_Q1jO2O3Q6Nf`Q1jO2Q2[Q6MQ1PfaQ1jO2Q1HQ1jfaO2Q2iQ1XQ2jfsfrfqfpfofnfmflfkfjfifhfgp+01Jp+01IQ2kfffefcfbf^fYf_fdOHQ2lQ3JQ1:Q3JQ1:Q3JQ1:Q3JQ1:Q3JQ1:Q5?Q3jQ3KO4Q5@Q3JQ1:Q3KQ3LQ1:Q1cQ19faO2O2Q3KO4S6OO4Q3LQ1:p+01IO2S6PQ3JQ1:Q3dQ3LQ1:Q1qO2S6QQ3TO4O4Q3LQ1:p+01HO2S6RQ3JQ1:Q3JQ1:Q3JQ1:Q3KQ42Q3KO4S6SQ3LQ1:Q1cQ19fcO2S6TO2S6UQ3VO4Q6:Q3JQ1:Q3JQ1:Q3KQ3LQ1:Q1cQ19Q1QQ1QfbQ1afcO1O2S6VQ1bO2O2O2Q3KO4Q3UQ67O4O4O4Q2tQ3JQ1:Q3JQ1:Q3JQ1:Q3JQ1:Q3KQ3PQ3KO4S6WQ3OQ3`O4Q3aQ3JQ1:Q3JQ1:Q3KQ3LQ1:Q1cQ19Q6VO2O2Q3KO4Q6UQ3JQ1:Q3KQ3SQ3KO4S6XO4O4Q3LQ1:p+01JO2S6YQ3JQ1:Q3JQ1:Q3JQ1:Q3KQ3LQ1:Q1cQ19fbO2O2Q3KO4S6ZQ4KQ3JQ1:Q3KQ63Q3KO4O4Q5gQ3JQ1:Q3^Q3YQ5dO4O4O4O4ffQ2[Q1:Q6BQ19Q6TQ1qO3S6[Q6FQ6Hn0100000020000feQ2tfdQ2uQ1XO1O7O3f1Q1PfbQ1jO2Q5YQ2[Q6[Q2\Q2DQ1DQ1jO2Q25Q1DQ1jQ1VQ19Q1qO2S6\O3S6]dS6^Q6]Q5\Q1DQ1jQ1DQ25Q2[Q6NQ1VQ19Q1cQ19feO2S6_O2f0O2S6`Q2\O3pB012CQ2vQ1DfdQ1DQ25Q2[Q6Nf0Q1jO2S6aQ2\O3pB012CQ1DQ1DQ1GQ25Q2[Q6Nf1f0O2S6bQ2\O3Q1Pf2f1O2S6cpB1000Q1Pf1f0O2Q25Q2[Q6Nf2f1O2S6dQ2\O3pB1000S6eQ6cQ25Q2[Q6Nf3f2O2S6fQ2\O3pB1000g02Bmf1f0O2f0n2001000000120000000i2E1mpB012Ei2F1npB012FQ1DQ1DQ6epB112EpB112Ff0feQ1jQ1DQ1`Q2IO1Q1EQ2IO1Q2JQ2KQ1DO1Q2LQ2MQ1DO1Q2NQ2OQ2OQ2PQ2RQ2MQ1DO1Q2NQ2OQ2OQ2PQ2SQ1DQ2Vg02CMS6gQ2TQ1DQ1jO2S6hO4Q2WO7S6iQ2YQ2OO1Q6iO8Q2ZQ2]pB2121pB2122pB2123pB0124Q1DQ1Pf0Q1jO2S6jQ1Pf1Q1jO2pB1000pB1124f0fff3O2S6kpB2126O3pB212DQ1VQ19Q1cQ19fdO2S6lO2S6mg02D4fdQ28Q1KQ1IQ18O1S6nO2Q29Q1HQ1SQ6nO2Q1PQ1SQ1JQ1KQ6nO2S6oO2pB1000S6ppB1000Q2;Q2<Q2=Q1KQ6nf1O3pB0000pB0120Q2;Q2<Q1HQ1SQ6oO2pB1000pB1120Q2HQ6pQ1DQ1`Q2IO1Q1EQ2IO1Q2JQ2KQ1DO1Q2LQ2MQ1DO1Q2NQ2OQ2OQ2PQ2QQ2MQ1DO1Q2NQ2OQ2OQ2PQ2XQ2RQ2MQ1DO1Q2NQ2OQ2OQ2PQ2SQ1DQ2VQ2UQ2TQ1DQ1IQ12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q1iO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S6qO2O4Q2WO7O7Q2YQ2OO1Q2QQ2MQ1DO1Q2NQ2OQ2OQ2PQ2RQ2MQ1DO1Q2NQ2OQ2OQ2PQ2SQ1DQ2TQ1DQ1SO2S6rQ2UQ2VO4Q2WO7Q2RQ2MQ1DO1Q2NQ2OQ2OQ2PQ2SQ1DQ2VQ6gg02EQS6sQ1DQ2TQ1DQ1KO2S6tQ19O3O4Q2WO7O7O8Q2ZQ2]pB2121pB2122pB2123pB0124Q1DQ1GQ2^Q1Hf0Q6qO2O2Q1GQ1HQ1Sf1O2Q1Pf1Q6oO2O2pB1000pB1124f0fhf]O2pB2126pB2128pB2129pB2128O2S6uO6Q6\f0O6pB212DQ25Q2[Q6NQ1VQ19Q6TO2Q6\O2S6vQ2\O3eQ25Q2[Q6[Q2\O3eO4Q25Q2[Q2\Q6[O3Q5\Q2[Q2\Q2[Q2iQ1XQ2jfuftfsfrfqfpfofnfmflfkfjfip+01Lp+01KQ2kfhfgfefdf`f[faffOHS6wQ2lQ3JQ1:Q3JQ1:Q3JQ1:Q3JQ1:Q3JQ1:Q67Q3UQ3KO4Q6:Q3JQ1:Q3KQ6UQ3KO4S6xO4Q3LQ1:p+01KO2S6yQ3JQ1:Q3^Q6QQ3TO4O4Q6YQ3JQ1:Q3JQ1:Q3JQ1:Q3KQ3jQ3KO4S6zQ3LQ1:Q6_O2S6{Q47O4Q6PQ3JQ1:Q3JQ1:Q3KQ3LQ1:Q1cQ19Q1QQ1QfdQ1afeO1O2S6|Q1bO2O2O2Q3KO4Q3fQ6SO4O4O4S6}Q2tQ3JQ1:Q3JQ1:Q3JQ1:Q3JQ1:Q3KQ3YQ3KO4S6~Q3ZQ3`O4S70Q3aQ3JQ1:Q3JQ1:Q3KQ3LQ1:Q1cQ19Q6|O2O2Q3KO4S71Q6{Q6WO4O4Q3LQ1:p+01LO2S72Q3JQ1:Q3JQ1:Q3JQ1:Q3KQ3LQ1:Q6lO2S73Q3KO4S74Q4KQ6ZO4Q6RQ3JQ1:Q5?Q3RQ6XO4O4S75O4O4S76fhQ2[Q1:f0Q6FQ6Hn0100000020000fgQ2tffQ2uQ1XO1O7O3pB012=S77g02F4S78p+01Kp+01Jp+01Ip+01Hp+01Gp+01FQ1qQ6lp+01Bp+01Ap+01@f~f}f|f{fzfyfxfwfvfuftfsfrfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZQ2vQ1DfdQ1DQ25Q1:Q6_Q5nO3pB012CQ2DQ1:Q6lO2Q1gfdQ1jO2g02GYfdQ1jQ1DQ1`Q2IO1Q1EQ2IO1Q2JQ2KQ1DO1Q2LQ2MQ1DO1Q2NQ2OQ2OQ2PQ6iQ2YQ2OO1Q2RQ2MQ1DO1Q2NQ2OQ2OQ2PQ2SQ1DQ2VQ2UQ6hO4Q2WO7O8Q2ZQ2]pB2121pB2122pB2123pB0124Q1DQ6jQ1Hf1Q1jO2pB1000pB1124f0fef2O2pB2126O3O6fYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDOwQ2iQ1XQ2jftfsfrfqfpfofnfmflfkfjfifhp+01Kp+01JQ2kfgfffdfcf_fZf`feOHS79Q2lQ3JQ1:Q3JQ1:Q3JQ1:Q3JQ1:Q3JQ1:Q5dQ3YQ3KO4Q5gQ6ZO4Q6YQ3JQ1:Q3VQ6QQ3TO4O4Q6PQ3JQ1:Q3JQ1:Q6WQ73Q3^O4Q6RQ3JQ1:Q3JQ1:Q3KQ3LQ1:Q1cQ19Q1QQ1QfcQ1afdO1O2S7:Q1bO2O2O2Q3KO4Q3RQ6XO4O4O4Q2tQ3JQ1:Q3JQ1:Q3JQ1:Q6zQ3lQ3`O4Q3aQ3JQ1:Q3JQ1:Q3KQ3LQ1:Q1cQ19Q7:O2O2Q3KO4Q73Q6SO4O4Q6yQ3JQ1:Q3JQ1:Q6xQ4KQ6OO4Q6:Q3JQ1:Q47Q3UQ67O4O4O4O4S7;fgQ6FffQ2tfeQ2uQ1XO1O7O3eQ6BQ19Q6lQ1qO3S7<f0O6pB212Di2G1CpB012Gf0O1Q1HQ1jfbO2Q5YQ2[Q6[Q3uQ6^Q6]Q5\Q1DQ1jQ1DQ25Q2[Q6`Q3uO3pB012CQ2vQ1DfdQ1DQ25Q2[Q6aQ3uO3pB012CQ1DQ1DQ1GQ25Q2[Q6bQ3uO3Q1Hf1f2O2S7=pB1000Q1Hf0f1O2Q25Q2[Q6dQ3uO3pB1000S7>Q7=Q25Q2[Q6fQ3uO3pB1000g02H8f1f0O2f0n2001000000120000000pB012BpB012@Q1DQ1DQ7>pB112BpB112@f0feQ1jQ1DQ1`Q2IO1Q1EQ2IO1Q2JQ2KQ1DO1Q2LQ2MQ1DO1Q2NQ2OQ2OQ2PQ2RQ2MQ1DO1Q2NQ2OQ2OQ2PQ2SQ1DQ6hQ2UQ2VO4Q2WO7S7?Q2YQ2OO1Q7?O8Q2ZQ2]pB2121pB2122pB2123pB0124Q1DQ1HQ1jf0O2Q1HQ1jf1O2pB1000pB1124Q6kpB2126S7@O3pB212DQ6mQ6uO6Q6\f0O6pB212DQ25Q2[Q6vQ3uO3eQ25Q2[Q6[Q3uO3eO4Q25Q2[Q3uQ6[O3Q5\Q2[Q3uQ77Q2vQ1:Q4fQ1qQ5lO2Q1:Q25Q1:f0Q1qO3pB012=S7AQ2vQ1:Q1cQ19Q1QQ1jQ5lO2O2Q7AQ2DQ1:Q1qO2S7BQ25Q1:Q1qQ1qO3eQ1cQ19Q1QQ6\Q5lO2O2Q4cQ1jQ5lO2O6Q5oQ5pQ1qQ5qO3S7CQ5sQ1qQ39Q5kO3O6Q25Q1:Q7CQ1qQ1:eO3Q3;Q1XQ6wQ76fhQ6HfgQ2tffQ2uQ1XO1Q2{Q1>Q1IQ1;Q1;Q12Q12Q1;Q12Q12Q12Q12Q1;Q1;Q12Q4{O1O1O1O1O1S7DO1O1O1O1O1O1O1O1S7EQ2~Q1>Q7EO2O3S7FQ5xQ5pQ2{Q1=Q31Q2~Q1=Q1IQ7DO1O2O3Q6?Q5kO4S7GQ3IQ2lQ3JQ1:Q6}Q2tQ3JQ1:Q3JQ1:Q70Q3aQ3JQ1:Q71Q6QQ6WO4O4Q72Q75O4O4fhQ6FfgQ2tffQ2uQ1XO1O7Q2DQ3rQ3LQ1?Q7FO2S7HO2Q25Q3rQ3tQ1XQ6HO2Q7HO3dQ3vQ25Q2[Q3wQ7FO1Q3uO3dQ2DQ3zQ3LQ3yQ2aQ3xQ1DQ7GQ3IO4O2S7IO2Q25Q3zQ3|Q7FO1Q7IO3dQ3}Q1:Q1:Q3~Q40Q2lQ3JQ1:Q3JQ1:Q3JQ1:Q3JQ1:Q3JQ1:Q6XQ3RQ3KO4Q6RQ74O4Q72Q3JQ1:Q47Q6QQ3TO4O4Q6yQ3JQ1:Q3JQ1:Q6~Q3LQ1:Q1cQ19ffO2O2Q5?O4Q6YQ3JQ1:Q3JQ1:Q3KQ3LQ1:Q1cQ19Q1QQ1QfeQ1affO1O2S7JQ1bO2O2O2Q3KO4Q49Q6WO4O4O4Q2tQ3JQ1:Q3JQ1:Q3JQ1:Q3JQ1:Q3KQ3UQ3KO4Q3bQ3`O4Q3aQ3JQ1:Q3JQ1:Q3KQ3LQ1:Q1cQ19Q7JO2O2Q3KO4Q4;Q6zO4O4Q3LQ1:p+01MO2Q3JQ1:Q3JQ1:Q3JQ1:Q3KQ6{Q3KO4Q4KQ6xO4Q6PQ3JQ1:Q5dQ3fQ6SO4O4O4O4fiQ6FfhQ2tfgQ2uQ1XO1O7O2pB012>Q7CQ1qf0O5Q78p+01Lp+01Kp+01Jp+01Ip+01Hp+01GQ1qQ1qp+01Cp+01Bp+01Ap+01@f~f}f|f{fzfyfxfwfvfuftfsfrfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[Q2vQ1DQ1jQ1DQ25Q1:Q1qQ5nO3pB012CQ7BQ1gfeQ1jO2g02HXfeQ1jQ7@O3O6fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEOwOBi2H3sfEpB212HQ2iQ1XQ79Q2lQ7;fgQ6HffQ2tfeQ2uQ1XO1O7O3eQ7<f0O6pB212DpB012Gf0O1n200212=00001021100011000i2I2b0pB212IpB212=Q4mg02I7Q1jQ2?Q2AQ2BQ2CQ2HQ2@Q1`Q2IO1Q1EQ2IO1g02JSQ1DO1Q2KQ1DO1Q2QQ2MQ1DO1Q2NQ2OQ2OQ2PQ2RQ2MQ1DO1Q2NQ2OQ2OQ2PQ2SQ1DQ6rQ2UQ6hO4Q2WO7Q2RQ2MQ1DO1Q2NQ2OQ2OQ2PQ2SQ1DQ6hQ6gQ6sQ1DQ6tQ11Q1MO1O3O4Q2WO7O7Q2ZQ2]pB2121pB2122pB2123Q1GQ1HQ1SQ1jO2Q1PQ1jQ1OO2O2f0pB2126pB2128pB2129pB2128O2O6OBOBpB212HQ2iQ1XQ2jfnfmflfkfjfifhfgfffefdfcfbp+01Ep+01DQ2kfaf`f^f]fYfTfZf_OHQ2lQ5WfaQ5Rf`Q2tf_Q2uQ1XO1O7O3eQ5Mf0O6pB212DOBOBpB212HOBOBpB212Hi2J3HzqpB012Ji2K2zqpB012Kf1f0O2n200100001012112@000i2L1epB212Li2M3HzmpB212Mi2N2WMpB212Ni2O2MUpB212OQ2iQ1XQ2jfcfbfaf`f_f^f]f\f[fZfYfXfWfyfxQ1cQ19Q1yO2S7KfVfUfSfRfNfIfOfTOHQ2lQ2mfwfyfxQ7KfvfuftfgQ1cQ19fSO2fsfrfqfpfofnfmflQ1cQ19fRO2fdQ1cQ19Q2bO2Q1cQ19Q2cO2ffQ1cQ19fQO2Q1dfeQ1cQ19fPO2Q2ofkfjfifhOOfVQ2sfUQ2tfTQ2uQ1XO1O7O3ei2P3RZRpB212Pi2Q2NGpB212Qi2R2NRpB212Ri2S2MIpB012Si2T5HABlopB012Ti2U3HSPpB012Ui2V4HIMGpB012Vi2W3HLOpB012Wi2X2STpB012Xi2Y3MFHpB012Yi2Z3TLSpB012Zi2[3GLSpB012[i2\2SSpB012\i2]3FL2pB012]i2^3FL1pB012^i2_3GAFpB012_i2`2LJpB012`i2a2UJpB012ai2b2HDpB012bi2c3FRjpB012ci2d2FRpB012di2e3Hb1pB012ei2f4HABlpB012fi2g3HABpB012gi2h2HnpB012hi2i3ctxpB012ii2j2j0pB012ji2k2ljpB012ki2l2ujpB012li2m2h0pB012mi2n2b1pB012ni2o2lopB012oi2p1TpB012pi2q1BpB012qi2r2ABpB012rpB012FpB012Ei2s2fcpB012si2t1FpB012ti2u4fr12pB012ui2v4fr11pB012vi2w4fr10pB012wi2x3fr9pB012xi2y3fr8pB012yi2z3fr7pB012zi2{3fr6pB012{i2|3fr5pB012|i2}3fr4pB012}i2~3fr3pB012~i303fr2pB0130i313fr1pB0131i323fr0pB0132i333s3vpB0133i343s9vpB0134i353s6vpB0135i363s0vpB0136i372t6pB0137i382t5pB0138i392t4pB0139i3:2t3pB013:i3;2a7pB013;i3<2a6pB013<i3=2a5pB013=i3>2a4pB013>i3?2a3pB013?i3@2a2pB013@i3A2a1pB013Ai3B2a0pB013Bi3C2t2pB013Ci3D2t1pB013Di3E2t0pB013Ei3F3ra0pB013Fi3G2gppB013Gi3H2sppB013Ho").
Qed.

Lemma allocate_p3b_nofill : forall (cfw : word) sp gp ra0 t0 t1 t2 a0 a1 a2v a3 a4 a5 a6 a7 t3 t4 t5 t6 s0v s6v s9v s3v
    fr0 fr1 fr2 fr3 fr4 fr5 fr6 fr7 fr8 fr9 fr10 fr11 fr12
    (F : bvmap 5 word) fc (m : mem) (n AB B T lo b1 : Z) (h0 uj lj j0 : list byte) (ctx : word),
  (1 <= n <= 2^31)%Z -> (kHighShadowEnd < AB)%Z -> (AB + needed2 n <= kHighMemEnd + 1)%Z -> (0 <= b1 < 256)%Z ->
  alloc_frame_cf cfw m (bv_unsigned sp) fr0 fr1 fr2 fr3 fr4 fr5 fr6 fr7 fr8 fr9 fr10 fr11 fr12 -> rw_cells asegs m (bv_unsigned sp) [CB 8 j0] ->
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
  evt asegs (allocate_post_nf uj fr0 fr1 fr2 fr3 fr4 fr5 fr6 fr7 fr8 fr9 fr10 fr11 fr12 sp gp (Z_to_bv 64 tpA) F fc n AB b1 ctx lo m)
    (MS (mkR ra0 sp gp (Z_to_bv 64 tpA) t0 t1 t2 s0v (Z_to_bv 64 n) a0 a1 a2v a3 a4 a5
             a6 a7 (Z_to_bv 64 AB) s3v
             (Z_to_bv 64 (AB + rz_size n)) (Z_to_bv 64 (AB + rz_size n + -16)) s6v (Z_to_bv 64 B) (Z_to_bv 64 0) s9v
             (Z_to_bv 64 T) (Z_to_bv 64 1) t3 t4 t5 t6)
        F (Z_to_bv 64 0x360ec) fc None m (seg_rom asegs)).
Proof.
  intros until ctx. intros Hn HAB HABl Hb1 FR FRj HD UJ LJ GAF FL1 FL2 SS GLS TLS MFH ST HLO HIMG HSP HABlo MI.
  change (Z.min n 4096) with (zmin n 4096) in *.
  assert (Hzmn : (1 <= zmin n 4096 <= 4096 /\ zmin n 4096 <= n)%Z) by (unfold zmin; lia).
  pose proof (needed2_range n Hn) as NR. pose proof (needed2_ge n ltac:(lia)) as NG. pose proof (rz_size_range n) as RZR.
  pose proof (rz_size_mod16 n) as RZM.
  unfold alloc_frame_cf in FR. destruct SS as (SS1 & SS2).
  unfold kHighShadowEnd, kHighMemEnd, g_GOT_asan_flags, g_asan_flags, g_MFHooks, tpA, g_got_real_memset, g_real_memset,
    musl_memset_entry in *.
  change (793336 + 44)%Z with 793380%Z in FL1. change (793336 + 52)%Z with 793388%Z in FL2. change (6255320 + 16)%Z with 6255336%Z in TLS.
  move GAF at bottom. move SS1 at bottom. move GLS at bottom. move SS2 at bottom. move FL1 at bottom. move FL2 at bottom.
  move MFH at bottom. move TLS at bottom.
  pose proof (munch_refl [(AB, AB + 16); (AB + rz_size n + -16, AB + rz_size n + Z.min n 4096); (bv_unsigned sp - 32, bv_unsigned sp + 128)]%Z m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  pose proof (munch_refl [(AB + rz_size n + -16, AB + rz_size n + Z.min n 4096); (bv_unsigned sp - 32, bv_unsigned sp + 128)]%Z m) as MU3.
  zhide.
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
    let bs := eval vm_compute in (option.default [] (image_bytes asegs 0x103a0 8)) in
    assert (RCM : ro_cells asegs mm 0x103a0 [CB (length bs) bs])
      by (apply ro_cells_image; [eassumption| vm_compute; reflexivity| lia| cbn; lia]).
    cbn [length] in RCM.
    zstep. zstep. fold_reg 10%Z. clear RCM.
    zstep. zstep. zstep; fix_lit_store.
    p3b_hooks sp FR FRj ST.
    all: try (intros _; eassumption).
Qed.
