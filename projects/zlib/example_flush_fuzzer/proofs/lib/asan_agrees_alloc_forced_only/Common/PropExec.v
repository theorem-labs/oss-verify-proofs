(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/zlib_uncompress3_fuzzer/proofs/lib/asan_halts_any_exit/Common/PropExec.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, library module names changed. *)
(* Modified by Theorem Labs, 2026-12: 5 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import FunctionalExtensionality.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Run.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import PlacementSearch.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
Import ListNotations.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_PropExec () := "I47Corelib4Init9Datatypes4list00I4ELinuxProcessSemantics?LinuxProcessSem<MemImageType7Segment00C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00I4ELinuxProcessSemantics5Riscv5Instr5aluop00I47Corelib4Init5Logic2eq00C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics:fetch_wordK47Corelib4Init9Datatypes6option01I47Corelib4Init9Datatypes4bool00C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8is_ecallK47Corelib4Init9Datatypes4bool02I47Corelib4Init9Datatypes4prod00I4ELinuxProcessSemantics5Riscv5Instr5instr00I47Corelib7Numbers7BinNums1Z00C4ELinuxProcessSemantics5Riscv7DecodeC:decode_anyK47Corelib4Init9Datatypes4prod01K4ELinuxProcessSemantics5Riscv5Instr5instr0:K47Corelib7Numbers7BinNums1Z02C47Corelib4Init5Logic8eq_ind_rI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result00I4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemanticsBdrop_access_reportI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=access_report00C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemanticsDdecode_exec_accessesC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec4mkstC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=fetch_word_ovC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics6ms_memC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>fetch_tail_anyC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=fetch_failureK4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result01K4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=access_report01K47Corelib4Init9Datatypes4list01C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=memory_accessK4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result02K4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result03C4ELinuxProcessSemantics5Riscv7Prelude6bv_eqbK45stdpp9bitvector;definitions2bv01K47Corelib7Numbers7BinNums1Z01K47Corelib4Init5Logic4True01C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec6regupdC4ELinuxProcessSemantics5Riscv3Sem5alu64C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec4getrC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec6v_addiK4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state01C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics7ms_regsC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8ms_fregsC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics9ms_pc_valC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics6ms_regC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics7ms_resvC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics7ms_fcsrC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics6ms_romI4ELinuxProcessSemantics5Riscv3Sem4core00C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemanticsCinterp_eff_accessesC4ELinuxProcessSemantics5Riscv3Sem4execC45stdpp9bitvector;definitions7Z_to_bvK4ELinuxProcessSemantics5Riscv3Sem4core01C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics<access_valueC4ELinuxProcessSemantics5Riscv3Sem6c_regsC4ELinuxProcessSemantics5Riscv3Sem7c_fregsC4ELinuxProcessSemantics5Riscv3Sem4c_pcK47Corelib4Init9Datatypes6option02C4ELinuxProcessSemantics5Riscv3Sem6c_resvC4ELinuxProcessSemantics5Riscv3Sem6c_fcsrC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics?accessed_rangesC4ELinuxProcessSemantics5Riscv7DecodeCBis_defined_illegalC4ELinuxProcessSemantics5Riscv3Sem5is_x0C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec7fp_regsC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec6fp_csrC45stdpp9bitvector;definitions6bv_addC4ELinuxProcessSemantics5Riscv7Prelude9bvmap_setC4ELinuxProcessSemantics5Riscv3Sem7reg_getK47Corelib4Init5Logic2eq01C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec6b_npc4C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec=bv_eqb0_is_x0C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics5ms_pcC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics4stepC45stdpp9bitvector;definitions4BvWfK4ELinuxProcessSemantics5Riscv5Instr5instr0=C4ELinuxProcessSemantics5Riscv7Prelude4sextC4ELinuxProcessSemantics5Riscv3Sem5alu32C4ELinuxProcessSemantics5Riscv3Sem5low32I4ELinuxProcessSemantics5Riscv5Instr5mulop00K4ELinuxProcessSemantics5Riscv5Instr5instr0BC4ELinuxProcessSemantics5Riscv3Sem7mul_divK4ELinuxProcessSemantics5Riscv5Instr5instr0CI47Corelib4Init9Datatypes3nat00C47Corelib4Init9Datatypes3appC47Corelib4Init5Peano2ltC47Corelib4Init9Datatypes6lengthC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z3addC45stdpp9bitvector;definitions;bv_unsignedC56Stdlib6ZArith6BinInt1Z6of_natC56Stdlib6ZArith6BinInt1Z3powC:9OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec7WithFP3Dnth_error_skipn_consI47Corelib4Init5Logic2ex00I47Corelib4Init5Logic3and00C46Stdlib5Lists4List9nth_errorC47Corelib5Lists7ListDef5skipnK47Corelib4Init9Datatypes4list02K47Corelib4Init9Datatypes3nat02C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec3rdnC4ELinuxProcessSemantics?LinuxProcessSem;StackLayout<stack_to_memC4ELinuxProcessSemantics?LinuxProcessSem6BvBase;nat_to_wordC47Corelib4Init3Nat3addK47Corelib4Init9Datatypes3nat01C47Corelib5Lists7ListDef3nthC47Corelib4Init5Logic6eq_indC47Corelib5Lists7ListDef6firstnC47Corelib4Init5Logic6eq_symC46Stdlib5Lists4List<firstn_skipnC:9OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec7WithFP3>read_at_offsetC46Stdlib5Lists4List:length_appC46Stdlib5Lists4List@firstn_length_leC46Stdlib9micromega;ZifyClasses;rew_iff_revI47Corelib4Init5Peano2le00C56Stdlib6ZArith6BinInt1Z2leC46Stdlib9micromega;ZifyClasses5mkrelC56Stdlib6ZArith4Znat5Nat2Z6inj_leC46Stdlib9micromega;ZifyClasses7rew_iffC46Stdlib9micromega;ZifyClasses:impl_morphC47Corelib4Init5Logic8iff_reflC47Corelib4Init5Logic7iff_symC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC46Stdlib9micromega;ZifyClasses6eq_iffC56Stdlib6ZArith4Znat5Nat2Z6inj_ltC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegI46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega3Op205K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib5Lists4List=nth_error_nthC47Corelib7Classes9MorphismsMtrans_co_eq_inv_impl_morphismC47Corelib7Classes?RelationClasses=eq_TransitiveC47Corelib7Classes9MorphismsNReflexive_partial_app_morphismC47Corelib7Classes9Morphisms:respectfulC47Corelib7Classes9Morphisms@reflexive_properC47Corelib7Classes9MorphismsIreflexive_reflexive_proxyC47Corelib7Classes9MorphismsJreflexive_eq_dom_reflexiveC47Corelib7Classes?RelationClasses<eq_ReflexiveC47Corelib7Classes9Morphisms?eq_proper_proxyC46Stdlib5Lists4List9app_assoc".
Open Scope bv_scope.

(* ================================================================= *)
(* State constructors and register helpers                           *)
(* ================================================================= *)

(** The state shape every per-instruction step lemma is stated at.  It
    PINS the four fields no integer instruction touches — no pending
    syscall, no live LR/SC reservation, an empty FP register file and
    a cleared fcsr, all of them exactly what [Run.init_machine_state]
    starts from.  Pinning rather than quantifying is what keeps the
    step lemmas' statements (and so the example proofs) unchanged as
    the machine state grows: an integer instruction PRESERVES these
    fields, so a lemma of the form [step (mkst ...) = MachineOk
    (mkst ...)] stays true and stays provable by computation. *)
(* FP-STATE GENERALIZATION: the FP register file and fcsr are carried by an
   ambient typeclass instance [fx : FPState], so every lemma below is
   polymorphic in the (integer-instruction-preserved) FP state instead
   of pinning it to the initial one.  [fx0] is the FP state at process
   entry.  Files using [mkst] must work inside
   [Section ... Context {fx : FPState}.] or name an instance. *)
Class FPState := mkFP { fp_regs : bvmap 5 word; fp_csr : bv 32 }.
Definition fx0 : FPState := mkFP bvmap_empty (Z_to_bv 32 0).

Definition mkst `{fx : FPState} (regs : bvmap 5 word) (pc : word) (mem rom : word -> option byte) : machine_state :=
  {| ms_regs := regs; ms_fregs := fp_regs; ms_pc_val := pc;
     ms_svc_pending := None; ms_resv := None; ms_fcsr := fp_csr;
     ms_mem := mem; ms_rom := rom |}.

Section WithFP1.
Context {fx : FPState}.

(** The register file is a [bvmap 5 word], the same representation the
    ISA core ([Sem.core]) uses; [getr] mirrors [Sem.rget] (x0 forced to
    0, missing keys read as 0 via [reg_get]) and [regupd] is a plain
    map update.  Register-file equalities are STRUCTURAL map equalities
    — no functional extensionality involved. *)
Definition getr (regs : bvmap 5 word) (r : reg) : word :=
  if bv_eqb r 0 then Z_to_bv 64 0 else reg_get regs r.
Definition regupd (regs : bvmap 5 word) (r : reg) (v : word) : bvmap 5 word :=
  bvmap_set r v regs.

(* ================================================================= *)
(* Small conversion helpers (all definitional)                       *)
(* ================================================================= *)

Lemma bv_eqb0_is_x0 : forall r : reg, bv_eqb r 0 = is_x0 r.
Proof. reflexivity. Qed.

Lemma is_x0_0 : is_x0 0 = true.
Proof. reflexivity. Qed.

Lemma bv_wrap64_mod : forall z : Z, bv_wrap 64 z = (z mod 2^64)%Z.
Proof. reflexivity. Qed.

Lemma bv_wrap32_mod : forall z : Z, bv_wrap 32 z = (z mod 2^32)%Z.
Proof. reflexivity. Qed.

Lemma bv_eqb_refl : forall {n} (a : bv n), bv_eqb a a = true.
Proof. intros n a. unfold bv_eqb. apply Z.eqb_refl. Qed.

Lemma bv_eqb_neq : forall {n} (a b : bv n), a <> b -> bv_eqb a b = false.
Proof.
  intros n a b Hne. unfold bv_eqb. apply Z.eqb_neq.
  intro Hu. apply Hne. apply bv_eq. exact Hu.
Qed.

(** The argument registers of the raw ecall record, as [reg] indices.
    These collapse the [Z_to_bv 5 (10 + Z.of_nat k)] index shape (from
    [record_gpr]/[reg_get regs (10 + k)]) to the literal [reg] a0/a1/a2.
    Kept here (below every Common sim/exec file) so all of them — and
    the FileSim-based examples — reuse a single copy instead of the
    inline [assert (E1k : ...) by (apply bv_eq; reflexivity)] boilerplate. *)
Lemma arg_reg_0 : Z_to_bv 5 (10 + Z.of_nat 0) = (10 : reg).
Proof. apply bv_eq. reflexivity. Qed.
Lemma arg_reg_1 : Z_to_bv 5 (10 + Z.of_nat 1) = (11 : reg).
Proof. apply bv_eq. reflexivity. Qed.
Lemma arg_reg_2 : Z_to_bv 5 (10 + Z.of_nat 2) = (12 : reg).
Proof. apply bv_eq. reflexivity. Qed.

(* ================================================================= *)
(* Z-level range/bit helpers for the bridge proofs                   *)
(* ================================================================= *)

Lemma Z_testbit_high : forall n a k, (0 <= n)%Z -> (0 <= a < 2^n)%Z -> (n <= k)%Z ->
  Z.testbit a k = false.
Proof.
  intros n a k Hn [Ha1 Ha2] Hk.
  exact (proj1 (Z.bounded_iff_bits_nonneg n a Hn Ha1) Ha2 k Hk).
Qed.

Lemma Z_bounded_by_bits : forall n a, (0 <= n)%Z -> (0 <= a)%Z ->
  (forall k, (n <= k)%Z -> Z.testbit a k = false) -> (a < 2^n)%Z.
Proof.
  intros n a Hn Ha Hb. exact (proj2 (Z.bounded_iff_bits_nonneg n a Hn Ha) Hb).
Qed.

Lemma Z_land_range : forall a b : Z, (0 <= a < 2^64)%Z -> (0 <= b)%Z ->
  (0 <= Z.land a b < 2^64)%Z.
Proof.
  intros a b Ha Hb. split; [apply Z.land_nonneg; lia|].
  apply Z_bounded_by_bits; [lia| apply Z.land_nonneg; lia |].
  intros k Hk. rewrite Z.land_spec.
  rewrite (Z_testbit_high 64 a k) by lia. reflexivity.
Qed.

Lemma Z_lor_range : forall a b : Z, (0 <= a < 2^64)%Z -> (0 <= b < 2^64)%Z ->
  (0 <= Z.lor a b < 2^64)%Z.
Proof.
  intros a b Ha Hb. split; [apply Z.lor_nonneg; lia|].
  apply Z_bounded_by_bits; [lia| apply Z.lor_nonneg; lia |].
  intros k Hk. rewrite Z.lor_spec.
  rewrite (Z_testbit_high 64 a k) by lia.
  rewrite (Z_testbit_high 64 b k) by lia.
  reflexivity.
Qed.

Lemma Z_lxor_range : forall a b : Z, (0 <= a < 2^64)%Z -> (0 <= b < 2^64)%Z ->
  (0 <= Z.lxor a b < 2^64)%Z.
Proof.
  intros a b Ha Hb. split; [apply Z.lxor_nonneg; lia|].
  apply Z_bounded_by_bits; [lia| apply Z.lxor_nonneg; lia |].
  intros k Hk. rewrite Z.lxor_spec.
  rewrite (Z_testbit_high 64 a k) by lia.
  rewrite (Z_testbit_high 64 b k) by lia.
  reflexivity.
Qed.

Lemma Z_shiftr_range : forall a k : Z, (0 <= a < 2^64)%Z -> (0 <= k)%Z ->
  (0 <= Z.shiftr a k < 2^64)%Z.
Proof.
  intros a k Ha Hk. rewrite Z.shiftr_div_pow2 by lia.
  pose proof (Z.pow_pos_nonneg 2 k ltac:(lia) Hk).
  split; [apply Z.div_pos; lia|].
  apply Z.le_lt_trans with a; [|lia].
  apply Z.div_le_upper_bound; nia.
Qed.

(** [bv_swrap] absorbs an inner [bv_wrap] on either summand. *)
Lemma bv_swrap_add_idemp_l : forall n x y,
  bv_swrap n (bv_wrap n x + y) = bv_swrap n (x + y).
Proof.
  intros n x y. unfold bv_swrap. f_equal.
  replace (bv_wrap n x + y + bv_half_modulus n)%Z
    with (bv_wrap n x + (y + bv_half_modulus n))%Z by lia.
  rewrite bv_wrap_add_idemp_l. f_equal. lia.
Qed.

Lemma bv_swrap_add_idemp_r : forall n x y,
  bv_swrap n (x + bv_wrap n y) = bv_swrap n (x + y).
Proof.
  intros n x y. rewrite Z.add_comm, bv_swrap_add_idemp_l, Z.add_comm. reflexivity.
Qed.

Lemma bv_swrap_wrap' : forall n z, bv_swrap n (bv_wrap n z) = bv_swrap n z.
Proof. intros. apply bv_swrap_wrap. Qed.

(* ================================================================= *)
(* Value shapes (Z normal forms over bv_unsigned/bv_signed)          *)
(* ================================================================= *)

(** Signed view of a register value. *)
Definition zsig (x : word) : Z := bv_signed x.

Definition v_addi (x : word) (imm : Z) : word := Z_to_bv 64 (bv_unsigned x + imm).
Definition v_add (x y : word) : word := Z_to_bv 64 (bv_unsigned x + bv_unsigned y).
Definition v_sub (x y : word) : word := Z_to_bv 64 (bv_unsigned x - bv_unsigned y).
Definition v_mul (x y : word) : word := Z_to_bv 64 (bv_unsigned x * bv_unsigned y).
Definition v_andi (x : word) (imm : Z) : word := Z_to_bv 64 (Z.land (bv_unsigned x) (bv_wrap 64 imm)).
Definition v_ori (x : word) (imm : Z) : word := Z_to_bv 64 (Z.lor (bv_unsigned x) (bv_wrap 64 imm)).
Definition v_xori (x : word) (imm : Z) : word := Z_to_bv 64 (Z.lxor (bv_unsigned x) (bv_wrap 64 imm)).
Definition v_and (x y : word) : word := Z_to_bv 64 (Z.land (bv_unsigned x) (bv_unsigned y)).
Definition v_or (x y : word) : word := Z_to_bv 64 (Z.lor (bv_unsigned x) (bv_unsigned y)).
Definition v_xor (x y : word) : word := Z_to_bv 64 (Z.lxor (bv_unsigned x) (bv_unsigned y)).

Definition c_eq (x y : word) : bool := bv_eqb x y.
Definition c_lts (x y : word) : bool := bv_lts x y.
Definition c_ltu (x y : word) : bool := bv_ltu x y.

Definition btgt (pc : word) (imm : Z) : word := v_addi pc imm.

(* comparisons: 0/1 results *)
Definition v_slti (x : word) (imm : Z) : word :=
  if (zsig x <? imm)%Z then Z_to_bv 64 1 else Z_to_bv 64 0.
Definition v_sltiu (x : word) (imm : Z) : word :=
  if (bv_unsigned x <? bv_wrap 64 imm)%Z then Z_to_bv 64 1 else Z_to_bv 64 0.
Definition v_slt (x y : word) : word := if c_lts x y then Z_to_bv 64 1 else Z_to_bv 64 0.
Definition v_sltu (x y : word) : word := if c_ltu x y then Z_to_bv 64 1 else Z_to_bv 64 0.

(* immediate shifts (the shift amount is the 6-bit shamt, as Z) *)
Definition v_slli (x : word) (sh : Z) : word := Z_to_bv 64 (Z.shiftl (bv_unsigned x) sh).
Definition v_srli (x : word) (sh : Z) : word := Z_to_bv 64 (Z.shiftr (bv_unsigned x) sh).
Definition v_srai (x : word) (sh : Z) : word := Z_to_bv 64 (Z.shiftr (bv_signed x) sh).

(* register shifts (the shift amount is the rs2 value mod 64) *)
Definition v_sll (x y : word) : word :=
  Z_to_bv 64 (Z.shiftl (bv_unsigned x) (bv_unsigned y mod 64)).
Definition v_srl (x y : word) : word :=
  Z_to_bv 64 (Z.shiftr (bv_unsigned x) (bv_unsigned y mod 64)).
Definition v_sra (x y : word) : word :=
  Z_to_bv 64 (Z.shiftr (bv_signed x) (bv_unsigned y mod 64)).

(* upper immediates: [imm] is the ALREADY-SHIFTED signed U-immediate *)
Definition v_lui (imm : Z) : word := Z_to_bv 64 imm.
Definition v_auipc (pc : word) (imm : Z) : word := Z_to_bv 64 (imm + bv_unsigned pc).

(* RV64 word ops: compute in 32 bits, sign-extend to 64 *)
Definition v_addiw (x : word) (imm : Z) : word :=
  Z_to_bv 64 (bv_swrap 32 (bv_unsigned x + imm)).
Definition v_slliw (x : word) (sh : Z) : word :=
  Z_to_bv 64 (bv_swrap 32 (Z.shiftl (bv_unsigned x) sh)).
Definition v_srliw (x : word) (sh : Z) : word :=
  Z_to_bv 64 (bv_swrap 32 (Z.shiftr (bv_wrap 32 (bv_unsigned x)) sh)).
Definition v_sraiw (x : word) (sh : Z) : word :=
  Z_to_bv 64 (bv_swrap 32 (Z.shiftr (bv_swrap 32 (bv_unsigned x)) sh)).
Definition v_addw (x y : word) : word :=
  Z_to_bv 64 (bv_swrap 32 (bv_unsigned x + bv_unsigned y)).
Definition v_subw (x y : word) : word :=
  Z_to_bv 64 (bv_swrap 32 (bv_unsigned x - bv_unsigned y)).
Definition v_sllw (x y : word) : word :=
  Z_to_bv 64 (bv_swrap 32 (Z.shiftl (bv_unsigned x) (bv_unsigned y mod 32))).
Definition v_srlw (x y : word) : word :=
  Z_to_bv 64 (bv_swrap 32 (Z.shiftr (bv_wrap 32 (bv_unsigned x)) (bv_unsigned y mod 32))).
Definition v_sraw (x y : word) : word :=
  Z_to_bv 64 (bv_swrap 32 (Z.shiftr (bv_swrap 32 (bv_unsigned x)) (bv_unsigned y mod 32))).

(* high multiplies *)
Definition v_mulh (x y : word) : word :=
  Z_to_bv 64 (Z.shiftr (bv_signed x * bv_signed y) 64).
Definition v_mulhsu (x y : word) : word :=
  Z_to_bv 64 (Z.shiftr (bv_signed x * bv_unsigned y) 64).
Definition v_mulhu (x y : word) : word :=
  Z_to_bv 64 (Z.shiftr (bv_unsigned x * bv_unsigned y) 64).
Definition v_mulw (x y : word) : word :=
  Z_to_bv 64 (bv_swrap 32 (bv_unsigned x * bv_unsigned y)).

(* division family: only the divide-by-zero split remains (signed
   overflow needs no case in the model: the wrap handles min / -1) *)
Definition v_div (x y : word) : word :=
  if (bv_unsigned y =? 0)%Z then Z_to_bv 64 (-1)
  else Z_to_bv 64 (Z.quot (zsig x) (zsig y)).
Definition v_rem (x y : word) : word :=
  if (bv_unsigned y =? 0)%Z then x
  else Z_to_bv 64 (Z.rem (zsig x) (zsig y)).
Definition v_divw (x y : word) : word :=
  if (bv_wrap 32 (bv_unsigned y) =? 0)%Z then Z_to_bv 64 (-1)
  else Z_to_bv 64 (bv_swrap 32 (Z.quot (bv_swrap 32 (bv_unsigned x)) (bv_swrap 32 (bv_unsigned y)))).
Definition v_remw (x y : word) : word :=
  if (bv_wrap 32 (bv_unsigned y) =? 0)%Z then Z_to_bv 64 (bv_swrap 32 (bv_unsigned x))
  else Z_to_bv 64 (bv_swrap 32 (Z.rem (bv_swrap 32 (bv_unsigned x)) (bv_swrap 32 (bv_unsigned y)))).
Definition v_divuw (x y : word) : word :=
  if (bv_wrap 32 (bv_unsigned y) =? 0)%Z then Z_to_bv 64 (-1)
  else Z_to_bv 64 (bv_swrap 32 (bv_wrap 32 (bv_unsigned x) / bv_wrap 32 (bv_unsigned y))).
Definition v_remuw (x y : word) : word :=
  if (bv_wrap 32 (bv_unsigned y) =? 0)%Z then Z_to_bv 64 (bv_swrap 32 (bv_unsigned x))
  else Z_to_bv 64 (bv_swrap 32 (bv_wrap 32 (bv_unsigned x) mod bv_wrap 32 (bv_unsigned y))).

(* signed-load register results *)
Definition v_lb (b : byte) : word := Z_to_bv 64 (bv_signed b).
Definition v_lh (v : word) : word := Z_to_bv 64 (bv_swrap 16 (bv_unsigned v)).
Definition v_lw (v : word) : word := Z_to_bv 64 (bv_swrap 32 (bv_unsigned v)).

(* jalr target: (rs1 + imm) with bit 0 cleared *)
Definition jalr_tgtZ (x : word) (imm : Z) : Z := Z.land (bv_unsigned x + imm) (-2).
Definition jalr_tgt (x : word) (imm : Z) : word := Z_to_bv 64 (jalr_tgtZ x imm).

(* ================================================================= *)
(* Memory read/write mirrors                                         *)
(* ================================================================= *)

Definition seg_rom (segs : list Segment) : word -> option byte :=
  fun addr => match memory_read segs addr 1 with Some (b :: _) => Some b | _ => None end.

Fixpoint rdn (segs : list Segment) (mem : word -> option byte) (a : word) (n : nat) : option (list byte) :=
  match n with
  | O => Some []
  | S n' =>
    match (match mem a with Some b => Some b | None => seg_rom segs a end) with
    | Some b => match rdn segs mem (a+1) n' with Some rest => Some (b :: rest) | None => None end
    | None => None
    end
  end.

(** The tree interpreter's overlay read is [rdn]. *)
Lemma ov_rdn : forall segs (mem : word -> option byte) n a,
  ov_read_bytes segs mem a n = rdn segs mem a n.
Proof.
  intros segs mem n. induction n as [|n' IH]; intro a; [reflexivity|].
  simpl. unfold seg_rom.
  destruct (mem a) as [b|].
  - rewrite IH. reflexivity.
  - destruct (memory_read segs a 1) as [[|b rest]|]; [reflexivity| rewrite IH; reflexivity | reflexivity].
Qed.

(** Loaded-value bridges: [interp_eff] hands [le_bytes_to_word bs] to
    the [ELoad] continuation. *)
Lemma le_word_1 : forall b : byte, le_bytes_to_word [b] = Z_to_bv 64 (bv_unsigned b).
Proof.
  intro b. unfold le_bytes_to_word. cbn [bytes_le_to_Z].
  rewrite Z.shiftl_0_l, Z.lor_0_r. reflexivity.
Qed.

Lemma le_word_v : forall bs (v : word),
  bytes_le_to_Z bs = bv_unsigned v -> le_bytes_to_word bs = v.
Proof.
  intros bs v Hv. unfold le_bytes_to_word. rewrite Hv.
  apply Z_to_bv_bv_unsigned.
Qed.

Lemma b_extract8_id : forall b : byte, bv_extract 0 8 (Z_to_bv 64 (bv_unsigned b)) = b.
Proof.
  intro b. apply bv_eq.
  rewrite bv_extract_unsigned, Z_to_bv_unsigned, Z.shiftr_0_r.
  pose proof (bv_unsigned_in_range _ b) as Hb.
  change (bv_modulus 8) with 256%Z in Hb.
  rewrite (bv_wrap_small 64) by (change (bv_modulus 64) with (2^64)%Z; lia).
  apply bv_wrap_small. change (bv_modulus 8) with 256%Z. lia.
Qed.

(** Signed-load value bridges ([v_lb]/[v_lh] are defined above). *)
Lemma b_lb_val : forall b : byte, sext 64 (bv_extract 0 8 (le_bytes_to_word [b])) = v_lb b.
Proof.
  intro b. rewrite le_word_1, b_extract8_id. apply bv_eq.
  unfold sext, v_lb. rewrite bv_sign_extend_unsigned, Z_to_bv_unsigned.
  reflexivity.
Qed.

Lemma b_lh_val : forall v : word, sext 64 (bv_extract 0 16 v) = v_lh v.
Proof.
  intro v. apply bv_eq. unfold sext, v_lh.
  rewrite bv_sign_extend_unsigned, Z_to_bv_unsigned.
  f_equal. unfold bv_signed.
  rewrite bv_extract_unsigned, Z.shiftr_0_r.
  apply bv_swrap_wrap.
Qed.

Lemma b_lw_val : forall v : word, sext 64 (bv_extract 0 32 v) = v_lw v.
Proof.
  intro v. apply bv_eq. unfold sext, v_lw.
  rewrite bv_sign_extend_unsigned, Z_to_bv_unsigned.
  f_equal. unfold bv_signed.
  rewrite bv_extract_unsigned, Z.shiftr_0_r.
  apply bv_swrap_wrap.
Qed.

Lemma rdn_length : forall segs mem n a bs,
  rdn segs mem a n = Some bs -> length bs = n.
Proof.
  intros segs mem n. induction n as [|n IH]; intros a bs H; cbn in H.
  - inversion H; reflexivity.
  - destruct (match mem a with Some b => Some b | None => seg_rom segs a end); [|discriminate].
    destruct (rdn segs mem (a+1) n) eqn:E; [|discriminate].
    inversion H; subst; cbn. f_equal. eauto.
Qed.

(* ================================================================= *)
(* Little-endian assembly bridges                                    *)
(* ================================================================= *)

Lemma bytes_le_to_Z_nonneg : forall bs, (0 <= bytes_le_to_Z bs)%Z.
Proof.
  induction bs as [|b bs IH]; cbn; [lia|].
  apply Z.lor_nonneg. split.
  - pose proof (bv_unsigned_in_range _ b). lia.
  - apply Z.shiftl_nonneg. exact IH.
Qed.

Lemma bytes_le_to_Z_bound : forall bs,
  (bytes_le_to_Z bs < 2 ^ (8 * Z.of_nat (length bs)))%Z.
Proof.
  induction bs as [|b bs IH]; cbn [bytes_le_to_Z length]; [cbn; lia|].
  pose proof (bytes_le_to_Z_nonneg bs).
  pose proof (bv_unsigned_in_range _ b) as Hb.
  change (bv_modulus 8) with 256%Z in Hb.
  apply Z_bounded_by_bits; [lia| |].
  { apply Z.lor_nonneg. split; [lia|]. apply Z.shiftl_nonneg. lia. }
  intros k Hk. rewrite Z.lor_spec.
  rewrite (Z_testbit_high 8 (bv_unsigned b) k) by lia.
  rewrite Z.shiftl_spec by lia.
  rewrite (Z_testbit_high (8 * Z.of_nat (length bs)) (bytes_le_to_Z bs) (k - 8)) by lia.
  reflexivity.
Qed.

Lemma bytes_le_app : forall xs ys,
  bytes_le_to_Z (xs ++ ys) =
  Z.lor (bytes_le_to_Z xs) (Z.shiftl (bytes_le_to_Z ys) (8 * Z.of_nat (length xs))).
Proof.
  induction xs as [|x xs IH]; intro ys; cbn [bytes_le_to_Z app length].
  - rewrite Z.mul_0_r, Z.shiftl_0_r, Z.lor_0_l. reflexivity.
  - rewrite IH.
    rewrite Z.shiftl_lor, Z.shiftl_shiftl by lia.
    rewrite Z.lor_assoc. f_equal. f_equal. lia.
Qed.

Lemma le2_spec : forall b1 b0, bv_unsigned (le2 b1 b0) = bytes_le_to_Z [b0; b1].
Proof.
  intros b1 b0. unfold le2.
  rewrite bv_concat_unsigned by reflexivity.
  cbn [bytes_le_to_Z].
  rewrite Z.shiftl_0_l, Z.lor_0_r. apply Z.lor_comm.
Qed.

Lemma le4_spec : forall b3 b2 b1 b0,
  bv_unsigned (le4 b3 b2 b1 b0) = bytes_le_to_Z [b0; b1; b2; b3].
Proof.
  intros b3 b2 b1 b0. unfold le4.
  rewrite bv_concat_unsigned by reflexivity.
  rewrite !le2_spec.
  change [b0; b1; b2; b3] with ([b0; b1] ++ [b2; b3]).
  rewrite bytes_le_app. cbn [length]. apply Z.lor_comm.
Qed.

Lemma le8_spec : forall b7 b6 b5 b4 b3 b2 b1 b0,
  bv_unsigned (le8 b7 b6 b5 b4 b3 b2 b1 b0) = bytes_le_to_Z [b0; b1; b2; b3; b4; b5; b6; b7].
Proof.
  intros. unfold le8.
  rewrite bv_concat_unsigned by reflexivity.
  rewrite !le4_spec.
  change [b0; b1; b2; b3; b4; b5; b6; b7] with ([b0; b1; b2; b3] ++ [b4; b5; b6; b7]).
  rewrite bytes_le_app. cbn [length]. apply Z.lor_comm.
Qed.

(* ================================================================= *)
(* Record equality helper                                            *)
(* ================================================================= *)

Lemma ok_mkst_eq : forall (r1 r2 : bvmap 5 word) (p1 p2 : word) (m1 m2 ro : word -> option byte),
  r1 = r2 -> p1 = p2 -> (forall a, m1 a = m2 a) ->
  MachineOk (mkst r1 p1 m1 ro) = MachineOk (mkst r2 p2 m2 ro).
Proof.
  intros r1 r2 p1 p2 m1 m2 ro Hr Hp Hm.
  assert (Em : m1 = m2) by (apply functional_extensionality; exact Hm).
  subst. reflexivity.
Qed.

(* ================================================================= *)
(* Per-width range views (unfolding [bv_modulus] to literals)        *)
(* ================================================================= *)

Lemma u64_range : forall x : word, (0 <= bv_unsigned x < 2^64)%Z.
Proof. intro x. exact (bv_unsigned_in_range _ x). Qed.

Lemma u8_range : forall b : byte, (0 <= bv_unsigned b < 256)%Z.
Proof. intro b. exact (bv_unsigned_in_range _ b). Qed.

Lemma u6_range : forall s : bv 6, (0 <= bv_unsigned s < 64)%Z.
Proof. intro s. exact (bv_unsigned_in_range _ s). Qed.

Lemma u5_range : forall s : bv 5, (0 <= bv_unsigned s < 32)%Z.
Proof. intro s. exact (bv_unsigned_in_range _ s). Qed.

Lemma wrap64_range : forall z, (0 <= bv_wrap 64 z < 2^64)%Z.
Proof. intro z. exact (bv_wrap_in_range 64 z). Qed.

(** [bv_swrap] only depends on the argument mod 2^n. *)
Lemma bv_swrap_congr : forall n x y,
  bv_wrap n x = bv_wrap n y -> bv_swrap n x = bv_swrap n y.
Proof.
  intros n x y H. unfold bv_swrap. f_equal.
  rewrite <- (bv_wrap_add_idemp_l n x), H, bv_wrap_add_idemp_l. reflexivity.
Qed.

Lemma bv_swrap_add_swrap_l : forall n x y,
  bv_swrap n (bv_swrap n x + y) = bv_swrap n (x + y).
Proof.
  intros n x y. apply bv_swrap_congr.
  unfold bv_swrap.
  replace (bv_wrap n (x + bv_half_modulus n) - bv_half_modulus n + y)%Z
    with (bv_wrap n (x + bv_half_modulus n) + (y - bv_half_modulus n))%Z by lia.
  rewrite bv_wrap_add_idemp_l.
  f_equal. lia.
Qed.

Lemma bv_swrap_add_swrap_r : forall n x y,
  bv_swrap n (x + bv_swrap n y) = bv_swrap n (x + y).
Proof.
  intros n x y. rewrite Z.add_comm, bv_swrap_add_swrap_l, Z.add_comm. reflexivity.
Qed.

(* ================================================================= *)
(* Value bridges: the exec-produced bv expressions equal the v_*     *)
(* normal forms.                                                     *)
(* ================================================================= *)

Lemma b_addsext : forall (a : word) {n} (imm : bv n),
  a + sext 64 imm = v_addi a (bv_signed imm).
Proof.
  intros. apply bv_eq. unfold v_addi, sext.
  rewrite bv_add_unsigned, bv_sign_extend_unsigned, Z_to_bv_unsigned.
  apply bv_wrap_add_idemp_r.
Qed.

Lemma b_npc4 : forall p : word, p + Z_to_bv 64 4 = v_addi p 4.
Proof.
  intros. apply bv_eq. unfold v_addi.
  rewrite bv_add_unsigned, !Z_to_bv_unsigned.
  apply bv_wrap_add_idemp_r.
Qed.

Lemma alu_addi : forall (a : word) {n} (imm : bv n),
  alu64 ALU_ADD a (sext 64 imm) = v_addi a (bv_signed imm).
Proof. intros. apply b_addsext. Qed.

Lemma alu_andi : forall (a : word) {n} (imm : bv n),
  alu64 ALU_AND a (sext 64 imm) = v_andi a (bv_signed imm).
Proof.
  intros. apply bv_eq. unfold v_andi.
  change (alu64 ALU_AND a (sext 64 imm)) with (bv_and a (sext 64 imm)).
  rewrite bv_and_unsigned. unfold sext. rewrite bv_sign_extend_unsigned.
  rewrite Z_to_bv_unsigned.
  symmetry; apply bv_wrap_small.
  apply Z_land_range; [apply u64_range | apply wrap64_range].
Qed.

Lemma alu_ori : forall (a : word) {n} (imm : bv n),
  alu64 ALU_OR a (sext 64 imm) = v_ori a (bv_signed imm).
Proof.
  intros. apply bv_eq. unfold v_ori.
  change (alu64 ALU_OR a (sext 64 imm)) with (bv_or a (sext 64 imm)).
  rewrite bv_or_unsigned. unfold sext. rewrite bv_sign_extend_unsigned.
  rewrite Z_to_bv_unsigned.
  symmetry; apply bv_wrap_small.
  apply Z_lor_range; [apply u64_range | apply wrap64_range].
Qed.

Lemma alu_xori : forall (a : word) {n} (imm : bv n),
  alu64 ALU_XOR a (sext 64 imm) = v_xori a (bv_signed imm).
Proof.
  intros. apply bv_eq. unfold v_xori.
  change (alu64 ALU_XOR a (sext 64 imm)) with (bv_xor a (sext 64 imm)).
  rewrite bv_xor_unsigned. unfold sext. rewrite bv_sign_extend_unsigned.
  rewrite Z_to_bv_unsigned.
  symmetry; apply bv_wrap_small.
  apply Z_lxor_range; [apply u64_range | apply wrap64_range].
Qed.

Lemma alu_slti : forall (a : word) (imm : bv 12),
  alu64 ALU_SLT a (sext 64 imm) = v_slti a (bv_signed imm).
Proof.
  intros. unfold v_slti, zsig.
  change (alu64 ALU_SLT a (sext 64 imm))
    with (if bv_lts a (sext 64 imm) then Z_to_bv 64 1 else Z_to_bv 64 0).
  unfold bv_lts, sext.
  rewrite bv_sign_extend_signed by lia.
  reflexivity.
Qed.

Lemma alu_sltiu : forall (a : word) {n} (imm : bv n),
  alu64 ALU_SLTU a (sext 64 imm) = v_sltiu a (bv_signed imm).
Proof.
  intros. unfold v_sltiu.
  change (alu64 ALU_SLTU a (sext 64 imm))
    with (if bv_ltu a (sext 64 imm) then Z_to_bv 64 1 else Z_to_bv 64 0).
  unfold bv_ltu, sext.
  rewrite bv_sign_extend_unsigned.
  reflexivity.
Qed.

Lemma alu_add : forall a b : word, alu64 ALU_ADD a b = v_add a b.
Proof. reflexivity. Qed.

Lemma alu_sub : forall a b : word, alu64 ALU_SUB a b = v_sub a b.
Proof. reflexivity. Qed.

Lemma alu_slt : forall a b : word, alu64 ALU_SLT a b = v_slt a b.
Proof. reflexivity. Qed.

Lemma alu_sltu : forall a b : word, alu64 ALU_SLTU a b = v_sltu a b.
Proof. reflexivity. Qed.

Lemma alu_and : forall a b : word, alu64 ALU_AND a b = v_and a b.
Proof.
  intros. apply bv_eq. unfold v_and.
  change (alu64 ALU_AND a b) with (bv_and a b).
  rewrite bv_and_unsigned, Z_to_bv_unsigned.
  symmetry; apply bv_wrap_small.
  apply Z_land_range; [apply u64_range | apply u64_range].
Qed.

Lemma alu_or : forall a b : word, alu64 ALU_OR a b = v_or a b.
Proof.
  intros. apply bv_eq. unfold v_or.
  change (alu64 ALU_OR a b) with (bv_or a b).
  rewrite bv_or_unsigned, Z_to_bv_unsigned.
  symmetry; apply bv_wrap_small.
  apply Z_lor_range; apply u64_range.
Qed.

Lemma alu_xor : forall a b : word, alu64 ALU_XOR a b = v_xor a b.
Proof.
  intros. apply bv_eq. unfold v_xor.
  change (alu64 ALU_XOR a b) with (bv_xor a b).
  rewrite bv_xor_unsigned, Z_to_bv_unsigned.
  symmetry; apply bv_wrap_small.
  apply Z_lxor_range; apply u64_range.
Qed.

(** Shift amount views. *)
Lemma shamt6_mask : forall s : bv 6,
  bv_unsigned (bv_and (zext 64 s) (Z_to_bv 64 63)) = bv_unsigned s.
Proof.
  intro s. rewrite bv_and_unsigned. unfold zext.
  rewrite bv_zero_extend_unsigned by lia.
  rewrite Z_to_bv_small by (change (bv_modulus 64) with (2^64)%Z; lia).
  change 63%Z with (Z.ones 6).
  rewrite Z.land_ones by lia.
  apply Z.mod_small. change (2^6)%Z with 64%Z. apply u6_range.
Qed.

Lemma regamt64_mask : forall b : word,
  bv_unsigned (bv_and b (Z_to_bv 64 63)) = (bv_unsigned b mod 64)%Z.
Proof.
  intro b. rewrite bv_and_unsigned.
  rewrite Z_to_bv_small by (change (bv_modulus 64) with (2^64)%Z; lia).
  change 63%Z with (Z.ones 6).
  rewrite Z.land_ones by lia.
  reflexivity.
Qed.

Lemma alu_slli : forall (a : word) (s : bv 6),
  alu64 ALU_SLL a (zext 64 s) = v_slli a (bv_unsigned s).
Proof.
  intros. apply bv_eq. unfold v_slli.
  change (alu64 ALU_SLL a (zext 64 s)) with (a ≪ bv_and (zext 64 s) (Z_to_bv 64 63)).
  rewrite bv_shiftl_unsigned, Z_to_bv_unsigned, shamt6_mask.
  reflexivity.
Qed.

Lemma alu_srli : forall (a : word) (s : bv 6),
  alu64 ALU_SRL a (zext 64 s) = v_srli a (bv_unsigned s).
Proof.
  intros. apply bv_eq. unfold v_srli.
  change (alu64 ALU_SRL a (zext 64 s)) with (a ≫ bv_and (zext 64 s) (Z_to_bv 64 63)).
  rewrite bv_shiftr_unsigned, Z_to_bv_unsigned, shamt6_mask.
  symmetry; apply bv_wrap_small.
  apply Z_shiftr_range; [apply u64_range | apply u6_range].
Qed.

Lemma alu_srai : forall (a : word) (s : bv 6),
  alu64 ALU_SRA a (zext 64 s) = v_srai a (bv_unsigned s).
Proof.
  intros. apply bv_eq. unfold v_srai.
  change (alu64 ALU_SRA a (zext 64 s))
    with (bv_ashiftr a (bv_and (zext 64 s) (Z_to_bv 64 63))).
  rewrite bv_ashiftr_unsigned, Z_to_bv_unsigned, shamt6_mask.
  reflexivity.
Qed.

Lemma alu_sll : forall a b : word, alu64 ALU_SLL a b = v_sll a b.
Proof.
  intros. apply bv_eq. unfold v_sll.
  change (alu64 ALU_SLL a b) with (a ≪ bv_and b (Z_to_bv 64 63)).
  rewrite bv_shiftl_unsigned, Z_to_bv_unsigned, regamt64_mask.
  reflexivity.
Qed.

Lemma alu_srl : forall a b : word, alu64 ALU_SRL a b = v_srl a b.
Proof.
  intros. apply bv_eq. unfold v_srl.
  change (alu64 ALU_SRL a b) with (a ≫ bv_and b (Z_to_bv 64 63)).
  rewrite bv_shiftr_unsigned, Z_to_bv_unsigned, regamt64_mask.
  symmetry; apply bv_wrap_small.
  apply Z_shiftr_range; [apply u64_range |].
  pose proof (Z.mod_pos_bound (bv_unsigned b) 64 ltac:(lia)). lia.
Qed.

Lemma alu_sra : forall a b : word, alu64 ALU_SRA a b = v_sra a b.
Proof.
  intros. apply bv_eq. unfold v_sra.
  change (alu64 ALU_SRA a b) with (bv_ashiftr a (bv_and b (Z_to_bv 64 63))).
  rewrite bv_ashiftr_unsigned, Z_to_bv_unsigned, regamt64_mask.
  reflexivity.
Qed.

(* ================================================================= *)
(* W-op (32-bit) bridges                                             *)
(* ================================================================= *)

Lemma low32_unsigned : forall a : word,
  bv_unsigned (low32 a) = bv_wrap 32 (bv_unsigned a).
Proof.
  intro a. unfold low32. rewrite bv_extract_unsigned.
  change (Z.of_N 0) with 0%Z. rewrite Z.shiftr_0_r. reflexivity.
Qed.

Lemma low32_signed : forall a : word,
  bv_signed (low32 a) = bv_swrap 32 (bv_unsigned a).
Proof.
  intro a. unfold low32. rewrite bv_extract_signed.
  change (Z.of_N 0) with 0%Z. rewrite Z.shiftr_0_r. reflexivity.
Qed.

(** The 32-bit shift amount views. *)
Lemma shamt5_mask : forall s : bv 5,
  bv_unsigned (bv_and (zext 32 s) (Z_to_bv 32 31)) = bv_unsigned s.
Proof.
  intro s. rewrite bv_and_unsigned. unfold zext.
  rewrite bv_zero_extend_unsigned by lia.
  rewrite Z_to_bv_small by (change (bv_modulus 32) with (2^32)%Z; lia).
  change 31%Z with (Z.ones 5).
  rewrite Z.land_ones by lia.
  apply Z.mod_small. change (2^5)%Z with 32%Z. apply u5_range.
Qed.

Lemma regamt32_mask : forall b : word,
  bv_unsigned (bv_and (low32 b) (Z_to_bv 32 31)) = (bv_unsigned b mod 32)%Z.
Proof.
  intro b. rewrite bv_and_unsigned, low32_unsigned.
  rewrite Z_to_bv_small by (change (bv_modulus 32) with (2^32)%Z; lia).
  change 31%Z with (Z.ones 5).
  rewrite Z.land_ones by lia.
  rewrite bv_wrap32_mod.
  symmetry. apply Znumtheory.Zmod_div_mod; [lia|lia|].
  exists (2^27)%Z. reflexivity.
Qed.

(** sign extension of a 32-bit result, at the unsigned level *)
Lemma sext32_unsigned : forall v : bv 32,
  bv_unsigned (sext 64 v) = bv_wrap 64 (bv_swrap 32 (bv_unsigned v)).
Proof.
  intro v. unfold sext. rewrite bv_sign_extend_unsigned. reflexivity.
Qed.

Lemma w_addiw : forall (a : word) (imm : bv 12),
  sext 64 (alu32 ALU_ADD (low32 a) (sext 32 imm)) = v_addiw a (bv_signed imm).
Proof.
  intros. apply bv_eq. unfold v_addiw.
  rewrite sext32_unsigned, Z_to_bv_unsigned. f_equal.
  change (alu32 ALU_ADD (low32 a) (sext 32 imm)) with (low32 a + sext 32 imm).
  rewrite bv_add_unsigned, low32_unsigned.
  unfold sext. rewrite bv_sign_extend_unsigned.
  rewrite bv_swrap_wrap', bv_swrap_add_idemp_l, bv_swrap_add_idemp_r.
  reflexivity.
Qed.

Lemma w_slliw : forall (a : word) (s : bv 5),
  sext 64 (alu32 ALU_SLL (low32 a) (zext 32 s)) = v_slliw a (bv_unsigned s).
Proof.
  intros. apply bv_eq. unfold v_slliw.
  rewrite sext32_unsigned, Z_to_bv_unsigned. f_equal.
  change (alu32 ALU_SLL (low32 a) (zext 32 s))
    with (low32 a ≪ bv_and (zext 32 s) (Z_to_bv 32 31)).
  rewrite bv_shiftl_unsigned, shamt5_mask, low32_unsigned.
  rewrite bv_swrap_wrap'.
  apply bv_swrap_congr.
  rewrite !Z.shiftl_mul_pow2 by apply u5_range.
  rewrite !bv_wrap32_mod.
  apply Z.mul_mod_idemp_l. lia.
Qed.

Lemma w_srliw : forall (a : word) (s : bv 5),
  sext 64 (alu32 ALU_SRL (low32 a) (zext 32 s)) = v_srliw a (bv_unsigned s).
Proof.
  intros. apply bv_eq. unfold v_srliw.
  rewrite sext32_unsigned, Z_to_bv_unsigned. f_equal.
  change (alu32 ALU_SRL (low32 a) (zext 32 s))
    with (low32 a ≫ bv_and (zext 32 s) (Z_to_bv 32 31)).
  rewrite bv_shiftr_unsigned, shamt5_mask, low32_unsigned.
  reflexivity.
Qed.

Lemma w_sraiw : forall (a : word) (s : bv 5),
  sext 64 (alu32 ALU_SRA (low32 a) (zext 32 s)) = v_sraiw a (bv_unsigned s).
Proof.
  intros. apply bv_eq. unfold v_sraiw.
  rewrite sext32_unsigned, Z_to_bv_unsigned. f_equal.
  change (alu32 ALU_SRA (low32 a) (zext 32 s))
    with (bv_ashiftr (low32 a) (bv_and (zext 32 s) (Z_to_bv 32 31))).
  rewrite bv_ashiftr_unsigned, shamt5_mask, low32_signed.
  rewrite bv_swrap_wrap'. reflexivity.
Qed.

Lemma w_addw : forall a b : word,
  sext 64 (alu32 ALU_ADD (low32 a) (low32 b)) = v_addw a b.
Proof.
  intros. apply bv_eq. unfold v_addw.
  rewrite sext32_unsigned, Z_to_bv_unsigned. f_equal.
  change (alu32 ALU_ADD (low32 a) (low32 b)) with (low32 a + low32 b).
  rewrite bv_add_unsigned, !low32_unsigned.
  rewrite bv_swrap_wrap', bv_swrap_add_idemp_l, bv_swrap_add_idemp_r.
  reflexivity.
Qed.

Lemma w_subw : forall a b : word,
  sext 64 (alu32 ALU_SUB (low32 a) (low32 b)) = v_subw a b.
Proof.
  intros. apply bv_eq. unfold v_subw.
  rewrite sext32_unsigned, Z_to_bv_unsigned. f_equal.
  change (alu32 ALU_SUB (low32 a) (low32 b)) with (low32 a - low32 b).
  rewrite bv_sub_unsigned, !low32_unsigned.
  rewrite bv_swrap_wrap'.
  apply bv_swrap_congr.
  rewrite !bv_wrap32_mod.
  rewrite Zminus_mod_idemp_l, Zminus_mod_idemp_r.
  reflexivity.
Qed.

Lemma w_sllw : forall a b : word,
  sext 64 (alu32 ALU_SLL (low32 a) (low32 b)) = v_sllw a b.
Proof.
  intros. apply bv_eq. unfold v_sllw.
  rewrite sext32_unsigned, Z_to_bv_unsigned. f_equal.
  change (alu32 ALU_SLL (low32 a) (low32 b))
    with (low32 a ≪ bv_and (low32 b) (Z_to_bv 32 31)).
  rewrite bv_shiftl_unsigned, regamt32_mask, low32_unsigned.
  rewrite bv_swrap_wrap'.
  apply bv_swrap_congr.
  pose proof (Z.mod_pos_bound (bv_unsigned b) 32 ltac:(lia)).
  rewrite !Z.shiftl_mul_pow2 by lia.
  rewrite !bv_wrap32_mod.
  apply Z.mul_mod_idemp_l. lia.
Qed.

Lemma w_srlw : forall a b : word,
  sext 64 (alu32 ALU_SRL (low32 a) (low32 b)) = v_srlw a b.
Proof.
  intros. apply bv_eq. unfold v_srlw.
  rewrite sext32_unsigned, Z_to_bv_unsigned. f_equal.
  change (alu32 ALU_SRL (low32 a) (low32 b))
    with (low32 a ≫ bv_and (low32 b) (Z_to_bv 32 31)).
  rewrite bv_shiftr_unsigned, regamt32_mask, low32_unsigned.
  reflexivity.
Qed.

Lemma w_sraw : forall a b : word,
  sext 64 (alu32 ALU_SRA (low32 a) (low32 b)) = v_sraw a b.
Proof.
  intros. apply bv_eq. unfold v_sraw.
  rewrite sext32_unsigned, Z_to_bv_unsigned. f_equal.
  change (alu32 ALU_SRA (low32 a) (low32 b))
    with (bv_ashiftr (low32 a) (bv_and (low32 b) (Z_to_bv 32 31))).
  rewrite bv_ashiftr_unsigned, regamt32_mask, low32_signed.
  rewrite bv_swrap_wrap'. reflexivity.
Qed.

(* ================================================================= *)
(* M-extension bridges                                               *)
(* ================================================================= *)

Lemma m_mul : forall a b : word, mul_div M_MUL a b = v_mul a b.
Proof. reflexivity. Qed.

Lemma m_mulh : forall a b : word, mul_div M_MULH a b = v_mulh a b.
Proof. reflexivity. Qed.

Lemma m_mulhsu : forall a b : word, mul_div M_MULHSU a b = v_mulhsu a b.
Proof. reflexivity. Qed.

Lemma m_mulhu : forall a b : word, mul_div M_MULHU a b = v_mulhu a b.
Proof. reflexivity. Qed.

Lemma m_div : forall a b : word, mul_div M_DIV a b = v_div a b.
Proof. reflexivity. Qed.

Lemma m_rem : forall a b : word, mul_div M_REM a b = v_rem a b.
Proof. reflexivity. Qed.

Lemma w_mulw : forall a b : word,
  sext 64 (mul_div M_MUL (low32 a) (low32 b)) = v_mulw a b.
Proof.
  intros. apply bv_eq. unfold v_mulw.
  rewrite sext32_unsigned, Z_to_bv_unsigned. f_equal.
  change (mul_div M_MUL (low32 a) (low32 b)) with (low32 a * low32 b).
  rewrite bv_mul_unsigned, !low32_unsigned.
  rewrite bv_swrap_wrap'.
  apply bv_swrap_congr.
  rewrite !bv_wrap32_mod.
  rewrite Z.mul_mod_idemp_l, Z.mul_mod_idemp_r by lia.
  reflexivity.
Qed.

(** the div0 scrutinee of the 32-bit division family *)
Lemma div0_32 : forall b : word,
  (bv_unsigned (low32 b) =? 0)%Z = (bv_wrap 32 (bv_unsigned b) =? 0)%Z.
Proof. intro b. rewrite low32_unsigned. reflexivity. Qed.

Lemma w_divw : forall a b : word,
  sext 64 (mul_div M_DIV (low32 a) (low32 b)) = v_divw a b.
Proof.
  intros. unfold mul_div, v_divw.
  rewrite div0_32.
  destruct (bv_wrap 32 (bv_unsigned b) =? 0)%Z.
  - apply bv_eq. reflexivity.
  - apply bv_eq. rewrite sext32_unsigned, Z_to_bv_unsigned. f_equal.
    rewrite bv_quots_unsigned, bv_swrap_wrap', !low32_signed.
    reflexivity.
Qed.

Lemma w_remw : forall a b : word,
  sext 64 (mul_div M_REM (low32 a) (low32 b)) = v_remw a b.
Proof.
  intros. unfold mul_div, v_remw.
  rewrite div0_32.
  destruct (bv_wrap 32 (bv_unsigned b) =? 0)%Z.
  - apply bv_eq. rewrite sext32_unsigned, Z_to_bv_unsigned, low32_unsigned.
    rewrite bv_swrap_wrap'. reflexivity.
  - apply bv_eq. rewrite sext32_unsigned, Z_to_bv_unsigned. f_equal.
    rewrite bv_rems_unsigned, bv_swrap_wrap', !low32_signed.
    reflexivity.
Qed.

Lemma w_divuw : forall a b : word,
  sext 64 (mul_div M_DIVU (low32 a) (low32 b)) = v_divuw a b.
Proof.
  intros. unfold mul_div, v_divuw.
  rewrite div0_32.
  destruct (bv_wrap 32 (bv_unsigned b) =? 0)%Z.
  - apply bv_eq. reflexivity.
  - apply bv_eq. rewrite sext32_unsigned, Z_to_bv_unsigned.
    f_equal; rewrite ?bv_divu_unsigned, ?low32_unsigned; reflexivity.
Qed.

Lemma w_remuw : forall a b : word,
  sext 64 (mul_div M_REMU (low32 a) (low32 b)) = v_remuw a b.
Proof.
  intros. unfold mul_div, v_remuw.
  rewrite div0_32.
  destruct (bv_wrap 32 (bv_unsigned b) =? 0)%Z.
  - apply bv_eq. rewrite sext32_unsigned, Z_to_bv_unsigned, low32_unsigned.
    rewrite bv_swrap_wrap'. reflexivity.
  - apply bv_eq. rewrite sext32_unsigned, Z_to_bv_unsigned.
    f_equal; rewrite ?bv_modu_unsigned, ?low32_unsigned; reflexivity.
Qed.

(* ================================================================= *)
(* Upper-immediate and jalr bridges                                  *)
(* ================================================================= *)

Lemma bv_swrap_hi : forall n z, n <> 0%N ->
  (bv_half_modulus n <= z)%Z -> (z < bv_modulus n)%Z ->
  bv_swrap n z = (z - bv_modulus n)%Z.
Proof.
  intros n z Hn Hlo Hhi. unfold bv_swrap, bv_wrap.
  pose proof (bv_half_modulus_twice n Hn) as Htw.
  pose proof (bv_modulus_pos n) as Hpos.
  replace (z + bv_half_modulus n)%Z
    with ((z + bv_half_modulus n - bv_modulus n) + 1 * bv_modulus n)%Z by lia.
  rewrite Z_mod_plus_full.
  rewrite Z.mod_small by lia.
  lia.
Qed.

Lemma b_lui : forall imm : bv 20,
  sext 64 (bv_concat 32 imm (Z_to_bv 12 0)) = v_lui (Z.shiftl (bv_signed imm) 12).
Proof.
  intros imm. apply bv_eq. unfold v_lui.
  rewrite sext32_unsigned, Z_to_bv_unsigned. f_equal.
  rewrite bv_concat_unsigned by reflexivity.
  rewrite (Z_to_bv_small 12 0) by (change (bv_modulus 12) with (2^12)%Z; lia).
  rewrite Z.lor_0_r.
  unfold bv_signed.
  pose proof (bv_unsigned_in_range _ imm) as Hr.
  change (bv_modulus 20) with (2^20)%Z in Hr.
  rewrite !Z.shiftl_mul_pow2 by lia.
  change (Z.of_N 12) with 12%Z.
  destruct (Z.lt_ge_cases (bv_unsigned imm) (2^19)) as [Hlt|Hge].
  - rewrite (bv_swrap_small 32)
      by (change (bv_half_modulus 32) with (2^31)%Z; lia).
    rewrite (bv_swrap_small 20)
      by (change (bv_half_modulus 20) with (2^19)%Z; lia).
    reflexivity.
  - rewrite (bv_swrap_hi 32)
      by first [discriminate
               |change (bv_half_modulus 32) with (2^31)%Z;
                change (bv_modulus 32) with (2^32)%Z; lia].
    rewrite (bv_swrap_hi 20)
      by first [discriminate
               |change (bv_half_modulus 20) with (2^19)%Z;
                change (bv_modulus 20) with (2^20)%Z; lia].
    change (bv_modulus 32) with (2^32)%Z.
    change (bv_modulus 20) with (2^20)%Z.
    lia.
Qed.

Lemma b_auipc : forall (p : word) (imm : bv 20),
  p + sext 64 (bv_concat 32 imm (Z_to_bv 12 0)) = v_auipc p (Z.shiftl (bv_signed imm) 12).
Proof.
  intros. rewrite b_lui. apply bv_eq. unfold v_lui, v_auipc.
  rewrite bv_add_unsigned, !Z_to_bv_unsigned.
  rewrite bv_wrap_add_idemp_r. f_equal. lia.
Qed.

Lemma Z_land_m2_wrap : forall z,
  Z.land (bv_wrap 64 z) (bv_wrap 64 (-2)) = bv_wrap 64 (Z.land z (-2)).
Proof.
  intro z. rewrite !bv_wrap64_mod.
  apply Z.bits_inj'. intros k Hk.
  rewrite Z.land_spec.
  destruct (Z.lt_ge_cases k 64) as [Hlt|Hge].
  - rewrite !Z.mod_pow2_bits_low by lia.
    rewrite Z.land_spec. reflexivity.
  - rewrite !Z.mod_pow2_bits_high by lia.
    apply andb_false_r.
Qed.

Lemma b_jalr : forall (a : word) (imm : bv 12),
  bv_and (a + sext 64 imm) (bv_not (Z_to_bv 64 1)) = jalr_tgt a (bv_signed imm).
Proof.
  intros. rewrite b_addsext. apply bv_eq.
  unfold jalr_tgt, jalr_tgtZ, v_addi.
  rewrite bv_and_unsigned, bv_not_unsigned, !Z_to_bv_unsigned.
  change (bv_wrap 64 1) with 1%Z.
  change (Z.lnot 1) with (-2)%Z.
  apply Z_land_m2_wrap.
Qed.

(* ================================================================= *)
(* Step pipeline tactic                                              *)
(* ================================================================= *)
End WithFP1.

Ltac step_pipeline Hfetch Hecall Hdecode :=
  unfold RiscvSemantics.step, RiscvSemantics.step_accesses;
  cbn [ms_pc ms_pc_val mkst];
  rewrite Hfetch;
  cbv beta iota;
  unfold RiscvSemantics.drop_access_report,
    RiscvSemantics.decode_exec_accesses;
  rewrite Hecall;
  cbv beta iota;
  rewrite Hdecode;
  cbv beta iota zeta delta
    [RiscvSemantics.interp_eff_accesses
     RiscvSemantics.width_bytes RiscvSemantics.width_bytesZ
     Sem.exec Sem.load_val Sem.store_val
     Sem.rget Sem.rset Sem.with_regs Sem.with_pc Sem.with_resv
     Sem.inval_resv Sem.w0 Sem.w1
     Sem.c_regs Sem.c_fregs Sem.c_pc Sem.c_fcsr Sem.c_resv
     ms_regs ms_pc_val ms_svc_pending ms_resv ms_mem ms_rom mkst];
  rewrite ?bv_eqb0_is_x0.

Section WithFP2.
Context {fx : FPState}.

(* A probe for the pipeline: OpImm, generic in the aluop. *)
Lemma step_opimm_gen : forall segs regs pc mem rom w op rd rs (imm : bv 12),
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (OpImm op rd rs imm, 4%Z) ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (if bv_eqb rd 0 then regs
                   else regupd regs rd (alu64 op (getr regs rs) (sext 64 imm)))
                  (v_addi pc 4) mem rom).
Proof.
  intros segs regs pc mem rom w op rd rs imm Hfetch Hecall Hdecode.
  step_pipeline Hfetch Hecall Hdecode.
  unfold getr; rewrite ?bv_eqb0_is_x0.
  destruct (is_x0 rs); cbv beta iota;
    destruct (is_x0 rd); cbv beta iota;
    rewrite ?b_npc4; reflexivity.
Qed.

Lemma step_shiftimm_gen : forall segs regs pc mem rom w op rd rs (sh : bv 6),
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (ShiftImm op rd rs sh, 4%Z) ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (if bv_eqb rd 0 then regs
                   else regupd regs rd (alu64 op (getr regs rs) (zext 64 sh)))
                  (v_addi pc 4) mem rom).
Proof.
  intros segs regs pc mem rom w op rd rs sh Hfetch Hecall Hdecode.
  step_pipeline Hfetch Hecall Hdecode.
  unfold getr; rewrite ?bv_eqb0_is_x0.
  destruct (is_x0 rs); cbv beta iota;
    destruct (is_x0 rd); cbv beta iota;
    rewrite ?b_npc4; reflexivity.
Qed.

Lemma step_op_gen : forall segs regs pc mem rom w op rd rs1 rs2,
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Op op rd rs1 rs2, 4%Z) ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (if bv_eqb rd 0 then regs
                   else regupd regs rd (alu64 op (getr regs rs1) (getr regs rs2)))
                  (v_addi pc 4) mem rom).
Proof.
  ltac2:(KReplay.run1 (kr_t_PropExec ()) [] "p%1p%2p%3p'2g0000g000PO1g001Og002;S10g002YS11g003>S12g003cS13O1O1O1S14g004HS15Q10Q12Q12Q12Q12Q12Q12Q13O1O1S16O1S17O1O1S18O1O1S19O1S1:O2S1;Q1:Q1:g004kS1<Q15Q10Q17O1O1O1pB1000S1=Q1=Q15Q10Q18O1O1S1>g005MQ15Q14O1S1?Q1?Q1?g0069S1@Q1<Q1>O1S1Ag006SS1Bf9f7O2g007US1CQ1>f4O2O3Q1@g0087S1Dg008WS1Ef5O1g009WS1FO3Q1@Q1<g00:7S1Gg00:WS1Hg00;CS1IO2S1JO1S1Kg00;aS1Lf6O1Q1CQ1Jg00<RS1MQ1HQ1Ig00=2S1Nf5f4f3f2O4g00=^S1OQ16O1S1PO4O2O3g00><S1QQ1AQ1CQ1>f7O2Q1AQ1@g00>ZS1Rg00?bS1SO1g00@iS1TQ1SQ1<Q1>Q1Rg00B3S1UQ1SO1O1S1Vf0g00C:S1Wf>g00DFS1Xp,2fxf=f<f;f:O5f0O3S1YQ1<Q1>Q1Vg00EjS1Zf=g00FoS1[Q1Xp,2fxf<f;f:f9O5S1\O1S1]f;O3Q1YQ1<Q1>Q1Vg00GmS1^f=Q1]f;O3Q1YQ1RQ1SQ1Vg00I3S1_f=Q1]f;O3g00J8S1`Q1UQ1SO1g00K@S1aQ1Sf0g00LGS1bg00LgS1cO1O3O2S1dg00MlS1eQ1UQ1SO1O1S1fg00O4S1gQ1UQ1SO1O1S1hi201xi213st'n1011200003101210000i221wn10112000021012200n10112000021012201n10112000021012201O2Q1`Q1SQ1Xp,2fxQ1DQ1;g00P<S1iQ14f6g00PiS1jQ14g00QLS1kg00QjS1lO3S1mO3f<g00RFS1nf<f6g00SlS1of7g00TTS1pf<f5O2Q1pf<f4O2O3O3S1qn0100000020000g00V8S1rf;Q1PO2S1sf:f9O5O2S1tO3i231opB0123Q1QQ1DQ1FQ1DQ1@Q1RQ1SO1Q1RQ1UQ1SO1Q1RQ1SO1Q1DQ1Vf0Q1`Q1UQ1SO1Q1aQ1Sg00W^S1ug00XeS1vQ1\O1g00YdS1wQ1\O1g00ZdS1xQ1\O1Q1CQ1:g00[eQ1\Q1jQ14Q1OQ11Q17O1O1Q1lO3O2O2g00\cS1yQ1\O1g00]bS1zQ1\O1Q1]g00^aS1{Q1\O1O8Q1bQ1cO1O3O2Q1<Q1JQ1VQ1Lf8O1Q1GQ1HQ1IQ1Vf0Q1RQ1UQ1Gg00__S1|Q1=O2S1}O1S1~Q1Vg00`HS20f@g00aSS21g00b:S22Q19f0O2S23f1g00b`S24Q1vQ1Xp,2fxf?f>f=f<O5S25O1Q1wQ25O1Q1xQ25O1Q1zQ25O1Q1yQ25O1O5O3Q1[Q25O1O3Q1GQ1|Q1=Q1Vg00cIS26Q1}f0O2S27Q1`Q1UQ1SO1Q1aQ1SQ1ug00dMS28f1O1g00e6S29f1O1g00e`S2:f1O1g00fGQ1:O1S2;g00fiS2<f1O1g00gRS2=f1O1f0Q1{Q1Xp,2fxfBfAf@f?O5O1O8g00h;S2>Q1}f2O2S2?O3O2i241ci252m'n2001120000121124125Q1fQ1hi266reportn1011200003111260000i271pi281ii293iszn2001127000121128129S2@Q1DQ1Vg00iBS2Af8O1Q1fQ1hn0100000020000S2Bn10112000021112700n0100000020101Q1`Q1SQ26Q1Sf0O2O2S2CQ1eQ1SO1Q1gQ1SO1i2:1rn10112:0003101260000Q1tO3i2;1bpB012;Q1QQ1KQ1CQ1JQ1MQ1HQ1IQ1Nf6f5f4f3O4S2DQ1PO4O2Q1KQ1@Q1RQ1SO1Q1RQ1UQ1SO1Q1RQ1SO1Q1<Q1JQ1Vf0Q2@Q2Bn10112000021112700Q2CQ1eQ1SO1Q1gQ1SO1n10112:0003101260000Q1tO3pB0123Q1QQ1Dg00j;S2Ef5O1Q1DQ1@Q1RQ1SO1Q1RQ1UQ1SO1Q1RQ1SO1Q1GQ1|Q1=Q1VQ26Q1}Q1aQ1}Q1MQ1|Q1=Q1DQ1|Q2Ef6O1Q24f<Q1wQ1uf<g00jcS2Fp,2fxO1f;Q2;Q2;g00lJS2Gp,2fxO1f:f9O8S2HO1S2Ig00n0S2JQ19f;Q22Q19Q1PO2S2KO3S2LQ1zQ2HO1S2MQ2;O5S2NQ24g00nUS2OQ14Q1:f6Q1of7Q1DQ1:Q2Ef5O1Q22Q19Q1kO2S2Pg00oES2Qf<f5O2S2Rn0100000020000S2SQ1DQ1:Q2Ef4O1Q2PQ2Qf<f4O2S2Tn0100000020000S2UO3f<O5Q2IQ2LQ2MQ2;O5n0100000020101f:O4Q1bQ1cO1O3O2Q1`Q1UQ1SO1Q1aQ1SQ1uQ1|Q1;f1f4i2<6c_regsi2=7c_fregsi2>4c_pci2?6c_fcsri2@6c_resvn0112400015012<12=12>12?12@S2VQ1|Q1;f1f3n0112400015012<12=12>12?12@S2WQ1|Q1:f1f2n0112400015012<12=12>12?12@S2XQ2;Q1|Q1<Q1:O1f1f0n0112400015012<12=12>12?12@S2YQ1|Q1>f1f1n0112400015012<12=12>12?12@S2Zf0f;O8S2[Q2>Q1}Q1aQ1}Q1MQ1|Q1=Q1DQ1|Q2Ef8O1Q24f>Q1wQ1uf>Q2Fp,2fxO1f=Q2;Q2;Q2Gp,2fxO1f<f;O8S2\O1S2]Q2JQ19f=Q2KO3S2^Q1zQ2\O1S2_Q2;O5S2`Q24Q2OQ14Q1:f8Q1of9Q1DQ1:Q2Ef7O1Q2PQ2Qf>f7O2S2an0100000020000Q1DQ1:Q2Ef6O1Q2PQ2Qf>f6O2S2bn0100000020000S2cO3f>O5Q2]Q2^Q2_Q2;O5n0100000020101f<O4Q1bQ1cO1O3O2O3O2n2001120000121124125Q2CQ1eQ1SO1Q1gQ1SO1n10112:0003101260000S2dQ1`Q1SQ1uQ1DQ1;f0f<Q1qn0100000020000Q2Fp,2fxO1Q1sQ2;Q2;Q2Gp,2fxO1f:f9O8O2O3pB012;Q1QQ1DQ2Ef4O1Q1DQ1@Q1RQ1SO1Q2dQ1`Q1SQ1uQ1DQ1;Q2Ef6O1f<Q1nf<f6Q1of7Q1DQ1:f0Q2PQ2Rn0100000020000Q1DQ1:Q1iQ14f4Q1mO3S2eQ2PQ2Tn0100000020000O3O3n0100000020001Q2Fp,2fxO1Q1sQ2;Q2;Q2Gp,2fxO1f:f9O8O2O3pB012;Q1QQ1DQ2Ef3O1Q1DQ1@Q1RQ1SO1Q2dQ1`Q1SQ1uQ1DQ1;Q2Ef6O1f<Q1nf<f6Q1of7Q2SQ1DQ1:f0Q2PQ2Tn0100000020000O3O3n0100000020001Q2Fp,2fxO1Q1sQ2;Q2;Q2Gp,2fxO1f:f9O8O2O3pB012;Q2Ef4O1Q1DQ1DQ1@Q1RQ1SO1Q1RQ1UQ1SO1Q1RQ1SO1Q1GQ1|Q1=Q1VQ26Q1}Q1aQ1}Q1MQ1|Q1=Q1DQ1|Q2Ef7O1Q24f=Q1wQ1uf=Q2Fp,2fxO1f<Q2;Q2;Q2Gp,2fxO1f;f:O8S2fO1S2gQ2JQ19f<Q2KO3S2hQ1zQ2fO1S2iQ2;O5S2jQ24Q2OQ14Q1:f7Q1of8Q1DQ1:f0Q2PQ2Qf=f6O2S2kn0100000020000Q1DQ1:Q2Ef5O1Q2PQ2Qf=f5O2S2ln0100000020000S2mO3S2nf=O5Q2gQ2hQ2iQ2;O5n0100000020101f;O4Q1bQ1cO1O3O2Q1`Q1UQ1SO1Q1aQ1SQ1uQ2VQ2WQ2XQ2;Q2YQ2Zf0f<O8S2oQ2>Q1}Q1aQ1}Q1MQ1|Q1=Q1DQ1|Q2Ef9O1Q24f?Q1wQ1uf?Q2Fp,2fxO1f>Q2;Q2;Q2Gp,2fxO1f=f<O8S2pO1S2qQ2JQ19f>Q2KO3S2rQ1zQ2pO1S2sQ2;O5S2tQ24Q2OQ14Q1:f9Q1of:Q1DQ1:f2Q2PQ2Qf?f8O2S2un0100000020000Q1DQ1:Q2Ef7O1Q2PQ2Qf?f7O2S2vn0100000020000O3f?O5Q2qQ2rQ2sQ2;O5n0100000020101f=O4Q1bQ1cO1O3O2O3O2n2001120000121124125Q2CQ1eQ1SO1Q1gQ1SO1n10112:0003101260000Q1`Q1SQ1uQ1DQ1;Q2Ef7O1f=Q1nf=f7Q2nO3n0100000020001Q2Fp,2fxO1Q1rf<Q1PO2S2wQ2;Q2;Q2Gp,2fxO1f;f:O8O2O3f0Q2Ef4O1Q1DQ1DQ1@Q1RQ1SO1Q1RQ1UQ1SO1Q1RQ1SO1Q1GQ1|Q1=Q1VQ26Q1}Q1aQ1}Q1MQ1|Q1=Q1DQ1|Q2Ef8O1Q2`Q24Q2OQ14Q1:f8Q1of9Q2PQ1DQ1:f0Q2PQ2bn0100000020000S2xO3S2yf>O5Q2]Q2^Q2_Q2;O5n0100000020101f<O4Q1bQ1cO1O3O2Q1`Q1UQ1SO1Q1aQ1SQ1uQ2VQ2WQ2XQ2;Q2YQ2Zf0f=O8S2zQ2>Q1}Q1aQ1}Q1MQ1|Q1=Q1DQ1|Q2Ef:O1Q24f@Q1wQ1uf@Q2Fp,2fxO1f?Q2;Q2;Q2Gp,2fxO1f>f=O8S2{O1S2|Q2JQ19f?Q2KO3S2}Q1zQ2{O1S2~Q2;O5S30Q24Q2OQ14Q1:f:Q1of;Q2PQ1DQ1:f2Q2PQ2Qf@f8O2S31n0100000020000S32O3f@O5Q2|Q2}Q2~Q2;O5n0100000020101f>O4Q1bQ1cO1O3O2O3O2n2001120000121124125Q2CQ1eQ1SO1Q1gQ1SO1n10112:0003101260000Q1`Q1SQ1uQ1DQ1;Q2Ef8O1f>Q1nf>f8Q2yO3n0100000020001Q2Fp,2fxO1Q1rf=Q1PO2S33Q2;Q2;Q2Gp,2fxO1f<f;O8O2O3f0Q2Ef7O1Q1DQ1DQ1@Q1RQ1SO1Q1RQ1UQ1SO1Q1RQ1SO1Q1GQ1|Q1=Q1VQ26Q1}Q1aQ1}Q1MQ1|Q1=Q1DQ1|f0Q2tQ24Q2OQ14Q1:f9Q1of:Q2PQ2PO3S34f?O5S35Q2qQ2rQ2sQ2;O5S36n0100000020101f=O4Q1bQ1cO1O3O2Q1`Q1UQ1SO1Q1aQ1SQ1uQ2VQ2WQ2XQ2;Q2YQ2Zf0f>O8S37Q2>Q1}Q1aQ1}Q1MQ1|Q1=Q1DQ1|f2Q24fAQ1wQ1ufAQ2Fp,2fxO1f@Q2;Q2;Q2Gp,2fxO1f?f>O8S38O1S39Q2JQ19f@Q2KO3S3:Q1zQ38O1S3;Q2;O5S3<Q24Q2OQ14Q1:f;Q1of<Q2PQ2PO3fAO5S3=Q39Q3:Q3;Q2;O5n0100000020101f?O4Q1bQ1cO1O3O2O3O2n2001120000121124125Q2CQ1eQ1SO1Q1gQ1SO1n10112:0003101260000Q1`Q1SQ1uQ1DQ1;f0f?Q1nf?f9Q34O3S3>n0100000020000Q2Fp,2fxO1Q1rf>Q1PO2S3?Q2;Q2;Q2Gp,2fxO1f=f<O8O2O3f0Q1QQ1:Q33Q1:Q1@Q1RQ1SO1Q1RQ1UQ1SO1Q1RQ1SO1Q1GQ1|Q1=Q1VQ26Q1}Q1aQ1}Q1MQ1|Q1=Q24f?Q2qf0Q2sQ2;O5f=O4Q1bQ1cO1O3O2Q1`Q1UQ1SO1Q1aQ1SQ37Q2>Q1}Q1aQ1}Q1MQ1|Q1=Q24fAQ39f2Q3;Q2;O5f?O4Q1bQ1cO1O3O2O3O2n2001120000121124125Q2CQ1eQ1SO1Q1gQ1SO1n10112:0003101260000Q1`Q1SQ1uf?Q2Fp,2fxO1Q3?Q2;Q2;Q2Gp,2fxO1f=f<O8O2O3pB012;g00ooS3@Q1RQ1SO1Q1`Q1SQ1uf>Q2Fp,2fxO1Q33Q2;Q2;Q2Gp,2fxO1f<f;O8O2S3AO2Q2^g010IS3Bf=O1O6Q1@Q1RQ1SO1Q1RQ1UQ1SO1Q1RQ1SO1Q1GQ1|Q1=Q1VQ26Q1}Q1aQ1}Q1MQ1|Q1=Q2`f<O4Q1bQ1cO1O3O2Q1`Q1UQ1SO1Q1aQ1SQ2zQ2>Q1}Q1aQ1}Q1MQ1|Q1=Q30f>O4Q1bQ1cO1O3O2O3O2n2001120000121124125Q2CQ1eQ1SO1Q1gQ1SO1n10112:0003101260000Q3AO3eS3CQ1QQ1:Q33Q1:Q1@Q1RQ1SO1Q1RQ1UQ1SO1Q1RQ1SO1Q1GQ1|Q1=Q1VQ26Q1}Q1aQ1}Q1MQ1|Q1=Q24Q35Q2qf0Q2sQ2;O5f=O4Q1bQ1cO1O3O2Q1`Q1UQ1SO1Q1aQ1SQ37Q2>Q1}Q1aQ1}Q1MQ1|Q1=Q24Q3=Q39f2Q3;Q2;O5f?O4Q1bQ1cO1O3O2O3O2n2001120000121124125Q2CQ1eQ1SO1Q1gQ1SO1n10112:0003101260000Q1`Q1SQ1uQ3>Q2Fp,2fxO1Q3?Q2;Q2;Q2Gp,2fxO1f=f<O8O2O3pB012;Q3@Q1RQ1SO1Q1`Q1SQ1uQ1nf>f8Q1of9Q2PQ2PO3S3DO3Q2Fp,2fxO1Q33Q2;Q2;Q2Gp,2fxO1f<f;O8O2S3EO2Q2^Q3Bf=O1O6Q1@Q1RQ1SO1Q1RQ1UQ1SO1Q1RQ1SO1Q1GQ1|Q1=Q1VQ26Q1}Q1aQ1}Q1MQ1|Q1=Q24Q2OQ14Q1:f8Q3Df>O5Q2]Q2^Q2_Q2;O5f<O4Q1bQ1cO1O3O2Q1`Q1UQ1SO1Q1aQ1SQ2zQ2>Q1}Q1aQ1}Q1MQ1|Q1=Q24Q2OQ14Q1:f:Q1of;Q2PQ2PO3f@O5Q2|Q2}Q2~Q2;O5f>O4Q1bQ1cO1O3O2O3O2n2001120000121124125Q2CQ1eQ1SO1Q1gQ1SO1n10112:0003101260000Q3EO3en0112;01020101pB212;Q1@Q1RQ1SO1Q1RQ1UQ1SO1Q1RQ1SO1Q1GQ1|Q1=Q1VQ26Q1}Q1aQ1}Q1MQ1|Q1=Q1DQ1|Q2Ef7O1Q2jQ24Q2OQ14Q1:f7Q1of8Q2PQ2PO3S3Ff=O5Q2gQ2hQ2iQ2;O5n0100000020101f;O4Q1bQ1cO1O3O2Q1`Q1UQ1SO1Q1aQ1SQ2oQ2>Q1}Q1aQ1}Q1MQ1|Q1=Q1DQ1|Q2Ef9O1Q2tQ36n0100000020101f=O4Q1bQ1cO1O3O2O3O2n2001120000121124125Q2CQ1eQ1SO1Q1gQ1SO1n10112:0003101260000Q1`Q1SQ1uQ1DQ1;Q2Ef7O1f=Q1nf=f7Q3FO3n0100000020000Q2Fp,2fxO1Q2wQ2;Q2;Q2Gp,2fxO1f;f:O8O2O3eQ2Ef7O1Q1DQ1DQ1@Q1RQ1SO1Q1RQ1UQ1SO1Q1RQ1SO1Q1GQ1|Q1=Q1VQ26Q1}Q1aQ1}Q1MQ1|Q1=Q1DQ1|f0Q2tQ24Q2OQ14Q1:f9Q1of:Q2PQ2vO3S3Gf?O5S3HQ2qQ2rQ2sQ2;O5S3In0100000020101f=O4Q1bQ1cO1O3O2Q1`Q1UQ1SO1Q1aQ1SQ37Q2>Q1}Q1aQ1}Q1MQ1|Q1=Q1DQ1|f2Q3<Q24Q2OQ14Q1:f;Q1of<Q2PQ2QfAf9O2S3JO3fAO5S3KQ39Q3:Q3;Q2;O5n0100000020101f?O4Q1bQ1cO1O3O2O3O2n2001120000121124125Q2CQ1eQ1SO1Q1gQ1SO1n10112:0003101260000Q1`Q1SQ1uQ1DQ1;f0f?Q1nf?f9Q3GO3S3Ln0100000020000Q2Fp,2fxO1Q3?Q2;Q2;Q2Gp,2fxO1f=f<O8O2O3f0Q3CQ1QQ1:Q33Q1:Q1@Q1RQ1SO1Q1RQ1UQ1SO1Q1RQ1SO1Q1GQ1|Q1=Q1VQ26Q1}Q1aQ1}Q1MQ1|Q1=Q24Q3HQ2qf0Q2sQ2;O5f=O4Q1bQ1cO1O3O2Q1`Q1UQ1SO1Q1aQ1SQ37Q2>Q1}Q1aQ1}Q1MQ1|Q1=Q24Q3KQ39f2Q3;Q2;O5f?O4Q1bQ1cO1O3O2O3O2n2001120000121124125Q2CQ1eQ1SO1Q1gQ1SO1n10112:0003101260000Q1`Q1SQ1uQ3LQ2Fp,2fxO1Q3?Q2;Q2;Q2Gp,2fxO1f=f<O8O2O3pB012;Q3@Q1RQ1SO1Q1`Q1SQ1uQ1nf>f8Q1of9Q2PQ2bO3S3MO3Q2Fp,2fxO1Q33Q2;Q2;Q2Gp,2fxO1f<f;O8O2S3NO2Q2^Q3Bf=O1O6Q1@Q1RQ1SO1Q1RQ1UQ1SO1Q1RQ1SO1Q1GQ1|Q1=Q1VQ26Q1}Q1aQ1}Q1MQ1|Q1=Q24Q2OQ14Q1:f8Q3Mf>O5Q2]Q2^Q2_Q2;O5f<O4Q1bQ1cO1O3O2Q1`Q1UQ1SO1Q1aQ1SQ2zQ2>Q1}Q1aQ1}Q1MQ1|Q1=Q24Q2OQ14Q1:f:Q1of;Q2PQ31O3f@O5Q2|Q2}Q2~Q2;O5f>O4Q1bQ1cO1O3O2O3O2n2001120000121124125Q2CQ1eQ1SO1Q1gQ1SO1n10112:0003101260000Q3NO3en0112;01020101pB212;Q1@Q1RQ1SO1Q1RQ1UQ1SO1Q1RQ1SO1Q1GQ1|Q1=Q1VQ26Q1}Q1aQ1}Q1MQ1|Q1=Q1DQ1|Q2Ef7O1Q2jQ24Q2OQ14Q1:f7Q1of8Q2PQ2lO3S3Of=O5Q2gQ2hQ2iQ2;O5n0100000020101f;O4Q1bQ1cO1O3O2Q1`Q1UQ1SO1Q1aQ1SQ2oQ2>Q1}Q1aQ1}Q1MQ1|Q1=Q1DQ1|Q2Ef9O1Q2tQ3In0100000020101f=O4Q1bQ1cO1O3O2O3O2n2001120000121124125Q2CQ1eQ1SO1Q1gQ1SO1n10112:0003101260000Q1`Q1SQ1uQ1DQ1;Q2Ef7O1f=Q1nf=f7Q3OO3n0100000020000Q2Fp,2fxO1Q2wQ2;Q2;Q2Gp,2fxO1f;f:O8O2O3en0112;01020101pB212;Q1@Q1RQ1SO1Q1RQ1UQ1SO1Q1RQ1SO1Q1GQ1|Q1=Q1VQ26Q1}Q1aQ1}Q1MQ1|Q1=Q1DQ1|Q2Ef6O1Q2NQ24Q2OQ14Q1:f6Q1of7Q2PQ2UO3S3Pf<O5Q2IQ2LQ2MQ2;O5n0100000020101f:O4Q1bQ1cO1O3O2Q1`Q1UQ1SO1Q1aQ1SQ2[Q2>Q1}Q1aQ1}Q1MQ1|Q1=Q1DQ1|Q2Ef8O1Q2`Q24Q2OQ14Q1:f8Q1of9Q2PQ2cO3f>O5Q2]Q2^Q2_Q2;O5n0100000020101f<O4Q1bQ1cO1O3O2O3O2n2001120000121124125Q2CQ1eQ1SO1Q1gQ1SO1n10112:0003101260000Q1`Q1SQ1uQ1DQ1;Q2Ef6O1f<Q1nf<f6Q3PO3n0100000020001Q2Fp,2fxO1Q1sQ2;Q2;Q2Gp,2fxO1f:f9O8O2O3eQ2Ef4O1Q1DQ1DQ1@Q1RQ1SO1Q1RQ1UQ1SO1Q1RQ1SO1Q1GQ1|Q1=Q1VQ26Q1}Q1aQ1}Q1MQ1|Q1=Q1DQ1|Q2Ef8O1Q2`Q24Q2OQ14Q1:f8Q1of9Q2aQ2xO3S3Qf>O5Q2]Q2^Q2_Q2;O5n0100000020101f<O4Q1bQ1cO1O3O2Q1`Q1UQ1SO1Q1aQ1SQ2zQ2>Q1}Q1aQ1}Q1MQ1|Q1=Q1DQ1|Q2Ef:O1Q30Q24Q2OQ14Q1:f:Q1of;Q2Qf@f9O2S3RQ32O3f@O5Q2|Q2}Q2~Q2;O5n0100000020101f>O4Q1bQ1cO1O3O2O3O2n2001120000121124125Q2CQ1eQ1SO1Q1gQ1SO1n10112:0003101260000Q1`Q1SQ1uQ1DQ1;Q2Ef8O1f>Q1nf>f8Q3QO3n0100000020000Q2Fp,2fxO1Q33Q2;Q2;Q2Gp,2fxO1f<f;O8O2O3f0Q2Ef7O1Q1DQ1DQ1@Q1RQ1SO1Q1RQ1UQ1SO1Q1RQ1SO1Q1GQ1|Q1=Q1VQ26Q1}Q1aQ1}Q1MQ1|Q1=Q1DQ1|f0Q2tQ24Q2OQ14Q1:f9Q1of:Q2uQ2PO3S3Sf?O5S3TQ2qQ2rQ2sQ2;O5S3Un0100000020101f=O4Q1bQ1cO1O3O2Q1`Q1UQ1SO1Q1aQ1SQ37Q2>Q1}Q1aQ1}Q1MQ1|Q1=Q1DQ1|f2Q3<Q24Q2OQ14Q1:f;Q1of<Q2QfAf:O2S3VQ2PO3fAO5S3WQ39Q3:Q3;Q2;O5n0100000020101f?O4Q1bQ1cO1O3O2O3O2n2001120000121124125Q2CQ1eQ1SO1Q1gQ1SO1n10112:0003101260000Q1`Q1SQ1uQ1DQ1;f0f?Q1nf?f9Q3SO3S3Xn0100000020000Q2Fp,2fxO1Q3?Q2;Q2;Q2Gp,2fxO1f=f<O8O2O3f0Q3CQ1QQ1:Q33Q1:Q1@Q1RQ1SO1Q1RQ1UQ1SO1Q1RQ1SO1Q1GQ1|Q1=Q1VQ26Q1}Q1aQ1}Q1MQ1|Q1=Q24Q3TQ2qf0Q2sQ2;O5f=O4Q1bQ1cO1O3O2Q1`Q1UQ1SO1Q1aQ1SQ37Q2>Q1}Q1aQ1}Q1MQ1|Q1=Q24Q3WQ39f2Q3;Q2;O5f?O4Q1bQ1cO1O3O2O3O2n2001120000121124125Q2CQ1eQ1SO1Q1gQ1SO1n10112:0003101260000Q1`Q1SQ1uQ3XQ2Fp,2fxO1Q3?Q2;Q2;Q2Gp,2fxO1f=f<O8O2O3pB012;Q3@Q1RQ1SO1Q1`Q1SQ1uQ1nf>f8Q1of9Q2aQ2PO3S3YO3Q2Fp,2fxO1Q33Q2;Q2;Q2Gp,2fxO1f<f;O8O2S3ZO2Q2^Q3Bf=O1O6Q1@Q1RQ1SO1Q1RQ1UQ1SO1Q1RQ1SO1Q1GQ1|Q1=Q1VQ26Q1}Q1aQ1}Q1MQ1|Q1=Q24Q2OQ14Q1:f8Q3Yf>O5Q2]Q2^Q2_Q2;O5f<O4Q1bQ1cO1O3O2Q1`Q1UQ1SO1Q1aQ1SQ2zQ2>Q1}Q1aQ1}Q1MQ1|Q1=Q24Q2OQ14Q1:f:Q1of;Q3RQ2PO3f@O5Q2|Q2}Q2~Q2;O5f>O4Q1bQ1cO1O3O2O3O2n2001120000121124125Q2CQ1eQ1SO1Q1gQ1SO1n10112:0003101260000Q3ZO3en0112;01020101pB212;Q1@Q1RQ1SO1Q1RQ1UQ1SO1Q1RQ1SO1Q1GQ1|Q1=Q1VQ26Q1}Q1aQ1}Q1MQ1|Q1=Q1DQ1|Q2Ef7O1Q2jQ24Q2OQ14Q1:f7Q1of8Q2kQ2PO3S3[f=O5Q2gQ2hQ2iQ2;O5n0100000020101f;O4Q1bQ1cO1O3O2Q1`Q1UQ1SO1Q1aQ1SQ2oQ2>Q1}Q1aQ1}Q1MQ1|Q1=Q1DQ1|Q2Ef9O1Q2tQ3Un0100000020101f=O4Q1bQ1cO1O3O2O3O2n2001120000121124125Q2CQ1eQ1SO1Q1gQ1SO1n10112:0003101260000Q1`Q1SQ1uQ1DQ1;Q2Ef7O1f=Q1nf=f7Q3[O3n0100000020000Q2Fp,2fxO1Q2wQ2;Q2;Q2Gp,2fxO1f;f:O8O2O3eQ2Ef7O1Q1DQ1DQ1@Q1RQ1SO1Q1RQ1UQ1SO1Q1RQ1SO1Q1GQ1|Q1=Q1VQ26Q1}Q1aQ1}Q1MQ1|Q1=Q1DQ1|f0Q2tQ24Q2OQ14Q1:f9Q1of:Q2uQ2vO3S3\f?O5S3]Q2qQ2rQ2sQ2;O5S3^n0100000020101f=O4Q1bQ1cO1O3O2Q1`Q1UQ1SO1Q1aQ1SQ37Q2>Q1}Q1aQ1}Q1MQ1|Q1=Q1DQ1|f2Q3<Q24Q2OQ14Q1:f;Q1of<Q3VQ3JO3fAO5S3_Q39Q3:Q3;Q2;O5n0100000020101f?O4Q1bQ1cO1O3O2O3O2n2001120000121124125Q2CQ1eQ1SO1Q1gQ1SO1n10112:0003101260000Q1`Q1SQ1uQ1DQ1;f0f?Q1nf?f9Q3\O3S3`n0100000020000Q2Fp,2fxO1Q3?Q2;Q2;Q2Gp,2fxO1f=f<O8O2O3f0Q3CQ1QQ1:Q33Q1:Q1@Q1RQ1SO1Q1RQ1UQ1SO1Q1RQ1SO1Q1GQ1|Q1=Q1VQ26Q1}Q1aQ1}Q1MQ1|Q1=Q24Q3]Q2qf0Q2sQ2;O5f=O4Q1bQ1cO1O3O2Q1`Q1UQ1SO1Q1aQ1SQ37Q2>Q1}Q1aQ1}Q1MQ1|Q1=Q24Q3_Q39f2Q3;Q2;O5f?O4Q1bQ1cO1O3O2O3O2n2001120000121124125Q2CQ1eQ1SO1Q1gQ1SO1n10112:0003101260000Q1`Q1SQ1uQ3`Q2Fp,2fxO1Q3?Q2;Q2;Q2Gp,2fxO1f=f<O8O2O3pB012;Q3@Q1RQ1SO1Q1`Q1SQ1uQ1nf>f8Q1of9Q2aQ2bO3S3aO3Q2Fp,2fxO1Q33Q2;Q2;Q2Gp,2fxO1f<f;O8O2S3bO2Q2^Q3Bf=O1O6Q1@Q1RQ1SO1Q1RQ1UQ1SO1Q1RQ1SO1Q1GQ1|Q1=Q1VQ26Q1}Q1aQ1}Q1MQ1|Q1=Q24Q2OQ14Q1:f8Q3af>O5Q2]Q2^Q2_Q2;O5f<O4Q1bQ1cO1O3O2Q1`Q1UQ1SO1Q1aQ1SQ2zQ2>Q1}Q1aQ1}Q1MQ1|Q1=Q24Q2OQ14Q1:f:Q1of;Q3RQ31O3f@O5Q2|Q2}Q2~Q2;O5f>O4Q1bQ1cO1O3O2O3O2n2001120000121124125Q2CQ1eQ1SO1Q1gQ1SO1n10112:0003101260000Q3bO3en0112;01020101pB212;Q1@Q1RQ1SO1Q1RQ1UQ1SO1Q1RQ1SO1Q1GQ1|Q1=Q1VQ26Q1}Q1aQ1}Q1MQ1|Q1=Q1DQ1|Q2Ef7O1Q2jQ24Q2OQ14Q1:f7Q1of8Q2kQ2lO3S3cf=O5Q2gQ2hQ2iQ2;O5n0100000020101f;O4Q1bQ1cO1O3O2Q1`Q1UQ1SO1Q1aQ1SQ2oQ2>Q1}Q1aQ1}Q1MQ1|Q1=Q1DQ1|Q2Ef9O1Q2tQ3^n0100000020101f=O4Q1bQ1cO1O3O2O3O2n2001120000121124125Q2CQ1eQ1SO1Q1gQ1SO1n10112:0003101260000Q1`Q1SQ1uQ1DQ1;Q2Ef7O1f=Q1nf=f7Q3cO3n0100000020000Q2Fp,2fxO1Q2wQ2;Q2;Q2Gp,2fxO1f;f:O8O2O3en0112;01020101pB212;Q1@Q1RQ1SO1Q1RQ1UQ1SO1Q1RQ1SO1Q1GQ1|Q1=Q1VQ26Q1}Q1aQ1}Q1MQ1|Q1=Q1DQ1|Q2Ef6O1Q2NQ24Q2OQ14Q1:f6Q1of7Q2RQ2UO3S3df<O5Q2IQ2LQ2MQ2;O5n0100000020101f:O4Q1bQ1cO1O3O2Q1`Q1UQ1SO1Q1aQ1SQ2[Q2>Q1}Q1aQ1}Q1MQ1|Q1=Q1DQ1|Q2Ef8O1Q2`Q24Q2OQ14Q1:f8Q1of9Q2aQ2cO3f>O5Q2]Q2^Q2_Q2;O5n0100000020101f<O4Q1bQ1cO1O3O2O3O2n2001120000121124125Q2CQ1eQ1SO1Q1gQ1SO1n10112:0003101260000Q1`Q1SQ1uQ1DQ1;Q2Ef6O1f<Q1nf<f6Q3dO3n0100000020000Q2Fp,2fxO1Q1sQ2;Q2;Q2Gp,2fxO1f:f9O8O2O3en0112;01020101pB212;Q1iQ14f3Q1mO3g011oS3ef3O1O6Q2eQ3ef4O1O6Q1@Q1RQ1SO1Q1RQ1UQ1SO1Q1RQ1SO1Q1GQ1|Q1=Q1VQ26Q1}Q1aQ1}Q1MQ1|Q1=Q1DQ1|Q2Ef5O1Q24f;Q1wQ1uf;Q2Fp,2fxO1f:Q2;Q2;Q2Gp,2fxO1f9f8O8S3fO1S3gQ2JQ19f:Q2KO3S3hQ1zQ3fO1S3iQ2;O5Q24Q2OQ14Q1:f5Q1of6Q1DQ1:Q2Ef4O1Q2PQ2Qf;f4O2n0100000020000Q1DQ1:Q2Ef3O1Q2PQ2Qf;f3O2n0100000020000O3f;O5Q3gQ3hQ3iQ2;O5n0100000020101f9O4Q1bQ1cO1O3O2Q1`Q1UQ1SO1Q1aQ1SQ1uQ2VQ2WQ2XQ2;Q2YQ2Zf0f:O8Q2>Q1}Q1aQ1}Q1MQ1|Q1=Q1DQ1|Q2Ef7O1Q2jQ24Q2OQ14Q1:f7Q1of8Q1DQ1:Q2Ef6O1Q2PQ2kn0100000020000Q2mO3f=O5Q2gQ2hQ2iQ2;O5n0100000020101f;O4Q1bQ1cO1O3O2O3O2n2001120000121124125Q2CQ1eQ1SO1Q1gQ1SO1n10112:0003101260000Q1`Q1SQ1uQ1DQ1;Q2Ef5O1f;Q1nf;f5Q1of6Q1pf;f4O2Q1pf;f3O2O3O3S3jn0100000020000Q2Fp,2fxO1Q1rf:Q1PO2S3kQ2;Q2;Q2Gp,2fxO1f9f8O8O2O3eQ1iQ14f5Q1mO3S3lQ3ef5O1O6Q1@Q1RQ1SO1Q1RQ1UQ1SO1Q1RQ1SO1Q1RQ1~Q1VQ20f<Q21Q2KQ2DQ24Q1vQ1Xp,2fxf;f:f9f8O5S3mO1Q1wQ3mO1Q1xQ3mO1Q1zQ3mO1Q1yQ3mO1O5O3Q1[Q3mO1S3nO3Q1GQ1|Q1=Q1VQ27Q1`Q1UQ1SO1Q1aQ1SQ1uQ28f1O1Q29f1O1Q2:f1O1Q2;Q2<f1O1Q2=f1O1f0Q1{Q1Xp,2fxf>f=f<f;O5S3oO1O8Q2?O3O2n2001120000121124125Q1fQ1hn1011200003111260000Q2CQ1eQ1SO1Q1gQ1SO1n10112:0003101260000Q1`Q1SQ1Xp,2fxQ1DQ1;Q3lf;Q3jn0100000020000Q3kf9f8O5O2S3pO3eQ1Lf7O1f0O6Q1@Q1RQ1SO1Q1RQ1UQ1SO1Q1RQ1SO1Q1<Q1JQ1VQ1Lf7O1Q1GQ1HQ1IQ1Vf0Q1RQ1~Q1VQ20f?Q21Q23f1Q24Q1vQ3oO1Q1wQ3oO1Q1xQ3oO1Q1zQ3oO1Q1yQ3oO1O5O3Q1[Q3oO1O3Q1GQ1|Q1=Q1VQ27Q1`Q1UQ1SO1Q1aQ1SQ1uQ28f1O1Q29f1O1Q2:f1O1Q2;Q2<f1O1Q2=f1O1f0Q1{Q1Xp,2fxfAf@f?f>O5O1O8Q2?O3O2n2001120000121124125Q1fQ1hn1011200003111260000n2001127000121128129Q1DQ1VQ2Af7O1Q1fQ1hn0100000020000n10112000021112700Q2CQ1eQ1SO1Q1gQ1SO1n10112:0003101260000Q3pO3eQ1Ef7O1f1O6Q1@Q1RQ1SO1Q1TQ1SQ1Wf<Q3mf7O3O2Q3pO3S3qeQ3qeQ1Bf<f:O2f2O6Q1@Q1RQ1SO1Q1TQ1SQ1<Q1>Q1VQ1Bf<g013\Q3mO1S3rO2Q1Wf=Q1\f0O3S3sQ1<Q1>Q1VQ1Zf<Q3nQ3rO3Q3sQ1<Q1>Q1VQ1^f<Q3nQ3rO3Q3sQ1RQ1SQ1VQ1_f<Q3nQ3rO3Q1dQ1fQ1hn1011200003101210000n10112000021012200n10112000021012201n10112000021012201O2Q3pO3eQ1@Q1RQ1SO1g014Yf<Q3mO2Q1`Q1SQ1Xp,2fxQ1DQ1;Q1iQ14f5Q1jQ14Q1kQ1lg015UQ14Q1kO2dO3O3f;Q3jn0100000020000Q3kf9f8O5O2O3ei2A7HdecodepB012Ai2B6HecallpB012Bi2C6HfetchpB012Ci2D3rs2pB012Di2E3rs1pB012Ei2F2rdpB012Fi2G2oppB012GpB0122i2H3rompB012Hi2I3mempB012Ii2J2pcpB012Ji2K4regspB012Ki2L4segspB012Lo").
Qed.

Lemma step_opimm32_gen : forall segs regs pc mem rom w rd rs (imm : bv 12),
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (OpImm32 rd rs imm, 4%Z) ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (if bv_eqb rd 0 then regs
                   else regupd regs rd (sext 64 (alu32 ALU_ADD (low32 (getr regs rs)) (sext 32 imm))))
                  (v_addi pc 4) mem rom).
Proof.
  intros segs regs pc mem rom w rd rs imm Hfetch Hecall Hdecode.
  step_pipeline Hfetch Hecall Hdecode.
  unfold getr; rewrite ?bv_eqb0_is_x0.
  destruct (is_x0 rs); cbv beta iota;
    destruct (is_x0 rd); cbv beta iota;
    rewrite ?b_npc4; reflexivity.
Qed.

Lemma step_shiftimm32_gen : forall segs regs pc mem rom w op rd rs (sh : bv 5),
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (ShiftImm32 op rd rs sh, 4%Z) ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (if bv_eqb rd 0 then regs
                   else regupd regs rd (sext 64 (alu32 op (low32 (getr regs rs)) (zext 32 sh))))
                  (v_addi pc 4) mem rom).
Proof.
  intros segs regs pc mem rom w op rd rs sh Hfetch Hecall Hdecode.
  step_pipeline Hfetch Hecall Hdecode.
  unfold getr; rewrite ?bv_eqb0_is_x0.
  destruct (is_x0 rs); cbv beta iota;
    destruct (is_x0 rd); cbv beta iota;
    rewrite ?b_npc4; reflexivity.
Qed.

Lemma step_op32_gen : forall segs regs pc mem rom w op rd rs1 rs2,
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Op32 op rd rs1 rs2, 4%Z) ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (if bv_eqb rd 0 then regs
                   else regupd regs rd (sext 64 (alu32 op (low32 (getr regs rs1)) (low32 (getr regs rs2)))))
                  (v_addi pc 4) mem rom).
Proof.
  ltac2:(KReplay.run1 (kr_t_PropExec ()) [] "p%1p%2p%3p'2g0000g000PO1g001Og002;S10g002YS11g003>S12g003cS13O1O1O1S14g004HS15Q10Q12Q12Q12Q12Q12Q12Q13O1O1S16O1S17O1O1S18O1O1S19O1S1:O2S1;Q1:Q1:g004kS1<Q15Q10Q17O1O1O1pB1000S1=Q1=Q15Q10Q18O1S1>O1S1?g005MQ15Q14O1S1@Q1@Q1@g0069S1AQ1<Q1?O1S1Bg006SS1Cf9f7O2g007US1DQ1?f4O2O3Q1Ag0087S1Eg008WS1Ff5O1g009WS1GO3Q1AQ1<g00:7S1Hg00:WS1Ig00;CS1JO2S1KO1S1Lg00;aS1Mf6O1Q1DQ1Kg00<RS1NQ1IQ1Jg0168S1Of5f4f3f2O4g00=^S1PQ16O1S1QO4O2O3g00><S1RQ1BQ1DQ1?f7O2Q1BQ1Ag00>ZS1Sg00?bS1TO1g00@iS1UQ1TQ1<Q1?Q1Sg00B3S1VQ1TO1O1S1Wf0g00C:S1Xf>g00DFS1Yp,2fxf=f<f;f:O5f0O3S1ZQ1<Q1?Q1Wg00EjS1[f=g00FoS1\Q1Yp,2fxf<f;f:f9O5S1]O1S1^f;O3Q1ZQ1<Q1?Q1Wg00GmS1_f=Q1^f;O3Q1ZQ1SQ1TQ1Wg00I3S1`f=Q1^f;O3g00J8S1aQ1VQ1TO1g00K@S1bQ1Tf0g00LGS1cg00LgS1dO1O3O2S1eg00MlS1fQ1VQ1TO1O1S1gg00O4S1hQ1VQ1TO1O1S1ii201xi213st'n1011200003101210000i221wn10112000021012200n10112000021012201n10112000021012201O2Q1aQ1TQ1Yp,2fxQ1EQ1;g00P<S1jQ14f6g00PiS1kQ14g00QLS1lg00QjS1mO3S1nO3f<g00RFS1of<f6g016dS1pQ1>Q19g017OS1qf7g0187S1rg00TTS1sf<f5O2O1Q1rQ1sf<f4O2O1O3O3O3S1tn0100000020000g00V8S1uf;Q1QO2S1vf:f9O5O2S1wO3i231opB0123Q1RQ1EQ1GQ1EQ1AQ1SQ1TO1Q1SQ1VQ1TO1Q1SQ1TO1Q1EQ1Wf0Q1aQ1VQ1TO1Q1bQ1Tg00W^S1xg00XeS1yQ1]O1g00YdS1zQ1]O1g00ZdS1{Q1]O1Q1DQ1:g00[eQ1]Q1kQ14Q1PQ11Q17O1O1Q1mO3O2O2g00\cS1|Q1]O1g00]bS1}Q1]O1Q1^g00^aS1~Q1]O1O8Q1cQ1dO1O3O2Q1<Q1KQ1WQ1Mf8O1Q1HQ1IQ1JQ1Wf0Q1SQ1VQ1Hg00__S20Q1=O2S21O1S22Q1Wg00`HS23f@g00aSS24g00b:S25Q19f0O2S26f1g00b`S27Q1yQ1Yp,2fxf?f>f=f<O5S28O1Q1zQ28O1Q1{Q28O1Q1}Q28O1Q1|Q28O1O5O3Q1\Q28O1O3Q1HQ20Q1=Q1Wg00cIS29Q21f0O2S2:Q1aQ1VQ1TO1Q1bQ1TQ1xg00dMS2;f1O1g00e6S2<f1O1g00e`S2=f1O1g00fGQ1:O1S2>g00fiS2?f1O1g00gRS2@f1O1f0Q1~Q1Yp,2fxfBfAf@f?O5O1O8g00h;S2AQ21f2O2S2BO3O2i241ci252m'n2001120000121124125Q1gQ1ii266reportn1011200003111260000i271pi281ii293iszn2001127000121128129S2CQ1EQ1Wg00iBS2Df8O1Q1gQ1in0100000020000S2En10112000021112700n0100000020101Q1aQ1TQ29Q1Tf0O2O2S2FQ1fQ1TO1Q1hQ1TO1i2:1rn10112:0003101260000Q1wO3i2;1bpB012;Q1RQ1LQ1DQ1KQ1NQ1IQ1JQ1Of6f5f4f3O4S2GQ1QO4O2Q1LQ1AQ1SQ1TO1Q1SQ1VQ1TO1Q1SQ1TO1Q1<Q1KQ1Wf0Q2CQ2En10112000021112700Q2FQ1fQ1TO1Q1hQ1TO1n10112:0003101260000Q1wO3pB0123Q1RQ1Eg00j;S2Hf5O1Q1EQ1AQ1SQ1TO1Q1SQ1VQ1TO1Q1SQ1TO1Q1HQ20Q1=Q1WQ29Q21Q1bQ21Q1NQ20Q1=Q1EQ20Q2Hf6O1Q27f<Q1zQ1xf<g00jcS2Ip,2fxO1f;Q2>Q2>g00lJS2Jp,2fxO1f:f9O8S2KO1S2Lg00n0S2MQ19f;Q25Q19Q1QO2S2NO3S2OQ1}Q2KO1S2PQ2>O5S2QQ27g00nUS2RQ14Q1:f6Q1pQ1>Q19Q1qf7Q1rQ1EQ1:Q2Hf5O1Q25Q19Q1lO2S2Sg00oES2Tf<f5O2S2Un0100000020000O1S2VQ1rQ1EQ1:Q2Hf4O1Q2SQ2Tf<f4O2S2Wn0100000020000O1S2XO3O3f<O5Q2LQ2OQ2PQ2>O5n0100000020101f:O4Q1cQ1dO1O3O2Q1aQ1VQ1TO1Q1bQ1TQ1xQ20Q1;f1f4i2<6c_regsi2=7c_fregsi2>4c_pci2?6c_fcsri2@6c_resvn0112400015012<12=12>12?12@S2YQ20Q1;f1f3n0112400015012<12=12>12?12@S2ZQ20Q1:f1f2n0112400015012<12=12>12?12@S2[Q2>Q20Q1<Q1:O1f1f0n0112400015012<12=12>12?12@S2\Q20Q1?f1f1n0112400015012<12=12>12?12@S2]f0f;O8S2^Q2AQ21Q1bQ21Q1NQ20Q1=Q1EQ20Q2Hf8O1Q27f>Q1zQ1xf>Q2Ip,2fxO1f=Q2>Q2>Q2Jp,2fxO1f<f;O8S2_O1S2`Q2MQ19f=Q2NO3S2aQ1}Q2_O1S2bQ2>O5S2cQ27Q2RQ14Q1:f8Q1pQ1>Q19Q1qf9Q1rQ1EQ1:Q2Hf7O1Q2SQ2Tf>f7O2S2dn0100000020000O1Q1rQ1EQ1:Q2Hf6O1Q2SQ2Tf>f6O2S2en0100000020000O1S2fO3O3f>O5Q2`Q2aQ2bQ2>O5n0100000020101f<O4Q1cQ1dO1O3O2O3O2n2001120000121124125Q2FQ1fQ1TO1Q1hQ1TO1n10112:0003101260000S2gQ1aQ1TQ1xQ1EQ1;f0f<Q1tn0100000020000Q2Ip,2fxO1Q1vQ2>Q2>Q2Jp,2fxO1f:f9O8O2O3pB012;Q1RQ1EQ2Hf4O1Q1EQ1AQ1SQ1TO1Q2gQ1aQ1TQ1xQ1EQ1;Q2Hf6O1f<Q1of<f6Q1pQ1>Q19Q1qf7Q1rQ1EQ1:f0Q2SQ2Un0100000020000O1Q1rQ1EQ1:Q1jQ14f4Q1nO3S2hQ2SQ2Wn0100000020000O1O3O3O3n0100000020001Q2Ip,2fxO1Q1vQ2>Q2>Q2Jp,2fxO1f:f9O8O2O3pB012;Q1RQ1EQ2Hf3O1Q1EQ1AQ1SQ1TO1Q2gQ1aQ1TQ1xQ1EQ1;Q2Hf6O1f<Q1of<f6Q1pQ1>Q19Q1qf7Q2VQ1rQ1EQ1:f0Q2SQ2Wn0100000020000O1O3O3O3n0100000020001Q2Ip,2fxO1Q1vQ2>Q2>Q2Jp,2fxO1f:f9O8O2O3pB012;Q2Hf4O1Q1EQ1EQ1AQ1SQ1TO1Q1SQ1VQ1TO1Q1SQ1TO1Q1HQ20Q1=Q1WQ29Q21Q1bQ21Q1NQ20Q1=Q1EQ20Q2Hf7O1Q27f=Q1zQ1xf=Q2Ip,2fxO1f<Q2>Q2>Q2Jp,2fxO1f;f:O8S2iO1S2jQ2MQ19f<Q2NO3S2kQ1}Q2iO1S2lQ2>O5S2mQ27Q2RQ14Q1:f7Q1pQ1>Q19Q1qf8Q1rQ1EQ1:f0Q2SQ2Tf=f6O2S2nn0100000020000O1Q1rQ1EQ1:Q2Hf5O1Q2SQ2Tf=f5O2S2on0100000020000O1S2pO3O3S2qf=O5Q2jQ2kQ2lQ2>O5n0100000020101f;O4Q1cQ1dO1O3O2Q1aQ1VQ1TO1Q1bQ1TQ1xQ2YQ2ZQ2[Q2>Q2\Q2]f0f<O8S2rQ2AQ21Q1bQ21Q1NQ20Q1=Q1EQ20Q2Hf9O1Q27f?Q1zQ1xf?Q2Ip,2fxO1f>Q2>Q2>Q2Jp,2fxO1f=f<O8S2sO1S2tQ2MQ19f>Q2NO3S2uQ1}Q2sO1S2vQ2>O5S2wQ27Q2RQ14Q1:f9Q1pQ1>Q19Q1qf:Q1rQ1EQ1:f2Q2SQ2Tf?f8O2S2xn0100000020000O1Q1rQ1EQ1:Q2Hf7O1Q2SQ2Tf?f7O2S2yn0100000020000O1O3O3f?O5Q2tQ2uQ2vQ2>O5n0100000020101f=O4Q1cQ1dO1O3O2O3O2n2001120000121124125Q2FQ1fQ1TO1Q1hQ1TO1n10112:0003101260000Q1aQ1TQ1xQ1EQ1;Q2Hf7O1f=Q1of=f7Q2qO3n0100000020001Q2Ip,2fxO1Q1uf<Q1QO2S2zQ2>Q2>Q2Jp,2fxO1f;f:O8O2O3f0Q2Hf4O1Q1EQ1EQ1AQ1SQ1TO1Q1SQ1VQ1TO1Q1SQ1TO1Q1HQ20Q1=Q1WQ29Q21Q1bQ21Q1NQ20Q1=Q1EQ20Q2Hf8O1Q2cQ27Q2RQ14Q1:f8Q1pQ1>Q19Q1qf9Q1rQ2SO1S2{Q1rQ1EQ1:f0Q2SQ2en0100000020000O1S2|O3O3S2}f>O5Q2`Q2aQ2bQ2>O5n0100000020101f<O4Q1cQ1dO1O3O2Q1aQ1VQ1TO1Q1bQ1TQ1xQ2YQ2ZQ2[Q2>Q2\Q2]f0f=O8S2~Q2AQ21Q1bQ21Q1NQ20Q1=Q1EQ20Q2Hf:O1Q27f@Q1zQ1xf@Q2Ip,2fxO1f?Q2>Q2>Q2Jp,2fxO1f>f=O8S30O1S31Q2MQ19f?Q2NO3S32Q1}Q30O1S33Q2>O5S34Q27Q2RQ14Q1:f:Q1pQ1>Q19Q1qf;Q2{Q1rQ1EQ1:f2Q2SQ2Tf@f8O2S35n0100000020000O1S36O3O3f@O5Q31Q32Q33Q2>O5n0100000020101f>O4Q1cQ1dO1O3O2O3O2n2001120000121124125Q2FQ1fQ1TO1Q1hQ1TO1n10112:0003101260000Q1aQ1TQ1xQ1EQ1;Q2Hf8O1f>Q1of>f8Q2}O3n0100000020001Q2Ip,2fxO1Q1uf=Q1QO2S37Q2>Q2>Q2Jp,2fxO1f<f;O8O2O3f0Q2Hf7O1Q1EQ1EQ1AQ1SQ1TO1Q1SQ1VQ1TO1Q1SQ1TO1Q1HQ20Q1=Q1WQ29Q21Q1bQ21Q1NQ20Q1=Q1EQ20f0Q2wQ27Q2RQ14Q1:f9Q1pQ1>Q19Q1qf:Q2{Q2{O3O3S38f?O5S39Q2tQ2uQ2vQ2>O5S3:n0100000020101f=O4Q1cQ1dO1O3O2Q1aQ1VQ1TO1Q1bQ1TQ1xQ2YQ2ZQ2[Q2>Q2\Q2]f0f>O8S3;Q2AQ21Q1bQ21Q1NQ20Q1=Q1EQ20f2Q27fAQ1zQ1xfAQ2Ip,2fxO1f@Q2>Q2>Q2Jp,2fxO1f?f>O8S3<O1S3=Q2MQ19f@Q2NO3S3>Q1}Q3<O1S3?Q2>O5S3@Q27Q2RQ14Q1:f;Q1pQ1>Q19Q1qf<Q2{Q2{O3O3fAO5S3AQ3=Q3>Q3?Q2>O5n0100000020101f?O4Q1cQ1dO1O3O2O3O2n2001120000121124125Q2FQ1fQ1TO1Q1hQ1TO1n10112:0003101260000Q1aQ1TQ1xQ1EQ1;f0f?Q1of?f9Q38O3S3Bn0100000020001Q2Ip,2fxO1Q1uf>Q1QO2S3CQ2>Q2>Q2Jp,2fxO1f=f<O8O2O3f0Q1RQ1:Q37Q1:Q1AQ1SQ1TO1Q1SQ1VQ1TO1Q1SQ1TO1Q1HQ20Q1=Q1WQ29Q21Q1bQ21Q1NQ20Q1=Q27f?Q2tf0Q2vQ2>O5f=O4Q1cQ1dO1O3O2Q1aQ1VQ1TO1Q1bQ1TQ3;Q2AQ21Q1bQ21Q1NQ20Q1=Q27fAQ3=f2Q3?Q2>O5f?O4Q1cQ1dO1O3O2O3O2n2001120000121124125Q2FQ1fQ1TO1Q1hQ1TO1n10112:0003101260000Q1aQ1TQ1xf?Q2Ip,2fxO1Q3CQ2>Q2>Q2Jp,2fxO1f=f<O8O2O3pB012;g00ooS3DQ1SQ1TO1Q1aQ1TQ1xf>Q2Ip,2fxO1Q37Q2>Q2>Q2Jp,2fxO1f<f;O8O2S3EO2Q2ag010IS3Ff=O1O6Q1AQ1SQ1TO1Q1SQ1VQ1TO1Q1SQ1TO1Q1HQ20Q1=Q1WQ29Q21Q1bQ21Q1NQ20Q1=Q2cf<O4Q1cQ1dO1O3O2Q1aQ1VQ1TO1Q1bQ1TQ2~Q2AQ21Q1bQ21Q1NQ20Q1=Q34f>O4Q1cQ1dO1O3O2O3O2n2001120000121124125Q2FQ1fQ1TO1Q1hQ1TO1n10112:0003101260000Q3EO3eS3GQ1RQ1:Q37Q1:Q1AQ1SQ1TO1Q1SQ1VQ1TO1Q1SQ1TO1Q1HQ20Q1=Q1WQ29Q21Q1bQ21Q1NQ20Q1=Q27Q39Q2tf0Q2vQ2>O5f=O4Q1cQ1dO1O3O2Q1aQ1VQ1TO1Q1bQ1TQ3;Q2AQ21Q1bQ21Q1NQ20Q1=Q27Q3AQ3=f2Q3?Q2>O5f?O4Q1cQ1dO1O3O2O3O2n2001120000121124125Q2FQ1fQ1TO1Q1hQ1TO1n10112:0003101260000Q1aQ1TQ1xQ3BQ2Ip,2fxO1Q3CQ2>Q2>Q2Jp,2fxO1f=f<O8O2O3pB012;Q3DQ1SQ1TO1Q1aQ1TQ1xQ1of>f8Q1pQ1>Q19Q1qf9Q2{Q2{O3O3S3HO3Q2Ip,2fxO1Q37Q2>Q2>Q2Jp,2fxO1f<f;O8O2S3IO2Q2aQ3Ff=O1O6Q1AQ1SQ1TO1Q1SQ1VQ1TO1Q1SQ1TO1Q1HQ20Q1=Q1WQ29Q21Q1bQ21Q1NQ20Q1=Q27Q2RQ14Q1:f8Q3Hf>O5Q2`Q2aQ2bQ2>O5f<O4Q1cQ1dO1O3O2Q1aQ1VQ1TO1Q1bQ1TQ2~Q2AQ21Q1bQ21Q1NQ20Q1=Q27Q2RQ14Q1:f:Q1pQ1>Q19Q1qf;Q2{Q2{O3O3f@O5Q31Q32Q33Q2>O5f>O4Q1cQ1dO1O3O2O3O2n2001120000121124125Q2FQ1fQ1TO1Q1hQ1TO1n10112:0003101260000Q3IO3en0112;01020101pB212;Q1AQ1SQ1TO1Q1SQ1VQ1TO1Q1SQ1TO1Q1HQ20Q1=Q1WQ29Q21Q1bQ21Q1NQ20Q1=Q1EQ20Q2Hf7O1Q2mQ27Q2RQ14Q1:f7Q1pQ1>Q19Q1qf8Q2{Q2{O3O3S3Jf=O5Q2jQ2kQ2lQ2>O5n0100000020101f;O4Q1cQ1dO1O3O2Q1aQ1VQ1TO1Q1bQ1TQ2rQ2AQ21Q1bQ21Q1NQ20Q1=Q1EQ20Q2Hf9O1Q2wQ3:n0100000020101f=O4Q1cQ1dO1O3O2O3O2n2001120000121124125Q2FQ1fQ1TO1Q1hQ1TO1n10112:0003101260000Q1aQ1TQ1xQ1EQ1;Q2Hf7O1f=Q1of=f7Q3JO3n0100000020001Q2Ip,2fxO1Q2zQ2>Q2>Q2Jp,2fxO1f;f:O8O2O3eQ2Hf7O1Q1EQ1EQ1AQ1SQ1TO1Q1SQ1VQ1TO1Q1SQ1TO1Q1HQ20Q1=Q1WQ29Q21Q1bQ21Q1NQ20Q1=Q1EQ20f0Q2wQ27Q2RQ14Q1:f9Q1pQ1>Q19Q1qf:Q2{Q1rQ2yO1S3KO3O3S3Lf?O5S3MQ2tQ2uQ2vQ2>O5S3Nn0100000020101f=O4Q1cQ1dO1O3O2Q1aQ1VQ1TO1Q1bQ1TQ3;Q2AQ21Q1bQ21Q1NQ20Q1=Q1EQ20f2Q3@Q27Q2RQ14Q1:f;Q1pQ1>Q19Q1qf<Q2{Q1rQ2TfAf9O2O1S3OO3O3fAO5S3PQ3=Q3>Q3?Q2>O5n0100000020101f?O4Q1cQ1dO1O3O2O3O2n2001120000121124125Q2FQ1fQ1TO1Q1hQ1TO1n10112:0003101260000Q1aQ1TQ1xQ1EQ1;f0f?Q1of?f9Q3LO3S3Qn0100000020000Q2Ip,2fxO1Q3CQ2>Q2>Q2Jp,2fxO1f=f<O8O2O3f0Q3GQ1RQ1:Q37Q1:Q1AQ1SQ1TO1Q1SQ1VQ1TO1Q1SQ1TO1Q1HQ20Q1=Q1WQ29Q21Q1bQ21Q1NQ20Q1=Q27Q3MQ2tf0Q2vQ2>O5f=O4Q1cQ1dO1O3O2Q1aQ1VQ1TO1Q1bQ1TQ3;Q2AQ21Q1bQ21Q1NQ20Q1=Q27Q3PQ3=f2Q3?Q2>O5f?O4Q1cQ1dO1O3O2O3O2n2001120000121124125Q2FQ1fQ1TO1Q1hQ1TO1n10112:0003101260000Q1aQ1TQ1xQ3QQ2Ip,2fxO1Q3CQ2>Q2>Q2Jp,2fxO1f=f<O8O2O3pB012;Q3DQ1SQ1TO1Q1aQ1TQ1xQ1of>f8Q1pQ1>Q19Q1qf9Q2{Q1rQ2eO1S3RO3O3S3SO3Q2Ip,2fxO1Q37Q2>Q2>Q2Jp,2fxO1f<f;O8O2S3TO2Q2aQ3Ff=O1O6Q1AQ1SQ1TO1Q1SQ1VQ1TO1Q1SQ1TO1Q1HQ20Q1=Q1WQ29Q21Q1bQ21Q1NQ20Q1=Q27Q2RQ14Q1:f8Q3Sf>O5Q2`Q2aQ2bQ2>O5f<O4Q1cQ1dO1O3O2Q1aQ1VQ1TO1Q1bQ1TQ2~Q2AQ21Q1bQ21Q1NQ20Q1=Q27Q2RQ14Q1:f:Q1pQ1>Q19Q1qf;Q2{Q1rQ35O1S3UO3O3f@O5Q31Q32Q33Q2>O5f>O4Q1cQ1dO1O3O2O3O2n2001120000121124125Q2FQ1fQ1TO1Q1hQ1TO1n10112:0003101260000Q3TO3en0112;01020101pB212;Q1AQ1SQ1TO1Q1SQ1VQ1TO1Q1SQ1TO1Q1HQ20Q1=Q1WQ29Q21Q1bQ21Q1NQ20Q1=Q1EQ20Q2Hf7O1Q2mQ27Q2RQ14Q1:f7Q1pQ1>Q19Q1qf8Q2{Q1rQ2oO1S3VO3O3S3Wf=O5Q2jQ2kQ2lQ2>O5n0100000020101f;O4Q1cQ1dO1O3O2Q1aQ1VQ1TO1Q1bQ1TQ2rQ2AQ21Q1bQ21Q1NQ20Q1=Q1EQ20Q2Hf9O1Q2wQ3Nn0100000020101f=O4Q1cQ1dO1O3O2O3O2n2001120000121124125Q2FQ1fQ1TO1Q1hQ1TO1n10112:0003101260000Q1aQ1TQ1xQ1EQ1;Q2Hf7O1f=Q1of=f7Q3WO3n0100000020000Q2Ip,2fxO1Q2zQ2>Q2>Q2Jp,2fxO1f;f:O8O2O3en0112;01020101pB212;Q1AQ1SQ1TO1Q1SQ1VQ1TO1Q1SQ1TO1Q1HQ20Q1=Q1WQ29Q21Q1bQ21Q1NQ20Q1=Q1EQ20Q2Hf6O1Q2QQ27Q2RQ14Q1:f6Q1pQ1>Q19Q1qf7Q2{Q2XO3O3S3Xf<O5Q2LQ2OQ2PQ2>O5n0100000020101f:O4Q1cQ1dO1O3O2Q1aQ1VQ1TO1Q1bQ1TQ2^Q2AQ21Q1bQ21Q1NQ20Q1=Q1EQ20Q2Hf8O1Q2cQ27Q2RQ14Q1:f8Q1pQ1>Q19Q1qf9Q2{Q2fO3O3f>O5Q2`Q2aQ2bQ2>O5n0100000020101f<O4Q1cQ1dO1O3O2O3O2n2001120000121124125Q2FQ1fQ1TO1Q1hQ1TO1n10112:0003101260000Q1aQ1TQ1xQ1EQ1;Q2Hf6O1f<Q1of<f6Q3XO3n0100000020001Q2Ip,2fxO1Q1vQ2>Q2>Q2Jp,2fxO1f:f9O8O2O3eQ2Hf4O1Q1EQ1EQ1AQ1SQ1TO1Q1SQ1VQ1TO1Q1SQ1TO1Q1HQ20Q1=Q1WQ29Q21Q1bQ21Q1NQ20Q1=Q1EQ20Q2Hf8O1Q2cQ27Q2RQ14Q1:f8Q1pQ1>Q19Q1qf9Q1rQ2dO1S3YQ2|O3O3S3Zf>O5Q2`Q2aQ2bQ2>O5n0100000020101f<O4Q1cQ1dO1O3O2Q1aQ1VQ1TO1Q1bQ1TQ2~Q2AQ21Q1bQ21Q1NQ20Q1=Q1EQ20Q2Hf:O1Q34Q27Q2RQ14Q1:f:Q1pQ1>Q19Q1qf;Q1rQ2Tf@f9O2O1S3[Q36O3O3f@O5Q31Q32Q33Q2>O5n0100000020101f>O4Q1cQ1dO1O3O2O3O2n2001120000121124125Q2FQ1fQ1TO1Q1hQ1TO1n10112:0003101260000Q1aQ1TQ1xQ1EQ1;Q2Hf8O1f>Q1of>f8Q3ZO3n0100000020001Q2Ip,2fxO1Q37Q2>Q2>Q2Jp,2fxO1f<f;O8O2O3f0Q2Hf7O1Q1EQ1EQ1AQ1SQ1TO1Q1SQ1VQ1TO1Q1SQ1TO1Q1HQ20Q1=Q1WQ29Q21Q1bQ21Q1NQ20Q1=Q1EQ20f0Q2wQ27Q2RQ14Q1:f9Q1pQ1>Q19Q1qf:Q1rQ2xO1S3\Q2{O3O3S3]f?O5S3^Q2tQ2uQ2vQ2>O5S3_n0100000020101f=O4Q1cQ1dO1O3O2Q1aQ1VQ1TO1Q1bQ1TQ3;Q2AQ21Q1bQ21Q1NQ20Q1=Q1EQ20f2Q3@Q27Q2RQ14Q1:f;Q1pQ1>Q19Q1qf<Q1rQ2TfAf:O2O1S3`Q2{O3O3fAO5S3aQ3=Q3>Q3?Q2>O5n0100000020101f?O4Q1cQ1dO1O3O2O3O2n2001120000121124125Q2FQ1fQ1TO1Q1hQ1TO1n10112:0003101260000Q1aQ1TQ1xQ1EQ1;f0f?Q1of?f9Q3]O3S3bn0100000020000Q2Ip,2fxO1Q3CQ2>Q2>Q2Jp,2fxO1f=f<O8O2O3f0Q3GQ1RQ1:Q37Q1:Q1AQ1SQ1TO1Q1SQ1VQ1TO1Q1SQ1TO1Q1HQ20Q1=Q1WQ29Q21Q1bQ21Q1NQ20Q1=Q27Q3^Q2tf0Q2vQ2>O5f=O4Q1cQ1dO1O3O2Q1aQ1VQ1TO1Q1bQ1TQ3;Q2AQ21Q1bQ21Q1NQ20Q1=Q27Q3aQ3=f2Q3?Q2>O5f?O4Q1cQ1dO1O3O2O3O2n2001120000121124125Q2FQ1fQ1TO1Q1hQ1TO1n10112:0003101260000Q1aQ1TQ1xQ3bQ2Ip,2fxO1Q3CQ2>Q2>Q2Jp,2fxO1f=f<O8O2O3pB012;Q3DQ1SQ1TO1Q1aQ1TQ1xQ1of>f8Q1pQ1>Q19Q1qf9Q3YQ2{O3O3S3cO3Q2Ip,2fxO1Q37Q2>Q2>Q2Jp,2fxO1f<f;O8O2S3dO2Q2aQ3Ff=O1O6Q1AQ1SQ1TO1Q1SQ1VQ1TO1Q1SQ1TO1Q1HQ20Q1=Q1WQ29Q21Q1bQ21Q1NQ20Q1=Q27Q2RQ14Q1:f8Q3cf>O5Q2`Q2aQ2bQ2>O5f<O4Q1cQ1dO1O3O2Q1aQ1VQ1TO1Q1bQ1TQ2~Q2AQ21Q1bQ21Q1NQ20Q1=Q27Q2RQ14Q1:f:Q1pQ1>Q19Q1qf;Q3[Q2{O3O3f@O5Q31Q32Q33Q2>O5f>O4Q1cQ1dO1O3O2O3O2n2001120000121124125Q2FQ1fQ1TO1Q1hQ1TO1n10112:0003101260000Q3dO3en0112;01020101pB212;Q1AQ1SQ1TO1Q1SQ1VQ1TO1Q1SQ1TO1Q1HQ20Q1=Q1WQ29Q21Q1bQ21Q1NQ20Q1=Q1EQ20Q2Hf7O1Q2mQ27Q2RQ14Q1:f7Q1pQ1>Q19Q1qf8Q1rQ2nO1S3eQ2{O3O3S3ff=O5Q2jQ2kQ2lQ2>O5n0100000020101f;O4Q1cQ1dO1O3O2Q1aQ1VQ1TO1Q1bQ1TQ2rQ2AQ21Q1bQ21Q1NQ20Q1=Q1EQ20Q2Hf9O1Q2wQ3_n0100000020101f=O4Q1cQ1dO1O3O2O3O2n2001120000121124125Q2FQ1fQ1TO1Q1hQ1TO1n10112:0003101260000Q1aQ1TQ1xQ1EQ1;Q2Hf7O1f=Q1of=f7Q3fO3n0100000020000Q2Ip,2fxO1Q2zQ2>Q2>Q2Jp,2fxO1f;f:O8O2O3eQ2Hf7O1Q1EQ1EQ1AQ1SQ1TO1Q1SQ1VQ1TO1Q1SQ1TO1Q1HQ20Q1=Q1WQ29Q21Q1bQ21Q1NQ20Q1=Q1EQ20f0Q2wQ27Q2RQ14Q1:f9Q1pQ1>Q19Q1qf:Q3\Q3KO3O3S3gf?O5S3hQ2tQ2uQ2vQ2>O5S3in0100000020101f=O4Q1cQ1dO1O3O2Q1aQ1VQ1TO1Q1bQ1TQ3;Q2AQ21Q1bQ21Q1NQ20Q1=Q1EQ20f2Q3@Q27Q2RQ14Q1:f;Q1pQ1>Q19Q1qf<Q3`Q3OO3O3fAO5S3jQ3=Q3>Q3?Q2>O5n0100000020101f?O4Q1cQ1dO1O3O2O3O2n2001120000121124125Q2FQ1fQ1TO1Q1hQ1TO1n10112:0003101260000Q1aQ1TQ1xQ1EQ1;f0f?Q1of?f9Q3gO3S3kn0100000020000Q2Ip,2fxO1Q3CQ2>Q2>Q2Jp,2fxO1f=f<O8O2O3f0Q3GQ1RQ1:Q37Q1:Q1AQ1SQ1TO1Q1SQ1VQ1TO1Q1SQ1TO1Q1HQ20Q1=Q1WQ29Q21Q1bQ21Q1NQ20Q1=Q27Q3hQ2tf0Q2vQ2>O5f=O4Q1cQ1dO1O3O2Q1aQ1VQ1TO1Q1bQ1TQ3;Q2AQ21Q1bQ21Q1NQ20Q1=Q27Q3jQ3=f2Q3?Q2>O5f?O4Q1cQ1dO1O3O2O3O2n2001120000121124125Q2FQ1fQ1TO1Q1hQ1TO1n10112:0003101260000Q1aQ1TQ1xQ3kQ2Ip,2fxO1Q3CQ2>Q2>Q2Jp,2fxO1f=f<O8O2O3pB012;Q3DQ1SQ1TO1Q1aQ1TQ1xQ1of>f8Q1pQ1>Q19Q1qf9Q3YQ3RO3O3S3lO3Q2Ip,2fxO1Q37Q2>Q2>Q2Jp,2fxO1f<f;O8O2S3mO2Q2aQ3Ff=O1O6Q1AQ1SQ1TO1Q1SQ1VQ1TO1Q1SQ1TO1Q1HQ20Q1=Q1WQ29Q21Q1bQ21Q1NQ20Q1=Q27Q2RQ14Q1:f8Q3lf>O5Q2`Q2aQ2bQ2>O5f<O4Q1cQ1dO1O3O2Q1aQ1VQ1TO1Q1bQ1TQ2~Q2AQ21Q1bQ21Q1NQ20Q1=Q27Q2RQ14Q1:f:Q1pQ1>Q19Q1qf;Q3[Q3UO3O3f@O5Q31Q32Q33Q2>O5f>O4Q1cQ1dO1O3O2O3O2n2001120000121124125Q2FQ1fQ1TO1Q1hQ1TO1n10112:0003101260000Q3mO3en0112;01020101pB212;Q1AQ1SQ1TO1Q1SQ1VQ1TO1Q1SQ1TO1Q1HQ20Q1=Q1WQ29Q21Q1bQ21Q1NQ20Q1=Q1EQ20Q2Hf7O1Q2mQ27Q2RQ14Q1:f7Q1pQ1>Q19Q1qf8Q3eQ3VO3O3S3nf=O5Q2jQ2kQ2lQ2>O5n0100000020101f;O4Q1cQ1dO1O3O2Q1aQ1VQ1TO1Q1bQ1TQ2rQ2AQ21Q1bQ21Q1NQ20Q1=Q1EQ20Q2Hf9O1Q2wQ3in0100000020101f=O4Q1cQ1dO1O3O2O3O2n2001120000121124125Q2FQ1fQ1TO1Q1hQ1TO1n10112:0003101260000Q1aQ1TQ1xQ1EQ1;Q2Hf7O1f=Q1of=f7Q3nO3n0100000020000Q2Ip,2fxO1Q2zQ2>Q2>Q2Jp,2fxO1f;f:O8O2O3en0112;01020101pB212;Q1AQ1SQ1TO1Q1SQ1VQ1TO1Q1SQ1TO1Q1HQ20Q1=Q1WQ29Q21Q1bQ21Q1NQ20Q1=Q1EQ20Q2Hf6O1Q2QQ27Q2RQ14Q1:f6Q1pQ1>Q19Q1qf7Q1rQ2UO1Q2XO3O3S3of<O5Q2LQ2OQ2PQ2>O5n0100000020101f:O4Q1cQ1dO1O3O2Q1aQ1VQ1TO1Q1bQ1TQ2^Q2AQ21Q1bQ21Q1NQ20Q1=Q1EQ20Q2Hf8O1Q2cQ27Q2RQ14Q1:f8Q1pQ1>Q19Q1qf9Q3YQ2fO3O3f>O5Q2`Q2aQ2bQ2>O5n0100000020101f<O4Q1cQ1dO1O3O2O3O2n2001120000121124125Q2FQ1fQ1TO1Q1hQ1TO1n10112:0003101260000Q1aQ1TQ1xQ1EQ1;Q2Hf6O1f<Q1of<f6Q3oO3n0100000020001Q2Ip,2fxO1Q1vQ2>Q2>Q2Jp,2fxO1f:f9O8O2O3en0112;01020101pB212;Q1jQ14f3Q1nO3g011oS3pf3O1O6Q2hQ3pf4O1O6Q1AQ1SQ1TO1Q1SQ1VQ1TO1Q1SQ1TO1Q1HQ20Q1=Q1WQ29Q21Q1bQ21Q1NQ20Q1=Q1EQ20Q2Hf5O1Q27f;Q1zQ1xf;Q2Ip,2fxO1f:Q2>Q2>Q2Jp,2fxO1f9f8O8S3qO1S3rQ2MQ19f:Q2NO3S3sQ1}Q3qO1S3tQ2>O5Q27Q2RQ14Q1:f5Q1pQ1>Q19Q1qf6Q1rQ1EQ1:Q2Hf4O1Q2SQ2Tf;f4O2n0100000020000O1Q1rQ1EQ1:Q2Hf3O1Q2SQ2Tf;f3O2n0100000020000O1O3O3f;O5Q3rQ3sQ3tQ2>O5n0100000020101f9O4Q1cQ1dO1O3O2Q1aQ1VQ1TO1Q1bQ1TQ1xQ2YQ2ZQ2[Q2>Q2\Q2]f0f:O8Q2AQ21Q1bQ21Q1NQ20Q1=Q1EQ20Q2Hf7O1Q2mQ27Q2RQ14Q1:f7Q1pQ1>Q19Q1qf8Q1rQ1EQ1:Q2Hf6O1Q2SQ2nn0100000020000O1Q2pO3O3f=O5Q2jQ2kQ2lQ2>O5n0100000020101f;O4Q1cQ1dO1O3O2O3O2n2001120000121124125Q2FQ1fQ1TO1Q1hQ1TO1n10112:0003101260000Q1aQ1TQ1xQ1EQ1;Q2Hf5O1f;Q1of;f5Q1pQ1>Q19Q1qf6Q1rQ1sf;f4O2O1Q1rQ1sf;f3O2O1O3O3O3S3un0100000020000Q2Ip,2fxO1Q1uf:Q1QO2S3vQ2>Q2>Q2Jp,2fxO1f9f8O8O2O3eQ1jQ14f5Q1nO3S3wQ3pf5O1O6Q1AQ1SQ1TO1Q1SQ1VQ1TO1Q1SQ1TO1Q1SQ22Q1WQ23f<Q24Q2NQ2GQ27Q1yQ1Yp,2fxf;f:f9f8O5S3xO1Q1zQ3xO1Q1{Q3xO1Q1}Q3xO1Q1|Q3xO1O5O3Q1\Q3xO1S3yO3Q1HQ20Q1=Q1WQ2:Q1aQ1VQ1TO1Q1bQ1TQ1xQ2;f1O1Q2<f1O1Q2=f1O1Q2>Q2?f1O1Q2@f1O1f0Q1~Q1Yp,2fxf>f=f<f;O5S3zO1O8Q2BO3O2n2001120000121124125Q1gQ1in1011200003111260000Q2FQ1fQ1TO1Q1hQ1TO1n10112:0003101260000Q1aQ1TQ1Yp,2fxQ1EQ1;Q3wf;Q3un0100000020000Q3vf9f8O5O2S3{O3eQ1Mf7O1f0O6Q1AQ1SQ1TO1Q1SQ1VQ1TO1Q1SQ1TO1Q1<Q1KQ1WQ1Mf7O1Q1HQ1IQ1JQ1Wf0Q1SQ22Q1WQ23f?Q24Q26f1Q27Q1yQ3zO1Q1zQ3zO1Q1{Q3zO1Q1}Q3zO1Q1|Q3zO1O5O3Q1\Q3zO1O3Q1HQ20Q1=Q1WQ2:Q1aQ1VQ1TO1Q1bQ1TQ1xQ2;f1O1Q2<f1O1Q2=f1O1Q2>Q2?f1O1Q2@f1O1f0Q1~Q1Yp,2fxfAf@f?f>O5O1O8Q2BO3O2n2001120000121124125Q1gQ1in1011200003111260000n2001127000121128129Q1EQ1WQ2Df7O1Q1gQ1in0100000020000n10112000021112700Q2FQ1fQ1TO1Q1hQ1TO1n10112:0003101260000Q3{O3eQ1Ff7O1f1O6Q1AQ1SQ1TO1Q1UQ1TQ1Xf<Q3xf7O3O2Q3{O3S3|eQ3|eQ1Cf<f:O2f2O6Q1AQ1SQ1TO1Q1UQ1TQ1<Q1?Q1WQ1Cf<g013\Q3xO1S3}O2Q1Xf=Q1]f0O3S3~Q1<Q1?Q1WQ1[f<Q3yQ3}O3Q3~Q1<Q1?Q1WQ1_f<Q3yQ3}O3Q3~Q1SQ1TQ1WQ1`f<Q3yQ3}O3Q1eQ1gQ1in1011200003101210000n10112000021012200n10112000021012201n10112000021012201O2Q3{O3eQ1AQ1SQ1TO1g014Yf<Q3xO2Q1aQ1TQ1Yp,2fxQ1EQ1;Q1jQ14f5Q1kQ14Q1lQ1mg015UQ14Q1lO2dO3O3f;Q3un0100000020000Q3vf9f8O5O2O3ei2A7HdecodepB012Ai2B6HecallpB012Bi2C6HfetchpB012Ci2D3rs2pB012Di2E3rs1pB012Ei2F2rdpB012Fi2G2oppB012GpB0122i2H3rompB012Hi2I3mempB012Ii2J2pcpB012Ji2K4regspB012Ki2L4segspB012Lo").
Qed.

Lemma step_mul_gen : forall segs regs pc mem rom w op rd rs1 rs2,
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Mul op rd rs1 rs2, 4%Z) ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (if bv_eqb rd 0 then regs
                   else regupd regs rd (mul_div op (getr regs rs1) (getr regs rs2)))
                  (v_addi pc 4) mem rom).
Proof.
  ltac2:(KReplay.run1 (kr_t_PropExec ()) [] "p%1p%2p%3p'2g0000g000PO1g001Og002;S10g002YS11g003>S12g003cS13O1O1O1S14g004HS15Q10Q12Q12Q12Q12Q12Q12Q13O1O1S16O1S17O1O1S18O1O1S19O1S1:O2S1;Q1:Q1:g004kS1<Q15Q10Q17O1O1O1pB1000S1=Q1=Q15Q10Q18O1O1S1>g018_Q15Q14O1S1?Q1?Q1?g0069S1@Q1<Q1>O1S1Ag006SS1Bf9f7O2g007US1CQ1>f4O2O3Q1@g0087S1Dg008WS1Ef5O1g009WS1FO3Q1@Q1<g00:7S1Gg00:WS1Hg00;CS1IO2S1JO1S1Kg00;aS1Lf6O1Q1CQ1Jg00<RS1MQ1HQ1Ig019KS1Nf5f4f3f2O4g00=^S1OQ16O1S1PO4O2O3g00><S1QQ1AQ1CQ1>f7O2Q1AQ1@g00>ZS1Rg00?bS1SO1g00@iS1TQ1SQ1<Q1>Q1Rg00B3S1UQ1SO1O1S1Vf0g00C:S1Wf>g00DFS1Xp,2fxf=f<f;f:O5f0O3S1YQ1<Q1>Q1Vg00EjS1Zf=g00FoS1[Q1Xp,2fxf<f;f:f9O5S1\O1S1]f;O3Q1YQ1<Q1>Q1Vg00GmS1^f=Q1]f;O3Q1YQ1RQ1SQ1Vg00I3S1_f=Q1]f;O3g00J8S1`Q1UQ1SO1g00K@S1aQ1Sf0g00LGS1bg00LgS1cO1O3O2S1dg00MlS1eQ1UQ1SO1O1S1fg00O4S1gQ1UQ1SO1O1S1hi201xi213st'n1011200003101210000i221wn10112000021012200n10112000021012201n10112000021012201O2Q1`Q1SQ1Xp,2fxQ1DQ1;g00P<S1iQ14f6g00PiS1jQ14g00QLS1kg00QjS1lO3S1mO3f<g00RFS1nf<f6g01:7S1oQ19f7g00TTS1pf<f5O2Q1pf<f4O2O4O3S1qn0100000020000g00V8S1rf;Q1PO2S1sf:f9O5O2S1tO3i231opB0123Q1QQ1DQ1FQ1DQ1@Q1RQ1SO1Q1RQ1UQ1SO1Q1RQ1SO1Q1DQ1Vf0Q1`Q1UQ1SO1Q1aQ1Sg00W^S1ug00XeS1vQ1\O1g00YdS1wQ1\O1g00ZdS1xQ1\O1Q1CQ1:g00[eQ1\Q1jQ14Q1OQ11Q17O1O1Q1lO3O2O2g00\cS1yQ1\O1g00]bS1zQ1\O1Q1]g00^aS1{Q1\O1O8Q1bQ1cO1O3O2Q1<Q1JQ1VQ1Lf8O1Q1GQ1HQ1IQ1Vf0Q1RQ1UQ1Gg00__S1|Q1=O2S1}O1S1~Q1Vg00`HS20f@g00aSS21g00b:S22Q19f0O2S23f1g00b`S24Q1vQ1Xp,2fxf?f>f=f<O5S25O1Q1wQ25O1Q1xQ25O1Q1zQ25O1Q1yQ25O1O5O3Q1[Q25O1O3Q1GQ1|Q1=Q1Vg00cIS26Q1}f0O2S27Q1`Q1UQ1SO1Q1aQ1SQ1ug00dMS28f1O1g00e6S29f1O1g00e`S2:f1O1g00fGQ1:O1S2;g00fiS2<f1O1g00gRS2=f1O1f0Q1{Q1Xp,2fxfBfAf@f?O5O1O8g00h;S2>Q1}f2O2S2?O3O2i241ci252m'n2001120000121124125Q1fQ1hi266reportn1011200003111260000i271pi281ii293iszn2001127000121128129S2@Q1DQ1Vg00iBS2Af8O1Q1fQ1hn0100000020000S2Bn10112000021112700n0100000020101Q1`Q1SQ26Q1Sf0O2O2S2CQ1eQ1SO1Q1gQ1SO1i2:1rn10112:0003101260000Q1tO3i2;1bpB012;Q1QQ1KQ1CQ1JQ1MQ1HQ1IQ1Nf6f5f4f3O4S2DQ1PO4O2Q1KQ1@Q1RQ1SO1Q1RQ1UQ1SO1Q1RQ1SO1Q1<Q1JQ1Vf0Q2@Q2Bn10112000021112700Q2CQ1eQ1SO1Q1gQ1SO1n10112:0003101260000Q1tO3pB0123Q1QQ1Dg00j;S2Ef5O1Q1DQ1@Q1RQ1SO1Q1RQ1UQ1SO1Q1RQ1SO1Q1GQ1|Q1=Q1VQ26Q1}Q1aQ1}Q1MQ1|Q1=Q1DQ1|Q2Ef6O1Q24f<Q1wQ1uf<g00jcS2Fp,2fxO1f;Q2;Q2;g00lJS2Gp,2fxO1f:f9O8S2HO1S2Ig00n0S2JQ19f;Q22Q19Q1PO2S2KO3S2LQ1zQ2HO1S2MQ2;O5S2NQ24g00nUS2OQ14Q1:f6Q1oQ19f7Q1DQ1:Q2Ef5O1Q22Q19Q1kO2S2Pg00oES2Qf<f5O2S2Rn0100000020000S2SQ1DQ1:Q2Ef4O1Q2PQ2Qf<f4O2S2Tn0100000020000S2UO4f<O5Q2IQ2LQ2MQ2;O5n0100000020101f:O4Q1bQ1cO1O3O2Q1`Q1UQ1SO1Q1aQ1SQ1uQ1|Q1;f1f4i2<6c_regsi2=7c_fregsi2>4c_pci2?6c_fcsri2@6c_resvn0112400015012<12=12>12?12@S2VQ1|Q1;f1f3n0112400015012<12=12>12?12@S2WQ1|Q1:f1f2n0112400015012<12=12>12?12@S2XQ2;Q1|Q1<Q1:O1f1f0n0112400015012<12=12>12?12@S2YQ1|Q1>f1f1n0112400015012<12=12>12?12@S2Zf0f;O8S2[Q2>Q1}Q1aQ1}Q1MQ1|Q1=Q1DQ1|Q2Ef8O1Q24f>Q1wQ1uf>Q2Fp,2fxO1f=Q2;Q2;Q2Gp,2fxO1f<f;O8S2\O1S2]Q2JQ19f=Q2KO3S2^Q1zQ2\O1S2_Q2;O5S2`Q24Q2OQ14Q1:f8Q1oQ19f9Q1DQ1:Q2Ef7O1Q2PQ2Qf>f7O2S2an0100000020000Q1DQ1:Q2Ef6O1Q2PQ2Qf>f6O2S2bn0100000020000S2cO4f>O5Q2]Q2^Q2_Q2;O5n0100000020101f<O4Q1bQ1cO1O3O2O3O2n2001120000121124125Q2CQ1eQ1SO1Q1gQ1SO1n10112:0003101260000S2dQ1`Q1SQ1uQ1DQ1;f0f<Q1qn0100000020000Q2Fp,2fxO1Q1sQ2;Q2;Q2Gp,2fxO1f:f9O8O2O3pB012;Q1QQ1DQ2Ef4O1Q1DQ1@Q1RQ1SO1Q2dQ1`Q1SQ1uQ1DQ1;Q2Ef6O1f<Q1nf<f6Q1oQ19f7Q1DQ1:f0Q2PQ2Rn0100000020000Q1DQ1:Q1iQ14f4Q1mO3S2eQ2PQ2Tn0100000020000O4O3n0100000020001Q2Fp,2fxO1Q1sQ2;Q2;Q2Gp,2fxO1f:f9O8O2O3pB012;Q1QQ1DQ2Ef3O1Q1DQ1@Q1RQ1SO1Q2dQ1`Q1SQ1uQ1DQ1;Q2Ef6O1f<Q1nf<f6Q1oQ19f7Q2SQ1DQ1:f0Q2PQ2Tn0100000020000O4O3n0100000020001Q2Fp,2fxO1Q1sQ2;Q2;Q2Gp,2fxO1f:f9O8O2O3pB012;Q2Ef4O1Q1DQ1DQ1@Q1RQ1SO1Q1RQ1UQ1SO1Q1RQ1SO1Q1GQ1|Q1=Q1VQ26Q1}Q1aQ1}Q1MQ1|Q1=Q1DQ1|Q2Ef7O1Q24f=Q1wQ1uf=Q2Fp,2fxO1f<Q2;Q2;Q2Gp,2fxO1f;f:O8S2fO1S2gQ2JQ19f<Q2KO3S2hQ1zQ2fO1S2iQ2;O5S2jQ24Q2OQ14Q1:f7Q1oQ19f8Q1DQ1:f0Q2PQ2Qf=f6O2S2kn0100000020000Q1DQ1:Q2Ef5O1Q2PQ2Qf=f5O2S2ln0100000020000S2mO4S2nf=O5Q2gQ2hQ2iQ2;O5n0100000020101f;O4Q1bQ1cO1O3O2Q1`Q1UQ1SO1Q1aQ1SQ1uQ2VQ2WQ2XQ2;Q2YQ2Zf0f<O8S2oQ2>Q1}Q1aQ1}Q1MQ1|Q1=Q1DQ1|Q2Ef9O1Q24f?Q1wQ1uf?Q2Fp,2fxO1f>Q2;Q2;Q2Gp,2fxO1f=f<O8S2pO1S2qQ2JQ19f>Q2KO3S2rQ1zQ2pO1S2sQ2;O5S2tQ24Q2OQ14Q1:f9Q1oQ19f:Q1DQ1:f2Q2PQ2Qf?f8O2S2un0100000020000Q1DQ1:Q2Ef7O1Q2PQ2Qf?f7O2S2vn0100000020000O4f?O5Q2qQ2rQ2sQ2;O5n0100000020101f=O4Q1bQ1cO1O3O2O3O2n2001120000121124125Q2CQ1eQ1SO1Q1gQ1SO1n10112:0003101260000Q1`Q1SQ1uQ1DQ1;Q2Ef7O1f=Q1nf=f7Q2nO3n0100000020001Q2Fp,2fxO1Q1rf<Q1PO2S2wQ2;Q2;Q2Gp,2fxO1f;f:O8O2O3f0Q2Ef4O1Q1DQ1DQ1@Q1RQ1SO1Q1RQ1UQ1SO1Q1RQ1SO1Q1GQ1|Q1=Q1VQ26Q1}Q1aQ1}Q1MQ1|Q1=Q1DQ1|Q2Ef8O1Q2`Q24Q2OQ14Q1:f8Q1oQ19f9Q2PQ1DQ1:f0Q2PQ2bn0100000020000S2xO4S2yf>O5Q2]Q2^Q2_Q2;O5n0100000020101f<O4Q1bQ1cO1O3O2Q1`Q1UQ1SO1Q1aQ1SQ1uQ2VQ2WQ2XQ2;Q2YQ2Zf0f=O8S2zQ2>Q1}Q1aQ1}Q1MQ1|Q1=Q1DQ1|Q2Ef:O1Q24f@Q1wQ1uf@Q2Fp,2fxO1f?Q2;Q2;Q2Gp,2fxO1f>f=O8S2{O1S2|Q2JQ19f?Q2KO3S2}Q1zQ2{O1S2~Q2;O5S30Q24Q2OQ14Q1:f:Q1oQ19f;Q2PQ1DQ1:f2Q2PQ2Qf@f8O2S31n0100000020000S32O4f@O5Q2|Q2}Q2~Q2;O5n0100000020101f>O4Q1bQ1cO1O3O2O3O2n2001120000121124125Q2CQ1eQ1SO1Q1gQ1SO1n10112:0003101260000Q1`Q1SQ1uQ1DQ1;Q2Ef8O1f>Q1nf>f8Q2yO3n0100000020001Q2Fp,2fxO1Q1rf=Q1PO2S33Q2;Q2;Q2Gp,2fxO1f<f;O8O2O3f0Q2Ef7O1Q1DQ1DQ1@Q1RQ1SO1Q1RQ1UQ1SO1Q1RQ1SO1Q1GQ1|Q1=Q1VQ26Q1}Q1aQ1}Q1MQ1|Q1=Q1DQ1|f0Q2tQ24Q2OQ14Q1:f9Q1oQ19f:Q2PQ2PO4S34f?O5S35Q2qQ2rQ2sQ2;O5S36n0100000020101f=O4Q1bQ1cO1O3O2Q1`Q1UQ1SO1Q1aQ1SQ1uQ2VQ2WQ2XQ2;Q2YQ2Zf0f>O8S37Q2>Q1}Q1aQ1}Q1MQ1|Q1=Q1DQ1|f2Q24fAQ1wQ1ufAQ2Fp,2fxO1f@Q2;Q2;Q2Gp,2fxO1f?f>O8S38O1S39Q2JQ19f@Q2KO3S3:Q1zQ38O1S3;Q2;O5S3<Q24Q2OQ14Q1:f;Q1oQ19f<Q2PQ2PO4fAO5S3=Q39Q3:Q3;Q2;O5n0100000020101f?O4Q1bQ1cO1O3O2O3O2n2001120000121124125Q2CQ1eQ1SO1Q1gQ1SO1n10112:0003101260000Q1`Q1SQ1uQ1DQ1;f0f?Q1nf?f9Q34O3S3>n0100000020000Q2Fp,2fxO1Q1rf>Q1PO2S3?Q2;Q2;Q2Gp,2fxO1f=f<O8O2O3f0Q1QQ1:Q33Q1:Q1@Q1RQ1SO1Q1RQ1UQ1SO1Q1RQ1SO1Q1GQ1|Q1=Q1VQ26Q1}Q1aQ1}Q1MQ1|Q1=Q24f?Q2qf0Q2sQ2;O5f=O4Q1bQ1cO1O3O2Q1`Q1UQ1SO1Q1aQ1SQ37Q2>Q1}Q1aQ1}Q1MQ1|Q1=Q24fAQ39f2Q3;Q2;O5f?O4Q1bQ1cO1O3O2O3O2n2001120000121124125Q2CQ1eQ1SO1Q1gQ1SO1n10112:0003101260000Q1`Q1SQ1uf?Q2Fp,2fxO1Q3?Q2;Q2;Q2Gp,2fxO1f=f<O8O2O3pB012;g00ooS3@Q1RQ1SO1Q1`Q1SQ1uf>Q2Fp,2fxO1Q33Q2;Q2;Q2Gp,2fxO1f<f;O8O2S3AO2Q2^g010IS3Bf=O1O6Q1@Q1RQ1SO1Q1RQ1UQ1SO1Q1RQ1SO1Q1GQ1|Q1=Q1VQ26Q1}Q1aQ1}Q1MQ1|Q1=Q2`f<O4Q1bQ1cO1O3O2Q1`Q1UQ1SO1Q1aQ1SQ2zQ2>Q1}Q1aQ1}Q1MQ1|Q1=Q30f>O4Q1bQ1cO1O3O2O3O2n2001120000121124125Q2CQ1eQ1SO1Q1gQ1SO1n10112:0003101260000Q3AO3eS3CQ1QQ1:Q33Q1:Q1@Q1RQ1SO1Q1RQ1UQ1SO1Q1RQ1SO1Q1GQ1|Q1=Q1VQ26Q1}Q1aQ1}Q1MQ1|Q1=Q24Q35Q2qf0Q2sQ2;O5f=O4Q1bQ1cO1O3O2Q1`Q1UQ1SO1Q1aQ1SQ37Q2>Q1}Q1aQ1}Q1MQ1|Q1=Q24Q3=Q39f2Q3;Q2;O5f?O4Q1bQ1cO1O3O2O3O2n2001120000121124125Q2CQ1eQ1SO1Q1gQ1SO1n10112:0003101260000Q1`Q1SQ1uQ3>Q2Fp,2fxO1Q3?Q2;Q2;Q2Gp,2fxO1f=f<O8O2O3pB012;Q3@Q1RQ1SO1Q1`Q1SQ1uQ1nf>f8Q1oQ19f9Q2PQ2PO4S3DO3Q2Fp,2fxO1Q33Q2;Q2;Q2Gp,2fxO1f<f;O8O2S3EO2Q2^Q3Bf=O1O6Q1@Q1RQ1SO1Q1RQ1UQ1SO1Q1RQ1SO1Q1GQ1|Q1=Q1VQ26Q1}Q1aQ1}Q1MQ1|Q1=Q24Q2OQ14Q1:f8Q3Df>O5Q2]Q2^Q2_Q2;O5f<O4Q1bQ1cO1O3O2Q1`Q1UQ1SO1Q1aQ1SQ2zQ2>Q1}Q1aQ1}Q1MQ1|Q1=Q24Q2OQ14Q1:f:Q1oQ19f;Q2PQ2PO4f@O5Q2|Q2}Q2~Q2;O5f>O4Q1bQ1cO1O3O2O3O2n2001120000121124125Q2CQ1eQ1SO1Q1gQ1SO1n10112:0003101260000Q3EO3en0112;01020101pB212;Q1@Q1RQ1SO1Q1RQ1UQ1SO1Q1RQ1SO1Q1GQ1|Q1=Q1VQ26Q1}Q1aQ1}Q1MQ1|Q1=Q1DQ1|Q2Ef7O1Q2jQ24Q2OQ14Q1:f7Q1oQ19f8Q2PQ2PO4S3Ff=O5Q2gQ2hQ2iQ2;O5n0100000020101f;O4Q1bQ1cO1O3O2Q1`Q1UQ1SO1Q1aQ1SQ2oQ2>Q1}Q1aQ1}Q1MQ1|Q1=Q1DQ1|Q2Ef9O1Q2tQ36n0100000020101f=O4Q1bQ1cO1O3O2O3O2n2001120000121124125Q2CQ1eQ1SO1Q1gQ1SO1n10112:0003101260000Q1`Q1SQ1uQ1DQ1;Q2Ef7O1f=Q1nf=f7Q3FO3n0100000020000Q2Fp,2fxO1Q2wQ2;Q2;Q2Gp,2fxO1f;f:O8O2O3eQ2Ef7O1Q1DQ1DQ1@Q1RQ1SO1Q1RQ1UQ1SO1Q1RQ1SO1Q1GQ1|Q1=Q1VQ26Q1}Q1aQ1}Q1MQ1|Q1=Q1DQ1|f0Q2tQ24Q2OQ14Q1:f9Q1oQ19f:Q2PQ2vO4S3Gf?O5S3HQ2qQ2rQ2sQ2;O5S3In0100000020101f=O4Q1bQ1cO1O3O2Q1`Q1UQ1SO1Q1aQ1SQ37Q2>Q1}Q1aQ1}Q1MQ1|Q1=Q1DQ1|f2Q3<Q24Q2OQ14Q1:f;Q1oQ19f<Q2PQ2QfAf9O2S3JO4fAO5S3KQ39Q3:Q3;Q2;O5n0100000020101f?O4Q1bQ1cO1O3O2O3O2n2001120000121124125Q2CQ1eQ1SO1Q1gQ1SO1n10112:0003101260000Q1`Q1SQ1uQ1DQ1;f0f?Q1nf?f9Q3GO3S3Ln0100000020000Q2Fp,2fxO1Q3?Q2;Q2;Q2Gp,2fxO1f=f<O8O2O3f0Q3CQ1QQ1:Q33Q1:Q1@Q1RQ1SO1Q1RQ1UQ1SO1Q1RQ1SO1Q1GQ1|Q1=Q1VQ26Q1}Q1aQ1}Q1MQ1|Q1=Q24Q3HQ2qf0Q2sQ2;O5f=O4Q1bQ1cO1O3O2Q1`Q1UQ1SO1Q1aQ1SQ37Q2>Q1}Q1aQ1}Q1MQ1|Q1=Q24Q3KQ39f2Q3;Q2;O5f?O4Q1bQ1cO1O3O2O3O2n2001120000121124125Q2CQ1eQ1SO1Q1gQ1SO1n10112:0003101260000Q1`Q1SQ1uQ3LQ2Fp,2fxO1Q3?Q2;Q2;Q2Gp,2fxO1f=f<O8O2O3pB012;Q3@Q1RQ1SO1Q1`Q1SQ1uQ1nf>f8Q1oQ19f9Q2PQ2bO4S3MO3Q2Fp,2fxO1Q33Q2;Q2;Q2Gp,2fxO1f<f;O8O2S3NO2Q2^Q3Bf=O1O6Q1@Q1RQ1SO1Q1RQ1UQ1SO1Q1RQ1SO1Q1GQ1|Q1=Q1VQ26Q1}Q1aQ1}Q1MQ1|Q1=Q24Q2OQ14Q1:f8Q3Mf>O5Q2]Q2^Q2_Q2;O5f<O4Q1bQ1cO1O3O2Q1`Q1UQ1SO1Q1aQ1SQ2zQ2>Q1}Q1aQ1}Q1MQ1|Q1=Q24Q2OQ14Q1:f:Q1oQ19f;Q2PQ31O4f@O5Q2|Q2}Q2~Q2;O5f>O4Q1bQ1cO1O3O2O3O2n2001120000121124125Q2CQ1eQ1SO1Q1gQ1SO1n10112:0003101260000Q3NO3en0112;01020101pB212;Q1@Q1RQ1SO1Q1RQ1UQ1SO1Q1RQ1SO1Q1GQ1|Q1=Q1VQ26Q1}Q1aQ1}Q1MQ1|Q1=Q1DQ1|Q2Ef7O1Q2jQ24Q2OQ14Q1:f7Q1oQ19f8Q2PQ2lO4S3Of=O5Q2gQ2hQ2iQ2;O5n0100000020101f;O4Q1bQ1cO1O3O2Q1`Q1UQ1SO1Q1aQ1SQ2oQ2>Q1}Q1aQ1}Q1MQ1|Q1=Q1DQ1|Q2Ef9O1Q2tQ3In0100000020101f=O4Q1bQ1cO1O3O2O3O2n2001120000121124125Q2CQ1eQ1SO1Q1gQ1SO1n10112:0003101260000Q1`Q1SQ1uQ1DQ1;Q2Ef7O1f=Q1nf=f7Q3OO3n0100000020000Q2Fp,2fxO1Q2wQ2;Q2;Q2Gp,2fxO1f;f:O8O2O3en0112;01020101pB212;Q1@Q1RQ1SO1Q1RQ1UQ1SO1Q1RQ1SO1Q1GQ1|Q1=Q1VQ26Q1}Q1aQ1}Q1MQ1|Q1=Q1DQ1|Q2Ef6O1Q2NQ24Q2OQ14Q1:f6Q1oQ19f7Q2PQ2UO4S3Pf<O5Q2IQ2LQ2MQ2;O5n0100000020101f:O4Q1bQ1cO1O3O2Q1`Q1UQ1SO1Q1aQ1SQ2[Q2>Q1}Q1aQ1}Q1MQ1|Q1=Q1DQ1|Q2Ef8O1Q2`Q24Q2OQ14Q1:f8Q1oQ19f9Q2PQ2cO4f>O5Q2]Q2^Q2_Q2;O5n0100000020101f<O4Q1bQ1cO1O3O2O3O2n2001120000121124125Q2CQ1eQ1SO1Q1gQ1SO1n10112:0003101260000Q1`Q1SQ1uQ1DQ1;Q2Ef6O1f<Q1nf<f6Q3PO3n0100000020001Q2Fp,2fxO1Q1sQ2;Q2;Q2Gp,2fxO1f:f9O8O2O3eQ2Ef4O1Q1DQ1DQ1@Q1RQ1SO1Q1RQ1UQ1SO1Q1RQ1SO1Q1GQ1|Q1=Q1VQ26Q1}Q1aQ1}Q1MQ1|Q1=Q1DQ1|Q2Ef8O1Q2`Q24Q2OQ14Q1:f8Q1oQ19f9Q2aQ2xO4S3Qf>O5Q2]Q2^Q2_Q2;O5n0100000020101f<O4Q1bQ1cO1O3O2Q1`Q1UQ1SO1Q1aQ1SQ2zQ2>Q1}Q1aQ1}Q1MQ1|Q1=Q1DQ1|Q2Ef:O1Q30Q24Q2OQ14Q1:f:Q1oQ19f;Q2Qf@f9O2S3RQ32O4f@O5Q2|Q2}Q2~Q2;O5n0100000020101f>O4Q1bQ1cO1O3O2O3O2n2001120000121124125Q2CQ1eQ1SO1Q1gQ1SO1n10112:0003101260000Q1`Q1SQ1uQ1DQ1;Q2Ef8O1f>Q1nf>f8Q3QO3n0100000020001Q2Fp,2fxO1Q33Q2;Q2;Q2Gp,2fxO1f<f;O8O2O3f0Q2Ef7O1Q1DQ1DQ1@Q1RQ1SO1Q1RQ1UQ1SO1Q1RQ1SO1Q1GQ1|Q1=Q1VQ26Q1}Q1aQ1}Q1MQ1|Q1=Q1DQ1|f0Q2tQ24Q2OQ14Q1:f9Q1oQ19f:Q2uQ2PO4S3Sf?O5S3TQ2qQ2rQ2sQ2;O5S3Un0100000020101f=O4Q1bQ1cO1O3O2Q1`Q1UQ1SO1Q1aQ1SQ37Q2>Q1}Q1aQ1}Q1MQ1|Q1=Q1DQ1|f2Q3<Q24Q2OQ14Q1:f;Q1oQ19f<Q2QfAf:O2S3VQ2PO4fAO5S3WQ39Q3:Q3;Q2;O5n0100000020101f?O4Q1bQ1cO1O3O2O3O2n2001120000121124125Q2CQ1eQ1SO1Q1gQ1SO1n10112:0003101260000Q1`Q1SQ1uQ1DQ1;f0f?Q1nf?f9Q3SO3S3Xn0100000020000Q2Fp,2fxO1Q3?Q2;Q2;Q2Gp,2fxO1f=f<O8O2O3f0Q3CQ1QQ1:Q33Q1:Q1@Q1RQ1SO1Q1RQ1UQ1SO1Q1RQ1SO1Q1GQ1|Q1=Q1VQ26Q1}Q1aQ1}Q1MQ1|Q1=Q24Q3TQ2qf0Q2sQ2;O5f=O4Q1bQ1cO1O3O2Q1`Q1UQ1SO1Q1aQ1SQ37Q2>Q1}Q1aQ1}Q1MQ1|Q1=Q24Q3WQ39f2Q3;Q2;O5f?O4Q1bQ1cO1O3O2O3O2n2001120000121124125Q2CQ1eQ1SO1Q1gQ1SO1n10112:0003101260000Q1`Q1SQ1uQ3XQ2Fp,2fxO1Q3?Q2;Q2;Q2Gp,2fxO1f=f<O8O2O3pB012;Q3@Q1RQ1SO1Q1`Q1SQ1uQ1nf>f8Q1oQ19f9Q2aQ2PO4S3YO3Q2Fp,2fxO1Q33Q2;Q2;Q2Gp,2fxO1f<f;O8O2S3ZO2Q2^Q3Bf=O1O6Q1@Q1RQ1SO1Q1RQ1UQ1SO1Q1RQ1SO1Q1GQ1|Q1=Q1VQ26Q1}Q1aQ1}Q1MQ1|Q1=Q24Q2OQ14Q1:f8Q3Yf>O5Q2]Q2^Q2_Q2;O5f<O4Q1bQ1cO1O3O2Q1`Q1UQ1SO1Q1aQ1SQ2zQ2>Q1}Q1aQ1}Q1MQ1|Q1=Q24Q2OQ14Q1:f:Q1oQ19f;Q3RQ2PO4f@O5Q2|Q2}Q2~Q2;O5f>O4Q1bQ1cO1O3O2O3O2n2001120000121124125Q2CQ1eQ1SO1Q1gQ1SO1n10112:0003101260000Q3ZO3en0112;01020101pB212;Q1@Q1RQ1SO1Q1RQ1UQ1SO1Q1RQ1SO1Q1GQ1|Q1=Q1VQ26Q1}Q1aQ1}Q1MQ1|Q1=Q1DQ1|Q2Ef7O1Q2jQ24Q2OQ14Q1:f7Q1oQ19f8Q2kQ2PO4S3[f=O5Q2gQ2hQ2iQ2;O5n0100000020101f;O4Q1bQ1cO1O3O2Q1`Q1UQ1SO1Q1aQ1SQ2oQ2>Q1}Q1aQ1}Q1MQ1|Q1=Q1DQ1|Q2Ef9O1Q2tQ3Un0100000020101f=O4Q1bQ1cO1O3O2O3O2n2001120000121124125Q2CQ1eQ1SO1Q1gQ1SO1n10112:0003101260000Q1`Q1SQ1uQ1DQ1;Q2Ef7O1f=Q1nf=f7Q3[O3n0100000020000Q2Fp,2fxO1Q2wQ2;Q2;Q2Gp,2fxO1f;f:O8O2O3eQ2Ef7O1Q1DQ1DQ1@Q1RQ1SO1Q1RQ1UQ1SO1Q1RQ1SO1Q1GQ1|Q1=Q1VQ26Q1}Q1aQ1}Q1MQ1|Q1=Q1DQ1|f0Q2tQ24Q2OQ14Q1:f9Q1oQ19f:Q2uQ2vO4S3\f?O5S3]Q2qQ2rQ2sQ2;O5S3^n0100000020101f=O4Q1bQ1cO1O3O2Q1`Q1UQ1SO1Q1aQ1SQ37Q2>Q1}Q1aQ1}Q1MQ1|Q1=Q1DQ1|f2Q3<Q24Q2OQ14Q1:f;Q1oQ19f<Q3VQ3JO4fAO5S3_Q39Q3:Q3;Q2;O5n0100000020101f?O4Q1bQ1cO1O3O2O3O2n2001120000121124125Q2CQ1eQ1SO1Q1gQ1SO1n10112:0003101260000Q1`Q1SQ1uQ1DQ1;f0f?Q1nf?f9Q3\O3S3`n0100000020000Q2Fp,2fxO1Q3?Q2;Q2;Q2Gp,2fxO1f=f<O8O2O3f0Q3CQ1QQ1:Q33Q1:Q1@Q1RQ1SO1Q1RQ1UQ1SO1Q1RQ1SO1Q1GQ1|Q1=Q1VQ26Q1}Q1aQ1}Q1MQ1|Q1=Q24Q3]Q2qf0Q2sQ2;O5f=O4Q1bQ1cO1O3O2Q1`Q1UQ1SO1Q1aQ1SQ37Q2>Q1}Q1aQ1}Q1MQ1|Q1=Q24Q3_Q39f2Q3;Q2;O5f?O4Q1bQ1cO1O3O2O3O2n2001120000121124125Q2CQ1eQ1SO1Q1gQ1SO1n10112:0003101260000Q1`Q1SQ1uQ3`Q2Fp,2fxO1Q3?Q2;Q2;Q2Gp,2fxO1f=f<O8O2O3pB012;Q3@Q1RQ1SO1Q1`Q1SQ1uQ1nf>f8Q1oQ19f9Q2aQ2bO4S3aO3Q2Fp,2fxO1Q33Q2;Q2;Q2Gp,2fxO1f<f;O8O2S3bO2Q2^Q3Bf=O1O6Q1@Q1RQ1SO1Q1RQ1UQ1SO1Q1RQ1SO1Q1GQ1|Q1=Q1VQ26Q1}Q1aQ1}Q1MQ1|Q1=Q24Q2OQ14Q1:f8Q3af>O5Q2]Q2^Q2_Q2;O5f<O4Q1bQ1cO1O3O2Q1`Q1UQ1SO1Q1aQ1SQ2zQ2>Q1}Q1aQ1}Q1MQ1|Q1=Q24Q2OQ14Q1:f:Q1oQ19f;Q3RQ31O4f@O5Q2|Q2}Q2~Q2;O5f>O4Q1bQ1cO1O3O2O3O2n2001120000121124125Q2CQ1eQ1SO1Q1gQ1SO1n10112:0003101260000Q3bO3en0112;01020101pB212;Q1@Q1RQ1SO1Q1RQ1UQ1SO1Q1RQ1SO1Q1GQ1|Q1=Q1VQ26Q1}Q1aQ1}Q1MQ1|Q1=Q1DQ1|Q2Ef7O1Q2jQ24Q2OQ14Q1:f7Q1oQ19f8Q2kQ2lO4S3cf=O5Q2gQ2hQ2iQ2;O5n0100000020101f;O4Q1bQ1cO1O3O2Q1`Q1UQ1SO1Q1aQ1SQ2oQ2>Q1}Q1aQ1}Q1MQ1|Q1=Q1DQ1|Q2Ef9O1Q2tQ3^n0100000020101f=O4Q1bQ1cO1O3O2O3O2n2001120000121124125Q2CQ1eQ1SO1Q1gQ1SO1n10112:0003101260000Q1`Q1SQ1uQ1DQ1;Q2Ef7O1f=Q1nf=f7Q3cO3n0100000020000Q2Fp,2fxO1Q2wQ2;Q2;Q2Gp,2fxO1f;f:O8O2O3en0112;01020101pB212;Q1@Q1RQ1SO1Q1RQ1UQ1SO1Q1RQ1SO1Q1GQ1|Q1=Q1VQ26Q1}Q1aQ1}Q1MQ1|Q1=Q1DQ1|Q2Ef6O1Q2NQ24Q2OQ14Q1:f6Q1oQ19f7Q2RQ2UO4S3df<O5Q2IQ2LQ2MQ2;O5n0100000020101f:O4Q1bQ1cO1O3O2Q1`Q1UQ1SO1Q1aQ1SQ2[Q2>Q1}Q1aQ1}Q1MQ1|Q1=Q1DQ1|Q2Ef8O1Q2`Q24Q2OQ14Q1:f8Q1oQ19f9Q2aQ2cO4f>O5Q2]Q2^Q2_Q2;O5n0100000020101f<O4Q1bQ1cO1O3O2O3O2n2001120000121124125Q2CQ1eQ1SO1Q1gQ1SO1n10112:0003101260000Q1`Q1SQ1uQ1DQ1;Q2Ef6O1f<Q1nf<f6Q3dO3n0100000020001Q2Fp,2fxO1Q1sQ2;Q2;Q2Gp,2fxO1f:f9O8O2O3en0112;01020101pB212;Q1iQ14f3Q1mO3g011oS3ef3O1O6Q2eQ3ef4O1O6Q1@Q1RQ1SO1Q1RQ1UQ1SO1Q1RQ1SO1Q1GQ1|Q1=Q1VQ26Q1}Q1aQ1}Q1MQ1|Q1=Q1DQ1|Q2Ef5O1Q24f;Q1wQ1uf;Q2Fp,2fxO1f:Q2;Q2;Q2Gp,2fxO1f9f8O8S3fO1S3gQ2JQ19f:Q2KO3S3hQ1zQ3fO1S3iQ2;O5Q24Q2OQ14Q1:f5Q1oQ19f6Q1DQ1:Q2Ef4O1Q2PQ2Qf;f4O2n0100000020000Q1DQ1:Q2Ef3O1Q2PQ2Qf;f3O2n0100000020000O4f;O5Q3gQ3hQ3iQ2;O5n0100000020101f9O4Q1bQ1cO1O3O2Q1`Q1UQ1SO1Q1aQ1SQ1uQ2VQ2WQ2XQ2;Q2YQ2Zf0f:O8Q2>Q1}Q1aQ1}Q1MQ1|Q1=Q1DQ1|Q2Ef7O1Q2jQ24Q2OQ14Q1:f7Q1oQ19f8Q1DQ1:Q2Ef6O1Q2PQ2kn0100000020000Q2mO4f=O5Q2gQ2hQ2iQ2;O5n0100000020101f;O4Q1bQ1cO1O3O2O3O2n2001120000121124125Q2CQ1eQ1SO1Q1gQ1SO1n10112:0003101260000Q1`Q1SQ1uQ1DQ1;Q2Ef5O1f;Q1nf;f5Q1oQ19f6Q1pf;f4O2Q1pf;f3O2O4O3S3jn0100000020000Q2Fp,2fxO1Q1rf:Q1PO2S3kQ2;Q2;Q2Gp,2fxO1f9f8O8O2O3eQ1iQ14f5Q1mO3S3lQ3ef5O1O6Q1@Q1RQ1SO1Q1RQ1UQ1SO1Q1RQ1SO1Q1RQ1~Q1VQ20f<Q21Q2KQ2DQ24Q1vQ1Xp,2fxf;f:f9f8O5S3mO1Q1wQ3mO1Q1xQ3mO1Q1zQ3mO1Q1yQ3mO1O5O3Q1[Q3mO1S3nO3Q1GQ1|Q1=Q1VQ27Q1`Q1UQ1SO1Q1aQ1SQ1uQ28f1O1Q29f1O1Q2:f1O1Q2;Q2<f1O1Q2=f1O1f0Q1{Q1Xp,2fxf>f=f<f;O5S3oO1O8Q2?O3O2n2001120000121124125Q1fQ1hn1011200003111260000Q2CQ1eQ1SO1Q1gQ1SO1n10112:0003101260000Q1`Q1SQ1Xp,2fxQ1DQ1;Q3lf;Q3jn0100000020000Q3kf9f8O5O2S3pO3eQ1Lf7O1f0O6Q1@Q1RQ1SO1Q1RQ1UQ1SO1Q1RQ1SO1Q1<Q1JQ1VQ1Lf7O1Q1GQ1HQ1IQ1Vf0Q1RQ1~Q1VQ20f?Q21Q23f1Q24Q1vQ3oO1Q1wQ3oO1Q1xQ3oO1Q1zQ3oO1Q1yQ3oO1O5O3Q1[Q3oO1O3Q1GQ1|Q1=Q1VQ27Q1`Q1UQ1SO1Q1aQ1SQ1uQ28f1O1Q29f1O1Q2:f1O1Q2;Q2<f1O1Q2=f1O1f0Q1{Q1Xp,2fxfAf@f?f>O5O1O8Q2?O3O2n2001120000121124125Q1fQ1hn1011200003111260000n2001127000121128129Q1DQ1VQ2Af7O1Q1fQ1hn0100000020000n10112000021112700Q2CQ1eQ1SO1Q1gQ1SO1n10112:0003101260000Q3pO3eQ1Ef7O1f1O6Q1@Q1RQ1SO1Q1TQ1SQ1Wf<Q3mf7O3O2Q3pO3S3qeQ3qeQ1Bf<f:O2f2O6Q1@Q1RQ1SO1Q1TQ1SQ1<Q1>Q1VQ1Bf<g013\Q3mO1S3rO2Q1Wf=Q1\f0O3S3sQ1<Q1>Q1VQ1Zf<Q3nQ3rO3Q3sQ1<Q1>Q1VQ1^f<Q3nQ3rO3Q3sQ1RQ1SQ1VQ1_f<Q3nQ3rO3Q1dQ1fQ1hn1011200003101210000n10112000021012200n10112000021012201n10112000021012201O2Q3pO3eQ1@Q1RQ1SO1g014Yf<Q3mO2Q1`Q1SQ1Xp,2fxQ1DQ1;Q1iQ14f5Q1jQ14Q1kQ1lg015UQ14Q1kO2dO3O3f;Q3jn0100000020000Q3kf9f8O5O2O3ei2A7HdecodepB012Ai2B6HecallpB012Bi2C6HfetchpB012Ci2D3rs2pB012Di2E3rs1pB012Ei2F2rdpB012Fi2G2oppB012GpB0122i2H3rompB012Hi2I3mempB012Ii2J2pcpB012Ji2K4regspB012Ki2L4segspB012Lo").
Qed.

Lemma step_mul32_gen : forall segs regs pc mem rom w op rd rs1 rs2,
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Mul32 op rd rs1 rs2, 4%Z) ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (if bv_eqb rd 0 then regs
                   else regupd regs rd (sext 64 (mul_div op (low32 (getr regs rs1)) (low32 (getr regs rs2)))))
                  (v_addi pc 4) mem rom).
Proof.
  ltac2:(KReplay.run1 (kr_t_PropExec ()) [] "p%1p%2p%3p'2g0000g000PO1g001Og002;S10g002YS11g003>S12g003cS13O1O1O1S14g004HS15Q10Q12Q12Q12Q12Q12Q12Q13O1O1S16O1S17O1O1S18O1O1S19O1S1:O2S1;Q1:Q1:g004kS1<Q15Q10Q17O1O1O1pB1000S1=Q1=Q15Q10Q18O1S1>O1S1?g018_Q15Q14O1S1@Q1@Q1@g0069S1AQ1<Q1?O1S1Bg006SS1Cf9f7O2g007US1DQ1?f4O2O3Q1Ag0087S1Eg008WS1Ff5O1g009WS1GO3Q1AQ1<g00:7S1Hg00:WS1Ig00;CS1JO2S1KO1S1Lg00;aS1Mf6O1Q1DQ1Kg00<RS1NQ1IQ1Jg01:aS1Of5f4f3f2O4g00=^S1PQ16O1S1QO4O2O3g00><S1RQ1BQ1DQ1?f7O2Q1BQ1Ag00>ZS1Sg00?bS1TO1g00@iS1UQ1TQ1<Q1?Q1Sg00B3S1VQ1TO1O1S1Wf0g00C:S1Xf>g00DFS1Yp,2fxf=f<f;f:O5f0O3S1ZQ1<Q1?Q1Wg00EjS1[f=g00FoS1\Q1Yp,2fxf<f;f:f9O5S1]O1S1^f;O3Q1ZQ1<Q1?Q1Wg00GmS1_f=Q1^f;O3Q1ZQ1SQ1TQ1Wg00I3S1`f=Q1^f;O3g00J8S1aQ1VQ1TO1g00K@S1bQ1Tf0g00LGS1cg00LgS1dO1O3O2S1eg00MlS1fQ1VQ1TO1O1S1gg00O4S1hQ1VQ1TO1O1S1ii201xi213st'n1011200003101210000i221wn10112000021012200n10112000021012201n10112000021012201O2Q1aQ1TQ1Yp,2fxQ1EQ1;g00P<S1jQ14f6g00PiS1kQ14g00QLS1lg00QjS1mO3S1nO3f<g00RFS1of<f6g016dS1pQ1>Q19g01:7S1qQ1>f7g0187S1rg00TTS1sf<f5O2O1Q1rQ1sf<f4O2O1O4O3O3S1tn0100000020000g00V8S1uf;Q1QO2S1vf:f9O5O2S1wO3i231opB0123Q1RQ1EQ1GQ1EQ1AQ1SQ1TO1Q1SQ1VQ1TO1Q1SQ1TO1Q1EQ1Wf0Q1aQ1VQ1TO1Q1bQ1Tg00W^S1xg00XeS1yQ1]O1g00YdS1zQ1]O1g00ZdS1{Q1]O1Q1DQ1:g00[eQ1]Q1kQ14Q1PQ11Q17O1O1Q1mO3O2O2g00\cS1|Q1]O1g00]bS1}Q1]O1Q1^g00^aS1~Q1]O1O8Q1cQ1dO1O3O2Q1<Q1KQ1WQ1Mf8O1Q1HQ1IQ1JQ1Wf0Q1SQ1VQ1Hg00__S20Q1=O2S21O1S22Q1Wg00`HS23f@g00aSS24g00b:S25Q19f0O2S26f1g00b`S27Q1yQ1Yp,2fxf?f>f=f<O5S28O1Q1zQ28O1Q1{Q28O1Q1}Q28O1Q1|Q28O1O5O3Q1\Q28O1O3Q1HQ20Q1=Q1Wg00cIS29Q21f0O2S2:Q1aQ1VQ1TO1Q1bQ1TQ1xg00dMS2;f1O1g00e6S2<f1O1g00e`S2=f1O1g00fGQ1:O1S2>g00fiS2?f1O1g00gRS2@f1O1f0Q1~Q1Yp,2fxfBfAf@f?O5O1O8g00h;S2AQ21f2O2S2BO3O2i241ci252m'n2001120000121124125Q1gQ1ii266reportn1011200003111260000i271pi281ii293iszn2001127000121128129S2CQ1EQ1Wg00iBS2Df8O1Q1gQ1in0100000020000S2En10112000021112700n0100000020101Q1aQ1TQ29Q1Tf0O2O2S2FQ1fQ1TO1Q1hQ1TO1i2:1rn10112:0003101260000Q1wO3i2;1bpB012;Q1RQ1LQ1DQ1KQ1NQ1IQ1JQ1Of6f5f4f3O4S2GQ1QO4O2Q1LQ1AQ1SQ1TO1Q1SQ1VQ1TO1Q1SQ1TO1Q1<Q1KQ1Wf0Q2CQ2En10112000021112700Q2FQ1fQ1TO1Q1hQ1TO1n10112:0003101260000Q1wO3pB0123Q1RQ1Eg00j;S2Hf5O1Q1EQ1AQ1SQ1TO1Q1SQ1VQ1TO1Q1SQ1TO1Q1HQ20Q1=Q1WQ29Q21Q1bQ21Q1NQ20Q1=Q1EQ20Q2Hf6O1Q27f<Q1zQ1xf<g00jcS2Ip,2fxO1f;Q2>Q2>g00lJS2Jp,2fxO1f:f9O8S2KO1S2Lg00n0S2MQ19f;Q25Q19Q1QO2S2NO3S2OQ1}Q2KO1S2PQ2>O5S2QQ27g00nUS2RQ14Q1:f6Q1pQ1>Q19Q1qQ1>f7Q1rQ1EQ1:Q2Hf5O1Q25Q19Q1lO2S2Sg00oES2Tf<f5O2S2Un0100000020000O1S2VQ1rQ1EQ1:Q2Hf4O1Q2SQ2Tf<f4O2S2Wn0100000020000O1S2XO4O3f<O5Q2LQ2OQ2PQ2>O5n0100000020101f:O4Q1cQ1dO1O3O2Q1aQ1VQ1TO1Q1bQ1TQ1xQ20Q1;f1f4i2<6c_regsi2=7c_fregsi2>4c_pci2?6c_fcsri2@6c_resvn0112400015012<12=12>12?12@S2YQ20Q1;f1f3n0112400015012<12=12>12?12@S2ZQ20Q1:f1f2n0112400015012<12=12>12?12@S2[Q2>Q20Q1<Q1:O1f1f0n0112400015012<12=12>12?12@S2\Q20Q1?f1f1n0112400015012<12=12>12?12@S2]f0f;O8S2^Q2AQ21Q1bQ21Q1NQ20Q1=Q1EQ20Q2Hf8O1Q27f>Q1zQ1xf>Q2Ip,2fxO1f=Q2>Q2>Q2Jp,2fxO1f<f;O8S2_O1S2`Q2MQ19f=Q2NO3S2aQ1}Q2_O1S2bQ2>O5S2cQ27Q2RQ14Q1:f8Q1pQ1>Q19Q1qQ1>f9Q1rQ1EQ1:Q2Hf7O1Q2SQ2Tf>f7O2S2dn0100000020000O1Q1rQ1EQ1:Q2Hf6O1Q2SQ2Tf>f6O2S2en0100000020000O1S2fO4O3f>O5Q2`Q2aQ2bQ2>O5n0100000020101f<O4Q1cQ1dO1O3O2O3O2n2001120000121124125Q2FQ1fQ1TO1Q1hQ1TO1n10112:0003101260000S2gQ1aQ1TQ1xQ1EQ1;f0f<Q1tn0100000020000Q2Ip,2fxO1Q1vQ2>Q2>Q2Jp,2fxO1f:f9O8O2O3pB012;Q1RQ1EQ2Hf4O1Q1EQ1AQ1SQ1TO1Q2gQ1aQ1TQ1xQ1EQ1;Q2Hf6O1f<Q1of<f6Q1pQ1>Q19Q1qQ1>f7Q1rQ1EQ1:f0Q2SQ2Un0100000020000O1Q1rQ1EQ1:Q1jQ14f4Q1nO3S2hQ2SQ2Wn0100000020000O1O4O3O3n0100000020001Q2Ip,2fxO1Q1vQ2>Q2>Q2Jp,2fxO1f:f9O8O2O3pB012;Q1RQ1EQ2Hf3O1Q1EQ1AQ1SQ1TO1Q2gQ1aQ1TQ1xQ1EQ1;Q2Hf6O1f<Q1of<f6Q1pQ1>Q19Q1qQ1>f7Q2VQ1rQ1EQ1:f0Q2SQ2Wn0100000020000O1O4O3O3n0100000020001Q2Ip,2fxO1Q1vQ2>Q2>Q2Jp,2fxO1f:f9O8O2O3pB012;Q2Hf4O1Q1EQ1EQ1AQ1SQ1TO1Q1SQ1VQ1TO1Q1SQ1TO1Q1HQ20Q1=Q1WQ29Q21Q1bQ21Q1NQ20Q1=Q1EQ20Q2Hf7O1Q27f=Q1zQ1xf=Q2Ip,2fxO1f<Q2>Q2>Q2Jp,2fxO1f;f:O8S2iO1S2jQ2MQ19f<Q2NO3S2kQ1}Q2iO1S2lQ2>O5S2mQ27Q2RQ14Q1:f7Q1pQ1>Q19Q1qQ1>f8Q1rQ1EQ1:f0Q2SQ2Tf=f6O2S2nn0100000020000O1Q1rQ1EQ1:Q2Hf5O1Q2SQ2Tf=f5O2S2on0100000020000O1S2pO4O3S2qf=O5Q2jQ2kQ2lQ2>O5n0100000020101f;O4Q1cQ1dO1O3O2Q1aQ1VQ1TO1Q1bQ1TQ1xQ2YQ2ZQ2[Q2>Q2\Q2]f0f<O8S2rQ2AQ21Q1bQ21Q1NQ20Q1=Q1EQ20Q2Hf9O1Q27f?Q1zQ1xf?Q2Ip,2fxO1f>Q2>Q2>Q2Jp,2fxO1f=f<O8S2sO1S2tQ2MQ19f>Q2NO3S2uQ1}Q2sO1S2vQ2>O5S2wQ27Q2RQ14Q1:f9Q1pQ1>Q19Q1qQ1>f:Q1rQ1EQ1:f2Q2SQ2Tf?f8O2S2xn0100000020000O1Q1rQ1EQ1:Q2Hf7O1Q2SQ2Tf?f7O2S2yn0100000020000O1O4O3f?O5Q2tQ2uQ2vQ2>O5n0100000020101f=O4Q1cQ1dO1O3O2O3O2n2001120000121124125Q2FQ1fQ1TO1Q1hQ1TO1n10112:0003101260000Q1aQ1TQ1xQ1EQ1;Q2Hf7O1f=Q1of=f7Q2qO3n0100000020001Q2Ip,2fxO1Q1uf<Q1QO2S2zQ2>Q2>Q2Jp,2fxO1f;f:O8O2O3f0Q2Hf4O1Q1EQ1EQ1AQ1SQ1TO1Q1SQ1VQ1TO1Q1SQ1TO1Q1HQ20Q1=Q1WQ29Q21Q1bQ21Q1NQ20Q1=Q1EQ20Q2Hf8O1Q2cQ27Q2RQ14Q1:f8Q1pQ1>Q19Q1qQ1>f9Q1rQ2SO1S2{Q1rQ1EQ1:f0Q2SQ2en0100000020000O1S2|O4O3S2}f>O5Q2`Q2aQ2bQ2>O5n0100000020101f<O4Q1cQ1dO1O3O2Q1aQ1VQ1TO1Q1bQ1TQ1xQ2YQ2ZQ2[Q2>Q2\Q2]f0f=O8S2~Q2AQ21Q1bQ21Q1NQ20Q1=Q1EQ20Q2Hf:O1Q27f@Q1zQ1xf@Q2Ip,2fxO1f?Q2>Q2>Q2Jp,2fxO1f>f=O8S30O1S31Q2MQ19f?Q2NO3S32Q1}Q30O1S33Q2>O5S34Q27Q2RQ14Q1:f:Q1pQ1>Q19Q1qQ1>f;Q2{Q1rQ1EQ1:f2Q2SQ2Tf@f8O2S35n0100000020000O1S36O4O3f@O5Q31Q32Q33Q2>O5n0100000020101f>O4Q1cQ1dO1O3O2O3O2n2001120000121124125Q2FQ1fQ1TO1Q1hQ1TO1n10112:0003101260000Q1aQ1TQ1xQ1EQ1;Q2Hf8O1f>Q1of>f8Q2}O3n0100000020001Q2Ip,2fxO1Q1uf=Q1QO2S37Q2>Q2>Q2Jp,2fxO1f<f;O8O2O3f0Q2Hf7O1Q1EQ1EQ1AQ1SQ1TO1Q1SQ1VQ1TO1Q1SQ1TO1Q1HQ20Q1=Q1WQ29Q21Q1bQ21Q1NQ20Q1=Q1EQ20f0Q2wQ27Q2RQ14Q1:f9Q1pQ1>Q19Q1qQ1>f:Q2{Q2{O4O3S38f?O5S39Q2tQ2uQ2vQ2>O5S3:n0100000020101f=O4Q1cQ1dO1O3O2Q1aQ1VQ1TO1Q1bQ1TQ1xQ2YQ2ZQ2[Q2>Q2\Q2]f0f>O8S3;Q2AQ21Q1bQ21Q1NQ20Q1=Q1EQ20f2Q27fAQ1zQ1xfAQ2Ip,2fxO1f@Q2>Q2>Q2Jp,2fxO1f?f>O8S3<O1S3=Q2MQ19f@Q2NO3S3>Q1}Q3<O1S3?Q2>O5S3@Q27Q2RQ14Q1:f;Q1pQ1>Q19Q1qQ1>f<Q2{Q2{O4O3fAO5S3AQ3=Q3>Q3?Q2>O5n0100000020101f?O4Q1cQ1dO1O3O2O3O2n2001120000121124125Q2FQ1fQ1TO1Q1hQ1TO1n10112:0003101260000Q1aQ1TQ1xQ1EQ1;f0f?Q1of?f9Q38O3S3Bn0100000020001Q2Ip,2fxO1Q1uf>Q1QO2S3CQ2>Q2>Q2Jp,2fxO1f=f<O8O2O3f0Q1RQ1:Q37Q1:Q1AQ1SQ1TO1Q1SQ1VQ1TO1Q1SQ1TO1Q1HQ20Q1=Q1WQ29Q21Q1bQ21Q1NQ20Q1=Q27f?Q2tf0Q2vQ2>O5f=O4Q1cQ1dO1O3O2Q1aQ1VQ1TO1Q1bQ1TQ3;Q2AQ21Q1bQ21Q1NQ20Q1=Q27fAQ3=f2Q3?Q2>O5f?O4Q1cQ1dO1O3O2O3O2n2001120000121124125Q2FQ1fQ1TO1Q1hQ1TO1n10112:0003101260000Q1aQ1TQ1xf?Q2Ip,2fxO1Q3CQ2>Q2>Q2Jp,2fxO1f=f<O8O2O3pB012;g00ooS3DQ1SQ1TO1Q1aQ1TQ1xf>Q2Ip,2fxO1Q37Q2>Q2>Q2Jp,2fxO1f<f;O8O2S3EO2Q2ag010IS3Ff=O1O6Q1AQ1SQ1TO1Q1SQ1VQ1TO1Q1SQ1TO1Q1HQ20Q1=Q1WQ29Q21Q1bQ21Q1NQ20Q1=Q2cf<O4Q1cQ1dO1O3O2Q1aQ1VQ1TO1Q1bQ1TQ2~Q2AQ21Q1bQ21Q1NQ20Q1=Q34f>O4Q1cQ1dO1O3O2O3O2n2001120000121124125Q2FQ1fQ1TO1Q1hQ1TO1n10112:0003101260000Q3EO3eS3GQ1RQ1:Q37Q1:Q1AQ1SQ1TO1Q1SQ1VQ1TO1Q1SQ1TO1Q1HQ20Q1=Q1WQ29Q21Q1bQ21Q1NQ20Q1=Q27Q39Q2tf0Q2vQ2>O5f=O4Q1cQ1dO1O3O2Q1aQ1VQ1TO1Q1bQ1TQ3;Q2AQ21Q1bQ21Q1NQ20Q1=Q27Q3AQ3=f2Q3?Q2>O5f?O4Q1cQ1dO1O3O2O3O2n2001120000121124125Q2FQ1fQ1TO1Q1hQ1TO1n10112:0003101260000Q1aQ1TQ1xQ3BQ2Ip,2fxO1Q3CQ2>Q2>Q2Jp,2fxO1f=f<O8O2O3pB012;Q3DQ1SQ1TO1Q1aQ1TQ1xQ1of>f8Q1pQ1>Q19Q1qQ1>f9Q2{Q2{O4O3S3HO3Q2Ip,2fxO1Q37Q2>Q2>Q2Jp,2fxO1f<f;O8O2S3IO2Q2aQ3Ff=O1O6Q1AQ1SQ1TO1Q1SQ1VQ1TO1Q1SQ1TO1Q1HQ20Q1=Q1WQ29Q21Q1bQ21Q1NQ20Q1=Q27Q2RQ14Q1:f8Q3Hf>O5Q2`Q2aQ2bQ2>O5f<O4Q1cQ1dO1O3O2Q1aQ1VQ1TO1Q1bQ1TQ2~Q2AQ21Q1bQ21Q1NQ20Q1=Q27Q2RQ14Q1:f:Q1pQ1>Q19Q1qQ1>f;Q2{Q2{O4O3f@O5Q31Q32Q33Q2>O5f>O4Q1cQ1dO1O3O2O3O2n2001120000121124125Q2FQ1fQ1TO1Q1hQ1TO1n10112:0003101260000Q3IO3en0112;01020101pB212;Q1AQ1SQ1TO1Q1SQ1VQ1TO1Q1SQ1TO1Q1HQ20Q1=Q1WQ29Q21Q1bQ21Q1NQ20Q1=Q1EQ20Q2Hf7O1Q2mQ27Q2RQ14Q1:f7Q1pQ1>Q19Q1qQ1>f8Q2{Q2{O4O3S3Jf=O5Q2jQ2kQ2lQ2>O5n0100000020101f;O4Q1cQ1dO1O3O2Q1aQ1VQ1TO1Q1bQ1TQ2rQ2AQ21Q1bQ21Q1NQ20Q1=Q1EQ20Q2Hf9O1Q2wQ3:n0100000020101f=O4Q1cQ1dO1O3O2O3O2n2001120000121124125Q2FQ1fQ1TO1Q1hQ1TO1n10112:0003101260000Q1aQ1TQ1xQ1EQ1;Q2Hf7O1f=Q1of=f7Q3JO3n0100000020001Q2Ip,2fxO1Q2zQ2>Q2>Q2Jp,2fxO1f;f:O8O2O3eQ2Hf7O1Q1EQ1EQ1AQ1SQ1TO1Q1SQ1VQ1TO1Q1SQ1TO1Q1HQ20Q1=Q1WQ29Q21Q1bQ21Q1NQ20Q1=Q1EQ20f0Q2wQ27Q2RQ14Q1:f9Q1pQ1>Q19Q1qQ1>f:Q2{Q1rQ2yO1S3KO4O3S3Lf?O5S3MQ2tQ2uQ2vQ2>O5S3Nn0100000020101f=O4Q1cQ1dO1O3O2Q1aQ1VQ1TO1Q1bQ1TQ3;Q2AQ21Q1bQ21Q1NQ20Q1=Q1EQ20f2Q3@Q27Q2RQ14Q1:f;Q1pQ1>Q19Q1qQ1>f<Q2{Q1rQ2TfAf9O2O1S3OO4O3fAO5S3PQ3=Q3>Q3?Q2>O5n0100000020101f?O4Q1cQ1dO1O3O2O3O2n2001120000121124125Q2FQ1fQ1TO1Q1hQ1TO1n10112:0003101260000Q1aQ1TQ1xQ1EQ1;f0f?Q1of?f9Q3LO3S3Qn0100000020001Q2Ip,2fxO1Q3CQ2>Q2>Q2Jp,2fxO1f=f<O8O2O3f0Q3GQ1RQ1:Q37Q1:Q1AQ1SQ1TO1Q1SQ1VQ1TO1Q1SQ1TO1Q1HQ20Q1=Q1WQ29Q21Q1bQ21Q1NQ20Q1=Q27Q3MQ2tf0Q2vQ2>O5f=O4Q1cQ1dO1O3O2Q1aQ1VQ1TO1Q1bQ1TQ3;Q2AQ21Q1bQ21Q1NQ20Q1=Q27Q3PQ3=f2Q3?Q2>O5f?O4Q1cQ1dO1O3O2O3O2n2001120000121124125Q2FQ1fQ1TO1Q1hQ1TO1n10112:0003101260000Q1aQ1TQ1xQ3QQ2Ip,2fxO1Q3CQ2>Q2>Q2Jp,2fxO1f=f<O8O2O3pB012;Q3DQ1SQ1TO1Q1aQ1TQ1xQ1of>f8Q1pQ1>Q19Q1qQ1>f9Q2{Q1rQ2eO1S3RO4O3S3SO3Q2Ip,2fxO1Q37Q2>Q2>Q2Jp,2fxO1f<f;O8O2S3TO2Q2aQ3Ff=O1O6Q1AQ1SQ1TO1Q1SQ1VQ1TO1Q1SQ1TO1Q1HQ20Q1=Q1WQ29Q21Q1bQ21Q1NQ20Q1=Q27Q2RQ14Q1:f8Q3Sf>O5Q2`Q2aQ2bQ2>O5f<O4Q1cQ1dO1O3O2Q1aQ1VQ1TO1Q1bQ1TQ2~Q2AQ21Q1bQ21Q1NQ20Q1=Q27Q2RQ14Q1:f:Q1pQ1>Q19Q1qQ1>f;Q2{Q1rQ35O1S3UO4O3f@O5Q31Q32Q33Q2>O5f>O4Q1cQ1dO1O3O2O3O2n2001120000121124125Q2FQ1fQ1TO1Q1hQ1TO1n10112:0003101260000Q3TO3en0112;01020101pB212;Q1AQ1SQ1TO1Q1SQ1VQ1TO1Q1SQ1TO1Q1HQ20Q1=Q1WQ29Q21Q1bQ21Q1NQ20Q1=Q1EQ20Q2Hf7O1Q2mQ27Q2RQ14Q1:f7Q1pQ1>Q19Q1qQ1>f8Q2{Q1rQ2oO1S3VO4O3S3Wf=O5Q2jQ2kQ2lQ2>O5n0100000020101f;O4Q1cQ1dO1O3O2Q1aQ1VQ1TO1Q1bQ1TQ2rQ2AQ21Q1bQ21Q1NQ20Q1=Q1EQ20Q2Hf9O1Q2wQ3Nn0100000020101f=O4Q1cQ1dO1O3O2O3O2n2001120000121124125Q2FQ1fQ1TO1Q1hQ1TO1n10112:0003101260000Q1aQ1TQ1xQ1EQ1;Q2Hf7O1f=Q1of=f7Q3WO3n0100000020001Q2Ip,2fxO1Q2zQ2>Q2>Q2Jp,2fxO1f;f:O8O2O3en0112;01020101pB212;Q1AQ1SQ1TO1Q1SQ1VQ1TO1Q1SQ1TO1Q1HQ20Q1=Q1WQ29Q21Q1bQ21Q1NQ20Q1=Q1EQ20Q2Hf6O1Q2QQ27Q2RQ14Q1:f6Q1pQ1>Q19Q1qQ1>f7Q2{Q2XO4O3S3Xf<O5Q2LQ2OQ2PQ2>O5n0100000020101f:O4Q1cQ1dO1O3O2Q1aQ1VQ1TO1Q1bQ1TQ2^Q2AQ21Q1bQ21Q1NQ20Q1=Q1EQ20Q2Hf8O1Q2cQ27Q2RQ14Q1:f8Q1pQ1>Q19Q1qQ1>f9Q2{Q2fO4O3f>O5Q2`Q2aQ2bQ2>O5n0100000020101f<O4Q1cQ1dO1O3O2O3O2n2001120000121124125Q2FQ1fQ1TO1Q1hQ1TO1n10112:0003101260000Q1aQ1TQ1xQ1EQ1;Q2Hf6O1f<Q1of<f6Q3XO3n0100000020001Q2Ip,2fxO1Q1vQ2>Q2>Q2Jp,2fxO1f:f9O8O2O3eQ2Hf4O1Q1EQ1EQ1AQ1SQ1TO1Q1SQ1VQ1TO1Q1SQ1TO1Q1HQ20Q1=Q1WQ29Q21Q1bQ21Q1NQ20Q1=Q1EQ20Q2Hf8O1Q2cQ27Q2RQ14Q1:f8Q1pQ1>Q19Q1qQ1>f9Q1rQ2dO1S3YQ2|O4O3S3Zf>O5Q2`Q2aQ2bQ2>O5n0100000020101f<O4Q1cQ1dO1O3O2Q1aQ1VQ1TO1Q1bQ1TQ2~Q2AQ21Q1bQ21Q1NQ20Q1=Q1EQ20Q2Hf:O1Q34Q27Q2RQ14Q1:f:Q1pQ1>Q19Q1qQ1>f;Q1rQ2Tf@f9O2O1S3[Q36O4O3f@O5Q31Q32Q33Q2>O5n0100000020101f>O4Q1cQ1dO1O3O2O3O2n2001120000121124125Q2FQ1fQ1TO1Q1hQ1TO1n10112:0003101260000Q1aQ1TQ1xQ1EQ1;Q2Hf8O1f>Q1of>f8Q3ZO3n0100000020001Q2Ip,2fxO1Q37Q2>Q2>Q2Jp,2fxO1f<f;O8O2O3f0Q2Hf7O1Q1EQ1EQ1AQ1SQ1TO1Q1SQ1VQ1TO1Q1SQ1TO1Q1HQ20Q1=Q1WQ29Q21Q1bQ21Q1NQ20Q1=Q1EQ20f0Q2wQ27Q2RQ14Q1:f9Q1pQ1>Q19Q1qQ1>f:Q1rQ2xO1S3\Q2{O4O3S3]f?O5S3^Q2tQ2uQ2vQ2>O5S3_n0100000020101f=O4Q1cQ1dO1O3O2Q1aQ1VQ1TO1Q1bQ1TQ3;Q2AQ21Q1bQ21Q1NQ20Q1=Q1EQ20f2Q3@Q27Q2RQ14Q1:f;Q1pQ1>Q19Q1qQ1>f<Q1rQ2TfAf:O2O1S3`Q2{O4O3fAO5S3aQ3=Q3>Q3?Q2>O5n0100000020101f?O4Q1cQ1dO1O3O2O3O2n2001120000121124125Q2FQ1fQ1TO1Q1hQ1TO1n10112:0003101260000Q1aQ1TQ1xQ1EQ1;f0f?Q1of?f9Q3]O3S3bn0100000020001Q2Ip,2fxO1Q3CQ2>Q2>Q2Jp,2fxO1f=f<O8O2O3f0Q3GQ1RQ1:Q37Q1:Q1AQ1SQ1TO1Q1SQ1VQ1TO1Q1SQ1TO1Q1HQ20Q1=Q1WQ29Q21Q1bQ21Q1NQ20Q1=Q27Q3^Q2tf0Q2vQ2>O5f=O4Q1cQ1dO1O3O2Q1aQ1VQ1TO1Q1bQ1TQ3;Q2AQ21Q1bQ21Q1NQ20Q1=Q27Q3aQ3=f2Q3?Q2>O5f?O4Q1cQ1dO1O3O2O3O2n2001120000121124125Q2FQ1fQ1TO1Q1hQ1TO1n10112:0003101260000Q1aQ1TQ1xQ3bQ2Ip,2fxO1Q3CQ2>Q2>Q2Jp,2fxO1f=f<O8O2O3pB012;Q3DQ1SQ1TO1Q1aQ1TQ1xQ1of>f8Q1pQ1>Q19Q1qQ1>f9Q3YQ2{O4O3S3cO3Q2Ip,2fxO1Q37Q2>Q2>Q2Jp,2fxO1f<f;O8O2S3dO2Q2aQ3Ff=O1O6Q1AQ1SQ1TO1Q1SQ1VQ1TO1Q1SQ1TO1Q1HQ20Q1=Q1WQ29Q21Q1bQ21Q1NQ20Q1=Q27Q2RQ14Q1:f8Q3cf>O5Q2`Q2aQ2bQ2>O5f<O4Q1cQ1dO1O3O2Q1aQ1VQ1TO1Q1bQ1TQ2~Q2AQ21Q1bQ21Q1NQ20Q1=Q27Q2RQ14Q1:f:Q1pQ1>Q19Q1qQ1>f;Q3[Q2{O4O3f@O5Q31Q32Q33Q2>O5f>O4Q1cQ1dO1O3O2O3O2n2001120000121124125Q2FQ1fQ1TO1Q1hQ1TO1n10112:0003101260000Q3dO3en0112;01020101pB212;Q1AQ1SQ1TO1Q1SQ1VQ1TO1Q1SQ1TO1Q1HQ20Q1=Q1WQ29Q21Q1bQ21Q1NQ20Q1=Q1EQ20Q2Hf7O1Q2mQ27Q2RQ14Q1:f7Q1pQ1>Q19Q1qQ1>f8Q1rQ2nO1S3eQ2{O4O3S3ff=O5Q2jQ2kQ2lQ2>O5n0100000020101f;O4Q1cQ1dO1O3O2Q1aQ1VQ1TO1Q1bQ1TQ2rQ2AQ21Q1bQ21Q1NQ20Q1=Q1EQ20Q2Hf9O1Q2wQ3_n0100000020101f=O4Q1cQ1dO1O3O2O3O2n2001120000121124125Q2FQ1fQ1TO1Q1hQ1TO1n10112:0003101260000Q1aQ1TQ1xQ1EQ1;Q2Hf7O1f=Q1of=f7Q3fO3n0100000020001Q2Ip,2fxO1Q2zQ2>Q2>Q2Jp,2fxO1f;f:O8O2O3eQ2Hf7O1Q1EQ1EQ1AQ1SQ1TO1Q1SQ1VQ1TO1Q1SQ1TO1Q1HQ20Q1=Q1WQ29Q21Q1bQ21Q1NQ20Q1=Q1EQ20f0Q2wQ27Q2RQ14Q1:f9Q1pQ1>Q19Q1qQ1>f:Q3\Q3KO4O3S3gf?O5S3hQ2tQ2uQ2vQ2>O5S3in0100000020101f=O4Q1cQ1dO1O3O2Q1aQ1VQ1TO1Q1bQ1TQ3;Q2AQ21Q1bQ21Q1NQ20Q1=Q1EQ20f2Q3@Q27Q2RQ14Q1:f;Q1pQ1>Q19Q1qQ1>f<Q3`Q3OO4O3fAO5S3jQ3=Q3>Q3?Q2>O5n0100000020101f?O4Q1cQ1dO1O3O2O3O2n2001120000121124125Q2FQ1fQ1TO1Q1hQ1TO1n10112:0003101260000Q1aQ1TQ1xQ1EQ1;f0f?Q1of?f9Q3gO3S3kn0100000020000Q2Ip,2fxO1Q3CQ2>Q2>Q2Jp,2fxO1f=f<O8O2O3f0Q3GQ1RQ1:Q37Q1:Q1AQ1SQ1TO1Q1SQ1VQ1TO1Q1SQ1TO1Q1HQ20Q1=Q1WQ29Q21Q1bQ21Q1NQ20Q1=Q27Q3hQ2tf0Q2vQ2>O5f=O4Q1cQ1dO1O3O2Q1aQ1VQ1TO1Q1bQ1TQ3;Q2AQ21Q1bQ21Q1NQ20Q1=Q27Q3jQ3=f2Q3?Q2>O5f?O4Q1cQ1dO1O3O2O3O2n2001120000121124125Q2FQ1fQ1TO1Q1hQ1TO1n10112:0003101260000Q1aQ1TQ1xQ3kQ2Ip,2fxO1Q3CQ2>Q2>Q2Jp,2fxO1f=f<O8O2O3pB012;Q3DQ1SQ1TO1Q1aQ1TQ1xQ1of>f8Q1pQ1>Q19Q1qQ1>f9Q3YQ3RO4O3S3lO3Q2Ip,2fxO1Q37Q2>Q2>Q2Jp,2fxO1f<f;O8O2S3mO2Q2aQ3Ff=O1O6Q1AQ1SQ1TO1Q1SQ1VQ1TO1Q1SQ1TO1Q1HQ20Q1=Q1WQ29Q21Q1bQ21Q1NQ20Q1=Q27Q2RQ14Q1:f8Q3lf>O5Q2`Q2aQ2bQ2>O5f<O4Q1cQ1dO1O3O2Q1aQ1VQ1TO1Q1bQ1TQ2~Q2AQ21Q1bQ21Q1NQ20Q1=Q27Q2RQ14Q1:f:Q1pQ1>Q19Q1qQ1>f;Q3[Q3UO4O3f@O5Q31Q32Q33Q2>O5f>O4Q1cQ1dO1O3O2O3O2n2001120000121124125Q2FQ1fQ1TO1Q1hQ1TO1n10112:0003101260000Q3mO3en0112;01020101pB212;Q1AQ1SQ1TO1Q1SQ1VQ1TO1Q1SQ1TO1Q1HQ20Q1=Q1WQ29Q21Q1bQ21Q1NQ20Q1=Q1EQ20Q2Hf7O1Q2mQ27Q2RQ14Q1:f7Q1pQ1>Q19Q1qQ1>f8Q3eQ3VO4O3S3nf=O5Q2jQ2kQ2lQ2>O5n0100000020101f;O4Q1cQ1dO1O3O2Q1aQ1VQ1TO1Q1bQ1TQ2rQ2AQ21Q1bQ21Q1NQ20Q1=Q1EQ20Q2Hf9O1Q2wQ3in0100000020101f=O4Q1cQ1dO1O3O2O3O2n2001120000121124125Q2FQ1fQ1TO1Q1hQ1TO1n10112:0003101260000Q1aQ1TQ1xQ1EQ1;Q2Hf7O1f=Q1of=f7Q3nO3n0100000020000Q2Ip,2fxO1Q2zQ2>Q2>Q2Jp,2fxO1f;f:O8O2O3en0112;01020101pB212;Q1AQ1SQ1TO1Q1SQ1VQ1TO1Q1SQ1TO1Q1HQ20Q1=Q1WQ29Q21Q1bQ21Q1NQ20Q1=Q1EQ20Q2Hf6O1Q2QQ27Q2RQ14Q1:f6Q1pQ1>Q19Q1qQ1>f7Q1rQ2UO1Q2XO4O3S3of<O5Q2LQ2OQ2PQ2>O5n0100000020101f:O4Q1cQ1dO1O3O2Q1aQ1VQ1TO1Q1bQ1TQ2^Q2AQ21Q1bQ21Q1NQ20Q1=Q1EQ20Q2Hf8O1Q2cQ27Q2RQ14Q1:f8Q1pQ1>Q19Q1qQ1>f9Q3YQ2fO4O3f>O5Q2`Q2aQ2bQ2>O5n0100000020101f<O4Q1cQ1dO1O3O2O3O2n2001120000121124125Q2FQ1fQ1TO1Q1hQ1TO1n10112:0003101260000Q1aQ1TQ1xQ1EQ1;Q2Hf6O1f<Q1of<f6Q3oO3n0100000020001Q2Ip,2fxO1Q1vQ2>Q2>Q2Jp,2fxO1f:f9O8O2O3en0112;01020101pB212;Q1jQ14f3Q1nO3g011oS3pf3O1O6Q2hQ3pf4O1O6Q1AQ1SQ1TO1Q1SQ1VQ1TO1Q1SQ1TO1Q1HQ20Q1=Q1WQ29Q21Q1bQ21Q1NQ20Q1=Q1EQ20Q2Hf5O1Q27f;Q1zQ1xf;Q2Ip,2fxO1f:Q2>Q2>Q2Jp,2fxO1f9f8O8S3qO1S3rQ2MQ19f:Q2NO3S3sQ1}Q3qO1S3tQ2>O5Q27Q2RQ14Q1:f5Q1pQ1>Q19Q1qQ1>f6Q1rQ1EQ1:Q2Hf4O1Q2SQ2Tf;f4O2n0100000020000O1Q1rQ1EQ1:Q2Hf3O1Q2SQ2Tf;f3O2n0100000020000O1O4O3f;O5Q3rQ3sQ3tQ2>O5n0100000020101f9O4Q1cQ1dO1O3O2Q1aQ1VQ1TO1Q1bQ1TQ1xQ2YQ2ZQ2[Q2>Q2\Q2]f0f:O8Q2AQ21Q1bQ21Q1NQ20Q1=Q1EQ20Q2Hf7O1Q2mQ27Q2RQ14Q1:f7Q1pQ1>Q19Q1qQ1>f8Q1rQ1EQ1:Q2Hf6O1Q2SQ2nn0100000020000O1Q2pO4O3f=O5Q2jQ2kQ2lQ2>O5n0100000020101f;O4Q1cQ1dO1O3O2O3O2n2001120000121124125Q2FQ1fQ1TO1Q1hQ1TO1n10112:0003101260000Q1aQ1TQ1xQ1EQ1;Q2Hf5O1f;Q1of;f5Q1pQ1>Q19Q1qQ1>f6Q1rQ1sf;f4O2O1Q1rQ1sf;f3O2O1O4O3O3S3un0100000020000Q2Ip,2fxO1Q1uf:Q1QO2S3vQ2>Q2>Q2Jp,2fxO1f9f8O8O2O3eQ1jQ14f5Q1nO3S3wQ3pf5O1O6Q1AQ1SQ1TO1Q1SQ1VQ1TO1Q1SQ1TO1Q1SQ22Q1WQ23f<Q24Q2NQ2GQ27Q1yQ1Yp,2fxf;f:f9f8O5S3xO1Q1zQ3xO1Q1{Q3xO1Q1}Q3xO1Q1|Q3xO1O5O3Q1\Q3xO1S3yO3Q1HQ20Q1=Q1WQ2:Q1aQ1VQ1TO1Q1bQ1TQ1xQ2;f1O1Q2<f1O1Q2=f1O1Q2>Q2?f1O1Q2@f1O1f0Q1~Q1Yp,2fxf>f=f<f;O5S3zO1O8Q2BO3O2n2001120000121124125Q1gQ1in1011200003111260000Q2FQ1fQ1TO1Q1hQ1TO1n10112:0003101260000Q1aQ1TQ1Yp,2fxQ1EQ1;Q3wf;Q3un0100000020000Q3vf9f8O5O2S3{O3eQ1Mf7O1f0O6Q1AQ1SQ1TO1Q1SQ1VQ1TO1Q1SQ1TO1Q1<Q1KQ1WQ1Mf7O1Q1HQ1IQ1JQ1Wf0Q1SQ22Q1WQ23f?Q24Q26f1Q27Q1yQ3zO1Q1zQ3zO1Q1{Q3zO1Q1}Q3zO1Q1|Q3zO1O5O3Q1\Q3zO1O3Q1HQ20Q1=Q1WQ2:Q1aQ1VQ1TO1Q1bQ1TQ1xQ2;f1O1Q2<f1O1Q2=f1O1Q2>Q2?f1O1Q2@f1O1f0Q1~Q1Yp,2fxfAf@f?f>O5O1O8Q2BO3O2n2001120000121124125Q1gQ1in1011200003111260000n2001127000121128129Q1EQ1WQ2Df7O1Q1gQ1in0100000020000n10112000021112700Q2FQ1fQ1TO1Q1hQ1TO1n10112:0003101260000Q3{O3eQ1Ff7O1f1O6Q1AQ1SQ1TO1Q1UQ1TQ1Xf<Q3xf7O3O2Q3{O3S3|eQ3|eQ1Cf<f:O2f2O6Q1AQ1SQ1TO1Q1UQ1TQ1<Q1?Q1WQ1Cf<g013\Q3xO1S3}O2Q1Xf=Q1]f0O3S3~Q1<Q1?Q1WQ1[f<Q3yQ3}O3Q3~Q1<Q1?Q1WQ1_f<Q3yQ3}O3Q3~Q1SQ1TQ1WQ1`f<Q3yQ3}O3Q1eQ1gQ1in1011200003101210000n10112000021012200n10112000021012201n10112000021012201O2Q3{O3eQ1AQ1SQ1TO1g014Yf<Q3xO2Q1aQ1TQ1Yp,2fxQ1EQ1;Q1jQ14f5Q1kQ14Q1lQ1mg015UQ14Q1lO2dO3O3f;Q3un0100000020000Q3vf9f8O5O2O3ei2A7HdecodepB012Ai2B6HecallpB012Bi2C6HfetchpB012Ci2D3rs2pB012Di2E3rs1pB012Ei2F2rdpB012Fi2G2oppB012GpB0122i2H3rompB012Hi2I3mempB012Ii2J2pcpB012Ji2K4regspB012Ki2L4segspB012Lo").
Qed.

(** Generic branch step lemmas: taken and fall-through. *)
Lemma step_branch_tk_gen : forall segs regs pc mem rom w c rs1 rs2 (imm : bv 13),
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Branch c rs1 rs2 imm, 4%Z) ->
  branch_taken c (getr regs rs1) (getr regs rs2) = true ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst regs (btgt pc (bv_signed imm)) mem rom).
Proof.
  intros segs regs pc mem rom w c rs1 rs2 imm Hfetch Hecall Hdecode Hc.
  step_pipeline Hfetch Hecall Hdecode.
  unfold getr in Hc; rewrite ?bv_eqb0_is_x0 in Hc.
  destruct (is_x0 rs1); destruct (is_x0 rs2);
    cbv beta iota; rewrite Hc; cbv beta iota;
    rewrite b_addsext; reflexivity.
Qed.

Lemma step_branch_ft_gen : forall segs regs pc mem rom w c rs1 rs2 (imm : bv 13),
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Branch c rs1 rs2 imm, 4%Z) ->
  branch_taken c (getr regs rs1) (getr regs rs2) = false ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst regs (v_addi pc 4) mem rom).
Proof.
  intros segs regs pc mem rom w c rs1 rs2 imm Hfetch Hecall Hdecode Hc.
  step_pipeline Hfetch Hecall Hdecode.
  unfold getr in Hc; rewrite ?bv_eqb0_is_x0 in Hc.
  destruct (is_x0 rs1); destruct (is_x0 rs2);
    cbv beta iota; rewrite Hc; cbv beta iota;
    rewrite b_npc4; reflexivity.
Qed.

(* ================================================================= *)
(* Per-instruction step lemmas                                       *)
(* ================================================================= *)

Lemma step_addi : forall segs regs pc mem rom w rd rs (imm : bv 12),
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (OpImm ALU_ADD rd rs imm, 4%Z) ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (if bv_eqb rd 0 then regs else regupd regs rd (v_addi (getr regs rs) (bv_signed imm))) (v_addi pc 4) mem rom).
Proof.
  intros. erewrite step_opimm_gen by eassumption.
  rewrite alu_addi. reflexivity.
Qed.

Lemma step_andi : forall segs regs pc mem rom w rd rs (imm : bv 12),
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (OpImm ALU_AND rd rs imm, 4%Z) ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (if bv_eqb rd 0 then regs else regupd regs rd (v_andi (getr regs rs) (bv_signed imm))) (v_addi pc 4) mem rom).
Proof.
  intros. erewrite step_opimm_gen by eassumption.
  rewrite alu_andi. reflexivity.
Qed.

Lemma step_ori : forall segs regs pc mem rom w rd rs (imm : bv 12),
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (OpImm ALU_OR rd rs imm, 4%Z) ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (if bv_eqb rd 0 then regs else regupd regs rd (v_ori (getr regs rs) (bv_signed imm))) (v_addi pc 4) mem rom).
Proof.
  intros. erewrite step_opimm_gen by eassumption.
  rewrite alu_ori. reflexivity.
Qed.

Lemma step_xori : forall segs regs pc mem rom w rd rs (imm : bv 12),
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (OpImm ALU_XOR rd rs imm, 4%Z) ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (if bv_eqb rd 0 then regs else regupd regs rd (v_xori (getr regs rs) (bv_signed imm))) (v_addi pc 4) mem rom).
Proof.
  intros. erewrite step_opimm_gen by eassumption.
  rewrite alu_xori. reflexivity.
Qed.

Lemma step_sltiu : forall segs regs pc mem rom w rd rs (imm : bv 12),
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (OpImm ALU_SLTU rd rs imm, 4%Z) ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (if bv_eqb rd 0 then regs else regupd regs rd (v_sltiu (getr regs rs) (bv_signed imm))) (v_addi pc 4) mem rom).
Proof.
  intros. erewrite step_opimm_gen by eassumption.
  rewrite alu_sltiu. reflexivity.
Qed.

Lemma step_slti : forall segs regs pc mem rom w rd rs (imm : bv 12),
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (OpImm ALU_SLT rd rs imm, 4%Z) ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (if bv_eqb rd 0 then regs else regupd regs rd (v_slti (getr regs rs) (bv_signed imm))) (v_addi pc 4) mem rom).
Proof.
  intros. erewrite step_opimm_gen by eassumption.
  rewrite alu_slti. reflexivity.
Qed.

Lemma step_slli : forall segs regs pc mem rom w rd rs (sh : bv 6),
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (ShiftImm ALU_SLL rd rs sh, 4%Z) ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (if bv_eqb rd 0 then regs else regupd regs rd (v_slli (getr regs rs) (bv_unsigned sh))) (v_addi pc 4) mem rom).
Proof.
  intros. erewrite step_shiftimm_gen by eassumption.
  rewrite alu_slli. reflexivity.
Qed.

Lemma step_srli : forall segs regs pc mem rom w rd rs (sh : bv 6),
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (ShiftImm ALU_SRL rd rs sh, 4%Z) ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (if bv_eqb rd 0 then regs else regupd regs rd (v_srli (getr regs rs) (bv_unsigned sh))) (v_addi pc 4) mem rom).
Proof.
  intros. erewrite step_shiftimm_gen by eassumption.
  rewrite alu_srli. reflexivity.
Qed.

Lemma step_srai : forall segs regs pc mem rom w rd rs (sh : bv 6),
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (ShiftImm ALU_SRA rd rs sh, 4%Z) ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (if bv_eqb rd 0 then regs else regupd regs rd (v_srai (getr regs rs) (bv_unsigned sh))) (v_addi pc 4) mem rom).
Proof.
  intros. erewrite step_shiftimm_gen by eassumption.
  rewrite alu_srai. reflexivity.
Qed.

Lemma step_add : forall segs regs pc mem rom w rd rs1 rs2,
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Op ALU_ADD rd rs1 rs2, 4%Z) ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (if bv_eqb rd 0 then regs else regupd regs rd (v_add (getr regs rs1) (getr regs rs2))) (v_addi pc 4) mem rom).
Proof.
  intros. erewrite step_op_gen by eassumption.
  rewrite alu_add. reflexivity.
Qed.

Lemma step_sub : forall segs regs pc mem rom w rd rs1 rs2,
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Op ALU_SUB rd rs1 rs2, 4%Z) ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (if bv_eqb rd 0 then regs else regupd regs rd (v_sub (getr regs rs1) (getr regs rs2))) (v_addi pc 4) mem rom).
Proof.
  intros. erewrite step_op_gen by eassumption.
  rewrite alu_sub. reflexivity.
Qed.

Lemma step_slt : forall segs regs pc mem rom w rd rs1 rs2,
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Op ALU_SLT rd rs1 rs2, 4%Z) ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (if bv_eqb rd 0 then regs else regupd regs rd (v_slt (getr regs rs1) (getr regs rs2))) (v_addi pc 4) mem rom).
Proof.
  intros. erewrite step_op_gen by eassumption.
  rewrite alu_slt. reflexivity.
Qed.

Lemma step_sltu : forall segs regs pc mem rom w rd rs1 rs2,
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Op ALU_SLTU rd rs1 rs2, 4%Z) ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (if bv_eqb rd 0 then regs else regupd regs rd (v_sltu (getr regs rs1) (getr regs rs2))) (v_addi pc 4) mem rom).
Proof.
  intros. erewrite step_op_gen by eassumption.
  rewrite alu_sltu. reflexivity.
Qed.

Lemma step_and : forall segs regs pc mem rom w rd rs1 rs2,
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Op ALU_AND rd rs1 rs2, 4%Z) ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (if bv_eqb rd 0 then regs else regupd regs rd (v_and (getr regs rs1) (getr regs rs2))) (v_addi pc 4) mem rom).
Proof.
  intros. erewrite step_op_gen by eassumption.
  rewrite alu_and. reflexivity.
Qed.

Lemma step_or : forall segs regs pc mem rom w rd rs1 rs2,
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Op ALU_OR rd rs1 rs2, 4%Z) ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (if bv_eqb rd 0 then regs else regupd regs rd (v_or (getr regs rs1) (getr regs rs2))) (v_addi pc 4) mem rom).
Proof.
  intros. erewrite step_op_gen by eassumption.
  rewrite alu_or. reflexivity.
Qed.

Lemma step_xor : forall segs regs pc mem rom w rd rs1 rs2,
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Op ALU_XOR rd rs1 rs2, 4%Z) ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (if bv_eqb rd 0 then regs else regupd regs rd (v_xor (getr regs rs1) (getr regs rs2))) (v_addi pc 4) mem rom).
Proof.
  intros. erewrite step_op_gen by eassumption.
  rewrite alu_xor. reflexivity.
Qed.

Lemma step_sll : forall segs regs pc mem rom w rd rs1 rs2,
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Op ALU_SLL rd rs1 rs2, 4%Z) ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (if bv_eqb rd 0 then regs else regupd regs rd (v_sll (getr regs rs1) (getr regs rs2))) (v_addi pc 4) mem rom).
Proof.
  intros. erewrite step_op_gen by eassumption.
  rewrite alu_sll. reflexivity.
Qed.

Lemma step_srl : forall segs regs pc mem rom w rd rs1 rs2,
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Op ALU_SRL rd rs1 rs2, 4%Z) ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (if bv_eqb rd 0 then regs else regupd regs rd (v_srl (getr regs rs1) (getr regs rs2))) (v_addi pc 4) mem rom).
Proof.
  intros. erewrite step_op_gen by eassumption.
  rewrite alu_srl. reflexivity.
Qed.

Lemma step_sra : forall segs regs pc mem rom w rd rs1 rs2,
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Op ALU_SRA rd rs1 rs2, 4%Z) ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (if bv_eqb rd 0 then regs else regupd regs rd (v_sra (getr regs rs1) (getr regs rs2))) (v_addi pc 4) mem rom).
Proof.
  intros. erewrite step_op_gen by eassumption.
  rewrite alu_sra. reflexivity.
Qed.

Lemma step_addiw : forall segs regs pc mem rom w rd rs (imm : bv 12),
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (OpImm32 rd rs imm, 4%Z) ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (if bv_eqb rd 0 then regs else regupd regs rd (v_addiw (getr regs rs) (bv_signed imm))) (v_addi pc 4) mem rom).
Proof.
  intros. erewrite step_opimm32_gen by eassumption.
  rewrite w_addiw. reflexivity.
Qed.

Lemma step_slliw : forall segs regs pc mem rom w rd rs (sh : bv 5),
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (ShiftImm32 ALU_SLL rd rs sh, 4%Z) ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (if bv_eqb rd 0 then regs else regupd regs rd (v_slliw (getr regs rs) (bv_unsigned sh))) (v_addi pc 4) mem rom).
Proof.
  intros. erewrite step_shiftimm32_gen by eassumption.
  rewrite w_slliw. reflexivity.
Qed.

Lemma step_srliw : forall segs regs pc mem rom w rd rs (sh : bv 5),
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (ShiftImm32 ALU_SRL rd rs sh, 4%Z) ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (if bv_eqb rd 0 then regs else regupd regs rd (v_srliw (getr regs rs) (bv_unsigned sh))) (v_addi pc 4) mem rom).
Proof.
  intros. erewrite step_shiftimm32_gen by eassumption.
  rewrite w_srliw. reflexivity.
Qed.

Lemma step_sraiw : forall segs regs pc mem rom w rd rs (sh : bv 5),
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (ShiftImm32 ALU_SRA rd rs sh, 4%Z) ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (if bv_eqb rd 0 then regs else regupd regs rd (v_sraiw (getr regs rs) (bv_unsigned sh))) (v_addi pc 4) mem rom).
Proof.
  intros. erewrite step_shiftimm32_gen by eassumption.
  rewrite w_sraiw. reflexivity.
Qed.

Lemma step_addw : forall segs regs pc mem rom w rd rs1 rs2,
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Op32 ALU_ADD rd rs1 rs2, 4%Z) ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (if bv_eqb rd 0 then regs else regupd regs rd (v_addw (getr regs rs1) (getr regs rs2))) (v_addi pc 4) mem rom).
Proof.
  intros. erewrite step_op32_gen by eassumption.
  rewrite w_addw. reflexivity.
Qed.

Lemma step_subw : forall segs regs pc mem rom w rd rs1 rs2,
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Op32 ALU_SUB rd rs1 rs2, 4%Z) ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (if bv_eqb rd 0 then regs else regupd regs rd (v_subw (getr regs rs1) (getr regs rs2))) (v_addi pc 4) mem rom).
Proof.
  intros. erewrite step_op32_gen by eassumption.
  rewrite w_subw. reflexivity.
Qed.

Lemma step_sllw : forall segs regs pc mem rom w rd rs1 rs2,
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Op32 ALU_SLL rd rs1 rs2, 4%Z) ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (if bv_eqb rd 0 then regs else regupd regs rd (v_sllw (getr regs rs1) (getr regs rs2))) (v_addi pc 4) mem rom).
Proof.
  intros. erewrite step_op32_gen by eassumption.
  rewrite w_sllw. reflexivity.
Qed.

Lemma step_srlw : forall segs regs pc mem rom w rd rs1 rs2,
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Op32 ALU_SRL rd rs1 rs2, 4%Z) ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (if bv_eqb rd 0 then regs else regupd regs rd (v_srlw (getr regs rs1) (getr regs rs2))) (v_addi pc 4) mem rom).
Proof.
  intros. erewrite step_op32_gen by eassumption.
  rewrite w_srlw. reflexivity.
Qed.

Lemma step_sraw : forall segs regs pc mem rom w rd rs1 rs2,
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Op32 ALU_SRA rd rs1 rs2, 4%Z) ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (if bv_eqb rd 0 then regs else regupd regs rd (v_sraw (getr regs rs1) (getr regs rs2))) (v_addi pc 4) mem rom).
Proof.
  intros. erewrite step_op32_gen by eassumption.
  rewrite w_sraw. reflexivity.
Qed.

Lemma step_mul : forall segs regs pc mem rom w rd rs1 rs2,
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Mul M_MUL rd rs1 rs2, 4%Z) ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (if bv_eqb rd 0 then regs else regupd regs rd (v_mul (getr regs rs1) (getr regs rs2))) (v_addi pc 4) mem rom).
Proof.
  intros. erewrite step_mul_gen by eassumption.
  rewrite m_mul. reflexivity.
Qed.

Lemma step_mulh : forall segs regs pc mem rom w rd rs1 rs2,
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Mul M_MULH rd rs1 rs2, 4%Z) ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (if bv_eqb rd 0 then regs else regupd regs rd (v_mulh (getr regs rs1) (getr regs rs2))) (v_addi pc 4) mem rom).
Proof.
  intros. erewrite step_mul_gen by eassumption.
  rewrite m_mulh. reflexivity.
Qed.

Lemma step_mulhsu : forall segs regs pc mem rom w rd rs1 rs2,
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Mul M_MULHSU rd rs1 rs2, 4%Z) ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (if bv_eqb rd 0 then regs else regupd regs rd (v_mulhsu (getr regs rs1) (getr regs rs2))) (v_addi pc 4) mem rom).
Proof.
  intros. erewrite step_mul_gen by eassumption.
  rewrite m_mulhsu. reflexivity.
Qed.

Lemma step_mulhu : forall segs regs pc mem rom w rd rs1 rs2,
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Mul M_MULHU rd rs1 rs2, 4%Z) ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (if bv_eqb rd 0 then regs else regupd regs rd (v_mulhu (getr regs rs1) (getr regs rs2))) (v_addi pc 4) mem rom).
Proof.
  intros. erewrite step_mul_gen by eassumption.
  rewrite m_mulhu. reflexivity.
Qed.

Lemma step_div : forall segs regs pc mem rom w rd rs1 rs2,
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Mul M_DIV rd rs1 rs2, 4%Z) ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (if bv_eqb rd 0 then regs else regupd regs rd (v_div (getr regs rs1) (getr regs rs2))) (v_addi pc 4) mem rom).
Proof.
  intros. erewrite step_mul_gen by eassumption.
  rewrite m_div. reflexivity.
Qed.

Lemma step_rem : forall segs regs pc mem rom w rd rs1 rs2,
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Mul M_REM rd rs1 rs2, 4%Z) ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (if bv_eqb rd 0 then regs else regupd regs rd (v_rem (getr regs rs1) (getr regs rs2))) (v_addi pc 4) mem rom).
Proof.
  intros. erewrite step_mul_gen by eassumption.
  rewrite m_rem. reflexivity.
Qed.

Lemma step_mulw : forall segs regs pc mem rom w rd rs1 rs2,
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Mul32 M_MUL rd rs1 rs2, 4%Z) ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (if bv_eqb rd 0 then regs else regupd regs rd (v_mulw (getr regs rs1) (getr regs rs2))) (v_addi pc 4) mem rom).
Proof.
  intros. erewrite step_mul32_gen by eassumption.
  rewrite w_mulw. reflexivity.
Qed.

Lemma step_divw : forall segs regs pc mem rom w rd rs1 rs2,
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Mul32 M_DIV rd rs1 rs2, 4%Z) ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (if bv_eqb rd 0 then regs else regupd regs rd (v_divw (getr regs rs1) (getr regs rs2))) (v_addi pc 4) mem rom).
Proof.
  intros. erewrite step_mul32_gen by eassumption.
  rewrite w_divw. reflexivity.
Qed.

Lemma step_divuw : forall segs regs pc mem rom w rd rs1 rs2,
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Mul32 M_DIVU rd rs1 rs2, 4%Z) ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (if bv_eqb rd 0 then regs else regupd regs rd (v_divuw (getr regs rs1) (getr regs rs2))) (v_addi pc 4) mem rom).
Proof.
  intros. erewrite step_mul32_gen by eassumption.
  rewrite w_divuw. reflexivity.
Qed.

Lemma step_remw : forall segs regs pc mem rom w rd rs1 rs2,
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Mul32 M_REM rd rs1 rs2, 4%Z) ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (if bv_eqb rd 0 then regs else regupd regs rd (v_remw (getr regs rs1) (getr regs rs2))) (v_addi pc 4) mem rom).
Proof.
  intros. erewrite step_mul32_gen by eassumption.
  rewrite w_remw. reflexivity.
Qed.

Lemma step_remuw : forall segs regs pc mem rom w rd rs1 rs2,
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Mul32 M_REMU rd rs1 rs2, 4%Z) ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (if bv_eqb rd 0 then regs else regupd regs rd (v_remuw (getr regs rs1) (getr regs rs2))) (v_addi pc 4) mem rom).
Proof.
  intros. erewrite step_mul32_gen by eassumption.
  rewrite w_remuw. reflexivity.
Qed.

(* ================================================================= *)
(* Branches (no alignment side conditions: the ISA model has no check) *)
(* ================================================================= *)

Lemma step_beq_tk : forall segs regs pc mem rom w rs1 rs2 (imm : bv 13),
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Branch BC_EQ rs1 rs2 imm, 4%Z) ->
  c_eq (getr regs rs1) (getr regs rs2) = true ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst regs (btgt pc (bv_signed imm)) mem rom).
Proof.
  intros segs regs pc mem rom w rs1 rs2 imm Hf He Hd Hc.
  apply (step_branch_tk_gen segs regs pc mem rom w BC_EQ rs1 rs2 imm Hf He Hd).
  exact Hc.
Qed.

Lemma step_beq_ft : forall segs regs pc mem rom w rs1 rs2 (imm : bv 13),
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Branch BC_EQ rs1 rs2 imm, 4%Z) ->
  c_eq (getr regs rs1) (getr regs rs2) = false ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst regs (v_addi pc 4) mem rom).
Proof.
  intros segs regs pc mem rom w rs1 rs2 imm Hf He Hd Hc.
  apply (step_branch_ft_gen segs regs pc mem rom w BC_EQ rs1 rs2 imm Hf He Hd).
  exact Hc.
Qed.

(** Bne taken <=> c_eq rs1 rs2 = false; fall-through <=> = true. *)
Lemma step_bne_tk : forall segs regs pc mem rom w rs1 rs2 (imm : bv 13),
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Branch BC_NE rs1 rs2 imm, 4%Z) ->
  c_eq (getr regs rs1) (getr regs rs2) = false ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst regs (btgt pc (bv_signed imm)) mem rom).
Proof.
  intros segs regs pc mem rom w rs1 rs2 imm Hf He Hd Hc.
  apply (step_branch_tk_gen segs regs pc mem rom w BC_NE rs1 rs2 imm Hf He Hd).
  cbn [branch_taken]. unfold c_eq in Hc. rewrite Hc. reflexivity.
Qed.

Lemma step_bne_ft : forall segs regs pc mem rom w rs1 rs2 (imm : bv 13),
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Branch BC_NE rs1 rs2 imm, 4%Z) ->
  c_eq (getr regs rs1) (getr regs rs2) = true ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst regs (v_addi pc 4) mem rom).
Proof.
  intros segs regs pc mem rom w rs1 rs2 imm Hf He Hd Hc.
  apply (step_branch_ft_gen segs regs pc mem rom w BC_NE rs1 rs2 imm Hf He Hd).
  cbn [branch_taken]. unfold c_eq in Hc. rewrite Hc. reflexivity.
Qed.

(** Blt is the signed [<]; "false" = not-less = fall-through to pc+4. *)
Lemma step_blt_tk : forall segs regs pc mem rom w rs1 rs2 (imm : bv 13),
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Branch BC_LT rs1 rs2 imm, 4%Z) ->
  c_lts (getr regs rs1) (getr regs rs2) = true ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst regs (btgt pc (bv_signed imm)) mem rom).
Proof.
  intros segs regs pc mem rom w rs1 rs2 imm Hf He Hd Hc.
  apply (step_branch_tk_gen segs regs pc mem rom w BC_LT rs1 rs2 imm Hf He Hd).
  exact Hc.
Qed.

Lemma step_blt_ft : forall segs regs pc mem rom w rs1 rs2 (imm : bv 13),
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Branch BC_LT rs1 rs2 imm, 4%Z) ->
  c_lts (getr regs rs1) (getr regs rs2) = false ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst regs (v_addi pc 4) mem rom).
Proof.
  intros segs regs pc mem rom w rs1 rs2 imm Hf He Hd Hc.
  apply (step_branch_ft_gen segs regs pc mem rom w BC_LT rs1 rs2 imm Hf He Hd).
  exact Hc.
Qed.

(** Bge taken <=> c_lts rs1 rs2 = false; fall-through <=> = true. *)
Lemma step_bge_tk : forall segs regs pc mem rom w rs1 rs2 (imm : bv 13),
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Branch BC_GE rs1 rs2 imm, 4%Z) ->
  c_lts (getr regs rs1) (getr regs rs2) = false ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst regs (btgt pc (bv_signed imm)) mem rom).
Proof.
  intros segs regs pc mem rom w rs1 rs2 imm Hf He Hd Hc.
  apply (step_branch_tk_gen segs regs pc mem rom w BC_GE rs1 rs2 imm Hf He Hd).
  cbn [branch_taken]. unfold c_lts in Hc. rewrite Hc. reflexivity.
Qed.

Lemma step_bge_ft : forall segs regs pc mem rom w rs1 rs2 (imm : bv 13),
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Branch BC_GE rs1 rs2 imm, 4%Z) ->
  c_lts (getr regs rs1) (getr regs rs2) = true ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst regs (v_addi pc 4) mem rom).
Proof.
  intros segs regs pc mem rom w rs1 rs2 imm Hf He Hd Hc.
  apply (step_branch_ft_gen segs regs pc mem rom w BC_GE rs1 rs2 imm Hf He Hd).
  cbn [branch_taken]. unfold c_lts in Hc. rewrite Hc. reflexivity.
Qed.

Lemma step_bltu_tk : forall segs regs pc mem rom w rs1 rs2 (imm : bv 13),
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Branch BC_LTU rs1 rs2 imm, 4%Z) ->
  c_ltu (getr regs rs1) (getr regs rs2) = true ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst regs (btgt pc (bv_signed imm)) mem rom).
Proof.
  intros segs regs pc mem rom w rs1 rs2 imm Hf He Hd Hc.
  apply (step_branch_tk_gen segs regs pc mem rom w BC_LTU rs1 rs2 imm Hf He Hd).
  exact Hc.
Qed.

Lemma step_bltu_ft : forall segs regs pc mem rom w rs1 rs2 (imm : bv 13),
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Branch BC_LTU rs1 rs2 imm, 4%Z) ->
  c_ltu (getr regs rs1) (getr regs rs2) = false ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst regs (v_addi pc 4) mem rom).
Proof.
  intros segs regs pc mem rom w rs1 rs2 imm Hf He Hd Hc.
  apply (step_branch_ft_gen segs regs pc mem rom w BC_LTU rs1 rs2 imm Hf He Hd).
  exact Hc.
Qed.

(** Bgeu taken <=> c_ltu rs1 rs2 = false. *)
Lemma step_bgeu_tk : forall segs regs pc mem rom w rs1 rs2 (imm : bv 13),
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Branch BC_GEU rs1 rs2 imm, 4%Z) ->
  c_ltu (getr regs rs1) (getr regs rs2) = false ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst regs (btgt pc (bv_signed imm)) mem rom).
Proof.
  intros segs regs pc mem rom w rs1 rs2 imm Hf He Hd Hc.
  apply (step_branch_tk_gen segs regs pc mem rom w BC_GEU rs1 rs2 imm Hf He Hd).
  cbn [branch_taken]. unfold c_ltu in Hc. rewrite Hc. reflexivity.
Qed.

Lemma step_bgeu_ft : forall segs regs pc mem rom w rs1 rs2 (imm : bv 13),
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Branch BC_GEU rs1 rs2 imm, 4%Z) ->
  c_ltu (getr regs rs1) (getr regs rs2) = true ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst regs (v_addi pc 4) mem rom).
Proof.
  intros segs regs pc mem rom w rs1 rs2 imm Hf He Hd Hc.
  apply (step_branch_ft_gen segs regs pc mem rom w BC_GEU rs1 rs2 imm Hf He Hd).
  cbn [branch_taken]. unfold c_ltu in Hc. rewrite Hc. reflexivity.
Qed.

(* ================================================================= *)
(* Upper immediates, jumps, ecall                                    *)
(* ================================================================= *)

(** [imm] is the raw 20-bit U-immediate; the value shape takes the
    shifted signed immediate (the "real" constant). *)
Lemma step_lui : forall segs regs pc mem rom w rd (imm : bv 20),
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Lui rd imm, 4%Z) ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (if bv_eqb rd 0 then regs else regupd regs rd (v_lui (Z.shiftl (bv_signed imm) 12))) (v_addi pc 4) mem rom).
Proof.
  intros segs regs pc mem rom w rd imm Hfetch Hecall Hdecode.
  step_pipeline Hfetch Hecall Hdecode.
  destruct (is_x0 rd); cbv beta iota;
    rewrite ?b_npc4, ?b_lui; reflexivity.
Qed.

Lemma step_auipc : forall segs regs pc mem rom w rd (imm : bv 20),
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Auipc rd imm, 4%Z) ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (if bv_eqb rd 0 then regs else regupd regs rd (v_auipc pc (Z.shiftl (bv_signed imm) 12))) (v_addi pc 4) mem rom).
Proof.
  intros segs regs pc mem rom w rd imm Hfetch Hecall Hdecode.
  step_pipeline Hfetch Hecall Hdecode.
  destruct (is_x0 rd); cbv beta iota;
    rewrite ?b_npc4, ?b_auipc; reflexivity.
Qed.

Lemma step_jal_x0 : forall segs regs pc mem rom w (imm : bv 21),
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Jal 0 imm, 4%Z) ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst regs (btgt pc (bv_signed imm)) mem rom).
Proof.
  intros segs regs pc mem rom w imm Hfetch Hecall Hdecode.
  step_pipeline Hfetch Hecall Hdecode.
  rewrite is_x0_0; cbv beta iota.
  rewrite b_addsext. reflexivity.
Qed.

(** General Jalr: rd := pc + 4 (unless rd = x0), jump to the masked
    target.  No alignment side condition (the ISA model has no check). *)
Lemma step_jalr_gen : forall segs regs pc mem rom w rd rs1 (imm : bv 12),
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Jalr rd rs1 imm, 4%Z) ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (if bv_eqb rd 0 then regs else regupd regs rd (v_addi pc 4))
                  (jalr_tgt (getr regs rs1) (bv_signed imm)) mem rom).
Proof.
  intros segs regs pc mem rom w rd rs1 imm Hfetch Hecall Hdecode.
  step_pipeline Hfetch Hecall Hdecode.
  unfold getr; rewrite ?bv_eqb0_is_x0.
  destruct (is_x0 rs1); cbv beta iota;
    destruct (is_x0 rd); cbv beta iota;
    rewrite ?b_jalr, ?b_npc4; reflexivity.
Qed.

Lemma step_ecall : forall segs regs pc mem rom w,
  fetch_word segs pc = Some w -> is_ecall w = true ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk {| ms_regs := regs; ms_fregs := fp_regs; ms_pc_val := pc; ms_svc_pending := Some (getr regs 17);
               ms_resv := None; ms_fcsr := fp_csr; ms_mem := mem; ms_rom := rom |}.
Proof.
  intros segs regs pc mem rom w Hfetch Hecall.
  unfold RiscvSemantics.step, RiscvSemantics.step_accesses.
  cbn [ms_pc ms_pc_val mkst].
  rewrite Hfetch. cbv beta iota.
  unfold RiscvSemantics.drop_access_report,
    RiscvSemantics.decode_exec_accesses.
  rewrite Hecall. cbv beta iota.
  reflexivity.
Qed.

(* ================================================================= *)
(* Loads                                                             *)
(* ================================================================= *)

Lemma step_lbu : forall segs regs pc mem rom w rd rs (imm : bv 12) b,
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ1 false rd rs imm, 4%Z) ->
  rdn segs mem (v_addi (getr regs rs) (bv_signed imm)) 1%nat = Some [b] ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (if bv_eqb rd 0 then regs else regupd regs rd (Z_to_bv 64 (bv_unsigned b))) (v_addi pc 4) mem rom).
Proof.
  intros segs regs pc mem rom w rd rs imm b Hfetch Hecall Hdecode Hread.
  assert (Hz : zext 64 (bv_extract 0 8 (le_bytes_to_word [b])) = Z_to_bv 64 (bv_unsigned b)).
  { rewrite le_word_1, b_extract8_id. apply bv_eq.
    unfold zext. rewrite bv_zero_extend_unsigned by lia.
    rewrite Z_to_bv_unsigned. symmetry. apply bv_wrap_small.
    pose proof (u8_range b). change (bv_modulus 64) with (2^64)%Z. lia. }
  step_pipeline Hfetch Hecall Hdecode.
  unfold getr; rewrite ?bv_eqb0_is_x0.
  unfold getr in Hread; rewrite ?bv_eqb0_is_x0 in Hread.
  rewrite ov_rdn, b_addsext, Hread; cbv beta iota.
  rewrite Hz, b_npc4.
  destruct (is_x0 rd); cbv beta iota;
    reflexivity.
Qed.

Lemma step_lb : forall segs regs pc mem rom w rd rs (imm : bv 12) b,
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ1 true rd rs imm, 4%Z) ->
  rdn segs mem (v_addi (getr regs rs) (bv_signed imm)) 1%nat = Some [b] ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (if bv_eqb rd 0 then regs else regupd regs rd (v_lb b)) (v_addi pc 4) mem rom).
Proof.
  intros segs regs pc mem rom w rd rs imm b Hfetch Hecall Hdecode Hread.
  step_pipeline Hfetch Hecall Hdecode.
  unfold getr; rewrite ?bv_eqb0_is_x0.
  unfold getr in Hread; rewrite ?bv_eqb0_is_x0 in Hread.
  rewrite ov_rdn, b_addsext, Hread; cbv beta iota.
  rewrite b_lb_val, b_npc4.
  destruct (is_x0 rd); cbv beta iota;
    reflexivity.
Qed.

Lemma step_lh : forall segs regs pc mem rom w rd rs (imm : bv 12) bs v,
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ2 true rd rs imm, 4%Z) ->
  rdn segs mem (v_addi (getr regs rs) (bv_signed imm)) 2%nat = Some bs ->
  bytes_le_to_Z bs = bv_unsigned v ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (if bv_eqb rd 0 then regs else regupd regs rd (v_lh v)) (v_addi pc 4) mem rom).
Proof.
  intros segs regs pc mem rom w rd rs imm bs v Hfetch Hecall Hdecode Hread Hv.
  step_pipeline Hfetch Hecall Hdecode.
  unfold getr; rewrite ?bv_eqb0_is_x0.
  unfold getr in Hread; rewrite ?bv_eqb0_is_x0 in Hread.
  rewrite ov_rdn, b_addsext, Hread; cbv beta iota.
  rewrite (le_word_v _ _ Hv), b_lh_val, b_npc4.
  destruct (is_x0 rd); cbv beta iota;
    reflexivity.
Qed.

Lemma step_lhu : forall segs regs pc mem rom w rd rs (imm : bv 12) bs v,
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ2 false rd rs imm, 4%Z) ->
  rdn segs mem (v_addi (getr regs rs) (bv_signed imm)) 2%nat = Some bs ->
  bytes_le_to_Z bs = bv_unsigned v ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (if bv_eqb rd 0 then regs else regupd regs rd v) (v_addi pc 4) mem rom).
Proof.
  intros segs regs pc mem rom w rd rs imm bs v Hfetch Hecall Hdecode Hread Hv.
  assert (Hz : zext 64 (bv_extract 0 16 v) = v).
  { pose proof (rdn_length _ _ _ _ _ Hread) as Hlen.
    pose proof (bytes_le_to_Z_bound bs) as Hb.
    pose proof (bytes_le_to_Z_nonneg bs) as Hnn.
    rewrite Hlen in Hb. rewrite Hv in Hb, Hnn.
    apply bv_eq. unfold zext.
    rewrite bv_zero_extend_unsigned by lia.
    rewrite bv_extract_unsigned, Z.shiftr_0_r.
    apply bv_wrap_small.
    change (bv_modulus 16) with 65536%Z.
    change (2 ^ (8 * Z.of_nat 2))%Z with 65536%Z in Hb. lia. }
  step_pipeline Hfetch Hecall Hdecode.
  unfold getr; rewrite ?bv_eqb0_is_x0.
  unfold getr in Hread; rewrite ?bv_eqb0_is_x0 in Hread.
  rewrite ov_rdn, b_addsext, Hread; cbv beta iota.
  rewrite (le_word_v _ _ Hv), Hz, b_npc4.
  destruct (is_x0 rd); cbv beta iota;
    reflexivity.
Qed.

Lemma step_lw : forall segs regs pc mem rom w rd rs (imm : bv 12) bs v,
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ4 true rd rs imm, 4%Z) ->
  rdn segs mem (v_addi (getr regs rs) (bv_signed imm)) 4%nat = Some bs ->
  bytes_le_to_Z bs = bv_unsigned v ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (if bv_eqb rd 0 then regs else regupd regs rd (v_lw v)) (v_addi pc 4) mem rom).
Proof.
  intros segs regs pc mem rom w rd rs imm bs v Hfetch Hecall Hdecode Hread Hv.
  step_pipeline Hfetch Hecall Hdecode.
  unfold getr; rewrite ?bv_eqb0_is_x0.
  unfold getr in Hread; rewrite ?bv_eqb0_is_x0 in Hread.
  rewrite ov_rdn, b_addsext, Hread; cbv beta iota.
  rewrite (le_word_v _ _ Hv), b_lw_val, b_npc4.
  destruct (is_x0 rd); cbv beta iota;
    reflexivity.
Qed.

Lemma step_lwu : forall segs regs pc mem rom w rd rs (imm : bv 12) bs v,
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ4 false rd rs imm, 4%Z) ->
  rdn segs mem (v_addi (getr regs rs) (bv_signed imm)) 4%nat = Some bs ->
  bytes_le_to_Z bs = bv_unsigned v ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (if bv_eqb rd 0 then regs else regupd regs rd v) (v_addi pc 4) mem rom).
Proof.
  intros segs regs pc mem rom w rd rs imm bs v Hfetch Hecall Hdecode Hread Hv.
  assert (Hz : zext 64 (bv_extract 0 32 v) = v).
  { pose proof (rdn_length _ _ _ _ _ Hread) as Hlen.
    pose proof (bytes_le_to_Z_bound bs) as Hb.
    pose proof (bytes_le_to_Z_nonneg bs) as Hnn.
    rewrite Hlen in Hb. rewrite Hv in Hb, Hnn.
    apply bv_eq. unfold zext.
    rewrite bv_zero_extend_unsigned by lia.
    rewrite bv_extract_unsigned, Z.shiftr_0_r.
    apply bv_wrap_small.
    change (bv_modulus 32) with 4294967296%Z.
    change (2 ^ (8 * Z.of_nat 4))%Z with 4294967296%Z in Hb. lia. }
  step_pipeline Hfetch Hecall Hdecode.
  unfold getr; rewrite ?bv_eqb0_is_x0.
  unfold getr in Hread; rewrite ?bv_eqb0_is_x0 in Hread.
  rewrite ov_rdn, b_addsext, Hread; cbv beta iota.
  rewrite (le_word_v _ _ Hv), Hz, b_npc4.
  destruct (is_x0 rd); cbv beta iota;
    reflexivity.
Qed.

Lemma step_ld : forall segs regs pc mem rom w rd rs (imm : bv 12) bs v,
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ8 true rd rs imm, 4%Z) ->
  rdn segs mem (v_addi (getr regs rs) (bv_signed imm)) 8%nat = Some bs ->
  bytes_le_to_Z bs = bv_unsigned v ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (if bv_eqb rd 0 then regs else regupd regs rd v) (v_addi pc 4) mem rom).
Proof.
  intros segs regs pc mem rom w rd rs imm bs v Hfetch Hecall Hdecode Hread Hv.
  assert (Hz : bv_extract 0 64 v = v).
  { apply bv_eq.
    rewrite bv_extract_unsigned, Z.shiftr_0_r.
    apply bv_wrap_bv_unsigned. }
  step_pipeline Hfetch Hecall Hdecode.
  unfold getr; rewrite ?bv_eqb0_is_x0.
  unfold getr in Hread; rewrite ?bv_eqb0_is_x0 in Hread.
  rewrite ov_rdn, b_addsext, Hread; cbv beta iota.
  rewrite (le_word_v _ _ Hv), Hz, b_npc4.
  destruct (is_x0 rd); cbv beta iota;
    reflexivity.
Qed.

(* ================================================================= *)
(* Value simplification lemmas                                       *)
(* ================================================================= *)

Lemma two64_pos : (0 < 2^64)%Z.
Proof. lia. Qed.

Lemma v_addi_nneg : forall x imm, (0 <= imm)%Z -> (bv_unsigned x + imm < 2^64)%Z ->
  bv_unsigned (v_addi x imm) = (bv_unsigned x + imm)%Z.
Proof.
  intros x imm Hi Hs. unfold v_addi.
  rewrite Z_to_bv_unsigned, bv_wrap64_mod.
  apply Z.mod_small. pose proof (u64_range x). lia.
Qed.

Lemma v_addi_0 : forall x : word, v_addi x 0 = x.
Proof.
  intro x. apply bv_eq. unfold v_addi.
  rewrite Z_to_bv_unsigned, Z.add_0_r. apply bv_wrap_bv_unsigned.
Qed.

Lemma v_add_small : forall x y : word, (bv_unsigned x + bv_unsigned y < 2^64)%Z ->
  bv_unsigned (v_add x y) = (bv_unsigned x + bv_unsigned y)%Z.
Proof.
  intros x y H. unfold v_add.
  rewrite Z_to_bv_unsigned, bv_wrap64_mod.
  apply Z.mod_small. pose proof (u64_range x). pose proof (u64_range y). lia.
Qed.

Lemma v_sub_small : forall x y : word, (bv_unsigned y <= bv_unsigned x)%Z ->
  bv_unsigned (v_sub x y) = (bv_unsigned x - bv_unsigned y)%Z.
Proof.
  intros x y H. unfold v_sub.
  rewrite Z_to_bv_unsigned, bv_wrap64_mod.
  apply Z.mod_small. pose proof (u64_range x). pose proof (u64_range y). lia.
Qed.

Lemma v_slli_3 : forall x : word, (8 * bv_unsigned x < 2^64)%Z ->
  bv_unsigned (v_slli x 3) = (8 * bv_unsigned x)%Z.
Proof.
  intros x H8. unfold v_slli.
  rewrite Z_to_bv_unsigned, bv_wrap64_mod.
  rewrite Z.shiftl_mul_pow2 by lia.
  change (2^3)%Z with 8%Z.
  pose proof (u64_range x).
  rewrite Z.mod_small by lia. lia.
Qed.

Lemma v_addi_0_1 : v_addi (Z_to_bv 64 0) 1 = Z_to_bv 64 1.
Proof. apply bv_eq. reflexivity. Qed.

Lemma v_addi_0_64 : v_addi (Z_to_bv 64 0) 64 = Z_to_bv 64 64.
Proof. apply bv_eq. reflexivity. Qed.

Lemma v_addi_Sj : forall j : nat, (Z.of_nat j + 1 < 2^64)%Z ->
  v_addi (nat_to_word j) 1 = nat_to_word (S j).
Proof.
  intros j _. apply bv_eq. unfold v_addi, nat_to_word.
  rewrite !Z_to_bv_unsigned.
  rewrite bv_wrap_add_idemp_l. f_equal. lia.
Qed.

(* ================================================================= *)
(* Comparison simplification lemmas                                  *)
(* ================================================================= *)

Lemma bv_signed_small : forall x : word, (bv_unsigned x < 2^63)%Z ->
  bv_signed x = bv_unsigned x.
Proof.
  intros x Hx. unfold bv_signed. apply bv_swrap_small.
  change (bv_half_modulus 64) with (2^63)%Z.
  pose proof (u64_range x). lia.
Qed.

Lemma bv_signed_hi : forall x : word, (2^63 <= bv_unsigned x)%Z ->
  bv_signed x = (bv_unsigned x - 2^64)%Z.
Proof.
  intros x Hx. unfold bv_signed.
  rewrite (bv_swrap_hi 64);
    [ change (bv_modulus 64) with (2^64)%Z; reflexivity
    | discriminate
    | change (bv_half_modulus 64) with (2^63)%Z; lia
    | change (bv_modulus 64) with (2^64)%Z; apply u64_range ].
Qed.

Lemma c_lts_small : forall x y : word,
  (bv_unsigned x < 2^63)%Z -> (bv_unsigned y < 2^63)%Z ->
  c_lts x y = bv_ltu x y.
Proof.
  intros x y Hx Hy. unfold c_lts, bv_lts, bv_ltu.
  rewrite !bv_signed_small by assumption. reflexivity.
Qed.

(** Sign lemmas for the [bltz]/[bgtz] branches around a syscall return,
    and the [errno_ret] bounds/branch fact those branches use. *)
Lemma c_lts_neg_0 : forall x : word, (2^63 <= bv_unsigned x)%Z ->
  c_lts x (Z_to_bv 64 0) = true.
Proof.
  intros x Hx. unfold c_lts, bv_lts.
  change (bv_signed (Z_to_bv 64 0)) with 0%Z.
  rewrite bv_signed_hi by exact Hx.
  apply Z.ltb_lt. pose proof (u64_range x). lia.
Qed.

Lemma c_lts_pos_0 : forall x : word, (bv_unsigned x < 2^63)%Z ->
  c_lts x (Z_to_bv 64 0) = false.
Proof.
  intros x Hx. unfold c_lts, bv_lts.
  change (bv_signed (Z_to_bv 64 0)) with 0%Z.
  rewrite bv_signed_small by exact Hx.
  apply Z.ltb_ge. pose proof (u64_range x). lia.
Qed.

(** [blez a0] falls through on a nonempty syscall return: the mirror of
    [c_lts_pos_0] with the zero on the left.  This is the form every
    retry loop meets after a short write, and the form the streamcat
    read loops meet after a short read.  The bound is stated once, at
    [2^63] — the signed boundary — rather than at any particular
    buffer size, so a single lemma serves both; a caller holding a
    tighter bound (a page, [rw_bytes_max], ...) discharges it by [lia].

    Stated HERE, beside [c_lts_pos_0] and [c_lts_small], and not in the
    per-shape libraries: a lemma of this name in [Common.WallSim] or
    [Common.StreamExec] would shadow this one, and which one a caller
    got would depend on the order of its [Require Import] line.  Both
    files import this one, so there is nothing to shadow. *)
Lemma c_lts_0_pos : forall n : word,
  (1 <= bv_unsigned n)%Z -> (bv_unsigned n < 2^63)%Z ->
  c_lts (Z_to_bv 64 0) n = true.
Proof.
  intros n H1 H2.
  rewrite c_lts_small;
    [ unfold bv_ltu; apply Z.ltb_lt;
      change (bv_unsigned (Z_to_bv 64 0)) with 0%Z; lia
    | change (bv_unsigned (Z_to_bv 64 0)) with 0%Z; lia
    | lia ].
Qed.

Lemma errno_ret_range : forall e, (1 <= e)%Z -> (e <= 4095)%Z ->
  (2^63 <= bv_unsigned (errno_ret e))%Z /\ (bv_unsigned (errno_ret e) < 2^64)%Z.
Proof.
  intros e H1 H2. unfold errno_ret.
  rewrite Z_to_bv_unsigned, bv_wrap64_mod.
  replace (- e)%Z with ((2^64 - e) + (-1) * 2^64)%Z by lia.
  rewrite Z_mod_plus_full.
  rewrite Z.mod_small by lia. lia.
Qed.

Lemma errno_ret_signed : forall e, (1 <= e)%Z -> (e <= 4095)%Z ->
  bv_signed (errno_ret e) = (- e)%Z.
Proof.
  intros e H1 H2.
  destruct (errno_ret_range e H1 H2) as [Hlo Hhi].
  rewrite bv_signed_hi by exact Hlo.
  unfold errno_ret in *.
  rewrite Z_to_bv_unsigned, bv_wrap64_mod in *.
  replace (- e)%Z with ((2^64 - e) + (-1) * 2^64)%Z by lia.
  rewrite Z_mod_plus_full.
  rewrite Z.mod_small by lia. lia.
Qed.

Lemma c_lts_errno : forall e, (1 <= e)%Z -> (e <= 4095)%Z ->
  c_lts (errno_ret e) (Z_to_bv 64 0) = true.
Proof.
  intros e H1 H2. destruct (errno_ret_range e H1 H2) as [Hlo _].
  apply c_lts_neg_0; assumption.
Qed.

(* ================================================================= *)
(* c_eq / c_ltu simplification lemmas                                *)
(* ================================================================= *)

(** [c_eq] is [bv_eqb] definitionally; bound hypotheses are typed away. *)
Lemma c_eq_small : forall x y : word, c_eq x y = bv_eqb x y.
Proof. reflexivity. Qed.

Lemma c_ltu_small : forall x y : word, c_ltu x y = bv_ltu x y.
Proof. reflexivity. Qed.

Lemma c_eq_0_false : forall x : word, bv_unsigned x <> 0%Z ->
  c_eq x (Z_to_bv 64 0) = false.
Proof.
  intros x Hnz. unfold c_eq, bv_eqb. apply Z.eqb_neq.
  change (bv_unsigned (Z_to_bv 64 0)) with 0%Z. exact Hnz.
Qed.

(** The positive counterpart of [c_eq_0_false]: the [beqz] a put loop
    takes on full delivery, from an unsigned-level zero fact.

    Stated HERE, beside [c_eq_0_false], for the reason [c_lts_0_pos] is:
    with local copies, which one a bare [apply c_eq_0_of_u] got would
    depend on whether the file defines its own.  Every caller imports
    this file, so there is one lemma. *)
Lemma c_eq_0_of_u : forall x : word, bv_unsigned x = 0%Z ->
  c_eq x (Z_to_bv 64 0) = true.
Proof.
  intros x Hx. unfold c_eq, bv_eqb. rewrite Hx. reflexivity.
Qed.

Lemma c_eq_0_true : c_eq (Z_to_bv 64 0) (Z_to_bv 64 0) = true.
Proof. reflexivity. Qed.

Lemma c_eq_neq : forall x y : word, bv_unsigned x <> bv_unsigned y ->
  c_eq x y = false.
Proof. intros x y Hne. unfold c_eq, bv_eqb. apply Z.eqb_neq. exact Hne. Qed.

Lemma c_eq_refl : forall x : word, c_eq x x = true.
Proof. intro x. apply bv_eqb_refl. Qed.

(* ================================================================= *)
(* Register-file helpers                                             *)
(* ================================================================= *)

Lemma getr_same : forall regs (r : reg) v, r <> 0 -> getr (regupd regs r v) r = v.
Proof.
  intros regs r v H. unfold getr, regupd, reg_get.
  rewrite (bv_eqb_neq r 0 H), bvmap_get_set_same. reflexivity.
Qed.

Lemma getr_other : forall regs (r : reg) v r', r' <> r ->
  getr (regupd regs r v) r' = getr regs r'.
Proof.
  intros regs r v r' H. unfold getr, regupd, reg_get.
  destruct (bv_eqb r' 0); [reflexivity|].
  rewrite bvmap_get_set_other by congruence. reflexivity.
Qed.

Lemma getr_nz : forall regs (r : reg), r <> 0 -> getr regs r = reg_get regs r.
Proof.
  intros regs r H. unfold getr. rewrite (bv_eqb_neq r 0 H). reflexivity.
Qed.

Lemma regupd_other : forall regs (r : reg) v r', r' <> r ->
  reg_get (regupd regs r v) r' = reg_get regs r'.
Proof.
  intros regs r v r' H. unfold regupd, reg_get.
  rewrite bvmap_get_set_other by congruence. reflexivity.
Qed.

Lemma regupd_same : forall regs (r : reg) v, reg_get (regupd regs r v) r = v.
Proof.
  intros. unfold regupd, reg_get. rewrite bvmap_get_set_same. reflexivity.
Qed.

(* ================================================================= *)
(* Proof helper for value shapes that carry if-expressions           *)
(* ================================================================= *)

(** After [step_pipeline] and [unfold getr], both sides of the goal carry
    syntactically identical boolean scrutinees; destruct them all, then
    each leaf closes by conversion. *)
End WithFP2.
Ltac split_value_ifs :=
  repeat match goal with
  | |- context [if ?b then _ else _] =>
      lazymatch type of b with
      | bool =>
          lazymatch b with
          | true => fail
          | false => fail
          | _ => destruct b
          end
      end
  end.

Section WithFP3.
Context {fx : FPState}.

(* ================================================================= *)
(* LE byte decoding                                                  *)
(* ================================================================= *)

Lemma bytes_le_single : forall b : byte, bytes_le_to_Z [b] = bv_unsigned b.
Proof. intro b. cbn. apply Z.lor_0_r. Qed.

Lemma bv_wrap8_mod : forall z : Z, bv_wrap 8 z = (z mod 2^8)%Z.
Proof. reflexivity. Qed.

Lemma bytes_le_Z_to_le : forall k z, (0 <= z)%Z ->
  bytes_le_to_Z (Z_to_le_bytes k z) = (z mod 2^(8 * Z.of_nat k))%Z.
Proof.
  induction k as [|k IH]; intros z Hz.
  - cbn. change (2 ^ (8 * Z.of_nat 0))%Z with 1%Z. rewrite Z.mod_1_r. reflexivity.
  - cbn [Z_to_le_bytes bytes_le_to_Z].
    rewrite IH by (apply Z.shiftr_nonneg; lia).
    rewrite Z_to_bv_unsigned, bv_wrap8_mod.
    replace (8 * Z.of_nat (S k))%Z with (8 * Z.of_nat k + 8)%Z by lia.
    pose proof (Nat2Z.is_nonneg k).
    apply Z.bits_inj'. intros i Hi.
    rewrite Z.lor_spec, Z.shiftl_spec by lia.
    destruct (Z.lt_ge_cases i 8) as [Hi8|Hi8].
    + rewrite (Z.mod_pow2_bits_low z 8 i) by lia.
      rewrite (Z.mod_pow2_bits_low z (8 * Z.of_nat k + 8) i) by lia.
      rewrite (Z.testbit_neg_r _ (i - 8)) by lia.
      apply orb_false_r.
    + rewrite (Z.mod_pow2_bits_high z 8 i) by lia.
      rewrite orb_false_l.
      destruct (Z.lt_ge_cases i (8 * Z.of_nat k + 8)) as [Hik|Hik].
      * rewrite (Z.mod_pow2_bits_low _ (8 * Z.of_nat k) (i - 8)) by lia.
        rewrite Z.shiftr_spec by lia.
        rewrite (Z.mod_pow2_bits_low z (8 * Z.of_nat k + 8) i) by lia.
        f_equal. lia.
      * rewrite (Z.mod_pow2_bits_high _ (8 * Z.of_nat k) (i - 8)) by lia.
        rewrite (Z.mod_pow2_bits_high z (8 * Z.of_nat k + 8) i) by lia.
        reflexivity.
Qed.

Lemma bytes_le_N : forall k (v : word),
  bytes_le_to_Z (word_to_le_bytes k v) = (bv_unsigned v mod 2^(8 * Z.of_nat k))%Z.
Proof.
  intros k v. unfold word_to_le_bytes.
  apply bytes_le_Z_to_le. apply u64_range.
Qed.

(** [word_le8] is [word_to_le_bytes 8]; the two are in fact
    definitionally equal. *)
Lemma n_to_le_8_spec : forall v : word, word_le8 v = word_to_le_bytes 8 v.
Proof. reflexivity. Qed.

Lemma bytes_le_n_to_le_8 : forall v : word, bytes_le_to_Z (word_le8 v) = bv_unsigned v.
Proof.
  intro v. rewrite n_to_le_8_spec, bytes_le_N.
  change (2 ^ (8 * Z.of_nat 8))%Z with (2^64)%Z.
  apply Z.mod_small. apply u64_range.
Qed.

(* ================================================================= *)
(* Stack memory reads                                                *)
(* ================================================================= *)

Lemma nth_error_skipn_cons : forall {A} (bs : list A) d, (d < length bs)%nat ->
  exists b, nth_error bs d = Some b /\ skipn d bs = b :: skipn (S d) bs.
Proof.
  intros A bs. induction bs as [|x bs IH]; intros d Hd; [cbn in Hd; lia|].
  destruct d as [|d'].
  - exists x. split; reflexivity.
  - cbn [length] in Hd. destruct (IH d' ltac:(lia)) as [b [H1 H2]].
    exists b. split; [exact H1|]. cbn [skipn]. exact H2.
Qed.

Lemma u_add1 : forall a : word, (bv_unsigned a + 1 < 2^64)%Z ->
  bv_unsigned (a + 1) = (bv_unsigned a + 1)%Z.
Proof.
  intros a Ha. rewrite bv_add_unsigned.
  change (bv_unsigned (1 : word)) with 1%Z.
  rewrite bv_wrap64_mod. apply Z.mod_small.
  pose proof (u64_range a). lia.
Qed.

(** The address walk is a wrapping [bv] add, so the read lemmas need
    the (always trivially satisfied in practice) no-overflow bound
    [sp + length bytes < 2^64]. *)
Lemma rdn_stack : forall segs sp bytes k addr,
  (bv_unsigned sp <= bv_unsigned addr)%Z ->
  (Z.to_nat (bv_unsigned addr - bv_unsigned sp) + k <= length bytes)%nat ->
  (bv_unsigned sp + Z.of_nat (length bytes) < 2^64)%Z ->
  rdn segs (stack_to_mem sp bytes) addr k =
  Some (firstn k (skipn (Z.to_nat (bv_unsigned addr - bv_unsigned sp)) bytes)).
Proof.
  intros segs sp bytes k. induction k as [|k IH]; intros addr Hsp Hlen Hnw.
  - cbn. reflexivity.
  - cbn [rdn].
    destruct (nth_error_skipn_cons bytes (Z.to_nat (bv_unsigned addr - bv_unsigned sp)) ltac:(lia)) as [b [Hnth Hskip]].
    unfold stack_to_mem.
    assert (Hle : Z.leb (bv_unsigned sp) (bv_unsigned addr) = true) by (apply Z.leb_le; lia).
    rewrite Hle.
    assert (Hlt : Z.ltb (bv_unsigned addr - bv_unsigned sp) (Z.of_nat (length bytes)) = true)
      by (apply Z.ltb_lt; lia).
    rewrite Hlt. rewrite Hnth.
    assert (Hu1 : bv_unsigned (addr + 1) = (bv_unsigned addr + 1)%Z) by (apply u_add1; lia).
    rewrite IH by lia.
    rewrite Hskip.
    replace (Z.to_nat (bv_unsigned (addr + 1) - bv_unsigned sp))
      with (S (Z.to_nat (bv_unsigned addr - bv_unsigned sp))) by lia.
    reflexivity.
Qed.

Lemma rdn_ext : forall segs k m1 m2 (a : word),
  (bv_unsigned a + Z.of_nat k <= 2^64)%Z ->
  (forall x : word, (bv_unsigned a <= bv_unsigned x < bv_unsigned a + Z.of_nat k)%Z -> m1 x = m2 x) ->
  rdn segs m1 a k = rdn segs m2 a k.
Proof.
  intros segs k. induction k as [|k IH]; intros m1 m2 a Hnw Hext; [reflexivity|].
  cbn [rdn].
  rewrite (Hext a ltac:(pose proof (u64_range a); lia)).
  destruct k as [|k'].
  - reflexivity.
  - assert (Hu1 : bv_unsigned (a + 1) = (bv_unsigned a + 1)%Z) by (apply u_add1; lia).
    rewrite (IH m1 m2 (a+1) ltac:(lia)
              ltac:(intros x Hx; apply Hext; lia)).
    reflexivity.
Qed.

(* ================================================================= *)
(* Stack layout decomposition                                        *)
(* ================================================================= *)

Lemma length_n_to_le_8 : forall v : word, length (word_le8 v) = 8%nat.
Proof. reflexivity. Qed.

Lemma length_flat_map_le8 : forall l : list word, length (flat_map word_le8 l) = (8 * length l)%nat.
Proof.
  induction l as [|x l IH]; [reflexivity|].
  cbn [flat_map length]. rewrite length_app, IH, length_n_to_le_8. lia.
Qed.

(** The nat-valued companion of [Run.total_arg_bytes]: the spec states
    its bound in [Z], but the stack-image length arithmetic below lives
    in [nat] with [length], so the splitting lemmas use this form and
    [total_arg_bytes_Z] bridges to the spec's bound. *)
Definition total_arg_bytes_nat (args : list (list byte)) : nat :=
  fold_right (fun a acc => length a + 1 + acc)%nat 0%nat args.

Lemma total_arg_bytes_Z : forall l,
  total_arg_bytes l = Z.of_nat (total_arg_bytes_nat l).
Proof.
  induction l as [|x l IH]; [reflexivity|].
  cbv [total_arg_bytes total_arg_bytes_nat] in *. cbn [fold_right].
  rewrite IH. lia.
Qed.

Lemma length_flatten_strings : forall l, length (flatten_strings l) = total_arg_bytes_nat l.
Proof.
  induction l as [|x l IH]; [reflexivity|].
  cbv [flatten_strings total_arg_bytes_nat] in *. cbn [flat_map fold_right].
  rewrite length_app, IH. rewrite length_app. cbn [length]. lia.
Qed.

Lemma len_word_nat : forall {A} (l : list A), len_word l = nat_to_word (length l).
Proof. reflexivity. Qed.

Lemma word1_nat : (1 : word) = nat_to_word 1.
Proof. apply bv_eq. reflexivity. Qed.

Lemma word_add_0 : forall a : word, a + nat_to_word 0 = a.
Proof.
  intro a. apply bv_eq. unfold nat_to_word.
  rewrite bv_add_unsigned, Z_to_bv_unsigned.
  change (bv_wrap 64 (Z.of_nat 0)) with 0%Z.
  rewrite Z.add_0_r. apply bv_wrap_bv_unsigned.
Qed.

Lemma nat_to_word_merge : forall m k : nat,
  nat_to_word m + nat_to_word k = nat_to_word (m + k).
Proof.
  intros m k. apply bv_eq. unfold nat_to_word.
  rewrite bv_add_unsigned, !Z_to_bv_unsigned.
  rewrite bv_wrap_add_idemp_l, bv_wrap_add_idemp_r.
  f_equal. lia.
Qed.

Lemma nat_to_word_add_merge : forall (a : word) (m k : nat),
  a + nat_to_word m + nat_to_word k = a + nat_to_word (m + k).
Proof.
  intros a m k.
  rewrite <- (assoc_L bv_add).
  rewrite nat_to_word_merge. reflexivity.
Qed.

Lemma string_addrs_fst_structure : forall strs (base : word),
  fst (string_addrs base strs) =
  match strs with
  | [] => []
  | s :: rest => base :: fst (string_addrs (base + len_word s + 1) rest)
  end.
Proof.
  intros strs base. destruct strs as [|s rest]; [reflexivity|].
  cbn [string_addrs].
  destruct (string_addrs (base + len_word s + 1) rest) as [ptrs fin] eqn:E.
  reflexivity.
Qed.

Lemma string_addrs_pair : forall strs (base : word),
  string_addrs base strs = (fst (string_addrs base strs), base + nat_to_word (total_arg_bytes_nat strs)).
Proof.
  induction strs as [|s rest IH]; intro base.
  - cbn. rewrite word_add_0. reflexivity.
  - cbn [string_addrs].
    rewrite (IH (base + len_word s + 1)).
    cbn [fst]. f_equal.
    rewrite len_word_nat, word1_nat, !nat_to_word_add_merge.
    cbv [total_arg_bytes_nat]. cbn [fold_right]. f_equal. f_equal. lia.
Qed.

Lemma length_string_addrs_fst : forall strs (base : word),
  length (fst (string_addrs base strs)) = length strs.
Proof.
  induction strs as [|s rest IH]; intro base; [reflexivity|].
  rewrite string_addrs_fst_structure. cbn [length]. rewrite IH. reflexivity.
Qed.

(** The image IS the block.  [Run.entry_stack_image] is
    [StackLayout.build_stack_bytes] at the launch's own auxv facts, so
    a read-back lemma can be stated against either; this is the step
    between the two, and it is a conversion. *)
Lemma entry_stack_image_block : forall inp mbase ph entry (sp : word) draw,
  entry_stack_image inp mbase ph entry sp draw
  = build_stack_bytes (launch_auxv inp sp mbase) ph entry sp (ed_top draw)
      (in_argv inp) (in_envp inp) (in_execfn inp)
      (in_uid inp) (in_gid inp) (in_hwcap inp) draw.
Proof. reflexivity. Qed.

(** CONFIG_RSEQ is the one launch fact that moves the vector's length,
    and [Run.launch_auxv] copies it straight out of the kernel build.
    Named so the length arithmetic below can state its premises over
    [State.kb_rseq], which is what [Run.launch_sp_hi] reads. *)
Lemma la_rseq_launch_auxv : forall inp mbase (sp : word),
  la_rseq (launch_auxv inp sp mbase) = kb_rseq (in_kernel inp).
Proof. reflexivity. Qed.

(** THE ENTRY STACK IMAGE IS EXACTLY [ed_top - sp] BYTES.

    [Run.entry_stack_image] lays Linux's own block, from the entry
    stack pointer up to the stack VMA's end ([setup_arg_pages],
    fs/exec.c, Linux v6.18.46, commit 1f99e9ab748f), so its size is not
    something a closed form bounds — it IS the distance between the two
    ends.  [Run] cannot prove that itself: the layout arithmetic lives
    here.

    The one thing to check is the pad.  [StackLayout.block_pad_len] is
    "whatever is left over", clamped at 0 by [Z.to_nat] so that the
    block is defined for every [sp] and [top], and the clamp is what
    would break the sum.  It never bites under the launch conjunct: the
    sp rule of [Run.valid_launch_sp] puts [sp] at or below
    [align_down16 (top - 8 - L) - C], and [align_down16] only ever
    rounds down, so [top - 8 - L - sp - C] is at or above zero.

    This REPLACES [build_stack_bytes_within_span], which bounded the
    model's old, shorter block by [Run.entry_stack_span].  That bound is
    false for the kernel's block: a launch whose [arch_align_stack] pad
    is near 4095 bytes lays a block longer than the span, and the span
    says nothing about the strings' NULs or the exec file name the
    model now publishes.  Everything that needs a size for the initial
    stack image goes through this lemma. *)
Lemma length_entry_stack_image_launch :
  forall v inp mbase ph entry (sp brk : word) draw,
  entry_launch_ok_va v (mkEntry sp brk mbase draw) inp ->
  Z.of_nat (length (entry_stack_image inp mbase ph entry sp draw))
  = (bv_unsigned (ed_top draw) - bv_unsigned sp)%Z.
Proof.
  intros v inp mbase ph entry sp brk draw Hok.
  cbn [entry_launch_ok_va] in Hok.
  destruct Hok as (_ & (_ & _ & Hhi) & _).
  unfold entry_stack_image.
  rewrite length_build_stack_bytes, la_rseq_launch_auxv.
  unfold launch_sp_hi, align_down16 in Hhi.
  pose proof (Z.mod_pos_bound
    (bv_unsigned (ed_top draw) - 8
     - Z.of_nat (launch_string_bytes (in_argv inp) (in_envp inp)
                                     (in_execfn inp)))
    16 ltac:(lia)) as Hm.
  unfold block_pad_len.
  rewrite !Nat2Z.inj_add.
  rewrite Z2Nat.id by lia.
  lia.
Qed.

(** The image does not wrap the address space, with no premise beyond
    the launch conjunct: its top is [ed_top], a user address.  This is
    the side condition every read-back lemma below carries, so a
    consumer that has [Run.entry_launch_ok_va] never has to do the
    arithmetic again. *)
Lemma entry_stack_image_no_wrap :
  forall v inp mbase ph entry (sp brk : word) draw,
  entry_launch_ok_va v (mkEntry sp brk mbase draw) inp ->
  (bv_unsigned sp
   + Z.of_nat (length (entry_stack_image inp mbase ph entry sp draw))
     < 2 ^ 64)%Z.
Proof.
  intros v inp mbase ph entry sp brk draw Hok.
  rewrite (length_entry_stack_image_launch v inp mbase ph entry sp brk draw Hok).
  pose proof (u64_range (ed_top draw)) as Hr. lia.
Qed.

(* ================================================================= *)
(* Stack read corollaries                                            *)
(* ================================================================= *)

Lemma bsb_argc_prefix :
  forall la ph entry (sp top : word) argv envp execfn uid gid hwcap draw,
  exists tl,
  build_stack_bytes la ph entry sp top argv envp execfn uid gid hwcap draw
  = word_le8 (len_word argv) ++ tl.
Proof.
  intros la ph entry sp top argv envp execfn uid gid hwcap draw.
  unfold build_stack_bytes. cbv zeta.
  rewrite (string_addrs_pair argv). cbv beta iota.
  rewrite (string_addrs_pair envp). cbv beta iota.
  eexists. rewrite <- !app_assoc. reflexivity.
Qed.

Lemma read_at_offset : forall segs (sp : word) bytes pre mid post k,
  bytes = pre ++ mid ++ post -> length mid = k ->
  (bv_unsigned sp + Z.of_nat (length bytes) < 2^64)%Z ->
  rdn segs (stack_to_mem sp bytes) (sp + nat_to_word (length pre)) k = Some mid.
Proof.
  intros segs sp bytes pre mid post k Hb Hk Hnw.
  pose proof (u64_range sp) as Hsp64.
  assert (Hlenpre : (length pre <= length bytes)%nat)
    by (rewrite Hb, !length_app; lia).
  assert (Hu : bv_unsigned (sp + nat_to_word (length pre)) = (bv_unsigned sp + Z.of_nat (length pre))%Z).
  { unfold nat_to_word. rewrite bv_add_unsigned, Z_to_bv_unsigned.
    rewrite bv_wrap_add_idemp_r, bv_wrap64_mod.
    apply Z.mod_small. lia. }
  assert (Hsp : (bv_unsigned sp <= bv_unsigned (sp + nat_to_word (length pre)))%Z) by lia.
  assert (Hlen : (Z.to_nat (bv_unsigned (sp + nat_to_word (length pre)) - bv_unsigned sp) + k <= length bytes)%nat)
    by (rewrite Hu, Hb, !length_app; lia).
  rewrite (rdn_stack segs sp bytes k _ Hsp Hlen Hnw).
  rewrite Hu.
  replace (Z.to_nat (bv_unsigned sp + Z.of_nat (length pre) - bv_unsigned sp)) with (length pre) by lia.
  rewrite Hb, skipn_app, skipn_all, Nat.sub_diag.
  cbn [app]. rewrite skipn_O.
  rewrite firstn_app, <- Hk, firstn_all, Nat.sub_diag.
  cbn [firstn]. rewrite app_nil_r. reflexivity.
Qed.

(** A read of the image is a read of the block, because the image IS
    the block: [Run.entry_stack_image] stops at [StackLayout.ed_top]
    and nothing is mapped above it.  The lemma used to carry a bound
    saying the read stayed below the block's top, because the image
    then ran on to the next page boundary; it needs none now, and the
    consumers that passed the bound can drop it. *)
Lemma rdn_image_in_block :
  forall segs inp mbase ph entry (sp : word) draw (a : word) n,
  rdn segs (stack_to_mem sp (entry_stack_image inp mbase ph entry sp draw)) a n
  = rdn segs (stack_to_mem sp
        (build_stack_bytes (launch_auxv inp sp mbase) ph entry sp (ed_top draw)
           (in_argv inp) (in_envp inp) (in_execfn inp)
           (in_uid inp) (in_gid inp) (in_hwcap inp) draw)) a n.
Proof. reflexivity. Qed.

(** [read_at_offset] against the mapped image.  It is [read_at_offset]
    itself now: the image and the block are one list, so there is no
    step between them and no premise beyond the no-wrap side condition
    [entry_stack_image_no_wrap] discharges. *)
Lemma read_at_offset_image :
  forall segs inp mbase ph entry (sp : word) draw pre mid post k,
  entry_stack_image inp mbase ph entry sp draw = pre ++ mid ++ post ->
  length mid = k ->
  (bv_unsigned sp
   + Z.of_nat (length (entry_stack_image inp mbase ph entry sp draw))
     < 2 ^ 64)%Z ->
  rdn segs (stack_to_mem sp (entry_stack_image inp mbase ph entry sp draw))
      (sp + nat_to_word (length pre)) k
  = Some mid.
Proof.
  intros segs inp mbase ph entry sp draw pre mid post k Hb Hk Hnw.
  exact (read_at_offset segs sp _ pre mid post k Hb Hk Hnw).
Qed.

Lemma read_argc : forall inp mbase ph entry segs (sp : word) draw,
  (bv_unsigned sp
   + Z.of_nat (length (entry_stack_image inp mbase ph entry sp draw))
     < 2 ^ 64)%Z ->
  rdn segs (stack_to_mem sp (entry_stack_image inp mbase ph entry sp draw))
      sp 8%nat
  = Some (word_le8 (len_word (in_argv inp))).
Proof.
  intros inp mbase ph entry segs sp draw Hnw.
  destruct (bsb_argc_prefix (launch_auxv inp sp mbase) ph entry sp (ed_top draw)
              (in_argv inp) (in_envp inp) (in_execfn inp)
              (in_uid inp) (in_gid inp) (in_hwcap inp) draw) as [tl E].
  rewrite <- entry_stack_image_block in E.
  pose proof (read_at_offset_image segs inp mbase ph entry sp draw
                [] (word_le8 (len_word (in_argv inp))) tl 8%nat) as H.
  cbn [length] in H.
  rewrite word_add_0 in H.
  apply H; [exact E|reflexivity|exact Hnw].
Qed.

Lemma read_byte_at : forall segs (sp : word) bytes pre s post j,
  bytes = pre ++ s ++ post -> (j < length s)%nat ->
  (bv_unsigned sp + Z.of_nat (length bytes) < 2^64)%Z ->
  rdn segs (stack_to_mem sp bytes) (sp + nat_to_word (length pre + j)) 1%nat
  = Some [nth j s (Z_to_bv 8 0)].
Proof.
  ltac2:(KReplay.run1 (kr_t_PropExec ()) [] "p%1p%2p'2g0000S10g000PO1g004HS11g002;S12g003>S13Q13Q13Q13Q13Q13g003cS14O1O1O1S15O1O1O1S16O1S17O1Q10Q11Q12Q15O1S18O1S19O1S1:Q1:Q1:Q1:g01;MS1;g0069S1<Q1:f4g01;lS1=Q19f3Q1=Q19f2f1O3O3O3g01<IS1>f1g01<aS1?Q19f3O2O2g01=AS1@g01=]S1Ag01>:S1BQ17f7O2g01>dS1CQ1?Q19f6O2O1O2g01?Dg00=^S1DQ13Q14O1O1S1EQ1DQ16O1S1FO2S1GO2g01?aQ19f5f3f1O4g01A]S1HQ19Q19g01B7S1IQ1<g004kS1JQ19O1S1Kg01BRS1LQ19f6f4O3g007US1MQ19f0O2S1NO3Q1<Q1:g01C0S1OQ19f4f6O3g01CNS1PQ19f0Q1OQ19g01CnS1Qf4O1f6O3O3O3O2i201bpB0120O2Q1HQ19Q19Q1IQ1<Q1KQ1LQ19f7f5O3Q1NO3Q1<Q1:Q1OQ19f5f7O3Q1PQ19f0Q1OQ19Q1Qf5O1f7O3O3O3O2pB0120Q1<Q1JQ1:O1S1Rg01DMS1Sf;g01F0S1Tf:f9O2g00n0S1UQ17f:g01G1S1Vg01GlS1WQ1?Q19f8O2f5O2O1O3Q1Qg01HCS1XO1O4Q1MQ1:Q1PQ19g01HbS1YQ19f5f7g00b:Q18g00QLS1ZO2S1[O4g00LGS1\Q19O1S1]O3O2O3f0Q19Q1IQ1<Q1KQ1LQ19f9f7O3Q1NO3Q1<Q1:Q1OQ19f7f9O3Q1PQ19f0Q1OQ19Q1Qf7O1f9O3O3O3O2Q1IQ1<Q1KQ1LQ19f:f8O3Q1MQ19f1O2O3Q1<Q1:Q1OQ19f8f:O3Q1PQ19f1Q1OQ19Q1Qf8O1f:O3O3O3Q1<Q1RQ1Sf?Q1Tf>f=O2Q1UQ17f>Q1VQ1WQ1?Q19f<O2f9O2O1O3Q1QQ1XO1O4Q1MQ1:Q1PQ19Q1YQ19f9f;Q1[O4Q1]O3O2O3f0Q1<Q1KQ1LQ19f<f:O3Q1MQ19f3O2O3Q1<Q1:Q1OQ19f;f=O3Q1PQ19f4Q1OQ19Q1Qf;O1f=O3O3O3g01I>S1^Q1:Q1OQ19f<f>O3S1_Q1:Q1<Q1:f?Q1=Q19g01IZS1`Q19f=f?O3S1af0O3O3i211lpB0121g01J9S1bQ1:Q1=Q19Q1`Q19f<f>O3S1cQ1_O3f>g01JUQ19f<f>O3O4Q1PQ19f5Q1OQ19Q1Qf<O1f>O3O3S1df0O6Q1<Q1:f>Q1=Q19Q1cQ1dO3O3g01K6fCfBfAQ1=Q19f@Q1aO3S1eQ1PQ19f6Q1]O3S1fQ1=Q19Q1OQ19Q1Qf=O1f?O3f>O3S1gQ1QQ1XO1O7Q1<Q1:fAQ1=Q19Q1eQ1=Q19Q1fQ1gO3O3O3Q1<Q1;Q1?Q19Q1PQ19f7Q1]O3S1hO2Q1QQ1XO1O3Q1@Q1AQ1BQ17fDO2S1iQ1CQ1?Q19fCO2S1jO1S1kO2Q1GO2S1lQ1<Q1RQ1SfFQ1TfEfDO2S1mQ1UQ17fEQ1VQ1?Q19Q1=Q19fCQ1`Q19f@fBO3S1nO3S1oO2O1O3Q1QQ1XO1O4Q1MQ1:Q1PQ19f9Q1]O3S1pO2S1qO3pB1000pB1000pB1000Q1^Q1;Q1?Q19Q1=Q19fAQ1`Q19f>f@O3S1rO3S1sO2Q1;Q1<Q1:fCQ1=Q19Q1=Q19fBQ1`Q19f?fAO3S1tO3Q1=Q19Q1PQ19f8Q1]O3S1uQ1=Q19Q1OQ19Q1Qf?O1fAO3f@O3O3O3O3S1vQ1<Q1;Q1?Q19Q1pO2S1wQ1QQ1XO1O3S1xQ1@Q1AQ1BQ17fFO2Q1CQ1?Q19fEO2S1yO1S1zO2Q1GO2S1{Q1<Q1RQ1SfHQ1TfGfFO2S1|Q1UQ17fGQ1Vf3O1O3Q1QQ1XO1O4Q1MQ1:Q1PQ19f;Q1]O3S1}O2S1~O3pB1000pB1000pB1000i221npB0122f0Q1WQ1?Q19fAO2S20Q1?Q19Q1rO2O2g01LlQ19fAQ1rO3O6Q1<Q1:fBQ1=Q19Q1sQ1=Q19Q1hQ1=Q19Q1OQ19Q1Qf>O1f@O3f?O3O3O3O3Q1<Q1;Q1?Q19Q1uO2S21Q1QQ1XO1O3S22Q1@Q1AQ1BQ17fEO2Q1CQ1?Q19fDO2S23O1O2Q1GO2Q1<Q1RQ1SfGQ1TfFfEO2Q1UQ17fFQ1VQ1WQ23Q1?Q19Q1`Q19fAfCO3S24O2O2O1O3Q1QQ1XO1O4Q1MQ1:Q1PQ19f:Q1]O3S25O2O3pB1000pB1000S26pB1000Q1^Q1;Q1?Q19Q1tO2S27Q1;Q1<Q1:fDQ1=Q19Q1oQ1=Q19Q1pQ1=Q19Q1OQ19Q1Qf@O1fBO3fAO3O3O3O3Q1<Q1;Q1?Q19Q25O2Q1QQ1XO1O3Q1@Q1AQ1BQ17fGO2Q1CQ1?Q19fFO2S28O1S29O2Q1GO2Q1<Q1RQ1SfIQ1TfHfGO2Q1UQ17fHQ1VQ1WQ28f3O2O1O3Q1QQ1XO1O4Q1MQ1:Q1PQ19f<Q1]O3O2O3pB1000pB1000pB1000pB0122f0f?g01MKQ19fAf?g01N0g01N[S2:f?Q20O2g01O5S2;Q1Cf?O1Q1CQ20O1S2<O2g01OQS2=Q1;g00;CS2>Q2:Q1CQ2;g01P6f?Q1Cf?O1g00ooS2?Q2>Q1Cf?O1O2Q20Q2<Q2?Q2>Q2<O2O<g01PXS2@Q1vQ1xQ1{Q1<Q1RQ1SfHQ1|Q1UQ17fGQ1VQ1WQ1yQ1?Q19Q1`Q19fBfDO3S2AO2O2O1O3Q1QQ1XO1O4Q1~O3pB1000S2BpB1000pB1000Q1vQ1<Q2>Q1CQ1wO1Q1DQ14O1O3Q2BpB1000pB1000S2Cg01Q?S2DQ1vQ26Q1vp-0p-0f1f1pB1000i231ypB0123i241xpB0124S2EQ1<Q2>Q1CQ21O1S2FQ1DQ14O1O3S2GQ2EQ1@Q1AQ1iQ2>f0pB0124Q1kO1O2Q1GO2Q1<Q1RQ1SfEQ1TfDfCO2Q1UQ17fDQ1VQ1WQ1?Q19fBO2S2HQ27O2O1O3Q1QQ1XO1O4Q1MQ1:Q1uO2O3O2S2IO2g01QiQ1vO1Q2DQ22Q1lQ1<Q1RQ1SfFQ1mQ1UQ17fEQ1VQ1WQ1jQ1?Q19Q1nO2O2O1O3Q1QQ1XO1O4Q1qO3pB1000S2JQ2GQ2IQ2=Q1;Q2>Q1<Q1;O1Q1CQ1<Q2>O1Q1;Q1;g01RGQ1<Q2>Q1Cf1O1Q1Cf0O1O3Q1<Q1;f1f0O3g01Rdf1f0O2O3pB0123pB0124Q21Q2FQ2?Q2>Q2FO2Q1QQ1XO1Q1DQ14O1Q2?Q2>Q1DQ14O1O2O<g01SGQ2JQ2IQ2?p-0Q2IO2Q1<p-0Q2JQ2IO3eO3O6O6f0O4Q2CQ2@Q1>f@Q2HO2Q1@Q1Cf@O1Q1CQ2HO1S2KO2S2LQ2=Q1;Q2>Q1>Q1CQ1@g01Smf@Q1Cf@O1Q2?Q2>Q1Cf@O1O2Q2HQ2KQ2?Q2>Q2KO2O<f>O4Q2Lg01TOS2MfAO1Q2;Q1ZQ1CfAO1O2Q2MQ28O1Q2;Q1ZQ29O2Q2MQ1yO1Q2;Q1ZQ1zO2Q2MQ1?Q19Q1PQ19f=Q1]O3O2S2NO1Q2;Q1ZQ1CQ2NO1O2g01U4Q1EQ1FO2Q1@Q1ZQ1EO2S2OQ2;Q1ZQ1FO2Q1@Q1ZQ1GO2S2PpB1000pB1000Q2;Q1ZQ1EO2S2Qg01U\S2Rg01V8Q1EQ1Ff1O3pB0000i252HapB0125Q2QQ2RQ2;Q1ZQ1GO2pB1000S2SpB1125f0f2O1Q2SQ2Of3f0f4O2i261apB0126Q2OQ2PpB1126Q2>Q2>Q1\g01V\S2TO1Q10Q2TO1g01WHQ2>g01WfQ2>f2O2f1g01XDQ2>O1O4g01XbQ2>O1g01Y@g01YdS2UQ2>O1g01ZOS2Vg01ZnS2WQ2Wg01[NS2Xg01[nS2YQ2UQ2>O1Q2VQ2WQ2WQ2Xg01\RS2ZQ2>g01]=S2[Q2>Q14O2S2\g01]`Q2[Q2>Q13Q14O1O2S2]O4g01^GS2^O7g00fGQ2WO1Q2YQ2UQ2>O1Q2VQ2WQ2WQ2XQ2ZQ2>Q2\g01^gQ2]O4Q2^O7O8g01_NQ2UQ2>O1Q2XO2g01`0f0f2Q2?g0087S2_g01`bS2`O2Q1<Q2_g01aBf0f2O2Q2`O3dg01anQ2>Q1Zf1O3O4i274__ffpB2127i288__varmappB2128i295__witpB2129i2:4__x1pB012:i2;4__x2pB012;Q2>Q2>Q1@f0f1O2Q2;f1f2O2pB1000pB112:pB112;f0Q1CQ1?Q19fLO2O1Q1CfJO1f9O3i2<7__arithpB212<i2=6__sat4pB212=i2>6__sat3pB212>pB212>pB212=i2?5cstr2pB212?i2@5cstr1pB212@i2A5cstr0pB212Ai2B4cstrpB212Bi2C3Hj0pB212Ci2D2H0pB212DO4O4O6Q1vQ1xQ1{Q1<Q1RQ1SfHQ1|Q1UQ17fGQ1VQ1WQ1yfBO2O1O3Q1QQ1XO1O4S2aQ1~O3pB1000pB1000pB1000Q1bQ19Q1YQ19f@fBQ1[O4S2bf9g01bMQ19fBf@f9Q1[f5O6O4Q1<Q19f9Q2bO3Q1^Q19f:Q19Q1<Q1RQ2aQ1MQ1:Q1PQ19f0Q1]O3O2O3pB0120f1g00><Q1:Q1=Q19fDQ1=Q19fCfBO3O3Q1:Q1<Q1:f0Q1=Q19Q1=Q19fEQ2AO3Q1=Q19Q1}Q1=Q19Q1OQ19Q1QfBO1fDO3S2cfCO3O3O3S2dO3i2E5bytespB012EQ1<Q1:fCQ1=Q19Q24Q1PQ19f:Q1OQ19Q1QfAO1fCO3S2eO3S2fO3S2gO3g01boQ1:Q1<Q1:O1S2hg01ciQ1:O1Q1=Q19fEQ1=Q19fDfCO3S2iO3Q1=Q19fEQ1=Q19Q1=Q19Q2AQ1PQ19f;Q2cO3S2jO3S2kfCO3S2lO3g01dYQ1:Q1:Q1:pB1000S2mQ2hg01eTS2nQ1:Q1:Q2hQ2hO4S2oQ1=Q19O1S2pg01f;S2qQ1:Q2mpB1000S2rQ2nQ1:Q2mQ2hQ2oO4S2sg01fhQ2rQ2sg01g^S2tQ1:Q2mQ2oQ2tQ1:Q1:Q2hg01hUQ1:O1O4O4O3S2uQ2pO4fEg01iDS2vQ1:fEO2Q2iQ2lQ2qQ2rQ2sQ2uQ2pfDQ2kf0fCfCQ2vQ1:fCO2O:O;Q2dQ2dQ2vQ1:Q2dO2O9i2F5lemmapB012Ff4Q1^Q1:Q1=Q19Q24Q1=Q19Q2ffBO3O3Q1:Q1<Q1:Q1=Q19fEf0O3Q2dO3pB0121Q1^Q1:Q1=Q19fDQ1=Q19Q24Q1=Q19Q25Q1=Q19Q2efBO3O3S2wO3O3S2xQ1:Q1<Q1:Q1=Q19fEQ1=Q19Q2AQ1=Q19Q2jfCO3O3O3f0O3pB0121Q2?Q1:Q2xO2Q1=Q19Q1=Q19fDQ24O3Q2wO3g01j0S2yQ19fDQ24Q2wO4O6Q1=Q19Q2gfBO3Q2yQ19Q24Q2ffBO4O6O2fEf@O6Q2?Q1;Q1QQ1XO1O2f>O3Q1YQ19fAfCQ1[O4f0O6pB212Di2G1HpB212GpB212GpB212Gi2H3HsjpB212Hi2I5HskippB012Ii2J4HnthpB012Jf1f0O2n2001000010121000000pB012GpB0120f1f0O2n2011000010121124000i2K1epB212Ki2L3HnwpB012Li2M2HjpB012Mi2N2HbpB012Ni2O1jpB012Oi2P4postpB012Pi2Q1spB012Qi2R3prepB012RpB012Ei2S2sppB012Si2T4segspB012To").
Qed.

(** [read_byte_at] against the mapped image, for the same reason as
    [read_at_offset_image]. *)
Lemma read_byte_at_image :
  forall segs inp mbase ph entry (sp : word) draw pre s post j,
  entry_stack_image inp mbase ph entry sp draw = pre ++ s ++ post ->
  (j < length s)%nat ->
  (bv_unsigned sp
   + Z.of_nat (length (entry_stack_image inp mbase ph entry sp draw))
     < 2 ^ 64)%Z ->
  rdn segs (stack_to_mem sp (entry_stack_image inp mbase ph entry sp draw))
      (sp + nat_to_word (length pre + j)) 1%nat
  = Some [nth j s (Z_to_bv 8 0)].
Proof.
  intros segs inp mbase ph entry sp draw pre s post j Hb Hj Hnw.
  exact (read_byte_at segs sp _ pre s post j Hb Hj Hnw).
Qed.

(** Bytes are typed: every byte is below 256 by construction, with no
    need for a separate [Forall (fun b => b < 256)] hypothesis. *)
Lemma nth_app0_bound : forall (a1 : list byte) j,
  (bv_unsigned (nth j (a1 ++ [Z_to_bv 8 0]) (Z_to_bv 8 0)) < 256)%Z.
Proof.
  intros a1 j. apply u8_range.
Qed.

(* ================================================================= *)
(* THE WRAPPER BRIDGE                                                 *)
(*                                                                   *)
(* This repo's [init_machine_state] sets [ms_mem] to a wrapper that,  *)
(* for stack addresses below [sp] (and at or above                    *)
(* [Run.stack_window_lo]), returns [Some 0], else defers to the raw   *)
(* [stack_to_mem].  Every                                             *)
(* read the binaries perform is at [addr >= sp], where the zero-fill  *)
(* guard is false, so the wrapper agrees with [stack_to_mem].         *)
(* ================================================================= *)

(** The stack VMA's end is inside the user address space.

    [Run.entry_page_top] is [StackLayout.ed_top] itself: the image runs
    from [sp] to the VMA's end and there is no page tail above it, so
    this is the second part of [Run.valid_stack_top_va] — the rule
    [setup_arg_pages] (fs/exec.c, Linux v6.18.46, commit 1f99e9ab748f)
    imposes.  [stack_top] starts at [STACK_TOP] and
    [randomize_stack_top] (mm/util.c) and [arch_align_stack]
    (arch/riscv/kernel/process.c) only ever move it DOWN.

    It used to be a computation: the model laid a block shorter than
    the kernel's, bounded its length by [Run.entry_stack_span] and
    rounded the top up to a page.  With the kernel's own block the top
    is a launch fact, so mapping the whole stack VMA still needs no
    narrowing of the entry quantifier — the soundness hole
    [Run.valid_entry]'s own note argues against. *)
Lemma entry_page_top_within_window :
  forall v inp mbase (sp brk : word) draw,
  entry_launch_ok_va v (mkEntry sp brk mbase draw) inp ->
  (entry_page_top draw <= va_stack_top v)%Z.
Proof.
  intros v inp mbase sp brk draw Hok.
  cbn [entry_launch_ok_va] in Hok.
  destruct Hok as ((_ & Htop & _) & _ & _).
  unfold entry_page_top. exact Htop.
Qed.

(** The proof-side mirror of [Run.init_machine_state]'s [ms_mem].  Its
    arguments are the launch's, in [Run.entry_stack_image]'s own order:
    the inputs (which now carry the kernel build and the exec file
    name), the mmap base that the auxv's AT_SYSINFO_EHDR and the
    window's guard-gap floor read, the program headers, the entry
    point, the stack pointer and the entry draw. *)
Definition wrap_mem (inp : ProcInput) (mbase : word) (ph : PhdrInfo)
    (entry sp : word) (draw : EntryDraw) : word -> option byte :=
  fun addr =>
    match stack_to_mem sp (entry_stack_image inp mbase ph entry sp draw) addr with
    | Some b => Some b
    | None =>
      if andb (Z.leb (stack_window_lo (in_kernel inp) mbase draw)
                     (bv_unsigned addr))
              (Z.ltb (bv_unsigned addr) (bv_unsigned sp))
      then Some (Z_to_bv 8 0) else None
    end.

Lemma init_mkst : forall segs (pc : N) ph (sp mbase : word) draw inp,
  init_machine_state segs pc ph sp mbase draw inp =
  @mkst fx0 (regupd (regupd bvmap_empty 10 (Z_to_bv 64 0)) 2 sp)
       (Z_to_bv 64 (Z.of_N pc))
       (wrap_mem inp mbase ph (Z_to_bv 64 (Z.of_N pc)) sp draw)
       (seg_rom segs).
Proof. intros. reflexivity. Qed.

(** Above (or at) [sp], the wrapper equals the raw [stack_to_mem]:
    the zero-fill branch is gated by [addr < sp], which is false. *)
Lemma wrap_above_sp : forall inp mbase ph entry (sp : word) draw (x : word),
  (bv_unsigned sp <= bv_unsigned x)%Z ->
  wrap_mem inp mbase ph entry sp draw x
  = stack_to_mem sp (entry_stack_image inp mbase ph entry sp draw) x.
Proof.
  intros inp mbase ph entry sp draw x Hx. unfold wrap_mem.
  destruct (stack_to_mem sp (entry_stack_image inp mbase ph entry sp draw) x)
    as [b|] eqn:E; [reflexivity|].
  assert (Hltf : Z.ltb (bv_unsigned x) (bv_unsigned sp) = false)
    by (apply Z.ltb_ge; lia).
  rewrite Hltf, andb_false_r. reflexivity.
Qed.

Lemma rdn_wrap_stack_above :
  forall segs inp mbase ph entry (sp : word) draw (a : word) n,
  (bv_unsigned sp <= bv_unsigned a)%Z ->
  (bv_unsigned a + Z.of_nat n <= 2 ^ 64)%Z ->
  rdn segs (wrap_mem inp mbase ph entry sp draw) a n
  = rdn segs (stack_to_mem sp (entry_stack_image inp mbase ph entry sp draw)) a n.
Proof.
  intros segs inp mbase ph entry sp draw a n Hsp Hnw.
  apply rdn_ext; [exact Hnw|].
  intros x Hx. apply wrap_above_sp. lia.
Qed.
End WithFP3.
