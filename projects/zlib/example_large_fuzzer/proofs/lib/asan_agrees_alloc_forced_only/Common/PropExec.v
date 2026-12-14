(* Copyright (c) 2026 Theorem Labs, PBC *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-11: module paths changed for zlib/example_large_fuzzer and the binders of la_rseq_launch_auxv reordered; from theories/Common/PropExec.v of linux-process-semantics at b84e73efda97 *)
(** * Common.PropExec — propositional symbolic-execution engine.

    Image-INDEPENDENT proof infrastructure: a propositional single-step
    engine ([mkst]/[getr]/[regupd], value shapes [v_addi]/[v_mul]/[v_andi],
    conditions [c_lts]/[c_eq], per-instruction [step_*] lemmas) together with
    the layout/read lemmas needed to drive a symbolic argv-byte read.

    Built on stdpp-bitvector and the RISC-V ISA semantics in
    semantics: machine values are [word = bv 64], register indices are
    [reg = bv 5], bytes are [byte = bv 8].  The decode hypotheses are
    over [DecodeC.decode_any] (instruction AST + size), the
    value shapes are [Z_to_bv 64] of plain-[Z] expressions over
    [bv_unsigned]/[bv_signed], and there are no branch/jump alignment
    side conditions — the ISA model has no alignment check. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import FunctionalExtensionality.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Run.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import PlacementSearch.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
Import ListNotations.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_PropExec () := "I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums8positive03I47Corelib7Numbers7BinNums1N00I47Corelib4Init5Logic3and00I47Corelib4Init5Logic2eq00I47Corelib7Numbers7BinNums1Z00C45stdpp9bitvector;definitions;bv_unsignedC45stdpp9bitvector;definitions5bv_eqC4ELinuxProcessSemantics5Riscv7Prelude4sextC45stdpp9bitvector;definitions9bv_concatC45stdpp9bitvector;definitions7Z_to_bvK47Corelib7Numbers7BinNums1Z01C:9OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec7WithFP15v_luiC56Stdlib6ZArith6BinInt1Z6shiftlC45stdpp9bitvector;definitions9bv_signedK47Corelib7Numbers7BinNums1Z02C47Corelib4Init5Logic8eq_ind_rC45stdpp9bitvector;definitions7bv_wrapC45stdpp9bitvector;definitions8bv_swrapC35stdpp7tactics<f_equal_helpK47Corelib4Init5Logic2eq01C56Stdlib6ZArith6BinInt1Z3lorC56Stdlib6ZArith6BinInt1Z4of_NC45stdpp9bitvector;definitionsDbv_unsigned_in_rangeC56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z2ltC45stdpp9bitvector;definitions:bv_modulusC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z;lt_ge_casesI47Corelib4Init5Logic2or00C45stdpp9bitvector;definitions>bv_swrap_smallC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z3oppK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega7EnvRing5PExpr07K46Stdlib9micromega7EnvRing5PExpr01K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega7EnvRing5PExpr06C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundI47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findK47Corelib4Init9Datatypes4list02K46Stdlib9micromega:ZMicromega;ZArithProof03K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K47Corelib4Init9Datatypes3nat02K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega7EnvRing5PExpr05C56Stdlib6ZArith6BinInt1Z3subK46Stdlib9micromega7EnvRing5PExpr04K46Stdlib9micromega=RingMicromega3Op201C:9OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec7WithFP1;bv_swrap_hiK47Corelib7Numbers7BinNums1N01C47Corelib4Init5Logic6eq_indI47Corelib4Init5Logic5False00K47Corelib4Init5Logic4True01C47Corelib4Init5Logic9False_indC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z?shiftl_mul_pow2K46Stdlib9micromega6VarMap1t01C46Stdlib9micromega;ZifyClasses;rew_iff_revC46Stdlib9micromega;ZifyClasses5mkrelC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses5mkappC56Stdlib6ZArith6BinInt1Z7lor_0_rC45stdpp9bitvector;definitions=Z_to_bv_smallC45stdpp9bitvector;definitionsBbv_concat_unsignedC56Stdlib6NArith6BinNat1N3addC45stdpp9bitvector;definitions@Z_to_bv_unsignedC:9OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec7WithFP1?sext32_unsignedI4ELinuxProcessSemantics?LinuxProcessSem<MemImageType7Segment00I47Corelib4Init9Datatypes3nat00C47Corelib4Init9Datatypes3appC47Corelib4Init5Peano2ltC47Corelib4Init9Datatypes6lengthC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z6of_natC:9OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec7WithFP3Dnth_error_skipn_consI47Corelib4Init5Logic2ex00I47Corelib4Init9Datatypes6option00C46Stdlib5Lists4List9nth_errorK47Corelib4Init9Datatypes6option01C47Corelib5Lists7ListDef5skipnC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec3rdnC4ELinuxProcessSemantics?LinuxProcessSem;StackLayout<stack_to_memC45stdpp9bitvector;definitions6bv_addC4ELinuxProcessSemantics?LinuxProcessSem6BvBase;nat_to_wordC47Corelib4Init3Nat3addC47Corelib5Lists7ListDef3nthC47Corelib5Lists7ListDef6firstnC47Corelib4Init5Logic6eq_symC46Stdlib5Lists4List<firstn_skipnC:9OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec7WithFP3>read_at_offsetC46Stdlib5Lists4List:length_appC46Stdlib5Lists4List@firstn_length_leI47Corelib4Init5Peano2le00C56Stdlib6ZArith4Znat5Nat2Z6inj_leC46Stdlib9micromega;ZifyClasses7rew_iffC46Stdlib9micromega;ZifyClasses:impl_morphC47Corelib4Init5Logic7iff_symC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC46Stdlib9micromega;ZifyClasses6eq_iffC56Stdlib6ZArith4Znat5Nat2Z6inj_ltC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegK46Stdlib9micromega6VarMap1t03C46Stdlib5Lists4List=nth_error_nthC47Corelib7Classes9MorphismsMtrans_co_eq_inv_impl_morphismC47Corelib7Classes?RelationClasses=eq_TransitiveC47Corelib7Classes9MorphismsNReflexive_partial_app_morphismC47Corelib7Classes9Morphisms:respectfulC47Corelib7Classes9Morphisms@reflexive_properC47Corelib7Classes9MorphismsIreflexive_reflexive_proxyC47Corelib7Classes9MorphismsJreflexive_eq_dom_reflexiveC47Corelib7Classes?RelationClasses<eq_ReflexiveC47Corelib7Classes9Morphisms?eq_proper_proxyC46Stdlib5Lists4List9app_assoc".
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
  ltac2:(KReplay.run1 (kr_t_PropExec ()) [] "p%1p%2p%3p'2g0000S10g000SS11g0011S12Q12g001VS13Q12g002;S14O1O1O1O1S15O1S16O1g002`S17Q10f0O1Q10f1O1g003>S18g003YS19Q10f2O1f1f0O3Q19g0043S1:g004QS1;f3f2O2Q1;f3f1O2O3S1<pB1000Q19Q1:Q1;f2f1O2Q1;f2f0O2O3Q19Q10f3O1f2f1O3pB1000S1=Q1<Q19Q10f4O1f3f2O3pB1000g005;f2f1f0O3f0n2001000000120000000i202b2pB0120i212b1pB0121i221npB0122Q17Q10f0O1Q10f1O1Q1=pB1120pB1121pB1122f0Q11Q12Q12Q12Q12Q12Q12Q14O1O1S1>O1O1O1S1?O1S1@O1S1Ag005_Q11Q1?O1S1BQ1Ag006JS1CQ1BQ16Q11Q12Q12Q13Q14O1O1O1S1DO1S1Ef1g0072S1FQ1Eg007XS1GO2S1HO5S1IO3S1Jg0086g009cS1Kg00:CS1LQ16f1O2g00:kS1MQ1DO1S1NO2S1OO1S1Pg00;IS1QQ1:g00;gS1RQ1Ag00<MS1SQ1BQ1;Q1BQ1IO2S1TO2S1UO2Q1:Q19Q1:f0Q1;Q1AQ1FQ1AQ1KQ1LQ16f2O2Q1NO2S1VO2O2O3i231zpB0123Q1QQ1:Q1RQ1AQ1OO2Q1:Q19Q1:Q1RQ1AQ1SQ1BQ1;Q1BQ1CQ1BQ16Q1Ef2Q1HO5O2O2O2f0O3pB0123g00=4Q1:Q1:Q1RQ1AO1S1WQ1WQ1UQ1Og00=QS1XQ1:Q1:pB1000Q1WO2Q1QQ1:g00=kS1YQ1KQ1;Q16f1O2S1Zg00>HS1[Q1EO1S1\O2S1]Q1;Q1EQ1HO2S1^O2Q1:Q19Q1:Q1SQ1Bf0O2S1_Q1VO3pB0123S1`Q1QQ1:Q1GQ1:Q19Q1:Q1SQ1BQ1YQ1KQ1;Q16f2O2S1aQ1\O2S1bf0O2O2Q1VO3pB0123Q1QQ1:Q1]Q1`g00>fQ16f1O2Q18g00?YS1cQ1GQ1ZO2g00@5S1dQ1Zg00@QS1eQ16O1S1fO2O2Q1QQ1:g00A:S1gQ1ag00AWS1hQ1MQ12Q14O1O1S1iQ1\O2S1jO2Q1:Q19Q1:Q1_Q1KQ1SQ16Q1;Q16f3O2S1kO2Q1NO2O3pB0123Q1QQ1:Q1gQ1SQ16Q1aO2S1lQ1hQ1iQ1NO2S1mO2Q1:Q19Q1:Q1SQ1BQ1gQ1kQ1jO2O2f0O3pB0123g00B4Q1aQ1hQ1iQ1MQ13Q13Q1>O1O1S1nO1S1oO2S1pO2g00BYS1qQ1dQ1aQ1pO2Q1cQ1pQ1aO2O2Q1qQ1dQ1kQ1pO2Q1cQ1pQ1kO2Q19Q1:Q1SQ1BQ1gQ1;Q16f4O2S1rQ1mO2O2Q1gQ1SQ16Q1rO2Q1mO2O3f0Q1dQ1rQ1pO2Q1QQ1:Q1gQ1;Q16f5O2S1sQ1mO2S1tQ1:Q19Q1:f0Q1gQ1SQ16Q1;Q16f6O2S1uO2Q1mO2O3pB0123S1vQ1QQ1:Q1sQ1:Q19Q1:Q1gQ1uQ1mO2S1wQ1gf0Q1mO2S1xO3pB0123Q1XQ1:Q1tO2Q1SQ16Q1sO2S1yg00C3S1zQ16Q1sg00C`S1{Q1iQ1MQ15O1S1|O2S1}Q1dQ1GQ1iO2S1~Q1cQ1GQ1|O2Q1dQ1GQ1hQ1iQ1|O2S20O2pB1000pB1000S21Q1cQ1GQ1iO2S22g00DHS23g00DdS24Q1iQ1|f1O3pB0000i242HapB0124S25Q22Q23Q1cQ1GQ20O2pB1000pB1124S26Q1{Q1iQ1oO2S27Q1~Q1cQ1GQ1oO2Q1dQ1GQ1pO2pB1000pB1000S28Q22Q23Q24Q1iQ1of1O3pB0000pB0124S29Q22Q23Q1cQ1GQ1pO2pB1000pB1124S2:Q18Q1cQ1GQ1;Q16f9O2S2;O2S2<Q1dQ2;Q20O2S2=Q18Q1cg00EHS2>Q1pO1S2?Q1;Q16f:O2S2@O2Q1dQ2@Q1pO2O2f7Q1cQ1GQ1;Q16f;O2O2S2AQ1dQ1;Q16f<O2Q20O2S2BQ1:g00EeS2Cg00FES2DO1g00G1S2EQ2DO1g00GQQ1:f1O2S2Fg00GoS2GQ1:O1g00HMS2Hg00I1S2IQ1:O1g00I\S2Jg00J;S2KQ2Kg00J[S2Lg00K;S2MQ2IQ1:O1Q2JQ2KQ2KQ2Lg00K_S2NQ1:g00LJQ1:Q14O2S2Og00LmS2Pg00MTS2QQ1:g00N7S2RQ1:Q1iO2S2SQ11Q1nO1O3S2TO4g00NZS2UO7S2Vg00O:S2WQ2KO1Q2HQ2IQ1:O1Q2JQ2KQ2KQ2LQ2MQ2IQ1:O1Q2JQ2KQ2KQ2LQ2NQ1:Q2RQ1:Q1GO2S2Xg00O\S2YQ2OO4Q2UO7S2ZQ2WQ2KO1g00PCS2[Q2IQ1:O1Q2JQ2KQ2KQ2LQ2MQ2IQ1:O1Q2JQ2KQ2KQ2LQ2NQ1:g00PgS2\Q1:Q2TO2Q2YQ2OO4Q2UO7Q2VO7O8O8g00QJQ2IQ1:O1Q2LO2S2]g00Qlf0f2Q1Xg00R^S2^g00S>S2_O2Q19Q2^g00S^f0f2O2Q2_O3dg00TJQ1:Q1Gf1O3O4S2`i254__ffpB2125i268__varmappB2126i275__witpB2127i284__x1pB0128Q1:Q1df0Q1pO2S2aQ1cQ1Gf1O2S2bQ18Q1cQ2?f2O2Q1df2Q1pO2O2pB1000pB1000pB1128f0Q1;Q16f>O2S2cf9f2O3i297__arithpB2129i2:2H0pB012:i2;1HpB012;f1f0O2n2001000010121000000i2<6__sat0pB212<i2=6__sat1pB212=i2>6__sat2pB212>i2?6__sat3pB212?O3O6Q1SQ1BQ1tO2S2dQ1zQ1BQ1tQ1{Q1iQ1NO2S2eQ1~Q1cQ1GQ1NO2S2fQ1dQ1GQ1mO2S2gpB1000pB1000S2hQ22Q23Q24Q1iQ1Nf1O3pB0000pB0124S2iQ22Q23Q1cQ1GQ1mO2pB1000pB1124S2jQ1}Q21Q25Q26Q1{Q1iQ1MQ13Q13Q13Q13Q14O1O1O1O1S2kO1S2lO2S2mQ1~Q1cQ1GQ2lO2Q1dQ1GQ1hQ1iQ2lO2S2nO2pB1000pB1000S2oQ22Q23Q24Q1iQ2lf1O3pB0000pB0124S2pQ22Q23Q1cQ1GQ2nO2pB1000pB1124S2qQ27Q28Q29Q2:Q18Q1cQ1GQ1;Q16f=O2S2rO2S2sQ1dQ2rQ20O2S2tQ18Q1cQ2>Q2nO1S2uQ1gQ2cQ1mO2S2vO2Q1dQ2vQ2nO2O2f;Q1cQ1GQ1;Q16f?O2O2S2wQ1dQ1;Q16f@O2Q20O2S2xQ1:g00TiS2yQ2Dg00UIg00V5S2zQ1:g00V^S2{O2S2|g00W=S2}g00WiS2~Q1:Q2|Q2zQ1:g00XRS30Q30Q2{O1O1O2S31O3g00Y1S32O2O2S33Q2yQ2DQ2}Q2~Q1:g00Y]S34Q1:g00ZFQ1:Q1MQ12Q12Q12Q12Q12Q12Q1@O1O1O1O1O1O1O1O2S35Q31O3Q2|O3Q32O2Q2CQ2DO1O3O3Q2EQ2DO1Q2FQ2GQ1:O1Q2HQ2IQ1:O1Q2JQ2KQ2KQ2LQ2VQ2WQ2KO1Q2HQ2IQ1:O1Q2JQ2KQ2KQ2LQ2ZQ2WQ2KO1Q2[Q2IQ1:O1Q2JQ2KQ2KQ2LQ2MQ2IQ1:O1Q2JQ2KQ2KQ2LQ2NQ1:Q2\Q1:Q2QQ1:Q2SQ11Q2kO1O3S36O2Q2Yg00ZoS37Q1:Q2OQ2QQ1:Q2SQ1EO3S38O3S39O4Q2UO7Q2MQ2IQ1:O1Q2JQ2KQ2KQ2LQ2NQ1:Q39Q2PQ36O4Q2UO7O7O8O8Q2]Q2`pB2125pB2126pB2127pB0128Q1:Q2aQ2bQ18Q1cQ2uQ1gf2Q1mO2S3:O2Q1dQ3:Q2nO2O2pB1000pB1000pB1128f0Q1;Q16fBO2S3;f=f2O3pB2129pB012:pB012;f1f0O2n2001000010121000000pB212<pB212=pB212>pB212?i2@6__sat4pB212@i2A6__sat5pB212Ai2B6__sat6pB212Bi2C6__sat7pB212CO3O6i2D3HltpB012Df0O1Q1cQ1pQ1rO2Q1QQ1:g00[RS3<Q1tQ1eQ1BO1S3=O2Q1vQ1QQ1:Q3<Q1sQ1fO2Q1:Q19Q1:Q3<Q1wQ3=O2Q1xO3pB0123Q2eQ2hQ2iQ2jQ1{Q1iQ1MQ1?O1S3>O2S3?Q1~Q1cQ1GQ3>O2Q1dQ1GQ1hQ1iQ3>O2S3@O2pB1000pB1000S3AQ22Q23Q24Q1iQ3>f1O3pB0000pB0124S3BQ22Q23Q1cQ1GQ3@O2pB1000pB1124S3CQ1}Q21Q25Q26Q27Q28Q29Q2:Q18Q2sQ2tQ19Q1:Q3<Q2vQ3@O2Q1gQ3<Q2cQ20O2Q1mO2O3f;Q2wQ2xQ1:Q2CQ2DO1Q2EQ2DO1Q2FQ2GQ1:O1Q2MQ2IQ1:O1Q2JQ2KQ2KQ2LQ2NQ1:g00[oS3DQ1:Q39Q2QQ1:Q2SQ1BO3S3EO3g00\RQ37Q1:Q3DQ1:Q2OQ2QQ1:Q2SQ16O3S3FO3Q38O3O4Q2UO7Q2]Q2`pB2125pB2126pB2127pB0128Q1:Q19Q1:Q3<Q1xQ3@O2Q1gQ3<f0Q20O2Q1mO2O3pB1128f0Q3;O1pB2129pB012:pB012;f1f0O2n2001000010121000000pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CQ1yg00]9S3GQ16Q1sQ19Q17Q16g00^lS3HO3S3Ig00_JS3JQ17Q16Q17Q17p-0f0g00_fS3KQ23n0112200020010000i2E1epB012ES3Lg00`CS3MQ3Hf0O6Q3Kg00`_Q3Kf0O2S3NpB212:pB012;g00a>S3OQ3IO1eQ1}Q21Q25Q26Q27Q28Q29Q2:Q18Q2<Q2=Q1cQ1pQ2@O2f7Q2AQ2BQ1:Q2CQ2DO1Q2EQ2DO1Q2FQ2GQ1:O1Q2HQ2IQ1:O1Q2JQ2KQ2KQ2LQ2MQ2IQ1:O1Q2JQ2KQ2KQ2LQ2NQ1:Q2TQ2YQ2OO4Q2UO7S3PQ2WQ2KO1Q3PO8Q2]Q2`pB2125pB2126pB2127pB0128Q1:Q1cQ1pf0O2S3QQ1cQ1pf1O2pB1000pB1128f0Q2cf9O2pB2129pB012:pB012;f1f0O2n2001000000121000000pB212<pB212=pB212>pB212?Q1}Q21Q25Q26Q27Q28Q29Q2:Q18Q2<Q2=Q1dQ2@Q20O2f7Q2AQ2BQ1:Q2CQ2DO1Q2EQ2DO1Q2FQ2GQ1:O1Q2HQ2IQ1:O1Q2JQ2KQ2KQ2LQ2MQ2IQ1:O1Q2JQ2KQ2KQ2LQ2NQ1:Q2OQ2PQ3FO4Q2UO7S3RQ2WQ2KO1Q3RO8Q2]Q2`pB2125pB2126pB2127pB0128Q1:Q1df0Q20O2S3SQ1df1Q20O2pB1000pB1128f0Q2cf1O2pB2129pB012:pB012;f1f0O2n2001000000121000000pB212<pB212=pB212>pB212?O5O6Q2dQ3GQ1BQ1tQ19Q17Q1BQ3HO3S3TQ3JQ17Q1BQ3LQ3MQ3Hf0O6Q3KQ3NpB212:pB012;Q3OQ3TO1eQ2eQ2hQ2iQ2jQ1}Q21Q25Q26Q2mQ2oQ2pQ2qQ27Q28Q29Q2:Q18Q2sQ2tQ1cQ2nQ2vO2f;Q2wQ2xQ1:Q2yQ2DQ33Q2CQ2DO1O3Q2EQ2DO1Q2FQ2GQ1:O1Q2HQ2IQ1:O1Q2JQ2KQ2KQ2LQ3PQ2WQ2KO1Q2MQ2IQ1:O1Q2JQ2KQ2KQ2LQ2NQ1:Q36Q2YQ39O4Q2UO7O8Q2]Q2`pB2125pB2126pB2127pB0128Q1:Q3QQ1cQ2nQ1gf1Q1mO2S3UO2pB1000pB1128f0Q3;f=O2pB2129pB012:pB012;f1f0O2n2001000000121000000pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CQ2eQ2hQ2iQ2jQ3?Q3AQ3BQ3CQ1}Q21Q25Q26Q27Q28Q29Q2:Q18Q2sQ2tQ1dQ2vQ3@O2f;Q2wQ2xQ1:Q2yQ2DQ2}Q2~Q1:Q34Q1:Q35Q2zQ1:Q30Q2{O1O2O3Q2|O3Q32O2Q2CQ2DO1O3Q2EQ2DO1Q2FQ2GQ1:O1Q2HQ2IQ1:O1Q2JQ2KQ2KQ2LQ3RQ2WQ2KO1Q2MQ2IQ1:O1Q2JQ2KQ2KQ2LQ2NQ1:Q39Q2PQ3EO4Q2UO7O8Q2]Q2`pB2125pB2126pB2127pB0128Q1:Q3SQ1dQ3UQ3@O2pB1000pB1128f0Q3;f1O2pB2129pB012:pB012;f1f0O2n2001000000121000000pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CO5O6i2F3HgepB012Ff0O1n200100001021100011000i2G1opB212GQ1KQ1lQ1NO2g00aWS3VQ1lQ1NQ1}Q21Q25Q26Q18Q1cQ1GQ1rO2Q1dQ1rQ20O2Q2ff2Q1cQ1GQ1uO2Q1dQ1;Q16f7O2Q20O2Q2CQ2DO1Q2EQ2DO1g00b@S3WQ1:O1Q2GQ1:O1Q2MQ2IQ1:O1Q2JQ2KQ2KQ2LQ2NQ1:Q2XQ2YQ2RQ1:Q1NO2O4Q2UO7Q2]Q2`pB2125pB2126pB2127Q2ff0pB2129pB012:pB012;f1f0O2n2001000000121000000pB212<pB212=S3XO3O6Q1bQ3VQ1aQ1\g00b^Q1cQ1GQ1\O2Q2fg00cIQ1:Q1:Q1cQ1:f0i2H1xpB012HQ1cQ1:Q1:g00cnQ1cf1f0O2O1i2I1ypB012IpB012HQ1GQ1GQ1XQ1:Q1GO2Q1\Q1Ng00dLQ17Q1:Q1:Q1:Q1[Q1[Q1:f0pB012HQ1:f0pB012HQ17Q1XQ1:Q1[f0O1O2pB012HQ1EQ1NQ1XQ1:Q1NO2O<O<Q3XO4O3O6i2J2HrpB212JQ19Q1:Q1SQ1BQ1]O2Q1OO3eQ1YQ1]Q1GO2g00e1Q1]O1O6Q1^g00eRQ1EQ1GQ2eQ2hQ2iQ2jQ2CQ2DO1Q2EQ2DO1Q3WQ1:O1Q2GQ1:O1Q2[Q2IQ1:O1Q2JQ2KQ2KQ2LQ2MQ2IQ1:O1Q2JQ2KQ2KQ2LQ2NQ1:Q2XQ2YQ2XO4Q2UO7Q2MQ2IQ1:O1Q2JQ2KQ2KQ2LQ2NQ1:Q2XQ2PQ38O4Q2UO7O7Q2]Q2`pB2125pB2126pB2127Q18Q1cQ1GQ1GO2Q2gO2f0pB2129pB212<pB212=O3O6Q1Tg00f>Q16Q1BQ1Ef1Q1HQ1XQ17g00foQ16Q1EO2O2O6O6O8Q1;Q1AQ1FQ1AQ1OO2O2g00gLQ1AQ1OO2O6Q1;Q1AQ1JO2S3Yg00h;Q1IO1O6Q19Q1:Q3YQ1;Q1AQ1PO2O3eO4pB212;i2K3immpB012Ko").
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
  intros segs regs pc mem rom w op rd rs1 rs2 Hfetch Hecall Hdecode.
  step_pipeline Hfetch Hecall Hdecode.
  unfold getr; rewrite ?bv_eqb0_is_x0.
  destruct (is_x0 rs1); cbv beta iota;
    destruct (is_x0 rs2); cbv beta iota;
    destruct (is_x0 rd); cbv beta iota;
    rewrite ?b_npc4; reflexivity.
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
  intros segs regs pc mem rom w op rd rs1 rs2 Hfetch Hecall Hdecode.
  step_pipeline Hfetch Hecall Hdecode.
  unfold getr; rewrite ?bv_eqb0_is_x0.
  destruct (is_x0 rs1); cbv beta iota;
    destruct (is_x0 rs2); cbv beta iota;
    destruct (is_x0 rd); cbv beta iota;
    rewrite ?b_npc4; reflexivity.
Qed.

Lemma step_mul_gen : forall segs regs pc mem rom w op rd rs1 rs2,
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Mul op rd rs1 rs2, 4%Z) ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (if bv_eqb rd 0 then regs
                   else regupd regs rd (mul_div op (getr regs rs1) (getr regs rs2)))
                  (v_addi pc 4) mem rom).
Proof.
  intros segs regs pc mem rom w op rd rs1 rs2 Hfetch Hecall Hdecode.
  step_pipeline Hfetch Hecall Hdecode.
  unfold getr; rewrite ?bv_eqb0_is_x0.
  destruct (is_x0 rs1); cbv beta iota;
    destruct (is_x0 rs2); cbv beta iota;
    destruct (is_x0 rd); cbv beta iota;
    rewrite ?b_npc4; reflexivity.
Qed.

Lemma step_mul32_gen : forall segs regs pc mem rom w op rd rs1 rs2,
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Mul32 op rd rs1 rs2, 4%Z) ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (if bv_eqb rd 0 then regs
                   else regupd regs rd (sext 64 (mul_div op (low32 (getr regs rs1)) (low32 (getr regs rs2)))))
                  (v_addi pc 4) mem rom).
Proof.
  intros segs regs pc mem rom w op rd rs1 rs2 Hfetch Hecall Hdecode.
  step_pipeline Hfetch Hecall Hdecode.
  unfold getr; rewrite ?bv_eqb0_is_x0.
  destruct (is_x0 rs1); cbv beta iota;
    destruct (is_x0 rs2); cbv beta iota;
    destruct (is_x0 rd); cbv beta iota;
    rewrite ?b_npc4; reflexivity.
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
  ltac2:(KReplay.run1 (kr_t_PropExec ()) [] "p%1p%2p'2g00G1S10g00j2O1g0000S11g000SS12g0011S13Q13Q13Q13Q13Q13g002;S14O1O1O1S15O1O1O1S16O1S17O1Q10Q11Q12Q15O1S18O1S19O1S1:Q1:Q1:Q1:g00k1S1;g003YS1<Q1:f4g00kPS1=Q19f3Q1=Q19f2f1O3O3O3g00kmS1>f1g00lES1?Q19f3O2O2g00@5S1@g00leS1Ag004QS1BQ17f7O2g00mBS1CQ1?Q19f6O2O1O2g00AWg00:kS1DQ13Q14O1O1S1EQ1DQ16O1S1FO2S1GO2g00mbQ19f5f3f1O4g00o^S1HQ19Q19g003>S1IQ1<g0108S1JQ19O1S1Kg010ZS1LQ19f6f4O3g0118S1MQ19f0O2S1NO3Q1<Q1:g011ZS1OQ19f4f6O3g00TiS1PQ19f0Q1OQ19g00XRS1Qf4O1f6O3O3O3O2i201bpB0120O2Q1HQ19Q19Q1IQ1<Q1KQ1LQ19f7f5O3Q1NO3Q1<Q1:Q1OQ19f5f7O3Q1PQ19f0Q1OQ19Q1Qf5O1f7O3O3O3O2pB0120Q1<Q1JQ1:O1S1Rg0128S1Sf;g013[S1Tf:f9O2g014\S1UQ17f:g015AS1Vg016<S1WQ1?Q19f8O2f5O2O1O3Q1Qg00V^S1XO1O4Q1MQ1:Q1PQ19g016SS1YQ19f5f7g0072Q18g007XS1ZO2S1[O4g00EeS1\Q19O1S1]O3O2O3f0Q19Q1IQ1<Q1KQ1LQ19f9f7O3Q1NO3Q1<Q1:Q1OQ19f7f9O3Q1PQ19f0Q1OQ19Q1Qf7O1f9O3O3O3O2Q1IQ1<Q1KQ1LQ19f:f8O3Q1MQ19f1O2O3Q1<Q1:Q1OQ19f8f:O3Q1PQ19f1Q1OQ19Q1Qf8O1f:O3O3O3Q1<Q1RQ1Sf?Q1Tf>f=O2Q1UQ17f>Q1VQ1WQ1?Q19f<O2f9O2O1O3Q1QQ1XO1O4Q1MQ1:Q1PQ19Q1YQ19f9f;Q1[O4Q1]O3O2O3f0Q1<Q1KQ1LQ19f<f:O3Q1MQ19f3O2O3Q1<Q1:Q1OQ19f;f=O3Q1PQ19f4Q1OQ19Q1Qf;O1f=O3O3O3g00_JS1^Q1:Q1OQ19f<f>O3S1_Q1:Q1<Q1:f?Q1=Q19g016oS1`Q19f=f?O3S1af0O3O3i211lpB0121g017NS1bQ1:Q1=Q19Q1`Q19f<f>O3S1cQ1_O3f>g017jQ19f<f>O3O4Q1PQ19f5Q1OQ19Q1Qf<O1f>O3O3S1df0O6Q1<Q1:f>Q1=Q19Q1cQ1dO3O3g018KfCfBfAQ1=Q19f@Q1aO3S1eQ1PQ19f6Q1]O3S1fQ1=Q19Q1OQ19Q1Qf=O1f?O3f>O3S1gQ1QQ1XO1O7Q1<Q1:fAQ1=Q19Q1eQ1=Q19Q1fQ1gO3O3O3Q1<Q1;Q1?Q19Q1PQ19f7Q1]O3S1hO2Q1QQ1XO1O3Q1@Q1AQ1BQ17fDO2S1iQ1CQ1?Q19fCO2S1jO1S1kO2Q1GO2S1lQ1<Q1RQ1SfFQ1TfEfDO2S1mQ1UQ17fEQ1VQ1?Q19Q1=Q19fCQ1`Q19f@fBO3S1nO3S1oO2O1O3Q1QQ1XO1O4Q1MQ1:Q1PQ19f9Q1]O3S1pO2S1qO3pB1000pB1000pB1000Q1^Q1;Q1?Q19Q1=Q19fAQ1`Q19f>f@O3S1rO3S1sO2Q1;Q1<Q1:fCQ1=Q19Q1=Q19fBQ1`Q19f?fAO3S1tO3Q1=Q19Q1PQ19f8Q1]O3S1uQ1=Q19Q1OQ19Q1Qf?O1fAO3f@O3O3O3O3S1vQ1<Q1;Q1?Q19Q1pO2S1wQ1QQ1XO1O3S1xQ1@Q1AQ1BQ17fFO2Q1CQ1?Q19fEO2S1yO1S1zO2Q1GO2S1{Q1<Q1RQ1SfHQ1TfGfFO2S1|Q1UQ17fGQ1Vf3O1O3Q1QQ1XO1O4Q1MQ1:Q1PQ19f;Q1]O3S1}O2S1~O3pB1000pB1000pB1000i221npB0122f0Q1WQ1?Q19fAO2S20Q1?Q19Q1rO2O2g01:AQ19fAQ1rO3O6Q1<Q1:fBQ1=Q19Q1sQ1=Q19Q1hQ1=Q19Q1OQ19Q1Qf>O1f@O3f?O3O3O3O3Q1<Q1;Q1?Q19Q1uO2S21Q1QQ1XO1O3S22Q1@Q1AQ1BQ17fEO2Q1CQ1?Q19fDO2S23O1O2Q1GO2Q1<Q1RQ1SfGQ1TfFfEO2Q1UQ17fFQ1VQ1WQ23Q1?Q19Q1`Q19fAfCO3S24O2O2O1O3Q1QQ1XO1O4Q1MQ1:Q1PQ19f:Q1]O3S25O2O3pB1000pB1000S26pB1000Q1^Q1;Q1?Q19Q1tO2S27Q1;Q1<Q1:fDQ1=Q19Q1oQ1=Q19Q1pQ1=Q19Q1OQ19Q1Qf@O1fBO3fAO3O3O3O3Q1<Q1;Q1?Q19Q25O2Q1QQ1XO1O3Q1@Q1AQ1BQ17fGO2Q1CQ1?Q19fFO2S28O1S29O2Q1GO2Q1<Q1RQ1SfIQ1TfHfGO2Q1UQ17fHQ1VQ1WQ28f3O2O1O3Q1QQ1XO1O4Q1MQ1:Q1PQ19f<Q1]O3O2O3pB1000pB1000pB1000pB0122f0f?g01:`Q19fAf?g00b^g01;ES2:f?Q20O2g00?YS2;Q1Cf?O1Q1CQ20O1S2<O2g00cIS2=Q1;g0043S2>Q2:Q1CQ2;g01;_f?Q1Cf?O1g00=QS2?Q2>Q1Cf?O1O2Q20Q2<Q2?Q2>Q2<O2O<g01<AS2@Q1vQ1xQ1{Q1<Q1RQ1SfHQ1|Q1UQ17fGQ1VQ1WQ1yQ1?Q19Q1`Q19fBfDO3S2AO2O2O1O3Q1QQ1XO1O4Q1~O3pB1000S2BpB1000pB1000Q1vQ1<Q2>Q1CQ1wO1Q1DQ14O1O3Q2BpB1000pB1000S2Cg01<hS2DQ1vQ26Q1vp-0p-0f1f1pB1000i231ypB0123i241xpB0124S2EQ1<Q2>Q1CQ21O1S2FQ1DQ14O1O3S2GQ2EQ1@Q1AQ1iQ2>f0pB0124Q1kO1O2Q1GO2Q1<Q1RQ1SfEQ1TfDfCO2Q1UQ17fDQ1VQ1WQ1?Q19fBO2S2HQ27O2O1O3Q1QQ1XO1O4Q1MQ1:Q1uO2O3O2S2IO2g00cnQ1vO1Q2DQ22Q1lQ1<Q1RQ1SfFQ1mQ1UQ17fEQ1VQ1WQ1jQ1?Q19Q1nO2O2O1O3Q1QQ1XO1O4Q1qO3pB1000S2JQ2GQ2IQ2=Q1;Q2>Q1<Q1;O1Q1CQ1<Q2>O1Q1;Q1;g01=RQ1<Q2>Q1Cf1O1Q1Cf0O1O3Q1<Q1;f1f0O3g01=of1f0O2O3pB0123pB0124Q21Q2FQ2?Q2>Q2FO2Q1QQ1XO1Q1DQ14O1Q2?Q2>Q1DQ14O1O2O<g01>RQ2JQ2IQ2?p-0Q2IO2Q1<p-0Q2JQ2IO3eO3O6O6f0O4Q2CQ2@Q1>f@Q2HO2Q1@Q1Cf@O1Q1CQ2HO1S2KO2S2LQ2=Q1;Q2>Q1>Q1CQ1@g01?8f@Q1Cf@O1Q2?Q2>Q1Cf@O1O2Q2HQ2KQ2?Q2>Q2KO2O<f>O4Q2Lg01?ZS2MfAO1Q2;Q1ZQ1CfAO1O2Q2MQ28O1Q2;Q1ZQ29O2Q2MQ1yO1Q2;Q1ZQ1zO2Q2MQ1?Q19Q1PQ19f=Q1]O3O2S2NO1Q2;Q1ZQ1CQ2NO1O2g00C`Q1EQ1FO2Q1@Q1ZQ1EO2S2OQ2;Q1ZQ1FO2Q1@Q1ZQ1GO2S2PpB1000pB1000Q2;Q1ZQ1EO2S2Qg00DHS2Rg00DdQ1EQ1Ff1O3pB0000i252HapB0125Q2QQ2RQ2;Q1ZQ1GO2pB1000S2SpB1125f0f2O1Q2SQ2Of3f0f4O2i261apB0126Q2OQ2PpB1126Q2>Q2>Q1\g00FES2TO1Q10Q2TO1g01@?Q2>g00GQQ2>f2O2f1g00b@Q2>O1O4g00GoQ2>O1g00HMg00I1S2UQ2>O1g00I\S2Vg00J;S2WQ2Wg00J[S2Xg00K;S2YQ2UQ2>O1Q2VQ2WQ2WQ2Xg00K_S2ZQ2>g00LJS2[Q2>Q14O2S2\g00LmQ2[Q2>Q13Q14O1O2S2]O4g00NZS2^O7g00O:Q2WO1Q2YQ2UQ2>O1Q2VQ2WQ2WQ2XQ2ZQ2>Q2\g00O\Q2]O4Q2^O7O8g00QJQ2UQ2>O1Q2XO2g00Qlf0f2Q2?g00R^S2_g00S>S2`O2Q1<Q2_g00S^f0f2O2Q2`O3dg00TJQ2>Q1Zf1O3O4i274__ffpB2127i288__varmappB2128i295__witpB2129i2:4__x1pB012:i2;4__x2pB012;Q2>Q2>Q1@f0f1O2Q2;f1f2O2pB1000pB112:pB112;f0Q1CQ1?Q19fLO2O1Q1CfJO1f9O3i2<7__arithpB212<i2=6__sat4pB212=i2>6__sat3pB212>pB212>pB212=i2?5cstr2pB212?i2@5cstr1pB212@i2A5cstr0pB212Ai2B4cstrpB212Bi2C3Hj0pB212Ci2D2H0pB212DO4O4O6Q1vQ1xQ1{Q1<Q1RQ1SfHQ1|Q1UQ17fGQ1VQ1WQ1yfBO2O1O3Q1QQ1XO1O4S2aQ1~O3pB1000pB1000pB1000Q1bQ19Q1YQ19f@fBQ1[O4S2bf9g01@]Q19fBf@f9Q1[f5O6O4Q1<Q19f9Q2bO3Q1^Q19f:Q19Q1<Q1RQ2aQ1MQ1:Q1PQ19f0Q1]O3O2O3pB0120f1g00;IQ1:Q1=Q19fDQ1=Q19fCfBO3O3Q1:Q1<Q1:f0Q1=Q19Q1=Q19fEQ2AO3Q1=Q19Q1}Q1=Q19Q1OQ19Q1QfBO1fDO3S2cfCO3O3O3S2dO3i2E5bytespB012EQ1<Q1:fCQ1=Q19Q24Q1PQ19f:Q1OQ19Q1QfAO1fCO3S2eO3S2fO3S2gO3g01A?Q1:Q1<Q1:O1S2hg01B9Q1:O1Q1=Q19fEQ1=Q19fDfCO3S2iO3Q1=Q19fEQ1=Q19Q1=Q19Q2AQ1PQ19f;Q2cO3S2jO3S2kfCO3S2lO3g01BiQ1:Q1:Q1:pB1000S2mQ2hg01CdS2nQ1:Q1:Q2hQ2hO4S2oQ1=Q19O1S2pg01DKS2qQ1:Q2mpB1000S2rQ2nQ1:Q2mQ2hQ2oO4S2sg01E8Q2rQ2sg01EnS2tQ1:Q2mQ2oQ2tQ1:Q1:Q2hg01FeQ1:O1O4O4O3S2uQ2pO4fEg01GTS2vQ1:fEO2Q2iQ2lQ2qQ2rQ2sQ2uQ2pfDQ2kf0fCfCQ2vQ1:fCO2O:O;Q2dQ2dQ2vQ1:Q2dO2O9i2F5lemmapB012Ff4Q1^Q1:Q1=Q19Q24Q1=Q19Q2ffBO3O3Q1:Q1<Q1:Q1=Q19fEf0O3Q2dO3pB0121Q1^Q1:Q1=Q19fDQ1=Q19Q24Q1=Q19Q25Q1=Q19Q2efBO3O3S2wO3O3S2xQ1:Q1<Q1:Q1=Q19fEQ1=Q19Q2AQ1=Q19Q2jfCO3O3O3f0O3pB0121Q2?Q1:Q2xO2Q1=Q19Q1=Q19fDQ24O3Q2wO3g01H@S2yQ19fDQ24Q2wO4O6Q1=Q19Q2gfBO3Q2yQ19Q24Q2ffBO4O6O2fEf@O6Q2?Q1;Q1QQ1XO1O2f>O3Q1YQ19fAfCQ1[O4f0O6pB212Di2G1HpB212GpB212GpB212Gi2H3HsjpB212Hi2I5HskippB012Ii2J4HnthpB012Jf1f0O2n2001000010121000000pB012GpB0120f1f0O2n2011000010121124000i2K1epB212Ki2L3HnwpB012Li2M2HjpB012Mi2N2HbpB012Ni2O1jpB012Oi2P4postpB012Pi2Q1spB012Qi2R3prepB012RpB012Ei2S2sppB012Si2T4segspB012To").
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
