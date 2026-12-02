(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
                                                  

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Frame Cells Step Arr Exec ImageA RzCPS.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Canon Stdio.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_iface D_defs D_kit D_libiface D_clx D_rlkit D_cost.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_D_loopdefs () := "c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A:D_loopdefs6cap_okK47Corelib4Init9Datatypes3nat02I47Corelib4Init5Peano2le00K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z6of_natC56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z3mulI47Corelib4Init5Logic2eq00I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums8positive01K47Corelib4Init5Logic2eq01C46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegK47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega7Formula01C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC56Stdlib6ZArith6BinInt1Z2ltK46Stdlib9micromega6VarMap1t02K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes6option02C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7compareK46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega:ZMicromega;ZArithProof03K47Corelib4Init9Datatypes4list02K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega7EnvRing5PExpr05C56Stdlib6ZArith6BinInt1Z=pow_le_mono_rK47Corelib4Init5Logic3and01C47Corelib4Init5Logic8eq_ind_rC46Stdlib9micromega;ZifyClasses5mkrelK46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula08I47Corelib4Init9Datatypes3nat00I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith4Znat5Nat2Z6inj_leK47Corelib7Numbers7BinNums1Z01C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega=RingMicromega3Op203I47Corelib4Init5Logic2ex00K47Corelib4Init9Datatypes3nat01K47Corelib7Numbers7BinNums8positive03I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op205I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01I47Corelib4Init5Logic4True00I47Corelib4Init9Datatypes:comparison00K46Stdlib9micromega:ZMicromega;ZArithProof01C56Stdlib5Arith8PeanoNat3Nat6eq_decC47Corelib4Init5Logic3notI47Corelib4Init6Specif7sumbool00K46Stdlib9micromega5Tauto8GFormula03C46Stdlib9micromega;ZifyClasses;rew_iff_revC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC47Corelib4Init5Logic7iff_symC46Stdlib9micromega;ZifyClasses9not_morphK46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega7EnvRing5PExpr03C56Stdlib6ZArith6BinInt1Z4succC56Stdlib6ZArith6BinInt1Z:pow_succ_rC56Stdlib6ZArith4Znat5Nat2Z8inj_succK47Corelib4Init5Logic2ex01C46Stdlib9micromega;ZifyClasses5mkappK46Stdlib9micromega=RingMicromega3Op201I47Corelib4Init5Logic5False00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface3rtsK47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A:D_loopdefs4DCTXC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6D_defs7MAINCTXC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6D_defs6path_bC45stdpp9bitvector;definitions7Z_to_bvC47Corelib4Init9Datatypes3appC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem8bytes_atC47Corelib4Init9Datatypes6lengthC56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface6rt_sp0C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface3ARTC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame5wmonoC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5D_kit8agree_onC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6D_defs8argv_repC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6D_defs:main_frameC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7D_rlkit=MAINCTX_agreeK46Stdlib9micromega7EnvRing5PExpr04C47Corelib4Init3Nat3addC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses3injC46Stdlib5Lists4List:length_appC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7D_rlkit:path_agreeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem7mem_invC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame3stkC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6D_defs3CLXC56Stdlib6ZArith6BinInt1Z6moduloC46Stdlib9micromega;ZifyClasses6mkapp2C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib6ImageA5asegsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface9STACK_WINC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Stdio;stdout_initC56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface:USTACK_TOPC46Stdlib9micromega8ZifyInst7Inj_Z_ZC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7D_rlkit@MAINCTX_agree_nw".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition cap_ok (cap : Z) : Prop := exists k : nat, (k <= 10)%nat /\ cap = 65536 * 2 ^ Z.of_nat k.

Lemma cap_ok_range : forall cap, cap_ok cap -> 65536 <= cap <= 67108864.
Proof.
  intros cap [k [Hk ->]].
  assert (E : (k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7 \/ k = 8 \/ k = 9 \/ k = 10)%nat) by lia.
  destruct E as [E|[E|[E|[E|[E|[E|[E|[E|[E|[E|E]]]]]]]]]]; subst; simpl; lia.
Qed.

Lemma cap_ok_double : forall cap, cap_ok cap -> cap < 67108864 -> cap_ok (2 * cap).
Proof.
  intros cap [k [Hk ->]] Hlt.
  assert (Hk9 : k <> 10%nat) by (intro E; rewrite E in Hlt; simpl in Hlt; lia).
  exists (S k). split; [lia|].
  replace (Z.of_nat (S k)) with (Z.succ (Z.of_nat k)) by lia.
  rewrite Z.pow_succ_r by lia. lia.
Qed.

Section LoopDefs.
Variable RT : rt_sig.
Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.
Variable XENV : mem -> Prop.
Variable LIB : mem -> Prop.
Variable argvb : list (list byte).
Variable fs : Fs.
Variable data : list byte.

Definition FD (len : Z) : list (word * FdEntry) := fd_insert fds0 (Z_to_bv 64 3) (FdFile (path_b argvb) (Z_to_bv 64 len)).

Definition LOOPS (Σ : rts RT) (usp buf cap : Z) : Prop :=
  rt_live RT Σ = [(buf, cap)] /\ rt_frames RT Σ = [] /\ CREDIT_DRV - loop_cost cap <= rt_credit RT Σ /\ usp <= rt_sp0 RT Σ.

Definition DCTX (Σ : rts RT) (usp ap path : Z) (c0 c1 c2 c3 c4 c5 c6 c7 : word) (m : mem) : Prop :=
  MAINCTX RT OUT_rep ERR_rep XENV LIB argvb Σ stdout_init usp ap c0 c1 c2 c3 c4 c5 c6 c7 m
  /\ bytes_at asegs m path (path_b argvb ++ [Z_to_bv 8 0]) /\ ap < path
  /\ path + Z.of_nat (length (path_b argvb)) + 1 <= USTACK_TOP - 10 /\ 0x7fff80000000 <= rt_sp0 RT Σ.

Definition RL (len cap : Z) (c : config) : Prop :=
  exists (Σ : rts RT) (usp ap path buf : Z) (gp t0 t1 t2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (c0 c1 c2 c3 c4 c5 c6 c7 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
    ASTA RT Σ (PMfd (FD len) fs)
      (eq (entry_st (Z_to_bv 64 0x84948) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2) (Z_to_bv 64 buf)
             (Z_to_bv 64 3) (Z_to_bv 64 g_read_stage) (Z_to_bv 64 (Z.min (cap - len) 65536)) a3 a4 a5 a6 a7
             (Z_to_bv 64 path) (Z_to_bv 64 len) (Z_to_bv 64 3) (Z_to_bv 64 cap) (Z_to_bv 64 g_read_stage) s7 s8 s9 s10 s11
             t3 t4 t5 t6 F fc e_read m)) c
    /\ DCTX Σ usp ap path c0 c1 c2 c3 c4 c5 c6 c7 m /\ LOOPS Σ usp buf cap
    /\ bytes_at asegs m buf (firstn (Z.to_nat len) data)
    /\ 0 <= len < cap /\ len <= Z.of_nat (length data) /\ cap_ok cap.

Definition RMEM (len cap : Z) (c : config) : Prop :=
  exists (Σ : rts RT) (usp ap path buf n : Z) (gp t0 t1 t2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (c0 c1 c2 c3 c4 c5 c6 c7 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
    ASTA RT Σ (PMfd (FD (len + n)) fs)
      (eq (entry_st (Z_to_bv 64 0x848e0) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2) (Z_to_bv 64 buf)
             (Z_to_bv 64 (buf + len)) (Z_to_bv 64 g_read_stage) (Z_to_bv 64 n) a3 a4 a5 a6 a7
             (Z_to_bv 64 path) (Z_to_bv 64 len) (Z_to_bv 64 3) (Z_to_bv 64 cap) (Z_to_bv 64 g_read_stage) (Z_to_bv 64 n)
             s8 s9 s10 s11 t3 t4 t5 t6 F fc e_memcpy m)) c
    /\ DCTX Σ usp ap path c0 c1 c2 c3 c4 c5 c6 c7 m /\ LOOPS Σ usp buf cap
    /\ bytes_at asegs m buf (firstn (Z.to_nat len) data)
    /\ bytes_at asegs m g_read_stage (firstn (Z.to_nat n) (skipn (Z.to_nat len) data))
    /\ 0 < n <= 65536 /\ 0 <= len /\ len + n <= cap /\ len + n <= Z.of_nat (length data) /\ cap_ok cap.

Definition RGROW (len cap : Z) (c : config) : Prop :=
  exists (Σ : rts RT) (usp ap path buf : Z) (gp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (c0 c1 c2 c3 c4 c5 c6 c7 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
    ASTA RT Σ (PMfd (FD cap) fs)
      (eq (entry_st (Z_to_bv 64 0x84908) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2) (Z_to_bv 64 buf)
             (Z_to_bv 64 (2 * cap)) a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 path) (Z_to_bv 64 cap) (Z_to_bv 64 3) (Z_to_bv 64 (2 * cap)) (Z_to_bv 64 g_read_stage) (Z_to_bv 64 buf)
             s8 s9 s10 s11 t3 t4 t5 t6 F fc e_malloc m)) c
    /\ DCTX Σ usp ap path c0 c1 c2 c3 c4 c5 c6 c7 m /\ LOOPS Σ usp buf cap
    /\ bytes_at asegs m buf (firstn (Z.to_nat cap) data)
    /\ 0 <= len < cap /\ cap <= Z.of_nat (length data) /\ cap < 67108864 /\ cap_ok cap.

Definition RDONE (c : config) : Prop :=
  exists (Σ : rts RT) (usp ap path buf cap : Z) (gp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (c0 c1 c2 c3 c4 c5 c6 c7 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
    ASTA RT Σ (PMfd (FD (Z.of_nat (length data))) fs)
      (eq (entry_st (Z_to_bv 64 0x8495c) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2) (Z_to_bv 64 buf)
             (Z_to_bv 64 3) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 path) (Z_to_bv 64 (Z.of_nat (length data))) (Z_to_bv 64 3)
             (Z_to_bv 64 cap) (Z_to_bv 64 g_read_stage) (Z_to_bv 64 0) s8 s9 s10 s11 t3 t4 t5 t6 F fc e_close m)) c
    /\ DCTX Σ usp ap path c0 c1 c2 c3 c4 c5 c6 c7 m /\ LOOPS Σ usp buf cap
    /\ bytes_at asegs m buf data /\ Z.of_nat (length data) < cap /\ cap_ok cap.

Definition RTOOBIG (c : config) : Prop :=
  exists (Σ : rts RT) (usp ap path buf : Z) (gp t0 t1 t2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (c0 c1 c2 c3 c4 c5 c6 c7 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
    ASTA RT Σ (PMfd (FD 67108864) fs)
      (eq (entry_st (Z_to_bv 64 0x84ac4) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2) (Z_to_bv 64 buf)
             (Z_to_bv 64 STDERR_FILE) (Z_to_bv 64 FMT_too_big) (Z_to_bv 64 67108864) a3 a4 a5 a6 a7 (Z_to_bv 64 path)
             (Z_to_bv 64 67108864) (Z_to_bv 64 3) (Z_to_bv 64 67108864) (Z_to_bv 64 g_read_stage) (Z_to_bv 64 buf)
             s8 s9 s10 s11 t3 t4 t5 t6 F fc e_fprintf m)) c
    /\ DCTX Σ usp ap path c0 c1 c2 c3 c4 c5 c6 c7 m /\ LOOPS Σ usp buf 67108864 /\ 67108864 <= Z.of_nat (length data).

End LoopDefs.

Section DTransport.
Variable RT : rt_sig.
Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.
Variable XENV : mem -> Prop.
Variable LIB : mem -> Prop.
Variable argvb : list (list byte).
Hypothesis AF : art_facts RT.

Lemma DCTX_agree : forall Σ Σ' usp ap path c0 c1 c2 c3 c4 c5 c6 c7 m m',
  DCTX RT OUT_rep ERR_rep XENV LIB argvb Σ usp ap path c0 c1 c2 c3 c4 c5 c6 c7 m ->
  ART RT Σ' m' -> mem_inv asegs m' -> wmono asegs m m' -> stk asegs m' (rt_sp0 RT Σ - ASTK) (usp - 80) ->
  rt_sp0 RT Σ' = rt_sp0 RT Σ -> CLX OUT_rep ERR_rep XENV LIB stdout_init m' ->
  agree_on (fun x => usp - 80 <= x < USTACK_TOP) m m' ->
  DCTX RT OUT_rep ERR_rep XENV LIB argvb Σ' usp ap path c0 c1 c2 c3 c4 c5 c6 c7 m'.
Proof using AF.
  intros Σ Σ' usp ap path c0 c1 c2 c3 c4 c5 c6 c7 m m' H ART1 MI1 WM ST1 ESP CLX1 AG.
  unfold DCTX in *.
  destruct H as (MC & BP & APP & PL & SP).
  assert (UA : usp < ap) by (destruct MC as (_ & _ & _ & _ & _ & _ & _ & U & _ & _); exact U).
  assert (HL : Z.of_nat (length (path_b argvb ++ [Z_to_bv 8 0])) = Z.of_nat (length (path_b argvb)) + 1).
  { rewrite length_app, Nat2Z.inj_add. simpl. lia. }
  refine (conj _ (conj _ (conj APP (conj PL _)))).
  - eapply MAINCTX_agree; first [eassumption | lia].
  - apply (path_agree m m' usp path (path_b argvb ++ [Z_to_bv 8 0]) BP); [lia | lia | exact AG].
  - rewrite ESP. exact SP.
Qed.

Lemma DCTX_agree_nw : forall Σ Σ' usp ap path c0 c1 c2 c3 c4 c5 c6 c7 m m',
  DCTX RT OUT_rep ERR_rep XENV LIB argvb Σ usp ap path c0 c1 c2 c3 c4 c5 c6 c7 m ->
  ART RT Σ' m' -> mem_inv asegs m' -> stk asegs m' (rt_sp0 RT Σ - ASTK) (usp - 80) ->
  rt_sp0 RT Σ' = rt_sp0 RT Σ -> CLX OUT_rep ERR_rep XENV LIB stdout_init m' ->
  agree_on (fun x => usp - 80 <= x < USTACK_TOP) m m' ->
  DCTX RT OUT_rep ERR_rep XENV LIB argvb Σ' usp ap path c0 c1 c2 c3 c4 c5 c6 c7 m'.
Proof using AF.
  intros Σ Σ' usp ap path c0 c1 c2 c3 c4 c5 c6 c7 m m' H ART1 MI1 ST1 ESP CLX1 AG.
  unfold DCTX in *.
  destruct H as (MC & BP & APP & PL & SP).
  assert (UA : usp < ap) by (destruct MC as (_ & _ & _ & _ & _ & _ & _ & U & _ & _); exact U).
  assert (HL : Z.of_nat (length (path_b argvb ++ [Z_to_bv 8 0])) = Z.of_nat (length (path_b argvb)) + 1).
  { rewrite length_app, Nat2Z.inj_add. simpl. lia. }
  refine (conj _ (conj _ (conj APP (conj PL _)))).
  - eapply MAINCTX_agree_nw; first [eassumption | lia].
  - apply (path_agree m m' usp path (path_b argvb ++ [Z_to_bv 8 0]) BP); [lia | lia | exact AG].
  - rewrite ESP. exact SP.
Qed.

End DTransport.
