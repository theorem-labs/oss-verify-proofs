(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* p2u-reloc (       ): W5P/P/Target_rt.v                                  -> W5U/UR/Target_rt.v; code numerals relocated to RtImageU (comments keep the plain values) *)
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)
(* cli cap part 3 (unit-d           ,           s3): the round trip's target_run (       , compress's code moved) over any fuzz model (                  ). *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.SysStep ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes ubsan_halts.Lib.Decode
  ubsan_halts.Lib.Arr ubsan_halts.Lib.FP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Malloc.MallocBlocks
  ubsan_halts.Malloc.Malloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMallocRep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMallocTree.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMalloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.STree ubsan_halts.Spec.Malloc ubsan_halts.Spec.Monad ubsan_halts.Spec.Stdio ubsan_halts.Spec.ZApi
  ubsan_halts.Spec.ZHarness ubsan_halts.Spec.ZInst ubsan_halts.Spec.ZTarget ubsan_halts.Spec.ZApiL
  ubsan_halts.Spec.ZHarnessL ubsan_halts.Spec.ZApiC ubsan_halts.Spec.ZHarnessC ubsan_halts.Spec.ZInstC
  ubsan_halts.Spec.ZTargetC ubsan_halts.Spec.Target ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.ZIface ubsan_halts.Z.ZApiInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.F_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Exit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Exit_cb.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Printf_wfile.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5U.UR.Driver_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5U.UR.Drv_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Export Ubsan.W5U.UR.Zlib_iface.
From Stdlib Require FunctionalExtensionality.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
Local Notation psegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ubsan_halts.Lib.ITree.Exc.
Open Scope Z_scope.

(* w5-carry: psegs is the header's Local Notation (the round-trip image) *)
Notation mem := (word -> option byte).
Notation wz := MallocRep.wz.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof alloc_ceiling_range as CEIL_RANGE__); std_lia__].

(** ** 1. The harness's target_run over any fuzz model: Spec/ZTargetC's run_callsC / target_runC, word for word,
    with the call [fuzz_oneC .. d] replaced by [fz d]. *)
Section TargetG.
Context {Mo : Type -> Type} {ptr : Type}.
Variable ops : target_ops Mo ptr.
Variable fz : list Z -> Mo Z.

(* ZTargetC's local `x <- m ;; k` / `m ;;; k` notations (level 61) clash with Spec/Monad's (level 100) in scope
   here, so the binds are written out; the terms are ZTargetC's *)
Fixpoint run_calls_g (d : list Z) (n : nat) (rc : Z) : Mo Z :=
  match n with
  | O => ret ops rc
  | S n' =>
      bind ops (fz d) (fun rc' =>
      bind ops (out_stdout ops (Zdecimal rc' ++ [10])) (fun _ =>
      run_calls_g d n' rc'))
  end.

Definition target_run_g (d : list Z) (cfg : list Z) : Mo Z :=
  let c := match cfg with [] => 0 | b :: _ => b end in
  let calls := Z.to_nat (Z.land c 3 + 1) in
  let plen := zlength d in
  bind ops (if plen =? 0 then ret ops (Some None)
            else bind ops (lib_malloc ops plen) (fun r =>
                 ret ops (match r with None => None | Some p => Some (Some p) end))) (fun a =>
  match a with
  | None => ret ops 2
  | Some owned =>
      bind ops (run_calls_g d calls 0) (fun rc =>
      bind ops (lib_free ops owned) (fun _ =>
      ret ops (if rc =? 0 then 0 else 1)))
  end).
End TargetG.

(** the compress harness is the instance at its fuzz_oneC (a check of the copy) *)
Lemma run_calls_g_C : forall {Mo ptr} (ops : target_ops Mo ptr) err cb za d n rc,
  run_calls_g ops (ZTargetC.fuzz_oneC ops err cb za) d n rc = ZTargetC.run_callsC ops err cb za d n rc.
Proof.
  intros Mo ptr ops err cb za d n. induction n as [|n IH]; intros rc; [reflexivity|]. cbn.
  repeat first [ apply IH | reflexivity | f_equal | apply FunctionalExtensionality.functional_extensionality; intro ].
Qed.

Lemma target_run_g_C : forall {Mo ptr} (ops : target_ops Mo ptr) err cb za d cfg,
  target_run_g ops (ZTargetC.fuzz_oneC ops err cb za) d cfg = ZTargetC.target_runC ops err cb za d cfg.
Proof.
  intros. unfold target_run_g, ZTargetC.target_runC.
  repeat first [ reflexivity | rewrite run_calls_g_C | f_equal
               | apply FunctionalExtensionality.functional_extensionality; intros [?|] ].
Qed.

(** the round trip's LLVMFuzzerTestOneInput (target_run's jal at        ); Zlib_iface's LX_FUZZ (       ) is
    compress's, held by the mover (the symbol is GONE in the round-trip image) *)
Definition LX_FUZZ_RT : Z := (symaddr Symbols.Ubsan.s_LLVMFuzzerTestOneInput).

Lemma xcb_cells_agree : forall (P : Z -> Prop) m m', agree_on P m m' -> (forall a, xcb_addr a -> P a) -> xcb_cells m -> xcb_cells m'.
Proof.
  intros P m m' AG HP (td0 & td1 & td2 & td3 & t & X1 & Ht & X2). exists td0, td1, td2, td3, t.
  split; [eapply rw_cells_agree; [exact AG| exact X1| intros a Ha; cbn in Ha; apply HP; unfold xcb_addr; lia]|]. split; [exact Ht|].
  eapply rw_cells_agree; [exact AG| exact X2| intros a Ha; cbn in Ha; apply HP; unfold xcb_addr; lia].
Qed.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
(** the round trip's [run] (Prog's [run] arguments) over a fuzz model *)
Definition run_g (fz : list Z -> M PState Z) (cfg : Z) (payload : list Z) : M PState Z :=
  target_run_g lops fz payload [cfg].

Definition rfuzz_one_g_stmt (fz : list Z -> M PState Z) : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (D : Z) (d : list Z) (lo B : Z) (errv canary : word),
  RHEAP s LB m -> lx_statics m -> zl_statics m -> stderr_wfile0 m -> ssp_cells m canary ->
  rauxv_ok m B -> bv_unsigned sp <= B -> B < 2^63 -> bv_unsigned sp < 2^62 ->
  stk psegs m lo (bv_unsigned sp) -> alloc_ceiling <= lo -> GLOBALS_TOP <= lo -> lo <= bv_unsigned sp - RT_FUZZ_STACK ->
  rw_cells psegs m (errno_addr tp) [C4 errv] -> tp = wz RATP ->
  mem_inv psegs m ->
  bv_unsigned sp mod 16 = 0 ->
  payload_ok m LB D d -> D + zlength d + 8 <= lo ->
  (zlength d = 0 -> (symaddr (Symbols.Ubsan.Sec.s_init_array / 4096 * 4096)%Z) <= D < 0x40000) ->
  stdout_file m (ps_so s) -> adp_cells_cb m -> xcb_cells m ->
  frm0 fc ->
  a0 = wz D -> a1 = wz (zlength d) ->
  implM psegs (fz d) s
        (rfuzz_one_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB D d lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz LX_FUZZ_RT) fc None m (seg_rom psegs)).
End WithCeiling0.
