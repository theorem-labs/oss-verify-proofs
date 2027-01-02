(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): ZL2W/RtM2DefsJB.v from ZL2W/RtM2DefsJ.v, stage md5                                  *)
(** * ZL2W.RtM2DefsJB — RtM2DefsB's six callee contracts at J (g-residue,           ; R1 option 2,             ; my
      statement layer).  NEW.  STATEMENTS ONLY.
    malloc / free / compressBound / compress2 / uncompress2 / memcmp, word for word, with       's
    GzCallJB.call_contractJ in place of call_contract.  The runtime twins prove them (             /             , by
    J_path from the RT cps contracts); the M2 walks call them. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr
  ubsan_halts.Lib.FP ubsan_halts.Lib.Frame ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtMProg.
(* RT_iface is Required, not Imported: its entry constants (e_malloc : Z, ...) would shadow RtMProg's effects *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB Asan.ZL2W.RtKitA
  Core.ZL2W.RtM2Defs AsanUbsan.ZL2W.RtM2DefsB AsanUbsan.ZL2W.GzCallJB.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageB.rtb_psegs.

Section CalleesJ.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : RT_iface.rt_sig.
Context {St ptr Cl : Type}.
Variable e : rt_eff (@M St) ptr.
Variable z : rt_zc (@M St) ptr.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable cstk : rt_callee -> Z.
Variable gl : RT_iface.rts RT -> Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.

Local Notation call := (call_contractJ step nexit silent MR RT env frame gl).

Definition rta_malloc_specJ : Prop :=
  forall (O : list (ptr * Z)) (n : Z), 0 < n <= RT_MALLOC_MAX ->
  call (rta_callee_pc RCMalloc) (cstk RCMalloc) O (e_malloc e n) [] (fp_of addr O)
    (fun r => match r with Some p => (p, n) :: O | None => O end)
    (fun _ _ _ _ a0 _ _ _ _ _ _ _ => a0 = wz n)
    (fun r _ m' a0' =>
       match r with
       | None => a0' = wz 0
       | Some p =>
           a0' = wz (addr p) /\ 0 < addr p /\ addr p + n < 2 ^ 63 /\ wr_at psegs m' (addr p) n
           /\ (exists bs : list byte, Z.of_nat (length bs) = n /\ bytes_at psegs m' (addr p) bs)
           /\ Forall (fun iv => addr p + n <= fst iv \/ snd iv <= addr p) (fp_of addr O)
       end).

Definition rta_free_specJ : Prop :=
  forall (O1 O2 : list (ptr * Z)) (p : ptr) (n : Z),
  call (rta_callee_pc RCFree) (cstk RCFree) (O1 ++ (p, n) :: O2) (e_free e p) [] (fp_of addr (O1 ++ O2))
    (fun _ => O1 ++ O2)
    (fun _ _ _ _ a0 _ _ _ _ _ _ _ => a0 = wz (addr p))
    (fun _ _ _ _ => True).

Definition rta_bound_specJ : Prop :=
  forall (O : list (ptr * Z)) (len : Z), 0 <= len <= 2 ^ 28 ->
  call (rta_callee_pc RCBound) (cstk RCBound) O (mret tt) [] (fp_of addr O) (fun _ => O)
    (fun _ _ _ _ a0 _ _ _ _ _ _ _ => a0 = wz len)
    (fun _ _ _ a0' => a0' = wz (zc_bound z len) /\ 0 < zc_bound z len < 2 ^ 32 /\ zc_bound z len <= 2 ^ 30).

Definition rta_compress2_specJ : Prop :=
  forall (O1 O2 : list (ptr * Z)) (p : ptr) (bound L Src level : Z) (data : list Z),
  call (rta_callee_pc RCCompress2) (cstk RCCompress2) (O1 ++ (p, bound) :: O2)
    (zc_compress2 z data bound level) [(L, L + 8)] (fp_of addr (O1 ++ O2))
    (fun _ => O1 ++ (p, bound) :: O2)
    (fun c s m sp a0 a1 a2 a3 a4 _ _ _ =>
       a0 = wz (addr p) /\ a1 = wz L /\ a2 = wz Src /\ a3 = wz (Z.of_nat (length data)) /\ a4 = wz level
       /\ rw_cells psegs m L [C8 (wz bound)]
       /\ (0 <= L /\ (Z.of_nat (length data) = 0 \/ Src + Z.of_nat (length data) <= L \/ L + 8 <= Src))
       /\ L mod 8 = 0 /\ client c s sp L 8
       /\ bytes_at psegs m Src (zbytes data) /\ Forall (fun x => 0 <= x < 256) data
       /\ (client c s sp Src (Z.of_nat (length data))
           /\ Src + Z.of_nat (length data) <= bv_unsigned sp - cstk RCCompress2)
       /\ -1 <= level <= 9
       /\ 0 < bound < 2 ^ 32 /\ Z.of_nat (length data) <= 2 ^ 28 /\ bound = zc_bound z (Z.of_nat (length data))
       /\ wr_at psegs m (addr p) bound
       /\ (exists bs : list byte, Z.of_nat (length bs) = bound /\ bytes_at psegs m (addr p) bs)
       /\ acc psegs m L 8 /\ acc psegs m Src (Z.of_nat (length data)) /\ acc psegs m (addr p) bound)
    (fun r _ m' a0' =>
       let '(cret, cb) := r in
       a0' = wz cret
       /\ (cret = 0 ->
           bytes_at psegs m' (addr p) (zbytes cb) /\ Forall (fun x => 0 <= x < 256) cb
           /\ Z.of_nat (length cb) <= bound /\ rw_cells psegs m' L [C8 (wz (Z.of_nat (length cb)))])
       /\ wr_at psegs m' (addr p) bound
       /\ (exists bs : list byte, Z.of_nat (length bs) = bound /\ bytes_at psegs m' (addr p) bs)).

Definition rta_uncompress2_specJ : Prop :=
  forall (O1 O2 O3 : list (ptr * Z)) (q p : ptr) (k bound n L1 L2 : Z) (cb : list Z),
  call (rta_callee_pc RCUncompress2) (cstk RCUncompress2) (O1 ++ (q, k) :: O2 ++ (p, bound) :: O3)
    (zc_uncompress2 z cb n) [(L1, L1 + 8); (L2, L2 + 8)] (fp_of addr (O1 ++ O2 ++ (p, bound) :: O3))
    (fun _ => O1 ++ (q, k) :: O2 ++ (p, bound) :: O3)
    (fun c s m sp a0 a1 a2 a3 _ _ _ _ =>
       a0 = wz (addr q) /\ a1 = wz L1 /\ a2 = wz (addr p) /\ a3 = wz L2
       /\ rw_cells psegs m L1 [C8 (wz n)] /\ rw_cells psegs m L2 [C8 (wz (Z.of_nat (length cb)))]
       /\ 0 <= L1 /\ 0 <= L2
       /\ L1 mod 8 = 0 /\ L2 mod 8 = 0 /\ client c s sp L1 8 /\ client c s sp L2 8
       /\ bytes_at psegs m (addr p) (zbytes cb) /\ Forall (fun x => 0 <= x < 256) cb
       /\ Z.of_nat (length cb) <= bound /\ 0 <= n <= 2 ^ 28 /\ k = (if n =? 0 then 1 else n)
       /\ acc psegs m L1 8 /\ acc psegs m L2 8 /\ acc psegs m (addr q) k /\ acc psegs m (addr p) bound
       /\ (L1 + 8 <= L2 \/ L2 + 8 <= L1) /\ bound <= 2 ^ 30
       /\ (wr_at psegs m (addr q) k /\ (exists bs : list byte, Z.of_nat (length bs) = k /\ bytes_at psegs m (addr q) bs))
       /\ (wr_at psegs m (addr p) bound
           /\ (exists bs : list byte, Z.of_nat (length bs) = bound /\ bytes_at psegs m (addr p) bs)))
    (fun r _ m' a0' =>
       let '(uret, outb, slen) := r in
       a0' = wz uret
       /\ (uret = 0 ->
           bytes_at psegs m' (addr q) (zbytes outb) /\ Forall (fun x => 0 <= x < 256) outb
           /\ Z.of_nat (length outb) <= n
           /\ rw_cells psegs m' L1 [C8 (wz (Z.of_nat (length outb)))] /\ rw_cells psegs m' L2 [C8 (wz slen)])).

Definition rta_memcmp_specJ : Prop :=
  forall (O : list (ptr * Z)) (A B : Z) (xs ys : list Z),
  length xs = length ys ->
  call (rta_callee_pc RCMemcmp) (cstk RCMemcmp) O (mret tt) [] (fp_of addr O) (fun _ => O)
    (fun _ _ m _ a0 a1 a2 _ _ _ _ _ =>
       a0 = wz A /\ a1 = wz B /\ a2 = wz (Z.of_nat (length xs))
       /\ bytes_at psegs m A (zbytes xs) /\ bytes_at psegs m B (zbytes ys)
       /\ Forall (fun x => 0 <= x < 256) xs /\ Forall (fun x => 0 <= x < 256) ys
       /\ acc psegs m A (Z.of_nat (length xs)) /\ acc psegs m B (Z.of_nat (length ys)))
    (fun _ _ _ a0' => (bv_unsigned a0' = 0 <-> xs = ys)).

End CalleesJ.
