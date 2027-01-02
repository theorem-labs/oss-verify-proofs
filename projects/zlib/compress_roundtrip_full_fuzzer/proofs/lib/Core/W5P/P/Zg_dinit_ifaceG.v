(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-12. Use the common stream state and cursor contracts. *)
(* unit-d            c2fam at 1.4 (                ): rt14v9f's 1.4 text (md5                                 ) + my c2fam edits (three-way merge over the 1.3.1 W5P carry w5/v9), conflicts resolved by hand. *)
(* w5-carry r2 (unit-d): P/Zg_dinit_ifaceG.v, source md5                                  *)
(* [comment removed for export] *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Contracts.Stream.Private
  Contracts.Stream.Buffers Contracts.Stream.Segment.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes ubsan_halts.Lib.MonadX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Malloc.MallocBlocks
  ubsan_halts.Malloc.Malloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.MallocP.RMallocRep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.MallocP.RMalloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.Malloc ubsan_halts.Spec.Monad ubsan_halts.Spec.ZApi ubsan_halts.Spec.ZInst ubsan_halts.Spec.ZTarget
  ubsan_halts.Spec.Target ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.Z_zrd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.Zg_dinit_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
(* w5-carry: psegs is the header's Local Notation (the round-trip image) *)
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Notation MP := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.M PState).

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.

Definition dinit_progG : MP (option (bptr * bptr * bptr * bptr * bptr)) :=
  bind lops (lib_malloc lops 5968) (fun s =>
  match s with
  | None => ret lops None
  | Some sp =>
      bind lops (lib_malloc lops 65536) (fun w =>
      bind lops (lib_malloc lops 65536) (fun p =>
      bind lops (lib_malloc lops 65536) (fun h =>
      bind lops (lib_malloc lops 65536) (fun b =>
      match w, p, h, b with
      | Some wp, Some pp, Some hp, Some bp => ret lops (Some (sp, wp, pp, hp, bp))
      | _, _, _, _ =>
          bind lops (lib_free lops b) (fun _ => bind lops (lib_free lops h) (fun _ => bind lops (lib_free lops p) (fun _ =>
          bind lops (lib_free lops w) (fun _ => bind lops (lib_free lops (Some sp)) (fun _ => ret lops None)))))
      end))))
  end).

Section Small.
  Local Transparent the_zapi.

End Small.

Definition deflateInit_postG (lv : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (S ni ai no ao : Z) (p1 p2 : list byte) (lo B : Z) (canary : word) (m : mem)
    (r : option (bptr * bptr * bptr * bptr * bptr)) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom psegs)
    /\ match r with
       | Some b => exists (As Aw Ap Ah Ab : Z) (G : N -> Z -> Z),
           lx_post_env m m' s s' (blk5_blocks b As Aw Ap Ah Ab) LB sp tp B lo canary [(S, S + ZS_SIZEOF)] fc'
           /\ a0 = wint Z_OK
           /\ rw_cells psegs m' S (zs_pub ni ai 0 no ao 0 p1 p2)
           /\ DREPq m' (Z_drep.mkDL S As Aw Ap Ah Ab 0 0) (dinitG_of G lv) zsG
           /\ dlay_ceil (Z_drep.mkDL S As Aw Ap Ah Ab 0 0)
       | None =>
           lx_post_env m m' s s' [] LB sp tp B lo canary [(S, S + ZS_SIZEOF)] fc'
           /\ a0 = wint Z_MEM_ERROR
           /\ Buffers.released (rw_cells psegs m' S) CB
       end.

Definition deflateInit_stmtG (lv : Z) : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (S ni ai ti no ao to : Z) (p1 p2 : list byte) (jmsg jstate : word) (jrest : list byte)
         (lo B : Z) (errv canary : word),
  lx_env m s [] LB sp tp B lo errv canary ->
  rw_cells psegs m S (zs_pub ni ai ti no ao to p1 p2 ++ [C8 jmsg; C8 jstate; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 jrest]) ->
  strm_in_frame sp S B ->
  lo <= bv_unsigned sp - Z_DEFLATEINIT_STACK -> bv_unsigned sp mod 16 = 0 ->
  frm0 fc ->
  a0 = wz S -> a1 = wint lv -> a2 = wz A_ZVERSION -> a3 = wz ZS_SIZEOF ->
  implM psegs dinit_progG s
        (deflateInit_postG lv ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz Z_DEFLATEINIT_) fc None m (seg_rom psegs)).

(** W5 M2-callees (a), unit-d             the level the caller passes ([lva], in a1) and the level the result is
    stated at ([lvp]) apart. deflateInit_stmtG lv is deflateInit_stmtGx lv lv; Z_DEFAULT_COMPRESSION is
    deflateInit_stmtGx (-1) 6, since deflateInit2_ sets level = 6 before it stores anything. *)
Definition deflateInit_stmtGx (lva lvp : Z) : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (S ni ai ti no ao to : Z) (p1 p2 : list byte) (jmsg jstate : word) (jrest : list byte)
         (lo B : Z) (errv canary : word),
  lx_env m s [] LB sp tp B lo errv canary ->
  rw_cells psegs m S (zs_pub ni ai ti no ao to p1 p2 ++ [C8 jmsg; C8 jstate; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 jrest]) ->
  strm_in_frame sp S B ->
  lo <= bv_unsigned sp - Z_DEFLATEINIT_STACK -> bv_unsigned sp mod 16 = 0 ->
  frm0 fc ->
  a0 = wz S -> a1 = wint lva -> a2 = wz A_ZVERSION -> a3 = wz ZS_SIZEOF ->
  implM psegs dinit_progG s
        (deflateInit_postG lvp ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz Z_DEFLATEINIT_) fc None m (seg_rom psegs)).

End WithCeiling0.
