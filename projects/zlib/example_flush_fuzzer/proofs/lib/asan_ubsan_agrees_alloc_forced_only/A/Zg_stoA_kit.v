(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)
(* Modified by Theorem Labs, 2027-01: 7 lemmas that no proof uses are taken out; files that nothing here uses are no
   longer loaded. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA ZBridge Arr RzCPS.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_defl_iface Z_slow_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_defs D_kit D_libiface L_libA Zlib_iface ZG_dview ZG_drep ZA_kit ZA_env Z_dimgA ZG_dkit Z_defl_iface Zg_defl_ifaceA Zg_stoA_defs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Notation Box := P.Z_slow_kit.Box.
Notation unbox := P.Z_slow_kit.unbox.

Section KIT.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay) (flush used0 : Z) (inp : list Z) (rest0 : list byte) (lo sp_ : Z).
Variables (gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (me : mem).

Definition FRMS (j168 j192 j200 : word) : list cell := stoA_slots L flush used0 j168 j192 j200 ++ stoA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra.

Definition SINVS (Σc : rts RT) (k : Z) (X : deflate_state) (m : mem) (j168 j192 j200 : word) (zp1 zp2 zp3 : list byte) (zresv : word) : Prop :=
  za_same RT Σ0 Σc k /\ denvA RT Σc m L (sp_ + -320) lo
  /\ rt_pres_fp (rt_live RT Σ0) (rt_frames RT Σ0) sp_ (slow_W L rest0 lo sp_) me m /\ wmono asegs me m
  /\ rw_cells asegs m (sp_ + -320) (FRMS j168 j192 j200)
  /\ DST haI asegs m L X /\ rw_cells asegs m (dl_S L) (zs_call_cells haI L (ds_strm X) zp1 zp2 zp3 zresv)
  /\ dout asegs m L rest0 (ds_strm X) /\ Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat /\ din asegs m L inp.

Definition SKS (T : TSet) (Σc : rts RT) (k : Z) (pc : Z) (X : deflate_state) : Prop :=
  forall (x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x24 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (j168 j192 j200 : word) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SINVS Σc k X m j168 j192 j200 zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (stoRA L sp_ gp (wz TP_A) x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz flush) x21 x24 x28 x29 x30 x31) F (wz pc) fc None m (seg_rom asegs))) c ->
    rz asegs c T.

Definition SKSret (T : TSet) (Σc : rts RT) (k : Z) (code : Z) (X : deflate_state) : Prop :=
  forall (x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (j168 j192 j200 : word) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SINVS Σc k X m j168 j192 j200 zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (mkR x1 (wz (sp_ + -320)) gp (wz TP_A) x5 x6 x7 x8 x9 (wz code) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                        F (wz STA_EPI) fc None m (seg_rom asegs))) c ->
    rz asegs c T.

Hypothesis LO : lo + ZA_STO_STACK <= sp_.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp_ + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp_.
Hypothesis IO : dio_sep haI L (zlength inp) (Z.of_nat (length rest0)) lo.
Hypothesis AL : sp_ mod 16 = 0.
Hypothesis INO : inp = [] \/ in_chunk (rt_live RT Σ0) (dl_NI L) (zlength inp).
Hypothesis ONO : rest0 = [] \/ in_chunk (rt_live RT Σ0) (dl_NO L) (Z.of_nat (length rest0)).

Definition WINVS (mb : mem) (X : deflate_state) (m : mem) (j168 j192 j200 : word) (zp1 zp2 zp3 : list byte) (zresv : word) : Prop :=
  munch (slow_W L rest0 lo sp_) mb m /\ wmono asegs mb m /\ mem_inv asegs m /\ stk asegs m lo (sp_ + -320) /\ zsh asegs m (dl_S L) 14
  /\ rw_cells asegs m (sp_ + -320) (FRMS j168 j192 j200) /\ DST haI asegs m L X /\ rw_cells asegs m (dl_S L) (zs_call_cells haI L (ds_strm X) zp1 zp2 zp3 zresv)
  /\ dout asegs m L rest0 (ds_strm X) /\ Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat.

End KIT.
