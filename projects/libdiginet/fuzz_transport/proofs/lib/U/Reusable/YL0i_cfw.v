(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: copied from lib/Reusable/YL0i.v. *)
(* Modified by Theorem Labs, 2026-11: made from proofs/libreac/fuzz_scene/lib/Reusable/YL0i_cfw.v, with its module paths changed; 5 of its 47 lines of code are new or changed and 5 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-10: ported from libreac/fuzz_decode proofs/libreac/fuzz_decode/lib/U/Reusable/YL0i_cfw.v for libdiginet/fuzz_transport; no image value changed; module path OSSVerify.Proofs.libdiginet.fuzz_transport.lib. *)
(* Modified by Theorem Labs, 2026-11: internal commit ids in comments replaced by public commits or removed. *)
(* Modified by Theorem Labs, 2026-12: module names: Reusable.YI16 and 2 other modules in place of removed files with the same code; AllocSlots and 19 other modules in place of removed files that only loaded them. *)
From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Fs Require Import Namei Open.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.Reusable Require Import YK11 YK0i YK0o YK0s YK15 YM06 YP09.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.Reusable Require Import YO0i YO0f YO0d YO05 YO0p YO0j YO0m YO0l YO0n
  YO0k YO0o YO09.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.U.Reusable Require Import YL01 YL00.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.Reusable Require Import YL0g.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.U.Reusable Require Import YI06.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.Reusable Require Import YI16.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.U.Reusable Require Import YI14.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.Reusable Require Import YM05.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib Require Import AllocSlots.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.U.Reusable Require Import YL0i.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.U Require Import SlotAgree.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.
Section c. Context {fx : YK11.FPState} {rc : YM05.RunCeil} {LS : lib_shape}.
Section d.
Variable B : malloc_syms.
Variable API : AllocAPI B.
Context {SH : sink_head} {SK : sink_syms}.
Let segs := ms_segs B.
Definition lib_contract_x_Rc (RI : list byte -> nat -> list (Z * Z) -> astate -> Prop) (G R : list (Z * Z))
(GI : nat -> list (Z * Z) -> (word -> option byte) -> Prop)
(f : list byte -> list byte) (j : nat) (pc ra empty stk : Z) : Prop :=
forall L A regs mem md p n pl T (K : lleaf -> TSet),
lib_pre_w B API stk empty L A regs mem md ra p n pl ->
RI pl j T A ->
GI j T mem ->
tb_live L A T ->
(0 < n -> ~ In (p, n) T) ->
G_img segs R mem ->
frm_zero fp_csr ->
(forall (l : lleaf) (c' : config),
(exists (fx' : FPState) L' A' regs' mem' md' T',
c' = mkCfg (@mkst fx' regs' (Z_to_bv 64 ra) mem' (seg_rom segs)) md' /\
frm_zero (@fp_csr fx') /\
lib_post_x_R B API G (f pl) stk L A regs mem md p n l T T' L' A' regs' mem' md' /\
RI pl (S j) T' A' /\
GI (S j) T' mem') ->
crealizes B c' (K l)) ->
crealizes B (mkCfg (mkst regs (Z_to_bv 64 pc) mem (seg_rom segs)) md) (LIBK pl (m_fs md) K).
End d.
End c.
Definition lib_contract_x_Rc_all {rc : YM05.RunCeil} {LS : lib_shape} (B : malloc_syms) (API : AllocAPI B) {SH : sink_head} {SK : sink_syms}
(RI : list byte -> nat -> list (Z * Z) -> astate -> Prop) (G R : list (Z * Z)) (GI : nat -> list (Z * Z) -> (word -> option byte) -> Prop)
(f : list byte -> list byte) (pc ra empty stk : Z) : Prop :=
forall (fx : FPState) (j : nat), (j < 4)%nat -> @lib_contract_x_Rc fx rc LS B API SH SK RI G R GI f j pc ra empty stk.
