(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YL0j.v, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-10: made from proofs/reac-pw/fuzz_pin/lib/U/Reusable/YL0j.v; 48 of its 197 lines of code are new or changed and 47 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-10: made from proofs/reac-pw/fuzz_pin/lib/U/Reusable/YL0j_cfw.v; 14 of its 53 lines of code are new or changed and 158 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: made from proofs/reac-pw/fuzz_pin/lib/U/AgreeWalk.v, with its module paths changed; 2 of its 53 lines of code are new or changed and 2 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the launch's ProcInput). *)
(* Modified by Theorem Labs, 2026-12: module name: Reusable.YK0p in place of the removed U.Reusable.YK0p, which had the
   same code without with_fds_channel_reader. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Fs Require Import Namei Open.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.Reusable Require Import YK11 YK0o YK0h YK0i YK14 YK1b YK1a YK15 YK0n YM06
  YM02 YP0m YP0e YP09 YP02 YP0l YP0k YP08 YO0i YO0f YO0x YO0d YO0e YO05 YO0p YO0j YO0m YO0l YO0n YO0k YO0o YO09 YO06
  YO04 YK0p.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.U.Reusable Require Import YP0n YP06 YP03 YP0f YP04 YN3v YH00 YH01
  YH03 YH02 YN3e.
From OSSVerify.reac_pw.fuzz_segconf.images Require Import Ubsan.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.Reusable Require Import YN03 YL0e YL0g YI16 YM05 YM0b DriverSlots YO0d_cf
  YO04_cfw.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.U.Reusable Require Import YL07 YL01 YL08 YL0d YL0k YL0p YL0q YL0n YL0m
  YL0s YL0y YL0w YL0x YI06 YI14 YI5b YI5c YL0i YL06 YL03 YL0l YL0t YL0z YL0j YK15_cfw YL0i_cfw YN3e_cfw YL0p_cfw
  YL0q_cfw YL0w_cfw YL0x_cfw YL0y_cfw YL0n_cfw YL0l_cfw YL0z_cfw YL0j_cfw.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.U Require Import Contract SlotAgree.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.Lib Require Mem.
Import ListNotations.
Open Scope Z_scope.
#[local] Existing Instance YK11.fx0.

Section Walk.
Context {rc : YM05.RunCeil} {LS : lib_shape}.
Variable API : AllocAPI src0_msyms.
Hypothesis AX : AllocExtra src0_msyms (aa_MR API).
Variable GI : nat -> list (Z * Z) -> (word -> option byte) -> Prop.
Variable RI : list byte -> nat -> list (Z * Z) -> astate -> Prop.
Variable OUT : list byte -> list byte.
Hypothesis GIL : G_local_T src0segs src0_G GI.
Hypothesis GI0 : forall mem, G_img src0segs src0_G mem -> GI 0%nat [] mem.
Hypothesis LIBXc : lib_contract_x_Rc_all src0_msyms API RI src0_G src0_R GI OUT LIBPC RA_LIB EMPTY LIB_STACK.
Hypothesis DOB : driver_obligationsX.
Hypothesis DRV : forall data, leaves (run_RI RI (payload data)) (driver_tree data).
Hypothesis FCF : forall fx' : FPState, @free_contract_cf fx' rc src0_msyms API.
Hypothesis TBL : forall L A mem md, aa_MR API L A mem md -> forall a, static_owned src0_msyms a -> 0 <= a < 2 ^ 64 ->
  Mem.ro_addr src0segs (Z_to_bv 64 a) = true -> mbyte src0segs mem a = seg_rom src0segs (Z_to_bv 64 a).
Hypothesis RIres : forall pl j T A, RI pl j T A -> exists b, res_ok_slots A b.
Hypothesis MRC : forall fx' : FPState, @malloc_realizes_cf fx' rc src0_msyms (aa_MR API).
Hypothesis FRC : forall fx' : FPState, @free_realizes_cf fx' rc src0_msyms (aa_MR API).
Hypothesis LIMLAW : forall L A mem md, aa_MR API L A mem md -> SRC_LIM_MIN <= vm_limit (m_vmmaps md).

Theorem ubsan_walk_crealizes : forall sp brk mbase rnd lim inp,
  valid_sp sp -> valid_brk src0segs brk -> valid_mmap_base mbase ->
  valid_launch inp -> entry_launch_ok_va Sv48 (mkEntry sp brk mbase rnd) inp ->
  valid_input inp -> SRC_LIM_MIN <= lim ->
  YM05.ceil_of_top (bv_unsigned sp - stack_max_size) ->
  YM05.rc_lim = lim ->
  crealizes src0_msyms (init_config src0segs Ubsan_init_pc Ubsan_phdrs sp brk mbase rnd lim inp) (SPECX inp).
Proof using AX GIL GI0 LIBXc DOB DRV FCF TBL RIres MRC FRC LIMLAW.
  intros sp brk mbase rnd lim inp Hsp Hbrk Hmb Hvl Hlau.
  exact (src0_realizes_specX_cf API AX GI RI OUT GIL GI0 LIBXc DOB DRV FCF TBL RIres MRC FRC LIMLAW
    sp brk mbase rnd lim inp Hsp Hbrk Hmb
    (* 727298f3: the fit is [entry_launch_ok_va_fits] at Sv48 (as reac-pw/fuzz_link's YL0j_cfw.v) *)
    (entry_launch_ok_va_fits Sv48 _ inp Hvl Hlau) Hlau).
Qed.
End Walk.
