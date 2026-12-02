(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: separate the native image values and relocate the InflRod6p proof to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/J6S/InflRod6.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require InflRod6pImageOffsets.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
 
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec SeqExec StoreOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import InflMem.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

 
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Definition ROD6P_LO : Z := AddrPS.img_lo.
Definition ROD6P_HI : Z := AddrPS.a___init_ssp_1.
Definition rod6p_clear (mem : word -> option byte) : Prop :=
  forall x : word, ROD6P_LO <= bv_unsigned x < ROD6P_HI -> mem x = None.

Definition A6P_JTAB : Z := AddrPS.a_inflate_1.
Definition A6P_ORDER : Z := AddrPS.d_inflate__order.
Definition A6P_LENFIX : Z := AddrPS.d_inflate__fixedtables__lenfix.
Definition A6P_DISTFIX : Z := AddrPS.d_inflate__fixedtables__distfix.
Definition A6P_MOD31 : Z := AddrPS.a_inflate_10.

 
 
 
 
Definition arm6p_pcs : list Z :=
  [(addr! (AddrPS.f_inflate + InflRod6pImageOffsets.arm6p_pcs_offset_0)); (addr! (AddrPS.f_inflate + InflRod6pImageOffsets.arm6p_pcs_offset_1)); (addr! (AddrPS.f_inflate + InflRod6pImageOffsets.arm6p_pcs_offset_2)); (addr! (AddrPS.f_inflate + InflRod6pImageOffsets.arm6p_pcs_offset_3)); (addr! (AddrPS.f_inflate + InflRod6pImageOffsets.arm6p_pcs_offset_4)); (addr! (AddrPS.f_inflate + InflRod6pImageOffsets.arm6p_pcs_offset_5)); (addr! (AddrPS.f_inflate + InflRod6pImageOffsets.arm6p_pcs_offset_6)); (addr! (AddrPS.f_inflate + InflRod6pImageOffsets.arm6p_pcs_offset_7)); (addr! (AddrPS.f_inflate + InflRod6pImageOffsets.arm6p_pcs_offset_8)); (addr! (AddrPS.f_inflate + InflRod6pImageOffsets.arm6p_pcs_offset_9)); (addr! (AddrPS.f_inflate + InflRod6pImageOffsets.arm6p_pcs_offset_10));
   (addr! (AddrPS.f_inflate + InflRod6pImageOffsets.arm6p_pcs_offset_11)); (addr! (AddrPS.f_inflate + InflRod6pImageOffsets.arm6p_pcs_offset_12)); (addr! (AddrPS.f_inflate + InflRod6pImageOffsets.arm6p_pcs_offset_13)); (addr! (AddrPS.f_inflate + InflRod6pImageOffsets.arm6p_pcs_offset_14)); (addr! (AddrPS.f_inflate + InflRod6pImageOffsets.arm6p_pcs_offset_15)); (addr! (AddrPS.f_inflate + InflRod6pImageOffsets.arm6p_pcs_offset_16)); (addr! (AddrPS.f_inflate + InflRod6pImageOffsets.arm6p_pcs_offset_17)); (addr! (AddrPS.f_inflate + InflRod6pImageOffsets.arm6p_pcs_offset_18)); (addr! (AddrPS.f_inflate + InflRod6pImageOffsets.arm6p_pcs_offset_19)); (addr! (AddrPS.f_inflate + InflRod6pImageOffsets.arm6p_pcs_offset_20)); (addr! (AddrPS.f_inflate + InflRod6pImageOffsets.arm6p_pcs_offset_21));
   (addr! (AddrPS.f_inflate + InflRod6pImageOffsets.arm6p_pcs_offset_22)); (addr! (AddrPS.f_inflate + InflRod6pImageOffsets.arm6p_pcs_offset_23)); (addr! (AddrPS.f_inflate + InflRod6pImageOffsets.arm6p_pcs_offset_24)); (addr! (AddrPS.f_inflate + InflRod6pImageOffsets.arm6p_pcs_offset_25)); (addr! (AddrPS.f_inflate + InflRod6pImageOffsets.arm6p_pcs_offset_26)); (addr! (AddrPS.f_inflate + InflRod6pImageOffsets.arm6p_pcs_offset_27)); (addr! (AddrPS.f_inflate + InflRod6pImageOffsets.arm6p_pcs_offset_28)); (addr! (AddrPS.f_inflate + InflRod6pImageOffsets.arm6p_pcs_offset_29)); (addr! (AddrPS.f_inflate + InflRod6pImageOffsets.arm6p_pcs_offset_30))].    
Definition jt6p_entry (k : Z) : Z := nth (Z.to_nat k) arm6p_pcs 0.
 
Definition arm6p_pc (m : Z) : Z := jt6p_entry (m - HEAD).
 
Definition jt6p_off (k : Z) : Z := jt6p_entry k - A6P_JTAB.

Lemma jt6p_chk : chk_rom DPSImg.psegsS A6P_JTAB (ctab_byte jt6p_off) (4 * 31) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma jt6p_off_range : forall k, 0 <= k < 31 -> 0 <= jt6p_off k < 2 ^ 31.
Proof.
  intros k Hk. unfold jt6p_off, jt6p_entry, A6P_JTAB.
  assert (E : exists n, (n < 31)%nat /\ Z.to_nat k = n) by (exists (Z.to_nat k); split; [lia | reflexivity]).
  destruct E as (n & Hn & ->).
  do 31 (destruct n as [|n]; [cbn; lia|]). lia.
Qed.

Lemma jt6p_cells : forall mem, rod6p_clear mem -> cells DPSImg.psegsS mem A6P_JTAB 4 4 31 jt6p_off.
Proof.
  intros mem HM. apply (rom_code_cells DPSImg.psegsS A6P_JTAB jt6p_off 31 mem jt6p_chk); [| unfold A6P_JTAB; lia | unfold A6P_JTAB; lia].
  intros x Hx. apply HM. unfold A6P_JTAB, ROD6P_LO, ROD6P_HI in *. lia.
Qed.

 
Lemma jt6p_read : forall mem k, rod6p_clear mem -> 0 <= k < 31 ->
  exists bs, rdn DPSImg.psegsS mem (zw (A6P_JTAB + 4 * k)) 4 = Some bs /\ bytes_le_to_Z bs = jt6p_off k.
Proof.
  intros mem k HM Hk. pose proof (jt6p_cells mem HM k Hk) as C. unfold cell in C.
  pose proof (jt6p_off_range k Hk) as Hr.
  eexists. split; [exact C|]. rewrite bytes_le_Z_to_le by lia. apply Z.mod_small.
  change (8 * Z.of_nat 4) with 32. lia.
Qed.

 
 
 
Lemma order6p_chk : chk_rom DPSImg.psegsS A6P_ORDER (tab_byte order_a) (2 * 19) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma order6p_u16 : tab_u16 order_a 19 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma order6p_cells : forall mem, rod6p_clear mem -> cells DPSImg.psegsS mem A6P_ORDER 2 2 19 (arr_get order_a).
Proof.
  intros mem HM. apply (tab16_cells DPSImg.psegsS A6P_ORDER order_a 19 mem order6p_chk order6p_u16); [| unfold A6P_ORDER; lia | unfold A6P_ORDER; lia].
  intros x Hx. apply HM. unfold A6P_ORDER, ROD6P_LO, ROD6P_HI in *. lia.
Qed.

 
 
 
Lemma lenfix6p_chk : chk_rom DPSImg.psegsS A6P_LENFIX (ctab_byte (arr_get lenfix_a)) (4 * 512) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma distfix6p_chk : chk_rom DPSImg.psegsS A6P_DISTFIX (ctab_byte (arr_get distfix_a)) (4 * 32) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma lenfix6p_cells : forall mem, rod6p_clear mem -> cells DPSImg.psegsS mem A6P_LENFIX 4 4 512 (arr_get lenfix_a).
Proof.
  intros mem HM. apply (rom_code_cells DPSImg.psegsS A6P_LENFIX (arr_get lenfix_a) 512 mem lenfix6p_chk); [| unfold A6P_LENFIX; lia | unfold A6P_LENFIX; lia].
  intros x Hx. apply HM. unfold A6P_LENFIX, ROD6P_LO, ROD6P_HI in *. lia.
Qed.
Lemma distfix6p_cells : forall mem, rod6p_clear mem -> cells DPSImg.psegsS mem A6P_DISTFIX 4 4 32 (arr_get distfix_a).
Proof.
  intros mem HM. apply (rom_code_cells DPSImg.psegsS A6P_DISTFIX (arr_get distfix_a) 32 mem distfix6p_chk); [| unfold A6P_DISTFIX; lia | unfold A6P_DISTFIX; lia].
  intros x Hx. apply HM. unfold A6P_DISTFIX, ROD6P_LO, ROD6P_HI in *. lia.
Qed.
 
 
 
 

 
 
 
Definition MOD31_MAGIC : Z := InflRod6pImageOffsets.MOD31_MAGIC_offset_31.
Lemma mod31_chk : chk_rom DPSImg.psegsS A6P_MOD31 (tab64_byte (fun _ => MOD31_MAGIC)) (8 * 1) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mod31_cell : forall mem, rod6p_clear mem -> cell DPSImg.psegsS mem A6P_MOD31 8 MOD31_MAGIC.
Proof.
  intros mem HM.
  pose proof (tab_cell8 DPSImg.psegsS mem A6P_MOD31 (fun _ => MOD31_MAGIC) 1 0 mod31_chk) as C.
  rewrite Z.mul_0_r, Z.add_0_r in C. apply C; try (unfold A6P_MOD31; lia).
  intros x Hx. apply HM. unfold A6P_MOD31, ROD6P_LO, ROD6P_HI in *. lia.
Qed.
End FXG.
