(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: separate the native image values and relocate the InflRod6 proof to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/J6U/InflRod6.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require InflRod6ImageOffsets.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
 
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec SeqExec StoreOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import InflMem.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

 
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Definition ROD6_LO : Z := AddrUS.img_lo.
Definition ROD6_HI : Z := AddrUS.a___init_ssp_1.    
Definition rod6_clear (mem : word -> option byte) : Prop :=
  forall x : word, ROD6_LO <= bv_unsigned x < ROD6_HI -> mem x = None.

Definition A6_JTAB : Z := AddrUS.a_inflate_1.
Definition A6_ORDER : Z := AddrUS.d_inflate__order.
Definition A6_LENFIX : Z := AddrUS.d_inflate__fixedtables__lenfix.
Definition A6_DISTFIX : Z := AddrUS.d_inflate__fixedtables__distfix.
Definition A6_MOD31 : Z := AddrUS.a_inflate_10.

 
 
 
 
Definition arm6_pcs : list Z :=
  [(addr! (AddrUS.f_inflate + InflRod6ImageOffsets.arm6_pcs_offset_0)); (addr! (AddrUS.f_inflate + InflRod6ImageOffsets.arm6_pcs_offset_1)); (addr! (AddrUS.f_inflate + InflRod6ImageOffsets.arm6_pcs_offset_2)); (addr! (AddrUS.f_inflate + InflRod6ImageOffsets.arm6_pcs_offset_3)); (addr! (AddrUS.f_inflate + InflRod6ImageOffsets.arm6_pcs_offset_4)); (addr! (AddrUS.f_inflate + InflRod6ImageOffsets.arm6_pcs_offset_5)); (addr! (AddrUS.f_inflate + InflRod6ImageOffsets.arm6_pcs_offset_6)); (addr! (AddrUS.f_inflate + InflRod6ImageOffsets.arm6_pcs_offset_7)); (addr! (AddrUS.f_inflate + InflRod6ImageOffsets.arm6_pcs_offset_8)); (addr! (AddrUS.f_inflate + InflRod6ImageOffsets.arm6_pcs_offset_9)); (addr! (AddrUS.f_inflate + InflRod6ImageOffsets.arm6_pcs_offset_10));
   (addr! (AddrUS.f_inflate + InflRod6ImageOffsets.arm6_pcs_offset_11)); (addr! (AddrUS.f_inflate + InflRod6ImageOffsets.arm6_pcs_offset_12)); (addr! (AddrUS.f_inflate + InflRod6ImageOffsets.arm6_pcs_offset_13)); (addr! (AddrUS.f_inflate + InflRod6ImageOffsets.arm6_pcs_offset_14)); (addr! (AddrUS.f_inflate + InflRod6ImageOffsets.arm6_pcs_offset_15)); (addr! (AddrUS.f_inflate + InflRod6ImageOffsets.arm6_pcs_offset_16)); (addr! (AddrUS.f_inflate + InflRod6ImageOffsets.arm6_pcs_offset_17)); (addr! (AddrUS.f_inflate + InflRod6ImageOffsets.arm6_pcs_offset_18)); (addr! (AddrUS.f_inflate + InflRod6ImageOffsets.arm6_pcs_offset_19)); (addr! (AddrUS.f_inflate + InflRod6ImageOffsets.arm6_pcs_offset_20)); (addr! (AddrUS.f_inflate + InflRod6ImageOffsets.arm6_pcs_offset_21));
   (addr! (AddrUS.f_inflate + InflRod6ImageOffsets.arm6_pcs_offset_22)); (addr! (AddrUS.f_inflate + InflRod6ImageOffsets.arm6_pcs_offset_23)); (addr! (AddrUS.f_inflate + InflRod6ImageOffsets.arm6_pcs_offset_24)); (addr! (AddrUS.f_inflate + InflRod6ImageOffsets.arm6_pcs_offset_25)); (addr! (AddrUS.f_inflate + InflRod6ImageOffsets.arm6_pcs_offset_26)); (addr! (AddrUS.f_inflate + InflRod6ImageOffsets.arm6_pcs_offset_27)); (addr! (AddrUS.f_inflate + InflRod6ImageOffsets.arm6_pcs_offset_28)); (addr! (AddrUS.f_inflate + InflRod6ImageOffsets.arm6_pcs_offset_29)); (addr! (AddrUS.f_inflate + InflRod6ImageOffsets.arm6_pcs_offset_30))].    
Definition jt6_entry (k : Z) : Z := nth (Z.to_nat k) arm6_pcs 0.
 
Definition arm6_pc (m : Z) : Z := jt6_entry (m - HEAD).
 
Definition jt6_off (k : Z) : Z := jt6_entry k - A6_JTAB.

Lemma jt6_chk : chk_rom s6u_segs A6_JTAB (ctab_byte jt6_off) (4 * 31) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma jt6_off_range : forall k, 0 <= k < 31 -> 0 <= jt6_off k < 2 ^ 31.
Proof.
  intros k Hk. unfold jt6_off, jt6_entry, A6_JTAB.
  assert (E : exists n, (n < 31)%nat /\ Z.to_nat k = n) by (exists (Z.to_nat k); split; [lia | reflexivity]).
  destruct E as (n & Hn & ->).
  do 31 (destruct n as [|n]; [cbn; lia|]). lia.
Qed.

Lemma jt6_cells : forall mem, rod6_clear mem -> cells s6u_segs mem A6_JTAB 4 4 31 jt6_off.
Proof.
  intros mem HM. apply (rom_code_cells s6u_segs A6_JTAB jt6_off 31 mem jt6_chk); [| unfold A6_JTAB; lia | unfold A6_JTAB; lia].
  intros x Hx. apply HM. unfold A6_JTAB, ROD6_LO, ROD6_HI in *. lia.
Qed.

 
Lemma jt6_read : forall mem k, rod6_clear mem -> 0 <= k < 31 ->
  exists bs, rdn s6u_segs mem (zw (A6_JTAB + 4 * k)) 4 = Some bs /\ bytes_le_to_Z bs = jt6_off k.
Proof.
  intros mem k HM Hk. pose proof (jt6_cells mem HM k Hk) as C. unfold cell in C.
  pose proof (jt6_off_range k Hk) as Hr.
  eexists. split; [exact C|]. rewrite bytes_le_Z_to_le by lia. apply Z.mod_small.
  change (8 * Z.of_nat 4) with 32. lia.
Qed.

 
 
 
Lemma order6_chk : chk_rom s6u_segs A6_ORDER (tab_byte order_a) (2 * 19) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma order6_u16 : tab_u16 order_a 19 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma order6_cells : forall mem, rod6_clear mem -> cells s6u_segs mem A6_ORDER 2 2 19 (arr_get order_a).
Proof.
  intros mem HM. apply (tab16_cells s6u_segs A6_ORDER order_a 19 mem order6_chk order6_u16); [| unfold A6_ORDER; lia | unfold A6_ORDER; lia].
  intros x Hx. apply HM. unfold A6_ORDER, ROD6_LO, ROD6_HI in *. lia.
Qed.

 
 
 
Lemma lenfix6_chk : chk_rom s6u_segs A6_LENFIX (ctab_byte (arr_get lenfix_a)) (4 * 512) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma distfix6_chk : chk_rom s6u_segs A6_DISTFIX (ctab_byte (arr_get distfix_a)) (4 * 32) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma lenfix6_cells : forall mem, rod6_clear mem -> cells s6u_segs mem A6_LENFIX 4 4 512 (arr_get lenfix_a).
Proof.
  intros mem HM. apply (rom_code_cells s6u_segs A6_LENFIX (arr_get lenfix_a) 512 mem lenfix6_chk); [| unfold A6_LENFIX; lia | unfold A6_LENFIX; lia].
  intros x Hx. apply HM. unfold A6_LENFIX, ROD6_LO, ROD6_HI in *. lia.
Qed.
Lemma distfix6_cells : forall mem, rod6_clear mem -> cells s6u_segs mem A6_DISTFIX 4 4 32 (arr_get distfix_a).
Proof.
  intros mem HM. apply (rom_code_cells s6u_segs A6_DISTFIX (arr_get distfix_a) 32 mem distfix6_chk); [| unfold A6_DISTFIX; lia | unfold A6_DISTFIX; lia].
  intros x Hx. apply HM. unfold A6_DISTFIX, ROD6_LO, ROD6_HI in *. lia.
Qed.
 
 
 
 

 
 
 
Definition MOD31_MAGIC : Z := InflRod6ImageOffsets.MOD31_MAGIC_offset_31.
Lemma mod31_chk : chk_rom s6u_segs A6_MOD31 (tab64_byte (fun _ => MOD31_MAGIC)) (8 * 1) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mod31_cell : forall mem, rod6_clear mem -> cell s6u_segs mem A6_MOD31 8 MOD31_MAGIC.
Proof.
  intros mem HM.
  pose proof (tab_cell8 s6u_segs mem A6_MOD31 (fun _ => MOD31_MAGIC) 1 0 mod31_chk) as C.
  rewrite Z.mul_0_r, Z.add_0_r in C. apply C; try (unfold A6_MOD31; lia).
  intros x Hx. apply HM. unfold A6_MOD31, ROD6_LO, ROD6_HI in *. lia.
Qed.
End FXG.
