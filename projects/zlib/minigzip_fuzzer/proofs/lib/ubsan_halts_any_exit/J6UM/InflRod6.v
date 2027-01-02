(* [comment removed for export] *)
(* symoff: moved to the 1.4 link (zl14-ubsan) *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DMU Require AddrU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.LN.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5 2c3571dad6e5a6a6ffb77c3388fb46c0 *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import PropExec CatExec SeqExec StoreOk.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.E1 Require Import SymEx2Expr SymEx2 MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.D6MU Require Import Segs6u.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6S Require Import InflMem.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

(* [comment removed for export] *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.
Definition ROD6_LO : Z := AddrU.img_lo.
(* pc-inflate U5 (b), 2026-11-04: was AddrU.a___init_ssp_1 (inside .got), as the plain twin J6P/InflRod6p after        's
   G6 line: every image address the inflate walks read is in .rodata, below seg2_lo, and minigzip's memory invariant
   (Lib/Mem.mem_inv_ro) clears exactly the read-only segments, which end at seg2_lo. *)
Definition ROD6_HI : Z := AddrU.seg2_lo.
Definition rod6_clear (mem : word -> option byte) : Prop :=
  forall x : word, ROD6_LO <= bv_unsigned x < ROD6_HI -> mem x = None.

Definition A6_JTAB : Z := AddrU.a_inflate_1.
Definition A6_ORDER : Z := AddrU.d_inflate__order.
Definition A6_LENFIX : Z := AddrU.d_inflate__fixedtables__lenfix.
Definition A6_DISTFIX : Z := AddrU.d_inflate__fixedtables__distfix.
Definition A6_MOD31 : Z := AddrU.a_inflate_10.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition arm6_pcs : list Z :=
  [(addr! (AddrU.f_inflate + 0x1a4)); (addr! (AddrU.f_inflate + 0x3e0)); (addr! (AddrU.f_inflate + 0x354)); (addr! (AddrU.f_inflate + 0x448)); (addr! (AddrU.f_inflate + 0x454)); (addr! (AddrU.f_inflate + 0x14ac)); (addr! (AddrU.f_inflate + 0x1798)); (addr! (AddrU.f_inflate + 0x18ac)); (addr! (AddrU.f_inflate + 0x19a0)); (addr! (AddrU.f_inflate + 0x2f0)); (addr! (AddrU.f_inflate + 0x5a0));
   (addr! (AddrU.f_inflate + 0x5dc)); (addr! (AddrU.f_inflate + 0x5ec)); (addr! (AddrU.f_inflate + 0x368)); (addr! (AddrU.f_inflate + 0x6d8)); (addr! (AddrU.f_inflate + 0x6e0)); (addr! (AddrU.f_inflate + 0x46c)); (addr! (AddrU.f_inflate + 0x2d4)); (addr! (AddrU.f_inflate + 0x9dc)); (addr! (AddrU.f_inflate + 0x1ae8)); (addr! (AddrU.f_inflate + 0x1af0)); (addr! (AddrU.f_inflate + 0x250));
   (addr! (AddrU.f_inflate + 0x1e0c)); (addr! (AddrU.f_inflate + 0x2e4)); (addr! (AddrU.f_inflate + 0x213c)); (addr! (AddrU.f_inflate + 0x210)); (addr! (AddrU.f_inflate + 0x4d4)); (addr! (AddrU.f_inflate + 0x1614)); (addr! (AddrU.f_inflate + 0x25e0)); (addr! (AddrU.f_inflate + 0x25f8)); (addr! (AddrU.f_inflate + 0x276c))].   (* [comment removed for export] *)
Definition jt6_entry (k : Z) : Z := nth (Z.to_nat k) arm6_pcs 0.
(* [comment removed for export] *)
Definition arm6_pc (m : Z) : Z := jt6_entry (m - HEAD).
(* [comment removed for export] *)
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

(* [comment removed for export] *)
Lemma jt6_read : forall mem k, rod6_clear mem -> 0 <= k < 31 ->
  exists bs, rdn s6u_segs mem (zw (A6_JTAB + 4 * k)) 4 = Some bs /\ bytes_le_to_Z bs = jt6_off k.
Proof.
  intros mem k HM Hk. pose proof (jt6_cells mem HM k Hk) as C. unfold cell in C.
  pose proof (jt6_off_range k Hk) as Hr.
  eexists. split; [exact C|]. rewrite bytes_le_Z_to_le by lia. apply Z.mod_small.
  change (8 * Z.of_nat 4) with 32. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma order6_chk : chk_rom s6u_segs A6_ORDER (tab_byte order_a) (2 * 19) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma order6_u16 : tab_u16 order_a 19 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma order6_cells : forall mem, rod6_clear mem -> cells s6u_segs mem A6_ORDER 2 2 19 (arr_get order_a).
Proof.
  intros mem HM. apply (tab16_cells s6u_segs A6_ORDER order_a 19 mem order6_chk order6_u16); [| unfold A6_ORDER; lia | unfold A6_ORDER; lia].
  intros x Hx. apply HM. unfold A6_ORDER, ROD6_LO, ROD6_HI in *. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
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
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition MOD31_MAGIC : Z := 0x0842108421084211.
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
