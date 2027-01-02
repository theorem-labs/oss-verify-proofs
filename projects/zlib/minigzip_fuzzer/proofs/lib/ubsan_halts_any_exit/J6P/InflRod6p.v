(*         TRIAL 2026-10-30 (ZI_INFLATE_P converter route): J6S/InflRod6 carried to the dsl plain image by        's pipeline
(* symoff: moved to the 1.4 link (zl14-85kb) *)
   (tablify value mode against                      +                         ). Scratch only. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP Require AddrP.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.LN.Lib Require Import AddrEval.
(* tablify: table AddrEP.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import PropExec CatExec SeqExec StoreOk.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.E1 Require Import SymEx2Expr SymEx2 MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP Require DPImg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6S Require Import InflMem.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

(* [comment removed for export] *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.
Definition ROD6P_LO : Z := AddrP.img_lo.
(*         2026-11-02 (HNE-2 plain P5 G6, pc-inflate 19:37Z (i)): was AddrP.a___init_ssp_1. Every image address
   the walk reads is in .rodata, below seg2_lo; gzio's plain env leaves [seg2_lo, .data.rel.ro) to client statics. *)
Definition ROD6P_HI : Z := AddrP.seg2_lo.
Definition rod6p_clear (mem : word -> option byte) : Prop :=
  forall x : word, ROD6P_LO <= bv_unsigned x < ROD6P_HI -> mem x = None.

Definition A6P_JTAB : Z := AddrP.a_inflate_1.
Definition A6P_ORDER : Z := AddrP.d_inflate__order.
Definition A6P_LENFIX : Z := AddrP.d_inflate__fixedtables__lenfix.
Definition A6P_DISTFIX : Z := AddrP.d_inflate__fixedtables__distfix.
Definition A6P_MOD31 : Z := AddrP.a_inflate_10.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition arm6p_pcs : list Z :=
  [(addr! (AddrP.f_inflate + 0x198)); (addr! (AddrP.f_inflate + 0x340)); (addr! (AddrP.f_inflate + 0x29c)); (addr! (AddrP.f_inflate + 0x3ac)); (addr! (AddrP.f_inflate + 0x3b8)); (addr! (AddrP.f_inflate + 0xf6c)); (addr! (AddrP.f_inflate + 0x117c)); (addr! (AddrP.f_inflate + 0x1264)); (addr! (AddrP.f_inflate + 0x1348)); (addr! (AddrP.f_inflate + 0x258)); (addr! (AddrP.f_inflate + 0x488));
   (addr! (AddrP.f_inflate + 0x4d0)); (addr! (AddrP.f_inflate + 0x4e0)); (addr! (AddrP.f_inflate + 0x2a8)); (addr! (AddrP.f_inflate + 0x594)); (addr! (AddrP.f_inflate + 0x59c)); (addr! (AddrP.f_inflate + 0x2fc)); (addr! (AddrP.f_inflate + 0x41c)); (addr! (AddrP.f_inflate + 0x248)); (addr! (AddrP.f_inflate + 0x1450)); (addr! (AddrP.f_inflate + 0x1458)); (addr! (AddrP.f_inflate + 0x200));
   (addr! (AddrP.f_inflate + 0x16a4)); (addr! (AddrP.f_inflate + 0x250)); (addr! (AddrP.f_inflate + 0x18e0)); (addr! (AddrP.f_inflate + 0x1e4)); (addr! (AddrP.f_inflate + 0x3d0)); (addr! (AddrP.f_inflate + 0x42c)); (addr! (AddrP.f_inflate + 0x1d9c)); (addr! (AddrP.f_inflate + 0x1b70)); (addr! (AddrP.f_inflate + 0x1ca0))].   (* [comment removed for export] *)
Definition jt6p_entry (k : Z) : Z := nth (Z.to_nat k) arm6p_pcs 0.
(* [comment removed for export] *)
Definition arm6p_pc (m : Z) : Z := jt6p_entry (m - HEAD).
(* [comment removed for export] *)
Definition jt6p_off (k : Z) : Z := jt6p_entry k - A6P_JTAB.

Lemma jt6p_chk : chk_rom DPImg.psegs A6P_JTAB (ctab_byte jt6p_off) (4 * 31) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma jt6p_off_range : forall k, 0 <= k < 31 -> 0 <= jt6p_off k < 2 ^ 31.
Proof.
  intros k Hk. unfold jt6p_off, jt6p_entry, A6P_JTAB.
  assert (E : exists n, (n < 31)%nat /\ Z.to_nat k = n) by (exists (Z.to_nat k); split; [lia | reflexivity]).
  destruct E as (n & Hn & ->).
  do 31 (destruct n as [|n]; [cbn; lia|]). lia.
Qed.

Lemma jt6p_cells : forall mem, rod6p_clear mem -> cells DPImg.psegs mem A6P_JTAB 4 4 31 jt6p_off.
Proof.
  intros mem HM. apply (rom_code_cells DPImg.psegs A6P_JTAB jt6p_off 31 mem jt6p_chk); [| unfold A6P_JTAB; lia | unfold A6P_JTAB; lia].
  intros x Hx. apply HM. unfold A6P_JTAB, ROD6P_LO, ROD6P_HI in *. lia.
Qed.

(* [comment removed for export] *)
Lemma jt6p_read : forall mem k, rod6p_clear mem -> 0 <= k < 31 ->
  exists bs, rdn DPImg.psegs mem (zw (A6P_JTAB + 4 * k)) 4 = Some bs /\ bytes_le_to_Z bs = jt6p_off k.
Proof.
  intros mem k HM Hk. pose proof (jt6p_cells mem HM k Hk) as C. unfold cell in C.
  pose proof (jt6p_off_range k Hk) as Hr.
  eexists. split; [exact C|]. rewrite bytes_le_Z_to_le by lia. apply Z.mod_small.
  change (8 * Z.of_nat 4) with 32. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma order6p_chk : chk_rom DPImg.psegs A6P_ORDER (tab_byte order_a) (2 * 19) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma order6p_u16 : tab_u16 order_a 19 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma order6p_cells : forall mem, rod6p_clear mem -> cells DPImg.psegs mem A6P_ORDER 2 2 19 (arr_get order_a).
Proof.
  intros mem HM. apply (tab16_cells DPImg.psegs A6P_ORDER order_a 19 mem order6p_chk order6p_u16); [| unfold A6P_ORDER; lia | unfold A6P_ORDER; lia].
  intros x Hx. apply HM. unfold A6P_ORDER, ROD6P_LO, ROD6P_HI in *. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma lenfix6p_chk : chk_rom DPImg.psegs A6P_LENFIX (ctab_byte (arr_get lenfix_a)) (4 * 512) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma distfix6p_chk : chk_rom DPImg.psegs A6P_DISTFIX (ctab_byte (arr_get distfix_a)) (4 * 32) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma lenfix6p_cells : forall mem, rod6p_clear mem -> cells DPImg.psegs mem A6P_LENFIX 4 4 512 (arr_get lenfix_a).
Proof.
  intros mem HM. apply (rom_code_cells DPImg.psegs A6P_LENFIX (arr_get lenfix_a) 512 mem lenfix6p_chk); [| unfold A6P_LENFIX; lia | unfold A6P_LENFIX; lia].
  intros x Hx. apply HM. unfold A6P_LENFIX, ROD6P_LO, ROD6P_HI in *. lia.
Qed.
Lemma distfix6p_cells : forall mem, rod6p_clear mem -> cells DPImg.psegs mem A6P_DISTFIX 4 4 32 (arr_get distfix_a).
Proof.
  intros mem HM. apply (rom_code_cells DPImg.psegs A6P_DISTFIX (arr_get distfix_a) 32 mem distfix6p_chk); [| unfold A6P_DISTFIX; lia | unfold A6P_DISTFIX; lia].
  intros x Hx. apply HM. unfold A6P_DISTFIX, ROD6P_LO, ROD6P_HI in *. lia.
Qed.
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition MOD31_MAGIC : Z := 0x0842108421084211.
Lemma mod31_chk : chk_rom DPImg.psegs A6P_MOD31 (tab64_byte (fun _ => MOD31_MAGIC)) (8 * 1) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mod31_cell : forall mem, rod6p_clear mem -> cell DPImg.psegs mem A6P_MOD31 8 MOD31_MAGIC.
Proof.
  intros mem HM.
  pose proof (tab_cell8 DPImg.psegs mem A6P_MOD31 (fun _ => MOD31_MAGIC) 1 0 mod31_chk) as C.
  rewrite Z.mul_0_r, Z.add_0_r in C. apply C; try (unfold A6P_MOD31; lia).
  intros x Hx. apply HM. unfold A6P_MOD31, ROD6P_LO, ROD6P_HI in *. lia.
Qed.
End FXG.
