(* CLONE at zlib DEFAULT allocator words, haR -> haI in code only (pc-inflate                         ,                  (R)): from W5AR/G/Z_fwA_defs.v md5                                 ; global table               (1 hits); per-file table -. Comments below are the source's, unchanged. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* W5AR geo mover (mmap-port           ): W5A/A/Z_fwA_defs.v md5                                  *)
(* w5a-carry (            ): A/Z_fwA_defs.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta ea26eeeb9e7d21903f0d3e3f94cf12cb *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac ImageA ZBridge Arr RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.P.Z_kit plain_halts.P.Z_dview asan_agrees.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P Require Z_defl_iface Z_fw_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface DeflateState DeflateLz FillWinModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_env.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepGs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_dioG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.Zr_dinit_ifaceAR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_envL.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_envG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_fwmodelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_slowframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_fastframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImageA.
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Definition FW_HEAD : Z := 0x894b0.
Definition FW_SLIDE : Z := 0x89520.
Definition FW_SLIDE_RA : Z := 0x89544.
Definition FW_SH1 : Z := 0x89618.
Definition FW_SH1X : Z := 0x89664.
Definition FW_SH2 : Z := 0x8968c.
(* 1.4 (       ): the second slide loop exits to        , a NEW block (s->slid = 1: `ld a0,48(sp); ...; li a1,1;
   sw a1,0(a0)`) before the 1.3.1 continuation at         *)
Definition FW_SH2X : Z := 0x896d8.
Definition FW_READ : Z := 0x896f8.
Definition FW_READ_RA : Z := 0x897a4.
Definition FW_ADLER_RA : Z := 0x89810.
Definition FW_RCNT : Z := 0x8985c.
Definition FW_TAIL : Z := 0x8989c.
Definition FW_COND : Z := 0x89ae0.
Definition FW_HIGH : Z := 0x89c84.
Definition FW_HIGHB : Z := 0x89d20.
Definition FW_MSA_RA : Z := 0x89d0c.
Definition FW_MSB_RA : Z := 0x89d5c.
Definition FW_HWST : Z := 0x89d18.
Definition FW_EPI : Z := 0x89d7c.

(* 1.4 (       ): the frame now starts with these slots. The three low-bit values move 8 / 16 / 24 -> 0 / 8 / 16, and
   s + 180 / 140 / 144 move 32 / 40 / 48 -> 24 / 32 / 40. Slot 48 is NEW, s + 5960 (&s->slid). Slot 0 is no longer junk,
   so the texts' `CB 8 j0 :: fwA_slots ..` becomes `fwA_slots ..`. The total size is unchanged. *)
Definition fwA_slots (L : dlay) (wsG hsG lbG : Z) (v8 v16 v24 : word) : list cell :=
  let s := dl_As L in
  [C8 v8; C8 v16; C8 v24;
   C8 (wz (s + 180)); C8 (wz (s + 140)); C8 (wz (s + 144)); C8 (wz (s + 5960)); C8 (wz (s + 132)); C8 (wz (s + 152)); C8 (wz (s + 176)); C8 (wz s); C8 (wz (s + 80));
   C8 (wz (Z.shiftr (s + 96) 3 + SHB)); C8 (wz (wsG - 262)); C8 (wz wsG); C8 (wz (Z.shiftr (s + 104) 3 + SHB)); C8 (wz (s + 104));
   C8 (wz (Z.shiftr (s + 80) 3 + SHB)); C8 (wz (Z.shiftr (s + 180) 3 + SHB)); C8 (wz (s + 112)); C8 (wz (s + 120));
   C8 (wz (Z.shiftr s 3 + SHB)); C8 (wz (s + 96)); C8 (wz (Z.shiftr (s + 5932) 3)); C8 (wz (Z.shiftr (s + 112) 3)); C8 (wz (Z.shiftr (s + 120) 3));
   C8 (wz (Z.shiftr (s + 172) 3 + SHB))].

Definition fwA_saved (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Definition FWM (L : dlay) (wsG hsG lbG : Z) (inp : list Z) (fr : list cell) (sp lo : Z) (X : deflate_state) (m : mem) : Prop :=
  DREPAGs haI asegs m L X wsG hsG lbG /\ din asegs m L inp /\ rw_cells asegs m (sp + -320) fr /\ stk asegs m lo (sp + -320) /\ zsh asegs m (dl_S L) 14 /\ mem_inv asegs m.

Lemma fwA_wclient : forall {wsG hsG lbG : Z} (RT : rt_sig) (Σ : rts RT) L lo sp,
  (forall c, In c (dchunksAG L wsG hsG lbG) -> In c (rt_live RT Σ)) ->
  (shome (rt_live RT Σ) (rt_frames RT Σ) (dchunksAG L wsG hsG lbG) (dl_S L)) ->
  sp <= USTACK_TOP ->
  wclient (fw_W L wsG hsG lbG lo sp) (rt_live RT Σ) (rt_frames RT Σ) lo.
Proof.
  intros wsG hsG lbG RT Σ L lo sp LV HOME TOP lo' hi' x Hin Hx. unfold fw_W in Hin.
  destruct Hin as [E|[E|[E|[E|[E|[E|[]]]]]]]; inversion E; subst lo' hi'.
  - left. lia.
  - home_ac.
  - right; right; left. exists (dl_As L), 5968. split; [apply LV; do 4 right; left; reflexivity| lia].
  - right; right; left. exists (dl_Aw L), (2 * wsG). split; [apply LV; do 3 right; left; reflexivity| lia].
  - right; right; left. exists (dl_Ap L), (2 * wsG). split; [apply LV; do 2 right; left; reflexivity| lia].
  - right; right; left. exists (dl_Ah L), (2 * hsG). split; [apply LV; right; left; reflexivity| lia].
Qed.
