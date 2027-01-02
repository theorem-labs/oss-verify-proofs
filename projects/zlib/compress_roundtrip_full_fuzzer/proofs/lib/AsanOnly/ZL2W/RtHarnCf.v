(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtHarnCf — the harness's caller-frame facts (g-residue,           ; census F1,             ).  NEW.
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
    The fuzz target (       ) saves its ENTRY ra and s0 in its frame record (sd ra,184(sp) / sd s0,176(sp)) and runs
    with s0 = its entry sp (add s0,sp,192).  So the ASan unwinder, at every malloc / free call inside it, reads the
    frame record at s0 - 16 and then the entry s0.  The tables (RT_iface SITE_TRACES) hold those sites as
    [ra;        ] rows, which is exactly true when the target is entered from the driver's call (jal at        ) with
    an entry s0 that is a stop for the unwinder.
    - [harn_ent_ok rax s0x sp0]: the entry facts FUZZ now carries (F1): rax =        , the entry s0 a stop at the
      entry sp, and the entry sp under the stack top;
    - [harn_sv_ok sv sp0]: the same, for a saved-register list in RtM3DefsA's m3a_saves form;
    - [top_saves_cells]: the frame record's two cells, read out of the harness top end (m3a_top_end);
    - [harn_cf_uw] / [harn_cf_u2]: the restated malloc / free / run_end and uncompress2 caller-frame facts at a call
      inside the target, from the frame record. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes ubsan_halts.Lib.FP ubsan_halts.Lib.MState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.ZL2W.RtImageA Asan.ZL2W.RtKitA
  AsanOnly.ZL2W.RtM2KitA2 AsanOnly.ZL2W.RtM3DefsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.RT_iface
  AsanOnly.W5A.A.R_unwind_chain.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtM2DefsJK Core.ZL2W.RtM2Defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtSymsA.
(* r2: open's no-slash premise names the trusted Namei function *)
From LinuxProcessSemantics.LinuxProcessSem.Sys.Fs Require Namei.
From LinuxProcessSemantics.LinuxProcessSem Require Fs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImageA.rta_psegs.
Local Notation symaddr x := ltac:(symaddr_of constr:((x)%Z)) (only parsing).
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** the harness's entry facts (F1): entered from the driver's call, its entry s0 a stop for the unwinder *)
Definition harn_ent_ok (rax s0x sp0 : word) : Prop :=
  bv_unsigned rax = (symaddr (Symbols.Asan.s_target_run + 0xcc)%Z)
  /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.R_unwind_chain.fp_stop (bv_unsigned sp0)
    (bv_unsigned s0x)
  /\ bv_unsigned sp0 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.USTACK_TOP.

(** the same, for the saved registers the plan chain records *)
Definition harn_sv_ok (sv : list cell) (sp0 : word) : Prop :=
  exists rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word,
    sv = m3a_saves rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x /\ harn_ent_ok rax s0x sp0.

(** the frame record (entry s0, entry ra) at sp0 - 16, out of the harness top end *)
Lemma top_saves_cells : forall (m : mem) (S1 : Z) (sp0 : word) jA (l8 l16 l24 l32 l40 l48 l56 l64 l72 l80 : word) jg
    (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word),
  0 <= bv_unsigned sp0 - 192 - S1 ->
  rw_cells psegs m S1 (m3a_top_end (bv_unsigned sp0 - 192 - S1) jA l8 l16 l24 l32 l40 l48 l56 l64 l72 l80 jg
                         (m3a_saves rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x)) ->
  rw_cells psegs m (bv_unsigned sp0 - 16) [C8 s0x; C8 rax].
Proof.
  intros m S1 sp0 jA l8 l16 l24 l32 l40 l48 l56 l64 l72 l80 jg rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x HP H.
  unfold m3a_top_end, m3a_saves in H.
  change (CB 8 jA :: C8 l8 :: C8 l16 :: C8 l24 :: C8 l32 :: C8 l40 :: C8 l48 :: C8 l56 :: C8 l64 :: C8 l72 :: C8 l80
          :: CB (Z.to_nat (bv_unsigned sp0 - 192 - S1)) jg
          :: [C8 s11x; C8 s10x; C8 s9x; C8 s8x; C8 s7x; C8 s6x; C8 s5x; C8 s4x; C8 s3x; C8 s2x; C8 s1x; C8 s0x; C8 rax])
    with ([CB 8 jA; C8 l8; C8 l16; C8 l24; C8 l32; C8 l40; C8 l48; C8 l56; C8 l64; C8 l72; C8 l80;
           CB (Z.to_nat (bv_unsigned sp0 - 192 - S1)) jg;
           C8 s11x; C8 s10x; C8 s9x; C8 s8x; C8 s7x; C8 s6x; C8 s5x; C8 s4x; C8 s3x; C8 s2x; C8 s1x]
          ++ [C8 s0x; C8 rax]) in H.
  apply rwc_app in H. destruct H as [_ H].
  eapply rwc_eq; [exact H|]. cbn [cells_size csize]. lia.
Qed.

(** the unwinder's chain from a call inside the target: the frame record, then the entry s0 (a stop) *)
Lemma harn_chain : forall (m : mem) (sp sp0 rax s0x : word),
  harn_ent_ok rax s0x sp0 -> bv_unsigned sp + 16 <= bv_unsigned sp0 -> bv_unsigned sp0 mod 8 = 0 ->
  rw_cells psegs m (bv_unsigned sp0 - 16) [C8 s0x; C8 rax] ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.R_unwind_chain.uw_chain
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.USTACK_TOP
    m (bv_unsigned sp) (bv_unsigned sp0) [(symaddr (Symbols.Asan.s_target_run + 0xcc)%Z)].
Proof.
  intros m sp sp0 rax s0x (HR & HS & HT) H1 H2 HC.
  cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.R_unwind_chain.uw_chain].
  split; [lia|]. split; [exact H2|]. split; [exact HT|].
  pose proof (bv_unsigned_in_range 64 s0x) as SR. unfold bv_modulus in SR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SR.
  exists (bv_unsigned s0x). split; [lia|]. split; [| exact HS].
  rewrite Z_to_bv_bv_unsigned. rewrite <- HR, Z_to_bv_bv_unsigned.
  eapply rwc_eq; [exact HC| lia].
Qed.

(** malloc / free / run_end at a two-element site [r;        ] inside the target *)
Lemma harn_cf_uw : forall (m : mem) (r : Z) (sp sp0 rax s0x : word),
  In [r; (symaddr (Symbols.Asan.s_target_run + 0xcc)%Z)]
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.SITE_TRACES -> 0 <= r < 2 ^ 64 ->
  harn_ent_ok rax s0x sp0 -> bv_unsigned sp + 16 <= bv_unsigned sp0 -> bv_unsigned sp0 mod 8 = 0 ->
  rw_cells psegs m (bv_unsigned sp0 - 16) [C8 s0x; C8 rax] ->
  RtM2DefsJK.cf_uw (wz r) sp sp0 m.
Proof.
  intros m r sp sp0 rax s0x HI HR HE H1 H2 HC.
  unfold RtM2DefsJK.cf_uw, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.unwind_ch.
  exists [(symaddr (Symbols.Asan.s_target_run + 0xcc)%Z)]. rewrite unsigned_lit by lia. split; [exact HI|]. exact (harn_chain m sp sp0 rax s0x HE H1 H2 HC).
Qed.

(**              v6 site LLVMFuzzerTestOneInput + off (UA_rt_entry_mem.lma_ret_u2), symbol + offset.
    uncompress2's: its caller is the target's oneshot call, returning to         *)
Lemma harn_cf_u2 : forall (m : mem) (sp sp0 rax s0x : word),
  harn_ent_ok rax s0x sp0 -> bv_unsigned sp + 16 <= bv_unsigned sp0 -> bv_unsigned sp0 mod 8 = 0 ->
  rw_cells psegs m (bv_unsigned sp0 - 16) [C8 s0x; C8 rax] ->
  RtM2DefsJK.cf_u2 (wz (symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0x8b4))) sp sp0 m.
Proof.
  intros m sp sp0 rax s0x HE H1 H2 HC. unfold RtM2DefsJK.cf_u2.
  rewrite unsigned_lit by lia. split; [reflexivity|]. exact (harn_chain m sp sp0 rax s0x HE H1 H2 HC).
Qed.

(** the SITE_TRACES rows of the target's eleven malloc / free sites, by computation *)
Ltac harn_row := unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.SITE_TRACES,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.ALLOC_RAS; cbn [map app In];
  repeat (first [left; reflexivity| right]).

(** r2 (KFIX,           s1): open's no-slash premise from the harness's own test.  stream_file returns before any
    open when memchr(name, '/', len) finds one (source l.562; ASan        ), so on the open path the name holds no
    47 byte, which is exactly the trusted path_has_slash = false at the name's bytes. *)
Lemma no_slash_of_memchr : forall name : list Z, Forall (fun x => 0 <= x < 256) name ->
  existsb (Z.eqb 47) name = false ->
  Namei.path_has_slash (RtM2Defs.zbytes name) = false.
Proof.
  intros name HF HE. unfold Namei.path_has_slash, RtM2Defs.zbytes.
  induction name as [|x name IH]; [reflexivity|].
  cbn [map existsb] in *. apply Forall_cons_iff in HF as [Hx HF]. apply orb_false_iff in HE as [H1 H2].
  apply orb_false_iff. split; [| exact (IH HF H2)].
  destruct (bv_eqb (Z_to_bv 8 x) Namei.slash_byte) eqn:EB; [| reflexivity].
  exfalso. apply Fs.bv_eqb_eq in EB. unfold Namei.slash_byte in EB.
  apply (f_equal bv_unsigned) in EB. rewrite !Z_to_bv_unsigned in EB.
  rewrite (bv_wrap_small 8 x) in EB by (unfold bv_modulus; cbn; lia).
  rewrite (bv_wrap_small 8 47) in EB by (unfold bv_modulus; cbn; lia).
  apply Z.eqb_neq in H1. lia.
Qed.
