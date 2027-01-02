(* Copied from proofs/omx-clap-core/fuzz_manifest/lib/A/Bz/A/I_pcbits.v; relocated to libreac/fuzz_disco.asan by g9/tool (reloc.py target disco-A): module paths changed; 14 address numerals moved (port_addr_check 0767e70e074a predict, fm.asan -> fuzz_disco.asan, symbol + offset; table g9/tool/tables/disco-A/Bz/A/I_pcbits.table). *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-10: relocated onto omx-clap-core/fuzz_manifest.asan from proofs/omx-clap-core/fuzz_state/lib/A/Bz/A/I_pcbits.v: module paths and 14 address numerals by alreloc 7a60a01f65f446d8, each paired by object; the decided numerals are listed in the commit body. *)
(* Modified by Theorem Labs, 2026-10: proofs/libreac/fuzz_disco/lib/A/Bz/A/I_pcbits.v relocated to reac-pw/fuzz_rate's ASan image A: module paths changed; numerals by port_core 1e42da8952ec (ledger provenance/reloc/A-Snp.tsv). *)
(* [comment removed for export] *)
(* Modified by Theorem Labs, 2026-10: proofs/reac-pw/fuzz_rate/lib/A/Bz/A/I_pcbits.v, derived by derive_y.py: addresses moved from reac-pw/fuzz_rate's asan image (image A) to its asan-ubsan image (image B), the image module Asan -> AsanUbsan; the Modified-by lines above describe how lib/A/Bz/A/I_pcbits.v was made and quote that file's image-A values; the code below carries image B's values; a numeral in a comment that quotes the donor's text (lib/A/Bz/A/I_pcbits.v keeps its donor's comment text) is kept as lib/A/Bz/A/I_pcbits.v writes it. *)
(* Modified by Theorem Labs, 2026-11: internal commit ids in comments replaced by public commits or removed. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
From OSSVerify.Proofs.reac_pw.fuzz_rate.lib Require A.Bz.BvWfKernel.
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.reac_pw.fuzz_rate.lib Require Import A.Bz.Lib.Tac AU.Bz.Lib.ImageA A.Bz.Lib.SysStep.
From OSSVerify.Proofs.reac_pw.fuzz_rate.lib Require Import A.Bz.Spec.StrFun.
From OSSVerify.Proofs.reac_pw.fuzz_rate.lib Require Import A.Bz.Lib.StoreFast.
From OSSVerify.Proofs.reac_pw.fuzz_rate.lib Require Import A.Bz.P.Str_tac A.Bz.P.Startup_glue.
From OSSVerify.Proofs.reac_pw.fuzz_rate.lib Require Import A.Bz.A.Shadow.
From OSSVerify.Proofs.reac_pw.fuzz_rate.lib.AU.Bz.A Require Import R_small R_thread I_qck X_atexit I_pck.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(* [comment removed for export] *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.

Definition zb8 (l : list Z) : list byte := map (Z_to_bv 8) l.

Lemma zb8_nonul : forall l, forallb (fun c => (0 <? c) && (c <? 256)) l = true -> ~ In z8 (zb8 l).
Proof.
  intros l H IN. unfold zb8 in IN. apply in_map_iff in IN. destruct IN as (c & E & Hc).
  rewrite forallb_forall in H. specialize (H c Hc). apply andb_prop in H. destruct H as [H1 H2].
  apply Z.ltb_lt in H1. apply Z.ltb_lt in H2.
  assert (E' : bv_unsigned (Z_to_bv 8 c) = bv_unsigned z8) by (rewrite E; reflexivity).
  rewrite Z_to_bv_unsigned in E'. unfold bv_wrap, bv_modulus in E'. change (2 ^ Z.of_N 8) with 256 in E'.
  rewrite Z.mod_small in E' by lia. change (bv_unsigned z8) with 0 in E'. lia.
Qed.

(* [comment removed for export] *)
Lemma cstr_image : forall m a l, mem_inv asegs m -> 0 <= a -> a + Z.of_nat (length l) + 1 <= 2^64 ->
  forallb (fun c => (0 <? c) && (c <? 256)) l = true ->
  ro_bytes_b asegs a (zb8 l ++ [z8]) = true -> cstr_at m a (zb8 l).
Proof.
  intros m a l MI H0 H1 HF HB. split; [| exact (zb8_nonul l HF)].
  apply ro_bytes_at; [exact MI | lia | rewrite length_app; unfold zb8; rewrite length_map; cbn [length]; lia|].
  apply ro_bytes_b_sound. exact HB.
Qed.

(* [comment removed for export] *)
Lemma cells_byte : forall m A cs j b a, rw_cells asegs m A cs -> nth_error (cells_bytes cs) j = Some b -> a = A + Z.of_nat j ->
  bytes_at asegs m a [b].
Proof. intros m A cs j b a [[_ H] _] E ->. exact (bytes_at_nth1 asegs m A _ j b H E). Qed.

Ltac cstr_tac := intros m MI; apply cstr_image; [exact MI | lia | cbn; lia | vm_compute; reflexivity | vm_compute; reflexivity].

(* Dropped from fm's text (a Theorem Labs lane ruling 15:06Z): F_EMIT / F_USAGE / F_COPEN / F_RERR / F_TOOBIG and their cstr_f_* lemmas
   were fm's own harness format strings. Whole-word use search over fm lib and disco: 0 users outside this file
   (control: zb8 found in 12 other fm files). Disco's call-site formats come from P8-A-base. *)

(* [comment removed for export] *)
Definition S_FLAGS : list Z := [39; 45; 43; 32; 35; 48].        (* [comment removed for export] *)
Definition S_QUAL : list Z := [106; 122; 116; 76; 113].         (* [comment removed for export] *)
Definition S_CCSS : list Z := [99; 67; 115; 83].                (* [comment removed for export] *)
Definition S_CS : list Z := [67; 83].                           (* [comment removed for export] *)
Definition S_CSB : list Z := [99; 115; 91].                     (* [comment removed for export] *)
Definition S_SS : list Z := [115; 83].                          (* [comment removed for export] *)
Definition S_FLT : list Z := [97; 65; 101; 69; 102; 70; 103; 71]. (* [comment removed for export] *)
Definition S_DIOUX : list Z := [100; 105; 111; 117; 120; 88; 110]. (* [comment removed for export] *)

Lemma cstr_s_flags : forall m, mem_inv asegs m -> cstr_at m 0x15379 (zb8 S_FLAGS). Proof. cstr_tac. Qed.
Lemma cstr_s_qual : forall m, mem_inv asegs m -> cstr_at m 0x1b40f (zb8 S_QUAL). Proof. cstr_tac. Qed.
Lemma cstr_s_ccss : forall m, mem_inv asegs m -> cstr_at m 0x14170 (zb8 S_CCSS). Proof. cstr_tac. Qed.
Lemma cstr_s_cs : forall m, mem_inv asegs m -> cstr_at m 0x19b3c (zb8 S_CS). Proof. cstr_tac. Qed.
Lemma cstr_s_csb : forall m, mem_inv asegs m -> cstr_at m 0x1081e (zb8 S_CSB). Proof. cstr_tac. Qed.
Lemma cstr_s_ss : forall m, mem_inv asegs m -> cstr_at m 0x13aae (zb8 S_SS). Proof. cstr_tac. Qed.
Lemma cstr_s_flt : forall m, mem_inv asegs m -> cstr_at m 0x163bc (zb8 S_FLT). Proof. cstr_tac. Qed.
Lemma cstr_s_dioux : forall m, mem_inv asegs m -> cstr_at m 0x1c50d (zb8 S_DIOUX). Proof. cstr_tac. Qed.

(* [comment removed for export] *)
Lemma fgvs_int_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : mem) (c qa lo : Z),
  a0 = Z_to_bv 64 c -> a1 = Z_to_bv 64 qa -> a2 = Z_to_bv 64 1 -> (c = 100 \/ c = 117) ->
  bytes_at asegs m qa [z8] -> bv_unsigned sp <= qa < 2^64 ->
  stk asegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 32 -> bv_unsigned sp < 2^63 -> mem_inv asegs m ->
  evt asegs (frame_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc 4 [(bv_unsigned sp - 32, bv_unsigned sp)] lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x47d38) fc None m (seg_rom asegs)).
Proof.
  intros until lo. intros -> -> -> CC QAb QA0 ST LO SPH MI.
  pose proof (ro_C1_of_bytes m qa z8 QAb) as QA. clear QAb.
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = Z_to_bv 64 usp) by (symmetry; apply Z_to_bv_bv_unsigned). rewrite ESP.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  pose proof (munch_refl [(usp - 32, usp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (EU : bv_unsigned (Z_to_bv 64 usp) = usp) by (apply unsigned_lit; lia).
  assert (EUq : bv_unsigned (Z_to_bv 64 qa) = qa) by (apply unsigned_lit; lia).
  carve_frame 32%nat ST.
  do 12 lstep.
  destruct CC as [-> | ->].
  all: call internal_strchr_spec; [reflexivity| reflexivity| lia| apply cstr_s_dioux; assumption| assumption|].
  all: match goal with |- context [strchr_res ?a ?c ?l] => let v := eval vm_compute in (strchr_res a c l) in change (strchr_res a c l) with v end.
  all: lstep; if_false.
  all: lstep; lstep; lstep; lstep; if_true.
  all: lstep; if_true.
  all: do 6 lstep.
  all: release_frame FR ST usp.
  all: lstep.
  all: apply evt_done; unfold frame_post; do 15 eexists; split; [rewrite ESP; reflexivity|].
  all: rewrite EU; split; [assumption|]; split; [assumption|]; split; [assumption| exact ST].
Qed.
