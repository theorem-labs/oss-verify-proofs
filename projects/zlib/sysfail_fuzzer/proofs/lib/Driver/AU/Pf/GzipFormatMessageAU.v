(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import FP Mem Cells MState RunConst Step Frame Arr Image PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import AImg StdioFiles Stdio_kit I_printf_commonG.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ShadowA StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a Callee6a CalleeF6a GlobShzA CalleeSnpSH6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import CalleeSnp6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFormatLiteralsAU GzipErrorWriteTailAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzErrorOkKitSU.
Import ListNotations.
Local Open Scope Z_scope.
Module PL := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.

Section Format.
Context {rc : runConstT}.
Local Notation mem := (word -> option byte).

Lemma format_message :
  forall (RNG : footprint) (ra sp gp tp t0 t1 t2 s0 s1 pa msg a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (D n : Z) (junk : list byte) (path text : list Z) (lo : Z) (canary : word),
    n = zlength path + zlength text + 3 ->
    zlength path + zlength text + 2 <= GzErrorOkKitSU.ge_pieces_max ->
    rw_cells asegs m D [CB (Z.to_nat n) junk] -> 1 <= n < 2^31 -> AddrAUS.img_hi <= D ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m D n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m D n ->
    CalleeSnpSH6a.hstrA RNG m D n lo (bv_unsigned sp) (bv_unsigned pa) path ->
    astr_ok RNG m (bv_unsigned msg) text -> pfx_ok RNG m ->
    GlobShzA.glob_shz_tabA m ->
    rng RNG (ShadowA.shadow_of AddrAUS.img_lo) (ShadowA.shadow_of AddrAUS.img_hi - ShadowA.shadow_of AddrAUS.img_lo) ->
    stk asegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - SNP6A_STK -> KHIGH <= lo ->
    bv_unsigned sp < 2^47 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (bv_unsigned sp) SNP6A_STK ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m (bv_unsigned sp - SNP6A_STK) SNP6A_STK ->
    ssp_cells m canary -> mem_inv asegs m -> ashenv m -> frm0 fc ->
    (D + n <= lo \/ bv_unsigned sp <= D) ->
    rng RNG lo (bv_unsigned sp - lo) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG (bv_unsigned sp - SNP6A_STK) SNP6A_STK ->
    rng_aimg RNG -> rng RNG D n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG D n ->
    evtF asegs RNG
      (snp6a_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F D n (n - 1) (path ++ [58;32] ++ text) lo canary m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 n) (Z_to_bv 64 GzipErrorWriteTailAU.GEA_FMT) pa (Z_to_bv 64 GzipErrorWriteTailAU.GEA_SEP) msg a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f___interceptor_trampoline_snprintf) fc None m (seg_rom asegs)).
Proof.
  intros until canary. intros size bounded dst n_ok d_ok clean_dst win_dst path_ok msg_ok prefix globals image_shadow
    stack room high sp47 stk_shadow stk_window tls inv env flags apart fp_stack fp_shadow image dst_range dst_shadow.
  destruct (GzipFormatLiteralsAU.format_arguments RNG m inv globals image_shadow) as (fmt_ok & sep_ok).
  destruct (GzErrorOkKitSU.ge_pieces3 path [58;32] text ltac:(change (zlength path + 2 + zlength text <= GzErrorOkKitSU.ge_pieces_max); lia))
    as (count & pieces & counted).
  assert (count_eq : count = n - 1) by (change (count = zlength path + 2 + zlength text) in counted; lia).
  pose proof (CalleeSnpSH6a.snprintf_runSH6a_proof RNG ra sp gp tp t0 t1 t2 s0 s1 _ _ _ pa (Z_to_bv 64 GzipErrorWriteTailAU.GEA_SEP) msg
    a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m D n GzipErrorWriteTailAU.GEA_FMT junk GzipFormatLiteralsAU.format_string []
    [PL.PA_s path; PL.PA_s [58;32]; PL.PA_s text] [[];[];path;[];[];[58;32];[];[];text] count lo canary eq_refl eq_refl eq_refl dst n_ok d_ok clean_dst win_dst
    fmt_ok eq_refl prefix) as call.
  assert (no_stack_args : bytes_at asegs m (bv_unsigned sp) (u64s [])).
  { apply Mem.bytes_at_nil. pose proof (bv_unsigned_in_range 64 sp). unfold bv_modulus in *. lia. }
  specialize (call no_stack_args).
  assert (sep_word : bv_unsigned (Z_to_bv 64 GzipErrorWriteTailAU.GEA_SEP) = GzipErrorWriteTailAU.GEA_SEP) by reflexivity.
  assert (sep_slot : astr_ok RNG m (bv_unsigned (Z_to_bv 64 GzipErrorWriteTailAU.GEA_SEP)) [58;32]) by (rewrite sep_word; exact sep_ok).
  specialize (call (conj (or_intror path_ok) (conj (or_introl sep_slot)
    (conj (or_introl msg_ok) I))) pieces eq_refl stack room high).
  specialize (call ltac:(change (bv_unsigned sp + 0 < 2^47); lia) stk_shadow stk_window tls inv env flags ltac:(change (D + n <= lo \/ bv_unsigned sp + 0 <= D); lia)
    fp_stack fp_shadow ltac:(change (rng RNG lo (bv_unsigned sp + 0 - lo)); now rewrite Z.add_0_r) image dst_range dst_shadow).
  cbn [concat app] in call. rewrite !app_nil_r, count_eq in call. exact call.
Qed.
End Format.
