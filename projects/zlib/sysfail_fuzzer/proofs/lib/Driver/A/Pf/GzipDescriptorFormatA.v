(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst FP Mem Cells Arr Step MState Frame ZBridge Image PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzDopenM GzDopenFmtS GzDopenRunS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS RoLitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Callee6a CalleeF6a GlobShzA CalleeSnp6aP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import CalleeSnp6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import StdioFiles Stdio_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFormatLiteralsA GzErrMsgRo2A GzipDescriptorWalkA.
Import ListNotations.
Local Open Scope Z_scope.
Module PL := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.
Module Lines := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_lines.
Definition fmt : list Z := [60;102;100;58;37;100;62].
#[local] Abbreviation wz := (Z_to_bv 64).
Section Format.
Context {rc : runConstT}.
Lemma literal R m : mem_inv psegsAS m -> GlobShzA.glob_shz_tabA m ->
  rng R (shadow_of AddrAS.img_lo) (shadow_of AddrAS.img_hi - shadow_of AddrAS.img_lo) ->
  astr_ok R m GzipDescriptorWalkA.GZD_FMT fmt.
Proof.
  intros inv globals shadow. apply GzipFormatLiteralsA.read_literal; try assumption.
  all: first [apply RoLitSA.ro_lit_of_b; vm_compute;reflexivity
             |GlobShzA.row_in
             |unfold GlobShzA.relro_globA,GzipDescriptorWalkA.GZD_FMT;vm_compute;intuition discriminate
             |split;apply Z.leb_le;vm_compute;reflexivity].
Qed.

Lemma call R ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 F fc m addr junk fd lo canary :
  GzStateS.gz_s32 fd -> bv_signed a3 = fd ->
  rw_cells psegsAS m addr [CB 19 junk] -> AddrAS.img_hi <= addr ->
  shz psegsAS m addr 19 -> Callee6a.asan_win m addr 19 ->
  pfx_ok R m -> GlobShzA.glob_shz_tabA m ->
  rng R (shadow_of AddrAS.img_lo) (shadow_of AddrAS.img_hi-shadow_of AddrAS.img_lo) ->
  stk psegsAS m lo (bv_unsigned sp) -> lo <= bv_unsigned sp-SNP6A_STK -> KHIGH<=lo -> bv_unsigned sp < 2^47 ->
  stk_shz0 psegsAS m (bv_unsigned sp) SNP6A_STK -> Callee6a.asan_win m (bv_unsigned sp-SNP6A_STK) SNP6A_STK ->
  ssp_cells m canary -> mem_inv psegsAS m -> ashenv m -> frm0 fc -> addr+19<=lo ->
  rng R lo (bv_unsigned sp-lo) -> CalleeF6a.win_shad_rng R (bv_unsigned sp-SNP6A_STK) SNP6A_STK ->
  rng R AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo) -> rng R addr 19 -> CalleeF6a.win_shad_rng R addr 19 ->
  evtF psegsAS R (snp6a_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F addr 19
    (zlength (GzDopenM.gzdopen_path fd)) (GzDopenM.gzdopen_path fd) lo canary m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz addr) (wz 19) (wz GzipDescriptorWalkA.GZD_FMT) a3
       a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
       F (wz AddrAS.f___wrap_snprintf) fc None m (seg_rom psegsAS)).
Proof.
  intros small signed dest floor clean window prefix globals shadow stack room high ceiling stack0 stackwin
    guard inv env flags below stackrange shstack image buffer shbuf.
  destruct (Lines.renders_elim _ _ _ (GzDopenFmtS.gzd_renders fd small)) as (ps & count & run & out & len).
  change (PL.printf_pieces (fmt++[0]) [PL.PA_i fd] = Some (ps,count)) in run.
  assert (slot : bv_unsigned a3 mod 2^32 = fd mod 2^32).
  { rewrite <- signed, zb_signed. destruct (Z.ltb_spec (bv_unsigned a3) (2^63)); [reflexivity|].
    replace (2^64) with (2^32 * 2^32) by reflexivity. rewrite Zminus_mod, Z.mod_mul by lia.
    rewrite Z.sub_0_r, Z.mod_mod by lia. reflexivity. }
  rewrite <- len, <- out. eapply (CalleeSnp6aP.snprintf_run6a_proof R ra sp gp tp t0 t1 t2 s0 s1
    _ _ _ a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m addr 19 _ junk fmt []
    [PL.PA_i fd] ps count lo canary); try eassumption; try reflexivity.
  all: first [now apply literal |exact (conj (conj small slot) I)
    |apply bytes_at_nil;pose proof (bv_unsigned_in_range 64 sp) as range;unfold bv_modulus in range;lia
    |solve [change (bv_unsigned sp+0 < 2^47);lia]
    |solve [change (rng R lo (bv_unsigned sp+0-lo));now rewrite Z.add_0_r]
    |solve [left;lia] |lia].
Qed.
End Format.
