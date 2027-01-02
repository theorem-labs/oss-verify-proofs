(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst FP Mem Cells Arr Step MState Frame ZBridge Image PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzOpenWalkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS RoLitSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a CalleeF6a GlobShzA CalleeSnpSH6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import CalleeSnp6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import StdioFiles Stdio_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFormatLiteralsAU.
Import ListNotations.
Local Open Scope Z_scope.
Module PL := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.
#[local] Abbreviation wz := (Z_to_bv 64).
Definition fmt : list Z := [37;115].
Section Format.
Context {rc : runConstT}.
Lemma literal R m : mem_inv psegsAUS m -> GlobShzA.glob_shz_tabA m ->
  rng R (shadow_of AddrAUS.img_lo) (shadow_of AddrAUS.img_hi-shadow_of AddrAUS.img_lo) ->
  astr_ok R m AddrAUS.d_gzlib____str__5 fmt.
Proof.
  intros inv globals shadow. apply GzipFormatLiteralsAU.read_literal; try assumption.
  all: first [apply RoLitSAU.ro_lit_of_b;vm_compute;reflexivity|GlobShzA.row_in|
    unfold GlobShzA.relro_globA;vm_compute;intuition discriminate|split;apply Z.leb_le;vm_compute;reflexivity].
Qed.

Lemma call R ra sp gp tp t0 t1 t2 s0 s1 pathw a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 F fc m dest junk path lo canary :
  let n:=zlength path+1 in
  zlength path<=65535 -> rw_cells psegsAUS m dest [CB (Z.to_nat n) junk] -> AddrAUS.img_hi<=dest ->
  shz psegsAUS m dest n -> Callee6a.asan_win m dest n ->
  CalleeSnpSH6a.hstrA R m dest n lo (bv_unsigned sp) (bv_unsigned pathw) path ->
  pfx_ok R m -> GlobShzA.glob_shz_tabA m ->
  rng R (shadow_of AddrAUS.img_lo) (shadow_of AddrAUS.img_hi-shadow_of AddrAUS.img_lo) ->
  stk psegsAUS m lo (bv_unsigned sp) -> lo<=bv_unsigned sp-SNP6A_STK -> KHIGH<=lo -> bv_unsigned sp<2^47 ->
  stk_shz0 psegsAUS m (bv_unsigned sp) SNP6A_STK -> Callee6a.asan_win m (bv_unsigned sp-SNP6A_STK) SNP6A_STK ->
  ssp_cells m canary -> mem_inv psegsAUS m -> ashenv m -> frm0 fc -> dest+n<=lo ->
  rng R lo (bv_unsigned sp-lo) -> CalleeF6a.win_shad_rng R (bv_unsigned sp-SNP6A_STK) SNP6A_STK ->
  rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) -> rng R dest n -> CalleeF6a.win_shad_rng R dest n ->
  evtF psegsAUS R (snp6a_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F dest n (zlength path) path lo canary m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz dest) (wz n) (wz AddrAUS.d_gzlib____str__5) pathw a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz AddrAUS.f___wrap_snprintf) fc None m (seg_rom psegsAUS)).
Proof.
  intros n bounded target floor clean window source prefix global shadow stack room high ceiling zero stackwin
    guard inv env flags below stackrange shstack image buffer shbuf.
  destruct (GzOpenWalkU.go_pieces1 path ltac:(lia)) as (count & pieces & ->).
  pose proof (CalleeSnpSH6a.snprintf_runSH6a_proof R ra sp gp tp t0 t1 t2 s0 s1 _ _ _ pathw a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m dest n AddrAUS.d_gzlib____str__5 junk fmt []
    [PL.PA_s path] [[];[];path] (zlength path) lo canary eq_refl eq_refl eq_refl target ltac:(unfold n,zlength in *;lia)
    floor clean window (literal _ _ inv global shadow) eq_refl prefix) as printed.
  assert (nostack : bytes_at psegsAUS m (bv_unsigned sp) (u64s [])).
  { apply bytes_at_nil. pose proof (bv_unsigned_in_range 64 sp);unfold bv_modulus in *;lia. }
  specialize (printed nostack (conj (or_intror source) I) pieces eq_refl stack room high
    ltac:(change (bv_unsigned sp+0<2^47);lia) zero stackwin guard inv env flags
    ltac:(left;exact below) stackrange shstack ltac:(change (rng R lo (bv_unsigned sp+0-lo));now rewrite Z.add_0_r)
    image buffer shbuf).
  cbn [concat app] in printed. now rewrite app_nil_r in printed.
Qed.
End Format.
