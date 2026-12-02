(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg ShadowA RoLitSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require GlobShzA CalleeSnp6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipErrorWriteTailAU GzErrMsgH3A GzErrMsgRo2A.
Import ListNotations.
Local Open Scope Z_scope.

Definition format_string : list Z := [37;115;37;115;37;115].
Definition separator : list Z := [58;32].

Section Literals.
  Context {rc : runConstT}.
  Local Notation image_shadow RNG := (ExecF.rng RNG (ShadowA.shadow_of AddrAUS.img_lo)
    (ShadowA.shadow_of AddrAUS.img_hi - ShadowA.shadow_of AddrAUS.img_lo)) (only parsing).

  Lemma read_literal RNG m p s :
    RoLitSAU.ro_lit p s ->
    In (p, Z.of_nat (length s) + 1) GlobShzA.ASAN_GLOBALS_A ->
    ~ GlobShzA.relro_globA p -> GzErrMsgRo2A.gem_msg_roA p s ->
    Mem.mem_inv DAUSImg.psegsAUS m -> GlobShzA.glob_shz_tabA m -> image_shadow RNG ->
    CalleeSnp6a.astr_ok RNG m p s.
  Proof.
    intros (_ & bytes & chars) row outside bounds inv globals shadow.
    destruct (GlobShzA.glob_okA m p _ globals row outside) as (clean & window).
    apply (GzErrMsgH3A.gem_astr_okA RNG (fun _ _ => True) m p s).
    - exact (conj (bytes _ inv) (conj chars I)).
    - exact clean.
    - exact bounds.
    - exact window.
    - exact shadow.
  Qed.

  Theorem format_arguments RNG m :
    Mem.mem_inv DAUSImg.psegsAUS m -> GlobShzA.glob_shz_tabA m -> image_shadow RNG ->
    CalleeSnp6a.astr_ok RNG m GzipErrorWriteTailAU.GEA_FMT format_string /\
    CalleeSnp6a.astr_ok RNG m GzipErrorWriteTailAU.GEA_SEP separator.
  Proof.
    intros inv globals shadow.
    split; apply read_literal; try assumption.
    all: first [apply RoLitSAU.ro_lit_of_b; vm_compute; reflexivity
               |GlobShzA.row_in
               |unfold GlobShzA.relro_globA, GzipErrorWriteTailAU.GEA_FMT, GzipErrorWriteTailAU.GEA_SEP; vm_compute; intuition discriminate
               |split; apply Z.leb_le; vm_compute; reflexivity].
  Qed.
End Literals.
