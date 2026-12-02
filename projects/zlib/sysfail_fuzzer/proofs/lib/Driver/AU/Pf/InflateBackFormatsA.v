(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require A24_linesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require U_zlines_IB.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
Import ListNotations. Local Open Scope Z_scope.
Module Note := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.
Module Word := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A15_lib.
Module Lines := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A24_linesA.
Module Render := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp.U_zlines_IB.
Definition format addr fmt line args regs :=
 Note.fmt_staticA addr fmt=true /\ Note.args_staticA regs args /\ renders fmt args line /\
 Note.PL.fp_calls (length fmt) fmt args=[] /\ 1<=zlength line<=239 /\ Forall (fun ch=>0<=ch<256) line.
Lemma unsigned z : 0<=z<2^64 -> Note.arg_staticA (wz z) (PA_lu z).
Proof. intro bound. split;[exact bound|apply unsigned_lit;exact bound]. Qed.

Lemma init wb rc a4 a5 a6 a7 : -2^31<=wb<2^31 -> -2^31<=rc<2^31 ->
 format AddrAUS.d___str__69 ZF_inf_back_init_wb (Lines.ib_init_line wb rc) [PA_i wb;PA_i rc]
   [wz wb;wz rc;a4;a5;a6;a7].
Proof.
 intros wr ret. split;[vm_compute;reflexivity|]. split.
 - split;[exact (Word.arg_i_ofSA wb wr)|]. split;[exact (Word.arg_i_ofSA rc ret)|exact I].
 - split;[exact (Render.zline_ib_init wb rc wr ret)|]. split;[vm_compute;reflexivity|].
   exact (conj (Lines.ib_init_line_len wb rc) (Lines.ib_init_line_bytes wb rc)).
Qed.

Lemma result wb n flag rc endrc a7 : -2^31<=wb<2^31 -> 0<=n<2^64 -> -2^31<=flag<2^31 ->
 -2^31<=rc<2^31 -> -2^31<=endrc<2^31 ->
 format AddrAUS.d___str__70 ZF_inf_back_wb (Lines.ib_wb_line wb n flag rc endrc)
  [PA_i wb;PA_lu n;PA_i flag;PA_i rc;PA_i endrc] [wz wb;wz n;wz flag;wz rc;wz endrc;a7].
Proof.
 intros wr count bit ret ended. split;[vm_compute;reflexivity|]. split.
 - split;[exact (Word.arg_i_ofSA wb wr)|]. split;[exact (unsigned n count)|].
   split;[exact (Word.arg_i_ofSA flag bit)|]. split;[exact (Word.arg_i_ofSA rc ret)|].
   split;[exact (Word.arg_i_ofSA endrc ended)|exact I].
 - split;[exact (Render.zline_ib_wb wb n flag rc endrc wr count bit ret ended)|]. split;[vm_compute;reflexivity|].
   exact (conj (Lines.ib_wb_line_len wb n flag rc endrc) (Lines.ib_wb_line_bytes wb n flag rc endrc)).
Qed.

Lemma counts n calls stopped hash a6 a7 : 0<=n<2^64 -> 0<=calls<2^64 -> -2^31<=stopped<2^31 -> 0<=hash<2^64 ->
 format AddrAUS.d___str__71 ZF_outn (Lines.ib_outn_line n calls stopped hash)
    [PA_lu n;PA_lu calls;PA_i stopped;PA_lu hash] [wz n;wz calls;wz stopped;wz hash;a6;a7].
Proof.
 intros count nc stop h. split;[vm_compute;reflexivity|]. split.
 - split;[exact (unsigned n count)|]. split;[exact (unsigned calls nc)|].
   split;[exact (Word.arg_i_ofSA stopped stop)|]. split;[exact (unsigned hash h)|exact I].
 - split;[exact (Render.zline_ib_outn n calls stopped hash count nc stop h)|]. split;[vm_compute;reflexivity|].
   exact (conj (Lines.ib_outn_line_len n calls stopped hash) (Lines.ib_outn_line_bytes n calls stopped hash)).
Qed.
