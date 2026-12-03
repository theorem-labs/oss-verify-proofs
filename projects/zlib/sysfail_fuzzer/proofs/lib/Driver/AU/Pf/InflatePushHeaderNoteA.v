(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflatePushHeaderFieldsA InflateBackFormatsA InflateBackNoteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require report_ihdr_siteS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require RihLinesS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Sp Require A_rihL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
Import ListNotations. Local Open Scope Z_scope.
Module Note := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.
Module Fields := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushHeaderFieldsA.
Module Line := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.report_ihdr_siteS_proof.
Definition note_return:=wz (addr! (AddrAUS.f_report_ihdr+0xfc)).
Definition format_address:Z:=AddrAUS.d___str__189.
Definition tag_address:Z:=AddrAUS.d___str__65.
Definition length_word g:=Mem.sx32 (wz (gzh_extra_len g)).
Definition stack_args g:=[C8 (length_word g);C8 (wz (gzh_hcrc g))].

Theorem note {rc:runConstT} F R d s m c g sp t0 t1 t2 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6 fr fc :
  actx_siteA F -> fpA F R -> MemInvAc LR HP AI F R d s m c ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 0 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 3 ->
  ac_sp F-ARM_STACK_A+Note.NOTE_STACK_A<=sp -> sp+16<=ac_sp F-32 -> sp mod 16=0 ->
  rw_cells psegsAUS m sp (stack_args g) -> Fields.scalar_limits g -> d_out_bytes d+239<2^63 -> frm0 fc ->
  implMDA R (DslZlibDS.znote psa_so set_so_psa (RihLinesS.rih_note_line g) d) s
    (fun r s' R' ms'=>OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R R' /\
      Note.note_postA LR HP AI F d c (RihLinesS.rih_note_line g) m sp note_return x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r s' R' ms')
    (MS (mkR note_return (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 x8 x9 (wz (V_A F)) (wz format_address)
      (wz tag_address) (wz (gzh_done g)) (wz (gzh_text g)) (wz (gzh_time g)) (wz (gzh_xflags g)) (wz (gzh_os g))
      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) fr (wz Note.A_DSL_NOTE) fc None m (seg_rom psegsAUS)).
Proof.
  intros site fp opened free0 free3 depth space align stored (done & text & time & flags & os & xlen & hcrc) budget rounding.
  apply (InflateBackNoteA.native F R d s m c ZF_done (RihLinesS.rih_note_line g)
    [PA_s (DslBytes.s "hdr"%string);PA_i (gzh_done g);PA_i (gzh_text g);PA_lu (gzh_time g);PA_i (gzh_xflags g);PA_i (gzh_os g);
     PA_u (gzh_extra_len g);PA_i (gzh_hcrc g)] format_address sp [length_word g;wz (gzh_hcrc g)]).
  - exact site.
  - exact fp.
  - exact opened.
  - exact free0.
  - exact free3.
  - exact depth.
  - change (sp+8*2<=ac_sp F-32);lia.
  - exact align.
  - apply rw_cells_bytes_at in stored. exact stored.
  - vm_compute;reflexivity.
  - split;[vm_compute;reflexivity|]. split;[now apply SA_A15_lib.arg_i_ofSA|]. split;[now apply SA_A15_lib.arg_i_ofSA|].
    split;[now apply InflateBackFormatsA.unsigned|]. split;[now apply SA_A15_lib.arg_i_ofSA|]. split;[now apply SA_A15_lib.arg_i_ofSA|].
    split;[split;[exact xlen|unfold length_word;rewrite Line.rih_sx32_mod32S;now apply Z.mod_small]|].
    split;[now apply SA_A15_lib.arg_i_ofSA|exact I].
  - apply A_rihL.zline_done;[unfold zlength;cbn;lia|assumption..].
  - vm_compute;reflexivity.
  - now apply Line.rih_note_line_lenS.
  - apply Line.rih_note_line_bytesS.
  - exact budget.
  - exact rounding.
Qed.
