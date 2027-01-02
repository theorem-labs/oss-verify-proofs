(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflatePushHeaderReportA InflatePushHeaderFieldsA InflatePushHeaderNoteA InflatePushMessageA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp Require A_ncntWA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import GzHeader.
Import ListNotations. Local Open Scope Z_scope.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushHeaderReportA.
Module Fields := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushHeaderFieldsA.
Module Call := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushHeaderNoteA.
Module Message := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushMessageA.
Section Walk.
Context {rc:runConstT} (R:footprint) (g:gz_header) (m:mem) (lo sp vm h:Z)
  (ra gp tp t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6:word)
  (fr:bvmap 5 word) (fc:bv 32).
Let regs link sp' y5 s0 s1 arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 := mkR link (wz sp') gp tp y5 t1 t2 s0 s1
  arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 x18 x19 x20 x21 x22 x23 x24 x25 (wz vm) x27 t3 t4 t5 t6.
Definition at_message := MS (regs ra sp t0 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7) fr Message.message_return fc None m (seg_rom psegsAUS).
Definition at_note mx y5 := MS (regs Call.note_return (sp-48) y5 (wz vm) (wz AddrAUS.d_ihdr) (wz vm) (wz Call.format_address)
  (wz Call.tag_address) (wz (gzh_done g)) (wz (gzh_text g)) (wz (gzh_time g)) (wz (gzh_xflags g)) (wz (gzh_os g))) fr (wz AddrAUS.f_dsl_note) fc None mx (seg_rom psegsAUS).
Definition saved (junk:list byte) := Call.stack_args g++[CB 8 junk;C8 x9;C8 x8;C8 H.header_return].

Lemma to_note Q : Fields.scalar_fields R m h g -> ATOP<=lo -> lo+48<=sp -> sp<=2^47 -> sp mod 16=0 ->
  stk psegsAUS m lo sp -> mem_inv psegsAUS m -> shbase_ok psegsAUS m ->
  rng R (sp-48) 48 -> rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
  rw_cells psegsAUS m AddrAUS.d_ihdr [C8 (wz h)] ->
  (forall mx y5 junk, munch [(sp-48,sp)] m mx -> wmono psegsAUS m mx -> mem_inv psegsAUS mx ->
     rw_cells psegsAUS mx (sp-48) (saved junk) -> evtFA psegsAUS R Q (at_note mx y5)) ->
  evtFA psegsAUS R Q at_message.
Proof.
  intros (pos & aligned & edge & obj & (done & text & time & flags & os & len & crc) & cd & ct & ctime & cf & co & clen & ch & sh)
    floor room high align_sp stack valid (got & shbase) access image header next.
  pose proof (@ATOP_lo rc) as bottom. unfold ATOP_MIN in bottom.
  assert (below:forall k, 0<=k<80 -> 0<=shadow_of (h+k) /\ shadow_of (h+k)+1<=sp-48).
  { intros k bound. unfold shadow_of,SHB. rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. Z.div_mod_to_equations;lia. }
  Ltac granule read bound k := let r:=fresh "r" in let s:=fresh "sh" in destruct (read k ltac:(lia)) as [r s];pose proof (bound k ltac:(lia)).
  granule sh below 0. granule sh below 8. granule sh below 16. granule sh below 20. granule sh below 32. granule sh below 68. granule sh below 72.
  rewrite ?Z.add_0_r in *. pose proof (munch_refl [(sp-48,sp)] m) as changed. pose proof (wmono_refl psegsAUS m) as writable.
  unfold at_message,at_note,regs,Message.message_return,Call.note_return,Call.format_address,Call.tag_address in *.
  unfold saved,Call.stack_args,Call.length_word,H.header_return in next. cbn [app] in next.
  unfold shbase_ok,A_SHGOT,A_SHVAR in got,shbase. unfold shadow_of in *.
  do 3 zstep. carve_frame 48%nat stack. do 7 zstep. assert (nonnull:bv_eqb (wz h) (wz 0)=false) by
    (rewrite bv_eqb_Z,!MState.unsigned_lit by lia;apply Z.eqb_neq;lia). rewrite nonnull.
  repeat match goal with | cell: rw_cells _ _ _ [C1 (Z_to_bv 8 0)] |- _ => apply InflatePushCountersA.read_zero in cell end.
  assert (land:Z.land h 7=0) by (change 7 with (Z.ones 3);rewrite Z.land_ones by lia;lia).
  Ltac advance_header p aligned :=  zstep;rewrite ?(Z.mod_small (p+72) 18446744073709551616),?(Z.mod_small (p+8) 18446744073709551616),
    ?(Z.mod_small (p+16) 18446744073709551616),?(Z.mod_small (p+20) 18446744073709551616),
    ?(Z.mod_small (p+32) 18446744073709551616),?(Z.mod_small (p+68) 18446744073709551616),?aligned by lia;try if_false;try if_true.
  lazymatch constr:(0xfc) with 0xf4 => do 53 (advance_header h land) | _ => do 55 (advance_header h land) end.
  rewrite ?(A_ncntWA.ncA_sx32 (gzh_done g)),?(A_ncntWA.ncA_sx32 (gzh_text g)),?(A_ncntWA.ncA_sx32 (gzh_xflags g)),
    ?(A_ncntWA.ncA_sx32 (gzh_os g)),?(A_ncntWA.ncA_sx32 (gzh_hcrc g)) in * by assumption.
  eapply next;eassumption.
Qed.
End Walk.
