(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DefHeaderAbsentA DefHeaderScalarA DefHeaderByteDriverA DefHeaderReportLoadA DefHeaderReportNoteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import AZrunA ASegKitA A_wdsegA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DefHeaderModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Section Spill.
Context {rc:runConstT}.
Variables (F:actxA)(FB hb:Z)(m:mem)(r:DefHeaderModel.ready)(crc:bool)(low code:Z).
Let sp:=ac_s1 F. Let rewind:=DefHeaderModel.rewound r. Let W:=[(sp-16,sp-16+8)].
Variables (t0 t1 t2 a7 t3 t4 t5 t6 old:word)(fr:bvmap 5 word)(fc:bv 32)(R:footprint)(Q:machine_state->Prop).
Definition note_fields xl nm cm mx:=DefHeaderReportNoteA.start F mx (low-64) xl nm cm (Z.b2z crc) rewind
 t0 t1 t2 (wz(ac_sp F)) (wz sp) (wz FB) (wz(shadow_of FB)) (wz FB) (wz(hb+68)) (wz(hb+40)) (wz code) (wz hb) (wz(V_A F)) (wz SHB) (wz(hb+56))
 t3 t4 t5 t6 fr fc.
Definition note := note_fields 0 0 0.
Lemma enter_fields xl np nm cm :
 16<=sp -> sp+120<2^64 -> sp mod 8=0 -> mem_inv psegsAUS m ->
 rw_cells psegsAUS m (sp-16) [C8 old] -> rng R (sp-16) 8 ->
 DefHeaderScalarA.saved F m -> DefHeaderByteDriverA.saved_mark F r m ->
 (forall off n,0<=off -> 0<=n -> off+n<=120 -> rng R (sp+off) n) ->
 (forall mx,munch W m mx -> wmono psegsAUS m mx -> mem_inv psegsAUS mx ->
    rw_cells psegsAUS mx (sp-16) [C8(wz code)] -> evtFA psegsAUS R Q (note_fields xl nm cm mx)) ->
 evtFA psegsAUS R Q (DefHeaderReportLoadA.loaded_fields F FB m hb crc low code t0 t1 t2 a7 t3 t4 t5 t6 fr fc xl np nm cm).
Proof.
 intros lower upper align valid cell zone pin mark locals next.
 pose proof (locals 88 8 ltac:(lia) ltac:(lia) ltac:(lia)) as r88.
 pose proof (locals 72 8 ltac:(lia) ltac:(lia) ltac:(lia)) as r72.
 pose proof (munch_refl W m) as mu. pose proof (wmono_refl psegsAUS m) as mono.
 unfold DefHeaderReportLoadA.loaded_fields,DefHeaderReportLoadA.spill,DefHeaderAbsentA.returned,DefHeaderScalarA.saved,DefHeaderByteDriverA.saved_mark in *.
 unfold note_fields,DefHeaderReportNoteA.start,DefHeaderReportNoteA.returned,DefHeaderReportNoteA.format_address in next. unfold W in *. fold sp in pin,mark,next |- *. fold rewind in mark,next |- *.
 change (rw_cells psegsAUS m (sp+ -16) [C8 old]) in cell.
 change (rng R (sp+ -16) 8) in zone.
 change (munch [(sp+ -16,sp+ -16+8)] m m) in mu.
 assert (write_align:(sp+ -16) mod 8=0) by (Z.div_mod_to_equations;lia).
 do 4 zstep.
 lazymatch goal with |- evtFA _ _ _ (MS _ _ _ _ _ ?mx _) =>
 assert (keep:forall off w,0<=off<=112 -> rw_cells psegsAUS m (sp+off) [C8 w] -> rw_cells psegsAUS mx (sp+off) [C8 w])
 by (intros off w b h;eapply rw_cells_transport;[exact h|eassumption|eassumption|cbn [disjoint_from];intuition lia])
 end.
 first [pose proof (keep 88 _ ltac:(lia) pin) as vm|idtac].
 first [pose proof (keep 72 _ ltac:(lia) mark) as saved_rw|idtac].
 do 3 zstep. apply next;eassumption.
Qed.
Lemma enter :
 16<=sp -> sp+120<2^64 -> sp mod 8=0 -> mem_inv psegsAUS m ->
 rw_cells psegsAUS m (sp-16) [C8 old] -> rng R (sp-16) 8 ->
 DefHeaderScalarA.saved F m -> DefHeaderByteDriverA.saved_mark F r m ->
 (forall off n,0<=off -> 0<=n -> off+n<=120 -> rng R (sp+off) n) ->
 (forall mx,munch W m mx -> wmono psegsAUS m mx -> mem_inv psegsAUS mx ->
    rw_cells psegsAUS mx (sp-16) [C8(wz code)] -> evtFA psegsAUS R Q (note mx)) ->
 evtFA psegsAUS R Q (DefHeaderReportLoadA.loaded F FB m hb crc low code t0 t1 t2 a7 t3 t4 t5 t6 fr fc).
Proof. exact (enter_fields 0 0 0 0). Qed.
End Spill.
