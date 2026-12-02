(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Strings.String.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateGz GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require PushModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require A10_topTA.
Module Arm:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.
Module D:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.
Module Notes:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.
Local Open Scope Z_scope. Local Open Scope dmd_scope.
#[local] Abbreviation DS:=(dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation MD10:=(MD PStateA AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Definition filed (slot:N) hn ds' zr (d:DS):=sd_h d (DslBytes.set_nthN slot (d_h d)
 {| DslState.h_kind:=DslZlib.K_DEF; DslState.h_p:=Some (DslZlibS.ZO_def (zr_strm zr) ds');DslState.h_n:=Z.lor hn 256 |}).
Definition status hn (bs:list Z) (cap fl:N) zr:=A10_topTA.dpush_lineA (DslZlib.WB_OF hn) (Arm.def_flushes fl)
 (zlength bs) (Z.of_N cap) (zr_rc zr) (zlength bs-zr_consumed zr).
Definition what:=DslBytes.s "def_push"%string.
Definition result zr:=if ((zr_rc zr=?Z_OK)||(zr_rc zr=?Z_STREAM_END))%bool then DslState.DSL_OK else DslState.DSL_LIBERR.
Section Report.
Context {rc:runConstT} (resv:list (Z*Z)).
Definition retain zr : MD10 Z := D.keepD (amallocD resv) afreeD DslZlib.K_ZBUF (zr_output zr) ;;; retD (result zr).
Definition message zr : MD10 Z := Arm.note_msg psa_so set_so_psa (zr_strm zr) ;;; retain zr.
Definition counters zr : MD10 Z := Arm.note_counters psa_so set_so_psa (zr_strm zr) ;;; message zr.
Definition output zr : MD10 Z := Notes.zreport psa_so set_so_psa what (zr_rc zr) (zr_output zr) ;;; counters zr.
Definition report hn bs cap fl zr : MD10 Z := Notes.znote psa_so set_so_psa (status hn bs cap fl zr) ;;; output zr.
Local Lemma header_bind id (k:GzHeader.gz_header->MD10 Z) d s :
 bindD (Arm.hd_get id) k d s=k (DslZlib.hd_lookup (DslZlibS.zt_heads (d_t d)) id) d s.
Proof. reflexivity. Qed.
Local Lemma store_bind slot hn ds' zr (k:unit->MD10 Z) d s :
 bindD (Arm.hstore slot DslZlib.K_DEF (DslZlibS.ZO_def (zr_strm zr) ds') (Z.lor hn DslZlib.DEF_USED)) k d s=k tt (filed slot hn ds' zr d) s.
Proof. reflexivity. Qed.
Theorem after_native slot hn z ds bs cap fl (d:DS) s ds' zr :
 DeflateGz.deflate_gm (DslZlib.hd_lookup (DslZlibS.zt_heads (d_t d)) (ds_gzhead ds)) ds (mkZCall bs (Z.of_N cap) z) (Arm.def_flushes fl)=(ds',zr) ->
 PushModel.after_operands resv slot hn z ds bs cap fl d s=report hn bs cap fl zr (filed slot hn ds' zr d) s.
Proof.
 intros call. unfold PushModel.after_operands. rewrite header_bind,call,store_bind. reflexivity.
Qed.
End Report.
