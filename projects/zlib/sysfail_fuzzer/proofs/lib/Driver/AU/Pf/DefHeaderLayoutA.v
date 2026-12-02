(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require HeaderCellsA DefHeaderRecordA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Definition layout text time xf os extra len name comment crc :=
 HeaderCellsA.header_cells (mkGZH text time xf os None len 0 None 0 None 0 crc 0) extra name comment.
Lemma finish text time xf os extra name comment flag ex nm cm :
 layout (Z.b2z text) time (Z.of_N xf) (Z.of_N os) extra (match ex with |Some bs => zlength bs |None=>0 end) name comment (Z.b2z flag) =
 HeaderCellsA.header_cells (DefHeaderRecordA.Model.hdr_rec8 text time os xf flag ex nm cm) extra name comment.
Proof. destruct text,flag,ex;reflexivity. Qed.
Section Layout.
Context {rc:runConstT}.
Lemma initial m hb : rw_cells psegsAUS m hb [CB 80 (repeat (Z_to_bv 8 0) 80)] ->
 rw_cells psegsAUS m hb (layout 0 0 0 0 0 0 0 0 0).
Proof.
 intros zero. eapply InitMem.rw_cells_recast;[exact zero| | |reflexivity];[cbn;repeat split;reflexivity|reflexivity].
Qed.
Lemma replace m mx W hb pre old rest next :
 let offset:=Z.of_nat(cells_size pre) in let size:=Z.of_nat(cells_size old) in
 cells_size next=cells_size old -> rw_cells psegsAUS m hb (pre++old++rest) ->
 munch W m mx -> wmono psegsAUS m mx -> rw_cells psegsAUS mx (hb+offset) next ->
 disjoint_from W hb offset -> disjoint_from W (hb+offset+size) (Z.of_nat(cells_size rest)) ->
 rw_cells psegsAUS mx hb (pre++next++rest).
Proof.
 intros off size same original writes mono update left right.
 destruct (proj1 (Startup_kit.rw_cells_app psegsAUS _ _ _ _) original) as (before & tail).
 destruct (proj1 (Startup_kit.rw_cells_app psegsAUS _ _ _ _) tail) as (_ & after).
 apply Startup_kit.rw_cells_app. split;[eapply rw_cells_transport;[exact before|exact writes|exact mono|exact left]|].
 apply Startup_kit.rw_cells_app. split;[exact update|]. rewrite same.
 eapply rw_cells_transport;[exact after|exact writes|exact mono|exact right].
Qed.
End Layout.
