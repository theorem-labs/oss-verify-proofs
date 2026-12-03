(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateHeaderFieldsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A18_wkit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateHeaderFieldsAU HeaderHeapA HeaderCellsA DriverAstrInflateHeaderScopeAU HeaderSpecAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Section Physical.
Context {rc:runConstT}.
Lemma stored F FB R (d:DS) s mx sv slot hn z st pv hb pe pn pc me mn mc :
 actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME ->
 DriverAstrInflateHeaderFieldsAU.filled F FB R d s mx sv slot hn z st pv hb pe pn pc me mn mc ->
 rw_cells psegsAUS mx hb (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderCellsA.h18A_hcells pe me pn mn pc mc).
Proof.
 intros ctx top (m & ez & nz & cz & start & _ & _ & _ & mu & mono & _ & c1 & c3 & c4 & c5 & c7 & c8 & _).
 destruct start as (c & p & pre & tail & lb & er & w72 & before & grants & zero & opened & rest).
 pose proof opened as (_ & _ & _ & _ & _ & heap & _).
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderHeapA.geometry _ _ _ _ _ _ _ _ _ heap) as (pos & bound & _).
 pose proof ctx as (_ & floor & depth & _). unfold ARM_STACK_A,SAU_DS_FRAME in *.
 assert (raw:rw_cells psegsAUS m hb [CB 80 (DriverAstrInflateHeaderFieldsAU.zeros 80)]).
 { pose proof (zero p (hb-16) 96 ltac:(apply in_or_app;right;now left)) as raw.
   replace (hb-16+16) with hb in raw by lia;exact raw. }
 pose proof (DriverAstrInflateHeaderFieldsAU.unpack m hb raw) as fields.
 assert (c0:rw_cells psegsAUS mx hb [CB 24 (DriverAstrInflateHeaderFieldsAU.zeros 24)]).
 { replace hb with (hb+0) at 1 by lia. eapply rw_cells_transport;[exact (GzqRepCellsP.rw_cells_slice psegsAUS m hb _ 0 1 fields)|exact mu|exact mono|]. unfold DriverAstrInflateHeaderFieldsAU.writes;cbn [disjoint_from cells_size csize];repeat split; first [left;lia|right;lia|exact I]. }
 assert (c2:rw_cells psegsAUS mx (hb+32) [CB 4 (DriverAstrInflateHeaderFieldsAU.zeros 4)]).
 { eapply rw_cells_transport;[exact (GzqRepCellsP.rw_cells_slice psegsAUS m hb _ 2 1 fields)|exact mu|exact mono|]. unfold DriverAstrInflateHeaderFieldsAU.writes;cbn [disjoint_from cells_size csize];repeat split; first [left;lia|right;lia|exact I]. }
 assert (c6:rw_cells psegsAUS mx (hb+52) [CB 4 (DriverAstrInflateHeaderFieldsAU.zeros 4)]).
 { eapply rw_cells_transport;[exact (GzqRepCellsP.rw_cells_slice psegsAUS m hb _ 6 1 fields)|exact mu|exact mono|]. unfold DriverAstrInflateHeaderFieldsAU.writes;cbn [disjoint_from cells_size csize];repeat split; first [left;lia|right;lia|exact I]. }
 assert (c9:rw_cells psegsAUS mx (hb+68) [CB 12 (DriverAstrInflateHeaderFieldsAU.zeros 12)]).
 { eapply rw_cells_transport;[exact (GzqRepCellsP.rw_cells_slice psegsAUS m hb _ 9 1 fields)|exact mu|exact mono|]. unfold DriverAstrInflateHeaderFieldsAU.writes;cbn [disjoint_from cells_size csize];repeat split; first [left;lia|right;lia|exact I]. }
 apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderCellsA.h18A_fill_postA.
 apply (proj2 (Startup_kit.rw_cells_app psegsAUS mx hb [CB 24 (DriverAstrInflateHeaderFieldsAU.zeros 24)] [C8(wz pe);CB 4 (DriverAstrInflateHeaderFieldsAU.zeros 4);C4(wz me);C8(wz pn);C4(wz mn);CB 4 (DriverAstrInflateHeaderFieldsAU.zeros 4);C8(wz pc);C4(wz mc);CB 12 (DriverAstrInflateHeaderFieldsAU.zeros 12)])). split;[exact c0|].
 replace (hb+Z.of_nat(cells_size [CB 24 (DriverAstrInflateHeaderFieldsAU.zeros 24)])) with (hb+24) by (cbn;lia).
 apply (proj2 (Startup_kit.rw_cells_app psegsAUS mx (hb+24) [C8(wz pe)] [CB 4 (DriverAstrInflateHeaderFieldsAU.zeros 4);C4(wz me);C8(wz pn);C4(wz mn);CB 4 (DriverAstrInflateHeaderFieldsAU.zeros 4);C8(wz pc);C4(wz mc);CB 12 (DriverAstrInflateHeaderFieldsAU.zeros 12)])). split;[exact c1|].
 replace ((hb+24)+Z.of_nat(cells_size [C8(wz pe)])) with (hb+32) by (cbn;lia).
 apply (proj2 (Startup_kit.rw_cells_app psegsAUS mx (hb+32) [CB 4 (DriverAstrInflateHeaderFieldsAU.zeros 4)] [C4(wz me);C8(wz pn);C4(wz mn);CB 4 (DriverAstrInflateHeaderFieldsAU.zeros 4);C8(wz pc);C4(wz mc);CB 12 (DriverAstrInflateHeaderFieldsAU.zeros 12)])). split;[exact c2|].
 replace ((hb+32)+Z.of_nat(cells_size [CB 4 (DriverAstrInflateHeaderFieldsAU.zeros 4)])) with (hb+36) by (cbn;lia).
 apply (proj2 (Startup_kit.rw_cells_app psegsAUS mx (hb+36) [C4(wz me)] [C8(wz pn);C4(wz mn);CB 4 (DriverAstrInflateHeaderFieldsAU.zeros 4);C8(wz pc);C4(wz mc);CB 12 (DriverAstrInflateHeaderFieldsAU.zeros 12)])). split;[exact c3|].
 replace ((hb+36)+Z.of_nat(cells_size [C4(wz me)])) with (hb+40) by (cbn;lia).
 apply (proj2 (Startup_kit.rw_cells_app psegsAUS mx (hb+40) [C8(wz pn)] [C4(wz mn);CB 4 (DriverAstrInflateHeaderFieldsAU.zeros 4);C8(wz pc);C4(wz mc);CB 12 (DriverAstrInflateHeaderFieldsAU.zeros 12)])). split;[exact c4|].
 replace ((hb+40)+Z.of_nat(cells_size [C8(wz pn)])) with (hb+48) by (cbn;lia).
 apply (proj2 (Startup_kit.rw_cells_app psegsAUS mx (hb+48) [C4(wz mn)] [CB 4 (DriverAstrInflateHeaderFieldsAU.zeros 4);C8(wz pc);C4(wz mc);CB 12 (DriverAstrInflateHeaderFieldsAU.zeros 12)])). split;[exact c5|].
 replace ((hb+48)+Z.of_nat(cells_size [C4(wz mn)])) with (hb+52) by (cbn;lia).
 apply (proj2 (Startup_kit.rw_cells_app psegsAUS mx (hb+52) [CB 4 (DriverAstrInflateHeaderFieldsAU.zeros 4)] [C8(wz pc);C4(wz mc);CB 12 (DriverAstrInflateHeaderFieldsAU.zeros 12)])). split;[exact c6|].
 replace ((hb+52)+Z.of_nat(cells_size [CB 4 (DriverAstrInflateHeaderFieldsAU.zeros 4)])) with (hb+56) by (cbn;lia).
 apply (proj2 (Startup_kit.rw_cells_app psegsAUS mx (hb+56) [C8(wz pc)] [C4(wz mc);CB 12 (DriverAstrInflateHeaderFieldsAU.zeros 12)])). split;[exact c7|].
 replace ((hb+56)+Z.of_nat(cells_size [C8(wz pc)])) with (hb+64) by (cbn;lia).
 apply (proj2 (Startup_kit.rw_cells_app psegsAUS mx (hb+64) [C4(wz mc)] [CB 12 (DriverAstrInflateHeaderFieldsAU.zeros 12)])). split;[exact c8|].
 replace ((hb+64)+Z.of_nat(cells_size [C4(wz mc)])) with (hb+68) by (cbn;lia).
 exact c9.
Qed.
End Physical.
