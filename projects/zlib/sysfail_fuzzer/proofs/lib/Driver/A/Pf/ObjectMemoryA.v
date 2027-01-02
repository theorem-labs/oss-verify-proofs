(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SnapshotContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SerializerRegionA SerializerPreparedA SerializerBodyA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_serKeptA A_vnvA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA RtCellsHeapA GlobShzA CalleeI6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_uwbodyFS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS TrampSysStmtSA LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require STower.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Module G:=SerializerRegionA.
Section Memory.
Context {rc:runConstT}.
Variables (F:actxA)(K:spconstSA)(SPE:Z)(R:footprint)(st:AsanCtrl.astate)(LB live:list ABase.ablock)(m0:mem)(sav:list cell)(fk loc sp:Z).
Hypothesis CTX:spctx_okSA F K SPE.
Let body:=SerializerBodyA.state F R st LB live m0 sav fk loc sp.
Lemma membership s m : body s m -> incl LB live.
Proof.
 intros [[H _ _ _ _ _ _ _ _ _ _ _] _ _ _]. destruct H as [(_ & _ & _ & ->)|(_ & _ & _ & _ & _ & _ & _ & ->)];[apply incl_refl|apply incl_tl,incl_refl].
Qed.
Lemma globals s m : GlobShzA.glob_shz_tabA m0 -> body s m -> GlobShzA.glob_shz_tabA m.
Proof.
 intros (GL & W1 & W2 & W3) [[PL HA KP WM MI ST CZ UZ REC WR TA SV] _ _ _].
 pose proof (A_serKeptA.ser_keep_munchA _ _ _ _ KP) as MU. split.
 - apply Forall_forall; intros row IN. pose proof GlobShzA.asan_globals_rowsA as B.
   rewrite Forall_forall in GL,B. destruct (B _ IN) as (RL & RH & _ & N).
   destruct (GL _ IN) as [REL|Z0];[left;exact REL|right].
   eapply A_uwbodyFS.shz_munch;[lia|exact N|exact Z0|exact MU|].
   pose proof (proj1 CTX) as (SP32 & LO & ROOM & AB & AB47 & _ & _ & _ & FK & _).
   pose proof (@ATOP_lo rc). pose proof (@ATOP_hi rc).
   unfold G.dict,G.base,A_vnvA.vnv_entW,G.slot. cbn [app disjoint_from].
   rewrite ?ShzArithA.nshz_val by lia. pose proof (eq_refl:AddrAS.img_hi mod 8=0).
   unfold ABase.ablk,ABase.AIMG_HI,ABase.KLS,AFake_iface.FAKESZ,ARM_STACK_A,SA_TR_SER in *.
   rewrite !ShzArithA.shadow_of_div in *. unfold SHB in *. repeat split;try exact I;Z.div_mod_to_equations;lia.
 - split;[exact (wr_at_transport psegsAS m0 m _ _ W1 WM)|]. split;[exact (wr_at_transport psegsAS m0 m _ _ W2 WM)|exact (wr_at_transport psegsAS m0 m _ _ W3 WM)].
Qed.
End Memory.
