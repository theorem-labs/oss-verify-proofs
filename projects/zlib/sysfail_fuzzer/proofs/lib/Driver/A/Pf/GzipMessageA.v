(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SnapshotContextA SerializerLayoutA.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require ObjectMemoryA StringCharactersA MessageStringA GzipViewCellsA SerializerRepresentationA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStateA GzCallInstSA GzRepsCA ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzqLeaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqS GzBytesS GzBoundS LibBlkMapA ZSerS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require ZiRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ser_gz_siteSU_proof.
Module B:=SerializerBodyA.
#[local] Abbreviation OOM:=AddrAS.d_gzlib____str__1.
#[local] Abbreviation EMPTY:=AddrAS.d_gzlib____str__2.
Section Facts.
Context {rc:runConstT}.
Variables (F:actxA)(K:spconstSA)(SPE:Z)(R:footprint)(st:AsanCtrl.astate)(LB live:list ABase.ablock)(m0:mem)(sav:list cell)(fk loc sp:Z).
Hypotheses (CTX:spctx_okSA F K SPE)(FP:fpA F R).
Let body:=B.state F R st LB live m0 sav fk loc sp.
Variables (bm:N->option (AsanCtrl.aptr*Z*Z)%type)(g:gzst)(p ma:Z).
Hypothesis INC:forall b id a k,bm b=Some(id,a,k)->In (ABase.HB id a k) LB.
Hypotheses (VALID:GzqS.gz_valid g=true)(POS:0<p)(RG:gz_ranges g)(MSG:GzStateA.msg_okA m0 bm g ma)(GLOB:GlobShzA.glob_shz_tabA m0).
Let ptr:=gzerror_ret OOM EMPTY p (gz_mode g) (gz_err g) ma.
Lemma text s m : body s m -> exists str, GzqS.gz_msgstr g=Some str /\ MessageStringA.string_data R m ptr str.
Proof.
 intro B0. pose proof B0 as [[PL HA KP WM MI ST CZ UZ REC WR TA SV] _ _ _].
 pose proof (ObjectMemoryA.globals F K SPE R st LB live m0 sav fk loc sp CTX s m GLOB B0) as GS.
 pose proof FP as (_ & _ & IMG & IMGSH & _).
 unfold ptr,gzerror_ret,GzqS.gz_msgstr. rewrite VALID. change (gz_mode_ok (gz_mode g)) with (GzqS.gz_valid g). rewrite VALID,(proj2(Z.eqb_neq p 0) ltac:(lia)). cbn [negb]. change Z_MEM_ERROR with (-4).
 destruct (Z.eqb_spec (gz_err g) (-4)) as [E|NE].
 - exists GzqS.gz_oom_bytes. split;[reflexivity|]. eapply MessageStringA.static_string;[exact MessageStringA.oom_static|vm_compute;repeat constructor;discriminate|exact MI|exact GS|exact IMG|exact IMGSH].
 - pose proof (GzBytesS.gz_bytes_ok_msg g (GzBytesS.gz_ranges_bytes g RG)) as BY. unfold GzBytesS.msg_bytes_ok in BY.
   unfold GzStateA.msg_okA in MSG. destruct (gz_msg g) as [|b text] eqn:EM.
   + subst ma. exists []. split;[reflexivity|]. eapply MessageStringA.static_string;[exact MessageStringA.empty_static|constructor|exact MI|exact GS|exact IMG|exact IMGSH].
   + destruct MSG as (_ & ([[id a] k] & KEY & BASE & SIZE) & BS & _). change (a=ma) in BASE. subst a.
     change (Z.of_nat(length text)+1<=k) in SIZE. pose proof (INC _ _ _ _ KEY) as IN0.
     pose proof (ObjectMemoryA.membership F R st LB live m0 sav fk loc sp s m B0 _ IN0) as IN1.
     pose proof (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA IN1) as (P0 & _). change (AddrAS.img_hi<=ma) in P0.
     rewrite (proj2(Z.eqb_neq ma 0) ltac:(lia)). exists text. split;[reflexivity|].
     apply (MessageStringA.heap_string (ac_L F) R st live m id ma k text);[exact HA|exact IN1|exact SIZE| | |exact BY].
     * pose proof (rw_cells_bytes_at _ _ _ _ BS) as BA. cbn [cells_bytes cbytes] in BA. rewrite app_nil_r in BA. unfold GzStateP.zbytes in BA;rewrite map_app in BA.
       eapply A_serKeptA.ser_keep_bytesA;[exact BA|exact KP|]. intros j J; eapply (A_serKeptA.ser_kept_blk LB (G.dict F) (ABase.HB id ma k));[exact IN0|].
       cbn [ABase.ab_addr ABase.ab_size]. rewrite length_app,length_map in J;cbn [length] in J;lia.
     * eapply A_serKeptA.ser_heap_shzA;[exact HA|exact IN1|unfold zlength;lia|unfold zlength;lia|unfold zlength;lia].
Qed.
End Facts.
