(* SPDX-License-Identifier: MIT *)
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipMessageA GzipQueryViewA StructuredLayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ser_gz_raw_SU.
Definition start n:=[71]++ser_u32 (bv_swrap 32 (n mod 2^64+0)).
Definition values n eof tell err :=
 ((((((start n ++ser_u32 eof)++ser_u32 (Z.shiftr (bv_signed(wz eof)) 31))++ser_u32 (bv_swrap 32 (bv_unsigned(wz tell)+0)))++
 ser_u32 (Z.shiftr (bv_signed(wz tell)) 32))++ser_u32 (bv_swrap 32 (bv_unsigned(wz err))))++ser_u32 (Z.shiftr (bv_signed(wz(bv_swrap 32 (bv_unsigned(wz err))))) 31)).
Lemma model t n g p text : 0<p -> gz_ranges g -> GzqS.gz_valid g=true -> GzqS.gz_msgstr g=Some text ->
 let eof:=gzeof_val p (gz_mode g) (gz_past g) in let tell:=gztell_val p (gz_mode g) (gz_past g) (gz_pos g) (gz_skip g) in
 values n eof tell (gz_err g) ++ ser_str (Some text)=ZSerS.ser_gzS t n g.
Proof.
 intros POS RG VAL EQ eof tell. assert (PZ:(p=?0)=false) by (apply Z.eqb_neq;lia).
 pose proof (GzBytesS.gz_ranges_posbound g RG) as ((SK0 & PH0) & PB). pose proof (proj1 RG) as HV. unfold gz_u32 in HV.
 pose proof (proj1(proj2 RG)) as PG. unfold gz_s64 in PG. unfold GzStateS.GZ_OFF_MAX in PB.
 assert (EE:eof=GzqS.gzeof_m g) by (unfold eof,gzeof_val,GzqS.gzeof_m;rewrite PZ;reflexivity).
 assert (TE:tell=GzqS.gztell_m g).
 { unfold tell,gztell_val,GzqS.gztell_m;rewrite PZ. change (gz_mode_ok (gz_mode g)) with (GzqS.gz_valid g).
   rewrite VAL. cbn [negb]. rewrite ser_gz_siteSU_proof.gz_s64_id;[reflexivity|]. destruct (gz_past g=?0);lia. }
 assert (PA:gz_s32(gz_past g)) by (unfold gz_ranges in RG;tauto).
 assert (ER:gz_s32(gz_err g)) by (unfold gz_ranges in RG;tauto).
 assert (EO:gz_s32 eof) by (unfold gz_s32,eof,gzeof_val;repeat match goal with |- context[if ?b then _ else _]=>destruct b end;first[exact PA|lia]).
 pose proof (ser_gz_raw_SU.gz_stream_eq [] n eof tell (gz_err g) (Some text) EO ER) as X.
 unfold ZSerS.ser_gzS,GzqS.gz_errnum. rewrite VAL,EQ,<-EE,<-TE. unfold values,start.
 change (bv_unsigned (wz tell)) with (tell mod 2^64) at 1. rewrite <-(Z.land_ones n 64),<-(Z.land_ones tell 64) by lia. exact X.
Qed.
