(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SnapshotContextA SerializerLayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SerializerBodyA SerializerWritesA SerializerRegionA SerializerRangesA SerializerOutputA SerializerPreparedA SerializerLocalsA SerializerWordA SerializerDigestA StructuredStateA StructuredLayoutA DescriptorQueryA DescriptorStepsA DescriptorInlineA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require EntryKitA A_serU32A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS TrampSysStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DescriptorStream ZSerS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp Require H_serbytes.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Opaque Z.to_nat.
Module B:=SerializerBodyA.
Module G:=SerializerRegionA.
Module W:=SerializerWritesA.
Module D:=SerializerRangesA.
Module L:=StructuredLayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DescriptorDataA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require StreamCleanA StreamLocalsA StringReadyA SerializerStringA StringCharactersA GzipSerializerStepsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require StreamStageA StreamViewA StreamSourceA StreamMessageA StreamFoldA StreamFieldA ObjectMemoryA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require RoLitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZApiMisc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_serKeptA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ser_gz_siteSU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import StreamFields.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_irwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require StreamAccessA StreamLocalsA SerializerJoinedA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Callee6a CalleeF6a Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_uwbodyFS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ShadowKitA ShzArithA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import SysStep.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require DGzA_B.
Section Output.
Context {rc:runConstT}.
Lemma local_slice RNG m f k v size : 0<f -> f mod 32=0 -> amem_rng f 192 -> 192<=size -> f+size<=2^60 ->
 rng RNG f 192 -> rng RNG (shadow_of f) 24 -> shw psegsAS m f size ->
 4<=k<=10 -> StreamLocalsA.cell4 m f k v -> A_irwStmt.slice_okIA RNG m (f+8*k) 4.
Proof.
 intros F0P F64 ABK SZ HI RFB RSF WR K [_ SH].
 assert (BY:bytes_at psegsAS m (shadow_of f+k) [Z_to_bv 8 4]) by exact (rw_cells_bytes_at _ _ _ _ SH).
    unfold A_irwStmt.slice_okIA. intros P n Q1 Q2 Q3.
    assert (SHP : shadow_of P = shadow_of f + k)
      by (rewrite !ShzArithA.shadow_of_div; clear - Q1 Q2 Q3 K F64 F0P; Z.div_mod_to_equations; lia).
    assert (N1 : nshz P n = 1%nat).
    { unfold nshz. replace (Z.shiftr (P + n - 1) 3 - Z.shiftr P 3 + 1) with 1; [reflexivity|].
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. clear - Q1 Q2 Q3 K F64 F0P. Z.div_mod_to_equations. lia. }
    split.
    { exists 4. split.
      - right. split; [lia|]. clear - Q1 Q2 Q3 K F64 F0P. Z.div_mod_to_equations. lia.
      - unfold shz_bytes. rewrite N1, SHP. cbn [Nat.pred repeat app]. exact BY. }
    split.
    { unfold Callee6a.asan_win. split.
      { unfold amem_rng in *;lia. }
      split;[lia|]. exists (64*(P/64)),(64*((P+n+63)/64)).
      split;[Z.div_mod_to_equations;lia|]. split;[Z.div_mod_to_equations;lia|].
      split;[Z.div_mod_to_equations;lia|]. split;[Z.div_mod_to_equations;lia|].
      change Segs6a.s6a_segs with psegsAS. eapply ShadowKitA.shw_sub;[| | | | |exact WR];
       clear -F64 F0P K Q1 Q2 Q3 SZ HI;Z.div_mod_to_equations;lia. }
    split; [eapply rng_sub; [exact RFB| lia| lia]|].
    unfold CalleeF6a.win_shad_rng, AsanEmbed.shad,
      AsanEmbed.ASHOFF.
    rewrite ShzArithA.shadow_of_div in RSF. unfold SHB in RSF.
    rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    eapply rng_sub; [exact RSF| |]; clear - Q1 Q2 Q3 K F64 F0P; Z.div_mod_to_equations; lia.
  Qed.


Lemma dictionary_slice RNG m : GlobShzA.glob_shz_tabA m ->
 rng RNG AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo) ->
 rng RNG (shadow_of AddrAS.img_lo)(shadow_of AddrAS.img_hi-shadow_of AddrAS.img_lo) ->
 A_irwStmt.slice_okIA RNG m AddrAS.d_ser_win 32768.
Proof.
 intros GS RI RS. assert (E:In(AddrAS.d_ser_win,32768) GlobShzA.ASAN_GLOBALS_A) by
   (unfold GlobShzA.ASAN_GLOBALS_A;repeat first [left;reflexivity|right]).
 destruct (GlobShzA.glob_okA m _ _ GS E ltac:(unfold GlobShzA.relro_globA;lia)) as [SH WIN].
 intros P n L H N. split;[eapply A_uwbodyFS.shz_sub;[exact SH|lia|lia|lia|lia]|].
 split;[eapply DGzA_B.asan_win_subD;[exact WIN|lia|lia|lia]|].
 split;[eapply rng_sub;[exact RI|lia|lia]|]. unfold CalleeF6a.win_shad_rng,AsanEmbed.shad,AsanEmbed.ASHOFF.
 rewrite !ShzArithA.shadow_of_div in RS;unfold SHB in RS. rewrite !Z.shiftr_div_pow2 by lia;change (2^3) with 8.
 eapply rng_sub;[exact RS| |];clear -L H N;Z.div_mod_to_equations;lia.
Qed.
Lemma cell F K SPE R st LB live m0 sav fk loc sp acc m k v : spctx_okSA F K SPE -> fpA F R ->
 B.state F R st LB live m0 sav fk loc sp acc m -> 4<=k<=10 -> StreamLocalsA.cell4 m loc k v -> A_irwStmt.slice_okIA R m (loc+8*k) 4.
Proof.
 intros CTX FP [[PL _ _ _ _ _ _ _ _ WR _ _] _ _ _] K0 C.
 destruct (G.geometry F K SPE LB live fk loc sp CTX PL) as (AL & _ & POS & HI & _ & _ & _ & BAND).
 destruct (D.ranges F K SPE LB live fk loc sp CTX PL R FP) as (RF & RQ & _).
 assert (BD:192<=SerializerJoinedA.frame_size fk<=256) by (unfold SerializerJoinedA.frame_size;destruct (fk=?0);lia).
 eapply (local_slice R m loc k v (SerializerJoinedA.frame_size fk));[exact POS|exact AL| |lia|lia|exact RF|exact RQ|exact WR|exact K0|exact C].
 destruct BAND as [[LO _]|BL];unfold amem_rng,ABase.ablk,ABase.AIMG_HI,ABase.KLS,SHB,HIGHMEM_LO in *;pose proof (@ATOP_lo rc);lia.
Qed.
Lemma separated F K SPE R st LA LBL live m0 sav fk loc sp acc m pv blocks ids :
 spctx_okSA F K SPE -> B.state F R st (LBa F LA LBL) live m0 sav fk loc sp acc m ->
 StreamViewA.obj_block (LBa F LA LBL) pv -> forall a,
 (AddrAS.d_ser_win<=a<AddrAS.d_ser_win+32768 \/ loc<=a<loc+192) ->
 ~ LibRepA.fp_strmA pv a /\ ~ LibRepA.fp_blksA (LibRepA.bmapA blocks LBL) ids a.
Proof.
 intros CTX B0 (id & addr & n & IN & P0 & PE) a RA.
 pose proof (ObjectMemoryA.membership F R st _ live m0 sav fk loc sp acc m B0) as INC. pose proof B0 as [[PL HEAP _ _ _ _ _ _ _ _ _ _] _ _ _].
 assert (D0:forall id b n,In (ABase.HB id b n) live -> ~(b<=a<b+n)).
 { intros v b k BK. pose proof (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HEAP BK) as (IMG & _ & TOP).
   change (AddrAS.img_hi<=b) in IMG. change (b+k<=ATOP) in TOP. pose proof (proj1 CTX) as (_ & LOW & ROOM & _).
   destruct PL as [(_ & E & _)|(-> & _ & _ & _ & _ & _ & _ & E)].
   - unfold ARM_STACK_A in ROOM;lia.
   - subst live. pose proof (AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ (G.block loc) (ABase.HB v b k) HEAP ltac:(left;reflexivity) BK ltac:(discriminate)) as DIS.
     change (loc+256<=b \/ b+k<=loc) in DIS;lia. }
 split.
 - unfold LibRepA.fp_strmA. pose proof (D0 _ _ _ (INC _ IN));lia.
 - intros (v & [[bid b] k] & _ & V & BND). apply (D0 bid b k).
   + apply (StreamAccessA.callbacks F live LA LBL blocks INC v (bid,b,k) V).
   + exact BND.
Qed.
End Output.
