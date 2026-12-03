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
Record view R m p g ma := {
 eof:gzeof_cells psegsAS m p (gz_mode g) (gz_past g);
 tell:gztell_cells psegsAS m p (gz_mode g) (gz_past g) (gz_pos g) (gz_skip g);
 error_cell:gzerror_cells psegsAS m p (gz_mode g) (gz_err g) ma;
 block:gz_blkA m p;
 reads:gz_fpA R p;
}.
Section Model.
Context {rc:runConstT}.
Variables (F:actxA)(K:spconstSA)(SPE:Z)(R:footprint)(d:DS)(st:PStateA)(m0:mem)(c:vmc)(LA LBL:list (AsanCtrl.aptr*Z*Z)%type)(errv:word).
Hypotheses (CTX:spctx_okSA F K SPE)(FP:fpA F R)(MO:MemInvAo LR HP AI F R d st m0 c LA LBL errv).
Let LB:=LBa F LA LBL.
Variables (live:list ABase.ablock)(sav:list cell)(fk loc sp:Z).
Let body:=B.state F R (psa_m st) LB live m0 sav fk loc sp.
Variables (i:N)(g:gzst).
Let p:=nthN i (pws c) 0.
Let bm:=LibBlkMapA.bmapA (d_blocks d) LBL.
Let ptr ma:=gzerror_ret OOM EMPTY p (gz_mode g)(gz_err g) ma.
Lemma observe : (i<16)%N -> h_p(nthN i (d_h d) h_empty)=Some(ZO_gz g) ->
 exists ma, GzqS.gz_valid g=true /\ 0<p /\ p+248<=ac_lo F /\ gz_ranges g /\
 forall s m,body s m -> view R m p g ma /\ (p+248<=loc+96 \/ loc+100<=p) /\
 (exists str,GzqS.gz_msgstr g=Some str /\ MessageStringA.string_data R m (ptr ma) str).
Proof.
 intros HI OBJ. pose proof MO as (_ & _ & _ & _ & _ & H0 & LR0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & [GLOB _] & _).
 pose proof (SerializerRepresentationA.lr_slotx_lawSA_ok ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA m0 d (pws c) LA LBL LR0) as [X _].
 destruct (X i g HI OBJ) as [GR _]. fold p bm in GR.
 assert (INC:forall b id a k,bm b=Some(id,a,k)->In (ABase.HB id a k) LB).
 { intros b id a k KEY. unfold LB,LBa. apply in_or_app;left. change (In (to_ablock (id,a,k)) (map to_ablock (ac_lb F++LA++LBL))).
   apply in_map. apply in_or_app;right;apply in_or_app;right. eapply LibBlkMapA.bmapA_In;exact KEY. }
 pose proof GR as (pa & ma0 & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pd1 & pd2 & zr1 & zr2 & SELF & _ & _ & _ & _ & _ & RG & _ & _ & MODES & _ & BLK).
 destruct SELF as ([[id a] k] & KEY & BASE & SIZE). change (a=p) in BASE;subst a. change (248<=k) in SIZE.
 pose proof (INC _ _ _ _ KEY) as INB. pose proof (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ H0 INB) as (IL & _ & PL).
 change (AddrAS.img_hi<=p) in IL. change (p+k<=ATOP) in PL. pose proof(proj1 CTX) as (_ & GE & _).
 assert (P0:0<p) by lia.
 assert (PF:gz_fpA R p).
 { destruct (GzCallInstSA.gzc_aheap_fp_lawA AI _ _ _ _ _ (id,p,k) H0 INB) as [RD SH].
   change (rng R p k) in RD. change (rng R (shadow_of p)(Z.of_nat(nshz p k))) in SH.
   split;eapply rng_sub;[exact RD|lia|lia|exact SH|lia|]. rewrite !ShzArithA.nshz_val by lia.
   assert ((p+248-1)/8<=(p+k-1)/8) by (apply Z.div_le_mono;lia). lia. }
 assert (VAL:GzqS.gz_valid g=true) by (unfold GzqS.gz_valid;destruct MODES as [->| ->];reflexivity).
 pose proof (GzipViewCellsA.gzrep_gztell_cellsSA _ _ m0 bm p g GR P0) as T0.
 destruct (GzipViewCellsA.gzrep_gzerror_cellsSA _ _ m0 bm p g GR P0) as (ma & MSG & E0).
 assert (MR:0<=ma<2^64).
 { pose proof MSG as M. unfold GzStateA.msg_okA in M. destruct (gz_msg g) as [|b text];[subst ma;lia|].
   destruct M as (_ & ([[id1 a] n] & LK & EQ & N) & _). change (a=ma) in EQ;subst a.
   pose proof (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ H0 (INC _ _ _ _ LK)) as (A & SZ & H).
   change (AddrAS.img_hi<=ma) in A. change (0<=n) in SZ. change (ma+n<=ATOP) in H. pose proof (@ATOP_hi rc);lia. }
 specialize (E0 MR). exists ma;split;[exact VAL|]. split;[exact P0|]. split;[lia|]. split;[exact RG|].
 intros s m B0. pose proof B0 as [[PLACE HA KP WM MI ST CZ UZ REC WR TA SV] _ _ _].
 pose proof (ObjectMemoryA.membership F R (psa_m st) LB live m0 sav fk loc sp s m B0 _ INB) as IN1.
 destruct (GzipQueryViewA.queries F LB m0 m p (gz_mode g) (gz_past g) (gz_pos g) (gz_skip g) (gz_err g) ma id k INB SIZE T0 E0 KP) as (E & T & ERR).
 split.
 - constructor;[exact E|exact T|exact ERR| |exact PF]. destruct BLK as [P8 [_ AR]].
   eapply GzipQueryViewA.block;[exact HA|exact IN1|exact P8|exact SIZE|exact AR].
 - split.
   + destruct PLACE as [(_ & -> & -> & ->)|(-> & _ & _ & _ & _ & _ & _ & ->)].
     * left. pose proof (proj1 CTX) as (_ & _ & ROOM & _). unfold ARM_STACK_A in ROOM;lia.
     * pose proof (AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ (ABase.HB id p k) (G.block loc) HA IN1 (or_introl eq_refl) ltac:(discriminate)) as DJ.
       change (p+k<=loc \/ loc+256<=p) in DJ. lia.
   + eapply GzipMessageA.text;[exact CTX|exact FP|exact INC|exact VAL|exact P0|exact RG|exact MSG|exact GLOB|exact B0].
Qed.
End Model.
