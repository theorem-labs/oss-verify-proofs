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
  Lemma block : forall m p id k,
    AMalloc_iface.AHEAP AI (ac_L F) R st live m -> In (ABase.HB id p k) live -> p mod 8 = 0 -> 248 <= k -> amem_rng p 248 ->
    gz_blkA m p.
  Proof.
    intros m p id k HA B P8 PK A. pose proof (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA B) as (P0 & _).
    change (AddrAS.img_hi <= p) in P0.
    pose proof (A_serKeptA.ser_heap_shzA AI (ac_L F) R st live m id p k p 248 HA B ltac:(lia) ltac:(lia) ltac:(lia)) as (r & RL & RD).
    unfold shz_last_ok in RL. assert (Z : r = 0) by (destruct RL as [->|NZ]; [reflexivity|Z.div_mod_to_equations; lia]).
    subst r. split; [exact P8|]. split; [|exact A]. unfold shz0,shz_bytes in *. rewrite (nshz_248 p ltac:(lia) P8) in *. exact RD.
  Qed.

  Lemma queries : forall m m' p mode past pos skip err msg0 id k,
    In (ABase.HB id p k) LB -> 248 <= k ->
    gztell_cells psegsAS m p mode past pos skip -> gzerror_cells psegsAS m p mode err msg0 ->
    A_serKeptA.ser_keepA LB (G.dict F) m m' ->
    gzeof_cells psegsAS m' p mode past /\ gztell_cells psegsAS m' p mode past pos skip /\ gzerror_cells psegsAS m' p mode err msg0.
  Proof.
    intros m m' p mode past pos skip err msg0 id k B SZ (P0 & P1 & MO & PA & PO & SK & CP & CM & CA & CS)
      (_ & _ & _ & ER & MR & _ & CE & CG) KP.
    assert (X : forall a cs, rw_cells psegsAS m a cs -> p <= a -> a+Z.of_nat (cells_size cs) <= p+248 -> rw_cells psegsAS m' a cs).
    { intros a cs C A E. eapply A_serKeptA.ser_keep_cellsA; [exact C|exact KP|]. intros x Hx.
      eapply (A_serKeptA.ser_kept_blk LB (G.dict F) (ABase.HB id p k)); [exact B|cbn [ABase.ab_addr ABase.ab_size]; lia]. }
    unfold gzeof_cells,gztell_cells,gzerror_cells. repeat first [assumption|solve [eapply X; [eassumption|lia|cbn;lia]]|split].
  Qed.

End Facts.
