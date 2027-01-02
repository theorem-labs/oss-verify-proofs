(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipQuery Require InspectAsan.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipObjectA GzipStageA GzipSerializerStepsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzqLeaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzHandleSA GzqStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import SysStep.
Local Open Scope Z_scope.
Section Calls.
Context {rc:runConstT}.
Variables (F:actxA)(K:spconstSA)(SPE:Z)(R:footprint)(st:AsanCtrl.astate)(LB live:list ABase.ablock)(m0:mem)(sav:list cell)(fk loc sp:Z).
Hypotheses (CTX:spctx_okSA F K SPE)(FP:fpA F R)(BK:EntryKitA.lb_ablk LB)(SAV:Z.of_nat(cells_size sav)=104).
Let body:=B.state F R st LB live m0 sav fk loc sp.
Let S:=G.slot F. Let q:=shadow_of loc. Let qs:=shadow_of S. Let rsp:=ac_sp F-160.
Hypotheses (GE:L.geometry F loc sp)(RF:rng R loc 192)(RQ:rng R q 24)(RS:rng R rsp 160).
Local Ltac number:=unfold qs,q,rsp,S in *;L.numeric GE.
Local Ltac apart:=cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];repeat split;try exact I;number.
Local Ltac regions:=repeat (apply Forall_cons;[unfold W.region;cbn [fst snd];number|]);apply Forall_nil.
Local Ltac temp data width a H := let v:=fresh "value" in let C:=fresh "cell" in
  let bs:=fresh "bytes" in let A:=fresh "available" in
  destruct (SerializerLocalsA.data F K SPE R st LB live m0 sav fk loc sp CTX _ _ H a width) as [bs A];[cbn;number|];
  destruct (data _ _ _ A) as [v C];clear bs A.
Local Ltac shade at_ H := let v:=fresh "shadow" in let C:=fresh "byte" in
  destruct (SerializerLocalsA.shade F K SPE R st LB live m0 sav fk loc sp CTX _ _ H at_) as [v C];[number|].
Hypotheses (H0:AMalloc_iface.AHEAP AI (ac_L F) R st LB m0)(RT:RtCellsA.rt_cellsA m0).
Let prime:=wz 1099511628211.
Let stage:=GzipStageA.stage F R st LB live m0 sav fk loc sp.
Variables (g:gzst)(p ma:Z)(fr:bvmap 5 word)(fc:bv 32).
Let mode:=gz_mode g. Let past:=gz_past g. Let pos:=gz_pos g. Let skip:=gz_skip g. Let err:=gz_err g.
Let ptr:=gzerror_ret AddrAS.d_gzlib____str__1 AddrAS.d_gzlib____str__2 p mode err ma.
Hypotheses (PEND:p+248<=ac_lo F)(POS:0<p)(VAL:GzqS.gz_valid g=true).
Hypothesis VIEW:forall bs m,body bs m->GzipObjectA.view R m p g ma /\ (p+248<=loc+96 \/ loc+100<=p).
Lemma eof Q old bs m (ra gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s8 s9 t3 t4 t5 t6:word) :
 stage old bs m -> (forall m' y1 y2 y3,stage old bs m' -> evtF psegsAS R Q (MS (mkR (wz(addr!(AddrAS.f_dsl_serialize+0x9bc))) (wz sp) gp (wz RATP_A) t0 t1 t2 (wz(ac_sp F)) (wz rsp) (wz (gzeof_val p mode past)) y1 y2 y3 a4 a5 a6 a7 (wz fk) (wz S) (wz p) s5 (wz(loc+96)) (wz SHB) s8 s9 (wz q) (wz loc) t3 t4 t5 t6) fr (wz(addr!(AddrAS.f_dsl_serialize+0x9bc))) fc None m' (seg_rom psegsAS))) ->
 evtF psegsAS R Q (MS (mkR ra (wz sp) gp (wz RATP_A) t0 t1 t2 (wz(ac_sp F)) (wz rsp) a0 a1 a2 a3 a4 a5 a6 a7 (wz fk) (wz S) (wz p) s5 (wz(loc+96)) (wz SHB) s8 s9 (wz q) (wz loc) t3 t4 t5 t6) fr (wz(addr!(AddrAS.f_dsl_serialize+0x9b4))) fc None m (seg_rom psegsAS)).
Proof.
 intros ST0 CONT. pose proof ST0 as [B0 [SH LOCAL]]. pose proof B0 as [[PL HA KP WM MI ST CZ UZ REC WR TA SV] _ _ _].
 destruct (VIEW bs m B0) as [[E T ERR BL RF0] AP]. pose proof (B.runtime F R st LB live m0 sav fk loc sp m bs H0 RT B0) as [BASE _].
 pose proof FP as (RST & _ & RI & _). pose proof (proj1 CTX) as (_ & LOW & _).
 pose proof (ASpKitFSA.spctx_s1SA F K SPE CTX) as (SE & _). pose proof (ASpKitFSA.al_top_speSA F K SPE CTX) as AT.
 pose proof (D.physical F K SPE LB live fk loc sp CTX PL) as (_ & _ & _ & _ & _ & _ & HI & _).
 pose proof (G.geometry F K SPE LB live fk loc sp CTX PL) as (L32 & S32 & LP & LH & ROOM & LS & _ & LAB).
 destruct (stk_split psegsAS m (ac_lo F) sp (ac_sp F) ST ltac:(number)) as [ST' _].
 eapply evtF_cut;[eapply GzipSerializerStepsA.eof|]. intros ms ->.
 eapply (InspectAsan.eof R Q p mode past (ac_lo F)); rewrite ?unsigned_lit by (number);try solve [eassumption|lia|eapply rng_sub;[exact RST|lia|destruct SE;lia]].
 - right. repeat first [assumption|solve [left;lia]|split].
 - intros m' y1 y2 y3 MU GR MI' ST2. rewrite ?unsigned_lit in MU by number. rewrite ret_pc_even by (vm_compute;easy);apply CONT.
   eapply (GzipStageA.carry F K SPE R st LB live m0 sav fk loc sp CTX BK SAV);[exact ST0|exact MU|exact GR|exact MI'|regions|apart|apart|apart|apart].
Qed.
Lemma tell Q old bs m (ra gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s8 s9 t3 t4 t5 t6:word) :
 stage old bs m -> (forall m' y1 y2 y3 y4,stage old bs m' -> evtF psegsAS R Q (MS (mkR (wz(addr!(AddrAS.f_dsl_serialize+0x9e0))) (wz sp) gp (wz RATP_A) t0 t1 t2 (wz(ac_sp F)) (wz rsp) (wz (gztell_val p mode past pos skip)) y1 y2 y3 y4 a5 a6 a7 (wz fk) (wz S) (wz p) s5 (wz(loc+96)) (wz SHB) s8 s9 (wz q) (wz loc) t3 t4 t5 t6) fr (wz(addr!(AddrAS.f_dsl_serialize+0x9e0))) fc None m' (seg_rom psegsAS))) ->
 evtF psegsAS R Q (MS (mkR ra (wz sp) gp (wz RATP_A) t0 t1 t2 (wz(ac_sp F)) (wz rsp) a0 a1 a2 a3 a4 a5 a6 a7 (wz fk) (wz S) (wz p) s5 (wz(loc+96)) (wz SHB) s8 s9 (wz q) (wz loc) t3 t4 t5 t6) fr (wz(addr!(AddrAS.f_dsl_serialize+0x9d8))) fc None m (seg_rom psegsAS)).
Proof.
 intros ST0 CONT. pose proof ST0 as [B0 [SH LOCAL]]. pose proof B0 as [[PL HA KP WM MI ST CZ UZ REC WR TA SV] _ _ _].
 destruct (VIEW bs m B0) as [[E T ERR BL RF0] AP]. pose proof (B.runtime F R st LB live m0 sav fk loc sp m bs H0 RT B0) as [BASE _].
 pose proof FP as (RST & _ & RI & _). pose proof (proj1 CTX) as (_ & LOW & _).
 pose proof (ASpKitFSA.spctx_s1SA F K SPE CTX) as (SE & _). pose proof (ASpKitFSA.al_top_speSA F K SPE CTX) as AT.
 pose proof (D.physical F K SPE LB live fk loc sp CTX PL) as (_ & _ & _ & _ & _ & _ & HI & _).
 pose proof (G.geometry F K SPE LB live fk loc sp CTX PL) as (L32 & S32 & LP & LH & ROOM & LS & _ & LAB).
 destruct (stk_split psegsAS m (ac_lo F) sp (ac_sp F) ST ltac:(number)) as [ST' _].
 eapply evtF_cut;[eapply GzipSerializerStepsA.tell|]. intros ms ->.
 eapply (InspectAsan.tell R Q p mode past pos skip (ac_lo F)); rewrite ?unsigned_lit by (number);try solve [eassumption|lia|eapply rng_sub;[exact RST|lia|destruct SE;lia]].
 - right. repeat first [assumption|solve [left;lia]|split].
 - intros m' y1 y2 y3 y4 MU GR MI' ST2. rewrite ?unsigned_lit in MU by number. rewrite ret_pc_even by (vm_compute;easy);apply CONT.
   eapply (GzipStageA.carry F K SPE R st LB live m0 sav fk loc sp CTX BK SAV);[exact ST0|exact MU|exact GR|exact MI'|regions|apart|apart|apart|apart].
Qed.
Lemma error Q old bs m (ra gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s8 s9 t3 t4 t5 t6:word) :
 stage old bs m -> (forall m' y1 y2 y3 y4 y5 y6,stage err bs m' -> evtF psegsAS R Q (MS (mkR (wz(addr!(AddrAS.f_dsl_serialize+0xa08))) (wz sp) gp (wz RATP_A) t0 t1 t2 (wz(ac_sp F)) (wz rsp) (wz ptr) y1 y2 y3 y4 y5 y6 a7 (wz fk) (wz S) (wz p) s5 (wz(loc+96)) (wz SHB) s8 s9 (wz q) (wz loc) t3 t4 t5 t6) fr (wz(addr!(AddrAS.f_dsl_serialize+0xa08))) fc None m' (seg_rom psegsAS))) ->
 evtF psegsAS R Q (MS (mkR ra (wz sp) gp (wz RATP_A) t0 t1 t2 (wz(ac_sp F)) (wz rsp) a0 a1 a2 a3 a4 a5 a6 a7 (wz fk) (wz S) (wz p) s5 (wz(loc+96)) (wz SHB) s8 s9 (wz q) (wz loc) t3 t4 t5 t6) fr (wz(addr!(AddrAS.f_dsl_serialize+0x9fc))) fc None m (seg_rom psegsAS)).
Proof.
 intros ST0 CONT. pose proof ST0 as [B0 [SH LOCAL]]. pose proof B0 as [[PL HA KP WM MI ST CZ UZ REC WR TA SV] _ _ _].
 destruct (VIEW bs m B0) as [[E T ERR BL RF0] AP]. pose proof (B.runtime F R st LB live m0 sav fk loc sp m bs H0 RT B0) as [BASE _].
 pose proof FP as (RST & _ & RI & _). pose proof (proj1 CTX) as (_ & LOW & _).
 pose proof (ASpKitFSA.spctx_s1SA F K SPE CTX) as (SE & _). pose proof (ASpKitFSA.al_top_speSA F K SPE CTX) as AT.
 pose proof (D.physical F K SPE LB live fk loc sp CTX PL) as (_ & _ & _ & _ & _ & _ & HI & _).
 pose proof (G.geometry F K SPE LB live fk loc sp CTX PL) as (L32 & S32 & LP & LH & ROOM & LS & _ & LAB).
 destruct (stk_split psegsAS m (ac_lo F) sp (ac_sp F) ST ltac:(number)) as [ST' _].
 eapply evtF_cut;[eapply GzipSerializerStepsA.error|]. intros ms ->.
 eapply (InspectAsan.error R Q p (loc+96) mode err ma (ac_lo F)); rewrite ?unsigned_lit by (number);try solve [eassumption|lia|eapply rng_sub;[exact RST|lia|destruct SE;lia]].
 - right. repeat first [assumption|solve [left;lia]|split].
 - right. assert (NS:nshz (loc+96) 4=1%nat) by (unfold nshz;rewrite !Z.shiftr_div_pow2 by lia;change (2^3) with 8;replace ((loc+96+4-1)/8 - (loc+96)/8+1) with 1 by (Z.div_mod_to_equations;lia);reflexivity).
   assert (QS:shadow_of(loc+96)=q+12) by (unfold q;rewrite !ShzArithA.shadow_of_div;Z.div_mod_to_equations;lia).
   split;[number|]. split;[number|]. split;[eexists;exact LOCAL|]. split.
   + exists 4. split;[right;split;[lia|Z.div_mod_to_equations;lia]|]. unfold shz_bytes;rewrite NS,QS. exact (rw_cells_bytes_at _ _ _ _ SH).
   + split;[unfold amem_rng;destruct LAB as [[L H]|[[L H]|[L H]]];unfold ABase.ablk,ABase.AIMG_HI,ABase.KLS in *;pose proof (@ATOP_lo rc);unfold HIGHMEM_LO,SHB;lia|].
     split;[eapply rng_sub;[exact RF|number|number]|]. split;[rewrite NS,QS;eapply rng_sub;[exact RQ|number|number]|].
     split;[lia|]. destruct (L.base_apart _ _ _ GE);[left|right];number.
 - intros m' y1 y2 y3 y4 y5 y6 NO. unfold gzerror_stores in NO. change (gz_mode_ok mode) with (GzqS.gz_valid g) in NO.
   rewrite VAL,(proj2(Z.eqb_neq p 0) ltac:(lia)),(proj2(Z.eqb_neq (loc+96) 0) ltac:(lia)) in NO. discriminate.
 - intros m' y1 y2 y3 y4 y5 y6 YES CELL MU GR MI' ST2. rewrite ?unsigned_lit in MU by number. rewrite ret_pc_even by (vm_compute;easy);apply CONT. split.
   + eapply (StructuredStateA.same F K SPE R st LB live m0 sav fk loc sp CTX BK SAV);[exact B0|exact MU|exact GR|exact MI'|regions|apart|apart].
   + split;[eapply ASpPresSA.rw_cells_munchD;[exact SH|exact MU|apart]|exact CELL].
Qed.
End Calls.
