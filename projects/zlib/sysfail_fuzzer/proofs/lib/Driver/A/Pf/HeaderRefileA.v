(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require InflateResetCloseA InflateResetRegionA CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA LibRepAP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require ZiRepA A_ighStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From Stdlib Require Import Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations. Local Open Scope Z_scope.
Lemma done_unchanged : forall (m m' : mem) hpd (dn : word) a,
  rw_cells psegsAS m (hpd + 72) [C4 dn] -> rw_cells psegsAS m' (hpd + 72) [C4 dn] -> AddrAS.img_hi <= hpd ->
  hpd + 72 <= a -> a < hpd + 76 ->
  m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegsAS m (Mem.wa a) <> None -> wview psegsAS m' (Mem.wa a) <> None).
Proof.
  intros m m' hpd dn a ((WF & (A0 & A1 & B)) & _) ((WF' & (_ & _ & B')) & (_ & _ & W')) HI L1 L2.
  rewrite (Cells.cells_bytes_length _ WF) in A1, B. rewrite (Cells.cells_bytes_length _ WF') in B'.
  cbn [Cells.cells_size Cells.csize] in A1, W'.
  set (i := Z.to_nat (a - (hpd + 72))).
  assert (Hi : (i < Cells.cells_size [C4 dn])%nat) by (cbn [Cells.cells_size Cells.csize]; unfold i; lia).
  assert (Ea : hpd + 72 + Z.of_nat i = a) by (unfold i; lia).
  specialize (B i Hi). specialize (B' i Hi). rewrite Ea in B, B'.
  assert (SR : seg_rom psegsAS (Mem.wa a) = None).
  { apply ref_seg_rom_none. rewrite Mem.wa_unsigned by lia. right. lia. }
  unfold Mem.mrd in B, B'. rewrite SR in B, B'.
  split.
  - destruct (m (Mem.wa a)) as [b|], (m' (Mem.wa a)) as [b'|]; congruence.
  - intros _. specialize (W' (a - (hpd + 72)) ltac:(lia)). replace (hpd + 72 + (a - (hpd + 72))) with a in W' by lia.
    exact W'.
Qed.
Section Return.
Context {rc:runConstT}.
Variables (F:actxA) (R:footprint) (d:DS) (s:PStateA) (m mx:mem) (c:vmc) (la lb:list(aptrA*Z*Z)) (er:word)
 (HA:Z->option Z) (i:N) (hn pv hb sp:Z) (z:zstrm) (st st':inflate_state).
Let e x:= {|h_kind:=DslZlib.K_INF;h_p:=Some (ZO_inf z x);h_n:=hn|}.
Let next:=sd_h d (set_nthN i (d_h d) (e st')).
Let lm:=LibRepA.bmapA (d_blocks d) lb.
Let X a:=LibRepA.fp_strmA pv a \/ LibRepA.fp_blksA lm (LibRepA.inf_blksA st) a.
Let client a:=AMalloc_iface.aclient_addr (AMalloc_iface.aci AI) (LBa F la lb) sp a.
Hypotheses (site:actx_siteA F)(slo:ac_lo F<=sp)(shi:sp<=ac_sp F)
 (specific:MemInvAo (LibRepFullA.librepFullAH HA) HP AI F R d s m c la lb er)(di:dinv d)(bound:(i<16)%N)
 (slot:nthN i (d_h d) h_empty=e st)(ptr:nthN i (pws c) 0=pv)
 (himg:AddrAS.img_hi<=hb)(old:rw_cells psegsAS m (hb+72) [C4(wz 0)])(current:rw_cells psegsAS mx (hb+72) [C4(wz 0)])
 (region:forall a,0<=a<2^64 -> client a -> ~A_ighStmt.ighX lm pv st hb a -> mx (Mem.wa a)=m (Mem.wa a) /\ (wview psegsAS m (Mem.wa a)<>None -> wview psegsAS mx (Mem.wa a)<>None))
 (heap:AMalloc_iface.AHEAP AI (ac_L F) R (psa_m s) (LBa F la lb) mx)
 (valid:mem_inv psegsAS mx)(rt:RtCellsA.rt_cellsA mx)(stk:Frame.stk psegsAS mx (ac_lo F) sp)
 (sr:ZiRepA.srep_infA mx lm HA pv z st')(same:LibRepA.inf_blksA st'=LibRepA.inf_blksA st)
 (ok:LibRepA.zt_slot_okA (d_t d) (e st')).
Lemma refile : MemInvAc (LibRepFullA.librepFullAH HA) HP AI F R next s mx c /\ dinv next /\ presFA AI F (winVA F) m mx /\
 (forall a,sp<=a<2^47 -> mx (Mem.wa a)=m (Mem.wa a) /\ (wview psegsAS m (Mem.wa a)<>None -> wview psegsAS mx (Mem.wa a)<>None)).
Proof.
 pose proof specific as (v & rel & wf & chain & sc & hp0 & lib & ef & rest).
 assert (ordinary:MemInvAo LR HP AI F R d s m c la lb er)
 by exact (conj v (conj rel (conj wf (conj chain (conj sc (conj hp0 (conj (ex_intro _ HA lib) (conj ef rest)))))))).
 assert (zp:forall a,0<=a<2^64 -> client a -> ~X a -> mx (Mem.wa a)=m (Mem.wa a) /\ (wview psegsAS m (Mem.wa a)<>None -> wview psegsAS mx (Mem.wa a)<>None)).
 { intros a range cl out. destruct (Z_lt_dec a (hb+72));[apply region;unfold A_ighStmt.ighX,X in *;intuition lia|].
   destruct (Z_lt_dec a (hb+76));[eapply done_unchanged;first [exact old|exact current|exact himg|lia]|].
   apply region;unfold A_ighStmt.ighX,X in *;intuition lia. }
 pose proof lib as (_ & (_ & slots) & _). pose proof (slots (N.to_nat i) ltac:(lia)) as rec.
 rewrite <-!nthN_nth,slot,ptr in rec. destruct rec as (_ & _ & (bi & member & base & size) & _).
 assert (keep:forall a, A_DSLC_LO<=a<A_DSLC_HI -> mx (Mem.wa a)=m (Mem.wa a)).
 { intros a rng. assert (row:exists iv,In iv (AMalloc_iface.aci AI) /\ fst iv<=A_DSLC_LO /\ A_DSLC_HI<=snd iv) by CoreCallsA.operation_cell.
   destruct row as (iv & memberiv & low & high). eapply (InflateResetRegionA.image_keep F R s m mx la lb d pv sp [] (LibRepA.inf_blksA st) bi hp0 member base size zp iv a memberiv);lia. }
 assert (ef':aef_cells psegsAS PAEF_BLOCK PAEF_EXT mx (sd_blocks d (d_blocks d))).
 { destruct ef as (q1 & q2 & q3 & bytes & l & q4). split;[|split;[|split;[|exists bytes;split;[exact l|]]]].
   all: eapply LibRepAP.rw_cells_keepA;first [exact q1|exact q2|exact q3|exact q4|intros a range at_cell;apply keep;unfold PAEF_BLOCK,PAEF_EXT,A_DSLC_LO,A_DSLC_HI in *;cbn [cells_size csize] in at_cell;lia]. }
 assert (layout:Permutation (LibRepA.inf_blksA st) ([]++LibRepA.inf_blksA st')) by (cbn;now rewrite same).
 pose proof (InflateResetCloseA.close_valid F R R d s s m mx c la lb er HA i z z st st' hn pv sp [] site slo shi ordinary di lib bound slot ptr
    (fun _ x=>False_rect _ x) layout sr (AFpZone.fpk_refl _ _) heap eq_refl ef' valid rt stk zp ok) as out.
 change (sd_blocks d (LibRepA.bremsA [] (d_blocks d))) with (sd_blocks d (d_blocks d)) in out.
 replace (sd_blocks d (d_blocks d)) with d in out by (destruct d;reflexivity). exact out.
Qed.
End Return.
