(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DefHeaderCloseA InflateResetRegionA CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA LibRepAP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA ZdDeflRepA A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require deflateReset_siteSA_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From Stdlib Require Import Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Definition statics_kept {rc:runConstT} (m mx:mem) :=
  forall a, A_DSLC_LO<=a<A_DSLC_HI ->
    mx (Mem.wa a)=m (Mem.wa a) /\
    (wview psegsAUS m (Mem.wa a)<>None -> wview psegsAUS mx (Mem.wa a)<>None).

Section Return.
Context {rc:runConstT}.
Variables (F:actxA) (R:footprint) (d:DS) (s:PStateA) (m mx:mem) (c:vmc) (la lb:list(aptrA*Z*Z)) (er:word)
 (HA:Z->option Z) (i:N) (hn pv sp:Z) (z:zstrm) (st st':deflate_state).
Let e x:= {|h_kind:=DslZlib.K_DEF;h_p:=Some (ZO_def z x);h_n:=hn|}.
Let next:=sd_h d (set_nthN i (d_h d) (e st')).
Let lm:=LibRepA.bmapA (d_blocks d) lb.
Let X a:=LibRepA.fp_strmA pv a \/ LibRepA.fp_blksA lm (LibRepA.def_blksA st) a.
Let client a:=AMalloc_iface.aclient_addr (AMalloc_iface.aci AI) (LBa F la lb) sp a.
Hypotheses (site:actx_siteA F)(slo:ac_lo F<=sp)(shi:sp<=ac_sp F)
 (specific:MemInvAo (LibRepFullA.librepFullAH HA) HP AI F R d s m c la lb er)(di:dinv d)(bound:(i<16)%N)
 (slot:nthN i (d_h d) h_empty=e st)(ptr:nthN i (pws c) 0=pv)
 (room:ac_lo F+4096<=sp)
 (writes:munch (ZdDeflRepA.blk_ivlsA lm (LibRepA.def_blksA st)++[(ac_lo F+4096,sp)]) m mx)
 (writable:wmono psegsAUS m mx)
 (valid:mem_inv psegsAUS mx)(rt:RtCellsA.rt_cellsA mx)
 (sr:ZdRepA.srep_defA mx lm HA pv z st')(same:LibRepA.def_blksA st'=LibRepA.def_blksA st)
 (ok:LibRepA.zt_slot_okA (d_t d) (e st')).
Definition returned : Prop := MemInvAc (LibRepFullA.librepFullAH HA) HP AI F R next s mx c /\ dinv next /\ presFA AI F (winVA F) m mx /\
 (forall a,sp<=a<2^47 -> mx (Mem.wa a)=m (Mem.wa a) /\ (wview psegsAUS m (Mem.wa a)<>None -> wview psegsAUS mx (Mem.wa a)<>None)).

Lemma refile_with_statics : returned /\ statics_kept m mx.

Proof.
 pose proof specific as (v & rel & wf & chain & sc & hp0 & lib & ef & rest).
 assert (ordinary:MemInvAo LR HP AI F R d s m c la lb er)
 by exact (conj v (conj rel (conj wf (conj chain (conj sc (conj hp0 (conj (ex_intro _ HA lib) (conj ef rest)))))))).
 assert (zp:forall a,0<=a<2^64 -> client a -> ~X a -> mx (Mem.wa a)=m (Mem.wa a) /\ (wview psegsAUS m (Mem.wa a)<>None -> wview psegsAUS mx (Mem.wa a)<>None)).
 { intros a range cl out.
   apply (deflateReset_siteSA_proof.client_keepDR F R (psa_m s) la lb m mx lm (LibRepA.def_blksA st) pv (ac_lo F+4096) sp hp0 site eq_refl room).
   - intros w exterior;apply writes. exact (proj2 exterior).
   - exact writable.
   - exact range.
   - exact cl.
   - intro inside;apply out;now left.
   - intro inside;apply out;now right. }
 assert (heap:AMalloc_iface.AHEAP AI (ac_L F) R (psa_m s) (LBa F la lb) mx).
 { eapply AMalloc_iface.AI_frame;[exact hp0|exact writes|exact writable|].
   apply Forall_app;split.
   - apply deflateReset_siteSA_proof.blk_ivlsDR.
     intros n b id addr. cbn [fst snd]. unfold AMalloc_iface.aclient_range;right;left.
     exists (to_ablock b);split.
     + apply In_LBa_l,in_or_app;right;apply in_or_app;right;exact (LibRepAP.bmapA_In _ _ _ _ addr).
     + destruct b as [[p a] k];unfold ab3_addr,ab3_size;cbn;lia.
   - constructor;[|constructor]. cbn [fst snd]. unfold AMalloc_iface.aclient_range,AMalloc_iface.aclient_app_range.
     left;left. pose proof site as (s32 & lo & depth & max & ceiling & _). pose proof (@ATOP_lo rc). pose proof (@ATOP_hi rc). unfold ARM_STACK_A in *;lia. }
 pose proof lib as (_ & (_ & slots) & _). pose proof (slots (N.to_nat i) ltac:(lia)) as rec.
 rewrite <-!nthN_nth,slot,ptr in rec. destruct rec as (_ & _ & (bi & member & base & size) & _).
 assert (keep:forall a, A_DSLC_LO<=a<A_DSLC_HI -> mx (Mem.wa a)=m (Mem.wa a)).
 { intros a rng. assert (row:exists iv,In iv (AMalloc_iface.aci AI) /\ fst iv<=A_DSLC_LO /\ A_DSLC_HI<=snd iv) by CoreCallsAU.operation_cell.
   destruct row as (iv & memberiv & low & high). eapply (InflateResetRegionA.image_keep F R s m mx la lb d pv sp [] (LibRepA.def_blksA st) bi hp0 member base size zp iv a memberiv);lia. }
 assert (ef':aef_cells psegsAUS PAEF_BLOCK PAEF_EXT mx (sd_blocks d (d_blocks d))).
 { destruct ef as (q1 & q2 & q3 & bytes & l & q4). split;[|split;[|split;[|exists bytes;split;[exact l|]]]].
   all: eapply LibRepAP.rw_cells_keepA;first [exact q1|exact q2|exact q3|exact q4|intros a range at_cell;apply keep;unfold PAEF_BLOCK,PAEF_EXT,A_DSLC_LO,A_DSLC_HI in *;cbn [cells_size csize] in at_cell;lia]. }
 assert (layout:Permutation (LibRepA.def_blksA st) ([]++LibRepA.def_blksA st')) by (cbn;now rewrite same).
 assert (stk:Frame.stk psegsAUS mx (ac_lo F) sp).
 { pose proof specific as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & original & _).
   eapply A_dkitF.stk_wmonoA;[exact (proj1 (Frame.stk_split psegsAUS m (ac_lo F) sp (ac_sp F) original ltac:(lia)))| |exact writable].
   pose proof site as (_ & low & _);pose proof (@ATOP_lo rc);unfold ATOP_MIN,ARM_STACK_A in *;lia. }
 pose proof (DefHeaderCloseA.close_valid F R R d s s m mx c la lb er HA i z z st st' hn pv sp [] site slo shi ordinary di lib bound slot ptr
    (fun _ x=>False_rect _ x) layout sr (AFpZone.fpk_refl _ _) heap eq_refl ef' valid rt stk zp ok) as out.
 change (sd_blocks d (LibRepA.bremsA [] (d_blocks d))) with (sd_blocks d (d_blocks d)) in out.
 replace (sd_blocks d (d_blocks d)) with d in out by (destruct d;reflexivity). split;[exact out|].
 intros a range. exact (conj (keep a range) (writable (Mem.wa a))).
Qed.

Definition refile := proj1 refile_with_statics.
End Return.
