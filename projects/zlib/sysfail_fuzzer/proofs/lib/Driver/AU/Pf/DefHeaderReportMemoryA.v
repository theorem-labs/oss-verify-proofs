(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require HeaderHeapA HeaderRangesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA LibRepAP ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require deflateReset_siteSA_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdDeflRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Local Lemma outside_append (W U:list(Z*Z)) x : outside W x -> outside U x -> outside (W++U) x.
Proof. induction W as [|[a z] rest IH];cbn [app outside];intuition. Qed.
Section Header.
Context {rc:runConstT}.
Variables (G:actxA)(R:footprint)(s:PStateA)(m mx:mem)(key:aptrA)(hb:Z)(tail lb:list(aptrA*Z*Z)).
Variables (d:DS)(ids:list N)(sp:Z).
Let b:=(key,hb-16,96). Let la:=b::tail.
Let lm:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (d_blocks d) lb.
Let blocks:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdDeflRepA.blk_ivlsA lm ids.
Hypotheses (site:actx_siteA G)(stack:ac_lo G+4096<=sp<=ac_sp G)
 (heap:AMalloc_iface.AHEAP AI (ac_L G) R (psa_m s) (LBa G la lb) m)
 (writes:munch (blocks++[(ac_lo G+4096,sp)]) m mx)(mono:wmono psegsAUS m mx).
Lemma after_heap : AMalloc_iface.AHEAP AI (ac_L G) R (psa_m s) (LBa G la lb) mx.
Proof.
 eapply AMalloc_iface.AI_frame;[exact heap|exact writes|exact mono|]. apply Forall_app;split.
 - apply deflateReset_siteSA_proof.blk_ivlsDR. intros n b' id addr.
   cbn [fst snd]. unfold AMalloc_iface.aclient_range;right;left. exists (to_ablock b');split.
   + apply In_LBa_l,in_or_app;right;apply in_or_app;right;exact (LibRepAP.bmapA_In _ _ _ _ addr).
   + destruct b' as [[p a] k];unfold ab3_addr,ab3_size;cbn;lia.
 - constructor;[|constructor]. cbn [fst snd]. unfold AMalloc_iface.aclient_range,AMalloc_iface.aclient_app_range.
   left;left. pose proof site as (s32 & lo & depth & max & ceiling & _). pose proof (@ATOP_lo rc). pose proof (@ATOP_hi rc). unfold ARM_STACK_A in *;lia.
Qed.
Lemma header cs : Z.of_nat(cells_size cs)<=80 -> rw_cells psegsAUS m hb cs -> rw_cells psegsAUS mx hb cs.
Proof.
 intros size previous. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep;[exact previous|].
 pose proof (HeaderHeapA.geometry G R s m key hb [] tail lb heap) as (positive & upper & _).
 pose proof (@ATOP_hi rc) as ceiling. pose proof site as (_ & bottom & depth & _).
 intros x inside. assert (bounds:0<=x<2^64) by (unfold ATOP_MAX in *;lia).
 assert (flat:AMalloc_iface.AHEAP AI (ac_L G) R (psa_m s) (LBa G ([b]++(tail++lb)) []) m).
 { unfold LBa. rewrite app_nil_r. exact heap. }
 assert (outside_blocks:forall ns, outside (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdDeflRepA.blk_ivlsA lm ns) x).
 { intro ns. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdDeflRepA.blk_ivlsA.
   induction ns as [|id rest IH];[exact I|]. cbn [flat_map].
   destruct (lm id) as [[[p a] n]|] eqn:addr;[|exact IH]. cbn [app outside fst snd].
   assert (member:In (p,a,n) (tail++lb)) by (apply in_or_app;right;apply (LibRepAP.bmapA_In _ _ _ _ addr)).
   pose proof (HeaderRangesA.pre_old_apartA G R s [b] (tail++lb) [] m b (p,a,n) flat (or_introl eq_refl) member) as away.
   change (hb-16+96<=a \/ a+n<=hb-16) in away. split;[lia|exact IH]. }
 split;[|apply mono]. unfold mrd. rewrite writes;[reflexivity|].
 rewrite Mem.wa_unsigned by exact bounds. apply outside_append;[apply outside_blocks|].
 cbn [outside]. unfold ARM_STACK_A in depth. intuition lia.
Qed.
End Header.

Section Fields.
Context {rc:runConstT}.
Variables (G:actxA)(R:footprint)(s:PStateA)(m:mem)(key:aptrA)(hb:Z)(tail lb:list(aptrA*Z*Z)).
Hypothesis heap : AMalloc_iface.AHEAP AI (ac_L G) R (psa_m s) (LBa G ((key,hb-16,96)::tail) lb) m.
Lemma readable off size : 0<=off -> 0<size -> off+size<=80 ->
 let ptr:=hb+off in let sh:=shadow_of ptr in
 0<hb /\ hb+80<=ATOP /\ hb mod 8=0 /\ 0<=sh<2^64 /\
 ov_read_bytes psegsAUS m (wa sh) 1=Some [Z_to_bv 8 0] /\ rng R sh 1 /\ rng R ptr size.
Proof.
 intros lo used endp ptr sh.
 pose proof (HeaderHeapA.geometry G R s m key hb [] tail lb heap) as (pos & top & align & zero & low & high & _ & _ & data & shadow).
 assert (inside:shadow_of hb<=sh<shadow_of hb+10) by (unfold sh,ptr;rewrite !shadow_of_div;Z.div_mod_to_equations;lia).
 pose proof (ShadowKitA.shz0_sub psegsAUS m hb 80 ptr 1 ltac:(lia) ltac:(unfold ptr;lia) ltac:(lia) ltac:(unfold ptr;lia) ltac:(lia) zero) as one.
 unfold shz0 in one. replace (nshz ptr 1) with 1%nat in one by (unfold nshz;replace (ptr+1-1) with ptr by lia;rewrite Z.sub_diag;reflexivity).
 pose proof (u8ro_read psegsAUS m (shadow_of ptr) [Z_to_bv 8 0] 0 (Z_to_bv 8 0) (wa sh) one eq_refl ltac:(lia) ltac:(rewrite Z.add_0_r;reflexivity)) as val.
 split;[exact pos|]. split;[exact top|]. split;[exact align|]. split;[lia|]. split;[exact val|]. split;
 [eapply ExecF.rng_sub';[exact shadow|lia]|eapply ExecF.rng_sub';[exact data|unfold ptr;lia]].
Qed.
End Fields.
