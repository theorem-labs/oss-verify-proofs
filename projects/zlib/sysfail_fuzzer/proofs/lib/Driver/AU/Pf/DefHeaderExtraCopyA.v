(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BufferNativeCopyAU PlanMemoryAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require BlkFactsKA A_zallocA ShadowKitA StreamAreaA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module Native:=BufferNativeCopyAU. Module Slice:=PlanMemoryAU.
Section Copy.
Context {rc:runConstT}.
Variables (F:actxA)(R:footprint)(d:DS)(s:PStateA)(m:mem)(c:vmc)(p:aptrA)(a:Z)(la lb:list(aptrA*Z*Z))(er:word)(lit:list Z).
Let n:=zlength lit. Let fresh:=(p,a,16+n). Let head:=fresh::la.
Lemma apart b : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI (ac_L F) R (psa_m s) (LBa F head lb) m -> In b (ac_lb F++la++lb) ->
 a+(16+n)<=ab3_addr b \/ ab3_addr b+ab3_size b<=a.
Proof.
 intros heap kept. assert (others:In (to_ablock b) (map to_ablock (ac_lb F)++map to_ablock (la++lb))) by (rewrite <-map_app;now apply in_map).
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ heap) as nd.
 unfold LBa,head in nd. rewrite map_app in nd. cbn [app map] in nd. rewrite <-app_assoc in nd.
 assert (ne:to_ablock fresh<>to_ablock b).
 { intros E. apply (List.NoDup_remove_2 (map to_ablock (ac_lb F)) (map to_ablock (la++lb)++ac_fk F) (to_ablock fresh));[exact nd|].
   rewrite E,app_assoc;apply in_or_app;now left. }
 assert (new:In (to_ablock fresh) (LBa F head lb)) by (apply In_LBa_l,in_or_app;right;now left).
 assert (old:In (to_ablock b) (LBa F head lb)) by (apply In_LBa_l,in_or_app;apply in_app_or in kept as [l|r];[now left|right;now right]).
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ heap new old ne) as sep. destruct b as [[q base] count];exact sep.
Qed.
Variables (src off sp:Z)(junk:list byte)(ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)
 (fr:bvmap 5 word)(fc:bv 32)(rho:mem -> DS -> list Z -> list(aptrA*Z*Z) -> list(aptrA*Z*Z) -> Prop).
Lemma call : actx_siteA F -> fpA F R -> ac_lo F+4096<=sp<=ac_sp F-32 -> ac_sp F-ARM_STACK_A+4096<=sp -> 0<n ->
 MemInvAo rho HP AI F R d s m c head lb er -> src=mv_prog c+off -> 0<=off -> off+n<=zlength(d_prog d) ->
 to_bytes lit=firstn (length lit) (skipn (Z.to_nat off) (to_bytes(d_prog d))) -> rw_cells psegsAUS m (a+16) [CB (length lit) junk] ->
 ExecF.evtF psegsAUS R (Native.result ra (wz sp) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc m (ac_lo F) sp (a+16) (length lit) (to_bytes lit))
 (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz(a+16)) (wz src) (wz n) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
 fr (wz AddrAUS.f___asan_memcpy) fc None m (seg_rom psegsAUS)).
Proof.
 intros site fp sp_ok band positive inv -> off0 fits slice old.
 pose proof site as (_ & low & depth & height & ceiling & _ & inbuf & atop & _). pose proof (@ATOP_lo rc) as floor. pose proof (@ATOP_hi rc) as limit.
 pose proof inv as (_ & (pay & _) & _ & _ & _ & heap & _ & _ & _ & prog & _ & start & mid & last & _ & _ & mi & stack & _ & rt & shadow & _).
 rewrite pay. assert (data:bytes_at psegsAUS m (ac_pay F+off) (to_bytes lit)).
 { rewrite slice. apply Slice.bytes_at_firstn28A. pose proof (Slice.bytes_at_skipn28A m (ac_pay F) (to_bytes(d_prog d)) (Z.to_nat off) prog) as kept.
   unfold n,zlength in fits,positive. unfold to_bytes in kept;rewrite length_map in kept. replace (Z.of_nat (Nat.min (Z.to_nat off) (length (d_prog d)))) with off in kept by lia;exact kept. }
 assert (member:In (to_ablock fresh) (LBa F head lb)) by (apply In_LBa_l,in_or_app;right;now left).
 assert (ib:In (ac_buf F) (ac_lb F++la++lb)) by (apply in_or_app;now left).
 assert (blk:In (ac_buf F) (ac_lb F++head++lb)) by (apply in_or_app;now left).
 pose proof (apart _ heap ib) as distance. pose proof (In_LBa_l _ _ _ _ blk) as original.
 pose proof (blkA_range AI _ _ _ _ _ _ _ _ heap blk) as (range & _ & below_src).
 destruct (ac_buf F) as [[q base] sz]. cbn [ab3_addr ab3_size fst snd] in start,last,distance,below_src.
 change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk base (base+sz)) in range. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ range) as (_ & base0 & _).
 assert (slice_bounds:base<=ac_pay F+off /\ ac_pay F+off+n<=base+sz) by (unfold zlength in *;lia).
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.BlkFactsKA.blk_factsK AI _ _ _ _ _ q base sz (ac_pay F+off) n heap original ltac:(lia) ltac:(lia) positive) as (szs & aws & rs & ws).
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.BlkFactsKA.blk_factsK AI _ _ _ _ _ p a (16+n) (a+16) n heap member ltac:(lia) ltac:(lia) positive) as (szd & awd & rd & wd).
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.StreamAreaA.payload_geometry F R s m p a la lb n positive heap) as (_ & qp & _ & _ & img & below & _).
 pose proof fp as (rstk & _ & rimg & _). unfold n,zlength in *.
 assert (sh:stk_shz0 psegsAUS m sp 4096).
 { unfold stk_shz0 in *. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub psegsAUS m (ac_sp F-ARM_STACK_A) ARM_STACK_A);[| | | | |exact shadow];unfold ARM_STACK_A in *;lia. }
 eapply Native.copy;first [exact data|exact szs|exact szd|exact aws|exact awd|exact rs|exact rd|exact ws|exact wd|exact rt|exact mi|exact sh|exact rimg|exact old|apply length_map|reflexivity|idtac].
 - eapply (proj1 (stk_split psegsAUS m (ac_lo F) sp (ac_sp F) stack ltac:(lia))).
 - lia.
 - lia.
 - lia.
 - lia.
 - lia.
 - lia.
 - lia.
 - unfold HIGHMEM_LO;lia.
 - lia.
 - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.stk_mapped;[exact stack|lia|lia|lia].
 - left;lia.
 - left;lia.
 - eapply ExecF.rng_sub';[exact rstk|lia].
Qed.
End Copy.
