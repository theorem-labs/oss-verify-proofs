(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderHeldAU DriverAstrDefHeaderPayloadAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderHeldAU DriverAstrDefHeaderPayloadAU SAU_A54_cl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA ArmFrameKitSA AFpZoneSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DefHeaderModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAUx LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module M:=DefHeaderModel. Module P:= DriverAstrDefHeaderPayloadAU.
Definition frame FB (lo mid:list BvBase.byte) (sv:list word) := CB 96 lo::C8(wz FB)::CB 16 mid::map C8 sv.
Lemma frame_size FB lo mid sv : length sv=13%nat -> cells_size (frame FB lo mid sv)=224%nat.
Proof. intro len;do 13 (destruct sv as [|? sv];[discriminate len|]);destruct sv;[reflexivity|discriminate len]. Qed.
Section Keep.
Context {rc:runConstT}.
Variables (F:actxA)(FB:Z)(d0:DS)(m0:mem)(sv:list word)(r:M.ready)(pv:Z)(key:aptrA)(hb:Z)(before:DS)
 (pre la lb:list(aptrA*Z*Z))(er:word)(R:footprint)(s:PStateA)(d:DS)(c:vmc)(m:mem).
Let G:=arm_ctxA F FB. Let sp:=ac_s1 F. Let blocks:=pre++(key,hb-16,96)::la.
Variables (mx:mem).
Definition raw := forall x,0<=x<2^64 ->
 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAUx.in_ablk3 (ac_lb G++blocks++lb) x \/ A_DSLC_LO<=x<A_DSLC_HI \/
  (exists a,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAUx.in_ablk3 (ac_lb G++blocks++lb) a /\ x=shadow_of a)) ->
 mx (Mem.wa x)=m (Mem.wa x) /\ (wview psegsAUS m (Mem.wa x)<>None -> wview psegsAUS mx (Mem.wa x)<>None).

Lemma slots lo mid : length sv=13%nat -> dframeA F FB lo mid sv m -> dframeA F FB lo mid sv mx ->
 forall off w,0<=off<=112 -> rw_cells psegsAUS m (sp+off) [C8 w] -> rw_cells psegsAUS mx (sp+off) [C8 w].
Proof.
 intros len ((wf & _ & _ & bytes) & _) ((_ & _ & _ & bytes') & _ & _ & wr) off w limits cell.
 pose proof (cells_bytes_length _ wf) as count. pose proof (frame_size FB lo mid sv len) as size.
 change (cells_size (frame FB lo mid sv)) with (cells_size (CB 96 lo::C8(wz FB)::CB 16 mid::map C8 sv)) in size.
 eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep;[exact cell|].
 intros x bound. cbn [cells_size csize] in bound. set (i:=Z.to_nat(x-sp)).
 assert (index:x=sp+Z.of_nat i) by (unfold i;lia).
 assert (ix:(i<length(cells_bytes (frame FB lo mid sv)))%nat) by (unfold frame;unfold i;lia).
 specialize (bytes i ix). specialize (bytes' i ix). split.
 - rewrite index. exact (eq_trans bytes' (eq_sym bytes)).
 - intro previous. replace x with (ac_s1 F+(x-sp)) by (unfold sp;lia). apply wr;lia.
Qed.

Lemma baseline : raw -> LR m before (pws c) la lb -> arena_blocks_ofA before la -> LR mx before (pws c) la lb.
Proof.
 intros same old mapped.
 assert (visible:forall a,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAUx.in_ablk3 lb a \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAUx.in_ablk3 (lib_arenaA la) a ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAUx.in_ablk3 (ac_lb G++blocks++lb) a).
 { intros a [(b & member & inside)|(b & member & inside)];exists b;split;try exact inside;apply in_or_app;right;apply in_or_app.
   - now right.
   - left;unfold blocks;apply in_or_app;right;right;now apply In_lib_arenaA. }
 eapply (DriverAstrRepAU.frame);[exact old| |exact mapped].
 intros a range [o|[o|[o|(x & h & eq)]]];apply same;try exact range.
 - left;apply visible;now left.
 - left;apply visible;now right.
 - right;now left.
 - right;right;exists x;split;[now apply visible|exact eq].
Qed.

Lemma block_cells : raw -> forall b ptr cs,In b blocks -> ab3_addr b<=ptr ->
 ptr+Z.of_nat(cells_size cs)<=ab3_addr b+ab3_size b -> rw_cells psegsAUS m ptr cs -> rw_cells psegsAUS mx ptr cs.
Proof.
 intros same b ptr cs member low high data.
 pose proof (rw_cells_bound _ _ _ _ data) as bounds.
 eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep;[exact data|].
 intros x pos. assert (blk:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAUx.in_ablk3 (ac_lb G++blocks++lb) x).
 { exists b;split;[apply in_or_app;right;apply in_or_app;now left|lia]. }
 destruct (same x ltac:(lia) (or_introl blk)) as [eq wr].
 split;[unfold mrd;now rewrite eq|exact wr].
Qed.
Lemma recover dx sx Rx cx extra lo mid :
 actx_okA F -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat ->
 P.owned F FB d0 m0 sv r pv key hb before pre la lb er R d s m c ->
 dframeA F FB lo mid sv m -> dframeA F FB lo mid sv mx -> raw ->
 MemInvAo LR HP AI G Rx dx sx mx cx (extra++blocks) lb er ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R Rx ->
 presFA AI G (winVA G) m mx -> dinv dx -> ArmKitPA.mfSA 0 d dx ->
 d_h dx=d_h d -> d_t dx=d_t d -> d_blocks dx=d_blocks d -> mv_h cx=mv_h c ->
 d_arena dx=DriverAstrDefHeaderHeldAU.allocated extra++d_arena d ->
 P.owned F FB d0 m0 sv r pv key hb before (extra++pre) la lb er Rx dx sx mx cx.
Proof.
 intros ctx fake len (opened & original & mapped & hh & ht & hb' & ha & source & fp & (_ & mark) & fk & history & base & gz & mf & di)
   cells cells' keep current grow pres dinv' tick h t b vm arena.
 pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ctx fake)) as site.
 assert (closed:MemInvAc LR HP AI G R d s m c) by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff;now exists blocks,lb,er).
 assert (fp':fpA F Rx) by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFpZoneSAU.fpA_fpk_minvc AI LR HP G R Rx R d s m c site closed grow fp).
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_A54_cl.dfk_client54 LR HP AI F FB R d s m mx c ctx fake closed fk pres) as fk'.
 assert (pr:presFA AI G (winArmSAU F FB) m mx) by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.presFA_weakenSA;[|exact pres];intros a x;now right).
 assert (words:pws cx=pws c) by (unfold pws;now rewrite vm).
 unfold P.owned. split;[unfold blocks in current;now rewrite <-app_assoc|].
 split;[rewrite words;now apply baseline|]. split;[exact mapped|]. split;[congruence|]. split;[congruence|]. split;[congruence|].
 split;[rewrite arena,ha;unfold DriverAstrDefHeaderHeldAU.allocated;now rewrite !map_app, !app_assoc|].
 split;[unfold B.src13 in *;now rewrite h,words|]. split;[exact fp'|].
 split;[split;[now exists lo,mid|exact (slots lo mid len cells cells' 112 _ ltac:(lia) mark)]|].
 split;[exact fk'|]. split;[eapply B.presFA_trans13;[exact history|exact pr]|].
 split;[exact base|]. split;[exact gz|]. split;[|exact dinv']. replace 21 with (21+0) by lia.
 eapply ArmKitPA.mf_transA;[exact mf|exact tick|lia|lia].
Qed.
End Keep.
