(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderGrantAU DriverAstrDefHeaderHeldAU DriverAstrDefHeaderPayloadAU DriverAstrInflateHeaderRetainAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDeflateNewFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderPayloadAU DriverAstrDefHeaderHeldAU DriverAstrDefHeaderGrantAU DriverAstrDeflateNewFrameAU DriverAstrInflateHeaderRetainAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA StreamAreaA A_sitesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DefHeaderModel FilingModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module M:=DefHeaderModel. Module P:= DriverAstrDefHeaderPayloadAU.
Section Grant.
Context {rc:runConstT}.
Variables (F:actxA)(FB:Z)(d0:DS)(m0:mem)(sv:list word)(r:M.ready)(pv:Z)(key:aptrA)(hb:Z)(before:DS)
 (pre la lb:list(aptrA*Z*Z))(er:word)(R:footprint)(s:PStateA)(d:DS)(c:vmc)(m:mem)(n:Z).
Let G:=arm_ctxA F FB. Let sp:=ac_s1 F. Let blocks:=pre++(key,hb-16,96)::la.
Variables (sx:PStateA)(Rx:footprint)(mx:mem)(ok:bool)(dx:DS)(b0:word).
Definition result :=
 match ok with
 | true=>exists p a,b0=wz(a+16) /\ 0<a+16 /\
   P.owned F FB d0 m0 sv r pv key hb before ((p,a,16+n)::pre) la lb er Rx dx sx mx (set_arena c a (mv_live c+(16+n))) /\
   rw_cells psegsAUS mx (a+16) [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))]
 | false=>dx=d /\ b0=wz 0 /\ P.owned F FB d0 m0 sv r pv key hb before pre la lb er Rx dx sx mx c
 end.
Lemma finish :
 0<=n<=256 -> actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat ->
 P.owned F FB d0 m0 sv r pv key hb before pre la lb er R d s m c ->
 fpA F Rx -> dinv dx ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_sitesA.zsite_commonA AI G s sx d blocks lb sp m mx er ->
 DriverAstrDefHeaderGrantAU.outcome F FB d c blocks lb er n ok dx sx Rx mx b0 ->
 result /\
 (forall off w,0<=off<=112 -> rw_cells psegsAUS m (sp+off) [C8 w] -> rw_cells psegsAUS mx (sp+off) [C8 w]) /\
 (forall b a cs,In b blocks -> ab3_addr b<=a -> a+Z.of_nat(cells_size cs)<=ab3_addr b+ab3_size b ->
    rw_cells psegsAUS m a cs -> rw_cells psegsAUS mx a cs).
Proof.
 intros extent ctx top fake len held fp di common outcome.
 destruct held as (opened & original & mapped & hh & ht & hbl & arena & source & _ & ((lo & mid & df) & mark) & fk & hist & room & gzip & mf & old_di).
 pose proof opened as (_ & _ & _ & _ & _ & heap & _).
 pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ctx fake)) as site.
 pose proof common as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & above & pres & keep).
 assert (closed:MemInvAc LR HP AI G R d s m c) by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff;now exists blocks,lb,er).
 assert (cells:DriverAstrDeflateNewFrameAU.above F m mx)
  by (intros a cs low high previous;exact (above a cs previous low high)).
 destruct (DriverAstrDeflateNewFrameAU.keep F FB R d s m mx c LR lo mid sv ctx top fake len closed df fk cells pres) as (frame & fk' & preserve).
 pose proof ctx as (_ & floor & depth & ceiling & bound & _). unfold ARM_STACK_A,SAU_DS_FRAME in top,depth.
 assert (stack:forall off w,0<=off<=112 -> rw_cells psegsAUS m (sp+off) [C8 w] -> rw_cells psegsAUS mx (sp+off) [C8 w]).
 { intros off w bound0 prev;eapply above;[exact prev|lia|cbn;lia]. }
 assert (subtail:incl la blocks) by (intros b x;unfold blocks;apply in_or_app;right;now right).
 split;[|split;[exact stack|]].
 - unfold result,DriverAstrDefHeaderGrantAU.outcome in *. destruct ok.
   + destruct outcome as (p & a & -> & -> & live & next & _ & zero).
     pose proof next as (_ & _ & _ & _ & _ & heap' & _).
     assert (include:incl (LBa G blocks lb) (LBa G ((p,a,16+n)::blocks) lb)).
     { intros b inside;unfold LBa in *. apply in_app_or in inside as [inside|inside];apply in_or_app;[left|now right].
       apply in_map_iff in inside as (x & <- & inside);apply in_map. apply in_app_or in inside as [h|h];apply in_or_app;[now left|right;now right]. }
     pose proof (DriverAstrInflateHeaderRetainAU.baseline G R s blocks lb m mx sp site heap keep before (pws c) la Rx _ _ subtail original mapped heap' include) as original'.
     pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderRangesA.bounds G Rx sx [(p,a,16+n)] blocks lb mx (p,a,16+n)
       heap' (or_introl eq_refl)) as (base_low & _). change (0<=a) in base_low. assert (positive:0<a+16) by lia.
     exists p,a. split;[reflexivity|]. split;[exact positive|]. split;[|exact zero].
     unfold P.owned. split;[exact next|]. split;[exact original'|]. split;[exact mapped|]. split;[exact hh|]. split;[exact ht|]. split;[exact hbl|].
     split;[change ((p,16+n)::d_arena d=(p,16+n)::(DriverAstrDefHeaderHeldAU.allocated (pre++[(key,hb-16,96)])++d_arena before));now rewrite arena|].
     split;[exact source|]. split;[exact fp|]. split;[exact (conj (ex_intro _ lo (ex_intro _ mid frame)) (stack 112 _ ltac:(lia) mark))|].
     split;[exact fk'|]. split;[eapply B.presFA_trans13;[exact hist|exact preserve]|].
     split;[exact room|]. split;[exact gzip|]. split;[|exact di]. replace 21 with (21+0) by lia.
     eapply ArmKitPA.mf_transA;[exact mf|apply FilingModel.granted;exact (proj1 (proj2(vw_cur _ (di_wf _ old_di))))|lia|lia].
   + destruct outcome as (-> & -> & next). pose proof next as (_ & _ & _ & _ & _ & heap' & _).
     pose proof (DriverAstrInflateHeaderRetainAU.baseline G R s blocks lb m mx sp site heap keep before (pws c) la Rx _ _ subtail original mapped heap' (fun _ h=>h)) as original'.
     split;[reflexivity|]. split;[reflexivity|]. unfold P.owned.
     split;[exact next|]. split;[exact original'|]. split;[exact mapped|]. split;[exact hh|]. split;[exact ht|].
     split;[exact hbl|]. split;[exact arena|]. split;[exact source|]. split;[exact fp|].
     split;[exact (conj (ex_intro _ lo (ex_intro _ mid frame)) (stack 112 _ ltac:(lia) mark))|].
     split;[exact fk'|]. split;[eapply B.presFA_trans13;[exact hist|exact preserve]|].
     exact (conj room (conj gzip (conj mf di))).
 - intros b a cs ins low high old;eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep;[exact old|].
   intros x range. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_sitesA.zkeep_blk AI G R s blocks lb sp m mx site heap keep b);
     [apply in_or_app;right;apply in_or_app;now left|lia].
Qed.
End Grant.
