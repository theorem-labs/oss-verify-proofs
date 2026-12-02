(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require PushCursorAccessA PushKeepTrackerA InflatePushKeepEvictedA DriverAstrDeflateParamsCursorAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module Track:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PushKeepTrackerA. Module Evict:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushKeepEvictedA.
Module K:=Evict.K. Module Frame:=K.Frame. Module Lib:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.
Definition selected (d:DS) c pv:=exists slot hn z ds,(slot<16)%N /\ nthN slot (d_h d) h_empty={|h_kind:=DslZlib.K_DEF;h_p:=Some (ZO_def z ds);h_n:=hn|} /\ nthN slot (pws c) 0=pv.
Lemma classify {rc:runConstT} F R d s m c pv :
 MemInvAc (Track.filed pv) HP AI F R d s m c ->
 MemInvAc LR HP AI F R d s m c /\ (selected d c pv \/ Evict.evicted F R d s m c pv).
Proof.
 intros (la & lbl & err & cells & rel & wf & chain & scratch & heap & (ha & representation & tracked) & tail).
 assert (opened:Evict.Inv.MemInvAo LR HP AI F R d s m c la lbl err).
 { do 6 (split;[assumption|]). split;[now exists ha|exact tail]. }
 split;[now exists la,lbl,err|]. destruct tracked as (owner & aligned & tables & names).
 destruct (Track.find_address d (pws c) pv names) as [(j & small & word & z & ds & object)|none].
 - left. destruct representation as (_ & [_ slots] & _). destruct (slots j small) as [kind _].
   rewrite object in kind. exists (N.of_nat j),(h_n (nth j (d_h d) h_empty)),z,ds.
   rewrite !nthN_nth,!Nat2N.id. split;[lia|]. split;[|exact word].
   destruct (nth j (d_h d) h_empty);cbn in object,kind|-*;subst;reflexivity.
 - right. destruct owner as (b & owned & base & extent). exists la,lbl,err,ha,b.
   split;[exact opened|]. split;[exact representation|]. split;[now apply Track.Rep.pay_arenaA_sub|].
   exact (conj base (conj extent (conj aligned (conj none tables)))).
Qed.
Theorem clear {rc:runConstT} F FB R d s m c sv lo mid pv :
 actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
 length sv=13%nat -> dinv d -> MemInvAc (Track.filed pv) HP AI (arm_ctxA F FB) R d s m c -> dframeA F FB lo mid sv m ->
 K.Access.ready R m pv /\ pv+112<=ac_lo F /\ MemInvAc LR HP AI (arm_ctxA F FB) R d s (K.cleared pv m) c /\ dframeA F FB lo mid sv (K.cleared pv m) /\
 presFA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) m (K.cleared pv m).
Proof.
 intros ctx top fake length valid tracked frame. destruct (classify _ _ _ _ _ _ _ tracked) as (ordinary & [live|vacant]).
 2:{ exact (Evict.clear F FB R d s c m pv sv lo mid ctx top fake length vacant frame). }
 destruct live as (slot & hn & z & ds & small & entry & word).
 assert (obj:h_p (nthN slot (d_h d) h_empty)=Some (ZO_def z ds)) by now rewrite entry.
 pose proof (PushCursorAccessA.stream (arm_ctxA F FB) R d s m c slot ds z pv ordinary small obj word) as ready.
 split;[exact ready|]. pose proof ready as (block & _ & _ & (ni & ai & no & ao & inw & inc & outw & outc) & _).
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ block) as (_ & _ & endblock & _).
 pose proof ctx as (_ & floor & reserve & _). assert (below:pv+112<=ac_lo F) by lia. split;[exact below|].
 assert (write:Forall (Frame.writable m) (Frame.cursor_fields pv 0 0 0 0)).
 { unfold Frame.cursor_fields. repeat (constructor;[split;[exact I|first [exact (proj2 inw)|exact (proj2 inc)|exact (proj2 outw)|exact (proj2 outc)]]|]). constructor. }
 destruct (Frame.execute _ _ write (K.C.minvc_meminv23 LR HP AI _ _ _ _ _ _ ordinary)) as (trace & good).
 destruct (Frame.four_stores _ _ _ _ _ _ _ _ (Permutation.Permutation_refl _) trace) as (moved & mono & in_zero & out_zero).
 assert (cw:exists a b p q,Lib.zs_curwA (K.cleared pv m) pv a b p q) by (do 4 eexists;exact (Frame.fields _ _ _ _ _ _ in_zero out_zero)).
 assert (span:Forall (fun iv:Z*Z=>fst iv<snd iv /\ ((forall a,fst iv<=a<snd iv -> Lib.cur_ivlA pv a) \/ (ac_lo (arm_ctxA F FB)<=fst iv /\ snd iv<=ac_sp (arm_ctxA F FB)))) (Frame.writes pv)).
 { unfold Frame.writes;repeat match goal with |- Forall _ (_::_)=>apply Forall_cons | |- Forall _ []=>apply Forall_nil end;
   cbn [fst snd]. all:split;[lia|left;unfold Lib.cur_ivlA;intuition lia]. }
 pose proof (actx_site_pushA F FB ctx fake) as site.
 destruct (DriverAstrDeflateParamsCursorAU.ordinary_cursors (arm_ctxA F FB) R d s m (K.cleared pv m) c slot z ds hn pv (Frame.writes pv) site ordinary valid small entry word moved mono good span cw) as (closed & kept).
 split;[exact closed|]. split;[|exact kept]. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.dframeA_keepSA;[exact length|exact frame|exact moved|exact mono|].
 unfold Frame.writes;cbn [disjoint_from]. unfold ARM_STACK_A in reserve. unfold SAU_DS_FRAME in top;intuition lia.
Qed.
