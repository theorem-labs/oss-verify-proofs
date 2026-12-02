(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require CoreCallsA HeaderScopeA HeaderLocalKeepA SA_A18_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmFrameKitSA ArmSpillKitSA ASpPresSA A_zsiteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require FreeFrameBand.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA StackA.
Import ListNotations. Local Open Scope Z_scope.
Section Store.
Context {rc:runConstT}.
Theorem extra resv F FB R d s m sv w80 i hn z st pv hb bl :
 SA_A18_proof.ctx18 resv F FB sv -> HeaderScopeA.pending F FB R d s m sv w80 i hn z st pv hb bl ->
 mem_inv psegsAS m /\ rw_cells psegsAS m (ac_s1 F+80) [C8 w80] /\ rng R (ac_s1 F+80) 8 /\
 forall mx w,munch [(ac_s1 F+80,ac_s1 F+88)] m mx -> wmono psegsAS m mx -> mem_inv psegsAS mx ->
 rw_cells psegsAS mx (ac_s1 F+80) [C8 w] -> HeaderScopeA.pending F FB R d s mx sv w i hn z st pv hb bl /\
 presFA AI (arm_ctxA F FB) (winArmSA F FB) m mx.
Proof.
 intros (ctx & top & fake & len & _) (c & p & pre & tail & lb & er & w72 & before & track & zero & opened & origin & mapped & eh & et & eb & source & fp & ((lo & mid & df) & a72 & a80 & hncell) & fk).
 set (la:=pre++(p,hb-16,96)::tail) in *. set (G:=arm_ctxA F FB) in *.
 pose proof (proj1 (ArmFrameKitSA.arm_site_ofSA F FB ctx fake)) as site.
 pose proof opened as (vat & rel & wf & _ & _ & heap & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & stk & _).
 pose proof ctx as (_ & low & depth & upper & ceil & _ & _ & topmem & _). pose proof (@ATOP_lo rc).
 pose proof (A_zsiteSA.zV_topSA AI G R s la lb m site heap) as vt. change (V_A F+SA_V_SIZE<=ATOP) in vt.
 pose proof top as eqtop. unfold SA_DS_FRAME in eqtop. unfold ARM_STACK_A in depth.
 split;[unfold MemInvAo in opened;tauto|]. split;[exact a80|].
 split;[pose proof fp as (stack_rng & _);eapply ExecF.rng_sub';[exact stack_rng|];lia|].
 intros mx w mu mono valid cell. set (W:=[(ac_s1 F+80,ac_s1 F+88)]) in *.
 assert (stx:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk psegsAS mx (ac_lo F) (ac_sp F)) by (eapply A_dkitF.stk_wmonoA;[exact stk|lia|exact mono]).
 destruct (FreeFrameBand.stack_bytes psegsAS mx (ac_lo F) (ac_sp F) (ac_s1 F) 88 stx ltac:(lia) ltac:(lia)) as (lo' & free).
 assert (vx:VAT psegsAS mx (V_A G) c).
 { unfold VAT in *. eapply ASpPresSA.rw_cells_munchD;[exact vat|exact mu|]. rewrite vcells_size. unfold W. cbn [disjoint_from].
   change (V_A G) with (V_A F). unfold SA_V_SIZE,VSIZE in *;split;[left;lia|exact I]. }
 pose proof (ArmSpillKitSA.arm_close_warm_spillSA LR HP AI ltac:(CoreCallsA.operation_frame) ltac:(CoreCallsA.operation_frame)
  ltac:(CoreCallsA.operation_frame) ltac:(CoreCallsA.operation_frame) ltac:(CoreCallsA.operation_frame)
  F FB R d d s m mx c c la lb er W (ac_lo F+4096) lo lo' mid sv site opened mu mono valid
  ltac:(constructor;[right;cbn;lia|constructor]) ltac:(apply Z.le_refl) ltac:(change (ac_lo F+4096<=ac_sp F);lia)
  vx rel wf eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl
  (proj2 (ArmFrameKitSA.arm_fb_apartSA LR HP AI F FB R d s m c la lb er ctx opened))
  (proj1 (proj2 (ABase.ablk_lin _ _ fake))) fk df ltac:(unfold W;cbn [disjoint_from];split;[right;lia|exact I]) free)
  as (opened' & keep & fk' & df').
 assert (broad:munch (HeaderLocalKeepA.windows F) m mx).
 { eapply munch_weaken;[|exact mu];intros x outside0;unfold W;cbn [outside HeaderLocalKeepA.windows] in *;intuition lia. }
 assert (subtail:incl tail la) by (intros b j;unfold la;apply in_or_app;right;now right).
 assert (subpre:incl (pre++[(p,hb-16,96)]) la) by (intros b j;apply in_app_or in j as [j|[<-|[]]];unfold la;apply in_or_app;[now left|right;now left]).
 pose proof opened' as (_ & _ & _ & _ & _ & heap' & _).
 pose proof (HeaderLocalKeepA.zeros F FB R s la lb m mx ctx top site heap broad mono _ subpre zero) as cleared.
 pose proof (HeaderLocalKeepA.baseline F FB R s la lb m mx ctx top site heap broad mono before (pws c) tail subtail origin mapped heap') as baseline.
 split.
 - exists c,p,pre,tail,lb,er,w72,before. split;[exact track|]. split;[exact cleared|]. split;[exact opened'|]. split;[exact baseline|].
   split;[exact mapped|]. split;[exact eh|]. split;[exact et|]. split;[exact eb|]. split;[exact source|]. split;[exact fp|]. split;[|exact fk'].
   split;[exists lo',mid;exact df'|]. split;[|split;[exact cell|]].
   + eapply rw_cells_transport;[exact a72|exact mu|exact mono|];unfold W;cbn [disjoint_from cells_size csize];split;[left;lia|exact I].
   + eapply rw_cells_transport;[exact hncell|exact mu|exact mono|];unfold W;cbn [disjoint_from cells_size csize];split;[right;lia|exact I].
 - eapply (ASpPresSA.presFA_weaken AI G);[exact keep|intros x inside;now right].
Qed.
End Store.
