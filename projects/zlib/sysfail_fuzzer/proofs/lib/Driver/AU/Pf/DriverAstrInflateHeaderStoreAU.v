(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateHeaderFrameAU DriverAstrInflateHeaderLocalKeepAU DriverAstrInflateHeaderScopeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateHeaderFrameAU CoreCallsAU DriverAstrInflateHeaderScopeAU DriverAstrInflateHeaderLocalKeepAU HeaderSpecAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA SpillFrameAU ASpPresSAU A_sitesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require FreeFrameBand.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU StackA.
Import ListNotations. Local Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciCellsStatSAU AInstanceFSAU.
Section Store.
Context {rc:runConstT}.
Definition offset (vm:bool) : Z := if vm then 88 else 80.
Theorem spill resv F FB R d s m sv w80 i hn z st pv hb bl (vm:bool) :
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderSpecAU.ctx18 resv F FB sv -> DriverAstrInflateHeaderScopeAU.pending F FB R d s m sv w80 i hn z st pv hb bl ->
 mem_inv psegsAUS m /\ (exists old,rw_cells psegsAUS m (ac_s1 F+offset vm) [C8 old]) /\ rng R (ac_s1 F+offset vm) 8 /\
 forall mx w,munch [(ac_s1 F+offset vm,ac_s1 F+(offset vm+8))] m mx -> wmono psegsAUS m mx -> mem_inv psegsAUS mx ->
 rw_cells psegsAUS mx (ac_s1 F+offset vm) [C8 w] -> DriverAstrInflateHeaderScopeAU.pending F FB R d s mx sv (if vm then w80 else w) i hn z st pv hb bl /\
 presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx.
Proof.
 intros (ctx & top & fake & len & _) (c & p & pre & tail & lb & er & w72 & before & track & zero & opened & origin & mapped & eh & et & eb & source & fp & ((lo & mid & df) & a72 & a80 & hncell) & fk).
 set (la:=pre++(p,hb-16,96)::tail) in *. set (G:=arm_ctxA F FB) in *.
 pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ctx fake)) as site.
 pose proof opened as (vat & rel & wf & _ & _ & heap & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & stk & _).
 pose proof ctx as (_ & low & depth & upper & ceil & _ & _ & topmem & _). pose proof (@ATOP_lo rc).
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_sitesA.zV_top AI G R s la lb m site heap) as vt. change (V_A F+SAU_V_SIZE<=ATOP) in vt.
 pose proof top as eqtop. unfold SAU_DS_FRAME in eqtop. unfold ARM_STACK_A in depth.
 assert (off:80<=offset vm<=88) by (destruct vm;cbv;intuition congruence).
 split;[unfold MemInvAo in opened;tauto|]. split.
 { eapply (DriverAstrInflateHeaderFrameAU.word_slot F FB R d s m c (offset vm) ctx top);[apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff;now exists la,lb,er|lia]. }
 split;[pose proof fp as (stack_rng & _);eapply ExecF.rng_sub';[exact stack_rng|];lia|].
 intros mx w mu mono valid cell. set (W:=[(ac_s1 F+offset vm,ac_s1 F+(offset vm+8))]) in *.
 assert (stx:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk psegsAUS mx (ac_lo F) (ac_sp F)) by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_dkitF.stk_wmonoA;[exact stk|lia|exact mono]).
 destruct (FreeFrameBand.stack_bytes psegsAUS mx (ac_lo F) (ac_sp F) (ac_s1 F) 96 stx ltac:(lia) ltac:(lia)) as (lo' & free).
 assert (vx:VAT psegsAUS mx (V_A G) c).
 { unfold VAT in *. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.rw_cells_munchD;[exact vat|exact mu|]. rewrite vcells_size. unfold W. cbn [disjoint_from].
   change (V_A G) with (V_A F). unfold SAU_V_SIZE,VSIZE in *;split;[left;lia|exact I]. }
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.SpillFrameAU.arm_close_warm_spillSA LR HP AI ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame) ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame)
  ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame) ltac:(destruct OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AciCellsStatSAU.cell_stdout_fileSAU as (iv & inside & a & b);exists iv;split;[apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_of_DRV_CI;exact inside|exact (conj a b)]) ltac:(destruct OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AciCellsStatSAU.cell_stdout_bufSAU as (iv & inside & a & b);exists iv;split;[apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_of_DRV_CI;exact inside|exact (conj a b)])
  F FB R d d s m mx c c la lb er W (ac_lo F+4096) lo lo' mid sv site opened mu mono valid
  ltac:(constructor;[right;cbn;lia|constructor]) ltac:(apply Z.le_refl) ltac:(change (ac_lo F+4096<=ac_sp F);lia)
  vx rel wf eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl
  (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_fb_apartSA LR HP AI F FB R d s m c la lb er ctx opened))
  (proj1 (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ fake))) fk df ltac:(unfold W;cbn [disjoint_from];split;[right;lia|exact I]) free)
  as (opened' & keep & fk' & df').
 assert (broad:munch (DriverAstrInflateHeaderLocalKeepAU.windows F) m mx).
 { eapply munch_weaken;[|exact mu];intros x outside0;unfold W;cbn [outside DriverAstrInflateHeaderLocalKeepAU.windows] in *;intuition lia. }
 assert (subtail:incl tail la) by (intros b j;unfold la;apply in_or_app;right;now right).
 assert (subpre:incl (pre++[(p,hb-16,96)]) la) by (intros b j;apply in_app_or in j as [j|[<-|[]]];unfold la;apply in_or_app;[now left|right;now left]).
 pose proof opened' as (_ & _ & _ & _ & _ & heap' & _).
 pose proof (DriverAstrInflateHeaderLocalKeepAU.zeros F FB R s la lb m mx ctx top site heap broad mono _ subpre zero) as cleared.
 pose proof (DriverAstrInflateHeaderLocalKeepAU.baseline F FB R s la lb m mx ctx top site heap broad mono before (pws c) tail subtail origin mapped heap') as baseline.
 split.
 - exists c,p,pre,tail,lb,er,w72,before. split;[exact track|]. split;[exact cleared|]. split;[exact opened'|]. split;[exact baseline|].
   split;[exact mapped|]. split;[exact eh|]. split;[exact et|]. split;[exact eb|]. split;[exact source|]. split;[exact fp|]. split;[|exact fk'].
   split;[exists lo',mid;exact df'|]. split;[|split].
   + eapply rw_cells_transport;[exact a72|exact mu|exact mono|];unfold W;cbn [disjoint_from cells_size csize];split;[left;lia|exact I].
   + destruct vm;[|exact cell]. eapply rw_cells_transport;[exact a80|exact mu|exact mono|]. unfold W;cbn [offset disjoint_from cells_size csize];split;[left;lia|exact I].
   + eapply rw_cells_transport;[exact hncell|exact mu|exact mono|];unfold W;cbn [disjoint_from cells_size csize];split;[right;lia|exact I].
 - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_weaken AI G);[exact keep|intros x inside;now right].
Qed.
End Store.
