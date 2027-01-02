(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCloseSiteAU DriverAstrKillAU DriverAstrRetainedPendingAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState KitFacts VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA ZtRepA ZtRepLawsA kill_stmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA LibRepAP RuntimeInsertionA DriverRuntimeKitA A_hinsPfA A_hsiteS
  PendingKillA PendingVictimA PendingFrameA KillKitSA DriverCloseDepthA DriverGzipSiteA DriverCloseSiteA DriverKillA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BufferPendingAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU ArmStmtSAUx.
Import ListNotations. Local Open Scope Z_scope.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrStreamLawsAU.fixed.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
Local Notation depth := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseDepthA.depth.
Section Eviction.
 Context {rc:runConstT}.
 Lemma separate F R st m LA LBL p q n :
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI (ac_L F) R st (LBa F LA LBL) m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.PendingVictimA.location LA LBL p -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.in_lib_arenaA LA q n -> q<>p ->
 forall a,q<=a<q+n -> ~ (p<=a<p+112).
 Proof.
  intros heap loc (b & pay & Q & size) NE a cell.
  assert (member:forall v,In v (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteS.pay_arenaA LA) -> In v LA) by (intros;apply In_lib_arenaA,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.pay_arenaA_sub;assumption).
  assert (bmem:In b (ac_lb F++LA++LBL)) by (apply in_or_app;right;apply in_or_app;left;now apply member).
  destruct loc as [(v & vl & ptr & bound)|(v & vl & ptr & bound)].
  - assert (different:b<>v) by (intro E;subst v;lia).
    assert (vmem:In v (ac_lb F++LA++LBL)) by (apply in_or_app;right;apply in_or_app;left;now apply member).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ heap (In_LBa_l F LA LBL _ bmem) (In_LBa_l F LA LBL _ vmem) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.PendingFrameA.to_ablock_injA _ _ different)) as A.
    change (ab3_addr b+ab3_size b<=ab3_addr v \/ ab3_addr v+ab3_size v<=ab3_addr b) in A. lia.
  - assert (different:b<>v).
    { intro E;subst v. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ heap) as D. unfold LBa in D.
      apply NoDup_app_remove_r in D;rewrite !map_app in D;apply NoDup_app_remove_l in D.
      exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.KillKitSA.nodup_app_apartK _ _ (to_ablock b) (to_ablock b) D (in_map _ _ _ (member _ pay)) (in_map _ _ _ vl) eq_refl). }
    assert (vmem:In v (ac_lb F++LA++LBL)) by (apply in_or_app;right;apply in_or_app;now right).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ heap (In_LBa_l F LA LBL _ bmem) (In_LBa_l F LA LBL _ vmem) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.PendingFrameA.to_ablock_injA _ _ different)) as A.
    change (ab3_addr b+ab3_size b<=ab3_addr v \/ ab3_addr v+ab3_size v<=ab3_addr b) in A. lia.
 Qed.

 Lemma preserve F R Rx s sx m mx c i victim (d dx:DS) LA LBL tab bs pv :
  MemInvKcA (lr tab) hp AI F R i victim d s m c LA LBL -> MemInvAc (lr tab) hp AI F Rx dx sx mx c ->
  kill_frame_gz (hclr i d) dx -> presArA LA victim m mx -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.PendingVictimA.location LA LBL victim ->
  h_p (nthN i (d_h d) h_empty)<>None -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.in_lib_arenaA LA pv (zlength bs) -> bytes_at psegsAUS m pv (to_bytes bs) ->
  (forall a,pv<=a<pv+zlength bs -> ~OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.tfpA (d_t d) LA tab a) -> DriverAstrRetainedPendingAU.distinct d (set_nthN i (pws c) victim) pv ->
  MemInvAc (DriverAstrRetainedPendingAU.view bs pv) hp AI F Rx dx sx mx c.
 Proof.
  intros (_ & _ & _ & _ & ch & _ & heap & lr0 & _) (la & lb & er & V & rel & wf & CH & scratch & HH & lrx & more)
      frame arena loc live inside bytes apart words.
  pose proof (kg_eq _ _ frame) as E. pose proof (f_equal d_arena E) as EA. change (d_arena dx=d_arena d) in EA.
  assert (cx:arena_chain psegsAUS mx (mv_arena c) (d_arena d) LA).
  { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hinsPfA.arena_chain_hdr_keepHA;[|exact ch]. intros b a B S X. apply arena;[exists b;split;[exact B|lia]|].
    exact (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.PendingVictimA.geometry AI F R _ m LA LBL victim heap loc) b a B S X). }
  pose proof CH as cy. rewrite EA in cy. assert (la=LA) by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hinsPfA.arena_chain_uniqHA;[exact cy|exact cx]). subst la.
  pose proof (proj1 lr0) as (_ & _ & _ & _ & _ & _ & HL & PL & _). rewrite set_nthN_set_nth,length_set_nth in PL.
  assert (idx:(N.to_nat i<16)%nat).
  { destruct (Nat.lt_ge_cases (N.to_nat i) 16);[assumption|]. rewrite nthN_nth,nth_overflow in live by lia. contradiction. }
  rewrite nthN_nth in live. assert (diff:pv<>victim).
  { pose proof (words _ idx live) as NE. rewrite set_nthN_set_nth,nth_set_nth_same in NE by lia;congruence. }
  exists LA,lb,er. do 6 (split;[eassumption|]). split;[|exact more].
  exists tab. split;[exact lrx|]. split;[exact inside|]. split.
  - eapply DriverAstrRetainedPendingAU.bytes_keep;[exact inside|exact bytes|]. intros x X B K. apply arena.
    + destruct B as (b & B & cell). exists b;split;[now apply In_lib_arenaA|exact cell].
    + exact (separate F R _ m LA LBL victim pv _ heap loc inside diff x K).
  - split.
    + pose proof (f_equal d_t E) as ET. change (d_t dx=zt_set_errno (zt_set_sys (d_t d) (zt_sys (d_t dx))) (zt_errno (d_t dx))) in ET.
      intros a K T. apply (apart a K). eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepLawsA.tfpA_t (d_t d) (d_t dx));[rewrite ET;reflexivity..|exact T].
    + pose proof (f_equal d_h E) as EH. change (d_h dx=set_nthN i (d_h d) h_empty) in EH.
      intros j J H. rewrite EH,set_nthN_set_nth in H. destruct (Nat.eq_dec j (N.to_nat i)) as [->|NE].
      * rewrite nth_set_nth_same in H by lia. contradiction.
      * rewrite nth_set_nth_other in H by exact NE. pose proof (words _ J H) as DI. now rewrite set_nthN_set_nth,nth_set_nth_other in DI by exact NE.
 Qed.
End Eviction.

Section Kill.
 Context {rc:runConstT}. Variable resv:list (Z*Z). Variable native:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv.
 Local Notation site := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.RuntimeInsertionA.kill_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit (ZArmsModelSA.ZKDA resv) (ZArmsModelSA.ZKIA resv) (ZArmsModelSA.ZKGA resv) hp AI depth resv).
 Lemma run bs pv F d i victim : site (DriverAstrRetainedPendingAU.view bs pv) victim F i d.
 Proof.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.RuntimeInsertionA.kill_at.
  destruct (h_p (nthN i (d_h d) h_empty)) as [[raw|buf|z ds|z iz|g|f]|] eqn:E;try exact I.
  3: intro reserved;unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverGzipSiteA.kill.
  all: try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.kill_stmtSAU.kill_stmtPSAU;intros until LBL;intros ctx fp MK di;intros.
  all: pose proof MK as (er & V & rel & wf & ch & sc & heap & (tab & rep & inside & data & apart & words) & tail).
  all: assert (entry:MemInvKcA (lr tab) hp AI F RNG i victim d s m c LA LBL) by (exists er;do 7 (split;[eassumption|]);exact tail).
  all: assert (occ:h_p (nthN i (d_h d) h_empty)<>None) by (rewrite E;discriminate).
  all: pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.PendingKillA.replaced_word m d (pws c) LA LBL tab i victim _ (proj1 rep) E) as ptr.
  all: assert (loc:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.PendingVictimA.location LA LBL victim).
  all: try solve [rewrite <-ptr;eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.PendingVictimA.slot_stream;[exact (proj1 rep)|first [left;eexists;eexists;exact E|right;eexists;eexists;exact E]]].
  all: try solve [rewrite <-ptr;exact (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.PendingVictimA.slot_gzip m d _ LA LBL tab i g (proj1 rep) di E))].
  all: eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  all: try solve [first [eapply (DriverAstrKillAU.deflate_fixed resv tab _ _ _ _ _ _ E)
      |eapply (DriverAstrKillAU.inflate_fixed resv tab _ _ _ _ _ _ E)|eapply (DriverAstrCloseSiteAU.fixed resv native tab _ _ _ _ _ E reserved)];eassumption].
  all: cbv beta;intros [[] dx] sx Rx msx [grown ret];split;[exact grown|].
  all: unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.kill_stmtSAU.kill_postPSAU in ret |- *;repeat lazymatch type of ret with ex _ => let w:=fresh in destruct ret as [w ret];exists w end.
  all: destruct ret as (pc & fc' & mc & keep & ar & stk & di' & frame & writable);split;[exact pc|];split;[exact fc'|].
  all: split;[eapply (preserve F RNG Rx s sx m _ c i victim d dx LA LBL tab bs pv);first [eassumption|now apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hinsPfA.kill_frame_gz_ofA]|].
  all: exact (conj keep (conj ar (conj stk (conj di' (conj frame writable))))).
 Qed.
End Kill.
