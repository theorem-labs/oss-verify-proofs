(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA GzErrorS GzReadM GzReadRun StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzRepsCAU GzCallAU GzCallInstSAU ArmStmtSAU GzReadSAUW2 GzReadSAU GzLeafStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzEntryKitAU ZliftSKitA GzLeafKeepAU GzRepsCKeepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipRuntimePinAU GzipAvailStartAU GzAvailIdlePfAU GzAvailLeafPfAU LookExistingAU GzipReadModeAU GzRdOpsNrPfAU.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSAU. Module S:=GzReadSAUW2. Module W:=GzAvailLeafPfAU.
Local Notation strong:=(GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU).
Local Notation wz:=(Z_to_bv 64).
Local Notation ticks:=GzReadP.GZAVAIL_TICKS_S.
Local Notation tbl d lib := (bmapA (DState.d_blocks d) lib).
Definition result g := if GzReadM.gz_serious g then -1 else 0.
Definition stopped g := GzReadM.gz_serious g=true \/ gz_eof g<>0.
Section Public.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation AI:=AInstanceFSAU.AI_SA.
Local Notation rd:=(S.rdo_contractBKDHA (AMalloc_iface.AHEAP AI) (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
  C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_RATPA
  C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA (fun L=>AMalloc_iface.aresv_ok L resv) (C.gzc_aclientA AI)
  resv GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Theorem call D p g a1 a2 : 80<=D -> stopped g ->
  rd D GzReadP.GZAVAIL_TICKS_S AddrAUS.f_gz_avail (fun hk=>GzReadM.gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) hk g)
    fst p g (fun a0 b c _=>bv_unsigned a0=p /\ b=a1 /\ c=a2)
    (fun h=>GzReadM.gz_rhinv h /\ 0<gz_size h /\ GzReadRun.gz_wq h /\ GzReadRun.gz_ui h /\ gz_how h<>COPY)
    (fun _=>True) (fun m _ tp=>strong m tp) GzReadP.no_buf snd (fun _ _=>True)
    (fun r m L mf Lf=>S.rd_hpostW2A GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA snd p r mf Lf /\
       S.blk_mkeepA g (snd r) L Lf /\
       (forall a,p+160<=a<p+172 -> mf (wa a)=m (wa a)) /\
       (forall bo oo k,gz_out g=Some (bo,oo) -> L bo=Some k -> forall a,ab3_addr k<=a<ab3_addr k+ab3_size k -> mf (wa a)=m (wa a))).
Proof.
  intros depth idle L R d st lb lib fk m ra sp gp tp t0 t1 t2 s0 s1 a0 b c a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
     t3 t4 t5 t6 f fc lo B (addr & _ & _) entry represented owned (read & size & wq & ui & nc) _ _ _ _.
  apply (ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0 _ (result g,g) d st).
  { unfold GzReadM.gz_avail_m,result. fold (GzReadM.gz_serious g). unfold stopped in idle.
    destruct (GzReadM.gz_serious g);[reflexivity|]. destruct idle as [bad|eof];[discriminate|].
    apply Z.eqb_neq in eof;rewrite eof;reflexivity. }
  assert (live:GzStateBlkA.gz_in_heapA (tbl d lib) g lib).
  { destruct owned as (ids & members & dis). split;[exact ids|]. split;[|exact dis].
    intros id present. destruct (members id present) as (k & mapped & _). exists k;split;[exact mapped|eapply bmapA_In;exact mapped]. }
  destruct (GzEntryKitAU.gz_entryA _ _ _ _ _ _ _ _ _ _ _ _ _ _ C.gzc_sys_pre_lawA (C.gzc_aheap_below_lawA AI)
    (C.gzc_aheap_fp_lawA AI) C.gzc_rt_shbase_lawA D ticks 80 L R m st d lb lib fk ra sp tp fc lo B p g
    ltac:(lia) entry represented live)
    as (inv & stack & lower & atop & room & full & img & base & cover & sep & [p0 pend] & blocks).
  pose proof entry as [_ (_ & align & _)].
  destruct (proj1 (GzipAvailStartAU.facts resv D ticks L R m st d lb lib fk ra sp tp fc lo B entry)
      80 (bv_unsigned sp) ltac:(lia) ltac:(lia) ltac:(lia) align) as [geo footprint].
  destruct (GzAvailIdlePfAU.gzrepA_avail_cellsA _ _ m _ p g represented (proj1 read)) as (err & eof & block).
  pose proof represented as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ?
     & _ & _ & _ & _ & _ & _ & ranges & _).
  assert (errwidth:gz_s32 (gz_err g)) by (unfold gz_ranges in ranges;tauto).
  pose proof read as (_ & _ & _ & _ & _ & _ & _ & _ & _ & ef & _).
  assert (ready:W.gz_avail_idle_preA (wz p) sp p (gz_err g) (gz_eof g) m R lo).
  { unfold W.gz_avail_idle_preA. split;[apply unsigned_lit;pose proof (@ATOP_hi rc);lia|]. split;[exact errwidth|]. split;[lia|].
    exact (conj err (conj eof (conj block (conj inv (conj stack (conj geo (conj footprint (conj sep (conj base cover))))))))). }
  replace a0 with (wz p) by (rewrite <-addr,Z_to_bv_bv_unsigned;reflexivity).
  eapply evtF_mono.
  { exact (LookExistingAU.availability g m R p sp lo ra gp tp t0 t1 t2 s0 s1 b c a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6 f fc idle ready). }
  intros final run. first [destruct run as (b' & c' & mf & -> & eq & valid & stack' & wm)
                          |destruct run as (b' & mf & -> & eq & valid & stack' & wm);set (c':=c)].
  assert (change:GzCallAU.gz_stk_chgA psegsAUS lo (bv_unsigned sp) m mf) by (split;[exact wm|intros at_word outside_frame;apply eq;lia]).
  assert (rep:GzLeafStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA mf (tbl d lib) p g).
  { eapply GzLeafStateAU.gzrepA_stk_chg with (lo:=lo)(sp:=bv_unsigned sp);[apply GzLeafKeepAU.gz_defrep_frame_of_keepA,GzRepsCKeepAU.gz_defrepCA_keepA|
      apply GzLeafKeepAU.gz_infrep_frame_of_keepA,GzRepsCKeepAU.gz_infrepCA_keepA|exact represented|exact owned|exact blocks|lia|exact wm|exact (proj2 change)]. }
  exists t0,t1,t2,b',c',a3,a4,a5,a6,a7,t3,t4,t5,t6,f,fc,mf,lib. split;[reflexivity|].
  split;[eapply GzRdOpsNrPfAU.nr_callpostA with (RNG:=R);first [eassumption|GzipReadModeAU.frame_law]|].
  split;[intros id pair k _ _ hit;eapply bmapA_In;exact hit|]. split;[exact owned|]. split;[exact Logic.I|]. split.
  - split;[exact (conj rep read)|]. split;[exact wq|]. split;[exact ui|]. contradiction.
  - split;[intros id _ _;reflexivity|]. split.
    + intros a band;apply eq;rewrite unsigned_lit by (pose proof (@ATOP_hi rc);lia);lia.
    + intros bo oo k output mapped a inside. pose proof (bmapA_In _ _ _ _ mapped) as member.
      destruct (blocks k (in_or_app _ _ _ (or_intror member))) as (k0 & extent & end_).
      apply eq;rewrite unsigned_lit by (pose proof (@ATOP_hi rc);lia);lia.
Qed.
End Public.
