(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Walk Cells Frame ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzUngetcRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ArmStmtSA SASpFrame GzHandleSA ShadowA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzWriteSA GzRepsCA LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA GzRhinvCA LibRepA DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A43_proof SA_A43_walk GzipGetsOneInputsA GzipGetsBufferedEntryA
  GzipGetsSeekWalkA GzipGetsRefillFrameA GzipGetsPublicEntryA GzipReadFrameA GzipReadCallFrameA GzipUngetcCallA
  GzipFetchCallerFrameA GzipReadFileStartFrameA GzipRuntimePinA.
Import ListNotations. Local Open Scope Z_scope.

Module E := GzipGetsBufferedEntryA.
Module W := GzipGetsSeekWalkA.
Module FC := GzipFetchCallerFrameA.
Module Op := SA_A43_proof.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation ret := (wz SA_A43_walk.SA43_RET_GETS).
Local Notation back := (wz (AddrAS.f_gzgets+572)).
Local Notation thread := (wz RATP_A).
Local Notation lr := LibRepFullA.librepFullA.
Local Notation hp := LibRepA.hpA.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).

Definition outer F FB p n junk s9 s10 := E.slots junk p n (p+120) ++
  GzipReadFrameA.grd_savedA (wz SHB) s10 s9 (wz n) (wz (FB+208)) (wz p) (wz 2) (wz (V_A F))
    (wz (shadow_of FB)) (wz FB) (wz (ac_s1 F)) (wz (ac_sp F)) ret.

Definition reached {rc:runConstT} (fetch:bool) resv D F FB R d s m c p g n fc ms :=
  let top:=ac_s1 F in let lo:=ac_lo F in
  exists la lib er junk s9 s10 mx t0 t1 t2 a5 a6 a7 t3 t4 t5 t6 fr,
    ms=MS (W.seek_regs p top (if fetch then back else ret) (wz (ac_gp F)) thread t0 t1 t2
      (if fetch then wz p else wz 3) (if fetch then wz 0 else wz 3) (wz SHB) (wz io) (wz (-5))
      a5 a6 a7 t3 t4 t5 t6) fr (wz (if fetch then AddrAS.f_gz_fetch else AddrAS.f_gzgets+408)) fc None mx (seg_rom psegsAS) /\
    A_minvA.MemInvAo lr hp AI (arm_ctxA F FB) R d s m c la lib er /\ handle m d lib p g /\
    GzipReadFileStartFrameA.pre resv D 0 (ac_L F) R mx s d (ac_lb F++la) lib (ac_fk (arm_ctxA F FB))
      ret (wz top) thread fc lo (ac_ab F) /\ GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA mx thread /\
    handle mx d lib p g /\ FC.saved FC.gzgets p mx R top lo (outer F FB p n junk s9 s10) /\
    Z.of_nat (cells_size (outer F FB p n junk s9 s10))=176 /\ bv_unsigned (wz top)=top /\
    munch [(top-176,top)] m mx /\ wmono psegsAS m mx /\
    exists old,rw_cells psegsAS m io [CB 32769 old] /\ rw_cells psegsAS mx io [CB 32769 old].

Theorem start {rc:runConstT} resv D F FB R d0 d s m c sv i e g p n fc ms :
  4528<=D<=ARM_STACK_A-SA_DS_FRAME -> Op.ctx43 resv F FB sv -> Op.st43c lr hp AI F FB R d s m c sv ->
  Op.room43 d0 0 d -> Op.hslot43 d c i e p -> h_p e=Some (DslZlibS.ZO_gz g) ->
  gz_mode g=GZ_READ -> gz_again g=0 -> 0<gz_skip g ->
  (gz_err g=0 \/ gz_err g= -5 \/ 0<gz_have g) -> 1<=n<=32768 -> frm0 fc ->
  (exists m0,DriverRuntimeKitA.kit m0 /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 m) ->
  GzipGetsPublicEntryA.callsite F FB p n fc m ms -> evtF psegsAS R (reached false resv D F FB R d s m c p g n fc) ms.
Proof.
  intros depth ctx state room slot payload mode again pending allowed width form runtime
    (t0 & t1 & t2 & a3 & a4 & a5 & a6 & a7 & s9 & s10 & t3 & t4 & t5 & t6 & fr & ->).
  pose proof ctx as (ok & upper & fb & slen & _). pose proof state as (fp & mc & frame & fake).
  pose proof room as (_ & _ & _ & inv).
  destruct (GzipGetsOneInputsA.geometry F FB R d s m c sv i e g p 176 ltac:(lia) ok upper fb slen fp mc frame fake inv slot payload)
    as (la & lib & er & opened & hand & ptr & above & block & hfp & base & geo & area & apart & valid & stack & topw).
  pose proof hand as [(rep & rights & _) own].
  pose proof rep as (pa & ma & ia & oa & nx & stream & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 & _ & cells & _).
  pose proof (GzipReadCallFrameA.status_fields _ _ _ _ rep) as (ranges & _ & modecell & errcell & againcell & havecell).
  pose proof (GzUngetcRepP.ranges_facts g ranges) as (_ & _ & skrange & _).
  pose proof ranges as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & e32 & _).
  pose proof (GzipReadCallFrameA.have_range g (proj1 (rights mode))) as h32.
  assert (sk:rw_cells psegsAS m (p+112) [C8 (wz (gz_skip g))]) by exact (GzipUngetcCallA.field m p _ 112%nat _ cells eq_refl).
  rewrite mode in modecell;rewrite again in againcell. set (top:=ac_s1 F) in *. set (lo:=ac_lo F) in *.
  pose proof (E.enter_with_skip (gz_skip g) ltac:(lia) ret (wz top) (wz (ac_gp F)) thread t0 t1 t2 (wz (ac_sp F)) (wz top) (wz p) n
    a3 a4 a5 a6 a7 (wz FB) (wz (shadow_of FB)) (wz (V_A F)) (wz 2) (wz p) (wz (FB+208)) (wz n)
    s9 s10 (wz SHB) t3 t4 t5 t6 fr fc m R p lo (gz_err g) (gz_have g)
    ptr above block hfp base geo area apart valid stack modecell errcell havecell againcell sk e32 h32 allowed width) as enter.
  rewrite topw in enter,geo,area,apart.
  assert (kept:forall mx,munch [(top-176,top)] m mx -> gz_blkA mx p).
  { intros mx edits. eapply gz_blkA_munch;[pose proof (proj1 (proj1 slot));lia| |exact block|exact edits].
    intros x band. pose proof geo as (_ & _ & _ & high & _). cbn [outside];split;[lia|exact Logic.I]. }
  eapply evtF_cut;[exact enter|]. intros cut (m1 & junk & -> & saved & edits1 & good1 & free1 & wm1).
  eapply evtF_cut;[eapply W.start;[exact (kept _ edits1)|exact hfp|exact geo|exact area|exact apart|exact good1|exact free1|exact saved|lia]|].
  intros cut (mx & junk' & -> & saved' & edits2 & wm2 & good & free).
  pose proof (munch_trans _ _ _ _ edits1 edits2) as edits. pose proof (wmono_trans _ _ _ _ wm1 wm2) as wm.
  destruct (GzipGetsRefillFrameA.ready resv D F FB R d0 d s m c sv la lib er p g fc mx
      depth ctx fp room opened hand form runtime edits wm good) as (pre & pin & handx & old).
  apply evtF_done. exists la,lib,er,junk',s9,s10,mx,t0,t1,t2,a5,a6,a7,t3,t4,t5,t6,fr.
  split;[reflexivity|]. refine (conj opened (conj hand (conj pre (conj pin (conj handx _))))).
  split.
  - exact (conj (kept _ edits) (conj (conj saved' (conj free (conj good (conj geo area)))) (conj (or_introl apart) hfp))).
  - exact (conj eq_refl (conj topw (conj edits (conj wm old)))).
Qed.

Lemma fetch {rc:runConstT} resv D F FB R d s m c p g n fc ms :
  gz_mode g=GZ_READ -> gz_have g=0 -> (gz_eof g=0 \/ gz_avail_in g<>0) ->
  reached false resv D F FB R d s m c p g n fc ms -> evtF psegsAS R (reached true resv D F FB R d s m c p g n fc) ms.
Proof.
  intros mode empty live (la & lib & er & junk & s9 & s10 & mx & t0 & t1 & t2 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr &
    -> & opened & oldhand & pre & pin & hand & saved & rest).
  pose proof saved as (block & (_ & _ & _ & _ & area) & _ & hfp).
  pose proof (proj1 (proj1 hand)) as rep.
  pose proof rep as (pa & ma & ia & oa & nx & stream & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 & _ & cells & _).
  pose proof (GzipReadCallFrameA.status_fields _ _ _ _ rep) as (ranges & _ & _ & _ & _ & havecell).
  rewrite empty in havecell.
  pose proof ranges as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & e32 & _).
  assert (a32:0<=gz_avail_in g<2^32) by (unfold gz_ranges,gz_u32 in ranges;tauto).
  assert (efcell:rw_cells psegsAS mx (p+88) [C4 (wz (gz_eof g))]).
  { pose proof (GzipUngetcCallA.field mx p _ 88%nat _ cells eq_refl) as cell.
    change (rw_cells psegsAS mx (p+88) [C4 (wz (GzStateP.pick (GzStateP.gz_rd g) (gz_eof g) ef))]) in cell.
    unfold GzStateP.gz_rd in cell;now rewrite mode,Z.eqb_refl in cell. }
  assert (acell:rw_cells psegsAS mx (p+144) [C4 (wz (gz_avail_in g))]) by exact (GzipUngetcCallA.field mx p _ 144%nat _ cells eq_refl).
  eapply evtF_mono;[eapply W.call_fetch;[exact block|exact hfp|exact (proj1 area)|exact havecell|exact efcell|exact acell|exact e32|exact a32|exact live]|].
  intros last ->. exists la,lib,er,junk,s9,s10,mx,t0,t1,t2,a5,a6,a7,t3,t4,t5,t6,fr.
  exact (conj eq_refl (conj opened (conj oldhand (conj pre (conj pin (conj hand (conj saved rest))))))).
Qed.
