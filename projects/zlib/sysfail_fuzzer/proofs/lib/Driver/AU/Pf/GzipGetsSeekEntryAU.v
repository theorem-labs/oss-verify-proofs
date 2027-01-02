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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU SAUSpFrame GzHandleSAU ShadowA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzWriteSAU GzRepsCAU LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA GzRhinvCAU LibRepA DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrGetsContextAU DriverAstrRepAU GzipGetsOneInputsAU GzipGetsSeekHeadAU
  GzipGetsRefillFrameAU GzipGetsPublicEntryAU
  GzipFetchCallerFrameAU GzipGetcCallerAU GzipRuntimePinAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A43_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzUngetcRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipReadBufferLoopEndAU GzipGetsRetryEntryAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipReadFieldsAU.
Import ListNotations.
Local Open Scope Z_scope.

Module E := GzipGetsSeekHeadAU.
Module FC := GzipFetchCallerFrameAU.
Module Op := SA_A43_proof.
Module I := GzipGetsOneInputsAU.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAUS.d_sc_io.
Local Notation ret := (wz DriverAstrGetsContextAU.SA43_RET_GETS).
Local Notation back := (wz (AddrAUS.f_gzgets+304)).
Local Notation thread := (wz RATP_A).
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).

Local Notation outer := GzipGetsRetryEntryAU.outer.

Definition reached {rc:runConstT} resv D F FB R d s m c p g n fc ms :=
  let top:=ac_s1 F in let lo:=ac_lo F in
  exists la lib er junk s9 mx t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr,
    ms=MS (mkR back (wz (top-144)) (wz (ac_gp F)) thread t0 t1 t2 (wz n) (wz 0) (wz p) (wz 0) (wz (-5)) a3 a4 a5 a6 a7
      (wz p) (wz (shadow_of FB)) (wz FB) (wz io) (wz SHB) (wz p) (wz (FB+208)) s9 (wz SHB) (wz (V_A F)) t3 t4 t5 t6)
      fr (wz AddrAUS.f_gz_skip) fc None mx (seg_rom psegsAUS) /\
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo lr hp AI (arm_ctxA F FB) R d s m c la lib er /\ handle m d lib p g /\
    GzipGetcCallerAU.pre resv D 0 (ac_L F) R mx s d (ac_lb F++la) lib (ac_fk (arm_ctxA F FB))
      ret (wz top) thread fc lo (ac_ab F) /\ GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU mx thread /\
    handle mx d lib p g /\ FC.saved FC.gzgets p mx R top lo (outer F FB p n junk s9) /\
    Z.of_nat (cells_size (outer F FB p n junk s9))=144 /\ bv_unsigned (wz top)=top /\
    munch [(top-144,top)] m mx /\ wmono psegsAUS m mx /\
    exists old,rw_cells psegsAUS m io [CB 32769 old] /\ rw_cells psegsAUS mx io [CB 32769 old].

Theorem run {rc:runConstT} resv D F FB R d0 d s m c sv i e g p n fc ms :
  4528<=D<=ARM_STACK_A-SAU_DS_FRAME -> DriverAstrGetsContextAU.ctx resv F FB sv -> GzipGetsPublicEntryAU.state_for DriverAstrRepAU.rep F FB R d s m c sv ->
  Op.room43 d0 0 d -> Op.hslot43 d c i e p -> h_p e=Some (DslZlibS.ZO_gz g) ->
  gz_mode g=GZ_READ -> gz_again g=0 -> 0<gz_skip g -> (gz_err g=0 \/ gz_err g= -5 \/ 0<gz_have g) -> 1<=n<=32768 -> frm0 fc ->
  (exists m0,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m0 /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 m) ->
  GzipGetsPublicEntryAU.callsite F FB p n fc m ms -> evtF psegsAUS R (reached resv D F FB R d s m c p g n fc) ms.
Proof.
  intros depth ctx state room slot payload mode again pending allowed width form runtime
    (t0 & t1 & t2 & a3 & a4 & a5 & a6 & a7 & s9 & t3 & t4 & t5 & t6 & fr & ->).
  pose proof ctx as (ok & upper & fb & slen & _). pose proof state as (fp & mc & frame & fake).
  pose proof room as (_ & _ & _ & inv).
  destruct (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) mc) as [ordinary format].
  destruct (I.geometry F FB R d s m c sv i e g p 144 ltac:(lia) ok upper fb slen fp ordinary frame fake inv slot payload)
    as (la & lib & er & opened & hand & ptr & above & block & hfp & base & geo & area & apart & valid & stack & topw).
  pose proof hand as [(rep & rights & _) own].
  pose proof rep as (pa & ma & ia & oa & nx & stream & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 & _ & fields & _).
  pose proof (GzipReadFieldsAU.status_fields _ _ _ _ rep) as (ranges & _ & modecell & errcell & againcell & havecell).
  pose proof (GzUngetcRepP.ranges_facts g ranges) as (_ & _ & skrange & _).
  pose proof ranges as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & e32 & _).
  pose proof (GzipReadFieldsAU.have_range g (proj1 (rights mode))) as h32.
  pose proof (GzipReadBufferLoopEndAU.field m p _ 112%nat (C8 (wz (gz_skip g))) fields eq_refl) as skipcell.
  rewrite mode in modecell;rewrite again in againcell. set (top:=ac_s1 F) in *. set (lo:=ac_lo F) in *.
  pose proof (E.enter ret (wz top) (wz (ac_gp F)) thread t0 t1 t2 (wz (ac_sp F)) (wz top) (wz p) n a3 a4 a5 a6 a7
    (wz FB) (wz (shadow_of FB)) (wz FB) (wz 2) (wz n) (wz p) (wz (FB+208)) s9 (wz SHB) (wz (V_A F)) t3 t4 t5 t6
    fr fc m R p lo (gz_err g) (gz_have g) (gz_skip g) ptr above block hfp base geo area apart valid stack modecell errcell havecell againcell skipcell ltac:(lia) e32 h32 allowed width) as enter.
  rewrite topw in enter,geo,area,apart.
  eapply evtF_cut;[exact enter|]. intros cut (mx & junk & -> & saved & edits & good & free & wm).
  assert (kept:gz_blkA mx p).
  { eapply gz_blkA_munch;[pose proof (proj1 (proj1 slot));lia| |exact block|exact edits].
    intros x band. pose proof geo as (_ & _ & _ & high & _). cbn [outside];split;[lia|exact Logic.I]. }
  destruct (GzipGetsRefillFrameAU.ready resv D F FB R d0 d s m c sv la lib er p g fc mx
      depth ctx fp room opened hand form runtime edits wm good) as (pre & pin & handx & old).
  apply evtF_done. exists la,lib,er,junk,s9,mx,t0,t1,t2,a3,a4,a5,a6,a7,t3,t4,t5,t6,fr.
  split;[reflexivity|]. refine (conj opened (conj hand (conj pre (conj pin (conj handx _))))).
  split.
  - exact (conj kept (conj (conj saved (conj free (conj good (conj geo area)))) (conj (or_introl apart) hfp))).
  - exact (conj eq_refl (conj topw (conj edits (conj wm old)))).
Qed.
