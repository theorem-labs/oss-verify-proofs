(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Walk Cells Frame ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzipBufferedGets.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU SAUSpFrame GzHandleSAU ShadowA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzWriteSAU GzRepsCAU LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU ABase AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA GzRhinvCAU LibRepA DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrGetsContextAU DriverAstrRepAU GzipGetsOneInputsAU GzipGetsBufferedEntryAU
  GzipGetsRefillWalkAU GzipGetsRefillFrameAU GzipGetsPublicEntryAU GzRdOpsNrLeafPfAU
  GzipFetchCallerFrameAU GzipGetcCallerAU GzipRuntimePinAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A43_proof GzipReadFrameA.
Import ListNotations.
Local Open Scope Z_scope.

Module E := GzipGetsBufferedEntryAU.
Module W := GzipGetsRefillWalkAU.
Module FC := GzipFetchCallerFrameAU.
Module Op := SA_A43_proof.
Module I := GzipGetsOneInputsAU.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAUS.d_sc_io.
Local Notation ret := (wz DriverAstrGetsContextAU.SA43_RET_GETS).
Local Notation back := (wz (AddrAUS.f_gzgets+404)).
Local Notation thread := (wz RATP_A).
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).

Definition outer F FB p n junk s9 := E.slots junk p n 3 ++
  GzipReadFrameA.grd_savedA (wz (V_A F)) (wz SHB) s9 (wz (FB+208)) (wz p) (wz n) (wz 2) (wz FB)
    (wz (shadow_of FB)) (wz FB) (wz (ac_s1 F)) (wz (ac_sp F)) ret.

Definition at_fetch {rc:runConstT} resv D F FB R d s m c p g n fc ms :=
  let top:=ac_s1 F in let lo:=ac_lo F in
  exists la lib er junk s9 mx t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr,
    ms=MS (W.loop_regs p top back (wz (ac_gp F)) thread t0 t1 t2 (wz p) (wz n) (wz (-5)) a3 a4 a5 a6 a7 (wz io) (wz SHB) (wz p) (wz (FB+208)) (wz 0) (n-1) t3 t4 t5 t6)
      fr (wz AddrAUS.f_gz_fetch) fc None mx (seg_rom psegsAUS) /\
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
  GzipBufferedGets.accepted g -> gz_have g=0 -> 1<n<=32768 -> frm0 fc ->
  (exists m0,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m0 /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 m) ->
  GzipGetsPublicEntryAU.callsite F FB p n fc m ms -> evtF psegsAUS R (at_fetch resv D F FB R d s m c p g n fc) ms.
Proof.
  intros depth ctx state room slot payload allowed empty width form runtime
    (t0 & t1 & t2 & a3 & a4 & a5 & a6 & a7 & s9 & t3 & t4 & t5 & t6 & fr & ->).
  pose proof ctx as (ok & upper & fb & slen & _). pose proof state as (fp & mc & frame & fake).
  pose proof room as (_ & _ & _ & inv).
  destruct (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) mc) as [ordinary format].
  destruct (I.selected_handle F FB R d s m c i e g p ordinary inv slot payload) as (la & lib & er & opened & hand).
  destruct (I.inputs F FB R d s m c sv i e g p 144 ltac:(unfold ARM_STACK_A,SAU_DS_FRAME;lia)
    ok upper fb slen fp ordinary frame fake inv slot payload allowed) as
    (byte0 & ptr & above & block & hfp & base & geo & area & apart & valid & stack & modecell & errcell &
     havecell & againcell & skipcell & e32 & h32 & guard & dest & shadow & sfp & topw).
  set (top:=ac_s1 F) in *. set (lo:=ac_lo F) in *.
  pose proof (E.enter ret (wz top) (wz (ac_gp F)) thread t0 t1 t2 (wz (ac_sp F)) (wz top) (wz p) n a3 a4 a5 a6 a7
    (wz FB) (wz (shadow_of FB)) (wz FB) (wz 2) (wz n) (wz p) (wz (FB+208)) s9 (wz SHB) (wz (V_A F)) t3 t4 t5 t6
    fr fc m R p lo (gz_err g) (gz_have g) ptr above block hfp base geo area apart valid stack modecell errcell havecell
    againcell skipcell e32 h32 guard ltac:(lia)) as enter.
  rewrite topw in enter,geo,area,apart,stack.
  assert (kept:forall mx,munch [(top-144,top)] m mx -> wmono psegsAUS m mx ->
       gz_blkA mx p /\ rw_cells psegsAUS mx p [C4 (wz 0)]).
  { intros mx edits mono. split.
    - eapply gz_blkA_munch;[exact (Z.lt_le_incl _ _ (proj1 (proj1 slot)))| |exact block|exact edits].
      intros x band. pose proof geo as (_ & _ & _ & high & _). cbn [outside];split;[lia|exact Logic.I].
    - rewrite empty in havecell. eapply rw_cells_transport;[exact havecell|exact edits|exact mono|].
      cbn [disjoint_from cells_size csize];intuition lia. }
  eapply evtF_cut;[exact enter|]. intros cut (mx & junk & -> & saved' & edits & good & free & wm).
  destruct (kept mx edits wm) as (blockx & none).
  unfold E.loop_state. replace (shadow_of p+2) with (shadow_of (p+16)) by (unfold shadow_of;rewrite !Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
  replace (shadow_of p+1) with (shadow_of (p+8)) by (unfold shadow_of;rewrite !Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
  change (evtF psegsAUS R (at_fetch resv D F FB R d s m c p g n fc) (MS (W.loop_regs p top ret (wz (ac_gp F)) thread t0 t1 t2 (wz io) (wz n) (wz (-5))
    a3 a4 a5 a6 a7 (wz io) (wz SHB) (wz p) (wz (FB+208)) (wz SHB) (n-1) t3 t4 t5 t6) fr (wz (AddrAUS.f_gzgets+380)) fc None mx (seg_rom psegsAUS))).
  eapply evtF_mono;[eapply W.call_empty;[exact blockx|exact hfp|exact (proj1 area)|exact none]|].
  intros ms ->. unfold at_fetch;fold top lo.
  destruct (GzipGetsRefillFrameAU.ready resv D F FB R d0 d s m c sv la lib er p g fc mx
      depth ctx fp room opened hand form runtime edits wm good) as (pre & pin & handx & old).
  exists la,lib,er,junk,s9,mx,t0,t1,t2,a3,a4,a5,a6,a7,t3,t4,t5,t6,fr.
  split;[reflexivity|]. refine (conj opened (conj hand (conj pre (conj pin (conj handx _))))).
  split.
  - exact (conj blockx (conj (conj saved' (conj free (conj good (conj geo area)))) (conj (or_introl apart) hfp))).
  - exact (conj eq_refl (conj topw (conj edits (conj wm old)))).
Qed.
