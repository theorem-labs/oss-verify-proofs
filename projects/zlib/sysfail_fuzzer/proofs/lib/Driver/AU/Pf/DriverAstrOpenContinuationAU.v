(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrOpenFilingAU DriverAstrOpenFrameAU DriverAstrOpenReportedAU DriverAstrRepAU.
 
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Arr Cells Mem AddrEval Step Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require gzopen_siteOSU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A35_note SU_A35_lib SU_A36_note.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AFpZone AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA DriverRuntimeKitA DriverCloseSiteA ArmFrameKitSA ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipOpenCarryAU GzipOpenMeasureAU GzipOpenPrintAU GzipOpenOutcomeAU GzipOpenReportedAU
  GzipOpenReportAU GzipOpenReportWalkAU GzipOpenFilingAU GzipOpenEffectsAU CoreCallsAU GzipInitHeadAU MessageStringAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation wz := (Z_to_bv 64).
Definition status (r:option GzStateS.gzst) : Z := match r with Some _=>1 | None=>0 end.
Definition path_tail {rc:runConstT} resv (path mode:list Z) rw r (d:DS) := bindD (znote psa_so set_so_psa
   (SU_A35_note.go35_line mode (zlength path) (status r) (sysm_nfds (zt_sys (d_t d))))) (fun _=>GzipOpenOutcomeAU.action resv r rw) d.
Definition fd_tail {rc:runConstT} resv src desc mode rw r (d:DS) := bindD (znote psa_so set_so_psa
   (SU_A36_note.gd36_line src desc mode (status r))) (fun _=>GzipOpenOutcomeAU.action resv r rw) d.
Section Continuation.
Context {rc:runConstT} (resv:list (Z*Z)) (native:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv).
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
Context (F:actxA) (fb:Z) (R0 R:footprint) (d0 d:DS) (s:PStateA) (m0 m:mem) (c:vmc) (sv:list word) (cl:list cell) (ticks:Z)
   (mode:list Z) (rw n p:Z) (r:option GzStateS.gzst) (nb:list (N*(AsanCtrl.aptr*Z))).
#[local] Abbreviation P := (DriverAstrOpenFrameAU.view r n p nb).
#[local] Abbreviation zeroes := [Z_to_bv 8 0;Z_to_bv 8 0].
#[local] Abbreviation regs := (arm_regsSAU F fb).
#[local] Abbreviation final k := (fun v st rng ms=>OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 rng /\ arm_postSAU DriverAstrRepAU.rep HP AI F fb k d0 m0 sv (wz (ac_gp F)) (wz RATP_A) v st rng ms).
Context (ok:actx_okA F) (stack:ac_sp F=ac_s1 F+SAU_DS_FRAME) (fake:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk fb (fb+1024)) (align:fb mod 64=0)
  (saves:length sv=13%nat) (size:cells_size cl=16%nat) (grown:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R) (before:presFA AI (arm_ctxA F fb) (winArmSAU F fb) m0 m)
  (model:mfSA ticks d0 d) (room:arm_roomA d0) (bound:0<=ticks<=48) (di:dinv d) (kit:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m) (reserve:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv)
  (pointer:GzipOpenCarryAU.pointer r p) (number:n=(if rw=?0 then GZ_R else rw)) (rw_ok:0<=rw<=2)
  (shape:match r with Some g=>gzopen_siteOSU_proof.opened_shapeG g|None=>True end)
  (ml:zlength mode+1<=8) (chars:Forall (fun x=>0<x<256) mode).
Lemma ready : 0<=p<2^64 /\ Z.b2z (0<?p)=status r /\ -2^31<=status r<2^31 /\ d_out_bytes d+239<2^63 /\
  GzipOpenReportAU.framing P /\ GzipOpenReportAU.vm_change P.
Proof.
  destruct room as ((_ & _ & out) & _). pose proof (mf_out_bytesA _ _ _ model). unfold ARM_OUT_MAX,ARM_NOTES_MAX in *.
  destruct r as [g|];cbn [DriverAstrOpenFrameAU.view GzipOpenCarryAU.pointer status] in *.
  - assert ((0<?p)=true) as pos by (apply Z.ltb_lt;lia). rewrite pos;cbn [Z.b2z].
    destruct (DriverAstrOpenFilingAU.laws resv native g n p nb pointer) as [_ frame vm kinds streams clear kill file].
    repeat first [assumption|split|lia].
  - subst p;cbn [Z.b2z]. split;[lia|]. split;[reflexivity|]. split;[lia|]. split;[lia|].
    split;[exact DriverAstrRepAU.frame|exact DriverAstrRepAU.vm].
Qed.
Lemma pathname path addr ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x21 s8 s9 s10 s11 t3 t4 t5 t6 fr fc :
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.arm_slotA P HP AI F fb R d s m c sv 768 96 cl zeroes ->
  rw_cells psegsAUS m (ac_s1 F+GzipOpenOutcomeAU.rw_off false) [C4 (wz rw)] ->
  bytes_at psegsAUS m (fb+768) (map (Z_to_bv 8) mode++[Z_to_bv 8 0]) ->
  MessageStringAU.string_data R m addr path -> zlength path<2^64 -> frm0 fc -> GzipOpenReportedAU.vm_register F s11 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (path_tail resv path mode rw r d) s (final 35%N)
    (MS (regs x21 ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz p) a1 a2 a3 a4 a5 a6 a7
      (wz addr) (wz (fb+768)) s8 s9 s10 s11 t3 t4 t5 t6) fr (wz (AddrAUS.f_dsl_step+0x0760)) fc None m (seg_rom psegsAUS)).
Proof.
  intros slot word bytes path_ok plen frm vm_reg. destruct ready as (ptr & value & status_ok & output & frame & vm).
  apply GzipInitHeadAU.gziA_implMDA_prefix. eapply (GzipOpenMeasureAU.pathname F fb R P d s m c sv cl p addr path);
    first [eassumption|idtac].
  intros mx u0 u1 u2 b6 b7 u3 u4 u5 u6 slotx pres high. apply evtF_done.
  pose proof (GzipOpenCarryAU.rw_word F m mx (GzipOpenOutcomeAU.rw_off false) rw ok stack ltac:(cbn [GzipOpenOutcomeAU.rw_off];lia) word high) as wordx.
  pose proof (GzipOpenCarryAU.mode F fb sv 96 cl _ _ R R d d s s m mx c c mode slot slotx size ml bytes) as bytesx.
  pose proof (GzipOpenCarryAU.runtime F fb sv 96 cl P R d s m mx c _ kit pres slotx) as kitx.
  assert (full:presFA AI (arm_ctxA F fb) (winArmSAU F fb) m0 mx).
  { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_trans;[exact before|]. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.presFA_weakenSA;[|exact pres];intros x loc;now right. }
  pose proof (SU_A35_lib.nfds_range35 (zt_sys (d_t d))) as fds. unfold NFD in fds. unfold path_tail,bindD.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_bind.
  - unfold GzipOpenReportedAU.vm_register in vm_reg;rewrite vm_reg,value. eapply (GzipOpenPrintAU.pathname F fb R P d s mx c sv 96 cl ok stack fake saves (or_introl eq_refl) size slotx).
    all: first [eassumption|unfold zlength in *;lia].
  - intros v sx Rx ms report. eapply (DriverAstrOpenReportedAU.finish resv native false F fb R0 R d0 d m0 mx sv cl ticks r rw n p nb _
        x21 (wz (zlength path)) (wz (fb+768)) (wz (status r)) s9 s10 s11);first [eassumption|rewrite (vm_reg : s11=wz (V_A F));eassumption].
Qed.
Lemma descriptor src desc ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 old7 s9 s10 s11 t3 t4 t5 t6 fr fc :
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.arm_slotA P HP AI F fb R d s m c sv 800 100 cl zeroes ->
  rw_cells psegsAUS m (ac_s1 F+GzipOpenOutcomeAU.rw_off true) [C4 (wz rw)] ->
  bytes_at psegsAUS m (fb+800) (map (Z_to_bv 8) mode++[Z_to_bv 8 0]) ->
  (src<4)%N -> -2^31<=desc<2^31 -> frm0 fc -> GzipOpenReportedAU.vm_register F s11 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (fd_tail resv src desc mode rw r d) s (final 36%N)
    (MS (regs (wz (Z.of_N src)) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz p) a1 a2 a3 a4 a5 a6 a7
      (wz desc) old7 (wz (fb+800)) s9 s10 s11 t3 t4 t5 t6) fr (wz (AddrAUS.f_dsl_step+0x31b0)) fc None m (seg_rom psegsAUS)).
Proof.
  intros slot word bytes small fd_ok frm vm_reg. destruct ready as (ptr & value & status_ok & output & frame & vm).
  pose proof slot as (fp & _). apply GzipInitHeadAU.gziA_implMDA_prefix. unfold arm_regsSAU.
  eapply GzipOpenReportWalkAU.descriptor_note;first [exact ptr|exact (proj1 (proj2 (proj2 fp)))|idtac].
  apply evtF_done. unfold fd_tail,bindD. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_bind.
  - unfold GzipOpenReportedAU.vm_register in vm_reg;rewrite vm_reg,value. eapply (GzipOpenPrintAU.descriptor F fb R P d s m c sv 100 cl ok stack fake saves (or_intror eq_refl) size slot).
    all: first [eassumption|lia].
  - intros v sx Rx ms report. eapply (DriverAstrOpenReportedAU.finish resv native true F fb R0 R d0 d m0 m sv cl ticks r rw n p nb _
        (wz (Z.of_N src)) (wz desc) old7 (wz (fb+800)) s9 s10 s11);first [eassumption|rewrite (vm_reg : s11=wz (V_A F));eassumption].
Qed.
End Continuation.
