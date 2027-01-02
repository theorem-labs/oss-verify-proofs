(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipGetc Require Results.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzRdSFuel.
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA SASpFrame ArmStmtSA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzCallInstSA GzWriteSA LibRepFullA GzRepsCA ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AInstanceFSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require FrameOccA RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA ArmFrameEntSA LibRepA DriverRuntimeKitA GzRhinvCA LibLawsStateA LibRepAP LblNoDupA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipLocaleA GzArmCallSA GzipRestoreA.

Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.
Module B := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.
Module M := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.
Module Kit := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.DriverRuntimeKitA.
Module O := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameOccA.
Module Rt := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.
Module Law := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibLawsStateA.
Module Lib := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepAP.
Module Id := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LblNoDupA.
Module Zd := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdRepA.
Module Zi := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.ZiRepA.
Module Zt := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.
Module AF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmFrameEntSA.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
Local Notation gd := GzRepsCA.gz_defrepCA.
Local Notation gi := GzRepsCA.gz_infrepCA.
Local Notation rh := GzRhinvCA.gz_rhinvCA.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAS.
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzWKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdOpsM GzBoundS GzBoundS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Spec Require GzipGetcSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetcCallerA GzipGetcIdleA GzipGetcMacroA
  GzipGetcMacroPostA GzipGetcRepresentationA GzWriteIdlePfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
Module Site := GzipGetcSiteA.
Module FP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.
Local Notation pc off := (wz (AddrAS.f_dsl_step+off)).
Local Notation handle := (GzWriteSA.gz_ahandleA gd gi rh).

Local Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require D_DISPATCH_proofSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetcPublicBufferedA GzipGetcRouteA GzipGetcNativeA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM.
Module IK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Definition return_address bit := AddrAS.f_dsl_step+(if bit=?0 then 0x3e04 else 0x183c).
Definition saved9 (F:actxA) (bit:Z) (s9:word) := if bit=?0 then s9 else s9.
Definition rejected g := gz_mode g<>GZ_READ \/ (GzReadM.gz_serious g=true /\ gz_again g=0 /\ gz_have g=0).
Definition buffered g := gz_mode g=GZ_READ /\ gz_again g=0 /\ 0<gz_have g.
Section Public.
Context {rc:runConstT} (resv:list (Z*Z)).
Variables (F:actxA) (FB:Z) (R:ExecF.footprint) (d:DS) (s:PStateA) (m:word->option byte) (c:vmc) (sv:list word) (idx:N) (e:DslState.handle zobj) (g:gzst) (p bit:Z)
  (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) (fr:bvmap 5 word) (fc:bv 32).
Local Notation ret := (wz (return_address bit)).
Local Notation X := (fun a:Z=>p<=a<p+24).
Local Notation regs r x0 v0 v1 v2 x1 x2 x3 x4 x5 x6 x7 v3 v4 v5 v6 :=
  (arm_regsSA F FB (wz 2) r (wz (ac_gp F)) (wz RATP_A) v0 v1 v2 x0 x1 x2 x3 x4 x5 x6 x7
    (wz p) s7 s8 (saved9 F bit s9) s10 (wz ShadowA.SHB) v3 v4 v5 v6).
Local Notation after := (Site.after F FB R d m sv idx (DslState.h_n e) p bit).
Hypotheses (ok:actx_okA F) (stack:ac_sp F=ac_s1 F+SA_DS_FRAME) (block:B.ablk FB (FB+1024))
  (len:length sv=13%nat) (fp:fpA F R) (mem:MemInvAc lr hp AI (arm_ctxA F FB) R d s m c)
  (frame:exists lo mid,dframeA F FB lo mid sv m) (fake:dfkA FB m) (inv:dinv d) (cursor:d_pc d<=d_fe d)
  (room:d_alloc_n d+ARM_TICKS_MAX<2^31) (frm:frm0 fc) (src:ShadowGzipHandle.source d c idx e g p) (choice:0<=bit<2).
Lemma completed la lib val g' mm i0 i1 i2 y1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6 :
  M.MemInvAo lr hp AI (arm_ctxA F FB) R d s m c la lib (wz (zt_errno (d_t d))) -> handle m d lib p g ->
  handle mm d lib p g' -> GzipGetcIdleA.native_post 4224 (wz (ac_s1 F)) (wz RATP_A) (ac_L F) R (ac_lb F++la) lib
    (ac_fk (arm_ctxA F FB)) X (ac_lo F) m s d mm lib fc (ac_ab F) R ->
  gz_mode g'=gz_mode g -> gz_blks g'=gz_blks g -> GzBoundS.gz_runU (d_steps d) g' -> -2^31<=val<2^31 ->
  ExecF.evtF image R (after ((val,g'),d) s R)
    (MS (regs ret (wz val) i0 i1 i2 y1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6) fr (ret_pc ret) fc None mm (seg_rom image)).
Proof.
  intros opened hand updated post mode blocks bound width.
  pose proof (GzipGetcIdleA.restore F FB R d s m mm c la lib sv idx e p g g' 4224 fc ok stack block len fp opened frame fake inv cursor room
    src hand updated mode blocks bound ltac:(unfold ARM_STACK_A,SA_DS_FRAME;lia) (GzipGetcIdleA.basic_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ post)) as
    (fp' & mem' & frame' & fake' & kept & ticks & valid & located).
  pose proof src as (_ & _ & _ & _ & _ & _ & ptr).
  assert (cases:bit=0 \/ bit=1) by lia. destruct cases as [zero|one];rewrite ?zero,?one in *;unfold saved9,return_address;
    cbn [Z.eqb];unfold arm_regsSA.
  - replace (ret_pc _) with (pc 0x3e04) by (apply bv_eq;vm_compute;reflexivity).
    apply GzipGetcRouteA.empty_return, ExecF.evtF_done. unfold Site.after.
    exists 0,c,mm,fc,fr,(pc 0x3e04),i0,i1,i2,(wz val),y1,y2,y3,y4,y5,y6,y7,s8,s9,s10,(wz ShadowA.SHB),i3,i4,i5,i6.
    split;[reflexivity|]. split;[exact frm|]. split;[exact width|]. split;[apply FP.fpk_refl|].
    do 6 (split;[assumption|]). split;[lia|]. exact (conj valid (conj located ptr)).
  - replace (ret_pc _) with (pc 0x183c) by (apply bv_eq;vm_compute;reflexivity).
    apply GzipGetcRouteA.public_return, ExecF.evtF_done. unfold Site.after.
    exists 0,c,mm,fc,fr,(pc 0x183c),i0,i1,i2,(wz val),y1,y2,y3,y4,y5,y6,y7,s8,s9,s10,(wz ShadowA.SHB),i3,i4,i5,i6.
    split;[reflexivity|]. split;[exact frm|]. split;[exact width|]. split;[apply FP.fpk_refl|].
    do 6 (split;[assumption|]). split;[lia|]. exact (conj valid (conj located ptr)).
Qed.
Theorem pure :
  H.aresv_ok (ac_L F) resv -> (exists m0,Kit.kit m0 /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 m) ->
  (bit=0 -> gz_have g=0) -> GzBoundS.gz_runU (d_steps d) g -> rejected g \/ buffered g ->
  impl R (Site.read resv (Z.to_N bit) g d) s after
    (MS (regs ret (wz p) t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) fr (wz AddrAS.f_gzgetc) fc None m (seg_rom image)).
Proof.
  intros reserved kit empty bound which. pose proof src as (pv & _).
  destruct (GzipGetcCallerA.source F FB R d s m c idx e g p mem inv src) as (la & lib & opened & hand).
  assert (even:bv_unsigned ret mod 2=0) by (unfold return_address;destruct (bit=?0);reflexivity).
  destruct (GzipGetcCallerA.ready resv F FB R d s m c la lib ret fc 4224 0 ok stack fp opened inv ltac:(unfold ARM_STACK_A,SA_DS_FRAME;lia)
    ltac:(unfold ARM_TICKS_MAX in room;lia) frm even reserved kit) as (pre & free).
  assert (same:Site.read resv (Z.to_N bit) g=Site.read resv 1 g).
  { unfold Site.read. f_equal. apply (GzipGetc.Results.select_empty g (Z.to_N bit)
      GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g)). intro zero. apply empty. lia. }
  rewrite same. unfold Site.read,arm_regsSA. cbn [N.eqb].
  apply D_DISPATCH_proofSA.implMDA_evtF_postSA. destruct which as [bad|(read & again & count)].
  - eapply IK.implMDA_mono.
    { eapply (GzipGetcNativeA.rejected resv 4224) with (X:=X) (p:=p);try solve [eassumption|lia|apply wa_unsigned;lia]. }
    intros [[val gx] dx] sx Rx ms (result & -> & -> & -> & i0 & i1 & i2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & i3 & i4 & i5 & i6 & mm & -> & post & updated).
    injection result as -> ->. cbn [fst snd] in *. eapply completed;try solve [eassumption|reflexivity|lia].
  - eapply IK.implMDA_mono.
    { eapply (GzipGetcPublicBufferedA.no_retry resv 4224) with (X:=X) (p:=p);try solve [eassumption|lia|apply wa_unsigned;lia|intros a inside;exact inside]. }
    intros [[val gx] dx] sx Rx ms (result & -> & -> & -> & i0 & i1 & i2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & i3 & i4 & i5 & i6 & mm & -> & post & updated).
    injection result as -> ->. cbn [fst snd] in *. eapply completed;try solve [eassumption|reflexivity].
    + eapply GzipGetcIdleA.bounded;try eassumption.
      exact (proj1 (proj2 (proj2 (proj2 (GzWriteIdlePfA.gzwi_cellsA gd gi _ _ _ _ (proj1 (proj1 hand))))))).
    + cbn [fst snd]. pose proof opened as (_ & _ & _ & _ & _ & heap & _). rewrite <-GzArmCallSA.gz_blocks_armA in heap.
      pose proof (GzipGetcRepresentationA.pending _ _ _ _ _ _ _ _ _ _ heap hand read count) as (_ & _ & byte & _);lia.
Qed.
End Public.
