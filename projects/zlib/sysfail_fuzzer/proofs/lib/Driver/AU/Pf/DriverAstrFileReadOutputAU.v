(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrNoteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr Frame RunConst Cells AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDS GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require FilingModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame RTlsA LayoutA ShadowA StdioFilesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA kill_stmtSAU StdioFilesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteS ShadowKitA ArmNoteRetStmtSA ArmNoteRetSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU GzipNoteAU BufferContractAU FileReadWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A30_note.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FileReadModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model.
From Stdlib Require Import Strings.String.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
Local Notation P := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_file.
Local Notation cap := (Z.of_N DslZlibS.FILE_GET_MAX).
Local Ltac closed := first [reflexivity|apply Z.leb_le;vm_compute;reflexivity|apply Z.ltb_lt;vm_compute;reflexivity|vm_compute;discriminate].
Lemma note_file30SA {rc : runConstT} F sp m mf bs : actx_siteA F ->
  0 <= zlength bs <= cap -> bytes_at psegsAUS m P (to_bytes bs) ->
  munch (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.noteWA F sp) m mf -> bytes_at psegsAUS mf P (to_bytes bs).
Proof.
  intros (_ & LO & _ & _ & _ & _ & _ & _ & FA & _ & _ & _ & _ & _ & VI & _) LN BY MU.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.bytes_at_munch; [exact BY|exact MU|]. intros i I.
  unfold to_bytes in I; rewrite length_map in I. unfold zlength in LN.
  assert (E : P + cap <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi) by closed.
  assert (EL : P + cap <= ATOP) by (eapply Z.le_trans; [|apply ATOP_lo]; closed).
  assert (ESH : P + cap <= SHB) by closed.
  assert (FO : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake (ac_L F)).
  { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk in FA. destruct FA as [[H _]|[H _]]; [exact H|].
    eapply Z.le_trans; [|exact H]; closed. }
  assert (NZ : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi) by closed.
  assert (SL : SHB <= shadow_of (ac_lo F)) by (unfold shadow_of; rewrite Z.shiftr_div_pow2 by lia; pose proof (@ATOP_lo rc); lia).
  assert (SF : SHB <= shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake (ac_L F))) by (unfold shadow_of; rewrite Z.shiftr_div_pow2 by lia; lia).
  assert (DF : P + cap <= RSTDOUT \/ RSTDOUT + 232 <= P) by (first [left; closed|right; closed]).
  assert (DB : P + cap <= RSTDOUT_BUF \/ RSTDOUT_BUF + 1024 <= P) by (first [left; closed|right; closed]).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.noteWA. cbn [outside fst snd]. repeat split; try exact I; lia.
Qed.

Lemma file_ranges30SA {rc : runConstT} F R n : fpA F R -> 0 <= n <= cap ->
  rng R P n /\ rng R (shadow_of P) (Z.of_nat (nshz P n)).
Proof.
  intros (_ & _ & IMG & SH & _) N. split.
  - eapply rng_sub; [exact IMG|closed|].
    assert (X : P+cap <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi) by closed. lia.
  - eapply rng_sub; [exact SH|closed|].
    assert (X : shadow_of P + Z.of_nat (nshz P cap) <= shadow_of OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi) by closed.
    assert (L : (nshz P n <= nshz P cap)%nat).
    { assert (PP : 1 <= P) by closed.
      pose proof (shr3_mono (P+n-1) (P+cap-1) ltac:(lia) ltac:(lia)) as LE. unfold nshz. lia. }
    lia.
Qed.

Lemma report_bounds30SA {rc : runConstT} : forall F sp n,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.actx_siteA F -> 0 <= n <= cap ->
  P + n + 16 <= 2^47 /\ (P + n <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ac_lo F \/ sp <= P).
Proof.
  intros F sp n (_ & LO & _) Hn.
  assert (G : P + cap <= ATOP) by (eapply Z.le_trans; [|apply ATOP_lo]; closed).
  assert (H : P + cap + 16 <= 2^47) by closed.
  split; [lia|left; lia].
Qed.


Section Output.
 Context {rc:runConstT}.
 Variables (F:actxA) (FB:Z) (R:ExecF.footprint) (d:dstate AsanCtrl.aptr zt zobj) (s:PStateA) (m:mem) (c:vmc) (sv:list word).
 Variables (bs:list Z) (ret:Z) (kind s6 s7 s8 s9 s10 s11:word).
 #[local] Abbreviation G := (arm_ctxA F FB).
 #[local] Abbreviation sp := (ac_s1 F).
 Definition post (x:unit*dstate AsanCtrl.aptr zt zobj) sy R' ms' :=
   DriverAstrNoteAU.post F FB R d s m sv ret kind s6 s7 s8 s9 s10 s11 (snd x) sy R' ms' /\ bytes_at psegsAUS (ms_mem ms') P (to_bytes bs).
 Lemma finish line (u:unit) d' sy R' ms' :
  ret_pc (wz ret)=wz ret -> actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> fpA F R ->
  List.length sv=13%nat -> (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m -> dinv d -> d_out_bytes d+239<2^63 -> zlength line<=239 -> 0<=zlength line ->
  0<=zlength bs<=cap -> bytes_at psegsAUS m P (to_bytes bs) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R R' ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.note_postA lr hp AI G d c line m sp (wz ret) (wz (ac_sp F)) (wz sp) (wz FB) (wz (shadow_of FB)) (wz FB)
    kind s6 s7 s8 s9 s10 s11 (u,d') sy R' ms' -> post (u,d') sy R' ms'.
 Proof.
  intros rpc ctx top fake fp len (lo & mid & df) fk di out lines low bound data grow raw.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ctx fake) as (site & _).
  split.
  - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmNoteRetSA.arm_note_retSA lr hp AI) as native. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmNoteRetStmtSA.arm_note_ret_stmtSA in native.
    destruct (native _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ctx top fake fp grow len df fk raw)
      as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & fr & fc & mx
       & regs & f0 & effect & inv & frame & fake' & kept & fp').
    cbn [fst snd] in effect,inv |- *. rewrite rpc in regs.
    split;[exact grow|];exists b0,fc,mx; eexists;split.
    + unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferContractAU.ret37;exists (wz ret),u0,u1,u2,b1,b2,b3,b4,b5,b6,b7,u3,u4,u5,u6,fr;exact regs.
    + split;[exact f0|];split;[exact fp'|];split;[exact inv|];split;[now exists lo,mid|];split;[exact fake'|];split;[exact kept|].
      rewrite effect. pose proof (vw_cur _ (di_wf _ di)). split;[apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmNoteRetSA.mf_vnoteA;lia|apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmNoteRetSA.dinv_vnoteA;[lia|exact out|exact di]].
  - destruct raw as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & fr & fc & mx & -> & _ & _ & _ & _ & mu & _).
    eapply (note_file30SA G sp m mx bs site bound data mu).
 Qed.
End Output.
