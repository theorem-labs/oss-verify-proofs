(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Step RunConst Arr Cells Mem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg SASpFrame RTlsA ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA A_minvA ArmLocalKitSA ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipOpenModeFrameA GzipOpenModeEntryA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations. Local Open Scope Z_scope.
#[local] Abbreviation segs := psegsAS.
#[local] Abbreviation zeros := [C1 (Z_to_bv 8 0);C1 (Z_to_bv 8 0)].
Section Prefix.
Context {rc:runConstT} (F:actxA) (fb:Z).
#[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
#[local] Abbreviation v := (V_A F).
#[local] Abbreviation sp := (ac_s1 F).
#[local] Abbreviation sh := (shadow_of fb).
Definition operands := [(v+16,v+24);(sp-64,sp);(sp+112,sp+120)].
Definition windows := (sh+100,sh+102)::operands.
Record tracked (m:mem) (c:vmc) (mx:mem) (q:Z) := {
  cursor: VAT segs mx v (set_pc c q);
  valid: mem_inv segs mx;
  changes: munch windows m mx;
  grows: wmono segs m mx
}.
Context (R:footprint) (d:dstate AsanCtrl.aptr zt zobj) (s:PStateA) (m:mem) (c:vmc)
  (la lbl:list (AsanCtrl.aptr*Z*Z)) (err:word).
Context (ok:actx_okA F) (stack:ac_sp F=sp+SA_DS_FRAME) (fake:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk fb (fb+1024)) (fp:fpA F R)
  (inv:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA AI (arm_ctxA F fb) R d s m c la lbl err).
Lemma bounds :
  Forall (GzipOpenModeFrameA.writes F fb 100) windows /\ disjoint_from windows (fb+800) 16 /\
  disjoint_from operands (sh+100) 2 /\ disjoint_from [(sh+100,sh+102)] v VSIZE.
Proof.
  pose proof ok as (_ & low & room & _). pose proof (GzipOpenModeFrameA.below F fb ok fake) as (vlow & flow & slow).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmFrameKitSA.arm_fb_apartSA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA AI F fb R d s m c la lbl err ok inv) as [_ separate].
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmLocalKitSA.fk_bandsLK fb fake). pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk_lin _ _ fake) as (_ & base & top & _).
  assert (vmarea:amem_rng v SA_V_SIZE) by (unfold actx_okA in ok;tauto).
  assert (outside_vm:sh+108<=v \/ v+SA_V_SIZE<=sh).
  { rewrite shadow_of_div. unfold amem_rng,SHB,HIGHMEM_LO in *;Z.div_mod_to_equations;lia. }
  unfold SA_DS_FRAME,ARM_STACK_A in *. unfold windows,operands,GzipOpenModeFrameA.writes.
  split;[repeat (apply Forall_cons;[cbn [fst snd];unfold SA_V_SIZE;lia|]);constructor|].
  cbn [disjoint_from]. unfold SA_V_SIZE,VSIZE in *. lia.
Qed.
Lemma operand_step (W:list (Z*Z)) mx q my r :
  tracked m c mx q -> sub_fp W operands -> munch W mx my -> wmono segs mx my ->
  mem_inv segs my -> VAT segs my v (set_pc c r) ->
  tracked m c my r /\ (rw_cells segs mx (sh+100) zeros -> rw_cells segs my (sh+100) zeros).
Proof.
  intros prev subset change mono good vc. pose proof (proj2 (proj2 bounds)) as [apart _].
  assert (narrow:munch operands mx my) by (eapply munch_weaken;eassumption).
  split.
  - constructor;[exact vc|exact good|eapply munch_trans;[exact (changes _ _ _ _ prev)|]|eapply wmono_trans;[exact (grows _ _ _ _ prev)|exact mono]].
    eapply munch_weaken;[|exact narrow]. intros addr beyond. apply (proj2 beyond).
  - intros open. eapply rw_cells_transport;[exact open|exact narrow|exact mono|exact apart].
Qed.
Lemma open_step mx q my : tracked m c mx q -> munch [(sh+100,sh+102)] mx my -> wmono segs mx my ->
  mem_inv segs my -> tracked m c my q.
Proof.
  intros prev change mono good. destruct prev as [vm _ pre grow].
  constructor;[|exact good|eapply munch_trans;[exact pre|]|eapply wmono_trans;eassumption].
  - unfold VAT in vm |- *. eapply rw_cells_transport;[exact vm|exact change|exact mono|].
    rewrite vcells_size;exact (proj2 (proj2 (proj2 bounds))).
  - eapply munch_weaken;[|exact change]. intros addr beyond. split;[apply (proj1 beyond)|exact I].
Qed.
Lemma capture mx q lo mid sv :
  fb mod 64=0 -> length sv=13%nat -> dframeA F fb lo mid sv m -> dfkA fb m ->
  dinv d -> d_pc d<=q<=d_fe d -> tracked m c mx q -> rw_cells segs mx (sh+100) zeros ->
  exists buf,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA AI (arm_ctxA F fb) R (sd_pc d q) s mx (set_pc c q) la lbl err /\
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmLocalKitSA.arm_slotA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA AI F fb R (sd_pc d q) s mx (set_pc c q) sv 800 100 [CB 16 buf] [Z_to_bv 8 0;Z_to_bv 8 0] /\
    presFA AI (arm_ctxA F fb) (winArmSA F fb) m mx /\ dinv (sd_pc d q) /\ mfSA 0 d (sd_pc d q).
Proof.
  intros align count frame fk di limit [vm good write grow] zero.
  destruct bounds as (located & apart & _).
  eapply (GzipOpenModeEntryA.start true F fb R d s m c la lbl err fp inv fk mx q windows lo mid sv);
    first [eassumption|exact apart|exact zero].
Qed.
End Prefix.
