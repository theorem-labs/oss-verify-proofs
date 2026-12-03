(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzReadM GzReadRun GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS GzDcL0 GzDcVS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import AddrAUS DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDecompRefillTurnAU GzipDecompRefillEofAU
 GzipDecompUserHandleAU.
Import ListNotations. Local Open Scope Z_scope.
Module Turn:=GzipDecompRefillTurnAU. Module Call:=Turn.Call. Module Steps:=Call.Steps.
Module Eof:=GzipDecompRefillEofAU. Module Report:=Eof.Report.
Local Notation img:=psegsAUS.
Local Notation wz:=(Z_to_bv 64).
Local Notation DS:=(DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Local Notation tab d lib:=(bmapA (DState.d_blocks d) lib).
Local Notation impl:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation lift resv:=(ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation bytes m base acc:=(rw_cells img m base [CB (length acc) (Stdio.to_bytes acc)]).
Local Notation used acc:=(Z.of_nat (length acc)).
Definition destination (d:DS) lib g base n:=
  exists bo oo k,gz_out g=Some (bo,oo) /\ tab d lib bo=Some k /\ ab3_addr k=base /\ n<=ab3_size k.
Lemma output_block g b o : gz_out g=Some (b,o) -> In b (gz_blks g).
Proof. intro E;unfold gz_blks;rewrite E;apply in_or_app;right;apply in_or_app;right;now left. Qed.

Section Continuing.
Context {rc:runConstT} (resv:list (Z*Z)).
Lemma output D L R m d lb lib fk tp top lo B p g saved code h sx dx Rx mx libx fc' base acc cap :
  Call.carried resv D L R m d lb lib fk tp top lo B p g saved code h sx dx Rx mx libx fc' ->
  Turn.current d dx g h -> destination d lib g base (used acc) -> bytes m base acc ->
  rw_cells img m (p+160) [C8 (wz (base+used acc))] -> rw_cells img m (p+168) [C4 (wz (cap-used acc))] ->
  destination dx libx h base (used acc) /\ bytes mx base acc /\
  rw_cells img mx (p+160) [C8 (wz (base+used acc))] /\ rw_cells img mx (p+168) [C4 (wz (cap-used acc))].
Proof.
  intros (_ & _ & _ & _ & maps & cursors & buf & _) (_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & out & _) & _)
    (bo & oo & obj & initial & old & address & bound) held next left.
  assert (new:gz_out h=Some (bo,oo)) by now rewrite out.
  split.
  - exists bo,oo,obj. split;[exact new|]. rewrite (maps bo (output_block _ _ _ initial) (output_block _ _ _ new)). auto.
  - split;[|split].
    + eapply (GzipDecompUserHandleAU.cells_eq_onYA m mx _ _ held). intros a range.
      apply (buf bo oo obj initial old); cbn [cells_size csize] in range;lia.
    + eapply (GzipDecompUserHandleAU.cells_eq_onYA m mx _ _ next). intros a range;apply cursors;cbn in range;lia.
    + eapply (GzipDecompUserHandleAU.cells_eq_onYA m mx _ _ left). intros a range;apply cursors;cbn in range;lia.
Qed.

Lemma stopped D L R m d lb lib fk gp tp top lo B p g cap mid previous saved code h gs dx sx Rx ms value :
  Call.returned resv D L R m d lb lib fk gp tp top lo B p g cap mid (wz previous) saved code h gs ((code,h),dx) sx Rx ms ->
  ((code= -1 /\ value=gz_err h) \/ (code=0 /\ gz_avail_in h=0 /\ gz_again h<>0 /\ value=previous)) ->
  exists u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 fr fc mx lx,
    ms=Call.Walk.gdc_at_msAU (AddrAUS.f_gz_decomp+668) p cap (wz value) (wz previous)
      Steps.link gp tp u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 fr fc mx top /\
    Call.carried resv D L R m d lb lib fk tp top lo B p g saved code h sx dx Rx mx lx fc.
Proof.
  intros (_ & _ & _ & _ & _ & _ & u0 & u1 & u2 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & fr & fc & mx & lx & cut & carry)
    [[-> ->]|[-> [empty [again ->]]]];unfold Steps.reached in cut;cbv zeta in cut.
  - cbn [Z.eqb Pos.eqb] in cut. destruct cut as (b0 & b1 & at_pc).
    exists u0,u1,u2,b0,b1,b2,b3,b4,b5,b6,b7,u3,u4,u5,u6,fr,fc,mx,lx;auto.
  - rewrite empty,(proj2 (Z.eqb_neq _ _) again) in cut;cbn [Z.eqb] in cut. destruct cut as (b0 & b1 & at_pc).
    exists u0,u1,u2,b0,b1,b2,b3,b4,b5,b6,b7,u3,u4,u5,u6,fr,fc,mx,lx;auto.
Qed.

Theorem eof tgt f D L R m d lb lib fk gp tp top lo B p g cap mid previous acc saved h gs dx sx Rx ms
    (Q:(Z*list Z*gzst)*DS->ModelA.PStateA->footprint->machine_state->Prop) :
  GzStackDepthsSA.GZERROR_STACK_SA<=D -> Steps.N.nrl_geoA 160 top lo ->
  top<=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L ->
  Z.of_nat (cells_size saved)=160 -> 0<p<2^64 ->
  Call.returned resv D L R m d lb lib fk gp tp top lo B p g cap mid (wz previous) saved 0 h gs ((0,h),dx) sx Rx ms ->
  Turn.current d dx g h -> gz_avail_in h=0 -> gz_again h=0 ->
  (forall mx libx fc' h' gs' d' s' R' final,
    Call.carried resv D L R m d lb lib fk tp top lo B p g saved 0 h sx dx Rx mx libx fc' ->
    Report.returned false 984 D L Rx mx dx lb libx fk gp tp top lo B p h cap mid (wz previous) saved
      h' gs' (h',d') s' R' final ->
    impl R' (lift resv (fun _=>GzDcL0.dtail tgt (previous,acc,h')) d') s' Q final) ->
  impl Rx (lift resv (fun hk=>ZIface.sbind (GzDcL0.drest hk f cap previous acc (0,h)) (GzDcL0.dtail tgt)) dx) sx Q ms.
Proof.
  intros deep geo ceiling width pointer
    (_ & _ & _ & _ & _ & _ & u0 & u1 & u2 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & fr & fc & mx & lx & cut & resources)
    (_ & _ & _ & _ & tick & _ & rd & wd & _) no_input no_retry finish.
  pose proof resources as (_ & _ & owned & hand & _ & _ & _ & saved' & _ & next).
  destruct (next (Report.link 984) GzOpenS.GZERROR_TICKS eq_refl tick) as [entry pin].
  unfold Steps.reached in cut;cbv zeta in cut;rewrite no_input,no_retry in cut;cbn [Z.eqb] in cut;subst ms.
  eapply (Eof.run resv tgt f D L Rx mx sx dx lb lx fk gp tp u0 u1 u2 b3 b4 b5 b6 b7 u3 u4 u5 u6 fr fc
    top lo B p h cap mid previous acc saved Q);try assumption.
  - exact (proj1 (proj1 hand)).
  - exact (proj1 (proj1 rd)).
  - intros h' gs' d' s' R' final report;eapply finish;[exact resources|exact report].
Qed.
End Continuing.
