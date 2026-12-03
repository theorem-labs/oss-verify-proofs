(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrFreadFinishAU DriverAstrFreadOutputAU DriverAstrRepAU GzipQuerySlotFrameAU.
From Stdlib Require Import List ZArith Lia Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Walk RunConst MState PropExec ZBridge Image Mem Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA VmCells DslMonad DslZlibD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame RTlsA ArmStmtSAU ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrFreadFinishAU GzipFreadQueriesAU DriverAstrFreadOutputAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmLocalKitSA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation pc off := (wz (AddrAUS.f_dsl_step+off)).
Local Notation lr := DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation buf := AddrAUS.d_sc_io.
Local Notation what := (DslBytes.s "  data"%string).
Local Notation image := psegsAUS.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Section Driver.
Context {rc:runConstT}.
Variables (F:actxA) (FB:Z) (R0:ExecF.footprint) (d0:DS) (m0:word->option byte) (sv:list word).
Local Notation pres := (presFA AI (arm_ctxA F FB) (winArmSAU F FB)).
Local Notation post := (DriverAstrFreadFinishAU.post F FB R0 d0 m0 sv).
Local Notation changes := (GzipFreadQueriesAU.changes F FB).

Local Lemma keep_spill before after off w :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
  0<=off<=88 -> (exists lo mid,dframeA F FB lo mid sv after) ->
  munch changes before after -> rw_cells image before (ac_s1 F+off) [C8 w] -> rw_cells image after (ac_s1 F+off) [C8 w].
Proof.
  intros (_ & low & room & _) sp block offset (lo & mid & frame) writes cell.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ block) as (_ & positive & top & upper).
  pose proof (@ATOP_lo rc). split.
  - eapply ro_cells_transport;[exact (proj1 cell)|exact writes|].
    unfold GzipFreadQueriesAU.changes;cbv [disjoint_from]. change (Z.of_nat (cells_size [C8 w])) with 8.
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div. unfold SHB,ARM_STACK_A,SAU_DS_FRAME in *. Z.div_mod_to_equations;intuition lia.
  - eapply Shadow.wr_at_sub;[exact (proj2 frame)|lia|].
    cbn [cells_size csize]. lia.
Qed.

Theorem from_fread R d s m c k g idx p (overflow:bool) size items result bytes
    ra a1 a2 a3 a4 a5 a6 a7 rresult rerr t0 t1 t2 t3 t4 t5 t6 fr fc :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> FB mod 64=0 ->
  length sv=13%nat -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R -> fpA F R -> MemInvAc lr hp AI (arm_ctxA F FB) R d s m c ->
  (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m -> dinv d -> frm0 fc -> d_pc d<=d_fe d ->
  pres m0 m -> ArmKitPA.mfSA k d0 d -> 0<=k<=62 -> d_out_bytes d+478<2^63 ->
  0<=result<2^64 -> 0<=size<2^64 -> 0<=items<2^64 -> 0<p -> (idx<16)%N ->
  DslState.h_p (DslBytes.nthN idx (d_h d) DslState.h_empty)=Some (ZO_gz g) -> DslBytes.nthN idx (pws c) 0=p ->
  (overflow=false -> rw_cells image m (ac_s1 F+72) [C8 (wz items)]) ->
  (overflow=false -> rw_cells image m (ac_s1 F+80) [C8 (wz size)]) ->
  let shown:=fun n=>if overflow then 0 else n in
  rw_cells image m (ac_s1 F+88) [C8 (wz (V_A F))] ->
  (overflow=false -> 0<result -> let bs:=firstn (Z.to_nat (result*size)) bytes in
    zlength bs=result*size /\ 0<=zlength bs<=32768 /\ Forall (fun x=>0<=x<256) bs /\ bytes_at image m buf (to_bytes bs)) ->
  impl R (DriverAstrFreadOutputAU.output overflow size items result (gz_err g) (GzqS.gzeof_m g) bytes d) s post
    (MS (arm_regsSAU F FB (wz (FB+256)) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz result) a1 a2 a3 a4 a5 a6 a7
      (wz (Z.b2z overflow)) (wz p) (wz (shown items)) (wz (shown size)) rerr rresult t3 t4 t5 t6) fr (pc 0x3a6c) fc None m (seg_rom image)).
Proof.
  intros ok sp block aligned len grew fp mem frame fake inv frm cursor kept ticks budget room rr sr ir positive valid selected pointed count width shown spill data.
  unfold impl. eapply ITreeAU2.implF_evtF;[|intros current proof;exact proof].
  destruct (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) mem) as [ordinary original].
  eapply (GzipFreadQueriesAU.queries F FB R d s c sv p size items result overflow) with (g:=g) (idx:=idx);
    try solve [eassumption|exact (conj fp (conj ordinary (conj frame fake)))].
  intros mm b1 b2 b3 b4 b5 b6 (fp' & mem' & frame' & fake') kept' writes err eof.
  pose proof (GzipQuerySlotFrameAU.after_query F FB 256 m mm _ _ _ _ ok sp block ltac:(lia) writes original mem') as strong.
  pose proof ok as (al & low & distance & upper & high & _ & _ & stack_top & _).
  pose proof (@ATOP_lo rc) as floor.
  assert (saved:forall off w,0<=off<=88 -> rw_cells image m (ac_s1 F+off) [C8 w] -> rw_cells image mm (ac_s1 F+off) [C8 w]).
  { intros off w position word. eapply keep_spill;eassumption. }
  assert (stack_rng:ExecF.rng R (ac_s1 F+88) 8).
  { eapply ExecF.rng_sub;[exact (proj1 fp')| |];unfold ARM_STACK_A,SAU_DS_FRAME in *;lia. }
  eapply GzipFreadQueriesAU.to_note with (sv:=sv);try solve [eassumption|unfold ARM_STACK_A,SAU_DS_FRAME in *;Z.div_mod_to_equations;lia
    |eapply saved;[lia|exact spill]|eapply ExecF.rng_sub;[exact (proj1 fp')| |];unfold ARM_STACK_A,SAU_DS_FRAME in *;lia].
  { destruct mem' as (la & lb & errno & opened);unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo in opened;tauto. }
  apply ExecF.evtF_done. eapply DriverAstrFreadOutputAU.from_note with (k:=k) (c:=c);try solve [eassumption|intro normal;eapply saved;[lia|eauto]|eapply saved;[lia|exact spill]].
  - eapply ASpPresSAU.presFA_trans;eassumption.
  - intros normal nonzero. destruct (data normal nonzero) as (length_ok & fits & octets & buffer).
    split;[exact length_ok|]. split;[exact fits|]. split;[exact octets|].
    eapply ShadowKitA.bytes_at_munch;[exact buffer|exact writes|]. intros i inside.
    unfold to_bytes in inside;rewrite length_map in inside.
    assert (end_io:buf+32768<=AddrAUS.img_hi) by (vm_compute;discriminate).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.arm_slot_numA FB block) as (fmin & _ & shmin & _).
    unfold GzipFreadQueriesAU.changes;cbv [outside]. change (0<=Z.of_nat (length (firstn (Z.to_nat (result*size)) bytes))<=32768) in fits.
    unfold ARM_STACK_A,SAU_DS_FRAME in *. intuition lia.
Qed.
End Driver.
