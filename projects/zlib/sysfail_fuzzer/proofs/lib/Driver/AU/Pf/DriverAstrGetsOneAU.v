(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA VmCells DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import -(notations) GzStateS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqS ZSerDI ZSerS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require GzipModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA ZArmsModelSA ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A37_proof SA_A43_proof GzipGetsOperandsA GzipGetsOneModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU SAUSpFrame RTlsA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpPresSAU A_zallocA LibRepA DriverCallAU DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrOperationsAU BufferContractAU DriverAstrGetsContextAU DriverAstrGetsEntryAU
  DriverAstrGetsQueriesAU DriverAstrGetsStrlenAU DriverAstrGetsOutputAU GzipGetsLineAU GzipReadDispatchOnAU.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation pc off := (wz (AddrAUS.f_dsl_step+off)).
Local Notation image := psegsAUS.
Local Notation io := AddrAUS.d_sc_io.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation AI := AInstanceFSAU.AI_SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU.
Local Notation lr := DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Section Operation.
Context {rc:runConstT} (resv:list (Z*Z)).
 
Theorem success F FB R Rx d dx sx m first cx sv idx g p len raw k s9 s10 fx ms :
  DriverAstrGetsContextAU.ctx resv F FB sv -> DriverAstrGetsContextAU.state F FB Rx dx sx first cx sv -> SA_A43_proof.room43 d k dx ->
  0<=k<=60 -> 0<=len<=32768 -> SA_A43_proof.gzslot43 dx cx idx g p -> (gz_mode g=GZ_READ \/ gz_mode g=GZ_WRITE) ->
  GzipGetsLineAU.line first (Some raw) -> frm0 fx -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R Rx ->
  presFA AI (arm_ctxA F FB) (winArmSAU F FB) m first ->
  BufferContractAU.ret37 F FB (wz 2) DriverAstrGetsContextAU.SA43_RET_GETS (wz io) (wz len) (wz p) (wz (FB+208)) s9 s10 (wz (V_A F)) fx first ms ->
  implMDA Rx (bindD (SA_A43_proof.mNT43 len 0 (GzqS.gz_errnum g) (GzqS.gzeof_m g))
    (fun _=>bindD (SA_A43_proof.mRP43 raw) (fun _=>retD DslState.DSL_OK)) dx) sx (DriverAstrGetsEntryAU.post F FB R d m sv) ms.
Proof.
  intros ctx state room ticks width slot mode bytes form grow keep
    (ra & j0 & j1 & j2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & j3 & j4 & j5 & j6 & fr & ->).
  apply A_zallocA.implMDA_prefix. eapply (DriverAstrGetsQueriesAU.query resv F FB Rx dx sx first cx sv idx g p len io);
    try solve [eassumption|exact (proj2 (proj2 (proj2 room)))|split;apply Z.leb_le || apply Z.ltb_lt;reflexivity].
  intros m2 l1 l2 l3 l4 l5 l6 state2 held2 changes err eof.
  assert (line2:GzipGetsLineAU.line m2 (Some raw)).
  { eapply GzipGetsLineAU.keep;[exact bytes|exact changes|]. destruct ctx as (ok & top & block & _).
    apply DriverAstrGetsQueriesAU.away;assumption. }
  unfold arm_regsSAU. do 8 zstep. apply ExecF.evtF_done.
  unfold bindD at 1. eapply implMDA_bind.
  { eapply (DriverAstrGetsOutputAU.note_at resv F FB Rx d dx sx m2 cx sv k len 0 io (Some raw));first [eassumption|now left]. }
  intros [u dy] sy Ry next (grow2 & rv & fy & m3 & ret & form3 & (cy & state3) & keep3 & room3 & line3).
  destruct ret as (r3 & t0 & t1 & t2 & z1 & z2 & z3 & z4 & z5 & z6 & z7 & t3 & t4 & t5 & t6 & fr3 & ->).
  apply A_zallocA.implMDA_prefix. unfold arm_regsSAU. zstep. if_true. do 2 zstep.
  eapply (DriverAstrGetsStrlenAU.run_line resv F FB Ry dy sy m3 cy sv raw);try eassumption.
  intros m4 v0 v1 v2 u1 u2 u3 u4 u5 u6 u7 v3 v4 v5 v6 state4 keep4 line4.
  unfold arm_regsSAU. do 8 zstep. apply ExecF.evtF_done. unfold bindD at 1. eapply implMDA_bind.
  { eapply (DriverAstrGetsOutputAU.report_at resv F FB Ry d dy sy m4 cy sv (k+1) raw);first [eassumption|lia]. }
  intros [u' dz] sz Rz next (grow5 & rv5 & fz & m5 & ret5 & form5 & (cz & fp5 & mc5 & (low & mid & parent) & fk5) & keep5 & room5).
  destruct ret5 as (r5 & w0 & w1 & w2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 & fr5 & ->).
  apply implMDA_ret. unfold arm_regsSAU. do 2 zstep. apply ExecF.evtF_done.
  unfold DriverAstrGetsEntryAU.post. split;[eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans;[exact grow|eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans;eassumption]|].
  exists r5,w0,w1,w2,rv5,e1,e2,e3,e4,e5,e6,e7,(wz len),(wz p),(wz (GzqS.gz_errnum g)),(wz 0),s10,(wz (V_A F)),w3,w4,w5,w6,fr5,fz,m5,low,mid.
  split;[reflexivity|]. split;[exact form5|]. split;[unfold DslState.DSL_OK;lia|]. split;[now exists cz|].
  split;[exact parent|]. split;[exact fk5|]. split.
  - eapply ASpPresSAU.presFA_trans;[exact keep|]. eapply ASpPresSAU.presFA_trans;[exact held2|].
    eapply ASpPresSAU.presFA_trans;[exact keep3|]. eapply ASpPresSAU.presFA_trans;eassumption.
  - destruct room5 as (_ & _ & marks & _). eapply SA_A37_proof.mf_arm_frame37;[exact marks|lia].
Qed.

Lemma returned F FB R (d:DS) m sv s6 s8 s9 s10 idx e out g (dx:DS) sx Rx ms :
  DriverAstrGetsContextAU.ctx resv F FB sv -> SA_A43_proof.room43 d 0 d ->
  DriverAstrGetsEntryAU.exit F FB R d m sv s6 s8 s9 s10 (wz (V_A F)) (Some (idx,e,(out,g))) dx sx Rx ms ->
  implMDA Rx (GzipGetsOneModelA.tail (Some (idx,e,(out,g))) dx) sx (DriverAstrGetsEntryAU.post F FB R d m sv) ms.
Proof.
  intros ctx (arm & gz & _ & _) (grow & cx & fx & first & form & footprint & opened & frame & fake & keep &
    effect & valid & p & source & mode & -> & nul & returned).
  pose proof source as (positive & index & _ & kind & payload & table & pointed).
  pose proof (GzipGetsOneModelA.same_slot dx idx e g valid index table payload kind) as same.
  assert (room:SA_A43_proof.room43 d 0 dx) by exact (conj arm (conj gz (conj effect valid))).
  assert (state:DriverAstrGetsContextAU.state F FB Rx dx sx first cx sv) by exact (conj footprint (conj opened (conj frame fake))).
  assert (slot:SA_A43_proof.gzslot43 dx cx idx g p) by (repeat first [assumption|split|now rewrite table]).
  destruct returned as (ra & j0 & j1 & j2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & j3 & j4 & j5 & j6 & fr & ->).
  eapply (BufferContractAU.implMDA_ext37 Rx _ (bindD (SA_A43_proof.mNT43 1 0 (GzqS.gz_errnum g) (GzqS.gzeof_m g))
      (fun _=>bindD (SA_A43_proof.mRP43 [0]) (fun _=>retD DslState.DSL_OK)) dx)).
  { intros st. unfold GzipGetsOneModelA.tail,bindD at 1. cbn [ZArmsGen.hstore modifyD mret mbind ITree.ebind ITree.bind fst snd].
    change (bindD (SA_A43_proof.mNT43 1 0 (GzqS.gz_errnum g) (GzqS.gzeof_m g))
      (fun _=>bindD (SA_A43_proof.mRP43 [0]) (fun _=>retD DslState.DSL_OK)) (SA_A43_proof.hs43 dx idx g (h_n e)) st =
      bindD (SA_A43_proof.mNT43 1 0 (GzqS.gz_errnum g) (GzqS.gzeof_m g))
      (fun _=>bindD (SA_A43_proof.mRP43 [0]) (fun _=>retD DslState.DSL_OK)) dx st).
    now rewrite same. }
  eapply success with (cx:=cx)(first:=first)(idx:=idx)(k:=0)(p:=p);first
    [eassumption|lia|now left|apply GzipGetsLineAU.one;exact nul|unfold BufferContractAU.ret37;repeat eexists].
Qed.

Definition covered (d:DS) := fst (GzipGetsOperandsA.length_arg d)=1%N /\ GzipGetsOneModelA.accepted_selection d.
Definition on_input (d:DS) : Prop :=
  ltac:(let T:=eval hnf in (DriverAstrOperationsAU.operation resv 43%N) in
    lazymatch T with forall F FB R dx,@?rest F FB R dx=>exact (forall F FB R,rest F FB R d) end).
Theorem operation d : covered d -> on_input d.
Proof.
  intros [one accepted] F FB R s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 t3 t4 t5 t6 fr fc m
    ok top block fp (c & mem) saved frame fake inv room bits reserved -> -> frm cap gzip kit.
  eapply (BufferContractAU.implMDA_ext37 R _ (ZArmsModelSA.ZSTEPSA resv AddrAUS.d_sc_io 43%N d));
    [intros;apply GzipModel.capped_step;[lia|apply cap;lia]|].
  eapply DriverAstrGetsEntryAU.reduce with (c:=c);try solve [eassumption|now exists lo,mid|exact (proj1 (proj1 room))|exact (proj2 room)].
  intros idx e out g dx sx Rx ms after. eapply returned;[exact (conj ok (conj top (conj block (conj saved reserved))))| |exact after].
  exact (conj room (conj gzip (conj (ArmKitPA.mf_reflA 0 d ltac:(lia) (proj1 (proj1 room))) inv))).
Qed.
End Operation.
