(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Cells MState Frame Step Tac Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion SysStepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA DslZlibS GzReadRun GzReadM GzReadFuel GzReadFuelSPf GzErrorS StrError GzBoundS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzFetchModelP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzReadSAW2 GzWriteSA GzRepsCA GzCallA ZliftTblA GzDpostMonoA GzDpostSeqA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFetchCyclePublicA GzipFetchSeriousA GzipReadModeA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzEntryKitA GzStateA GzStateKeepA GzRepsCKeepA ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Pf.GzqRepCellsP.
Import ListNotations. Local Open Scope Z_scope.
Module S:=GzipFetchCycleStateA. Module F:=S.F. Module Base:=S.Base. Module W:=GzReadSAW2.
Local Notation img:=psegsAS. Local Notation wz:=(Z_to_bv 64).
Local Notation impl:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.
Local Notation gd:=GzRepsCA.gz_defrepCA. Local Notation gi:=GzRepsCA.gz_infrepCA.
Local Notation hand:=(GzWriteSA.gz_ahandleA gd gi GzRhinvCA.gz_rhinvCA).
Local Notation pin:=(GzipRuntimePinA.pin img AciLocaleSA.LOCP_SA).
Local Notation DS:=(DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Local Notation block:=(AsanCtrl.aptr*Z*Z)%type.
Local Notation table d lib:=(bmapA (DState.d_blocks d) lib).
Module C:=GzCallInstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFetchLookKnownA GzipFetchStoppedA GzipFetchIndexedA.
Module Public:=GzipFetchCyclePublicA.
Definition depth_ok D:=
  4368<=D /\ GzipDecompOutA.Iter.Native.INFZ_STACK_A<=D-208-144 /\
  176+GzStackDepthsSA.GZERROR_STACK_SA<=D-208-144 /\
  GzipLookAvailInvokeA.frame_size+176+GzStackDepthsSA.GZERROR_STACK_SA<=D-208.

Section Driver.
Context {rc:runConstT} (resv:list (Z*Z)) (D:Z).
Definition copy_service:=forall L lb fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 R m d st lib g fc fuel
  t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr,
  F.pre resv D GzReadPW2.GZFETCH_TICKS_W L R m st d lb lib fk ra sp tp fc lo B -> hand m d lib p g -> pin m tp ->
  (GzReadM.GZ_RD_FUEL<=fuel)%nat -> bv_unsigned a0=p -> gz_mode g=GZ_READ -> gz_have g=0 -> gz_how g=COPY -> 0<gz_size g ->
  GzBoundS.gz_lowU g -> GzBoundS.gz_sum g<=GzBoundS.GZ_BND+GzBoundS.GZ_STEP -> W.rd_f2sA g d ->
  (gz_err g=0 \/ gz_err g= -5 \/ gz_again g<>0) ->
  Public.implementation resv D L lb fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 R m d st lib g fc fuel
    t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr.

Theorem assemble :
  depth_ok D -> (forall L,ArmStmtSA.atraces_okA L -> In [Base.AMALLOC_PC; GzInflCallSA.GZI_UPW_MRA_SA; AddrAS.f_gz_decomp+232] (Base.al_U L)) ->
  copy_service -> GzipFetchIndexedA.specification resv D.
Proof.
  intros (deep & inflate & diagnostic & look) unwind copy p g a1 a2 fuel enough L R d st lb lib fk m layout
    ra sp gp tp t0 t1 t2 s0 s1 a0 y1 y2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 fr fc lo B (addr & -> & ->) parent physical owned
    shape file runtime apart clients.
  lazymatch type of shape with context [0<p] => destruct shape as [_ shape] | _ => idtac end.
  destruct shape as ((rh & empty) & wq & ui & msg & wb & copy_input & low & upper & fresh).
  assert (pinned:pin m tp) by first [exact runtime|exact (proj2 runtime)].
  pose proof (proj1 rh) as mode.
  assert (handle0:hand m d lib p g).
  { split.
    - split;[exact physical|]. split;[intros _;exact (conj rh (conj wq (conj ui (conj wb copy_input))))|].
      intro write;unfold GZ_READ,GZ_WRITE in *;lia.
    - destruct owned as (ids & members & distinct). split;[exact ids|]. split;[|exact distinct].
      intros id hit;destruct (members id hit) as (obj & mapped & _). exists obj;split;[exact mapped|eapply bmapA_In;exact mapped]. }
  pose proof parent as [_ (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & rows & _)].
  pose proof (unwind L rows) as row.
  assert (run:Public.implementation resv D L lb fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 R m d st lib g fc fuel
    t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr).
  { assert (gate:{gz_err g=0 \/ gz_err g= -5 \/ gz_again g<>0}+{gz_err g<>0 /\ gz_err g<> -5 /\ gz_again g=0}).
    { destruct (Z.eq_dec (gz_err g) 0), (Z.eq_dec (gz_err g) (-5)), (Z.eq_dec (gz_again g) 0);tauto. }
    destruct gate as [guard|[bad [badbuf stopped]]];[|eapply GzipFetchStoppedA.run;eassumption].
    destruct (Z.eq_dec (gz_how g) COPY) as [how|uncopied].
    - assert (size:0<gz_size g).
      { destruct (proj1 (proj2 (proj2 rh))) as [[z _]|[positive _]];[specialize (fresh z);destruct fresh as [eqn _];rewrite how in eqn;discriminate|exact positive]. }
      eapply copy;eassumption.
    - eapply Public.noncopy;first [eassumption|lia|intros;eapply GzipFetchLookKnownA.run;exact look]. }
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_mono;[exact run|].
  intros [v dx] sx Rx last (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & fx & cx & mx & libx &
    ret & after & keeps & live & filex & hpost & maps & msgx & wbx & _).
  do 18 eexists;exact (conj ret (conj after (conj keeps (conj live (conj filex (conj hpost (conj maps (conj msgx wbx)))))))).
Qed.
End Driver.
