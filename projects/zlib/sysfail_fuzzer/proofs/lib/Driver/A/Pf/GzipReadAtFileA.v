(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Mem Cells Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzReadM GzReadRun GzReadFuelSPf GzipReadFileModel GzipReadFileEofModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2 TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallA GzRepsCA GzWriteSA GzReadSAW2 GzCallInstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFileLiftA GzipReadFileHandleA GzipReadFilePostA
  GzipReadFileReturnA GzipReadFileRequestA GzipReadFileFrameA GzipGetcReadTraceA.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module Request := GzipReadFileRequestA.
Module File := GzipReadFileModel.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation ticks := GzReadPW2.GZREAD_TICKS_W.
Definition direct g n := gz_skip g=0 /\ gz_have g=0 /\ gz_again g=0 /\ gz_eof g=0 /\ gz_how g=COPY /\ 2*gz_size g<=n.

Lemma entry_handle m d lb lib p g :
  GzReadSAW2.rd_hpostW2A GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA snd p (([]:list Z),g) m (bmapA (DState.d_blocks d) lib) ->
  gz_in_heapA (bmapA (DState.d_blocks d) lib) g (lb++lib) -> GzReadRun.gz_rdWB g -> handle m d lib p g.
Proof.
  intros represented (unique & listed & ids) wb.
  apply (GzipGetcReadTraceA.returned_handle d lib m p [] g represented);[|exact wb].
  split;[exact unique|]. split;[|exact ids].
  intros id hit;destruct (listed id hit) as (k & known & _);exists k;split;[exact known|eapply bmapA_In;exact known].
Qed.

Theorem nonnegative {rc:runConstT} resv D g n : 4416<=D -> 0<n<=32768 -> direct g n ->
  Request.on resv D g n (fun d=>0<=Request.last_read g n d).
Proof.
  intros depth width (skip & have & again & eof & how & large) p addr count extent f sf fuel sfuel L R d selected
    st lb lib fk m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 fr fc lo B (file & -> & ->) pre rep owned (rh & wq & ui & msg & wb & copy & _ & bnd & _)
    (f2 & wf & erange) (([junk dst] & _) & _ & _ & _ & pin) away client.
  unfold Request.last_read,Request.result in selected.
  destruct (GzLoadKitP.load_run (S (Z.to_nat n)) (gz_fd g) n [] (DslZlibS.zt_sys (DState.d_t d)) 0)
    as [[[r bytes] sy] err] eqn:run;cbn [fst] in selected.
  assert (remaining:File.direct g n) by (unfold File.direct;tauto).
  destruct f as [|f].
  { exfalso. assert (0<Z.of_nat GzReadM.GZ_RD_FUEL) by (rewrite GzReadFuelSPf.GZ_RD_FUEL_Z;lia). lia. }
  set (got:=Z.of_nat (length bytes)).
  set (h:=GzipReadFileReturnA.returned r g got).
  eapply GzipReadFileLiftA.lift with (value:=(bytes,h))(sy:=sy)(err:=err).
  { unfold h,GzipReadFileReturnA.returned. destruct (Z.eqb_spec r 0) as [->|pos].
    - apply GzipReadFileEofModel.read;first [assumption|apply copy;exact how].
    - pose proof (File.full_length (S (Z.to_nat n)) (gz_fd g) n [] _ 0 r bytes sy err ltac:(cbn;lia) wf ltac:(lia) run) as len.
      unfold got;rewrite len. apply File.full with (r:=r);first [assumption|lia]. }
  eapply evtF_mono;[exact (GzipReadFileReturnA.run resv D ticks L R m st d lb lib fk lo B p g n
      ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc junk
      r bytes sy err depth width large (proj1 rh) how skip have again eof (copy how) file pre pin rep owned dst run selected)|].
  intros ms (i0 & i1 & i2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & i3 & i4 & i5 & i6 & mf & -> & data & whole & position & flags & sys & errno & writes & wm & mi & stack).
  pose proof pre as [(heap & _ & _ & _ & _ & syst & _ & _ & floor & _) (thread & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ syst) as (_ & _ & space). change (ATOP+4096<=lo) in floor.
  pose proof (entry_handle m d lb lib p g (conj (conj rep rh) (conj wq (conj ui copy))) owned wb) as hand.
  pose proof (GzipReadFilePostA.restore resv D ticks L R m mf st d lb lib fk ra sp tp fc lo B n p g 4416
      (GzipReadFileReturnA.fields r p) sy err ltac:(lia) ltac:(lia) pre pin hand) as post.
  assert (field_bounds:Forall (fun iv:Z*Z=>p<=fst iv /\ snd iv<=p+248) (GzipReadFileReturnA.fields r p)).
  { unfold GzipReadFileReturnA.fields;destruct (r=?0);repeat constructor;cbn;lia. }
  specialize (post field_bounds writes wm mi stack sys errno).
  exists i0,i1,i2,y1,y2,y3,y4,y5,y6,y7,i3,i4,i5,i6,fr,fc,mf,lib. split;[reflexivity|]. split;[exact post|].
  unfold h,GzipReadFileReturnA.returned. unfold GzipReadFileReturnA.flags in flags.
  unfold GzipReadFileReturnA.fields in writes. destruct (Z.eqb_spec r 0) as [zero|pos].
  - subst r. pose proof (GzipReadFileEofModel.short_length _ _ n [] _ _ _ _ _ ltac:(cbn;lia) wf run) as short. fold got in short.
    destruct flags as [end_input past].
    assert (changed:munch (GzipReadFileHandleA.eof_writes (bv_unsigned sp-4416) (bv_unsigned sp) n p) m mf).
    { unfold GzipReadFileHandleA.eof_writes. now rewrite thread in writes. }
    destruct (GzipReadFileHandleA.eof_result L R st d lb lib fk m mf p g n got (bv_unsigned sp-4416) (bv_unsigned sp) sy err bytes
      heap rep owned rh wq ui copy bnd ltac:(unfold got in *;lia) (proj2 width) ltac:(lia) changed wm position end_input past)
      as (hpost & stay & map & keep & blocks).
    do 3 (split;[assumption|]). split;[exact hpost|]. split;[exact data|]. split;[exact map|]. split;[exact whole|cbn [fst];unfold got in short;lia].
  - pose proof (File.full_length (S (Z.to_nat n)) (gz_fd g) n [] _ 0 r bytes sy err ltac:(cbn;lia) wf ltac:(lia) run) as len.
    unfold got;rewrite len. rewrite len in position.
    assert (changed:munch (GzipReadFileHandleA.writes (bv_unsigned sp-4416) (bv_unsigned sp) n p) m mf).
    { intros x off;apply writes. unfold GzipReadFileHandleA.writes,TrampSysStmt.errno_ivl in *;rewrite thread;cbn [outside] in *;tauto. }
    destruct (GzipReadFileHandleA.result L R st d lb lib fk m mf p g n (bv_unsigned sp-4416) (bv_unsigned sp) sy err bytes
      heap rep owned rh wq ui copy bnd ltac:(lia) ltac:(lia) changed wm position) as (hpost & stay & map & keep & blocks).
    do 3 (split;[assumption|]). split;[exact hpost|]. split;[exact data|]. split;[exact map|]. split;[exact whole|cbn [fst];lia].
Qed.

Theorem full {rc:runConstT} resv D g n : 4416<=D -> 0<n<=32768 -> direct g n ->
  Request.on resv D g n (fun d=>0<Request.last_read g n d).
Proof.
  intros depth width copy. apply (Request.restrict resv D g n (fun d=>0<=Request.last_read g n d) (fun d=>0<Request.last_read g n d)).
  - intros d positive;apply Z.lt_le_incl;exact positive.
  - exact (nonnegative resv D g n depth width copy).
Qed.
