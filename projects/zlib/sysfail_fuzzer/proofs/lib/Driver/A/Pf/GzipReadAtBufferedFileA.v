(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia FunctionalExtensionality.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Walk FP Cells Frame Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzBoundS GzipBufferedRead GzipReadBufferedPrefix ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzReadSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadAtFileA GzipReadAtFileLoopA GzipReadStaticCallA
  GzipGetcRangeA GzipReadFileHandleA GzipReadFileLoopEntryA GzipReadFileLoopLiftA GzipReadFileLoopRunA
  GzipReadSmallCopyCasesA GzipReadSmallCopyStepA GzipReadSmallCopyReturnA GzipReadFileReportedReturnA
  GzipReadCopyContinuationA.
Import ListNotations. Local Open Scope Z_scope.
Module Buf := GzipBufferedRead.
Module File := GzipReadAtFileLoopA.
Module Lift := GzipReadFileLoopLiftA.
Module Run := GzipReadFileLoopRunA.
Module Cases := GzipReadSmallCopyCasesA.
Module Step := GzipReadSmallCopyStepA.
Local Notation count bs := (Z.of_nat (length bs)).
Local Notation io := AddrAS.d_sc_io.
Local Notation lift resv := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation wz := (Z_to_bv 64).
Local Notation ticks := GzReadPW2.GZREAD_TICKS_W.

Definition partial g n := gz_skip g=0 /\ 0<gz_have g<n /\ gz_err g=0 /\ gz_eof g=0 /\ gz_how g=COPY.

Lemma partial_dec g n : {partial g n}+{~partial g n}.
Proof.
  unfold partial. destruct (Z.eq_dec (gz_skip g) 0);[|right;tauto].
  destruct (Z_lt_dec 0 (gz_have g)),(Z_lt_dec (gz_have g) n);try (right;intuition lia).
  destruct (Z.eq_dec (gz_err g) 0);[|right;tauto].
  destruct (Z.eq_dec (gz_eof g) 0);[|right;tauto].
  destruct (Z.eq_dec (gz_how g) COPY);[left|right];tauto.
Defined.

Lemma next_program f ff n g : 0<gz_have g<n -> n<=32768 -> gz_err g=0 -> GzReadM.gz_rhinv g ->
  Lift.program (S f) ff n [] g = Lift.program f ff n (Buf.bytes g (gz_have g)) (Buf.consumed g (gz_have g)).
Proof.
  intros short width ok rh. apply functional_extensionality;intros hk.
  unfold Lift.program,Lift.loop. cbn [length Z.of_nat];rewrite Z.sub_0_r.
  rewrite GzipReadBufferedPrefix.consume by lia.
  rewrite ok,Z.eqb_refl;cbn [app]. rewrite Buf.bytes_length by (first [exact rh|lia]);reflexivity.
Qed.

Theorem from_header {rc:runConstT} resv D n L R st lb lib fk lo B p ra sp gp tp
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 f ff m d g ms :
  33040<=D -> n<=32768 -> gz_mode g=GZ_READ -> partial g n -> 3*n<=Z.of_nat f -> (0<ff)%nat ->
  GzipReadFileHandleA.room g (n+131072) -> Cases.services resv D n ->
  Run.frame resv D L R st lb lib fk lo B p n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d g [] ms ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA R (lift resv (Lift.program f ff n [] g) d) st
    (Run.result D L R m d lb lib fk p g n lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ms.
Proof.
  intros depth limit mode (skip & short & ok & eof & how) enough fetch space services initial.
  destruct f as [|f];[lia|].
  pose proof initial as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &
    _ & _ & _ & hand & _).
  pose proof (proj1 (proj1 hand)) as rep.
  destruct ((proj1 (proj2 (proj1 hand))) mode) as (rh & _ & _ & _ & copy).
  pose proof (copy how) as avail.
  set (k:=gz_have g) in *. set (leftover:=n-k). set (out:=Buf.bytes g k). set (h:=Buf.consumed g k).
  assert (measured:count out=k) by (apply Buf.bytes_length;[exact rh|unfold k in *;lia]).
  pose proof rep as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &
       _ & _ & _ & _ & _ & _ & ranges & _).
  pose proof (GzipGetcRangeA.position g k ranges ltac:(unfold k in *;lia)) as position. fold h in position.
  assert (status:GzReadM.gz_serious h=false) by (unfold GzReadM.gz_serious;change (gz_err h) with (gz_err g);now rewrite ok).
  assert (empty:gz_have h=0) by (change (k-k=0);lia).
  assert (margin:GzipReadFileHandleA.room h (leftover+131072)).
  { unfold GzipReadFileHandleA.room,GzBoundS.gz_sum in space |- *.
    rewrite empty,position;change (gz_skip h) with (gz_skip g);unfold leftover;fold k in space;lia. }
  rewrite next_program by (first [exact short|exact limit|exact ok|exact rh]). fold k out h.
  apply A_zallocA.implMDA_prefix.
  assert (room:GzipReadFileHandleA.room g n) by (unfold GzipReadFileHandleA.room in space |- *;lia).
  pose proof (GzipReadSmallCopyReturnA.occupied resv D n L R st lb lib fk lo B p ra sp gp tp
     s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d g ms ltac:(lia) short limit mode how skip avail measured room initial) as native.
  cbv zeta in native;fold k out h in native. rewrite eof,ok,!Z.eqb_refl in native. cbn [negb orb Step.outcome] in native.
  eapply evtF_mono;[exact native|]. intros cut (mf & fcx & header & second).
  eapply ImplAKit.implMDA_mono.
  - apply (GzipReadCopyContinuationA.run resv D n L R st lb lib fk lo B p ra sp gp tp
      s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 f ff mf d h out cut);
      [exact depth|exact limit|rewrite measured;rewrite Nat2Z.inj_succ in enough;lia|exact fetch|exact status|
       rewrite measured;exact margin|exact services|exact header].
  - intros [[data final_handle] dx] sx Rx mx final.
    eapply GzipReadFileReportedReturnA.prefix with (gi:=h)(first:=mf)(fc:=fcx);
      [reflexivity|reflexivity|reflexivity|exact second|exact final].
Qed.

Theorem at_handle_pinned {rc:runConstT} resv D g n : 33040<=D -> n<=32768 -> partial g n ->
  Cases.services resv D n -> GzipReadStaticCallA.at_handle_pinned resv D g n.
Proof.
  intros depth limit (skip & short & ok & eof & how) services p addr count0 extent f sf enough sfuel L R d
    st lb lib fk m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc lo B
    runtime (file & -> & ->) pre rep owned (rh & wq & ui & _ & wb & copy & _ & bound & _) (_ & wf & _)
    (([junk dst] & _) & _ & _ & _ & _) away client.
  pose proof (GzipReadAtFileA.entry_handle m d lb lib p g (conj (conj rep rh) (conj wq (conj ui copy))) owned wb) as hand.
  pose proof (proj1 rh) as mode. apply Lift.entry;[lia|exact skip|]. apply A_zallocA.implMDA_prefix.
  eapply (GzipReadFileLoopEntryA.start_skip resv D ticks L R m st d lb lib fk lo B p g n
    ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc junk);
    [lia|lia|exact skip|exact file|exact pre|exact runtime|exact hand|exact dst|].
  intros r0 r1 r2 r3 r4 r5 j0 j8 j56 mid parent pin' hand' spill dst' first.
  assert (empty_data:GzReadSA.buf_bytesA io [] mid).
  { unfold GzReadSA.buf_bytesA. split;[split;[cbn;tauto|apply bytes_at_nil;split;first [apply Z.leb_le;reflexivity|apply Z.ltb_lt;reflexivity]]|].
    unfold wr_at;split;[apply Z.leb_le;reflexivity|]. split;[cbn;apply Z.leb_le;reflexivity|intros j range;cbn in range;lia]. }
  apply evtF_done. eapply ImplAKit.implMDA_mono.
  - eapply from_header;[exact depth|exact limit|exact mode|exact (conj skip (conj short (conj ok (conj eof how))))| | | |exact services|].
    + pose proof (File.fuel_room f n ltac:(lia) enough) as [_ fuel]. lia.
    + pose proof (File.fuel_room f n ltac:(lia) enough) as [fuel _]. lia.
    + pose proof (proj2 bound) as margin. unfold GzBoundS.GZ_BND in margin.
      unfold GzipReadFileHandleA.room,GZ_OFF_MAX;lia.
    + unfold Run.frame,Run.frame_at. cbn [length Z.of_nat];rewrite Z.sub_0_r,Z.add_0_r.
      exists junk,j0,j8,j56,s2,(wz (shadow_of p+14)),s9,ra,t0,t1,t2,r0,r1,r2,r3,r4,r5,a6,a7,t3,t4,t5,t6,fr,fc.
      exact (conj eq_refl (conj parent (conj pin' (conj hand' (conj spill (conj empty_data dst')))))).
  - intros [[bytes h] dx] sx Rx mx final.
    eapply GzipReadFileReportedReturnA.prefix;[reflexivity|reflexivity|reflexivity|exact first|exact final].
Qed.
