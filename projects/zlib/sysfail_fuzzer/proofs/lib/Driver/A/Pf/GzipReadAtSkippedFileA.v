(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzBoundS GzipReadAtSkipBufferModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadAtFileA GzipReadAtFileLoopA GzipReadAtEofA GzipReadStaticCallA
  GzipReadFileHandleA GzipReadFileLoopRunA GzipReadSkipToLoopA GzipReadSkipFileEntryA GzipReadSmallCopyCasesA
  GzipReadCopyContinuationA GzipReadAtBufferedFileA GzipReadFileReportedReturnA GzipReadTerminalCopyA.
Import ListNotations. Local Open Scope Z_scope.
Module File := GzipReadAtFileLoopA.
Module M := GzipReadAtSkipBufferModel.
Module Run := GzipReadFileLoopRunA.
Module Cases := GzipReadSmallCopyCasesA.
Local Notation ticks := GzReadPW2.GZREAD_TICKS_W.

Definition refills g n :=
  0<gz_skip g<=gz_have g /\ gz_have g<gz_skip g+n /\ gz_how g=COPY /\
  (gz_skip g<gz_have g \/ gz_eof g<>0 \/ GzReadM.gz_serious g=false).

Lemma refills_dec g n : {refills g n}+{~refills g n}.
Proof.
  set (test:=(((0<?gz_skip g) && (gz_skip g<=?gz_have g) && (gz_have g<?gz_skip g+n) &&
    (gz_how g=?COPY)) && ((gz_skip g<?gz_have g) || negb (gz_eof g=?0) || negb (GzReadM.gz_serious g)))%bool).
  assert (correct:test=true <-> refills g n).
  { unfold test,refills. rewrite !Bool.andb_true_iff,!Bool.orb_true_iff,!Bool.negb_true_iff,
      !Z.ltb_lt,Z.leb_le,Z.eqb_eq,Z.eqb_neq;tauto. }
  destruct test;[left;apply correct;reflexivity|right;intro h;apply correct in h;discriminate].
Defined.

Local Lemma after_skip g n : refills g n ->
  let h:=M.skipped g in GzipReadTerminalCopyA.terminal h n \/ GzipReadAtBufferedFileA.partial h n \/
    (File.empty_copy h /\ GzReadM.gz_serious h=false).
Proof.
  intros (skip & width & how & active) h.
  assert (remaining:gz_have h=gz_have g-gz_skip g) by reflexivity.
  destruct (Z.eq_dec (gz_have h) 0) as [empty|occupied],(Z.eq_dec (gz_eof g) 0) as [clear|eof].
  - right;right. split;[exact (conj eq_refl (conj empty (conj clear how)))|].
    change (GzReadM.gz_serious g=false). destruct active as [more|[end_of_file|ok]];[lia|congruence|exact ok].
  - left;left. exact (conj empty eof).
  - assert (short:0<gz_have h<n) by lia.
    destruct (Z.eq_dec (gz_err g) 0) as [ok|error].
    + right;left. exact (conj eq_refl (conj short (conj ok (conj clear how)))).
    + left;right. split;[exact short|right;exact error].
  - left;right. split;[lia|left;exact eof].
Qed.

Theorem at_handle_pinned {rc:runConstT} resv D g n : 33040<=D -> n<=32768 -> refills g n ->
  Cases.services resv D n -> GzipReadStaticCallA.at_handle_pinned resv D g n.
Proof.
  intros depth width covered services p addr count0 extent f sf enough sfuel L R d
    st lb lib fk m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc lo B
    runtime (file & -> & ->) pre rep owned (rh & wq & ui & _ & wb & copy & _ & bound & _) (_ & wf & _)
    (([junk dst] & _) & _ & _ & _ & _) away client.
  pose proof covered as (skip & refill & how & _).
  pose proof (GzipReadAtFileA.entry_handle m d lb lib p g (conj (conj rep rh) (conj wq (conj ui copy))) owned wb) as hand.
  pose proof (proj1 rh) as mode.
  pose proof rep as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &
    _ & _ & _ & _ & _ & _ & ranges & _).
  set (h:=M.skipped g).
  assert (space:GzipReadFileHandleA.room h (n+131072)).
  { apply GzipReadSkipToLoopA.room;[exact ranges|exact skip|].
    unfold GzipReadFileHandleA.room,GzBoundS.gz_bndU,GzBoundS.GZ_BND,GZ_OFF_MAX in *;intuition lia. }
  pose proof (File.fuel_room f n ltac:(lia) enough) as fuel.
  assert (steps:3*n<=Z.of_nat f) by (rewrite Nat2Z.inj_sub in fuel by lia;rewrite Z2Nat.id in fuel by lia;lia).
  assert (positive:(0<f)%nat) by lia.
  destruct sf as [|sf];[pose proof (GzipReadAtEofA.skip_fuel_positive g);lia|].
  apply GzipReadSkipToLoopA.entry;[lia|exact skip|]. apply A_zallocA.implMDA_prefix.
  eapply (GzipReadSkipFileEntryA.start resv D ticks L R m st d lb lib fk lo B p g n
    ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc junk);
    [lia|lia|exact mode|exact skip|exact file|exact pre|exact runtime|exact hand|exact dst|].
  intros mid ms frame first. fold h in frame |- *. apply evtF_done.
  eapply ImplAKit.implMDA_mono.
  - destruct (after_skip g n covered) as [terminal|[buffered|[empty_copy status]]];
      [fold h in terminal|fold h in buffered|fold h in empty_copy,status].
    + eapply GzipReadTerminalCopyA.from_header with (D:=D)(g:=h)(m:=mid);
        [lia|lia|exact mode|exact how|reflexivity|exact terminal|exact positive| |exact frame].
      unfold GzipReadFileHandleA.room in space |- *;lia.
    + eapply GzipReadAtBufferedFileA.from_header with (g:=h)(m:=mid);
        [exact depth|exact width|exact mode|exact buffered|exact steps|exact positive|exact space|exact services|exact frame].
    + eapply GzipReadCopyContinuationA.run with (ms:=ms)(g:=h)(prior:=[])(m:=mid).
      * exact depth.
      * exact width.
      * cbn [length Z.of_nat];lia.
      * exact positive.
      * exact status.
      * cbn [length Z.of_nat];rewrite Z.sub_0_r;exact space.
      * exact services.
      * destruct empty_copy as (_ & empty & eof & _).
        unfold Run.header. cbn [length Z.of_nat];rewrite Z.sub_0_r. split;[lia|].
        split;[exact mode|]. split;[exact how|]. split;[exact empty|]. split;[exact eof|]. split;[reflexivity|].
        split;[unfold GzipReadFileHandleA.room in space |- *;lia|exact frame].
  - intros [[bytes v] dx] sx Rx final result.
    eapply GzipReadFileReportedReturnA.prefix with (di:=d)(gi:=h)(first:=mid)(fc:=fc);
      [reflexivity|reflexivity|reflexivity|exact first|exact result].
Qed.
