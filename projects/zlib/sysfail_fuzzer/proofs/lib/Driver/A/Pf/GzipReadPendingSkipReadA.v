(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS GzReadM GzipBufferedRead GzipReadFileRetryModel GzipReadPendingSkipModel ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadPendingSkipContractsA GzipReadFileHandleA GzipReadFileLoopRunA
  GzipReadSmallCopyReturnA GzipReadSmallCopyCasesA GzipReadSmallCopyStepA GzipReadAtBufferedFileA GzipReadTerminalCopyA
  GzipReadCopyContinuationA.
Import ListNotations. Local Open Scope Z_scope.
Module Contract := GzipReadPendingSkipContractsA.
Module Run := GzipReadFileLoopRunA.
Module Model := GzipReadPendingSkipModel.
Module Buf := GzipBufferedRead.
Module Step := GzipReadSmallCopyStepA.
Local Notation lift resv := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation count xs := (Z.of_nat (length xs)).

Lemma wide_room g n : GzReadM.gz_rhinv g -> Contract.margin g n -> GzipReadFileHandleA.room g (n+131072).
Proof.
  intros (_ & _ & _ & have & live & _ & _ & _ & _ & _ & _ & _ & _ & _ & size & _) pos.
  assert (gz_have g<=131072) by (destruct (Z_lt_dec 0 (gz_have g));[specialize (live ltac:(lia))|];lia).
  unfold Contract.margin,GzipReadFileHandleA.room,GzBoundS.gz_sum in *;lia.
Qed.

Local Lemma full {rc:runConstT} resv D n L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    f ff m d g ms :
  4368<=D -> 0<n<=32768 -> n<=gz_have g -> gz_mode g=GZ_READ -> gz_how g=COPY -> gz_skip g=0 ->
  GzReadM.gz_rhinv g -> gz_avail_in g=0 -> GzipReadFileHandleA.room g n ->
  Run.frame resv D L R st lb lib fk lo B p n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d g [] ms ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA R (lift resv (Model.read (S f) ff n g) d) st
    (Run.result D L R m d lb lib fk p g n lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ms.
Proof.
  intros depth width cover mode how skip rh avail room ready.
  set (bytes:=Buf.bytes g (gz_have g)). set (out:=Buf.bytes g n).
  assert (got:count bytes=gz_have g) by (apply Buf.bytes_length;[exact rh|lia]).
  assert (amount:Step.amount n bytes=n) by (unfold Step.amount;rewrite got,Z.min_l by lia;reflexivity).
  assert (prefix:firstn (Z.to_nat n) bytes=out).
  { unfold out,bytes,Buf.bytes. destruct (gz_out g) as [[bo oo]|];[rewrite firstn_firstn,Nat.min_l by lia|apply firstn_nil];reflexivity. }
  apply (ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0 _
    (GzipReadFileRetryModel.returned n out (Buf.consumed g n)) d st).
  - unfold Model.read,ZIface.sbind. rewrite Z.sub_0_r,Buf.full_turn by lia. reflexivity.
  - pose proof (GzipReadSmallCopyReturnA.positive resv D GzReadPW2.GZREAD_TICKS_W n L R st lb lib fk lo B p ra sp gp tp
      s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d g [] bytes) as native.
    cbv zeta in native;cbn [length Z.of_nat] in native;rewrite Z.sub_0_r,amount,got in native.
    specialize (native ms depth ltac:(lia) (proj2 width) ltac:(lia) eq_refl mode how skip avail (eq_sym prefix) room
      ltac:(intros;reflexivity) ready).
    unfold Step.joined in native;rewrite amount,prefix,(proj2 (Z.leb_le n (gz_have g)) cover) in native;exact native.
Qed.

Theorem run {rc:runConstT} resv D n L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    f ff m d g ms : 33040<=D -> 0<n<=32768 -> gz_mode g=GZ_READ -> gz_how g=COPY -> 0<gz_size g -> gz_skip g=0 ->
  3*n<=Z.of_nat f -> (0<ff)%nat -> Contract.margin g n -> GzipReadSmallCopyCasesA.services resv D n ->
  Contract.read_serious resv D n f ff ->
  Run.frame resv D L R st lb lib fk lo B p n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d g [] ms ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA R (lift resv (Model.read f ff n g) d) st
    (Run.result D L R m d lb lib fk p g n lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ms.
Proof.
  intros depth width mode how size skip fuel fetch margin services serious ready.
  pose proof ready as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &
    _ & _ & _ & hand & _).
  destruct ((proj1 (proj2 (proj1 hand))) mode) as (rh & _ & _ & _ & copy).
  pose proof rh as (_ & _ & _ & nonnegative & _).
  pose proof (wide_room g n rh margin) as wide.
  assert (room:GzipReadFileHandleA.room g n) by (unfold GzipReadFileHandleA.room in *;lia).
  destruct (Z_le_dec n (gz_have g)) as [covered|short].
  - destruct f as [|f];[lia|]. apply (full resv D);first [eassumption|exact (copy how)|lia].
  - destruct (Z.eq_dec (gz_have g) 0) as [empty|positive],(Z.eq_dec (gz_eof g) 0) as [readable|ended].
    + destruct (GzReadM.gz_serious g) eqn:status.
      * apply serious;assumption.
      * eapply GzipReadCopyContinuationA.run with (prior:=[])(m:=m)(D:=D)(g:=g);
          [exact depth|lia|cbn [length Z.of_nat];lia|exact fetch|exact status|cbn [length Z.of_nat];rewrite Z.sub_0_r;exact wide|exact services|].
        unfold Run.header. cbn [length Z.of_nat]. rewrite Z.sub_0_r.
        split;[lia|exact (conj mode (conj how (conj empty (conj readable (conj skip (conj room ready))))))].
    + eapply GzipReadTerminalCopyA.from_header with (D:=D)(g:=g)(m:=m);first [eassumption|lia|left;tauto].
    + destruct (Z.eq_dec (gz_err g) 0) as [ok|error].
      * eapply GzipReadAtBufferedFileA.from_header with (D:=D)(g:=g)(m:=m);first [eassumption|lia|unfold GzipReadAtBufferedFileA.partial;intuition lia].
      * eapply GzipReadTerminalCopyA.from_header with (D:=D)(g:=g)(m:=m);first [eassumption|lia|right;intuition lia].
    + eapply GzipReadTerminalCopyA.from_header with (D:=D)(g:=g)(m:=m);first [eassumption|lia|right;intuition lia].
Qed.
