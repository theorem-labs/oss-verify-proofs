(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame MState Mem Cells Tac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkReadByteLoopAU GzipBulkReadSeekCallAU GzipGetcSeekProviderAU.
Import ListNotations GzStateS. Local Open Scope Z_scope.
Module Byte:=GzipBulkReadByteAU. Module Input:=GzipGetcSeekProviderAU.
Module Seek:=GzipBulkReadSeekReturnAU. Module Result:=GzipBulkReadReturnAU.
Module Dst:=GzipBulkReadDestinationAU. Module Frame:=GzipBulkFetchBufferAU.
Local Notation depth:=Input.depth. Local Notation child:=Input.child.
Local Notation wz:=(Z_to_bv 64). Local Notation fake fb:=(Byte.B.mkABlock (Byte.B.ABFake 0) fb 64).
Section Service.
Context {rc:runConstT} (resv:list (Z*Z)) (fetch:Input.provider resv).
Lemma loops : Byte.service resv depth.
Proof.
  apply (GzipBulkReadByteLoopAU.run resv depth child);
    try exact (Input.refill resv fetch);vm_compute;repeat split;congruence.
Qed.
Lemma pending : Byte.Invoke.service resv depth (fun g=>GzipGetcInvokeAU.conditions g /\ 0<gz_skip g).
Proof.
  intros L R m st d lb lib fk lo B fb q tp fc p g f sf gp t0 t1 t2 a3 a4 a5 a6 a7 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr Q
    base ra layout parent pinned held live aligned geo shadow floor limit unsigned ptr mode [cond active] bounded file fuel turns next.
  destruct (Byte.buffer resv depth L R m st d lb lib fk lo B p g fb ra (wz q) tp fc parent held live aligned geo shadow ltac:(now rewrite unsigned) limit)
    as (placed & [junk dst] & below). fold base in placed,dst,below.
  destruct (Dst.geometry resv depth _ L R m st d lb lib (fake fb::fk) ra (wz q) tp fc lo B p g base 1 placed ltac:(lia)
    ltac:(vm_compute;congruence) parent held) as (_ & _ & _ & apart).
  assert (dest:Frame.destination base 1 (fake fb::fk)) by (right;exists fb;repeat split;now left).
  pose proof parent as [(_ & _ & unique & _) (_ & _ & _ & _ & _ & _ & _ & low & room & _)].
  change (DState.d_alloc_n d+17<2^31) in room.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  - eapply (Result.mode resv 1 R m d lib p g f sf st _ (Seek.result depth L R m d lb lib (fake fb::fk) lo B p base 1 g ra (wz q) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11));
    [lia|exact held|exact mode|exact file|exact low|lia|exact unique|].
    eapply (Seek.bind resv depth L R m d lb lib (fake fb::fk) lo B p base 1 g ra (wz q) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 f sf st);
      [lia|exact active|exact fuel|exact held|exact mode|exact file|exact bounded| |].
    + eapply (GzipBulkReadSeekCallAU.call resv depth child L R m d st lb lib (fake fb::fk) lo B p base 1 g
        ra (wz q) gp tp t0 t1 t2 s0 s1 (wz p) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc f sf junk);
        first [exact (Input.skip resv fetch)|eassumption|now left|apply wa_unsigned;lia|vm_compute;repeat split;congruence].
    + exact (loops g f L R m d st lb lib fk lo B p fb ra (wz q) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc
        fuel layout placed parent pinned held mode cond bounded file f).
  - intros [[bytes h] dx] sx Rx mx [(final & libx & fcx & (i0 & i1 & i2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & i3 & i4 & i5 & i6 & fx & ->) &
      post & listing & held2 & keeps & data & maps & whole & count) read].
    replace (ret_pc ra) with ra by (apply bv_eq;reflexivity).
    exact (next bytes h dx sx Rx i0 i1 i2 b1 b2 b3 b4 b5 b6 b7 i3 i4 i5 i6 fx fcx final libx post listing (proj2 held2) keeps
      (Result.public_handle dx libx final p bytes h held2 read) data maps whole count).
Qed.
Theorem read eligible (allowed:forall g,eligible g -> GzipGetcInvokeAU.conditions g) : Byte.Invoke.service resv depth eligible.
Proof.
  eapply (Byte.cases resv depth);[exact allowed| |exact pending].
  apply Byte.no_skip;[vm_compute;congruence|exact loops].
Qed.
End Service.
