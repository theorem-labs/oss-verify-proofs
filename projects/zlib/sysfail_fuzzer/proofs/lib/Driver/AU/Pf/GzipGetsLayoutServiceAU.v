(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipGets Require Combined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFetchIndexedAU GzipFetchLayoutAU.
 
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipBufferedGets GzipGetsRejected GzipGetsFileLoop GzGetsM GzReadM DriverGzipFrames.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A43_proof GzipGetsOneModelA GzipGetsBufferedModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require GzipGetsCases GzipGetsCallModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrGetsAU DriverAstrScopedOperationAU DriverAstrRepAU
  GzipGetsOneInputsAU GzipGetcEffectSiteAU GzipReadFieldsAU GzipGetsNativeFetchAU GzipGetsLayoutEmptyFetchAU GzipGetsLayoutBufferedFetchAU GzipGetcInvokeAU.
Import ListNotations. Local Open Scope Z_scope.
Module Site := DriverAstrGetsAU.
Module Input := GzipGetsOneModelA.Input.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).

Definition files (d:DS) := SysState.sysm_file_size (zt_sys (d_t d))<=SysState.FILE_MAX /\ SysAbsentOk.sys_absent_ok (zt_sys (d_t d)).

Lemma read_files d0 b d : Input.length_arg d0=(b,d) -> files d0 -> files d.
Proof.
  intro args. pose proof (GzipGetsOneModelA.Calc.boundedD_prstep SC_IO (Input.next d0)) as (pc & rng & eq & _).
  fold (Input.length_arg d0) in eq. rewrite args in eq. cbn [snd] in eq. subst d;exact (fun x=>x).
Qed.

Definition pending {rc:runConstT} resv := Site.call_for resv (fun d g=>GzipGetsCases.remaining d /\
  gz_mode g=GZ_READ /\ GzipGetcInvokeAU.conditions g /\ 0<gz_want g /\ files d /\ (gz_again g<>0 \/ gz_skip g<>0)).

Theorem at_dispatch {rc:runConstT} resv D child :
  GzipFetchIndexedAU.specification resv child -> 0<child<=D-144 -> child mod 8=0 -> 4528<=D<=ARM_STACK_A-SAU_DS_FRAME ->
  pending resv -> DriverAstrScopedOperationAU.at_dispatch resv DriverGzipFrames.slots 43%N.
Proof.
  intros fetch fits aligned stack pending_call.
  assert (reached:Site.call_for resv (fun d g=>GzipGetsCases.remaining d /\ gz_mode g=GZ_READ /\ GzipGetcInvokeAU.conditions g /\ 0<gz_want g /\ files d)).
  { intros F FB R d0 d s m c sv i e g p b fc ms (outside & read & conditions & want & file).
  lazymatch goal with |- ?result=>assert (rest:gz_again g<>0 \/ gz_skip g<>0 -> result) end.
  { intro test. exact (pending_call F FB R d0 d s m c sv i e g p b fc ms
      (conj outside (conj read (conj conditions (conj want (conj file test)))))). }
  destruct (Z.eq_dec (gz_again g) 0) as [again|retry];[|apply rest;now left].
  destruct (Z.eq_dec (gz_skip g) 0) as [skip|seek];[|apply rest;now right]. clear rest.
  intros args chosen payload kind ctx state room slot bound width form runtime entry.
  pose proof outside as (j & f & h & picked & stored & _ & allowed & many & unavailable).
  rewrite chosen in picked;injection picked as <- <-;rewrite payload in stored;injection stored as <-.
  change (Input.length_arg d0 = (b,d)) in args.
  rewrite args in many,unavailable;cbn [fst] in many,unavailable.
  pose proof room as (_ & previous & effect & inv).
  destruct (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) (proj1 (proj2 state))) as [ordinary format].
  destruct (GzipGetsOneInputsAU.selected_handle F FB R d s m c i e g p ordinary inv slot payload)
      as (la & lib & er & opened & hand).
  assert (er=Z_to_bv 64 (zt_errno (d_t d))) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo in opened;tauto). subst er.
  destruct (read_files d0 b d args file) as [cap absent]. pose proof (ArmKitPA.mf_stepsA _ _ _ effect) as steps.
  pose proof (proj2 (GzipGetcEffectSiteAU.environment F FB R d s m c sv g 0 (proj1 (proj2 (proj2 (proj2 ctx)))) inv ltac:(lia)
    la lib opened ltac:(pose proof (proj1 previous);lia) bound cap absent)) as usable.
  pose proof (proj1 ((proj1 (proj2 (proj1 hand))) read)) as rh.
  pose proof (GzipReadFieldsAU.have_range g rh) as hv.
  assert (accept:GzipBufferedGets.accepted g).
  { split;[exact read|]. split;[exact again|]. split;[exact skip|].
    destruct (Z.eq_dec (gz_err g) 0) as [->|bad0];[now left|].
    destruct (Z.eq_dec (gz_err g) (-5)) as [->|bad5];[right;now left|].
    right;right. destruct (Z_lt_dec 0 (gz_have g));[assumption|]. exfalso;apply allowed. right.
    split;[|split;lia]. unfold GzReadM.gz_serious, ZIface.Z_OK,ZIface.Z_BUF_ERROR.
    now rewrite (proj2 (Z.eqb_neq _ _) bad0),(proj2 (Z.eqb_neq _ _) bad5). }
  set (n:=Z.of_N b) in *. assert (wide:1<n<=32768) by (destruct (Z.eq_dec n 1);[exfalso;apply many;auto|lia]).
  destruct (Z.eq_dec (gz_have g) 0) as [empty|buffered].
  - eapply (GzipGetsLayoutEmptyFetchAU.run resv D child F FB R d0 d s m c sv i e g p n fc ms);
      first [assumption|exact (proj2 conditions)].
  - assert (short:0<gz_have g<n-1).
    { destruct (Z_lt_dec (gz_have g) (n-1));[lia|]. exfalso;apply unavailable.
      assert (live:0<gz_have g) by lia. assert (enough:n-1<=gz_have g) by lia.
      exact (conj read (conj again (conj skip (conj live (conj (proj1 wide) (or_introl enough)))))). }
    assert (miss:GzGetsM.eol_index (GzipBufferedGets.chunk g (n-1)) 0=None).
    { destruct (GzGetsM.eol_index (GzipBufferedGets.chunk g (n-1)) 0) as [k|] eqn:found;[|reflexivity].
      exfalso;apply unavailable. exact (conj read (conj again (conj skip (conj (proj1 short) (conj (proj1 wide)
        (or_intror (GzipGetsFileLoop.newline _ _ _ found))))))). }
    eapply (GzipGetsLayoutBufferedFetchAU.run resv D child F FB R d0 d s m c sv i e g p n fc ms);
      first [assumption|exact (proj2 conditions)].
  }
  intros F FB R d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
    s6 s7 s8 s9 t3 t4 t5 t6 fr fc m ok top block fp mem len frame fake inv [room table] bits reserved gp0 tp0 form cap gzip kit.
  destruct (GzipGetsCases.cases d ltac:(GzipGetsCases.type_selected mem constr:(DriverAstrRepAU.kinds)))
    as [(item & start)|[single|[line|outside]]].
  - eapply (Site.early resv d item start);eassumption.
  - eapply (Site.one resv d single);eassumption.
  - eapply (Site.buffered resv d line);eassumption.
  - eapply (Site.from_call_for resv _ (GzipGets.Combined.lift resv _ reached) d);try eassumption.
    intros i e g picked payload. destruct (GzipGetsCallModel.reached_reader d i e g table outside picked payload) as (mode & conditions & positive).
    exact (conj outside (conj mode (conj conditions (conj positive (conj (cap ltac:(lia)) (proj2 gzip)))))).
Qed.

Definition fetch_depth := ARM_STACK_A-SAU_DS_FRAME-GzipGetsNativeFetchAU.frame_size.

Corollary operation {rc:runConstT} resv :
  GzipFetchIndexedAU.specification resv fetch_depth -> pending resv ->
  DriverAstrScopedOperationAU.at_dispatch resv DriverGzipFrames.slots 43%N.
Proof.
  intros fetch rest. eapply (at_dispatch resv (ARM_STACK_A-SAU_DS_FRAME) fetch_depth);try assumption.
  all:unfold fetch_depth,ARM_STACK_A,SAU_DS_FRAME,GzipGetsNativeFetchAU.frame_size;cbn;lia.
Qed.
