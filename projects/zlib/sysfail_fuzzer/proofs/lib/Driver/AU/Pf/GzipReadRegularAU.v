(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzReadM GzReadRun GzReadFuel GzErrorS StrError ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZliftDexitA GzWriteSAU GzRepsCAU GzReadSAUW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipReadAfterAU GzipReadPublicZeroAU GzipGetcReadTraceAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
Import ListNotations. Local Open Scope Z_scope.
Local Notation handle := (GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation DS := (DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Local Notation impl := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA).
Definition public n g f sf := fun hk:ZHooksS.gzhooks ZHooksS.zgS=>GzReadM.gzread_m StrError.strerror_m
    (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m f) hk f sf f n g.
Definition result (a:list Z*gzst) :=
  let '(bytes,g):=a in (GzipReadAfterAU.value (Z.of_nat (length bytes)) (gz_err g),bytes,g).
Definition ordinary (bytes:list Z) g :=
  bytes=[] -> GzReadM.gz_serious g=false -> gz_again g=0.
Lemma model n g f sf start bytes g' final :
  gz_mode g=GZ_READ -> gz_again g=0 -> (GzReadM.gz_serious g && (gz_have g=?0))%bool=false -> 0<=n<=32768 ->
  GzipGetcReadTraceAU.read_n n g f sf (ZHooksS.hooksS ZHooksD.G0) start=Prog.MRet ((bytes,g'),final) ->
  ordinary bytes g' -> public n g f sf (ZHooksS.hooksS ZHooksD.G0) start=Prog.MRet (result (bytes,g'),final).
Proof.
  intros reading idle enter width run regular. unfold public,GzReadM.gzread_m.
  rewrite reading,idle,!Z.eqb_refl,Bool.andb_true_r,enter.
  cbn [negb ZIface.sbind ZIface.sret Prog.mbind fst snd].
  rewrite (proj2 (Z.leb_gt 2147483648 n) ltac:(lia)). unfold ZIface.sbind.
  unfold GzipGetcReadTraceAU.read_n in run. rewrite run. cbn [Prog.mbind fst snd].
  destruct bytes as [|b rest];[|reflexivity].
  unfold result,GzipReadAfterAU.value,GzipReadPublicZeroAU.answer. cbn [length Z.of_nat Nat.eqb].
  unfold GzReadM.gz_serious in *. change ZIface.Z_OK with 0 in *. change ZIface.Z_BUF_ERROR with (-5) in *.
  destruct ((gz_err g'=?0) || (gz_err g'=?(-5)))%bool eqn:err;[|reflexivity].
  assert (idle':gz_again g'=0) by (apply regular;[reflexivity|unfold GzReadM.gz_serious;rewrite err;reflexivity]).
  rewrite idle',Z.eqb_refl. reflexivity.
Qed.

Section Replay.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation lift := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Lemma replay R m (d:DS) lib p g n f sf st ms (Q E:_ -> _ -> _ -> _ -> Prop) :
  handle m d lib p g -> gz_mode g=GZ_READ -> gz_again g=0 ->
  (GzReadM.gz_serious g && (gz_have g=?0))%bool=false -> 0<=n<=32768 -> GzReadSAUW2.rd_f2sA g d ->
  (forall bytes g' gh, GzipGetcReadTraceAU.read_n n g f sf (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d)=Prog.MRet ((bytes,g'),gh) ->
      ordinary bytes g') ->
  impl R (lift (GzipGetcReadTraceAU.read_n n g f sf) d) st E ms ->
  (forall bytes g' d' st' R' ms', GzReadRun.gz_rdWB g' -> ordinary bytes g' ->
    E ((bytes,g'),d') st' R' ms' -> ExecF.evtF psegsAUS R' (Q (result (bytes,g'),d') st' R') ms') ->
  impl R (lift (public n g f sf) d) st Q ms.
Proof.
  intros hand mode again enter width (_ & wf & _) outcomes native next.
  destruct (GzipGetcReadTraceAU.read_facts_at n m d lib p g f sf ltac:(lia) hand mode (ZHooksS.gs0 d) wf)
    as ([bytes g'] & gh & es & actual & log & sched & cfg & ev & ticks & cost & req & peak & wf' & relation & values).
  pose proof (outcomes bytes g' gh actual) as regular.
  eapply (ZliftDexitA.zliftS_then_dA (ModelA.amallocD resv) ModelA.afreeD R _ _ ZHooksD.G0
    (public n g f sf) (GzipGetcReadTraceAU.read_n n g f sf) (fun z=>Prog.MRet (result (fst z),snd z)) result d st E Q ms).
  - rewrite actual. exact (model n g f sf _ bytes g' gh mode again enter width actual regular).
  - reflexivity.
  - exact native.
  - intros a gh' trace d' st' R' ms' after zip cfg' tick. rewrite actual in trace;injection trace as <- <-.
    apply next;[exact (proj1 (proj2 relation))|exact regular|exact after].
Qed.
End Replay.
