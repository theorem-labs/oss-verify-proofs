(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipReadFileModel GzReadM GzReadFacts ZHooksS SysState SysStateBody.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
Import ListNotations. Local Open Scope Z_scope.
Local Notation count bs := (Z.of_nat (length bs)).

 
Lemma short_result fuel fd n acc sy e r bs sy' e' :
  count acc<n -> SysState.sys_wf sy -> r<=0 ->
  GzLoadKitP.load_run fuel fd n acc sy e=(r,bs,sy',e') -> count bs<n.
Proof.
  revert acc sy e. induction fuel as [|fuel IH];intros acc sy e short wf nonpos run.
  - cbn [GzLoadKitP.load_run] in run;injection run as _ <- _ _;exact short.
  - set (k:=Z.min (n-count acc) GzReadM.GZ_LOAD_MAX).
    pose proof (GzReadFacts.sys_read_ret_len sy e fd k false wf) as size.
    pose proof (SysStateBody.sys_read_wf sy e fd k false wf ltac:(unfold k,GzReadM.GZ_LOAD_MAX;lia)) as wf'.
    cbn [GzLoadKitP.load_run] in run;fold k in run.
    destruct (SysState.sys_read sy e fd k false) as [[[ret er] chunk] next]. cbn [snd fst] in wf'.
    destruct (Z.leb_spec ret 0).
    + injection run as _ <- _ _;exact short.
    + specialize (size ltac:(lia)). destruct (Z.ltb_spec (count acc+ret) n).
      * eapply (IH (acc++chunk) next er);[rewrite length_app,Nat2Z.inj_add;lia|exact wf'|exact nonpos|exact run].
      * injection run as -> _ _ _;lia.
Qed.

Lemma short_length fuel fd n acc sy e bs sy' e' :
  count acc<n -> SysState.sys_wf sy ->
  GzLoadKitP.load_run fuel fd n acc sy e=(0,bs,sy',e') -> count bs<n.
Proof. intros short wf run;eapply short_result;[exact short|exact wf| |exact run];lia. Qed.

Definition returned g got := gz_set_past 1 (GzipReadFileModel.advance (gz_set_eof 1 g) got).

Theorem read message fail look decomp garb fuel sf ff n g t sc cfg sy e log bytes next err :
  0<n<=32768 -> GzipReadFileModel.direct g n -> gz_avail_in g=0 -> gz_again g=0 -> SysState.sys_wf sy ->
  GzLoadKitP.load_run (S (Z.to_nat n)) (gz_fd g) n [] sy 0=(0,bytes,next,err) ->
  GzReadM.gz_read_m message fail look decomp (ZHooksS.hooksS garb) (S fuel) sf ff n g
    (ZHooksS.mkGS t sc cfg sy e log) = Prog.MRet ((bytes,returned g (count bytes)),ZHooksS.mkGS t sc cfg next err log).
Proof.
  intros width (skip & empty & start & how & large) avail again wf run.
  pose proof (short_length _ _ n [] _ _ _ _ _ ltac:(cbn;lia) wf run) as partial.
  pose proof (GzLoadKitP.gz_load_m_run_eof message fail garb g n t sc cfg sy e log 0 bytes next err run eq_refl) as load.
  assert (unchanged:gz_set_again 0 g=g) by (rewrite <-again;destruct g;reflexivity).
  rewrite unchanged in load. assert (beginning:gz_eof g=0) by tauto.
  set (updated:=GzipReadFileModel.advance (gz_set_eof 1 g) (count bytes)).
  set (gs:=ZHooksS.mkGS t sc cfg next err log).
  assert (at_end:GzReadM.gz_read_loop message fail look decomp (ZHooksS.hooksS garb) fuel ff (n-count bytes) bytes updated gs =
    Prog.MRet ((bytes,updated),gs)).
  { destruct fuel;[reflexivity|]. cbn [GzReadM.gz_read_loop].
    change (gz_have updated) with (gz_have g). change (gz_eof updated) with 1.
    change (gz_avail_in updated) with (gz_avail_in g). change (gz_how updated) with (gz_how g).
    rewrite empty,avail,how. reflexivity. }
  unfold GzReadM.gz_read_m. rewrite (proj2 (Z.eqb_neq n 0) ltac:(lia)),skip,Z.eqb_refl.
  cbn [ZIface.sret ZIface.sbind Prog.mbind fst snd]. change (0 =? -1) with false.
  unfold ZIface.sbind at 1. cbn [GzReadM.gz_read_loop].
  rewrite empty,beginning,(Z.eqb_refl 0),how,(Z.min_l n 4294967295 ltac:(lia)).
  change (COPY =? LOOK) with false. rewrite (proj2 (Z.ltb_ge _ _) large),Z.eqb_refl.
  cbn [negb orb andb ZIface.sbind ZIface.sret Prog.mbind fst snd].
  unfold ZIface.sbind. rewrite load. cbn [Prog.mbind fst snd app]. fold gs.
  change (GzReadM.gz_set_xfer _ _ _ _ (gz_set_eof 1 g)) with updated.
  rewrite (proj2 (Z.eqb_neq (n-count bytes) 0) ltac:(lia)).
  change (0 =? -1) with false. cbn [orb]. rewrite at_end. cbn [Prog.mbind fst snd].
  change (gz_eof updated) with 1. rewrite (proj2 (Z.eqb_neq (n-count bytes) 0) ltac:(lia)).
  reflexivity.
Qed.
