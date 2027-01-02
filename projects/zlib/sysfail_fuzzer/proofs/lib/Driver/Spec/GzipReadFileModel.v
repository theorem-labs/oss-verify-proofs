(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadFacts ZHooksS SysState SysStateBody.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
Import ListNotations. Local Open Scope Z_scope.

Definition direct g n := gz_skip g=0 /\ gz_have g=0 /\ (gz_eof g=0 \/ gz_avail_in g<>0) /\
  gz_how g=COPY /\ 2*gz_size g<=n.
Definition advance g n := GzReadM.gz_set_xfer (gz_have g) (gz_next g) (SysState.s64 (gz_pos g+n)) (gz_skip g) g.

Lemma full_length fuel fd n acc sy e r bs sy' e' :
  Z.of_nat (length acc)<n -> SysState.sys_wf sy -> 0<r ->
  GzLoadKitP.load_run fuel fd n acc sy e=(r,bs,sy',e') -> Z.of_nat (length bs)=n.
Proof.
  revert acc sy e. induction fuel as [|fuel IH];intros acc sy e before wf pos run.
  - cbn [GzLoadKitP.load_run] in run;injection run as <- _ _ _;lia.
  - set (k:=Z.min (n-Z.of_nat (length acc)) GzReadM.GZ_LOAD_MAX).
    assert (kind:0<=k<=n-Z.of_nat (length acc)) by (unfold k,GzReadM.GZ_LOAD_MAX;lia).
    pose proof (GzReadFacts.sys_read_len sy e fd k false ltac:(lia)) as bounded.
    pose proof (GzReadFacts.sys_read_ret_len sy e fd k false wf) as counted.
    pose proof (SysStateBody.sys_read_wf sy e fd k false wf ltac:(lia)) as wf'.
    cbn [GzLoadKitP.load_run] in run;fold k in run.
    destruct (SysState.sys_read sy e fd k false) as [[[read errno] chunk] next].
    cbn [snd fst] in bounded,wf'. destruct (Z.leb_spec read 0).
    + injection run as <- _ _ _;lia.
    + specialize (counted ltac:(lia)). destruct (Z.ltb_spec (Z.of_nat (length acc)+read) n).
      * eapply (IH (acc++chunk) next errno);[rewrite length_app,Nat2Z.inj_add;lia|exact wf'|exact pos|exact run].
      * injection run as <- <- _ _. rewrite length_app,Nat2Z.inj_add;lia.
Qed.

Theorem full message fail look decomp garb fuel sf ff n g t sc cfg sy e log r bytes next err :
  0<n<=32768 -> direct g n -> gz_again g=0 -> SysState.sys_wf sy -> 0<r ->
  GzLoadKitP.load_run (S (Z.to_nat n)) (gz_fd g) n [] sy 0=(r,bytes,next,err) ->
  GzReadM.gz_read_m message fail look decomp (ZHooksS.hooksS garb) (S fuel) sf ff n g
    (ZHooksS.mkGS t sc cfg sy e log) = Prog.MRet ((bytes,advance g n),ZHooksS.mkGS t sc cfg next err log).
Proof.
  intros width (skip & empty & pending & how & large) again wf pos run.
  pose proof (full_length (S (Z.to_nat n)) (gz_fd g) n [] sy 0 r bytes next err ltac:(cbn;lia) wf pos run) as total.
  pose proof (GzLoadKitP.gz_load_m_run_ok message fail garb g n t sc cfg sy e log r bytes next err run pos) as load.
  assert (unchanged:gz_set_again 0 g=g) by (rewrite <-again;destruct g;reflexivity).
  rewrite unchanged in load.
  assert (can_read:((negb (gz_eof g =? 0)) && (gz_avail_in g =? 0))%bool=false).
  { destruct pending as [eof|avail];[now rewrite eof,Z.eqb_refl|rewrite (proj2 (Z.eqb_neq _ _) avail);apply Bool.andb_false_r]. }
  unfold GzReadM.gz_read_m. rewrite (proj2 (Z.eqb_neq n 0) ltac:(lia)),skip,Z.eqb_refl.
  cbn [ZIface.sret ZIface.sbind Prog.mbind fst snd]. change (0 =? -1) with false.
  unfold ZIface.sbind at 1. cbn [GzReadM.gz_read_loop].
  rewrite empty,(Z.eqb_refl 0),can_read,how,(Z.min_l n 4294967295 ltac:(lia)).
  change (COPY =? LOOK) with false. rewrite (proj2 (Z.ltb_ge _ _) large),Z.eqb_refl.
  cbn [negb orb andb ZIface.sbind ZIface.sret Prog.mbind fst snd].
  unfold ZIface.sbind. rewrite load. cbn [Prog.mbind fst snd app]. rewrite total,Z.sub_diag,Z.eqb_refl.
  cbn [orb ZIface.sret Prog.mbind fst snd]. rewrite total,Z.sub_diag,Z.eqb_refl.
  reflexivity.
Qed.
