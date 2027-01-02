(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState SysStateBody GzReadM GzReadFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP.
Import ListNotations.
Open Scope Z_scope.

Section LoadEvtF.
  Variable segs : list Segment.
  Variable RNG : footprint.
  Variables fd len : Z.
   
  Variable I : list Z -> SysState.sysS -> Z -> machine_state -> Prop.
  Variable E : Z -> list Z -> SysState.sysS -> Z -> machine_state -> Prop.
   
  Hypothesis TURN : forall acc s e ms, I acc s e ms -> SysState.sys_wf s -> Z.of_nat (length acc) < len ->
    let '(r, e', bs, s') :=
      SysState.sys_read s e fd (Z.min (len - Z.of_nat (length acc)) GzReadM.GZ_LOAD_MAX) false in
    evtF segs RNG (fun ms' => if r <=? 0 then E r acc s' e' ms'
                              else if Z.of_nat (length acc) + r <? len then I (acc ++ bs) s' e' ms'
                              else E r (acc ++ bs) s' e' ms') ms.

  Lemma load_loop_evtF_fuel : forall (n : nat) acc s e ms, I acc s e ms -> SysState.sys_wf s ->
    Z.of_nat (length acc) < len -> (Z.to_nat (len - Z.of_nat (length acc)) < n)%nat ->
    evtF segs RNG (fun ms' => let '(r, acc', s', e') := GzLoadKitP.load_run n fd len acc s e in E r acc' s' e' ms') ms.
  Proof using TURN.
    induction n as [|n IH]; intros acc s e ms HI WF HL HF; [lia|].
    pose proof (TURN acc s e ms HI WF HL) as T. cbn [GzLoadKitP.load_run].
    pose proof (GzReadFacts.sys_read_ret_len s e fd (Z.min (len - Z.of_nat (length acc)) GzReadM.GZ_LOAD_MAX) false WF)
      as RLN.
    assert (N0 : 0 <= Z.min (len - Z.of_nat (length acc)) GzReadM.GZ_LOAD_MAX)
      by (unfold GzReadM.GZ_LOAD_MAX; lia).
    pose proof (SysStateBody.sys_read_wf s e fd (Z.min (len - Z.of_nat (length acc)) GzReadM.GZ_LOAD_MAX) false WF N0)
      as WF'.
    destruct (SysState.sys_read s e fd (Z.min (len - Z.of_nat (length acc)) GzReadM.GZ_LOAD_MAX) false)
      as [[[r e'] bs] s'].
    cbn [snd] in WF'. cbv beta iota zeta in T, RLN |- *.
    destruct (r <=? 0) eqn:R0; [exact T|].
    apply Z.leb_gt in R0. specialize (RLN R0).
    destruct (Z.of_nat (length acc) + r <? len) eqn:RL; [| exact T].
    apply Z.ltb_lt in RL.
    eapply evtF_cut; [exact T|]. intros ms' HI'. cbv beta in HI'.
    apply IH; [exact HI'| exact WF'| rewrite length_app, Nat2Z.inj_add; lia| rewrite length_app, Nat2Z.inj_add; lia].
  Qed.

   
  Lemma load_loop_evtF : forall acc s e ms, I acc s e ms -> SysState.sys_wf s -> Z.of_nat (length acc) < len ->
    evtF segs RNG (fun ms' => let '(r, acc', s', e') := GzLoadKitP.load_run (S (Z.to_nat len)) fd len acc s e in
                              E r acc' s' e' ms') ms.
  Proof using TURN.
    intros acc s e ms HI WF HL. apply load_loop_evtF_fuel; [exact HI| exact WF| exact HL| lia].
  Qed.
End LoadEvtF.
