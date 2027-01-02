(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA SA_A19_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require InflatePrimeBodyA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A05_proof_2 CoreCallsA DeflatePrimeReadsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hsiteSA ProgramInputA LocalCursorA A_u16f.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASpKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8 H_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations.
Local Open Scope Z_scope.
Module Q := InflatePrimeBodyA.
Section Call.
Context {rc:runConstT}.
Variable resv:list (Z*Z).
Lemma byte : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (k : Z),
    (Q.ctx19 resv) F FB sv -> (Q.st19c LR HP AI) F FB RNG d s m c sv -> Q.room19 d0 k d ->
    exists P : list byte,
      rd19_pre RNG (V_A F) c P m
      /\ rd19_val c P = -1 + Z.of_N (fst (A_hsiteSA.choiceDA 19%N d))
      /\ forall m' : mem, rd19_post (V_A F) c P m m' ->
           (Q.st19c LR HP AI) F FB RNG (snd (A_hsiteSA.choiceDA 19%N d)) s m' (rd19_c c) sv
           /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
           /\ Q.room19 d0 k (snd (A_hsiteSA.choiceDA 19%N d))
           /\ Q.src_keep19 d c (snd (A_hsiteSA.choiceDA 19%N d)) (rd19_c c).
Proof.
  intros F FB R d0 d s m c sv k (ok & top & fake & len & reserve) (fp & inv & (lo & mid & frame) & fk) room.
  pose proof room as ((_ & pos) & _ & mf & _).
  assert (live:0<zlength (d_prog d)) by (rewrite (ArmKitPA.mf_progA _ _ _ mf);exact pos).
  destruct (ProgramInputA.available LR HP AI F FB R d s m c ok top fake fp inv live) as
    (vat & data & mi & pre & stack & depth & high & apart & endp & plen & bound & shadow & psh & vr & pr & vi & sr & ir & vf & vs & pf & ps & rel & wf).
  destruct (SA_A05_proof_2.cursor8_model05 HP _ _ d c rel wf) as (model & pc).
  set (P:=to_bytes (d_prog d)) in *. exists P. split;[unfold rd19_pre;repeat (split;[assumption|]);assumption|].
  unfold A_hsiteSA.choiceDA. change (A_hsiteS.u8DA d = (u8_val c P,sd_pc d (u8_pc c))) in model.
  rewrite model. cbn [fst snd]. split.
  { unfold rd19_val. rewrite N2Z.inj_mod, Z2N.id by (pose proof (u8_val_range c P);lia). cbn. lia. }
  intros m' (vat' & data' & mi' & shadow' & psh' & mu & wm).
  destruct (LocalCursorA.advance LR HP AI ltac:(CoreCallsA.operation_frame) ltac:(CoreCallsA.operation_frame)
    ltac:(CoreCallsA.operation_frame) ltac:(CoreCallsA.operation_frame) ltac:(CoreCallsA.operation_frame)
    F FB R d s m m' c sv lo mid (u8_pc c) 16 ok top fake len inv frame fk ltac:(lia) pc vat'
    ltac:(intros a outside_;apply mu;cbn [LocalCursorA.writes outside] in *;tauto) wm mi')
    as (inv' & frame' & fk' & keep).
  split;[exact (conj fp (conj inv' (conj (ex_intro _ lo (ex_intro _ mid frame')) fk')))|].
  split;[exact keep|]. split;[exact (DeflatePrimeReadsA.room_pc _ _ _ _ room pc wf)|].
  intros i n z ist pv h;exact h.
Qed.
End Call.
