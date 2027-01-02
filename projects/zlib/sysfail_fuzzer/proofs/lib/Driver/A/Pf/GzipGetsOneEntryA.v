(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Walk RunConst Frame MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import -(notations) DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA RTlsA ArmStmtSA SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS LibRepFullA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA ArmKitM1SA ASpPresSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AFpZone AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A43_proof SA_A43_walk GzipGetsOperandsA GzipGetsOneCallA GzipGetsOneSiteA.
Import ListNotations. Local Open Scope Z_scope.
Module Op := SA_A43_proof.
Module W := SA_A43_walk.
Module Input := GzipGetsOperandsA.
Module One := GzipGetsOneSiteA.
#[local] Abbreviation lr := LibRepFullA.librepFullA.
#[local] Abbreviation hp := LibRepA.hpA.
#[local] Abbreviation AI := AInstanceFSA.AI_SA.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation MDA := (MD PStateA AsanCtrl.aptr zt zobj).

Definition ordinary (d:DS) := forall i e g, fst (ArmKitM1SA.hgetDA K_GZ d)=Some (i,e) -> h_p e=Some (ZO_gz g) ->
  GzipGetsOneCallA.accepted g /\ h_kind e=K_GZ.

Section Entry.
Context {rc:runConstT} (resv:list (Z*Z)).
Definition result := option (N * handle zobj * (option (list Z) * gzst)).
Definition prefix : MDA result := bindD Op.mHG43 (fun w=>bindD Op.mBD43 (fun b=>
  match w with
  | Some (i,e) => match h_p e with Some (ZO_gz g) => bindD (Op.mGG43 resv (Z.of_N b) g) (fun r=>retD (Some (i,e,r)))
    | _ => retD None end
  | None => retD None end)).
Definition exit F FB R d m sv s9 s10 s11 (res:result) (dx:DS) sx Rx ms :=
  AFpZone.fpk (ac_L F) R Rx /\ exists fx mx,
  frm0 fx /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m mx /\ Op.room43 d 0 dx /\
  match res with
  | None=>exists a0 s7 s8,Op.st43 lr hp AI F FB Rx dx sx mx sv /\
    Op.ret43 F FB (wz 2) SA_DEPI a0 (wz 0) s7 s8 s9 s10 s11 fx mx ms
  | Some (idx,e,(out,g))=>exists p,Op.ret43 F FB (wz 2) W.SA43_RET_GETS (wz AddrAS.d_sc_io) (wz p) (wz (FB+208)) (wz 1) s9 s10 s11 fx mx ms /\
    One.present F FB Rx dx sx mx sv idx (h_n e) g p /\ One.line mx out /\ h_kind e=K_GZ /\ h_p e=Some (ZO_gz g) /\ nthN idx (d_h dx) h_empty=e /\ gz_mode g=GZ_READ
  end.

Theorem enter F FB R d s m sv ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc :
  Op.ctx43 resv F FB sv -> Op.st43 lr hp AI F FB R d s m sv -> Op.room43 d 0 d -> frm0 fc ->
  fst (Input.length_arg d)=1%N -> ordinary d ->
  implMDA R (prefix d) s (fun r sx Rx ms=>exit F FB R d m sv s9 s10 s11 (fst r) (snd r) sx Rx ms)
    (MS (arm_regsSA F FB (wz 2) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
      s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz (SA_ARM_ENTRY 43)) fc None m (seg_rom psegsAS)).
Proof.
  intros ctx state room frm length normal.
  unfold prefix. rewrite W.sa43_entry_arm. apply Op.implMDA_prefix43. unfold arm_regsSA.
  eapply (W.sa43_s0 _ R (V_A F) m fr fc),evtF_done.
  eapply Op.implMDA_bindD43 with (Q1:=fun r sx Rx ms=>Op.hg_post43 lr hp AI F FB R d m sv s6 s7 s8 s9 s10 s11 (fst r) (snd r) sx Rx ms /\
    snd r=Input.next d /\ fst (ArmKitM1SA.hgetDA K_GZ d)=fst r).
  { apply Op.implMDA_run43 with (g:=ArmKitM1SA.hgetDA K_GZ);[apply ArmKitM1SA.dsl_hget_runA|].
    pose proof (Input.handle resv F FB R d s m sv t0 t1 t2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc ctx state room frm) as pick.
    unfold implMDA,Op.mHG43 in pick. rewrite ArmKitM1SA.dsl_hget_runA in pick.
    eapply evtF_mono;[exact pick|]. intros ms (post & cursor);exact (conj post (conj cursor eq_refl)). }
  intros w d2 s2 R2 ms2 (post2 & next2 & chosen). cbn [fst snd] in post2,next2,chosen. subst d2.
  destruct post2 as (fk2 & p & f2 & m2 & c2 & (r2 & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & fr2 & ->) &
    form2 & state2 & pres2 & room2 & found2).
  apply Op.implMDA_prefix43. unfold arm_regsSA. eapply (W.sa43_s1 _ R2 (V_A F) (wz p) m2 fr2 f2),evtF_done.
  eapply Op.implMDA_bindD43;[eapply Input.bounded;eassumption|].
  intros b d3 s3 R3 ms3 (post3 & read). cbn [fst snd] in post3.
  destruct post3 as (fk3 & u & f3 & m3 & c3 & (r3 & v0 & v1 & v2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & fr3 & ->) &
    form3 & state3 & pres3 & room3 & width & be & found3).
  change ((b,d3)=Input.length_arg d) in read.
  assert (one:b=1%N) by (rewrite <-(f_equal fst read) in length;exact length).
  pose proof (AFpZone.fpk_trans _ _ _ _ fk2 fk3) as fk.
  pose proof (Op.presFA_trans43 AI _ _ _ _ _ pres2 pres3) as kept.
  pose proof ctx as (_ & _ & fb & _). destruct (Op.fb43_rng FB fb) as (low & high).
  assert (range:0<=p<2^64) by (destruct w as [[i e]|];[destruct found3 as (positive & _);lia|change (p=0) in found3;lia]).
  apply Op.implMDA_prefix43. unfold arm_regsSA.
  eapply (W.sa43_s2 _ R3 FB p u m3 fr3 f3);[exact range|exact width|exact low|exact high| |].
  - intro zero. destruct w as [[i e]|];[destruct found3 as (positive & _);lia|].
    apply evtF_done,implMDA_ret,evtF_done. unfold exit. split;[exact fk|].
    exists f3,m3. split;[exact form3|]. split;[exact kept|]. split;[exact room3|].
    exists (wz u),s7,s8. split;[now exists c3|]. subst p. unfold Op.ret43,arm_regsSA. repeat eexists.
  - intro nz. destruct w as [[i e]|];[|exact (False_rect _ (nz found3))].
    pose proof found3 as (_ & idx & selected & (g & payload) & _).
    destruct (normal i e g chosen payload) as (accept & kind).
    apply evtF_done. cbv beta iota zeta. rewrite payload,<-be,one. cbn [Z.of_N].
    eapply Op.implMDA_bindD43 with (Q1:=fun r sx Rx ms=>Op.gg_post43 AI One.present One.line F FB R3 d m3 sv i (h_n e) p 1 s9 s10 s11 (fst r) (snd r) sx Rx ms /\ r=((Some [0],g),d3)).
    { apply Op.implMDA_run43 with (g:=fun d'=>(Some [0],g,d'));[intro;apply One.model;exact accept|].
        pose proof (One.service resv F FB R3 d d3 s3 m3 c3 sv i e g p v0 v1 v2 e3 e4 e5 e6 e7 s9 s10 s11 v3 v4 v5 v6 fr3 f3 ctx state3 room3 form3 found3 payload accept) as callee.
        unfold implMDA in callee. rewrite (One.model resv g d3 s3 accept) in callee. cbn [retD Monad.mret] in callee.
        eapply evtF_mono;[exact callee|]. intros ms ok. exact (conj ok eq_refl). }
    intros [out g'] dx sx Rx ms (post & eqres). injection eqres as -> -> ->.
    destruct post as (grow & q & k & fx & mx & ret & form & pres & bound & room' & updated & bytes & ->).
    apply implMDA_ret,evtF_done. unfold exit. split;[eapply AFpZone.fpk_trans;eassumption|].
    exists fx,mx. split;[exact form|]. split;[eapply Op.presFA_trans43;eassumption|]. split;[exact room3|].
    exists p. exact (conj ret (conj updated (conj bytes (conj kind (conj payload (conj selected (proj1 accept))))))).
Qed.
End Entry.
