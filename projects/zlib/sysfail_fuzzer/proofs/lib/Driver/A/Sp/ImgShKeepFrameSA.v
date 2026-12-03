(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import STree AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AImg AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ImgShKeepSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require DASImg.
Import ListNotations.
Open Scope Z_scope.

 
Lemma imgsh_keep_of_wmono : forall {rc : runConstT} (m m' : word -> option byte),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono asegs m m' ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ImgShKeepSA.imgsh_keepSA m m'.
Proof.
  intros rc m m' W A n HW _ _.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono in W.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wr_at in *.
  destruct HW as (H0 & H1 & H). split; [exact H0|]. split; [exact H1|].
  intros i Hi. apply W. exact (H i Hi).
Qed.

 
Lemma wview_of_eq : forall segs (m m' : word -> option byte) x, m' x = m x -> wview segs m' x = wview segs m x.
Proof. intros segs m m' x E. unfold wview. rewrite E. reflexivity. Qed.

 
Lemma imgsh_keep_of_munch : forall {rc : runConstT} (W : list (Z * Z)) (m m' : word -> option byte),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W m m' ->
  Forall (fun iv : Z * Z =>
            snd iv <= addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.shadow_of OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.img_lo)
            \/ addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.shadow_of OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.img_hi) <= fst iv) W ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ImgShKeepSA.imgsh_keepSA m m'.
Proof.
  intros rc W m m' MU FW A n HW HL HH.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wr_at in *.
  destruct HW as (H0 & H1 & HV). split; [exact H0|]. split; [exact H1|].
  intros i Hi. specialize (HV i Hi).
  lazymatch type of HV with
  | wview ?s m ?x <> None =>
      assert (E : m' x = m x);
      [ apply MU; rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa_unsigned by lia;
        clear - FW HL HH Hi; induction W as [|[l h] W IH]; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]; [exact I|];
        inversion FW as [|? ? F1 F2]; subst; cbn in F1; split; [lia | apply IH; exact F2]
      | rewrite (wview_of_eq s m m' x E); exact HV ]
  end.
Qed.

 
Lemma imgsh_keep_of_wmono_out : forall {rc : runConstT} (lo hi : Z) (m m' : word -> option byte),
  (forall x : word, ~ (lo <= bv_unsigned x < hi) -> wview asegs m x <> None -> wview asegs m' x <> None) ->
  (hi <= addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.shadow_of OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.img_lo)
   \/ addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.shadow_of OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.img_hi) <= lo) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ImgShKeepSA.imgsh_keepSA m m'.
Proof.
  intros rc lo hi m m' W D A n HW HL HH.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wr_at in *.
  destruct HW as (H0 & H1 & HV). split; [exact H0|]. split; [exact H1|].
  intros i Hi. specialize (HV i Hi).
  lazymatch type of HV with
  | wview ?s m ?x <> None =>
      apply W; [ rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa_unsigned by lia; lia | exact HV ]
  end.
Qed.
