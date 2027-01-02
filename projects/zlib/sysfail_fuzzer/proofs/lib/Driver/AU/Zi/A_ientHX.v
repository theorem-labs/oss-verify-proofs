(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState InflateInv InflateInvW
  InflateInvC InflateInvCall InflateCarDef InflateInvApi.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateIeq.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwEntry. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwHJRe. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_ientX.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InflCtx6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflA_En5a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflA_CallH. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflA_CallB.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).   
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

 
Lemma seq_head0H : forall s1 s2, InflateIeq.SEQ s1 s2 -> InflateIeq.SEQ (iset_head s1 0) (iset_head s2 0).
Proof.
  intros s1 s2 (EC & R). split; [| exact R].
  unfold InflateIeq.icoreq in *. cbn.
  injection EC as E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 E15 E16 E17 E18 E19 E20 E21.
  congruence.
Qed.

Section ModelH.
  Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

   
  Lemma ent_modelAh : forall (v : icvA) (ist sT : inflate_state) (inb : list Z) (out_cap : Z) (z : zstrm),
    CAR ist -> InflateIeq.SEQ ist sT -> is_mode ist <> SYNC -> ZiRepA.isk_rangesA sT ->
    ca_NI v = zlength inb + 4 -> ca_WN v = arr_len (is_window sT) -> -1 <= zs_msg z <= 27 ->
    let c := InflA_CallH.cpA [0; 0; 0; 0] (mkZCall inb out_cap z) in
    LXA v (InflA_En5a.W1A (iset_head sT 0) c) /\ HEAD <= is_mode sT <= MEM /\ arr_len (is_window sT) <= 2 ^ 15
    /\ UIc (iset_head sT 0) /\ WCL (iset_head sT 0).
  Proof.
    intros v ist sT inb out_cap z CI SQ NS RG ENI EWN MSG c.
    exact (A_ientX.ent_modelA v (iset_head ist 0) (iset_head sT 0) inb out_cap z CI (seq_head0H ist sT SQ) NS RG
             eq_refl ENI EWN MSG).
  Qed.
End ModelH.

 
Section CvH.
  Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
  Variables (R0 : bvmap 5 word) (SP pv S inp outp W n ocap WN flush TOT0 F : Z) (L : ABase.alayout) (hp : Z).
  Local Notation v0 := (A_infwEntry.infw_cvA R0 SP pv S inp outp W n ocap WN flush TOT0 F L).
  Local Notation vh := (A_infwHJRe.infw_cvAh R0 SP pv S inp outp W n ocap WN flush TOT0 F L hp).

  Lemma ictxA_hdH : ictxA v0 -> ictxA vh.
  Proof. intros []. constructor; assumption. Qed.

  Lemma IAFP_hdH : forall RNG, IAFP v0 RNG -> IAFP vh RNG.
  Proof. intros RNG []. constructor; assumption. Qed.

  Lemma fkpA_hdH : forall RNG flagp, InflA_CallB.fkpA v0 RNG flagp -> InflA_CallB.fkpA vh RNG flagp.
  Proof. intros RNG flagp H. exact H. Qed.
End CvH.
