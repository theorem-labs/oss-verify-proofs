(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU.
Import ListNotations.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.

Lemma nodup_app_lLA : forall (T : Type) (l l' : list T), List.NoDup (l ++ l') -> List.NoDup l.
Proof.
  intros T l l' H. induction l as [|x l IH]; [constructor|].
  cbn in H. apply NoDup_cons_iff in H as [NI ND]. constructor.
  - intro I. apply NI. apply in_or_app. left. exact I.
  - apply IH. exact ND.
Qed.

Lemma nodup_app_rLA : forall (T : Type) (l l' : list T), List.NoDup (l ++ l') -> List.NoDup l'.
Proof.
  intros T l l' H. induction l as [|x l IH]; [exact H|].
  cbn in H. apply NoDup_cons_iff in H as [_ ND]. apply IH. exact ND.
Qed.

Lemma hb_ids_appLA : forall (LB1 LB2 : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.hb_ids (LB1 ++ LB2)
  = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.hb_ids LB1 ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.hb_ids LB2.
Proof. intros LB1 LB2. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.hb_ids. apply flat_map_app. Qed.

Lemma hb_ids_to_ablockLA : forall (Y : list ablk3),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.hb_ids (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock Y)
  = map (fun k : ablk3 => fst (fst k)) Y.
Proof.
  induction Y as [|y Y IH]; [reflexivity|].
  exact (f_equal (cons (fst (fst y))) IH).
Qed.



Lemma lbl_ptr_nodupA : forall (X LA LBL : list ablk3) (FK : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock),
  List.NoDup (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.hb_ids
                (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock (X ++ LA ++ LBL) ++ FK)) ->
  List.NoDup (map (fun k : ablk3 => fst (fst k)) LBL).
Proof.
  intros X LA LBL FK H.
  rewrite hb_ids_appLA, hb_ids_to_ablockLA, !map_app in H.
  apply nodup_app_lLA in H.
  apply nodup_app_rLA in H. apply nodup_app_rLA in H. exact H.
Qed.
