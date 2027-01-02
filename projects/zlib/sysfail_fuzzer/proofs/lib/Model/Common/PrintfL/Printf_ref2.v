(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Exec ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_sn Printf_model2 Printf_sn2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

 
 
 
Inductive unr_below {R : Type} : itree node (exc R) -> itree node (exc R) -> Prop :=
| unr_below_unr : forall t, unr_below (ITree.Ret Unr) t
| unr_below_ok : forall r, unr_below (ITree.Ret (Ok r)) (ITree.Ret (Ok r))
| unr_below_vis : forall n k1 k2, (forall rsp, unr_below (k1 rsp) (k2 rsp)) -> unr_below (ITree.Vis n k1) (ITree.Vis n k2).

Lemma unr_below_refl : forall {R} (t : itree node (exc R)), unr_below t t.
Proof.
  intros R t. induction t as [[|r]|n k IH].
  - apply unr_below_unr.
  - apply unr_below_ok.
  - apply unr_below_vis. exact IH.
Qed.

Lemma unr_below_ebind : forall {A B} (t : itree node (exc A)) (f1 f2 : A -> itree node (exc B)),
  (forall a, unr_below (f1 a) (f2 a)) -> unr_below (ebind t f1) (ebind t f2).
Proof.
  intros A B t. induction t as [[|a]|n k IH]; intros f1 f2 HF; unfold ebind; cbn [ITree.bind].
  - apply unr_below_unr.
  - exact (HF a).
  - apply unr_below_vis. intros rsp. exact (IH rsp f1 f2 HF).
Qed.

Lemma unr_below_mbind : forall {St A B} (m : M St A) (f1 f2 : A -> M St B) s,
  (forall a s', unr_below (f1 a s') (f2 a s')) -> unr_below (mbind m f1 s) (mbind m f2 s).
Proof.
  intros St A B m f1 f2 s HF. unfold mbind. apply unr_below_ebind. intros [a s']. exact (HF a s').
Qed.

Lemma unr_below_impl : forall segs {R} (t1 t2 : itree node (exc R)) (Q : R -> machine_state -> Prop),
  unr_below t1 t2 -> forall ms, impl segs (at_node segs) t2 (epost Q) ms -> impl segs (at_node segs) t1 (epost Q) ms.
Proof.
  intros segs R t1 t2 Q H. induction H as [t|r|n k1 k2 HK IH]; intros ms H2.
  - apply impl_ret_unr.
  - exact H2.
  - cbn [impl] in H2 |- *. eapply evt_mono; [exact H2|]. intros ms1 [Hat Hk]. split; [exact Hat|].
    intros rsp. apply IH. apply Hk.
Qed.

Lemma unr_below_implM : forall segs {St A} (m1 m2 : M St A) s Q ms,
  unr_below (m1 s) (m2 s) -> implM segs m2 s Q ms -> implM segs m1 s Q ms.
Proof. intros segs St A m1 m2 s Q ms H H2. unfold implM in *. exact (unr_below_impl segs _ _ _ H ms H2). Qed.

 
 
 
Lemma printf_loop2_below : forall {St} (OUT : list Z -> M St unit) (OUTFP : Z -> Z -> Z -> Z -> Z -> M St Z) fuel s args cnt st,
  unr_below (printf_loop OUT OUTFP fuel s args cnt st) (printf_loop2 OUT OUTFP fuel s args cnt st).
Proof.
  intros St OUT OUTFP. induction fuel as [|fuel IH]; intros s args cnt st.
  - cbn [printf_loop printf_loop2 munr]. apply unr_below_unr.
  - cbn [printf_loop printf_loop2]. destruct s as [|c s0]; cbv beta iota; [cbn [munr]; apply unr_below_unr|].
    destruct (c =? 0); cbv beta iota; [apply unr_below_refl|]. cbv zeta.
    destruct (skipn (Datatypes.length (lit_run (c :: s0))) (c :: s0)) as [|c1 s2]; cbv beta iota;
      [cbn [munr]; apply unr_below_unr|].
    destruct ((c1 =? 37) && match s2 with [] => true | c2 :: _ => c2 =? 37 end)%bool; cbv beta iota;
      [cbn [munr]; apply unr_below_unr|].
    destruct (0 <? zlength (lit_run (c :: s0))); cbv beta iota.
    + destruct (INT_MAX - cnt <? zlength (lit_run (c :: s0))); cbv beta iota; [cbn [munr]; apply unr_below_unr|].
      apply unr_below_mbind. intros _ st1. cbv beta. apply IH.
    + destruct (parse_dir s2) as [[d s3]|]; cbv beta iota.
      * destruct args as [|a args']; cbv beta iota; [cbn [munr]; apply unr_below_unr|].
        apply unr_below_mbind. intros _ st1. cbv beta. apply unr_below_mbind. intros cnt' st2. cbv beta. apply IH.
      * cbn [munr]. apply unr_below_unr.
Qed.

 
Theorem printf_model2_agree : forall {St} (OUT : list Z -> M St unit) (OUTFP : Z -> Z -> Z -> Z -> Z -> M St Z) fmt args st,
  unr_below (printf_model OUT OUTFP fmt args st) (printf_model2 OUT OUTFP fmt args st).
Proof. intros St OUT OUTFP fmt args st. unfold printf_model, printf_model2. apply printf_loop2_below. Qed.

Lemma printf_loop2_implM : forall segs {St} (OUT : list Z -> M St unit) (OUTFP : Z -> Z -> Z -> Z -> Z -> M St Z)
    fuel s args cnt st Q ms,
  implM segs (printf_loop2 OUT OUTFP fuel s args cnt) st Q ms -> implM segs (printf_loop OUT OUTFP fuel s args cnt) st Q ms.
Proof. intros. eapply unr_below_implM; [apply printf_loop2_below | eassumption]. Qed.

Theorem printf_model2_implM : forall segs {St} (OUT : list Z -> M St unit) (OUTFP : Z -> Z -> Z -> Z -> Z -> M St Z)
    fmt args st Q ms,
  implM segs (printf_model2 OUT OUTFP fmt args) st Q ms -> implM segs (printf_model OUT OUTFP fmt args) st Q ms.
Proof. intros. eapply unr_below_implM; [apply printf_model2_agree | eassumption]. Qed.

 
Theorem printf_model2_sn_agree : forall fmt args ps r o,
  printf_pieces fmt args = Some (ps, r) ->
  printf_model2 OUT_sn OUTFP_sn fmt args o = printf_model OUT_sn OUTFP_sn fmt args o.
Proof.
  intros fmt args ps r o P. rewrite (printf_model_sn _ _ _ _ o P).
  exact (printf_model2_sn _ _ _ _ o (printf_pieces2_ext _ _ _ P)).
Qed.
