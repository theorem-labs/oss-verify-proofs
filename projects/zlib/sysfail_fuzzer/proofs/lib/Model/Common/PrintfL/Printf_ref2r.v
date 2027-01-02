(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate Printf_ref2r to the zlib scripted driver library from projects/zlib/example_small_fuzzer/proofs/lib/ubsan_halts_any_exit/U/F_fprintf.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Exec ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_sn Printf_model2 Printf_sn2 Printf_ref2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

Section PrintfModel2r.
  Context {St : Type}.
  Variable OUT : list Z -> M St unit.
  Variable OUTFP : Z -> Z -> Z -> Z -> Z -> M St Z.

  Fixpoint printf_loop2r (fuel : nat) (s : list Z) (args : list parg) (cnt : Z) {struct fuel} : M St Z :=
    match fuel with
    | O => munr
    | S fuel' =>
      match s with
      | [] => munr
      | c :: _ =>
        if c =? 0 then mret cnt else
        let lit := lit_run s in
        let l := zlength lit in
        let s1 := skipn (Datatypes.length lit) s in
        match s1 with
        | [] => munr
        | c1 :: s2 =>
          if (c1 =? 37) && match s2 with [] => true | c2 :: _ => c2 =? 37 end
          then munr
          else if 0 <? l then
            (if INT_MAX - cnt <? l then munr
             else OUT lit ;;; printf_loop2r fuel' s1 args (cnt + l))
          else
            match parse_dir s2 with
            | Some (d, s3) =>
                match args with
                | a :: args' => OUT [] ;;; cnt' <- conv OUT OUTFP cnt d a ;; printf_loop2r fuel' s3 args' cnt'
                | [] => munr
                end
            | None =>
                match parse_dir_new s2 with
                | Some (d, false, s3) =>
                    match args with
                    | a :: args' => OUT [] ;;; cnt' <- conv2 OUT OUTFP cnt d a ;; printf_loop2r fuel' s3 args' cnt'
                    | [] => munr
                    end
                | Some (d, true, s3) =>
                    match args with
                    | PA_i pv :: a :: args' =>
                        if pv <? -1 then munr
                        else OUT [] ;;; cnt' <- conv2 OUT OUTFP cnt (star_dir d pv) a ;; printf_loop2r fuel' s3 args' cnt'
                    | _ => munr
                    end
                | None => munr
                end
            end
        end
      end
    end.

  Definition printf_model2r (fmt : list Z) (args : list parg) : M St Z :=
    printf_loop2r (Datatypes.length fmt) fmt args 0.
End PrintfModel2r.

Arguments printf_loop2r {St} OUT OUTFP _ _ _ _.
Arguments printf_model2r {St} OUT OUTFP _ _.

 
 
 
Lemma unr_below_trans : forall {R} (t1 t2 t3 : itree node (exc R)), unr_below t1 t2 -> unr_below t2 t3 -> unr_below t1 t3.
Proof.
  intros R t1 t2 t3 H12. revert t3. induction H12 as [t|r|n k1 k2 HK IH]; intros t3 H23.
  - apply unr_below_unr.
  - exact H23.
  - inversion H23; subst. apply unr_below_vis. intros rsp. apply IH.
    match goal with H : forall rsp, unr_below (k2 rsp) _ |- _ => exact (H rsp) end.
Qed.

Lemma printf_loop_below_2r : forall {St} (OUT : list Z -> M St unit) (OUTFP : Z -> Z -> Z -> Z -> Z -> M St Z) fuel s args cnt st,
  unr_below (printf_loop OUT OUTFP fuel s args cnt st) (printf_loop2r OUT OUTFP fuel s args cnt st).
Proof.
  intros St OUT OUTFP. induction fuel as [|fuel IH]; intros s args cnt st.
  - cbn [printf_loop printf_loop2r munr]. apply unr_below_unr.
  - cbn [printf_loop printf_loop2r]. destruct s as [|c s0]; cbv beta iota; [cbn [munr]; apply unr_below_unr|].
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

Lemma printf_loop2r_below_2 : forall {St} (OUT : list Z -> M St unit) (OUTFP : Z -> Z -> Z -> Z -> Z -> M St Z) fuel s args cnt st,
  unr_below (printf_loop2r OUT OUTFP fuel s args cnt st) (printf_loop2 OUT OUTFP fuel s args cnt st).
Proof.
  intros St OUT OUTFP. induction fuel as [|fuel IH]; intros s args cnt st.
  - cbn [printf_loop2 printf_loop2r munr]. apply unr_below_unr.
  - cbn [printf_loop2 printf_loop2r]. destruct s as [|c s0]; cbv beta iota; [cbn [munr]; apply unr_below_unr|].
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
      * destruct (parse_dir_new s2) as [[[d [|]] s3]|]; cbv beta iota.
        -- destruct args as [|[s|pv|u|dd|i|u] args']; cbv beta iota; try (cbn [munr]; apply unr_below_unr).
           destruct args' as [|a args'']; cbv beta iota; [cbn [munr]; apply unr_below_unr|].
           destruct (pv <? -1); cbv beta iota; [cbn [munr]; apply unr_below_unr|].
           apply unr_below_mbind. intros _ st1. cbv beta. apply unr_below_mbind. intros cnt' st2. cbv beta. apply IH.
        -- destruct args as [|a args']; cbv beta iota; [cbn [munr]; apply unr_below_unr|].
           apply unr_below_mbind. intros _ st1. cbv beta. apply unr_below_mbind. intros cnt' st2. cbv beta. apply IH.
        -- cbn [munr]. apply unr_below_unr.
Qed.

 
Theorem printf_model2r_agree : forall {St} (OUT : list Z -> M St unit) (OUTFP : Z -> Z -> Z -> Z -> Z -> M St Z) fmt args st,
  unr_below (printf_model OUT OUTFP fmt args st) (printf_model2r OUT OUTFP fmt args st)
  /\ unr_below (printf_model2r OUT OUTFP fmt args st) (printf_model2 OUT OUTFP fmt args st).
Proof.
  intros St OUT OUTFP fmt args st. unfold printf_model, printf_model2r, printf_model2. split.
  - apply printf_loop_below_2r.
  - apply printf_loop2r_below_2.
Qed.

Lemma printf_loop2r_implM : forall segs {St} (OUT : list Z -> M St unit) (OUTFP : Z -> Z -> Z -> Z -> Z -> M St Z)
    fuel s args cnt st Q ms,
  implM segs (printf_loop2r OUT OUTFP fuel s args cnt) st Q ms -> implM segs (printf_loop OUT OUTFP fuel s args cnt) st Q ms.
Proof. intros. eapply unr_below_implM; [apply printf_loop_below_2r | eassumption]. Qed.

Theorem printf_model2r_implM : forall segs {St} (OUT : list Z -> M St unit) (OUTFP : Z -> Z -> Z -> Z -> Z -> M St Z)
    fmt args st Q ms,
  implM segs (printf_model2r OUT OUTFP fmt args) st Q ms -> implM segs (printf_model OUT OUTFP fmt args) st Q ms.
Proof. intros. eapply unr_below_implM; [apply (proj1 (printf_model2r_agree _ _ _ _ _)) | eassumption]. Qed.

 
 
 
Definition pa_star_ok (a : parg) : Prop := match a with PA_i i => -1 <= i | _ => True end.

Lemma printf_loop2r_sn : forall fuel s args cnt o ps r,
  printf_pieces_loop2 fuel s args cnt = Some (ps, r) -> Forall pa_star_ok args ->
  printf_loop2r OUT_sn OUTFP_sn fuel s args cnt o = ITree.Ret (Ok (r, o ++ concat ps)).
Proof.
  induction fuel as [|fuel IH]; intros s args cnt o ps r P FA; [discriminate|].
  cbn [printf_pieces_loop2] in P. cbn [printf_loop2r].
  destruct s as [|c s1]; [discriminate|].
  destruct (c =? 0). { inversion P; subst. cbn [concat]. rewrite app_nil_r. reflexivity. }
  cbv zeta in P. cbv zeta. remember (lit_run (c :: s1)) as lit eqn:Hlit. clear Hlit.
  destruct (skipn (Datatypes.length lit) (c :: s1)) as [|c1 s2]; [discriminate|].
  destruct ((c1 =? 37) && match s2 with [] => true | c2 :: _ => c2 =? 37 end)%bool; [discriminate|].
  destruct (0 <? zlength lit).
  - destruct (INT_MAX - cnt <? zlength lit); [discriminate|].
    destruct (printf_pieces_loop2 fuel (c1 :: s2) args (cnt + zlength lit)) as [[ps' r']|] eqn:R; [|discriminate].
    inversion P; subst. clear P.
    pose proof (OUT_sn_eq lit o) as E1. msn E1.
    rewrite (IH _ _ _ _ _ _ R FA). cbn [concat]. rewrite <- ?app_assoc. reflexivity.
  - destruct (parse_dir s2) as [[d s3]|].
    + destruct args as [|a args']; [discriminate|].
      destruct (conv_pieces cnt d a) as [[ps1 cnt']|] eqn:C; [|discriminate].
      destruct (printf_pieces_loop2 fuel s3 args' cnt') as [[ps2 r2]|] eqn:R; [|discriminate].
      inversion P; subst. clear P.
      pose proof (OUT_sn_eq [] o) as E1. msn E1. rewrite app_nil_r.
      rewrite (conv_sn _ _ _ _ _ _ _ C).
      rewrite (IH _ _ _ _ _ _ R (Forall_inv_tail FA)). cbn [concat]. rewrite ?concat_app. rewrite <- ?app_assoc. reflexivity.
    + destruct (parse_dir_new s2) as [[[d [|]] s3]|]; [ | | discriminate].
      * destruct args as [|[s|pv|u|dd|i|u] args']; try discriminate.
        destruct args' as [|a args'']; [discriminate|].
        assert (PV : (-1 <= pv)%Z) by exact (Forall_inv FA).
        replace (pv <? -1) with false by (symmetry; apply Z.ltb_ge; lia).
        destruct (conv_pieces2 cnt (star_dir d pv) a) as [[ps1 cnt']|] eqn:C; [|discriminate].
        destruct (printf_pieces_loop2 fuel s3 args'' cnt') as [[ps2 r2]|] eqn:R; [|discriminate].
        inversion P; subst. clear P.
        pose proof (OUT_sn_eq [] o) as E1. msn E1. rewrite app_nil_r.
        rewrite (conv2_sn _ _ _ _ _ _ _ C).
        rewrite (IH _ _ _ _ _ _ R (Forall_inv_tail (Forall_inv_tail FA))). cbn [concat]. rewrite ?concat_app. rewrite <- ?app_assoc. reflexivity.
      * destruct args as [|a args']; [discriminate|].
        destruct (conv_pieces2 cnt d a) as [[ps1 cnt']|] eqn:C; [|discriminate].
        destruct (printf_pieces_loop2 fuel s3 args' cnt') as [[ps2 r2]|] eqn:R; [|discriminate].
        inversion P; subst. clear P.
        pose proof (OUT_sn_eq [] o) as E1. msn E1. rewrite app_nil_r.
        rewrite (conv2_sn _ _ _ _ _ _ _ C).
        rewrite (IH _ _ _ _ _ _ R (Forall_inv_tail FA)). cbn [concat]. rewrite ?concat_app. rewrite <- ?app_assoc. reflexivity.
Qed.

Theorem printf_model2r_sn : forall fmt args ps r o,
  printf_pieces2 fmt args = Some (ps, r) -> Forall pa_star_ok args ->
  printf_model2r OUT_sn OUTFP_sn fmt args o = ITree.Ret (Ok (r, o ++ concat ps)).
Proof. intros fmt args ps r o P FA. unfold printf_model2r, printf_pieces2 in *. exact (printf_loop2r_sn _ _ _ _ o _ _ P FA). Qed.
