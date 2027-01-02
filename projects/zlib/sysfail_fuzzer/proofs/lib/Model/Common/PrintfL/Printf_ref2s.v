(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate Printf_ref2s to the zlib scripted driver library from projects/zlib/example_small_fuzzer/proofs/lib/ubsan_halts_any_exit/U/F_fprintf.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Exec ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_sn Printf_model2 Printf_sn2 Printf_ref2 Printf_ref2r.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

 
Fixpoint star_ok_loop (fuel : nat) (s : list Z) (args : list parg) {struct fuel} : Prop :=
  match fuel with
  | O => True
  | S fuel' =>
    match s with
    | [] => True
    | c :: _ =>
      if c =? 0 then True else
      let lit := lit_run s in
      let s1 := skipn (Datatypes.length lit) s in
      match s1 with
      | [] => True
      | c1 :: s2 =>
        if (c1 =? 37) && match s2 with [] => true | c2 :: _ => c2 =? 37 end then True
        else if 0 <? zlength lit then star_ok_loop fuel' s1 args
        else
          match parse_dir s2 with
          | Some (_, s3) =>
              match args with
              | _ :: args' => star_ok_loop fuel' s3 args'
              | [] => True
              end
          | None =>
              match parse_dir_new s2 with
              | Some (_, false, s3) =>
                  match args with
                  | _ :: args' => star_ok_loop fuel' s3 args'
                  | [] => True
                  end
              | Some (_, true, s3) =>
                  match args with
                  | PA_i pv :: _ :: args' => -1 <= pv /\ star_ok_loop fuel' s3 args'
                  | _ => True
                  end
              | None => True
              end
          end
      end
    end
  end.

Definition star_args_ok (fmt : list Z) (args : list parg) : Prop :=
  star_ok_loop (Datatypes.length fmt) fmt args.

Lemma printf_loop2r_sn_star : forall fuel s args cnt o ps r,
  printf_pieces_loop2 fuel s args cnt = Some (ps, r) -> star_ok_loop fuel s args ->
  printf_loop2r OUT_sn OUTFP_sn fuel s args cnt o = ITree.Ret (Ok (r, o ++ concat ps)).
Proof.
  induction fuel as [|fuel IH]; intros s args cnt o ps r P FA; [discriminate|].
  cbn [printf_pieces_loop2] in P. cbn [printf_loop2r]. cbn [star_ok_loop] in FA.
  destruct s as [|c s1]; [discriminate|].
  destruct (c =? 0). { inversion P; subst. cbn [concat]. rewrite app_nil_r. reflexivity. }
  cbv zeta in P, FA. cbv zeta. remember (lit_run (c :: s1)) as lit eqn:Hlit. clear Hlit.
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
      rewrite (IH _ _ _ _ _ _ R FA). cbn [concat]. rewrite ?concat_app. rewrite <- ?app_assoc. reflexivity.
    + destruct (parse_dir_new s2) as [[[d [|]] s3]|]; [ | | discriminate].
      * destruct args as [|[s|pv|u|dd|i|u] args']; try discriminate.
        destruct args' as [|a args'']; [discriminate|].
        destruct FA as [PV FA].
        replace (pv <? -1) with false by (symmetry; apply Z.ltb_ge; lia).
        destruct (conv_pieces2 cnt (star_dir d pv) a) as [[ps1 cnt']|] eqn:C; [|discriminate].
        destruct (printf_pieces_loop2 fuel s3 args'' cnt') as [[ps2 r2]|] eqn:R; [|discriminate].
        inversion P; subst. clear P.
        pose proof (OUT_sn_eq [] o) as E1. msn E1. rewrite app_nil_r.
        rewrite (conv2_sn _ _ _ _ _ _ _ C).
        rewrite (IH _ _ _ _ _ _ R FA). cbn [concat]. rewrite ?concat_app. rewrite <- ?app_assoc. reflexivity.
      * destruct args as [|a args']; [discriminate|].
        destruct (conv_pieces2 cnt d a) as [[ps1 cnt']|] eqn:C; [|discriminate].
        destruct (printf_pieces_loop2 fuel s3 args' cnt') as [[ps2 r2]|] eqn:R; [|discriminate].
        inversion P; subst. clear P.
        pose proof (OUT_sn_eq [] o) as E1. msn E1. rewrite app_nil_r.
        rewrite (conv2_sn _ _ _ _ _ _ _ C).
        rewrite (IH _ _ _ _ _ _ R FA). cbn [concat]. rewrite ?concat_app. rewrite <- ?app_assoc. reflexivity.
Qed.

Theorem printf_model2r_sn_star : forall fmt args ps r o,
  printf_pieces2 fmt args = Some (ps, r) -> star_args_ok fmt args ->
  printf_model2r OUT_sn OUTFP_sn fmt args o = ITree.Ret (Ok (r, o ++ concat ps)).
Proof.
  intros fmt args ps r o P FA. unfold printf_model2r, printf_pieces2, star_args_ok in *.
  exact (printf_loop2r_sn_star _ _ _ _ o _ _ P FA).
Qed.

 
Lemma star_ok_loop_of_Forall : forall fuel s args, Forall pa_star_ok args -> star_ok_loop fuel s args.
Proof.
  induction fuel as [|fuel IH]; intros s args FA; cbn [star_ok_loop]; [exact I|].
  destruct s as [|c s1]; [exact I|].
  destruct (c =? 0); [exact I|]. cbv zeta.
  destruct (skipn (Datatypes.length (lit_run (c :: s1))) (c :: s1)) as [|c1 s2]; [exact I|].
  destruct ((c1 =? 37) && match s2 with [] => true | c2 :: _ => c2 =? 37 end)%bool; [exact I|].
  destruct (0 <? zlength (lit_run (c :: s1))); [apply IH; exact FA|].
  destruct (parse_dir s2) as [[d s3]|].
  - destruct args as [|a args']; [exact I|]. apply IH. exact (Forall_inv_tail FA).
  - destruct (parse_dir_new s2) as [[[d [|]] s3]|]; [ | | exact I].
    + destruct args as [|[s|pv|u|dd|i|u] args']; try exact I.
      destruct args' as [|a args'']; [exact I|].
      split; [exact (Forall_inv FA)|]. apply IH. exact (Forall_inv_tail (Forall_inv_tail FA)).
    + destruct args as [|a args']; [exact I|]. apply IH. exact (Forall_inv_tail FA).
Qed.

Lemma star_args_ok_of_Forall : forall fmt args, Forall pa_star_ok args -> star_args_ok fmt args.
Proof. intros fmt args FA. exact (star_ok_loop_of_Forall _ _ _ FA). Qed.

 
Definition no_pa_g (args : list parg) : Prop := Forall (fun a => match a with PA_g _ => False | _ => True end) args.
