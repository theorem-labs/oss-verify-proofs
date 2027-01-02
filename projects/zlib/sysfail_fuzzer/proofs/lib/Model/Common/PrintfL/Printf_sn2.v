(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate Printf_sn2 to the zlib scripted driver library from projects/zlib/example_small_fuzzer/proofs/lib/ubsan_halts_any_exit/U/F_fprintf.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_sn Printf_model2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

 
 
 
Section PrintfModel2.
  Context {St : Type}.
  Variable OUT : list Z -> M St unit.
  Variable OUTFP : Z -> Z -> Z -> Z -> Z -> M St Z.

   
  Definition conv2 (cnt : Z) (d : dir) (a : parg) : M St Z :=
    let fl := if Z.land (d_fl d) LEFT_ADJ =? 0 then d_fl d else Z.land (d_fl d) (Z.lnot ZERO_PAD) in
    let w := d_w d in let p := d_p d in let xp := d_xp d in let t := d_t d in
    if t =? 99 then
      match a with
      | PA_i i => if negb (d_ty d =? T_INT) then munr else conv_tail OUT cnt (Z.land fl (Z.lnot ZERO_PAD)) w 1 [] [i mod 256]
      | _ => munr
      end
    else if t =? 111 then
      let oct (u : Z) :=
        let body := oct_digits u in
        let p := if negb (Z.land fl ALT_FORM =? 0) && (p <? zlength body + 1) then zlength body + 1 else p in
        conv_int OUT cnt fl w p xp u [] body in
      match a with
      | PA_u u => if negb (d_ty d =? T_UINT) then munr else oct u
      | PA_lu u => if negb ((d_ty d =? T_ULONG) || (d_ty d =? T_ULLONG)) then munr else oct u
      | _ => munr
      end
    else conv OUT OUTFP cnt d a.

  Fixpoint printf_loop2 (fuel : nat) (s : list Z) (args : list parg) (cnt : Z) {struct fuel} : M St Z :=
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
             else OUT lit ;;; printf_loop2 fuel' s1 args (cnt + l))
          else
            match parse_dir s2 with
            | Some (d, s3) =>
                match args with
                | a :: args' => OUT [] ;;; cnt' <- conv OUT OUTFP cnt d a ;; printf_loop2 fuel' s3 args' cnt'
                | [] => munr
                end
            | None =>
                match parse_dir_new s2 with
                | Some (d, false, s3) =>
                    match args with
                    | a :: args' => OUT [] ;;; cnt' <- conv2 cnt d a ;; printf_loop2 fuel' s3 args' cnt'
                    | [] => munr
                    end
                | Some (d, true, s3) =>
                    match args with
                    | PA_i pv :: a :: args' => OUT [] ;;; cnt' <- conv2 cnt (star_dir d pv) a ;; printf_loop2 fuel' s3 args' cnt'
                    | _ => munr
                    end
                | None => munr
                end
            end
        end
      end
    end.

  Definition printf_model2 (fmt : list Z) (args : list parg) : M St Z :=
    printf_loop2 (Datatypes.length fmt) fmt args 0.
End PrintfModel2.

Arguments conv2 {St} OUT OUTFP _ _ _.
Arguments printf_loop2 {St} OUT OUTFP _ _ _ _.
Arguments printf_model2 {St} OUT OUTFP _ _.

 
 
 
Lemma conv2_sn : forall cnt d a (k : Z -> M (list Z) Z) o ps r,
  conv_pieces2 cnt d a = Some (ps, r) ->
  mbind (conv2 OUT_sn OUTFP_sn cnt d a) k o = k r (o ++ concat ps).
Proof.
  intros cnt d a k o ps r T. unfold conv2, conv_pieces2 in *. cbv zeta in T. cbv zeta.
  destruct (d_t d =? 99).
  - destruct a as [s|i|u|dd|i|u]; try discriminate.
    destruct (negb (d_ty d =? T_INT)); [discriminate|].
    eapply conv_tail_sn; eassumption.
  - destruct (d_t d =? 111).
    + destruct a as [s|i|u|dd|i|u]; try discriminate.
      * destruct (negb (d_ty d =? T_UINT)); [discriminate|]. eapply conv_int_sn; eassumption.
      * destruct (negb ((d_ty d =? T_ULONG) || (d_ty d =? T_ULLONG))); [discriminate|]. eapply conv_int_sn; eassumption.
    + eapply conv_sn; eassumption.
Qed.

Lemma printf_loop2_sn : forall fuel s args cnt o ps r,
  printf_pieces_loop2 fuel s args cnt = Some (ps, r) ->
  printf_loop2 OUT_sn OUTFP_sn fuel s args cnt o = ITree.Ret (Ok (r, o ++ concat ps)).
Proof.
  induction fuel as [|fuel IH]; intros s args cnt o ps r P; [discriminate|].
  cbn [printf_pieces_loop2] in P. cbn [printf_loop2].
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
    rewrite (IH _ _ _ _ _ _ R). cbn [concat]. rewrite <- ?app_assoc. reflexivity.
  - destruct (parse_dir s2) as [[d s3]|].
    + destruct args as [|a args']; [discriminate|].
      destruct (conv_pieces cnt d a) as [[ps1 cnt']|] eqn:C; [|discriminate].
      destruct (printf_pieces_loop2 fuel s3 args' cnt') as [[ps2 r2]|] eqn:R; [|discriminate].
      inversion P; subst. clear P.
      pose proof (OUT_sn_eq [] o) as E1. msn E1. rewrite app_nil_r.
      rewrite (conv_sn _ _ _ _ _ _ _ C).
      rewrite (IH _ _ _ _ _ _ R). cbn [concat]. rewrite ?concat_app. rewrite <- ?app_assoc. reflexivity.
    + destruct (parse_dir_new s2) as [[[d [|]] s3]|]; [ | | discriminate].
      * destruct args as [|[s|pv|u|dd|i|u] args']; try discriminate.
        destruct args' as [|a args'']; [discriminate|].
        destruct (conv_pieces2 cnt (star_dir d pv) a) as [[ps1 cnt']|] eqn:C; [|discriminate].
        destruct (printf_pieces_loop2 fuel s3 args'' cnt') as [[ps2 r2]|] eqn:R; [|discriminate].
        inversion P; subst. clear P.
        pose proof (OUT_sn_eq [] o) as E1. msn E1. rewrite app_nil_r.
        rewrite (conv2_sn _ _ _ _ _ _ _ C).
        rewrite (IH _ _ _ _ _ _ R). cbn [concat]. rewrite ?concat_app. rewrite <- ?app_assoc. reflexivity.
      * destruct args as [|a args']; [discriminate|].
        destruct (conv_pieces2 cnt d a) as [[ps1 cnt']|] eqn:C; [|discriminate].
        destruct (printf_pieces_loop2 fuel s3 args' cnt') as [[ps2 r2]|] eqn:R; [|discriminate].
        inversion P; subst. clear P.
        pose proof (OUT_sn_eq [] o) as E1. msn E1. rewrite app_nil_r.
        rewrite (conv2_sn _ _ _ _ _ _ _ C).
        rewrite (IH _ _ _ _ _ _ R). cbn [concat]. rewrite ?concat_app. rewrite <- ?app_assoc. reflexivity.
Qed.

Theorem printf_model2_sn : forall fmt args ps r o,
  printf_pieces2 fmt args = Some (ps, r) ->
  printf_model2 OUT_sn OUTFP_sn fmt args o = ITree.Ret (Ok (r, o ++ concat ps)).
Proof. intros fmt args ps r o P. unfold printf_model2, printf_pieces2 in *. exact (printf_loop2_sn _ _ _ _ o _ _ P). Qed.

 
 
 
Lemma conv_pieces2_length : forall cnt d a ps r, conv_pieces2 cnt d a = Some (ps, r) -> r = cnt + zlength (concat ps).
Proof.
  intros cnt d a ps r T. unfold conv_pieces2 in T. cbv zeta in T.
  pose proof (conv_fl_excl (d_fl d)) as EX. cbv zeta in EX.
  set (fl' := if Z.land (d_fl d) LEFT_ADJ =? 0 then d_fl d else Z.land (d_fl d) (Z.lnot ZERO_PAD)) in *.
  destruct (d_t d =? 99).
  - destruct a as [s|i|u|dd|i|u]; try discriminate.
    destruct (negb (d_ty d =? T_INT)); [discriminate|].
    eapply tail_pieces_length; [|exact T]. right. rewrite <- Z.land_assoc. change (Z.land (Z.lnot ZERO_PAD) ZERO_PAD) with 0. apply Z.land_0_r.
  - destruct (d_t d =? 111).
    + destruct a as [s|i|u|dd|i|u]; try discriminate.
      * destruct (negb (d_ty d =? T_UINT)); [discriminate|]. eapply int_pieces_length; eassumption.
      * destruct (negb ((d_ty d =? T_ULONG) || (d_ty d =? T_ULLONG))); [discriminate|]. eapply int_pieces_length; eassumption.
    + eapply conv_pieces_length; exact T.
Qed.

Lemma printf_pieces_loop2_length : forall fuel s args cnt ps r,
  printf_pieces_loop2 fuel s args cnt = Some (ps, r) -> r = cnt + zlength (concat ps).
Proof.
  induction fuel as [|fuel IH]; intros s args cnt ps r P; [discriminate|].
  cbn [printf_pieces_loop2] in P.
  destruct s as [|c s1]; [discriminate|].
  destruct (c =? 0). { inversion P; subst. cbn [concat]. rewrite zlength_nil. lia. }
  cbv zeta in P. remember (lit_run (c :: s1)) as lit eqn:Hlit. clear Hlit.
  destruct (skipn (Datatypes.length lit) (c :: s1)) as [|c1 s2]; [discriminate|].
  destruct ((c1 =? 37) && match s2 with [] => true | c2 :: _ => c2 =? 37 end)%bool; [discriminate|].
  destruct (0 <? zlength lit).
  - destruct (INT_MAX - cnt <? zlength lit); [discriminate|].
    destruct (printf_pieces_loop2 fuel (c1 :: s2) args (cnt + zlength lit)) as [[ps' r']|] eqn:R; [|discriminate].
    inversion P; subst. clear P. rewrite zlength_concat_cons. pose proof (IH _ _ _ _ _ R). lia.
  - destruct (parse_dir s2) as [[d s3]|].
    + destruct args as [|a args']; [discriminate|].
      destruct (conv_pieces cnt d a) as [[ps1 cnt']|] eqn:C; [|discriminate].
      destruct (printf_pieces_loop2 fuel s3 args' cnt') as [[ps2 r2]|] eqn:R; [|discriminate].
      inversion P; subst. clear P. rewrite zlength_concat_cons, zlength_concat_app, zlength_nil.
      pose proof (conv_pieces_length _ _ _ _ _ C). pose proof (IH _ _ _ _ _ R). lia.
    + destruct (parse_dir_new s2) as [[[d [|]] s3]|]; [ | | discriminate].
      * destruct args as [|[s|pv|u|dd|i|u] args']; try discriminate.
        destruct args' as [|a args'']; [discriminate|].
        destruct (conv_pieces2 cnt (star_dir d pv) a) as [[ps1 cnt']|] eqn:C; [|discriminate].
        destruct (printf_pieces_loop2 fuel s3 args'' cnt') as [[ps2 r2]|] eqn:R; [|discriminate].
        inversion P; subst. clear P. rewrite zlength_concat_cons, zlength_concat_app, zlength_nil.
        pose proof (conv_pieces2_length _ _ _ _ _ C). pose proof (IH _ _ _ _ _ R). lia.
      * destruct args as [|a args']; [discriminate|].
        destruct (conv_pieces2 cnt d a) as [[ps1 cnt']|] eqn:C; [|discriminate].
        destruct (printf_pieces_loop2 fuel s3 args' cnt') as [[ps2 r2]|] eqn:R; [|discriminate].
        inversion P; subst. clear P. rewrite zlength_concat_cons, zlength_concat_app, zlength_nil.
        pose proof (conv_pieces2_length _ _ _ _ _ C). pose proof (IH _ _ _ _ _ R). lia.
Qed.

Theorem printf_pieces2_length : forall fmt args ps r,
  printf_pieces2 fmt args = Some (ps, r) -> r = zlength (concat ps).
Proof. intros fmt args ps r P. pose proof (printf_pieces_loop2_length _ _ _ _ _ _ P). lia. Qed.
