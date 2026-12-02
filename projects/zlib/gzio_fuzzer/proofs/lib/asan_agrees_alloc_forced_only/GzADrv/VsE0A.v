(* SPDX-License-Identifier: MIT *)
(** * GzADrv.VsE0A — E0's vsnprintf is GzC3A/PiecesA's

    The eq row's gz model is E0's, whose vsnprintf is the plain instance's [GzVsOf.gvs_of F_fpglue.FPP_gz] (PlainE0's
    c3 printf model).  The ASan vsnprintf interceptor's contract (GzC3A/IVsnBr's [vsn_callA_okA]) asks for a model
    whose vsnprintf is GzC3A/PiecesA's copy of it (its section hypothesis [GVS_A]).  [gvs_e0_A]: the two are the same
    function.  PiecesA is the plain Section Pieces over GzFPA's printf model, and the two models differ only in:
    - their [dir] records and [parg] inductives (GzFPA's [parg] has [PA_ll], which [gz_parg] never makes);
    - [conv_state]: GzFPA's also reads "%lld" / "%lli" (type T_LLONG), which the plain one refuses; no gz argument
      converts at T_LLONG, so both texts fail there;
    - the widening: PlainE0's Common/SoftFloat's [f128_of_d] against GzFP's, equal by GzC3/GzPf80's [f128_of_d_same].
    Both [FPP_gz] are GzFP's fmt_fp from an empty output. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import Gz.GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.Spec Require PrintfModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzC3 Require GzPrintf GzVsOf GzPf80.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.P Require F_fpglue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.Spec Require PrintfModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require GzC3A.PiecesA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Module PPM := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.Spec.PrintfModel.
Module APM := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.Spec.PrintfModel.
Module PGP := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzC3.GzPrintf.
Module PVs := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzC3.GzVsOf.
Module PPf := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzC3.GzPf80.
Module PFG := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.P.F_fpglue.
Module PA := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzC3A.PiecesA.

(** GzFPA's directive as the plain model's *)
Definition dir_P (d : APM.dir) : PPM.dir :=
  PPM.mkDir (APM.d_fl d) (APM.d_w d) (APM.d_p d) (APM.d_xp d) (APM.d_t d) (APM.d_ty d).

(** the conversion state: the same, except GzFPA's "ll" one, which the plain model refuses *)
Lemma conv_state_P : forall s,
  match APM.conv_state s with
  | Some (ty, ps, n) => if ty =? APM.T_LLONG then PPM.conv_state s = None else PPM.conv_state s = Some (ty, ps, n)
  | None => PPM.conv_state s = None
  end.
Proof.
  intros [|t s']; [reflexivity|]. unfold APM.conv_state, PPM.conv_state.
  change APM.conv_type_z with PPM.conv_type_z. change APM.conv_type with PPM.conv_type.
  change APM.ZTPRE with PPM.ZTPRE.
  destruct (t =? 122) eqn:E122.
  - destruct s' as [|t2 s'']; [reflexivity|]. unfold PPM.conv_type_z. destruct (t2 =? 117); vm_compute; reflexivity.
  - destruct (t =? 108) eqn:E108.
    + apply Z.eqb_eq in E108. subst t.
      destruct s' as [|t2 [|t3 s'']]; [vm_compute; reflexivity | vm_compute; reflexivity |].
      destruct (t2 =? 108); [| vm_compute; reflexivity].
      unfold APM.conv_type_ll. destruct ((t3 =? 100) || (t3 =? 105)); vm_compute; reflexivity.
    + unfold PPM.conv_type.
      repeat match goal with |- context [if ?b then _ else _] => lazymatch b with context [t] => destruct b end end.
      all: vm_compute; reflexivity.
Qed.

(** one shared match of the two directive parsers: a scrutinee with no match in it, other than [conv_state] *)
Local Ltac dsh :=
  match goal with
  | |- context [match ?x with _ => _ end] =>
      lazymatch x with
      | context [APM.conv_state] => fail
      | context [PPM.conv_state] => fail
      | context [match _ with _ => _ end] => fail
      | _ => destruct x
      end
  end.

(** the directive parsers: the same, except where GzFPA's reads an "ll" directive *)
Lemma parse_dir_P : forall s,
  match APM.parse_dir s with
  | Some (d, s') => if APM.d_ty d =? APM.T_LLONG then PPM.parse_dir s = None else PPM.parse_dir s = Some (dir_P d, s')
  | None => PPM.parse_dir s = None
  end.
Proof.
  intros s. unfold APM.parse_dir, PPM.parse_dir.
  change APM.is_digit with PPM.is_digit. change APM.parse_flags with PPM.parse_flags.
  change APM.getint with PPM.getint.
  repeat (cbv beta iota zeta; dsh).
  all: cbv beta iota zeta; try reflexivity.
  all: lazymatch goal with
       | |- context [APM.conv_state ?x] =>
           pose proof (conv_state_P x) as CS; revert CS;
           destruct (APM.conv_state x) as [[[ty ps] n]|]; intros CS; cbv beta iota in CS |- *
       end.
  all: first [ (rewrite CS; reflexivity)
             | (cbn [APM.d_ty]; revert CS; destruct (ty =? APM.T_LLONG); intros CS; cbv beta iota in CS |- *;
                rewrite CS; reflexivity) ].
Qed.

Section Loop.
Variable FPP : Z -> Z -> Z -> Z -> Z -> option (list Z * Z).

(** no gz argument converts at T_LLONG *)
Lemma conv_ll : forall cnt d a, APM.d_ty d = APM.T_LLONG -> PA.conv_pieces_f FPP cnt d (PA.gz_parg a) = None.
Proof. intros cnt d a H. destruct a; unfold PA.conv_pieces_f; cbn [PA.gz_parg]; rewrite H; reflexivity. Qed.

(** one conversion of a gz argument: the same text *)
Lemma conv_P : forall cnt d a,
  PPM.conv_pieces_f FPP cnt (dir_P d) (PGP.gz_parg a) = PA.conv_pieces_f FPP cnt d (PA.gz_parg a).
Proof.
  intros cnt d a. destruct a as [v|b|s]; cbn [PGP.gz_parg PA.gz_parg]; unfold PPM.conv_pieces_f, PA.conv_pieces_f;
    cbn [dir_P PPM.d_fl PPM.d_w PPM.d_p PPM.d_xp PPM.d_t PPM.d_ty].
  - reflexivity.
  - rewrite PPf.f128_of_d_same. reflexivity.
  - reflexivity.
Qed.

(** printf's pieces over the gz arguments: the same, at any fuel *)
Lemma loop_P : forall fuel s args cnt,
  PPM.printf_pieces_loop_f FPP fuel s (map PGP.gz_parg args) cnt
  = PA.printf_pieces_loop_f FPP fuel s (map PA.gz_parg args) cnt.
Proof.
  induction fuel as [|fuel IH]; intros s args cnt; [reflexivity|].
  destruct s as [|c s0]; [reflexivity|].
  cbn [PPM.printf_pieces_loop_f PA.printf_pieces_loop_f].
  change APM.lit_run with PPM.lit_run. change APM.INT_MAX with PPM.INT_MAX.
  change (@OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFP.Spec.Prelim.zlength Z)
    with (@OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Prelim.zlength Z).
  destruct (c =? 0); [reflexivity|].
  lazymatch goal with |- context [skipn ?k (c :: s0)] => destruct (skipn k (c :: s0)) as [|c1 s2] end;
    [reflexivity|].
  lazymatch goal with |- context [if (c1 =? 37) && ?b then _ else _] => destruct ((c1 =? 37) && b) end;
    [reflexivity|].
  lazymatch goal with |- context [if 0 <? ?l then _ else _] => destruct (0 <? l) end.
  - lazymatch goal with |- context [if ?a <? ?l then _ else _] => destruct (a <? l) end; [reflexivity|].
    rewrite IH. reflexivity.
  - pose proof (parse_dir_P s2) as PD. revert PD.
    destruct (APM.parse_dir s2) as [[d s3]|]; intros PD; cbv beta iota in PD.
    + destruct (APM.d_ty d =? APM.T_LLONG) eqn:EL; try rewrite EL in PD; cbv beta iota in PD; rewrite PD;
        (destruct args as [|a args']; [reflexivity|]); cbn [map].
      * rewrite conv_ll by (apply Z.eqb_eq; exact EL). reflexivity.
      * rewrite conv_P. destruct (PA.conv_pieces_f FPP cnt d (PA.gz_parg a)) as [[ps1 cnt']|]; [|reflexivity].
        rewrite IH. reflexivity.
    + rewrite PD. destruct args; reflexivity.
Qed.
End Loop.

(** E0's vsnprintf is PiecesA's (IVsnBr's GVS_A at E0's model) *)
Theorem gvs_e0_A : forall fmt args, PVs.gvs_of PFG.FPP_gz fmt args = PA.gvs_of PA.FPP_gz fmt args.
Proof.
  intros fmt args. unfold PVs.gvs_of, PA.gvs_of, PPM.printf_pieces_f, PA.printf_pieces_f.
  change PA.FPP_gz with PFG.FPP_gz. rewrite loop_P. reflexivity.
Qed.
