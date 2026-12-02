(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate F_printf_core_commonLM2 to the zlib scripted driver library from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Printf_zfacts.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr SysStep Image FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Bytes PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import StrFun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import F_memset F_memcpy F_memchr F_strnlen Stdio_kit F_syscalls StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_pop_arg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Printf_mlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP.Pf Require Import Printf_zfacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_printf_core_commonL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model2 Printf_sn2 Printf_ref2 Printf_ref2r.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import StoreFast.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.
Open Scope bv_scope.
Set Warnings "-notation-for-abbreviation".



Fixpoint fp_calls2 (fuel : nat) (s : list Z) (args : list parg) {struct fuel} : list (Z * Z * Z * Z * Z) :=
  match fuel with
  | O => []
  | S fuel' =>
    match s with
    | [] => []
    | c :: _ =>
      if (c =? 0)%Z then [] else
      let lit := lit_run s in
      let s1 := skipn (Datatypes.length lit) s in
      if (0 <? zlength lit)%Z then fp_calls2 fuel' s1 args
      else match s1 with
           | _ :: s2 =>
             match parse_dir s2 with
             | Some (d, s3) =>
                 match args with
                 | a :: args' =>
                     match a with
                     | PA_g dd =>
                         let fl := (if Z.land (d_fl d) LEFT_ADJ =? 0 then d_fl d else Z.land (d_fl d) (Z.lnot ZERO_PAD))%Z in
                         (f128_of_d dd, d_w d, d_p d, fl, d_t d) :: fp_calls2 fuel' s3 args'
                     | _ => fp_calls2 fuel' s3 args'
                     end
                 | [] => []
                 end
             | None =>
                 match parse_dir_new s2 with
                 | Some (d, false, s3) =>
                     match args with
                     | a :: args' =>
                         match a with
                         | PA_g dd =>
                             let fl := (if Z.land (d_fl d) LEFT_ADJ =? 0 then d_fl d else Z.land (d_fl d) (Z.lnot ZERO_PAD))%Z in
                             (f128_of_d dd, d_w d, d_p d, fl, d_t d) :: fp_calls2 fuel' s3 args'
                         | _ => fp_calls2 fuel' s3 args'
                         end
                     | [] => []
                     end
                 | Some (d, true, s3) =>
                     match args with
                     | PA_i pv :: a :: args' =>
                         match a with
                         | PA_g dd =>
                             let fl := (if Z.land (d_fl d) LEFT_ADJ =? 0 then d_fl d else Z.land (d_fl d) (Z.lnot ZERO_PAD))%Z in
                             (f128_of_d dd, d_w d, pv, fl, d_t d) :: fp_calls2 fuel' s3 args'
                         | _ => fp_calls2 fuel' s3 args'
                         end
                     | _ => []
                     end
                 | None => []
                 end
             end
           | [] => []
           end
    end
  end.

Lemma fp_calls2_S : forall fuel s args,
  fp_calls2 (S fuel) s args =
    match s with
    | [] => []
    | c :: _ =>
      if (c =? 0)%Z then [] else
      let lit := lit_run s in
      let s1 := skipn (Datatypes.length lit) s in
      if (0 <? zlength lit)%Z then fp_calls2 fuel s1 args
      else match s1 with
           | _ :: s2 =>
             match parse_dir s2 with
             | Some (d, s3) =>
                 match args with
                 | a :: args' =>
                     match a with
                     | PA_g dd =>
                         let fl := (if Z.land (d_fl d) LEFT_ADJ =? 0 then d_fl d else Z.land (d_fl d) (Z.lnot ZERO_PAD))%Z in
                         (f128_of_d dd, d_w d, d_p d, fl, d_t d) :: fp_calls2 fuel s3 args'
                     | _ => fp_calls2 fuel s3 args'
                     end
                 | [] => []
                 end
             | None =>
                 match parse_dir_new s2 with
                 | Some (d, false, s3) =>
                     match args with
                     | a :: args' =>
                         match a with
                         | PA_g dd =>
                             let fl := (if Z.land (d_fl d) LEFT_ADJ =? 0 then d_fl d else Z.land (d_fl d) (Z.lnot ZERO_PAD))%Z in
                             (f128_of_d dd, d_w d, d_p d, fl, d_t d) :: fp_calls2 fuel s3 args'
                         | _ => fp_calls2 fuel s3 args'
                         end
                     | [] => []
                     end
                 | Some (d, true, s3) =>
                     match args with
                     | PA_i pv :: a :: args' =>
                         match a with
                         | PA_g dd =>
                             let fl := (if Z.land (d_fl d) LEFT_ADJ =? 0 then d_fl d else Z.land (d_fl d) (Z.lnot ZERO_PAD))%Z in
                             (f128_of_d dd, d_w d, pv, fl, d_t d) :: fp_calls2 fuel s3 args'
                         | _ => fp_calls2 fuel s3 args'
                         end
                     | _ => []
                     end
                 | None => []
                 end
             end
           | [] => []
           end
    end.
Proof. reflexivity. Qed.

Lemma printf_loop2r_S : forall {St : Type} (OUT : list Z -> M St unit) (OUTFP : Z -> Z -> Z -> Z -> Z -> M St Z) fuel s args cnt,
  printf_loop2r OUT OUTFP (S fuel) s args cnt =
      match s with
      | [] => munr
      | c :: _ =>
        if (c =? 0)%Z then mret cnt else
        let lit := lit_run s in
        let l := zlength lit in
        let s1 := skipn (Datatypes.length lit) s in
        match s1 with
        | [] => munr
        | c1 :: s2 =>
          if ((c1 =? 37) && match s2 with [] => true | c2 :: _ => (c2 =? 37) end)%Z
          then munr
          else if (0 <? l)%Z then
            (if (INT_MAX - cnt <? l)%Z then munr
             else OUT lit ;;; printf_loop2r OUT OUTFP fuel s1 args (cnt + l))
          else
            match parse_dir s2 with
            | Some (d, s3) =>
                match args with
                | a :: args' => OUT [] ;;; cnt' <- conv OUT OUTFP cnt d a ;; printf_loop2r OUT OUTFP fuel s3 args' cnt'
                | [] => munr
                end
            | None =>
                match parse_dir_new s2 with
                | Some (d, false, s3) =>
                    match args with
                    | a :: args' => OUT [] ;;; cnt' <- conv2 OUT OUTFP cnt d a ;; printf_loop2r OUT OUTFP fuel s3 args' cnt'
                    | [] => munr
                    end
                | Some (d, true, s3) =>
                    match args with
                    | PA_i pv :: a :: args' =>
                        if (pv <? -1)%Z then munr
                        else OUT [] ;;; cnt' <- conv2 OUT OUTFP cnt (star_dir d pv) a ;; printf_loop2r OUT OUTFP fuel s3 args' cnt'
                    | _ => munr
                    end
                | None => munr
                end
            end
        end
      end.
Proof. reflexivity. Qed.

Open Scope Z_scope.


Lemma conv_type2_cases : forall t ty, conv_type2 t = Some ty ->
  (t = 99 /\ ty = T_INT) \/ (t = 111 /\ ty = T_UINT) \/ (t <> 99 /\ t <> 111 /\ conv_type t = Some ty).
Proof.
  intros t ty H. unfold conv_type2 in H.
  destruct (Z.eqb_spec t 99) as [->|N99]; [injection H as <-; left; split; reflexivity|].
  destruct (Z.eqb_spec t 111) as [->|N111]; [injection H as <-; right; left; split; reflexivity|].
  right. right. split; [exact N99|]. split; [exact N111|]. exact H.
Qed.
Lemma conv_type2_range : forall t ty, conv_type2 t = Some ty -> (65 <= t <= 122)%Z.
Proof.
  intros t ty H. destruct (conv_type2_cases t ty H) as [[-> _] | [[-> _] | (_ & _ & C)]]; [lia | lia | exact (conv_type_range t ty C)].
Qed.
Lemma conv_type2_ty : forall t ty, conv_type2 t = Some ty -> (ty = 9 \/ ty = 10 \/ ty = 11 \/ ty = 25)%Z.
Proof.
  intros t ty H. destruct (conv_type2_cases t ty H) as [[_ ->] | [[_ ->] | (_ & _ & C)]];
    [unfold T_INT; lia | unfold T_UINT; lia | exact (conv_type_ty t ty C)].
Qed.
Lemma states0_conv2 : forall t ty, conv_type2 t = Some ty -> znth STATES0 (t - 65) = ty.
Proof.
  intros t ty H. destruct (conv_type2_cases t ty H) as [[-> ->] | [[-> ->] | (_ & _ & C)]];
    [reflexivity | reflexivity | exact (states0_conv t ty C)].
Qed.
Lemma conv_type_l2_inv : forall t ty, conv_type_l2 t = Some ty ->
  (((t = 100 \/ t = 105) /\ ty = T_LONG) \/ ((t = 117 \/ t = 120 \/ t = 88 \/ t = 111) /\ ty = T_ULONG))%Z.
Proof.
  intros t ty H. unfold conv_type_l2 in H.
  destruct (Z.eqb_spec t 111) as [->|N]; [injection H as <-; right; split; [right; right; right; reflexivity | reflexivity]|].
  destruct (conv_type_l_inv t ty H) as [[A B] | [[A|[A|A]] B]]; [left; split; assumption | right; split; [left | ]; assumption
    | right; split; [right; left | ]; assumption | right; split; [right; right; left | ]; assumption].
Qed.
Lemma conv_type_ll2_inv : forall t ty, conv_type_ll2 t = Some ty ->
  (((t = 100 \/ t = 105) /\ ty = T_LLONG) \/ ((t = 117 \/ t = 120 \/ t = 88 \/ t = 111) /\ ty = T_ULLONG))%Z.
Proof.
  intros t ty H. unfold conv_type_ll2 in H.
  destruct (Z.eqb_spec t 111) as [->|N]; [injection H as <-; right; split; [right; right; right; reflexivity | reflexivity]|].
  destruct (conv_type_ll_inv t ty H) as [[A B] | [[A|[A|A]] B]]; [left; split; assumption | right; split; [left | ]; assumption
    | right; split; [right; left | ]; assumption | right; split; [right; right; left | ]; assumption].
Qed.
Lemma conv_type_l2_range : forall t ty, conv_type_l2 t = Some ty -> (65 <= t <= 122)%Z.
Proof. intros t ty H. destruct (conv_type_l2_inv t ty H) as [[[-> | ->] _] | [[-> | [-> | [-> | ->]]] _]]; lia. Qed.
Lemma conv_type_ll2_range : forall t ty, conv_type_ll2 t = Some ty -> (65 <= t <= 122)%Z.
Proof. intros t ty H. destruct (conv_type_ll2_inv t ty H) as [[[-> | ->] _] | [[-> | [-> | [-> | ->]]] _]]; lia. Qed.
Lemma states1_conv2 : forall t ty, conv_type_l2 t = Some ty -> znth STATES1 (t - 65) = ty.
Proof.
  intros t ty H. unfold conv_type_l2 in H.
  destruct (Z.eqb_spec t 111) as [->|N]; [injection H as <-; reflexivity | exact (states1_conv t ty H)].
Qed.
Lemma states2_conv2 : forall t ty, conv_type_ll2 t = Some ty -> znth STATES2 (t - 65) = ty.
Proof.
  intros t ty H. unfold conv_type_ll2 in H.
  destruct (Z.eqb_spec t 111) as [->|N]; [injection H as <-; reflexivity | exact (states2_conv t ty H)].
Qed.
Lemma conv_state2_cases : forall s ty ps n, conv_state2 s = Some (ty, ps, n) ->
  (exists t s', s = t :: s' /\ t <> 108 /\ conv_type2 t = Some ty /\ ps = BARE /\ n = 1%nat)
  \/ (exists t2 s', s = 108 :: t2 :: s' /\ t2 <> 108 /\ conv_type_l2 t2 = Some ty /\ ps = LPRE /\ n = 2%nat)
  \/ (exists t3 s', s = 108 :: 108 :: t3 :: s' /\ conv_type_ll2 t3 = Some ty /\ ps = LLPRE /\ n = 3%nat).
Proof.
  intros s ty ps n H. unfold conv_state2 in H. destruct s as [|t s1]; [discriminate|].
  destruct (Z.eqb_spec t 108) as [E|NE].
  - destruct s1 as [|t2 s2]; [discriminate|]. destruct (Z.eqb_spec t2 108) as [E2|NE2].
    + destruct s2 as [|t3 s3]; [discriminate|]. destruct (conv_type_ll2 t3) as [ty'|] eqn:CZ; [|discriminate].
      injection H as <- <- <-. right. right. exists t3, s3. subst t t2. repeat split; first [reflexivity | exact CZ].
    + destruct (conv_type_l2 t2) as [ty'|] eqn:CZ; [|discriminate].
      injection H as <- <- <-. right. left. exists t2, s2. subst t. repeat split; first [reflexivity | exact NE2 | exact CZ].
  - destruct (conv_type2 t) as [ty'|] eqn:CT; [|discriminate]. injection H as <- <- <-.
    left. exists t, s1. repeat split; first [reflexivity | exact NE | exact CT].
Qed.
Lemma states0_read2 : forall m t ty, mem_inv psegsUS m -> conv_type2 t = Some ty ->
  ov_read_bytes psegsUS m (wa (t + AddrUS.d_states + -65)) 1 = Some [Z_to_bv 8 ty].
Proof.
  intros m t ty MI CT. pose proof (conv_type2_range t ty CT) as R.
  rewrite <- (states0_conv2 t ty CT).
  eapply (zbytes_read m AddrUS.d_states STATES0 (t - 65)); [apply states0_bytes; exact MI | change (zlength STATES0) with 58%Z; lia | f_equal; lia].
Qed.
Lemma states1_read2 : forall m t ty a, mem_inv psegsUS m -> conv_type_l2 t = Some ty ->
  a = wa (t + (addr! (AddrUS.d_states + 0x3a)) + -65) ->
  ov_read_bytes psegsUS m a 1 = Some [Z_to_bv 8 ty].
Proof.
  intros m t ty a MI CT ->. pose proof (conv_type_l2_range t ty CT) as R.
  rewrite <- (states1_conv2 t ty CT).
  eapply (zbytes_read m (addr! (AddrUS.d_states + 0x3a)) STATES1 (t - 65)); [apply states1_bytes; exact MI | change (zlength STATES1) with 58%Z; lia | f_equal; lia].
Qed.
Lemma states2_read2 : forall m t ty a, mem_inv psegsUS m -> conv_type_ll2 t = Some ty ->
  a = wa (t + (addr! (AddrUS.d_states + 0x74)) + -65) ->
  ov_read_bytes psegsUS m a 1 = Some [Z_to_bv 8 ty].
Proof.
  intros m t ty a MI CT ->. pose proof (conv_type_ll2_range t ty CT) as R.
  rewrite <- (states2_conv2 t ty CT).
  eapply (zbytes_read m (addr! (AddrUS.d_states + 0x74)) STATES2 (t - 65)); [apply states2_bytes; exact MI | change (zlength STATES2) with 58%Z; lia | f_equal; lia].
Qed.

 
Lemma conv_state2_at : forall fmt k d ps n, (0 <= k)%Z -> conv_state2 (sfx fmt k) = Some (d_ty d, ps, n) ->
  (k + Z.of_nat n <= zlength fmt)%Z /\ (1 <= n)%nat
  /\ nth (n - 1)%nat (sfx fmt k) 0%Z = znth fmt (k + Z.of_nat n - 1)
  /\ skipn n (sfx fmt k) = sfx fmt (k + Z.of_nat n)
  /\ dir_ps d = ps.
Proof.
  intros fmt k d ps n Hk CS. unfold dir_ps, Printf_model.T_LONG, Printf_model.T_ULONG, Printf_model.T_LLONG, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.T_ULLONG. rewrite sfx_skipn by exact Hk.
  destruct (conv_state2_cases _ _ _ _ CS) as [(t & s' & Es & NE & CT & -> & ->) | [(t2 & s' & Es & NE2 & CL & -> & ->) | (t3 & s' & Es & CLL & -> & ->)]].
  - destruct (sfx_cons_inv fmt k t s' Hk Es) as (Hk1 & Et & Es'). rewrite Es. cbn [nth Nat.sub].
    split; [lia|]. split; [lia|]. split; [rewrite Et; f_equal; lia|]. split; [reflexivity|].
    pose proof (conv_type2_ty _ _ CT) as TY. do 4 (rewrite (proj2 (Z.eqb_neq (d_ty d) _)) by lia). reflexivity.
  - destruct (sfx_cons_inv fmt k 108%Z (t2 :: s') Hk Es) as (Hk1 & El & Es'). symmetry in Es'.
    destruct (sfx_cons_inv fmt (k + 1) t2 s' ltac:(lia) Es') as (Hk2 & Et2 & Es''). rewrite Es. cbn [nth Nat.sub].
    split; [lia|]. split; [lia|]. split; [rewrite Et2; f_equal; lia|]. split; [reflexivity|].
    destruct (conv_type_l2_inv _ _ CL) as [[_ E] | [_ E]]; rewrite E; reflexivity.
  - destruct (sfx_cons_inv fmt k 108%Z (108%Z :: t3 :: s') Hk Es) as (Hk1 & El & Es'). symmetry in Es'.
    destruct (sfx_cons_inv fmt (k + 1) 108%Z (t3 :: s') ltac:(lia) Es') as (Hk2 & El2 & Es''). symmetry in Es''.
    destruct (sfx_cons_inv fmt (k + 1 + 1) t3 s' ltac:(lia) Es'') as (Hk3 & Et3 & Es3). rewrite Es. cbn [nth Nat.sub].
    split; [lia|]. split; [lia|]. split; [rewrite Et3; f_equal; lia|]. split; [reflexivity|].
    destruct (conv_type_ll2_inv _ _ CLL) as [[_ E] | [_ E]]; rewrite E; reflexivity.
Qed.

 
Lemma parse_dir_new_shape_f : forall s d rest, parse_dir_new s = Some (d, false, rest) ->
  match s with c0 :: c0b :: _ => is_digit c0 && (c0b =? 36) = false | [c0] => is_digit c0 = false | [] => True end /\
  let (fl, s1) := parse_flags s 0 in
  d_fl d = fl /\
  exists c1 s1b, s1 = c1 :: s1b /\ c1 <> 42 /\
  exists s2, getint s1 0 = Some (d_w d, s2) /\
  exists c2 s2b, s2 = c2 :: s2b /\
  exists ps n,
  ( (c2 <> 46 /\ d_p d = -1 /\ d_xp d = false /\ conv_state2 s2 = Some (d_ty d, ps, n) /\ d_t d = nth (n - 1)%nat s2 0 /\ rest = skipn n s2)
  \/ (c2 = 46 /\ d_xp d = true /\ exists c3 s3b, s2b = c3 :: s3b /\ c3 <> 42 /\
      exists s3, getint s2b 0 = Some (d_p d, s3) /\ conv_state2 s3 = Some (d_ty d, ps, n) /\ d_t d = nth (n - 1)%nat s3 0 /\ rest = skipn n s3) ).
Proof.
  intros s d rest H. unfold parse_dir_new in H.
  split. { destruct s as [|c0 [|c0b s0]]; try exact I. { destruct (is_digit c0); [discriminate|reflexivity]. } destruct (is_digit c0 && (c0b =? 36)); [discriminate|reflexivity]. }
  match type of H with (if ?pp then None else _) = _ => destruct pp; [discriminate|] end.
  destruct (parse_flags s 0) as [fl s1].
  destruct s1 as [|c1 s1b]; [discriminate|].
  destruct (Z.eqb_spec c1 42) as [E42|N42]; [discriminate|].
  destruct (getint (c1 :: s1b) 0) as [[w s2]|] eqn:G; [|discriminate].
  destruct s2 as [|c2 s2b]; [discriminate|].
  destruct (Z.eqb_spec c2 46) as [E46|N46].
  - destruct s2b as [|c3 s3b]; [discriminate|]. destruct (Z.eqb_spec c3 42) as [E42'|N42'].
    + exfalso. destruct s3b as [|c4 [|c5 s5]]; cbv beta iota zeta in H;
        [ | | destruct (is_digit c4 && (c5 =? 36)); cbv beta iota zeta in H; [discriminate H|] ];
        (match type of H with context [conv_state2 ?x] => destruct (conv_state2 x) as [[[ty ps] n]|] end;
         cbv beta iota zeta in H; congruence).
    + destruct (getint (c3 :: s3b) 0) as [[p s3]|] eqn:G2; [|discriminate].
      destruct (conv_state2 s3) as [[[ty ps] n]|] eqn:CS; [|discriminate].
      cbv beta iota zeta in H. inversion H; clear H; try subst d; try subst rest. cbn. split; [reflexivity|]. exists c1, s1b. split; [reflexivity|]. split; [exact N42|].
      exists (c2 :: c3 :: s3b). split; [first [reflexivity | exact G]|]. exists c2, (c3 :: s3b). split; [reflexivity|].
      exists ps, n.
      right. split; [exact E46|]. split; [reflexivity|]. exists c3, s3b. split; [reflexivity|]. split; [exact N42'|].
      exists s3. split; [first [reflexivity | exact G2]|]. split; [exact CS|]. split; reflexivity.
  - destruct (conv_state2 (c2 :: s2b)) as [[[ty ps] n]|] eqn:CS; [|discriminate].
    cbv beta iota zeta in H. inversion H; clear H; try subst d; try subst rest. cbn - [conv_state2].
    split; [reflexivity|]. exists c1, s1b. split; [reflexivity|]. split; [exact N42|].
    exists (c2 :: s2b). split; [first [reflexivity | exact G]|]. exists c2, s2b. split; [reflexivity|].
    exists ps, n.
    left. split; [exact N46|]. repeat split; first [reflexivity | exact CS].
Qed.



Lemma parse_dir_new_shape_t : forall s d rest, parse_dir_new s = Some (d, true, rest) ->
  match s with c0 :: c0b :: _ => is_digit c0 && (c0b =? 36) = false | [c0] => is_digit c0 = false | [] => True end /\
  let (fl, s1) := parse_flags s 0 in
  d_fl d = fl /\
  exists c1 s1b, s1 = c1 :: s1b /\ c1 <> 42 /\
  exists s2, getint s1 0 = Some (d_w d, s2) /\
  exists s3, s2 = 46 :: 42 :: s3 /\
  match s3 with c4 :: c5 :: _ => is_digit c4 && (c5 =? 36) = false | _ => True end /\
  d_p d = 0 /\ d_xp d = true /\
  exists ps n, conv_state2 s3 = Some (d_ty d, ps, n) /\ d_t d = nth (n - 1)%nat s3 0 /\ rest = skipn n s3.
Proof.
  intros s d rest H. unfold parse_dir_new in H.
  split. { destruct s as [|c0 [|c0b s0]]; try exact I. { destruct (is_digit c0); [discriminate|reflexivity]. } destruct (is_digit c0 && (c0b =? 36)); [discriminate|reflexivity]. }
  match type of H with (if ?pp then None else _) = _ => destruct pp; [discriminate|] end.
  destruct (parse_flags s 0) as [fl s1].
  destruct s1 as [|c1 s1b]; [discriminate|].
  destruct (Z.eqb_spec c1 42) as [E42|N42]; [discriminate|].
  destruct (getint (c1 :: s1b) 0) as [[w s2]|] eqn:G; [|discriminate].
  destruct s2 as [|c2 s2b]; [discriminate|].
  destruct (Z.eqb_spec c2 46) as [E46|N46].
  - destruct s2b as [|c3 s3b]; [discriminate|]. destruct (Z.eqb_spec c3 42) as [E42'|N42'].
    + assert (POS : match s3b with c4 :: c5 :: _ => is_digit c4 && (c5 =? 36) = false | _ => True end).
      { destruct s3b as [|c4 [|c5 s5]]; try exact I. destruct (is_digit c4 && (c5 =? 36)); [|reflexivity].
        cbv beta iota zeta in H. discriminate H. }
      assert (H' : (let? (ty, ps, n) := conv_state2 s3b in
                    Some (mkDir fl w 0 true (nth (n - 1) s3b 0) ty, true, skipn n s3b)) = Some (d, true, rest)).
      { rewrite <- H. destruct s3b as [|c4 [|c5 s5]]; try reflexivity. cbv beta iota zeta in POS |- *. rewrite POS. reflexivity. }
      clear H. destruct (conv_state2 s3b) as [[[ty ps] n]|] eqn:CS; [|discriminate].
      cbv beta iota zeta in H'. inversion H'; clear H'; try subst d; try subst rest. cbn. split; [reflexivity|]. exists c1, s1b. split; [reflexivity|]. split; [exact N42|].
      exists (c2 :: c3 :: s3b). split; [first [reflexivity | exact G]|]. exists s3b. split; [subst c2 c3; reflexivity|].
      split; [exact POS|]. split; [reflexivity|]. split; [reflexivity|].
      exists ps, n. split; [exact CS|]. split; reflexivity.
    + exfalso. destruct (getint (c3 :: s3b) 0) as [[p s3]|]; cbv beta iota zeta in H; [|discriminate H].
      destruct (conv_state2 s3) as [[[ty ps] n]|]; cbv beta iota zeta in H; congruence.
  - exfalso. destruct (conv_state2 (c2 :: s2b)) as [[[ty ps] n]|]; cbv beta iota zeta in H; congruence.
Qed.

 
Definition oct_p (fl p u : Z) : Z :=
  if negb (Z.land fl ALT_FORM =? 0) && (p <? zlength (oct_digits u) + 1) then zlength (oct_digits u) + 1 else p.

 
Definition dir_tyok2 (d : dir) : Prop :=
  conv_type2 (d_t d) = Some (d_ty d) \/ conv_type_l2 (d_t d) = Some (d_ty d) \/ conv_type_ll2 (d_t d) = Some (d_ty d).

 
Lemma oct_digits_0 : oct_digits 0 = [].
Proof. reflexivity. Qed.
Lemma oct_digits_step : forall x, 0 < x < 2^64 -> oct_digits x = oct_digits (x / 8) ++ [48 + x mod 8].
Proof.
  intros x Hx. unfold oct_digits at 1. change 22%nat with (S 21). rewrite digits_aux_S.
  destruct (Z.eqb_spec x 0); [lia|]. rewrite digits_aux_acc. apply (f_equal2 (@app Z)); [|reflexivity]. unfold oct_digits. apply digits_aux_fuel; [lia|].
  split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; [lia|].
  apply Z.lt_trans with (2^64); [lia|]. vm_compute. reflexivity.
Qed.
Lemma oct_digits_length : forall x, (length (oct_digits x) <= 22)%nat.
Proof. intros x. unfold oct_digits. pose proof (digits_aux_length 22 8 (fun v => 48 + v) x []) as L. cbn [length Nat.add] in L. exact L. Qed.
Lemma oct_digits_range : forall x, Forall (fun c => 48 <= c < 56) (oct_digits x).
Proof.
  intros x. unfold oct_digits.
  assert (G : forall f y acc, Forall (fun c => 48 <= c < 56) acc ->
              Forall (fun c => 48 <= c < 56) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.digits_aux f 8 (fun v => 48 + v) y acc)).
  { induction f as [|f IH]; intros y acc Ha; [exact Ha|]. rewrite digits_aux_S.
    destruct (Z.eqb_spec y 0); [exact Ha|]. apply IH. constructor; [|exact Ha]. pose proof (Z.mod_pos_bound y 8 ltac:(lia)). lia. }
  apply G. constructor.
Qed.
Open Scope bv_scope.

Section PrintfCore.
  Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
  Context {St : Type}.
  Variables (Fp B BS D DS : Z) (SINK : (word -> option byte) -> St -> Prop) (TOPOK : Z -> Prop)
            (OUT : list Z -> M St unit) (OUTFP : Z -> Z -> Z -> Z -> Z -> M St Z).
  Hypothesis SFR : sink_frame_stmt3 Fp B BS D DS SINK.
  Hypothesis SFL : sink_flags_stmt Fp SINK.
  Hypothesis TOK : topok_stmt TOPOK.
  Hypothesis HOUT : out_stmt3 Fp B BS D DS SINK TOPOK OUT.
  Variables (ra : word) (q : Z) (gp tp : word) (s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e : word)
            (F : bvmap 5 word) (fc0 : bv 32) (m0 : word -> option byte)
            (lo : Z) (canary : word) (A : Z) (fmt : list Z) (AP VA : Z) (slots : list word) (nla nlt : word).
  Hypothesis HF : Forall (fun c => 0 <= c < 256)%Z fmt.
  Hypothesis LO : (lo <= q - PC_DEPTH)%Z.
  Hypothesis GLO : (GLOBALS_TOP <= lo)%Z.
  Hypothesis QHI : (q < 2^47)%Z.
  Hypothesis TQ : TOPOK q.
  Hypothesis FRM0 : frm0 fc0.
  Hypothesis HA : (A + zlength fmt <= AddrUS.seg1_lo)%Z.
  Hypothesis SEP_F : ((AddrUS.a___libc_exit_fini_1 <= Fp /\ Fp + 232 <= AddrUS.d___stack_chk_guard) \/ (AP + 8 <= Fp /\ Fp + 232 <= VA))%Z.
  Hypothesis SEP_B : ((AddrUS.d___sysinfo <= B /\ B + BS <= lo) \/ (AP + 8 <= B /\ B + BS <= VA))%Z.
  Hypothesis HAP : (q <= AP)%Z.
  Hypothesis HVA : (AP + 8 <= VA)%Z.
  Hypothesis A0 : (AddrUS.img_lo <= A)%Z.
  Hypothesis VAHI : (VA + 8 * zlength slots <= 2^64)%Z.
  Hypothesis BS0 : (0 <= BS)%Z.
  Hypothesis SEP_D : (0 <= D /\ D + DS <= AddrUS.img_lo)%Z.
  Hypothesis DS0 : (0 <= DS)%Z.

  Local Notation ctx_all := (F_printf_core_commonL.ctx_all ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation W := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_printf_core_commonL.W Fp B BS D DS q lo AP).
  Local Notation Fok := (F_printf_core_commonL.Fok F).
  Local Notation Fok_refl := (F_printf_core_commonL.Fok_refl F).
  Local Notation Fok_trans := (F_printf_core_commonL.Fok_trans F).
  Local Notation POST := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_printf_core_commonL.POST (St:=St) Fp B BS D DS SINK ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary AP).
  Local Notation hi_cells := (F_printf_core_commonL.hi_cells ra s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e canary).
  Local Notation lo_cells := (F_printf_core_commonL.lo_cells AP nla nlt).
  Local Notation finv := (F_printf_core_commonL.finv Fp B BS D DS ra q s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A fmt AP VA slots).
  Local Notation fmt_rng := (F_printf_core_commonL.fmt_rng fmt HF).
  Local Notation implM_eq_ms := (F_printf_core_commonL.implM_eq_ms (St:=St)).
  Local Notation sink_store := (F_printf_core_commonL.sink_store (St:=St) Fp B BS D DS SINK SFR).
  Local Notation sink_call := (F_printf_core_commonL.sink_call (St:=St) Fp B BS D DS SINK SFR).
  Local Notation arg_ok_W := (F_printf_core_commonL.arg_ok_W Fp B BS D DS q lo fmt AP slots).
  Local Notation args_ok_W := (F_printf_core_commonL.args_ok_W Fp B BS D DS q lo fmt AP slots).
  Local Notation lo_cells14 := (F_printf_core_commonL.lo_cells14 AP nla nlt).
  Local Notation lo_split := (F_printf_core_commonL.lo_split q AP nla nlt).
  Local Notation lo_join := (F_printf_core_commonL.lo_join q AP nla nlt).
  Local Notation pop_arg_callq := (F_printf_core_commonL.pop_arg_callq q gp tp lo fmt AP VA slots LO GLO QHI HAP HVA).
  Local Notation strnlen_callq := (F_printf_core_commonL.strnlen_callq q gp tp lo LO GLO QHI).
  Local Notation out_postq := (F_printf_core_commonL.out_postq (St:=St) Fp B BS D DS SINK q gp tp lo canary).
  Local Notation out_callq := (F_printf_core_commonL.out_callq (St:=St) Fp B BS D DS SINK TOPOK OUT TOK HOUT q gp tp lo canary fmt AP VA slots LO GLO QHI TQ SEP_F SEP_B HAP VAHI BS0 SEP_D DS0).
  Local Notation fp_postq := (F_printf_core_commonL.fp_postq (St:=St) Fp B BS D DS SINK q gp tp lo canary).
  Local Notation fp_callq := (F_printf_core_commonL.fp_callq (St:=St) Fp B BS D DS SINK TOPOK OUTFP TOK q gp tp lo canary AP VA LO GLO QHI TQ SEP_F SEP_B HAP SEP_D).
  Local Notation S_EXIT := (F_printf_core_commonL.S_EXIT (St:=St) Fp B BS D DS SINK ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_SCAN := (F_printf_core_commonL.S_SCAN Fp B BS D DS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_FLAGS := (F_printf_core_commonL.S_FLAGS Fp B BS D DS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_WLOOP := (F_printf_core_commonL.S_WLOOP Fp B BS D DS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_WIDTH := (F_printf_core_commonL.S_WIDTH Fp B BS D DS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_PLOOP := (F_printf_core_commonL.S_PLOOP Fp B BS D DS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_PREC := (F_printf_core_commonL.S_PREC Fp B BS D DS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_STATE := (F_printf_core_commonL.S_STATE Fp B BS D DS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_DIR := (F_printf_core_commonL.S_DIR Fp B BS D DS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_END := (F_printf_core_commonL.S_END (St:=St) Fp B BS D DS SINK ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_HEAD := (F_printf_core_commonL.S_HEAD (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CONV := (F_printf_core_commonL.S_CONV (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation body_loc := (F_printf_core_commonL.body_loc Fp B BS D DS q lo).
  Local Notation S_TAIL := (F_printf_core_commonL.S_TAIL (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation tregs := (F_printf_core_commonL.tregs Fp q gp tp A).
  Local Notation tinv := (F_printf_core_commonL.tinv (St:=St) Fp B BS D DS SINK TOPOK OUTFP ra q s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T6 := (F_printf_core_commonL.S_T6 (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T5 := (F_printf_core_commonL.S_T5 (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T4 := (F_printf_core_commonL.S_T4 (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T3 := (F_printf_core_commonL.S_T3 (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T2 := (F_printf_core_commonL.S_T2 (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T1 := (F_printf_core_commonL.S_T1 (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_INTC2 := (F_printf_core_commonL.S_INTC2 (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_INTC := (F_printf_core_commonL.S_INTC (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation dloop_post := (F_printf_core_commonL.dloop_post q gp tp).
  Local Notation S_DLOOP := (F_printf_core_commonL.S_DLOOP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_FMTU2 := (F_printf_core_commonL.S_FMTU2 (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_FMTU := (F_printf_core_commonL.S_FMTU (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_D := (F_printf_core_commonL.S_CV_D (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_U := (F_printf_core_commonL.S_CV_U (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation xloop_post := (F_printf_core_commonL.xloop_post q gp tp).
  Local Notation S_XLOOP := (F_printf_core_commonL.S_XLOOP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_X := (F_printf_core_commonL.S_CV_X (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_S := (F_printf_core_commonL.S_CV_S (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_FP := (F_printf_core_commonL.S_CV_FP (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation POST1 := (F_printf_core_commonL.POST1 ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary).
  Local Notation S_EXIT1 := (F_printf_core_commonL.S_EXIT1 Fp B BS D DS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_P1 := (F_printf_core_commonL.S_P1 Fp B BS D DS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_PRO := (F_printf_core_commonL.S_PRO Fp B BS D DS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).

  Notation sfx := (sfx fmt).
  Notation qq := (q + -544)%Z.
  Notation SPv := (Z_to_bv 64 (q + -544)).
  Notation FPv := (Z_to_bv 64 Fp).

  Definition tinvM (m : word -> option byte) (st : St) (k i4 : Z) (args : list parg) (fuel : nat)
      (PFXA fl n pl pq BA : Z) (prefix body : list Z) (alo ahi : word) (j128 digs pad : list byte) : Prop :=
    finv m
    /\ rw_cells psegsUS m (q + -544) (lo_cells (Z_to_bv 64 PFXA) (Z_to_bv 64 (Z.land fl 73728)) (Z_to_bv 64 n) (Z_to_bv 64 pl) (Z_to_bv 64 (pl + pq)) (Z_to_bv 64 0) alo ahi j128)
    /\ rw_cells psegsUS m (q + -392) [CB 24 digs]
    /\ rw_cells psegsUS m (q + -368) [CB 256 pad]
    /\ SINK m st /\ rw_cells psegsUS m AP [C8 (Z_to_bv 64 (VA + 8 * k))] /\ (0 <= k)%Z
    /\ args_ok3 Fp B BS D DS m0 lo q AP (skipn (Z.to_nat k) slots) args
    /\ Forall (fpcall_stmt3 Fp B BS D DS SINK TOPOK OUTFP) (fp_calls2 fuel (sfx i4) args)
    /\ bytes_at psegsUS m BA (zb body) /\ Forall (fun c => 0 <= c < 256)%Z body /\ body_loc BA n /\ (BA + n < 2^64)%Z /\ n = zlength body
    /\ (forall m', mem_inv psegsUS m' -> bytes_at psegsUS m' PFXA (zb prefix)) /\ Forall (fun c => 0 <= c < 256)%Z prefix
    /\ (AddrUS.img_lo <= PFXA)%Z /\ (PFXA + pl <= AddrUS.seg1_lo)%Z /\ pl = zlength prefix /\ (pl <= 2)%Z
    /\ (0 <= i4 <= zlength fmt)%Z /\ (0 <= fl < 131072)%Z /\ (0 <= n <= INT_MAX)%Z /\ (n <= pq)%Z /\ (pl + pq <= INT_MAX)%Z.

  Definition S_HEADM (fuel : nat) : Prop :=
    forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (i cnt l k : Z) (args : list parg)
           (pfx s2s za pl plp alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells psegsUS m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) alo ahi j128) ->
      rw_cells psegsUS m (q + -392) [CB 24 digs] ->
      rw_cells psegsUS m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells psegsUS m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok3 Fp B BS D DS m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt3 Fp B BS D DS SINK TOPOK OUTFP) (fp_calls2 fuel (sfx i) args) ->
      frm0 fc -> Fok Ft ->
      (0 <= i)%Z -> (0 <= cnt)%Z -> (0 <= l)%Z -> (cnt + l <= INT_MAX)%Z ->
      implM psegsUS (printf_loop2r OUT OUTFP fuel (sfx i) args (cnt + l)) st POST
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 x11 x12 x13 x14 x15 x16 x17
                 x18 (Z_to_bv 64 cnt) FPv (Z_to_bv 64 (A + i)) x22 x23 x24 x25 (Z_to_bv 64 l) x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 (addr! (AddrUS.f_printf_core + 0xb0))) fc None m (seg_rom psegsUS)).

  Definition S_CONVM : Prop :=
    forall fuel, S_HEADM fuel ->
    forall (x1 x6 x7 x12 x13 x14 x23 x26 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (i4 k c : Z) (d : dir) (a : parg) (args : list parg)
           (pfx s2s za pl plp alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells psegsUS m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) alo ahi j128) ->
      rw_cells psegsUS m (q + -392) [CB 24 digs] ->
      rw_cells psegsUS m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells psegsUS m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok3 Fp B BS D DS m0 lo q AP (skipn (Z.to_nat k) slots) (a :: args) ->
      match a with PA_g dd =>
        fpcall_stmt3 Fp B BS D DS SINK TOPOK OUTFP
          (f128_of_d dd, d_w d, d_p d, (if Z.land (d_fl d) LEFT_ADJ =? 0 then d_fl d else Z.land (d_fl d) (Z.lnot ZERO_PAD))%Z, d_t d)
      | _ => True end ->
      Forall (fpcall_stmt3 Fp B BS D DS SINK TOPOK OUTFP) (fp_calls2 fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      (1 <= i4 <= zlength fmt)%Z -> znth fmt (i4 - 1) = d_t d -> dir_tyok d ->
      (0 <= d_fl d < 131072)%Z -> (0 <= d_w d <= INT_MAX)%Z -> (-1 <= d_p d <= INT_MAX)%Z ->
      ((d_xp d = false /\ d_p d = -1) \/ (d_xp d = true /\ 0 <= d_p d <= INT_MAX))%Z ->
      (0 <= c <= INT_MAX)%Z ->
      implM psegsUS (cnt' <- conv OUT OUTFP c d a ;; printf_loop2r OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z (d_xp d))) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 (Z_to_bv 64 (-1)) (Z_to_bv 64 (d_ty d)) x12 x13 x14 (Z_to_bv 64 (-58)) (Z_to_bv 64 58) (Z_to_bv 64 8)
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 (d_w d)) x23 (Z_to_bv 64 (d_fl d)) (Z_to_bv 64 (d_p d)) x26 (Z_to_bv 64 (dir_ps d)) x28 x29 x30 x31)
            Ft (Z_to_bv 64 (addr! (AddrUS.f_printf_core + 0x4c8))) fc None m (seg_rom psegsUS)).

  Definition S_TAILM : Prop :=
    forall fuel, S_HEADM fuel ->
    forall (x1 x5 x6 x7 x10 x12 x13 x14 x15 x16 x17 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p : Z) (prefix body : list Z) (BA PFXA : Z)
           (s2s za plp alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells psegsUS m (q + -544) (lo_cells (Z_to_bv 64 PFXA) s2s za (Z_to_bv 64 (zlength prefix)) plp (Z_to_bv 64 0) alo ahi j128) ->
      rw_cells psegsUS m (q + -392) [CB 24 digs] ->
      rw_cells psegsUS m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells psegsUS m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok3 Fp B BS D DS m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt3 Fp B BS D DS SINK TOPOK OUTFP) (fp_calls2 fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      bytes_at psegsUS m BA (zb body) -> Forall (fun c => 0 <= c < 256)%Z body -> body_loc BA (zlength body) -> (BA + zlength body < 2^64)%Z -> (zlength body <= INT_MAX)%Z ->
      (forall m', mem_inv psegsUS m' -> bytes_at psegsUS m' PFXA (zb prefix)) -> Forall (fun c => 0 <= c < 256)%Z prefix ->
      (AddrUS.img_lo <= PFXA)%Z -> (PFXA + zlength prefix <= AddrUS.seg1_lo)%Z -> (zlength prefix <= 2)%Z ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (-1 <= p <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      implM psegsUS (cnt' <- conv_tail OUT c fl w p prefix body ;; printf_loop2r OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 x10 (Z_to_bv 64 (BA + zlength body)) x12 x13 x14 x15 x16 x17
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) (Z_to_bv 64 BA) (Z_to_bv 64 fl) (Z_to_bv 64 p) x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 (addr! (AddrUS.f_printf_core + 0x94c))) fc None m (seg_rom psegsUS)).

  Definition S_T6M : Prop :=
    forall fuel, S_HEADM fuel ->
    forall (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 s9 t3 t4 t5 t6 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (k i4 c w wq pq : Z) (args : list parg)
           (PFXA fl n pl BA : Z) (prefix body : list Z) (alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      tinvM m st k i4 args fuel PFXA fl n pl pq BA prefix body alo ahi j128 digs pad ->
      frm0 fc -> Fok Ft -> (0 <= c)%Z -> (0 <= w <= wq)%Z -> wq = Z.max w (pl + pq) -> (c + wq <= INT_MAX)%Z ->
      implM psegsUS (mpad OUT 32 wq (pl + pq) (Z.lxor fl LEFT_ADJ) ;;; printf_loop2r OUT OUTFP fuel (sfx i4) args (c + wq)) st POST
        (MS (tregs xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (Z.land fl 73728)) s8 s9 t3 t4 t5 t6 i4 c w BA wq pq)
            Ft (Z_to_bv 64 (addr! (AddrUS.f_printf_core + 0xb68))) fc None m (seg_rom psegsUS)).

  Definition S_T5M : Prop :=
    forall fuel, S_HEADM fuel ->
    forall (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 s9 t3 t4 t5 t6 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (k i4 c w wq pq : Z) (args : list parg)
           (PFXA fl n pl BA : Z) (prefix body : list Z) (alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      tinvM m st k i4 args fuel PFXA fl n pl pq BA prefix body alo ahi j128 digs pad ->
      frm0 fc -> Fok Ft -> (0 <= c)%Z -> (0 <= w <= wq)%Z -> wq = Z.max w (pl + pq) -> (c + wq <= INT_MAX)%Z ->
      implM psegsUS (OUT body ;;; mpad OUT 32 wq (pl + pq) (Z.lxor fl LEFT_ADJ) ;;; printf_loop2r OUT OUTFP fuel (sfx i4) args (c + wq)) st POST
        (MS (tregs xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (Z.land fl 73728)) s8 s9 t3 t4 t5 t6 i4 c w BA wq pq)
            Ft (Z_to_bv 64 (addr! (AddrUS.f_printf_core + 0xb4c))) fc None m (seg_rom psegsUS)).

  Definition S_T4M : Prop :=
    forall fuel, S_HEADM fuel ->
    forall (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 t3 t4 t5 t6 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (k i4 c w wq pq : Z) (args : list parg)
           (PFXA fl n pl BA : Z) (prefix body : list Z) (alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      tinvM m st k i4 args fuel PFXA fl n pl pq BA prefix body alo ahi j128 digs pad ->
      frm0 fc -> Fok Ft -> (0 <= c)%Z -> (0 <= w <= wq)%Z -> wq = Z.max w (pl + pq) -> (c + wq <= INT_MAX)%Z ->
      implM psegsUS (mpad OUT 48 pq n 0 ;;; OUT body ;;; mpad OUT 32 wq (pl + pq) (Z.lxor fl LEFT_ADJ) ;;; printf_loop2r OUT OUTFP fuel (sfx i4) args (c + wq)) st POST
        (MS (tregs xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (Z.land fl 73728)) s8 (Z_to_bv 64 pq) t3 t4 t5 t6 i4 c w BA wq pq)
            Ft (Z_to_bv 64 (addr! (AddrUS.f_printf_core + 0xac8))) fc None m (seg_rom psegsUS)).

  Definition S_T3M : Prop :=
    forall fuel, S_HEADM fuel ->
    forall (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 t3 t4 t5 t6 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (k i4 c w wq pq : Z) (args : list parg)
           (PFXA fl n pl BA : Z) (prefix body : list Z) (alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      tinvM m st k i4 args fuel PFXA fl n pl pq BA prefix body alo ahi j128 digs pad ->
      frm0 fc -> Fok Ft -> (0 <= c)%Z -> (0 <= w <= wq)%Z -> wq = Z.max w (pl + pq) -> (c + wq <= INT_MAX)%Z ->
      implM psegsUS (mpad OUT 48 wq (pl + pq) (Z.lxor fl ZERO_PAD) ;;; mpad OUT 48 pq n 0 ;;; OUT body ;;; mpad OUT 32 wq (pl + pq) (Z.lxor fl LEFT_ADJ) ;;; printf_loop2r OUT OUTFP fuel (sfx i4) args (c + wq)) st POST
        (MS (tregs xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (Z.land fl 73728)) s8 (Z_to_bv 64 pq) t3 t4 t5 t6 i4 c w BA wq pq)
            Ft (Z_to_bv 64 (addr! (AddrUS.f_printf_core + 0xa40))) fc None m (seg_rom psegsUS)).

  Definition S_T2M : Prop :=
    forall fuel, S_HEADM fuel ->
    forall (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 t3 t4 t5 t6 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (k i4 c w wq pq : Z) (args : list parg)
           (PFXA fl n pl BA : Z) (prefix body : list Z) (alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      tinvM m st k i4 args fuel PFXA fl n pl pq BA prefix body alo ahi j128 digs pad ->
      frm0 fc -> Fok Ft -> (0 <= c)%Z -> (0 <= w <= wq)%Z -> wq = Z.max w (pl + pq) -> (c + wq <= INT_MAX)%Z ->
      implM psegsUS (OUT prefix ;;; mpad OUT 48 wq (pl + pq) (Z.lxor fl ZERO_PAD) ;;; mpad OUT 48 pq n 0 ;;; OUT body ;;; mpad OUT 32 wq (pl + pq) (Z.lxor fl LEFT_ADJ) ;;; printf_loop2r OUT OUTFP fuel (sfx i4) args (c + wq)) st POST
        (MS (tregs xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (Z.land fl 73728)) s8 (Z_to_bv 64 pq) t3 t4 t5 t6 i4 c w BA wq pq)
            Ft (Z_to_bv 64 (addr! (AddrUS.f_printf_core + 0xa24))) fc None m (seg_rom psegsUS)).

  Definition S_T1M : Prop :=
    forall fuel, S_HEADM fuel ->
    forall (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 t3 t4 t5 t6 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (k i4 c w wq pq : Z) (args : list parg)
           (PFXA fl n pl BA : Z) (prefix body : list Z) (alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      tinvM m st k i4 args fuel PFXA fl n pl pq BA prefix body alo ahi j128 digs pad ->
      frm0 fc -> Fok Ft -> (0 <= c)%Z -> (0 <= w <= wq)%Z -> wq = Z.max w (pl + pq) -> (c + wq <= INT_MAX)%Z ->
      Z.land fl 73728 = 0%Z ->
      implM psegsUS (mpad OUT 32 wq (pl + pq) fl ;;; OUT prefix ;;; mpad OUT 48 wq (pl + pq) (Z.lxor fl ZERO_PAD) ;;; mpad OUT 48 pq n 0 ;;; OUT body ;;; mpad OUT 32 wq (pl + pq) (Z.lxor fl LEFT_ADJ) ;;; printf_loop2r OUT OUTFP fuel (sfx i4) args (c + wq)) st POST
        (MS (tregs xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 0) s8 (Z_to_bv 64 pq) t3 t4 t5 t6 i4 c w BA wq pq)
            Ft (Z_to_bv 64 (addr! (AddrUS.f_printf_core + 0x9a4))) fc None m (seg_rom psegsUS)).

  Definition S_INTC2M : Prop :=
    forall fuel, S_HEADM fuel ->
    forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p argi : Z) (prefix body : list Z) (BA PFXA : Z)
           (s2s za plp ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells psegsUS m (q + -544) (lo_cells (Z_to_bv 64 PFXA) s2s za (Z_to_bv 64 (zlength prefix)) plp (Z_to_bv 64 0) (Z_to_bv 64 argi) ahi j128) ->
      rw_cells psegsUS m (q + -392) [CB 24 digs] ->
      rw_cells psegsUS m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells psegsUS m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok3 Fp B BS D DS m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt3 Fp B BS D DS SINK TOPOK OUTFP) (fp_calls2 fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      bytes_at psegsUS m BA (zb body) -> Forall (fun c => 0 <= c < 256)%Z body -> (BA + zlength body = q + -368)%Z -> (zlength body <= 24)%Z ->
      (forall m', mem_inv psegsUS m' -> bytes_at psegsUS m' PFXA (zb prefix)) -> Forall (fun c => 0 <= c < 256)%Z prefix ->
      (AddrUS.img_lo <= PFXA)%Z -> (PFXA + zlength prefix <= AddrUS.seg1_lo)%Z -> (zlength prefix <= 2)%Z ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (-1 <= p <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      (0 <= argi < 2^64)%Z ->
      implM psegsUS (cnt' <- (if ((argi =? 0) && (p =? 0))%Z then conv_tail OUT c fl w p prefix []
                            else conv_tail OUT c fl w (Z.max p (zlength body + (if (argi =? 0)%Z then 1 else 0))) prefix body) ;;
                   printf_loop2r OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 x10 x11 x12 x13 x14 x15 x16 x17
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) (Z_to_bv 64 BA) (Z_to_bv 64 fl) (Z_to_bv 64 p) x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 (addr! (AddrUS.f_printf_core + 0x914))) fc None m (seg_rom psegsUS)).

  Definition S_INTCM : Prop :=
    forall fuel, S_HEADM fuel ->
    forall (x1 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p : Z) (xp : bool) (argi : Z) (prefix body : list Z) (BA PFXA : Z)
           (s2s za plp ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells psegsUS m (q + -544) (lo_cells (Z_to_bv 64 PFXA) s2s za (Z_to_bv 64 (zlength prefix)) plp (Z_to_bv 64 0) (Z_to_bv 64 argi) ahi j128) ->
      rw_cells psegsUS m (q + -392) [CB 24 digs] ->
      rw_cells psegsUS m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells psegsUS m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok3 Fp B BS D DS m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt3 Fp B BS D DS SINK TOPOK OUTFP) (fp_calls2 fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      bytes_at psegsUS m BA (zb body) -> Forall (fun c => 0 <= c < 256)%Z body -> (BA + zlength body = q + -368)%Z -> (zlength body <= 24)%Z ->
      (forall m', mem_inv psegsUS m' -> bytes_at psegsUS m' PFXA (zb prefix)) -> Forall (fun c => 0 <= c < 256)%Z prefix ->
      (AddrUS.img_lo <= PFXA)%Z -> (PFXA + zlength prefix <= AddrUS.seg1_lo)%Z -> (zlength prefix <= 2)%Z ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      ((xp = false /\ p = -1) \/ (xp = true /\ 0 <= p <= INT_MAX))%Z ->
      (0 <= argi < 2^64)%Z ->
      implM psegsUS (cnt' <- conv_int OUT c fl w p xp argi prefix body ;; printf_loop2r OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z xp)) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 x10 x11 x12 x13 x14 x15 x16 x17
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) (Z_to_bv 64 BA) (Z_to_bv 64 fl) (Z_to_bv 64 p) x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 (addr! (AddrUS.f_printf_core + 0x8fc))) fc None m (seg_rom psegsUS)).

  Definition S_FMTU2M : Prop :=
    forall fuel, S_HEADM fuel ->
    forall (x1 x6 x7 x11 x12 x13 x14 x15 x16 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p : Z) (xp : bool) (x d jj : Z) (W prefix : list Z) (PFXA : Z)
           (pfx s2s za plp ahi : word) (j128 pre pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells psegsUS m (q + -544) (lo_cells pfx s2s za (Z_to_bv 64 (zlength prefix)) plp (Z_to_bv 64 0) (Z_to_bv 64 x) ahi j128) ->
      rw_cells psegsUS m (q + -392) [CB 24 (pre ++ zb W)] -> zlength pre = jj -> (1 <= jj)%Z ->
      ((d = 0 /\ W = [] /\ dec_digits x = []) \/ (1 <= d <= 9 /\ dec_digits x = (48 + d) :: W))%Z ->
      rw_cells psegsUS m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells psegsUS m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok3 Fp B BS D DS m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt3 Fp B BS D DS SINK TOPOK OUTFP) (fp_calls2 fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      (forall m', mem_inv psegsUS m' -> bytes_at psegsUS m' PFXA (zb prefix)) -> Forall (fun c => 0 <= c < 256)%Z prefix ->
      (AddrUS.img_lo <= PFXA)%Z -> (PFXA + zlength prefix <= AddrUS.seg1_lo)%Z -> (zlength prefix <= 2)%Z ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      ((xp = false /\ p = -1) \/ (xp = true /\ 0 <= p <= INT_MAX))%Z ->
      (0 <= x < 2^64)%Z ->
      implM psegsUS (cnt' <- conv_int OUT c fl w p xp x prefix (dec_digits x) ;; printf_loop2r OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z xp)) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 (Z_to_bv 64 d) x11 x12 x13 x14 x15 x16 (Z_to_bv 64 PFXA)
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) (Z_to_bv 64 (q + -392 + jj)) (Z_to_bv 64 fl) (Z_to_bv 64 p) x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 (addr! (AddrUS.f_printf_core + 0x8e4))) fc None m (seg_rom psegsUS)).

  Definition S_FMTUM : Prop :=
    forall fuel, S_HEADM fuel ->
    forall (x1 x6 x7 x11 x12 x13 x15 x16 x23 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p : Z) (xp : bool) (x : Z) (prefix : list Z) (PFXA : Z)
           (pfx s2s za plp ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells psegsUS m (q + -544) (lo_cells pfx s2s za (Z_to_bv 64 (zlength prefix)) plp (Z_to_bv 64 0) (Z_to_bv 64 x) ahi j128) ->
      rw_cells psegsUS m (q + -392) [CB 24 digs] ->
      rw_cells psegsUS m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells psegsUS m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok3 Fp B BS D DS m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt3 Fp B BS D DS SINK TOPOK OUTFP) (fp_calls2 fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      (forall m', mem_inv psegsUS m' -> bytes_at psegsUS m' PFXA (zb prefix)) -> Forall (fun c => 0 <= c < 256)%Z prefix ->
      (AddrUS.img_lo <= PFXA)%Z -> (PFXA + zlength prefix <= AddrUS.seg1_lo)%Z -> (zlength prefix <= 2)%Z ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      ((xp = false /\ p = -1) \/ (xp = true /\ 0 <= p <= INT_MAX))%Z ->
      (0 <= x < 2^64)%Z ->
      implM psegsUS (cnt' <- conv_int OUT c fl w p xp x prefix (dec_digits x) ;; printf_loop2r OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z xp)) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 (Z_to_bv 64 x) x11 x12 x13 (Z_to_bv 64 10) x15 x16 (Z_to_bv 64 PFXA)
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) x23 (Z_to_bv 64 fl) (Z_to_bv 64 p) x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 (addr! (AddrUS.f_printf_core + 0x89c))) fc None m (seg_rom psegsUS)).

  Definition S_CV_DM : Prop :=
    forall fuel, S_HEADM fuel ->
    forall (x1 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x23 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p : Z) (xp : bool) (i : Z)
           (pfx s2s za pl plp ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells psegsUS m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) (Z_to_bv 64 (i mod 2^64)) ahi j128) ->
      rw_cells psegsUS m (q + -392) [CB 24 digs] ->
      rw_cells psegsUS m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells psegsUS m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok3 Fp B BS D DS m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt3 Fp B BS D DS SINK TOPOK OUTFP) (fp_calls2 fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      ((xp = false /\ p = -1) \/ (xp = true /\ 0 <= p <= INT_MAX))%Z ->
      (-2^63 <= i < 2^63)%Z ->
      implM psegsUS (cnt' <- (let '(argi, prefix) :=
                               (if INTMAX_MAX <? i mod 2^64 then ((- (i mod 2^64)) mod 2^64, [45])
                                else if negb (Z.land fl MARK_POS =? 0) then (i mod 2^64, [43])
                                else if negb (Z.land fl PAD_POS =? 0) then (i mod 2^64, [32])
                                else (i mod 2^64, []))%Z in
                            conv_int OUT c fl w p xp argi prefix (dec_digits argi)) ;;
                   printf_loop2r OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z xp)) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 x10 x11 x12 x13 x14 x15 x16 x17
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) x23 (Z_to_bv 64 fl) (Z_to_bv 64 p) x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 (addr! (AddrUS.f_printf_core + 0x598))) fc None m (seg_rom psegsUS)).

  Definition S_CV_UM : Prop :=
    forall fuel, S_HEADM fuel ->
    forall (x1 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x23 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p : Z) (xp : bool) (u : Z)
           (pfx s2s za pl plp ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells psegsUS m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) (Z_to_bv 64 u) ahi j128) ->
      rw_cells psegsUS m (q + -392) [CB 24 digs] ->
      rw_cells psegsUS m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells psegsUS m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok3 Fp B BS D DS m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt3 Fp B BS D DS SINK TOPOK OUTFP) (fp_calls2 fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      ((xp = false /\ p = -1) \/ (xp = true /\ 0 <= p <= INT_MAX))%Z ->
      (0 <= u < 2^64)%Z ->
      implM psegsUS (cnt' <- conv_int OUT c fl w p xp u [] (dec_digits u) ;; printf_loop2r OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z xp)) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 x10 x11 x12 x13 x14 x15 x16 x17
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) x23 (Z_to_bv 64 fl) (Z_to_bv 64 p) x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 (addr! (AddrUS.f_printf_core + 0x6d0))) fc None m (seg_rom psegsUS)).

  Definition S_CV_XM : Prop :=
    forall fuel, S_HEADM fuel ->
    forall (x1 x6 x7 x10 x11 x12 x13 x14 x15 x17 x23 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p : Z) (xp : bool) (u t : Z)
           (pfx s2s za pl plp ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells psegsUS m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) (Z_to_bv 64 u) ahi j128) ->
      rw_cells psegsUS m (q + -392) [CB 24 digs] ->
      rw_cells psegsUS m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells psegsUS m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok3 Fp B BS D DS m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt3 Fp B BS D DS SINK TOPOK OUTFP) (fp_calls2 fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      ((xp = false /\ p = -1) \/ (xp = true /\ 0 <= p <= INT_MAX))%Z ->
      (0 <= u < 2^64)%Z -> (t = 120 \/ t = 88)%Z ->
      implM psegsUS (cnt' <- conv_int OUT c fl w p xp u
                              (if negb (u =? 0) && negb (Z.land fl ALT_FORM =? 0) then (if t =? 120 then [48; 120] else [48; 88]) else [])%Z
                              (hex_digits (Z.land t 32) u) ;;
                   printf_loop2r OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z xp)) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 x10 x11 x12 x13 x14 x15 (Z_to_bv 64 t) x17
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) x23 (Z_to_bv 64 fl) (Z_to_bv 64 p) x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 (addr! (AddrUS.f_printf_core + 0x748))) fc None m (seg_rom psegsUS)).

  Definition S_CV_SM : Prop :=
    forall fuel, S_HEADM fuel ->
    forall (x1 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x23 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p fl10 : Z) (xp : bool) (P : Z) (s : list Z) (slack : list byte)
           (pfx s2s za pl plp ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells psegsUS m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) (Z_to_bv 64 P) ahi j128) ->
      rw_cells psegsUS m (q + -392) [CB 24 digs] ->
      rw_cells psegsUS m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells psegsUS m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok3 Fp B BS D DS m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt3 Fp B BS D DS SINK TOPOK OUTFP) (fp_calls2 fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      ((xp = false /\ p = -1) \/ (xp = true /\ 0 <= p <= INT_MAX))%Z ->
      bytes_at psegsUS m P (zb s ++ Z_to_bv 8 0 :: slack) -> Forall (fun c => 0 < c < 256)%Z s ->
      ((- (P + zlength s + 1)) mod 8 <= zlength slack)%Z -> (0 < P)%Z ->
      (P + zlength s + 1 + zlength slack <= lo \/ q <= P)%Z ->
      (P + zlength s + 1 + zlength slack <= Fp \/ Fp + 232 <= P)%Z ->
      (P + zlength s + 1 + zlength slack <= B \/ B + BS <= P)%Z ->
      (P + zlength s + 1 <= 2^47)%Z ->
      (P + zlength s + 1 + zlength slack <= D \/ D + DS <= P)%Z ->
      (fl10 = Z.land fl (Z.lnot 65536))%Z ->
      implM psegsUS (cnt' <- (if (p <? 0) && (INT_MAX <=? zlength s) then munr
                            else conv_tail OUT c (Z.land fl (Z.lnot ZERO_PAD)) w (if p <? 0 then zlength s else Z.min (zlength s) p) []
                                           (firstn (Z.to_nat (if p <? 0 then zlength s else Z.min (zlength s) p)) s))%Z ;;
                   printf_loop2r OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z xp)) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 x10 x11 x12 x13 x14 x15 x16 x17
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) x23 (Z_to_bv 64 fl) (Z_to_bv 64 p) (Z_to_bv 64 fl10) x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 (addr! (AddrUS.f_printf_core + 0x5e0))) fc None m (seg_rom psegsUS)).

  Definition S_CV_FPM : Prop :=
    forall fuel, S_HEADM fuel ->
    forall (x1 x6 x7 x10 x11 x12 x13 x14 x15 x17 x23 x26 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p : Z) (xp : bool) (y t : Z)
           (pfx s2s za pl plp : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells psegsUS m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) (Z_to_bv 64 (lo64 y)) (Z_to_bv 64 (hi64 y)) j128) ->
      rw_cells psegsUS m (q + -392) [CB 24 digs] ->
      rw_cells psegsUS m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells psegsUS m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok3 Fp B BS D DS m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      fpcall_stmt3 Fp B BS D DS SINK TOPOK OUTFP (y, w, p, fl, t) ->
      Forall (fpcall_stmt3 Fp B BS D DS SINK TOPOK OUTFP) (fp_calls2 fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      ((xp = false /\ p = -1) \/ (xp = true /\ 0 <= p <= INT_MAX))%Z ->
      (0 <= y < 2^128)%Z -> conv_type t = Some T_DBL ->
      implM psegsUS (cnt' <- (if xp && (p <? 0) then munr
                            else if (1 <? w) || (2^20 <=? p) then munr
                            else r <- OUTFP y w p fl t ;; if (r <? 0) || (INT_MAX - c <? r) then munr else mret (c + r))%Z ;;
                   printf_loop2r OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z xp)) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 x10 x11 x12 x13 x14 x15 (Z_to_bv 64 t) x17
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) x23 (Z_to_bv 64 fl) (Z_to_bv 64 p) x26 (Z_to_bv 64 0) x28 x29 x30 x31)
            Ft (Z_to_bv 64 (addr! (AddrUS.f_printf_core + 0x548))) fc None m (seg_rom psegsUS)).

  Definition S_INTCW : Prop :=
    forall fuel, S_HEADM fuel ->
    forall (x1 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p : Z) (xp : bool) (argi : Z) (prefix body : list Z) (BA PFXA : Z)
           (s2s za plp ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells psegsUS m (q + -544) (lo_cells (Z_to_bv 64 PFXA) s2s za (Z_to_bv 64 (zlength prefix)) plp (Z_to_bv 64 0) (Z_to_bv 64 argi) ahi j128) ->
      rw_cells psegsUS m (q + -392) [CB 24 digs] ->
      rw_cells psegsUS m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells psegsUS m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok3 Fp B BS D DS m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt3 Fp B BS D DS SINK TOPOK OUTFP) (fp_calls2 fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      bytes_at psegsUS m BA (zb body) -> Forall (fun c => 0 <= c < 256)%Z body -> (BA + zlength body = q + -368)%Z -> (zlength body <= 24)%Z ->
      (forall m', mem_inv psegsUS m' -> bytes_at psegsUS m' PFXA (zb prefix)) -> Forall (fun c => 0 <= c < 256)%Z prefix ->
      (AddrUS.img_lo <= PFXA)%Z -> (PFXA + zlength prefix <= AddrUS.seg1_lo)%Z -> (zlength prefix <= 2)%Z ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      ((xp = false /\ -1 <= p <= INT_MAX) \/ (xp = true /\ 0 <= p <= INT_MAX))%Z ->
      (0 <= argi < 2^64)%Z ->
      implM psegsUS (cnt' <- conv_int OUT c fl w p xp argi prefix body ;; printf_loop2r OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z xp)) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 x10 x11 x12 x13 x14 x15 x16 x17
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) (Z_to_bv 64 BA) (Z_to_bv 64 fl) (Z_to_bv 64 p) x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 (addr! (AddrUS.f_printf_core + 0x8fc))) fc None m (seg_rom psegsUS)).

  Definition S_STATEM : Prop :=
    forall (x1 x5 x6 x7 x11 x13 x14 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (Q : machine_state -> Prop)
           (k3 ty ps : Z) (n : nat),
      let _ := ctx_all in
      finv m -> (0 <= k3 < zlength fmt)%Z -> conv_state2 (sfx k3) = Some (ty, ps, n) ->
      (forall (a2 a3 : word),
         evt psegsUS Q
           (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) (Z_to_bv 64 (-1)) (Z_to_bv 64 ty) a2 a3 x14 (Z_to_bv 64 (-58)) (Z_to_bv 64 58) (Z_to_bv 64 8)
                    x18 x19 x20 (Z_to_bv 64 (A + k3 + Z.of_nat n)) x22 x23 x24 x25 x26 (Z_to_bv 64 ps) x28 x29 x30 x31)
               Ft (Z_to_bv 64 (addr! (AddrUS.f_printf_core + 0x4c8))) fc None m (seg_rom psegsUS))) ->
      evt psegsUS Q
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) (Z_to_bv 64 (-1)) x11 (Z_to_bv 64 (A + k3)) x13 x14 (Z_to_bv 64 (-58)) (Z_to_bv 64 58) (Z_to_bv 64 8)
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 (addr! (AddrUS.f_printf_core + 0x448))) fc None m (seg_rom psegsUS)).

  Definition S_DIRM : Prop :=
    forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (Q : machine_state -> Prop)
           (i : Z) (d : dir) (rest : list Z) (pfx s2s za pl plp alo ahi : word) (j128 : list byte),
      let _ := ctx_all in
      finv m -> rw_cells psegsUS m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) alo ahi j128) ->
      (0 <= i)%Z -> (i + 1 <= zlength fmt)%Z ->
      parse_dir_new (sfx (i + 1)) = Some (d, false, rest) ->
      (forall (k4 : Z) (a2 a3 a4 t1 : word),
         (i + 1 < k4 <= zlength fmt)%Z -> rest = sfx k4 -> znth fmt (k4 - 1) = d_t d ->
         (0 <= d_fl d < 131072)%Z -> (0 <= d_w d <= INT_MAX)%Z -> (-1 <= d_p d <= INT_MAX)%Z ->
         evt psegsUS Q
           (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z (d_xp d))) t1 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                    (Z_to_bv 64 (-1)) (Z_to_bv 64 (d_ty d)) a2 a3 a4 (Z_to_bv 64 (-58)) (Z_to_bv 64 58) (Z_to_bv 64 8)
                    x18 x19 x20 (Z_to_bv 64 (A + k4)) (Z_to_bv 64 (d_w d)) x23 (Z_to_bv 64 (d_fl d)) (Z_to_bv 64 (d_p d)) x26 (Z_to_bv 64 (dir_ps d)) x28 x29 x30 x31)
               Ft (Z_to_bv 64 (addr! (AddrUS.f_printf_core + 0x4c8))) fc None m (seg_rom psegsUS))) ->
      evt psegsUS Q
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 x11 x12 x13 x14 x15 x16 x17
                 x18 x19 x20 (Z_to_bv 64 (A + i)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 (addr! (AddrUS.f_printf_core + 0x14c))) fc None m (seg_rom psegsUS)).

  Definition S_P1M : Prop :=
    forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word)
           (m : word -> option byte) (pfx s2s za pl plp alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m -> munch [(lo, q)] m0 m ->
      rw_cells psegsUS m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) alo ahi j128) ->
      rw_cells psegsUS m (q + -392) [CB 24 digs] ->
      rw_cells psegsUS m (q + -368) [CB 256 pad] ->
      pass1_ok2 fmt = true ->
      evt psegsUS (POST1 0)
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 x11 x12 x13 x14 x15 x16 x17
                 x18 (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 A) x22 x23 x24 x25 (Z_to_bv 64 0) x27 x28 x29 x30 x31)
            F (Z_to_bv 64 (addr! (AddrUS.f_printf_core + 0xb0))) fc0 None m (seg_rom psegsUS)).

  Definition S_CONVNM : Prop :=
    forall fuel, S_HEADM fuel ->
    forall (x1 x6 x7 x12 x13 x14 x23 x26 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (i4 k c : Z) (d : dir) (a : parg) (args : list parg)
           (pfx s2s za pl plp alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells psegsUS m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) alo ahi j128) ->
      rw_cells psegsUS m (q + -392) [CB 24 digs] ->
      rw_cells psegsUS m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells psegsUS m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok3 Fp B BS D DS m0 lo q AP (skipn (Z.to_nat k) slots) (a :: args) ->
      match a with PA_g dd =>
        fpcall_stmt3 Fp B BS D DS SINK TOPOK OUTFP
          (f128_of_d dd, d_w d, d_p d, (if Z.land (d_fl d) LEFT_ADJ =? 0 then d_fl d else Z.land (d_fl d) (Z.lnot ZERO_PAD))%Z, d_t d)
      | _ => True end ->
      Forall (fpcall_stmt3 Fp B BS D DS SINK TOPOK OUTFP) (fp_calls2 fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      (1 <= i4 <= zlength fmt)%Z -> znth fmt (i4 - 1) = d_t d -> dir_tyok2 d ->
      (0 <= d_fl d < 131072)%Z -> (0 <= d_w d <= INT_MAX)%Z -> (-1 <= d_p d <= INT_MAX)%Z ->
      ((d_xp d = false /\ d_p d = -1) \/ (d_xp d = true /\ 0 <= d_p d <= INT_MAX))%Z ->
      (0 <= c <= INT_MAX)%Z ->
      implM psegsUS (cnt' <- conv2 OUT OUTFP c d a ;; printf_loop2r OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z (d_xp d))) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 (Z_to_bv 64 (-1)) (Z_to_bv 64 (d_ty d)) x12 x13 x14 (Z_to_bv 64 (-58)) (Z_to_bv 64 58) (Z_to_bv 64 8)
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 (d_w d)) x23 (Z_to_bv 64 (d_fl d)) (Z_to_bv 64 (d_p d)) x26 (Z_to_bv 64 (dir_ps d)) x28 x29 x30 x31)
            Ft (Z_to_bv 64 (addr! (AddrUS.f_printf_core + 0x4c8))) fc None m (seg_rom psegsUS)).

  

  Definition S_CV_C : Prop :=
    forall fuel, S_HEADM fuel ->
    forall (x1 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x23 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p fl10 : Z) (xp : bool) (i : Z)
           (pfx s2s za pl plp ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells psegsUS m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) (Z_to_bv 64 (i mod 2^64)) ahi j128) ->
      rw_cells psegsUS m (q + -392) [CB 24 digs] ->
      rw_cells psegsUS m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells psegsUS m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok3 Fp B BS D DS m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt3 Fp B BS D DS SINK TOPOK OUTFP) (fp_calls2 fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      ((xp = false /\ p = -1) \/ (xp = true /\ 0 <= p <= INT_MAX))%Z ->
      (-2^31 <= i < 2^31)%Z -> (fl10 = Z.land fl (Z.lnot 65536))%Z ->
      implM psegsUS (cnt' <- conv_tail OUT c fl10 w 1 [] [i mod 256] ;; printf_loop2r OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z xp)) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 x10 x11 x12 x13 x14 x15 x16 x17
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) x23 (Z_to_bv 64 fl) (Z_to_bv 64 p) (Z_to_bv 64 fl10) x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 (addr! (AddrUS.f_printf_core + 0x708))) fc None m (seg_rom psegsUS)).

   
  Definition oloop_post (x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (Ft : bvmap 5 word) (fc : bv 32) (x j : Z) (ds : list byte) (m : word -> option byte) : machine_state -> Prop :=
    fun ms' => exists (a2 : word) (m' : word -> option byte),
      let O := oct_digits x in
      ms' = MS (mkR x1 SPv gp tp x5 x6 x7 x8 x9 (Z_to_bv 64 0) (Z_to_bv 64 (q + -392 + (j - zlength O))) a2 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 (Z_to_bv 64 (q + -392 + (j - zlength O))) x24 x25 x26 x27 x28 x29 x30 x31)
               Ft (Z_to_bv 64 (addr! (AddrUS.f_printf_core + 0x66c))) fc None m' (seg_rom psegsUS)
      /\ munch [(q + -392, q + -368)]%Z m m' /\ wmono psegsUS m m' /\ mem_inv psegsUS m'
      /\ rw_cells psegsUS m' (q + -392) [CB 24 (firstn (Z.to_nat (j - zlength O)) ds ++ zb O ++ skipn (Z.to_nat j) ds)]
      /\ (zlength O <= j)%Z.
  Definition S_OLOOP : Prop :=
    forall (x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (x j : Z) (ds : list byte),
      let _ := ctx_all in
      mem_inv psegsUS m -> rw_cells psegsUS m (q + -392) [CB 24 ds] ->
      (0 < x < 2^64)%Z -> (zlength (oct_digits x) <= j <= 24)%Z ->
      evt psegsUS (oloop_post x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 Ft fc x j ds m)
        (MS (mkR x1 SPv gp tp x5 x6 x7 x8 x9 (Z_to_bv 64 x) (Z_to_bv 64 (q + -392 + j)) x12 x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 (addr! (AddrUS.f_printf_core + 0x650))) fc None m (seg_rom psegsUS)).

  

  Definition S_CV_O : Prop :=
    forall fuel, S_HEADM fuel ->
    forall (x1 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x23 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p : Z) (xp : bool) (u : Z)
           (pfx s2s za pl plp ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells psegsUS m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) (Z_to_bv 64 u) ahi j128) ->
      rw_cells psegsUS m (q + -392) [CB 24 digs] ->
      rw_cells psegsUS m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells psegsUS m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok3 Fp B BS D DS m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt3 Fp B BS D DS SINK TOPOK OUTFP) (fp_calls2 fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      ((xp = false /\ p = -1) \/ (xp = true /\ 0 <= p <= INT_MAX))%Z ->
      (0 <= u < 2^64)%Z ->
      implM psegsUS (cnt' <- conv_int OUT c fl w (oct_p fl p u) xp u [] (oct_digits u) ;;
                    printf_loop2r OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z xp)) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 x10 x11 x12 x13 x14 x15 x16 x17
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) x23 (Z_to_bv 64 fl) (Z_to_bv 64 p) x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 (addr! (AddrUS.f_printf_core + 0x640))) fc None m (seg_rom psegsUS)).

  

  Definition pstar_ok (k2 : Z) : Prop :=
    (0 <= k2 /\ k2 + 2 < zlength fmt /\ znth fmt k2 = 46 /\ znth fmt (k2 + 1) = 42
     /\ (is_digit (znth fmt (k2 + 2)) = true -> k2 + 3 < zlength fmt /\ znth fmt (k2 + 3) <> 36))%Z.
   
  Definition S_PSTAR1 : Prop :=
    forall (x1 x5 x6 x7 x10 x11 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (Q : machine_state -> Prop)
           (k2 : Z) (pfx s2s za pl plp alo ahi : word) (j128 : list byte),
      let _ := ctx_all in
      finv m -> rw_cells psegsUS m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) alo ahi j128) ->
      pstar_ok k2 ->
      (forall (a1 a3 a4 : word),
         evt psegsUS Q
           (MS (mkR x1 SPv gp tp (Z_to_bv 64 1) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 a1 (Z_to_bv 64 (A + k2 + 2)) a3 a4 (Z_to_bv 64 (-58)) (Z_to_bv 64 58) (Z_to_bv 64 8)
                    x18 x19 (Z_to_bv 64 0) x21 x22 x23 x24 (Z_to_bv 64 0) x26 x27 x28 x29 x30 x31)
               Ft (Z_to_bv 64 (addr! (AddrUS.f_printf_core + 0x448))) fc None m (seg_rom psegsUS))) ->
      evt psegsUS Q
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 x11 (Z_to_bv 64 (A + k2)) x13 x14 x15 x16 x17
                 x18 x19 (Z_to_bv 64 0) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 (addr! (AddrUS.f_printf_core + 0x310))) fc None m (seg_rom psegsUS)).
   
  Definition S_PSTAR2 : Prop :=
    forall (x1 x5 x6 x7 x10 x11 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (Q : machine_state -> Prop)
           (k2 k pv : Z) (rest : list parg) (pfx s2s za pl plp alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m -> rw_cells psegsUS m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) alo ahi j128) ->
      rw_cells psegsUS m (q + -392) [CB 24 digs] -> rw_cells psegsUS m (q + -368) [CB 256 pad] ->
      pstar_ok k2 ->
      rw_cells psegsUS m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok3 Fp B BS D DS m0 lo q AP (skipn (Z.to_nat k) slots) (PA_i pv :: rest) ->
      (forall (m' : word -> option byte) (a1 a3 a4 : word),
         finv m' -> munch [(AP, AP + 8)]%Z m m' -> wmono psegsUS m m' ->
         rw_cells psegsUS m' AP [C8 (Z_to_bv 64 (VA + 8 * (k + 1)))] ->
         rw_cells psegsUS m' (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) alo ahi j128) ->
         rw_cells psegsUS m' (q + -392) [CB 24 digs] -> rw_cells psegsUS m' (q + -368) [CB 256 pad] ->
         evt psegsUS Q
           (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z (0 <=? pv))) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 a1 (Z_to_bv 64 (A + k2 + 2)) a3 a4 (Z_to_bv 64 (-58)) (Z_to_bv 64 58) (Z_to_bv 64 8)
                    x18 x19 FPv x21 x22 x23 x24 (Z_to_bv 64 pv) x26 x27 x28 x29 x30 x31)
               Ft (Z_to_bv 64 (addr! (AddrUS.f_printf_core + 0x448))) fc None m' (seg_rom psegsUS))) ->
      evt psegsUS Q
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 x11 (Z_to_bv 64 (A + k2)) x13 x14 x15 x16 x17
                 x18 x19 FPv x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 (addr! (AddrUS.f_printf_core + 0x310))) fc None m (seg_rom psegsUS)).

  

  Definition S_DIRSM1 : Prop :=
    forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (Q : machine_state -> Prop)
           (i : Z) (d : dir) (rest : list Z) (pfx s2s za pl plp alo ahi : word) (j128 : list byte),
      let _ := ctx_all in
      finv m -> rw_cells psegsUS m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) alo ahi j128) ->
      (0 <= i)%Z -> (i + 1 <= zlength fmt)%Z ->
      parse_dir_new (sfx (i + 1)) = Some (d, true, rest) ->
      (forall (k4 : Z) (a2 a3 a4 t1 : word),
         (i + 1 < k4 <= zlength fmt)%Z -> rest = sfx k4 -> znth fmt (k4 - 1) = d_t d ->
         (0 <= d_fl d < 131072)%Z -> (0 <= d_w d <= INT_MAX)%Z ->
         evt psegsUS Q
           (MS (mkR x1 SPv gp tp (Z_to_bv 64 1) t1 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                    (Z_to_bv 64 (-1)) (Z_to_bv 64 (d_ty d)) a2 a3 a4 (Z_to_bv 64 (-58)) (Z_to_bv 64 58) (Z_to_bv 64 8)
                    x18 x19 (Z_to_bv 64 0) (Z_to_bv 64 (A + k4)) (Z_to_bv 64 (d_w d)) x23 (Z_to_bv 64 (d_fl d)) (Z_to_bv 64 0) x26 (Z_to_bv 64 (dir_ps d)) x28 x29 x30 x31)
               Ft (Z_to_bv 64 (addr! (AddrUS.f_printf_core + 0x4c8))) fc None m (seg_rom psegsUS))) ->
      evt psegsUS Q
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 x11 x12 x13 x14 x15 x16 x17
                 x18 x19 (Z_to_bv 64 0) (Z_to_bv 64 (A + i)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 (addr! (AddrUS.f_printf_core + 0x14c))) fc None m (seg_rom psegsUS)).

   
  Definition S_DIRSM2 : Prop :=
    forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (Q : machine_state -> Prop)
           (i k pv : Z) (d : dir) (rest : list Z) (rargs : list parg) (pfx s2s za pl plp alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m -> rw_cells psegsUS m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) alo ahi j128) ->
      rw_cells psegsUS m (q + -392) [CB 24 digs] -> rw_cells psegsUS m (q + -368) [CB 256 pad] ->
      (0 <= i)%Z -> (i + 1 <= zlength fmt)%Z ->
      parse_dir_new (sfx (i + 1)) = Some (d, true, rest) ->
      rw_cells psegsUS m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok3 Fp B BS D DS m0 lo q AP (skipn (Z.to_nat k) slots) (PA_i pv :: rargs) ->
      (forall (k4 : Z) (m' : word -> option byte) (a2 a3 a4 t1 : word),
         finv m' -> munch [(AP, AP + 8)]%Z m m' -> wmono psegsUS m m' ->
         rw_cells psegsUS m' AP [C8 (Z_to_bv 64 (VA + 8 * (k + 1)))] ->
         rw_cells psegsUS m' (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) alo ahi j128) ->
         rw_cells psegsUS m' (q + -392) [CB 24 digs] -> rw_cells psegsUS m' (q + -368) [CB 256 pad] ->
         (i + 1 < k4 <= zlength fmt)%Z -> rest = sfx k4 -> znth fmt (k4 - 1) = d_t d ->
         (0 <= d_fl d < 131072)%Z -> (0 <= d_w d <= INT_MAX)%Z ->
         evt psegsUS Q
           (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z (0 <=? pv))) t1 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                    (Z_to_bv 64 (-1)) (Z_to_bv 64 (d_ty d)) a2 a3 a4 (Z_to_bv 64 (-58)) (Z_to_bv 64 58) (Z_to_bv 64 8)
                    x18 x19 FPv (Z_to_bv 64 (A + k4)) (Z_to_bv 64 (d_w d)) x23 (Z_to_bv 64 (d_fl d)) (Z_to_bv 64 pv) x26 (Z_to_bv 64 (dir_ps d)) x28 x29 x30 x31)
               Ft (Z_to_bv 64 (addr! (AddrUS.f_printf_core + 0x4c8))) fc None m' (seg_rom psegsUS))) ->
      evt psegsUS Q
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 x11 x12 x13 x14 x15 x16 x17
                 x18 x19 FPv (Z_to_bv 64 (A + i)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 (addr! (AddrUS.f_printf_core + 0x14c))) fc None m (seg_rom psegsUS)).

End PrintfCore.
