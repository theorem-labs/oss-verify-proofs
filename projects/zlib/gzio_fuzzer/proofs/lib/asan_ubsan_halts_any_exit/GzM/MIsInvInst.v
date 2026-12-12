(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad MSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzInst Require Import GzSt GzModels.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzM Require Import MOwn MHandle MApi.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzI Require IRealS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.zspec.zmodel Require Inflate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_MIsInvInst () := KReplay.lz_vm "##Z4I47Corelib4Init9Datatypes4list00!sF,7Numbers7BinNums1Z00C!sd15Logic8eq_ind_r!t&=bool00K!sFA2I!t+72eq00C:9OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit3GzM:MIsInvInst3ZMIAinflateStateCheckC!to;3fstI!tRd5zspec6zmodel<I!tL-=!tY&_state00!t:r6ZIface5zstrm!xR/!wN3prod!wn?!sF$1C9!wTfI6IRealS:init31_pre!s~p3iz!yMf!ve7>Z_STREAM_ERROR!t3r7!y-&@!y%&ResetKeepC!z>~8ivar_ref!t3~e:iset_wnext!t5~!t5'have!t5~!t5'sizeK!#62>1!#6276eq_sym!{Xp@!|X,_c!#4}5!tH,ind!ztz4aux!zh~te9!w=$back!w<@3!sD=8positive03!tw~!tw&san!y5A2!tR~!tR&!}#~!}#$=!t4$distcod!}&~te<!t8$len!t7~!t7$!y|&its!t4~!t4&hold!t4~!t4'ea!t4~!t4'dmax!}0G2!#7@~!#7@$flags!{]~!{]&havedict!vz~!vz&las!t4~!t4'm!|h~!wc,total!t5~e4HEADK!t/~7codeptr!#=v3!#GT,negbC56Stdlib6ZArith6BinInt1Z3eqb!ux~e7is_wra!#<{r!#G&%<zs_set_adler!uZ<4la!#?Ps!tO&:!tO&msg!t/y8MSG_NULL!t,y?!u6&!{p$_in!t4y@!t40out!t5y4Z_OKK!#Tl:1!tCr!#EB&!#Tn5!t7y<!#NI-!#I%o6!#I%$".
Local Open Scope Z_scope.

Module ZMI := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.zspec.zmodel.Inflate.

(** MRead's [I_RESET_BLK] on the instance: inflateReset keeps the inflate state's blocks, since it never touches
    the window ([IRealS.iblocks] reads the state block and the window's length). *)
Lemma i_reset_blk_inst : forall i, gm_iblocks (gm_i_reset i) = gm_iblocks i.
Proof.
  intros i. unfold gm_iblocks, gm_i_reset, GzModelsRS.gr_iblocks, GzModelsRS.gr_i_reset, IRealS.iblocks,
    IRealS.gi_reset_of.
  destruct i as [x z s w].
  cbv beta iota zeta delta [ZMI.inflateReset ZMI.inflateResetKeep ZMI.auxp].
  repeat match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity.
Qed.

(** The instance's inflate state invariant: the state passes inflateStateCheck. *)
#[global] Instance gm_isinv : ISInv GIS := { isinv i := ZMI.inflateStateCheck (IRealS.ii_x i) = false }.

Lemma init31_check : forall j, ZMI.inflateStateCheck (fst (IRealS.init31 j)) = false.
Proof.
  ltac2:(KReplay.run1z (kr_t_MIsInvInst ()) [] "##4|p%1p'2g0000g000PS10O1g000ng001LS11g001lS12Q!s1$2LS13!s1&fS14g004MS15g004jS16g006VS17Q!s9$84S18Q16Q17O2S19Q10Q11Q18Q!s2$O2S1:f0g008TS1;!s;%Q1;!sX%g0094S1<f1!t`$:LS1=O4g00;]S1>!s0$=BS1?g00>jS1@g00@OS1Ag00B6S1Bg00C]S1CQ!si+EDS1DO2Q!s'+S1EQ1=O3n010!s#$20000O3O3O1Q12O3i201bpB0120g00Eb!u4$4Q1AQ1BQ!t%%0O1Q!s|3FO1S1GQ12g00F>S1Hf0O1O4Q!vY$Q12Q1GO3g00G\!s6'1!sB'4Q15!uv%!s/$!vQ+:f!v8%!vA0!tW02!tW6IQ1=O4Q1>O4Q!w#7H8S1JQ1@Q!x$$IT!wS$K:S1Kg00KXS1LO1O2i211s!u|$1Q!sU-L=!sU$McS1MQ!sP%!sK%g00NAg00Ogg00QQg00S:g00T`g00VF!si/Wlf0Q1Mg00YRS1NQ!s%NLO1!s$B!t\,Z7g00[^g00]Hg00^ng00`TQ1I!vE&Og00b;!vY/Q1K!uI&O3!vt2g00c\S1PQ1DO1O2Q!s0-DO2O3O!x7%7g00eBg00e`g00f=Q1OO1S1Q!sL%1g00gag00iDQ1QQ!v_+g00ibg00kCg00lbQ1Dg00nHQ1DQ1=O2O2O2S1RO2Q1R!zs24g00ooO4!s=01!{2-!{,'11J!z4%O2!z,$EO1f0O6i221HpB2122!zJ@?!x'$F!|F$!t+-eg011d!{w&O1Q!{Z&6!sr>g013M!st$!|T&!sx2!sa5g0151!s~$!sK+i231j!uQ$3o").
Qed.

(** MRead's [I_RESET_INV] on the instance. *)
Lemma i_reset_inv_inst : forall i : GIS, isinv i -> isinv (gm_i_reset i).
Proof.
  intros [x z s w] H. change (ZMI.inflateStateCheck x = false) in H.
  change (ZMI.inflateStateCheck (IRealS.ii_x (IRealS.gi_reset_of (IRealS.mkIState x z s w))) = false).
  unfold IRealS.gi_reset_of. cbn [IRealS.ii_x IRealS.ii_z].
  unfold ZMI.inflateReset. rewrite H. unfold ZMI.inflateResetKeep.
  match goal with |- context [if ZMI.inflateStateCheck ?y then _ else _] =>
    replace (ZMI.inflateStateCheck y) with false by (symmetry; exact H) end.
  reflexivity.
Qed.

Section InstK.
Context {CE__ : Ceiling}.

(** MRead's [I_INIT_K] on the instance: inflateInit2 allocates the state block only, and its state passes the
    check. *)
Theorem i_init2_k_rs : forall X F FS, mspec (own_k X F FS) gm_i_init2
  (fun r => match r with
            | inl i => fun s mo => own_k (iblk gm_iblocks i ++ X) F FS s mo /\ isinv i
            | inr _ => own_k X F FS
            end).
Proof.
  intros X F FS. unfold gm_i_init2, GzModelsRS.gr_i_init2, IRealS.gi_init2_of.
  eapply mspec_bind with
    (Q1 := fun r => match r with inl p => own_k (oblk (Some p) ++ X) F FS | inr _ => own_k X F FS end).
  { eapply mspec_bind; [apply g_malloc_spec_k; apply Z.leb_le; reflexivity|].
    intros [p|]; apply mspec_ret; intros s mo H; exact H. }
  intros [p|e].
  - eapply mspec_bind; [apply g_fresh_spec|]. intros j.
    destruct (IRealS.init31 j) as [st zs] eqn:Ej. apply mspec_ret. intros s mo (H & _ & _).
    split; [exact H|].
    change (ZMI.inflateStateCheck st = false).
    pose proof (init31_check j) as C. rewrite Ej in C. exact C.
  - apply mspec_ret. intros s mo H. exact H.
Qed.

(** MRead's [I_END_K] on the instance: on a state that passes the check, inflateEnd frees the window (if inflate
    allocated one) and the state block. *)
Theorem i_end_k_rs : forall X F FS i, isinv i ->
  mspec (own_k (iblk gm_iblocks i ++ X) F FS) (gm_i_end i) (fun _ => own_k X F FS).
Proof.
  intros X F FS [x z p w] H. change (ZMI.inflateStateCheck x = false) in H.
  unfold gm_i_end, GzModelsRS.gr_i_end, IRealS.gi_end_of. cbn [IRealS.ii_x IRealS.ii_s IRealS.ii_w]. rewrite H.
  cbv beta iota.
  destruct w as [pw|].
  - eapply mspec_seq.
    { eapply mspec_pre; [apply (g_free_spec_k (fst p :: X) pw F FS)|].
      intros s mo Hk. eapply own_k_perm; [| exact Hk].
      unfold iblk, gm_iblocks, GzModelsRS.gr_iblocks, IRealS.iblocks, ablk. cbn [map fst app]. apply perm_swap. }
    intros _. eapply mspec_seq; [apply (g_free_spec_k X p F FS)|]. intros _. apply mspec_ret. intros s mo Hk.
    exact Hk.
  - eapply mspec_seq; [apply mspec_ret; intros s mo Hk; exact Hk|]. intros _.
    eapply mspec_seq; [eapply mspec_pre; [apply (g_free_spec_k X p F FS)| intros s mo Hk; exact Hk]|].
    intros _. apply mspec_ret. intros s mo Hk. exact Hk.
Qed.

End InstK.
