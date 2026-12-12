(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Spec Require Import Monad MSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzInst Require Import GzSt GzModels.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzM Require Import MOwn MHandle MApi.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzI Require IRealS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.zspec.zmodel Require Inflate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_MIsInvInst () := KReplay.lz_vm "##WyI47Corelib4Init9Datatypes4list00!sF,7Numbers7BinNums1Z00C!sd15Logic8eq_ind_r!t&=bool00K!sFA2I!t+72eq00C:9OSSVerify6Proofs4zlib;gzio_fuzzer3libDplain_halts_any_exit3GzM:MIsInvInst3ZMIAinflateStateCheckC!tj;3fstI!tM_5zspec6zmodel<I!tG-=!tT&_state00!t5m6ZIface5zstrm!xC/!w?3prod!w_?!sF$1C9!wEaI6IRealS:init31_pre!syk3iz!y4a!vV7>Z_STREAM_ERROR!t-m7!xm&@!xh&ResetKeepC!yxy8ivar_ref!t-z:iset_wnext!t0~t_whave!t0~t_wsizeK!#5S>1!#5S76eq_sym!{5k@!|0,_c!#4F5!tC,ind!zVu4aux!zJ{9!w-$back!w,@3!sD=8positive03!tr~t_san!xyA2!tM~t_!|\~=!t/$distcod!|_{<!t3$len!t2~!yc&its!t/~t_hold!t/~t_hea!t/~et_dmax!|`G2!#6\~_flags!{:~t_havedict!vk~t_las!t/~et_m!|@}!wO%total!t0z4HEADK!t&y7codeptr!#<t3!#F&,negbC56Stdlib6ZArith6BinInt1Z3eqb!unz7is_wra!#;~m!#E]%<zs_set_adler!uP<4la!#>In!tJ&:!tJ&msg!t&t8MSG_NULL!t$t?!u+&!{M$_in!t/t@!t/0out!t0t4Z_OKK!#Rh:1!t>m!#Cz&!#Rj5!t2t<!#L^-!#GRj6!#GR$".
Local Open Scope Z_scope.

Module ZMI := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.zspec.zmodel.Inflate.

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
  ltac2:(KReplay.run1z (kr_t_MIsInvInst ()) [] "##4|p%1p'2g0000g000PS10O1g000ng001LS11g001lS12Q!s1$2LS13!s1&fS14g004HS15g004eS16g006LS17Q!s9$7eS18Q16Q17O2S19Q10Q11Q18Q!s2$O2S1:f0g008ES1;!s;%Q1;!sX%g008eS1<f1!t`$:8S1=O4g00;DS1>!s0$<dS1?g00>GS1@g00?gS1Ag00AIS1Bg00BkS1CQ!si+DMS1DO2Q!s'+S1EQ1=O3n010!s#$20000O3O3O1Q12O3i201bpB0120g00Dk!u4$4Q1AQ1BQ!t%%0O1Q!s|3FO1S1GQ12g00EGS1Hf0O1O4Q!vY$Q12Q1GO3g00F`!s6'1!sB'4Q15!uv%!s/$!vQ+:f!v8%!vA0!tW02!tW6IQ1=O4Q1>O4Q!w#7G<S1JQ1@Q!x$$HS!wS$J4S1Kg00JRS1LO1O2i211s!u|$1Q!sU-K7!sU$LXS1MQ!sP%!sK%g00M6g00NWg00P<g00Q`g00SAg00Tb!si/VCf0Q1Mg00WdS1NQ!s%NLO1!s$B!t\,XIg00Ykg00[Pg00]1g00^RQ1I!vE&Og00`4!vY/Q1K!uI&O3!vt2g00aPS1PQ1DO1O2Q!s0-DO2O3O!x7%7g00c1g00cOg00clQ1OO1S1Q!sL%1g00eKg00fiQ1QQ!v_+g00gGg00hcg00j=Q1Dg00k^Q1DQ1=O2O2O2S1RO2Q1R!zs24g00m@O4!s=01!{2-!{,+nV!z4%O2!z,$EO1f0O6i221HpB2122!zJ@?!x'$F!|F$!t+-eg00o0!{w&O1Q!{Z&6!sr>g010T!st$!|T&!sx2!sa5g0123!s~$!sK+i231j!uQ$3o").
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
