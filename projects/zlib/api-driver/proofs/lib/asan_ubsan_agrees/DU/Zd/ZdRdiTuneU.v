(*              (Part D, RDI partial un-hold:          ,                    ), DRAFT until srep_def r16 is cut:
   deflateTune and the drafted RDI. The call writes good / lazy / nice / chain and nothing else (FRAME: every other field
   equal, stated over fields, never over the RDI's text); on the driver's arguments (ZArmsGen op_def_tune: good / lazy /
   nice in [0, 258], chain in [1, 128]) the written fields are the arguments, which is what the RDI's cf_table ranges
   read. The rdi_core corollary follows once        's DU/Zd/ZdRdiU.v names the groups. Model-level, image free. *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Deflate DeflateApi2 DeflateInv.
Local Open Scope Z_scope.

(** the state a successful deflateTune leaves *)
Definition dtune (s : deflate_state) (good lazy nice chain : Z) : deflate_state :=
  set_max_chain_length (set_nice_match (set_max_lazy_match (set_good_match s (wrap32 good)) (wrap32 lazy)) nice)
                       (wrap32 chain).

Lemma tune_cases : forall s good lazy nice chain s' rc, deflateTune_m s good lazy nice chain = (s', rc) ->
  (deflateStateCheck s = false /\ rc = Z_OK /\ s' = dtune s good lazy nice chain)
  \/ (deflateStateCheck s = true /\ rc = Z_STREAM_ERROR /\ s' = s).
Proof.
  intros s good lazy nice chain s' rc E. unfold deflateTune_m in E.
  destruct (deflateStateCheck s) eqn:C; injection E as <- <-; [right| left]; auto.
Qed.

(** FRAME: the state with the four tuning fields zeroed; deflateTune changes nothing else *)
Definition tune_rest (s : deflate_state) : deflate_state :=
  set_max_chain_length (set_nice_match (set_max_lazy_match (set_good_match s 0) 0) 0) 0.

Lemma tune_frame : forall s good lazy nice chain, tune_rest (dtune s good lazy nice chain) = tune_rest s.
Proof. intros [] good lazy nice chain. reflexivity. Qed.

(** the written fields, for arguments inside uInt / int *)
Lemma tune_written : forall s good lazy nice chain,
  0 <= good < 2^32 -> 0 <= lazy < 2^32 -> 0 <= chain < 2^32 ->
  ds_good_match (dtune s good lazy nice chain) = good /\ ds_max_lazy_match (dtune s good lazy nice chain) = lazy
  /\ ds_nice_match (dtune s good lazy nice chain) = nice /\ ds_max_chain_length (dtune s good lazy nice chain) = chain.
Proof.
  intros s good lazy nice chain Hg Hl Hc. unfold dtune, wrap32. destruct s; cbn.
  change 4294967295 with (Z.ones 32). rewrite !Z.land_ones by lia. rewrite !Z.mod_small by lia. repeat split.
Qed.

(** the driver's ranges become the RDI's cf_table ranges (       's        form) *)
Corollary tune_table : forall s good lazy nice chain,
  0 <= good <= 258 -> 0 <= lazy <= 258 -> 0 <= nice <= 258 -> 1 <= chain <= 128 ->
  let s' := dtune s good lazy nice chain in
  0 <= ds_good_match s' <= 258 /\ 0 <= ds_max_lazy_match s' <= 258 /\ 0 <= ds_nice_match s' <= 258
  /\ 1 <= ds_max_chain_length s' <= 128.
Proof.
  intros s good lazy nice chain Hg Hl Hn Hc s'.
  destruct (tune_written s good lazy nice chain ltac:(lia) ltac:(lia) ltac:(lia)) as (E1 & E2 & E3 & E4).
  unfold s'. rewrite E1, E2, E3, E4. lia.
Qed.

(** the frame at today's dinvR (none of its 41 fields reads the tuning fields), for whichever weakening the RDI takes *)
Lemma dinvR_tune : forall rm hb fz s good lazy nice chain, dinvR rm hb fz s -> dinvR rm hb fz (dtune s good lazy nice chain).
Proof. intros rm hb fz s good lazy nice chain H. destruct H; constructor; try assumption;
  [ eapply DeflateInvKeep.cty_K; [eassumption | reflexivity ..]
  | match goal with Hs : exists syms, dsyms syms _ /\ _ |- _ =>
      destruct Hs as (syms & DS & COV); exists syms; split; [destruct DS; constructor; assumption | exact COV] end ].
Qed.
