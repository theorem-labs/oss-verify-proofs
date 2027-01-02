(* SPDX-License-Identifier: MIT *)
(** * GzM.MUniqIW — the instance's inflateInit2 from the warm heap

    MUniqA's [u_iinit_w] at the instance's inflateInit2 and its blocks.  zlib 1.4: GzInst/GzModels' [gm_i_init2] is GzModelsRS's [gr_i_init2], i.e. GzI/IRealS's
    [gi_init2_of] over GzSt's [g_malloc] and [g_fresh] (the state block's allocation, then the oracle for its bytes),
    and its blocks are [IRealS.iblocks] (the state block, plus the window once inflate allocates it).  From a warm
    state with room, the state block comes from the warm heap ([u_malloc_w_all]), so inflateInit2 answers [inl] with
    no window, and the heap is warm with the block's slot added, fresh.  [ib_len_rs]: a 1.4 stream holds at most two
    blocks.  This discharges DRV's [U_IINIT_W] and [IB_LEN] at the instance (1.3.1's text stated them at
    GzI/IInstance). *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Prog Malloc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.zspec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzI Require IRealS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzM Require Import MHandle MOkP MOkPP MUniqA MUniqW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzMW Require Import MWarm.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section IW.
Context {CE__ : Ceiling}.
Variable ns : node -> Model -> resp -> Model -> list event -> Prop.

Lemma u_iinit_w_inst : u_iinit_w (@IRealS.iblocks gptr) (IRealS.gi_init2_of g_malloc g_fresh) ns.
Proof.
  intros S s0 W N HL. unfold IRealS.gi_init2_of.
  eapply ospecP_bind with
    (Q1 := fun r s _ => exists p, r = inl p /\ ~ In (fst (fst p)) S /\ warm (fst (fst p) :: S) (Prog.ps_m (gs_p s))).
  { eapply ospecP_bind;
      [apply (u_malloc_w_all ns S s0 SIZEOF_inflate_state W);
       [unfold WARM_L; lia| unfold SIZEOF_inflate_state, WARM_N; lia]|].
    intros r. apply ospecP_pointwise. intros s mo (p & -> & Ni & Wp). apply ospecP_ret.
    intros s' mo' [-> ->]. exists p. split; [reflexivity| split; assumption]. }
  intros r. apply ospecP_pointwise. intros s mo (p & -> & Ni & Wp). cbv beta iota.
  unfold g_fresh.
  eapply ospecP_bind with (Q1 := fun _ s' _ => s' = s).
  { eapply ospecP_bind with (Q1 := fun _ s' _ => s' = s);
      [apply ospecP_pick; intros s' mo' bs [-> _]; reflexivity|].
    intros bs. apply ospecP_ret. intros s' mo' E. exact E. }
  intros j. destruct (IRealS.init31 j) as [st z]. apply ospecP_ret. intros s' mo' ->.
  exists (IRealS.mkIState st z p None). split; [reflexivity|].
  cbn [iblk IRealS.iblocks IRealS.ii_s IRealS.ii_w map app ablk fst].
  split; [constructor; assumption| exact Wp].
Qed.

Lemma ib_len_inst : forall i : IRealS.istate gptr, (length (IRealS.iblocks i) <= 5)%nat.
Proof. intros i. unfold IRealS.iblocks. destruct (IRealS.ii_w i); cbn; lia. Qed.

End IW.
