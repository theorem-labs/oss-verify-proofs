(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState Inflate InflateSync ZApiInst ZSyncInst ZSyncStep ZSyncStep2 ZSyncStep3.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Zf_iresetG Zf_isync_drn Zf_isync_cmt.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Zg_isync_pureA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(* a guard, not a proof step: a command that runs past 120 s fails (and the text stays red) instead of holding a
   build for its whole cap *)
Import ListNotations.
Open Scope Z_scope.

Lemma bz8_to_bytes : forall l, Forall (fun c => 0 <= c < 256) l -> bz8 (map (Z_to_bv 8) l) = l.
Proof.
  induction 1 as [|c l Hc Hl IH]; [reflexivity|].
  cbn [map]. rewrite bz8_cons, IH. f_equal.
  rewrite bz_byte. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_small. lia.
Qed.

Lemma isy_fit : forall s zc (k : nat) r,
  is_mode s <> SYNC -> is_flags s = 0 -> is_reqwrap s = 5 -> is_bits s = 8 * Z.of_nat k + r -> 0 <= r < 8 ->
  let z := zc_strm zc in let input := zc_input zc in
  let gl := syncsearch_loop input (is_have (isy_sE s k r)) 0 in
  ((zlength input =? 0) && (is_bits s <? 8) = true -> sync_pure s zc = (s, mkZRet 0 [] z Z_BUF_ERROR))
  /\ ((zlength input =? 0) && (is_bits s <? 8) = false ->
      (fst gl <> 4 ->
       sync_pure s zc = (iset_have (isy_sE s k r) (fst gl),
                         mkZRet (snd gl) [] (zs_set_total_in (wrap64 (zs_total_in z + snd gl)) z) Z_DATA_ERROR))
      /\ (fst gl = 4 ->
          sync_pure s zc = (isy_sF (isy_sE s k r),
                            mkZRet (snd gl) [] (mkZS (wrap64 (zs_total_in z + snd gl)) (zs_total_out z) 1 0 MSG_NULL) Z_OK))).
Proof.
  intros s zc k r NS F0 RW RB Rr. destruct zc as [inp ao z]. destruct z as [zti zto zad zdt zmsg].
  cbv zeta. unfold sync_pure. cbn [zc_strm zc_input]. split.
  - intros E. rewrite E. reflexivity.
  - intros E. rewrite E.
    rewrite (isy_sE_enter s k r NS RB Rr). unfold syncsearch. unfold isy_sF, irg_st, isy_sE.
    set (HH := shr8n (Z.shiftr (is_hold s) r) k).
    set (GG := fst (syncsearch_loop (drain_bytes (Z.shiftr (is_hold s) r) k) 0 0)).
    clearbody HH GG. clear RB NS.
    destruct s. setters. subst.
    destruct (syncsearch_loop inp GG 0) as [got len]. setters.
    split.
    + intros NE. replace (got =? 4) with false by (symmetry; apply Z.eqb_neq; exact NE). cbn [negb]. reflexivity.
    + intros ->. change (negb (4 =? 4)) with false. cbv iota.
      unfold inflateReset_tail, inflateResetKeep, auxp, inflateStateCheck. setters.
      change ((SYNC <? HEAD) || (SYNC <? SYNC)) with false. cbv iota.
      change (iv_aux ivar_ref) with true. cbv iota. setters.
      reflexivity.
Qed.
