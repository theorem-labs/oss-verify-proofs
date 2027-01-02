(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* p2u-port (       ): ZL2L/RtHeapC.v                                  -> ZL2L/RtHeapCU.v *)
(** * ZL2L.RtHeapCU — malloc and free of zlib-98kb's round-trip harness (plain 1.3.1 image) as RtM2UDefs' callee
      contracts, at the instance environment RtEnvLXU r1 (            ,           ; M2-libc,           /       ).  NEW.

    [rt_malloc_ok] / [rt_free_ok]: RtM2UDefs' [rt_malloc_spec] / [rt_free_spec] (r1, locked) with St = PState,
    ptr = rgptr, addr = raddr, env = rt_env, frame = rt_frame (RtEnvLXU r1, locked), from unit-d's W5P mallocng specs
    ([RF_malloc_spec.rmalloc_spec], [RF_free_spec.rfree_spec_proof]).  The route is live GzInst/GzMem's
    [g_malloc_spec] / [g_free_spec]: the kit keeps every byte of the caller's ([rheap_pres]); W5P/P/Zh_kit's
    [lx_env_heap] reads that as [rt_env], [lx_pres_of_heap_pres] as [rt_frame], and [keeps_of_rpres] as the kept
    allocations.

    The model's malloc / free: RtMProg's [rt_eff] leaves them abstract; [r_malloc] / [r_free] are GzSt's [g_malloc] /
    [g_free] at PState (raw_malloc, then the address is picked, so the machine's a0 answers the pick).  The theorems
    take [e_malloc e = r_malloc] and [e_free e = r_free], for whichever instance [e] the model uses.

    r2 (      ,           's RtEnvLXU r2         ,           s3): [rt_env] now carries [lo <= sp]; the proofs read it
    and give it back (a call keeps sp and lo).  Nothing else changes. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr
  ubsan_halts.Lib.FP ubsan_halts.Lib.Frame ubsan_halts.Lib.Exec ubsan_halts.Lib.Ceiling ubsan_halts.Lib.SysStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Malloc.MallocBlocks
  ubsan_halts.Malloc.Malloc_iface ubsan_halts.Malloc.CeilWin.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad
  ubsan_halts.Spec.Prog ubsan_halts.Spec.MI_Kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMallocRep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMallocTree.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMalloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RF_malloc_spec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RF_free_spec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImageU
  Ubsan.ZL2W.RtM2UDefs Ubsan.ZL2W.RtEnvLXU.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Notation psegs := RtImageU.rtu_psegs.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].

Section WithCeiling.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

(* ------------------------------------------------------------------------- *)
(* The model's malloc and free (GzSt's, at PState)                           *)
(* ------------------------------------------------------------------------- *)

(** r1 (      ): the same terms as               's ZL2/RtMSpec r0 ([g_malloc_s] / [g_free_s], the fields of its
    instance [reff]), so that [e_malloc reff = r_malloc] and [e_free reff = r_free] hold by [eq_refl]. *)
Definition r_malloc (n : Z) : M PState (option rgptr) :=
  mbind (raw_malloc n) (fun r =>
    match r with
    | None => mret None
    | Some b => mbind (mpick 1) (fun bs => mret (Some (b, hd 0 bs)))
    end).

Definition r_free (p : rgptr) : M PState unit := raw_free (fst p).

(** The refinement answers the address pick with the machine's value. *)
Lemma implM_pick_addr : forall (b : bptr) (a : Z) (s : PState) (Q : option rgptr -> PState -> machine_state -> Prop) ms,
  implM psegs (mret (Some (b, a))) s Q ms ->
  implM psegs (mbind (mpick 1) (fun bs => mret (Some (b, hd 0 bs)))) s Q ms.
Proof.
  intros b a s Q ms H. unfold implM, mbind, mpick, mret in *. cbn. exists [a]. exact H.
Qed.

(* ------------------------------------------------------------------------- *)
(* The kit's frame, read as the instance's                                   *)
(* ------------------------------------------------------------------------- *)

(** an address inside one of the owned allocations lies in its block *)
Lemma fp_in_block : forall (O : list (rgptr * Z)) LB x, ~ outside (fp_of raddr O) x -> in_block (map rblk O ++ LB) x.
Proof.
  induction O as [|[[b a] n] O IH]; intros LB x H.
  - exfalso. apply H. exact I.
  - unfold fp_of in H. cbn [map fst snd raddr] in H.
    destruct (Z_le_gt_dec a x) as [L1|L1]; [destruct (Z_lt_ge_dec x (a + n)) as [L2|L2]|].
    + exists (rblk ((b, a), n)). split; [left; reflexivity|]. unfold rblk, blk_addr, blk_size. cbn. lia.
    + assert (H' : ~ outside (fp_of raddr O) x) by (intros Ho; apply H; split; [lia| exact Ho]).
      destruct (IH LB x H') as (b' & Hb' & Hr). exists b'. split; [right; exact Hb'| exact Hr].
    + assert (H' : ~ outside (fp_of raddr O) x) by (intros Ho; apply H; split; [lia| exact Ho]).
      destruct (IH LB x H') as (b' & Hb' & Hr). exists b'. split; [right; exact Hb'| exact Hr].
Qed.

(** The owned allocations among the kept blocks are kept. *)
Lemma keeps_of_rpres : forall LP sp m m' (O : list (rgptr * Z)), (forall b, In b (map rblk O) -> In b LP) ->
  rheap_pres LP sp m m' -> keeps psegs (fp_of raddr O) m m'.
Proof.
  intros LP sp m m' O Hin PRES x Hx.
  destruct (fp_in_block O [] (bv_unsigned x) Hx) as (b & Hb & Hr). rewrite app_nil_r in Hb.
  pose proof (bv_unsigned_in_range 64 x) as R. unfold bv_modulus in R. change (Z.of_N 64) with 64 in R.
  assert (Hc : rclient_addr LP sp (bv_unsigned x)) by (right; right; exists b; split; [apply Hin; exact Hb| exact Hr]).
  destruct (PRES (bv_unsigned x) ltac:(lia) Hc) as [E W].
  unfold wa in E, W. rewrite Z_to_bv_bv_unsigned in E, W. split; [exact E| exact W].
Qed.

(** After an allocator call that keeps every byte of the blocks [LP] (the caller's among them): [rt_env] at the
    blocks it leaves the harness, and the caller's frame. *)
Lemma rt_env_heap : forall c s s' m m' (O O' : list (rgptr * Z)) LP sp tp lo errv',
  rt_env c s m O sp tp lo -> (forall b, In b (rc_lb c) -> In b LP) ->
  rheap_pres LP (bv_unsigned sp) m m' -> RHEAP s' (map rblk O' ++ rc_lb c) m' ->
  mem_inv psegs m' -> stk psegs m' lo (bv_unsigned sp) -> rw_cells psegs m' (errno_addr tp) [C4 errv'] ->
  rauxv_ok m' (rc_b c) -> ps_so s' = ps_so s -> ps_fa s' = ps_fa s ->
  rt_env c s' m' O' sp tp lo /\ rt_frame c s s' m m' sp [].
Proof.
  intros c s s' m m' O O' LP sp tp lo errv' ((errv & ENV) & LOSP) Hin PRES HP' MI' ST' ERR' AUX' ESO EFA.
  assert (PRES' : rheap_pres (rc_lb c) (bv_unsigned sp) m m').
  { eapply rheap_pres_weaken; [exact PRES| apply Z.le_refl| exact Hin]. }
  split.
  - split; [exists errv'; eapply lx_env_heap; eassumption| exact LOSP].
  - unfold rt_frame. split; [exact (lx_pres_of_heap_pres _ _ [] _ _ PRES')| split; assumption].
Qed.

(** A block apart from every block the heap holds besides it. *)
Lemma heap_apart_r : forall s b LB m, RHEAP s (b :: LB) m -> forall b', In b' LB ->
  blk_addr b + blk_size b <= blk_addr b' \/ blk_addr b' + blk_size b' <= blk_addr b.
Proof.
  intros s b LB m HP b' Hb'. apply (RHEAP_blocks_disjoint_proof _ _ _ _ _ HP); [left; reflexivity| right; exact Hb'|].
  pose proof (RHEAP_blocks_nodup_proof _ _ _ HP) as ND. cbn [map] in ND. inversion ND as [|? ? NI _]; subst.
  intros E. apply NI. rewrite E. apply in_map. exact Hb'.
Qed.

Lemma bptr_eqb_refl_r : forall p : bptr, bptr_eqb p p = true.
Proof.
  intros [a z]. unfold bptr_eqb. cbn [fst snd]. rewrite (proj2 (aptr_eqb_eq a a) eq_refl), Z.eqb_refl. reflexivity.
Qed.

Lemma bptr_eqb_eq_r : forall p q : bptr, bptr_eqb p q = true -> p = q.
Proof.
  intros [a z] [b w] E. unfold bptr_eqb in E. cbn [fst snd] in E. apply andb_true_iff in E as [E1 E2].
  apply aptr_eqb_eq in E1. apply Z.eqb_eq in E2. subst. reflexivity.
Qed.

(** removing the head block, whose handle no other block has *)
Lemma lb_remove_head_r : forall pb D n LB, List.NoDup (map blk_id ((pb, D, n) :: LB)) ->
  lb_remove pb ((pb, D, n) :: LB) = LB.
Proof.
  intros pb D n LB ND. cbn [map] in ND. inversion ND as [|x l NI ND']; subst. clear ND.
  unfold lb_remove. cbn. rewrite bptr_eqb_refl_r. cbn.
  induction LB as [|b LB IH]; [reflexivity|]. cbn.
  destruct (bptr_eqb (blk_id b) pb) eqn:E.
  - exfalso. apply NI. left. apply bptr_eqb_eq_r in E. exact E.
  - cbn. f_equal. apply IH; [intros Hin; apply NI; right; exact Hin| inversion ND'; assumption].
Qed.

Lemma rblk_middle : forall O1 (p : rgptr) n O2 LB,
  Permutation (map rblk (O1 ++ (p, n) :: O2) ++ LB) ((fst p, raddr p, n) :: (map rblk (O1 ++ O2) ++ LB)).
Proof.
  intros O1 p n O2 LB. rewrite !map_app. cbn [map]. rewrite <- !app_assoc. cbn [app].
  apply Permutation_sym. apply Permutation_middle.
Qed.

(* ------------------------------------------------------------------------- *)
(* The contracts                                                             *)
(* ------------------------------------------------------------------------- *)

Variable e : rt_eff (@M PState) rgptr.
Hypothesis E_MALLOC : forall n, e_malloc e n = r_malloc n.
Hypothesis E_FREE : forall p, e_free e p = r_free p.
(** The callees' stack budgets: at least what mallocng's specs ask. *)
Variable cstk : rt_callee -> Z.
Hypothesis CSTK_MALLOC : RMALLOC_STACK <= cstk RCMalloc.
Hypothesis CSTK_FREE : RFREE_STACK <= cstk RCFree.

(**         (                 ): NAMED SLOT [RMALLOC62].  Live W5U/MallocU's [rmalloc_stmt] (RMalloc_iface) covers
    n < 2^32; RtM2UDefs.rt_malloc_spec asks 0 < n < 2^62, as plain's W5P/MallocP does since unit-d's 11-08 widening
    (                   ,           s3).  [rmalloc_stmt62] is W5U's [rmalloc_stmt] word for word but for that bound.
    It is discharged when W5U/MallocU is widened the same way (owner: the TL names one; note-1719 addendum). *)
Definition rmalloc_stmt62 : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (n lo B : Z) (errv : word),
  RHEAP s LB m ->
  rauxv_ok m B -> bv_unsigned sp <= B ->
  stk psegs m lo (bv_unsigned sp) -> alloc_ceiling <= lo -> lo <= bv_unsigned sp - RMALLOC_STACK ->
  rw_cells psegs m (errno_addr tp) [C4 errv] ->
  mem_inv psegs m ->
  tp = Z_to_bv 64 RATP ->
  a0 = Z_to_bv 64 n -> 0 <= n < 2^62 ->
  implM psegs (raw_malloc n) s
        (rmalloc_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc s LB n lo B m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 RMALLOC_SYM) fc None m (seg_rom psegs)).
Hypothesis RMALLOC62 : rmalloc_stmt62.

(** The 2^32 form is the slot's restriction (a sanity check that the copy is faithful). *)
Lemma rmalloc_stmt_of62 : rmalloc_stmt62 -> rmalloc_stmt.
Proof. intros H. unfold rmalloc_stmt. intros. eapply H; eauto; lia. Qed.

Theorem rt_malloc_ok : rt_malloc_spec e raddr rt_env rt_frame cstk.
Proof using CE__ RN__ e E_MALLOC cstk CSTK_MALLOC RMALLOC62.
  unfold rt_malloc_spec, call_contract.
  intros O n Hn ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc m c s lo Henv Hpre Hlo Hsp Hfc.
  pose proof Henv as ((errv & HP & LXS & ZLS & SEW & SSP & AUX & SPB & B63 & ST & LOC & LOG & ERR & TP & MI) & _).
  change (rt_callee_pc RCMalloc) with RMALLOC_SYM. rewrite E_MALLOC. unfold r_malloc.
  eapply implM_bind.
  { exact (RMALLOC62 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc m s (map rblk O ++ rc_lb c) n lo (rc_b c) errv HP AUX SPB ST LOC ltac:(lia) ERR MI TP Hpre
             ltac:(lia)). }
  intros r s' ms1 POST.
  destruct POST as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & errv' &
                    -> & MI' & ST' & ERR' & AUX' & PRES & EFA & ESO & RES).
  destruct r as [b|]; cbv beta iota.
  - destruct RES as (A & junk & -> & RBR & HP' & CB & _). destruct RBR as (RA0 & RA16 & RN & RCE & RIMG).
    apply (implM_pick_addr b A). apply implM_ret. apply evt_done.
    destruct (rt_env_heap c s s' m m' O (((b, A), n) :: O) (map rblk O ++ rc_lb c) sp tp lo errv' Henv
                ltac:(intros b' Hb'; apply in_or_app; right; exact Hb') PRES HP' MI' ST' ERR' AUX' ESO EFA)
      as [Henv' Hfr].
    unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|]. split; [exact Henv'|].
    split; [exact Hfr|].
    split; [exact (keeps_of_rpres _ _ _ _ O ltac:(intros b' Hb'; apply in_or_app; left; exact Hb') PRES)|].
    destruct CB as [[CWF CBY] CWR]. cbn [cells_wf cell_wf cells_bytes cbytes cells_size csize] in CWF, CBY, CWR.
    destruct CWF as [CWF _]. rewrite app_nil_r in CBY. rewrite Nat.add_0_r, Z2Nat.id in CWR by lia.
    cbn [raddr snd]. split; [reflexivity|]. split; [lia|]. split; [exact RA16|]. split; [lia|]. split; [exact CWR|].
    split; [exists junk; split; [rewrite CWF; lia| exact CBY]|].
    apply Forall_forall. intros iv Hiv. unfold fp_of in Hiv. apply in_map_iff in Hiv as ([[b' a'] n'] & <- & Hin).
    cbn [fst snd raddr].
    destruct (heap_apart_r _ (b, A, n) _ _ HP' (rblk ((b', a'), n'))
                ltac:(apply in_or_app; left; apply in_map; exact Hin)) as [K|K];
      unfold rblk, blk_addr, blk_size in K; cbn in K; [left| right]; lia.
  - destruct RES as [-> HP']. apply implM_ret. apply evt_done.
    destruct (rt_env_heap c s s' m m' O O (map rblk O ++ rc_lb c) sp tp lo errv' Henv
                ltac:(intros b' Hb'; apply in_or_app; right; exact Hb') PRES HP' MI' ST' ERR' AUX' ESO EFA)
      as [Henv' Hfr].
    unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|]. split; [exact Henv'|].
    split; [exact Hfr|].
    split; [exact (keeps_of_rpres _ _ _ _ O ltac:(intros b' Hb'; apply in_or_app; left; exact Hb') PRES)|].
    reflexivity.
Qed.

Theorem rt_free_ok : rt_free_spec e raddr rt_env rt_frame cstk.
Proof using CE__ RN__ e E_FREE cstk CSTK_FREE.
  unfold rt_free_spec, call_contract.
  intros O1 O2 p n ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc m c s lo Henv Hpre Hlo Hsp Hfc.
  pose proof Henv as ((errv & HP & LXS & ZLS & SEW & SSP & AUX & SPB & B63 & ST & LOC & LOG & ERR & TP & MI) & _).
  set (LB' := (fst p, raddr p, n) :: (map rblk (O1 ++ O2) ++ rc_lb c)).
  assert (HP1 : RHEAP s LB' m) by (eapply RHEAP_perm; [exact HP| apply rblk_middle]).
  assert (ND : List.NoDup (map blk_id LB')) by exact (RHEAP_blocks_nodup_proof _ _ _ HP1).
  change (rt_callee_pc RCFree) with RFREE_SYM. rewrite E_FREE. unfold r_free.
  eapply implM_mono.
  { exact (rfree_spec_proof ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
             t5 t6 F fc m s LB' (fst p) (raddr p) n lo (rc_b c) errv HP1 (or_introl eq_refl) AUX SPB ST LOC
             ltac:(lia) ERR MI TP Hpre). }
  intros r s' ms1 POST.
  destruct POST as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' &
                    -> & MI' & ST' & ERR' & AUX' & PRES & EFA & ESO & HP').
  unfold LB' in PRES, HP', ND. rewrite lb_remove_head_r in PRES, HP' by exact ND.
  destruct (rt_env_heap c s s' m m' (O1 ++ (p, n) :: O2) (O1 ++ O2) (map rblk (O1 ++ O2) ++ rc_lb c) sp tp lo errv
              Henv ltac:(intros b' Hb'; apply in_or_app; right; exact Hb') PRES HP' MI' ST' ERR' AUX' ESO EFA)
    as [Henv' Hfr].
  unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|]. split; [exact Henv'|].
  split; [exact Hfr|].
  split; [exact (keeps_of_rpres _ _ _ _ (O1 ++ O2) ltac:(intros b' Hb'; apply in_or_app; left; exact Hb') PRES)|].
  exact I.
Qed.

End WithCeiling.
