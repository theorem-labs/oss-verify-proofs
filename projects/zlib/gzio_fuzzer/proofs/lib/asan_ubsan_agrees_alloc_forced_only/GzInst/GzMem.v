(* SPDX-License-Identifier: MIT *)
                                                  

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Image Ceiling
  SysStep Nodes ITree Exec.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Malloc Require Import MallocBlocks Malloc_iface CeilWin.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.MallocP Require Import RMallocRep RMallocTree RMalloc_iface RMalloc_ifaceP
  RF_malloc_spec RF_free_spec.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad Prog MI_Kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Rnd Layout Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzCallees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness HarnessPro.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt GzEnv.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].

Section WithCeiling.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

(* ------------------------------------------------------------------------- *)
(* The kit's frame, read as the instance's                                   *)
(* ------------------------------------------------------------------------- *)

Lemma gstatic_rclient : forall a, gstatic a 1 -> 0x2d000 <= a < 0x60000 /\ ~ ralloc_static a.
Proof.
  intros a H. unfold gstatic, ralloc_static, RMallocRep.RLIBC, RMallocRep.RGOT_SSP in *.
  split; [lia|]. intros [K|[K|[K|K]]]; lia.
Qed.

Lemma gkept_rclient : forall c LP sp a, (forall b, In b (cl_LB c) -> In b LP) -> gkept c sp a -> rclient_addr LP sp a.
Proof.
  intros c LP sp a Hin [H|[(b & Hb & Ha)|H]].
  - left. exact H.
  - right; right. exists b. split; [apply Hin; exact Hb| exact Ha].
  - right; left. exact (gstatic_rclient a H).
Qed.

(** After an allocator call that keeps every byte of the blocks [LP] (the caller's among them) and the rest of
    the caller's memory: [genv] for the blocks it leaves the gz layer, and the caller's frame. *)
Lemma genv_heap : forall c s s' m m' O O' LP sp tp lo,
  genv c s m O sp tp lo -> (forall b, In b (cl_LB c) -> In b LP) ->
  rheap_pres LP (bv_unsigned sp) m m' -> RHEAP (gs_p s') (oblocks O' ++ cl_LB c) m' ->
  mem_inv psegs m' -> stk psegs m' lo (bv_unsigned sp) ->
  (exists e : word, rw_cells psegs m' (errno_addr tp) [C4 e]) -> rauxv_ok m' (cl_B c) ->
  ps_so (gs_p s') = ps_so (gs_p s) -> ps_fa (gs_p s') = ps_fa (gs_p s) ->
  gs_fds s' = gs_fds s -> gs_fs s' = gs_fs s ->
  genv c s' m' O' sp tp lo /\ gframe c s s' m m' sp [].
Proof.
  intros c s s' m m' O O' LP sp tp lo E Hin PRES HP' MI' ST' ERR' AUX' ESO EFA EFD EFS.
  pose proof E as (_ & RC & _ & SPB & B62 & _ & LOSP & LOC & LOG & _ & TP & _ & GFD & SPW).
  split.
  - split; [exact HP'|]. split.
    { intros a Ha. pose proof (bv_unsigned_in_range 64 a) as R. unfold bv_modulus in R.
      assert (Hc : rclient_addr LP (bv_unsigned sp) (bv_unsigned a)).
      { right; left. unfold ralloc_static, RMallocRep.RLIBC, RMallocRep.RGOT_SSP, RCTX, RERRNO, RSSP_GUARD, RELRO_LO,
          RELRO_HI in *.
        split; [lia|]. intros [K|[K|[K|K]]]; lia. }
      destruct (PRES (bv_unsigned a) ltac:(lia) Hc) as [Ea _].
      rewrite wa_unsigned_id in Ea. rewrite Ea. apply RC. exact Ha. }
    split; [exact AUX'|]. split; [exact SPB|]. split; [exact B62|]. split; [exact ST'|]. split; [exact LOSP|].
    split; [exact LOC|]. split; [exact LOG|]. split; [exact ERR'|]. split; [exact TP|].
    split; [exact MI'| split; [exact (gfd_ok_same s s' EFD EFS GFD)| exact SPW]].
  - split; [| split; [exact ESO| split; [exact EFA| apply ghost_keep_same; assumption]]].
    intros a Ha Hk _. apply PRES; [exact Ha| exact (gkept_rclient c LP _ a Hin Hk)].
Qed.

(** The gz layer's allocations among the kept blocks are kept. *)
Lemma keeps_of_pres : forall LP sp m m' Ok, (forall b, In b (oblocks Ok) -> In b LP) ->
  rheap_pres LP sp m m' -> keeps psegs (fp_of gaddr Ok) m m'.
Proof.
  intros LP sp m m' Ok Hin PRES x Hx. apply not_outside_in in Hx as (l & h & Hlh & Hx).
  destruct (fp_of_oblocks Ok (l, h) Hlh) as (b & Hb & Eb). injection Eb as -> ->.
  pose proof (bv_unsigned_in_range 64 x) as R. unfold bv_modulus in R.
  assert (Hc : rclient_addr LP sp (bv_unsigned x)) by (right; right; exists b; split; [apply Hin; exact Hb| lia]).
  destruct (PRES (bv_unsigned x) ltac:(lia) Hc) as [E W].
  rewrite wa_unsigned_id in E, W. split; [exact E| exact W].
Qed.

Lemma bptr_eqb_refl_g : forall p : bptr, bptr_eqb p p = true.
Proof.
  intros [a z]. unfold bptr_eqb. cbn [fst snd]. rewrite (proj2 (aptr_eqb_eq a a) eq_refl), Z.eqb_refl. reflexivity.
Qed.

Lemma bptr_eqb_eq_g : forall p q : bptr, bptr_eqb p q = true -> p = q.
Proof.
  intros [a z] [b w] E. unfold bptr_eqb in E. cbn [fst snd] in E. apply andb_true_iff in E as [E1 E2].
  apply aptr_eqb_eq in E1. apply Z.eqb_eq in E2. subst. reflexivity.
Qed.

(** A block apart from every block the heap holds besides it. *)
Lemma heap_apart : forall s b LB m, RHEAP s (b :: LB) m -> forall b', In b' LB ->
  blk_addr b + blk_size b <= blk_addr b' \/ blk_addr b' + blk_size b' <= blk_addr b.
Proof.
  intros s b LB m HP b' Hb'. apply (RHEAP_blocks_disjoint_proof _ _ _ _ _ HP); [left; reflexivity| right; exact Hb'|].
  pose proof (RHEAP_blocks_nodup_proof _ _ _ HP) as ND. cbn [map] in ND. inversion ND as [|? ? NI _]; subst.
  intros E. apply NI. rewrite E. apply in_map. exact Hb'.
Qed.

(* ------------------------------------------------------------------------- *)
(* The contracts                                                             *)
(* ------------------------------------------------------------------------- *)

Context {DS IS : Type}.
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Z -> Z -> M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : DS -> M GSt Z.
Variable i_init2 : M GSt (IS + Z).
Variable i_inflate : IS -> list Z -> Z -> M GSt (IS * Z * list Z * Z * option (list Z)).
Variable i_reset : IS -> IS.
Variable i_end : IS -> M GSt Z.
Local Notation gops := (gzops strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset
                                i_end).
(** The callees' stack budgets: at least what mallocng's specs ask. *)
Variable cstk : gz_callee -> Z.
Hypothesis CSTK_MALLOC : RMALLOC_STACK <= cstk CMalloc.
Hypothesis CSTK_FREE : RFREE_STACK <= cstk CFree.

Lemma g_malloc_spec : malloc_spec psegs gops gzio_callee_pc cstk gaddr genv gframe.
Proof.
  intros O n Hn ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc m c s lo Henv Hpre Hlo Hsp Hfc.
  pose proof Henv as (HP & RC & AUX & SPB & B62 & ST & LOSP & LOC & LOG & (errv & ERR) & TP & MI & _).
  change (gzio_callee_pc CMalloc) with RMALLOC_SYM. cbn [gmalloc gzops]. unfold g_malloc.
  eapply implM_bind.
  { apply implM_lift_keep.
    exact (rmalloc_spec ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc m (gs_p s) (oblocks O ++ cl_LB c) n lo (cl_B c) errv HP AUX SPB ST LOC ltac:(lia) ERR MI TP Hpre
             ltac:(lia)). }
  intros r s' ms1 (POST & EFD & EFS).
  destruct POST as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & errv' &
                    -> & MI' & ST' & ERR' & AUX' & PRES & EFA & ESO & RES).
  destruct r as [b|]; cbv beta iota.
  - destruct RES as (A & junk & -> & RBR & HP' & CB & _). destruct RBR as (RA0 & _ & RN & RCE & RIMG).
    eapply implM_pick_z with (a := A). apply implM_ret. apply evt_done.
    destruct (genv_heap c s s' m m' O (((b, A), n) :: O) (oblocks O ++ cl_LB c) sp tp lo Henv
                ltac:(intros b' Hb'; apply in_or_app; right; exact Hb') PRES HP' MI' ST' ltac:(exists errv'; exact ERR')
                AUX' ESO EFA EFD EFS) as [Henv' Hfr].
    do 18 eexists. split; [reflexivity|]. split; [exact Hfc|]. split; [exact Henv'|]. split; [exact Hfr|].
    split; [exact (keeps_of_pres _ _ _ _ O ltac:(intros b' Hb'; apply in_or_app; left; exact Hb') PRES)|].
    destruct CB as [[CWF CBY] CWR]. cbn [cells_wf cell_wf cells_bytes cbytes cells_size csize] in CWF, CBY, CWR.
    destruct CWF as [CWF _]. rewrite app_nil_r in CBY. rewrite Nat.add_0_r, Z2Nat.id in CWR by lia.
    cbn [gaddr snd]. split; [reflexivity|]. split; [lia|]. split; [lia|]. split; [exact CWR|].
    split; [exists junk; split; [rewrite CWF; lia| exact CBY]|].
    apply Forall_forall. intros iv Hiv. destruct (fp_of_oblocks O iv Hiv) as (b' & Hb' & ->). cbn [fst snd].
    destruct (heap_apart _ (b, A, n) _ _ HP' b' ltac:(apply in_or_app; left; exact Hb')) as [K|K];
      cbn [blk_addr blk_size fst snd] in K; [left| right]; lia.
  - destruct RES as [-> HP']. apply implM_ret. apply evt_done.
    destruct (genv_heap c s s' m m' O O (oblocks O ++ cl_LB c) sp tp lo Henv
                ltac:(intros b' Hb'; apply in_or_app; right; exact Hb') PRES HP' MI' ST' ltac:(exists errv'; exact ERR')
                AUX' ESO EFA EFD EFS) as [Henv' Hfr].
    do 18 eexists. split; [reflexivity|]. split; [exact Hfc|]. split; [exact Henv'|]. split; [exact Hfr|].
    split; [exact (keeps_of_pres _ _ _ _ O ltac:(intros b' Hb'; apply in_or_app; left; exact Hb') PRES)|].
    reflexivity.
Qed.

(** [P.Drv_kit.lb_remove_head]: removing the head block, whose handle no other block has. *)
Lemma lb_remove_head_g : forall pb D n LB, List.NoDup (map blk_id ((pb, D, n) :: LB)) -> lb_remove pb ((pb, D, n) :: LB) = LB.
Proof.
  intros pb D n LB ND. cbn [map] in ND. inversion ND as [|x l NI ND']; subst. clear ND.
  unfold lb_remove. cbn. rewrite bptr_eqb_refl_g. cbn.
  induction LB as [|b LB IH]; [reflexivity|]. cbn.
  destruct (bptr_eqb (blk_id b) pb) eqn:E.
  - exfalso. apply NI. left. apply bptr_eqb_eq_g in E. exact E.
  - cbn. f_equal. apply IH; [intros Hin; apply NI; right; exact Hin| inversion ND'; assumption].
Qed.

Lemma oblocks_middle : forall O1 (p : gptr) n O2 LB,
  Permutation (oblocks (O1 ++ (p, n) :: O2) ++ LB) ((fst p, gaddr p, n) :: (oblocks (O1 ++ O2) ++ LB)).
Proof.
  intros O1 p n O2 LB. unfold oblocks. rewrite !map_app. cbn [map]. rewrite <- !app_assoc. cbn [app].
  apply Permutation_sym. apply Permutation_middle.
Qed.

Lemma g_free_spec : free_spec psegs gops gzio_callee_pc cstk gaddr genv gframe.
Proof.
  intros O1 O2 p n ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc m c s lo Henv Hpre Hlo Hsp Hfc.
  pose proof Henv as (HP & RC & AUX & SPB & B62 & ST & LOSP & LOC & LOG & (errv & ERR) & TP & MI & _).
  set (LB' := (fst p, gaddr p, n) :: (oblocks (O1 ++ O2) ++ cl_LB c)).
  assert (HP1 : RHEAP (gs_p s) LB' m) by (eapply RHEAP_perm; [exact HP| apply oblocks_middle]).
  assert (ND : List.NoDup (map blk_id LB')) by exact (RHEAP_blocks_nodup_proof _ _ _ HP1).
  change (gzio_callee_pc CFree) with RFREE_SYM. cbn [gfree gzops]. unfold g_free.
  apply implM_lift. eapply implM_mono.
  { exact (rfree_spec_proof ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc m (gs_p s) LB' (fst p) (gaddr p) n lo (cl_B c) errv HP1 (or_introl eq_refl) AUX SPB ST LOC
             ltac:(lia) ERR MI TP Hpre). }
  intros r p' ms1 POST.
  destruct POST as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' &
                    -> & MI' & ST' & ERR' & AUX' & PRES & EFA & ESO & HP').
  unfold LB' in PRES, HP', ND. rewrite lb_remove_head_g in PRES, HP' by exact ND.
  destruct (genv_heap c s (set_p p' s) m m' (O1 ++ (p, n) :: O2) (O1 ++ O2) (oblocks (O1 ++ O2) ++ cl_LB c) sp tp lo
              Henv ltac:(intros b' Hb'; apply in_or_app; right; exact Hb') PRES HP' MI' ST'
              ltac:(exists errv; exact ERR') AUX' ESO EFA eq_refl eq_refl) as [Henv' Hfr].
  do 18 eexists. split; [reflexivity|]. split; [exact Hfc|]. split; [exact Henv'|]. split; [exact Hfr|].
  split; [exact (keeps_of_pres _ _ _ _ (O1 ++ O2) ltac:(intros b' Hb'; apply in_or_app; left; exact Hb') PRES)|].
  exact I.
Qed.

Lemma g_free_null_spec : free_null_spec psegs gops gzio_callee_pc cstk gaddr genv gframe.
Proof.
  intros O ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc m c s lo Henv Hpre Hlo Hsp Hfc.
  change (gzio_callee_pc CFree) with RFREE_SYM. cbn [gfree gzops]. unfold g_free.
  apply implM_ret. eapply evt_mono; [exact (rfree_null_spec ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3
                                                s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m Hpre)|].
  intros ms' ->. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|]. split; [exact Henv|].
  split; [exact (g_frame_refl c s m sp [])|]. split; [apply keeps_refl| exact I].
Qed.

Lemma map_byte_of_id : forall bs, Forall (fun c => 0 <= c < 256) bs -> map byte_of bs = bs.
Proof.
  induction bs as [|b bs IH]; intros H; [reflexivity|]. inversion H as [|? ? Hb Hbs]; subst.
  cbn [map]. unfold byte_of. rewrite Z.mod_small by lia. f_equal. exact (IH Hbs).
Qed.

Lemma g_fresh_spec : gfresh_spec psegs gops gaddr.
Proof.
  intros p n s Q ms bs _ Hn Hb HQ. cbn [gfresh gzops]. unfold g_fresh.
  apply (implM_pick psegs n (fun bs0 => mret (map byte_of bs0)) s Q ms bs).
  rewrite fit_id by (unfold zlen in Hn; lia). rewrite map_byte_of_id by exact Hb.
  apply implM_ret. apply evt_done. exact HQ.
Qed.

(* ------------------------------------------------------------------------- *)
(* Stack cells                                                               *)
(* ------------------------------------------------------------------------- *)

Lemma vla_bytes_length : forall v J, length (vla_bytes v J) = length (vla_bytes v []).
Proof. intros v J. unfold vla_bytes. rewrite !length_app, !length_firstn, !length_app, !repeat_length. lia. Qed.

(** A cell is the cell of what follows its copy. *)
Lemma vla_bytes_skipn : forall v J, vla_bytes v (skipn (length (v_copy v)) (vla_bytes v J)) = vla_bytes v J.
Proof.
  intros v J. unfold vla_bytes.
  set (c := length (v_copy v)). set (n := Z.to_nat (v_size v - 1)). set (T := if 1 <=? v_size v then [0] else []).
  destruct (Nat.le_gt_cases c n) as [Hc|Hc].
  - rewrite (firstn_app n (v_copy v) (J ++ repeat 0 n)). fold c. rewrite (firstn_all2 (v_copy v)) by lia.
    rewrite <- app_assoc, skipn_app. fold c. rewrite skipn_all2 by lia. rewrite Nat.sub_diag, skipn_O. cbn [app].
    rewrite (firstn_app n (v_copy v)). fold c. rewrite (firstn_all2 (v_copy v)) by lia.
    assert (Ef : firstn (n - c) ((firstn (n - c) (J ++ repeat 0 n) ++ T) ++ repeat 0 n) = firstn (n - c) (J ++ repeat 0 n)).
    { rewrite <- app_assoc, firstn_app, firstn_firstn, length_firstn, length_app, repeat_length.
      replace (Init.Nat.min (n - c) (n - c)) with (n - c)%nat by lia.
      replace (n - c - Init.Nat.min (n - c) (length J + n))%nat with 0%nat by lia. cbn [firstn]. apply app_nil_r. }
    rewrite Ef, <- app_assoc. reflexivity.
  - rewrite !(firstn_app n (v_copy v)). fold c. replace (n - c)%nat with 0%nat by lia. cbn [firstn].
    rewrite !app_nil_r. reflexivity.
Qed.

Lemma cell_okb_vla : forall v J, Forall (fun c => 0 <= c < 256) (vla_bytes v J) -> cell_okb v (vla_bytes v J) = true.
Proof.
  intros v J Hb. unfold cell_okb.
  destruct (list_eq_dec Z.eq_dec (vla_bytes v J) (vla_bytes v (skipn (length (v_copy v)) (vla_bytes v J)))) as [_|NE].
  - apply forallb_forall. intros x Hx. rewrite Forall_forall in Hb. specialize (Hb x Hx).
    unfold is_byte. apply andb_true_iff. split; [apply Z.leb_le| apply Z.ltb_lt]; lia.
  - exfalso. apply NE. symmetry. apply vla_bytes_skipn.
Qed.

Variable out : list Z -> M GSt unit.
Local Notation hops := (hzops out).

(** HarnessTop's [VLA_OPEN]. *)
Lemma g_vla_open_spec : forall B i (k : list Z -> M GSt B) s Q ms A bs,
  bytes_at psegs (ms_mem ms) A (gz_bytes bs) -> vla_ok i bs -> implM psegs (k bs) s Q ms ->
  implM psegs (gbind gops (h_vla_open hops i) k) s Q ms.
Proof.
  intros B i k s Q ms A bs _ Hv Hk. cbn [gbind gzops h_vla_open hzops]. unfold g_vla_open.
  destruct i as [v|v|sz]; cbn [vla_ok] in Hv; destruct Hv as [Hv Hb].
  - eapply implM_bind with (Q1 := fun r s' ms' => r = bs /\ s' = s /\ ms' = ms).
    + apply (implM_pick psegs _ (fun J => mret (if cell_okb v J then J else vla_bytes v [])) s _ ms bs).
      destruct Hv as (J & ->). rewrite fit_id by (rewrite (vla_bytes_length v J); lia). cbv beta.
      rewrite cell_okb_vla by exact Hb. apply implM_ret. apply evt_done. split; [reflexivity| split; reflexivity].
    + intros r s' ms' (-> & -> & ->). exact Hk.
  - subst bs. exact Hk.
  - eapply implM_bind with (Q1 := fun r s' ms' => r = bs /\ s' = s /\ ms' = ms).
    + apply (implM_pick psegs sz (fun J => mret (map byte_of J)) s _ ms bs).
      rewrite fit_id by (unfold zlen in Hv; lia). rewrite map_byte_of_id by exact Hb.
      apply implM_ret. apply evt_done. split; [reflexivity| split; reflexivity].
    + intros r s' ms' (-> & -> & ->). exact Hk.
Qed.

(** HarnessTop's [VLA_CLOSE]. *)
Lemma g_vla_close_spec : forall B (k : unit -> M GSt B) s Q ms,
  implM psegs (k tt) s Q ms -> implM psegs (gbind gops (h_vla_close hops) k) s Q ms.
Proof. intros B k s Q ms H. exact H. Qed.

End WithCeiling.
