(* SPDX-License-Identifier: MIT *)

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.ImgOS Require ReproOSegs.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Image Ceiling
  SysStep Nodes ITree Exec Decode Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.MallocP Require Import RMallocRep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Rnd Layout Z_drep Z_dview F_fwritex.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzRel GzContracts GzCallees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzP Require Import GzCall GzLibP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzR Require Import GzReadCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzH Require Import GzioNodes GzioHarness MuslSys MuslSeal HarnessPro.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzInst Require Import GzSt GzEnv GzGhost GzBrLib GzReadEofM.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Import Src_zlib_gzio_fuzzer_repro.
Import ListNotations.
Import ITree.Exc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_GzBridgesF () := KReplay.lz_vm "##1yI47Corelib7Numbers7BinNums1Z00!sD,4Init9Datatypes4bool!sF45Logic2or!s@;eq00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only2Gz6GzDefs7GZ_READ!s~s8GZ_WRITE!t#s9GZ_APPENDC46Stdlib5Lists4List2In!t?l5GzLib8gz_oflag!s~i3GzH7MuslSys:open_wordsC!x_78eq_ind_rK!y_A1K!y_;2K!z_?!sD>8positive!sKI3!tp=list!skI1!skB!u]=!s@:eq!sz?!vY$2".
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(* ------------------------------------------------------------------------- *)
(* Reading a wrapper's machine spec                                          *)
(* ------------------------------------------------------------------------- *)

(** The C value [dec_rz] reads, as [dec_plain]'s answer. *)
Definition sret_z (a : sret) : Z := match a with SErr e => - e | SVal v => v end.

(** The answers a [dec_plain zero_ok] decoder gives: an errno, or 0. *)
Definition sret_ok (a : sret) : Prop := match a with SErr e => 1 <= e <= 4095 | SVal v => v = 0 end.

Lemma sret_ok_of : forall rsp a, dec_plain zero_ok rsp = Some a -> sret_ok a.
Proof.
  intros rsp a H. pose proof (dec_plain_Some _ _ _ H) as K. destruct a as [e|v]; cbn [sret_ok] in K |- *.
  - exact (proj2 K).
  - destruct K as (_ & K & _). unfold zero_ok in K. apply Z.eqb_eq in K. exact K.
Qed.

Lemma dec_rz_plain : forall ok rsp v, dec_rz ok rsp = Some v -> exists a, dec_plain ok rsp = Some a /\ v = sret_z a.
Proof.
  intros ok [r ws zs us cs ci] v H. unfold dec_rz in H. unfold dec_plain.
  destruct ws; [|discriminate]. destruct zs; [|discriminate]. destruct us; [|discriminate].
  destruct cs; [|discriminate]. destruct ci; [|discriminate].
  destruct (errno_of r) as [e|]; [injection H as <-; eexists; split; reflexivity|].
  destruct (ok (bv_unsigned r)); [injection H as <-; eexists; split; reflexivity| discriminate].
Qed.

Section WithCeiling.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

(* ------------------------------------------------------------------------- *)
(* close                                                                     *)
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

(** The ghost after a close that answered [v]. *)
Definition close_after (fd v : Z) (s : GSt) : GSt :=
  if v =? 0 then close_ghost (if fd =? -1 then 2 ^ 32 - 1 else fd) s else s.

Lemma close_after_p : forall fd v s, gs_p (close_after fd v s) = gs_p s.
Proof. intros fd v s. unfold close_after. destruct (v =? 0); reflexivity. Qed.

Lemma close_after_keep : forall fd v s, ghost_keep s (close_after fd v s).
Proof. intros fd v s. unfold close_after. destruct (v =? 0); [apply ghost_keep_close| apply ghost_keep_refl]. Qed.

(** musl's close at fd -1 or a real fd: the machine's answer, decoded the model's way, and the ghost after it. *)
Lemma close_core : forall (fd : Z) (k : Z -> M GSt (Z + Z)%type) s Q
    ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m errv lo,
  (fd = -1 \/ 3 <= fd < 2 ^ 32) ->
  stk psegs m lo (bv_unsigned sp) -> rw_cells psegs m (errno_addr tp) [C4 errv] -> mem_inv psegs m ->
  lo <= bv_unsigned sp - 32 ->
  errno_addr tp + 4 <= bv_unsigned sp - 32 -> 164 <= bv_unsigned tp ->
  (forall a ms1, sret_ok a -> close_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m a ms1 ->
     implM psegs (k (sret_z a)) (close_after fd (sret_z a) s) Q ms1) ->
  implM psegs (mbind (g_sys_close fd) k) s Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz fd) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz close_entry) fc None m (seg_rom psegs)).
Proof.
  intros fd k s Q ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    errv lo Hfd ST ERR MI LO SEP TP K.
  assert (MSPEC : impl psegs (at_node psegs)
                    (enode (if fd =? -1 then NCloseNeg else NClose fd) dec_close)
                    (epost (close_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m))
                    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz fd) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                             t3 t4 t5 t6) F (wz close_entry) fc None m (seg_rom psegs))).
  { destruct Hfd as [-> | Hfd].
    - exact (close_neg_spec ra sp gp tp t0 t1 t2 s0 s1 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6 F fc m errv lo ST ERR MI eq_refl LO (or_introl SEP) TP).
    - replace (fd =? -1) with false by (symmetry; apply Z.eqb_neq; lia).
      exact (close_spec ra sp gp tp t0 t1 t2 s0 s1 (wz fd) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6 F fc m fd errv lo ST ERR MI eq_refl Hfd LO (or_introl SEP) TP). }
  unfold g_sys_close. cbv zeta.
  assert (G : (fd =? -1) || fd_rangeb fd = true).
  { unfold fd_rangeb. destruct Hfd as [-> | H]; [reflexivity|].
    apply orb_true_iff. right. apply andb_true_iff. split; [apply Z.leb_le| apply Z.ltb_lt]; lia. }
  rewrite G. cbv iota.
  apply implM_bind with
    (Q1 := fun v st ms2 => exists a, v = sret_z a /\ st = close_after fd (sret_z a) s /\ sret_ok a
             /\ close_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m a ms2).
  2:{ intros v st ms2 (a & -> & -> & OK & POST). exact (K a ms2 OK POST). }
  apply implM_bind with
    (Q1 := fun v st ms1 => st = s /\ exists a, v = sret_z a /\ sret_ok a
             /\ close_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m a ms1).
  - apply implM_sys. eapply evt_mono; [exact (impl_enode_inv _ _ _ _ MSPEC)|]. intros ms1 [Hat Hk].
    split; [exact Hat|]. intros rsp v Hd. destruct (dec_rz_plain _ _ _ Hd) as (a & Ea & ->).
    eapply evt_mono; [exact (Hk rsp a Ea)|]. intros ms' Hp. split; [reflexivity|]. exists a.
    split; [reflexivity|]. split; [exact (sret_ok_of rsp a Ea)| exact Hp].
  - intros v st ms1 (-> & a & -> & OK & POST). unfold close_after. destruct (sret_z a =? 0) eqn:E0.
    + apply implM_bind with
        (Q1 := fun _ st2 ms2 => st2 = close_ghost (if fd =? -1 then 2 ^ 32 - 1 else fd) s /\ ms2 = ms1).
      * apply implM_upd. apply evt_done. split; reflexivity.
      * intros [] st2 ms2 [-> ->]. apply implM_ret. apply evt_done. exists a.
        split; [reflexivity|]. split; [rewrite E0; reflexivity|]. split; [exact OK| exact POST].
    + apply implM_ret. apply evt_done. exists a. split; [reflexivity|]. split; [rewrite E0; reflexivity|].
      split; [exact OK| exact POST].
Qed.

(** What c_close returns for close's answer [a], with errno's EINTR read as success. *)
Lemma close_res : forall a, sret_ok a ->
  (if sys_failed (if sret_z a =? - EINTR then 0 else sret_z a)
   then inr (- (if sret_z a =? - EINTR then 0 else sret_z a)) else inl (if sret_z a =? - EINTR then 0 else sret_z a))
  = (match a with SErr e => if e =? EINTR then inl 0 else inr e | SVal _ => inl 0 end : (Z + Z)%type)
  /\ close_ret a = (match a with SErr e => if e =? EINTR then wz 0 else wz (-1) | SVal _ => wz 0 end).
Proof.
  intros [e|v] Hok; cbn [sret_z sret_ok close_ret] in *; [| subst v; split; reflexivity].
  split; [| reflexivity].
  destruct (Z.eqb_spec e EINTR) as [-> | Hne].
  - rewrite !Z.eqb_refl. reflexivity.
  - replace (- e =? - EINTR) with false by (symmetry; apply Z.eqb_neq; lia).
    replace (e =? EINTR) with false by (symmetry; apply Z.eqb_neq; exact Hne).
    replace (sys_failed (- e)) with true
      by (unfold sys_failed; symmetry; apply andb_true_iff; split; [apply Z.leb_le| apply Z.ltb_lt]; lia).
    rewrite Z.opp_involutive. reflexivity.
Qed.

(** The close's post as a gz call's: [genv] and [gframe] again, the gz layer's allocations kept. *)
Lemma close_gz_post : forall {A} (r : A) (O : list (gptr * Z)) (X K : list (Z * Z)) (O' : A -> list (gptr * Z))
    (R : A -> GSt -> mem -> word -> Prop) c s s' m lo fd v a
    ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv ms1,
  genv c s m O sp tp lo -> lo <= bv_unsigned sp - 32 -> frm0 fc -> X = [] -> O' r = O ->
  (K = [] \/ K = fp_of gaddr O) ->
  s' = close_after fd v s ->
  close_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m a ms1 ->
  (forall m', R r s' m' (close_ret a)) ->
  gz_post psegs genv gframe ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R r s' ms1.
Proof.
  intros A r O X K O' R c s s' m lo fd v a ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv ms1
    Henv Hlo Hfc -> HO HK -> POST HR.
  destruct POST as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' &
                    -> & MU & WM & MI' & ST' & ERR').
  destruct (genv_sys c s (close_after fd v s) m m' O sp tp lo 32 Henv Hlo ltac:(lia) MU WM MI' ST'
              ltac:(eexists; exact ERR') (close_after_p fd v s) (close_after_keep fd v s)) as [Henv' Hfr].
  do 18 eexists. split; [reflexivity|]. split; [exact Hfc|]. split; [rewrite HO; exact Henv'|].
  split; [exact Hfr|]. split; [| apply HR].
  destruct HK as [-> | ->]; [apply keeps_nil| exact (keeps_sys c s m m' O sp tp lo 32 Henv Hlo MU WM)].
Qed.

(** The stack budget of close's callers: musl's close and its __syscall_ret take 32 bytes. *)
Variable cstk : gz_callee -> Z.
Hypothesis CSTK_CLOSE : 32 <= cstk CClose.

(** [GzH.HarnessTop]'s [CLOSE]: close(fd) of what mkstemp returned. *)
Lemma br_CLOSE : forall (O : list (gptr * Z)) (fd : Z), (fd = -1 \/ 3 <= fd <= 4096) ->
  call_contract psegs genv gframe close_entry 32 O (c_close gops fd) [] [] (fun _ => O)
    (fun _ _ _ _ a0 _ _ _ _ _ _ _ => a0 = gzw fd) (fun _ _ _ _ => True).
Proof.
  intros O fd Hfd ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc m c s lo Henv Hpre Hlo Hsp Hfc. subst a0. rewrite gzw_wz.
  pose proof Henv as (HP & RC & AUX & SPB & B62 & ST & LOSP & LOC & LOG & (errv & ERR) & TP & MI & _).
  destruct (genv_errno c s m O sp tp lo Henv) as [TPv TP164].
  unfold c_close. cbn [gsys_close gbind gret gzops].
  apply (close_core fd _ s _ ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m errv lo); [lia | exact ST | exact ERR | exact MI | lia | rewrite TPv; unfold RERRNO, GLOBALS_TOP in *; lia
                            | exact TP164 |].
  intros a ms1 OK POST. cbv beta zeta. apply implM_ret. apply evt_done.
  apply (close_gz_post _ O [] [] (fun _ => O) _ c s _ m lo fd (sret_z a) a ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
           s10 s11 F fc errv ms1 Henv Hlo Hfc eq_refl eq_refl (or_introl eq_refl) eq_refl POST).
  intros m'. exact I.
Qed.

(** [GzR.GzReadCalls.close_rd_spec]: the read handle's close, 0 or -1 (an fd below 3 is munr in the model). *)
Lemma br_close_rd : close_rd_spec psegs gops (cstk CClose) gaddr genv gframe rd_eof.
Proof.
  intros O fd Hfd0 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc m c s lo Henv [_ Ha0] Hlo Hsp Hfc. subst a0.
  destruct (Z_lt_le_dec fd 3) as [Hlt | Hfd].
  { unfold c_close. cbn [gsys_close gbind gret gzops]. unfold g_sys_close. cbv zeta.
    replace ((fd =? -1) || fd_rangeb fd) with false
      by (unfold fd_rangeb; symmetry; apply orb_false_iff; split; [apply Z.eqb_neq; lia|];
          apply andb_false_iff; left; apply Z.leb_gt; lia).
    apply implM_bind with (Q1 := fun _ _ _ => False); [apply implM_unr| intros _ _ _ []]. }
  pose proof Henv as (HP & RC & AUX & SPB & B62 & ST & LOSP & LOC & LOG & (errv & ERR) & TP & MI & _).
  destruct (genv_errno c s m O sp tp lo Henv) as [TPv TP164].
  assert (Hlo32 : lo <= bv_unsigned sp - 32) by lia.
  change GZC_CLOSE with close_entry.
  unfold c_close. cbn [gsys_close gbind gret gzops].
  apply (close_core fd _ s _ ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m errv lo); [lia | exact ST | exact ERR | exact MI | exact Hlo32
                            | rewrite TPv; unfold RERRNO, GLOBALS_TOP in *; lia | exact TP164 |].
  intros a ms1 OK POST. cbv beta zeta. apply implM_ret. apply evt_done.
  apply (close_gz_post _ O [] (fp_of gaddr O) (fun _ => O) _ c s _ m lo fd (sret_z a) a ra sp gp tp s0 s1 s2 s3 s4
           s5 s6 s7 s8 s9 s10 s11 F fc errv ms1 Henv Hlo32 Hfc eq_refl eq_refl (or_intror eq_refl) eq_refl POST).
  intros m'. destruct (close_res a OK) as [E1 E2]. rewrite E1, E2.
  destruct a as [e|v]; [destruct (e =? EINTR)|]; first [split; reflexivity | rewrite gzw_wz; reflexivity].
Qed.

(* ------------------------------------------------------------------------- *)
(* The sealed mkstemp                                                        *)
(* ------------------------------------------------------------------------- *)

(** A node and a continuation: the node at the call's syscall, the continuation's [impl] on each decoded answer. *)
Lemma impl_ebind_enode_inv : forall {A B} n (pl : resp -> option A) (f : A -> itree node (exc B))
    (Q : B -> machine_state -> Prop) ms,
  impl psegs (at_node psegs) (ebind (enode n pl) f) (epost Q) ms ->
  evt psegs (fun ms1 => at_node psegs n ms1 /\
               forall rsp a, pl rsp = Some a -> impl psegs (at_node psegs) (f a) (epost Q) (nret ms1 rsp)) ms.
Proof.
  intros A B n pl f Q ms H. cbn [impl ebind bind enode] in H. eapply evt_mono; [exact H|]. intros ms1 [Hat Hk].
  split; [exact Hat|]. intros rsp a E. specialize (Hk rsp). rewrite E in Hk. exact Hk.
Qed.

Lemma dec_open_g_Some : forall fds ok rsp v, dec_open_g fds ok rsp = Some v ->
  dec_rz fd_ok rsp = Some v
  /\ (v < 0 \/ (v = bv_unsigned (alloc_fd fds) /\ ok = true /\ fd_lookup fds (alloc_fd fds) = None)).
Proof.
  intros fds ok rsp v H. unfold dec_open_g in H. destruct (dec_rz fd_ok rsp) as [v'|]; [|discriminate].
  destruct (v' <? 0) eqn:Hn; cbv iota in H.
  - injection H as <-. split; [reflexivity| left; apply Z.ltb_lt; exact Hn].
  - destruct ok; cbn [andb] in H; [|discriminate].
    destruct (Z.eqb_spec v' (bv_unsigned (alloc_fd fds))) as [Ev|_]; cbn [andb] in H; [|discriminate].
    destruct (fd_lookup fds (alloc_fd fds)); [discriminate|]. injection H as <-.
    split; [reflexivity| right; split; [exact Ev| split; reflexivity]].
Qed.

(** errno, the stack guard and its GOT slot, from mallocng's globals. *)
Lemma genv_ssp : forall c s m O sp tp lo, genv c s m O sp tp lo ->
  rw_cells psegs m got_ssp [C8 (wz ssp_guard)] /\ exists canary, rw_cells psegs m ssp_guard [C8 canary].
Proof.
  intros c s m O sp tp lo ((st & LB0 & _ & _ & REP & _) & _).
  destruct REP as (_ & _ & GLOB & _). destruct GLOB as (_ & _ & _ & GOT & SSP).
  split; [exact GOT| eexists; exact SSP].
Qed.

(** [GzEnv.genv_sys] for a callee that also writes [A, A + n) of the caller's frame, which the caller hands it
    inside [XB, XE). *)
Lemma genv_sys_client : forall c s s' m m' O sp tp lo k A n XB XE,
  genv c s m O sp tp lo -> lo <= bv_unsigned sp - k -> 0 <= k ->
  bv_unsigned sp <= A -> 0 <= n -> A + n <= cl_B c -> XB <= A -> A + n <= XE ->
  munch [(bv_unsigned sp - k, bv_unsigned sp); (A, A + n); (errno_addr tp, errno_addr tp + 4)] m m' ->
  wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo (bv_unsigned sp) ->
  (exists e : word, rw_cells psegs m' (errno_addr tp) [C4 e]) ->
  gs_p s' = gs_p s -> ghost_keep s s' ->
  genv c s' m' O sp tp lo /\ gframe c s s' m m' sp [(XB, XE)].
Proof.
  intros c s s' m m' O sp tp lo k A n XB XE E Hk Hk0 HA Hn HB HX1 HX2 MU WM MI' ST' ERR' Ep G.
  pose proof E as (_ & _ & _ & SPB & _ & _ & LOSP & LOC & LOG & _ & TP & _).
  destruct (genv_errno c s m O sp tp lo E) as [TPv _].
  split.
  - eapply genv_munch_e; [exact E| exact MU| exact WM| exact MI'| | | exact ST'| lia| lia| exact ERR'| exact Ep| exact G].
    + constructor; [left; cbn [fst]; lia|]. constructor; [left; cbn [fst]; lia|]. constructor; [| constructor].
      right; left. cbn [fst snd]. rewrite TPv. unfold RERRNO, RMallocRep.RLIBC, RCTX, RSSP_GUARD, RMallocRep.RGOT_SSP.
      lia.
    + intros a Ha. cbn [outside]. rewrite TPv.
      unfold RAUXV_CELL, RELRO_LO, RELRO_HI, RERRNO, GLOBALS_TOP in *. repeat split; lia.
  - split; [| split; [rewrite Ep; reflexivity| split; [rewrite Ep; reflexivity| exact G]]].
    intros a Ha Hk' Hout. split; [| apply WM]. apply MU. rewrite wa_unsigned by lia. cbn [outside] in Hout |- *.
    rewrite TPv. split; [| split; [| split; [| exact I]]].
    + intros [H1 H2]. pose proof (gkept_below c s m O sp tp lo a E Hk' H2). lia.
    + intros [H1 H2]. apply (proj1 Hout). lia.
    + intros [H1 H2]. destruct Hk' as [Hk'|[(b & Hb & Hab)|Hs]].
      * unfold RERRNO, GLOBALS_TOP in *. lia.
      * destruct (genv_block c s m O sp tp lo b E ltac:(apply in_or_app; right; exact Hb)) as (_ & _ & K & K2).
        unfold RERRNO, GLOBALS_TOP in *. lia.
      * unfold gstatic in Hs. lia.
Qed.

(** The template's pieces: "gzio.", the six X's mkstemp seals, the NUL. *)
Definition TPL_PRE : list Z := [103; 122; 105; 111; 46].

Lemma tpl0_bytes : gz_bytes TPL0 = gz_bytes TPL_PRE ++ XS ++ [Z_to_bv 8 0].
Proof. reflexivity. Qed.

Lemma gzio_name_bytes : bytes_of GZIO_NAME = gz_bytes TPL_PRE ++ SEAL.
Proof. reflexivity. Qed.

Lemma gzio_name0_bytes : gz_bytes (GZIO_NAME ++ [0]) = gz_bytes TPL_PRE ++ SEAL ++ [Z_to_bv 8 0].
Proof. reflexivity. Qed.

(** mkstemp's post as the harness's: genv and gframe (the caller's template is the one client interval it
    writes), the C result, and the sealed name in the template cell. *)
Lemma mkstemp_gz_post : forall c s s' m lo T v ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv ms1,
  genv c s m [] sp tp lo -> lo <= bv_unsigned sp - 112 -> frm0 fc -> bv_unsigned sp <= T -> T + 12 <= cl_B c ->
  rw_cells psegs m T [CB 5 (gz_bytes TPL_PRE)] -> rw_cells psegs m (T + 11) [CB 1 [Z_to_bv 8 0]] ->
  gs_p s' = gs_p s -> ghost_keep s s' ->
  mkstemp_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo (T + 5) m v ms1 ->
  gz_post psegs genv gframe ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [(T, T + 12)] []
    (fun _ : Z + Z => [])
    (fun r _ m' a0' =>
       a0' = gzw (match r with inl fd => fd | inr _ => -1 end)
       /\ match r with inl fd => 3 <= fd <= 4096 | inr _ => True end
       /\ rw_cells psegs m' T [CB 12 (gz_bytes (GZIO_NAME ++ [0]))])
    (if sys_failed v then inr (- v) else inl v) s' ms1.
Proof.
  intros c s s' m lo T v ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv ms1
    Henv Hlo Hfc SPT TB PRE NUL Hp Hg POST.
  destruct POST as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' &
                    -> & MU & WM & MI' & ST' & ERR' & SEALC & RANGE).
  destruct (genv_errno c s m [] sp tp lo Henv) as [TPv _].
  pose proof Henv as (_ & _ & _ & _ & _ & _ & LOSP & LOC & LOG & _).
  destruct (genv_sys_client c s s' m m' [] sp tp lo 112 (T + 5) 6 T (T + 12) Henv Hlo ltac:(lia) ltac:(lia) ltac:(lia)
              ltac:(lia) ltac:(lia) ltac:(lia) MU WM MI' ST' ltac:(eexists; exact ERR') Hp Hg) as [Henv' Hfr].
  assert (OUTF : forall a, (a < T + 5 \/ T + 11 <= a) -> bv_unsigned sp <= a ->
            outside [(bv_unsigned sp - 112, bv_unsigned sp); (T + 5, T + 5 + 6); (errno_addr tp, errno_addr tp + 4)] a).
  { intros a Ha Hs. cbn [outside]. rewrite TPv. unfold RERRNO, GLOBALS_TOP in *. repeat split; lia. }
  assert (PRE' : rw_cells psegs m' T [CB 5 (gz_bytes TPL_PRE)]).
  { apply (rw_cells_agree_munch m m' T _ _ PRE MU WM). intros a Ha. cbn in Ha. apply OUTF; lia. }
  assert (NUL' : rw_cells psegs m' (T + 11) [CB 1 [Z_to_bv 8 0]]).
  { apply (rw_cells_agree_munch m m' (T + 11) _ _ NUL MU WM). intros a Ha. cbn in Ha. apply OUTF; lia. }
  do 18 eexists. split; [reflexivity|]. split; [exact Hfc|]. split; [exact Henv'|]. split; [exact Hfr|].
  split; [apply keeps_nil|].
  split; [| split].
  - destruct RANGE as [R | R].
    + replace (sys_failed v) with false
        by (unfold sys_failed; symmetry; apply andb_false_iff; right; apply Z.ltb_ge; lia).
      unfold cret. replace (v <? 0) with false by (symmetry; apply Z.ltb_ge; lia). symmetry. apply gzw_wz.
    + replace (sys_failed v) with true
        by (unfold sys_failed; symmetry; apply andb_true_iff; split; [apply Z.leb_le| apply Z.ltb_lt]; lia).
      unfold cret. replace (v <? 0) with true by (symmetry; apply Z.ltb_lt; lia). symmetry. apply gzw_wz.
  - destruct RANGE as [R | R].
    + replace (sys_failed v) with false
        by (unfold sys_failed; symmetry; apply andb_false_iff; right; apply Z.ltb_ge; lia). exact R.
    + replace (sys_failed v) with true
        by (unfold sys_failed; symmetry; apply andb_true_iff; split; [apply Z.leb_le| apply Z.ltb_lt]; lia). exact I.
  - rewrite gzio_name0_bytes.
    assert (ALL : rw_cells psegs m' T ([CB 5 (gz_bytes TPL_PRE)] ++ [CB 6 SEAL] ++ [CB 1 [Z_to_bv 8 0]])).
    { apply rw_cells_app. split; [exact PRE'|]. apply rw_cells_app. cbn [cells_size csize].
      replace (T + Z.of_nat (5 + 0)) with (T + 5) by lia.
      split; [exact SEALC|]. replace (T + 5 + Z.of_nat (6 + 0)) with (T + 11) by lia. exact NUL'. }
    apply (rw_cells_merge psegs m' T [] ([CB 5 (gz_bytes TPL_PRE)] ++ [CB 6 SEAL] ++ [CB 1 [Z_to_bv 8 0]]) [])
      in ALL.
    exact ALL.
Qed.

Hypothesis CSTK_OPEN : 112 <= cstk COpen.

(** [GzH.HarnessTop]'s [MKSTEMP]: the sealed mkstemp on the template "gzio.XXXXXX" in the caller's frame: the fd
    (3..4096) or -1, and "gzio.aef000" in the template. *)
Lemma br_MKSTEMP : forall (T : Z) (slack : list byte),
  call_contract psegs genv gframe mkstemp_entry 112 [] (c_open gops GZIO_NAME MKSTEMP_FLAGS MKSTEMP_MODE)
    [(T, T + 12)] [] (fun _ => [])
    (fun c s m sp a0 _ _ _ _ _ _ _ =>
       a0 = wz T /\ gclient c s sp T 12 /\ bv_unsigned sp <= T
       /\ rw_cells psegs m T [CB 12 (gz_bytes TPL0)]
       /\ bytes_at psegs m (T + 12) slack /\ ((- (T + 12)) mod 8 <= Z.of_nat (length slack))%Z)
    (fun r _ m' a0' =>
       a0' = gzw (match r with inl fd => fd | inr _ => -1 end)
       /\ match r with inl fd => 3 <= fd <= 4096 | inr _ => True end
       /\ rw_cells psegs m' T [CB 12 (gz_bytes (GZIO_NAME ++ [0]))]).
Proof.
  intros T slack ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc m c s lo Henv (Ha0 & CL & SPT & TPL & SLK & PAD) Hlo Hsp Hfc. subst a0.
  pose proof Henv as (HP & RC & AUX & SPB & B62 & ST & LOSP & LOC & LOG & (errv & ERR) & TP & MI & _).
  destruct (genv_errno c s m [] sp tp lo Henv) as [TPv TP164].
  destruct (genv_ssp c s m [] sp tp lo Henv) as [GOT (canary & SSP)].
  pose proof TPL as [TPLc _]. pose proof (cells_at_bound _ _ _ _ TPLc) as TB0. cbn [cells_size csize] in TB0.
  assert (TB : T + 12 <= cl_B c).
  { destruct CL as [[_ H] | [(b & Hb & H1 & H2) | Hs]]; [exact H| |].
    - destruct (genv_block c s m [] sp tp lo b Henv ltac:(apply in_or_app; right; exact Hb)) as (_ & K0 & K & _).
      lia.
    - unfold gstatic, GLOBALS_TOP in *. lia. }
  (* the template's three pieces *)
  rewrite tpl0_bytes in TPL.
  apply (rw_cells_split_CB psegs m T [] 12 _ [] [5; 6; 1]%nat) in TPL; [| reflexivity].
  change (mk_CB_cells [5; 6; 1]%nat (gz_bytes TPL_PRE ++ XS ++ [Z_to_bv 8 0]))
    with [CB 5 (gz_bytes TPL_PRE); CB 6 XS; CB 1 [Z_to_bv 8 0]] in TPL.
  cbn [app] in TPL.
  apply (rw_cells_app psegs m T [CB 5 (gz_bytes TPL_PRE)] [CB 6 XS; CB 1 [Z_to_bv 8 0]]) in TPL as [PRE5 REST].
  apply (rw_cells_app psegs m _ [CB 6 XS] [CB 1 [Z_to_bv 8 0]]) in REST as [XS6 NUL1].
  cbn [cells_size csize] in XS6, NUL1.
  replace (T + Z.of_nat (5 + 0)) with (T + 5) in XS6, NUL1 by lia.
  replace (T + 5 + Z.of_nat (6 + 0)) with (T + 11) in NUL1 by lia.
  assert (PREB : bytes_at psegs m (bv_unsigned (wz T)) (gz_bytes TPL_PRE)).
  { rewrite unsigned_lit by lia. destruct PRE5 as [[_ B] _]. cbn [cells_bytes cbytes] in B.
    rewrite app_nil_r in B. exact B. }
  assert (NULB : bytes_at psegs m (T + 5 + 6) [Z_to_bv 8 0]).
  { replace (T + 5 + 6) with (T + 11) by lia. destruct NUL1 as [[_ B] _]. cbn [cells_bytes cbytes] in B. exact B. }
  assert (SLKB : bytes_at psegs m (T + 5 + 7) slack) by (replace (T + 5 + 7) with (T + 12) by lia; exact SLK).
  assert (MSPEC := mkstemp_spec ra sp gp tp t0 t1 t2 s0 s1 (wz T) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                     t3 t4 t5 t6 F fc m (gz_bytes TPL_PRE) slack (T + 5) errv canary lo ST PREB
                     ltac:(rewrite unsigned_lit by lia; reflexivity) XS6 NULB SLKB
                     ltac:(vm_compute; intros [H|[H|[H|[H|[H|[]]]]]]; inversion H)
                     ltac:(vm_compute; intros [H|[H|[H|[H|[H|[]]]]]]; inversion H)
                     ltac:(replace (T + 5 + 7) with (T + 12) by lia; exact PAD)
                     ltac:(reflexivity) ERR GOT SSP MI Hlo ltac:(rewrite unsigned_lit by lia; exact SPT)
                     ltac:(rewrite TPv; unfold RERRNO, GLOBALS_TOP in *; lia)
                     ltac:(unfold ssp_guard, GLOBALS_TOP in *; lia)
                     ltac:(rewrite TPv; unfold RERRNO, ssp_guard; lia)
                     ltac:(rewrite TPv; unfold RERRNO, got_ssp; lia) TP164).
  unfold open_tree in MSPEC. rewrite <- gzio_name_bytes in MSPEC.
  replace (Z.lor 577 32768) with (Z.lor MKSTEMP_FLAGS O_LARGEFILE) in MSPEC by reflexivity.
  change (wz 0x23b2c) with (wz mkstemp_entry) in MSPEC.
  (* the model *)
  unfold c_open. cbn [gsys_open gsys_fcntl gbind gret gzops].
  apply implM_bind with
    (Q1 := fun v st ms1 => gs_p st = gs_p s /\ ghost_keep s st
             /\ mkstemp_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo (T + 5) m v ms1).
  2:{ intros v st ms1 (Hp & Hg & POST).
      replace (negb (Z.land MKSTEMP_FLAGS O_CLOEXEC =? 0)) with false by reflexivity. rewrite andb_false_r.
      apply implM_bind with (Q1 := fun _ st2 ms2 => st2 = st /\ ms2 = ms1);
        [apply implM_ret; apply evt_done; split; reflexivity|].
      intros [] st2 ms2 [-> ->]. apply implM_ret. apply evt_done.
      exact (mkstemp_gz_post c s st m lo T v ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv ms1
               Henv Hlo Hfc SPT TB PRE5 NUL1 Hp Hg POST). }
  unfold g_sys_open. apply implM_get_bind. cbv beta zeta.
  destruct (open_guard s (bytes_of GZIO_NAME) (Z.lor MKSTEMP_FLAGS O_LARGEFILE)) eqn:G; [apply implM_unr|].
  apply implM_bind with
    (Q1 := fun v st ms1 => st = s
             /\ (v < 0 \/ (v = bv_unsigned (alloc_fd (gs_fds s))
                          /\ open_okb s (bytes_of GZIO_NAME) (Z.lor MKSTEMP_FLAGS O_LARGEFILE) = true
                          /\ fd_lookup (gs_fds s) (alloc_fd (gs_fds s)) = None))
             /\ mkstemp_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo (T + 5) m v ms1).
  - apply implM_sys. eapply evt_mono; [exact (impl_ebind_enode_inv _ _ _ _ _ MSPEC)|]. intros ms1 [Hat Hk].
    split; [exact Hat|]. intros rsp v Hd. destruct (dec_open_g_Some _ _ _ _ Hd) as [Hd' Hv].
    pose proof (Hk rsp v Hd') as Hk'. change (cloexec 577) with false in Hk'. rewrite andb_false_r in Hk'.
    assert (Hk'' : evt psegs (mkstemp_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo (T + 5) m v)
                     (nret ms1 rsp)) by exact Hk'.
    eapply evt_mono; [exact Hk''|]. intros ms' Hp. split; [reflexivity|]. split; [exact Hv| exact Hp].
  - intros v st ms1 (-> & Hv & POST). destruct (0 <=? v) eqn:E0.
    + apply Z.leb_le in E0. destruct Hv as [Hv | (-> & OK & Free)]; [lia|].
      apply implM_bind with
        (Q1 := fun _ st2 ms2 => st2 = open_ghost (bytes_of GZIO_NAME) (Z.lor MKSTEMP_FLAGS O_LARGEFILE)
                                   (bv_unsigned (alloc_fd (gs_fds s))) s /\ ms2 = ms1);
        [apply implM_upd; apply evt_done; split; reflexivity|].
      intros [] st2 ms2 [-> ->]. apply implM_ret. apply evt_done.
      split; [reflexivity|]. split; [exact (ghost_keep_open _ _ s G OK Free)| exact POST].
    + apply implM_ret. apply evt_done. split; [reflexivity|]. split; [apply ghost_keep_refl| exact POST].
Qed.

(* ------------------------------------------------------------------------- *)
(* open                                                                      *)
(* ------------------------------------------------------------------------- *)

Lemma gz_oflag_open_words : forall md cl ex nb, (md = GZ_READ \/ md = GZ_WRITE \/ md = GZ_APPEND) ->
  In (gz_oflag md cl ex nb) open_words.
Proof.
  ltac2:(KReplay.run1z (kr_t_GzBridgesF ()) [] "#$Z~p%1p%2p'2g0000S10g000NS11Q!s%$g000nS12g001HS13Q10f3g001bS14O3Q12Q!s;,3:S15O3!s8-4SS16O3O2O2!sQ,4Q!sa14Q!s\-4Q!sW%g005mS17Q!t`$6DS18f5f4f3f2O4g007\S19O3f0!s^&5!s{$g0099S1:Q10Q14!s+$7!s+$8f0f6f5f4O4Q19O3i202mdpB0120!u`$!sM&Q14f0!sN-f5!sD2g009WS1;f0!sJ,4!sJ2Q1;Q1;f0!sF'3g00:7S1<!tz%g00:QS1=g00:oS1>Q!s%Lg00;TO1O1S1?O1S1@O1S1AO1S1BO1!s$7S1C!ta/Q1;O4S1DO3!t}'Dg00<9S1E!s4$=Q!t\R<YS1FQ!tV%GO1S1H!tD%IO1S1JO1S1K!t]1L!s3/MQ!tF,F!t-4F!s/-!uU$S1NO!uX6O!slCFQ!s_9P!tML!u;$S1Q!sl7R!tMF!s_8S!tMI!s2%A!s\'T!sq7U!tRF!s_8V!tROJ!s\'W!sq7X!tRF!s_8Y!s_C?!sZ5Z!sZ-LO1S1[Q!{%NFQ!z_%\O1S1]!tb5!t2%^!y5L!{[&_!sl7`!v5F!s_8a!tML!u8$S1b!sl7c!tMF!s_8d!y0OG!s\'e!sq7f!tRF!s_8g!tRO\!s\'h!sq7i!tRF!s_8jg00=>S1kQ10O1O3S1lO3S1mO3S1nO3S1oO3S1pO3S1qO3S1rO3S1sO3S1tO3S1uO3S1vO3S1wO3S1xO3S1yO3S1zO3S1{O3S1|O3S1}O3S1~O3S20O3Q!#8x&Q1MQ!#7T/Q1~!sE0O!sE3}!sE0P!sE3|!sE0R!sE3{!sE0S!sE3z!sE0U!sE3y!sE0V!sE3x!sE0X!sE3w!sE0Y!sE3v!sE0Z!sE3u!sE0[!sE3tO3g00=^S21!sJ'^!sJ3s!sJ$>8S22!s9%O2O3!s$;!s^-9O3e!tJ-!#<_/g00>RS23O4S24!s\+24Q!xU$!t[,MQ!sE1!xU$!tV%24!tV%!sC-9O3ei211bn0112100020101!#?l523!#?l,!ts923!#>T$25!t2,5Q!zE4!sE1!zE4!sE2!zE3!sE2!zE3!sE2!zE3!sE2!zE3!sE2!zE3!sE2!zE3!sE2!zE3!sE2!zE3!sE2!zE3!sE2t!xc0^!sE3s!xc,5!z;F25!z;?23Q!z6%6!sW,6!z66!sE0!z6/6!z616!t;%!z11!z?A23!#GL?!z8$!z^A!sI$!z^&7!tZ,7!z^6!sE0!z^5!sE1!z^4!sE1!z^4!sE1!z^4!sE1!z^4!sE1!z^4!sE1!z^4!sE1!z^4!sE1!z^4!sE1u!xl0[!sE3t!xl,7!z?=!sW-!z=$!sw,!w}1!z=%8!sW,8!z=&!t0%8O2!sA/!yt6!yG6!#5#B!sI$!yG&9!t,,9!yG6!sE0!yG5!sE1!yG4!sE1!yG4!sE1!yG4!sE1!yG4!sE1!yG4!sE1!yG4!sE1!yG4!sE1!yG4!sE1!yG4!sE1!yG-9!yGE9!yG?!#4^':!sW,:!yG0:!yG/:!#4=D!s41f6f0O6i221HpB0122f0O1!#W'+5!#W'-5!#W'%!sE,6!sE/6!sE$!zY+f7!#VY/!#W9'7!sZ&!#W4$5!s+$!sY'0f!s]$!sY&!#W-$S2;!{X15f0!sK-f7!sD2Q1;f0!sE,6!sE5!#6^/5!|=45!#Ul-2<!v{,<!|=6!sE0!|=5!sE1!|=4!sE1!|=4!sE1!|=4!sE1!|=4!sE1!|=4!sE1!|=4!sE1!|=4!sE1!|=4!sE1!#>>3!sE1t!sE0^!sE3s!sE0`!sE3r!sE0a!sE3q!sE0c!sE3p!~$0d!sE3o!|v,<!#?b>!~23<!#?j9!yr'!~2%=!sW,=!yr6!sE0!yr5!sE1!yr4!sE1!yr4!sE1{!u}0S!sE3z!u},=!u}1!sK-!#:HB5!#HI2!}1:!#:H'>!t,,>!v=6!sE0!v=5!sE1!v=4!sE1!v=4!sE1!}14!sE1!}14!sE1!}14!sE1!}14!sE1!}14!sE1!}14!sE1!}14!sE1!}14!sE1!}14!sE1!}14!sE1q!yk0c!sE3p!yk,>!|jE!s_-!|h=!#;t'?!sW,?!yQ6!sE0!yQ5!sE1!yQ4!sE1|!u\0R!sE3{!u\,?!u\/!sI-!#J_P5!#J_$!#;#<!#J_1!|t7!#J_-@!tZ,@!vI6!sE0!vI5!sE1!vI4!sE1!|t4!sE1!|t4!sE1!|t4!sE1!|t4!sE1!|t4!sE1!|t4!sE1!|t4!sE1!|t4!sE1!|t4!sE1!|t4!sE1r!yw0a!sE3q!yw,@!|UC!s]-!|S:!#Kj-A!sW,A!y06!sE0!y05!sE1}!u;0P!sE3|!u;,A!u;,!sG-!#9SD!#Lu1!{]:!#9S'B!t,,B!uS6!sE0!uS5!sE1!{]4!sE1!{]4!sE1!{]4!sE1!{]4!sE1!{]4!sE1!{]4!sE1!{]4!sE1!{]4!sE1!{]4!sE1!{]4!sE1s!y%0`!sE3r!y%,B!{>A!s[-!{<=!#8i'C!sW,C!xg6!sE0!#[?$1!xg-!sE1}!tr,C!tr'!sE-!#NIQ8f0O6!#ND-3!#MF%6O!#MF'6Q!#L}26!#L}?6!#L}@6!#L}D6!#L}/!#gC+2D!v\6!sE0!|E5!sE1!|E4!sE1!|E4!sE1!|E4!sE1!|E4!sE1!|E4!sE1!|E4!sE1!|E4!sE1!|E4!sE1!|E4!sE1!|E4!sE1!#8|3!sE1!#Br3!sE1!#L}3!sE1p!sE0d!sE3o!sE0f!sE3n!sE0g!sE3m!sE0i!sE3l!|z0j!sE3!#sq&!}#'D!#NNF!s$'!sn-!#3%76!#NV/E!sW,E!{K6!sE0!{K5!sE1!{K4!sE1!{K4!sE1!{K4!sE1!{K4!sE1!{K4!sE1!{K4!sE1w!wV0Y!sE3v!wQ,E!wQ9!sS-!#=UB6!#P&D6!#P&/F!t,,F!wi6!sE0!wi5!sE1!wi4!sE1!wi4!sE1!wi4!sE1!wi4!sE1!wi4!sE1!wi4!sE1!#463!sE1!#463!sE1!#463!sE1!#463!sE1!#463!sE1!#463!sE1!#463!sE1!#463!sE1!#463!sE1!#463!sE1m!{?0i!sE3l!{?,F!#3jL!sg-!#3h<!#?k'G!sW,G!z}6!sE0!z}5!sE1!z}4!sE1!z}4!sE1!z}4!sE1!z}4!sE1!z}4!sE1x!w00X!sE3w!w0,G!w07!sQ-!#S&P6!#S&@6!#S&D6!#S&/H!tZ,H!wu6!sE0!wu5!sE1!wu4!sE1!wu4!sE1!wu4!sE1!wu4!sE1!wu4!sE1!#3t3!sE1!#3t3!sE1!#3t3!sE1!#3t3!sE1!#3t3!sE1!#3t3!sE1!#3t3!sE1!#3t3!sE1!#3t3!sE1!#3t3!sE1n!{K0g!sE3m!{K,H!#3UJ!se-!#3S9!#TV-I!sW,I!z\6!sE0!z\5!sE1!z\4!sE1!z\4!sE1!z\4!sE1!z\4!sE1y!vg0V!sE3x!vg,I!vg5!sO-!#?SD!#V&C6!#V&/J!t,,J!w#6!sE0!w#5!sE1!w#4!sE1!w#4!sE1!w#4!sE1!w#4!sE1!~]4!sE1!~]4!sE1!~]4!sE1!~]4!sE1!~]4!sE1!~]4!sE1!~]4!sE1!~]4!sE1!~]4!sE1!~]4!sE1o!zU0f!sE3n!zU,J!~>I!sc-!~<=!#>i'K!sW,K!z;6!sE0!z;5!sE1!z;4!sE1!z;4!sE1!z;4!sE1z!vF0U!sE3y!vF,K!vF3!sM-!#Y&`n20010!s#$211000!s'$!sFIi232nb!s2$3i242ex!s2$4i252cl!s2$5!$#y$o").
Qed.

(** [MuslSys.open_post] as a gz call's post. *)
Lemma open_gz_post : forall {A} (r : A) (O : list (gptr * Z)) (O' : A -> list (gptr * Z))
    (R : A -> GSt -> mem -> word -> Prop) c s s' m lo v ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv ms1,
  genv c s m O sp tp lo -> lo <= bv_unsigned sp - 112 -> frm0 fc -> O' r = O ->
  gs_p s' = gs_p s -> ghost_keep s s' ->
  open_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m v ms1 ->
  ((3 <= v <= 4096 \/ -4095 <= v <= -1) -> forall m', R r s' m' (cret v)) ->
  gz_post psegs genv gframe ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] (fp_of gaddr O) O' R r s' ms1.
Proof.
  intros A r O O' R c s s' m lo v ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv ms1
    Henv Hlo Hfc HO Hp Hg POST HR.
  destruct POST as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' &
                    -> & MU & WM & MI' & ST' & ERR' & RANGE).
  destruct (genv_sys c s s' m m' O sp tp lo 112 Henv Hlo ltac:(lia) MU WM MI' ST' ltac:(eexists; exact ERR') Hp Hg)
    as [Henv' Hfr'].
  do 18 eexists. split; [reflexivity|]. split; [exact Hfc|]. split; [rewrite HO; exact Henv'|].
  split; [exact Hfr'|]. split; [exact (keeps_sys c s m m' O sp tp lo 112 Henv Hlo MU WM)| apply HR; exact RANGE].
Qed.

(** What c_open returns for open's raw answer [v]. *)
Lemma open_res_ok : forall v, (3 <= v <= 4096 \/ -4095 <= v <= -1) ->
  match (if sys_failed v then inr (- v) else inl v : (Z + Z)%type) with
  | inl fd => cret v = wz fd /\ 0 <= fd < 2 ^ 31
  | inr _ => cret v = wz (-1)
  end.
Proof.
  intros v [R | R].
  - replace (sys_failed v) with false by (unfold sys_failed; symmetry; apply andb_false_iff; right; apply Z.ltb_ge; lia).
    unfold cret. replace (v <? 0) with false by (symmetry; apply Z.ltb_ge; lia). split; [reflexivity| lia].
  - replace (sys_failed v) with true
      by (unfold sys_failed; symmetry; apply andb_true_iff; split; [apply Z.leb_le| apply Z.ltb_lt]; lia).
    unfold cret. replace (v <? 0) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
Qed.

(** [GzP.GzOpenP.open_cspec] with the path's place added: an allocation the gz layer owns (gz_open's state->path).
    The place is what musl's open needs to keep its frame and errno off the path; [br_open] follows once open_cspec states it. *)
(** open(path, flags, 0666) for any place of the path that keeps it off musl's 112-byte frame below sp and off errno
    (the two separations [MuslSys.open_spec] asks); [br_open_owned] and GzBridgesO's [br_open] supply them. *)
Lemma open_core : forall (O : list (gptr * Z)) (P : Z) (path : list Z) (md : Z) (cl ex nb : bool),
  (md = GZ_READ \/ md = GZ_WRITE \/ md = GZ_APPEND) ->
  call_contract psegs genv gframe (gzio_callee_pc COpen) (cstk COpen) O
    (c_open gops path (gz_oflag md cl ex nb) 438) [] (fp_of gaddr O) (fun _ => O)
    (fun _ _ m sp a0 a1 a2 _ _ _ _ _ =>
       cstr psegs m P path
       /\ (P + zlen path + 1 <= bv_unsigned sp - 112 \/ bv_unsigned sp <= P)
       /\ (P + zlen path + 1 <= RERRNO \/ RERRNO + 4 <= P)
       /\ a0 = wz P /\ a1 = wz (gz_oflag md cl ex nb) /\ a2 = wz 438)
    (fun r _ _ a0' => match r with inl fd => a0' = wz fd /\ 0 <= fd < 2 ^ 31 | inr _ => a0' = wz (-1) end).
Proof.
  intros O P path md cl ex nb Hmd ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 F fc m c s lo Henv ((CB & CF) & SEPF & SEPE & Ha0 & Ha1 & Ha2) Hlo Hsp Hfc.
  subst a0 a1 a2.
  pose proof Henv as (HP & RC & AUX & SPB & B62 & ST & LOSP & LOC & LOG & (errv & ERR) & TP & MI & _).
  destruct (genv_errno c s m O sp tp lo Henv) as [TPv TP164].
  destruct (genv_ssp c s m O sp tp lo Henv) as [GOT (canary & SSP)].
  assert (Hlo112 : lo <= bv_unsigned sp - 112) by lia.
  unfold zlen in SEPF, SEPE. rewrite gz_bytes_nul in CB.
  pose proof (bytes_at_bound _ _ _ _ CB) as CBB. rewrite length_app in CBB. cbn [length] in CBB.
  assert (LEN : length (bytes_of path) = length path) by (unfold bytes_of; apply length_map).
  set (fl := gz_oflag md cl ex nb) in *.
  assert (MSPEC := open_spec ra sp gp tp t0 t1 t2 s0 s1 (wz P) (wz fl) (wz 438) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                     s10 s11 t3 t4 t5 t6 F fc m (bytes_of path) fl errv canary lo
                     (gz_oflag_open_words md cl ex nb Hmd) ST ltac:(rewrite unsigned_lit by lia; exact CB)
                     (no_nul_bytes path CF) ERR GOT SSP MI eq_refl Hlo112
                     ltac:(left; rewrite TPv; unfold RERRNO, GLOBALS_TOP in *; lia)
                     ltac:(rewrite unsigned_lit by lia; rewrite LEN; exact SEPF)
                     ltac:(rewrite unsigned_lit by lia; rewrite LEN, TPv; exact SEPE)
                     ltac:(unfold ssp_guard, GLOBALS_TOP in *; lia)
                     ltac:(rewrite TPv; unfold RERRNO, ssp_guard; lia)
                     ltac:(rewrite TPv; unfold RERRNO, got_ssp; lia) TP164).
  unfold open_tree in MSPEC.
  replace (Z.lor fl 32768) with (Z.lor fl O_LARGEFILE) in MSPEC by reflexivity.
  change (Z_to_bv 64 0x246f4) with (wz (gzio_callee_pc COpen)) in MSPEC.
  pose proof (impl_ebind_enode_inv _ _ _ _ _ MSPEC) as MS1. clear MSPEC.
  set (POST := open_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m) in *.
  set (cont := fun v : Z => if (0 <=? v) && cloexec fl
                            then ebind (enode (NFcntl v) (dec_rz zero_ok)) (fun _ : Z => Ret (Ok v))
                            else Ret (Ok v)) in MS1.
  (* the model *)
  unfold c_open. cbn [gsys_open gsys_fcntl gbind gret gzops].
  apply implM_bind with
    (Q1 := fun v st ms1 => gs_p st = gs_p s /\ ghost_keep s st /\ (0 <= v -> 3 <= v <= 4096)
             /\ impl psegs (at_node psegs) (cont v) (epost POST) ms1).
  2:{ intros v st ms1 (Hp' & Hg & Hfd & Hc). unfold cont in Hc.
      change (negb (Z.land fl O_CLOEXEC =? 0)) with (cloexec fl).
      destruct ((0 <=? v) && cloexec fl) eqn:Ecl.
      - apply andb_true_iff in Ecl as [E0 _]. apply Z.leb_le in E0. specialize (Hfd E0).
        pose proof (impl_ebind_enode_inv _ _ _ _ _ Hc) as Hc2.
        apply implM_bind with (Q1 := fun _ st2 ms2 => st2 = st /\ evt psegs (POST v) ms2).
        + unfold g_sys_fcntl. replace ((F_SETFD =? F_SETFD) && fd_rangeb v) with true
            by (unfold fd_rangeb; rewrite Z.eqb_refl; cbn [andb]; symmetry; apply andb_true_iff;
                split; [apply Z.leb_le| apply Z.ltb_lt]; lia).
          apply implM_bind with (Q1 := fun _ st2 ms2 => st2 = st /\ evt psegs (POST v) ms2);
            [| intros _ st2 ms2 [-> HE]; apply implM_ret; apply evt_done; split; [reflexivity| exact HE]].
          apply implM_sys. eapply evt_mono; [exact Hc2|]. intros ms2 [Hat Hk]. split; [exact Hat|].
          intros rsp a Ha. apply evt_done. split; [reflexivity| exact (Hk rsp a Ha)].
        + intros _ st2 ms2 [-> HE]. apply implM_ret. eapply evt_mono; [exact HE|]. intros ms3 Hp3.
          apply (open_gz_post _ O (fun _ => O) _ c s st m lo v ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
                   errv ms3 Henv Hlo112 Hfc eq_refl Hp' Hg Hp3).
          intros RANGE m'. exact (open_res_ok v RANGE).
      - apply implM_bind with (Q1 := fun _ st2 ms2 => st2 = st /\ ms2 = ms1);
          [apply implM_ret; apply evt_done; split; reflexivity|].
        intros _ st2 ms2 [-> ->]. apply implM_ret.
        assert (HE : evt psegs (POST v) ms1) by exact Hc.
        eapply evt_mono; [exact HE|]. intros ms3 Hp3.
        apply (open_gz_post _ O (fun _ => O) _ c s st m lo v ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
                 errv ms3 Henv Hlo112 Hfc eq_refl Hp' Hg Hp3).
        intros RANGE m'. exact (open_res_ok v RANGE). }
  unfold g_sys_open. apply implM_get_bind. cbv beta zeta.
  destruct (open_guard s (bytes_of path) (Z.lor fl O_LARGEFILE)) eqn:G; [apply implM_unr|].
  apply implM_bind with
    (Q1 := fun v st ms1 => st = s
             /\ (v < 0 \/ (v = bv_unsigned (alloc_fd (gs_fds s))
                          /\ open_okb s (bytes_of path) (Z.lor fl O_LARGEFILE) = true
                          /\ fd_lookup (gs_fds s) (alloc_fd (gs_fds s)) = None))
             /\ (0 <= v -> 3 <= v <= 4096)
             /\ impl psegs (at_node psegs) (cont v) (epost POST) ms1).
  - apply implM_sys. eapply evt_mono; [exact MS1|]. intros ms1 [Hat Hk].
    split; [exact Hat|]. intros rsp v Hd. destruct (dec_open_g_Some _ _ _ _ Hd) as [Hd' Hv].
    apply evt_done. split; [reflexivity|]. split; [exact Hv|]. split; [| exact (Hk rsp v Hd')].
    intros H0. destruct (dec_rz_Some _ _ _ Hd') as [(e & _ & -> & He) | (_ & Hok & _)]; [lia|].
    unfold fd_ok in Hok. apply andb_true_iff in Hok as [K1 K2]. apply Z.leb_le in K1. apply Z.leb_le in K2. lia.
  - intros v st ms1 (-> & Hv & Hfd & Hc). destruct (0 <=? v) eqn:E0.
    + apply Z.leb_le in E0. destruct Hv as [Hv | (Ev & OK & Free)]; [lia|].
      apply implM_bind with
        (Q1 := fun _ st2 ms2 => st2 = open_ghost (bytes_of path) (Z.lor fl O_LARGEFILE) v s /\ ms2 = ms1);
        [apply implM_upd; apply evt_done; split; reflexivity|].
      intros [] st2 ms2 [-> ->]. apply implM_ret. apply evt_done.
      split; [reflexivity|]. split; [rewrite Ev; exact (ghost_keep_open _ _ s G OK Free)|].
      split; [exact Hfd| exact Hc].
    + apply implM_ret. apply evt_done. split; [reflexivity|]. split; [apply ghost_keep_refl|].
      split; [exact Hfd| exact Hc].
Qed.

(** The path's places [GzP.GzLibP.str_home] names keep it off open's frame and errno: an allocation the gz layer
    owns lies below lo, read-only bytes lie below the image's writable window (0x2c000), and the caller's frame
    lies at or above sp. *)
Lemma find_segment_spec : forall segs addr n seg, find_segment segs addr n = Some seg ->
  In seg segs /\ Z.of_N (seg_base seg) <= addr /\ addr + n <= Z.of_N (seg_base seg) + Z.of_N (seg_size seg).
Proof.
  induction segs as [|s0 segs IH]; intros addr n seg H; cbn [find_segment] in H; [discriminate|].
  destruct ((Z.of_N (seg_base s0) <=? addr) && (addr + n <=? Z.of_N (seg_base s0) + Z.of_N (seg_size s0))) eqn:E.
  - injection H as <-. apply andb_true_iff in E as [E1 E2]. apply Z.leb_le in E1, E2.
    split; [left; reflexivity| split; assumption].
  - destruct (IH addr n seg H) as (Hin & H1 & H2). split; [right; exact Hin| split; assumption].
Qed.

Lemma ro_addr_low : forall a, 0 <= a < 2 ^ 64 -> ro_addr psegs (wa a) = true -> a < 0x2d000.
Proof.
  intros a Ha H. unfold ro_addr in H. rewrite wa_unsigned in H by lia.
  destruct (find_segment psegs a 1) as [seg|] eqn:F; [| discriminate H].
  destruct (find_segment_spec _ _ _ _ F) as (Hin & H1 & H2).
  unfold psegs in Hin. rewrite ReproOSegs.rosegs_rec in Hin.
  cbn [In] in Hin.
  destruct Hin as [<- | [<- | [<- | [<- | []]]]];
    first [ vm_compute in H; discriminate H
          | cbv [seg_base seg_size Z.of_N] in H1, H2; lia ].
Qed.

Lemma open_place_sep : forall c s m O sp tp lo P path,
  genv c s m O sp tp lo -> lo <= bv_unsigned sp - 112 -> bytes_at psegs m P (gz_bytes (path ++ [0])) ->
  ((exists p n, In (p, n) O /\ gaddr p = P /\ zlen path + 1 <= n) \/ ro_bytes psegs P (gz_bytes (path ++ [0]))
   \/ bv_unsigned sp <= P) ->
  (P + zlen path + 1 <= bv_unsigned sp - 112 \/ bv_unsigned sp <= P) /\ (P + zlen path + 1 <= RERRNO \/ RERRNO + 4 <= P).
Proof.
  intros c s m O sp tp lo P path Henv Hlo CB HOME.
  pose proof Henv as E. unfold genv in E.
  repeat match type of E with ?A /\ ?B => let H := fresh "GE" in destruct E as [H E] end.
  pose proof (bytes_at_bound _ _ _ _ CB) as CBB. unfold gz_bytes in CBB. rewrite length_map, length_app in CBB.
  cbn [length] in CBB. unfold zlen.
  destruct HOME as [(p & n & Hpn & Hp & Hn) | [RO | Hab]].
  - destruct (genv_block c s m O sp tp lo (oblock (p, n)) Henv
                ltac:(apply in_or_app; left; apply in_map; exact Hpn)) as (B0 & B1 & B2 & B3).
    cbn [oblock blk_addr blk_size fst snd] in B0, B1, B2, B3. unfold gaddr in Hp. rewrite Hp in B0, B2, B3.
    unfold zlen in Hn. unfold RERRNO, GLOBALS_TOP in *. lia.
  - assert (LAST : nth_error (gz_bytes (path ++ [0])) (length path) = Some (Z_to_bv 8 0))
      by (unfold gz_bytes; rewrite map_app, nth_error_app2 by (rewrite length_map; lia);
          rewrite length_map, Nat.sub_diag; reflexivity).
    destruct (ro_bytes_nth _ _ _ _ _ RO LAST) as [_ HR].
    pose proof (ro_addr_low (P + Z.of_nat (length path)) ltac:(lia) HR) as HL.
    unfold RERRNO, GLOBALS_TOP in *. lia.
  - unfold RERRNO, GLOBALS_TOP in *. lia.
Qed.

(** [br_open] with the place an allocation the gz layer owns. *)
Lemma br_open_owned : forall (O : list (gptr * Z)) (P : Z) (path : list Z) (md : Z) (cl ex nb : bool),
  (md = GZ_READ \/ md = GZ_WRITE \/ md = GZ_APPEND) ->
  call_contract psegs genv gframe (gzio_callee_pc COpen) (cstk COpen) O
    (c_open gops path (gz_oflag md cl ex nb) 438) [] (fp_of gaddr O) (fun _ => O)
    (fun _ _ m _ a0 a1 a2 _ _ _ _ _ =>
       cstr psegs m P path /\ (exists p n, In (p, n) O /\ gaddr p = P /\ zlen path + 1 <= n)
       /\ a0 = wz P /\ a1 = wz (gz_oflag md cl ex nb) /\ a2 = wz 438)
    (fun r _ _ a0' => match r with inl fd => a0' = wz fd /\ 0 <= fd < 2 ^ 31 | inr _ => a0' = wz (-1) end).
Proof.
  intros O P path md cl ex nb Hmd ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 F fc m c s lo Henv (CS & HOME & Ha0 & Ha1 & Ha2) Hlo Hsp Hfc.
  destruct (open_place_sep c s m O sp tp lo P path Henv ltac:(lia) (proj1 CS) (or_introl HOME)) as [SEPF SEPE].
  exact (open_core O P path md cl ex nb Hmd ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
           s10 s11 t3 t4 t5 t6 F fc m c s lo Henv (conj CS (conj SEPF (conj SEPE (conj Ha0 (conj Ha1 Ha2)))))
           Hlo Hsp Hfc).
Qed.

(** [GzP.GzOpenP.open_cspec]'s form: the path in any place [GzP.GzLibP.str_home] names.  GzBridgesO's
    [br_open] is this at open_cspec. *)
Lemma br_open_home : forall (O : list (gptr * Z)) (P : Z) (path : list Z) (md : Z) (cl ex nb : bool),
  (md = GZ_READ \/ md = GZ_WRITE \/ md = GZ_APPEND) ->
  call_contract psegs genv gframe (gzio_callee_pc COpen) (cstk COpen) O
    (c_open gops path (gz_oflag md cl ex nb) 438) [] (fp_of gaddr O) (fun _ => O)
    (fun _ _ m sp a0 a1 a2 _ _ _ _ _ =>
       cstr psegs m P path /\ str_home gaddr sp O P path /\ a0 = wz P /\ a1 = wz (gz_oflag md cl ex nb) /\ a2 = wz 438)
    (fun r _ _ a0' => match r with inl fd => a0' = wz fd /\ 0 <= fd < 2 ^ 31 | inr _ => a0' = wz (-1) end).
Proof.
  intros O P path md cl ex nb Hmd ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 F fc m c s lo Henv (CS & HOME & Ha0 & Ha1 & Ha2) Hlo Hsp Hfc.
  destruct (open_place_sep c s m O sp tp lo P path Henv ltac:(lia) (proj1 CS) HOME) as [SEPF SEPE].
  exact (open_core O P path md cl ex nb Hmd ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
           s10 s11 t3 t4 t5 t6 F fc m c s lo Henv (conj CS (conj SEPF (conj SEPE (conj Ha0 (conj Ha1 Ha2)))))
           Hlo Hsp Hfc).
Qed.

(* ------------------------------------------------------------------------- *)
(* remove                                                                    *)
(* ------------------------------------------------------------------------- *)

Variable out : list Z -> M GSt unit.
Local Notation hops := (hzops out).

(** One unlinkat of the harness's name on the model's g_unlinkat: the machine's answer [v] and what follows it on
    the machine ([k v]), the ghost after it. *)
Lemma unlinkat_step : forall (rmdir : bool) (fl : Z) (k : Z -> itree node (exc Z)) (Q : Z -> machine_state -> Prop)
    (s : GSt) ms (Qm : Z -> GSt -> machine_state -> Prop),
  (fl =? AT_REMOVEDIR) = rmdir ->
  impl psegs (at_node psegs) (ebind (enode (NUnlinkat (bytes_of GZIO_NAME) rmdir) (dec_rz zero_ok)) k) (epost Q) ms ->
  (forall v st ms1, gs_p st = gs_p s -> ghost_keep s st -> impl psegs (at_node psegs) (k v) (epost Q) ms1 ->
     evt psegs (Qm v st) ms1) ->
  implM psegs (g_unlinkat GZIO_NAME fl) s Qm ms.
Proof.
  intros rmdir fl k Q s ms Qm Hfl H K. unfold g_unlinkat. apply implM_get_bind. cbv beta zeta. rewrite Hfl.
  destruct (unlink_guard s (bytes_of GZIO_NAME) rmdir) eqn:G; [apply implM_unr|].
  apply implM_bind with (Q1 := fun v st ms1 => st = s /\ impl psegs (at_node psegs) (k v) (epost Q) ms1).
  - apply implM_sys. eapply evt_mono; [exact (impl_ebind_enode_inv _ _ _ _ _ H)|]. intros ms1 [Hat Hk].
    split; [exact Hat|]. intros rsp v Hd. apply evt_done. split; [reflexivity| exact (Hk rsp v Hd)].
  - intros v st ms1 (-> & Hc). destruct (v =? 0).
    + apply implM_bind with
        (Q1 := fun _ st2 ms2 => st2 = set_ghost (gs_fds s) (unlink_fs (gs_fs s) (bytes_of GZIO_NAME) rmdir) s
                                /\ ms2 = ms1);
        [apply implM_upd; apply evt_done; split; reflexivity|].
      intros [] st2 ms2 [-> ->]. apply implM_ret.
      apply K; [reflexivity| exact (ghost_keep_unlinkat _ _ s G)| exact Hc].
    + apply implM_ret. exact (K v s ms1 eq_refl (ghost_keep_refl s) Hc).
Qed.

(** [GzH.HarnessTop]'s [REMOVE]: musl's remove of the harness's file, unlinkat then the AT_REMOVEDIR retry on
    -EISDIR. *)
Lemma br_REMOVE : forall (O : list (gptr * Z)) (P : Z),
  call_contract psegs genv gframe remove_entry 32 O (remove_path gops hops GZIO_NAME) [] [] (fun _ => O)
    (fun _ _ m _ a0 _ _ _ _ _ _ _ => a0 = wz P /\ bytes_at psegs m P (gz_bytes (GZIO_NAME ++ [0])))
    (fun _ _ _ _ => True).
Proof.
  intros O P ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc m c s lo Henv (Ha0 & SRC) Hlo Hsp Hfc. subst a0.
  pose proof Henv as (HP & RC & AUX & SPB & B62 & ST & LOSP & LOC & LOG & (errv & ERR) & TP & MI & _).
  destruct (genv_errno c s m O sp tp lo Henv) as [TPv TP164].
  rewrite gz_bytes_nul in SRC. pose proof (bytes_at_bound _ _ _ _ SRC) as SB.
  rewrite length_app in SB. cbn [length] in SB.
  assert (NONUL : ~ In (Z_to_bv 8 0) (bytes_of GZIO_NAME)).
  { apply no_nul_bytes. unfold GZIO_NAME. repeat (apply Forall_cons; [lia|]). apply Forall_nil. }
  assert (MSPEC := remove_spec ra sp gp tp t0 t1 t2 s0 s1 (wz P) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                     t3 t4 t5 t6 F fc m (bytes_of GZIO_NAME) errv lo ST
                     ltac:(rewrite unsigned_lit by lia; exact SRC) NONUL ERR MI Hlo
                     ltac:(left; rewrite TPv; unfold RERRNO, GLOBALS_TOP in *; lia) TP164).
  unfold remove_tree in MSPEC. change (Z_to_bv 64 0x26a98) with (wz remove_entry) in MSPEC.
  set (POST := sys1_post 32 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m) in *.
  unfold remove_path. cbn [h_unlinkat hzops gbind gret gzops].
  apply implM_bind with
    (Q1 := fun v st ms1 => gs_p st = gs_p s /\ ghost_keep s st
             /\ impl psegs (at_node psegs)
                  (if (v =? - EISDIR) then enode (NUnlinkat (bytes_of GZIO_NAME) true) (dec_rz zero_ok) else Ret (Ok v))
                  (epost POST) ms1).
  { apply (unlinkat_step false 0 _ POST s _ _ eq_refl MSPEC).
    intros v st ms1 Hp Hg Hc. apply evt_done. exact (conj Hp (conj Hg Hc)). }
  intros v st ms1 (Hp & Hg & Hc). change EISDIR_N with EISDIR.
  destruct (v =? - EISDIR).
  - (* the AT_REMOVEDIR retry: its node with no continuation *)
    assert (Hc' : impl psegs (at_node psegs)
                    (ebind (enode (NUnlinkat (bytes_of GZIO_NAME) true) (dec_rz zero_ok)) (fun v' => Ret (Ok v')))
                    (epost POST) ms1).
    { cbn [impl ebind bind enode] in Hc |- *. eapply evt_mono; [exact Hc|]. intros ms2 [Hat Hk]. split; [exact Hat|].
      intros rsp. specialize (Hk rsp). destruct (dec_rz zero_ok rsp); exact Hk. }
    apply (unlinkat_step true AT_REMOVEDIR _ POST st _ _ eq_refl Hc').
    intros v' st2 ms2 Hp2 Hg2 Hc2.
    assert (HE : evt psegs (POST v') ms2) by exact Hc2.
    eapply evt_mono; [exact HE|]. intros ms3 H3.
    apply (sys1_gz_post _ O [] [] (fun _ => O) _ c s st2 m lo 32 v' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             F fc errv ms3 Henv Hlo ltac:(lia) Hfc eq_refl eq_refl (or_introl eq_refl) ltac:(rewrite Hp2; exact Hp)
             (ghost_keep_trans _ _ _ Hg Hg2) H3).
    intros m'. exact I.
  - apply implM_ret.
    assert (HE : evt psegs (POST v) ms1) by exact Hc.
    eapply evt_mono; [exact HE|]. intros ms3 H3.
    apply (sys1_gz_post _ O [] [] (fun _ => O) _ c s st m lo 32 v ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             F fc errv ms3 Henv Hlo ltac:(lia) Hfc eq_refl eq_refl (or_introl eq_refl) Hp Hg H3).
    intros m'. exact I.
Qed.

(* ------------------------------------------------------------------------- *)
(* read at end of file                                                       *)
(* ------------------------------------------------------------------------- *)

Lemma read_ghost_p : forall fd s, gs_p (read_ghost fd s) = gs_p s.
Proof. intros fd s. unfold read_ghost. destruct (fd_lookup _ _) as [[]|]; reflexivity. Qed.

(** [GzR.GzReadCalls.read_eof_spec]: read on the empty file returns 0 and writes nothing the gz layer owns
    ([GzReadEofM.read_eof_m]); a call the model does not take (fd below 3, n = 0, a fd not on an empty file) is
    munr.  The read wrapper's frame is 16 bytes. *)
Lemma br_read_eof : forall rs, 16 <= rs -> read_eof_spec psegs gops rs gaddr genv gframe rd_eof.
Proof.
  intros rs Hrs O fd Bf n Hfd Hn ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
    s11 t3 t4 t5 t6 F fc m c s lo Henv (Hrd & WR & Ha0 & Ha1 & Ha2) Hlo Hsp Hfc. subst a0 a1 a2.
  pose proof Henv as (HP & RC & AUX & SPB & B62 & ST & LOSP & LOC & LOG & (errv & ERR) & TP & MI & _).
  destruct (genv_errno c s m O sp tp lo Henv) as [TPv TP164].
  assert (Hlo16 : lo <= bv_unsigned sp - 16) by lia.
  assert (SEP : errno_addr tp + 4 <= bv_unsigned sp - 16) by (rewrite TPv; unfold RERRNO, GLOBALS_TOP in *; lia).
  pose proof WR as (WR0 & WR1 & _).
  cbn [gsys_read gzops]. unfold g_sys_read. apply implM_get_bind. cbv beta zeta.
  destruct (fd_rangeb fd && (0 <? n) && (n <=? 0x7ffff000) && rd_emptyb s fd) eqn:G; [| apply implM_unr].
  apply andb_true_iff in G as [G Gr]. apply andb_true_iff in G as [G Gn2]. apply andb_true_iff in G as [Gfd Gn1].
  assert (FD : 3 <= fd < 2 ^ 32) by (unfold fd_rangeb in Gfd; apply andb_true_iff in Gfd as [R1 R2];
                                      apply Z.leb_le in R1; apply Z.ltb_lt in R2; lia).
  apply Z.ltb_lt in Gn1. apply Z.leb_le in Gn2.
  apply (implM_pick_z _ _ _ _ _ Bf).
  assert (MSPEC := read_eof_m ra sp gp tp t0 t1 t2 s0 s1 (wz fd) (wz Bf) (wz n) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
                     s9 s10 s11 t3 t4 t5 t6 F fc m fd n errv lo ST
                     ltac:(rewrite unsigned_lit by lia; exact WR) ERR MI eq_refl eq_refl FD ltac:(lia) Hlo16
                     (or_introl SEP) TP164).
  rewrite unsigned_lit in MSPEC by lia. unfold GZC_READ.
  apply implM_bind with
    (Q1 := fun _ st ms1 => st = s /\ sys1_post 16 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m 0 ms1).
  - apply implM_sys. eapply evt_mono; [exact (impl_enode_inv _ _ _ _ MSPEC)|]. intros ms1 [Hat Hk].
    split; [exact Hat|]. intros rsp u Hd.
    eapply evt_mono; [exact (Hk rsp u Hd)|]. intros ms' Hp. split; [reflexivity| exact Hp].
  - intros _ st ms1 (-> & POST).
    apply implM_bind with (Q1 := fun _ st2 ms2 => st2 = read_ghost fd s /\ ms2 = ms1);
      [apply implM_upd; apply evt_done; split; reflexivity|].
    intros [] st2 ms2 [-> ->]. apply implM_ret. apply evt_done.
    apply (sys1_gz_post (0, []) O [] (fp_of gaddr O) (fun _ => O) _ c s (read_ghost fd s) m lo 16 0 ra sp gp tp
             s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv ms1 Henv Hlo16 ltac:(lia) Hfc eq_refl eq_refl
             (or_intror eq_refl) (read_ghost_p fd s) (ghost_keep_read fd s Gr) POST).
    intros m'. split; [reflexivity|]. split; [reflexivity|].
    exact (proj1 (ghost_keep_read fd s Gr) fd Hrd).
Qed.

(* ------------------------------------------------------------------------- *)
(* write                                                                     *)
(* ------------------------------------------------------------------------- *)

Hypothesis CSTK_WRITE : 16 <= cstk CWrite.

Lemma write_ghost_p : forall fd bs s, gs_p (write_ghost fd bs s) = gs_p s.
Proof.
  intros fd bs s. unfold write_ghost.
  repeat match goal with |- context [match ?x with _ => _ end] => destruct x end; reflexivity.
Qed.

(** [Gz.GzCallees.write_ok_spec] (commit B's B6: the buffer owned or at or above sp, which keeps musl's 16-byte
    write frame off the bytes it hands the kernel): all [zlen bs] bytes, lps's answer on a proper write fd with
    room; a call the model does not take (fd below 3, 0 bytes, no room) is munr. *)
Lemma br_write_ok : write_ok_spec psegs gops gzio_callee_pc cstk gaddr genv gframe wr_ok.
Proof.
  intros O fd B bs Hfd Hn ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc m c s lo Henv (_ & SRC & Ha0 & Ha1 & Ha2 & PLACE) Hlo Hsp Hfc. subst a0 a1 a2. rewrite gzw_wz.
  pose proof Henv as E. unfold genv in E.
  repeat match type of E with ?A /\ ?B => let H := fresh "GE" in destruct E as [H E] end.
  destruct (genv_parts c s m O sp tp lo Henv) as (MI & LOSP & ST & errv & ERR).
  destruct (genv_errno c s m O sp tp lo Henv) as [TPv TP164].
  assert (Hlo16 : lo <= bv_unsigned sp - 16) by lia.
  assert (SEP : errno_addr tp + 4 <= bv_unsigned sp - 16) by (rewrite TPv; unfold RERRNO, GLOBALS_TOP in *; lia).
  change (gz_bytes bs) with (bytes_of bs) in SRC.
  pose proof (bytes_at_bound _ _ _ _ SRC) as SB.
  assert (LEN : length (bytes_of bs) = length bs) by (unfold bytes_of; apply length_map).
  assert (SEP2 : B + zlen bs <= bv_unsigned sp - 16 \/ bv_unsigned sp <= B).
  { destruct PLACE as [(p & k & Hpk & Hp1 & Hp2) | Hab]; [left| right; exact Hab].
    destruct (genv_block c s m O sp tp lo (oblock (p, k)) Henv
                ltac:(apply in_or_app; left; apply in_map; exact Hpk)) as (B0 & B1 & B2 & B3).
    cbn [oblock blk_addr blk_size fst snd] in B0, B1, B2, B3. unfold gaddr in Hp1, Hp2. lia. }
  change (gzio_callee_pc CWrite) with 0x2c528.
  unfold c_write. cbn [gsys_write gbind gret gzops].
  apply implM_bind with
    (Q1 := fun v st ms1 => v = zlen bs /\ 1 <= zlen bs /\ gs_p st = gs_p s /\ ghost_keep s st
             /\ sys1_post 16 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m (zlen bs) ms1).
  2:{ intros v st ms1 (-> & N1 & Hp & Hg & POST). apply implM_ret. apply evt_done.
      replace (sys_failed (zlen bs)) with false
        by (unfold sys_failed; symmetry; apply andb_false_iff; right; apply Z.ltb_ge; lia).
      apply (sys1_gz_post (inl (zlen bs)) O [] (fp_of gaddr O) (fun _ => O) _ c s st m lo 16 (zlen bs) ra sp gp tp
               s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv ms1 Henv Hlo16 ltac:(lia) Hfc eq_refl eq_refl
               (or_intror eq_refl) Hp Hg POST).
      intros m'. split; [reflexivity|]. unfold cret. replace (zlen bs <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
      reflexivity. }
  unfold g_sys_write. apply implM_get_bind. cbv beta zeta.
  destruct (fd_rangeb fd && (1 <=? zlen bs) && wr_roomb s fd (zlen bs)) eqn:G; [| apply implM_unr].
  apply andb_true_iff in G as [G Groom]. apply andb_true_iff in G as [Gfd Gn]. apply Z.leb_le in Gn.
  assert (FD : 3 <= fd < 2 ^ 32) by (unfold fd_rangeb in Gfd; apply andb_true_iff in Gfd as [R1 R2];
                                      apply Z.leb_le in R1; apply Z.ltb_lt in R2; lia).
  assert (NE : bytes_of bs <> []) by (intros E0; rewrite E0 in LEN; cbn in LEN; unfold zlen in Gn; rewrite <- LEN in Gn;
                                      cbn in Gn; lia).
  pose proof (bytes_at_below _ _ _ _ MI SRC NE) as TOP. unfold UTOP in TOP.
  assert (MSPEC := write_spec ra sp gp tp t0 t1 t2 s0 s1 (wz fd) (wz B) (wz (zlen bs)) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
                     s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m fd (bytes_of bs) errv lo ST
                     ltac:(rewrite unsigned_lit by lia; exact SRC) ERR MI eq_refl
                     ltac:(unfold zlen; rewrite LEN; reflexivity) FD
                     ltac:(unfold zlen in Gn; lia) ltac:(rewrite LEN; unfold MAX_RW_COUNT, GZ_MAXPUT, zlen in *; lia)
                     ltac:(rewrite unsigned_lit by lia; exact TOP) Hlo16 (or_introl SEP)
                     ltac:(rewrite unsigned_lit by lia; rewrite LEN; unfold zlen in SEP2; exact SEP2) TP164).
  apply implM_bind with
    (Q1 := fun v st ms1 => v = zlen bs /\ st = s
             /\ sys1_post 16 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m (zlen bs) ms1).
  - apply implM_sys. eapply evt_mono; [exact (impl_enode_inv _ _ _ _ MSPEC)|]. intros ms1 [Hat Hk].
    split; [exact Hat|]. intros rsp v Hd. destruct (dec_exact_Some _ _ _ Hd) as [Hd' ->].
    eapply evt_mono; [exact (Hk rsp (zlen bs) Hd')|]. intros ms' Hp. split; [reflexivity|]. split; [reflexivity| exact Hp].
  - intros v st ms1 (-> & -> & POST).
    apply implM_bind with (Q1 := fun _ st2 ms2 => st2 = write_ghost fd (bytes_of bs) s /\ ms2 = ms1);
      [apply implM_upd; apply evt_done; split; reflexivity|].
    intros [] st2 ms2 [-> ->]. apply implM_ret. apply evt_done.
    split; [reflexivity|]. split; [exact Gn|]. split; [apply write_ghost_p|].
    split; [apply ghost_keep_write; rewrite LEN; exact Groom| exact POST].
Qed.

End WithCeiling.
