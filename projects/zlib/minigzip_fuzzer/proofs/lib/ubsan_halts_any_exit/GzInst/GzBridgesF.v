(** * GzInst.GzBridgesF — the gz layer's and the harness's file and string callees on the instance
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-85kb) *)
(* reloc_lits: moved to the unpatched link (0004-plain) *)
    (lps-gzio-model, 2026-10-20)

    Each callee contract the gz layer ([Gz.GzCallees], [GzR.GzReadCalls]) or the
    harness ([GzH.HarnessTop]) assumes, for [GzSt.gzops] over [GzEnv]'s world, from port-small's machine specs
    of musl's wrappers ([GzH.MuslSys], [GzH.MuslSeal], [GzH.MuslStr]).  The pattern is [GzInst.GzMem]'s:
    the wrapper's machine spec is an [impl] of its node with the wrapper's own decoder
    ([impl_enode_inv] reads it), the model's action decodes the same answers ([dec_rz_plain]), and
    [GzEnv.genv_sys] with the ghost's keep ([GzGhost]) gives [genv] and [gframe] after it.

    The stack budgets are hypotheses on [cstk], one per wrapper, as in GzMem.  The shared helpers are
    [GzInst.GzBrLib]'s; lseek's bridge, whose statement is [GzP.GzOpenP]'s, is in [GzInst.GzBridgesO], so
    this file does not wait on GzOpenP. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Image Ceiling
  SysStep Nodes ITree Exec Decode Tac.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MallocP Require Import RMallocRep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd Layout Z_drep Z_dview F_fwritex.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRel GzContracts GzCallees.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzCall GzLibP.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require Import GzReadCalls.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes GzioHarness MuslSys.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzEnv GzGhost GzBrLib GzReadEofM.
(* TL 02:43Z (            's rename): the snapshot's own constants are Src_'s; at grade SrcO_ is only an alias of Src_.M *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Import Src_zlib_minigzip_fuzzer_repro.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Import Src_zlib_minigzip_fuzzer_repro.
Import ListNotations.
Import ITree.Exc.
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

(*         minigzip S1: gzio's sealed mkstemp and musl remove (minigzip links neither): tpl0_bytes cut (2 lines) *)

(*         minigzip S1: gzio's sealed mkstemp and musl remove (minigzip links neither): gzio_name_bytes cut (2 lines) *)

(*         minigzip S1: gzio's sealed mkstemp and musl remove (minigzip links neither): gzio_name0_bytes cut (2 lines) *)

(*         minigzip S1: gzio's sealed mkstemp and musl remove (minigzip links neither): mkstemp_gz_post cut (54 lines) *)

Hypothesis CSTK_OPEN : 112 <= cstk COpen.

(*         minigzip S1: gzio's sealed mkstemp and musl remove (minigzip links neither): br_MKSTEMP cut (92 lines) *)

(* ------------------------------------------------------------------------- *)
(* open                                                                      *)
(* ------------------------------------------------------------------------- *)

Lemma gz_oflag_open_words : forall md cl ex nb, (md = GZ_READ \/ md = GZ_WRITE \/ md = GZ_APPEND) ->
  In (gz_oflag md cl ex nb) open_words.
Proof.
  intros md cl ex nb [-> | [-> | ->]]; destruct cl, ex, nb; unfold open_words;
    repeat (first [left; reflexivity | right]).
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

(* (*         minigzip S1: cut (musl open at 0x22848; minigzip's COpen is    's __wrap_open: GzInst/GzOpenMg.v) *): open_core cut (100 lines) *)

(** The path's places [GzP.GzLibP.str_home] names keep it off open's frame and errno: an allocation the gz layer
    owns lies below lo, read-only bytes lie below the image's writable window (0x2b35c), and the caller's frame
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

Lemma ro_addr_low : forall a, 0 <= a < 2 ^ 64 -> ro_addr psegs (wa a) = true -> a < (symaddr (Symbols.Plain.Sec.s_init_array / 4096 * 4096)%Z).
Proof.
  intros a Ha H. unfold ro_addr in H. rewrite wa_unsigned in H by lia.
  destruct (find_segment psegs a 1) as [seg|] eqn:F; [| discriminate H].
  destruct (find_segment_spec _ _ _ _ F) as (Hin & H1 & H2).
  unfold psegs, Src_zlib_minigzip_fuzzer_repro.M.loaded_segments, Src_zlib_minigzip_fuzzer_repro_loaded_segments in Hin.
  cbn [In] in Hin.
  destruct Hin as [<- | [<- | [<- | [<- | []]]]];
    first [ vm_compute in H; discriminate H
          | cbv [Src_zlib_minigzip_fuzzer_repro_segment_000 Src_zlib_minigzip_fuzzer_repro_segment_001 seg_base seg_size
                 Z.of_N] in H1, H2; lia ].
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

(* (*         minigzip S1: cut (musl open at 0x22848; minigzip's COpen is    's __wrap_open: GzInst/GzOpenMg.v) *): br_open_owned cut (17 lines) *)

(* (*         minigzip S1: cut (musl open at 0x22848; minigzip's COpen is    's __wrap_open: GzInst/GzOpenMg.v) *): br_open_home cut (17 lines) *)

(* ------------------------------------------------------------------------- *)
(* remove                                                                    *)
(* ------------------------------------------------------------------------- *)

Variable out : list Z -> M GSt unit.
Local Notation hops := (hzops out).

(*         minigzip S1: gzio's sealed mkstemp and musl remove (minigzip links neither): unlinkat_step cut (24 lines) *)

(*         minigzip S1: gzio's sealed mkstemp and musl remove (minigzip links neither): br_REMOVE cut (52 lines) *)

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
  change (gzio_callee_pc CWrite) with (symaddr Symbols.Plain.s_write).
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
  (*          e3: GzSt's write guard also asks [wr_soleb] (no other fd holds the writer's inode) *)
  destruct (fd_rangeb fd && (1 <=? zlen bs) && wr_roomb s fd (zlen bs) && wr_soleb s fd) eqn:G; [| apply implM_unr].
  apply andb_true_iff in G as [G Gsole].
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
    split; [apply ghost_keep_write; [rewrite LEN; exact Groom| exact Gsole]| exact POST].
Qed.

End WithCeiling.
