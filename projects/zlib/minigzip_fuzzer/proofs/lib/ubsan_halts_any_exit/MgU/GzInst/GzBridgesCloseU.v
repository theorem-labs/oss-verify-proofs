(** * MgU.GzInst.GzBridgesCloseU — the read handle's close at minigzip's UBSan image MU, at the W env (       , H-ubsan
      U5 (a) (ii), 2026-11-04)

    The plain chain carried to MU: GzInst/GzBridgesF's [close_core] / [close_gz_post] (musl's close on the machine,
    decoded the model's way; GzEnv's post after it), GzInst/GzBridgesOW's [br_close_wrW] (the same at GzEnvW, with the
    ghost's read fds kept) and GzInst/GzModelsRSW's [grW_close_rd] (MgU/GzR/GzReadCalls' [close_rd_spec] for any fd
    fact).  At MU the machine specs are        's MgU/GzH/MuslSys [close_spec] / [close_neg_spec] (musl's close at
    0x2e498, [GZC_CLOSE]), the worlds MgU/GzInst/GzEnv / GzEnvW, the helpers MgU/GzInst/GzBrLib / GzEnvWT.  The
    image-free pieces (the ghost after a close, the answer decoders) are GzBridgesF's own.
    [gu_close_rd] discharges the read instance's close (MgU/GzInst/GzOblMgRd r2 imports this file; r1's tail
    [gu_gzclose_rd_mu_c], which imported the instance, is gone).  No Axiom, no Admitted.  NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Image Ceiling
  SysStep Nodes ITree Exec Decode Tac.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMallocRep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Layout.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRel GzContracts GzCallees.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzH Require Import MuslSys.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MReadG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzGhost.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require GzBridgesF.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzModelsRS GzOblMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzEnv GzEnvW GzBrLib GzEnvWT.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require GzReadCalls GzReadCallsG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Import Tgt_minigzip_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Gz Require Import GzPcU.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Notation close_after := GzBridgesF.close_after.
Local Notation sret_z := GzBridgesF.sret_z.
Local Notation sret_ok := GzBridgesF.sret_ok.

(** A close leaves the file system as it was, and every fd that reads a held file and stays open still reads it
    (GzBridgesOW's, at MU's [rd_keepW]). *)
Lemma close_after_fs_u : forall fd v s, gs_fs (close_after fd v s) = gs_fs s.
Proof. intros fd v s. unfold GzBridgesF.close_after. destruct (v =? 0); reflexivity. Qed.

Lemma close_rd_keepW_u : forall fd v s, rd_keepW s (close_after fd v s).
Proof.
  intros fd v s fd0 H p off E. unfold GzBridgesF.close_after in *. destruct (v =? 0); [| exact (H p off E)].
  unfold close_ghost in *. rewrite gfd_set_ghost, fd_lookup_remove in E. cbn [gs_fs set_ghost].
  destruct (bv_eqb _ _); [discriminate E| exact (H p off E)].
Qed.

(** GzBridgesF's [close_res] at MU's [close_ret]: what c_close returns for close's answer [a], with errno's EINTR
    read as success. *)
Lemma close_res_u : forall a, sret_ok a ->
  (if sys_failed (if sret_z a =? - EINTR then 0 else sret_z a)
   then inr (- (if sret_z a =? - EINTR then 0 else sret_z a)) else inl (if sret_z a =? - EINTR then 0 else sret_z a))
  = (match a with SErr e => if e =? EINTR then inl 0 else inr e | SVal _ => inl 0 end : (Z + Z)%type)
  /\ close_ret a = (match a with SErr e => if e =? EINTR then wz 0 else wz (-1) | SVal _ => wz 0 end).
Proof.
  intros [e|v] Hok; cbn [GzBridgesF.sret_z GzBridgesF.sret_ok close_ret] in *; [| subst v; split; reflexivity].
  split; [| reflexivity].
  destruct (Z.eqb_spec e EINTR) as [-> | Hne].
  - rewrite !Z.eqb_refl. reflexivity.
  - replace (- e =? - EINTR) with false by (symmetry; apply Z.eqb_neq; lia).
    replace (e =? EINTR) with false by (symmetry; apply Z.eqb_neq; exact Hne).
    replace (sys_failed (- e)) with true
      by (unfold sys_failed; symmetry; apply andb_true_iff; split; [apply Z.leb_le| apply Z.ltb_lt]; lia).
    rewrite Z.opp_involutive. reflexivity.
Qed.

Section WithCeiling.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

(** GzBridgesF's [close_core] at MU. *)
Lemma close_core_u : forall (fd : Z) (k : Z -> M GSt (Z + Z)%type) s Q
    ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m errv lo,
  (fd = -1 \/ 3 <= fd < 2 ^ 32) ->
  stk usegs m lo (bv_unsigned sp) -> rw_cells usegs m (errno_addr tp) [C4 errv] -> mem_inv usegs m ->
  lo <= bv_unsigned sp - 32 ->
  errno_addr tp + 4 <= bv_unsigned sp - 32 -> 164 <= bv_unsigned tp ->
  (forall a ms1, sret_ok a -> close_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m a ms1 ->
     implM usegs (k (sret_z a)) (close_after fd (sret_z a) s) Q ms1) ->
  implM usegs (mbind (g_sys_close fd) k) s Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz fd) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz close_entry) fc None m (seg_rom usegs)).
Proof.
  intros fd k s Q ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    errv lo Hfd ST ERR MI LO SEP TP K.
  assert (MSPEC : impl usegs (at_node usegs)
                    (enode (if fd =? -1 then NCloseNeg else NClose fd) dec_close)
                    (epost (close_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m))
                    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz fd) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                             t3 t4 t5 t6) F (wz close_entry) fc None m (seg_rom usegs))).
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
    split; [exact Hat|]. intros rsp v Hd. destruct (GzBridgesF.dec_rz_plain _ _ _ Hd) as (a & Ea & ->).
    eapply evt_mono; [exact (Hk rsp a Ea)|]. intros ms' Hp. split; [reflexivity|]. exists a.
    split; [reflexivity|]. split; [exact (GzBridgesF.sret_ok_of rsp a Ea)| exact Hp].
  - intros v st ms1 (-> & a & -> & OK & POST). unfold GzBridgesF.close_after. destruct (sret_z a =? 0) eqn:E0.
    + apply implM_bind with
        (Q1 := fun _ st2 ms2 => st2 = close_ghost (if fd =? -1 then 2 ^ 32 - 1 else fd) s /\ ms2 = ms1).
      * apply implM_upd. apply evt_done. split; reflexivity.
      * intros [] st2 ms2 [-> ->]. apply implM_ret. apply evt_done. exists a.
        split; [reflexivity|]. split; [unfold GzBridgesF.close_after; rewrite E0; reflexivity|].
        split; [exact OK| exact POST].
    + apply implM_ret. apply evt_done. exists a. split; [reflexivity|].
      split; [unfold GzBridgesF.close_after; rewrite E0; reflexivity|].
      split; [exact OK| exact POST].
Qed.

(** GzBridgesF's [close_gz_post] at MU. *)
Lemma close_gz_post_u : forall {A} (r : A) (O : list (gptr * Z)) (X K : list (Z * Z)) (O' : A -> list (gptr * Z))
    (R : A -> GSt -> mem -> word -> Prop) c s s' m lo fd v a
    ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv ms1,
  genv c s m O sp tp lo -> lo <= bv_unsigned sp - 32 -> frm0 fc -> X = [] -> O' r = O ->
  (K = [] \/ K = fp_of gaddr O) ->
  s' = close_after fd v s ->
  close_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m a ms1 ->
  (forall m', R r s' m' (close_ret a)) ->
  gz_post usegs genv gframe ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R r s' ms1.
Proof.
  intros A r O X K O' R c s s' m lo fd v a ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv ms1
    Henv Hlo Hfc -> HO HK -> POST HR.
  destruct POST as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' &
                    -> & MU & WM & MI' & ST' & ERR').
  destruct (genv_sys c s (close_after fd v s) m m' O sp tp lo 32 Henv Hlo ltac:(lia) MU WM MI' ST'
              ltac:(eexists; exact ERR') (GzBridgesF.close_after_p fd v s) (GzBridgesF.close_after_keep fd v s))
    as [Henv' Hfr].
  do 18 eexists. split; [reflexivity|]. split; [exact Hfc|]. split; [rewrite HO; exact Henv'|].
  split; [exact Hfr|]. split; [| apply HR].
  destruct HK as [-> | ->]; [apply keeps_nil| exact (keeps_sys c s m m' O sp tp lo 32 Henv Hlo MU WM)].
Qed.

(** GzBridgesOW's [genvW_post_st] at MU. *)
Lemma genvW_post_st_u : forall {A} (a : A) (st : GSt) (K : list (Z * Z)) (O' : A -> list (gptr * Z))
    (R : A -> GSt -> mem -> word -> Prop) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo ms',
  loc_cell m -> gclean st = gclean s -> rd_keepW s st ->
  (forall m' a0, R a (gclean s) m' a0 -> R a st m' a0) ->
  gz_post usegs genv gframe ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c (gclean s) m lo [] K O' R a
    (gclean s) ms' ->
  gz_post usegs genvW gframeW ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] K O' R a st ms'.
Proof.
  intros A a st K O' R ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo ms' L Ec Kk HR
    (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc' & m' & -> & Hfc & E & Fr & Kp
     & Hr).
  do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
  split; [split; [rewrite Ec; exact E| exact (loc_cell_gframe _ _ _ _ _ _ Fr L)]|].
  split; [split; [rewrite Ec; exact Fr| exact Kk]|].
  split; [exact Kp| exact (HR m' _ Hr)].
Qed.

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
Local Notation opsW := (gzopsW strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset
                                i_end).
Variable cstk : gz_callee -> Z.
Hypothesis CSTK_CLOSE : 32 <= cstk CClose.

(** GzBridgesOW's [br_close_wrW] at MU: close(fd), 0 or -1. *)
Lemma br_close_wrW_u : forall (O : list (gptr * Z)) (fd : Z), in_int fd ->
  call_contract usegs genvW gframeW MgU.GzR.GzReadCalls.GZC_CLOSE (cstk CClose) O (c_close opsW fd) []
    (fp_of gaddr O) (fun _ => O) (fun _ _ _ _ a0 _ _ _ _ _ _ _ => a0 = gzw fd)
    (fun r _ _ a0' => match r with inl v => v = 0 /\ a0' = wz 0 | inr _ => a0' = gzw (-1) end).
Proof.
  intros O fd Hfd0 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc m c s lo [Henv L] Ha0 Hlo Hsp Hfc. subst a0. rewrite (gzw_wz fd). unfold in_int in Hfd0.
  destruct (Z_lt_le_dec fd 3) as [Hlt | Hge]; [destruct (Z.eq_dec fd (-1)) as [Em | Hne]|].
  2: { (* an fd below 3 but -1: the model's munr *)
    unfold c_close. cbn [gsys_close gbind gret gzopsW]. unfold g_sys_close. cbv zeta.
    replace ((fd =? -1) || fd_rangeb fd) with false
      by (unfold fd_rangeb; symmetry; apply orb_false_iff; split; [apply Z.eqb_neq; lia|];
          apply andb_false_iff; left; apply Z.leb_gt; lia).
    apply implM_bind with (Q1 := fun _ _ _ => False); [apply implM_unr| intros _ _ _ []]. }
  all: assert (Hfd : fd = -1 \/ 3 <= fd < 2 ^ 32) by lia.
  all: pose proof Henv as (HP & RC & AUX & SPB & B62 & ST & LOSP & LOC & LOG & (errv & ERR) & TP & MI & _).
  all: destruct (genv_errno c (gclean s) m O sp tp lo Henv) as [TPv TP164].
  all: assert (Hlo32 : lo <= bv_unsigned sp - 32) by lia.
  all: change MgU.GzR.GzReadCalls.GZC_CLOSE with close_entry.
  all: unfold c_close; cbn [gsys_close gbind gret gzopsW].
  all: apply (close_core_u fd _ s _ ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
                s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m errv lo);
         [exact Hfd | exact ST | exact ERR | exact MI | exact Hlo32
         | rewrite TPv; unfold RERRNO, GLOBALS_TOP in *; lia | exact TP164 |].
  all: intros a ms1 OK POST; cbv beta zeta; apply implM_ret; apply evt_done.
  all: eapply genvW_post_st_u;
         [exact L| exact (gclean_same _ _ (GzBridgesF.close_after_p fd (sret_z a) s) (close_after_fs_u fd (sret_z a) s))
         | exact (close_rd_keepW_u fd (sret_z a) s)| intros ? ? H; exact H|].
  all: apply (close_gz_post_u _ O [] (fp_of gaddr O) (fun _ => O) _ c (gclean s) (gclean s) m lo fd 1 a
                ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv ms1 Henv Hlo32 Hfc eq_refl eq_refl
                (or_intror eq_refl) eq_refl POST).
  all: intros m'; destruct (close_res_u a OK) as [E1 E2]; rewrite E1, E2.
  all: destruct a as [e|v]; [destruct (e =? EINTR)|]; first [split; reflexivity | rewrite gzw_wz; reflexivity].
Qed.

End WithCeiling.

(** GzModelsRSW's [grW_cc_pre] at MU: a call contract holds for a stronger precondition. *)
Lemma gu_cc_pre {CE__ : Ceiling} {RN__ : RunRnd} : forall {A : Type} pc stk O (act : @M GSt A) X K O'
    (pre pre' : gcl -> GSt -> mem -> word -> word -> word -> word -> word -> word -> word -> word -> word -> Prop) R,
  (forall c s m sp a0 a1 a2 a3 a4 a5 a6 a7, pre' c s m sp a0 a1 a2 a3 a4 a5 a6 a7 -> pre c s m sp a0 a1 a2 a3 a4 a5 a6 a7) ->
  call_contract usegs genvW gframeW pc stk O act X K O' pre R ->
  call_contract usegs genvW gframeW pc stk O act X K O' pre' R.
Proof.
  intros A pc stk O act X K O' pre pre' R HP H. unfold call_contract in *.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv Hpre Hlo Hsp Hfc.
  exact (H ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m c s lo Henv (HP _ _ _ _ _ _ _ _ _ _ _ _ Hpre) Hlo Hsp Hfc).
Qed.

(** GzModelsRSW's [grW_close_rd] at MU: the read handle's close, for any fd fact. *)
Lemma gu_close_rd {CE__ : Ceiling} {RN__ : RunRnd} : forall vs (rd_eof : GSt -> Z -> Prop),
  MgU.GzR.GzReadCalls.close_rd_spec usegs (gr_opsW vs) (gr_cs CClose) gaddr genvW gframeW rd_eof.
Proof.
  intros vs rd_eof O fd Hfd. eapply gu_cc_pre; [| unfold gr_opsW; eapply br_close_wrW_u; [apply Z.leb_le; vm_compute; reflexivity | unfold in_int; lia]].
  intros c s m sp a0 a1 a2 a3 a4 a5 a6 a7 [_ Ha0]. cbv beta. rewrite Ha0. symmetry. apply gzw_wz.
Qed.
