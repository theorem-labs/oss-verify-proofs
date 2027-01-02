(* SPDX-License-Identifier: MIT *)
(** * GzBInstP.GzCloseCB — musl's close as gzclose_r / gzclose_w call it, at the combined instance

    GzB/GzLibContractsB's [close_rd_cspecA] (gzclose_r's HCLOSE) and GzBW/GzWriteCallsB's [close_wr_cspecA]
    (gzclose_w's HCLOSE) at GzBInst/GzEnvB's genvA / gframeA, GzBInst/GzObsB's gnstepA and GzInst/GzSt's gzops: the
    harness's close (GzBInstP/HarnessCloseB's [gA_close_stmtA]: GzBH/MuslCloseB's walks, GzBH/TrapCloseB's trap) at
    [cpc_of CClose], for any fd in int range (the model's guard sends every fd that is neither -1 nor in fd range to
    munr), with the callee's footprint (the owned blocks, kept: they are live chunks) and the return value in R.
    [gA_close_cspec] is the common form; the two statements are its instances. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Syscall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS
  ImageA Image SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface D_defs D_kit I_lift I_lkit Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require D_iface D_clx.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Decode.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzH Require Import GzioNodes GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzInst Require Import GzSt GzGhost.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import KitB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB WalkB GzLibContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require Import GzWriteCallsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBH Require Import HarnessProP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAH Require Import ImplMANode.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBH Require Import MuslCloseB TrapCloseB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInst Require Import GzEnvB GzObsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInstP Require Import HarnessMkB.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** The trap's key at an fd in int range (HarnessCloseB's [close_key_fd32] for the whole range). *)
Lemma close_key_fd32_int : forall fd, (fd = -1 \/ 3 <= fd < 2 ^ 31) -> Syscall.fd32 (wz fd) = close_keyA fd.
Proof.
  intros fd [-> | Hfd]; unfold close_keyA; [reflexivity|].
  replace (fd =? -1) with false by (symmetry; apply Z.eqb_neq; lia).
  apply Syscall.fd32_id. rewrite unsigned_lit by lia. lia.
Qed.

(** A byte inside the owned blocks' footprint is in one of them. *)
Lemma close_outside_fp_in : forall (O : list (gptr * Z)) a, ~ outside (fp_of gaddr O) a ->
  exists pn, In pn O /\ gaddr (fst pn) <= a < gaddr (fst pn) + snd pn.
Proof.
  induction O as [|[q k] O IH]; intros a H; cbn [fp_of map fst snd outside] in H.
  - exfalso. exact (H I).
  - destruct (Z_le_dec (gaddr q) a) as [H1|H1]; [destruct (Z_lt_dec a (gaddr q + k)) as [H2|H2]|].
    + exists (q, k). split; [left; reflexivity | cbn; lia].
    + destruct (IH a) as (pn & Hin & Hp); [intros Ho; apply H; split; [lia | exact Ho]|].
      exists pn. split; [right; exact Hin | exact Hp].
    + destruct (IH a) as (pn & Hin & Hp); [intros Ho; apply H; split; [lia | exact Ho]|].
      exists pn. split; [right; exact Hin | exact Hp].
Qed.

Section CloseCInst.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Context {CE__ : Ceiling} {DS IS : Type}.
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

Local Notation GOPS := (@gzops CE__ DS IS strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                          i_reset i_end).

(** musl's close on the combined image, and its stack need (16 bytes, 32 on the errno path). *)
Variables (cpc_of cstack_of : gz_callee -> Z).
Hypothesis Hcpcc : cpc_of CClose = D_iface.e_close.
Hypothesis Hcstc : 32 <= cstack_of CClose.

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.

(** close(fd), any fd in int range, with any fact [Pfd] of the fd in the pre (unread): 0, or -1 with errno set. *)
Theorem gA_close_cspec : forall (Pfd : GSt -> Z -> Prop) (O : list (gptr * Z)) (fd : Z),
  - 2 ^ 31 <= fd < 2 ^ 31 ->
  call_contract_A gaddr genvA gframeA clA_live clA_frames RT gnstepA (cpc_of CClose) (cstack_of CClose) 0 0 0 O
    (c_close GOPS fd) ERRNO_IV (fp_of gaddr O) (fun _ => O)
    (fun _ s m _ a0 _ _ _ _ _ _ _ => Pfd s fd /\ a0 = wz fd /\ errno_cellA m)
    (fun _ _ _ _ => [])
    (fun r _ m' a0' => match r with inl v => v = 0 /\ a0' = wz 0 | inr _ => a0' = gzw (-1) end
                       /\ errno_cellA m').
Proof.
  intros Pfd O fd Hint ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc m c s lo Σ PMc cf HE HP HBS Hlo Hsp FRM FDO MST ART0 CALL CEIL FRB CRB LVB HA.
  match goal with |- implMA _ _ _ _ _ _ ?Q _ => set (QQ := Q) end.
  destruct HP as (_ & E0 & (ve & ENO)). subst a0.
  (* the model's guard: every other fd is munr *)
  unfold c_close. cbn [gsys_close gbind gret gzops].
  apply bindA. unfold g_sys_close. cbv zeta.
  destruct ((fd =? -1) || fd_rangeb fd) eqn:G; [| apply unrA].
  assert (Hfd : fd = -1 \/ 3 <= fd < 2 ^ 31).
  { apply orb_true_iff in G as [G | G]; [left; apply Z.eqb_eq; exact G|].
    unfold fd_rangeb in G. apply andb_true_iff in G as [G1 _]. apply Z.leb_le in G1. right; lia. }
  pose proof HE as (Henv & HTP & HLV & HCL & HCF & HBD).
  pose proof Henv as (ST & LOSP & LOI & SPU & MI & GF & OW & CL & CF & ND & HD & SH & W & N & PS & CO & FO & LB).
  set (usp := bv_unsigned sp) in *.
  assert (Esp : sp = wz usp) by (unfold usp; symmetry; apply wa_unsigned_id).
  pose proof CALL as (STK0 & LOW & LRT & UTOP & U16).
  rewrite Esp, Hcpcc in HA.
  pose proof (asta_pin RT Σ PMc _ cf HA) as HAp.
  set (mo0 := cfg_model cf) in *.
  assert (EUT : bv_unsigned tp = TP_A) by (rewrite HTP; apply unsigned_lit; unfold TP_A; lia).
  assert (ENOT : rw_cells bsegs m D_defs.ERRNO_A [C4 ve])
    by (unfold D_defs.ERRNO_A, D_defs.TP_A; unfold TP_A in ENO; exact ENO).
  (* the machine, to the trap and through it *)
  change D_iface.e_close with E_CLOSE in HAp.
  pose proof (closeA_walkA usp fd ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
                t6 F fc m lo STK0 LOI ltac:(lia) ltac:(ul) ltac:(lia) MI) as W1.
  lazymatch type of W1 with evt bsegs _ ?X =>
    assert (W1' : forall ms, eq X ms -> evt bsegs _ ms) by (intros ms <-; exact W1) end.
  clear W1.
  assert (MK : cps bsegs (eq cf) (fun c' => exists (m1 : mem) (junk : list byte) (eff : SyscallEffect) (mo1 : Model),
      gnstepA (close_nodeA fd) mo0 eff mo1 [] /\ obsF mo1 (cfg_model c')
      /\ (eff = eff0 (wz 0) \/ eff = efferr EBADF)
      /\ ASTA RT Σ (fun _ => True)
           (eq (nretA (MSsvc (mkR (wz CL_RA) (wz (usp + -16)) gp tp t0 t1 t2 s0 s1 (wz fd) (wz 0) (wz 0) (wz 0) (wz 0)
                                  (wz 0) (wz 0) (wz 57) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                             F (wz 0xc272c) (wz 57) fc None m1 (seg_rom bsegs)) eff)) c'
      /\ munch [(usp + -16, usp)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1 /\ ART RT Σ m1
      /\ rw_cells bsegs m1 (usp + -16) [CB 8 junk; C8 ra] /\ stk bsegs m1 lo (usp + -16))).
  { eapply cps_seq; [eapply cps_conseq; [exact (asta_evt' RT AF Σ _ _ _ (pin_mat_stable PMc mo0 MST) W1') |
                                         intros c0 <-; exact HAp | intros c' H; exact H]|].
    apply cps_of_each. intros c1 Hc1.
    destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (m1 & junk & -> & MU1 & WM1 & MI1 & FR1 & ST1) & Hc1'). clear Hc1.
    assert (ART1 : ART RT Σ m1).
    { apply (af_frame RT AF Σ m m1 (usp - 16) ART0); [ul| |exact WM1].
      intros a Ha. apply MU1. cbn [outside]. split; [| exact I]. intros Hr. apply Ha. left. ul. }
    eapply cps_conseq; [exact (trap_closeG RT AF (close_nodeA fd) (close_keyA fd) Σ PMc mo0 _ c1 (close_nodeA_fdfs fd)
                                 (close_nodeA_nofs fd) (close_nodeA_nsafe fd) (close_nodeA_step fd ltac:(lia))
                                 Hc1' eq_refl (close_key_fd32_int fd Hfd)) | intros c0 <-; reflexivity |].
    intros c' (eff & mo1 & Hst & Ho & He & HA'). exists m1, junk, eff, mo1.
    split; [exact Hst|]. split; [exact Ho|]. split; [exact He|]. split; [exact HA'|].
    split; [exact MU1|]. split; [exact WM1|]. split; [exact MI1|]. split; [exact ART1|]. split; [exact FR1 | exact ST1]. }
  (* the post, at close's return to the caller *)
  assert (POST : forall (s' : GSt) (rr : Z + Z) (m' : mem) (c3 : config) (a0' : word) (Pfp : Z -> Prop)
      (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word),
      gfd_ok s' -> gs_p s' = gs_p s -> ghost_keep s s' ->
      ACP RT Σ usp Pfp m m' -> (forall x, Pfp x -> D_defs.ERRNO_A <= x < D_defs.ERRNO_A + 4) ->
      wmono bsegs m m' -> mem_inv bsegs m' -> stk bsegs m' lo usp -> ART RT Σ m' ->
      (match rr with inl v => v = 0 /\ a0' = wz 0 | inr _ => a0' = gzw (-1) end) ->
      errno_cellA m' ->
      ASTA RT Σ (fun _ => True)
        (eq (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3'
                     t4' t5' t6') F' (ret_pc ra) fc None m' (seg_rom bsegs))) c3 ->
      QQ rr s' c3).
  { intros s' rr m' c3 a0' Pfp t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F' GF' Ep GK ACm HPf WM' MI' ST'
      ART' RR EN' HA3.
    unfold QQ. exists Σ. split.
    - eapply asta_mono; [exact HA3|]. intros ms <-. split.
      + exists t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F', fc, m'.
        split; [reflexivity|]. split; [exact FRM|]. split.
        { split; [| exact (conj HTP (conj HLV (conj HCL (conj HCF HBD))))].
          apply (genvA_state_p c s s' m' O sp tp lo); [| exact GF' | exact Ep].
          split; [exact ST'|]. split; [exact LOSP|]. split; [exact LOI|]. split; [exact SPU|]. split; [exact MI'|].
          split; [exact GF|]. split; [exact OW|]. split; [exact CL|]. split; [exact CF|]. split; [exact ND|].
          split; [exact HD|]. split; [exact SH|]. split; [exact W|]. split; [exact N|]. split; [exact PS|].
          split; [exact CO|]. split; [exact FO|].
          apply (ACP_lib RT Σ usp Pfp m m' ACm LB). intros x Hx Hp. exact (lib_not_errno x Hx (HPf _ Hp)). }
        split.
        { split; [| split; [rewrite Ep; reflexivity | split; [rewrite Ep; reflexivity | exact GK]]].
          intros x Hx Hk Ho. split; [| apply WM'].
          destruct (Z_lt_le_dec x USTACK_TOP) as [Hu|Hu].
          - apply ACm; rewrite wa_unsigned by lia.
            + exact (keptA_aclient RT Σ c _ x HCL HCF Hk Hu).
            + intros Hp. unfold ERRNO_IV in Ho. cbn [outside fst snd] in Ho. destruct Ho as (Ho1 & _).
              apply Ho1. pose proof (HPf _ Hp) as H1. unfold D_defs.ERRNO_A, D_defs.TP_A in H1. unfold TP_A. lia.
          - rewrite (mem_inv_none_above m' (wa x) MI'), (mem_inv_none_above m (wa x) MI); [reflexivity | |];
              rewrite wa_unsigned by lia; exact Hu. }
        split.
        { intros x Hx. split; [| apply WM'].
          destruct (close_outside_fp_in O _ Hx) as ([q k] & Hin & Hq). cbn [fst snd] in Hq.
          assert (Hiv : In (gaddr q, gaddr q + k) (fp_of gaddr O))
            by (unfold fp_of; apply in_map_iff; exists (q, k); split; [reflexivity | exact Hin]).
          rewrite Forall_forall in OW. destruct (OW _ Hiv) as (K1 & _ & K3 & K4 & _). cbn [fst snd] in K1, K3, K4.
          apply ACm.
          + right; right; left. exists (gaddr q), k. split; [| lia].
            rewrite Forall_forall in HLV. exact (HLV _ Hin).
          + intros Hp. pose proof (HPf _ Hp). unfold D_defs.ERRNO_A, D_defs.TP_A, SEGTOP_A in *. lia. }
        split; [exact RR | exact EN'].
      + cbn [ms_mem]. split; [exact ART'|]. split; [exact MI'| exact ST'].
    - split; [reflexivity|]. split; [lia|]. split; [reflexivity|]. split; [reflexivity|]. split; [lia|].
      exact (live_keep_refl _ _ _). }
  (* the model: close's node *)
  change (if fd =? -1 then NCloseNeg else NClose fd) with (close_nodeA fd).
  apply (sysA _ _ _ s _ cf _ MK).
  intros c' (m1 & junk & eff & mo1 & Hst & Ho & He & HA1 & MU1 & WM1 & MI1 & ART1 & FR1 & ST1).
  exists eff, mo1. split; [exact Hst|]. split; [exact Ho|]. intros v Hd.
  assert (ENO1 : rw_cells bsegs m1 D_defs.ERRNO_A [C4 ve]).
  { apply (rw_cells_agree_nw bsegs m m1 _ _ ENOT). intros x Hx. cbn [cells_size csize Nat.add] in Hx. apply MU1.
    cbn [outside]. split; [| exact I]. unfold D_defs.ERRNO_A, D_defs.TP_A in Hx. ul. }
  assert (AC1 : ACP RT Σ usp (fun _ => False) m m1)
    by exact (ACP_munch_low RT AF Σ m m1 usp lo (usp + -16) usp ART0 LOW LOI SH ltac:(ul) ltac:(lia) MU1).
  destruct He as [-> | ->].
  - (* 0: the fd closed *)
    assert (Hd0 : dec_rz zero_ok (eff0 (wz 0)) = Some 0) by reflexivity.
    rewrite Hd0 in Hd. injection Hd as <-.
    replace (0 =? 0) with true by reflexivity.
    apply bindA. apply updA. cbv beta.
    set (s' := close_ghost (if fd =? -1 then 2 ^ 32 - 1 else fd) s).
    change (eff0 (wz 0)) with (mkEffect (wz 0) [] []) in HA1.
    rewrite nretA_svc, mkR_set_a0, pc_bdeec in HA1.
    pose proof (asta_pin RT Σ _ _ c' HA1) as HA1p.
    eapply (retA RT AF 0 s' _ Σ (fun _ => True) (cfg_model c') _ _ c' mat_stable_true HA1p).
    { intros ms <-. exact (closeA_walkB_ok usp ra gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
                             m1 lo junk ST1 LOI ltac:(lia) ltac:(ul) FR1 MI1). }
    intros c3 Hc3. cbv beta zeta.
    change (implMA bsegs node gnstepA obsF (mret (inl 0)) s' QQ c3).
    apply retF.
    destruct (ASTA_unpack RT Σ _ _ c3 Hc3) as (ms3 & ((u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6
                                                     & F6 & ->) & ST6) & Hc3').
    rewrite <- Esp in Hc3'.
    apply (POST s' (inl 0) m1 c3 (wz 0) (fun _ => False) u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 F6
             (gfd_ok_keep s s' (ghost_keep_close _ s) GF) eq_refl (ghost_keep_close _ s) AC1).
    + intros x [].
    + exact WM1.
    + exact MI1.
    + exact ST6.
    + exact ART1.
    + split; reflexivity.
    + exists ve. unfold D_defs.ERRNO_A, D_defs.TP_A in ENO1. unfold TP_A. exact ENO1.
    + exact (asta_true RT _ _ _ _ Hc3').
  - (* EBADF: -1, errno set *)
    assert (Hd9 : dec_rz zero_ok (efferr EBADF) = Some (-9)) by reflexivity.
    rewrite Hd9 in Hd. injection Hd as <-.
    replace (-9 =? 0) with false by reflexivity.
    change (efferr EBADF) with (mkEffect (errno_ret EBADF) [] []) in HA1.
    rewrite nretA_svc, mkR_set_a0, pc_bdeec, errno_ret_wz in HA1.
    change (- EBADF) with (-9) in HA1.
    pose proof (asta_pin RT Σ _ _ c' HA1) as HA1p.
    eapply (retA RT AF (-9) s _ Σ (fun _ => True) (cfg_model c') _ _ c' mat_stable_true HA1p).
    { intros ms <-. exact (closeA_walkB_ebadf usp ra gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
                             m1 lo ve junk ST1 LOI ltac:(lia) ltac:(ul) FR1
                             ltac:(rewrite EUT; unfold D_defs.ERRNO_A, D_defs.TP_A in ENO1; unfold TP_A; exact ENO1)
                             ltac:(rewrite EUT; unfold TP_A; lia) ltac:(rewrite EUT; unfold TP_A; lia) MI1). }
    intros c3 Hc3. cbv beta zeta.
    change (implMA bsegs node gnstepA obsF (mret (inr 9)) s QQ c3).
    apply retF.
    destruct (ASTA_unpack RT Σ _ _ c3 Hc3) as (ms3 & (m2 & ((u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4
                                                         & u5 & u6 & F6 & ->) & MU2 & WM2 & MI2 & ER2 & ST2)) & Hc3').
    rewrite EUT in MU2, ER2.
    assert (ART2 : ART RT Σ m2).
    { apply (af_frame RT AF Σ m1 m2 (usp - 32) ART1); [ul| |exact WM2].
      intros a Ha. apply MU2. cbn [outside]. split; [intros Hr; apply Ha; left; ul|].
      split; [| exact I]. intros Hr. apply Ha. right; left. apply D_clx.client_static_intro. unfold TP_A in Hr. lia. }
    rewrite <- Esp in Hc3'.
    apply (POST s (inr 9) m2 c3 (wz (-1)) (fun x => False \/ (TP_A + -164 <= x < TP_A + -164 + 4))
             u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 F6 GF eq_refl (ghost_keep_refl s)
             (ACP_trans RT Σ usp _ _ m m1 m2 AC1
                (ACP_munch2 RT AF Σ m1 m2 usp lo (usp + -32) (usp + -16) _ _ ART1 LOW LOI SH ltac:(ul) ltac:(lia) MU2))).
    + intros x [H|H]; [destruct H | unfold D_defs.ERRNO_A, D_defs.TP_A; unfold TP_A in H; lia].
    + exact (wmono_trans _ _ _ _ WM1 WM2).
    + exact MI2.
    + exact ST2.
    + exact ART2.
    + unfold gzw. apply bv_eq. vm_compute. reflexivity.
    + exists (wz 9). replace (TP_A - 164) with (TP_A + -164) by lia. exact ER2.
    + exact (asta_true RT _ _ _ _ Hc3').
Qed.

(** GzB/GzLibContractsB's [close_rd_cspecA] at the instance (gzclose_r's HCLOSE). *)
Theorem gA_close_rd_cspecA : forall rd_eof : GSt -> Z -> Prop,
  close_rd_cspecA GOPS gaddr genvA gframeA clA_live clA_frames RT gnstepA cpc_of cstack_of rd_eof.
Proof.
  intros rd_eof O fd Hfd. exact (gA_close_cspec rd_eof O fd ltac:(lia)).
Qed.

(** GzBW/GzWriteCallsB's [close_wr_cspecA] at the instance (gzclose_w's HCLOSE). *)
Theorem gA_close_wr_cspecA : forall wr_ok : GSt -> Z -> Prop,
  close_wr_cspecA GOPS gaddr genvA gframeA clA_live clA_frames RT gnstepA cpc_of cstack_of wr_ok.
Proof.
  intros wr_ok O fd Hfd. unfold in_int in Hfd. exact (gA_close_cspec wr_ok O fd ltac:(lia)).
Qed.

End CloseCInst.
