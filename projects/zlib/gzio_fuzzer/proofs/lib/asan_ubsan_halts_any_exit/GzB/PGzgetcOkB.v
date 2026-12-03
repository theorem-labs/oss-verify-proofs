(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface D_defs D_kit I_lift I_lkit Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRead GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzR Require Import GzReadContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzP Require Import GzHead14.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB GzReadContractsB GzKeepB GzReadKitB WalkB KitB PGzgetcB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzLibContractsB GzErrno14B.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAW Require Import GzPotA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** A read handle back as a read handle: its potential does not grow (GzPotA's [pot_keep]). *)
Lemma gc_pot_rd : forall {ptr DS IS : Type} (g g' : gzst ptr DS IS), g_mode g = GZ_READ -> g_mode g' = GZ_READ ->
  pot_keep (Some g) (Some g').
Proof.
  intros ptr DS IS g g' Hm Hm' ga gb E1 E2. injection E1 as <-. injection E2 as <-.
  split; [congruence|]. intros Hw. rewrite Hm in Hw. unfold GZ_READ, GZ_WRITE in Hw. lia.
Qed.

(** [pot_keep f (fst r)] at a return: the handle as it was, or a read handle back in read mode. *)
Local Ltac gc_pot :=
  cbn [fst snd];
  first [ exact (pot_keep_refl _)
        | (apply gc_pot_rd; first [ assumption | congruence
                                  | (cbn [pr_upd set_pos set_xnext set_have set_x set_past set_seek g_mode]; congruence) ]) ].

Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.

(** B twin (1.4 port): the head's [again] word.  1.4's [GzRel.gz_head] holds it in pad0's bytes [8,12) as
    [CB 4]; PGzgetcB's walks take it as the word cell [C4 (wz ag)].  Bytes-equal recasts, as GzBS/PGzrewindB's
    rwk_recast / rwk_cb_c4 do. *)
Lemma ggc_recast : forall (m : mem) A cs cs', rw_cells bsegs m A cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs ->
  rw_cells bsegs m A cs'.
Proof.
  intros m A cs cs' [[Hwf Hb] Hw] Hwf' Hbs. split; [split; [exact Hwf'| rewrite Hbs; exact Hb]|].
  rewrite <- (cells_bytes_length cs' Hwf'), Hbs, (cells_bytes_length cs Hwf). exact Hw.
Qed.

Lemma ggc_c4_of_cb4 : forall (m : mem) A pre post (w : word),
  rw_cells bsegs m A (pre ++ CB 4 (le4 w) :: post) -> rw_cells bsegs m A (pre ++ C4 w :: post).
Proof.
  intros m A pre post w H. pose proof H as [[Hwf _] _]. apply (ggc_recast m A _ _ H).
  - apply cells_wf_app in Hwf as [Hp [_ Hq]]. apply cells_wf_app. split; [exact Hp| split; [exact I| exact Hq]].
  - rewrite !cells_bytes_app. cbn [cells_bytes cbytes]. reflexivity.
Qed.

Lemma ggc_again_bytes : forall {ptr DS IS : Type} (g : gzst ptr DS IS) p, (16 <= length p)%nat ->
  firstn 4 (skipn 8 (pad0_14 g p)) = le4 (wz (g_again g)).
Proof.
  intros ptr DS IS g p L. do 16 (destruct p as [|? p]; [cbn in L; lia|]).
  unfold pad0_14. destruct (g_mode g =? GZ_READ); reflexivity.
Qed.

Lemma ggc_head14 : forall {ptr DS IS : Type} (g : gzst ptr DS IS) (m : mem) A have nxt pos mode fd path size want inp
    outp direct how start eof past level strategy reset skip seek err msg p pad1,
  rw_cells bsegs m A (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy
                              reset skip seek err msg (pad0_14 g p) pad1) ->
  rw_cells bsegs m A
    [C4 (wz have); CB 4 (firstn 4 (pad0_14 g p)); C8 (wz nxt); C8 (wz pos);
     C4 (wz mode); C4 (wz fd); C8 (wz path); C4 (wz size); C4 (wz want); C8 (wz inp); C8 (wz outp);
     C4 (wz direct); CB 4 (firstn 4 (skipn 4 (pad0_14 g p))); C4 (wz how); C4 (wz (g_again g));
     C8 (wz start); C4 (wz eof); C4 (wz past); C4 (wz level); C4 (wz strategy);
     C4 (wz reset); CB 4 pad1; C8 (wz skip); C4 (wz err); CB 4 (firstn 4 (skipn 12 (pad0_14 g p))); C8 (wz msg)].
Proof.
  intros until pad1. intros H.
  assert (L : (16 <= length p)%nat) by (eapply head_cells_pad0_len; exact H).
  unfold gz_head in H.
  change (rw_cells bsegs m A
    ([C4 (wz have); CB 4 (firstn 4 (pad0_14 g p)); C8 (wz nxt); C8 (wz pos);
      C4 (wz mode); C4 (wz fd); C8 (wz path); C4 (wz size); C4 (wz want); C8 (wz inp); C8 (wz outp);
      C4 (wz direct); CB 4 (firstn 4 (skipn 4 (pad0_14 g p))); C4 (wz how)]
     ++ CB 4 (firstn 4 (skipn 8 (pad0_14 g p))) ::
     [C8 (wz start); C4 (wz eof); C4 (wz past); C4 (wz level); C4 (wz strategy);
      C4 (wz reset); CB 4 pad1; C8 (wz skip); C4 (wz err); CB 4 (firstn 4 (skipn 12 (pad0_14 g p))); C8 (wz msg)]))
    in H.
  rewrite (ggc_again_bytes g p L) in H.
  exact (ggc_c4_of_cb4 m A _ _ (wz (g_again g)) H).
Qed.

Lemma ggc_cb4_of_c4 : forall (m : mem) A pre post (w : word) (B : list byte), B = le4 w ->
  rw_cells bsegs m A (pre ++ C4 w :: post) -> rw_cells bsegs m A (pre ++ CB 4 B :: post).
Proof.
  intros m A pre post w B EB H. pose proof H as [[Hwf _] _]. apply (ggc_recast m A _ _ H).
  - apply cells_wf_app in Hwf as [Hp [_ Hq]]. apply cells_wf_app. split; [exact Hp| split; [|exact Hq]].
    subst B. reflexivity.
  - rewrite !cells_bytes_app. cbn [cells_bytes cbytes]. subst B. reflexivity.
Qed.

(** The walks' head (again as a word cell) back as gz_head over pad0_14. *)
Lemma ggc_head14_back : forall {ptr DS IS : Type} (g : gzst ptr DS IS) (m : mem) A have nxt pos mode fd path size want
    inp outp direct how start eof past level strategy reset skip seek err msg p pad1 ag,
  (16 <= length p)%nat -> g_again g = ag ->
  rw_cells bsegs m A
    [C4 (wz have); CB 4 (firstn 4 (pad0_14 g p)); C8 (wz nxt); C8 (wz pos);
     C4 (wz mode); C4 (wz fd); C8 (wz path); C4 (wz size); C4 (wz want); C8 (wz inp); C8 (wz outp);
     C4 (wz direct); CB 4 (firstn 4 (skipn 4 (pad0_14 g p))); C4 (wz how); C4 (wz ag);
     C8 (wz start); C4 (wz eof); C4 (wz past); C4 (wz level); C4 (wz strategy);
     C4 (wz reset); CB 4 pad1; C8 (wz skip); C4 (wz err); CB 4 (firstn 4 (skipn 12 (pad0_14 g p))); C8 (wz msg)] ->
  rw_cells bsegs m A (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy
                              reset skip seek err msg (pad0_14 g p) pad1).
Proof.
  intros until ag. intros L Hag H. subst ag. unfold gz_head.
  change (rw_cells bsegs m A
    ([C4 (wz have); CB 4 (firstn 4 (pad0_14 g p)); C8 (wz nxt); C8 (wz pos);
      C4 (wz mode); C4 (wz fd); C8 (wz path); C4 (wz size); C4 (wz want); C8 (wz inp); C8 (wz outp);
      C4 (wz direct); CB 4 (firstn 4 (skipn 4 (pad0_14 g p))); C4 (wz how)]
     ++ CB 4 (firstn 4 (skipn 8 (pad0_14 g p))) ::
     [C8 (wz start); C4 (wz eof); C4 (wz past); C4 (wz level); C4 (wz strategy);
      C4 (wz reset); CB 4 pad1; C8 (wz skip); C4 (wz err); CB 4 (firstn 4 (skipn 12 (pad0_14 g p))); C8 (wz msg)])).
  apply (ggc_cb4_of_c4 m A _ _ (wz (g_again g))); [exact (ggc_again_bytes g p L)| exact H].
Qed.

(** B twin (1.4 port): 1.4's entry test, both halves ([Gz.GzRead.read_blocked]: no stall, nothing buffered). *)
Lemma ggc_not_reading14 : forall {ptr DS IS : Type} (g : gzst ptr DS IS), not_reading g = true ->
  g_mode g <> GZ_READ \/ (g_err g <> 0 /\ g_err g <> -5 /\ g_again g = 0 /\ x_have (g_x g) = 0).
Proof.
  intros ptr DS IS g H. unfold not_reading in H. apply orb_true_iff in H. destruct H as [H|H].
  - left. intros E. rewrite E, Z.eqb_refl in H. discriminate H.
  - right. unfold read_blocked in H. apply andb_true_iff in H. destruct H as [H Hh].
    apply andb_true_iff in H. destruct H as [H Ha].
    apply negb_true_iff in H. apply orb_false_iff in H. destruct H as [H1 H2].
    apply Z.eqb_neq in H1, H2. apply Z.eqb_eq in Ha, Hh. unfold Z_OK, Z_BUF_ERROR in H1, H2.
    repeat split; assumption.
Qed.

(** B twin: gzgetc's __asan_stack_malloc_0 call takes B/RT_iface's [stack_malloc_contract] by name.  In
    the both world (G's v11f) it already has the form the ASan text's stand-in pair stated (ret_st returns with the
    caller's fcsr), so no stand-in pair is needed here. *)

Section Head.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (B RA1 D E E2 RA2 STR : Z).
Hypothesis PCS : ggc_pcs B RA1 D E E2 RA2 STR.
Hypothesis SM0 : stack_malloc_contract RT 0.
Variables (Σ : rts RT) (PMc : Model -> Prop).
Variables (ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem).
Variables (usp lo : Z).
Hypothesis FDO : fdfs_only PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis HA0 : ART RT Σ m.
Hypothesis MI0 : mem_inv bsegs m.
Hypothesis STK0 : stk bsegs m lo usp.
Hypothesis LOU : lo + 112 + RT_STACK <= usp.
Hypothesis USPH : usp + 16 <= USTACK_TOP.
Hypothesis USP16 : usp mod 16 = 0.
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Hypothesis FRMAX : (length (rt_frames RT Σ) < FRAMES_MAX)%nat.
Hypothesis CRED : 1 <= rt_credit RT Σ.
Hypothesis TPA : tp = wz TP_A.

Definition ggc_saved : list cell := [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(** What the head leaves at the NULL test: the runtime with the fake frame [f] pushed, the frame from [sp1] (its
    slot at [sp1 + 8] holding [f]) and the saved registers at [usp - 80], the fake frame's descriptor and the local
    byte's shadow, and the client's memory at [Σ] unchanged. *)
Definition GGC_H (Σ1 : rts RT) (sp1 f : Z) (m3 : mem) : Prop :=
  rt_frames RT Σ1 = (f, 0%nat) :: rt_frames RT Σ /\ rt_live RT Σ1 = rt_live RT Σ /\ rt_sp0 RT Σ1 = rt_sp0 RT Σ
  /\ rt_vsh RT Σ1 = rt_vsh RT Σ
  /\ rt_credit RT Σ1 = rt_credit RT Σ - 1
  /\ ART RT Σ1 m3 /\ mem_inv bsegs m3 /\ wmono bsegs m m3
  /\ (sp1 = usp - 96 \/ sp1 = usp - 112) /\ sp1 mod 32 = 0
  /\ 0 < f /\ f mod 64 = 0 /\ f + 64 <= rt_sp0 RT Σ - STACK_WIN /\ (f + 64 <= 0x7fff7000 \/ 0x10007fff8000 <= f)
  /\ stk bsegs m3 lo sp1
  /\ (exists j0 jg, rw_cells bsegs m3 sp1 [CB 8 j0; C8 (wz f)]
                   /\ rw_cells bsegs m3 (sp1 + 16) [CB (Z.to_nat (usp + -80 - (sp1 + 16))) jg])
  /\ rw_cells bsegs m3 (usp + -80) ggc_saved
  /\ rw_cells bsegs m3 f (ggc_hd B STR) /\ rw_cells bsegs m3 (f ≫ 3 + 2147450880) ggc_sh
  /\ agree_on (aclient (rt_live RT Σ) (rt_frames RT Σ) usp) m m3.

Lemma ggc_head : forall t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                                         s10 s11 t3 t4 t5 t6 F fc B m)))
    (fun cf => exists (Σ1 : rts RT) (sp1 f : Z) (m3 : mem) (t0' t1' t2' a4' a5' a6' a7' t3' t4' t5' t6' : word) F',
       ASTA RT Σ1 PMc (eq (MS (mkR (wz RA1) (wz sp1) gp tp t0' t1' t2' (wz usp) (wz sp1) (wz (-1)) (wz STR) (wz B)
                                   (wz (-13)) a4' a5' a6' a7' (wz f) a0 s4 (wz f) (wz SHB)
                                   (wz (f ≫ 3 + 2147450880)) s8 s9 s10 s11 t3' t4' t5' t6')
                              F' (wz D) fc None m3 (seg_rom bsegs))) cf
       /\ GGC_H Σ1 sp1 f m3).
Proof.
  intros. intros T c Hc Hk.
  pose proof (af_sp0_range RT AF Σ m HA0) as SP0R. pose proof (af_sp0_win RT AF Σ m HA0) as SPW.
  assert (A32 : usp mod 32 = 0 \/ usp mod 32 = 16) by (clear - USP16; Z.div_mod_to_equations; lia).
  assert (EUSP : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; ul).
  assert (CC : client_consts m) by exact (af_client_consts RT AF Σ m HA0).
  assert (LOS : 0x7fff7f800000 <= lo) by ul.

  assert (MID : forall (sp1 : Z) (m1 : mem) (j0 jx jg : list byte),
    (sp1 = usp - 96 \/ sp1 = usp - 112) -> sp1 mod 32 = 0 ->
    munch [(sp1, usp)] m m1 -> wmono bsegs m m1 -> mem_inv bsegs m1 -> stk bsegs m1 lo sp1 ->
    rw_cells bsegs m1 sp1 [CB 8 j0; CB 8 jx] -> rw_cells bsegs m1 (sp1 + 16) [CB (Z.to_nat (usp + -80 - (sp1 + 16))) jg] ->
    rw_cells bsegs m1 (usp + -80) ggc_saved ->
    forall cf, ASTA RT Σ PMc (eq (entry_st (wz RA1) (wz sp1) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz 64) (wz 859512) (wz 1)
                                   a3 a4 a5 a6 a7 s2 a0 s4 s5 (wz SHB) s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
                                   (e_stack_malloc 0) m1)) cf ->
    rz bsegs cf T).
  { intros sp1 m1 j0 jx jg HSP SP32 MU1 WM1 MI1 ST1 SL1 GAP1 SAV1 cf Hcf. clear A32.
    assert (EUB : bv_unsigned (wz sp1) = sp1) by (apply unsigned_lit; ul).
    assert (ART1 : ART RT Σ m1).
    { apply (af_frame RT AF Σ m m1 sp1 HA0 ltac:(ul)); [| exact WM1]. intros a Ha. apply MU1. cbn [outside]. split; [| exact I].
      intros R. apply Ha. left. ul. }
    eapply (cps_realizes bsegs _ _ _ cf).
    { eapply (SM0 Σ PMc (wz RA1) (wz sp1) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz 64) (wz 859512) (wz 1) a3 a4 a5 a6 a7
                s2 a0 s4 s5 (wz SHB) s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 lo FDO MST).
      - left; reflexivity.
      - rewrite TPA. reflexivity.
      - exact FRMAX.
      - exact CRED.
      - exact ART1.
      - exact MI1.
      - unfold call_ok. rewrite EUB. split; [exact ST1|]. split; [exact LOW|]. split; [ul|]. split; [ul|].
        clear - SP32. Z.div_mod_to_equations. lia. }
    { exact Hcf. }
    intros cf2 (Σ1 & f & Hc2 & FRS1 & LV1 & SP1 & VS1 & CR1 & F0' & F64 & FUT).
    destruct (ASTA_unpack RT Σ1 _ _ cf2 Hc2) as (ms2 & (m2 & RS2 & (ART2 & MI2 & WM2 & ST2) & PR2 & WF2 & WS2) & Hc2').
    clear Hc2.
    destruct RS2 as (w0 & w1 & w2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 & F2 & ->).
    rewrite EUB in ST2, PR2.
    change (fs_size 0) with 64 in WF2, WS2, FUT. change (64 - 8) with 56 in WF2. change (64 / 8) with 8 in WS2.
    assert (INF : In (f, 0%nat) (rt_frames RT Σ1)) by (rewrite FRS1; left; reflexivity).
    pose proof (af_frames_range RT AF Σ1 m2 f 0 ART2 INF) as (_ & FR1' & _ & FRA).
    change (fs_size 0) with 64 in FR1', FRA. rewrite SP1 in FR1'.
    pose proof (af_frames_hi RT AF Σ1 m2 f 0 ART2 INF) as FPL. change (fs_size 0) with 64 in FPL.

    set (AC := aclient (rt_live RT Σ) (rt_frames RT Σ) usp).
    assert (ACL : forall x, AC x -> usp <= x \/ x < lo).
    { intros x Hx. exact (aclient_low' RT AF Σ m _ _ usp lo x HA0 LOW (fun e H => H) (fun e H => H) Hx). }
    assert (AG01 : agree_on AC m m1).
    { apply (agree_of_munch _ _ _ _ MU1). intros x Hx. cbn [outside]. split; [| exact I]. destruct (ACL x Hx); ul. }
    assert (AG12 : agree_on AC m1 m2).
    { apply (agree_of_pres _ _ _ _ _ _ PR2). intros x Hx.
      apply (aclient_mono (rt_live RT Σ) (rt_frames RT Σ) usp); [exact Hx| intros e He; exact He| intros e He; exact He| lia]. }

    destruct (wr_at_rw_CB m2 f 24 (wr_at_sub m2 f 56 f 24 WF2 ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia)) as (jh & HDR).
    destruct (wr_at_rw_CB m2 (shad f) 8 WS2 ltac:(lia)) as (js8 & SHF).
    change (Z.to_nat 24) with 24%nat in HDR. change (Z.to_nat 8) with 8%nat in SHF.
    assert (E3 : f ≫ 3 = f / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
    unfold shad, SHB in SHF. rewrite <- E3 in SHF.
    assert (STKL : forall y, sp1 <= y < usp -> aclient (rt_live RT Σ) (rt_frames RT Σ) sp1 y) by (intros y Hy; left; ul).
    assert (SL2 : rw_cells bsegs m2 sp1 [CB 8 j0; CB 8 jx]).
    { apply (rw_cells_agree_nw bsegs m1 m2 _ _ SL1). apply (agree_of_pres _ _ _ _ _ _ PR2). intros y Hy. apply STKL.
      cbn [cells_size csize Nat.add] in Hy. lia. }
    assert (GAP2 : rw_cells bsegs m2 (sp1 + 16) [CB (Z.to_nat (usp + -80 - (sp1 + 16))) jg]).
    { apply (rw_cells_agree_nw bsegs m1 m2 _ _ GAP1). apply (agree_of_pres _ _ _ _ _ _ PR2). intros y Hy. apply STKL.
      cbn [cells_size csize] in Hy. rewrite Nat.add_0_r, Z2Nat.id in Hy by lia. lia. }
    assert (SAV2 : rw_cells bsegs m2 (usp + -80) ggc_saved).
    { apply (rw_cells_agree_nw bsegs m1 m2 _ _ SAV1). apply (agree_of_pres _ _ _ _ _ _ PR2). intros y Hy. apply STKL.
      unfold ggc_saved in Hy. cbn [cells_size csize Nat.add] in Hy. lia. }
    change [CB 8 j0; CB 8 jx] with ([CB 8 j0] ++ [CB 8 jx]) in SL2.
    apply rw_cells_app in SL2 as (SLa & SLb). cbn [cells_size csize Nat.add] in SLb. change (Z.of_nat 8) with 8 in SLb.

    eapply (cps_realizes bsegs _ _ T cf2). 2: exact Hc2'.
    { eapply (asta_evt' RT AF Σ1 PMc _ _ MST). intros ms0 <-.
      pose proof (ggc_pcs_facts _ _ _ _ _ _ _ PCS) as (PFB & PF1e & PF1 & PF2e & PF2). replace (ret_pc (wz RA1)) with (wz RA1) by (symmetry; apply ret_pc_even; [lia | exact PF1e]).
      exact (gzgetc_wfr B RA1 D E E2 RA2 STR sp1 usp f gp tp w0 w1 w2 e1 e2 e3 e4 e5 e6 e7 s2 a0 s4 s5 s7 s8 s9 s10 s11 w3 w4 w5 w6 F2 fc m2
               jx jh js8 PCS F0' F64 ltac:(ul) SP32 ltac:(ul) ltac:(ul) ltac:(ul) ltac:(ul) ltac:(ul) FPL SLb HDR SHF MI2). }
    cbv beta. intros cf3 Hc3.
    destruct (ASTA_unpack RT Σ1 _ _ cf3 Hc3) as (ms3 & (m3 & -> & MU3 & WM3 & MI3 & SLb3 & HDR3 & SHF3) & Hc3'). clear Hc3.
    assert (Hsh : 0 <= f ≫ 3 < 2 ^ 44) by (rewrite E3; split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; ul]).
    assert (Hf8 : 8 * (f ≫ 3) <= f < 8 * (f ≫ 3) + 8) by (rewrite E3; Z.div_mod_to_equations; lia).
    assert (ART3 : ART RT Σ1 m3).
    { apply (ART_of_munch RT AF Σ1 m2 m3 _ lo ART2 ltac:(rewrite SP1; exact LOW) MU3 WM3).
      apply wclient_cons; [intros x Hx; left; ul|].
      apply wclient_cons; [intros x Hx; right; right; right; left; exists f, 0%nat; split; [exact INF| change (fs_size 0) with 64; lia]|].
      apply wclient_cons; [| apply wclient_nil].
      intros x Hx; right; right; right; right; exists f, 0%nat; split; [exact INF|].
      change (fs_size 0) with 64. rewrite (shad_add f 64) by lia. change (64 / 8) with 8. unfold shad, SHB. rewrite <- E3. lia. }
    assert (AG23 : agree_on AC m2 m3).
    { apply (agree_of_munch _ _ _ _ MU3). intros x Hx. cbn [outside].
      destruct (newframe_apart RT AF Σ Σ1 m2 f 0 usp x ART2 FRS1 LV1 SP1 ltac:(ul) Hx) as [N1 N2].
      change (fs_size 0) with 64 in N1, N2. rewrite (shad_add f 64) in N2 by lia. change (64 / 8) with 8 in N2.
      unfold shad, SHB in N2. rewrite <- E3 in N2.
      destruct (ACL x Hx) as [K|K]; clear - N1 N2 K HSP LOU; repeat split; ul. }
    assert (AG03 : agree_on AC m m3) by (eapply agree_trans; [eapply agree_trans; [exact AG01| exact AG12]| exact AG23]).
    assert (SLa3 : rw_cells bsegs m3 sp1 [CB 8 j0]).
    { eapply (rw_cells_transport bsegs _ m2 m3); [exact SLa| exact MU3| exact WM3|]. cbn [cells_size csize Nat.add disjoint_from]. ul. }
    assert (GAP3 : rw_cells bsegs m3 (sp1 + 16) [CB (Z.to_nat (usp + -80 - (sp1 + 16))) jg]).
    { eapply (rw_cells_transport bsegs _ m2 m3); [exact GAP2| exact MU3| exact WM3|]. cbn [cells_size csize disjoint_from].
      rewrite Nat.add_0_r, Z2Nat.id by lia. ul. }
    assert (SAV3 : rw_cells bsegs m3 (usp + -80) ggc_saved).
    { eapply (rw_cells_transport bsegs _ m2 m3); [exact SAV2| exact MU3| exact WM3|]. unfold ggc_saved.
      cbn [cells_size csize Nat.add disjoint_from]. ul. }
    assert (STK3 : stk bsegs m3 lo sp1) by (eapply stk_transport_disjoint; [exact ST2| exact MU3| exact WM3| cbn [disjoint_from]; ul]).
    apply Hk. exists Σ1, sp1, f, m3, w0, w1, w2, e4, e5, e6, e7, w3, w4, w5, w6, F2. split; [exact Hc3'|].
    unfold GGC_H. split; [exact FRS1|]. split; [exact LV1|]. split; [exact SP1|]. split; [exact VS1|]. split; [exact CR1|].
    split; [exact ART3|]. split; [exact MI3|]. split; [eapply wmono_trans; [eapply wmono_trans; [exact WM1| exact WM2]| exact WM3]|].
    split; [exact HSP|]. split; [exact SP32|]. split; [exact F0'|]. split; [exact F64|]. split; [ul|].
    split; [exact FPL|]. split; [exact STK3|].
    split; [exists j0, jg; split; [apply (proj2 (rw_cells_app m3 sp1 [CB 8 j0] [C8 (wz f)])); split; [exact SLa3|];
                                    cbn [cells_size csize Nat.add]; change (Z.of_nat 8) with 8; exact SLb3| exact GAP3]|].
    split; [exact SAV3|]. split; [exact HDR3|]. split; [exact SHF3| exact AG03]. }

  destruct A32 as [A32|A32].
  - pose proof (gzgetc_wpro0 B RA1 D E E2 RA2 STR usp lo ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                  F fc m PCS STK0 ltac:(ul) LOS ltac:(ul) A32 CC MI0) as W.
    eapply (cps_realizes bsegs _ _ T c (asta_evt' RT AF Σ PMc _ _ MST (fun ms0 (E : _ = ms0) => eq_ind _ (evt bsegs _) W ms0 E)) Hc).
    intros cf1 Hc1. destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & (m1 & j & -> & MU1 & WM1 & MI1 & ST1 & FR1) & Hc1').
    clear Hc1 W.
    change (rw_cells bsegs m1 (usp + -96) (([] ++ [C8 (wz 0)] ++ [CB 8 j]) ++ ggc_saved)) in FR1.
    apply rw_cells_app in FR1 as (FRa & SAV1). cbn [cells_size csize Nat.add app] in SAV1.
    replace (usp + -96 + Z.of_nat 16) with (usp + -80) in SAV1 by lia.
    apply (rw_cells_merge bsegs m1 _ [] [C8 (wz 0)] [CB 8 j]) in FRa. cbn [app cells_size csize cells_bytes cbytes Nat.add] in FRa.
    replace (usp - 96) with (usp + -96) in MU1 by lia.
    apply (MID (usp + -96) m1 _ j [] ltac:(lia) ltac:(clear - A32; Z.div_mod_to_equations; lia) MU1 WM1 MI1 ST1 FRa);
      [| exact SAV1| exact Hc1'].
    replace (Z.to_nat (usp + -80 - (usp + -96 + 16))) with 0%nat by lia. apply rw_cells_CB0; ul.
  - pose proof (gzgetc_wpro16 B RA1 D E E2 RA2 STR usp lo ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                  F fc m PCS STK0 ltac:(ul) LOS ltac:(ul) A32 CC MI0) as W.
    eapply (cps_realizes bsegs _ _ T c (asta_evt' RT AF Σ PMc _ _ MST (fun ms0 (E : _ = ms0) => eq_ind _ (evt bsegs _) W ms0 E)) Hc).
    intros cf1 Hc1. destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & (m1 & jg0 & j & -> & MU1 & WM1 & MI1 & ST1 & FR1) & Hc1').
    clear Hc1 W.
    change (rw_cells bsegs m1 (usp + -112) ([CB 16 jg0] ++ (([] ++ [C8 (wz 0); CB 8 j] ++ []) ++ ggc_saved))) in FR1.
    apply rw_cells_app in FR1 as (FRa & FR1). cbn [cells_size csize Nat.add] in FR1.
    replace (usp + -112 + Z.of_nat 16) with (usp + -112 + 16) in FR1 by lia.
    apply rw_cells_app in FR1 as (GAP1 & SAV1). cbn [cells_size csize Nat.add app] in SAV1.
    replace (usp + -112 + 16 + Z.of_nat 16) with (usp + -80) in SAV1 by lia.
    apply (rw_cells_merge bsegs m1 _ [] [C8 (wz 0); CB 8 j] []) in GAP1. cbn [app cells_size csize cells_bytes cbytes Nat.add] in GAP1.
    apply (rw_cells_split_CB bsegs _ _ [] 16 _ [] [8; 8]%nat) in FRa; [| reflexivity]. cbn [mk_CB_cells app] in FRa.
    replace (usp - 112) with (usp + -112) in MU1 by lia.
    apply (MID (usp + -112) m1 _ _ (cells_bytes [C8 (wz 0); CB 8 j]) ltac:(lia) ltac:(clear - A32; Z.div_mod_to_equations; lia) MU1 WM1 MI1 ST1 FRa);
      [| exact SAV1| exact Hc1'].
    replace (Z.to_nat (usp + -80 - (usp + -112 + 16))) with 16%nat by lia. exact GAP1.
Qed.

End Head.

(** The tail: from the body's end (0xa1fc0), the release's first half, the frame's release in the runtime
    ([af_frame_release]: its flag byte), the second half, to gzgetc's return, at the runtime with the frame popped. *)
Section Tail.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (B RA1 D E E2 RA2 STR : Z).
Hypothesis PCS : ggc_pcs B RA1 D E E2 RA2 STR.
Variables (Σ2 : rts RT) (PMc : Model -> Prop).
Variables (cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 : word).
Variables (usp lo f : Z) (fr : list (Z * nat)).
Hypothesis MST : mat_stable PMc.
Hypothesis FRS2 : rt_frames RT Σ2 = (f, 0%nat) :: fr.
Hypothesis LOW2 : rt_sp0 RT Σ2 - STACK_WIN <= lo.
Hypothesis LOU : lo + 112 + RT_STACK <= usp.
Hypothesis USPH : usp + 16 <= USTACK_TOP.
Hypothesis F0 : 0 < f.
Hypothesis F64 : f mod 64 = 0.
Hypothesis FLO : f + 64 <= lo.
Hypothesis FPL : f + 64 <= 0x7fff7000 \/ 0x10007fff8000 <= f.

Lemma ggc_tail : forall (v ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s4 s6 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m4 : mem) (jh js : list byte),
  ART RT Σ2 m4 -> mem_inv bsegs m4 ->
  rw_cells bsegs m4 f [CB 8 jh] -> rw_cells bsegs m4 (f ≫ 3 + 2147450880) [CB 8 js] ->
  rw_cells bsegs m4 (usp + -80) [C8 cs8; C8 cs7; C8 cs6; C8 cs5; C8 cs4; C8 cs3; C8 cs2; C8 cs1; C8 cs0; C8 cra] ->
  cps bsegs (ASTA RT Σ2 PMc (eq (MS (mkR ra sp gp tp t0 t1 t2 (wz usp) s1 v a1 a2 a3 a4 a5 a6 a7 (wz f) s2 s4 (wz f) s6
                                         (wz (f ≫ 3 + 2147450880)) s8 s9 s10 s11 t3 t4 t5 t6)
                                    F (wz E) fc None m4 (seg_rom bsegs))))
    (fun cf => exists (Σ3 : rts RT) (m6 : mem) (fl : Z),
       ASTA RT Σ3 PMc (eq (MS (mkR cra (wz usp) gp tp t0 t1 t2 cs0 cs1 v (wz fl) a2 a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5 cs6
                                   cs7 cs8 s9 s10 s11 t3 t4 t5 t6)
                              F (ret_pc cra) fc None m6 (seg_rom bsegs))) cf
       /\ rt_frames RT Σ3 = fr /\ rt_live RT Σ3 = rt_live RT Σ2 /\ rt_sp0 RT Σ3 = rt_sp0 RT Σ2
       /\ rt_vsh RT Σ3 = rt_vsh RT Σ2
       /\ rt_credit RT Σ3 = rt_credit RT Σ2
       /\ ART RT Σ3 m6 /\ mem_inv bsegs m6 /\ wmono bsegs m4 m6
       /\ munch [(f, f + 8); (f ≫ 3 + 2147450880, f ≫ 3 + 2147450880 + 8); (fl, fl + 1)] m4 m6
       /\ ~ aclient (rt_live RT Σ2) (rt_frames RT Σ2) USTACK_TOP fl /\ 0 < fl /\ fl + 1 <= rt_sp0 RT Σ2 - STACK_WIN
       /\ rw_cells bsegs m6 (usp + -80) [C8 cs8; C8 cs7; C8 cs6; C8 cs5; C8 cs4; C8 cs3; C8 cs2; C8 cs1; C8 cs0; C8 cra]).
Proof.
  intros until js. intros ART4 MI4 HD4 SH4 SAV4. intros T c Hc Hk.
  assert (E3 : f ≫ 3 = f / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  pose proof (af_sp0_range RT AF Σ2 m4 ART4) as SP0R. pose proof (af_sp0_win RT AF Σ2 m4 ART4) as SPW.
  assert (Hsh : 0 <= f ≫ 3 < 2 ^ 44) by (rewrite E3; split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; ul]).
  assert (INF : In (f, 0%nat) (rt_frames RT Σ2)) by (rewrite FRS2; left; reflexivity).
  eapply (cps_realizes bsegs _ _ T c). 2: exact Hc.
  { eapply (asta_evt' RT AF Σ2 PMc _ _ MST). intros ms0 <-.
    exact (gzgetc_wep1 B RA1 D E E2 RA2 STR f v ra sp gp tp t0 t1 t2 (wz usp) s1 a1 a2 a3 a4 a5 a6 a7 s2 s4 s6 s8 s9 s10 s11 t3 t4 t5 t6 F fc m4
             jh js PCS F0 F64 ltac:(ul) FPL HD4 SH4 MI4). }
  (* the walk's end *)
  cbv beta. intros c5 Hc5.
  destruct (ASTA_unpack RT Σ2 _ _ c5 Hc5) as (ms5 & (m5 & -> & MU5 & WM5 & MI5 & HD5 & SH5) & Hc5'). clear Hc5.
  assert (ART5 : ART RT Σ2 m5).
  { apply (ART_of_munch RT AF Σ2 m4 m5 _ lo ART4 LOW2 MU5 WM5).
    apply wclient_cons; [intros x Hx; right; right; right; left; exists f, 0%nat; split; [exact INF| change (fs_size 0) with 64; lia]|].
    apply wclient_cons; [| apply wclient_nil].
    intros x Hx; right; right; right; right; exists f, 0%nat; split; [exact INF|].
    change (fs_size 0) with 64. rewrite (shad_add f 64) by lia. change (64 / 8) with 8. unfold shad, SHB. rewrite <- E3. lia. }
  destruct (af_frame_release RT AF Σ2 m5 f 0 fr ART5 FRS2) as (Σ3 & fl & FL1 & FLN & FL0 & FLH & RF & CONT).
  change (fs_size 0) with 64 in RF. replace (f + 64 - 8) with (f + 56) in RF by lia.
  assert (SAV5 : rw_cells bsegs m5 (usp + -80) [C8 cs8; C8 cs7; C8 cs6; C8 cs5; C8 cs4; C8 cs3; C8 cs2; C8 cs1; C8 cs0; C8 cra]).
  { eapply (rw_cells_transport bsegs _ m4 m5); [exact SAV4| exact MU5| exact WM5|]. cbn [cells_size csize Nat.add disjoint_from]. ul. }
  eapply (cps_realizes bsegs _ _ T c5). 2: exact Hc5'.
  { eapply (asta_evt' RT AF Σ2 PMc _ _ MST). intros ms0 <-.
    exact (gzgetc_wep2 B RA1 D E E2 RA2 STR f fl usp v cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 ra sp gp tp t0 t1 t2 s1 (wz (-11)) a2 a3 a4 a5 a6 a7
             s2 s4 (wz f) s6 (wz (f ≫ 3 + 2147450880)) s8 s9 s10 s11 t3 t4 t5 t6 F fc m5 (Z_to_bv 8 1)
             PCS F0 ltac:(ul) FL0 ltac:(ul) ltac:(ul) RF FL1 SAV5 MI5). }
  (* the return *)
  cbv beta. intros c6 Hc6.
  destruct (ASTA_unpack RT Σ2 _ _ c6 Hc6) as (ms6 & (m6 & -> & MU6 & WM6 & MI6 & FL6 & SAV6) & Hc6'). clear Hc6.
  destruct (CONT m6 MU6 WM6 FL6) as (ART6 & FRS3 & LV3 & SP3 & VS3 & CR3 & AL3 & ARTM3).
  apply Hk. exists Σ3, m6, fl.
  split; [exact (ASTA_switch RT Σ2 Σ3 PMc _ _ Hc6' AL3 ARTM3)|].
  split; [exact FRS3|]. split; [exact LV3|]. split; [exact SP3|]. split; [exact VS3|]. split; [exact CR3|].
  split; [exact ART6|]. split; [exact MI6|]. split; [exact (wmono_trans bsegs _ _ _ WM5 WM6)|].
  split.
  { intros a Ha. cbn [outside] in Ha. destruct Ha as (O1 & O2 & O3 & _).
    rewrite (MU6 a ltac:(cbn [outside]; split; [exact O3| exact I])).
    apply MU5. cbn [outside]. split; [exact O1|]. split; [exact O2| exact I]. }
  split; [exact FLN|]. split; [exact FL0|]. split; [exact FLH| exact SAV6].
Qed.

End Tail.

(** The contract: gzgetc's walk between head and tail, by its model path. *)
(** B twin: on both, gzgetc_ is a 4-byte stub, B 0x8b550 = `j 0x8b1ac`: one step to
    gzgetc's entry, the registers unchanged. *)
Lemma gzgetc_wstub : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  evt bsegs (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc 0x8b16c m)) (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc 0x8b510 m).
Proof. intros. unfold entry_st. zstep. apply evt_done. reflexivity. Qed.

Section Main.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Variable gfuel : nat.
Variables (pc_of stack_of : gz_fn -> Z).
Hypothesis Hpcr : pc_of FGz_read = GZ_RD_A.
Hypothesis Hs0 : 0 <= stack_of FGz_read.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable rd_eof : St -> Z -> Prop.
Hypothesis Hlaws : env_laws bsegs addr env frame client.
Hypothesis Hzrd : zrd_keep_law bsegs addr zrd dblocks.
Hypothesis Hzri : zri_keep_law bsegs addr zri iblocks.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis SM0 : stack_malloc_contract RT 0.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variables (fk_of : gz_fn -> nat) (cr_of : gz_fn -> Z) (lv_of : gz_fn -> nat).
Hypothesis Hcr0 : 0 <= cr_of FGz_read.
Hypothesis HlawA : law_A_keep addr env frame cl_live cl_frames RT.
(** errno's cell at every env (GzB/GzErrno14B). *)
Hypothesis law_errno_cellA : errno_cell_lawA addr env.

Local Notation owned := (GzContracts.owned dblocks iblocks).
Local Notation gzh := (gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation rapi := (res_api bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation rdok := (GzReadContracts.rd_ok rd_eof).

(** The finish: from the body's end, the tail, then the contract's post. The env comes back by [law_A_keep] from
    the entry ([Σ], [m]) and the current point ([Σ2], [m4]): the fake frame is fresh at [Σ], the flag byte is
    outside the client's memory at [Σ2]. *)
Lemma ggc_finish : forall (B RA1 D E E2 RA2 STR cr : Z) (lv : nat)
    (f0 : option G) (file : Z) (r : option G * Z) (s s' : St) (c : Cl) (Σ Σ2 : rts RT)
    (PMc : Model -> Prop) (mo0 : Model) (m m4 : mem) (sp1 fA lo : Z)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (ra' sp' t0 t1 t2 s1' a1 a2 a3 a4 a5 a6 a7 s2' s4' s6' s8' t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32)
    (v : word) (jh js : list byte) (cf4 : config),
  ggc_pcs B RA1 D E E2 RA2 STR ->
  fdfs_only PMc -> mat_stable PMc ->
  env_A addr env cl_live cl_frames RT Σ c s m (owned f0) sp tp lo -> ART RT Σ m -> call_ok RT Σ m sp lo ->
  lo + 112 + RT_STACK <= bv_unsigned sp ->
  rt_frames RT Σ2 = (fA, 0%nat) :: rt_frames RT Σ -> rt_sp0 RT Σ2 = rt_sp0 RT Σ -> rt_vsh RT Σ2 = rt_vsh RT Σ ->
  rt_credit RT Σ - cr <= rt_credit RT Σ2 -> (length (rt_live RT Σ2) <= length (rt_live RT Σ) + lv)%nat ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σ2) (owned f0) (owned (fst r)) ->
  0 < fA -> fA mod 64 = 0 -> fA + 64 <= rt_sp0 RT Σ - STACK_WIN -> (fA + 64 <= 0x7fff7000 \/ 0x10007fff8000 <= fA) ->
  (forall x, aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) x -> ~ (fA <= x < fA + 64) /\ ~ (shad fA <= x < shad fA + 8)) ->
  ART RT Σ2 m4 -> mem_inv bsegs m4 ->
  env_A addr env cl_live cl_frames RT Σ2 c s' m4 (owned (fst r)) sp tp lo -> frame c s s' m m4 sp ERRNO_IV ->
  stk bsegs m4 lo (bv_unsigned sp + -80) ->
  rw_cells bsegs m4 (bv_unsigned sp + -80) [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  rw_cells bsegs m4 fA [CB 8 jh] -> rw_cells bsegs m4 (fA ≫ 3 + 2147450880) [CB 8 js] ->
  (forall m', keeps bsegs (fp_of addr (owned (fst r))) m4 m' -> wmono bsegs m4 m' ->
     rapi f0 1 file r s' m' v /\ rdok (fst r) s' /\ pot_keep f0 (fst r)) ->
  frm0 fc' ->
  ASTA RT Σ2 (pin PMc mo0) (eq (MS (mkR ra' sp' gp tp t0 t1 t2 (wz (bv_unsigned sp)) s1' v a1 a2 a3 a4 a5 a6 a7 (wz fA) s2'
                                         s4' (wz fA) s6' (wz (fA ≫ 3 + 2147450880)) s8' s9 s10 s11 t3 t4 t5 t6)
                                    F' (wz E) fc' None m4 (seg_rom bsegs))) cf4 ->
  implMA bsegs node nstep obsF (mret r) s'
    (fun r s'' cf' => exists Σ' : rts RT,
       ASTA RT Σ' (fun _ => True)
                  (fun ms' => gz_post bsegs (env_A addr env cl_live cl_frames RT Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                    c s m lo ERRNO_IV [] (fun r => owned (fst r))
                                    (fun r s'' m' a0' => rapi f0 1 file r s'' m' a0' /\ rdok (fst r) s'' /\ pot_keep f0 (fst r)
                                                         /\ errno_cellA m') r s'' ms'
                                  /\ rt_after_f RT Σ' (bv_unsigned sp) lo m (ms_mem ms')) cf'
       /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_credit RT Σ - cr <= rt_credit RT Σ' /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_vsh RT Σ' = rt_vsh RT Σ
       /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv)%nat
       /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') (owned f0) (owned (fst r)))
    cf4.
Proof.
  intros until cf4. intros PCS FDO MST Henv0 HA0 Hcall LOU FRS2 SP2 VS2 CR2 LV2 LK2 F0 F64 FLO FPL FRESH HA4 MI4 Henv4 Hfr4 STK4 SAV4 HD4
    SH4 HR Hfc HC4.
  pose proof Hcall as (ST0 & LOW & _ & USPH & _).
  pose proof (af_sp0_win RT AF Σ m HA0) as SPW.
  pose proof (af_sp0_range RT AF Σ m HA0) as SP0R.
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  assert (LOW2 : rt_sp0 RT Σ2 - STACK_WIN <= lo) by (rewrite SP2; exact LOW).
  assert (FLO' : fA + 64 <= lo) by lia.
  assert (E3 : fA ≫ 3 = fA / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  apply implMA_ret_cps with
    (P' := fun c' => exists (Σ3 : rts RT) (m6 : mem) (fl : Z),
       ASTA RT Σ3 (pin PMc mo0) (eq (MS (mkR ra (wz usp) gp tp t0 t1 t2 s0 s1 v (wz fl) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
                                              s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                         F' (ret_pc ra) fc' None m6 (seg_rom bsegs))) c'
       /\ rt_frames RT Σ3 = rt_frames RT Σ /\ rt_live RT Σ3 = rt_live RT Σ2 /\ rt_sp0 RT Σ3 = rt_sp0 RT Σ2
       /\ rt_vsh RT Σ3 = rt_vsh RT Σ2
       /\ rt_credit RT Σ3 = rt_credit RT Σ2
       /\ ART RT Σ3 m6 /\ mem_inv bsegs m6 /\ wmono bsegs m4 m6
       /\ munch [(fA, fA + 8); (fA ≫ 3 + 2147450880, fA ≫ 3 + 2147450880 + 8); (fl, fl + 1)] m4 m6
       /\ ~ aclient (rt_live RT Σ2) (rt_frames RT Σ2) USTACK_TOP fl /\ 0 < fl /\ fl + 1 <= rt_sp0 RT Σ2 - STACK_WIN
       /\ rw_cells bsegs m6 (usp + -80) [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
  - eapply cps_conseq.
    + exact (ggc_tail RT AF B RA1 D E E2 RA2 STR PCS Σ2 (pin PMc mo0) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 usp lo fA (rt_frames RT Σ)
               (pin_mat_stable PMc mo0 MST) FRS2 LOW2 LOU ltac:(ul) F0 F64 FLO' FPL
               v ra' sp' gp tp t0 t1 t2 s1' a1 a2 a3 a4 a5 a6 a7 s2' s4' s6' s8' s9 s10 s11 t3 t4 t5 t6 F' fc' m4 jh js
               HA4 MI4 HD4 SH4 SAV4).
    + intros c0 <-. exact HC4.
    + intros c' H. exact H.
  - intros c' (Σ3 & m6 & fl & HC6 & FRS3 & LV3 & SP3 & VS3 & CR3 & HA6 & MI6 & WM6 & MU6 & FLN & FL0 & FLH & SAV6).
    destruct (asta_unpin RT Σ2 PMc mo0 _ cf4 HC4) as [_ Ho4].
    destruct (asta_unpin RT Σ3 PMc mo0 _ c' HC6) as [HC6' Ho6].
    split; [exact (obsF_trans' _ _ _ (obsF_sym' _ _ Ho4) Ho6)|].
    (* the writes of the tail: outside the owned blocks and outside the client's memory at both states *)
    pose proof Henv4 as (_ & _ & OWN & CLL2 & _ & BD4).
    pose proof Henv0 as (_ & _ & _ & _ & CLF0 & _).
    assert (INF : In (fA, 0%nat) (rt_frames RT Σ2)) by (rewrite FRS2; left; reflexivity).
    pose proof (af_frames_range RT AF Σ2 m4 fA 0 HA4 INF) as (_ & _ & _ & FRA). change (fs_size 0) with 64 in FRA.
    pose proof (af_fshadow_apart RT AF Σ2 m4 fA 0 HA4 INF) as (FSA & _). change (fs_size 0) with 64 in FSA.
    rewrite (shad_add fA 64) in FSA by lia. change (64 / 8) with 8 in FSA.
    assert (Hsh : 0 <= fA ≫ 3 < 2 ^ 44) by (rewrite E3; split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; ul]).
    unfold shad, SHB in FSA, FRESH. rewrite <- E3 in FSA, FRESH.
    assert (KEEP : keeps bsegs (fp_of addr (owned (fst r))) m4 m6).
    { intros x Hx. split; [| intros Hw; exact (WM6 _ Hw)].
      destruct (outside_dec (fp_of addr (owned (fst r))) (bv_unsigned x)) as [O|(lo' & hi' & Hin & Hr)];
        [exfalso; exact (Hx O)|].
      unfold fp_of in Hin. apply in_map_iff in Hin as (pn & Epn & Hpn). injection Epn as Eq1 Eq2.
      rewrite Forall_forall in OWN. pose proof (OWN pn Hpn) as Hl.
      pose proof (FRA _ _ Hl) as D1. pose proof (FSA _ _ Hl) as D2.
      assert (D3 : ~ (addr (fst pn) <= fl < addr (fst pn) + snd pn)).
      { intros Hf. apply FLN. right; right; left. exists (addr (fst pn)), (snd pn). split; [exact Hl| exact Hf]. }
      apply MU6. cbn [outside]. subst lo' hi'. repeat split; lia. }
    assert (STK6 : stk bsegs m6 lo usp).
    { apply (stk_merge bsegs m6 lo (usp + -80) usp); [| | ul].
      - eapply stk_transport_disjoint; [exact STK4| exact MU6| exact WM6|]. cbn [disjoint_from]. ul.
      - pose proof (stk_of_rw_cells bsegs _ _ _ SAV6) as S. cbn [cells_size csize Nat.add] in S.
        replace (usp + -80 + Z.of_nat 80) with usp in S by lia. exact S. }
    assert (AGR : forall a : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (bv_unsigned a) ->
                    aclient (rt_live RT Σ2) (rt_frames RT Σ2) (bv_unsigned sp) (bv_unsigned a) ->
                    outside (fp_of addr (owned (fst r))) (bv_unsigned a) -> m6 a = m4 a).
    { intros a Hc0 Hc2 _. apply MU6. cbn [outside]. destruct (FRESH _ Hc0) as [N1 N2].
      assert (N3 : bv_unsigned a <> fl).
      { intros Efl. rewrite Efl in Hc2. apply FLN. destruct Hc2 as [H|[H|[H|[H|H]]]].
        - exfalso. fold usp in H. ul.
        - right; left; exact H.
        - right; right; left; exact H.
        - right; right; right; left; exact H.
        - right; right; right; right; exact H. }
      repeat split; lia. }
    destruct (HlawA Σ Σ2 c s m (owned f0) sp tp lo s' m4 m6 (owned (fst r)) sp Henv0 HA0 (Z.le_refl _) Henv4 HA4 AGR WM6
                MI6 STK6) as [Henv6 Hfr6].
    exists Σ3. split.
    + apply (asta_mono RT Σ3 (fun _ => True) _ _ c' (asta_true RT Σ3 PMc _ c' HC6')). intros ms <-. split.
      * unfold gz_post. do 18 eexists. split; [rewrite <- ESP; reflexivity|]. split; [exact Hfc|].
        split; [split; [exact Henv6| split; [exact (proj1 (proj2 Henv4))|
                  split; [rewrite LV3; exact OWN| split; [rewrite LV3; exact CLL2| split; [rewrite FRS3; exact CLF0| rewrite LV3; exact BD4]]]]]|].
        split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr4 (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hfr6 (Z.le_refl _) (fun _ _ => I)))|].
        split; [apply keeps_nil|].
        destruct (HR m6 KEEP WM6) as (R1 & R2 & R3). split; [exact R1| split; [exact R2| split; [exact R3|]]].
        (* 1.4: errno's cell at m6, from law_errno_cellA at Henv6 (tp = TP_A) *)
        destruct (law_errno_cellA _ _ _ _ _ _ _ Henv6 (proj1 (proj2 Henv4))) as ([e0 Er0] & _). exists e0.
        assert (ETP0 : bv_unsigned tp = TP_A)
          by (rewrite (proj1 (proj2 Henv4)); apply unsigned_lit; unfold TP_A; clear; lia).
        rewrite ETP0 in Er0. exact Er0.
      * cbn [ms_mem]. split; [exact HA6|]. split; [exact MI6| exact STK6].
    + split; [exact FRS3|]. split; [rewrite CR3; exact CR2|]. split; [rewrite SP3; exact SP2|
      split; [rewrite VS3; exact VS2| split; [rewrite LV3; exact LV2| rewrite LV3; exact LK2]]].
Qed.

(** The instance laws the paths use besides [law_A_keep]: 8-aligned owned blocks (ASan's allocator gives 16), the
    owned blocks below the stack ([GzEnvLaws.law_heap_below]), the stream relations framed at [bsegs] (as GzR.PRead
    takes them at [psegs]), and gz_read's contract on an empty [out] ([GzReadContractsB.gz_read0_stmtA]). *)
Hypothesis Halign : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => fst iv mod 8 = 0) (fp_of addr O).
Hypothesis Hheap : law_heap_below addr env.
Hypothesis zrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono bsegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis zri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono bsegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.
Hypothesis READ0 :
  gz_read0_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame cl_live cl_frames rd_eof RT nstep
    fk_of cr_of lv_of.
Lemma AFW : forall (Σ : rts RT) (m : mem) (f : Z) (k : nat), ART RT Σ m -> In (f, k) (rt_frames RT Σ) ->
  wr_at bsegs m f (fs_size k - 8) /\ wr_at bsegs m (shad f) (fs_size k / 8).
Proof using AF. exact (af_frames_wr RT AF). Qed.

Theorem gzgetc_genA : forall (fn : gz_fn) (B RA1 D E E2 RA2 STR : Z), ggc_pcs B RA1 D E E2 RA2 STR ->
  (pc_of fn = B \/ (pc_of fn = 0x8b510 /\ B = 0x8b16c)) ->
  112 + RT_STACK <= stack_of fn -> 112 + stack_of FGz_read <= stack_of fn ->
  (fk_of FGz_read + 1 <= fk_of fn)%nat -> cr_of FGz_read + 1 <= cr_of fn -> (lv_of FGz_read <= lv_of fn)%nat ->
  gzgetc_at_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame cl_live cl_frames
    rd_eof RT nstep fk_of cr_of lv_of fn.
Proof.
  intros fn B RA1 D E E2 RA2 STR PCS Hpc Hstk1 Hstk2 Hfk Hcr Hlv.
  pose proof (ggc_pcs_facts _ _ _ _ _ _ _ PCS) as (PFB & PF1e & PF1 & PF2e & PF2).
  unfold gzgetc_at_stmtA, gz_contract_A, call_contract_A. intros f file Hapi Hroom.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ PMc cf Henv Hpre _ Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk' Hcr' Hlvr HA.
  destruct Hpre as ([Hf Ha0] & Hrok & _).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  (* 1.4: errno's cell at any env at tp, and below lo (law_errno_cellA) *)
  assert (ETP0 : bv_unsigned tp = TP_A) by (rewrite Htp; apply unsigned_lit; unfold TP_A; clear; lia).
  assert (ECA : forall c0 s0' m0 O0 sp0 lo0, env c0 s0' m0 O0 sp0 tp lo0 -> errno_cellA m0).
  { intros c0 s0' m0 O0 sp0 lo0 E0. destruct (law_errno_cellA _ _ _ _ _ _ _ E0 Htp) as ([e0 Er0] & _).
    exists e0. rewrite ETP0 in Er0. exact Er0. }
  assert (ELO : TP_A + -160 <= lo).
  { destruct (law_errno_cellA _ _ _ _ _ _ _ Henv0 Htp) as (_ & _ & Hlo0 & _). rewrite ETP0 in Hlo0. exact Hlo0. }
  pose proof Hcall as (ST0 & LOW & LRT & USPH & USP16).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof (af_sp0_win RT AF Σ m HART) as SPW. pose proof (af_sp0_range RT AF Σ m HART) as SP0R.
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  assert (LOU : lo + 112 + RT_STACK <= usp) by lia.
  assert (FRMAX : (length (rt_frames RT Σ) < FRAMES_MAX)%nat) by lia.
  assert (CRED : 1 <= rt_credit RT Σ) by lia.
  set (mo0 := cfg_model cf).
  pose proof (asta_pin RT Σ PMc _ cf HA) as HAp. fold mo0 in HAp. rewrite ESP in HAp.
  apply (implMA_rt RT nstep Hnobs _ _ _ _ PMc mo0 cf HAp); [| split; reflexivity].
  (* B twin: gzgetc_'s stub (B 0x8b550: j 0x8b1ac), one step to gzgetc's entry first *)
  eapply cps_seq with (Q := ASTA RT Σ (pin PMc mo0) (eq (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6
                                                       a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc B m))).
  { destruct Hpc as [Hpc | [Hpc HB]]; rewrite Hpc.
    - intros T c0 Hc0 Hk. exact (Hk c0 Hc0).
    - subst B. apply (asta_evt' RT AF Σ (pin PMc mo0)); [exact (pin_mat_stable PMc mo0 Hms)|].
      intros ms <-. exact (gzgetc_wstub ra (wz usp) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
                             s9 s10 s11 t3 t4 t5 t6 F fc m). }
  eapply cps_conseq;
    [exact (ggc_head RT AF B RA1 D E E2 RA2 STR PCS SM0 Σ (pin PMc mo0) ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m usp lo
              (pin_fdfs_only PMc mo0 Hfd) (pin_mat_stable PMc mo0 Hms) HART MI ST0 LOU USPH USP16 LOW FRMAX CRED Htp
              t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6)
    | intros c0 H; exact H |].
  intros c3 (Σ1 & sp1 & fA & m3 & t0' & t1' & t2' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & HA3 & HH).
  do 2 eexists. split; [exact HA3|].
  destruct HH as (FRS1 & LV1 & SP1 & VS1 & CR1 & ART3 & MI3 & WM3 & HSP & SP32 & F0 & F64 & FLO & FPL & STK3 & (j0 & jg & SL3 & GAP3)
                  & SAV3 & HD3 & SH3 & AG03).
  (* the client's chunks and frames at Σ1: the same chunks, one more frame *)
  assert (CL1 : incl (cl_live c) (rt_live RT Σ1) /\ incl (cl_frames c) (rt_frames RT Σ1)
                /\ (length (rt_live RT Σ1) <= length (cl_live c) + length (owned f))%nat)
    by (split; [rewrite LV1; exact Hcl| split; [rewrite FRS1; apply incl_tl; exact Hcf| rewrite LV1; exact Hbd]]).
  (* the fake frame is fresh at Σ *)
  assert (FRESH : forall x, aclient (rt_live RT Σ) (rt_frames RT Σ) usp x -> ~ (fA <= x < fA + 64) /\ ~ (shad fA <= x < shad fA + 8)).
  { intros x Hx. destruct (newframe_apart RT AF Σ Σ1 m3 fA 0 usp x ART3 FRS1 LV1 SP1 ltac:(ul) Hx) as [N1 N2].
    change (fs_size 0) with 64 in N1, N2. rewrite (shad_add fA 64) in N2 by lia. change (64 / 8) with 8 in N2. split; assumption. }
  (* the frame from sp1, writable, and the stack to usp *)
  assert (STK3' : stk bsegs m3 lo (usp + -80)).
  { apply (stk_merge bsegs m3 lo sp1 (usp + -80)); [exact STK3| | destruct HSP; subst sp1; lia].
    apply (stk_merge bsegs m3 sp1 (sp1 + 16) (usp + -80)); [| | destruct HSP; subst sp1; lia].
    - pose proof (stk_of_rw_cells bsegs _ _ _ SL3) as S. cbn [cells_size csize Nat.add] in S. exact S.
    - pose proof (stk_of_rw_cells bsegs _ _ _ GAP3) as S. cbn [cells_size csize] in S.
      rewrite Nat.add_0_r, Z2Nat.id in S by (destruct HSP; subst sp1; lia).
      replace (sp1 + 16 + (usp + -80 - (sp1 + 16))) with (usp + -80) in S by lia. exact S. }
  assert (STK3u : stk bsegs m3 lo usp).
  { apply (stk_merge bsegs m3 lo (usp + -80) usp); [exact STK3'| | lia].
    pose proof (stk_of_rw_cells bsegs _ _ _ SAV3) as S. unfold ggc_saved in S. cbn [cells_size csize Nat.add] in S.
    replace (usp + -80 + Z.of_nat 80) with usp in S by lia. exact S. }
  (* the env at m3, by law_A_keep from the entry *)
  destruct (HlawA Σ Σ c s m (owned f) sp tp lo s m m3 (owned f) sp Henv HART (Z.le_refl _) Henv HART
              (fun a H _ _ => AG03 a H) WM3 MI3 STK3u) as [Henv3 Hfr3].
  (* the fake frame's first word and its shadow, as 8-byte blocks *)
  assert (HD3' : rw_cells bsegs m3 fA [CB 8 (cells_bytes [C8 (wz 0x41b58ab3)])]).
  { unfold ggc_hd in HD3. change [C8 (wz 0x41b58ab3); C8 (wz STR); C8 (wz B)]
      with ([C8 (wz 0x41b58ab3)] ++ [C8 (wz STR); C8 (wz B)]) in HD3.
    apply rw_cells_app in HD3 as (HD3a & _). exact (rw_C8_CB m3 fA _ HD3a). }
  assert (SH3' : rw_cells bsegs m3 (fA ≫ 3 + 2147450880) [CB 8 (cells_bytes ggc_sh)]).
  { apply (rw_cells_merge bsegs m3 _ [] ggc_sh []) in SH3. exact SH3. }
  assert (CR1' : rt_credit RT Σ - cr_of fn <= rt_credit RT Σ1) by lia.
  assert (LV1' : (length (rt_live RT Σ1) <= length (rt_live RT Σ) + lv_of fn)%nat) by (rewrite LV1; lia).
  assert (GSAV3 : rw_cells bsegs m3 (usp + -80) [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])
    by exact SAV3.
  destruct f as [g|].
  2:{ (* NULL: -1 *)
    destruct Hf as [Hfile _]. cbn in Hfile. subst file a0.
    unfold gzgetc. rewrite gret_mret.
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ1 PMc mo0 _ _ c3 Hms HA3).
    { intros ms <-. exact (gzgetc_wnull B RA1 D E E2 RA2 STR (wz RA1) (wz sp1) gp tp t0' t1' t2' (wz usp) (wz sp1) (wz (-1)) (wz STR) (wz B)
                             (wz (-13)) a4' a5' a6' a7' (wz fA) s4 (wz fA) (wz SHB) (wz (fA ≫ 3 + 2147450880))
                             s8 s9 s10 s11 t3' t4' t5' t6' F' fc m3 PCS). }
    intros c4 HA4.
    eapply (ggc_finish B RA1 D E E2 RA2 STR (cr_of fn) (lv_of fn) None 0 (None, -1) s s c Σ Σ1 PMc mo0 m m3 sp1 fA lo).
    - exact PCS.
    - exact Hfd.
    - exact Hms.
    - exact Henv.
    - exact HART.
    - exact Hcall.
    - exact LOU.
    - exact FRS1.
    - exact SP1.
    - exact VS1.
    - exact CR1'.
    - exact LV1'.
    - exact (live_keep_eq _ _ _ _ LV1).
    - exact F0.
    - exact F64.
    - exact FLO.
    - exact FPL.
    - exact FRESH.
    - exact ART3.
    - exact MI3.
    - split; [exact Henv3| split; [exact Htp| split; [constructor| exact CL1]]].
    - exact (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hfr3 (Z.le_refl _) (fun _ _ => I)).
    - exact STK3'.
    - exact GSAV3.
    - exact HD3'.
    - exact SH3'.
    - intros m' _ _. split; [| split; [intros g' Eg; discriminate Eg| exact (pot_keep_refl _)]].
      unfold res_api, res_file. cbn [fst snd]. split; [split; [rewrite gzw_wz; reflexivity| exact I]|].
      split; [lia|]. split; [exact (gz_step_same None 1 ltac:(lia))| intros g' Eg; discriminate Eg].
    - exact Hfc.
    - exact HA4. }
  (* a handle: carried to m3 (its blocks are live, so the client's memory at Σ), its head cells *)
  assert (KEEP03 : keeps bsegs (fp_of addr (owned (Some g))) m m3).
  { intros x Hx. split; [| intros Hw; exact (WM3 _ Hw)].
    destruct (outside_dec (fp_of addr (owned (Some g))) (bv_unsigned x)) as [O|(lo' & hi' & Hin & Hr)];
      [exfalso; exact (Hx O)|].
    unfold fp_of in Hin. apply in_map_iff in Hin as (pn & Epn & Hpn). injection Epn as Eq1 Eq2. subst lo' hi'.
    apply AG03. right; right; left. exists (addr (fst pn)), (snd pn).
    split; [rewrite Forall_forall in Hlive; exact (Hlive pn Hpn)| lia]. }
  pose proof (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m m3 file g Hf
                (proj1 (Hapi g eq_refl)) KEEP03) as Hf3.
  pose proof Hf3 as Hf3'. destruct Hf3' as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  subst file. subst a0.
  pose proof (api_er (Some g) Hapi) as Her.
  assert (INA : In (addr (g_self g), 248) (rt_live RT Σ1)) by (rewrite LV1; inversion Hlive; assumption).
  pose proof (Halign _ _ _ _ _ _ _ Henv0) as HAL. inversion HAL as [|? ? HA8 _]. cbn [fst] in HA8.
  pose proof (af_live_range RT AF Σ1 m3 _ _ ART3 INA) as (HAp0 & HAe & _).
  assert (Henv3' : env_A addr env cl_live cl_frames RT Σ1 c s m3 (owned (Some g)) sp tp lo).
  { split; [exact Henv3| split; [exact Htp| split; [rewrite LV1; exact Hlive| exact CL1]]]. }
  unfold gzgetc. cbv beta iota. destruct (not_reading g) eqn:Enr.
  - (* not reading, or a fatal error: -1 *)
    rewrite gret_mret.
    pose proof Hgok as (Ok1 & Ok2 & Ok3 & Ok4 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ok18 & _).
    unfold in_int in Ok4, Ok18.
    destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                      p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ1 PMc mo0 _ _ c3 Hms HA3).
    { intros ms <-. eapply (gzgetc_wnotread RT AF);
        [ exact HAp0 | exact HA8 | ul | exact PCS | exact ART3 | exact INA | (eapply ggc_head14; exact Hhead)
        | (pose proof Hgok as Hgx; gz_ok_parts Hgx; unfold in_int in *; lia) | (pose proof Hgok as Hgx; gz_ok_parts Hgx; unfold in_int in *; lia)
        | (pose proof Hgok as Hgx; gz_ok_parts Hgx; unfold in_int in *; lia) | (pose proof Hgok as Hgx; gz_ok_parts Hgx; unfold in_int in *; lia)
        | exact (ggc_not_reading14 g Enr) | exact MI3 ]. }
    intros c4 HA4x. destruct (ASTA_unpack RT Σ1 _ _ c4 HA4x) as (ms4 & (a1x & a2x & a3x & s4x & s8x & ->) & HA4). clear HA4x.
    eapply (ggc_finish B RA1 D E E2 RA2 STR (cr_of fn) (lv_of fn) (Some g) (addr (g_self g)) (Some g, -1) s s c Σ Σ1 PMc mo0 m m3 sp1
              fA lo).
    + exact PCS.
    + exact Hfd.
    + exact Hms.
    + exact Henv.
    + exact HART.
    + exact Hcall.
    + exact LOU.
    + exact FRS1.
    + exact SP1.
    + exact VS1.
    + exact CR1'.
    + exact LV1'.
    + exact (live_keep_eq _ _ _ _ LV1).
    + exact F0.
    + exact F64.
    + exact FLO.
    + exact FPL.
    + exact FRESH.
    + exact ART3.
    + exact MI3.
    + exact Henv3'.
    + exact (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hfr3 (Z.le_refl _) (fun _ _ => I)).
    + exact STK3'.
    + exact GSAV3.
    + exact HD3'.
    + exact SH3'.
    + intros m' K' _. split; [| split; [exact Hrok| gc_pot]].
      unfold res_api, res_file. cbn [fst snd].
      split; [split; [rewrite gzw_wz; reflexivity|
                      exact (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m3 m' _ g Hf3
                               (proj1 (Hapi g eq_refl)) K')]|].
      split; [lia|]. split; [exact (gz_step_same (Some g) 1 ltac:(lia))| exact Hapi].
    + exact Hfc.
    + exact HA4.
  - destruct (pi_reading g Enr) as [Hm Herr0].
    (* B twin (1.4 port): read_unstall is ret, a read handle at the API having again = 0 (as in
       projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzAS/PGzreadA.v) *)
    assert (Hag0 : g_again g = 0).
    { pose proof (proj2 (proj2 (Hapi g eq_refl)) Hm) as Her'.
      repeat (match type of Her' with _ /\ _ => destruct Her' as [_ Her'] end). exact Her'. }
    assert (HRU : read_unstall gops g = gret gops g) by (unfold read_unstall; rewrite Hag0; reflexivity).
    rewrite HRU, gbind_mbind, gret_mret.
    assert (Hml : forall (k : G -> M St (option G * Z)), mbind (mret g) k = k g) by (intros k; reflexivity).
    rewrite Hml. cbv beta.
    destruct (Her g eq_refl Hm) as (Ehow & Edir & Eain & Heof & Hhv & Hsize & Hwant & Hfdn & Herr & Hz0 & Hz1 & Hmok & Hob8).
    pose proof Hgok as (Ok1 & Ok2 & Ok3 & Ok4 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ok16 & _ & Ok18 & _ & _ & _ & _ &
                        Ok23 & _).
    unfold in_int in Ok1, Ok3, Ok4, Ok18.
    destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                      p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
    destruct (Z.eq_dec (x_have (g_x g)) 0) as [Hh0|Hh].
    + (* nothing pending: gz_read(state, f + 32, 1), which reads nothing *)
      replace (negb (x_have (g_x g) =? 0)) with false by (rewrite Hh0; reflexivity). cbv iota.
      rewrite gbind_mbind.
      rewrite Hm, Hh0 in Hhead.
      eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ1 PMc mo0 _ _ c3 Hms HA3).
      { intros ms <-. eapply (gzgetc_wtoread RT AF);
          [ exact HAp0 | exact HA8 | ul | exact PCS | exact ART3 | exact INA | exact F0 | ul
          | (pose proof Hhead as HH14; apply ggc_head14 in HH14; rewrite Hag0 in HH14; exact HH14)
          | (destruct (pi_unblocked g Herr0) as [HE|[HE|HE]]; [exact HE| exfalso; exact (HE Hag0)| exfalso; exact (HE Hh0)]) | exact MI3 ]. }
      intros c5 HA5. rewrite <- Hpcr in HA5.
      assert (LOW1 : rt_sp0 RT Σ1 - STACK_WIN <= lo) by (rewrite SP1; exact LOW).
      assert (ESP1 : bv_unsigned (wz sp1) = sp1) by (apply unsigned_lit; destruct HSP; subst sp1; ul).
      assert (Henv5 : env_A addr env cl_live cl_frames RT Σ1 c s m3 (owned (Some g)) (wz sp1) tp lo).
      { split; [| split; [exact Htp| split; [rewrite LV1; exact Hlive| exact CL1]]].
        apply (Lpush c s m3 m3 (owned (Some g)) sp (wz sp1) tp lo Henv3); [rewrite ESP1; destruct HSP; subst sp1; ul| | |].
        - apply munch_refl.
        - apply wmono_refl.
        - exact MI3. }
      (* 1.4 B: gz_read0's room (GzReadContractsB, B only), from gzgetc's gz_room f 1 *)
      assert (Hroom0 : gz_room (Some g) 0) by (intros g' Eg; pose proof (Hroom g' Eg) as R1; lia).
      eapply (implMA_callA RT nstep Hnobs env frame addr cl_live cl_frames).
      * (* gz_read0_stmtA asks 0 <= Bf < 2 ^ 63 (the fake frame's byte) and, B only, gz_room (Some g) 0 *)
        exact (READ0 g (addr (g_self g)) (fA + 32) 1 ltac:(lia) Hh0
                 ltac:(first [ul | (destruct HSP; subst sp1; ul)]) Hroom0).
      * exact Henv5.
      * cbv beta. split; [| split; [reflexivity| split; [reflexivity| exact (ECA _ _ _ _ _ _ Henv3)]]].
        split; [split; [exact Hf3| reflexivity]|]. split; [exact Hm|]. split; [exact Her| exact Hrok].
      * constructor.
      * rewrite ESP1. destruct HSP; subst sp1; lia.
      * rewrite ESP1. clear - SP32. Z.div_mod_to_equations. lia.
      * exact Hfc.
      * exact (pin_fdfs_only PMc mo0 Hfd).
      * exact (pin_mat_stable PMc mo0 Hms).
      * exact ART3.
      * unfold call_ok. rewrite ESP1. split; [exact STK3|]. split; [exact LOW1|].
        split; [destruct HSP; subst sp1; ul|]. split; [destruct HSP; subst sp1; ul|]. clear - SP32. Z.div_mod_to_equations. lia.
      * rewrite ESP1, (rt_ceil_vsh RT Σ Σ1 VS1). destruct HSP; subst sp1; lia.
      * rewrite FRS1. cbn [length]. lia.
      * lia.
      * rewrite LV1. lia.
      * exact HA5.
      * intros [g1 got] s' cf' (Σ2 & HC & FRS2 & CR2 & SP2 & VS2 & LV2 & LK2).
        destruct (ASTA_unpack RT Σ2 _ _ cf' HC) as (ms' & (Hpost & Haft) & HC'). clear HC.
        unfold gz_post in Hpost.
        destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F2 & fc2 & m4 &
                           -> & Hfc2 & Henv4 & Hfr4 & Hk4 & Hres).
        destruct Hres as (Ee0 & Egot & (Hgf4 & Her1 & Hrok1) & Hm1 & Hused & Hfd1 & Hp1 & _). cbn [fst snd] in *. subst got e0.
        cbn [ms_mem] in Haft. destruct Haft as (ART4 & MI4 & STK4). rewrite ESP1 in STK4.
        cbv beta iota. rewrite gret_mret.
        replace (ret_pc (wz RA2)) with (wz RA2) in HC'
          by (symmetry; apply ret_pc_even; [lia | exact PF2e]).
        (* gz_read's return carries no model predicate: re-pin there *)
        eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf') _ _ cf' mat_stable_true
                  (asta_pin RT Σ2 _ _ cf' HC')).
        { intros ms <-. exact (gzgetc_wafter B RA1 D E E2 RA2 STR (wz RA2) (wz sp1) gp tp v0 v1 v2 (wz usp) (wz sp1) e1 e2 e3 e4 e5 e6 e7
                                 (wz fA) (wz (addr (g_self g))) (wz (fA + 32)) (wz fA) (wz SHB) (wz (fA ≫ 3 + 2147450880))
                                 (wz (addr (g_self g) ≫ 3 + 2147450880)) s9 s10 s11 v3 v4 v5 v6 F2 fc2 m4 PCS). }
        intros c6 HA6x.
        destruct (ASTA_unpack RT Σ2 _ _ c6 HA6x) as (ms6 & <- & HA6). clear HA6x.
        (* the frame from sp1 is gzgetc's own: gz_read left it (law_frame_above) *)
        assert (AGF : forall a0 cs, rw_cells bsegs m3 a0 cs -> sp1 <= a0 -> rw_cells bsegs m4 a0 cs).
        { intros a0' cs Hc Ha. apply (rw_cells_agree_nw bsegs m3 m4 _ _ Hc). intros y1 Hy1.
          apply (Labove c s s' m3 m4 (wz sp1) ERRNO_IV y1 Hfr4); [rewrite ESP1; lia|].
          unfold ERRNO_IV. cbn [outside]. split; [destruct HSP; subst sp1; lia| exact I]. }
        pose proof (AGF _ _ SL3 ltac:(lia)) as SL4. pose proof (AGF _ _ GAP3 ltac:(lia)) as GAP4.
        pose proof (AGF _ _ GSAV3 ltac:(destruct HSP; subst sp1; lia)) as SAV4.
        assert (STKF4 : stk bsegs m4 sp1 (usp + -80)).
        { apply (stk_merge bsegs m4 sp1 (sp1 + 16) (usp + -80)); [| | destruct HSP; subst sp1; lia].
          - pose proof (stk_of_rw_cells bsegs _ _ _ SL4) as S. cbn [cells_size csize Nat.add] in S. exact S.
          - pose proof (stk_of_rw_cells bsegs _ _ _ GAP4) as S. cbn [cells_size csize] in S.
            rewrite Nat.add_0_r, Z2Nat.id in S by (destruct HSP; subst sp1; lia).
            replace (sp1 + 16 + (usp + -80 - (sp1 + 16))) with (usp + -80) in S by lia. exact S. }
        assert (STK4' : stk bsegs m4 lo (usp + -80)) by (apply (stk_merge bsegs m4 lo sp1 (usp + -80)); [exact STK4| exact STKF4| destruct HSP; subst sp1; lia]).
        assert (STK4s : stk bsegs m4 sp1 usp).
        { apply (stk_merge bsegs m4 sp1 (usp + -80) usp); [exact STKF4| | destruct HSP; subst sp1; lia].
          pose proof (stk_of_rw_cells bsegs _ _ _ SAV4) as S. cbn [cells_size csize Nat.add] in S.
          replace (usp + -80 + Z.of_nat 80) with usp in S by lia. exact S. }
        pose proof Henv4 as (Henv4a & Htp4 & Hlive4 & Hcl4 & Hcf4 & Hbd4).
        pose proof (Lpop c s' m4 (owned (Some g1)) sp (wz sp1) tp lo s m (owned (Some g)) Henv4a Henv0
                      ltac:(rewrite ESP1; destruct HSP; subst sp1; lia) ltac:(rewrite ESP1; exact STK4s)) as Henv6.
        assert (INF2 : In (fA, 0%nat) (rt_frames RT Σ2)) by (rewrite FRS2, FRS1; left; reflexivity).
        destruct (AFW Σ2 m4 fA 0 ART4 INF2) as [Wf Ws]. change (fs_size 0) with 64 in Wf, Ws.
        change (64 - 8) with 56 in Wf. change (64 / 8) with 8 in Ws.
        unfold shad, SHB in Ws. replace (fA / 8) with (fA ≫ 3) in Ws by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
        destruct (wr_at_rw_CB m4 fA 8 (wr_at_sub m4 fA 56 fA 8 Wf ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia)) as (jh4 & HD4).
        destruct (wr_at_rw_CB m4 (fA ≫ 3 + 2147450880) 8 Ws ltac:(lia))
          as (js4 & SH4).
        change (Z.to_nat 8) with 8%nat in HD4, SH4.
        eapply (ggc_finish B RA1 D E E2 RA2 STR (cr_of fn) (lv_of fn) (Some g) (addr (g_self g)) (Some g1, -1) s s' c Σ Σ2
                  (fun _ => True) (cfg_model cf') m m4 sp1 fA lo) with (v := wz (-1)).
        -- exact PCS.
        -- exact fdfs_only_true.
        -- exact mat_stable_true.
        -- exact Henv.
        -- exact HART.
        -- exact Hcall.
        -- exact LOU.
        -- rewrite FRS2. exact FRS1.
        -- rewrite SP2. exact SP1.
        -- rewrite VS2. exact VS1.
        -- lia.
        -- rewrite LV1 in LV2. lia.
        -- exact (live_keep_trans _ _ _ _ _ _ _ (live_keep_eq _ _ _ _ LV1) LK2).
        -- exact F0.
        -- exact F64.
        -- exact FLO.
        -- exact FPL.
        -- exact FRESH.
        -- exact ART4.
        -- exact MI4.
        -- split; [exact Henv6| split; [exact Htp4| split; [exact Hlive4| split; [exact Hcl4| split; [exact Hcf4| exact Hbd4]]]]].
        -- exact (Ltrans _ _ _ _ _ _ _ _ _ (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hfr3 (Z.le_refl _) (fun _ _ => I))
                    (Lmono c s s' m3 m4 sp (wz sp1) ERRNO_IV ERRNO_IV Hfr4 ltac:(rewrite ESP1; destruct HSP; subst sp1; lia)
                       (fun x H => H))).
        -- exact STK4'.
        -- exact SAV4.
        -- exact HD4.
        -- exact SH4.
        -- intros m' K' _. cbn [fst snd]. split; [| split; [exact Hrok1| gc_pot]].
           unfold res_api, res_file. cbn [fst snd].
           destruct (Her1 g1 eq_refl Hm1) as (_ & _ & Eain1 & _).
           split; [split; [rewrite gzw_wz; reflexivity|
                           exact (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s' s' m4 m' _ g1
                                    Hgf4 (fun Ha => False_ind _ (Ha Eain1)) K')]|].
           split; [lia|]. split; [|exact (pf_api_read g1 Her1 Hm1)].
           split; [intros Eg; discriminate Eg|]. intros ga gb Eg1 Eg2. injection Eg1 as <-. injection Eg2 as <-.
           split; [rewrite Hm1; exact (eq_sym Hm)| split; [exact Hfd1| split; [lia| lia]]].
        -- exact Hfc2.
        -- exact HA6.
    + (* a byte pending in out: returned at once *)
      replace (negb (x_have (g_x g) =? 0)) with true by (rewrite (proj2 (Z.eqb_neq _ _) Hh); reflexivity).
      cbv iota zeta. rewrite gret_mret.
      specialize (Hhv Hh).
      assert (Hol : out_live g) by (split; [clear - Hhv Ok1 Ok2 Hh; lia| left; exact Hm]).
      pose proof Hfields as (_ & Fout & Fnxt & _).
      destruct (Fout Hol) as (po & Eout & Eoutp).
      pose proof (Fnxt Hol (fun _ => Hh)) as Enxt.
      pose proof Hmem as (_ & Hmout & _). pose proof (Hmout Hol) as Hob.
      pose proof (Ok23 Hol) as Hlo_out. rewrite Hm, Z.eqb_refl in Hlo_out. cbv iota in Hlo_out.
      assert (Hpo : In (addr po, addr po + zlen (b_data (g_out g))) (fp_of addr (gz_owned dblocks iblocks g))).
      { apply (in_fp addr _ (po, zlen (b_data (g_out g)))). apply in_owned_out; [exact (proj1 Hol)| exact Eout]. }
      assert (Dpo : addr (g_self g) + GZ_STATE_SIZE <= addr po \/ addr po + zlen (b_data (g_out g)) <= addr (g_self g)).
      { pose proof Hdisj as Dj.
        change (ivs_disjoint ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE)
                              :: fp_of addr (gz_owned dblocks iblocks g))) in Dj.
        destruct Dj as [Dj _]. rewrite Forall_forall in Dj. pose proof (Dj _ Hpo) as Dj'. cbn [fst snd] in Dj'. clear - Dj'; lia. }
      assert (INP : In (addr po, zlen (b_data (g_out g))) (rt_live RT Σ1)).
      { rewrite LV1. rewrite Forall_forall in Hlive.
        exact (Hlive (po, zlen (b_data (g_out g))) (or_intror (in_owned_out dblocks iblocks g po (proj1 Hol) Eout))). }
      assert (Hxn : 0 <= x_next (g_x g) < zlen (b_data (g_out g))) by (clear - Hlo_out Hhv Ok1 Ok2 Hh; lia).
      destruct (pr_u8arr_splitA m3 outp (gz_bytes (b_data (g_out g))) (x_next (g_x g)) Hob
                  ltac:(unfold gz_bytes; rewrite length_map; unfold zlen in Hxn; lia)) as [_ Hrest].
      rewrite (pg_skipn_cons (b_data (g_out g)) (Z.to_nat (x_next (g_x g))) ltac:(unfold zlen in Hxn; lia)) in Hrest.
      destruct (pr_u8arr_splitA m3 (outp + x_next (g_x g)) _ 1 Hrest ltac:(cbn [length]; lia)) as [Hc _].
      change (Z.to_nat 1) with 1%nat in Hc. cbn [firstn] in Hc.
      pose proof (pg_cb1A _ _ _ Hc) as Hb1. rewrite <- Enxt in Hb1.
      pose proof (Hroom g eq_refl) as Hroom'. unfold POS_MAX in Hroom'.
      assert (Hpos1 : x_pos (g_x g) + 1 <= POS_MAX).
      { unfold POS_MAX. destruct (g_seek g =? 0); lia. }
      assert (Hc8 : 0 <= lget (b_data (g_out g)) (x_next (g_x g)) < 256)
        by exact (pg_nth_byte (b_data (g_out g)) (Z.to_nat (x_next (g_x g))) (proj1 Hob8)).
      rewrite Hm in Hhead.
      assert (LOW1 : rt_sp0 RT Σ1 - STACK_WIN <= lo) by (rewrite SP1; exact LOW).
      eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ1 PMc mo0 _ _ c3 Hms HA3).
      { intros ms <-. eapply (gzgetc_wfast RT AF) with (nxt := nxt) (P := addr po) (N := zlen (b_data (g_out g)));
          [ exact HAp0 | exact HA8 | ul | exact PCS | exact ART3 | exact LOW1 | exact INA | exact INP | (clear - Enxt Eoutp Hxn; lia)
          | (pose proof Hhead as HH14; apply ggc_head14 in HH14; rewrite Hag0 in HH14; exact HH14)
          | (destruct (Z.eq_dec (g_err g) 0) as [E0|E0]; [left; exact E0|];
             destruct (Z.eq_dec (g_err g) (-5)) as [E5|E5]; [right; left; exact E5|];
             right; right; split; [exact E0| split; [exact E5|]];
             clear - Ok18; lia)
          | (clear - Ok1 Hh; lia) | exact Hb1 | (clear - Dpo Enxt Eoutp Hxn; unfold GZ_STATE_SIZE in *; lia) | (clear - Ok3 Hpos1; unfold POS_MAX in *; lia) | exact MI3 ]. }
      intros c4 HA4x.
      destruct (ASTA_unpack RT Σ1 _ _ c4 HA4x) as (ms4 & (a1x & a2x & s8x & m4 & -> & GH4 & MU4 & WM4 & MI4) & HA4). clear HA4x.
      pose proof (Hheap _ _ _ _ _ _ _ Henv0) as HHB. inversion HHB as [|? ? HAlo _]. cbn [snd] in HAlo.
      unfold GZ_STATE_SIZE in HAlo.
      assert (ART4 : ART RT Σ1 m4).
      { apply (ART_of_munch RT AF Σ1 m3 m4 _ lo ART3 LOW1 MU4 WM4).
        apply wclient_cons; [| apply wclient_nil]. intros y0 Hy0. right; right; left. exists (addr (g_self g)), 248.
        split; [exact INA| lia]. }
      assert (Hgf4 : gzh s m4 (addr (g_self g)) (Some (pr_upd g 1))).
      { rewrite <- Hm in GH4.
        (* B twin (1.4 port): the walk's head back as gz_head (again = 0) *)
        assert (Lp0 : (16 <= length pad0)%nat) by (eapply head_cells_pad0_len; exact Hhead).
        eapply (ggc_head14_back g) in GH4; [| exact Lp0 | exact Hag0].
        exact (pr_rel_hdA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_frame zri_frame
                 s m3 m4 g (pr_upd g 1) (addr (g_self g)) nxt (nxt + 1) inp outp start skip ni no ti to how eof past past
                 rst ao pad0 pad1 p1 p2 eq_refl (pr_upd_ok g 1 Hgok Her Hm ltac:(lia) Hpos1) Hnz Hhi Eain Hzs Hfields
                 Hmem Hz Hdisj Hrng MU4 WM4 GH4
                 (pr_upd_fields addr g 1 inp outp nxt start skip ni no how eof past rst ao Hfields Hm ltac:(lia))
                 Eain eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). }
      assert (STK4u : stk bsegs m4 lo usp).
      { eapply stk_transport_disjoint; [exact STK3u| exact MU4| exact WM4|]. cbn [disjoint_from]. lia. }
      assert (AGR4 : forall a : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (bv_unsigned a) ->
                       aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (bv_unsigned a) ->
                       outside (fp_of addr (owned (Some g))) (bv_unsigned a) -> m4 a = m a).
      { intros a Hac _ Ho. cbn [outside fp_of map owned gz_allocs fst snd] in Ho. destruct Ho as [Ho _].
        rewrite (MU4 a ltac:(cbn [outside]; split; [unfold GZ_STATE_SIZE in Ho; clear - Ho; lia| exact I])). exact (AG03 a Hac). }
      destruct (HlawA Σ Σ c s m (owned (Some g)) sp tp lo s m m4 (owned (Some g)) sp Henv HART (Z.le_refl _) Henv HART
                  AGR4 (wmono_trans bsegs _ _ _ WM3 WM4) MI4 STK4u) as [Henv4 Hfr4].
      assert (Henv4' : env_A addr env cl_live cl_frames RT Σ1 c s m4 (owned (Some (pr_upd g 1))) sp tp lo).
      { split; [exact Henv4| split; [exact Htp| split; [rewrite LV1; exact Hlive| exact CL1]]]. }
      assert (INF : In (fA, 0%nat) (rt_frames RT Σ1)) by (rewrite FRS1; left; reflexivity).
      pose proof (af_frames_range RT AF Σ1 m3 fA 0 ART3 INF) as (_ & _ & _ & FRA). change (fs_size 0) with 64 in FRA.
      pose proof (af_fshadow_apart RT AF Σ1 m3 fA 0 ART3 INF) as (FSA & _). change (fs_size 0) with 64 in FSA.
      rewrite (shad_add fA 64) in FSA by lia. change (64 / 8) with 8 in FSA.
      assert (E3 : fA ≫ 3 = fA / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
      unfold shad, SHB in FSA. rewrite <- E3 in FSA.
      pose proof (FRA _ _ INA) as DA1. pose proof (FSA _ _ INA) as DA2.
      assert (HD4 : rw_cells bsegs m4 fA [CB 8 (cells_bytes [C8 (wz 0x41b58ab3)])]).
      { eapply (rw_cells_transport bsegs _ m3 m4); [exact HD3'| exact MU4| exact WM4|]. cbn [cells_size csize Nat.add disjoint_from].
        clear - DA1; lia. }
      assert (SH4 : rw_cells bsegs m4 (fA ≫ 3 + 2147450880) [CB 8 (cells_bytes ggc_sh)]).
      { eapply (rw_cells_transport bsegs _ m3 m4); [exact SH3'| exact MU4| exact WM4|]. cbn [cells_size csize Nat.add disjoint_from].
        clear - DA2; lia. }
      assert (SAV4 : rw_cells bsegs m4 (usp + -80) [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
      { eapply (rw_cells_transport bsegs _ m3 m4); [exact GSAV3| exact MU4| exact WM4|]. cbn [cells_size csize Nat.add disjoint_from].
        lia. }
      assert (STK4' : stk bsegs m4 lo (usp + -80)).
      { eapply stk_transport_disjoint; [exact STK3'| exact MU4| exact WM4|]. cbn [disjoint_from]. lia. }
      eapply (ggc_finish B RA1 D E E2 RA2 STR (cr_of fn) (lv_of fn) (Some g) (addr (g_self g))
                (Some (pr_upd g 1), lget (b_data (g_out g)) (x_next (g_x g))) s s c Σ Σ1
                PMc mo0 m m4 sp1 fA lo) with (v := wz (bv_unsigned (Z_to_bv 8 (lget (b_data (g_out g)) (x_next (g_x g)))))) .
      * exact PCS.
      * exact Hfd.
      * exact Hms.
      * exact Henv.
      * exact HART.
      * exact Hcall.
      * exact LOU.
      * exact FRS1.
      * exact SP1.
      * exact VS1.
      * exact CR1'.
      * exact LV1'.
      * exact (live_keep_eq _ _ _ _ LV1).
      * exact F0.
      * exact F64.
      * exact FLO.
      * exact FPL.
      * exact FRESH.
      * exact ART4.
      * exact MI4.
      * exact Henv4'.
      * exact (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hfr4 (Z.le_refl _) (fun _ _ => I)).
      * exact STK4'.
      * exact SAV4.
      * exact HD4.
      * exact SH4.
      * intros m' K' _. cbn [fst snd]. split.
        -- unfold res_api, res_file. cbn [fst snd].
           split; [split; [rewrite gzw_wz; f_equal; rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus;
                           apply Z.mod_small; exact Hc8|]|].
           { exact (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m4 m' _ (pr_upd g 1) Hgf4
                      (fun Ha => False_ind _ (Ha Eain)) K'). }
           split; [lia|]. split; [|exact (pf_api_read (pr_upd g 1) (pr_upd_er g 1 Her Hm ltac:(lia)) Hm)].
           split; [intros Eg; discriminate Eg|]. intros ga gb Eg1 Eg2. injection Eg1 as <-. injection Eg2 as <-.
           split; [reflexivity|]. split; [reflexivity|]. unfold gz_used.
           cbn [pr_upd set_xnext set_pos set_have set_x g_x g_seek g_skip x_pos x_have x_next]. destruct (g_seek g =? 0); lia.
        -- split; [exact (pr_rd_same rd_eof g (pr_upd g 1) s Hrok eq_refl eq_refl)| gc_pot].
      * exact Hfc.
      * exact HA4.
Qed.

(** gzgetc (0xa1dd8) and gzgetc_ (0xa20d0): the instance's pc table, stack budgets and fake-stack resources. *)
Hypothesis Hpc0 : pc_of FGzgetc = 0x8b16c.
Hypothesis Hpc1 : pc_of FGzgetc_ = 0x8b510.
Hypothesis Hstk0 : 112 + RT_STACK <= stack_of FGzgetc /\ 112 + stack_of FGz_read <= stack_of FGzgetc.
Hypothesis Hstk1 : 112 + RT_STACK <= stack_of FGzgetc_ /\ 112 + stack_of FGz_read <= stack_of FGzgetc_.
Hypothesis Hres0 : (fk_of FGz_read + 1 <= fk_of FGzgetc)%nat /\ cr_of FGz_read + 1 <= cr_of FGzgetc
                   /\ (lv_of FGz_read <= lv_of FGzgetc)%nat.
Hypothesis Hres1 : (fk_of FGz_read + 1 <= fk_of FGzgetc_)%nat /\ cr_of FGz_read + 1 <= cr_of FGzgetc_
                   /\ (lv_of FGz_read <= lv_of FGzgetc_)%nat.

Theorem gzgetc_okA : gzgetc_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame cl_live cl_frames
                       rd_eof RT nstep fk_of cr_of lv_of.
Proof.
  apply (gzgetc_genA FGzgetc 0x8b16c 0x8b1d0 0x8b268 0x8b3d0 0x8b40c 0x8b3b0 0x1af8e);
    [repeat split | left; exact Hpc0 | exact (proj1 Hstk0) | exact (proj2 Hstk0) | exact (proj1 Hres0)
    | exact (proj1 (proj2 Hres0)) | exact (proj2 (proj2 Hres0))].
Qed.

Theorem gzgetc__okA : gzgetc__stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame cl_live cl_frames
                        rd_eof RT nstep fk_of cr_of lv_of.
Proof.
  apply (gzgetc_genA FGzgetc_ 0x8b16c 0x8b1d0 0x8b268 0x8b3d0 0x8b40c 0x8b3b0 0x1af8e);
    [repeat split | right; split; [exact Hpc1| reflexivity] | exact (proj1 Hstk1) | exact (proj2 Hstk1) | exact (proj1 Hres1)
    | exact (proj1 (proj2 Hres1)) | exact (proj2 (proj2 Hres1))].
Qed.

End Main.
