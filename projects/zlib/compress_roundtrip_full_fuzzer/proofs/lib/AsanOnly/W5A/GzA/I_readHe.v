(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5a-carry (            ): GzA/I_readHe.v, source md5                                 , mover md5                                  *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* reloc-w5rta f30b8cc7b0f60a341693a558e9589744 *)
(* gzio_fuzzer's ASan image: the read interceptor's ERROR arm, into a buffer anywhere in client memory (       , HNE-3
      ,          ; gzio row 1 under R1 at alloc_forced_cfg; DRAFT in        's R1 twin).
   GzA/IcptGz's read_icontract_heap covers a file fd reading bytes. GzStW's read model also answers with an errno
   (GzInst/GzStW.read_resW): EBADF on a fd that does not read a file (none, write-only, append), EISDIR on a directory,
   and R1's EINVAL past 2^63 - 1. read_icontract_heap_err is that arm: REAL(read) returns -1 with errno set, no
   WRITE_RANGE, nothing else written. Compress tier 1's A/I_read.read_dir_ok (EISDIR on the static stage) with the
   buffer a parameter (GzA/I_readHw's read_walkA_h, and [read_walkB_err_h] here) and every errno answer
   ([ast_read_err]). A 0-byte read needs no arm here: gzopsW's model is unr there (its guard has 0 < n). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  ubsan_halts.Lib.Nodes Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.RelSpec
  ubsan_halts.Lib.RelSpecF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim Asan.Spec.Canon
  ubsan_halts.Spec.Stdio ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_small.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_m2s.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_thread.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_consts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_qck.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_open.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.GzA.IcptGz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.GzA.I_readHw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.GzA.I_readH.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.

Local Definition zal (k x r : Z) : Prop := (x mod k = r)%Z.
Local Lemma zal_ex : forall k x r : Z, (0 < k)%Z -> (x mod k = r)%Z -> exists q, x = (k * q + r)%Z.
Proof. intros k x r Hk H. exists (x / k)%Z. rewrite <- H. apply Z.div_mod. lia. Qed.
Local Ltac zlit x := lazymatch x with Zpos _ => idtac | Z0 => idtac | Zneg _ => idtac end.
Local Ltac zget_mod t :=
  lazymatch type of t with
  | (?x mod ?k = ?r)%Z => let H' := fresh "Hzm" in pose proof t as H'
  | ?A /\ ?B => first [ zget_mod constr:(proj1 t) | zget_mod constr:(proj2 t) ]
  end.
Local Ltac zhide :=
  repeat match goal with
  | H : context [(?x mod ?k)%Z] |- _ => zlit x; zlit k; let v := eval cbv in (x mod k)%Z in change (x mod k)%Z with v in H
  end;
  repeat match goal with
  | H : (?x mod ?k = ?r)%Z |- _ =>
      let q := fresh "zq" in let Hq := fresh "Hzq" in
      destruct (zal_ex k x r (eq_refl : (0 < k)%Z) H) as [q Hq]; change (zal k x r) in H
  | H : context [(?x mod ?k = ?r)%Z] |- _ =>
      lazymatch type of H with (_ mod _ = _)%Z => fail | _ => idtac end;
      (try zget_mod H); change (x mod k = r)%Z with (zal k x r) in H
  end;
  repeat match goal with
  | H : context [(2 ^ ?k)%Z] |- _ => let T := type of H in zify_arith_prop T;
      let v := eval cbv in (2 ^ k)%Z in lazymatch v with Zpos _ => change (2 ^ k)%Z with v in H end
  end.

(* back from the read syscall with an errno: compress's read_walkB_err with the buffer a parameter *)
Lemma read_walkB_err_h : forall (sp fd buf count e : Z) (ra gp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem) (lo : Z) junk junk1 (errv : word),
  stk asegs m lo (sp + -2144) -> 0x7fff7f800000 <= lo -> lo + 2304 <= sp -> sp < 2^47 -> 0 <= fd < 2^32 -> 0 <= count < 2^47 ->
  0 <= buf < 2^47 -> 1 <= e <= 4095 ->
  rw_cells asegs m 0x5fa4ac [C4 errv] ->
  rw_cells asegs m (sp + -2144) [CB 8 junk1; C8 (Z_to_bv 64 (symaddr (Symbols.Asan.s____interceptor_read + 0x50)%Z))] ->
  rw_cells asegs m (sp + -2128) [CB 2080 junk] ->
  rw_cells asegs m (sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  mem_inv asegs m ->
  evt asegs (fun ms' => exists (m' : mem),
                 (exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
                 ms' = MS (mkR ra (Z_to_bv 64 sp) gp (Z_to_bv 64 0x5fa550) t0' t1' t2' s0 s1 (Z_to_bv 64 (-1)) a1' a2' a3' a4' a5' a6' a7'
                              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F (ret_pc ra) fc None m' (seg_rom asegs))
                 /\ munch [(sp + -2144, sp); (0x5fa4ac, (symaddr (Symbols.Asan.s_builtin_tls + 0x28)%Z))] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
                 /\ rw_cells asegs m' 0x5fa4ac [C4 (Z_to_bv 64 e)]
                 /\ stk asegs m' lo sp)
    (MS (mkR (Z_to_bv 64 (symaddr (Symbols.Asan.s_read + 0x28)%Z)) (Z_to_bv 64 (sp + -2144)) gp (Z_to_bv 64 0x5fa550) t0 t1 t2 (Z_to_bv 64 sp) (Z_to_bv 64 buf)
             (Z_to_bv 64 (- e)) (Z_to_bv 64 buf) (Z_to_bv 64 count) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0)
             (Z_to_bv 64 0) (Z_to_bv 64 63) (Z_to_bv 64 count) (Z_to_bv 64 fd) (Z_to_bv 64 1) s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6)
        F (Z_to_bv 64 (symaddr (Symbols.Asan.s___syscall_cp_c + 0x20)%Z)) fc None m (seg_rom asegs)).
Proof.
  intros until errv. intros ST LO0 LO UT Hfd Hcnt Hbuf He ERR FRr FRb FRt MI.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(sp + -2144, sp); (0x5fa4ac, (symaddr (Symbols.Asan.s_builtin_tls + 0x28)%Z))] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (EE : bv_unsigned (Z_to_bv 64 (- e)) = 2^64 - e) by (rewrite unsigned_lit_wrap; Z.div_mod_to_equations; lia).
  zhide.
  do 4 step.
  do 3 step.
  assert (C1 : bv_ltu (Z_to_bv 64 (- e)) (Z_to_bv 64 (-4095)) = false).
  { unfold bv_ltu. rewrite EE, (unsigned_lit_wrap (-4095)). change ((-4095) mod 2^64) with 18446744073709547521. apply Z.ltb_ge. lia. }
  rewrite C1; cbv iota.
  release_frame FRr ST (sp + -2128).
  carve_frame 16%nat ST. rename FR into FRs.
  step. step. change (Z_to_le_bytes 8 295956) with (le8 (Z_to_bv 64 295956)). mem_after_store.
  step.
  step. rewrite EE.
  assert (ES : bv_swrap 32 (2^64 - e + 0) = - e).
  { rewrite Z.add_0_r. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
    change (2 ^ Z.of_N 32) with (2^32). change (2 ^ 32 `div` 2) with (2^31).
    replace (2^64 - e + 2^31) with ((2^31 - e) + 2^32 * 2^32) by lia. rewrite Z.mod_add by lia. rewrite Z.mod_small by lia. lia. }
  do 4 step.
  do 6 step.
  release_frame FRs ST (sp + -2128).
  step. if_false.
  step. if_true.
  release_frame FRb ST (sp + -48).
  do 9 step.
  release_frame FRt ST sp.
  apply evt_done. eexists. split.
  { do 14 eexists. reflexivity. }
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
  rewrite negw_errno in ERR by lia. replace (2^64 - (2^64 - e)) with e in ERR by lia.
  split; [exact ERR| exact ST].
Qed.

(* the read node's errno answers at the kernel model *)
Definition rd_err (F0 : list (word * FdEntry)) (fd count e : Z) : Prop :=
  (fd_lookup F0 (Z_to_bv 64 fd) = None /\ e = EBADF)
  \/ ((exists q, fd_lookup F0 (Z_to_bv 64 fd) = Some (FdDir q)) /\ e = EISDIR)
  \/ (exists p off, (fd_lookup F0 (Z_to_bv 64 fd) = Some (FdFileW p off) \/ fd_lookup F0 (Z_to_bv 64 fd) = Some (FdFileA p off))
                    /\ e = EBADF)
  \/ (exists p off, fd_lookup F0 (Z_to_bv 64 fd) = Some (FdFile p off) /\ rw_pos_einvalb off count = true /\ e = EINVAL).

Lemma rd_err_range : forall F0 fd count e, rd_err F0 fd count e -> 1 <= e <= 4095.
Proof.
  intros F0 fd count e [[_ ->]|[[_ ->]|[(p & off & _ & ->)|(p & off & _ & _ & ->)]]]; unfold EBADF, EISDIR, EINVAL; lia.
Qed.

Section ErrNode.
Variable segs : list Segment.
Variable segtop : Z.
Hypothesis Hwx : wx_segs_nowrap segs.
Hypothesis Hsegs : segs_below_b segs segtop = true.

(* NodesA's ast_read_einval / ast_read_dir, and EBADF, in one rule *)
Lemma ast_read_err : forall A Pm PM K KM fd buf count e,
  3 <= fd < 2^32 -> 0 < count <= 0x7ffff000 -> 0 <= buf -> buf + count <= 0x800000000000 -> mat_stable KM ->
  (forall ms, Pm ms -> ms_svc_pending ms = Some (Z_to_bv 64 63) /\ areg ms 10 = Z_to_bv 64 fd
                       /\ areg ms 11 = Z_to_bv 64 buf /\ areg ms 12 = Z_to_bv 64 count
                       /\ K (nretA ms (efferr e))) ->
  (forall mo, PM mo -> rd_err (m_fds mo) fd count e /\ KM mo) ->
  cps segs (AST segtop A Pm PM) (AST segtop A K KM).
Proof using Hwx Hsegs.
  intros A Pm PM K KM fd buf count e Hfd Hcnt Hb0 Hbuf HKM Hm HM. apply (ast_node1 segs segtop Hwx Hsegs); [exact HKM|].
  intros ms mo (Hmc & HPm & HPM & _). cbn [cfg_ms cfg_model] in *.
  destruct (Hm _ HPm) as (Hsvc & Ha0 & Ha1 & Ha2 & HK). destruct (HM _ HPM) as (Herr & HKMm).
  rewrite restrict_svc in Hsvc. rewrite restrict_areg in Ha0, Ha1, Ha2.
  exists (Z_to_bv 64 63), (efferr e), mo.
  (*            (   ): NodesA.ast_node1's node certificate (read reads no user memory) *)
  split; [exact Hsvc|]. split; [intros r _; apply blind_lit; lia|]. split.
  { intros r. rewrite syscall_spec_63 by reflexivity. rewrite in_a0_si, in_a1_si, in_a2_si, Ha0, Ha1, Ha2.
    rewrite fd32_id by (rewrite unsigned_lit; lia).
    assert (Hacc : access_okb (Z_to_bv 64 buf) (bv_unsigned (Z_to_bv 64 count)) = true) by (apply access_okb_wr; unfold TASK_SIZE; lia).
    destruct Herr as [[Hlk ->]|[[Hlk ->]|[(p & off & Hlk & ->)|(p & off & Hlk & Hpos & ->)]]].
    - apply (read_ebadf_outcome _ _ _ _ _ _ Hlk).
    - destruct Hlk as [q Hlk]. apply (read_dir_outcome _ _ _ _ _ _ _ Hlk Hacc).
    - apply (read_wronly_outcome _ _ _ _ _ _ p off Hlk).
    - apply (read_file_einval_outcome _ _ _ _ _ _ p off Hlk Hacc). rewrite unsigned_lit by lia. exact Hpos. }
  split; [apply vm_same_refl|]. split; [apply io_eff_mkEffect|]. split; [apply ranges_avoid_nil'|].
  split; assumption.
Qed.

End ErrNode.

Section IO.
Variable RT : rt_sig.

(* read(fd, buf, count) when the kernel answers with an errno: -1, errno set, nothing else written *)
Definition read_icontract_heap_err : Prop :=
  forall (Σ : rts RT) F0 fs0 (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (fd buf count e : Z) (lo : Z),
  a0 = Z_to_bv 64 fd -> a1 = Z_to_bv 64 buf -> a2 = Z_to_bv 64 count ->
  3 <= fd < 2^32 -> 0 < count <= 0x7ffff000 -> 0 < buf -> buf + count <= 2^47 -> checked_dst RT Σ m sp buf count ->
  rd_err F0 fd count e ->
  (forall i, 0 <= i < 4 -> client_static (errno_cell tp + i)) ->
  tp = Z_to_bv 64 0x5fa550 -> (exists v, rw_cells asegs m (errno_cell tp) [C4 v]) ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo ->
  cps asegs (ASTA RT Σ (PMfd F0 fs0) (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                                                    s10 s11 t3 t4 t5 t6 F fc e_read m)))
    (ASTA RT Σ (PMfd F0 fs0)
       (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 (-1)) fc m' ms
          /\ rt_after RT Σ (bv_unsigned sp) lo m m'
          /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) [(errno_cell tp, errno_cell tp + 4)] m m'
          /\ rw_cells asegs m' (errno_cell tp) [C4 (Z_to_bv 64 e)])).

End IO.

Section XReadHe.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis AF_RD : forall Σ m, ART RT Σ m ->
  rw_cells asegs m g_asan_inited [C1 (Z_to_bv 8 1)] /\ rw_cells asegs m g_REAL_read [C8 (Z_to_bv 64 e_musl_read)] /\ m2s_cells m.

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK, kLowMemEnd, kHighShadowEnd, kHighMemEnd in *; lia.

Theorem read_heap_err_ok : read_icontract_heap_err RT.
Proof using AF AF_RD.
  intros Σ F0 fs0 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    fd buf count e lo Ha0 Ha1 Ha2 Hfd Hcnt Hb0 Hbt CHK HERR HERRS HTP (errv & ERR0) ART0 MI0 CALL.
  subst a0 a1 a2 tp.
  intros T c Hc Hk.
  pose proof (rd_err_range _ _ _ _ HERR) as He.
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  pose proof (af_sp0_win RT AF Σ m ART0) as SP0W.
  destruct CALL as (ST & LOW & LOR & SPT & SPA).
  set (usp := bv_unsigned sp) in *.
  pose proof (bv_unsigned_in_range 64 sp) as USR. unfold bv_modulus in USR. change (bv_unsigned sp) with usp in USR.
  assert (ESP : sp = Z_to_bv 64 usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  rewrite ESP in Hc.
  destruct (AF_RD Σ m ART0) as (AI & RR & M2S).
  assert (EE : errno_cell (Z_to_bv 64 0x5fa550) = 0x5fa4ac) by (unfold errno_cell; rewrite unsigned_lit by lia; reflexivity).
  rewrite EE in ERR0, HERRS, Hk.
  assert (LO0 : 0x7fff7f800000 <= lo) by ul.
  pose proof (read_walkA_h usp fd buf count ra gp (Z_to_bv 64 0x5fa550) t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                s10 s11 t3 t4 t5 t6 F fc m lo ST LO0 ltac:(ul) ltac:(ul) ltac:(lia) ltac:(lia) ltac:(lia) RR AI MI0) as W1.
  lazymatch type of W1 with evt asegs _ ?X =>
    assert (W1' : forall ms, eq X ms -> evt asegs _ ms) by (intros ms <-; exact W1) end.
  clear W1.
  apply (cps_realizes asegs _ _ _ c (asta_evt RT AF Σ F0 fs0 _ _ W1') Hc). intros c1 Hc1.
  destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (m1 & junk & junk1 & -> & MU1 & WM1 & MI1 & FRb & FRt & FRr & ST1) & Hc1').
  set (msA := MSsvc (mkR (Z_to_bv 64 (symaddr (Symbols.Asan.s_read + 0x28)%Z)) (Z_to_bv 64 (usp + -2144)) gp (Z_to_bv 64 0x5fa550) t0 t1 t2 (Z_to_bv 64 usp)
                       (Z_to_bv 64 buf) (Z_to_bv 64 fd) (Z_to_bv 64 buf) (Z_to_bv 64 count) (Z_to_bv 64 0)
                       (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 63) (Z_to_bv 64 count) (Z_to_bv 64 fd) (Z_to_bv 64 1)
                       s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (symaddr (Symbols.Asan.s___syscall_cp_c + 0x1c)%Z)) (Z_to_bv 64 63) fc None m1 (seg_rom asegs)) in *.
  unfold ASTA in Hc1'.
  apply (ast_read_err asegs SEGTOP_A asegs_wx asegs_below (rt_allow RT Σ) (eq msA) (fun mo => ARTM RT Σ mo /\ PMfd F0 fs0 mo)
           (fun ms => nretA msA (efferr e) = ms) (fun mo => ARTM RT Σ mo /\ PMfd F0 fs0 mo)
           fd buf count e); [lia| lia| lia| ul| exact (ASTA_PM_mat_stable RT AF Σ _ fs0)| | | exact Hc1'|].
  - intros ms <-. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; reflexivity.
  - intros mo (HAR & HF & HF2). rewrite HF. split; [exact HERR|]. split; [exact HAR| split; assumption].
  - intros c2 Hc2.
    assert (EQ : nretA msA (efferr e)
                 = MS (mkR (Z_to_bv 64 (symaddr (Symbols.Asan.s_read + 0x28)%Z)) (Z_to_bv 64 (usp + -2144)) gp (Z_to_bv 64 0x5fa550) t0 t1 t2 (Z_to_bv 64 usp)
                        (Z_to_bv 64 buf) (Z_to_bv 64 (- e)) (Z_to_bv 64 buf) (Z_to_bv 64 count) (Z_to_bv 64 0)
                        (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 63) (Z_to_bv 64 count) (Z_to_bv 64 fd) (Z_to_bv 64 1)
                        s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                   F (Z_to_bv 64 (symaddr (Symbols.Asan.s___syscall_cp_c + 0x20)%Z)) fc None m1 (seg_rom asegs)).
    { unfold msA, efferr, eff0, errno_ret. rewrite nretA_MSsvc, mkR_set_a0, pc_93368. reflexivity. }
    rewrite EQ in Hc2. clear EQ.
    assert (ERR1 : rw_cells asegs m1 0x5fa4ac [C4 errv]).
    { apply (rw_cells_agree asegs m m1 _ _ ERR0); [| exact WM1].
      apply (agree_of_munch _ _ _ _ MU1). intros x Hx. cbn in Hx |- *. split; [ul| exact I]. }
    pose proof (read_walkB_err_h usp fd buf count e ra gp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 lo
                  junk junk1 errv ST1 LO0 ltac:(ul) ltac:(ul) ltac:(lia) ltac:(lia) ltac:(lia) He ERR1 FRr FRb FRt MI1) as W2.
    lazymatch type of W2 with evt asegs _ ?X =>
      assert (W2' : forall ms, eq X ms -> evt asegs _ ms) by (intros ms <-; exact W2) end.
    clear W2.
    apply (cps_realizes asegs _ _ _ c2 (asta_evt RT AF Σ _ fs0 _ _ W2') Hc2). intros c3 Hc3. apply Hk.
    destruct (ASTA_unpack RT Σ _ _ c3 Hc3) as (ms3 & (m3 & RS & MU3 & WM3 & MI3 & ERR3 & ST3) & Hc3').
    assert (MUT : munch [(usp - 2144, usp); (0x5fa4ac, (symaddr (Symbols.Asan.s_builtin_tls + 0x28)%Z))] m m3).
    { apply (munch_merge [(usp - 2144, usp)] [(usp + -2144, usp); (0x5fa4ac, (symaddr (Symbols.Asan.s_builtin_tls + 0x28)%Z))] _ m m1 m3 MU1 MU3).
      intros x Hx. cbn in Hx |- *. intuition lia. }
    assert (WMT : wmono asegs m m3) by exact (wmono_trans asegs m m1 m3 WM1 WM3).
    eapply ASTA_conseq; [exact Hc3'|]. intros ms <-. exists m3. split.
    { rewrite ESP. destruct RS as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & ->).
      do 15 eexists. reflexivity. }
    split; [split; [| split; [exact MI3| split; [exact WMT| exact ST3]]]|].
    + apply (af_frame RT AF Σ m m3 (usp - 2304) ART0); [ul| | exact WMT].
      intros a Ha. apply MUT. cbn. split; [intros Hin; apply Ha; left; ul|]. split; [| exact I].
      intros Hin. apply Ha. right; left. replace (bv_unsigned a) with (0x5fa4ac + (bv_unsigned a - 0x5fa4ac)) by lia.
      apply HERRS. lia.
    + split; [| exact ERR3].
      intros a Ha Hout. apply MUT. cbn in Hout |- *. split; [| exact Hout].
      destruct (aclient_split_h RT AF Σ m usp _ ART0 Ha); ul.
Qed.

End XReadHe.
