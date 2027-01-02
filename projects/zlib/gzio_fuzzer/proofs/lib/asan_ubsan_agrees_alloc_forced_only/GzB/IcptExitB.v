(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/X_exit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed; 42 of its 133 lines of code are new or changed and 239 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/GzB/IcptExitB.v of this fuzz target, with its module paths changed. *)
                                                  
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ITree Nodes Decode SysStep ImageA RzCPS NodesA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Monad Stdio Canon.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ProgDetPure.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface D_iface D_defs D_kit D_clx FX_Exit FX_Stdio_iface F_stdio_write F_stdio_exit. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import X_bridge X_bridge2. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import I_iodefs F_fwrite I_fwrite X_atexit X_xdefs X_unreg X_fini X_exitw X_exit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_rep RT_artfacts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import SoLines ArtXit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section ExitL.
Variable RT : rt_sig.
Variable XENV : mem -> Prop.
Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.

(** A/D_iface's exit_contract on [so_shape_l] *)
Definition exit_contract_l : Prop :=
  forall (Σ : rts RT) F0 fs0 (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F (fc : fcsr0) (m : mem) (so : stdout_st) (code lo : Z),
  a0 = Z_to_bv 64 code -> 0 <= code < 256 -> tp = Z_to_bv 64 0x604d18 ->
  so_shape_l so ->
  fd_lookup F0 (Z_to_bv 64 1) = Some (FdChannel (Z_to_bv 64 1)) ->
  OUT_rep so m -> ERR_rep m -> XENV m ->
  ART RT Σ m -> mem_inv bsegs m -> call_ok RT Σ m sp lo -> io_ssp m ->
  cpsE bsegs (ASTA RT Σ (PMfd F0 fs0) (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                                                     s10 s11 t3 t4 t5 t6 F fc e_exit m)))
    (evw 1 (so_buf so)) (EXITc fs0 code).
End ExitL.

(** the exit flush's fact about the buffer, on SoLines' shapes *)
Lemma so_shape_l_flush : forall so, so_shape_l so -> (so_first so = false \/ so_buf so = []) /\ zlength (so_buf so) <= 2^26.
Proof.
  intros so [->|(L & HL & ->)].
  - split; [right; reflexivity| unfold zlength; cbn; lia].
  - split; [left; reflexivity|]. cbn [so_lines_l so_buf]. lia.
Qed.

Section XExitL.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis AF_XIT : forall Σ m, ART RT Σ m -> xit_rt m.

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.

Theorem exit_ok_l : exit_contract_l RT XENVA OUT_repA ERR_repA.
Proof using AF AF_XIT.
  intros Σ F0 fs0 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m so code lo
    Ha0 Hcode Htp Hso HFD OUT ERR XE ART0 MI0 CALL SSP.
  intros T c Hc Hk.
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  pose proof (af_sp0_win RT AF Σ m ART0) as SP0W.
  destruct CALL as (ST & LOW & LOR & SPT & SPA).
  set (usp := bv_unsigned sp) in *.
  pose proof (bv_unsigned_in_range 64 sp) as USR. unfold bv_modulus in USR. change (bv_unsigned sp) with usp in USR.
  assert (ESP : sp = Z_to_bv 64 usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  rewrite ESP in Hc.
  destruct (AF_XIT Σ m ART0) as (FA & GF & GCX & (dso & DSO) & GX & UG1 & UG2 & RG & MUX & SHC & AI & CP & THR & RMS & COV
                                 & SC1 & SC2 & SC3).
  destruct XE as (((tid & HT & TID) & (fin & p1 & p2 & ATX) & ATA & EXL & (cdt & thr & sec & tm1 & LIBC) & OFL & SEU & SOU & SIN & SINU
                  & GDS & (flag & FLGNZ & FLG) & CPL & (o1 & o2 & o3 & O1 & O2 & O3)) & INCB).
  destruct SSP as (g & G1 & G2).
  assert (LO0 : 0x7fff7f800000 <= lo) by ul.
  pose proof (so_shape_l_flush so Hso) as SOK.

  set (Qfin := fun (x : unit * stdout_st) (ms' : machine_state) =>
                 ms_svc_pending ms' = Some (Z_to_bv 64 94) /\ areg ms' 10 = Z_to_bv 64 code).
  assert (IMPL : impl bsegs (at_node bsegs) ((stdout_exit_flush so_id so_set : @M stdout_st unit) so) (epost Qfin)
                   (entry_st ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                      t3 t4 t5 t6 F fc e_exit m)).
  { assert (EU : bv_unsigned (Z_to_bv 64 usp) = usp) by (apply unsigned_lit; lia).
    eapply impl_evt.
    { exact (exit_prefix_spec ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               F fc m lo code tid fin p1 p2 cdt thr sec tm1 o1 o2 o3 flag dso Ha0 Htp ltac:(lia) ltac:(rewrite EU; exact ST)
               ltac:(rewrite EU; ul) ltac:(lia) TID HT ATX INCB ATA EXL LIBC COV FA GF GCX DSO GX CPL FLG FLGNZ (conj UG1 UG2) RG MUX SHC AI CP
               THR RMS SC1 SC2 SC3 GDS O1 O2 O3 MI0). }
    intros ms1 PO. unfold exit_prefix_post in PO.
    destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 & -> & MU1 & WM1 & MI1 & ST1).
    rewrite EU in MU1, ST1.
    assert (AG1 : agree_on (fun x => (0x624fa8 <= x < 0x624fb0) \/ (0x625410 <= x < 0x625c68) \/ (0xcd038 <= x < 0xcd330)
                                     \/ (0xc9700 <= x < 0xc9708) \/ (0x624d58 <= x < 0x624d60)) m m1).
    { apply (agree_of_munch _ _ _ _ MU1). intros x Hx. cbn [outside]. ul. }
    Local Ltac tr AG1 WM1 H := apply (rw_cells_agree bsegs _ _ _ _ H); [apply (agree_sub _ _ _ _ AG1); intros xa Hxa; cbn in Hxa; lia| exact WM1].
    assert (LIBC1 : rw_cells bsegs m1 0x624fa8 [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1]) by tr AG1 WM1 LIBC.
    assert (OFL1 : rw_cells bsegs m1 0x625410 [C8 (Z_to_bv 64 0)]) by tr AG1 WM1 OFL.
    assert (SINU1 : rw_cells bsegs m1 0xcd300 [C8 (Z_to_bv 64 0xcd218)]) by tr AG1 WM1 SINU.
    assert (SOU1 : rw_cells bsegs m1 0xcd210 [C8 (Z_to_bv 64 0xcd128)]) by tr AG1 WM1 SOU.
    assert (SEU1 : rw_cells bsegs m1 0xcd120 [C8 (Z_to_bv 64 0xcd038)]) by tr AG1 WM1 SEU.
    assert (SIN1 : stdin_file m1).
    { destruct SIN as (j0 & j1 & j2 & j3 & j4 & C). exists j0, j1, j2, j3, j4. tr AG1 WM1 C. }
    assert (OUT1 : stdout_file m1 so).
    { apply (stdout_file_agree so m m1); [| exact WM1| exact OUT]. apply (agree_sub _ _ _ _ AG1). intros xa Hxa. lia. }
    assert (ERR1 : stderr_file m1).
    { apply stderr_wfile0_file. apply (stderr_wfile0_agree m m1); [| exact WM1| exact ERR]. apply (agree_sub _ _ _ _ AG1). intros xa Hxa. lia. }
    assert (G11 : ro_cells bsegs m1 0xc9700 [C8 (Z_to_bv 64 0x624d58)]).
    { apply (ro_cells_agree bsegs m m1 _ _ G1). apply (agree_sub _ _ _ _ AG1). intros xa Hxa. cbn in Hxa. lia. }
    assert (G21 : ro_cells bsegs m1 0x624d58 [C8 g]).
    { apply (ro_cells_agree bsegs m m1 _ _ G2). apply (agree_sub _ _ _ _ AG1). intros xa Hxa. cbn in Hxa. lia. }
    assert (EU16 : bv_unsigned (Z_to_bv 64 (usp + -16)) = usp + -16) by (apply unsigned_lit; ul).
    pose proof (stdio_exit_proof so_id so_set (fun _ _ => eq_refl) (fun _ _ _ => eq_refl) (fun _ => eq_refl)) as SE.
    unfold stdio_exit_spec_stmt in SE.
    pose proof (SE (Z_to_bv 64 0xb82e0) (Z_to_bv 64 (usp + -16)) gp tp u0 u1 u2 (Z_to_bv 64 code) s1 b0 b1 b2 b3 b4 b5 b6 b7
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 F fc m1 lo so g cdt thr sec tm1
                  ltac:(rewrite EU16; exact ST1) LIBC1 OFL1 SINU1 SIN1 SOU1 SEU1 OUT1 ERR1 G11 G21 MI1 Htp
                  ltac:(rewrite EU16; ul) ltac:(ul)) as IM.
    clear SE. unfold implM in IM.
    rewrite EU.
    eapply impl_post_evt''; [exact IM|].
    intros [|[xr so']] ms2 H2; [apply evt_done; exact I|].
    cbn [epost fst snd] in H2 |- *. unfold stdio_exit_post in H2.
    destruct H2 as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & so'' & m2 & -> & _ & _ & MI2 & _).
    rewrite (ret_pc_even 0xb82e0) by lia.
    eapply evt_mono; [exact (exit_tail_spec (usp + -16) code gp tp v0 v1 v2 s1 c0 c1 c2 c3 c4 c5 c6 c7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                               v3 v4 v5 v6 F fc m2 ltac:(lia) ltac:(assumption))|].
    intros ms3 (ra3 & ->). split; reflexivity. }

  assert (RZ : rz bsegs c (TT ((stdout_exit_flush so_id so_set : @M stdout_st unit) so) (fun _ => t_emit [] T))).
  { apply (impl_realizes bsegs SEGTOP_A asegs_wx asegs_below [1] _ (rt_allow RT Σ) (fun mo => ARTM RT Σ mo /\ PMfd F0 fs0 mo) Qfin
             (fun _ => t_emit [] T)
             (entry_st ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6 F fc e_exit m) c
             (ASTA_PM_mat_stable RT AF Σ F0 fs0)); [| exact (tok_exit_flush so (proj1 SOK) (proj2 SOK))| exact Hc| exact IMPL|].
    - intros mo fd (HAR & HF & _) Hin. cbn in Hin. destruct Hin as [<-|[]]. rewrite HF. exact HFD.
    - intros x ms' c' (HS & HA0) Hc'.
      assert (R : rz bsegs c' T).
      { apply Hk.
        exists (rt_allow RT Σ), (eq ms'), (fun mo => ARTM RT Σ mo /\ PMfd F0 fs0 mo). split; [exact Hc'|]. split.
        + intros ms <-. split; [right; exact HS| exact HA0].
        + intros mo (_ & _ & HFS). exact HFS. }
      eapply rz_conseq'; [exact R|]. apply t_eq_sym, t_emit_nil_eq. exact (rz_nonempty bsegs _ _ R). }
  eapply rz_conseq'; [exact RZ|].
  eapply t_eq_trans; [apply TT_exit_flush; [exact (proj1 SOK)| exact (proj2 SOK)| apply t_emit_has_nil]|].
  eapply t_eq_trans; [apply t_eq_sym, t_emit_app|]. rewrite app_nil_r. apply t_eq_refl.
Qed.

End XExitL.

(** at the runtime's instance RTA: AF_XIT is GzA/ArtXit's rta_xit *)
Theorem rta_exit_l : exit_contract_l RTA XENVA OUT_repA ERR_repA.
Proof. exact (exit_ok_l RTA rta_art_facts rta_xit). Qed.
