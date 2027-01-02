(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.DiagIoJFB (        ,           ; G8e item 2a): the B twin of JK3's               (          ,          
    RULING     item 3): the discharge of ZL2W/DiagIoIfaceJFB.open_implJF, the v6 harness's STREAM open at J, from the
    walks of W5B/A/X_openwF (open_walkAF / open_walkBF_ok / open_walkBF_err) and ZL2W/JLiftIoNB's node lemma
    JM_node_openN at    's guard (hypothesis [H_open]).  The A text by the A -> B name map, the B image's thread
    pointer and errno cell, and B's X_open return-pc lemma (                        ).  NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes ubsan_halts.Lib.SysStep Asan.Lib.ImageA Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.Mem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Lib.Decode.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim Asan.Spec.Canon.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_clx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_rlkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RetF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.X_openw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.X_open.
(*           A's X_close Require dropped (no B twin; the open proof uses none of it) *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_small.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_m2s.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_thread.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_consts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_readw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_readw2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_read.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.ImplJAProofs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.DiagIoIfaceJB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.JLiftIoB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.X_openwF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.DiagIoIfaceJFB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.JLiftIoNB.
Local Notation asegs := RtImageB.rtb_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.

Section DiagIoJF.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Context {St : Type}.

(** JLiftIo's instance facts (DiagIoJ's) *)
Hypothesis ARTM_ms : forall Σ, mat_stable (ARTM RT Σ).
Hypothesis ARTM_vm : forall Σ mo mo', vm_same mo mo' -> ARTM RT Σ mo -> ARTM RT Σ mo'.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> same_but_materialized mo mo' -> MR mm mo'.
Hypothesis H_io_ns : forall n,
  match n with NWritev _ _ | NOpen _ | NRead _ _ _ | NClose _ | NIoctl _ _ | NExit _ => ~ silent n | _ => True end.
Hypothesis MR_fdfs : forall mm mo, MR mm mo -> m_fds mo = m_fds mm /\ m_fs mo = m_fs mm.
Hypothesis MR_wfds : forall mm mo f, MR mm mo ->
  fd_lookup f (Z_to_bv 64 1) = fd_lookup (m_fds mo) (Z_to_bv 64 1) ->
  fd_lookup f (Z_to_bv 64 2) = fd_lookup (m_fds mo) (Z_to_bv 64 2) -> MR (with_fds f mm) (with_fds f mo).
Hypothesis H_noexit : forall n mo code mo', match n with NExit _ => False | _ => True end -> ~ nexit n mo code mo'.
Hypothesis MR_std : forall mm mo, MR mm mo ->
  fd_lookup (m_fds mo) (Z_to_bv 64 1) <> None /\ fd_lookup (m_fds mo) (Z_to_bv 64 2) <> None.
Hypothesis MR_cwd : forall mm mo, MR mm mo -> m_cwd mo = m_cwd mm.
Hypothesis MR_unpin : forall mm mo n, MR mm mo -> MR (with_fd_unpinned n mm) (with_fd_unpinned n mo).
(**     (a): the model's stream open NOpen is taken only where the open is safe (Lib/Nodes' nsafe), as     put the
    guard on NOpenR *)
Hypothesis H_open : forall path mo rsp mo' evs,
  step (NOpen path) mo rsp mo' evs <-> nsafe_rt (NOpen path) mo /\ nstep_rt (NOpen path) mo rsp mo' evs.
(* the guard is [nsafe_rt]: [nsafe] below PATH_MAX, True at a long name *)

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK, TP_A, ERRNO_A, SSP_GUARD, g_read_stage in *; lia.

Theorem open_implJF_ok :
  @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.DiagIoIfaceJFB.open_implJF step nexit silent
  MR RT St.
Proof using AF ARTM_ms ARTM_vm MR_mat H_io_ns MR_fdfs MR_wfds MR_std MR_cwd MR_unpin H_noexit H_open.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.DiagIoIfaceJFB.open_implJF.
  intros Σ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st path s lo
    Ha0 Ha1 HB HNZ HSL ST LO SPW (errv & ERR0) (g & G1 & G2) ART0 MI0 HTP HSEP.
  subst a0 a1 tp. unfold TP_A in *.
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  set (usp := bv_unsigned sp) in *.
  pose proof (bv_unsigned_in_range 64 sp) as USR. unfold bv_modulus in USR. change (bv_unsigned sp) with usp in USR.
  assert (ESP : sp = Z_to_bv 64 usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  assert (SEG : SEGTOP_A <= lo) by ul.
  assert (UTOPsp : usp <= 2^47).
  { pose proof (wr_at_below asegs m lo (usp - lo) MI0 (stk_wr m lo usp lo (usp - lo) ST ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia)).
    unfold UTOP in *. lia. }
  assert (EE : errno_cell (Z_to_bv 64 0x5fd150) = 0x5fd0ac) by (unfold errno_cell; rewrite unsigned_lit by lia; reflexivity).
  rewrite EE in ERR0 |- *.
  rewrite ESP at 1.
  apply (JM_sys_of_node step nexit silent MR RT ARTM_ms MR_mat);
    [intros ms1 Hat;
     eapply (JM_node_openN step nexit silent MR RT ARTM_ms ARTM_vm MR_mat MR_fdfs MR_wfds MR_std MR_cwd MR_unpin
               H_noexit (fun p mo => nsafe_rt (NOpen p) mo) nsafe_rt_open_tr nsafe_rt_open_dec nsafe_rt_open_short
               (fun p => H_io_ns (NOpen p)) H_open); exact Hat|].
  eapply evt_mono; [exact (open_walkAF usp path ra gp (Z_to_bv 64 0x5fd150) t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                             s10 s11 t3 t4 t5 t6 F fc m lo g ST SEG LO ltac:(lia) G1 G2 MI0)|].
  intros ms1 (m1 & junk & -> & MU1 & WM1 & MI1 & FR1 & ST1).
  assert (HB1 : bytes_at asegs m1 path (s ++ [Z_to_bv 8 0])).
  { apply (bytes_at_agree asegs m m1 _ _ HB). apply (agree_of_munch _ _ _ _ MU1). intros x Hx. cbn.
    rewrite length_app in Hx. cbn [length] in Hx. split; [lia| exact I]. }
  assert (ERR1 : rw_cells asegs m1 (bv_unsigned (Z_to_bv 64 0x5fd150) + -164) [C4 errv]).
  { rewrite unsigned_lit by lia. apply (rw_cells_agree asegs m m1 _ _ ERR0); [| exact WM1].
    apply (agree_of_munch _ _ _ _ MU1). intros x Hx. cbn in Hx |- *. split; [ul| exact I]. }
  assert (G2' : ro_cells asegs m1 SSP_GUARD [C8 g]).
  { apply (ro_cells_agree asegs m m1 _ _ G2). apply (agree_of_munch _ _ _ _ MU1). intros x Hx. cbn in Hx |- *. split; [ul| exact I]. }
  assert (ART1 : ART RT Σ m1).
  { apply (af_frame RT AF Σ m m1 (usp - 128) ART0); [lia| | exact WM1].
    intros a Ha. rewrite (MU1 a); [reflexivity|]. cbn. split; [intros Hin; apply Ha; left; unfold USTACK_TOP in *; lia| exact I]. }
  split.
  - cbn [at_node]. split; [reflexivity|]. split; [reflexivity|]. split; [first [right; reflexivity | left; reflexivity]|].
    split; [exact HNZ|]. split; [reflexivity|].
    pose proof (bytes_at_bound asegs m1 path _ HB1) as BB. rewrite length_app in BB. cbn [length] in BB.
    cbn [ms_regs ms_mem areg]. rewrite unsigned_lit by lia. split; [exact HB1|].
    (*          (v6 at_node): the name lies below the task top (bytes in the image or the stack) *)
    assert (NE : s ++ [Z_to_bv 8 0] <> []).
    { intros E. apply (f_equal (@length byte)) in E. rewrite length_app in E. cbn [length] in E. lia. }
    pose proof (bytes_at_below asegs m1 path _ MI1 HB1 NE) as BU. rewrite length_app in BU. cbn [length] in BU.
    unfold UTOP in BU. lia.
  - intros rsp r Hdec. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Decode.dec_open
    in Hdec.
    apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Decode.dec_plain_Some in Hdec.
    destruct r as [e|v].
    + destruct Hdec as [-> He].
      change (nret ?x ?y) with (nretA x y).
      unfold efferr, eff0, errno_ret. rewrite nretA_MSsvc, mkR_set_a0, pc_93368.
      eapply evt_mono; [exact (open_walkBF_err usp path e ra gp (Z_to_bv 64 0x5fd150) t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                                 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 lo g errv junk ST1 SEG LO ltac:(lia) He FR1 G2' ERR1
                                 ltac:(rewrite unsigned_lit; lia) ltac:(rewrite unsigned_lit by lia; lia) MI1)|].
      intros ms3 (m2 & RS & MU2 & WM2 & MI2 & ERR2 & ST2).
      rewrite unsigned_lit in MU2, ERR2 by lia.
      assert (ART2 : ART RT Σ m2).
      { apply (af_frame RT AF Σ m m2 (usp - 128) ART0); [lia| | exact (wmono_trans asegs m m1 m2 WM1 WM2)].
        intros a Ha. rewrite (MU2 a), (MU1 a); [reflexivity| |].
        - cbn. split; [intros Hin; apply Ha; left; unfold USTACK_TOP in *; lia| exact I].
        - cbn. split; [intros Hin; apply Ha; left; unfold USTACK_TOP in *; lia|]. split; [| exact I].
          intros Hin. apply Ha. right; left. apply client_static_intro. lia. }
      split; [reflexivity|]. exists m2.
      split; [rewrite ESP; exact RS|].
      split; [| exact ERR2].
      split; [exact ART2|]. split; [exact MI2|]. split; [exact (wmono_trans asegs m m1 m2 WM1 WM2)|].
      split; [exact ST2|].
      apply (munch_merge [(usp - 96, usp)] [(usp + -112, usp + -96); (0x5fd0ac, 0x5fd0ac + 4)] _ m m1 m2 MU1 MU2).
      intros x Hx. cbn in Hx |- *. intuition lia.
    + destruct Hdec as (-> & Hok & Hv). apply andb_prop in Hok. destruct Hok as (Hok1 & Hok2).
      apply Z.leb_le in Hok1. apply Z.leb_le in Hok2.
      change (nret ?x ?y) with (nretA x y).
      unfold eff0. rewrite nretA_MSsvc, mkR_set_a0, pc_93368.
      eapply evt_mono; [exact (open_walkBF_ok usp path v ra gp (Z_to_bv 64 0x5fd150) t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                                 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 lo g junk ST1 SEG LO ltac:(lia) ltac:(lia) FR1 G2' MI1)|].
      intros ms3 (RS & ST2).
      split; [reflexivity|]. exists m1.
      split; [rewrite ESP; exact RS|].
      split; [exact ART1|]. split; [exact MI1|]. split; [exact WM1|]. split; [exact ST2|].
      intros x Hx. apply MU1. cbn in Hx |- *. intuition lia.
Qed.

End DiagIoJF.
