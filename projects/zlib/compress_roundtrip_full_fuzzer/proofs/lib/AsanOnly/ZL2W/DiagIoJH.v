(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.DiagIoJH (mmap-port,           ;           FUZZJ (A2) "a NEW J read walk for a heap destination").  NEW.
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
    [read_implJH]: read(fd, buf, count) at e_read into a buffer ANYWHERE in client memory (the round-trip program's
    heap blocks), at the walk-level judgment JM.  It is unit-d's ZL2W/DiagIoIfaceJ.read_implJ with the static stage
    replaced by a parameter [buf], the count up to the node's           , and a MUNCH post (everything outside the
    interceptor's 2304 stack bytes and the errno cell / the bytes read is unchanged), which a K bridge reads without a
    held frame.
    [read_implJH_ok]: the proof is unit-d's DiagIoJ.read_implJ_ok (JLiftIo's JM_sys_of_node + JM_node_read) over
                  's heap walks (W5A/GzA/I_readHw read_walkA_h / read_walkB_eof_h, I_readHe read_walkB_err_h,
    I_readHw2 read_walkB_pos_h: the quick check, the byte-exact check and __asan_region_is_poisoned), with
    W5A/GzA/I_readH.read_heap_ok's transport of the buffer's shadow.  The J instance and the runtime facts are
    parameters, as in DiagIoJ: AF, AF_ICPT (DiagIoJ's), AF_SHW (I_readH's; DrvJRtba.djr_SHW at RTBA), RIP, and
    JLiftIo's instance facts. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes ubsan_halts.Lib.SysStep Asan.Lib.ImageA Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.Mem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Lib.Decode.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim Asan.Spec.Canon.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_clx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.RetF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_open.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_small.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_m2s.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_thread.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_consts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_qck.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_read.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.GzA.I_readHw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.GzA.I_readHw2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.GzA.I_readHe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.GzA.I_readH.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.ImplJAProofs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.ZL2W.JLiftIo.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section DiagIoJH.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : rt_sig.
Context {St : Type}.

Local Notation JMs := (JM step nexit silent MR RT (St := St)).

(** READ into a client buffer: read(fd, buf, count) at e_read *)
Definition read_implJH : Prop :=
  forall (Σ : rts RT) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem) (st : St) (fd buf count lo : Z),
  a0 = Z_to_bv 64 fd -> a1 = Z_to_bv 64 buf -> a2 = Z_to_bv 64 count ->
  3 <= fd < 2^32 -> 0 < count <= 0x7ffff000 -> 0 < buf -> buf + count <= 2^47 -> checked_dst RT Σ m sp buf count ->
  (exists v, rw_cells asegs m (errno_cell tp) [C4 v]) -> tp = Z_to_bv 64 TP_A ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo ->
  JMs
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.msys (NRead fd buf count)
       (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Decode.dec_read buf count)) st
    (fun a st' Σ' ms' => Σ' = Σ /\ st' = st /\ exists m' : mem,
       ART RT Σ m' /\ mem_inv asegs m' /\ wmono asegs m m' /\ stk asegs m' lo (bv_unsigned sp) /\
       match a with
       | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Decode.RdErr _ =>
           ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 (-1)) fc m' ms'
           /\ munch [(bv_unsigned sp - 2304, bv_unsigned sp); (errno_cell tp, errno_cell tp + 4)] m m'
       | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Decode.RdData bs =>
           ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 (Z.of_nat (length bs))) fc m' ms'
           /\ Z.of_nat (length bs) <= count
           /\ munch [(bv_unsigned sp - 2304, bv_unsigned sp); (buf, buf + Z.of_nat (length bs))] m m'
           /\ bytes_at asegs m' buf bs
       end)
    Σ (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_read m).

(** the runtime facts (DiagIoJ's AF / AF_ICPT / RIP, I_readH's AF_SHW) *)
Hypothesis AF : art_facts RT.
Hypothesis AF_ICPT : forall Σ m, ART RT Σ m -> icpt_consts m.
Hypothesis AF_SHW : forall Σ m p n, ART RT Σ m -> 0 < n -> rng_class RT Σ p n -> qc_words m p n /\ region_in_mem p n.
Hypothesis RIP : rip_stmt.
(** JLiftIo's instance facts (DiagIoJ's, the ones its read reads) *)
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
Hypothesis H_read : forall fd buf count mo rsp mo' evs,
  step (NRead fd buf count) mo rsp mo' evs <-> nstep_rt (NRead fd buf count) mo rsp mo' evs.

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK, TP_A, ERRNO_A, kLowMemEnd, kHighShadowEnd,
  kHighMemEnd in *; lia.

Theorem read_implJH_ok : read_implJH.
Proof using AF AF_ICPT AF_SHW RIP ARTM_ms ARTM_vm MR_mat H_io_ns MR_fdfs MR_wfds H_noexit H_read.
  unfold read_implJH.
  intros Σ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st fd buf count lo
    Ha0 Ha1 Ha2 Hfd Hcnt Hb0 Hbt CHK (errv & ERR0) HTP ART0 MI0 CALL.
  subst a0 a1 a2 tp. unfold TP_A in *.
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  pose proof (af_sp0_win RT AF Σ m ART0) as SP0W.
  destruct CALL as (ST & LOW & LOR & SPT & SPA).
  set (usp := bv_unsigned sp) in *.
  pose proof (bv_unsigned_in_range 64 sp) as USR. unfold bv_modulus in USR. change (bv_unsigned sp) with usp in USR.
  assert (ESP : sp = Z_to_bv 64 usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  destruct (AF_ICPT Σ m ART0) as (AI & RR & M2S & _).
  destruct CHK as (CHKa & CHKcl & CHKwr). destruct (CHKa ltac:(lia)) as (ACCB & RCB).
  destruct (AF_SHW Σ m buf count ART0 ltac:(lia) RCB) as (_ & RIMc).
  assert (BSH : buf + count + 8 <= 0x7fff7fff \/ 0x10007fff7fff + 16 <= buf)
    by (unfold region_in_mem, kLowMemEnd, kHighShadowEnd in RIMc; lia).
  assert (EE : errno_cell (Z_to_bv 64 0x5fa550) = 0x5fa4ac) by (unfold errno_cell; rewrite unsigned_lit by lia; reflexivity).
  rewrite EE in ERR0 |- *.
  assert (LO0 : 0x7fff7f800000 <= lo) by ul.
  rewrite ESP at 1.
  apply (JM_sys_of_node step nexit silent MR RT ARTM_ms MR_mat);
    [intros ms1 Hat; exact (JM_node_read step nexit silent MR RT ARTM_ms ARTM_vm MR_mat H_io_ns MR_fdfs MR_wfds H_noexit H_read
                              _ _ _ _ _ _ ms1 Hat)|].
  eapply evt_mono; [exact (read_walkA_h usp fd buf count ra gp (Z_to_bv 64 0x5fa550) t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                             s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo ST LO0 ltac:(ul) ltac:(ul) ltac:(lia) ltac:(lia) ltac:(lia)
                             RR AI MI0)|].
  intros ms1 (m1 & junk & junk1 & -> & MU1 & WM1 & MI1 & FRb & FRt & FRr & ST1).
  assert (WR1 : wr_at asegs m1 buf count) by exact (wr_at_transport asegs m m1 _ _ CHKwr WM1).
  (* every byte of the buffer is client memory below the interceptor's frame or above the caller's sp *)
  assert (BCL : forall i, 0 <= i < count -> usp <= buf + i \/ buf + i < rt_sp0 RT Σ - STACK_WIN).
  { intros i Hi. exact (aclient_split_h RT AF Σ m usp (buf + i) ART0 (CHKcl i Hi)). }
  split.
  - cbn [at_node]. split; [reflexivity|]. split; [lia|]. split; [reflexivity|]. split; [reflexivity|].
    split; [reflexivity|]. split; [lia|]. split; [lia| exact WR1].
  - intros rsp r Hdec0. assert (C0 : 0 <= count) by lia.
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Decode.dec_read_Some buf count
      rsp r C0 Hdec0) as Hdec. clear Hdec0.
    destruct r as [e|bs].
    + (* an error: errno is written, the buffer is not *)
      destruct Hdec as [-> He].
      change (nret ?x ?y) with (nretA x y).
      unfold efferr, eff0, errno_ret. rewrite nretA_MSsvc, mkR_set_a0, pc_93368.
      assert (ERR1 : rw_cells asegs m1 0x5fa4ac [C4 errv]).
      { apply (rw_cells_agree asegs m m1 _ _ ERR0); [| exact WM1].
        apply (agree_of_munch _ _ _ _ MU1). intros x Hx. cbn in Hx |- *. split; [ul| exact I]. }
      eapply evt_mono; [exact (read_walkB_err_h usp fd buf count e ra gp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                                 F fc m1 lo junk junk1 errv ST1 LO0 ltac:(ul) ltac:(ul) ltac:(lia) ltac:(lia) ltac:(lia) He ERR1
                                 FRr FRb FRt MI1)|].
      intros ms3 (m3 & RS & MU3 & WM3 & MI3 & ERR3 & ST3).
      assert (MUT : munch [(usp - 2304, usp); (0x5fa4ac, 0x5fa4ac + 4)] m m3).
      { apply (munch_merge [(usp - 2144, usp)] [(usp + -2144, usp); (0x5fa4ac, (symaddr (Symbols.Asan.s_builtin_tls + 0x28)%Z))] _ m m1 m3 MU1 MU3).
        intros x Hx. cbn in Hx |- *. intuition lia. }
      assert (WMT : wmono asegs m m3) by exact (wmono_trans asegs m m1 m3 WM1 WM3).
      split; [reflexivity|]. exists m3.
      split.
      { apply (af_frame RT AF Σ m m3 (usp - 2304) ART0); [ul| | exact WMT].
        intros a Ha. apply MUT. cbn. split; [intros Hin; apply Ha; left; ul|]. split; [| exact I].
        intros Hin. apply Ha. right; left. apply client_static_intro. lia. }
      split; [exact MI3|]. split; [exact WMT|]. split; [exact ST3|].
      split; [| exact MUT].
      rewrite ESP. destruct RS as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & ->).
      do 15 eexists. reflexivity.
    + (* r bytes read into the buffer *)
      destruct Hdec as [-> Hlen].
      set (r := Z.of_nat (length bs)) in *.
      assert (Hr : 0 <= r <= count) by lia.
      set (m2 := write_to_mem m1 (wa buf) bs).
      change (nret ?x ?y) with (nretA x y).
      assert (EQ : nretA (MSsvc (mkR (Z_to_bv 64 (symaddr (Symbols.Asan.s_read + 0x28)%Z)) (Z_to_bv 64 (usp + -2144)) gp (Z_to_bv 64 0x5fa550) t0 t1 t2 (Z_to_bv 64 usp)
                       (Z_to_bv 64 buf) (Z_to_bv 64 fd) (Z_to_bv 64 buf) (Z_to_bv 64 count) (Z_to_bv 64 0)
                       (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 63) (Z_to_bv 64 count) (Z_to_bv 64 fd) (Z_to_bv 64 1)
                       s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (symaddr (Symbols.Asan.s___syscall_cp_c + 0x1c)%Z)) (Z_to_bv 64 63) fc None m1 (seg_rom asegs))
                    (mkEffect (Z_to_bv 64 r) (delivered_writes (Z_to_bv 64 buf) bs) [])
                 = MS (mkR (Z_to_bv 64 (symaddr (Symbols.Asan.s_read + 0x28)%Z)) (Z_to_bv 64 (usp + -2144)) gp (Z_to_bv 64 0x5fa550) t0 t1 t2 (Z_to_bv 64 usp)
                        (Z_to_bv 64 buf) (Z_to_bv 64 r) (Z_to_bv 64 buf) (Z_to_bv 64 count) (Z_to_bv 64 0)
                        (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 63) (Z_to_bv 64 count) (Z_to_bv 64 fd) (Z_to_bv 64 1)
                        s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                   F (Z_to_bv 64 (symaddr (Symbols.Asan.s___syscall_cp_c + 0x20)%Z)) fc None m2 (seg_rom asegs)).
      { rewrite nretA_MSsvc_wh, mkR_set_a0, pc_bdd94, apply_mem_delivered. reflexivity. }
      rewrite EQ. clear EQ.
      assert (BS2 : bytes_at asegs m2 buf bs) by (apply bytes_at_write_same; ul).
      assert (MU2 : munch [(buf, buf + r)] m1 m2).
      { apply munch_write; [apply munch_refl| ul| ul|]. unfold inside. cbn. lia. }
      assert (WM2 : wmono asegs m1 m2) by (apply wmono_write, wmono_refl).
      assert (MI2 : mem_inv asegs m2).
      { apply mem_inv_store; [exact MI1|]. rewrite <- (Z.add_0_r buf). apply (wr_at_store_ok asegs m1 _ count 0 _ WR1); lia. }
      assert (MU12 : munch [(usp - 2144, usp); (buf, buf + r)] m m2).
      { apply (munch_merge_h [(usp - 2144, usp)] [(buf, buf + r)] _ m m1 m2 MU1 MU2).
        intros x Hx. cbn in Hx |- *. intuition lia. }
      assert (WM12 : wmono asegs m m2) by exact (wmono_trans asegs m m1 m2 WM1 WM2).
      (* a byte of [buf, buf + r) that is not client memory with the frame's lower sp is not in the buffer *)
      assert (BUFC : forall a : word, ~ aclient (rt_live RT Σ) (rt_frames RT Σ) (usp - 2304) (bv_unsigned a) ->
                ~ (buf <= bv_unsigned a < buf + r)).
      { intros a Ha Hin. apply Ha.
        pose proof (CHKcl (bv_unsigned a - buf) ltac:(lia)) as AC1.
        replace (buf + (bv_unsigned a - buf)) with (bv_unsigned a) in AC1 by lia.
        destruct AC1 as [A1|A1]; [left; ul| right; exact A1]. }
      assert (FIN : forall m3 (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
        munch [(usp + -2208, usp)] m2 m3 -> wmono asegs m2 m3 -> mem_inv asegs m3 -> stk asegs m3 lo usp ->
        st = st /\ exists m' : mem,
          ART RT Σ m' /\ mem_inv asegs m' /\ wmono asegs m m' /\ stk asegs m' lo usp
          /\ ret_st ra sp gp (Z_to_bv 64 0x5fa550) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 r) fc m'
               (MS (mkR ra (Z_to_bv 64 usp) gp (Z_to_bv 64 0x5fa550) t0' t1' t2' s0 s1 (Z_to_bv 64 r) a1' a2' a3' a4' a5' a6' a7'
                        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F (ret_pc ra) fc None m3 (seg_rom asegs))
          /\ r <= count
          /\ munch [(usp - 2304, usp); (buf, buf + r)] m m'
          /\ bytes_at asegs m' buf bs).
      { intros m3 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' MU3 WM3 MI3 ST3.
        assert (MUT : munch [(usp - 2304, usp); (buf, buf + r)] m m3).
        { apply (munch_merge_h _ [(usp + -2208, usp)] _ m m2 m3 MU12 MU3). intros x Hx. cbn in Hx |- *. intuition lia. }
        split; [reflexivity|]. exists m3.
        split.
        { apply (af_frame RT AF Σ m m3 (usp - 2304) ART0); [ul| | exact (wmono_trans asegs m m2 m3 WM12 WM3)].
          intros a Ha. apply MUT. cbn. split; [intros Hin; apply Ha; left; ul|]. split; [| exact I].
          exact (BUFC a Ha). }
        split; [exact MI3|]. split; [exact (wmono_trans asegs m m2 m3 WM12 WM3)|]. split; [exact ST3|].
        split; [rewrite ESP; do 15 eexists; reflexivity|].
        split; [lia|]. split; [exact MUT|].
        apply (bytes_at_agree asegs m2 m3 _ _ BS2). apply (agree_of_munch _ _ _ _ MU3). intros x Hx. cbn [length] in Hx.
        cbn. split; [| exact I]. intros Hin. destruct (BCL (x - buf) ltac:(lia)); ul. }
      assert (AG2 : agree_on (fun x => usp - 2144 <= x < usp) m1 m2).
      { apply (agree_of_munch _ _ _ _ MU2). intros x Hx. cbn. split; [| exact I]. intros Hin.
        destruct (BCL (x - buf) ltac:(lia)); ul. }
      pose proof (rw_cells_agree asegs m1 m2 _ _ FRr ltac:(apply (agree_sub _ _ _ _ AG2); intros x Hx; cbn in Hx; lia) WM2) as FRr2.
      pose proof (rw_cells_agree asegs m1 m2 _ _ FRb ltac:(apply (agree_sub _ _ _ _ AG2); intros x Hx; cbn in Hx; lia) WM2) as FRb2.
      pose proof (rw_cells_agree asegs m1 m2 _ _ FRt ltac:(apply (agree_sub _ _ _ _ AG2); intros x Hx; cbn in Hx; lia) WM2) as FRt2.
      assert (ST2 : stk asegs m2 lo (usp + -2144)) by (apply stk_write; [exact ST1| ul| ul]).
      destruct (Z.eq_dec r 0) as [R0|R0].
      * (* end of file *)
        rewrite R0.
        eapply evt_mono; [exact (read_walkB_eof_h usp fd buf count ra gp (Z_to_bv 64 0x5fa550) t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
                                   s10 s11 t3 t4 t5 t6 F fc m2 lo junk junk1 ST2 LO0 ltac:(ul) ltac:(ul) ltac:(lia) ltac:(lia)
                                   ltac:(lia) FRr2 FRb2 FRt2 MI2)|].
        intros ms3 ((t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & ->) & ST3).
        rewrite <- R0.
        exact (FIN m2 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' (munch_refl _ _) (wmono_refl asegs _) MI2 ST3).
      * (* r >= 1: the WRITE_RANGE check over the bytes read, at m2 *)
        assert (ART2 : ART RT Σ m2).
        { apply (af_frame RT AF Σ m m2 (usp - 2304) ART0); [ul| | exact WM12].
          intros a Ha. apply MU12. cbn. split; [intros Hin; apply Ha; left; ul|]. split; [| exact I].
          exact (BUFC a Ha). }
        destruct (AF_ICPT Σ m2 ART2) as (_ & _ & M2S2 & _).
        destruct (AF_SHW Σ m2 buf r ART2 ltac:(lia) (rng_class_sub RT Σ buf count r RCB ltac:(lia))) as (QW2 & RIM2).
        assert (ACC2 : acc asegs m2 buf r).
        { intros i Hi. destruct (ACCB i ltac:(lia)) as (b & Hb & Hok). exists b. split; [| exact Hok].
          apply (bytes_at_agree asegs m m2 _ _ Hb). apply (agree_of_munch _ _ _ _ MU12). intros x Hx. cbn [length] in Hx.
          cbn. unfold shad, SHB in Hx. split; [| split; [| exact I]]; intros Hin; Z.div_mod_to_equations; ul. }
        assert (CHK2 : chk_ok m2 buf r) by (split; [exact ACC2| split; [exact QW2| intros _; split; [exact RIM2| lia]]]).
        eapply evt_mono; [exact (read_walkB_pos_h RIP usp fd buf count r ra gp (Z_to_bv 64 0x5fa550) t0 t1 t2 s0 s1 s2 s3 s4 s5 s6
                                   s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m2 lo junk junk1 ST2 LO0 ltac:(ul) ltac:(ul) ltac:(lia)
                                   ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) CHK2 M2S2 FRr2 FRb2 FRt2 MI2)|].
        intros ms3 (m3 & (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & ->)
                       & MU3 & WM3 & MI3 & ST3).
        exact (FIN m3 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' MU3 WM3 MI3 ST3).
Qed.

End DiagIoJH.
