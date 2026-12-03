(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the stack floor lo is rt_sp0 - STACK_WOK, the part of the stack mapping the launch writes, instead of rt_sp0 - STACK_WIN; the fuzz and vprintf contracts' premise rt_sp0 - STACK_WIN <= lo is proved by win_le_wok). *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/punycode/proofs/lib/A/D_tr2.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 189 of its 225 lines of code are new or changed and 246 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzADrv/D_tr2G.v of this fuzz target, with its module paths changed. *)
(** * GzADrv.D_tr2G — one turn of target_run's loop over gzio's harness

    A/D_tr2's [tr_iter] with gzio's harness: the call ([fuzz_one_g]) returns [rc_of pl fs] and leaves the file
    system [fs_of fs], the driver prints [dec_line] of that result ([vprintf_line_icontract]), and the loop goes on
    at the new file system ([TLOOPg] / [TFREEg]). [so_room] keeps room in stdout's buffer for the calls still to
    come (at most 3 bytes a line). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA Nodes RzCPS NodesA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Canon Stdio Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_iface D_defs D_kit D_libiface D_clx D_rlkit
  D_trpro D_trwalk D_trdefs X_atexit X_atx D_tr2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import SoLines.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAH Require Import HarnessA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzH Require Import GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzADrv Require Import DrvDefs D_trwalkG.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Open Scope Z_scope.

(** The driver's lines: "0\n" and "-1\n". *)
Lemma line_ok_dec : forall v, v = 0 \/ v = -1 -> line_ok v (dec_line v).
Proof. intros v [-> | ->]; [left| right]; split; reflexivity. Qed.

Lemma dec_line_len : forall v, v = 0 \/ v = -1 -> zlength (dec_line v) <= 3.
Proof. intros v [-> | ->]; vm_compute; discriminate. Qed.

(** Room in stdout's buffer for [k] more lines. *)
Definition so_room (k : Z) (so : stdout_st) : Prop :=
  so = stdout_init \/ exists L, zlength L + 3 * k <= 1000 /\ so = so_lines_l L.

Lemma so_room_shape : forall k so, 1 <= k -> so_room k so -> so_shape_l so.
Proof. intros k so Hk [->|(L & HL & ->)]; [left; reflexivity| right; exists L; split; [lia| reflexivity]]. Qed.


Section Tr2G.
Variable RT : rt_sig.
Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.
Variable IO_FP : list (Z * Z).
Variable XENV : mem -> Prop.
Variable XENV_FP : list (Z * Z).
Variable LIB : mem -> Prop.
Variable rc_of : list Z -> Fs -> Z.
Variable fs_of : Fs -> Fs.
Variable FSOK : Fs -> Prop.
Hypothesis AF : art_facts RT.
Hypothesis AF_DRV : forall Σ m, ART RT Σ m -> drv_consts m.
Hypothesis FUZZ : fuzz_one_g RT OUT_rep ERR_rep IO_FP LIB rc_of fs_of FSOK.
Hypothesis VPRL : vprintf_line_icontract RT OUT_rep ERR_rep IO_FP.
Hypothesis RC01 : forall d FS, rc_of d FS = 0 \/ rc_of d FS = -1.
Hypothesis OUT_loc : forall so, fp_local IO_FP (OUT_rep so).
Hypothesis ERR_loc : fp_local IO_FP ERR_rep.
Hypothesis XENV_loc : fp_local XENV_FP XENV.
Hypothesis LIB_loc : fp_local LIB_FP LIB.
Hypothesis IO_img : forall x, in_ranges IO_FP x -> client_static x /\ ~ drv_cell x /\ outside LIB_FP x.
Hypothesis XENV_img : forall x, in_ranges XENV_FP x -> client_static x /\ ~ drv_cell x /\ outside IO_FP x /\ outside LIB_FP x.
Hypothesis XTR : tr_xenv XENV XENV_FP.

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, ASTK, USTACK_TOP, RT_STACK, FUZZ_STACK, g_read_stage in *; lia.

Theorem tr_iter_g : forall fs pl k so usp buf cap x0 x1 x2 x3 x4 x5 x6 x7, FSOK fs -> so_room k so ->
  cpsE asegs (TLOOPg RT OUT_rep ERR_rep XENV XENV_FP LIB fs pl k so usp buf cap x0 x1 x2 x3 x4 x5 x6 x7)
    (evw 1 (emit_out so (dec_line (rc_of pl fs))))
    (fun c => (1 < k /\ TLOOPg RT OUT_rep ERR_rep XENV XENV_FP LIB (fs_of fs) pl (k - 1) (emit_next so (dec_line (rc_of pl fs)))
                          usp buf cap x0 x1 x2 x3 x4 x5 x6 x7 c)
              \/ (k = 1 /\ TFREEg RT OUT_rep ERR_rep XENV LIB (fs_of fs) (emit_next so (dec_line (rc_of pl fs))) usp buf cap
                             x0 x1 x2 x3 x4 x5 x6 x7 c)).
Proof using AF AF_DRV FUZZ VPRL RC01 OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img XTR.
  intros fs pl k so usp buf cap x0 x1 x2 x3 x4 x5 x6 x7 HFS Hso T c HL Hk.
  destruct HL as (Σ & plen & d & owned & payload & gp & t0 & t1 & t2 & a2 & a3 & a4 & a5 & a6 & a7 & s3
                  & s8 & s9 & s10 & s11 & t3 & t4 & t5 & t6 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7
                  & F & fc & m & HA & HT & Hk14 & HCR & HLEN & HM & ICB & AT0).
  subst pl.
  set (v := rc_of (map bv_unsigned payload) fs) in *.
  pose proof (RC01 (map bv_unsigned payload) fs) as HV. fold v in HV.
  pose proof HT as (ART0 & MI0 & CLX0 & FR0 & TF0 & ST0 & B16 & ULO & USP0 & SPW & LVI & LVP & DISJ & FRS & PL & PB & BD & P0 & P1
                    & CAP0 & UT0 & VS0).
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  pose proof XTR as (_ & XINCB & _ & INFP).
  pose proof (proj1 (XENV_img IN_CB INFP)) as CSI. pose proof (client_static_range _ CSI) as RGI.
  set (lo := rt_sp0 RT Σ - ASTK) in *.
  assert (EU : bv_unsigned (Z_to_bv 64 (usp - 160)) = usp - 160) by (apply unsigned_lit; ul).
  assert (DPOS : 0 < d /\ ((exists p n, In (p, n) (rt_live RT Σ) /\ p <= d /\ d + Z.of_nat (length payload) <= p + n)
                           \/ (payload = [] /\ d = TR_EMPTY))).
  { destruct (Z.eq_dec plen 0) as [Z0|NZ].
    - destruct (P0 Z0) as [-> _]. split; [unfold TR_EMPTY; lia|]. right.
      split; [destruct payload; [reflexivity| cbn in PL; lia]| reflexivity].
    - rewrite (P1 ltac:(lia)).
      assert (IN : In (owned, plen) (rt_live RT Σ)) by (eapply TCTXg_in_owned; [exact HT| exact NZ]).
      pose proof (af_live_range RT AF Σ m owned plen ART0 IN) as (R1 & _).
      split; [lia|]. left. exists owned, plen. split; [exact IN| lia]. }
  change (evw 1 (emit_out so (dec_line v))) with ([] ++ evw 1 (emit_out so (dec_line v))).
  eapply rz_conseq'; [| apply t_eq_sym, t_emit_app].
  apply (FUZZ Σ fs (Z_to_bv 64 RET_FUZZ) (Z_to_bv 64 (usp - 160)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 plen)
           (Z_to_bv 64 d) (Z_to_bv 64 d) (Z_to_bv 64 plen) a2 a3 a4 a5 a6 a7 (Z_to_bv 64 owned) s3 (Z_to_bv 64 TR_LATCH) (Z_to_bv 64 k)
           (Z_to_bv 64 0) (Z_to_bv 64 W_M2) s8 s9 s10 s11 t3 t4 t5 t6 F fc m d payload lo HFS).
  all: try reflexivity; try assumption.
  all: try solve [ rewrite <- PL; reflexivity | exact (proj1 DPOS) | exact (proj2 DPOS) | lia
                 | unfold FUZZ_COST in *; nia | left; rewrite EU, unsigned_lit by lia; ul
                 | exact (proj1 (proj2 (proj2 (proj2 CLX0)))) | exact (proj1 (proj2 CLX0)) | io_ssp_tac AF_DRV
                 | exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 CLX0))))))
                 | exact (proj1 (proj2 (proj2 (proj2 (proj2 CLX0)))))
                 | rewrite EU; exact ST0 | rewrite EU; ul
                 | rewrite EU; apply Z.mod_divide; [lia|]; apply Z.mod_divide in B16; [| lia]; destruct B16 as (q & ->);
                   exists (q - 10); lia
                 | rewrite EU; lia | unfold lo; ul ].
  intros cf1 (Σ1 & Hc1 & KEEP1 & LEN1 & LVP1 & FRS1 & SP1 & VS1 & CR1).
  destruct (ASTA_unpack RT Σ1 _ _ cf1 Hc1) as (ms1 & (m1 & RS1 & (ART1 & MI1 & ST1) & PRES1 & LIB1 & ERR1 & OUTP1 & ER1) & Hc1').
  destruct RS1 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & ->).
  rewrite EU in ST1, PRES1.
  rewrite (ret_pc_even RET_FUZZ) in Hc1' by lia.

  assert (CLX1 : CLX OUT_rep ERR_rep (XSUSP XENV XENV_FP) LIB so m1)
    by exact (CLX_libio_e OUT_rep ERR_rep IO_FP (XSUSP XENV XENV_FP) XENV_FP LIB OUT_loc ERR_loc (XSUSP_loc' XENV XENV_FP XTR) LIB_loc
                IO_img XENV_img _ m m1 _ _ _ CLX0 PRES1 ER1 LIB1 (OUTP1 so (proj1 CLX0)) ERR1).
  pose proof (agree_stack_pres_fp _ _ _ _ _ _ PRES1 ltac:(intros x Hx; apply outside_app_alib;
                [apply LIB_outside_hi| apply outside_app_alib; [apply (IO_outside_hi IO_FP IO_img)| apply errno_out_hi]];
                ul)) as AG1.
  pose proof XTR as ((_ & XATX) & _ & _ & _).
  assert (AT1 : atx2 m1).
  { apply (atx2_agree m m1 AT0). apply (agree_of_pres_fp _ _ _ _ _ _ _ PRES1). intros x Hx.
    destruct (XENV_img _ (XATX _ Hx)) as (X1 & X2 & X3 & X4).
    split; [right; left; exact X1| apply outside_app_alib; [exact X4| apply outside_app_alib; [exact X3| exact (errno_out_nd x X2)]]]. }
  assert (AGD1 : agree_on (fun x => d <= x < d + plen) m m1).
  { destruct (Z.eq_dec plen 0) as [Z0|NZ]; [intros a Ha; lia|].
    rewrite (P1 ltac:(lia)) in *. apply (agree_of_pres_fp _ _ _ _ _ _ _ PRES1). intros x Hx.
    assert (IN : In (owned, plen) (rt_live RT Σ)) by (eapply TCTXg_in_owned; [exact HT| exact NZ]).
    pose proof (af_live_range RT AF Σ m owned plen ART0 IN) as (R1 & R2 & R3).
    split; [right; right; left; exists owned, plen; split; [exact IN| lia]|].
    apply outside_app_alib; [apply LIB_outside_static| apply outside_app_alib;
      [apply (IO_outside_static IO_FP IO_img)| apply errno_out_ns]]; lia. }
  assert (HT1 : TCTXg RT OUT_rep ERR_rep LIB (XSUSP XENV XENV_FP) Σ1 so usp buf cap plen d owned payload c0 c1 c2 c3 c4 c5 c6 c7
                  x0 x1 x2 x3 x4 x5 x6 x7 m1)
    by exact (TCTXg_call RT OUT_rep ERR_rep LIB AF (XSUSP XENV XENV_FP) (XSUSP XENV XENV_FP) Σ Σ1 so so usp buf cap plen d owned payload
                c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m m1 HT ART1 MI1 ST1 SP1 VS1 KEEP1 LVP1 FRS1 CLX1 AG1 AGD1).

  destruct (XSUSP_incb XENV XENV_FP m1 (proj1 (proj2 (proj2 CLX1)))) as [vi IC1].
  pose proof (tr_fuzz_ret_walk_w (usp - 160) gp (Z_to_bv 64 TP_A) t0' t1' t2' (Z_to_bv 64 plen) (Z_to_bv 64 d) a1' a2' a3' a4' a5' a6' a7'
                (Z_to_bv 64 owned) s3 (Z_to_bv 64 k) s8 s9 s10 s11 t3' t4' t5' t6' vi (Z_to_bv 64 v) F' fc' m1 lo ST1
                ltac:(ul) ltac:(ul)
                ltac:(apply Z.mod_divide; [lia|]; apply Z.mod_divide in B16; [| lia]; destruct B16 as (q & ->); exists (q - 10); lia)
                ltac:(ul) IC1 MI1) as W1.
  lazymatch type of W1 with evt asegs _ ?X =>
    assert (W1' : forall ms, eq X ms -> evt asegs _ ms) by (intros ms <-; exact W1) end.
  clear W1.
  apply (cps_realizes asegs _ _ _ _ (asta_evt RT AF Σ1 _ (fs_of fs) _ _ W1') Hc1').
  intros cf2 Hc2.
  destruct (ASTA_unpack RT Σ1 _ _ cf2 Hc2) as (ms2 & (m2 & junk & -> & MU2 & WM2 & MI2 & EF1 & EF2 & EF3 & ST2 & IC2) & Hc2').
  assert (AGX2 : agree_ximg m1 m2).
  { apply (agree_ximg_of_munch _ _ _ MU2). intros x Hx Hn. cbn [outside]. split; [ul|]. split; [lia| exact I]. }
  assert (AT2 : atx2 m2).
  { apply (atx2_agree m1 m2 AT1). apply (agree_of_munch _ _ _ _ MU2). intros x Hx.
    pose proof (client_static_range _ (proj1 (XENV_img _ (XATX _ Hx)))) as R.
    destruct Hx as (lo' & hi' & Hin & Hx). unfold ATX_FP in Hin. cbn in Hin. cbn [outside]. unfold IN_CB. split; [ul|].
    split; [| exact I].
    destruct Hin as [E|[E|[E|[E|[]]]]]; injection E as <- <-; lia. }
  assert (CLX2 : CLX OUT_rep ERR_rep XENV LIB so m2)
    by exact (CLX_resume OUT_rep ERR_rep IO_FP XENV XENV_FP LIB OUT_loc ERR_loc LIB_loc IO_img XENV_img XTR so m1 m2 CLX1 AGX2 WM2 IC2).
  pose proof CLX2 as (OUT2 & ERR2 & _).
  assert (ART2 : ART RT Σ1 m2).
  { apply (af_frame RT AF Σ1 m1 m2 (usp - 160 - 80) ART1); [rewrite SP1; ul| |exact WM2].
    intros a Ha. apply MU2. cbn [outside]. split; [intros Hin; apply Ha; left; ul|]. split; [| exact I].
    intros Hin. apply Ha. right; left. replace (bv_unsigned a) with IN_CB by lia. exact CSI. }
  assert (EU2 : bv_unsigned (Z_to_bv 64 (usp - 160 - 80)) = usp - 160 - 80) by (apply unsigned_lit; ul).
  apply (VPRL Σ1 fds0 (fs_of fs) (Z_to_bv 64 RET_VPRINTF) (Z_to_bv 64 (usp - 160 - 80)) gp (Z_to_bv 64 TP_A) t0' t1' t2' (Z_to_bv 64 plen)
           (Z_to_bv 64 d) (Z_to_bv 64 FMT_emit) (Z_to_bv 64 (usp - 160 - 80 + 24)) a2' a3' a4' a5' a6' a7' (Z_to_bv 64 owned)
           (Z_to_bv 64 v) (Z_to_bv 64 TR_LATCH) (Z_to_bv 64 k) (Z_to_bv 64 0) (Z_to_bv 64 W_M2) s8 s9 s10 s11 t3' t4' t5' t6' F' fc' m2 so
           (usp - 160 - 80 + 24) lo v (dec_line v) (line_ok_dec v HV)); try reflexivity; try assumption.
  + rewrite EU2. reflexivity.
  + exact (so_room_shape k so ltac:(lia) Hso).
  + io_ssp_tac AF_DRV.
  + rewrite EU2, (rt_ceil_nil RT Σ1 (eq_trans VS1 VS0)). ul.
  + unfold call_ok. rewrite EU2, SP1. split; [exact ST2|]. ul.
  + intros cf3 Hc3.
    destruct (ASTA_unpack RT Σ1 _ _ cf3 Hc3) as (ms3 & (v' & m3 & RS3 & (ART3 & MI3 & WM3 & ST3) & PRES3 & OUT3 & ERRP3) & Hc3').
    destruct RS3 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F3 & fc3 & ->).
    rewrite EU2 in ST3, PRES3.
    rewrite (ret_pc_even RET_VPRINTF) in Hc3' by lia.
    assert (CLX3 : CLX OUT_rep ERR_rep XENV LIB (emit_next so (dec_line v)) m3)
      by exact (CLX_io OUT_rep ERR_rep IO_FP XENV XENV_FP LIB OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img
                  _ _ m2 m3 _ _ _ CLX2 PRES3 WM3 OUT3 (ERRP3 ERR2)).
    pose proof (agree_stack_pres_fp _ _ _ _ _ _ PRES3 ltac:(intros x Hx; apply (IO_outside_hi IO_FP IO_img); ul)) as AG3.
    assert (AT3 : atx2 m3).
    { apply (atx2_agree m2 m3 AT2). apply (agree_of_pres_fp _ _ _ _ _ _ _ PRES3). intros x Hx.
      destruct (XENV_img _ (XATX _ Hx)) as (X1 & _ & X3 & _).
      split; [right; left; exact X1| exact X3]. }
    assert (EF1' : rw_cells asegs m3 (usp - 160 - 80) [C8 (Z_to_bv 64 (usp - 160 - 80 + 24)); C8 (Z_to_bv 64 RET_EMIT); CB 8 junk]).
    { apply (rw_cells_agree asegs m2 m3 _ _ EF1); [| exact WM3]. eapply agree_sub; [exact AG3|]. intros x Hx.
      cbn [cells_size csize Nat.add] in Hx. cbv beta. ul. }
    assert (EF2' : rw_cells asegs m3 (usp - 160 - 80 + 24) [C8 (Z_to_bv 64 v)]).
    { apply (rw_cells_agree asegs m2 m3 _ _ EF2); [| exact WM3]. eapply agree_sub; [exact AG3|]. intros x Hx.
      cbn [cells_size csize Nat.add] in Hx. cbv beta. ul. }
    assert (EF3' : rw_cells asegs m3 (usp - 160 - 80 + 32) [C8 a2'; C8 a3'; C8 a4'; C8 a5'; C8 a6'; C8 a7']).
    { apply (rw_cells_agree asegs m2 m3 _ _ EF3); [| exact WM3]. eapply agree_sub; [exact AG3|]. intros x Hx.
      cbn [cells_size csize Nat.add] in Hx. cbv beta. ul. }

    pose proof (tr_emit_ret_walk_w (usp - 160) k gp (Z_to_bv 64 TP_A) u0 u1 u2 (Z_to_bv 64 plen) (Z_to_bv 64 d) v' b1 b2 b3 b4 b5 b6 b7
                  (Z_to_bv 64 owned) s8 s9 s10 s11 u3 u4 u5 u6 a2' a3' a4' a5' a6' a7' v
                  F3 fc3 m3 lo junk ST3 ltac:(ul) ltac:(ul)
                  ltac:(apply Z.mod_divide; [lia|]; apply Z.mod_divide in B16; [| lia]; destruct B16 as (q & ->); exists (q - 10); lia)
                  ltac:(ul) ltac:(lia) HV EF1' EF2' EF3' MI3) as W3.
    lazymatch type of W3 with evt asegs _ ?X =>
      assert (W3' : forall ms, eq X ms -> evt asegs _ ms) by (intros ms <-; exact W3) end.
    clear W3.
    apply (cps_realizes asegs _ _ _ _ (asta_evt RT AF Σ1 _ (fs_of fs) _ _ W3') Hc3').
    intros cf4 Hc4.
    destruct (ASTA_unpack RT Σ1 _ _ cf4 Hc4) as (ms4 & ((s3x & Hcase) & ST4) & Hc4').
    assert (WM13 : wmono asegs m1 m3) by exact (wmono_trans asegs m1 m2 m3 WM2 WM3).
    assert (AG13 : agree_on (fun x => usp - 160 <= x < USTACK_TOP) m1 m3).
    { apply (agree_trans _ m1 m2 m3).
      - apply (agree_of_munch _ _ _ _ MU2). intros x Hx. cbn. split; [lia|]. split; [ul| exact I].
      - eapply agree_sub; [exact AG3|]. intros x Hx. cbv beta in *. lia. }
    assert (AGD13 : agree_on (fun x => d <= x < d + plen) m1 m3).
    { destruct (Z.eq_dec plen 0) as [Z0|NZ]; [intros a Ha; lia|].
      assert (IN : In (owned, plen) (rt_live RT Σ1)) by (eapply TCTXg_in_owned; [exact HT1| exact NZ]).
      pose proof (af_live_range RT AF Σ1 m1 owned plen ART1 IN) as (R1 & R2 & R3).
      rewrite (P1 ltac:(lia)) in *. apply (agree_trans _ m1 m2 m3).
      - apply (agree_of_munch _ _ _ _ MU2). intros x Hx. cbn. split; [ul|]. split; [ul| exact I].
      - apply (agree_of_pres_fp _ _ _ _ _ _ _ PRES3). intros x Hx.
        split; [right; right; left; exists owned, plen; split; [exact IN| lia]|].
        apply (IO_outside_static IO_FP IO_img). lia. }
    assert (HT3 : TCTXg RT OUT_rep ERR_rep LIB XENV Σ1 (emit_next so (dec_line v)) usp buf cap plen d owned payload
                    c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m3).
    { apply (TCTXg_agree RT OUT_rep ERR_rep LIB AF (XSUSP XENV XENV_FP) XENV Σ1 Σ1 so (emit_next so (dec_line v)) usp buf cap plen d
               owned payload c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m1 m3 HT1 ART3 MI3 WM13); try reflexivity; try assumption.
      rewrite SP1. exact ST4. }
    destruct Hcase as [(K1 & ->)|(K1 & ->)].
    *
      eapply (tr_enter_loop_g RT OUT_rep ERR_rep IO_FP XENV XENV_FP LIB AF OUT_loc ERR_loc LIB_loc IO_img XENV_img XTR
                (fs_of fs) _ (k - 1) (emit_next so (dec_line v)) Σ1 usp buf cap plen d owned payload);
        [exact HT3| lia| unfold FUZZ_COST in *; nia| unfold FUZZ_LIVE_GZ, LIVE_MAX in *; lia| reflexivity| exact AT3| exact Hc4'|].
      intros c' HL'. apply Hk. left. split; [exact K1| exact HL'].
    * apply Hk. right. split; [exact K1|].
      exists Σ1, plen, d, owned, payload, gp, u0, u1, u2, b1, b2, b3, b4, b5, b6, b7, s3x, s8, s9, s10, s11.
      exists u3, u4, u5, u6, c0, c1, c2, c3, c4, c5, c6, c7, F3, fc3, m3.
      split; [exact Hc4'| exact HT3].
Qed.

End Tr2G.
