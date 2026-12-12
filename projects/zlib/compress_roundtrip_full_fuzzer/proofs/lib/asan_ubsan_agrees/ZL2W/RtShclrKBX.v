(*           (          ): v6 frame of        's RtM2FsB          /          's RtM2FsEJKB           the clear is
   196 zero bytes of the 1568-byte frame (were 176 / 1408). *)
(* B twin (      ,           ;           s2 /        s2c):        's                  with       's                     over                  , md5                                  *)
(** * ZL2W.RtShclrKBX — FUZZJ (A1): the real arm's shadow clear (B:        , RtM2FsB.rta_shclr_pc; A:        )'s K spec at AX, EVT form, at RTBA
      (            ,           ;           s3).  NEW.
    [rta_shclr_AXJKe]: RtM2FsEJKB.rta_shclr_specJKe at the AX instance over RT := RtbArA's RTBA (env := envAX with
    rt_slot5 := slot5_B, rt_flag5 := flag5_B, rt_allowB := allowBA, the instance's rt_cstatic; frame := frameAX;
    client := clientAX; the link RtEnvBXLawsJK2.glk2).
    The source is W5A/A/R_setshadow.set_shadow_00_spec (196 zero bytes at A = shad sp through musl's memset; an evt):
    its post changes only [A, A + 196).  At RTBA those bytes are ALREADY zero: the layout pins l_vsh = [] (lay_link),
    so the ceiling is 2^47 and RT_rep's shadow_rep makes the whole stack window's shadow a zero run
    ([rtba_stack_shadow0]); the client conjunct puts the frame [sp, sp + 1568) in that window.  So the memory after
    the clear IS the memory before (functional extensionality over the bytes), and env, frame, the link and the
    ghost all stay as they were; the result is the post's own 196 zero bytes.
    setshadow_cells (the memset GOT word and target) come from ART_A (RT_setshadow.rta_setshadow_cells).
    Named hypotheses: a nonnegative cost (the stack budget is not read: the clear is a tail call into a leaf). *)

From Stdlib Require Import ZArith List Lia Bool FunctionalExtensionality.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Gz.GzDefs asan_ubsan_agrees.Gz.GzRel asan_ubsan_agrees.Gz.GzContracts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A Require Import Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtImageB RtKitB RtM2ShB RtM2FsB RtEnvB0 RtEnvB5 RtEnvBX.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_state OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_rep.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_facts0 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_glue_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_setshadow OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_setshadow.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RT_B OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RTB_flag.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RTB_frame.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbArA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaSlotsA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcGlueA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtM2FsEJKB GzCallJB RtEnvBXLawsJK2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.SysStep.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Prog.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Module RI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Module RST := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_state.
Module RRP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_rep.
Module RF0 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_facts0.
Module RGD := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_glue_defs.
Module RSH := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_setshadow.
Module RSS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_setshadow.
Module RB := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RT_B.
Module RBF := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RTB_flag.
Module RBFr := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RTB_frame.
Module RBA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbArA.
Module RBS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaSlotsA.
Module RCG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcGlueA.
Module SYS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.SysStep.
Module RMSp := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.
Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Module PRG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Prog.
Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageB.rtb_psegs.

(** a byte inside a zero run reads zero *)
Lemma zero_run_byte : forall (m : mem) base k z, bytes_at psegs m base (repeat z8 k) ->
  base <= z < base + Z.of_nat k -> mrd psegs m (wa z) = Some z8.
Proof.
  intros m base k z (_ & _ & H) Hz.
  assert (Hi : (Z.to_nat (z - base) < length (repeat z8 k))%nat) by (rewrite repeat_length; lia).
  pose proof (H _ Hi) as M. rewrite Z2Nat.id in M by lia. replace (base + (z - base)) with z in M by lia.
  rewrite M. apply nth_error_repeat. lia.
Qed.

Section ShclrKAX.
Context {CE__ : Ceiling} {AR__ : RMSA.AsanRes} {LAY : RST.layoutA}.
Local Notation RT := (@RBA.RTBA CE__ AR__ LAY).
Local Notation rts := (RI.rts RT).
Variable rt_cstatic : Z -> Prop.
Variable fsstk : Z.
Variable cost_sc : list (RMSp.gptr * Z) -> Z -> Z.
Hypothesis COSTS : forall O A, 0 <= cost_sc O A.

(** at RTBA the stack window's shadow is a zero run (l_vsh LAY = [], so the ceiling is 2^47) *)
Lemma rtba_stack_shadow0 : forall (B : rts) (m : mem) x, RI.ART RT B m ->
  RB.sp0_B B - RI.STACK_WIN <= x < 2 ^ 47 -> mrd psegs m (wa (shad x)) = Some z8.
Proof.
  intros [S g] m x H Hx.
  pose proof H as ((HA & _) & HL & _). cbn [fst] in HA.
  destruct HL as (EL & _ & _ & _ & EV). cbn [fst] in EL.
  pose proof (RF0.rta_sp0 S m HA) as (_ & SP16).
  destruct HA as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ((AC & BA) & _) & _).
  unfold RB.sp0_B in Hx. cbn [fst] in Hx. unfold RST.rtA_sp0 in SP16.
  rewrite EL in BA, AC, Hx, SP16. rewrite EV, app_nil_r in BA. unfold RST.l_ceil in BA, AC. rewrite EV in BA, AC.
  cbn [length Z.of_nat] in BA, AC. unfold RGD.zrun in BA.
  apply (zero_run_byte m _ _ _ BA). unfold RST.l_ACEIL in *.
  rewrite Z2Nat.id by (unfold RI.STACK_WIN in *; Z.div_mod_to_equations; lia).
  unfold shad, SHB, RI.STACK_WIN in *. Z.div_mod_to_equations. lia.
Qed.

Local Notation envX := (envAX (St := PRG.PState) RMSp.gaddr rts (RI.ART RT) (RI.rt_live RT) (RI.rt_frames RT) (RI.rt_sp0 RT)
                        (RI.rt_ceil RT) RB.slot5_B rt_cstatic RBF.flag5_B RBS.allowBA).
Local Notation glk2X := (RtEnvBXLawsJK2.glk2 (St := PRG.PState) RT RMSp.gaddr (RI.ART RT) (RI.rt_live RT) (RI.rt_frames RT)
                          (RI.rt_sp0 RT) (RI.rt_ceil RT) RB.slot5_B rt_cstatic RBF.flag5_B RBS.allowBA).

Theorem rta_shclr_AXJKe :
  @RtM2FsEJKB.rta_shclr_specJKe RT PRG.PState RMSp.gptr rcX envX (frameAX (St := PRG.PState)) (clientAX (St := PRG.PState))
    fsstk glk2X cost_sc.
Proof.
  unfold RtM2FsEJKB.rta_shclr_specJKe, RtM2FsEJKB.call_contractJE.
  intros kcr rrm O A COST.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σg.
  intros HE HEG PRE LOS SPA FRM0.
  destruct PRE as (EA0 & EA1 & A0 & AB & SH0 & EA & SP8 & CLI & j & J).
  destruct HEG as (Σ & HG & GH).
  pose proof HG as ((GLX & KC1 & RM1) & CE1).
  pose proof GLX as (ART0 & MI0 & STK0 & LOSP & SEGLO & SP0LO & LOCE & CEU & BU & INCL & INCLF & SHC & SHD & SHT & LO8
                     & APO & APL & LIVLO & FFR & FFLO & FFSH & SLOT & SPB & ND & ELO & FFCLS & STAT & ETP & EFL & ALB & LIBm & SPB0).
  (* the frame [sp, sp + 1568) is the client's stack range *)
  assert (SPT : bv_unsigned sp + 1568 <= rcX_b c).
  { destruct CLI as ([[H1 H2]|[(p & k & Hp & H1 & H2)|[[H1 H2]|(Hn & _)]]] & _ & _); unfold rta_ff_size in *.
    - lia.
    - exfalso. rewrite Forall_forall in LIVLO. pose proof (LIVLO _ Hp) as (_ & LL). cbn [fst snd] in LL. lia.
    - exfalso. lia.
    - exfalso. lia. }
  assert (SPU : bv_unsigned sp + 1568 <= 2 ^ 47) by (unfold UTOP in BU; lia).
  assert (SP0W : RB.sp0_B Σ - RI.STACK_WIN <= lo) by (change (RB.sp0_B Σ) with (RI.rt_sp0 RT Σ);
                                                      unfold STACK_WIN_X, RI.STACK_WIN in *; lia).
  (* the clear *)
  pose proof ART0 as ((HA & _) & _ & _).
  pose proof (RSS.rta_setshadow_cells (fst Σ) m HA) as SSC.
  pose proof (RSH.set_shadow_00_spec ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6 F fc m A 196 j EA0 EA1 A0 ltac:(lia)
                ltac:(subst A; unfold shad, SHB in *; Z.div_mod_to_equations; lia) J SSC MI0) as EV.
  unfold rta_shclr_pc.
  eapply evt_mono; [exact EV|].
  intros ms' (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & EMS & MU & WM & MI' & RW).
  subst ms'.
  (* the cleared bytes were zero already: the memory is the same *)
  pose proof (SYS.rw_cells_bytes_at _ _ _ _ RW) as B'. cbn [cells_bytes cbytes] in B'. rewrite app_nil_r in B'.
  change (Z_to_bv 8 (0 mod 256)) with z8 in B'. change (Z.to_nat 196) with 196%nat in B'.
  assert (EQM : m' = m).
  { apply functional_extensionality. intros x.
    destruct (Z_le_gt_dec A (bv_unsigned x)) as [L1|L1];
      [destruct (Z_lt_ge_dec (bv_unsigned x) (A + 196)) as [L2|L2]|].
    - pose proof (bv_unsigned_in_range 64 x) as RX. unfold bv_modulus in RX. change (Z.of_N 64) with 64 in RX.
      assert (M' : mrd psegs m' (wa (bv_unsigned x)) = Some z8) by (apply (zero_run_byte m' A 196); [exact B'| lia]).
      set (y := bv_unsigned sp + 8 * (bv_unsigned x - A)).
      assert (EY : shad y = bv_unsigned x) by (unfold y; rewrite RBFr.shad_add8; lia).
      assert (M : mrd psegs m (wa (bv_unsigned x)) = Some z8).
      { rewrite <- EY. apply (rtba_stack_shadow0 Σ m y ART0). unfold y. lia. }
      assert (HX : 0x5ff000 <= bv_unsigned x < 2 ^ 64) by (change (shad 0) with 2147450880 in SH0; lia).
      destruct (RCG.raw_of_mrd m m' (bv_unsigned x) z8 HX M M') as (E & _).
      rewrite wa_unsigned_id in E. exact E.
    - apply MU. cbn [outside]. split; [lia| exact I].
    - apply MU. cbn [outside]. split; [lia| exact I]. }
  subst m'.
  split.
  - unfold gz_post. do 18 eexists. split; [reflexivity|].
    split; [exact FRM0|].
    split; [exact HE|].
    split; [split; [intros a _ _ _; split; [reflexivity| exact (fun H => H)]| intros; assumption]|].
    split; [intros x Hx; exfalso; apply Hx; exact I|].
    exact RW.
  - exists Σ. split; [| exact GH].
    eapply RtEnvBXLawsJK2.glk2_mono; [| | exact HG]; [pose proof (COSTS O A); lia| lia].
Qed.
End ShclrKAX.
