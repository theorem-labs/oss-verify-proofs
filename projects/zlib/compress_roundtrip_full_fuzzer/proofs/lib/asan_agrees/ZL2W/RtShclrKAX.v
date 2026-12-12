(** * ZL2W.RtShclrKAX — FUZZJ (A1): the real arm's shadow clear (       )'s K spec at AX, EVT form, at RTBA
      (            ,           ;           s3).  NEW.
    [rta_shclr_AXJKe]: RtM2FsEJK.rta_shclr_specJKe at the AX instance over RT := RtbArA's RTBA (env := envAX with
    rt_slot5 := slot5_B, rt_flag5 := flag5_B, rt_allowB := allowBA, the instance's rt_cstatic; frame := frameAX;
    client := clientAX; the link RtEnvAXLawsJK2.glk2).
    The source is W5A/A/R_setshadow.set_shadow_00_spec (rta_ff_sh zero bytes at A = shad sp through musl's memset; an evt):
    its post changes only [A, A + rta_ff_sh).  At RTBA those bytes are ALREADY zero: the layout pins l_vsh = [] (lay_link),
    so the ceiling is 2^47 and RT_rep's shadow_rep makes the whole stack window's shadow a zero run
    ([rtba_stack_shadow0]); the client conjunct puts the frame [sp, sp + rta_ff_size) in that window.  So the memory after
    the clear IS the memory before (functional extensionality over the bytes), and env, frame, the link and the
    ghost all stay as they were; the result is the post's own rta_ff_sh zero bytes.
    setshadow_cells (the memset GOT word and target) come from ART_A (RT_setshadow.rta_setshadow_cells).
    Named hypotheses: a nonnegative cost (the stack budget is not read: the clear is a tail call into a leaf). *)

From Stdlib Require Import ZArith List Lia Bool FunctionalExtensionality.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Gz.GzDefs plain_halts.Gz.GzRel plain_halts.Gz.GzContracts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A Require Import Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import RtImageA RtKitA RtM2ShA RtM2FsA RtEnvA0 RtEnvA5 RtEnvAX.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_state OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_rep.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_facts0 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_glue_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_setshadow OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_setshadow.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RT_B OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_flag.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_frame.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbArA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcGlueA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtM2FsEJK GzCallJ RtEnvAXLawsJK2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.SysStep.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* kitfix4 alias stage: Module RI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface expanded *)
(* kitfix4 alias stage: Module RST := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_state expanded *)
(* kitfix4 alias stage: Module RRP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_rep expanded *)
(* kitfix4 alias stage: Module RF0 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_facts0 expanded *) Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
(* kitfix4 alias stage: Module RGD := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_glue_defs expanded *)
(* kitfix4 alias stage: Module RSH := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_setshadow expanded *)
(* kitfix4 alias stage: Module RSS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_setshadow expanded *)
(* kitfix4 alias stage: Module RB := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RT_B expanded *)
(* kitfix4 alias stage: Module RBF := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_flag expanded *)
(* kitfix4 alias stage: Module RBFr := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_frame expanded *)
(* kitfix4 alias stage: Module RBA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbArA expanded *) Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
(* kitfix4 alias stage: Module RBS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA expanded *)
(* kitfix4 alias stage: Module RCG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcGlueA expanded *)
(* kitfix4 alias stage: Module SYS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.SysStep expanded *)
(* kitfix4 alias stage: Module RMSp := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec expanded *)
(* kitfix4 alias stage: Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA expanded *)
(* kitfix4 alias stage: Module PRG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog expanded *)
Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageA.rta_psegs.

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
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.AsanRes} {LAY : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_state.layoutA}.
Local Notation RT := (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbArA.RTBA CE__ AR__ LAY).
Local Notation rts := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rts RT).
Variable rt_cstatic : Z -> Prop.
Variable fsstk : Z.
Variable cost_sc : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr * Z) -> Z -> Z.
Hypothesis COSTS : forall O A, 0 <= cost_sc O A.

(** at RTBA the stack window's shadow is a zero run (l_vsh LAY = [], so the ceiling is 2^47) *)
Lemma rtba_stack_shadow0 : forall (B : rts) (m : mem) x, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.ART RT B m ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RT_B.sp0_B B - OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.STACK_WIN <= x < 2 ^ 47 -> mrd psegs m (wa (shad x)) = Some z8.
Proof.
  intros [S g] m x H Hx.
  pose proof H as ((HA & _) & HL & _). cbn [fst] in HA.
  destruct HL as (EL & _ & _ & _ & EV). cbn [fst] in EL.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_facts0.rta_sp0 S m HA) as (_ & SP16).
  destruct HA as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ((AC & BA) & _) & _).
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RT_B.sp0_B in Hx. cbn [fst] in Hx. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_state.rtA_sp0 in SP16.
  rewrite EL in BA, AC, Hx, SP16. rewrite EV, app_nil_r in BA. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_state.l_ceil in BA, AC. rewrite EV in BA, AC.
  cbn [length Z.of_nat] in BA, AC. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_glue_defs.zrun in BA.
  apply (zero_run_byte m _ _ _ BA). unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_state.l_ACEIL in *.
  rewrite Z2Nat.id by (unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.STACK_WIN in *; Z.div_mod_to_equations; lia).
  unfold shad, SHB, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.STACK_WIN in *. Z.div_mod_to_equations. lia.
Qed.

Local Notation envX := (envAX (St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr rts (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.ART RT) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_live RT) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_frames RT) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_sp0 RT)
                        (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_ceil RT) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RT_B.slot5_B rt_cstatic OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_flag.flag5_B OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.allowBA).
Local Notation glk2X := (RtEnvAXLawsJK2.glk2 (St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState) RT OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.ART RT) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_live RT) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_frames RT)
                          (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_sp0 RT) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_ceil RT) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RT_B.slot5_B rt_cstatic OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_flag.flag5_B OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.allowBA).

Theorem rta_shclr_AXJKe :
  @RtM2FsEJK.rta_shclr_specJKe RT OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr rcX envX (frameAX (St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState)) (clientAX (St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState))
    fsstk glk2X cost_sc.
Proof using CE__ AR__ LAY rt_cstatic fsstk cost_sc COSTS.
  pose proof (eq_refl : rta_ff_sh = ltac:(let v := eval cbv in rta_ff_sh in exact v)) as FFSV.
  pose proof (eq_refl : rta_ff_size = ltac:(let v := eval cbv in rta_ff_size in exact v)) as FFZV.
  unfold RtM2FsEJK.rta_shclr_specJKe, RtM2FsEJK.call_contractJE.
  intros kcr rrm O A COST.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σg.
  intros HE HEG PRE LOS SPA FRM0.
  destruct PRE as (EA0 & EA1 & A0 & AB & SH0 & EA & SP8 & CLI & j & J).
  destruct HEG as (Σ & HG & GH).
  pose proof HG as ((GLX & KC1 & RM1) & CE1).
  pose proof GLX as (ART0 & MI0 & STK0 & LOSP & SEGLO & SP0LO & LOCE & CEU & BU & INCL & INCLF & SHC & SHD & SHT & LO8
                     & APO & APL & LIVLO & FFR & FFLO & FFSH & SLOT & SPB & ND & ELO & FFCLS & STAT & ETP & EFL & ALB & LIBm & SPB0).
  (* the frame [sp, sp + rta_ff_size) is the client's stack range *)
  assert (SPT : bv_unsigned sp + rta_ff_size <= rcX_b c).
  { destruct CLI as ([[H1 H2]|[(p & k & Hp & H1 & H2)|[[H1 H2]|(Hn & _)]]] & _ & _); unfold rta_ff_size in *.
    - lia.
    - exfalso. rewrite Forall_forall in LIVLO. pose proof (LIVLO _ Hp) as (_ & LL). cbn [fst snd] in LL. lia.
    - exfalso. lia.
    - exfalso. lia. }
  assert (SPU : bv_unsigned sp + rta_ff_size <= 2 ^ 47) by (unfold UTOP in BU; lia).
  assert (SP0W : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RT_B.sp0_B Σ - OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.STACK_WIN <= lo) by (change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RT_B.sp0_B Σ) with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_sp0 RT Σ);
                                                      unfold STACK_WIN_X, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.STACK_WIN in *; lia).
  (* the clear *)
  pose proof ART0 as ((HA & _) & _ & _).
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_setshadow.rta_setshadow_cells (fst Σ) m HA) as SSC.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_setshadow.set_shadow_00_spec ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6 F fc m A rta_ff_sh j EA0 EA1 A0 ltac:(lia)
                ltac:(subst A; unfold shad, SHB in *; Z.div_mod_to_equations; lia) J SSC MI0) as EV.
  unfold rta_shclr_pc.
  eapply evt_mono; [exact EV|].
  intros ms' (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & EMS & MU & WM & MI' & RW).
  subst ms'.
  (* the cleared bytes were zero already: the memory is the same *)
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.SysStep.rw_cells_bytes_at _ _ _ _ RW) as B'. cbn [cells_bytes cbytes] in B'. rewrite app_nil_r in B'.
  change (Z_to_bv 8 (0 mod 256)) with z8 in B'.
  assert (EQM : m' = m).
  { apply functional_extensionality. intros x.
    destruct (Z_le_gt_dec A (bv_unsigned x)) as [L1|L1];
      [destruct (Z_lt_ge_dec (bv_unsigned x) (A + rta_ff_sh)) as [L2|L2]|].
    - pose proof (bv_unsigned_in_range 64 x) as RX. unfold bv_modulus in RX. change (Z.of_N 64) with 64 in RX.
      assert (M' : mrd psegs m' (wa (bv_unsigned x)) = Some z8) by (apply (zero_run_byte m' A (Z.to_nat rta_ff_sh)); [exact B'| lia]).
      set (y := bv_unsigned sp + 8 * (bv_unsigned x - A)).
      assert (EY : shad y = bv_unsigned x) by (unfold y; rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_frame.shad_add8; lia).
      assert (M : mrd psegs m (wa (bv_unsigned x)) = Some z8).
      { rewrite <- EY. apply (rtba_stack_shadow0 Σ m y ART0). unfold y. lia. }
      assert (HX : 0x5fc000 <= bv_unsigned x < 2 ^ 64) by (change (shad 0) with 2147450880 in SH0; lia).
      destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcGlueA.raw_of_mrd m m' (bv_unsigned x) z8 HX M M') as (E & _).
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
    eapply RtEnvAXLawsJK2.glk2_mono; [| | exact HG]; [pose proof (COSTS O A); lia| lia].
Qed.
End ShclrKAX.
