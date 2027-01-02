(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5a-carry (      , by hand after             's recipe): A/X_trinit.v, source md5                                 , mover md5                                  *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* reloc-w5rtag                                 ; cap29 (      ): plen < 2^29 *)
(* reloc-w5rtag ed0bb2d53bdc1154da4577adb6d48d81 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells ubsan_halts.Lib.Step
  ubsan_halts.Lib.Arr ubsan_halts.Lib.Exec ubsan_halts.Lib.Tac Asan.Lib.ImageA ubsan_halts.Lib.SysStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_libiface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_clx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.A.D_trpro.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_xdefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Import ListNotations.
Open Scope Z_scope.

Definition trinit_fp (sp : Z) : list (Z * Z) :=
  [(sp - 128, sp); (TR_LATCH, TR_LATCH + 1); (ATX + 8, ATX + 12); (ATX_F1, ATX_F1 + 8); (ATX_A1, ATX_A1 + 8)].

Lemma trinit_walk : forall (sp lo cp L pp plen : Z) (ra gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : fcsr0) (m : mem) (k : atx_phase) (fin : byte) (p1 p2 : list byte) (f1 g1 : word) (cdt thr sec : byte) (tm1 : word),
  stk asegs m lo sp -> SEGTOP_A <= lo -> lo + 0x1000 <= sp -> sp mod 16 = 0 -> sp < 2^47 ->
  0 < cp < 2^47 -> 0 <= L < 32768 -> 0 < pp < 2^47 -> 0 <= plen < 2^29 ->
  rw_cells asegs m TR_LATCH [C1 (Z_to_bv 8 (atx_latch k))] ->
  rw_cells asegs m ATX (atexit_cells fin p1 p2 (atx_slot k) BUILTIN 0 E_CALL) -> fin = Z_to_bv 8 0 ->
  rw_cells asegs m ATX_F1 [C8 f1] -> rw_cells asegs m ATX_A1 [C8 g1] -> (k = AXP2 -> f1 = Z_to_bv 64 E_CALL /\ g1 = Z_to_bv 64 E_GUARD) ->
  rw_cells asegs m 0x5fa828 [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1] ->
  ro_cells asegs m GOT_LLVMINIT [C8 (Z_to_bv 64 0)] -> mem_inv asegs m ->
  evt asegs (fun ms' => exists (ra' a0' a1' a2' a3' : word) (m' : mem),
      ms' = MS (mkR ra' (Z_to_bv 64 (sp - 80)) gp tp t0 t1 t2 (Z_to_bv 64 plen) (Z_to_bv 64 pp) a0' a1' a2' a3' a4 a5 a6 a7
                    (Z_to_bv 64 L) (Z_to_bv 64 cp) (Z_to_bv 64 TR_LATCH) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (Z_to_bv 64 TR_MAINPATH) fc None m' (seg_rom asegs)
      /\ munch (trinit_fp sp) m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ tr_frame m' sp ra s0 s1 s2 s3 s4 s5 s6 s7 /\ stk asegs m' lo (sp - 80)
      /\ rw_cells asegs m' TR_LATCH [C1 (Z_to_bv 8 1)]
      /\ rw_cells asegs m' ATX (atexit_cells fin p1 p2 2 BUILTIN 0 E_CALL)
      /\ rw_cells asegs m' ATX_F1 [C8 (Z_to_bv 64 E_CALL)] /\ rw_cells asegs m' ATX_A1 [C8 (Z_to_bv 64 E_GUARD)]
      /\ rw_cells asegs m' 0x5fa828 [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1])
    (entry_st ra (Z_to_bv 64 sp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 cp) (Z_to_bv 64 L) (Z_to_bv 64 pp) (Z_to_bv 64 plen)
       a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_target_run m).
Proof.
  intros until tm1. intros ST SL LO U16 UT Hcp HL Hpp Hpl HLT HT -> HF HA HK LIBC GI MI.
  unfold entry_st, e_target_run, trinit_fp. unfold TR_LATCH in *. unfold ATX, BUILTIN, E_CALL, atexit_cells in HT.
  unfold ATX_F1 in HF. unfold ATX_A1 in HA. unfold GOT_LLVMINIT in GI. unfold ATX, ATX_F1, ATX_A1, E_CALL, E_GUARD in *.
  pose proof ST as (STa & STb & _). unfold SEGTOP_A in SL.
  pose proof (munch_refl [(sp - 128, sp); ((symaddr Symbols.Asan.s_target_run_initialized), (symaddr Symbols.Asan.s_target_run_initialized) + 1); (0x5fa5e8 + 8, 0x5fa5e8 + 12); ((symaddr (Symbols.Asan.s_builtin + 0x10)%Z), (symaddr (Symbols.Asan.s_builtin + 0x10)%Z) + 8); ((symaddr (Symbols.Asan.s_builtin + 0x110)%Z), (symaddr (Symbols.Asan.s_builtin + 0x110)%Z) + 8)] m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  assert (EU : bv_unsigned (Z_to_bv 64 sp) = sp) by (apply unsigned_lit; lia).
  assert (EL : bv_unsigned (Z_to_bv 64 L) = L) by (apply unsigned_lit; lia).
  assert (EP : bv_unsigned (Z_to_bv 64 plen) = plen) by (apply unsigned_lit; lia).
  carve_frame 80%nat ST.

  xsteps_to (symaddr (Symbols.Asan.s_target_run + 0x44)%Z)%Z.
  destruct k; cbn [atx_latch atx_slot] in HLT, HT.
  -
    clear HK.
    xstep.
    xsteps_to (symaddr (Symbols.Asan.s_target_run + 0x90)%Z)%Z.
    xstep.

    carve_frame 48%nat ST.
    xsteps_to (symaddr (Symbols.Asan.s_atexit + 0xbc)%Z)%Z.
    lazymatch goal with FR2 : rw_cells asegs _ (sp + -128) _ |- _ => rename FR2 into FRA end.
    xstep.
    release_frame FRA ST (sp + -80).
    xstep.
    xsteps_to (symaddr (Symbols.Asan.s_target_run + 0x48)%Z)%Z.
    apply evt_done. do 6 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
    split; [eexists; lazymatch goal with FR : rw_cells asegs _ (sp + -80) _ |- _ => exact FR end|].
    split; [exact ST|].
    repeat (split; [assumption|]). assumption.
  -
    destruct (HK eq_refl) as [-> ->].
    xstep.
    apply evt_done. do 6 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
    split; [eexists; lazymatch goal with FR : rw_cells asegs _ (sp + -80) _ |- _ => exact FR end|].
    split; [exact ST|].
    repeat (split; [assumption|]). assumption.
Qed.

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.

Theorem tr_xenv_okA : tr_xenv XENVA XENV_FPA.
Proof.
  split; [| split; [exact XENVA_incb| split; [exact XENVA_resume| exact INCB_fpA]]].
  split.
  2:{ intros x (lo' & hi' & Hin & Hx). exists lo', hi'. split; [| exact Hx]. unfold XENV_FPA. apply in_or_app. left. unfold ATX_FP in Hin. cbn in Hin. cbn. tauto. }
  intros sp lo cp L pp plen ra gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    ST SL LO U16 UT Hcp HL Hpp Hpl X GI MI.
  destruct X as ((TID & (fin & p1 & p2 & (k & HLT & HT & (f1 & g1 & HF & HA & HK) & HFIN)) & REST) & IC).
  pose proof REST as (ATA & EXL & (cdt & thr & sec & tm1 & LIBC) & _).
  eapply evt_mono; [exact (trinit_walk sp lo cp L pp plen ra gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                              F fc m k fin p1 p2 f1 g1 cdt thr sec tm1 ST SL LO U16 UT Hcp HL Hpp Hpl HLT HT HFIN HF HA HK LIBC GI MI)|].
  intros ms' (ra' & a0' & a1' & a2' & a3' & m' & -> & MU & WM & MI' & TF & ST' & HLT' & HT' & HF' & HA' & LIBC').
  exists ra', a0', a1', a2', a3', m'. split; [reflexivity|].

  assert (FPW : forall x, outside ((sp - 128, sp) :: XENV_FPA) x -> outside (trinit_fp sp) x).
  { intros x Hx. cbn [outside] in Hx. destruct Hx as [Hs Hx]. pose proof (not_in_ranges_of_outside _ _ Hx) as NX.
    unfold trinit_fp. cbn [outside].
    assert (G : forall lo hi, In (lo, hi) XENV_FPA -> ~ (lo <= x < hi)) by (intros lo' hi' Hin Hr; apply NX; exists lo', hi'; split; assumption).
    split; [exact Hs|].
    split; [apply (G TR_LATCH (TR_LATCH + 1)); unfold XENV_FPA; apply in_or_app; left; cbn; tauto|].
    split; [intros Hr; apply (G ATX (ATX + 40)); [unfold XENV_FPA, ATX; apply in_or_app; left; cbn; tauto| unfold ATX in *; lia]|].
    split; [apply (G ATX_F1 (ATX_F1 + 8)); unfold XENV_FPA; apply in_or_app; left; cbn; tauto|].
    split; [apply (G ATX_A1 (ATX_A1 + 8)); unfold XENV_FPA; apply in_or_app; left; cbn; tauto| exact I]. }
  split; [intros a Ha; apply MU; apply FPW; exact Ha|].
  split; [exact WM|]. split; [exact MI'|]. split; [exact TF|]. split; [exact ST'|].
  split.
  2:{
      exists fin, p1, p2. split; [exact HLT'|]. split; [exact HT'|]. split; [| exact HFIN].
      exists (Z_to_bv 64 E_CALL), (Z_to_bv 64 E_GUARD). split; [exact HF'|]. split; [exact HA'|]. intros _. split; reflexivity. }

  assert (AGI : forall (P : Z -> Prop), (forall x, P x -> 0x10000 <= x < SEGTOP_A /\ x <> TR_LATCH /\ ~ (ATX + 8 <= x < ATX + 12)
                                                      /\ ~ (ATX_F1 <= x < ATX_F1 + 8) /\ ~ (ATX_A1 <= x < ATX_A1 + 8)) -> agree_on P m m').
  { intros P HP a Ha. apply MU. destruct (HP _ Ha) as (R1 & R2 & R3 & R4 & R5). unfold trinit_fp. cbn [outside]. unfold SEGTOP_A in *.
    split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia| exact I]. }
  split; [| apply (rw_cells_agree asegs m m' _ _ IC); [apply AGI; intros x Hx; cbn [cells_size csize Nat.add] in Hx;
            unfold IN_CB, TR_LATCH, ATX, ATX_F1, ATX_A1, SEGTOP_A in *; lia| exact WM]].
  split; [| split].
  - destruct TID as (t & Ht & Ct). exists t. split; [exact Ht|]. apply (rw_cells_agree asegs m m' _ _ Ct); [| exact WM].
    apply AGI. intros x Hx. cbn [cells_size csize Nat.add] in Hx. unfold TR_LATCH, ATX, ATX_F1, ATX_A1, SEGTOP_A. lia.
  - exists fin, p1, p2, AXP2. split; [exact HLT'|]. split; [exact HT'|]. split; [| exact HFIN].
    exists (Z_to_bv 64 E_CALL), (Z_to_bv 64 E_GUARD). split; [exact HF'|]. split; [exact HA'|]. intros _. split; reflexivity.
  - apply (XREST_locA m m' REST). apply AGI. intros x (lo' & hi' & Hin & Hx).
    unfold XREST_FPA in Hin. unfold TR_LATCH, ATX, ATX_F1, ATX_A1, SEGTOP_A. cbn in Hin.
    repeat (destruct Hin as [E|Hin]; [injection E as <- <-; lia|]). destruct Hin.
Qed.

