(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import AImg RtCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AsanW Require Import ShadowTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac acc_hint ::= acc_hint_shadow.
Local Ltac addr_eq_tac ::= addr_eq_tac_fast.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require F_tryinit AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require StrErrorStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require ErrorStringCounterAU ErrorStringLookupAU ErrorStringLocaleAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require StrError.
Section Native.
Context {rc : runConstT}.
#[local] Abbreviation CNT := (ABase.ATP + 16)%Z.
#[local] Abbreviation TP := (Z_to_bv 64 ABase.ATP).
#[local] Abbreviation LOC := AciLocaleSAU.LOCP_SAU.
#[local] Abbreviation OFFSET := AddrAUS.a__ZN6__lsan19DisableInThisThreadEv_1.
#[local] Abbreviation REAL := AddrAUS.d__ZN14__interception13real_strerrorE.
#[local] Abbreviation INIT := AddrAUS.d__ZN6__asanL11asan_initedE.
Local Open Scope Z_scope.
Local Ltac numeric := first [apply Z.leb_le; reflexivity|apply Z.ltb_lt; reflexivity|reflexivity].
Lemma call_native RNG (ra sp gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (e lo : Z) :
  -2^31 <= e < 2^31 ->
  ro_cells asegs m (ABase.ATP - 48) [C8 (Z_to_bv 64 LOC)] ->
  ro_cells asegs m (LOC + 40) [C8 (Z_to_bv 64 0)] ->
  mem_inv asegs m -> stk asegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 32 -> KHIGH <= lo ->
  rt_inited m -> StrErrorStmtSAU.strerror_cellsSAU m TP (Z_to_bv 64 0) ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG CNT 4 ->
  rng RNG (ABase.ATP-48) 8 -> rng RNG (LOC+40) 8 ->
  evtF asegs RNG (StrErrorStmtSAU.strerrorSAU_post ra sp gp TP s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m e (Z_to_bv 64 0))
    (MS (mkR ra sp gp TP t0 t1 t2 s0 s1 (Z_to_bv 64 e) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrAUS.f___interceptor_trampoline_strerror) fc None m (seg_rom asegs)).
Proof.
  intros HE RL LC MI ST LOW HIGH INI (REALC & OFF & CT & _) IMG RANGE RC RT RL40.
  change (rw_cells asegs m CNT [C4 (Z_to_bv 64 0)]) in CT.
  assert (L0 : 0 <= lo) by (eapply stk_lo_nonneg; exact ST).
  assert (A : 0 <= ABase.ATP - 48 /\ ABase.ATP + 20 <= KHIGH /\
              LOC + 48 <= KHIGH /\ OFFSET + 8 <= KHIGH /\ REAL+8 <= KHIGH /\
              INIT+2 <= KHIGH /\ AddrAUS.d_errmsgstr + AddrAUS.dz_errmsgstr <= KHIGH)
    by (repeat split; numeric).
  assert (AP : OFFSET+8 <= CNT /\ REAL+8 <= CNT /\ INIT+2 <= CNT /\ CNT+4 <= LOC /\
        AddrAUS.d_errmsgstr + AddrAUS.dz_errmsgstr <= CNT)
    by (repeat split; numeric).
  pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp);(CNT,CNT+4)] m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  destruct A as (? & ? & ? & ? & ? & ? & ?). destruct AP as (? & ? & ? & ? & ?).
   
  zstep. carve_frame 16%nat ST. do 5 zstep.
  call_sp F_tryinit.tryinit_spec; [assumption | exact ST | lia | exact HIGH | assumption | eapply rng_sub'; [exact RANGE | lia] | ].
  zstep. if_false. zstep.
   
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
    eapply ErrorStringCounterAU.increment; [eassumption|eassumption|eassumption|exact IMG|exact RC|
      intros m1 MC WC IC C1; transport_after_call asegs mc m1 MC WC; clear MC WC] end.
  rewrite ret_pc_even by (first [split; numeric|reflexivity]).
  do 4 zstep.
  eapply ErrorStringLookupAU.lookup with (e := e) (locale := Z_to_bv 64 LOC);
    [exact HE|numeric|exact RL|exact LC|exact IC|exact IMG|exact RT|exact RL40|].
  intros ptr tmp PL PU BY.
  assert (SP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -16)) = bv_unsigned sp + -16).
  { apply unsigned_lit. pose proof (bv_unsigned_in_range 64 sp). unfold bv_modulus in *. lia. }
  assert (BL : bv_unsigned ptr + Z.of_nat (length (map (Z_to_bv 8) (StrError.strerror_m e ++ [0]))) <=
             AddrAUS.d_errmsgstr + AddrAUS.dz_errmsgstr).
  { rewrite length_map, length_app, Nat2Z.inj_add. change (Z.of_nat (length [0])) with 1. clear - PU. lia. }
  eapply ErrorStringLocaleAU.no_catalogue with (lo := lo);
    [exact IC|rewrite SP; exact PC|rewrite SP; lia|exact HIGH|exact IMG|rewrite SP; eapply rng_sub'; [exact RANGE|lia]|].
  intros m2 MC2 WC2 IC2 ST2. rewrite SP in MC2, ST2.
  transport_after_call asegs m1 m2 MC2 WC2. clear MC2 WC2.
  rewrite ret_pc_even by (first [split; numeric|reflexivity]).
  zstep. zstep.
  eapply ErrorStringCounterAU.decrement with (lo := lo);
    [exact IC2|rewrite SP; exact ST2|rewrite SP; lia|exact HIGH|exact OFF|exact C1|exact IMG|exact RC
    |rewrite SP; eapply rng_sub'; [exact RANGE|lia]|].
  intros m3 MC3 WC3 IC3 ST3 C0. rewrite SP in MC3, ST3.
  transport_after_call asegs m2 m3 MC3 WC3. clear MC3 WC3.
  rewrite ret_pc_even by (first [split; numeric|reflexivity]).
  do 5 zstep. release_frame FR ST3 (bv_unsigned sp).
  unfold StrErrorStmtSAU.strerrorSAU_post. finish.
Qed.
End Native.
