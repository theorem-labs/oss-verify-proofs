(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS TrampSysStmt2SA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA Callee6a CalleeF6a CalleeR6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require AsanCalleeR6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require InterceptedWritesA.

Definition result {rc : runConstT} (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (FR : bvmap 5 word)
    (fc : bv 32) (mem : word -> option byte) (lo SP dst : Z) (n : nat) (bs : list byte) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (mem' : word -> option byte),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             FR (ret_pc ra) fc None mem' (seg_rom psegsAS)
    /\ munch [(dst, dst + Z.of_nat n); (SP - 4096, SP)] mem mem'
    /\ wmono psegsAS mem mem' /\ mem_inv psegsAS mem'
    /\ rw_cells psegsAS mem' dst [CB n bs]
    /\ stk_shz0 psegsAS mem' SP 4096 /\ stk psegsAS mem' lo SP.

Section Copy.
  Context {rc : runConstT}.

  Lemma copy : forall (RNG : footprint)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (FR : bvmap 5 word) (fc : bv 32) (mem : word -> option byte) (lo SP dst src : Z) (n : nat) (bs junk : list byte),
    sp = Z_to_bv 64 SP -> stk psegsAS mem lo SP -> AddrAS.img_hi <= lo -> bytes_at psegsAS mem src bs -> length bs = n ->
    0 <= dst -> dst + Z.of_nat n < 2 ^ 64 -> 0 <= src -> src + Z.of_nat n < 2 ^ 64 -> 0 < Z.of_nat n ->
    (dst + Z.of_nat n <= src \/ src + Z.of_nat n <= dst) ->
    rw_cells psegsAS mem dst [CB n junk] ->
    shz psegsAS mem src (Z.of_nat n) -> shz psegsAS mem dst (Z.of_nat n) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win mem src (Z.of_nat n) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win mem dst (Z.of_nat n) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA mem ->
    mem_inv psegsAS mem ->
    HIGHMEM_LO <= SP - 4096 -> SP <= 2 ^ 47 ->
    stk_shz0 psegsAS mem SP 4096 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped mem (SP - 4096) 4096 ->
    (dst + Z.of_nat n <= SP - 4096 \/ SP <= dst) -> (src + Z.of_nat n <= SP - 4096 \/ SP <= src) ->
    a0 = Z_to_bv 64 dst -> a1 = Z_to_bv 64 src -> a2 = Z_to_bv 64 (Z.of_nat n) ->
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG (SP - 4096) 4096 -> rng RNG src (Z.of_nat n) -> rng RNG dst (Z.of_nat n) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng RNG src (Z.of_nat n) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng RNG dst (Z.of_nat n) ->
    evtF psegsAS RNG (result ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc mem lo SP dst n bs)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (Z_to_bv 64 AddrAS.f___asan_memcpy) fc None mem (seg_rom psegsAS)).
  Proof.
    intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc mem
      lo SP dst src n bs junk ESP STK LOI SRC LEN D0 DN S0 SN NP SEP DST SZS SZD AWS AWD RT MI HL S47 SZK MAPS SEPD SEPS
      A0 A1 A2 RIMG RSTK RS RD WS WD.
    assert (US : bv_unsigned sp = SP) by (rewrite ESP; apply unsigned_lit; unfold HIGHMEM_LO in *; lia).
    assert (RD0 : rdn OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Segs6a.s6a_segs mem (wa src) n = Some bs).
    { change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Segs6a.s6a_segs with psegsAS.
      pose proof (Mem.bytes_at_rdn psegsAS mem src bs 0 n SRC ltac:(lia)) as X.
      replace (src + Z.of_nat 0) with src in X by lia. cbn [skipn] in X. subst n. rewrite firstn_all in X. exact X. }
    eapply evtF_mono.
    - change psegsAS with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AImg.asegs.
      eapply (AsanCalleeR6a.asan_memcpy_run6aR_ok RNG ra sp gp tp t0 t1 t2 s0 s1
                a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc mem dst src n bs junk RD0);
        change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Segs6a.s6a_segs with psegsAS;
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK; rewrite ?US; try eassumption; try lia.
      all: intros _; first [exact (conj WS WD) | exact (conj SZS (conj SZD (conj AWS AWD)))].
    - intros ms' (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m3 & EMS & RW & AG & SZ & GR & MI3).
      exists u0, u1, u2, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, m3.
      change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Segs6a.s6a_segs with psegsAS in RW, SZ, MI3.
      rewrite US in AG, SZ. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK in AG, SZ.
      split; [rewrite EMS; reflexivity|].
      split.
      { pose proof (A_zallocA.agree_out_munch _ _ _ AG) as MU3. cbn [A_zallocA.fr_ivs stk_out] in MU3.
        replace (SP - 4096 + 4096) with SP in MU3 by lia.
        eapply (InterceptedWritesA.shadow_restored mem m3 sp 4096);rewrite ?US;try assumption;try (unfold HIGHMEM_LO in *;lia).
        intros x (shadow & dst_out & stack_out & _);apply MU3. cbn [outside]. rewrite LEN.
        unfold TrampSysStmt2SA.stk_shadow_ivlA in shadow;cbn [fst snd] in shadow. rewrite US in shadow. tauto. }
      split; [apply wmono_grow; exact GR|].
      split; [exact MI3|]. split; [rewrite <- LEN; exact RW|]. split; [exact SZ|].
      exact (A_dkitF.stk_wmonoA _ _ _ _ STK LOI (wmono_grow psegsAS _ _ GR)).
  Qed.

End Copy.
