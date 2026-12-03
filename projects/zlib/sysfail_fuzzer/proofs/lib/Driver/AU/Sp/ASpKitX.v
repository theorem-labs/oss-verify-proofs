(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeSF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameFreeOccA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation FKBo c F := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake c) F
                              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize c)).

Lemma same_outside_munchX : forall (m m' : word -> option byte) lo hi,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemFill.same_outside m m' lo hi -> munch [(lo, hi)] m m'.
Proof. intros m m' lo hi H x [Hx _]. apply H. exact Hx. Qed.

Definition setshA_post {rc : runConstT} (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (FR : bvmap 5 word) (fc : bv 32)
    (mem : word -> option byte) (dst n v : Z) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (mem' : word -> option byte),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             FR (ret_pc ra) fc None mem' (seg_rom psegsAUS)
    /\ munch [(dst, dst + n)] mem mem' /\ wmono psegsAUS mem mem' /\ mem_inv psegsAUS mem'
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemFill.filled mem' dst (dst + n) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemFill.ms_bb v).

Definition sfreeA_ws (L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout) (F SP : Z) : list (Z * Z) :=
  [(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 5 F, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 5 F + 1);
   (shadow_of F, shadow_of F + 256); (SP - 4096, SP);
   (shadow_of (SP - 4096), shadow_of (SP - 4096) + Z.of_nat (nshz (SP - 4096) 4096))].

Definition sfreeA_post {rc : runConstT}
    (AHEAPa : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout -> footprint -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate ->
              list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock -> (word -> option byte) -> Prop)
    (L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout) (RNG : footprint)
    (st : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate) (LB : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock)
    (F : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (FR : bvmap 5 word) (fc : bv 32)
    (mem : word -> option byte) (SP : Z) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (mem' : word -> option byte),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             FR (ret_pc ra) fc None mem' (seg_rom psegsAUS)
    /\ munch [(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 5 F,
               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 5 F + 1);
              (shadow_of F, shadow_of F + 256); (SP - 4096, SP);
              (shadow_of (SP - 4096), shadow_of (SP - 4096) + Z.of_nat (nshz (SP - 4096) 4096))] mem mem'
    /\ wmono psegsAUS mem mem' /\ mem_inv psegsAUS mem'
    /\ stk_shz0 psegsAUS mem' SP 4096 /\ AHEAPa L RNG st LB mem'
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Arr.u8ro psegsAUS mem' (shadow_of F) (repeat (Z_to_bv 8 245) (Z.to_nat 256)).

Section KitX.
  Context {rc : runConstT}.

  Lemma setshA_spec : forall (e v : Z), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSF6a.set_shadow_run6aF e v ->
    forall (RNG : footprint) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (FR : bvmap 5 word) (fc : bv 32) (mem : word -> option byte) (dst n : Z),
    0 <= dst -> 0 <= n -> dst + n < 2 ^ 64 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped mem dst n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.rt_real_memset mem ->
    mem_inv psegsAUS mem -> a0 = Z_to_bv 64 dst -> a1 = Z_to_bv 64 n ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG dst n ->
    evtF psegsAUS RNG (setshA_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc mem dst n v)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (Z_to_bv 64 e) fc None mem (seg_rom psegsAUS)).
  Proof.
    intros e v SSH RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc mem dst n
      D0 N0 DN MP RTM MI EA0 EA1 R1 R2.
    eapply evtF_mono.
    - change psegsAUS with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs.
      eapply (SSH RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc mem dst n);
        change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS; eassumption.
    - intros ms' (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m3 & EMS & FL & SO & GR & MI3).
      exists u0, u1, u2, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, m3.
      change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in MI3.
      split; [rewrite EMS; reflexivity|].
      split; [exact (same_outside_munchX _ _ _ _ SO)|].
      split; [apply wmono_grow; exact GR|].
      split; [exact MI3| exact FL].
  Qed.

  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Hypothesis SFREE : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameFreeOccA.stack_free_occ6a AHEAPa 5.

  Lemma sfreeA_spec : forall (RNG : footprint) (L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout)
      (st : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate) (LB : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (FR : bvmap 5 word) (fc : bv 32) (mem : word -> option byte) (SP F : Z),
    sp = Z_to_bv 64 SP -> 0 <= SP <= 2 ^ 47 ->
    AHEAPa L RNG st (LB ++ [FKBo 5 F]) mem -> mem_inv psegsAUS mem ->
    rw_cells psegsAUS mem (F + 2040) [C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 5 F))] ->
    ATOP + 4096 + 4096 <= SP -> SP <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L ->
    stk_shz0 psegsAUS mem SP 4096 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped mem (SP - 4096) 4096 ->
    a0 = Z_to_bv 64 F ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.afake_rng L RNG ->
    rng RNG (SP - 4096) 4096 ->
    evtF psegsAUS RNG (sfreeA_post AHEAPa L RNG st LB F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc mem SP)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (Z_to_bv 64 AddrAUS.f___asan_stack_free_5) fc None mem (seg_rom psegsAUS)).
  Proof.
    intros RNG L st LB ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc mem SP F
      ESP SPB HP MI FLG A1 A2 SZS MAPS EA0 R1 R2 R3.
    assert (US : bv_unsigned sp = SP) by (rewrite ESP; apply unsigned_lit; lia).
    eapply evtF_mono.
    - change psegsAUS with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs.
      change (Z_to_bv 64 AddrAUS.f___asan_stack_free_5)
        with (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameFreeOccA.A_STKFREE 5)).
      eapply (SFREE L RNG st LB mem ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                FR fc F);
        change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS;
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.SM_STK; rewrite ?US; try eassumption; try reflexivity.
      all: first [ (change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 5) with 2048;
                    replace (F + 2048 - 8) with (F + 2040) by lia; exact FLG)
                 | lia ].
    - intros ms' (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m3 & EMS & AG & GR & SZ & MI3 & HP3 & U3).
      exists u0, u1, u2, b0, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, m3.
      change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in SZ, MI3, U3.
      rewrite US in AG, SZ. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.SM_STK in AG, SZ.
      change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 5 / 8) with 256 in AG, U3.
      split; [rewrite EMS; reflexivity|].
      split.
      { pose proof (A_zallocA.agree_out_munch _ _ _ AG) as MU3. cbn [A_zallocA.fr_ivs stk_out app] in MU3.
        replace (SP - 4096 + 4096) with SP in MU3 by lia. exact MU3. }
      split; [apply wmono_grow; exact GR|].
      split; [exact MI3|]. split; [exact SZ|]. split; [exact HP3| exact U3].
  Qed.

  Hypothesis SMALLOC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 5.

  Lemma smallocA_spec : forall (RNG : footprint) (L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout)
      (st : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate) (LB : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (FR : bvmap 5 word) (fc : bv 32) (mem : word -> option byte) (SP n lo : Z),
    sp = Z_to_bv 64 SP -> 0 <= SP <= 2 ^ 47 ->
    AHEAPa L RNG st LB mem -> uar_on psegsAUS mem -> shbase_ok psegsAUS mem -> mem_inv psegsAUS mem ->
    ATOP + 4096 + 4096 <= SP -> SP <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L ->
    stk_shz0 psegsAUS mem SP 4096 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped mem (SP - 4096) 4096 ->
    0 < n <= 2048 -> a0 = Z_to_bv 64 n -> tp = Z_to_bv 64 RATP_A -> lo <= SP - 4096 ->
    rng RNG lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.afake_rng L RNG ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free L LB 5 ->
    evtF psegsAUS RNG
      (fun ms' => exists (Fr : Z) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (mem' : word -> option byte),
         ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 Fr) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                       t3' t4' t5' t6')
                  FR (ret_pc ra) fc None mem' (seg_rom psegsAUS)
         /\ munch [(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L,
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ);
                   (shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L),
                    shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L)
                    + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ / 8);
                   (SP - 4096, SP);
                   (shadow_of (SP - 4096), shadow_of (SP - 4096) + Z.of_nat (nshz (SP - 4096) 4096))] mem mem'
         /\ wmono psegsAUS mem mem' /\ mem_inv psegsAUS mem'
         /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fk_keep LB mem mem' /\ stk_shz0 psegsAUS mem' SP 4096
         /\ 0 < Fr /\ Fr mod 64 = 0 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk Fr (Fr + 2048)
         /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L <= Fr
         /\ Fr + 2048 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ
         /\ AHEAPa L RNG st (FKBo 5 Fr :: LB) mem' /\ shz0 psegsAUS mem' Fr 2048 /\ shw psegsAUS mem' Fr 2048
         /\ exists (j0 j1 j2 : word) (junk : list byte),
              rw_cells psegsAUS mem' Fr [C8 j0; C8 j1; C8 j2; CB 2016 junk;
                                      C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 5 Fr))])
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (Z_to_bv 64 AddrAUS.f___asan_stack_malloc_5) fc None mem (seg_rom psegsAUS)).
  Proof.
    intros RNG L st LB ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc mem
      SP n lo ESP SPB HP UAR SHB0 MI A1 A2 SZS MAPS N0 EA0 ETP LO1 R1 R2 R3 SMF.
    assert (US : bv_unsigned sp = SP) by (rewrite ESP; apply unsigned_lit; lia).
    eapply evtF_mono.
    - change psegsAUS with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs.
      change (Z_to_bv 64 AddrAUS.f___asan_stack_malloc_5)
        with (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.A_STKMALLOC 5)).
      eapply (SMALLOC L RNG st LB mem ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                FR fc n lo);
        change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS;
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.SM_STK; rewrite ?US; try eassumption; try reflexivity.
      all: first [ (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.stkm_class; lia)
                 | (change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 5) with 2048; lia)
                 | lia ].
    - intros ms' (Fr & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m3 & EMS & AG & FKK & GR & SZ & MI3
                  & F0 & F64 & FAB & FLO & FHI & HP3 & SZF & SWF & (j0 & j1 & j2 & junk & RW)).
      exists Fr, u0, u1, u2, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, m3.
      change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in SZ, MI3, SZF, SWF, RW.
      rewrite US in AG, SZ. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.SM_STK in AG, SZ.
      change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 5) with 2048 in FAB, FHI, SZF, SWF, RW.
      change (2048 - 32) with 2016 in RW.
      split; [rewrite EMS; reflexivity|].
      split.
      { pose proof (A_zallocA.agree_out_munch _ _ _ AG) as MU3.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_out in MU3. cbn [A_zallocA.fr_ivs stk_out app] in MU3.
        replace (SP - 4096 + 4096) with SP in MU3 by lia. exact MU3. }
      split; [apply wmono_grow; exact GR|].
      split; [exact MI3|]. split; [exact FKK|]. split; [exact SZ|].
      split; [exact F0|]. split; [exact F64|]. split; [exact FAB|]. split; [exact FLO|]. split; [exact FHI|].
      split; [exact HP3|]. split; [exact SZF|]. split; [exact SWF|].
      exists j0, j1, j2, junk. exact RW.
  Qed.
End KitX.
