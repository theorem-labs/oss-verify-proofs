(*            (shared C5               , rules                ):                                      ,                 11-15 text                                   (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values).
   PATHS (         ,               helper): the Both-package paths AU21e.LibA (Shadow, StepF) -> their placed r2 homes LibA (as the placed ASan twin                        <same name> Requires them).
   NAMES (         ): CkAImg.asegs -> AsanW.AImg.asegs (6x; the placed AU CkAImg re-exports the AU vocabulary's            instead of defining asegs,    ). *)
(* b1 (                ), seat of             ,             CrcA_zbloop on the both image; written by
                            with the state table of                  The round's stop is + 0x168 (the alignment
   check), its end + 0x56c (`bnez t2`), the loop's exit + 0x708. The two cursors are a1 and a3, the count is t2;
   s2 is free at a round's start and holds the crc table's address at its end. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrE21.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Arr Bytes ZBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks Require Import CkTables CkModel CkMathCrc CkWalk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA Require Import CkAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA Require Import CkATables. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA Require Import CkAShadow. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA Require Import CkAIface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA Require Import CkAKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AU21e.CkA Require Import CrcAGlue. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA Require Import CrcAMirror. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA Require Import CrcA_zkit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA Require Import CrcA_zbraid.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import StepF.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac acc_hint ::= crcz_acc_hint.

Section P.
  Variables (RNG : footprint)
            (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : amem) (lo A : Z) (bs : list Z).
  Hypothesis LOS : lo <= bv_unsigned sp - 144.
  Hypothesis KLO : KHIGH <= lo.
  Hypothesis CKSH : ck_sh m.
  Hypothesis BUF : ck_buf RNG m A bs.
  Hypothesis A1 : 1 <= A.
  Hypothesis ALO : A + Z.of_nat (length bs) <= lo \/
                   (bv_unsigned sp <= A /\ A + Z.of_nat (length bs) <= 2^47).
  Hypothesis RI : rng_aimg RNG.
  Hypothesis RISH : rng_aimg_sh RNG.
  Hypothesis RSTK : rng RNG lo (bv_unsigned sp - lo).

  Notation SP := (bv_unsigned sp).
  Notation LEN := (Z.of_nat (length bs)).

  Section L.
    Variables (v0 w12 w22 : word) (i0 : Z).
    Hypothesis Hi0 : 0 <= i0 <= LEN.
    Notation INVB mm v24 v32 := (crcz_invb ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 SP lo A bs v0 (Z_to_bv 64 AddrAU.d_crc_table) (Z_to_bv 64 0) v24 v32 m mm).

    (* one round: the six segments in a row *)
    Definition biter_post (ib cnt x0 x1 x2 x3 x4 : Z) : machine_state -> Prop := fun ms' => exists (mm3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA.CkAIface.amem) (w24 w32 : word) (q_ra q_t0 q_t1 q_s0 q_s1 q_a0 q_a4 q_s7 q_s8 q_s9 q_s10 q_s11 q_t3 q_t5 q_t6 : word),
      ms' = (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR q_ra (Z_to_bv 64 (SP + -144)) gp tp q_t0 q_t1 (Z_to_bv 64 (cnt + -1)) q_s0 q_s1 q_a0 (Z_to_bv 64 (A + ib + 20)) w12 (Z_to_bv 64 (A + ib + 20)) q_a4 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA.CrcAMirror.dLaneM (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA.CrcAMirror.dY0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA.CrcAMirror.wdp bs ib) x0))) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA.CrcAMirror.dLaneM (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA.CrcAMirror.dY0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA.CrcAMirror.wdp bs (ib + 16)) x4))) (Z_to_bv 64 2147450880) (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_crc_table) (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_crc_braid_table) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA.CrcAMirror.dLaneM (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA.CrcAMirror.dY0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA.CrcAMirror.wdp bs (ib + 8)) x2))) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA.CrcAMirror.dLaneM (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA.CrcAMirror.dY0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA.CrcAMirror.wdp bs (ib + 4)) x1))) w22 q_s7 q_s8 q_s9 q_s10 q_s11 q_t3 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA.CrcAMirror.dLaneM (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA.CrcAMirror.dY0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA.CrcAMirror.wdp bs (ib + 12)) x3))) q_t5 q_t6) F (Z_to_bv 64 (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_crc32_z + 0x56c))) fc None mm3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs))
      /\ INVB mm3 w24 w32.

    Lemma braid_iter : forall (mm : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA.CkAIface.amem) (v24 v32 : word) (ib cnt x0 x1 x2 x3 x4 : Z) (p_ra p_t0 p_t1 p_s0 p_s1 p_a0 p_a4 p_s2 p_s7 p_s8 p_s9 p_s10 p_s11 p_t3 p_t5 p_t6 : word),
      INVB mm v24 v32 -> 0 <= ib -> ib + 20 <= LEN -> (A + ib) mod 4 = 0 -> 1 <= cnt < 2^64 ->
      0 <= x0 < 2^64 -> 0 <= x1 < 2^64 -> 0 <= x2 < 2^64 -> 0 <= x3 < 2^64 -> 0 <= x4 < 2^64 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs RNG (biter_post ib cnt x0 x1 x2 x3 x4)
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR p_ra (Z_to_bv 64 (SP + -144)) gp tp p_t0 p_t1 (Z_to_bv 64 (cnt)) p_s0 p_s1 p_a0 (Z_to_bv 64 (A + ib)) w12 (Z_to_bv 64 (A + ib)) p_a4 (Z_to_bv 64 (x0)) (Z_to_bv 64 (x4)) (Z_to_bv 64 2147450880) p_s2 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_crc_braid_table) (Z_to_bv 64 (x2)) (Z_to_bv 64 (x1)) w22 p_s7 p_s8 p_s9 p_s10 p_s11 p_t3 (Z_to_bv 64 (x3)) p_t5 p_t6) F (Z_to_bv 64 (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_crc32_z + 0x168))) fc None mm (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs)).
    Proof.
      intros mm v24 v32 ib cnt x0 x1 x2 x3 x4 p_ra p_t0 p_t1 p_s0 p_s1 p_a0 p_a4 p_s2 p_s7 p_s8 p_s9 p_s10 p_s11 p_t3 p_t5 p_t6 HINV Hib Hl Hal Rc R0 R1 R2 R3 R4.
      pose proof BUF as (_ & BF & _).
      pose proof (dY0_range (wdp bs ib) x0 R0) as DY0. pose proof (dY0_range (wdp bs (ib + 4)) x1 R1) as DY1.
      pose proof (dY0_range (wdp bs (ib + 8)) x2 R2) as DY2. pose proof (dY0_range (wdp bs (ib + 12)) x3 R3) as DY3.
      pose proof (dY0_range (wdp bs (ib + 16)) x4 R4) as DY4.
      eapply evtF_cut; [eapply (bseg1 RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs); eassumption|].
      cbv beta. intros ms1 P1. unfold bseg1_post in P1. destruct_exs P1. subst ms1.
      eapply evtF_cut; [eapply (bseg2 RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs); eassumption|].
      cbv beta. intros ms2 P2. unfold bseg2_post in P2. destruct_exs P2. subst ms2.
      eapply evtF_cut; [eapply (bseg3 RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs); eassumption|].
      cbv beta. intros ms3 P3. unfold bseg3_post in P3. destruct_exs P3. subst ms3.
      eapply evtF_cut; [eapply (bseg4 RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs); eassumption|].
      cbv beta. intros ms4 P4. unfold bseg4_post in P4. destruct_exs P4. destruct P4 as [-> HINV3].
      eapply evtF_cut; [eapply (bseg5 RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs); eassumption|].
      cbv beta. intros ms5 P5. unfold bseg5_post in P5. destruct_exs P5. subst ms5.
      eapply evtF_cut; [eapply (bseg6 RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs); eassumption|].
      cbv beta. intros ms6 P6. unfold bseg6_post in P6. destruct_exs P6. subst ms6.
      apply evtF_done. unfold biter_post. do 18 eexists. split; [reflexivity| exact HINV3].
    Qed.

    (* the loop: at its exit (+ 0x708) the five lanes are the braid state after nb rounds *)
    Definition bloop_post (c nb : Z) : machine_state -> Prop := fun ms' => exists (mm3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA.CkAIface.amem) (w24 w32 : word) (X0 X1 X2 X3 X4 : Z) (q_ra q_t0 q_t1 q_t2 q_s0 q_s1 q_a0 q_a1 q_a3 q_a4 q_s7 q_s8 q_s9 q_s10 q_s11 q_t3 q_t5 q_t6 : word),
      ms' = (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR q_ra (Z_to_bv 64 (SP + -144)) gp tp q_t0 q_t1 q_t2 q_s0 q_s1 q_a0 q_a1 w12 q_a3 q_a4 (Z_to_bv 64 (X0)) (Z_to_bv 64 (X4)) (Z_to_bv 64 2147450880) (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_crc_table) (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_crc_braid_table) (Z_to_bv 64 (X2)) (Z_to_bv 64 (X1)) w22 q_s7 q_s8 q_s9 q_s10 q_s11 q_t3 (Z_to_bv 64 (X3)) q_t5 q_t6) F (Z_to_bv 64 (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_crc32_z + 0x708))) fc None mm3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs))
      /\ INVB mm3 w24 w32
      /\ (0 <= X0 < 2^64 /\ 0 <= X1 < 2^64 /\ 0 <= X2 < 2^64 /\ 0 <= X3 < 2^64 /\ 0 <= X4 < 2^64)
      /\ [X0 mod 2^32; X1 mod 2^32; X2 mod 2^32; X3 mod 2^32; X4 mod 2^32]
           = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks.CkModel.braid_state [c; 0; 0; 0; 0] (Z.to_nat nb) (skipn (Z.to_nat i0) bs).

    Lemma braid_loop : forall (k : nat) (c nb : Z) (mm : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA.CkAIface.amem) (v24 v32 : word) (t ib cnt x0 x1 x2 x3 x4 : Z) (p_ra p_t0 p_t1 p_s0 p_s1 p_a0 p_a4 p_s2 p_s7 p_s8 p_s9 p_s10 p_s11 p_t3 p_t5 p_t6 : word),
      INVB mm v24 v32 -> ib = i0 + 20 * t -> cnt = nb - t -> Z.of_nat (S k) = nb - t -> 0 <= t -> i0 + 20 * nb + 20 <= LEN -> (A + i0) mod 4 = 0 ->
      0 <= x0 < 2^64 -> 0 <= x1 < 2^64 -> 0 <= x2 < 2^64 -> 0 <= x3 < 2^64 -> 0 <= x4 < 2^64 ->
      [x0 mod 2^32; x1 mod 2^32; x2 mod 2^32; x3 mod 2^32; x4 mod 2^32]
        = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks.CkModel.braid_state [c; 0; 0; 0; 0] (Z.to_nat t) (skipn (Z.to_nat i0) bs) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs RNG (bloop_post c nb)
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR p_ra (Z_to_bv 64 (SP + -144)) gp tp p_t0 p_t1 (Z_to_bv 64 (cnt)) p_s0 p_s1 p_a0 (Z_to_bv 64 (A + ib)) w12 (Z_to_bv 64 (A + ib)) p_a4 (Z_to_bv 64 (x0)) (Z_to_bv 64 (x4)) (Z_to_bv 64 2147450880) p_s2 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_crc_braid_table) (Z_to_bv 64 (x2)) (Z_to_bv 64 (x1)) w22 p_s7 p_s8 p_s9 p_s10 p_s11 p_t3 (Z_to_bv 64 (x3)) p_t5 p_t6) F (Z_to_bv 64 (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_crc32_z + 0x168))) fc None mm (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs)).
    Proof.
      induction k as [|k IH]; intros c nb mm v24 v32 t ib cnt x0 x1 x2 x3 x4 p_ra p_t0 p_t1 p_s0 p_s1 p_a0 p_a4 p_s2 p_s7 p_s8 p_s9 p_s10 p_s11 p_t3 p_t5 p_t6 HINV Eib Ecnt Hk Ht Hl Hal R0 R1 R2 R3 R4 EL; subst ib cnt.
      (*                the one-sentence chain over both cases cut into all: sentences (proof only; the placed ASan twin's
                       split, same tactics in the same order) *)
      all: pose proof BUF as (_ & BF & _); pose proof KLO as KLO'; unfold KHIGH in KLO'; pose_sp_range sp.
      all: pose proof (braid_lanes_step c bs i0 t x0 x1 x2 x3 x4 BF ltac:(lia) Ht ltac:(lia) EL) as EL'.
      1: (eapply evtF_cut; [eapply (braid_iter mm v24 v32 (i0 + 20 * t) (nb - t) x0 x1 x2 x3 x4); first [eassumption | lia | (Z.div_mod_to_equations; lia)]|]).
      2: (eapply evtF_cut; [eapply (braid_iter mm v24 v32 (i0 + 20 * t) (nb - t) x0 x1 x2 x3 x4); first [eassumption | lia | (Z.div_mod_to_equations; lia)]|]).
      all: cbv beta; intros ms1 P1; unfold biter_post in P1; destruct_exs P1; destruct P1 as [-> HINV3].
      all: zstep.
      all: if_cases K; zify_cond K.
      - exfalso. lia.
      - zstep. apply evtF_done. unfold bloop_post. eexists. eexists. eexists.
        eexists (dLaneM (dY0 (wdp bs (i0 + 20 * t)) x0)), (dLaneM (dY0 (wdp bs (i0 + 20 * t + 4)) x1)), (dLaneM (dY0 (wdp bs (i0 + 20 * t + 8)) x2)),
                (dLaneM (dY0 (wdp bs (i0 + 20 * t + 12)) x3)), (dLaneM (dY0 (wdp bs (i0 + 20 * t + 16)) x4)).
        do 18 eexists. split; [reflexivity|]. split; [exact HINV3|].
        split; [repeat split; apply dLaneM_range|].
        replace nb with (t + 1) by lia. exact EL'.
      - setreg 11 (Z_to_bv 64 (A + (i0 + 20 * (t + 1)))) ltac:(f_equal; lia).
        setreg 13 (Z_to_bv 64 (A + (i0 + 20 * (t + 1)))) ltac:(f_equal; lia).
        setreg 7 (Z_to_bv 64 (nb - (t + 1))) ltac:(f_equal; lia).
        eapply (IH c nb _ _ _ (t + 1) (i0 + 20 * (t + 1)) (nb - (t + 1))); first [exact HINV3 | exact EL' | apply dLaneM_range | reflexivity | lia].
      - exfalso. lia.
    Qed.
  End L.
End P.
