(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac ITree Nodes Decode SysStep MonadX.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import STRW_tac Startup_kit Stdio_pure DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import SysState SysStateFacts SysStateBody.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import TrampSysStmt SysCellsP SysWalkP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a RtCellsA Callee6a CalleeIF6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA A_zallocA A_hclearA A_u32 A_aefXF A_imemsetXF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import TrampSysStmt2SAU TrampSysStmt3SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import WriteKitP ReadKitP F_tramp_sysm_get.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import StrwF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem InitMem Bytes.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Lemma wk_shz_sub : forall (m : word -> option byte) P len P' len',
  0 <= P -> P <= P' -> 0 < len' -> P' + len' <= P + len -> P + len <= 2 ^ 60 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz psegsAUS m P len -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz psegsAUS m P' len'.
Proof.
  intros m P len P' len' HP HPP HL' HE HT (r & LOK & U).
  assert (HL : 0 < len) by lia.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz_pos P len HP HL) as NP.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz_pos P' len' ltac:(lia) HL') as NP'.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz_bytes, u8ro, bytes_at, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz in U, NP, NP'.
  rewrite !Z.shiftr_div_pow2 in U, NP, NP' by lia. change (2 ^ 3) with 8 in U, NP, NP'.
  rewrite <- Nat.sub_1_r in U. rewrite length_app, repeat_length in U. cbn [length] in U.
  destruct U as (H0 & H1 & H).
  destruct (Z.eq_dec ((P' + len' - 1) / 8) ((P + len - 1) / 8)) as [E | NE].
  - exists r. split.
    + unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz_last_ok in LOK |- *.
      destruct LOK as [R0 | (R1 & R2)]; [left; exact R0 | right; split; [exact R1 |]].
      clear - E R2 HE HL' HP HPP. lia.
    + unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz_bytes, u8ro, bytes_at, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      rewrite <- Nat.sub_1_r. rewrite length_app, repeat_length. cbn [length].
      split; [lia |]. split; [lia |].
      intros i Hi.
      assert (Jl : (Z.to_nat (P' / 8 - P / 8 + Z.of_nat i) < Z.to_nat ((P + len - 1) / 8 - P / 8 + 1) - 1 + 1)%nat) by lia.
      pose proof (H (Z.to_nat (P' / 8 - P / 8 + Z.of_nat i)) Jl) as Hj. rewrite Z2Nat.id in Hj by lia.
      replace (P' / 8 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB + Z.of_nat i)
        with (P / 8 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB + (P' / 8 - P / 8 + Z.of_nat i)) by lia.
      rewrite Hj.
      destruct (Nat.lt_ge_cases i (Z.to_nat ((P' + len' - 1) / 8 - P' / 8 + 1) - 1)) as [Lt | Ge].
      * rewrite !nth_error_app1 by (rewrite repeat_length; lia).
        rewrite !nth_error_repeat by lia. reflexivity.
      * rewrite !nth_error_app2 by (rewrite repeat_length; lia).
        rewrite !repeat_length.
        replace (Z.to_nat (P' / 8 - P / 8 + Z.of_nat i) - (Z.to_nat ((P + len - 1) / 8 - P / 8 + 1) - 1))%nat
          with 0%nat by lia.
        replace (i - (Z.to_nat ((P' + len' - 1) / 8 - P' / 8 + 1) - 1))%nat with 0%nat by lia.
        reflexivity.
  - exists 0. split; [left; reflexivity |].
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz_bytes_zero by lia.
    unfold u8ro, bytes_at, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz.
    rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    rewrite repeat_length.
    split; [lia |]. split; [lia |].
    intros i Hi.
    assert (Jl : (Z.to_nat (P' / 8 - P / 8 + Z.of_nat i) < Z.to_nat ((P + len - 1) / 8 - P / 8 + 1) - 1 + 1)%nat) by lia.
    pose proof (H (Z.to_nat (P' / 8 - P / 8 + Z.of_nat i)) Jl) as Hj. rewrite Z2Nat.id in Hj by lia.
    replace (P' / 8 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB + Z.of_nat i)
      with (P / 8 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB + (P' / 8 - P / 8 + Z.of_nat i)) by lia.
    rewrite Hj.
    rewrite nth_error_app1 by (rewrite repeat_length; lia).
    rewrite !nth_error_repeat by lia. reflexivity.
Qed.

 
Lemma wk_shz_munch : forall W (m m' : word -> option byte) P len, 0 <= P -> 0 < len ->
  (forall x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of P <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of P + Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz P len) ->
             outside W x) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz psegsAUS m P len -> munch W m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz psegsAUS m' P len.
Proof.
  intros W m m' P len HP HL OUT (r & LOK & U) MU. exists r. split; [exact LOK |].
  unfold u8ro in U |- *. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.bytes_at_munch psegsAUS W m m'); [exact U | exact MU |].
  intros i Hi. apply OUT.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz_bytes in Hi. rewrite <- Nat.sub_1_r in Hi.
  rewrite length_app, repeat_length in Hi. cbn [length] in Hi.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz_pos P len HP HL) as NP. lia.
Qed.

 
Lemma wk_asan_win_sub : forall (m : word -> option byte) P n P' n',
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m P n -> P <= P' -> 0 <= n' -> P' + n' <= P + n ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m P' n'.
Proof.
  intros m P n P' n' (AR & NB & RLO & RHI & A1 & A2 & A3 & A4 & SW) H1 H2 H3.
  split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng in *; lia|]. split; [lia|].
  exists RLO, RHI. split; [exact A1|]. split; [exact A2|]. split; [lia|]. split; [lia| exact SW].
Qed.

 
Lemma wk_win_shad_rng_sub : forall (RNG : footprint) P n P' n',
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG P n -> 0 <= P -> P <= P' -> 0 <= n' -> P' + n' <= P + n ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG P' n'.
Proof.
  intros RNG P n P' n' H HP H1 H2 H3. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng in *.
  eapply rng_sub; [exact H | |];
    rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.shad_div; Z.div_mod_to_equations; lia.
Qed.



Lemma wk_win_shadow : forall B L SP, 0 < L -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng B L ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO <= SP - 4096 -> SP <= 2 ^ 47 -> SP mod 16 = 0 -> (B + L <= SP - 4096 \/ SP <= B) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of B
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of B + Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz B L) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO
  /\ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of B + Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz B L) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (SP - 4096)
      \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (SP - 4096) + Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz (SP - 4096) 4096) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of B).
Proof.
  intros B L SP HL AM HML S47 S16 AP.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng in AM.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in *.
  rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite !Z2Nat.id by (Z.div_mod_to_equations; lia).
  repeat split; Z.div_mod_to_equations; lia.
Qed.

Section WkA.
Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
Variable RNG : footprint.
Hypothesis RIMG : rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo).

 
Lemma memcpy_ZnAS : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (D Sr n lo SP : Z) (src junk : list byte),
  0 <= D -> D + n < 2 ^ 64 -> 0 <= Sr -> Sr + n < 2 ^ 64 -> 0 < n ->
  bytes_at psegsAUS m Sr src -> length src = Z.to_nat n -> rw_cells psegsAUS m D [CB (Z.to_nat n) junk] ->
  (Sr + n <= D \/ D + n <= Sr) -> mem_inv psegsAUS m ->
  sp = Z_to_bv 64 SP -> stk psegsAUS m lo SP -> AddrAUS.img_hi <= lo ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO <= SP - 4096 -> SP <= 2 ^ 47 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 psegsAUS m SP 4096 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m (SP - 4096) 4096 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots m ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz psegsAUS m Sr n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz psegsAUS m D n ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m Sr n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m D n ->
  (D + n <= SP - 4096 \/ SP <= D) -> (Sr + n <= SP - 4096 \/ SP <= Sr) ->
  rng RNG (SP - 4096) 4096 -> rng RNG Sr n -> rng RNG D n ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG Sr n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG D n ->
  (forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : word -> option byte),
     munch [(D, D + n); (SP - 4096, SP);
            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (SP - 4096),
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (SP - 4096) + Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz (SP - 4096) 4096))] m m' ->
     wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
     rw_cells psegsAUS m' D [CB (Z.to_nat n) src] -> bytes_at psegsAUS m' Sr src ->
     stk psegsAUS m' lo SP -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 psegsAUS m' SP 4096 ->
     evtF psegsAUS RNG Q (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 D) a1' a2' a3' a4' a5' a6' a7'
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           F (ret_pc ra) fc None m' (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 Sr) (Z_to_bv 64 n) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.A6A_IMEMCPY_TR) fc None m (seg_rom psegsAUS)).
Proof.
  intros until junk. intros D0 DH S0 SH N0 SRC LEN DST SEP MI -> ST IHI HML S47 SZK MAPS RT RTI SZS SZD AWS AWD
    DSTK SSTK RSTK RNS RND WSS WSD K.
  eapply evtF_cut.
  { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_aefXF.imemcpyA_spec RNG ra (Z_to_bv 64 SP) gp tp t0 t1 t2 s0 s1 _ _ _ a3 a4 a5 a6 a7
              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo SP D Sr (Z.to_nat n) src junk);
      rewrite ?Z2Nat.id by lia;
      first [ reflexivity | eassumption | (clear - SEP; lia) | lia ]. }
  cbv beta. intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' &
                         E & MU & WM & MI' & DC & SZK' & ST').
  subst ms'. rewrite ?Z2Nat.id in MU by lia.
   
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in HML.
  lazymatch type of MU with munch [_; _; (?SLO, ?SHI)] _ _ =>
    assert (SHIV : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB <= SLO /\ SHI <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO)
      by (clear - HML S47;
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO;
          rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
          rewrite !Z2Nat.id by (Z.div_mod_to_equations; lia);
          split; Z.div_mod_to_equations; lia)
  end.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in SHIV.
  pose proof (proj1 AWS) as ARS.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in ARS.
  eapply K; [exact MU | exact WM | exact MI' | exact DC | | exact ST' | exact SZK'].
  refine (bytes_at_magree psegsAUS _ m m' _ _ (magree_of_munch psegsAUS _ m m' MU WM) SRC _).
  intros x Hx. rewrite LEN, Z2Nat.id in Hx by lia.
  cbn [outside]. repeat split; try exact I; clear - Hx SEP SSTK SHIV ARS N0; lia.
Qed.

 
Definition wk_win (m : word -> option byte) (B L : Z) : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz psegsAUS m B L /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m B L
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG B L /\ rng RNG B L.



Definition wk_icpt (m : word -> option byte) (SP lo : Z) : Prop :=
  stk psegsAUS m lo SP /\ AddrAUS.img_hi <= lo /\ lo <= SP - 4096 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO <= SP - 4096 /\ SP <= 2 ^ 47
  /\ SP mod 16 = 0 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 psegsAUS m SP 4096 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots m /\ rng RNG (SP - 4096) 4096.



Lemma memcpy_ZnA2 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (D Sr n lo SP : Z) (src junk : list byte),
  0 <= D -> D + n < 2 ^ 64 -> 0 <= Sr -> Sr + n < 2 ^ 64 -> 0 < n ->
  bytes_at psegsAUS m Sr src -> length src = Z.to_nat n -> rw_cells psegsAUS m D [CB (Z.to_nat n) junk] ->
  (Sr + n <= D \/ D + n <= Sr) -> mem_inv psegsAUS m ->
  sp = Z_to_bv 64 SP -> wk_icpt m SP lo -> wk_win m Sr n -> wk_win m D n ->
  (D + n <= SP - 4096 \/ SP <= D) -> (Sr + n <= SP - 4096 \/ SP <= Sr) ->
  buf_rt_apartA D n ->
  (forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : word -> option byte),
     munch [(D, D + n); (SP - 4096, SP);
            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (SP - 4096),
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (SP - 4096) + Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz (SP - 4096) 4096))] m m' ->
     wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
     rw_cells psegsAUS m' D [CB (Z.to_nat n) src] -> bytes_at psegsAUS m' Sr src ->
     wk_icpt m' SP lo -> wk_win m' Sr n -> wk_win m' D n ->
     evtF psegsAUS RNG Q (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 D) a1' a2' a3' a4' a5' a6' a7'
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           F (ret_pc ra) fc None m' (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 Sr) (Z_to_bv 64 n) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.A6A_IMEMCPY_TR) fc None m (seg_rom psegsAUS)).
Proof.
  intros until junk. intros D0 DH S0 SH N0 SRC LEN DST SEP MI SPE ICP WS WD DSTK SSTK RTAP K.
  destruct ICP as (ST & IHI & LO & HML & S47 & S16 & SZK & RT & RTI & RSTK).
  destruct WS as (SZS & AWS & WSS & RNS). destruct WD as (SZD & AWD & WSD & RND).
  assert (MAPS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m (SP - 4096) 4096)
    by (eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.stk_mapped m lo SP); [exact ST | exact IHI | lia | lia]).
  eapply (memcpy_ZnAS Q m F fc ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
            D Sr n lo SP src junk D0 DH S0 SH N0 SRC LEN DST SEP MI SPE ST IHI HML S47 SZK MAPS RT RTI SZS SZD AWS AWD
            DSTK SSTK RSTK RNS RND WSS WSD).
  intros t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m' MU WM MI' DC SB ST' SZK'.
   
  assert (ARSn : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng Sr n)
    by (pose proof (proj1 AWS) as X; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng in X |- *; clear - X N0; lia).
  assert (ARDn : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng D n)
    by (pose proof (proj1 AWD) as X; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng in X |- *; clear - X N0; lia).
  pose proof (wk_win_shadow Sr n SP N0 ARSn HML S47 S16 SSTK) as (BS1 & BS2 & BS3).
  pose proof (wk_win_shadow D n SP N0 ARDn HML S47 S16 DSTK) as (BD1 & BD2 & BD3).
  pose proof (proj1 AWS) as ARS. pose proof (proj1 AWD) as ARD. pose proof HML as HMLu.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng in ARS, ARD.
  lazymatch type of MU with munch [_; _; (?SLO, ?SHI)] _ _ =>
    assert (SHIV : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB <= SLO /\ SHI <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO)
      by (clear - HML S47;
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in *;
          rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
          rewrite !Z2Nat.id by (Z.div_mod_to_equations; lia);
          split; Z.div_mod_to_equations; lia)
  end.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in SHIV, HMLu, ARS, ARD, BS1, BS2, BD1, BD2.
  destruct RTAP as [RZ | (RP & RS1 & RS2 & RS3)]; [exfalso; clear - RZ N0; lia |].
  assert (RT' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m')
    by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hclearA.rt_cellsA_munch; [exact RT | exact MU | exact WM |];
        intros x Hx; cbn [outside]; split; [pose proof (RP x Hx) as RPx; clear - RPx; lia |];
        repeat split; try exact I; clear - Hx HMLu SHIV; lia).
  pose proof (magree_of_munch psegsAUS _ m m' MU WM) as MG.
  pose proof RTI as RTI1. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots in RTI1.
  change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in RTI1. destruct RTI1 as (RI1 & RI2 & RI3).
  pose proof (rw_cells_magree psegsAUS _ m m' _ _ MG RI1) as RK1.
  specialize (RK1 ltac:(intros x Hx; cbn [cells_size csize Nat.add] in Hx; cbn [outside]; repeat split; try exact I;
                        clear - Hx RS1 HMLu SHIV; lia)).
  pose proof (rw_cells_magree psegsAUS _ m m' _ _ MG RI2) as RK2.
  specialize (RK2 ltac:(intros x Hx; cbn [cells_size csize Nat.add] in Hx; cbn [outside]; repeat split; try exact I;
                        clear - Hx RS2 HMLu SHIV; lia)).
  pose proof (rw_cells_magree psegsAUS _ m m' _ _ MG RI3) as RK3.
  specialize (RK3 ltac:(intros x Hx; cbn [cells_size csize Nat.add] in Hx; cbn [outside]; repeat split; try exact I;
                        clear - Hx RS3 HMLu SHIV; lia)).
  assert (RTI' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots m')
    by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots; change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS;
        exact (conj RK1 (conj RK2 RK3))).
  assert (SZS' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz psegsAUS m' Sr n)
    by (lazymatch type of MU with munch ?W _ _ => eapply (wk_shz_munch W m m' Sr n) end;
        [lia | lia | | exact SZS | exact MU];
        intros x Hx; cbn [outside]; repeat split; try exact I; clear - Hx BS1 BS2 BS3 ARD HMLu; lia).
  assert (SZD' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz psegsAUS m' D n)
    by (lazymatch type of MU with munch ?W _ _ => eapply (wk_shz_munch W m m' D n) end;
        [lia | lia | | exact SZD | exact MU];
        intros x Hx; cbn [outside]; repeat split; try exact I; clear - Hx BD1 BD2 BD3 ARD HMLu; lia).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_aefXF.asan_win_wmonoX m m' _ _ AWS WM) as AWS'.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_aefXF.asan_win_wmonoX m m' _ _ AWD WM) as AWD'.
  eapply K; [exact MU | exact WM | exact MI' | exact DC | exact SB
            | exact (conj ST' (conj IHI (conj LO (conj HML (conj S47 (conj S16 (conj SZK' (conj RT' (conj RTI' RSTK)))))))))
            | exact (conj SZS' (conj AWS' (conj WSS RNS))) | exact (conj SZD' (conj AWD' (conj WSD RND)))].
Qed.

Local Notation PT := (PLAN_TAB AddrAUS.d_fabsent).
Local Notation SE := (SYS_END AddrAUS.d_fabsent).

 
Local Ltac wk_num_in H :=
  repeat match type of H with context [?c] =>
    is_const c; let t := type of c in constr_eq t Z; let v := eval cbv in c in progress change c with v in H end.
Local Ltac wk_num :=
  repeat match goal with |- context [?c] =>
    is_const c; let t := type of c in constr_eq t Z; let v := eval cbv in c in progress change c with v end.

 
Lemma wk_win_sub : forall (m : word -> option byte) B L B' L',
  wk_win m B L -> 0 <= B -> B <= B' -> 0 < L' -> B' + L' <= B + L -> B + L <= 2 ^ 60 -> wk_win m B' L'.
Proof.
  intros m B L B' L' (SZ & AW & WS & RN) HB H1 H2 H3 HT.
  split; [exact (wk_shz_sub m B L B' L' HB H1 H2 H3 HT SZ) |].
  split; [exact (wk_asan_win_sub m B L B' L' AW H1 ltac:(lia) H3) |].
  split; [exact (wk_win_shad_rng_sub RNG B L B' L' WS HB H1 ltac:(lia) H3) |].
  eapply rng_sub; [exact RN | lia | lia].
Qed.

 
Definition wk_cwin (X : Z) : list (Z * Z) :=
  [(X - 4096, X);
   (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (X - 4096),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (X - 4096) + Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz (X - 4096) 4096))].

 
Lemma wk_amem_outside : forall SP B L x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng B L ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO <= SP - 4096 -> SP <= 2 ^ 47 -> (B + L <= SP - 4096 \/ SP <= B) -> B <= x < B + L ->
  outside (wk_cwin SP) x.
Proof.
  intros SP B L x AM HML S47 AP Hx.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in HML.
  assert (SHIV : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (SP - 4096)
                 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (SP - 4096) + Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz (SP - 4096) 4096)
                    <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO)
    by (clear - HML S47;
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO;
        rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        rewrite !Z2Nat.id by (Z.div_mod_to_equations; lia);
        split; Z.div_mod_to_equations; lia).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng in AM. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in AM, SHIV.
  unfold wk_cwin. cbn [outside]. repeat split; try exact I; clear - AM SHIV HML AP Hx; lia.
Qed.



Lemma wk_win_keep : forall (m m' : word -> option byte) B L D n SP,
  wk_win m B L -> 0 < L -> 0 < n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng D n ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO <= SP - 4096 -> SP <= 2 ^ 47 -> SP mod 16 = 0 -> (B + L <= SP - 4096 \/ SP <= B) ->
  munch ((D, D + n) :: wk_cwin SP) m m' -> wmono psegsAUS m m' -> wk_win m' B L.
Proof.
  intros m m' B L D n SP (SZ & AW & WS & RN) HL HN ARD HML S47 S16 AP MU WM.
  assert (ARB : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng B L)
    by (pose proof (proj1 AW) as X; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng in X |- *; clear - X HL; lia).
  pose proof (wk_win_shadow B L SP HL ARB HML S47 S16 AP) as (B1 & B2 & B3).
  pose proof (proj1 AW) as ARB8. pose proof HML as HMLu.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng in ARD, ARB8.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in ARD, ARB8, HMLu, B1, B2.
  split; [| split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_aefXF.asan_win_wmonoX m m' _ _ AW WM) | exact (conj WS RN)]].
  unfold wk_cwin in MU.
  lazymatch type of MU with munch ?W _ _ => eapply (wk_shz_munch W m m' B L) end;
    [clear - ARB8; lia | exact HL | | exact SZ | exact MU].
  intros x Hx; cbn [outside]; repeat split; try exact I; clear - Hx B1 B2 B3 ARD HMLu; lia.
Qed.

 
Lemma wk_stat_rt_apart : forall D n, 0 < n -> PT <= D -> D + n <= SE -> buf_rt_apartA D n.
Proof.
  intros D n HN D1 D2. unfold PLAN_TAB in D1. unfold SYS_END in D2. wk_num_in D1. wk_num_in D2.
  right. split; [| split; [| split]].
  - intros x Hx. unfold rt_pagesA in Hx. wk_num_in Hx. clear - Hx HN D1 D2. lia.
  - wk_num. clear - HN D1 D2. lia.
  - wk_num. clear - HN D1 D2. lia.
  - wk_num. clear - HN D1 D2. lia.
Qed.

 
Lemma wk_sink_stat : PT <= AddrAUS.d_sink /\ AddrAUS.d_sink + 4096 <= SE.
Proof. unfold PLAN_TAB, SYS_END. wk_num. lia. Qed.



Definition wk_ctx (FR : Z) (m : word -> option byte) (sp tp : word) (lo : Z) : Prop :=
  wk_icpt m (bv_unsigned sp - FR) lo
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 psegsAUS m (bv_unsigned sp) (FR + 4096)
  /\ bv_unsigned sp <= 2 ^ 47
  /\ wk_win m PT (SE - PT)
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng (errno_addr tp) 4.

 
Lemma wk_frame_shadow : forall X FR i, 0 < FR -> FR mod 16 = 0 -> X mod 16 = 0 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO <= X - 4096 -> X + FR <= 2 ^ 47 ->
  (i < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz X FR)%nat ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of X + Z.of_nat i < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (X - 4096) + Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz (X - 4096) 4096)
     <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of X + Z.of_nat i.
Proof.
  intros X FR i HFR FR16 X16 HML HT Hi.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in *.
  rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
  repeat split; Z.div_mod_to_equations; lia.
Qed.

 
Lemma wk_ctx_call : forall FR (m m' : word -> option byte) (sp tp : word) lo D n,
  wk_ctx FR m sp tp lo -> 0 < FR -> FR mod 16 = 0 -> 0 < n -> PT <= D -> D + n <= SE ->
  (SE <= bv_unsigned sp - (FR + 4096) \/ bv_unsigned sp <= PT) ->
  munch ((D, D + n) :: wk_cwin (bv_unsigned sp - FR)) m m' -> wmono psegsAUS m m' ->
  wk_icpt m' (bv_unsigned sp - FR) lo -> wk_ctx FR m' sp tp lo.
Proof.
  intros FR m m' sp tp lo D n (ICP & SZF & S47E & WST & AME) HFR FR16 HN D1 D2 SEP MU WM ICP'.
  pose proof ICP as (_ & _ & _ & HML & S47 & S16 & _).
  pose proof ICP' as (_ & _ & _ & _ & _ & _ & SZK' & _).
  pose proof (proj1 (proj1 (proj2 WST))) as ARS.
  assert (ARD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng D n)
    by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng in ARS |- *; clear - ARS HN D1 D2; lia).
  assert (L0 : 0 < SE - PT) by (clear - HN D1 D2; lia).
  split; [exact ICP' |]. split; [| split; [exact S47E | split; [| exact AME]]].
  2: { eapply (wk_win_keep m m' PT (SE - PT) D n (bv_unsigned sp - FR) WST L0 HN ARD HML S47 S16);
         [clear - SEP HFR; lia | exact MU | exact WM]. }
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 in SZF, SZK' |- *.
  pose proof HML as HMLu. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in HMLu.
  assert (FRS0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 psegsAUS m (bv_unsigned sp - FR) FR)
    by (eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub psegsAUS m (bv_unsigned sp - (FR + 4096)) (FR + 4096));
        [ | | | | | exact SZF]; clear - HMLu S47E HFR; lia).
  assert (FRSH : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 psegsAUS m' (bv_unsigned sp - FR) FR).
  { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0, u8ro in FRS0 |- *.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.bytes_at_munch; [exact FRS0 | exact MU |].
    intros i Hi. rewrite repeat_length in Hi.
    pose proof (wk_frame_shadow (bv_unsigned sp - FR) FR i HFR FR16 S16 HML ltac:(clear - S47E; lia) Hi) as (F1 & F2).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng in ARS. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in F1, ARS.
    unfold wk_cwin. cbn [outside]. repeat split; try exact I; clear - F1 F2 ARS HMLu D1 D2 HN; lia. }
  replace (bv_unsigned sp - (FR + 4096)) with (bv_unsigned sp - FR - 4096) by lia.
  replace (FR + 4096) with (4096 + FR) by lia.
  apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_app psegsAUS m' (bv_unsigned sp - FR - 4096) 4096 FR);
    [ | | | | | | exact SZK'
    | replace (bv_unsigned sp - FR - 4096 + 4096) with (bv_unsigned sp - FR) by lia; exact FRSH ];
    clear - HMLu S47E S16 FR16 HFR; first [lia | Z.div_mod_to_equations; lia].
Qed.

 
Lemma wk_sko : forall FR (m : word -> option byte) (sp tp : word) lo, wk_ctx FR m sp tp lo -> 0 < FR ->
  (SE <= bv_unsigned sp - (FR + 4096) \/ bv_unsigned sp <= PT) ->
  forall x, PT <= x < SE -> outside (wk_cwin (bv_unsigned sp - FR)) x.
Proof.
  intros FR m sp tp lo (ICP & _ & _ & WST & _) HFR SEP x Hx.
  pose proof ICP as (_ & _ & _ & HML & S47 & _).
  pose proof (proj1 (proj1 (proj2 WST))) as ARS.
  assert (ARS' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng PT (SE - PT))
    by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng in ARS |- *; clear - ARS Hx; lia).
  eapply (wk_amem_outside (bv_unsigned sp - FR) PT (SE - PT) x ARS' HML S47); clear - SEP HFR Hx; lia.
Qed.

Lemma wk_bfo : forall FR (m : word -> option byte) (sp tp : word) lo B L, wk_ctx FR m sp tp lo -> wk_win m B L ->
  0 < FR -> 0 < L -> (B + L <= bv_unsigned sp - (FR + 4096) \/ bv_unsigned sp <= B) ->
  forall x, B <= x < B + L -> outside (wk_cwin (bv_unsigned sp - FR)) x.
Proof.
  intros FR m sp tp lo B L (ICP & _) (_ & AW & _) HFR HL SEP x Hx.
  pose proof ICP as (_ & _ & _ & HML & S47 & _).
  pose proof (proj1 AW) as ARB.
  assert (ARB' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng B L)
    by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng in ARB |- *; clear - ARB HL; lia).
  eapply (wk_amem_outside (bv_unsigned sp - FR) B L x ARB' HML S47); clear - SEP HFR Hx; lia.
Qed.



Lemma memcpy_ZnA3 : forall (FR : Z) (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (D Sr n lo BUF BL : Z) (src junk : list byte) (spe : word),
  0 < FR -> FR mod 16 = 0 -> 0 < n -> BUF <= Sr -> Sr + n <= BUF + BL -> PT <= D -> D + n <= SE ->
  (Sr + n <= D \/ D + n <= Sr) ->
  (SE <= bv_unsigned spe - (FR + 4096) \/ bv_unsigned spe <= PT) ->
  (BUF + BL <= bv_unsigned spe - (FR + 4096) \/ bv_unsigned spe <= BUF) ->
  bytes_at psegsAUS m Sr src -> length src = Z.to_nat n -> rw_cells psegsAUS m D [CB (Z.to_nat n) junk] ->
  mem_inv psegsAUS m -> sp = Z_to_bv 64 (bv_unsigned spe - FR) ->
  wk_ctx FR m spe tp lo -> wk_win m BUF BL ->
  (forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : word -> option byte),
     munch ((D, D + n) :: wk_cwin (bv_unsigned spe - FR)) m m' ->
     wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
     rw_cells psegsAUS m' D [CB (Z.to_nat n) src] -> bytes_at psegsAUS m' Sr src ->
     wk_ctx FR m' spe tp lo -> wk_win m' BUF BL ->
     evtF psegsAUS RNG Q (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 D) a1' a2' a3' a4' a5' a6' a7'
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           F (ret_pc ra) fc None m' (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 Sr) (Z_to_bv 64 n) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.A6A_IMEMCPY_TR) fc None m (seg_rom psegsAUS)).
Proof.
  intros until spe. intros HFR FR16 N0 B1 B2 D1 D2 SEP SEPS SEPB SRC LEN DST MI SPE CTX WB K.
  pose proof CTX as (ICP & SZF & S47E & WST & AME).
  pose proof ICP as (_ & _ & _ & HML & S47 & S16 & _).
  pose proof (proj1 (proj1 (proj2 WST))) as ARS. pose proof (proj1 (proj1 (proj2 WB))) as ARB.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng in ARS, ARB. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in ARS, ARB.
  assert (ARD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng D n)
    by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO; clear - ARS N0 D1 D2; lia).
  assert (BL0 : 0 < BL) by (clear - N0 B1 B2; lia).
  eapply (memcpy_ZnA2 Q m F fc) with (D := D) (Sr := Sr) (n := n) (lo := lo) (SP := bv_unsigned spe - FR)
    (src := src) (junk := junk).
  1-5: (clear - ARS ARB N0 B1 B2 D1 D2; lia).
  1: exact SRC.
  1: exact LEN.
  1: exact DST.
  1: exact SEP.
  1: exact MI.
  1: exact SPE.
  1: exact ICP.
  1: exact (wk_win_sub m BUF BL Sr n WB ltac:(clear - ARB; lia) B1 N0 B2 ltac:(clear - ARB; lia)).
  1: exact (wk_win_sub m PT (SE - PT) D n WST ltac:(clear - ARS; lia) D1 N0 ltac:(clear - D2; lia)
              ltac:(clear - ARS; lia)).
  1: (clear - SEPS D1 D2 HFR; lia).
  1: (clear - SEPB B1 B2 HFR; lia).
  1: exact (wk_stat_rt_apart D n N0 D1 D2).
  intros t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m' MU WM MI' DC SB ICP' WS' WD'.
  eapply K; [exact MU | exact WM | exact MI' | exact DC | exact SB | | ].
  - exact (wk_ctx_call FR m m' spe tp lo D n CTX HFR FR16 N0 D1 D2 SEPS MU WM ICP').
  - eapply (wk_win_keep m m' BUF BL D n (bv_unsigned spe - FR) WB BL0 N0 ARD HML S47 S16);
      [clear - SEPB HFR; lia | exact MU | exact WM].
Qed.

 
Lemma wk_efo : forall FR (m : word -> option byte) (sp tp : word) lo, wk_ctx FR m sp tp lo -> 0 < FR ->
  (errno_addr tp + 4 <= bv_unsigned sp - (FR + 4096) \/ bv_unsigned sp <= errno_addr tp) ->
  forall x, errno_addr tp <= x < errno_addr tp + 4 -> outside (wk_cwin (bv_unsigned sp - FR)) x.
Proof.
  intros FR m sp tp lo (ICP & _ & _ & _ & AME) HFR SEP x Hx.
  pose proof ICP as (_ & _ & _ & HML & S47 & _).
  eapply (wk_amem_outside (bv_unsigned sp - FR) (errno_addr tp) 4 x AME HML S47); clear - SEP HFR Hx; lia.
Qed.

Lemma wk_ffo : forall FR (m : word -> option byte) (sp tp : word) lo, wk_ctx FR m sp tp lo -> 0 < FR ->
  forall x, bv_unsigned sp - FR <= x < bv_unsigned sp -> outside (wk_cwin (bv_unsigned sp - FR)) x.
Proof.
  intros FR m sp tp lo (ICP & _ & S47E & _) HFR x Hx.
  pose proof ICP as (_ & _ & _ & HML & S47 & _).
  assert (AM : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng (bv_unsigned sp - FR) FR)
    by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng; right; clear - HML S47E; lia).
  eapply (wk_amem_outside (bv_unsigned sp - FR) (bv_unsigned sp - FR) FR x AM HML S47); clear - HFR Hx; lia.
Qed.

 
Lemma wk_post_outside : forall FR (m : word -> option byte) (sp tp : word) lo D n x, wk_ctx FR m sp tp lo ->
  0 < FR -> PT <= D -> D + n <= SE ->
  outside [(bv_unsigned sp - (FR + 4096), bv_unsigned sp); (PT, SE); (errno_addr tp, errno_addr tp + 4);
           stk_shadow_ivlA sp (FR + 4096)] x ->
  outside ((D, D + n) :: wk_cwin (bv_unsigned sp - FR)) x.
Proof.
  intros FR m sp tp lo D n x (ICP & _ & S47E & _) HFR D1 D2 OUT.
  pose proof ICP as (_ & _ & _ & HML & _).
  unfold stk_shadow_ivlA in OUT. unfold wk_cwin. cbn [outside] in OUT |- *. destruct OUT as (O1 & O2 & _ & O4 & _).
  repeat split; try exact I; [clear - O2 D1 D2; lia | clear - O1 HFR; lia |].
  clear - O4 HFR HML S47E.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in *.
  rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
  Z.div_mod_to_equations; lia.
Qed.

 
Definition wk_hid (P : Prop) : Prop := P.
Local Ltac wk_hide H := let T := type of H in change (wk_hid T) in H.

 
Local Ltac fix_ret :=
  match goal with |- context [ret_pc (Z_to_bv 64 ?x)] =>
    replace (ret_pc (Z_to_bv 64 x)) with (Z_to_bv 64 x) by (symmetry; apply ret_pc_even; [lia | reflexivity])
  end.

 
Lemma sink_last_kA : forall (Q : machine_state -> Prop) sp gp tp t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' s5 s6 s7 s8 s9
    s10 s11 t3' t4' t5' t6' (F : bvmap 5 word) (fc : bv 32) (m m' : word -> option byte) (buf : word)
    (src sj : list byte) (k j : Z) (spe : word) (lo : Z),
  k - j < 4096 -> 0 <= j < k -> k <= Z.of_nat (length src) -> k < 2 ^ 31 ->
  bytes_at psegsAUS m (bv_unsigned buf) src ->
  (bv_unsigned buf + Z.of_nat (length src) <= AddrAUS.d_sink \/ AddrAUS.d_sink + 4096 <= bv_unsigned buf) ->
  munch ((AddrAUS.d_sink, AddrAUS.d_sink + (k - j)) :: wk_cwin (bv_unsigned spe - 80)) m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
  rw_cells psegsAUS m (AddrAUS.d_sink + Z.of_nat (Z.to_nat (k - j)))
    [CB (4096 - Z.to_nat (k - j)) (skipn (Z.to_nat (k - j)) sj)] ->
  rw_cells psegsAUS m' AddrAUS.d_sink [CB (Z.to_nat (k - j)) (firstn (Z.to_nat (k - j)) (skipn (Z.to_nat j) src))] ->
  wk_ctx 80 m' spe tp lo -> wk_win m' (bv_unsigned buf) (Z.of_nat (length src)) ->
  (SE <= bv_unsigned spe - (80 + 4096) \/ bv_unsigned spe <= PT) ->
  (bv_unsigned buf + Z.of_nat (length src) <= bv_unsigned spe - (80 + 4096) \/ bv_unsigned spe <= bv_unsigned buf) ->
  (forall ra' t0' t1' t2' s4' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m' sj',
     munch ((AddrAUS.d_sink, AddrAUS.d_sink + 4096) :: wk_cwin (bv_unsigned spe - 80)) m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
     rw_cells psegsAUS m' AddrAUS.d_sink [CB 4096 sj'] -> bytes_at psegsAUS m' (bv_unsigned buf) src ->
     wk_ctx 80 m' spe tp lo -> wk_win m' (bv_unsigned buf) (Z.of_nat (length src)) ->
     evtF psegsAUS RNG Q (MS (mkR ra' sp gp tp t0' t1' t2' buf (Z_to_bv 64 k) a0' a1' a2' a3' a4' a5' a6' a7'
                       (Z_to_bv 64 k) (Z_to_bv 64 AddrAUS.d_sink) s4' s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                   F (Z_to_bv 64 (addr! (AddrAUS.f_tramp_sys_write + 0x348))) fc None m' (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR (Z_to_bv 64 (addr! (AddrAUS.f_tramp_sys_write + 0x340))) sp gp tp t0' t1' t2' buf (Z_to_bv 64 k)
                        (Z_to_bv 64 AddrAUS.d_sink) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 j) (Z_to_bv 64 AddrAUS.d_sink)
                        (Z_to_bv 64 (k - j)) s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                   F (ret_pc (Z_to_bv 64 (addr! (AddrAUS.f_tramp_sys_write + 0x340)))) fc None m' (seg_rom psegsAUS)).
Proof.
  intros until lo. intros KJ JK KL K31 SRC SEPS MU' WM' MI' SJ2 DC CTX' WB' SEPK2 SEPKB K.
  pose proof wk_sink_stat as (SK1 & SK2).
  pose proof (wk_sko 80 m' spe tp lo CTX' ltac:(lia) SEPK2) as SKO.
  pose proof (wk_bfo 80 m' spe tp lo _ _ CTX' WB' ltac:(lia) ltac:(lia) SEPKB) as BFO.
  pose proof (Mem.bytes_at_bound _ _ _ _ SRC) as SB0.
  pose proof (rw_cells_magree psegsAUS _ m m' _ _ (magree_of_munch psegsAUS _ m m' MU' WM') SJ2) as SJ2'.
  specialize (SJ2' ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; split; [lia | exact (SKO x ltac:(lia))])).
  pose proof (rw_cells_CB_merge2 psegsAUS m' AddrAUS.d_sink _ _ _ _ DC SJ2') as SJM.
  replace (Z.to_nat (k - j) + (4096 - Z.to_nat (k - j)))%nat with 4096%nat in SJM by lia.
  assert (MUc : munch ((AddrAUS.d_sink, AddrAUS.d_sink + 4096) :: wk_cwin (bv_unsigned spe - 80)) m m').
  { refine (munch_weaken _ _ m m' _ MU'). intros x [Hx Hr]. cbn [outside]. split; [lia | exact Hr]. }
  assert (SRC' : bytes_at psegsAUS m' (bv_unsigned buf) src).
  { refine (bytes_at_magree psegsAUS _ m m' _ _ (magree_of_munch psegsAUS _ m m' MU' WM') SRC _). intros x Hx. cbn [outside]. split; [lia | exact (BFO x Hx)]. }
  clear SJ2 SJ2' DC MU'.
  fix_ret.
  lstep. lstep. if_cases KX; zify_cond KX.
  + exfalso. lia.
  + abstract (replace (k - j + j) with k by lia; eapply K; [exact MUc | exact WM' | exact MI' | exact SJM | exact SRC' | exact CTX' | exact WB']).
Qed.

 
Lemma sink_lastA : forall (Q : machine_state -> Prop) ra sp gp tp t0 t1 t2 s4 a0 a1 a2 a3 a4 a5 a6 a7
    s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (buf : word)
    (src sj : list byte) (k j : Z) (spe : word) (lo : Z),
  k - j < 4096 -> 0 <= j < k -> k <= Z.of_nat (length src) -> k < 2 ^ 31 ->
  bytes_at psegsAUS m (bv_unsigned buf) src ->
  rw_cells psegsAUS m AddrAUS.d_sink [CB 4096 sj] ->
  (bv_unsigned buf + Z.of_nat (length src) <= AddrAUS.d_sink \/ AddrAUS.d_sink + 4096 <= bv_unsigned buf) ->
  mem_inv psegsAUS m ->
  sp = Z_to_bv 64 (bv_unsigned spe - 80) ->
  wk_ctx 80 m spe tp lo -> wk_win m (bv_unsigned buf) (Z.of_nat (length src)) ->
  (SE <= bv_unsigned spe - (80 + 4096) \/ bv_unsigned spe <= PT) ->
  (bv_unsigned buf + Z.of_nat (length src) <= bv_unsigned spe - (80 + 4096) \/ bv_unsigned spe <= bv_unsigned buf) ->
  (forall ra' t0' t1' t2' s4' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m' sj',
     munch ((AddrAUS.d_sink, AddrAUS.d_sink + 4096) :: wk_cwin (bv_unsigned spe - 80)) m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
     rw_cells psegsAUS m' AddrAUS.d_sink [CB 4096 sj'] -> bytes_at psegsAUS m' (bv_unsigned buf) src ->
     wk_ctx 80 m' spe tp lo -> wk_win m' (bv_unsigned buf) (Z.of_nat (length src)) ->
     evtF psegsAUS RNG Q (MS (mkR ra' sp gp tp t0' t1' t2' buf (Z_to_bv 64 k) a0' a1' a2' a3' a4' a5' a6' a7'
                       (Z_to_bv 64 k) (Z_to_bv 64 AddrAUS.d_sink) s4' s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                   F (Z_to_bv 64 (addr! (AddrAUS.f_tramp_sys_write + 0x348))) fc None m' (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR ra sp gp tp t0 t1 t2 buf (Z_to_bv 64 k) a0 a1 a2 a3 a4 a5 a6 a7
                    (Z_to_bv 64 j) (Z_to_bv 64 AddrAUS.d_sink) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 (addr! (AddrAUS.f_tramp_sys_write + 0x320))) fc None m (seg_rom psegsAUS)).
Proof.
  intros until lo. intros KJ JK KL K31 SRC SJ SEPS MI SPE CTX WB SEPK2 SEPKB K.
  pose proof wk_sink_stat as (SK1 & SK2).
  pose proof (Mem.bytes_at_bound _ _ _ _ SRC) as SB0.
  lstep. lstep. lstep. if_cases KC; zify_cond KC.
  2: { exfalso. lia. }
  lstep. lstep. lstep. lstep.
  destruct (rw_cells_CB_split2 psegsAUS m AddrAUS.d_sink 4096 sj (Z.to_nat (k - j)) ltac:(lia) SJ) as [SJ1 SJ2].
  pose proof (InitMem.bytes_at_slice psegsAUS m _ src (Z.to_nat j) (Z.to_nat (k - j)) SRC ltac:(lia)) as SL.
  rewrite Z2Nat.id in SL by lia.
  eapply (memcpy_ZnA3 80 Q m F fc) with (D := AddrAUS.d_sink) (Sr := bv_unsigned buf + j) (n := k - j)
    (src := firstn (Z.to_nat (k - j)) (skipn (Z.to_nat j) src)) (junk := firstn (Z.to_nat (k - j)) sj) (spe := spe) (lo := lo)
    (BUF := bv_unsigned buf) (BL := Z.of_nat (length src)).
  1-10: lia.
  1: exact SL.
  1: rewrite firstn_length_le; [lia | rewrite length_skipn; lia].
  1: exact SJ1.
  1: exact MI.
  1: exact SPE.
  1: exact CTX.
  1: exact WB.
  intros t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m' MU' WM' MI' DC SB CTX' WB'.
  exact (sink_last_kA Q sp gp tp t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6'
           F fc m m' buf src sj k j spe lo KJ JK KL K31 SRC SEPS MU' WM' MI' SJ2 DC CTX' WB' SEPK2 SEPKB K).
Qed.

 
Lemma sink_loopA : forall (Q : machine_state -> Prop) (nn : nat) ra sp gp tp t0 t1 t2 s4 a0 a1 a2 a3 a4 a5 a6 a7
    s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (buf : word)
    (src sj : list byte) (k j : Z) (spe : word) (lo : Z),
  k - j <= 4096 * Z.of_nat nn -> 0 <= j < k -> k <= Z.of_nat (length src) -> k < 2 ^ 31 ->
  bytes_at psegsAUS m (bv_unsigned buf) src ->
  rw_cells psegsAUS m AddrAUS.d_sink [CB 4096 sj] ->
  (bv_unsigned buf + Z.of_nat (length src) <= AddrAUS.d_sink \/ AddrAUS.d_sink + 4096 <= bv_unsigned buf) ->
  mem_inv psegsAUS m ->
  sp = Z_to_bv 64 (bv_unsigned spe - 80) ->
  wk_ctx 80 m spe tp lo -> wk_win m (bv_unsigned buf) (Z.of_nat (length src)) ->
  (SE <= bv_unsigned spe - (80 + 4096) \/ bv_unsigned spe <= PT) ->
  (bv_unsigned buf + Z.of_nat (length src) <= bv_unsigned spe - (80 + 4096) \/ bv_unsigned spe <= bv_unsigned buf) ->
  (forall ra' t0' t1' t2' s4' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m' sj',
     munch ((AddrAUS.d_sink, AddrAUS.d_sink + 4096) :: wk_cwin (bv_unsigned spe - 80)) m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
     rw_cells psegsAUS m' AddrAUS.d_sink [CB 4096 sj'] -> bytes_at psegsAUS m' (bv_unsigned buf) src ->
     wk_ctx 80 m' spe tp lo -> wk_win m' (bv_unsigned buf) (Z.of_nat (length src)) ->
     evtF psegsAUS RNG Q (MS (mkR ra' sp gp tp t0' t1' t2' buf (Z_to_bv 64 k) a0' a1' a2' a3' a4' a5' a6' a7'
                       (Z_to_bv 64 k) (Z_to_bv 64 AddrAUS.d_sink) s4' s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                   F (Z_to_bv 64 (addr! (AddrAUS.f_tramp_sys_write + 0x348))) fc None m' (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR ra sp gp tp t0 t1 t2 buf (Z_to_bv 64 k) a0 a1 a2 a3 a4 a5 a6 a7
                    (Z_to_bv 64 j) (Z_to_bv 64 AddrAUS.d_sink) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 (addr! (AddrAUS.f_tramp_sys_write + 0x320))) fc None m (seg_rom psegsAUS)).
Proof.
  intros Q nn. induction nn as [| nn IH]; intros until lo; intros KJ JK KL K31 SRC SJ SEPS MI SPE CTX WB SEPK2 SEPKB K.
  { exfalso. cbn [Z.of_nat] in KJ. lia. }
  destruct (Z_lt_le_dec (k - j) 4096) as [KL4 | KG4].
  { eapply sink_lastA; [exact KL4 | exact JK | exact KL | exact K31 | exact SRC | exact SJ | exact SEPS | exact MI | exact SPE | exact CTX | exact WB | exact SEPK2 | exact SEPKB
                     | exact K]. }
  pose proof (Mem.bytes_at_bound _ _ _ _ SRC) as SB0.
  pose proof wk_sink_stat as (SK1 & SK2).
  pose proof (wk_sko 80 m spe tp lo CTX ltac:(lia) SEPK2) as SKO.
  pose proof (wk_bfo 80 m spe tp lo _ _ CTX WB ltac:(lia) ltac:(lia) SEPKB) as BFO.
  lstep. lstep. lstep. if_cases KC; zify_cond KC.
  - exfalso. lia.
  -  
    lstep. lstep. lstep. lstep. lstep.
    destruct (rw_cells_CB_split2 psegsAUS m AddrAUS.d_sink 4096 sj 4096 ltac:(lia) SJ) as [SJ1 SJ2].
    pose proof (InitMem.bytes_at_slice psegsAUS m _ src (Z.to_nat j) 4096 SRC ltac:(lia)) as SL.
    rewrite Z2Nat.id in SL by lia.
    eapply (memcpy_ZnA3 80 Q m F fc) with (D := AddrAUS.d_sink) (Sr := bv_unsigned buf + j) (n := 4096)
      (src := firstn 4096 (skipn (Z.to_nat j) src)) (junk := firstn 4096 sj) (spe := spe) (lo := lo)
      (BUF := bv_unsigned buf) (BL := Z.of_nat (length src)).
    1-10: lia.
    1: exact SL.
    1: rewrite firstn_length_le; [reflexivity | rewrite length_skipn; lia].
    1: exact SJ1.
    1: exact MI.
    1: exact SPE.
    1: exact CTX.
    1: exact WB.
    intros t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m' MU' WM' MI' DC SB CTX' WB'.
    wk_hide SEPK2. wk_hide SEPKB.
    pose proof (rw_cells_magree psegsAUS _ m m' _ _ (magree_of_munch psegsAUS _ m m' MU' WM') SJ2) as SJ2'.
    specialize (SJ2' ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; split; [lia | exact (SKO x ltac:(lia))])).
    pose proof (rw_cells_CB_merge2 psegsAUS m' AddrAUS.d_sink _ _ _ _ DC SJ2') as SJM.
    change (4096 + (4096 - 4096))%nat with 4096%nat in SJM.
    assert (MUc : munch ((AddrAUS.d_sink, AddrAUS.d_sink + 4096) :: wk_cwin (bv_unsigned spe - 80)) m m').
    { refine (munch_weaken _ _ m m' _ MU'). intros x [Hx Hr]. cbn [outside]. split; [lia | exact Hr]. }
    assert (SRC' : bytes_at psegsAUS m' (bv_unsigned buf) src).
    { refine (bytes_at_magree psegsAUS _ m m' _ _ (magree_of_munch psegsAUS _ m m' MU' WM') SRC _). intros x Hx. cbn [outside]. split; [lia | exact (BFO x Hx)]. }
    clear SK1 SK2 SJ2 SJ2' DC MU' SL SJ1. wk_hide SEPS.
    fix_ret.
    lstep. lstep. if_cases KX; zify_cond KX.
    +  
      eapply IH with (j := 4096 + j) (src := src) (sj := firstn 4096 (skipn (Z.to_nat j) src) ++ skipn 4096 sj).
      1: (rewrite Nat2Z.inj_succ in KJ; lia).
      1-3: lia.
      1: exact SRC'.
      1: exact SJM.
      1: exact SEPS.
      1: exact MI'.
      1: exact SPE.
      1: exact CTX'.
      1: exact WB'.
      1: exact SEPK2.
      1: exact SEPKB.
      intros ra'' t0'' t1'' t2'' s4'' a0'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' m'' sj'' MU'' WM'' MI'' SJ'' SRC'' CTX'' WB''.
      apply K with (sj' := sj''); [exact (munch_trans _ _ _ _ MUc MU'') | exact (wmono_trans psegsAUS _ _ _ WM' WM'') | exact MI'' | exact SJ''
               | exact SRC'' | exact CTX'' | exact WB''].
    + first [replace (4096 + j) with k by lia | match goal with |- ?G => idtac "NOREP2" G end].
      eapply K; [exact MUc | exact WM' | exact MI' | exact SJM | exact SRC' | exact CTX' | exact WB'].
Qed.

 
Local Ltac tail_closeA FR ST sp m MU MU2 MU3 WM MI ERRK SCK SEP1 SEP2 SEP3 WF Hi OKD CD' CSZ s fd SZF :=
  release_frame FR ST (bv_unsigned sp);
  try (replace (bv_unsigned sp - 80 + 80) with (bv_unsigned sp) by lia; rewrite (Z_to_bv_unsigned_id sp));
  apply evtF_done; unfold tramp_sys_write_postA;
  do 15 eexists; split; [reflexivity |];
  split; [exact MU |]; split; [exact WM |]; split; [exact MI |]; split; [exact ST |]; split;
  [ unfold FD_BASE;
    lazymatch type of MU3 with munch ?W3 m ?m1 =>
      refine (sys_cells_size_slot psegsAUS AddrAUS.d_fabsent _ m m1 s (fd - 3) _ _ WF Hi _ _
                (magree_of_munch psegsAUS W3 m m1 MU3 WM) _ (proj1 SCK) CSZ _)
    end;
    [ unfold desc_ok, set_off; cbn [d_used d_acc d_status d_cloexec d_off];
      let O1 := fresh "O" in let O2 := fresh "O" in let O3 := fresh "O" in let O4 := fresh "O" in let O5 := fresh "O" in
      destruct OKD as (O1 & O2 & O3 & O4 & O5); unfold INT64_MAX in *; repeat split; lia
    | unfold INT64_MAX in *; lia
    | let a := fresh "a" in let Ha := fresh "Ha" in let Hn1 := fresh "Hn" in let Hn2 := fresh "Hn" in
      intros a Ha Hn1 Hn2; unfold PLAN_TAB, SYS_END in Ha; cbn [outside]; repeat split; try exact I;
      destruct SEP1, SEP2, SEP3; lia
    | unfold desc_cells, set_off; cbn [d_used d_acc d_status d_cloexec d_off];
      refine (rwc_at _ _ _ _ _ _ CD'); lia ]
  | split; [ rewrite Z_to_bv_unsigned_id;
    lazymatch type of MU2 with munch ?W2 m ?m1 =>
      refine (rw_cells_magree psegsAUS _ m m1 _ _ (magree_of_munch psegsAUS W2 m m1 MU2 WM) (proj1 ERRK) _);
      let a := fresh "a" in let Ha := fresh "Ha" in
      intros a Ha; cbn [cells_size csize] in Ha; cbn [outside]; repeat split; try exact I; destruct SEP1, SEP2, SEP3; lia
    end
  | lazymatch type of MU3 with munch ?W3 m ?m1 =>
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0;
      refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS W3 m m1 _ _ _ _ _ _ SZF MU3);
      [ lia | lia | lia
      | let x := fresh "x" in let Hx := fresh "Hx" in
        intros x Hx; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in Hx; cbn [outside];
        repeat split; try exact I; lia ]
    end ] ].

 
Lemma write_tailA : forall ra sp gp tp t0 t1 t2 s2 s3 s4 a0 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 ra'
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (s : sysS) (errv buf : word) (fd k P lo : Z)
    (fj : list byte) (s0o s1o s2o s3o s4o s5o s6o s7o : word) (d : desc),
  3 <= fd < 67 -> fd_slot s (fd - 3) = d ->
  0 <= P -> 0 <= k -> P + k <= INT64_MAX ->
  sys_cells psegsAUS AddrAUS.d_fabsent m s ->
  rw_cells psegsAUS m (errno_addr tp) [C4 errv] ->
  stk psegsAUS m lo (bv_unsigned sp - 80) -> (lo <= bv_unsigned sp - 80)%Z ->
  rw_cells psegsAUS m (bv_unsigned sp - 80) [CB 8 fj; C8 s7o; C8 s6o; C8 s5o; C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 ra] ->
  mem_inv psegsAUS m ->
  (errno_addr tp + 4 <= bv_unsigned sp - (80 + 4096) \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (SYS_END AddrAUS.d_fabsent <= bv_unsigned sp - (80 + 4096) \/ bv_unsigned sp <= PLAN_TAB AddrAUS.d_fabsent)%Z ->
  (SYS_END AddrAUS.d_fabsent <= errno_addr tp \/ errno_addr tp + 4 <= PLAN_TAB AddrAUS.d_fabsent)%Z ->
  wk_ctx 80 m sp tp lo ->
  rng RNG lo (bv_unsigned sp - lo) -> rng RNG (errno_addr tp) 4 ->
  evtF psegsAUS RNG (tramp_sys_write_postA ra sp gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 F fc lo m
                k (bv_unsigned errv)
                (set_slot (if P + k >? s_size s then with_size s (P + k) else s) (fd - FD_BASE) (set_off d (P + k))))
      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp - 80)) gp tp t0 t1 t2 buf (Z_to_bv 64 k) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
               (Z_to_bv 64 AddrAUS.d_fabsent) (Z_to_bv 64 (AddrAUS.d_fabsent + 24 * (fd - 3) + 104)) (Z_to_bv 64 P)
               s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrAUS.f_tramp_sys_write + 0x348))) fc None m (seg_rom psegsAUS)).
Proof.
  intros until d. intros FIN DS HP0 HK0 HPK SC ERR ST LO FR MI SEP1 SEP2 SEP3 CTX RSTK RERR.
  pose proof CTX as (ICP & SZF & S47E & WST & AME).
  pose proof ICP as (_ & _ & _ & HMLu & _).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in HMLu. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in AME.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 in SZF. clear ICP WST CTX.
  pose proof SC as SC0. pose proof (conj SC I) as SCK. destruct SC as (_ & _ & _ & _ & _ & WF).
  unfold SYS_END, PLAN_TAB, FBYTES, SINK in SEP2, SEP3.
  assert (Hi : 0 <= fd - 3 < NFD) by (unfold NFD; lia).
  pose proof (fd_slot_ok s (fd - 3) WF Hi) as OKD. rewrite DS in OKD.
  apply (proj1 (sys_cells_slot psegsAUS AddrAUS.d_fabsent m s (fd - 3) WF Hi)) in SC0.
  destruct SC0 as (_ & CSZ & _ & _ & _ & _ & CD & _ & _ & _ & _ & _).
  match type of CSZ with rw_cells _ _ ?A _ => replace A with (addr! (AddrAUS.d_fabsent + 8)) in CSZ by reflexivity end.
  rewrite DS in CD. destruct d as [du da dst dcx doff]. unfold desc_ok in OKD.
  cbn [d_used d_acc d_status d_cloexec d_off] in OKD.
  unfold desc_cells in CD. cbn [d_used d_acc d_status d_cloexec d_off] in CD.
  replace (AddrAUS.d_fabsent + 88 + 24 * (fd - 3)) with (AddrAUS.d_fabsent + 24 * (fd - 3) + 88) in CD by lia.
  pose proof (conj ERR I) as ERRK. clear ERR.
  pose proof (munch_refl [(bv_unsigned sp - WRITE_DEPTH_A, bv_unsigned sp); (addr! (AddrAUS.d_fabsent - 1054208), addr! (AddrAUS.d_fabsent + 1624));
                          (errno_addr tp, errno_addr tp + 4); stk_shadow_ivlA sp WRITE_DEPTH_A]%Z m) as MU.
  unfold stk_shadow_ivlA, WRITE_DEPTH_A, WRITE_DEPTH, SYS_ICPT_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in MU.
  pose proof (wmono_refl psegsAUS m) as WM.
  pose proof (munch_refl [(bv_unsigned sp - 80, bv_unsigned sp); (addr! (AddrAUS.d_fabsent + 8), addr! (AddrAUS.d_fabsent + 16));
                          (AddrAUS.d_fabsent + 24 * (fd - 3) + 104, AddrAUS.d_fabsent + 24 * (fd - 3) + 112)]%Z m) as MU2.
  pose proof (munch_refl [(bv_unsigned sp - 80, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4);
                          (addr! (AddrAUS.d_fabsent + 8), addr! (AddrAUS.d_fabsent + 16));
                          (AddrAUS.d_fabsent + 24 * (fd - 3) + 104, AddrAUS.d_fabsent + 24 * (fd - 3) + 112)]%Z m) as MU3.
  assert (SZR : 0 <= s_size s < 2 ^ 64) by (destruct WF as (_ & _ & _ & _ & _ & _ & _ & _ & SZ & _); exact SZ).
  lstep. lstep. lstep. if_cases KS; zify_cond KS.
  -  
    try rewrite (land_ones_id (k + P) ltac:(unfold INT64_MAX in HPK; lia)) in KS.
    try rewrite (land_ones_id (s_size s) SZR) in KS.
    replace (P + k >? s_size s) with false by (symmetry; rewrite Z.gtb_ltb; apply Z.ltb_ge; lia).
    rewrite <- (with_size_same s) at 1.
    lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep.
    replace (k + P) with (P + k) in * by lia.
    tail_closeA FR ST sp m MU MU2 MU3 WM MI ERRK SCK SEP1 SEP2 SEP3 WF Hi OKD CD CSZ s fd SZF.
  -  
    try rewrite (land_ones_id (k + P) ltac:(unfold INT64_MAX in HPK; lia)) in KS.
    try rewrite (land_ones_id (s_size s) SZR) in KS.
    replace (P + k >? s_size s) with true by (symmetry; rewrite Z.gtb_ltb; apply Z.ltb_lt; lia).
    lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep.
    replace (k + P) with (P + k) in * by lia.
    tail_closeA FR ST sp m MU MU2 MU3 WM MI ERRK SCK SEP1 SEP2 SEP3 WF Hi OKD CD CSZ s fd SZF.
Qed.

 
Lemma write_at_314A : forall ra sp gp tp t0 t1 t2 s3 s4 a0 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 ra'
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (s : sysS) (errv buf : word) (fd k P lo j : Z)
    (fj src : list byte) (s0o s1o s2o s3o s4o s5o s6o s7o : word) (d : desc),
  3 <= fd < 67 -> fd_slot s (fd - 3) = d ->
  0 <= P -> 0 <= j <= k -> P + k <= INT64_MAX -> k < 2 ^ 31 -> k <= Z.of_nat (length src) ->
  bytes_at psegsAUS m (bv_unsigned buf) src ->
  (bv_unsigned buf + Z.of_nat (length src) <= PLAN_TAB AddrAUS.d_fabsent \/ SYS_END AddrAUS.d_fabsent <= bv_unsigned buf)%Z ->
  sys_cells psegsAUS AddrAUS.d_fabsent m s ->
  rw_cells psegsAUS m (errno_addr tp) [C4 errv] ->
  stk psegsAUS m lo (bv_unsigned sp - 80) -> (lo <= bv_unsigned sp - 80)%Z ->
  rw_cells psegsAUS m (bv_unsigned sp - 80) [CB 8 fj; C8 s7o; C8 s6o; C8 s5o; C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 ra] ->
  mem_inv psegsAUS m ->
  (errno_addr tp + 4 <= bv_unsigned sp - (80 + 4096) \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (SYS_END AddrAUS.d_fabsent <= bv_unsigned sp - (80 + 4096) \/ bv_unsigned sp <= PLAN_TAB AddrAUS.d_fabsent)%Z ->
  (SYS_END AddrAUS.d_fabsent <= errno_addr tp \/ errno_addr tp + 4 <= PLAN_TAB AddrAUS.d_fabsent)%Z ->
  wk_ctx 80 m sp tp lo -> wk_win m (bv_unsigned buf) (Z.of_nat (length src)) ->
  (bv_unsigned buf + Z.of_nat (length src) <= bv_unsigned sp - (80 + 4096) \/ bv_unsigned sp <= bv_unsigned buf) ->
  rng RNG lo (bv_unsigned sp - lo) -> rng RNG (errno_addr tp) 4 ->
  evtF psegsAUS RNG (tramp_sys_write_postA ra sp gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 F fc lo m
                k (bv_unsigned errv)
                (set_slot (if P + k >? s_size s then with_size s (P + k) else s) (fd - FD_BASE) (set_off d (P + k))))
      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp - 80)) gp tp t0 t1 t2 buf (Z_to_bv 64 k) a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 j) s3 s4
               (Z_to_bv 64 AddrAUS.d_fabsent) (Z_to_bv 64 (AddrAUS.d_fabsent + 24 * (fd - 3) + 104)) (Z_to_bv 64 P)
               s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrAUS.f_tramp_sys_write + 0x314))) fc None m (seg_rom psegsAUS)).
Proof.
  intros until d. intros FIN DS HP0 HJ HPK K31 KL SRC SEPS SC ERR ST LO FR MI SEP1 SEP2 SEP3 CTX WB SEPKB RSTK RERR.
  pose proof wk_sink_stat as (SK1 & SK2).
  pose proof (wk_sko 80 m sp tp lo CTX ltac:(lia) SEP2) as SKO.
  pose proof (wk_efo 80 m sp tp lo CTX ltac:(lia) SEP1) as EFO.
  pose proof (wk_ffo 80 m sp tp lo CTX ltac:(lia)) as FFO.
  lstep. if_cases KJ; zify_cond KJ.
  -  
    eapply write_tailA; [exact FIN | exact DS | lia | lia | exact HPK | exact SC | exact ERR | exact ST | exact LO | exact FR
                       | exact MI | exact SEP1 | exact SEP2 | exact SEP3 | exact CTX | exact RSTK | exact RERR].
  -  
    lstep. lstep.
    pose proof SC as SCv. destruct SCv as (_ & _ & _ & _ & (sj & CS) & WF).
    pose proof SC as SCv. destruct SCv as (_ & _ & _ & CBY & _ & _).
    unfold SINK, FBYTES, PLAN_TAB, SYS_END in CS, CBY, SEPS, SEP2, SEP3.
    eapply (sink_loopA _ (Z.to_nat (k - j))) with (src := src) (sj := sj) (spe := sp) (lo := lo).
    1-4: lia.
    1: exact SRC.
    1: exact CS.
    1: lia.
    1: exact MI.
    1: reflexivity.
    1: exact CTX.
    1: exact WB.
    1: exact SEP2.
    1: exact SEPKB.
    intros ra'' t0'' t1'' t2'' s4'' a0'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' m'' sj'' MUs WMs MIs SJs SRCs CTXs WBs.
    pose proof (magree_of_munch psegsAUS _ m m'' MUs WMs) as MG.
    assert (SC'' : sys_cells psegsAUS AddrAUS.d_fabsent m'' s).
    { rewrite <- (with_bytes_same s).
      refine (sys_cells_bytes_sink psegsAUS AddrAUS.d_fabsent _ m m'' s (s_bytes s) sj'' _ MG _ SC _ SJs).
      - rewrite with_bytes_same. exact WF.
      - intros x Hx Hb Hs. cbn [outside]. unfold SINK, FBYTES in Hs. split; [lia | exact (SKO x Hx)].
      - refine (rw_cells_magree psegsAUS _ m m'' _ _ MG CBY _). intros x Hx.
        change (cells_size [CB 1048576 (map (Z_to_bv 8) (s_bytes s))]) with (1048576 + 0)%nat in Hx.
        rewrite Nat.add_0_r, of_nat_1M in Hx. cbn [outside]. split; [lia | exact (SKO x ltac:(unfold PLAN_TAB, SYS_END; lia))]. }
    assert (ERR'' : rw_cells psegsAUS m'' (errno_addr tp) [C4 errv]).
    { refine (rw_cells_magree psegsAUS _ m m'' _ _ MG ERR _). intros x Hx. cbn [cells_size csize] in Hx. cbn [outside].
      split; [lia | exact (EFO x ltac:(lia))]. }
    assert (FR'' : rw_cells psegsAUS m'' (bv_unsigned sp - 80)
                     [CB 8 fj; C8 s7o; C8 s6o; C8 s5o; C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 ra]).
    { refine (rw_cells_magree psegsAUS _ m m'' _ _ MG FR _). intros x Hx. cbn [cells_size csize] in Hx. cbn [outside].
      split; [lia | exact (FFO x ltac:(lia))]. }
    pose proof (proj1 (proj1 CTXs)) as ST''.
    eapply evtF_mono.
    + eapply write_tailA; [exact FIN | exact DS | lia | lia | exact HPK | exact SC'' | exact ERR'' | exact ST'' | exact LO
                         | exact FR'' | exact MIs | exact SEP1 | | | exact CTXs | exact RSTK | exact RERR ].
      * unfold SYS_END, PLAN_TAB. exact SEP2.
      * unfold SYS_END, PLAN_TAB. exact SEP3.
    + intros ms' HP. unfold tramp_sys_write_postA in HP |- *.
      destruct HP as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' &
                      EQ & MU' & WM' & MI' & ST' & SC' & ER').
      exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
      split; [exact EQ |]. split.
      { refine (munch_trans _ _ _ _ (munch_weaken _ _ m m'' _ MUs) MU').
        intros x Hx. exact (wk_post_outside 80 m sp tp lo AddrAUS.d_sink 4096 x CTX ltac:(lia) SK1 SK2 Hx). }
      split; [exact (wmono_trans psegsAUS _ _ _ WMs WM') |].
      exact (conj MI' (conj ST' (conj SC' ER'))).
Qed.

Lemma fb_addrA : forall P, 0 <= P -> AddrAUS.d_fbytes + P = AddrAUS.d_fabsent - 1052672 + Z.of_nat (Z.to_nat P).
Proof. intros P HP. rewrite Z2Nat.id by exact HP. lia. Qed.

Lemma fb_addr2A : forall P q, 0 <= P ->
  AddrAUS.d_fabsent - 1052672 + Z.of_nat (Z.to_nat P) + q = AddrAUS.d_fbytes + P + q.
Proof. intros P q HP. rewrite Z2Nat.id by exact HP. lia. Qed.

 
Lemma wk_fb_stat : PT <= AddrAUS.d_fbytes /\ AddrAUS.d_fbytes + FILE_MAX <= SE.
Proof. unfold PLAN_TAB, SYS_END, FILE_MAX. wk_num. lia. Qed.

 
Lemma write_at_mcA : forall ra sp gp tp t0 t1 t2 s3 s4 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (s : sysS) (errv buf : word) (fd k P lo c : Z)
    (fj src : list byte) (s0o s1o s2o s3o s4o s5o s6o s7o : word) (d : desc),
  3 <= fd < 67 -> fd_slot s (fd - 3) = d ->
  0 <= P < 1048576 -> 1 <= k -> P + k <= INT64_MAX -> k < 2 ^ 31 -> c = zmin (1048576 - P) k ->
  k <= Z.of_nat (length src) ->
  bytes_at psegsAUS m (bv_unsigned buf) src ->
  (bv_unsigned buf + Z.of_nat (length src) <= PLAN_TAB AddrAUS.d_fabsent \/ SYS_END AddrAUS.d_fabsent <= bv_unsigned buf)%Z ->
  sys_cells psegsAUS AddrAUS.d_fabsent m s ->
  rw_cells psegsAUS m (errno_addr tp) [C4 errv] ->
  stk psegsAUS m lo (bv_unsigned sp - 80) -> (lo <= bv_unsigned sp - 80)%Z ->
  rw_cells psegsAUS m (bv_unsigned sp - 80) [CB 8 fj; C8 s7o; C8 s6o; C8 s5o; C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 ra] ->
  mem_inv psegsAUS m ->
  (errno_addr tp + 4 <= bv_unsigned sp - (80 + 4096) \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (SYS_END AddrAUS.d_fabsent <= bv_unsigned sp - (80 + 4096) \/ bv_unsigned sp <= PLAN_TAB AddrAUS.d_fabsent)%Z ->
  (SYS_END AddrAUS.d_fabsent <= errno_addr tp \/ errno_addr tp + 4 <= PLAN_TAB AddrAUS.d_fabsent)%Z ->
  wk_ctx 80 m sp tp lo -> wk_win m (bv_unsigned buf) (Z.of_nat (length src)) ->
  (bv_unsigned buf + Z.of_nat (length src) <= bv_unsigned sp - (80 + 4096) \/ bv_unsigned sp <= bv_unsigned buf) ->
  rng RNG lo (bv_unsigned sp - lo) -> rng RNG (errno_addr tp) 4 ->
  let s1 := file_copy_in s P (map bv_unsigned src) k in
  evtF psegsAUS RNG (tramp_sys_write_postA ra sp gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 F fc lo m
                k (bv_unsigned errv)
                (set_slot (if P + k >? s_size s1 then with_size s1 (P + k) else s1) (fd - FD_BASE) (set_off d (P + k))))
      (MS (mkR (Z_to_bv 64 (addr! (AddrAUS.f_tramp_sys_write + 0x30c))) (Z_to_bv 64 (bv_unsigned sp - 80)) gp tp t0 t1 t2
               buf (Z_to_bv 64 k) (Z_to_bv 64 (AddrAUS.d_fbytes + P)) buf (Z_to_bv 64 c) a3 a4 a5 a6 a7
               (Z_to_bv 64 c) s3 s4
               (Z_to_bv 64 AddrAUS.d_fabsent) (Z_to_bv 64 (AddrAUS.d_fabsent + 24 * (fd - 3) + 104)) (Z_to_bv 64 P)
               s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.A6A_IMEMCPY_TR) fc None m (seg_rom psegsAUS)).
Proof.
  intros until d. intros FIN DS HPr HK HPK K31 HC KL SRC SEPS SC ERR ST LO FR MI SEP1 SEP2 SEP3 CTX WB SEPKB RSTK RERR s1.
  pose proof wk_sink_stat as (SK1 & SK2).
  pose proof (wk_sko 80 m sp tp lo CTX ltac:(lia) SEP2) as SKO.
  pose proof (wk_efo 80 m sp tp lo CTX ltac:(lia) SEP1) as EFO.
  pose proof (wk_ffo 80 m sp tp lo CTX ltac:(lia)) as FFO.
  pose proof (wk_bfo 80 m sp tp lo _ _ CTX WB ltac:(lia) ltac:(lia) SEPKB) as BFO.
  pose proof wk_fb_stat as (FB1 & FB2). unfold FILE_MAX in FB2. pose proof SEP2 as SEP2f.
  unfold INT64_MAX in HPK. unfold SYS_END, PLAN_TAB in SEPS, SEP2, SEP3.
  assert (HC1 : 1 <= c <= 1048576 - P /\ c <= k).
  { subst c. unfold zmin. destruct (1048576 - P <? k) eqn:E; [apply Z.ltb_lt in E | apply Z.ltb_ge in E]; lia. }
  pose proof (Mem.bytes_at_bound _ _ _ _ SRC) as SB0.
  pose proof SC as SCv. destruct SCv as (_ & _ & _ & CBY & (sj & CS) & WF).
  unfold FBYTES, SINK in CBY, CS.
  set (bj := map (Z_to_bv 8) (s_bytes s)) in CBY.
  destruct (rw_cells_CB_split2 psegsAUS m _ 1048576 bj (Z.to_nat P) (nat_1M_le P ltac:(lia)) CBY) as [CB1 CB23].
  pose proof (nat_1M_sub P c ltac:(lia) ltac:(lia) ltac:(lia)) as HC2.
  destruct (rw_cells_CB_split2 psegsAUS m _ (1048576 - Z.to_nat P) (skipn (Z.to_nat P) bj) (Z.to_nat c) HC2 CB23)
    as [CB2 CB3].
  pose proof (InitMem.bytes_at_slice psegsAUS m _ src 0 (Z.to_nat c) SRC ltac:(lia)) as SL.
  cbn [skipn Z.of_nat] in SL. rewrite Z.add_0_r in SL.
  rewrite <- (Z_to_bv_unsigned_id buf).
  eapply (memcpy_ZnA3 80 _ m F fc) with (D := AddrAUS.d_fbytes + P) (Sr := bv_unsigned buf) (n := c)
    (src := firstn (Z.to_nat c) src) (junk := firstn (Z.to_nat c) (skipn (Z.to_nat P) bj)) (spe := sp) (lo := lo)
    (BUF := bv_unsigned buf) (BL := Z.of_nat (length src)).
  1-10: lia.
  1: exact SL.
  1: rewrite firstn_length_le; lia.
  1: refine (rwc_at _ _ _ _ _ _ CB2); lia.
  1: exact MI.
  1: reflexivity.
  1: exact CTX.
  1: exact WB.
  intros t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m' MU' WM' MI' DC SB CTX' WB'.
  fix_ret. lstep.
  rewrite Z_to_bv_unsigned_id.
   
  set (b' := upd_range (s_bytes s) P (firstn (Z.to_nat c) (map bv_unsigned src))).
  assert (FC : file_copy_in s P (map bv_unsigned src) k = with_bytes s b').
  { unfold file_copy_in, FILE_MAX. replace (P <? 1048576) with true by (symmetry; apply Z.ltb_lt; lia).
    rewrite <- HC. reflexivity. }
  unfold s1. rewrite FC.
  pose proof (sys_wf_copy_in s P (map bv_unsigned src) k WF (bytes_range src)) as WF'. rewrite FC in WF'.
   
  pose proof (magree_of_munch psegsAUS _ m m' MU' WM') as MG.
  pose proof (rw_cells_magree psegsAUS _ m m' _ _ MG CB1) as CB1'.
  specialize (CB1' ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; split; [lia | exact (SKO x ltac:(try rewrite <- to_nat_1M in Hx; clear - Hx HPr HC1 FB1 FB2 SK1 SK2; lia))])).
  pose proof (rw_cells_magree psegsAUS _ m m' _ _ MG CB3) as CB3'.
  specialize (CB3' ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; split; [lia | exact (SKO x ltac:(try rewrite <- to_nat_1M in Hx; clear - Hx HPr HC1 FB1 FB2 SK1 SK2; lia))])).
  pose proof (rwc_at _ _ _ (AddrAUS.d_fbytes + P + Z.of_nat (Z.to_nat c)) _ (fb_addr2A P _ (proj1 HPr)) CB3') as CB3''.
  pose proof (rw_cells_CB_merge2 psegsAUS m' (AddrAUS.d_fbytes + P) _ _ _ _ DC CB3'') as M23.
  pose proof (rwc_at _ _ _ (AddrAUS.d_fabsent - 1052672 + Z.of_nat (Z.to_nat P)) _ (fb_addrA P (proj1 HPr)) M23) as M23'.
  pose proof (rw_cells_CB_merge2 psegsAUS m' _ _ _ _ _ CB1' M23') as M.
  pose proof (nat_1M_add P c ltac:(lia) ltac:(lia) ltac:(lia)) as HPC.
  replace (Z.to_nat P + (Z.to_nat c + (1048576 - Z.to_nat P - Z.to_nat c)))%nat with 1048576%nat in M by lia.
  rewrite skipn_skipn in M.
  assert (LB' : length (s_bytes s) = 1048576%nat).
  { destruct WF as (LB & _). rewrite LB. unfold FILE_MAX. exact to_nat_1M. }
  replace (Z.to_nat c + Z.to_nat P)%nat with (Z.to_nat P + Z.to_nat c)%nat in M by lia.
  unfold bj in M.
  rewrite <- (copy_bytes_eq (s_bytes s) src P (Z.to_nat c) ltac:(lia) LB' HPC ltac:(lia)) in M.
  fold b' in M.
   
  pose proof (rw_cells_magree psegsAUS _ m m' _ _ MG CS) as CS'.
  specialize (CS' ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; split; [lia | exact (SKO x ltac:(try rewrite <- to_nat_1M in Hx; clear - Hx HPr HC1 FB1 FB2 SK1 SK2; lia))])).
  assert (SC' : sys_cells psegsAUS AddrAUS.d_fabsent m' (with_bytes s b')).
  { refine (sys_cells_bytes_sink psegsAUS AddrAUS.d_fabsent _ m m' s b' sj WF' MG _ SC M CS').
    intros x Hx Hb Hs. cbn [outside]. unfold FBYTES, SINK in Hb, Hs. split; [lia | exact (SKO x Hx)]. }
  assert (ERR' : rw_cells psegsAUS m' (errno_addr tp) [C4 errv]).
  { refine (rw_cells_magree psegsAUS _ m m' _ _ MG ERR _). intros x Hx. cbn [cells_size csize] in Hx. cbn [outside].
    split; [lia | exact (EFO x ltac:(lia))]. }
  assert (FR' : rw_cells psegsAUS m' (bv_unsigned sp - 80)
                  [CB 8 fj; C8 s7o; C8 s6o; C8 s5o; C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 ra]).
  { refine (rw_cells_magree psegsAUS _ m m' _ _ MG FR _). intros x Hx. cbn [cells_size csize] in Hx. cbn [outside].
    split; [lia | exact (FFO x ltac:(lia))]. }
  pose proof (proj1 (proj1 CTX')) as ST'.
  assert (SRC' : bytes_at psegsAUS m' (bv_unsigned buf) src).
  { refine (bytes_at_magree psegsAUS _ m m' _ _ (magree_of_munch psegsAUS _ m m' MU' WM') SRC _). intros x Hx. cbn [outside]. split; [lia | exact (BFO x Hx)]. }
  eapply evtF_mono.
  - eapply write_at_314A with (src := src) (fj := fj) (s := with_bytes s b') (j := c).
    1: exact FIN.
    1: exact DS.
    1: lia.
    1: lia.
    1: unfold INT64_MAX; lia.
    1: exact K31.
    1: exact KL.
    1: exact SRC'.
    1: unfold PLAN_TAB, SYS_END; exact SEPS.
    1: exact SC'.
    1: exact ERR'.
    1: exact ST'.
    1: exact LO.
    1: exact FR'.
    1: exact MI'.
    1: exact SEP1.
    1: unfold PLAN_TAB, SYS_END; exact SEP2.
    1: unfold PLAN_TAB, SYS_END; exact SEP3.
    1: exact CTX'.
    1: exact WB'.
    1: exact SEPKB.
    1: exact RSTK.
    1: exact RERR.
  - intros ms' HP. unfold tramp_sys_write_postA in HP |- *.
    destruct HP as (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & m'' &
                    EQ & MU'' & WM'' & MI'' & ST'' & SC'' & ER'').
    exists t0'', t1'', t2'', a1'', a2'', a3'', a4'', a5'', a6'', a7'', t3'', t4'', t5'', t6'', m''.
    split; [exact EQ |]. split.
    { refine (munch_trans _ _ _ _ (munch_weaken _ _ m m' _ MU') MU'').
      intros x Hx. exact (wk_post_outside 80 m sp tp lo (AddrAUS.d_fbytes + P) c x CTX ltac:(lia) ltac:(lia) ltac:(lia) Hx). }
    split; [exact (wmono_trans psegsAUS _ _ _ WM' WM'') |].
    exact (conj MI'' (conj ST'' (conj SC'' ER''))).
Qed.

 
Lemma write_copyA : forall ra sp gp tp t0 t1 t2 s2 s3 s4 a0 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 ra'
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (s : sysS) (errv buf : word) (fd k P lo : Z)
    (fj src : list byte) (s0o s1o s2o s3o s4o s5o s6o s7o : word) (d : desc),
  3 <= fd < 67 -> fd_slot s (fd - 3) = d ->
  0 <= P -> 1 <= k -> P + k <= INT64_MAX -> k < 2 ^ 31 -> k <= Z.of_nat (length src) ->
  bytes_at psegsAUS m (bv_unsigned buf) src ->
  (bv_unsigned buf + Z.of_nat (length src) <= PLAN_TAB AddrAUS.d_fabsent \/ SYS_END AddrAUS.d_fabsent <= bv_unsigned buf)%Z ->
  sys_cells psegsAUS AddrAUS.d_fabsent m s ->
  rw_cells psegsAUS m (errno_addr tp) [C4 errv] ->
  stk psegsAUS m lo (bv_unsigned sp - 80) -> (lo <= bv_unsigned sp - 80)%Z ->
  rw_cells psegsAUS m (bv_unsigned sp - 80) [CB 8 fj; C8 s7o; C8 s6o; C8 s5o; C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 ra] ->
  mem_inv psegsAUS m ->
  (errno_addr tp + 4 <= bv_unsigned sp - (80 + 4096) \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (SYS_END AddrAUS.d_fabsent <= bv_unsigned sp - (80 + 4096) \/ bv_unsigned sp <= PLAN_TAB AddrAUS.d_fabsent)%Z ->
  (SYS_END AddrAUS.d_fabsent <= errno_addr tp \/ errno_addr tp + 4 <= PLAN_TAB AddrAUS.d_fabsent)%Z ->
  wk_ctx 80 m sp tp lo -> wk_win m (bv_unsigned buf) (Z.of_nat (length src)) ->
  (bv_unsigned buf + Z.of_nat (length src) <= bv_unsigned sp - (80 + 4096) \/ bv_unsigned sp <= bv_unsigned buf) ->
  rng RNG lo (bv_unsigned sp - lo) -> rng RNG (errno_addr tp) 4 ->
  let s1 := file_copy_in s P (map bv_unsigned src) k in
  evtF psegsAUS RNG (tramp_sys_write_postA ra sp gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 F fc lo m
                k (bv_unsigned errv)
                (set_slot (if P + k >? s_size s1 then with_size s1 (P + k) else s1) (fd - FD_BASE) (set_off d (P + k))))
      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp - 80)) gp tp t0 t1 t2 buf (Z_to_bv 64 k) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
               (Z_to_bv 64 AddrAUS.d_fabsent) (Z_to_bv 64 (AddrAUS.d_fabsent + 24 * (fd - 3) + 104)) (Z_to_bv 64 P)
               s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrAUS.f_tramp_sys_write + 0x2dc))) fc None m (seg_rom psegsAUS)).
Proof.
  intros until d. intros FIN DS HP0 HK HPK K31 KL SRC SEPS SC ERR ST LO FR MI SEP1 SEP2 SEP3 CTX WB SEPKB RSTK RERR s1.
  unfold INT64_MAX in HPK.
  lstep. lstep. if_cases KB; zify_cond KB.
  -  
    apply shiftr20_ne in KB; [| exact HP0].
    assert (FC : s1 = s) by (unfold s1, file_copy_in, FILE_MAX; replace (P <? 1048576) with false by (symmetry; apply Z.ltb_ge; lia);
                             reflexivity).
    rewrite FC. clear FC.
    lstep.
    eapply write_at_314A with (src := src) (fj := fj) (s := s) (j := 0).
    1: exact FIN.
    1: exact DS.
    1-2: lia.
    1: unfold INT64_MAX; lia.
    1: exact K31.
    1: exact KL.
    1: exact SRC.
    1: exact SEPS.
    1: exact SC.
    1: exact ERR.
    1: exact ST.
    1: exact LO.
    1: exact FR.
    1: exact MI.
    1: exact SEP1.
    1: exact SEP2.
    1: exact SEP3.
    1: exact CTX.
    1: exact WB.
    1: exact SEPKB.
    1: exact RSTK.
    1: exact RERR.
  -  
    apply shiftr20_eq in KB; [| exact HP0].
    lstep. lstep. lstep. if_cases KM; zify_cond KM.
    +  
      try rewrite (land_ones_id (1048576 - P) ltac:(lia)) in KM.
      lstep. lstep. lstep. lstep. lstep. lstep.
      eapply write_at_mcA with (src := src) (fj := fj) (c := 1048576 - P).
      1: exact FIN.
      1: exact DS.
      1-2: lia.
      1: unfold INT64_MAX; lia.
      1: exact K31.
      1: unfold zmin; replace (1048576 - P <? k) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity.
      1: exact KL.
      1: exact SRC.
      1: exact SEPS.
      1: exact SC.
      1: exact ERR.
      1: exact ST.
      1: exact LO.
      1: exact FR.
      1: exact MI.
      1: exact SEP1.
      1: exact SEP2.
      1: exact SEP3.
      1: exact CTX.
      1: exact WB.
      1: exact SEPKB.
      1: exact RSTK.
      1: exact RERR.
    +  
      try rewrite (land_ones_id (1048576 - P) ltac:(lia)) in KM.
      lstep. lstep. lstep. lstep. lstep. lstep. lstep.
      eapply write_at_mcA with (src := src) (fj := fj) (c := k).
      1: exact FIN.
      1: exact DS.
      1-2: lia.
      1: unfold INT64_MAX; lia.
      1: exact K31.
      1: unfold zmin; replace (1048576 - P <? k) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity.
      1: exact KL.
      1: exact SRC.
      1: exact SEPS.
      1: exact SC.
      1: exact ERR.
      1: exact ST.
      1: exact LO.
      1: exact FR.
      1: exact MI.
      1: exact SEP1.
      1: exact SEP2.
      1: exact SEP3.
      1: exact CTX.
      1: exact WB.
      1: exact SEPKB.
      1: exact RSTK.
      1: exact RERR.
Qed.

 
Definition write_rest_A (X : sysS -> Z -> Z -> bool -> Z -> Prop) : Prop :=
  forall ra sp gp tp t0 t1 t2 s0o s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5o s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (s : sysS) (errv buf : word) (fd n en lo : Z)
    (src fj : list byte),
  X s fd n (bv_unsigned buf =? 0) en ->
  sys_cells psegsAUS AddrAUS.d_fabsent m s ->
  rw_cells psegsAUS m (errno_addr tp) [C4 errv] ->
  stk psegsAUS m lo (bv_unsigned sp - 80) -> (lo <= bv_unsigned sp - 80)%Z ->
  rw_cells psegsAUS m (bv_unsigned sp - 80) [CB 8 fj; C8 s7; C8 s6; C8 s5o; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0o; C8 ra] ->
  a0 = Z_to_bv 64 fd -> (- 2 ^ 31 <= fd < 2 ^ 31)%Z ->
  a1 = Z_to_bv 64 en -> (en = -1 \/ 0 <= en < 256)%Z ->
  a2 = Z_to_bv 64 n -> (0 <= n < 2 ^ 64)%Z ->
  (bv_unsigned buf <> 0%Z -> bytes_at psegsAUS m (bv_unsigned buf) src /\ length src = Z.to_nat (write_src_len n)) ->
  mem_inv psegsAUS m ->
  (errno_addr tp + 4 <= bv_unsigned sp - (80 + 4096) \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (SYS_END AddrAUS.d_fabsent <= bv_unsigned sp - (80 + 4096) \/ bv_unsigned sp <= PLAN_TAB AddrAUS.d_fabsent)%Z ->
  (SYS_END AddrAUS.d_fabsent <= errno_addr tp \/ errno_addr tp + 4 <= PLAN_TAB AddrAUS.d_fabsent)%Z ->
  (bv_unsigned buf <> 0%Z ->
     (bv_unsigned buf + write_src_len n <= PLAN_TAB AddrAUS.d_fabsent \/ SYS_END AddrAUS.d_fabsent <= bv_unsigned buf)%Z /\
     (bv_unsigned buf + write_src_len n <= bv_unsigned sp - (80 + 4096) \/ bv_unsigned sp <= bv_unsigned buf)%Z /\
     (bv_unsigned buf + write_src_len n <= errno_addr tp \/ errno_addr tp + 4 <= bv_unsigned buf)%Z) ->
  (164 <= bv_unsigned tp)%Z ->
  wk_ctx 80 m sp tp lo ->
  (bv_unsigned buf <> 0%Z -> buf_asanA m RNG (bv_unsigned buf) (write_src_len n)) ->
  rng RNG lo (bv_unsigned sp - lo) -> rng RNG (errno_addr tp) 4 ->
  let '(r, e', s') := write_body s (bv_unsigned errv) fd (map bv_unsigned src) n (bv_unsigned buf =? 0) en in
  evtF psegsAUS RNG (tramp_sys_write_postA ra sp gp tp s0o s1 s2 s3 s4 s5o s6 s7 s8 s9 s10 s11 F fc lo m
                r e' s')
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp - 80)) gp tp t0 t1 t2 buf s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
               (Z_to_bv 64 AddrAUS.d_fabsent) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrAUS.f_tramp_sys_write + 0x78))) fc None m (seg_rom psegsAUS)).


End WkA.
