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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import WriteKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section RkA.
Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
Variable RNG : footprint.
Hypothesis RIMG : rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo).

Local Notation PT := (PLAN_TAB AddrAUS.d_fabsent).
Local Notation SE := (SYS_END AddrAUS.d_fabsent).
Local Notation wk_ctx := (WriteKitA.wk_ctx RNG).
Local Notation wk_win := (WriteKitA.wk_win RNG).
Local Notation wk_icpt := (WriteKitA.wk_icpt RNG).
Local Notation wk_cwin := WriteKitA.wk_cwin.

 
Lemma rk_rt_apart_sub : forall B L D n, buf_rt_apartA B L -> B <= D -> D + n <= B + L -> 0 < n -> buf_rt_apartA D n.
Proof.
  intros B L D n [Z0 | (RP & R1 & R2 & R3)] H1 H2 HN; [exfalso; clear - Z0 H1 H2 HN; lia |].
  right. split; [intros x Hx; pose proof (RP x Hx) as RPx; clear - RPx H1 H2; lia |].
  split; [clear - R1 H1 H2; lia |]. split; [clear - R2 H1 H2; lia | clear - R3 H1 H2; lia].
Qed.

 
Lemma rk_icpt_keep : forall (m m' : word -> option byte) SP lo D n,
  wk_icpt m SP lo -> 0 < n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng D n -> buf_rt_apartA D n ->
  munch ((D, D + n) :: wk_cwin SP) m m' -> wmono psegsAUS m m' ->
  stk psegsAUS m' lo SP -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 psegsAUS m' SP 4096 -> wk_icpt m' SP lo.
Proof.
  intros m m' SP lo D n (ST & IHI & LO & HML & S47 & S16 & SZK & RT & RTI & RSTK) N0 ARD RTAP MU WM ST' SZK'.
  unfold WriteKitA.wk_cwin in MU.
  pose proof HML as HMLu. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in HMLu.
  lazymatch type of MU with munch [_; _; (?SLO, ?SHI)] _ _ =>
    assert (SHIV : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB <= SLO /\ SHI <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO)
      by (clear - HMLu S47;
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in *;
          rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
          rewrite !Z2Nat.id by (Z.div_mod_to_equations; lia);
          split; Z.div_mod_to_equations; lia)
  end.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in SHIV.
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
  exact (conj ST' (conj IHI (conj LO (conj HML (conj S47 (conj S16 (conj SZK' (conj RT' (conj RTI' RSTK))))))))).
Qed.

 
Lemma rk_ctx_call : forall FR (m m' : word -> option byte) (sp tp : word) lo D n,
  wk_ctx FR m sp tp lo -> 0 < FR -> FR mod 16 = 0 -> 0 < n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng D n ->
  (SE <= bv_unsigned sp - (FR + 4096) \/ bv_unsigned sp <= PT) ->
  munch ((D, D + n) :: wk_cwin (bv_unsigned sp - FR)) m m' -> wmono psegsAUS m m' ->
  wk_icpt m' (bv_unsigned sp - FR) lo -> wk_ctx FR m' sp tp lo.
Proof.
  intros FR m m' sp tp lo D n (ICP & SZF & S47E & WST & AME) HFR FR16 HN ARD SEP MU WM ICP'.
  pose proof ICP as (_ & _ & _ & HML & S47 & S16 & _).
  pose proof ICP' as (_ & _ & _ & _ & _ & _ & SZK' & _).
  pose proof (proj1 (proj1 (proj2 WST))) as ARS.
  assert (L0 : 0 < SE - PT)
    by (pose proof WriteKitA.wk_sink_stat as (K1 & K2); clear - K1 K2; lia).
  split; [exact ICP' |]. split; [| split; [exact S47E | split; [| exact AME]]].
  2: { eapply (WriteKitA.wk_win_keep RNG m m' PT (SE - PT) D n (bv_unsigned sp - FR) WST L0 HN ARD HML S47 S16);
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
    pose proof (WriteKitA.wk_frame_shadow (bv_unsigned sp - FR) FR i HFR FR16 S16 HML ltac:(clear - S47E; lia) Hi)
      as (F1 & F2).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng in ARD. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in F1, ARD.
    unfold WriteKitA.wk_cwin. cbn [outside]. repeat split; try exact I; clear - F1 F2 ARD HMLu HN; lia. }
  replace (bv_unsigned sp - (FR + 4096)) with (bv_unsigned sp - FR - 4096) by lia.
  replace (FR + 4096) with (4096 + FR) by lia.
  apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_app psegsAUS m' (bv_unsigned sp - FR - 4096) 4096 FR);
    [ | | | | | | exact SZK'
    | replace (bv_unsigned sp - FR - 4096 + 4096) with (bv_unsigned sp - FR) by lia; exact FRSH ];
    clear - HMLu S47E S16 FR16 HFR; first [lia | Z.div_mod_to_equations; lia].
Qed.



Lemma memset_ZnA3 : forall (FR : Z) (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (D n lo BUF BL : Z) (junk : list byte) (spe : word),
  0 < FR -> FR mod 16 = 0 -> 0 < n -> BUF <= D -> D + n <= BUF + BL ->
  (SE <= bv_unsigned spe - (FR + 4096) \/ bv_unsigned spe <= PT) ->
  (BUF + BL <= bv_unsigned spe - (FR + 4096) \/ bv_unsigned spe <= BUF) ->
  rw_cells psegsAUS m D [CB (Z.to_nat n) junk] -> mem_inv psegsAUS m ->
  sp = Z_to_bv 64 (bv_unsigned spe - FR) ->
  wk_ctx FR m spe tp lo -> wk_win m BUF BL -> buf_rt_apartA BUF BL ->
  (forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : word -> option byte),
     munch ((D, D + n) :: wk_cwin (bv_unsigned spe - FR)) m m' ->
     wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
     rw_cells psegsAUS m' D [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))] ->
     wk_ctx FR m' spe tp lo -> wk_win m' BUF BL ->
     evtF psegsAUS RNG Q (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 D) a1' a2' a3' a4' a5' a6' a7'
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           F (ret_pc ra) fc None m' (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 0) (Z_to_bv 64 n) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrAUS.f___interceptor_trampoline_memset) fc None m (seg_rom psegsAUS)).
Proof.
  intros until spe. intros HFR FR16 N0 B1 B2 SEPS SEPB DST MI SPE CTX WB RTAP K.
  pose proof CTX as (ICP & SZF & S47E & WST & AME).
  pose proof ICP as (ST & IHI & LO & HML & S47 & S16 & SZK & RT & RTI & RSTK).
  pose proof (proj1 (proj1 (proj2 WB))) as ARB.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng in ARB. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in ARB.
  assert (BL0 : 0 < BL) by (clear - N0 B1 B2; lia).
  assert (ARD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng D n)
    by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO; clear - ARB N0 B1 B2; lia).
  pose proof (WriteKitA.wk_win_sub RNG m BUF BL D n WB ltac:(clear - ARB; lia) B1 N0 B2 ltac:(clear - ARB; lia))
    as (SZD & AWD & WSD & RND).
  assert (MAPS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m (bv_unsigned spe - FR - 4096) 4096)
    by (eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.stk_mapped m lo (bv_unsigned spe - FR)); [exact ST | exact IHI | lia | lia]).
  assert (SEPD : D + n <= bv_unsigned spe - FR - 4096 \/ bv_unsigned spe - FR <= D)
    by (clear - SEPB B1 B2 HFR; lia).
  eapply evtF_cut.
  { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_imemsetXF.imemsetA_spec RNG ra sp gp tp t0 t1 t2 s0 s1 _ _ _ a3 a4 a5 a6 a7
              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo (bv_unsigned spe - FR) D 0 (Z.to_nat n) junk);
      rewrite ?Z2Nat.id by lia;
      first [ reflexivity | eassumption | (clear - ARB N0 B1 B2; lia) ]. }
  cbv beta. intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' &
                         E & MU & WM & MI' & DC & SZK' & ST').
  subst ms'. rewrite ?Z2Nat.id in MU by lia. change (0 mod 256) with 0 in DC.
  assert (MU3 : munch ((D, D + n) :: wk_cwin (bv_unsigned spe - FR)) m m')
    by (refine (munch_weaken _ _ m m' _ MU); intros x Hx; unfold WriteKitA.wk_cwin in Hx; cbn [outside] in Hx |- *;
        destruct Hx as (H1 & H2 & _); exact (conj H1 (conj H2 I))).
  pose proof (rk_icpt_keep m m' (bv_unsigned spe - FR) lo D n ICP N0 ARD (rk_rt_apart_sub BUF BL D n RTAP B1 B2 N0)
                MU3 WM ST' SZK') as ICP'.
  eapply K; [exact MU3 | exact WM | exact MI' | exact DC | | ].
  - exact (rk_ctx_call FR m m' spe tp lo D n CTX HFR FR16 N0 ARD SEPS MU3 WM ICP').
  - eapply (WriteKitA.wk_win_keep RNG m m' BUF BL D n (bv_unsigned spe - FR) WB BL0 N0 ARD HML S47 S16);
      [clear - SEPB HFR; lia | exact MU3 | exact WM].
Qed.



Lemma memcpy_ZnA4 : forall (FR : Z) (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 dst : word)
    (Sr n lo BL : Z) (src junk : list byte) (spe : word),
  0 < FR -> FR mod 16 = 0 -> 0 < n -> n <= BL -> PT <= Sr -> Sr + n <= SE ->
  (Sr + n <= bv_unsigned dst \/ bv_unsigned dst + n <= Sr) ->
  (SE <= bv_unsigned spe - (FR + 4096) \/ bv_unsigned spe <= PT) ->
  (bv_unsigned dst + BL <= bv_unsigned spe - (FR + 4096) \/ bv_unsigned spe <= bv_unsigned dst) ->
  bytes_at psegsAUS m Sr src -> length src = Z.to_nat n -> rw_cells psegsAUS m (bv_unsigned dst) [CB (Z.to_nat n) junk] ->
  mem_inv psegsAUS m -> sp = Z_to_bv 64 (bv_unsigned spe - FR) ->
  wk_ctx FR m spe tp lo -> wk_win m (bv_unsigned dst) BL -> buf_rt_apartA (bv_unsigned dst) BL ->
  (forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : word -> option byte),
     munch ((bv_unsigned dst, bv_unsigned dst + n) :: wk_cwin (bv_unsigned spe - FR)) m m' ->
     wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
     rw_cells psegsAUS m' (bv_unsigned dst) [CB (Z.to_nat n) src] -> bytes_at psegsAUS m' Sr src ->
     wk_ctx FR m' spe tp lo -> wk_win m' (bv_unsigned dst) BL ->
     evtF psegsAUS RNG Q (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 dst a1' a2' a3' a4' a5' a6' a7'
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           F (ret_pc ra) fc None m' (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 dst (Z_to_bv 64 Sr) (Z_to_bv 64 n) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.A6A_IMEMCPY_TR) fc None m (seg_rom psegsAUS)).
Proof.
  intros until spe. intros HFR FR16 N0 NL S1 S2 SEP SEPS SEPB SRC LEN DST MI SPE CTX WB RTAP K.
  pose proof CTX as (ICP & SZF & S47E & WST & AME).
  pose proof ICP as (_ & _ & _ & HML & S47 & S16 & _).
  pose proof (proj1 (proj1 (proj2 WST))) as ARS. pose proof (proj1 (proj1 (proj2 WB))) as ARB.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng in ARS, ARB. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in ARS, ARB.
  assert (ARD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng (bv_unsigned dst) n)
    by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO; clear - ARB N0 NL; lia).
  assert (BL0 : 0 < BL) by (clear - N0 NL; lia).
  rewrite <- (Z_to_bv_unsigned_id dst).
  eapply (WriteKitA.memcpy_ZnA2 RNG RIMG Q m F fc) with (D := bv_unsigned dst) (Sr := Sr) (n := n) (lo := lo)
    (SP := bv_unsigned spe - FR) (src := src) (junk := junk).
  1-5: (clear - ARS ARB N0 NL S1 S2; lia).
  1: exact SRC.
  1: exact LEN.
  1: exact DST.
  1: exact SEP.
  1: exact MI.
  1: exact SPE.
  1: exact ICP.
  1: exact (WriteKitA.wk_win_sub RNG m PT (SE - PT) Sr n WST ltac:(clear - ARS; lia) S1 N0 ltac:(clear - S2; lia)
              ltac:(clear - ARS; lia)).
  1: exact (WriteKitA.wk_win_sub RNG m (bv_unsigned dst) BL (bv_unsigned dst) n WB ltac:(clear - ARB; lia)
              ltac:(lia) N0 ltac:(clear - NL; lia) ltac:(clear - ARB; lia)).
  1: (clear - SEPB NL HFR; lia).
  1: (clear - SEPS S1 S2 HFR; lia).
  1: exact (rk_rt_apart_sub (bv_unsigned dst) BL (bv_unsigned dst) n RTAP ltac:(lia) ltac:(clear - NL; lia) N0).
  intros t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m' MU WM MI' DC SB ICP' WS' WD'.
  rewrite (Z_to_bv_unsigned_id dst).
  eapply K; [exact MU | exact WM | exact MI' | exact DC | exact SB | | ].
  - exact (rk_ctx_call FR m m' spe tp lo (bv_unsigned dst) n CTX HFR FR16 N0 ARD SEPS MU WM ICP').
  - eapply (WriteKitA.wk_win_keep RNG m m' (bv_unsigned dst) BL (bv_unsigned dst) n (bv_unsigned spe - FR) WB BL0 N0 ARD
              HML S47 S16); [clear - SEPB HFR; lia | exact MU | exact WM].
Qed.

 
Lemma rk_post_outside : forall FR (m : word -> option byte) (sp tp : word) lo B L D n x, wk_ctx FR m sp tp lo ->
  0 < FR -> B <= D -> D + n <= B + L ->
  outside [(bv_unsigned sp - (FR + 4096), bv_unsigned sp); (PT, SE); (B, B + L); (errno_addr tp, errno_addr tp + 4);
           stk_shadow_ivlA sp (FR + 4096)] x ->
  outside ((D, D + n) :: wk_cwin (bv_unsigned sp - FR)) x.
Proof.
  intros FR m sp tp lo B L D n x (ICP & _ & S47E & _) HFR D1 D2 OUT.
  pose proof ICP as (_ & _ & _ & HML & _).
  unfold stk_shadow_ivlA in OUT. unfold WriteKitA.wk_cwin. cbn [outside] in OUT |- *.
  destruct OUT as (O1 & _ & O3 & _ & O5 & _).
  repeat split; try exact I; [clear - O3 D1 D2; lia | clear - O1 HFR; lia |].
  clear - O5 HFR HML S47E.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in *.
  rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
  Z.div_mod_to_equations; lia.
Qed.

 
Local Ltac wk_shz_close m MU CTX :=
  let ICP := fresh "ICP" in let SZF := fresh "SZF" in let S47E := fresh "S47E" in let AME := fresh "AME" in
  let HMLu := fresh "HMLu" in
  pose proof CTX as (ICP & SZF & S47E & _ & AME); pose proof ICP as (_ & _ & _ & HMLu & _);
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in HMLu; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in AME;
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 in SZF |- *;
  lazymatch type of MU with munch ?W m ?m1 =>
    refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS W m m1 _ _ _ _ _ _ SZF MU);
    [ lia | lia | lia
    | let x := fresh "x" in let Hx := fresh "Hx" in
      intros x Hx; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in Hx; cbn [outside];
      repeat split; try exact I; lia ]
  end.

 
Local Ltac fix_ret :=
  match goal with |- context [ret_pc (Z_to_bv 64 ?x)] =>
    replace (ret_pc (Z_to_bv 64 x)) with (Z_to_bv 64 x) by (symmetry; apply ret_pc_even; [lia | reflexivity])
  end.

 
Lemma read_tailA : forall ra sp gp tp t0 t1 t2 s1 s2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra'
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (s : sysS) (errv buf : word) (fd k lo L : Z)
    (junk : list byte) (bs : list Z) (s0o s1o s2o s3o s4o : word) (d : desc),
  3 <= fd < 67 -> fd_slot s (fd - 3) = d -> - 2 ^ 63 <= d_off d -> 0 <= k -> d_off d + k < 2 ^ 63 ->
  sys_cells psegsAUS AddrAUS.d_fabsent m s ->
  rw_cells psegsAUS m (errno_addr tp) [C4 errv] ->
  stk psegsAUS m lo (bv_unsigned sp - 48) -> (lo <= bv_unsigned sp - 48)%Z ->
  rw_cells psegsAUS m (bv_unsigned sp - 48) [C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 ra] ->
  mem_inv psegsAUS m ->
  (bv_unsigned buf <> 0 ->
     rw_cells psegsAUS m (bv_unsigned buf) [CB (length bs) (map (Z_to_bv 8) bs); CB (Z.to_nat L - length bs) (skipn (length bs) junk)]) ->
  (errno_addr tp + 4 <= bv_unsigned sp - (48 + 4096) \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (SYS_END AddrAUS.d_fabsent <= bv_unsigned sp - (48 + 4096) \/ bv_unsigned sp <= PLAN_TAB AddrAUS.d_fabsent)%Z ->
  (SYS_END AddrAUS.d_fabsent <= errno_addr tp \/ errno_addr tp + 4 <= PLAN_TAB AddrAUS.d_fabsent)%Z ->
  (bv_unsigned buf <> 0%Z ->
     (bv_unsigned buf + L <= PLAN_TAB AddrAUS.d_fabsent \/ SYS_END AddrAUS.d_fabsent <= bv_unsigned buf)%Z /\
     (bv_unsigned buf + L <= bv_unsigned sp - (48 + 4096) \/ bv_unsigned sp <= bv_unsigned buf)%Z /\
     (bv_unsigned buf + L <= errno_addr tp \/ errno_addr tp + 4 <= bv_unsigned buf)%Z) ->
  Z.of_nat (length bs) <= L ->
  wk_ctx 48 m sp tp lo ->
  rng RNG lo (bv_unsigned sp - lo) -> rng RNG (errno_addr tp) 4 ->
  evtF psegsAUS RNG (tramp_sys_read_postA ra sp gp tp s0o s1o s2o s3o s4o s5 s6 s7 s8 s9 s10 s11 F fc lo
                (bv_unsigned buf) L junk m k (bv_unsigned errv) bs (set_slot s (fd - FD_BASE) (set_off d (d_off d + k))))
      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0 t1 t2 buf s1 a0 a1 a2 a3 a4 a5 a6 a7 s2
               (Z_to_bv 64 (AddrAUS.d_fabsent + 24 * (fd - 3))) (Z_to_bv 64 k) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrAUS.f_tramp_sys_read + 0x244))) fc None m (seg_rom psegsAUS)).
Proof.
  intros until d. intros FIN DS HP0 HK0 HPK SC ERR ST LO FR MI BUF SEP1 SEP2 SEP3 SEPB LB CTX RSTK RERR.
  pose proof SC as SC0. pose proof (conj SC I) as SCK. destruct SC as (_ & _ & _ & _ & _ & WF).
  unfold SYS_END, PLAN_TAB, FBYTES, SINK in SEP2, SEP3, SEPB.
  assert (Hi : 0 <= fd - 3 < NFD) by (unfold NFD; lia).
  pose proof (fd_slot_ok s (fd - 3) WF Hi) as OKD. rewrite DS in OKD.
  apply (proj1 (sys_cells_slot psegsAUS AddrAUS.d_fabsent m s (fd - 3) WF Hi)) in SC0.
  destruct SC0 as (_ & _ & _ & _ & _ & _ & CD & _ & _ & _ & _ & _).
  rewrite DS in CD. destruct d as [du da dst dcx doff]. unfold desc_ok in OKD.
  cbn [d_used d_acc d_status d_cloexec d_off] in OKD, HP0, HPK |- *.
  unfold desc_cells in CD. cbn [d_used d_acc d_status d_cloexec d_off] in CD.
  replace (AddrAUS.d_fabsent + 88 + 24 * (fd - 3)) with (AddrAUS.d_fabsent + 24 * (fd - 3) + 88) in CD by lia.
  pose proof (conj ERR I) as ERRK. clear ERR.
  pose proof (conj BUF I) as BUFK. clear BUF.
  pose proof (munch_refl [(bv_unsigned sp - READ_DEPTH_A, bv_unsigned sp); (addr! (AddrAUS.d_fabsent - 1054208), addr! (AddrAUS.d_fabsent + 1624));
                          (bv_unsigned buf, bv_unsigned buf + L); (errno_addr tp, errno_addr tp + 4);
                          stk_shadow_ivlA sp READ_DEPTH_A]%Z m) as MU.
  unfold stk_shadow_ivlA, READ_DEPTH_A, READ_DEPTH, SYS_ICPT_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in MU.
  pose proof (wmono_refl psegsAUS m) as WM.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp);
                          (AddrAUS.d_fabsent + 24 * (fd - 3) + 104, AddrAUS.d_fabsent + 24 * (fd - 3) + 112)]%Z m) as MU3.
  lstep. lstep. lstep. lstep. lstep.
  lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep.
  release_frame FR ST (bv_unsigned sp).
  try (replace (bv_unsigned sp - 48 + 48) with (bv_unsigned sp) by lia; rewrite (Z_to_bv_unsigned_id sp)).
  apply evtF_done. unfold tramp_sys_read_postA.
  do 15 eexists. split; [rewrite ?Z_to_bv_land_ones; reflexivity |].
  split; [exact MU |]. split; [exact WM |]. split; [exact MI |]. split; [exact ST |].
  lazymatch type of MU3 with munch ?W3 m ?m1 => pose proof (magree_of_munch psegsAUS W3 m m1 MU3 WM) as MG3 end.
  split; [| split; [| split]].
  - unfold FD_BASE.
    refine (sys_cells_set_slot psegsAUS AddrAUS.d_fabsent _ m _ s (fd - 3) _ WF Hi _ MG3 _ (proj1 SCK) _).
    + unfold desc_ok, set_off; cbn [d_used d_acc d_status d_cloexec d_off].
      destruct OKD as (O1 & O2 & O3 & O4 & O5); repeat split; lia.
    + intros a Ha Hn. unfold PLAN_TAB, SYS_END in Ha. cbn [outside].
      split; [| split; [| exact I]]; [destruct SEP2; lia | lia].
    + unfold desc_cells, set_off; cbn [d_used d_acc d_status d_cloexec d_off]. rewrite ?Z_to_bv_land_ones.
      refine (rwc_at _ _ _ _ _ _ CD). lia.
  - rewrite Z_to_bv_unsigned_id.
    refine (rw_cells_magree psegsAUS _ m _ _ _ MG3 (proj1 ERRK) _).
    intros a Ha. cbn [cells_size csize] in Ha. cbn [outside].
    split; [| split; [| exact I]]; [destruct SEP1; lia | destruct SEP3; lia].
  - intro HB.
    refine (rw_cells_magree psegsAUS _ m _ _ _ MG3 (proj1 BUFK HB) _).
    intros a Ha. destruct (SEPB HB) as (SB1 & SB2 & SB3). cbn [cells_size csize] in Ha.
    rewrite ?length_map in Ha. cbn [outside].
    split; [| split; [| exact I]]; [destruct SB2; lia | destruct SB1; lia].
  - wk_shz_close m MU3 CTX.
Qed.

 
Lemma zero_lastA : forall (Q : machine_state -> Prop) ra sp gp tp t0 t1 t2 s2 s3 a0 a1 a2 a3 a4 a5 a6 a7
    s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (buf : word)
    (zs : list byte) (k j L lo : Z) (spe : word),
  k - j < 4096 -> 0 <= j < k -> bv_unsigned buf + k <= 2 ^ 64 -> k < 2 ^ 31 ->
  rw_cells psegsAUS m (bv_unsigned buf + j) [CB (Z.to_nat (k - j)) zs] ->
  mem_inv psegsAUS m ->
  sp = Z_to_bv 64 (bv_unsigned spe - 48) ->
  wk_ctx 48 m spe tp lo -> wk_win m (bv_unsigned buf) L -> buf_rt_apartA (bv_unsigned buf) L -> k <= L ->
  (SE <= bv_unsigned spe - (48 + 4096) \/ bv_unsigned spe <= PT) ->
  (bv_unsigned buf + L <= bv_unsigned spe - (48 + 4096) \/ bv_unsigned spe <= bv_unsigned buf) ->
  (forall ra' t0' t1' t2' s2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m',
     munch ((bv_unsigned buf + j, bv_unsigned buf + k) :: wk_cwin (bv_unsigned spe - 48)) m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
     rw_cells psegsAUS m' (bv_unsigned buf + j) [CB (Z.to_nat (k - j)) (repeat (Z_to_bv 8 0) (Z.to_nat (k - j)))] ->
     wk_ctx 48 m' spe tp lo -> wk_win m' (bv_unsigned buf) L ->
     evtF psegsAUS RNG Q (MS (mkR ra' sp gp tp t0' t1' t2' buf (Z_to_bv 64 k) a0' a1' a2' a3' a4' a5' a6' a7'
                       s2' s3 (Z_to_bv 64 k) s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                   F (Z_to_bv 64 (addr! (AddrAUS.f_tramp_sys_read + 0x244))) fc None m' (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR ra sp gp tp t0 t1 t2 buf (Z_to_bv 64 j) a0 a1 a2 a3 a4 a5 a6 a7
                    s2 s3 (Z_to_bv 64 k) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 (addr! (AddrAUS.f_tramp_sys_read + 0x21c))) fc None m (seg_rom psegsAUS)).
Proof.
  intros until spe. intros KJ JK KB K31 ZS MI SPE CTX WB RTAP KLE SEPK2 SEPKB K.
  pose proof (bv_unsigned_in_range 64 buf) as BR. unfold bv_modulus in BR. change (2 ^ Z.of_N 64) with (2 ^ 64) in BR.
  lstep. lstep. lstep. if_cases KC; zify_cond KC.
  2: { exfalso. lia. }
  lstep. lstep. lstep. lstep.
  eapply (memset_ZnA3 48 Q m F fc) with (D := bv_unsigned buf + j) (n := k - j) (junk := zs) (spe := spe) (lo := lo)
    (BUF := bv_unsigned buf) (BL := L).
  1-7: lia.
  1: exact ZS.
  1: exact MI.
  1: exact SPE.
  1: exact CTX.
  1: exact WB.
  1: exact RTAP.
  intros t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m' MU' WM' MI' DC CTX' WB'.
  fix_ret.
  lstep. lstep. if_cases KX; zify_cond KX.
  + exfalso. lia.
  + replace (k - j + j) with k by lia.
    replace (bv_unsigned buf + j + (k - j)) with (bv_unsigned buf + k) in MU' by lia.
    eapply K; [exact MU' | exact WM' | exact MI' | exact DC | exact CTX' | exact WB'].
Qed.

 
Lemma zero_loopA : forall (Q : machine_state -> Prop) (nn : nat) ra sp gp tp t0 t1 t2 s2 s3 a0 a1 a2 a3 a4 a5 a6 a7
    s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (buf : word)
    (zs : list byte) (k j L lo : Z) (spe : word),
  k - j < 4096 * Z.of_nat nn -> 0 <= j < k -> bv_unsigned buf + k <= 2 ^ 64 -> k < 2 ^ 31 ->
  rw_cells psegsAUS m (bv_unsigned buf + j) [CB (Z.to_nat (k - j)) zs] ->
  mem_inv psegsAUS m ->
  sp = Z_to_bv 64 (bv_unsigned spe - 48) ->
  wk_ctx 48 m spe tp lo -> wk_win m (bv_unsigned buf) L -> buf_rt_apartA (bv_unsigned buf) L -> k <= L ->
  (SE <= bv_unsigned spe - (48 + 4096) \/ bv_unsigned spe <= PT) ->
  (bv_unsigned buf + L <= bv_unsigned spe - (48 + 4096) \/ bv_unsigned spe <= bv_unsigned buf) ->
  (forall ra' t0' t1' t2' s2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m',
     munch ((bv_unsigned buf + j, bv_unsigned buf + k) :: wk_cwin (bv_unsigned spe - 48)) m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
     rw_cells psegsAUS m' (bv_unsigned buf + j) [CB (Z.to_nat (k - j)) (repeat (Z_to_bv 8 0) (Z.to_nat (k - j)))] ->
     wk_ctx 48 m' spe tp lo -> wk_win m' (bv_unsigned buf) L ->
     evtF psegsAUS RNG Q (MS (mkR ra' sp gp tp t0' t1' t2' buf (Z_to_bv 64 k) a0' a1' a2' a3' a4' a5' a6' a7'
                       s2' s3 (Z_to_bv 64 k) s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                   F (Z_to_bv 64 (addr! (AddrAUS.f_tramp_sys_read + 0x244))) fc None m' (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR ra sp gp tp t0 t1 t2 buf (Z_to_bv 64 j) a0 a1 a2 a3 a4 a5 a6 a7
                    s2 s3 (Z_to_bv 64 k) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 (addr! (AddrAUS.f_tramp_sys_read + 0x21c))) fc None m (seg_rom psegsAUS)).
Proof.
  intros Q nn. induction nn as [| nn IH]; intros until spe; intros KJ JK KB K31 ZS MI SPE CTX WB RTAP KLE SEPK2 SEPKB K.
  { exfalso. cbn [Z.of_nat] in KJ. lia. }
  destruct (Z_lt_le_dec (k - j) 4096) as [KL4 | KG4].
  { eapply zero_lastA; [exact KL4 | exact JK | exact KB | exact K31 | exact ZS | exact MI | exact SPE | exact CTX
                      | exact WB | exact RTAP | exact KLE | exact SEPK2 | exact SEPKB | exact K]. }
  pose proof (bv_unsigned_in_range 64 buf) as BR. unfold bv_modulus in BR. change (2 ^ Z.of_N 64) with (2 ^ 64) in BR.
  pose proof (WriteKitA.wk_bfo RNG 48 m spe tp lo _ _ CTX WB ltac:(lia) ltac:(lia) SEPKB) as BFO.
  lstep. lstep. lstep. if_cases KC; zify_cond KC.
  - exfalso. lia.
  -  
    lstep. lstep. lstep. lstep. lstep.
    destruct (rw_cells_CB_split2 psegsAUS m (bv_unsigned buf + j) (Z.to_nat (k - j)) zs 4096 ltac:(lia) ZS) as [Z1 Z2].
    eapply (memset_ZnA3 48 Q m F fc) with (D := bv_unsigned buf + j) (n := 4096) (junk := firstn 4096 zs) (spe := spe) (lo := lo)
      (BUF := bv_unsigned buf) (BL := L).
    1-7: lia.
    1: exact Z1.
    1: exact MI.
    1: exact SPE.
    1: exact CTX.
    1: exact WB.
    1: exact RTAP.
    intros t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m' MU' WM' MI' DC CTX' WB'.
    pose proof (rw_cells_magree psegsAUS _ m m' _ _ (magree_of_munch psegsAUS _ m m' MU' WM') Z2) as Z2'.
    specialize (Z2' ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; split; [lia | exact (BFO x ltac:(lia))])).
    replace (bv_unsigned buf + j + Z.of_nat 4096) with (bv_unsigned buf + (4096 + j)) in Z2' by lia.
    replace (Z.to_nat (k - j) - 4096)%nat with (Z.to_nat (k - (4096 + j))) in Z2' by lia.
    assert (MUc : munch ((bv_unsigned buf + j, bv_unsigned buf + k) :: wk_cwin (bv_unsigned spe - 48)) m m').
    { refine (munch_weaken _ _ m m' _ MU'). intros x [Hx Hr]. cbn [outside]. split; [lia | exact Hr]. }
    clear MU' Z1 Z2 ZS.
    fix_ret.
    lstep. lstep. if_cases KX; zify_cond KX.
    +  
      eapply IH with (j := 4096 + j) (zs := skipn 4096 zs).
      1: (rewrite Nat2Z.inj_succ in KJ; lia).
      1-3: lia.
      1: exact Z2'.
      1: exact MI'.
      1: exact SPE.
      1: exact CTX'.
      1: exact WB'.
      1: exact RTAP.
      1: exact KLE.
      1: exact SEPK2.
      1: exact SEPKB.
      intros ra'' t0'' t1'' t2'' s2'' a0'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' m'' MU'' WM'' MI'' ZZ CTX'' WB''.
      pose proof (rw_cells_magree psegsAUS _ m' m'' _ _ (magree_of_munch psegsAUS _ m' m'' MU'' WM'') DC) as DC'.
      specialize (DC' ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; split; [lia | exact (BFO x ltac:(lia))])).
      replace (bv_unsigned buf + (4096 + j)) with (bv_unsigned buf + j + Z.of_nat 4096) in ZZ by lia.
      pose proof (rw_cells_CB_merge2 psegsAUS m'' (bv_unsigned buf + j) _ _ _ _ DC' ZZ) as ZM.
      rewrite <- repeat_app in ZM.
      replace (Z.to_nat 4096 + Z.to_nat (k - (4096 + j)))%nat with (Z.to_nat (k - j)) in ZM by lia.
      eapply K; [| exact (wmono_trans psegsAUS _ _ _ WM' WM'') | exact MI'' | exact ZM | exact CTX'' | exact WB''].
      refine (munch_trans _ _ _ _ MUc (munch_weaken _ _ m' m'' _ MU'')).
      intros x [Hx Hr]. cbn [outside]. split; [lia | exact Hr].
    + replace (4096 + j) with k by lia.
      replace (Z.to_nat (k - j)) with (Z.to_nat 4096) in K by lia.
      eapply K; [exact MUc | exact WM' | exact MI' | exact DC | exact CTX' | exact WB'].
Qed.

 
Lemma read_post_transA : forall ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo B L junk m m' r e' bs s' W ms,
  munch W m m' ->
  (forall x, outside [(bv_unsigned sp - READ_DEPTH_A, bv_unsigned sp); (PLAN_TAB AddrAUS.d_fabsent, SYS_END AddrAUS.d_fabsent);
                      (B, B + L); (errno_addr tp, errno_addr tp + 4); stk_shadow_ivlA sp READ_DEPTH_A]%Z x -> outside W x) ->
  wmono psegsAUS m m' ->
  tramp_sys_read_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo B L junk m' r e' bs s' ms ->
  tramp_sys_read_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo B L junk m r e' bs s' ms.
Proof.
  intros until ms. intros MU HW WM HP. unfold tramp_sys_read_postA in HP |- *.
  destruct HP as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m'' &
                  EQ & MU' & WM' & MI' & ST' & SC' & ER' & BF').
  exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m''.
  split; [exact EQ |]. split; [exact (munch_trans _ _ _ _ (munch_weaken _ _ m m' HW MU) MU') |].
  split; [exact (wmono_trans psegsAUS _ _ _ WM WM') |].
  exact (conj MI' (conj ST' (conj SC' (conj ER' BF')))).
Qed.

 
Lemma read_copy_hiA : forall ra sp gp tp t0 t1 t2 s1 s2 a0 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (s : sysS) (errv buf : word) (fd L k lo : Z)
    (junk : list byte) (s0o s1o s2o s3o s4o : word) (d : desc),
  3 <= fd < 67 -> fd_slot s (fd - 3) = d -> FILE_MAX <= d_off d -> 1 <= k <= L -> L <= MAX_RW_COUNT ->
  d_off d + k < 2 ^ 63 ->
  rw_cells psegsAUS m (bv_unsigned buf) [CB (Z.to_nat L) junk] ->
  sys_cells psegsAUS AddrAUS.d_fabsent m s ->
  rw_cells psegsAUS m (errno_addr tp) [C4 errv] ->
  stk psegsAUS m lo (bv_unsigned sp - 48) -> (lo <= bv_unsigned sp - 48)%Z ->
  rw_cells psegsAUS m (bv_unsigned sp - 48) [C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 ra] ->
  mem_inv psegsAUS m ->
  (errno_addr tp + 4 <= bv_unsigned sp - (48 + 4096) \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (SYS_END AddrAUS.d_fabsent <= bv_unsigned sp - (48 + 4096) \/ bv_unsigned sp <= PLAN_TAB AddrAUS.d_fabsent)%Z ->
  (SYS_END AddrAUS.d_fabsent <= errno_addr tp \/ errno_addr tp + 4 <= PLAN_TAB AddrAUS.d_fabsent)%Z ->
  (bv_unsigned buf + L <= PLAN_TAB AddrAUS.d_fabsent \/ SYS_END AddrAUS.d_fabsent <= bv_unsigned buf)%Z ->
  (bv_unsigned buf + L <= bv_unsigned sp - (48 + 4096) \/ bv_unsigned sp <= bv_unsigned buf)%Z ->
  (bv_unsigned buf + L <= errno_addr tp \/ errno_addr tp + 4 <= bv_unsigned buf)%Z ->
  wk_ctx 48 m sp tp lo -> wk_win m (bv_unsigned buf) L -> buf_rt_apartA (bv_unsigned buf) L ->
  rng RNG lo (bv_unsigned sp - lo) -> rng RNG (errno_addr tp) 4 ->
  evtF psegsAUS RNG (tramp_sys_read_postA ra sp gp tp s0o s1o s2o s3o s4o s5 s6 s7 s8 s9 s10 s11 F fc lo
                (bv_unsigned buf) L junk m k (bv_unsigned errv) (file_copy_out s (d_off d) k)
                (set_slot s (fd - FD_BASE) (set_off d (d_off d + k))))
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0 t1 t2 buf s1 a0 (Z_to_bv 64 (d_off d)) a2 a3 a4 a5 a6 a7 s2
               (Z_to_bv 64 (AddrAUS.d_fabsent + 24 * (fd - 3))) (Z_to_bv 64 k) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrAUS.f_tramp_sys_read + 0x1d4))) fc None m (seg_rom psegsAUS)).
Proof.
  intros until d. intros FIN DS HD HK HLM HDK BUF SC ERR ST LO FR MI SEP1 SEP2 SEP3 SB1 SB2 SB3 CTX WB RTAP RSTK RERR.
  pose proof SEP2 as SEP2f.
  pose proof (WriteKitA.wk_sko RNG 48 m sp tp lo CTX ltac:(lia) SEP2) as SKO.
  pose proof (WriteKitA.wk_efo RNG 48 m sp tp lo CTX ltac:(lia) SEP1) as EFO.
  pose proof (WriteKitA.wk_ffo RNG 48 m sp tp lo CTX ltac:(lia)) as FFO.
  pose proof (WriteKitA.wk_bfo RNG 48 m sp tp lo _ _ CTX WB ltac:(lia) ltac:(lia) SB2) as BFO.
  pose proof WriteKitA.wk_fb_stat as (FB1 & FB2). unfold FILE_MAX in FB2.
  unfold SYS_END, PLAN_TAB in SEP2, SEP3, SB1. unfold FILE_MAX in HD. unfold MAX_RW_COUNT in HLM.
  pose proof (bv_unsigned_in_range 64 buf) as BR. unfold bv_modulus in BR. change (2 ^ Z.of_N 64) with (2 ^ 64) in BR.
  pose proof (rw_cells_bound _ _ _ _ BUF) as BB. cbn [cells_size csize Nat.add] in BB. rewrite Nat.add_0_r in BB.
  rewrite (fco_hi s (d_off d) k ltac:(unfold FILE_MAX; lia) ltac:(lia)).
  destruct (rw_cells_CB_split2 psegsAUS m (bv_unsigned buf) (Z.to_nat L) junk (Z.to_nat k) ltac:(lia) BUF) as [BA BZ].
  replace (bv_unsigned buf) with (bv_unsigned buf + 0) in BA by lia.
  replace (Z.to_nat k) with (Z.to_nat (k - 0)) in BA by lia.
  lstep. lstep. if_cases KH; zify_cond KH.
  2: { exfalso. pose proof (shiftr20_eq (d_off d) ltac:(lia) KH). lia. }
  lstep.
  eapply (zero_loopA _ (S (Z.to_nat (k / 4096)))) with (j := 0) (zs := firstn (Z.to_nat (k - 0)) junk) (spe := sp) (lo := lo) (L := L).
  1: (rewrite Nat2Z.inj_succ, Z2Nat.id by (apply Z.div_pos; lia); Z.div_mod_to_equations; lia).
  1-3: lia.
  1: exact BA.
  1: exact MI.
  1: reflexivity.
  1: exact CTX.
  1: exact WB.
  1: exact RTAP.
  1: lia.
  1: exact SEP2f.
  1: exact SB2.
  intros ra' t0' t1' t2' s2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m' MUz WMz MIz ZZ CTXe WBe.
  replace (bv_unsigned buf + 0) with (bv_unsigned buf) in MUz, ZZ by lia.
  replace (Z.to_nat (k - 0)) with (Z.to_nat k) in ZZ by lia.
  pose proof (magree_of_munch psegsAUS _ m m' MUz WMz) as MG.
  assert (SC' : sys_cells psegsAUS AddrAUS.d_fabsent m' s).
  { apply (sys_cells_magree psegsAUS _ _ m _ _ MG); [| exact SC].
    intros x Hx. cbn [outside]. split; [unfold PLAN_TAB, SYS_END in Hx; lia | exact (SKO x Hx)]. }
  assert (ERR' : rw_cells psegsAUS m' (errno_addr tp) [C4 errv]).
  { refine (rw_cells_magree psegsAUS _ m m' _ _ MG ERR _). intros x Hx. cbn [cells_size csize] in Hx. cbn [outside].
    split; [lia | exact (EFO x ltac:(lia))]. }
  assert (FR' : rw_cells psegsAUS m' (bv_unsigned sp - 48) [C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 ra]).
  { refine (rw_cells_magree psegsAUS _ m m' _ _ MG FR _). intros x Hx. cbn [cells_size csize] in Hx. cbn [outside].
    split; [lia | exact (FFO x ltac:(lia))]. }
  assert (BZ' : rw_cells psegsAUS m' (bv_unsigned buf + Z.of_nat (Z.to_nat k))
                  [CB (Z.to_nat L - Z.to_nat k) (skipn (Z.to_nat k) junk)]).
  { refine (rw_cells_magree psegsAUS _ m m' _ _ MG BZ _). intros x Hx. cbn [cells_size csize] in Hx. cbn [outside].
    split; [lia | exact (BFO x ltac:(lia))]. }
  pose proof (proj1 (proj1 CTXe)) as ST'.
  eapply evtF_mono.
  - eapply read_tailA with (bs := repeat 0 (Z.to_nat k)) (L := L) (junk := junk).
    all: first [exact FIN | exact DS | exact SC' | exact ERR' | exact ST' | exact LO | exact FR' | exact MIz | exact SEP1
               | (unfold SYS_END, PLAN_TAB; exact SEP2) | (unfold SYS_END, PLAN_TAB; exact SEP3) | exact CTXe | exact RSTK | exact RERR | idtac].
    all: try (rewrite repeat_length; lia).
    all: try lia.
    + intros _. rewrite repeat_length, map_repeat.
      apply (proj2 (rw_cells_app psegsAUS m' (bv_unsigned buf) [CB (Z.to_nat k) (repeat (Z_to_bv 8 0) (Z.to_nat k))] _)).
      split; [exact ZZ |]. cbn [cells_size csize]. rewrite Nat.add_0_r. exact BZ'.
    + intros _. unfold SYS_END, PLAN_TAB. split; [exact SB1 |]. split; [exact SB2 | exact SB3].
  - intros ms' HP. eapply read_post_transA; [exact MUz | | exact WMz | exact HP].
    intros x Hx. exact (rk_post_outside 48 m sp tp lo (bv_unsigned buf) L (bv_unsigned buf) k x CTX ltac:(lia) ltac:(lia) ltac:(lia) Hx).
Qed.

 
Lemma read_lo_fullA : forall ra sp gp tp t0 t1 t2 s1 s2 a0 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (s : sysS) (errv buf : word) (fd L k lo : Z)
    (junk : list byte) (s0o s1o s2o s3o s4o : word) (d : desc),
  3 <= fd < 67 -> fd_slot s (fd - 3) = d -> 0 <= d_off d -> k <= FILE_MAX - d_off d -> 1 <= k <= L -> L <= MAX_RW_COUNT ->
  rw_cells psegsAUS m (bv_unsigned buf) [CB (Z.to_nat L) junk] ->
  sys_cells psegsAUS AddrAUS.d_fabsent m s ->
  rw_cells psegsAUS m (errno_addr tp) [C4 errv] ->
  stk psegsAUS m lo (bv_unsigned sp - 48) -> (lo <= bv_unsigned sp - 48)%Z ->
  rw_cells psegsAUS m (bv_unsigned sp - 48) [C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 ra] ->
  mem_inv psegsAUS m ->
  (errno_addr tp + 4 <= bv_unsigned sp - (48 + 4096) \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (SYS_END AddrAUS.d_fabsent <= bv_unsigned sp - (48 + 4096) \/ bv_unsigned sp <= PLAN_TAB AddrAUS.d_fabsent)%Z ->
  (SYS_END AddrAUS.d_fabsent <= errno_addr tp \/ errno_addr tp + 4 <= PLAN_TAB AddrAUS.d_fabsent)%Z ->
  (bv_unsigned buf + L <= PLAN_TAB AddrAUS.d_fabsent \/ SYS_END AddrAUS.d_fabsent <= bv_unsigned buf)%Z ->
  (bv_unsigned buf + L <= bv_unsigned sp - (48 + 4096) \/ bv_unsigned sp <= bv_unsigned buf)%Z ->
  (bv_unsigned buf + L <= errno_addr tp \/ errno_addr tp + 4 <= bv_unsigned buf)%Z ->
  wk_ctx 48 m sp tp lo -> wk_win m (bv_unsigned buf) L -> buf_rt_apartA (bv_unsigned buf) L ->
  rng RNG lo (bv_unsigned sp - lo) -> rng RNG (errno_addr tp) 4 ->
  evtF psegsAUS RNG (tramp_sys_read_postA ra sp gp tp s0o s1o s2o s3o s4o s5 s6 s7 s8 s9 s10 s11 F fc lo
                (bv_unsigned buf) L junk m k (bv_unsigned errv) (file_copy_out s (d_off d) k)
                (set_slot s (fd - FD_BASE) (set_off d (d_off d + k))))
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0 t1 t2 buf s1 a0 (Z_to_bv 64 (d_off d)) a2 a3 a4 a5 a6 a7 s2
               (Z_to_bv 64 (AddrAUS.d_fabsent + 24 * (fd - 3))) (Z_to_bv 64 k) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrAUS.f_tramp_sys_read + 0x1d4))) fc None m (seg_rom psegsAUS)).
Proof.
  intros until d. intros FIN DS HD HKF HK HLM BUF SC ERR ST LO FR MI SEP1 SEP2 SEP3 SB1 SB2 SB3 CTX WB RTAP RSTK RERR.
  pose proof SEP2 as SEP2f.
  pose proof (WriteKitA.wk_sko RNG 48 m sp tp lo CTX ltac:(lia) SEP2) as SKO.
  pose proof (WriteKitA.wk_efo RNG 48 m sp tp lo CTX ltac:(lia) SEP1) as EFO.
  pose proof (WriteKitA.wk_ffo RNG 48 m sp tp lo CTX ltac:(lia)) as FFO.
  pose proof (WriteKitA.wk_bfo RNG 48 m sp tp lo _ _ CTX WB ltac:(lia) ltac:(lia) SB2) as BFO.
  pose proof WriteKitA.wk_fb_stat as (FB1 & FB2). unfold FILE_MAX in FB2.
  unfold SYS_END, PLAN_TAB in SEP2, SEP3, SB1. unfold FILE_MAX in HKF. unfold MAX_RW_COUNT in HLM.
  pose proof (bv_unsigned_in_range 64 buf) as BR. unfold bv_modulus in BR. change (2 ^ Z.of_N 64) with (2 ^ 64) in BR.
  pose proof (rw_cells_bound _ _ _ _ BUF) as BB. cbn [cells_size csize Nat.add] in BB. rewrite Nat.add_0_r in BB.
  pose proof SC as SC0. destruct SC0 as (_ & _ & _ & _ & _ & WF).
  pose proof WF as WF0. destruct WF0 as (LB & _).
  assert (Hi : 0 <= fd - 3 < NFD) by (unfold NFD; lia).
  pose proof (fd_slot_ok s (fd - 3) WF Hi) as OKD. rewrite DS in OKD. destruct OKD as (_ & _ & _ & _ & OKO).
  pose proof SC as SC1. apply (proj1 (sys_cells_slot psegsAUS AddrAUS.d_fabsent m s (fd - 3) WF Hi)) in SC1.
  destruct SC1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & CBY & _ & _).
  apply rw_CB_bytes_at in CBY.
  pose proof (InitMem.bytes_at_slice psegsAUS m _ _ (Z.to_nat (d_off d)) (Z.to_nat k) CBY
                ltac:(rewrite length_map, LB; unfold FILE_MAX; lia)) as SL.
  rewrite Z2Nat.id in SL by lia. unfold FBYTES in SL.
  destruct (rw_cells_CB_split2 psegsAUS m (bv_unsigned buf) (Z.to_nat L) junk (Z.to_nat k) ltac:(lia) BUF) as [BA BZ].
  lstep. lstep. if_cases KH; zify_cond KH.
  1: { exfalso. pose proof (shiftr20_ne (d_off d) ltac:(lia) KH). lia. }
  lstep. lstep. lstep. lstep. if_cases KM; zify_cond KM.
  1: { exfalso. lia. }
  lstep. lstep. lstep. lstep. lstep. lstep. lstep.
  eapply (memcpy_ZnA4 48 _ m F fc) with (Sr := AddrAUS.d_fabsent - 1052672 + d_off d) (n := k)
    (src := firstn (Z.to_nat k) (skipn (Z.to_nat (d_off d)) (map (Z_to_bv 8) (s_bytes s))))
    (junk := firstn (Z.to_nat k) junk) (spe := sp) (lo := lo) (BL := L).
  1-9: lia.
  1: exact SL.
  1: (rewrite length_firstn, length_skipn, length_map, LB; unfold FILE_MAX; lia).
  1: exact BA.
  1: exact MI.
  1: reflexivity.
  1: exact CTX.
  1: exact WB.
  1: exact RTAP.
  intros t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m' MU' WM' MI' DC SB CTXe WBe.
  fix_ret.
  lstep. if_cases KZ; zify_cond KZ.
  1: { exfalso. lia. }
  lstep.
  pose proof (magree_of_munch psegsAUS _ m m' MU' WM') as MG.
  assert (SC' : sys_cells psegsAUS AddrAUS.d_fabsent m' s).
  { apply (sys_cells_magree psegsAUS _ _ m _ _ MG); [| exact SC].
    intros x Hx. cbn [outside]. split; [unfold PLAN_TAB, SYS_END in Hx; lia | exact (SKO x Hx)]. }
  assert (ERR' : rw_cells psegsAUS m' (errno_addr tp) [C4 errv]).
  { refine (rw_cells_magree psegsAUS _ m m' _ _ MG ERR _). intros x Hx. cbn [cells_size csize] in Hx. cbn [outside].
    split; [lia | exact (EFO x ltac:(lia))]. }
  assert (FR' : rw_cells psegsAUS m' (bv_unsigned sp - 48) [C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 ra]).
  { refine (rw_cells_magree psegsAUS _ m m' _ _ MG FR _). intros x Hx. cbn [cells_size csize] in Hx. cbn [outside].
    split; [lia | exact (FFO x ltac:(lia))]. }
  assert (BZ' : rw_cells psegsAUS m' (bv_unsigned buf + Z.of_nat (Z.to_nat k))
                  [CB (Z.to_nat L - Z.to_nat k) (skipn (Z.to_nat k) junk)]).
  { refine (rw_cells_magree psegsAUS _ m m' _ _ MG BZ _). intros x Hx. cbn [cells_size csize] in Hx. cbn [outside].
    split; [lia | exact (BFO x ltac:(lia))]. }
  pose proof (proj1 (proj1 CTXe)) as ST'.
  assert (ZM : zmin (FILE_MAX - d_off d) k = k)
    by (unfold zmin, FILE_MAX; replace (1048576 - d_off d <? k) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
  eapply evtF_mono.
  - eapply read_tailA with (bs := file_copy_out s (d_off d) k) (L := L) (junk := junk).
    all: first [exact FIN | exact DS | exact SC' | exact ERR' | exact ST' | exact LO | exact FR' | exact MI' | exact SEP1
               | (unfold SYS_END, PLAN_TAB; exact SEP2) | (unfold SYS_END, PLAN_TAB; exact SEP3) | exact CTXe | exact RSTK | exact RERR | idtac].
    all: try (rewrite (fco_len s (d_off d) k ltac:(lia) ltac:(lia) LB); lia).
    all: try lia.
    + intros _. rewrite (fco_len s (d_off d) k ltac:(lia) ltac:(lia) LB).
      rewrite (fco_lo s (d_off d) k ltac:(unfold FILE_MAX; lia)), ZM, Z.sub_diag.
      change (repeat (Z_to_bv 8 0) (Z.to_nat 0)) with (@nil byte). rewrite app_nil_r.
      apply (proj2 (rw_cells_app psegsAUS m' (bv_unsigned buf) [CB (Z.to_nat k) _] _)).
      split; [exact DC |]. cbn [cells_size csize]. rewrite Nat.add_0_r. exact BZ'.
    + intros _. unfold SYS_END, PLAN_TAB. split; [exact SB1 |]. split; [exact SB2 | exact SB3].
  - intros ms' HP. eapply read_post_transA; [exact MU' | | exact WM' | exact HP].
    intros x Hx. exact (rk_post_outside 48 m sp tp lo (bv_unsigned buf) L (bv_unsigned buf) k x CTX ltac:(lia) ltac:(lia) ltac:(lia) Hx).
Qed.

 
Lemma read_lo_partA : forall ra sp gp tp t0 t1 t2 s1 s2 a0 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (s : sysS) (errv buf : word) (fd L k lo : Z)
    (junk : list byte) (s0o s1o s2o s3o s4o : word) (d : desc),
  3 <= fd < 67 -> fd_slot s (fd - 3) = d -> 0 <= d_off d < FILE_MAX -> FILE_MAX - d_off d < k -> k <= L ->
  L <= MAX_RW_COUNT ->
  rw_cells psegsAUS m (bv_unsigned buf) [CB (Z.to_nat L) junk] ->
  sys_cells psegsAUS AddrAUS.d_fabsent m s ->
  rw_cells psegsAUS m (errno_addr tp) [C4 errv] ->
  stk psegsAUS m lo (bv_unsigned sp - 48) -> (lo <= bv_unsigned sp - 48)%Z ->
  rw_cells psegsAUS m (bv_unsigned sp - 48) [C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 ra] ->
  mem_inv psegsAUS m ->
  (errno_addr tp + 4 <= bv_unsigned sp - (48 + 4096) \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (SYS_END AddrAUS.d_fabsent <= bv_unsigned sp - (48 + 4096) \/ bv_unsigned sp <= PLAN_TAB AddrAUS.d_fabsent)%Z ->
  (SYS_END AddrAUS.d_fabsent <= errno_addr tp \/ errno_addr tp + 4 <= PLAN_TAB AddrAUS.d_fabsent)%Z ->
  (bv_unsigned buf + L <= PLAN_TAB AddrAUS.d_fabsent \/ SYS_END AddrAUS.d_fabsent <= bv_unsigned buf)%Z ->
  (bv_unsigned buf + L <= bv_unsigned sp - (48 + 4096) \/ bv_unsigned sp <= bv_unsigned buf)%Z ->
  (bv_unsigned buf + L <= errno_addr tp \/ errno_addr tp + 4 <= bv_unsigned buf)%Z ->
  wk_ctx 48 m sp tp lo -> wk_win m (bv_unsigned buf) L -> buf_rt_apartA (bv_unsigned buf) L ->
  rng RNG lo (bv_unsigned sp - lo) -> rng RNG (errno_addr tp) 4 ->
  evtF psegsAUS RNG (tramp_sys_read_postA ra sp gp tp s0o s1o s2o s3o s4o s5 s6 s7 s8 s9 s10 s11 F fc lo
                (bv_unsigned buf) L junk m k (bv_unsigned errv) (file_copy_out s (d_off d) k)
                (set_slot s (fd - FD_BASE) (set_off d (d_off d + k))))
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0 t1 t2 buf s1 a0 (Z_to_bv 64 (d_off d)) a2 a3 a4 a5 a6 a7 s2
               (Z_to_bv 64 (AddrAUS.d_fabsent + 24 * (fd - 3))) (Z_to_bv 64 k) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrAUS.f_tramp_sys_read + 0x1d4))) fc None m (seg_rom psegsAUS)).
Proof.
  intros until d. intros FIN DS HD HKF HK HLM BUF SC ERR ST LO FR MI SEP1 SEP2 SEP3 SB1 SB2 SB3 CTX WB RTAP RSTK RERR.
  pose proof SEP2 as SEP2f.
  pose proof (WriteKitA.wk_sko RNG 48 m sp tp lo CTX ltac:(lia) SEP2) as SKO.
  pose proof (WriteKitA.wk_efo RNG 48 m sp tp lo CTX ltac:(lia) SEP1) as EFO.
  pose proof (WriteKitA.wk_ffo RNG 48 m sp tp lo CTX ltac:(lia)) as FFO.
  pose proof (WriteKitA.wk_bfo RNG 48 m sp tp lo _ _ CTX WB ltac:(lia) ltac:(lia) SB2) as BFO.
  pose proof WriteKitA.wk_fb_stat as (FB1 & FB2). unfold FILE_MAX in FB2.
  unfold SYS_END, PLAN_TAB in SEP2, SEP3, SB1. unfold FILE_MAX in HD, HKF. unfold MAX_RW_COUNT in HLM.
  pose proof (bv_unsigned_in_range 64 buf) as BR. unfold bv_modulus in BR. change (2 ^ Z.of_N 64) with (2 ^ 64) in BR.
  pose proof (rw_cells_bound _ _ _ _ BUF) as BB. cbn [cells_size csize Nat.add] in BB. rewrite Nat.add_0_r in BB.
  pose proof SC as SC0. destruct SC0 as (_ & _ & _ & _ & _ & WF).
  pose proof WF as WF0. destruct WF0 as (LB & _).
  assert (Hi : 0 <= fd - 3 < NFD) by (unfold NFD; lia).
  pose proof SC as SC1. apply (proj1 (sys_cells_slot psegsAUS AddrAUS.d_fabsent m s (fd - 3) WF Hi)) in SC1.
  destruct SC1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & CBY & _ & _).
  apply rw_CB_bytes_at in CBY.
  pose proof (InitMem.bytes_at_slice psegsAUS m _ _ (Z.to_nat (d_off d)) (Z.to_nat (1048576 - d_off d)) CBY
                ltac:(rewrite length_map, LB; unfold FILE_MAX; lia)) as SL.
  rewrite Z2Nat.id in SL by lia. unfold FBYTES in SL.
  destruct (rw_cells_CB_split2 psegsAUS m (bv_unsigned buf) (Z.to_nat L) junk (Z.to_nat k) ltac:(lia) BUF) as [BA BZ].
  destruct (rw_cells_CB_split2 psegsAUS m (bv_unsigned buf) (Z.to_nat k) _ (Z.to_nat (1048576 - d_off d)) ltac:(lia) BA)
    as [BC BD].
  lstep. lstep. if_cases KH; zify_cond KH.
  1: { exfalso. pose proof (shiftr20_ne (d_off d) ltac:(lia) KH). lia. }
  lstep. lstep. lstep. lstep. if_cases KM; zify_cond KM.
  2: { exfalso. lia. }
  lstep. lstep. lstep. lstep. lstep. lstep.
  eapply (memcpy_ZnA4 48 _ m F fc) with (Sr := AddrAUS.d_fabsent - 1052672 + d_off d) (n := 1048576 - d_off d)
    (src := firstn (Z.to_nat (1048576 - d_off d)) (skipn (Z.to_nat (d_off d)) (map (Z_to_bv 8) (s_bytes s))))
    (junk := firstn (Z.to_nat (1048576 - d_off d)) (firstn (Z.to_nat k) junk)) (spe := sp) (lo := lo) (BL := L).
  1-9: lia.
  1: exact SL.
  1: (rewrite length_firstn, length_skipn, length_map, LB; unfold FILE_MAX; lia).
  1: exact BC.
  1: exact MI.
  1: reflexivity.
  1: exact CTX.
  1: exact WB.
  1: exact RTAP.
  intros t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m' MU' WM' MI' DC SB CTX1 WB1.
  fix_ret.
  lstep. if_cases KZ; zify_cond KZ.
  2: { exfalso. lia. }
  pose proof (magree_of_munch psegsAUS _ m m' MU' WM') as MG1.
  assert (BD' : rw_cells psegsAUS m' (bv_unsigned buf + (1048576 - d_off d))
                  [CB (Z.to_nat (k - (1048576 - d_off d))) (skipn (Z.to_nat (1048576 - d_off d)) (firstn (Z.to_nat k) junk))]).
  { replace (Z.to_nat (k - (1048576 - d_off d))) with (Z.to_nat k - Z.to_nat (1048576 - d_off d))%nat by lia.
    replace (bv_unsigned buf + (1048576 - d_off d)) with (bv_unsigned buf + Z.of_nat (Z.to_nat (1048576 - d_off d))) by lia.
    refine (rw_cells_magree psegsAUS _ m m' _ _ MG1 BD _). intros x Hx. cbn [cells_size csize] in Hx. cbn [outside].
    split; [lia | exact (BFO x ltac:(lia))]. }
  eapply (zero_loopA _ (S (Z.to_nat (k / 4096)))) with (j := 1048576 - d_off d)
    (zs := skipn (Z.to_nat (1048576 - d_off d)) (firstn (Z.to_nat k) junk)) (spe := sp) (lo := lo) (L := L).
  1: (rewrite Nat2Z.inj_succ, Z2Nat.id by (apply Z.div_pos; lia); Z.div_mod_to_equations; lia).
  1-3: lia.
  1: exact BD'.
  1: exact MI'.
  1: reflexivity.
  1: exact CTX1.
  1: exact WB1.
  1: exact RTAP.
  1: lia.
  1: exact SEP2f.
  1: exact SB2.
  intros ra' t0'' t1'' t2'' s2' a0' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' m'' MUz WMz MIz ZZ CTXe WBe.
  assert (MUa : munch ((bv_unsigned buf, bv_unsigned buf + k) :: wk_cwin (bv_unsigned sp - 48)) m m'').
  { refine (munch_trans _ _ _ _ (munch_weaken _ _ m m' _ MU') (munch_weaken _ _ m' m'' _ MUz)).
    all: intros x [Hx Hr]; cbn [outside]; split; [lia | exact Hr]. }
  pose proof (wmono_trans psegsAUS _ _ _ WM' WMz) as WMa.
  pose proof (magree_of_munch psegsAUS _ m m'' MUa WMa) as MG.
  assert (SC' : sys_cells psegsAUS AddrAUS.d_fabsent m'' s).
  { apply (sys_cells_magree psegsAUS _ _ m _ _ MG); [| exact SC].
    intros x Hx. cbn [outside]. split; [unfold PLAN_TAB, SYS_END in Hx; lia | exact (SKO x Hx)]. }
  assert (ERR' : rw_cells psegsAUS m'' (errno_addr tp) [C4 errv]).
  { refine (rw_cells_magree psegsAUS _ m m'' _ _ MG ERR _). intros x Hx. cbn [cells_size csize] in Hx. cbn [outside].
    split; [lia | exact (EFO x ltac:(lia))]. }
  assert (FR' : rw_cells psegsAUS m'' (bv_unsigned sp - 48) [C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 ra]).
  { refine (rw_cells_magree psegsAUS _ m m'' _ _ MG FR _). intros x Hx. cbn [cells_size csize] in Hx. cbn [outside].
    split; [lia | exact (FFO x ltac:(lia))]. }
  assert (BZ' : rw_cells psegsAUS m'' (bv_unsigned buf + Z.of_nat (Z.to_nat k))
                  [CB (Z.to_nat L - Z.to_nat k) (skipn (Z.to_nat k) junk)]).
  { refine (rw_cells_magree psegsAUS _ m m'' _ _ MG BZ _). intros x Hx. cbn [cells_size csize] in Hx. cbn [outside].
    split; [lia | exact (BFO x ltac:(lia))]. }
  assert (DC' : rw_cells psegsAUS m'' (bv_unsigned buf)
                  [CB (Z.to_nat (1048576 - d_off d))
                      (firstn (Z.to_nat (1048576 - d_off d)) (skipn (Z.to_nat (d_off d)) (map (Z_to_bv 8) (s_bytes s))))]).
  { refine (rw_cells_magree psegsAUS _ m' m'' _ _ (magree_of_munch psegsAUS _ m' m'' MUz WMz) DC _).
    intros x Hx. cbn [cells_size csize] in Hx. cbn [outside]. split; [lia | exact (BFO x ltac:(lia))]. }
  replace (bv_unsigned buf + (1048576 - d_off d)) with (bv_unsigned buf + Z.of_nat (Z.to_nat (1048576 - d_off d))) in ZZ
    by lia.
  pose proof (rw_cells_CB_merge2 psegsAUS m'' (bv_unsigned buf) _ _ _ _ DC' ZZ) as BK.
  replace (Z.to_nat (1048576 - d_off d) + Z.to_nat (k - (1048576 - d_off d)))%nat with (Z.to_nat k) in BK by lia.
  pose proof (proj1 (proj1 CTXe)) as ST'.
  assert (ZM : zmin (FILE_MAX - d_off d) k = 1048576 - d_off d)
    by (unfold zmin, FILE_MAX; replace (1048576 - d_off d <? k) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).
  eapply evtF_mono.
  - eapply read_tailA with (bs := file_copy_out s (d_off d) k) (L := L) (junk := junk).
    all: first [exact FIN | exact DS | exact SC' | exact ERR' | exact ST' | exact LO | exact FR' | exact MIz | exact SEP1
               | (unfold SYS_END, PLAN_TAB; exact SEP2) | (unfold SYS_END, PLAN_TAB; exact SEP3) | exact CTXe | exact RSTK | exact RERR | idtac].
    all: try (rewrite (fco_len s (d_off d) k ltac:(lia) ltac:(lia) LB); lia).
    all: try lia.
    + intros _. rewrite (fco_len s (d_off d) k ltac:(lia) ltac:(lia) LB).
      rewrite (fco_lo s (d_off d) k ltac:(unfold FILE_MAX; lia)), ZM.
      apply (proj2 (rw_cells_app psegsAUS m'' (bv_unsigned buf) [CB (Z.to_nat k) _] _)).
      split; [exact BK |]. cbn [cells_size csize]. rewrite Nat.add_0_r. exact BZ'.
    + intros _. unfold SYS_END, PLAN_TAB. split; [exact SB1 |]. split; [exact SB2 | exact SB3].
  - intros ms' HP. eapply read_post_transA; [exact MUa | | exact WMa | exact HP].
    intros x Hx. exact (rk_post_outside 48 m sp tp lo (bv_unsigned buf) L (bv_unsigned buf) k x CTX ltac:(lia) ltac:(lia) ltac:(lia) Hx).
Qed.

 
Lemma read_copyA : forall ra sp gp tp t0 t1 t2 s1 s2 a0 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (s : sysS) (errv buf : word) (fd L k lo : Z)
    (junk : list byte) (s0o s1o s2o s3o s4o : word) (d : desc),
  3 <= fd < 67 -> fd_slot s (fd - 3) = d -> 0 <= d_off d -> 1 <= k <= L -> L <= MAX_RW_COUNT -> d_off d + k < 2 ^ 63 ->
  rw_cells psegsAUS m (bv_unsigned buf) [CB (Z.to_nat L) junk] ->
  sys_cells psegsAUS AddrAUS.d_fabsent m s ->
  rw_cells psegsAUS m (errno_addr tp) [C4 errv] ->
  stk psegsAUS m lo (bv_unsigned sp - 48) -> (lo <= bv_unsigned sp - 48)%Z ->
  rw_cells psegsAUS m (bv_unsigned sp - 48) [C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 ra] ->
  mem_inv psegsAUS m ->
  (errno_addr tp + 4 <= bv_unsigned sp - (48 + 4096) \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (SYS_END AddrAUS.d_fabsent <= bv_unsigned sp - (48 + 4096) \/ bv_unsigned sp <= PLAN_TAB AddrAUS.d_fabsent)%Z ->
  (SYS_END AddrAUS.d_fabsent <= errno_addr tp \/ errno_addr tp + 4 <= PLAN_TAB AddrAUS.d_fabsent)%Z ->
  (bv_unsigned buf + L <= PLAN_TAB AddrAUS.d_fabsent \/ SYS_END AddrAUS.d_fabsent <= bv_unsigned buf)%Z ->
  (bv_unsigned buf + L <= bv_unsigned sp - (48 + 4096) \/ bv_unsigned sp <= bv_unsigned buf)%Z ->
  (bv_unsigned buf + L <= errno_addr tp \/ errno_addr tp + 4 <= bv_unsigned buf)%Z ->
  wk_ctx 48 m sp tp lo -> wk_win m (bv_unsigned buf) L -> buf_rt_apartA (bv_unsigned buf) L ->
  rng RNG lo (bv_unsigned sp - lo) -> rng RNG (errno_addr tp) 4 ->
  evtF psegsAUS RNG (tramp_sys_read_postA ra sp gp tp s0o s1o s2o s3o s4o s5 s6 s7 s8 s9 s10 s11 F fc lo
                (bv_unsigned buf) L junk m k (bv_unsigned errv) (file_copy_out s (d_off d) k)
                (set_slot s (fd - FD_BASE) (set_off d (d_off d + k))))
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0 t1 t2 buf s1 a0 (Z_to_bv 64 (d_off d)) a2 a3 a4 a5 a6 a7 s2
               (Z_to_bv 64 (AddrAUS.d_fabsent + 24 * (fd - 3))) (Z_to_bv 64 k) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrAUS.f_tramp_sys_read + 0x1d4))) fc None m (seg_rom psegsAUS)).
Proof.
  intros until d. intros FIN DS HD HK HLM HDK BUF SC ERR ST LO FR MI SEP1 SEP2 SEP3 SB1 SB2 SB3 CTX WB RTAP RSTK RERR.
  destruct (Z_lt_le_dec (d_off d) FILE_MAX) as [D1 | D1].
  2: exact (read_copy_hiA ra sp gp tp t0 t1 t2 s1 s2 a0 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s errv buf
              fd L k lo junk s0o s1o s2o s3o s4o d FIN DS D1 HK HLM HDK BUF SC ERR ST LO FR MI SEP1 SEP2 SEP3 SB1 SB2 SB3 CTX WB RTAP RSTK RERR).
  destruct (Z_lt_le_dec (FILE_MAX - d_off d) k) as [D2 | D2].
  - exact (read_lo_partA ra sp gp tp t0 t1 t2 s1 s2 a0 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s errv buf
             fd L k lo junk s0o s1o s2o s3o s4o d FIN DS (conj HD D1) D2 (proj2 HK) HLM BUF SC ERR ST LO FR MI SEP1 SEP2 SEP3
             SB1 SB2 SB3 CTX WB RTAP RSTK RERR).
  - exact (read_lo_fullA ra sp gp tp t0 t1 t2 s1 s2 a0 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s errv buf
             fd L k lo junk s0o s1o s2o s3o s4o d FIN DS HD D2 HK HLM BUF SC ERR ST LO FR MI SEP1 SEP2 SEP3 SB1 SB2 SB3 CTX WB RTAP RSTK RERR).
Qed.

 
Lemma buf_nil_splitA : forall m B L junk, rw_cells psegsAUS m B [CB L junk] -> rw_cells psegsAUS m B [CB 0 []; CB L junk].
Proof.
  intros m B L junk R. destruct (rw_cells_CB_split2 psegsAUS m B L junk 0 ltac:(lia) R) as [R1 R2].
  apply (proj2 (rw_cells_app psegsAUS m B [CB 0 []] [CB L junk])). split; [exact R1 |].
  cbn [cells_size csize]. rewrite Nat.sub_0_r in R2. exact R2.
Qed.

 
Definition read_rest_A (X : sysS -> Z -> Z -> bool -> Z -> Prop) : Prop :=
  forall ra sp gp tp t0 t1 t2 s0o s1 a0 a1 a2 a3 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (s : sysS) (errv buf : word) (fd n en lo : Z)
    (junk : list byte),
  X s fd n (bv_unsigned buf =? 0) en ->
  sys_cells psegsAUS AddrAUS.d_fabsent m s ->
  rw_cells psegsAUS m (errno_addr tp) [C4 errv] ->
  stk psegsAUS m lo (bv_unsigned sp - 48) -> (lo <= bv_unsigned sp - 48)%Z ->
  rw_cells psegsAUS m (bv_unsigned sp - 48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0o; C8 ra] ->
  a0 = Z_to_bv 64 fd -> (- 2 ^ 31 <= fd < 2 ^ 31)%Z ->
  a3 = Z_to_bv 64 en -> (en = -1 \/ 0 <= en < 256)%Z ->
  a2 = Z_to_bv 64 n -> (0 <= n < 2 ^ 64)%Z ->
  (bv_unsigned buf <> 0%Z -> rw_cells psegsAUS m (bv_unsigned buf) [CB (Z.to_nat (read_dst_len n)) junk]) ->
  mem_inv psegsAUS m ->
  (errno_addr tp + 4 <= bv_unsigned sp - (48 + 4096) \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (SYS_END AddrAUS.d_fabsent <= bv_unsigned sp - (48 + 4096) \/ bv_unsigned sp <= PLAN_TAB AddrAUS.d_fabsent)%Z ->
  (SYS_END AddrAUS.d_fabsent <= errno_addr tp \/ errno_addr tp + 4 <= PLAN_TAB AddrAUS.d_fabsent)%Z ->
  (bv_unsigned buf <> 0%Z ->
     (bv_unsigned buf + read_dst_len n <= PLAN_TAB AddrAUS.d_fabsent \/ SYS_END AddrAUS.d_fabsent <= bv_unsigned buf)%Z /\
     (bv_unsigned buf + read_dst_len n <= bv_unsigned sp - (48 + 4096) \/ bv_unsigned sp <= bv_unsigned buf)%Z /\
     (bv_unsigned buf + read_dst_len n <= errno_addr tp \/ errno_addr tp + 4 <= bv_unsigned buf)%Z) ->
  (164 <= bv_unsigned tp)%Z ->
  wk_ctx 48 m sp tp lo ->
  (bv_unsigned buf <> 0%Z -> buf_asanA m RNG (bv_unsigned buf) (read_dst_len n)) ->
  (bv_unsigned buf <> 0%Z -> buf_rt_apartA (bv_unsigned buf) (read_dst_len n)) ->
  rng RNG lo (bv_unsigned sp - lo) -> rng RNG (errno_addr tp) 4 ->
  let '(r, e', bs, s') := read_body s (bv_unsigned errv) fd n (bv_unsigned buf =? 0) en in
  evtF psegsAUS RNG (tramp_sys_read_postA ra sp gp tp s0o s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo
                (bv_unsigned buf) (read_dst_len n) junk m r e' bs s')
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0 t1 t2 buf s1 a0 a1 a2 a3 (Z_to_bv 64 AddrAUS.d_fabsent)
               a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrAUS.f_tramp_sys_read + 0x6c))) fc None m (seg_rom psegsAUS)).

End RkA.
