(*                         (row A_S07_U0,    ): A_S07_U0_proof.v, the proof of the FIXED statement frag_U0_stmtA of
                               (          ; r2 ASan pin         ; entry target_run+0x5ff0, exit target_run+0x6094), ported from
          's D17b/DUA/Sp/A_fr_U0.v (Orig/ owner edition; replay-free) with the r2 walk D17b/DUA/Tr2/Sp/A_tr_U0 and pure part
   D17b/DUA/Tr2/Sp/A_fr_U0p. Section hypotheses: exactly the 11-15 A_fr_U0 ones (frag_closeA's frame laws LR_FRAME / LR_VM /
   GS_FRAME / ACI_FILE / ACI_BUF and A_vsiteA.vnote_siteA's callee contracts ACI_DSLC .. FFLAG), at their r2 paths.
   r2 changes, and only these:
   - imports: r2 ports (D17b/DUA/Tr2, /Tr2/Sp, /Tr2/D6A, /Tr2/AsanW, /Tr2/FrameFlagA, /Tr2/Sp/RelroLawsA); the statement module
     D17b/DUA/Tr2/Seg/A_S07_U0 for frag_U0_stmtA (11-15: ASpFrags); A_Vchk_lib (             ) for implMDA_bind_evalA /
     implMDA_modify_bindU0 / udecZ_lenU0 (     no local copies); P_frame_hdr (Tr2) + P_tr_U0 for the U0 pure parts (          );
   - the register file: ASpInv.lregsA F SPE .. is A_tr_J.lregs0 (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) .. (r2: the fake frame
     base, 11-15: its raw shadow value), so the walks take (ac_fr F);
   - flags_slotsA has one argument (r2 has one flag word, without status).
   The 11-15 header follows. *)
(* s5 (      ,                 ),            (G2, the ASan ORIGINAL image): Orig/ OWNER EDITION over the round's twin:
   A LABELLED       of the statement frag_U0_stmtA of the Orig ASpFrags r0. What differs from the twin:
   - the walks are Orig/DUA/Sp/A_tr_U0 r0 (the count in s2; sp = s1): dsl_frame_hdr's and dsl_vnote's stack lies BELOW the
     frame base ac_s1 F, so the stack premise is given at ac_s1 F and the two closes are ASpClose.frag_closeA at
     LOW := ac_s1 F - 16;
   - the FAIL line's site (A_vsiteA.vnote_siteA) is called at sp := ac_s1 F; the frame predicate sprivXA crosses it by
     ASpClose r1's sprivXA_siteA (the site keeps every byte from its sp up);
   - the fragment's frame record is T, given back unchanged.
          (ASan spine U0, r0           ): dsl_unreached when the frame loop left with pc < prog_len: the model's count walk
   is pure (DslRunDFacts.uloop_fun) and matches the machine's (A_tr_U0.A_tr_U0_loop over uloopv, ustep_simA); with no
   missed check the invariant is closed over the walk's window (ASpClose.frag_closeA); otherwise n_chk / n_fail / failed
   are set (A_tr_U0_tail), the invariant is closed over the walk's and the tail's windows, and the FAIL line is
   A_vsiteA.vnote_siteA at target_run's own sp. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Strings.String Strings.Ascii.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame ITree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ImplA ImplAKit FrameA FrameOccA Callee6a CalleeSnp6a CalleeFw6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require FrameFlagA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL Require Printf_model Printf_fmts Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require Import PSpFrame PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Tr2.Sp Require Import P_frame_hdr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Tr2.Sp Require Import P_tr_U0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpFrame ASpInv. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import ASpPure. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpPres A_minvA ASpKit ASpClose.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_frame_hdrF A_tr_J A_tr_U0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA A_vsiteA A_nsiteS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_fr_U0p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require Import A_Vchk_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DriverD DslPrimD DslRunD DslRunDFacts DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require Import A_SegBase A_S07_U0.   (* the fixed statement *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require RelroLawsA.   (* H35: the RELRO cells' laws *)
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
Module PL := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.

Section FrU0A.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MD PStateA aptrA DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  (** the frame laws (frag_closeA's and the note site's) *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis GS_SHO : forall L RNG st LB m, AHEAPa L RNG st LB m -> u8ro psegs m (shadow_of AddrA.d_stdout) [Z_to_bv 8 0].
  (** the callee contracts the note takes *)
  Hypothesis FREL : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.fake_release_a AHEAPa.
  Hypothesis RTMS : forall L RNG st LB m, AHEAPa L RNG st LB m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.rt_real_memset m.
  Hypothesis HSM0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 0.
  Hypothesis HSM : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 3.
  Hypothesis VSN : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeSnp6a.vsnprintf_run6a.
  Hypothesis FWR : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeFw6a.fwrite_run6a psa_so set_so_psa.
  Hypothesis FFLAG : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.FrameFlagA.fake_flag_a AI.


  Lemma frag_U0_proofA : frag_U0_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA.
  Proof.
    unfold frag_U0_stmtA.
    intros F K SPE RNG d st m T sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 FR fc
      SP FP MI SPR SINV DC PCLT ROOM FRM.
    afrag_openA librep hp AI glob_shzA F SPE SP FP MI.
    (* Orig/: the frame's two equations in the form lia reads: ac_sp F = ac_s1 F + 704, SPE - 720 <= ac_s1 F <= SPE - 704 *)
    unfold A_TRF_SIZE in ESP. rewrite <- ES1 in TS.
    assert (STK1 : stk psegs m (ac_lo F) (ac_s1 F)).
    { destruct STK as (K0 & K1 & K2). split; [exact K0|]. split; [clear - K1 ESP; lia|]. intros a Ha. apply K2. clear - Ha ESP. lia. }
    pose proof SP as (_ & _ & _ & _ & _ & _ & _ & _ & BUF1 & BUF2 & BUF3 & BSZ & BM8 & FB1 & FB2 & _).
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E18 & E19 & _).
    pose proof DC as (DP & DCF & DR & DT & DSM).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog_len _ WF) as PLEN. pose proof (vw_n_chk _ WF) as RCHK.
    pose proof (vw_n_fail _ WF) as RFAIL. pose proof (vw_step_max _ WF) as RSM. pose proof (vw_out_bytes _ WF) as ROB.
    destruct ROOM as (RM1 & RM2 & RM3 & RM4 & RM5).
    pose proof PCLT as PCLTu.
    (* the input buffer's block: range, footprint, whole-granule zero shadow (A_fr_loop's L0) *)
    assert (HbL : In (ac_buf F) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact INB).
    pose proof (V_apart_blk AI F RNG st LA LBL m HP (actx_okA_site F AOK) (ac_buf F) HbL) as VBUF.
    assert (BUFF : exists Ab nb, ab3_addr (ac_buf F) = Ab /\ ab3_size (ac_buf F) = nb
                   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk Ab (Ab + nb) /\ Ab + nb <= ATOP /\ Ab mod 16 = 0
                   /\ ExecF.rng RNG Ab nb
                   /\ ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad Ab)
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shlen (nb + 7))
                   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock_shadow m Ab nb).
    { clear - HP HbL. destruct (ac_buf F) as [[pb Ab] nb] eqn:EB.
      assert (INH : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap pb) Ab nb)
                       (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F)).
      { apply in_or_app. left. apply in_map_iff. exists (pb, Ab, nb). split; [reflexivity|]. exact HbL. }
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ pb Ab nb HP INH)
        as (NB & (ABK & N0 & ATP & A16) & BRNG & BSRNG & ASH & _).
      exists Ab, nb. exact (conj eq_refl (conj eq_refl (conj ABK (conj ATP (conj A16 (conj BRNG (conj BSRNG ASH))))))). }
    destruct BUFF as (Ab & nb & EAb & Enb & ABK & ATP & A16 & BRNG & BSRNG & ASH).
    rewrite EAb in BUF1, BUF3, IB1, IB3, VBUF. rewrite Enb in BUF3, BSZ, BM8, IB3, VBUF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in ABK.
    unfold Prelim.zlength in CUR, PLEN, PCLTu, BUF2, BUF3, IB2, IB3, E2.
    assert (PB : u8ro psegs m (mv_prog c) (to_bytes (d_prog d))) by (unfold u8ro; rewrite E1; exact PAY).
    assert (PRE : fetch_pre (V_A F) c (to_bytes (d_prog d))).
    { unfold fetch_pre. rewrite E1, E2, E3. unfold VSIZE, to_bytes. rewrite length_map.
      split; [exact WFC|]. split; [clear - FR32; unfold V_A, A_V_OFF; Z.div_mod_to_equations; lia|].
      repeat split.
      1-2: (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia).
      1-2: (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia).
      all: (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia). }
    assert (SZP : shz0 psegs m (mv_prog c) (mv_prog_len c)).
    { rewrite E1, E2. eapply (shz0_of_ablock_full psegs m Ab nb); [exact ASH| | | clear - A16 ABK BUF1 BUF3 IB1 IB3 BM8 ATP PLEN; Z.div_mod_to_equations; lia| exact BM8| | | ].
      1-2: (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia).
      1-2: (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia).
      all: (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia). }
    assert (BSR : ExecF.rng RNG (shadow_of (mv_prog c)) (Z.of_nat (nshz (mv_prog c) (mv_prog_len c)))).
    { rewrite E1, E2. eapply ExecF.rng_sub'; [exact BSRNG|]. rewrite nshz_val by (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia). rewrite shadow_of_div.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shlen, SHB.
      clear - ABK A16 BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP PLEN BSZ BM8 CUR PCLTu.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    (* the model: the walk is pure and total *)
    unfold dsl_unreachedD. apply A_zallocA.implMDA_getD.
    replace (zlength (d_prog d) <=? d_pc d) with false by (symmetry; apply Z.leb_gt; exact PCLT).
    pose proof (uloop_fun_total (length (d_prog d)) 0 d (vw_prog _ WF)) as ULT.
    specialize (ULT ltac:((clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia))).
    specialize (ULT ltac:(unfold Prelim.zlength; (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia))).
    destruct ULT as [[n' d'] UL].
    destruct (uloop_fun_frame _ _ _ _ _ (vw_prog _ WF) ltac:((clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia)) UL) as ([UE UPC UCR] & NB & PCE).
    pose proof (uloop_simA hp (length (d_prog d)) 0 d c (ac_pay F) (ac_cfg F) n' d' REL WF) as USM.
    specialize (USM ltac:(unfold Prelim.zlength; (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia))).
    specialize (USM ltac:((clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia))).
    destruct (USM UL) as (c' & UV & REL' & WF').
    pose proof (uloopv_facts (length (d_prog d)) c (to_bytes (d_prog d)) 0 WFC) as UF.
    specialize (UF ltac:(rewrite E2, E3; (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia))).
    specialize (UF ltac:((clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia))).
    specialize (UF ltac:(rewrite E2, E3; (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia))).
    rewrite UV in UF. cbn [fst snd] in UF. destruct UF as (UF1 & WFC' & UF3 & UF4 & UF5 & UF6 & UF7 & UF8 & UF9 & UF10 & UF11).
    eapply (implMDA_bind_evalA RNG _ _ d n' d' st); [rewrite unreached_loopD_eq, UL; reflexivity|].
    (* facts of the walk's end state *)
    assert (EQS : d_n_chk d' = d_n_chk d /\ d_n_fail d' = d_n_fail d /\ d_step_max d' = d_step_max d /\ d_out_bytes d' = d_out_bytes d
                  /\ d_arena d' = d_arena d /\ d_h d' = d_h d /\ d_t d' = d_t d /\ d_blocks d' = d_blocks d /\ d_prog d' = d_prog d
                  /\ d_cfg d' = d_cfg d /\ d_sched32 d' = d_sched32 d /\ d_alloc_n d' = d_alloc_n d /\ d_repeats d' = d_repeats d
                  /\ d_terse d' = d_terse d).
    { rewrite UE. dvcbnA. repeat split; reflexivity. }
    destruct EQS as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & Q12 & Q13 & Q14).
    (* the machine: li s5,0 ; the walk ; the tail *)
    apply A_zallocA.implMDA_prefix.
    change (lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31)
      with (lregs0 (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F)
              x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31).
    change (Z_to_bv 64 A_TR_UNR) with (Z_to_bv 64 A_TR_UNR0).
    apply A_tr_U0_head.
    eapply (A_tr_U0_loop (length (d_prog d)) RNG _ (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F)
              (ac_lo F) 0 c (to_bytes (d_prog d)) m FR fc).
    all: try (first [exact V| exact PB| exact MEMI| exact PRE| exact STK1| exact SZP| exact SHZV| exact RV| exact VIM
                    | exact FP3| exact FP6| exact FP7| exact BSR| exact (proj1 RTC)]).
    (* the side goals, two per sentence (    ; the 11-15 text closed them all in one `all:` sentence, 10.95 s u); the last goal
       (the continuation, a forall) is left by the idtac branch *)
    1: lazymatch goal with | |- amem_rng _ _ => unfold amem_rng, SHB, HIGHMEM_LO; rewrite E1, E2; (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia) | |- ExecF.rng _ _ _ => first [ rewrite E1, E2; eapply ExecF.rng_sub'; [exact BRNG| (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia)] | eapply ExecF.rng_sub'; [exact FP1| (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia)] ] | |- forall _, _ => idtac | |- _ => rewrite ?E1, ?E2, ?E3; (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia) end.
    1: lazymatch goal with | |- amem_rng _ _ => unfold amem_rng, SHB, HIGHMEM_LO; rewrite E1, E2; (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia) | |- ExecF.rng _ _ _ => first [ rewrite E1, E2; eapply ExecF.rng_sub'; [exact BRNG| (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia)] | eapply ExecF.rng_sub'; [exact FP1| (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia)] ] | |- forall _, _ => idtac | |- _ => rewrite ?E1, ?E2, ?E3; (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia) end.
    1: lazymatch goal with | |- amem_rng _ _ => unfold amem_rng, SHB, HIGHMEM_LO; rewrite E1, E2; (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia) | |- ExecF.rng _ _ _ => first [ rewrite E1, E2; eapply ExecF.rng_sub'; [exact BRNG| (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia)] | eapply ExecF.rng_sub'; [exact FP1| (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia)] ] | |- forall _, _ => idtac | |- _ => rewrite ?E1, ?E2, ?E3; (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia) end.
    1: lazymatch goal with | |- amem_rng _ _ => unfold amem_rng, SHB, HIGHMEM_LO; rewrite E1, E2; (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia) | |- ExecF.rng _ _ _ => first [ rewrite E1, E2; eapply ExecF.rng_sub'; [exact BRNG| (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia)] | eapply ExecF.rng_sub'; [exact FP1| (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia)] ] | |- forall _, _ => idtac | |- _ => rewrite ?E1, ?E2, ?E3; (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia) end.
    1: lazymatch goal with | |- amem_rng _ _ => unfold amem_rng, SHB, HIGHMEM_LO; rewrite E1, E2; (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia) | |- ExecF.rng _ _ _ => first [ rewrite E1, E2; eapply ExecF.rng_sub'; [exact BRNG| (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia)] | eapply ExecF.rng_sub'; [exact FP1| (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia)] ] | |- forall _, _ => idtac | |- _ => rewrite ?E1, ?E2, ?E3; (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia) end.
    (* side goal 6, amem_rng of the program (3.17 s u with the full fact set): a small fact set first *)
    1: (unfold amem_rng, SHB, HIGHMEM_LO; rewrite E1, E2; first [ (clear - ABK ATP A16 BUF1 BUF2 BUF3 IB1 IB2 IB3 BSZ BM8 VBUF PLEN CUR PCLTu AL AH TOP E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia) | (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia) ]).
    1: lazymatch goal with | |- amem_rng _ _ => unfold amem_rng, SHB, HIGHMEM_LO; rewrite E1, E2; (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia) | |- ExecF.rng _ _ _ => first [ rewrite E1, E2; eapply ExecF.rng_sub'; [exact BRNG| (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia)] | eapply ExecF.rng_sub'; [exact FP1| (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia)] ] | |- forall _, _ => idtac | |- _ => rewrite ?E1, ?E2, ?E3; (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia) end.
    1: lazymatch goal with | |- amem_rng _ _ => unfold amem_rng, SHB, HIGHMEM_LO; rewrite E1, E2; (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia) | |- ExecF.rng _ _ _ => first [ rewrite E1, E2; eapply ExecF.rng_sub'; [exact BRNG| (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia)] | eapply ExecF.rng_sub'; [exact FP1| (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia)] ] | |- forall _, _ => idtac | |- _ => rewrite ?E1, ?E2, ?E3; (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia) end.
    1: lazymatch goal with | |- amem_rng _ _ => unfold amem_rng, SHB, HIGHMEM_LO; rewrite E1, E2; (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia) | |- ExecF.rng _ _ _ => first [ rewrite E1, E2; eapply ExecF.rng_sub'; [exact BRNG| (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia)] | eapply ExecF.rng_sub'; [exact FP1| (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia)] ] | |- forall _, _ => idtac | |- _ => rewrite ?E1, ?E2, ?E3; (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia) end.
    1: lazymatch goal with | |- amem_rng _ _ => unfold amem_rng, SHB, HIGHMEM_LO; rewrite E1, E2; (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia) | |- ExecF.rng _ _ _ => first [ rewrite E1, E2; eapply ExecF.rng_sub'; [exact BRNG| (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia)] | eapply ExecF.rng_sub'; [exact FP1| (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia)] ] | |- forall _, _ => idtac | |- _ => rewrite ?E1, ?E2, ?E3; (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia) end.
    1: lazymatch goal with | |- amem_rng _ _ => unfold amem_rng, SHB, HIGHMEM_LO; rewrite E1, E2; (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia) | |- ExecF.rng _ _ _ => first [ rewrite E1, E2; eapply ExecF.rng_sub'; [exact BRNG| (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia)] | eapply ExecF.rng_sub'; [exact FP1| (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia)] ] | |- forall _, _ => idtac | |- _ => rewrite ?E1, ?E2, ?E3; (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia) end.
    intros m' y1 y5 y6 y10 y11 y12 y13 y14 y15 y16 y17. rewrite UV. intros V' ST' MU' WM' MI'.
    pose proof REL' as (E1' & E2' & E3' & E4' & E5' & E6' & E7' & E8' & E9' & E10' & E11' & E12' & E13' & E14' & E15' & E16' & E17'
                        & E18' & E19' & Erest').
    eapply (A_tr_U0_tail RNG _ (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) n' c' m' FR fc);
      [exact VIM| | | | | exact V'| exact WFC'| exact MI'| exact FP6| |].
    (* the four arithmetic premises, one per sentence (    ; 11-15: inside the dispatch, 5.1 s u) *)
    1: (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3 NB UF7 UF8 UF9 E10 E18 E19 Q1 Q2 Q3 Q4; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia).
    1: (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3 NB UF7 UF8 UF9 E10 E18 E19 Q1 Q2 Q3 Q4; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia).
    1: (rewrite UF7, E18; (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3 NB UF7 UF8 UF9 E10 E18 E19 Q1 Q2 Q3 Q4; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia)).
    1: (rewrite UF8, E19; (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3 NB UF7 UF8 UF9 E10 E18 E19 Q1 Q2 Q3 Q4; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia)).
    - (* n' = 0: nothing to report *)
      intros N0. apply ExecF.evtF_done. rewrite N0. cbv beta iota. rewrite Z.eqb_refl. cbv iota. apply A_zallocA.implMDA_retD.
      apply ExecF.evtF_done. split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_refl|].
      assert (CL : MemInvA librep hp AI glob_shzA F RNG d' st m' /\ sprivXA F SPE T sv m' /\ presFA AI F (winFA F SPE) m m').
      { eapply (frag_closeA librep hp AI glob_shzA LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F K SPE RNG d d' st m m' T sv
                  c c' LA LBL errv _ (ac_s1 F - 16) SP MO SPR MU' WM' MI' ST');
          [ constructor; [left; cbn; (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3 NB UF7 UF8 UF9 E10 E18 E19 Q1 Q2 Q3 Q4; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia)| constructor; [right; cbn; (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3 NB UF7 UF8 UF9 E10 E18 E19 Q1 Q2 Q3 Q4; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia)| constructor]]
          | (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3 NB UF7 UF8 UF9 E10 E18 E19 Q1 Q2 Q3 Q4; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia) | (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3 NB UF7 UF8 UF9 E10 E18 E19 Q1 Q2 Q3 Q4; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia) | exact V' | exact REL' | exact WF' | exact UF10 | exact UF6
          | exact Q5 | exact Q6 | exact Q7 | exact Q8 | exact Q9 | exact Q10 | exact Q11 | exact Q12 ]. }
      destruct CL as (CL1 & CL2 & CL3).
      exists y1, y5, y6, x7, y10, y11, y12, y13, y14, y15, y16, y17, (Z_to_bv 64 0), x19, x20, x28, x29, x30, x31, FR, fc, m', T.
      split; [reflexivity|]. split; [exact FRM|]. split; [exact CL1|]. split; [exact CL2|]. split; [exact SINV|].
      split; [exact CL3|]. split; [intros af H; exact H| reflexivity].
    - (* n' <> 0: the counters, failed, the FAIL line *)
      intros m'' NZ V'' MU'' WM'' MI''. apply ExecF.evtF_done. cbv beta.
      replace (n' =? 0) with false by (symmetry; apply Z.eqb_neq; exact NZ). cbv iota.
      apply implMDA_modify_bindU0. cbv beta. apply A_zallocA.implMDA_getD. cbv beta.
      set (d2 := sd_failed (sd_n_fail (sd_n_chk d' (d_n_chk d' + n')) (d_n_fail d' + n')) true).
      assert (MUall : munch [(V_A F + 16, V_A F + 40); (ac_s1 F - 16, ac_s1 F); (V_A F + 120, V_A F + 140)] m m'').
      { eapply munch_trans; [eapply munch_weaken; [| exact MU']| eapply munch_weaken; [| exact MU'']];
          unfold sub_fp; cbn [outside]; intros x Hx; clear - Hx; lia. }
      assert (WMall : wmono psegs m m'') by (eapply wmono_trans; [exact WM'| exact WM'']).
      assert (ST'' : stk psegs m'' (ac_lo F) (ac_s1 F)).
      { eapply stk_transport_disjoint; [exact ST'| exact MU''| exact WM''|]. cbn [disjoint_from]. split; [| exact I].
        (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3 NB UF7 UF8 UF9 E10 E18 E19 Q1 Q2 Q3 Q4; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia). }
      assert (REL2 : vm_rel hp (ac_pay F) (ac_cfg F) d2 (utail_vmc c' n')).
      { clear - REL'. subst d2. unfold utail_vmc. vm_rel_fromA REL'. }
      assert (WF2 : vm_wf d2).
      { (*       the counters' bounds from their own few facts first (fu1: 2.67 / 2.60 s u over the whole fact set) *)
        assert (C1 : 0 <= d_n_chk d' + n' < 2^63) by first [ (clear - RCHK RM1 NB Q1 PLEN; lia) | (clear - RCHK RFAIL RM1 RM2 RM3 NB Q1 Q2 PLEN CUR; unfold VSIZE in *; lia) | (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3 NB UF7 UF8 UF9 E10 E18 E19 Q1 Q2 Q3 Q4; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia) ].
        assert (C2 : 0 <= d_n_fail d' + n' < 2^63) by first [ (clear - RFAIL RM2 NB Q2 PLEN; lia) | (clear - RCHK RFAIL RM1 RM2 RM3 NB Q1 Q2 PLEN CUR; unfold VSIZE in *; lia) | (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3 NB UF7 UF8 UF9 E10 E18 E19 Q1 Q2 Q3 Q4; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia) ].
        clear - WF' C1 C2. subst d2. destruct WF'; constructor; dvcbnA; try assumption; lia. }
      assert (CL : MemInvA librep hp AI glob_shzA F RNG d2 st m'' /\ sprivXA F SPE T sv m'' /\ presFA AI F (winFA F SPE) m m'').
      { eapply (frag_closeA librep hp AI glob_shzA LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F K SPE RNG d d2 st m m'' T sv
                  c (utail_vmc c' n') LA LBL errv _ (ac_s1 F - 16) SP MO SPR MUall WMall MI'' ST'');
          [ | | | exact V'' | exact REL2 | exact WF2
          | unfold utail_vmc; cbn [mv_arena]; exact UF10 | unfold utail_vmc; cbn [mv_h]; exact UF6
          | subst d2; dvcbnA; first [exact Q5| exact Q6| exact Q7| exact Q8| exact Q9| exact Q10| exact Q11| exact Q12]..].
        (* the window's three pieces and the two bounds, one lia per sentence (    ; 11-15: inside the dispatch) *)
        1: (constructor; [left; cbn; (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3 NB UF7 UF8 UF9 E10 E18 E19 Q1 Q2 Q3 Q4; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia)|]).
        1: (constructor; [right; cbn; (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3 NB UF7 UF8 UF9 E10 E18 E19 Q1 Q2 Q3 Q4; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia)|]).
        1: (constructor; [left; cbn; (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3 NB UF7 UF8 UF9 E10 E18 E19 Q1 Q2 Q3 Q4; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia)| constructor]).
        1: (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3 NB UF7 UF8 UF9 E10 E18 E19 Q1 Q2 Q3 Q4; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia).
        1: (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3 NB UF7 UF8 UF9 E10 E18 E19 Q1 Q2 Q3 Q4; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia). }
      destruct CL as ((c3 & MC3) & SPR2 & PR2).
      assert (SMX : d_step_max d2 = d_step_max d) by (subst d2; dvcbnA; exact Q3).
      assert (OB2 : d_out_bytes d2 + 239 < 2^63) by (subst d2; dvcbnA; rewrite Q4; clear - RM3; lia).
      pose proof (udecZ_lenU0 n') as LN1. pose proof (udecZ_lenU0 (d_step_max d2)) as LN2.
      unfold lregs0.
      eapply ImplAKit.implMDA_mono.
      { eapply (A_vsiteA.vnote_siteA librep hp AI glob_shzA LR_FRAME LR_VM GS_FRAME ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV
                  ACI_FILE ACI_BUF GS_SHO FREL RTMS HSM0 HSM VSN FWR FFLAG F RNG d2 st m'' c3
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_unreached _
                  [PL.PA_lu n'; PL.PA_lu (d_step_max d2)] AddrA.d___str__35 (ac_s1 F) []).
        - exact (actx_okA_site F AOK).
        - exact FP.
        - exact MC3.
        - exact SMF0.
        - exact SMF3.
        - clear - A32 ESP. unfold ARM_STACK_A, A_nsiteS.NOTE_STACK_A. lia.
        - clear - A32 ESP. unfold zlength. cbn [length]. lia.
        - clear - A32 ESP. Z.div_mod_to_equations. lia.
        - cbn [u64s]. split; [(clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3 NB UF7 UF8 UF9 E10 E18 E19 Q1 Q2 Q3 Q4; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia)|]. split; [cbn [length Z.of_nat]; (clear - VF FR32 ALO ALS AAB AB47 AL AH TOP ES1 ESP TS SAB A32 SPE16 LOS CUR PLEN PCLTu BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK A16 BSZ BM8 VBUF RCHK RFAIL RSM ROB RM1 RM2 RM3 E1 E2 E3 NB UF7 UF8 UF9 E10 E18 E19 Q1 Q2 Q3 Q4; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A, TR_STACK_A, A_TR_FRAME in *; lia)|]. intros i Hi. cbn in Hi. clear - Hi. lia.
        - vm_compute. reflexivity.
        - cbn [A_nsiteS.args_staticA A_nsiteS.arg_staticA app].
          rewrite !unsigned_lit by (pose proof (wf_step_max c' WFC') as R; unfold zu64 in R; clear - R NB PLEN; lia).
          rewrite UF9, E10, SMX. clear - NB PLEN RSM. repeat split; try exact I; lia.
        - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_lines.line_expect_unreached; [clear - NB PLEN; lia|].
          rewrite SMX. clear - RSM. lia.
        - vm_compute. reflexivity.
        - unfold zlength. rewrite !length_app. cbn [length DslBytes.s String.length Ascii.N_of_ascii]. clear - LN1 LN2. lia.
        - repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [clear - LN1; lia|]| apply bytes_ok_nil].
        - exact OB2.
        - exact FRM. }
      cbv beta. intros [[] d3] st3 RNG3 ms3 (LE3 & PO).
      destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR3 & fc3 & m3 & EMS & FRM3 & ED3
                      & MI3 & PR3 & MUN3 & WMN3 & KP3).
      cbn [snd] in MI3, ED3.
      replace (ret_pc (Z_to_bv 64 A_TR_TD0)) with (Z_to_bv 64 A_TR_TD0) in EMS
        by (symmetry; apply ret_pc_even; clear - A32; unfold A_TR_TD0; lia).
      split; [exact LE3|].
      exists (Z_to_bv 64 A_TR_TD0), t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, (Z_to_bv 64 n'), x19, x20, t3, t4, t5, t6, FR3, fc3, m3, T.
      split; [rewrite EMS; reflexivity|]. split; [exact FRM3|].
      split; [eexists; exact MI3|].
      split.
      { (* Orig/: the frame predicate across the note: the site keeps every byte from its sp = s1 up *)
        eapply (sprivXA_siteA AI F K SPE T sv m'' m3 (ac_s1 F) SP SPR2 PR3); [| clear; lia| exact WMN3].
        intros a Ha. apply KP3. clear - Ha. lia. }
      split; [exact SINV|].
      split; [| split; [intros af H; exact H| reflexivity]].
      eapply presFA_trans; [exact PR2|]. eapply presFA_weaken; [exact PR3|].
      intros a Ha. unfold winFA. right. unfold winVA, V_A, A_V_OFF, A_V_SIZE in Ha.
      change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048. clear - Ha. lia.
  Qed.
End FrU0A.
