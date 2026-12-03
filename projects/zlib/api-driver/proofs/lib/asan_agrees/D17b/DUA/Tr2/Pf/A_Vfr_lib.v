(*                           (                      ,           's assignment of       ; api r2          ASAN, pin
               (sha256 f60a4cf2 of the stripped twin), lps         ):                            , module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf.A_Vfr_lib = the ONE copy of the image-dependent shared pieces of the VM
   frame's proofs (the A_V rows, A_S06_VOP, A_S07_U0 import it), under their 11-15 names, cut from           's e7 bases of
           D17b/DUA/Sp/A_fr_V0A.v / A_fr_V1A.v (replay 0; relabelled, repathed, strings mapped), each piece marked with
   its 11-15 file and lines:
   - A_fr_V0A: the Section's variables and hypotheses (the 11-15 ASan layer's own: frame laws, heap / runtime laws, the
     note site's callee contracts), vpost_earlierA, closeV1, T_failA, T_noteA, T_shortA, V_unknownA;
   - A_fr_V1A: vrd_factsA (over ArmReadA.rd_pre_ofA), vpc_closeA, closeVS.
   NOT restated (   ), imported instead: vpostA (D17b/DUA/Tr2/Seg/A_V_stmts, the rows' statement file), the image-free
   helpers (             's D17b/DUA/Tr2/Pf/A_Vchk_lib: implMDA_* , rw_cells_skipV / takeV, note_s1_premsA, fst_pairV ..),
   the walks (             's D17b/DUA/Tr2/Pf/A_S06_VOP_wH: A_tr_VF / VC / VS0 / VSJ / VU / VUj;              's
   D17b/DUA/Tr2/Sp/A_tr_J: lregs0 / lregs0j).
   r2 edits of the cut text are counted rules of my                 (                   ). Symbol plus offset only. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2 SysStepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface MonadF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ImplA ImplAKit FrameA FrameOccA Callee6a CalleeSnp6a CalleeFw6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require FrameFlagA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL Require Printf_model Printf_fmts Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpInv. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import ASpPure. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpPres. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ArmReadA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpKitF ASpClose.   (* afrag_openA, frag_closeA *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA A_nsiteS A_spvnA.   (* v1: T_noteA's note call *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslRunD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslRunDFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require RelroLawsA.   (* H35: the RELRO cells' laws *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require Import A_SegBase.   (* spctx_okA, sprivXA, jregsA *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require A_V_stmts.   (* vpostA: the rows' own post *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_tr_J.   (* v1: lregs0, lregs0j *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require Import A_S06_VOP_wH.   (* v1: A_tr_VF / VS0 / VSJ / VU / VUj and labels *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2.Pf Require U_S06_VOP_wH.   (* v1: fail_vmc / chk_vmc under A_S06_VOP_wH's vfail_vmc / vchk_vmc *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import AFpkTacA.   (* v1: fpAk, fptr, fprf (T_failA, T_noteA) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require Import A_Vchk_lib.   (* LAST: the image-free helpers *)
Local Coercion OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_of_le :
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le >-> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
Local Notation wz z := (Z_to_bv 64 z).
Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
Local Notation fp_le := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le.
Module PL := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.
Module UU8 := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp.U_u8.

Section FrV.
  Context {rc : runConstT}.
  (* ---- from 11-15 A_fr_V0A l.135-177 the Section's variables, abbreviations and hypotheses ---- *)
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
  #[local] Abbreviation TGT := (zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Abbreviation MINV := (MemInvA librep hp AI glob_shzA).
  #[local] Abbreviation PRES F SPE := (presFA AI F (winFA F SPE)).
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
  Hypothesis FREL : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.fake_release_a AHEAPa.
  Hypothesis RTMS : forall L RNG st LB m, AHEAPa L RNG st LB m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.rt_real_memset m.
  Hypothesis HSM0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 0.
  Hypothesis HSM : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 3.
  Hypothesis VSN : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeSnp6a.vsnprintf_run6a.
  Hypothesis FWR : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeFw6a.fwrite_run6a psa_so set_so_psa.
  Hypothesis FFLAG : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.FrameFlagA.fake_flag_a AI.
  (** the rows' post (A_V_stmts.vpostA, the one copy) at this Section's variables *)
  Local Notation vpostA := (A_V_stmts.vpostA librep hp AI glob_shzA).
  (* ---- from 11-15 A_fr_V0A l.191-199 vpost_earlierA ---- *)
  Lemma vpost_earlierA : forall F K SPE RNG T sv m0 m r st' RNG' ms',
    PRES F SPE m0 m -> vpostA F K SPE RNG T sv m r st' RNG' ms' -> vpostA F K SPE RNG T sv m0 r st' RNG' ms'.
  Proof.
    intros F K SPE RNG T sv m0 m r st' RNG' ms' PR (LE & y1 & y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y18 & y19
      & y20 & y21 & y28 & y29 & y30 & y31 & FR' & fc' & m' & T' & E & H1 & H2 & H3 & H4 & H5 & H6 & H7).
    split; [exact LE|].
    exists y1, y5, y6, y7, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19, y20, y21, y28, y29, y30, y31, FR', fc', m', T'.
    repeat (split; [assumption|]). split; [eapply presFA_trans; [exact PR| exact H5]|]. split; [exact H6| exact H7].
  Qed.
  (* ---- from 11-15 A_fr_V1A l.374-429 vrd_factsA ---- *)
  Lemma vrd_factsA : forall (F : actxA) (K : spconst) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem) (c : vmc),
    spctx_okA F K SPE -> fpA F RNG -> MemInvAc librep hp AI glob_shzA F RNG d st m c -> 0 < zlength (d_prog d) ->
    vmc_wf c /\ UU8.u8_pre (V_A F) c (to_bytes (d_prog d)) /\ u8ro psegs m (mv_prog c) (to_bytes (d_prog d))
    /\ shbase_ok psegs m /\ shz0 psegs m (V_A F) VSIZE /\ shz psegs m (mv_prog c) (mv_prog_len c)
    /\ amem_rng (V_A F) VSIZE /\ amem_rng (mv_prog c) (mv_prog_len c) /\ AddrA.img_hi <= V_A F /\ 0 < mv_prog_len c
    /\ mv_prog c + mv_prog_len c <= ac_lo F
    /\ ExecF.rng RNG (mv_prog c) (mv_prog_len c)
    /\ ExecF.rng RNG (shadow_of (mv_prog c)) (Z.of_nat (nshz (mv_prog c) (mv_prog_len c)))
    /\ shz0 psegs m (mv_prog c) (mv_prog_len c).
  Proof.
    intros F K SPE RNG d st m c SP FP MC PLP.
    pose proof SP as (AOK & _).
    pose proof (ArmReadA.rd_pre_ofA librep hp AI glob_shzA F RNG d st m c (actx_okA_site F AOK) MC PLP)
      as (WFC & PRE & PB & SHB0 & SZV & SZP & RV & RP & VIM & PL).
    apply MemInvAc_iff in MC. destruct MC as (LA & LBL & errv & MO).
    pose proof SP as (_ & _ & _ & _ & _ & _ & _ & _ & BUF1 & BUF2 & BUF3 & BSZ & BM8 & FB1 & FB2 & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & _).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & _).
    pose proof REL as (E1 & E2 & _).
    pose proof (@ATOP_lo _) as AL. pose proof (@ATOP_hi _) as AH.
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog_len _ WF) as PLEN.
    (* the input buffer's block (A_fr_V0A.V_headA's) *)
    assert (HbL : In (ac_buf F) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact INB).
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
    rewrite EAb in BUF1, BUF3, IB1, IB3. rewrite Enb in BUF3, BSZ, BM8, IB3.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in ABK.
    unfold Prelim.zlength in CUR, PLEN, BUF2, BUF3, IB2, IB3, E2, PLP.
    split; [exact WFC|]. split; [exact PRE|]. split; [exact PB|]. split; [exact SHB0|]. split; [exact SZV|].
    split; [exact SZP|]. split; [exact RV|]. split; [exact RP|]. split; [exact VIM|]. split; [exact PL|].
    split; [rewrite E1, E2; clear - BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK ALO AL AH; lia|].
    split.
    { rewrite E1, E2. eapply ExecF.rng_sub'; [exact BRNG| clear - BUF1 BUF2 BUF3 IB1 IB2 IB3 PLEN; lia]. }
    split.
    { rewrite E1, E2. eapply ExecF.rng_sub'; [exact BSRNG|].
      clear - ABK A16 BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP PLEN BSZ BM8 CUR PLP.
      rewrite nshz_val by lia. rewrite shadow_of_div.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shlen, SHB.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    rewrite E1, E2. clear - ASH ABK A16 BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP PLEN BSZ BM8 CUR PLP AL AH.
    eapply (shz0_of_ablock_full psegs m Ab nb); [exact ASH| lia| lia| Z.div_mod_to_equations; lia| exact BM8| lia| lia| lia].
  Qed.
  (* ---- from 11-15 A_fr_V0A l.203-234 closeV1 ---- *)
  Lemma closeV1 : forall F K SPE RNG (d d' : DS) st m m' T sv (c c' : vmc) LA LBL errv lo hi,
    spctx_okA F K SPE -> MemInvAo librep hp AI glob_shzA F RNG d st m c LA LBL errv -> sprivXA F SPE T sv m ->
    munch [(V_A F + lo, V_A F + hi)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
    0 <= lo -> lo <= hi -> hi <= 648 ->
    VAT psegs m' (V_A F) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' ->
    mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    MINV F RNG d' st m' /\ sprivXA F SPE T sv m' /\ PRES F SPE m m'.
  Proof.
    intros F K SPE RNG d d' st m m' T sv c c' LA LBL errv lo hi SP MO SPR MU WM MI' L0 LH H6 V' REL' WF'
      EAR EHV EA EH ET EB EP EC ES EN.
    pose proof SP as (AOK & FK5 & ESP & ES1 & SPE16 & LOS & SP0 & SAB & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & _).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (FKA _ FK5) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048 in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF.
    unfold A_TRF_SIZE in ESP.
    assert (VF : 0 <= ac_fr F /\ ac_fr F + 2048 <= ac_lo F /\ V_A F + 648 <= ac_lo F) by (unfold V_A, A_V_OFF in *; lia).
    eapply (frag_closeA librep hp AI glob_shzA LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F K SPE RNG d d' st m m' T sv c c'
              LA LBL errv _ (ac_lo F + 4096) SP MO SPR MU WM MI');
      [ eapply stk_munchA; [| exact MU| exact WM| cbn; split; [lia| exact I]];
          destruct STK as (S0 & S1 & S2); split; [exact S0|]; split; [lia|]; intros a Ha; apply S2; unfold ARM_STACK_A in *; lia
      | constructor; [left; cbn; unfold A_V_SIZE; lia| constructor]
      | lia | unfold ARM_STACK_A in ALS; lia
      | exact V' | exact REL' | exact WF' | exact EAR | exact EHV | exact EA | exact EH | exact ET | exact EB | exact EP
      | exact EC | exact ES | exact EN ].
  Qed.
  (* ---- from 11-15 A_fr_V1A l.434-448 vpc_closeA ---- *)
  Lemma vpc_closeA : forall (F : actxA) (K : spconst) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m m' : mem)
      (T : atrsA) (sv : svregs) (c : vmc) LA LBL errv (p' : Z),
    spctx_okA F K SPE -> MemInvAo librep hp AI glob_shzA F RNG d st m c LA LBL errv -> sprivXA F SPE T sv m ->
    d_pc d <= p' <= d_fe d ->
    VAT psegs m' (V_A F) (set_pc c p') -> munch [(V_A F + 16, V_A F + 24)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
    MINV F RNG (sd_pc d p') st m' /\ sprivXA F SPE T sv m' /\ PRES F SPE m m'.
  Proof.
    intros F K SPE RNG d st m m' T sv c LA LBL errv p' SP MO SPR PP V1 MU1 WM1 MI1.
    pose proof MO as (V & REL & WF & _).
    eapply (closeV1 F K SPE RNG d _ st m m' T sv c (set_pc c p') LA LBL errv 16 24 SP MO SPR MU1 WM1 MI1);
      [ lia | lia | lia | exact V1
      | clear - REL; vm_rel_fromA REL
      | clear - WF PP; destruct WF; constructor; dvcbnA; try assumption; lia
      | reflexivity.. ].
  Qed.
  (* ---- from 11-15 A_fr_V1A l.453-475 closeVS ---- *)
  Lemma closeVS : forall F K SPE RNG (d d' : DS) st m m' T sv (c c' : vmc) LA LBL errv lo hi k,
    spctx_okA F K SPE -> MemInvAo librep hp AI glob_shzA F RNG d st m c LA LBL errv -> sprivXA F SPE T sv m ->
    munch [(V_A F + lo, V_A F + hi); (ac_s1 F - k, ac_s1 F)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
    stk psegs m' (ac_lo F) (ac_s1 F) ->
    0 <= lo -> lo <= hi -> hi <= 648 -> 0 <= k <= 65536 ->
    VAT psegs m' (V_A F) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' ->
    mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    MINV F RNG d' st m' /\ sprivXA F SPE T sv m' /\ PRES F SPE m m'.
  Proof.
    intros F K SPE RNG d d' st m m' T sv c c' LA LBL errv lo hi k SP MO SPR MU WM MI' ST1 L0 LH H6 KK V' REL' WF'
      EAR EHV EA EH ET EB EP EC ES EN.
    pose proof SP as (AOK & FK5 & ESP & _).
    pose proof AOK as (A32 & ALO & ALS & _).
    unfold A_TRF_SIZE in ESP.
    eapply (frag_closeA librep hp AI glob_shzA LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F K SPE RNG d d' st m m' T sv c c'
              LA LBL errv _ (ac_s1 F - k) SP MO SPR MU WM MI' ST1);
      [ constructor; [left; cbn; unfold A_V_SIZE; lia| constructor; [right; cbn; lia| constructor]]
      | unfold ARM_STACK_A in ALS; lia | lia
      | exact V' | exact REL' | exact WF' | exact EAR | exact EHV | exact EA | exact EH | exact ET | exact EB | exact EP
      | exact EC | exact ES | exact EN ].
  Qed.
  (* ---- from 11-15 A_fr_V0A l.447-488 T_failA ---- *)
  Lemma T_failA : forall (F : actxA) (K : spconst) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem)
      (T : atrsA) (sv : svregs)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okA F K SPE -> fpA F RNG -> MINV F RNG d st m -> sprivXA F SPE T sv m -> slots_invA F K T ->
    d_n_fail d + 1 < 2^63 -> frm0 fc ->
    ImplA.implMDA RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslRunD.chk_fail d) st (vpostA F K SPE RNG T sv m)
      (MS (jregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz 1) x21 x28 x29 x30 x31) FR (wz A_TR_VF) fc None m
          (seg_rom psegs)).
  Proof.
    intros F K SPE RNG d st m T sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x28 x29 x30 x31 FR fc
      SP FP MI SPR SINV NF FRM.
    afrag_openA librep hp AI glob_shzA F SPE SP FP MI.
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E18 & E19 & _).
    pose proof (vw_n_fail _ WF) as RFAIL.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslRunD.chk_fail, DslPrimD.modify, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.modifyD.
    apply ImplAKit.implMDA_ret.
    change (jregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz 1) x21 x28 x29 x30 x31)
      with (lregs0j (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F)
              x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz 1) x21 x28 x29 x30 x31).
    eapply (A_tr_VF RNG _ (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) c m FR fc);
      [ exact VIM
      | clear - VF ALS AAB AB47; unfold V_A, A_V_OFF, VSIZE, ARM_STACK_A in *; lia
      | rewrite E19; clear - NF; lia
      | exact V | exact WFC | exact MEMI | exact FP6 | ].
    intros m1 y10 V1 MU1 WM1 MI1. apply ExecF.evtF_done.
    set (d2 := sd_failed (sd_n_fail d (d_n_fail d + 1)) true).
    assert (REL2 : vm_rel hp (ac_pay F) (ac_cfg F) d2 (vfail_vmc c)).
    { clear - REL. subst d2. unfold vfail_vmc, U_S06_VOP_wH.fail_vmc. vm_rel_fromA REL. }
    assert (WF2 : vm_wf d2).
    { assert (C2 : 0 <= d_n_fail d + 1 < 2^63) by (clear - RFAIL NF; lia).
      clear - WF C2. subst d2. destruct WF; constructor; dvcbnA; try assumption; lia. }
    assert (CL : MINV F RNG d2 st m1 /\ sprivXA F SPE T sv m1 /\ PRES F SPE m m1).
    { eapply (closeV1 F K SPE RNG d d2 st m m1 T sv c (vfail_vmc c) LA LBL errv 128 140 SP MO SPR MU1 WM1 MI1);
        [ lia | lia | lia | exact V1 | exact REL2 | exact WF2
        | reflexivity | reflexivity
        | subst d2; dvcbnA; reflexivity.. ]. }
    destruct CL as (CL1 & CL2 & CL3).
    split; [fprf|].
    exists x1, x5, x6, x7, y10, x11, x12, x13, x14, x15, x16, x17, x18, x19, (wz 1), x21, x28, x29, x30, x31, FR, fc, m1, T.
    split; [reflexivity|]. split; [exact FRM|]. split; [exact CL1|]. split; [exact CL2|]. split; [exact SINV|].
    split; [exact CL3|]. split; [intros af H; exact H| reflexivity].
  Qed.
  (* ---- from 11-15 A_fr_V0A l.498-591 T_noteA ---- *)
  Lemma T_noteA : forall (F : actxA) (K : spconst) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem)
      (T : atrsA) (sv : svregs) (c : vmc) (fmt line : list Z) (args : list PL.parg) (A sp rt : Z) (stw : list word)
      (ok : bool)
      (x5 x6 x7 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    spctx_okA F K SPE -> fpA F RNG -> MemInvAc librep hp AI glob_shzA F RNG d st m c -> sprivXA F SPE T sv m ->
    slots_invA F K T -> frm0 fc ->
    ac_sp F - ARM_STACK_A + A_nsiteS.NOTE_STACK_A <= sp -> sp + 8 * zlength stw <= ac_s1 F -> sp mod 16 = 0 ->
    bytes_at psegs m sp (u64s stw) ->
    A_nsiteS.fmt_staticA A fmt = true -> A_nsiteS.args_staticA ([x12; x13; x14; x15; x16; x17] ++ stw) args ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_lines.renders fmt args line ->
    PL.fp_calls (length fmt) fmt args = [] ->
    1 <= zlength line <= 239 -> Forall (fun ch => 0 <= ch < 256) line ->
    d_out_bytes d + 239 < 2^63 -> d_n_fail d + 1 < 2^63 ->
    ret_pc (wz rt) = wz rt ->
    (forall (RNG' : footprint) (m' : mem) (FR' : bvmap 5 word) (fc' : bv 32)
            (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Q' : machine_state -> Prop),
       fpA F RNG' -> sprivXA F SPE T sv m' ->
       (forall (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y21 y28 y29 y30 y31 : word),
          Q' (MS (jregsA F SPE y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 (wz 1) y21 y28 y29 y30 y31)
                 FR' (wz (if ok then A_TR_JOIN else A_TR_VF)) fc' None m' (seg_rom psegs))) ->
       ExecF.evtF psegs RNG' Q'
         (MS (mkR (wz rt) (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz SPE) (wz (ac_s1 F)) a0 a1 a2 a3 a4 a5 a6 a7
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
             FR' (wz rt) fc' None m' (seg_rom psegs))) ->
    ImplA.implMDA RNG
      (bindD (bindD (DslPrimD.dsl_vnote psa_so set_so_psa Lz line) (fun _ => DslPrimD.ret ok))
             (fun ok : bool => if ok then DslPrimD.ret tt else OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslRunD.chk_fail) d) st
      (vpostA F K SPE RNG T sv m)
      (MS (mkR (wz rt) (wz sp) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 (wz SPE) (wz (ac_s1 F)) (wz (V_A F)) (wz A)
               x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (wz AddrA.f_dsl_vnote) fc None m (seg_rom psegs)).
  Proof.
    intros F K SPE RNG d st m T sv c fmt line args A sp rt stw ok
      x5 x6 x7 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
      SP FP MC SPR SINV FRM SPL SPH SP16 BYS FMTS ARGS REN FPC LL BY OBR NF RTE WAY.
    pose proof SP as (AOK & _).   (* fpAk's site side reads it *)
    apply implMDA_bind_assocV.
    eapply implMDA_bindDV.
    { exact (A_spvnA.sp_vnoteA librep hp AI glob_shzA LR_FRAME LR_VM GS_FRAME ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV
               ACI_FILE ACI_BUF GS_SHO FREL RTMS HSM0 HSM VSN FWR FFLAG F K SPE RNG d st m T sv c fmt line args A sp stw
               (wz rt) x5 x6 x7 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
               SP FP MC SPR SPL SPH SP16 BYS FMTS ARGS REN FPC LL BY OBR FRM). }
    cbv beta. intros [] d3 st3 RNG3 ms3 (LE3 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6
                                         & FR3 & fc3 & m3 & EMS & FRM3 & ED3 & MI3 & SPR3 & PR3).
    subst ms3. cbn [snd] in ED3, MI3. subst d3.
    rewrite RTE.
    cbv beta. apply implMDA_bind_retV.
    assert (FP3' : fpA F RNG3) by (fpAk LE3; [ exact FP]).
    destruct ok; cbv beta iota.
    - (* ok: the join *)
      apply A_zallocA.implMDA_retD.
      eapply ExecF.evtF_mono.
      { eapply (WAY RNG3 m3 FR3 fc3 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
                  (fun ms => exists (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y28 y29 y30 y31 : word),
                     ms = MS (jregsA F SPE y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 (wz 1) y21 y28 y29 y30 y31)
                             FR3 (wz A_TR_JOIN) fc3 None m3 (seg_rom psegs)));
          [exact FP3'| exact SPR3|].
        intros y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y21 y28 y29 y30 y31.
        exists y1, y5, y6, y7, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19, (wz 1), y21, y28, y29, y30, y31. reflexivity. }
      cbv beta. intros ms (y1 & y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y18 & y19 & y20 & y21 & y28
                           & y29 & y30 & y31 & ->).
      split; [exact LE3|].
      exists y1, y5, y6, y7, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19, (wz 1), y21, y28, y29, y30, y31, FR3, fc3, m3, T.
      split; [reflexivity|]. split; [exact FRM3|]. split; [exact MI3|]. split; [exact SPR3|]. split; [exact SINV|].
      split; [exact PR3|]. split; [intros af H; exact H| reflexivity].
    - (* not ok: the fail tail *)
      apply A_zallocA.implMDA_prefix.
      eapply ExecF.evtF_mono.
      { eapply (WAY RNG3 m3 FR3 fc3 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
                  (fun ms => exists (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y28 y29 y30 y31 : word),
                     ms = MS (jregsA F SPE y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 (wz 1) y21 y28 y29 y30 y31)
                             FR3 (wz A_TR_VF) fc3 None m3 (seg_rom psegs)));
          [exact FP3'| exact SPR3|].
        intros y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y21 y28 y29 y30 y31.
        exists y1, y5, y6, y7, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19, (wz 1), y21, y28, y29, y30, y31. reflexivity. }
      cbv beta. intros ms (y1 & y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y18 & y19 & y20 & y21 & y28
                           & y29 & y30 & y31 & ->).
      eapply ImplAKit.implMDA_mono.
      { eapply (T_failA F K SPE RNG3 _ st3 m3 T sv y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y28 y29 y30 y31
                  FR3 fc3).
        - exact SP.
        - exact FP3'.
        - exact MI3.
        - exact SPR3.
        - exact SINV.
        - unfold A_nsiteS.vnote_dA. destruct (d_terse d); [| destruct (262144 <? _)]; cbn; exact NF.
        - exact FRM3. }
      intros r s' RNG'' ms' PO. destruct PO as (LE' & PO). split; [fptr; [exact LE3| exact LE']|].
      destruct PO as (z1 & z5 & z6 & z7 & z10 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z18 & z19 & z20 & z21 & z28 & z29 & z30
                      & z31 & FR' & fc' & m' & T'' & E & H1 & H2 & H3 & H4 & H5 & H6 & H7).
      exists z1, z5, z6, z7, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20, z21, z28, z29, z30, z31, FR', fc', m', T''.
      repeat (split; [assumption|]). split; [eapply presFA_trans; [exact PR3| exact H5]|]. split; [exact H6| exact H7].
  Qed.
  (* ---- from 11-15 A_fr_V0A l.597-631 T_shortA ---- *)
  Lemma T_shortA : forall (F : actxA) (K : spconst) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem)
      (T : atrsA) (sv : svregs) (c : vmc) (fmt line : list Z) (A : Z)
      (x1 x5 x6 x7 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okA F K SPE -> fpA F RNG -> MemInvAc librep hp AI glob_shzA F RNG d st m c -> sprivXA F SPE T sv m ->
    slots_invA F K T -> frm0 fc ->
    A_nsiteS.fmt_staticA A fmt = true ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_lines.renders fmt [] line ->
    PL.fp_calls (length fmt) fmt [] = [] ->
    1 <= zlength line <= 239 -> Forall (fun ch => 0 <= ch < 256) line ->
    d_out_bytes d + 239 < 2^63 -> d_n_fail d + 1 < 2^63 ->
    ImplA.implMDA RNG
      (bindD (bindD (DslPrimD.dsl_vnote psa_so set_so_psa Lz line) (fun _ => DslPrimD.ret false))
             (fun ok : bool => if ok then DslPrimD.ret tt else OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslRunD.chk_fail) d) st
      (vpostA F K SPE RNG T sv m)
      (MS (jregsA F SPE x1 x5 x6 x7 x10 (wz A) x12 x13 x14 x15 x16 x17 x18 x19 (wz 1) x21 x28 x29 x30 x31)
          FR (wz A_TR_VS0) fc None m (seg_rom psegs)).
  Proof.
    intros F K SPE RNG d st m T sv c fmt line A x1 x5 x6 x7 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x28 x29 x30 x31 FR fc
      SP FP MC SPR SINV FRM FMTS REN FPC LL BY OBR NF.
    destruct (note_s1_premsA F K SPE m SP) as (NS1 & NS2 & NS3 & NS4).
    apply A_zallocA.implMDA_prefix.
    apply (A_tr_VS0 RNG _ (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) m FR fc
             x1 x5 x6 x7 x10 (wz A) x12 x13 x14 x15 x16 x17 x18 x19 (wz 1) x21 x28 x29 x30 x31).
    apply ExecF.evtF_done. unfold lregs0j.
    eapply (T_noteA F K SPE RNG d st m T sv c fmt line [] A (ac_s1 F) A_TR_VSJ [] false);
      [ exact SP | exact FP | exact MC | exact SPR | exact SINV | exact FRM
      | exact NS1 | exact NS2 | exact NS3 | exact NS4
      | exact FMTS | exact I | exact REN | exact FPC | exact LL | exact BY | exact OBR | exact NF
      | apply ret_pc_even; clear; unfold A_TR_VSJ; lia
      | ].
    intros RNG' m' FR' fc' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Q' FP' SPR' HQ.
    apply (A_tr_VSJ RNG' Q' (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) m' FR' fc'
             (wz A_TR_VSJ) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 (wz 1) x21 t3 t4 t5 t6).
    apply ExecF.evtF_done. apply HQ.
  Qed.
  (* ---- from 11-15 A_fr_V0A l.636-712 V_unknownA ---- *)
  Lemma V_unknownA : forall (F : actxA) (K : spconst) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem)
      (T : atrsA) (sv : svregs) (sub : Z)
      (x1 x5 x6 x7 x10 x11 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okA F K SPE -> fpA F RNG -> MINV F RNG d st m -> sprivXA F SPE T sv m -> slots_invA F K T -> vroomA d -> frm0 fc ->
    9 <= sub < 256 ->
    ImplA.implMDA RNG
      (bindD OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslRunD.chk_enter (fun _ => bindD (vop_checkD psa_so set_so_psa TGT sub)
                                       (fun ok : bool => if ok then DslPrimD.ret tt else OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslRunD.chk_fail)) d) st
      (vpostA F K SPE RNG T sv m)
      (MS (lregsA F SPE x1 x5 x6 x7 x10 x11 (wz sub) x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31) FR (wz A_TR_VCHK) fc None m
          (seg_rom psegs)).
  Proof.
    intros F K SPE RNG d st m T sv sub x1 x5 x6 x7 x10 x11 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 FR fc
      SP FP MI SPR SINV ROOM FRM SB.
    afrag_openA librep hp AI glob_shzA F SPE SP FP MI.
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E18 & E19 & _).
    pose proof (vw_n_chk _ WF) as RCHK. pose proof (vw_n_fail _ WF) as RFAIL. pose proof (vw_out_bytes _ WF) as ROB.
    destruct ROOM as (RM1 & RM2 & RM3 & RM4 & RM5).
    (* the model: n_chk++, then vop_checkD's last branch *)
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslRunD.chk_enter. apply implMDA_modify_bindU0. cbv beta.
    set (d2 := sd_n_chk d (d_n_chk d + 1)).
    unfold vop_checkD, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslPrimD.fr_avail. apply implMDA_bind_assocV. apply implMDA_pure_bindV. cbv beta zeta. cbn [fst snd].
    unfold DSL_VOP_DIGEST, DSL_VOP_COUNT, DSL_VOP_LAST, DSL_VOP_LIVE, DSL_VOP_SLOT, DSL_VOP_OBJ, DSL_VOP_ALLOC.
    do 7 (rewrite (proj2 (Z.eqb_neq sub _)) by lia). cbv iota.
    (* the machine: the checks' entry, the unknown sub's walk *)
    apply A_zallocA.implMDA_prefix.
    change (lregsA F SPE x1 x5 x6 x7 x10 x11 (wz sub) x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31)
      with (lregs0 (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F)
              x1 x5 x6 x7 x10 x11 (wz sub) x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31).
    eapply (A_tr_VC RNG _ (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) sub c m FR fc);
      [ exact VIM
      | clear - VF ALS AAB AB47; unfold V_A, A_V_OFF, VSIZE, ARM_STACK_A in *; lia
      | clear - SB; lia
      | rewrite E18; clear - RM1; lia
      | exact V | exact WFC | exact MEMI | exact FP6 | exact FP3 | | ].
    2:{ intros m1 y10 y12 y16 Hs. exfalso. clear - SB Hs. lia. }
    intros m1 _ V1 MU1 WM1 MI1.
    assert (REL2 : vm_rel hp (ac_pay F) (ac_cfg F) d2 (vchk_vmc c)).
    { clear - REL. subst d2. unfold vchk_vmc, U_S06_VOP_wH.chk_vmc. vm_rel_fromA REL. }
    assert (WF2 : vm_wf d2).
    { assert (C1 : 0 <= d_n_chk d + 1 < 2^63) by (clear - RCHK RM1; lia).
      clear - WF C1. subst d2. destruct WF; constructor; dvcbnA; try assumption; lia. }
    assert (CL : MINV F RNG d2 st m1 /\ sprivXA F SPE T sv m1 /\ PRES F SPE m m1).
    { eapply (closeV1 F K SPE RNG d d2 st m m1 T sv c (vchk_vmc c) LA LBL errv 120 128 SP MO SPR MU1 WM1 MI1);
        [ lia | lia | lia | exact V1 | exact REL2 | exact WF2
        | reflexivity | reflexivity
        | subst d2; dvcbnA; reflexivity.. ]. }
    destruct CL as ((c2 & MC2) & SPR1 & PR1).
    (* Orig/: the format .str.31 is built by auipc (no frame word) *)
    apply (A_tr_VU RNG _ (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) m1 FR fc
             x1 x5 x6 x7 (wz (sub - 1)) x11 (wz sub) x13 x14 x15 (wz 6) x17 x18 x19 x20 (wz 1) x28 x29 x30 x31).
    apply ExecF.evtF_done. unfold lregs0j.
    assert (OB2 : d_out_bytes d2 + 239 < 2^63) by (subst d2; dvcbnA; clear - RM3; lia).
    assert (NF2 : d_n_fail d2 + 1 < 2^63) by (subst d2; dvcbnA; clear - RM2; lia).
    pose proof (udecZ_lenU0 sub) as LN1.
    destruct (note_s1_premsA F K SPE m1 SP) as (NS1 & NS2 & NS3 & NS4).
    eapply ImplAKit.implMDA_mono.
    { eapply (T_noteA F K SPE RNG d2 st m1 T sv c2 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_unknown
                _ [PL.PA_u sub] AddrA.d___str__31 (ac_s1 F) A_TR_VUJ [] false);
        [ exact SP | exact FP | exact MC2 | exact SPR1 | exact SINV | exact FRM
        | exact NS1 | exact NS2 | exact NS3 | exact NS4
        | vm_compute; reflexivity
        | cbn [A_nsiteS.args_staticA A_nsiteS.arg_staticA app]; rewrite unsigned_lit by (clear - SB; lia);
          split; [split; [clear - SB; lia| apply Z.mod_small; clear - SB; lia]| exact I]
        | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_lines.line_expect_unknown; clear - SB; lia
        | vm_compute; reflexivity
        | unfold zlength; rewrite !length_app; cbn [length DslBytes.s String.length Ascii.N_of_ascii]; clear - LN1; lia
        | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
        | exact OB2 | exact NF2
        | apply ret_pc_even; clear; unfold A_TR_VUJ; lia
        | ].
      intros RNG' m' FR' fc' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Q' FP' SPR' HQ.
      apply (A_tr_VUj RNG' Q' (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) m' FR' fc'
               (wz A_TR_VUJ) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 (wz 1) (wz 1) t3 t4 t5 t6).
      apply ExecF.evtF_done. apply HQ. }
    intros r s' RNG' ms' PO. eapply vpost_earlierA; [exact PR1| exact PO].
  Qed.
End FrV.
