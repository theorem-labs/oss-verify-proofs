(*                      (                            , helper scope (2);            row Sp/A_refileOA,                   ):
                                 = the AU RELABEL of the placed ASan                              (md5         , 0 replay lines),
   by            's                                         (paths and AddrA. qualifiers only); relabel_au         no REVIEW-ZLIB
   (the text walks no code; it is a contract / close lemma over the AU vocabulary). REVIEW-VOCAB ArmStmtA: the build over
                      decides (rc 0, the AU ArmStmtA's statements fit).
   RELABEL DATA CHECK (                   /       ; the     's        class check), every numeric literal of the text:
   - LAYOUT / MODEL values, not image data: 16 (block header), 47 / 64 (2^47, 2^64, the 64-byte granule), 63, 0x1000 (a page),
     2147450880 (the ASan shadow offset, the same on AU), 2048 (fk_fsize_2048's bound), and dsl.c's scratch sizes 8192 / 8208 /
     16384 / 16400 / 32768 / 32784 (the AU ArmStmtA.scratch_okA's own values);
   - IMAGE DATA, each checked against the AU image (AddrAU's symbol sizes, StdioFilesA): RSTDOUT + 232 = the AU __stdout_FILE
     (dz 232); RSTDOUT_BUF + 1024 inside the AU stdout buf (RSTDOUT_BUF = d_stdout__buf + 0x8, dz 1032); d_stdin__buf + 0x20
     inside the AU stdin buf (dz 1032), the AU canonical ACI_BUFH bound; d_fa_n + 0x4 = the end of the 4-byte fa_n (AU dz 32
     with its redzone); d_tramp_armed + 8 .. + 12 = exactly the AU d_tramp_n (4 bytes); d_sc_win + 0x8 = the end of the 8-byte
     sc_win pointer (AU dz 32 with its redzone). All hold on AU as on ASan.
   By hand, two Section-hypothesis rows set to the AU canonical forms of the placed AU AsanLawsA_r2 / A_pendGLA (so they convert
   at the instance): ACI_BUFH's bound (addr! (AddrAU.d_stdin__buf + 0x20)) and ACI_RSEG's range [AddrAU.seg0_lo,
   AddrAU.seg0_hi + 0x1000) (REVIEW-RSEG); both feed my AU Sp/A_pendGLO.minvc_close_callLO. Nothing else changed. *)
(*                          (                       ;              FREE row,           's word       ; rows A_A04, A_A10;
   api r2          ASAN, pin                     , lps         ): D17b/DUA/Tr2/Sp/A_refileOA.v, module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_refileOA = the r2 port of         D17b/DUA/Sp/A_refileOA.v (replay 0),
   names and statements kept. Base:           's one-off relabel/e12x (        ) by             = relabel_a1 + repath_a1
   (25 From lines, 74 qualified names) and two hand rows in the Section hypotheses: ACI_BUFH's bound (AddrAU.d_stdin__buf
   + 0x20) and ACI_RSEG's page bound (AddrAU.seg1_lo + 0x1000) (             ; both equal A_pendGA's spellings by value);
   relabel named d_tramp_armed (r2's name of            ), d_dsl_alloc_armed, d_sc_win + 0x8, d___stack_chk_guard,
   d_ofl_lock; name scan clean. No edit of mine besides this header. Its one unplaced input at publish time:
              's D17b/DUA/Tr2/Sp/A_refileOS (b68ef3fa). Symbol plus offset only. *)
(* reloc14 ac1d3507e2cb044e83f123253b1d18d3 *)
(*         (          ,           item 3): the proof of        's A_refileOS.refile_def_outA_stmt (r2), a copy of
          's A_refileA (7a7bd950) for a call that also writes sc_out's payload [outp, outp + ocap) (deflateParams):
   - [refile_agreeOA]: refile_agreeA with the write set X = strm_XoA; the output range lies in sc_out's scratch block,
     apart from every pay-arena / library / LBL block (A_minvA.scr_neqA) and from the image;
   - the scratch blocks after the call: their cells kept outside X, sc_out's payload from the call's post (the output
     range) and the frame rule (its rest);
   - the close is A_pendGLO.minvc_close_callLO (A_pendGLA's with X allowed in a scratch payload).        's header
     follows.
           (ASan refile_def, the proof of A_refileS.refile_defA_stmt; r0 DRAFT           ): RE-FILING A K_DEF SLOT after
   an in-place library call whose writes lie in the slot's own stream (its z_stream and its blocks), the ASan twin of
   DU/Sp/A_refile.refile_def_n. Its pieces:
   - [refile_agreeA]: what the call leaves of the library, from the call's frame rule (every client address of the
     heap interface outside the slot's footprint kept): the statics, the tables' footprint and every other slot's
     footprint are kept (U's AG; the twin of        's A_pendCloseA.call_agreeA for a slot in place);
   - LibRepAP.lu_sameA re-files the slot in the library at hnL;
   - the opened invariant is rebuilt by the call's close (A_pendGA's close with X in the slot's LBL blocks). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hsiteS A_hsiteA A_sitesA A_pendGA LibRepAP A_refileS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_pendGLA ArmKitM2A A_refileOS A_pendGLO.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require RelroLawsA.   (* H35: the RELRO cells' laws *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

(** two ids the block map sends to the same block are the same id (the library's blocks are distinct) *)
Lemma bmapA_injA : forall bl LBL b1 b2 (x : ablk3), List.NoDup LBL -> bmapA bl LBL b1 = Some x -> bmapA bl LBL b2 = Some x ->
  b1 = b2.
Proof.
  induction bl as [|[b' pr] bl IH]; intros [|blk LBL] b1 b2 x ND E1 E2; cbn in E1, E2; try discriminate.
  inversion ND as [|? ? NI ND']; subst.
  destruct (N.eqb_spec b' b1) as [<-|N1]; destruct (N.eqb_spec b' b2) as [<-|N2].
  - reflexivity.
  - injection E1 as <-. exfalso. apply NI. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.bmapA_In. exact E2.
  - injection E2 as <-. exfalso. apply NI. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.bmapA_In. exact E1.
  - eapply IH; eassumption.
Qed.

Lemma to_ablock_injA : forall (b1 b2 : ablk3), to_ablock b1 = to_ablock b2 -> b1 = b2.
Proof. intros [[p1 A1] n1] [[p2 A2] n2] E. cbn in E. injection E as E1 E2 E3. subst. reflexivity. Qed.

(** a payload-arena block is an arena block (       's A_pendCloseA.pay_arena_In, restated so this file needs no
    unlaid row) *)
Lemma pay_arena_InA : forall (b : ablk3) LA, In b (A_hsiteS.pay_arenaA LA) -> In b LA.
Proof. intros b LA H. unfold A_hsiteS.pay_arenaA in H. rewrite <- (firstn_skipn (length LA - 4) LA). apply in_or_app. left. exact H. Qed.

(** the table invariant's facts for a deflate slot re-filed with the same gz header and its DEF step to n *)
Lemma zt_slot_ok_refileA : forall (d : DS) e z ds z' ds' hnL, ZtInvU.ztinv d -> In e (d_h d) ->
  h_p e = Some (ZO_def z ds) -> ds_gzhead ds' = ds_gzhead ds ->
  (ZtInvU.def_hdr_ok (d_t d) (h_n e) ds -> ZtInvU.def_hdr_ok (d_t d) hnL ds') ->
  zt_slot_okA (d_t d) {| h_kind := K_DEF; h_p := Some (ZO_def z' ds'); h_n := hnL |}.
Proof.
  intros d e z ds z' ds' hnL H Hin Hp EG DS.
  pose proof H as ((HF & N1) & IB & DG & IH & IV & FT & XL & (RD & RI) & IC & WB & DH).
  unfold zt_slot_okA. cbn [h_p h_n]. rewrite EG. split; [| apply DS; exact (DH e z ds Hin Hp)].
  destruct (DG e z ds Hin Hp) as [G0|(Gin & GN)]; [left; exact G0| right].
  split; [exact Gin|]. split; [exact GN|]. split; [| exact (RD e z ds Hin Hp)].
  destruct (Z.eq_dec (ds_gzhead ds) 0) as [G0|G0].
  - exfalso. rewrite G0 in Gin. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.zi_head_posA _ HF 0 Gin). lia.
  - exact (XL e z ds Hin Hp G0).
Qed.

(** two cells read at the same place agree (A9_dprimeA.C8_det7, restated) *)
Lemma C8_detO : forall m A (w w' : word), rw_cells psegs m A [C8 w] -> ro_cells psegs m A [C8 w'] -> w = w'.
Proof.
  intros m A w w' [[_ B1] _] [_ B2]. cbn [cells_bytes cbytes] in B1, B2. rewrite app_nil_r in B1, B2.
  destruct B1 as (_ & _ & H1). destruct B2 as (_ & _ & H2).
  assert (E : le8 w = le8 w').
  { apply nth_error_ext. intros i. destruct (Nat.lt_ge_cases i 8) as [Hi|Hi].
    - rewrite <- (H1 i ltac:(rewrite length_le8; exact Hi)). apply (H2 i ltac:(rewrite length_le8; exact Hi)).
    - rewrite (proj2 (nth_error_None (le8 w) i)) by (rewrite length_le8; exact Hi).
      rewrite (proj2 (nth_error_None (le8 w') i)) by (rewrite length_le8; exact Hi). reflexivity. }
  rewrite <- (le_bytes_to_word_le8 w), <- (le_bytes_to_word_le8 w'), E. reflexivity.
Qed.

(** two CB cells as one (A9_dprimeA.CB2_merge7, restated) *)
Lemma CB2_mergeO : forall m A n1 n2 bs1 bs2 N, rw_cells psegs m A [CB n1 bs1; CB n2 bs2] -> (n1 + n2)%nat = N ->
  exists bs, rw_cells psegs m A [CB N bs].
Proof.
  intros m A n1 n2 bs1 bs2 N H E. pose proof (rw_cells_merge psegs m A [] [CB n1 bs1; CB n2 bs2] [] H) as X.
  cbn [app cells_size csize] in X. rewrite Nat.add_0_r in X. rewrite E in X. eexists; exact X.
Qed.

Section RefileA.
  Context {rc : runConstT}.
  Variable srep_defA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_infA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trepA : mem -> zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIBX := (librepAx srep_defA srep_infA trepA tfpA).
  Hypothesis TFP : TREP_FP_A trepA tfpA.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.

  (** what an in-place call on slot [i]'s stream leaves of the library: every address the representation reads
      outside the slot's own footprint is kept (U's AG in A_refile.refile_def_n) *)
  Lemma refile_agreeOA : forall F RNG s LA LBL sp m m' (d : DS) ps HA L' RNG' st' LB' (i : nat) pv z ds outp ocap bo,
    actx_siteA F -> AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m -> ac_lo F <= sp ->
    (forall a, 0 <= a < 2^64 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) sp a ->
       ~ A_refileOS.strm_XoA (bmapA (d_blocks d) LBL) pv ds outp ocap a ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    AHEAPa L' RNG' st' LB' m' -> incl (LBa F LA LBL) LB' ->
    LIBX m d ps LA LBL HA -> List.NoDup (map fst (d_blocks d)) ->
    (i < 16)%nat -> h_p (nth i (d_h d) h_empty) = Some (ZO_def z ds) -> nth i ps 0 = pv ->
    (* the output range, in a scratch block *)
    In bo (scr_tailA LA) -> ab3_addr bo + 16 <= outp -> outp + ocap <= ab3_addr bo + ab3_size bo ->
    keepsA m m' (fun a => statics_rngA a \/ tfpA (d_t d) LA HA a
                          \/ (exists j, (j < 16)%nat /\ j <> i
                                        /\ slot_fpA (bmapA (d_blocks d) LBL) (nth j ps 0) (nth j (d_h d) h_empty) a))
    (*          the other scratch blocks, and the dsl statics (the scratch pointers) *)
    /\ (forall b a, In b (scr_tailA LA) -> b <> bo -> ab3_addr b <= a < ab3_addr b + ab3_size b ->
          m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None))
    /\ (forall a, A_DSLC_LO <= a < A_DSLC_HI ->
          m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None))
    (* and the output block's payload outside the output range *)
    /\ (forall a, ab3_addr bo <= a < ab3_addr bo + ab3_size bo -> ~ (outp <= a < outp + ocap) ->
          m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)).
  Proof.
    intros F RNG s LA LBL sp m m' d ps HA L' RNG' st' LB' i pv z ds outp ocap bo AOK HP SPL ZP0 HP' INC LX NDB HI EI EPV
      HBO BOL BOH.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    (* the frame rule split: outside the stream's footprint and outside the output range *)
    assert (ZP : forall a, 0 <= a < 2^64 ->
               OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) sp a ->
               ~ A_refileS.strm_XA (bmapA (d_blocks d) LBL) pv ds a -> ~ (outp <= a < outp + ocap) ->
               m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)).
    { intros a H1 H2 H3 H4. apply ZP0; [exact H1| exact H2|]. intros [X|X]; [exact (H3 X)| exact (H4 X)]. }
    destruct LX as ((STA & FR1) & (TR & SLOTS) & LRL & PERM & SAP & LEN4 & HL16 & PL16 & SWA & ZTI & BTA).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
    assert (INB : forall b, In b (LA ++ LBL) -> In (to_ablock b) (LBa F LA LBL)).
    { intros b Hb. apply in_or_app; left. apply in_map. apply in_or_app; right. exact Hb. }
    (* the blocks of LA ++ LBL: inside the heap's bounds; two different ones are apart *)
    assert (BB : forall b, In b (LA ++ LBL) ->
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI <= ab3_addr b /\ 0 <= ab3_size b
                 /\ ab3_addr b + ab3_size b <= ATOP).
    { intros [[p A] n] Hb.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP (INB _ Hb))
        as (B0 & Bs & B1).
      cbn in B0, Bs, B1. unfold ab3_addr, ab3_size. cbn [fst snd]. lia. }
    assert (DJ : forall b1 b2, In b1 (LA ++ LBL) -> In b2 (LA ++ LBL) -> b1 <> b2 ->
                 ab3_addr b1 + ab3_size b1 <= ab3_addr b2 \/ ab3_addr b2 + ab3_size b2 <= ab3_addr b1).
    { intros [[p1 A1] n1] [[p2 A2] n2] H1 H2 NE.
      assert (NE' : to_ablock (p1, A1, n1) <> to_ablock (p2, A2, n2)) by (intros E; apply NE; apply to_ablock_injA; exact E).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                    (INB _ H1) (INB _ H2) NE') as D.
      unfold ab3_addr, ab3_size. cbn in D |- *. lia. }
    (* LA's blocks and LBL's are distinct; LBL has no repeats *)
    assert (NDL : List.NoDup (map to_ablock LA ++ map to_ablock LBL)).
    { unfold LBa in ND. apply NoDup_app_remove_r in ND. rewrite !map_app in ND.
      exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.nodup_app_lA _ _ ND). }
    assert (LALBL : forall b1 b2, In b1 LA -> In b2 LBL -> b1 <> b2).
    { intros b1 b2 H1 H2 ->. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.nodup_app_disjA;
        [exact NDL| apply in_map; exact H1| apply in_map; exact H2]. }
    assert (NDLBL : List.NoDup LBL)
      by (apply (NoDup_map_inv to_ablock); exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.nodup_app_lA _ _ NDL)).
    assert (NDS : List.NoDup (slots_blksA (d_h d))) by (eapply Permutation_NoDup; [exact PERM| exact NDB]).
    assert (LBI : forall b blk', bmapA (d_blocks d) LBL b = Some blk' -> In blk' (LA ++ LBL))
      by (intros b blk' E; apply in_or_app; right; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.bmapA_In; exact E).
    assert (PAI : forall b, In b (A_hsiteS.pay_arenaA LA) -> In b (LA ++ LBL))
      by (intros b Hb; apply in_or_app; left; apply pay_arena_InA; exact Hb).
    assert (PAL : forall b, In b (A_hsiteS.pay_arenaA LA) -> In b LA)
      by (intros b Hb; apply pay_arena_InA; exact Hb).
    assert (LBLI : forall b blk', bmapA (d_blocks d) LBL b = Some blk' -> In blk' LBL)
      by (intros b blk' E; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.bmapA_In; exact E).
    (* the output range's block bo: a scratch block, apart from every other block of the list and above the image *)
    assert (BOI : In bo (LA ++ LBL)) by (apply in_or_app; left; apply In_scr_tailA; exact HBO).
    assert (NOB : forall b a, In b (LA ++ LBL) -> b <> bo -> ab3_addr b <= a < ab3_addr b + ab3_size b ->
                  ~ (outp <= a < outp + ocap)).
    { intros b a Hb NE Ha Ho. destruct (DJ b bo Hb BOI NE) as [D|D]; lia. }
    assert (NOLB : forall b, In b (lib_arenaA LA) \/ In b LBL -> b <> bo).
    { intros b Hb ->. apply (scr_neqA AI _ _ _ F LA LBL m bo (to_ablock bo) HP HBO); [| reflexivity].
      apply in_or_app; left; apply in_map.
      destruct Hb as [Hb|Hb]; [apply in_or_app; right; apply in_or_app; left; exact Hb|
                               apply in_or_app; right; apply in_or_app; right; exact Hb]. }
    assert (NOIMG : forall a, a < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI -> ~ (outp <= a < outp + ocap)).
    { intros a Ha Ho. pose proof (BB bo BOI) as (B0 & _ & _). lia. }
    (* slot i: its z_stream in a payload block of LA *)
    pose proof (SLOTS i HI) as SRi. unfold slot_repA in SRi. destruct SRi as (_ & _ & SRi). rewrite EI in SRi.
    destruct SRi as ((bi & Hbi & Epi & Hni) & _). rewrite EPV in Epi.
    pose proof (BB bi (PAI bi Hbi)) as (BI0 & BIs & BI1).
    assert (OCCi : h_p (nth i (d_h d) h_empty) <> None) by (rewrite EI; discriminate).
    (* where the slot's footprint X lies *)
    assert (XW : forall a, A_refileS.strm_XA (bmapA (d_blocks d) LBL) pv ds a ->
                 (ab3_addr bi <= a < ab3_addr bi + ab3_size bi)
                 \/ exists b' blk', In b' (def_blksA ds) /\ bmapA (d_blocks d) LBL b' = Some blk' /\ In blk' LBL
                                    /\ ab3_addr blk' <= a < ab3_addr blk' + ab3_size blk').
    { intros a [Hs|(b' & blk' & Hb' & E' & Hr')].
      - left. unfold fp_strmA in Hs. lia.
      - right. exists b', blk'. split; [exact Hb'|]. split; [exact E'|]. split; [exact (LBLI _ _ E')| exact Hr']. }
    (* an address of a block of LA other than bi, or of LBL outside the slot's blocks, is not in X *)
    assert (NXA : forall b a, In b LA -> b <> bi -> ab3_addr b <= a < ab3_addr b + ab3_size b ->
                  ~ A_refileS.strm_XA (bmapA (d_blocks d) LBL) pv ds a).
    { intros b a Hb NE Ha Xa. destruct (XW a Xa) as [Hr|(b' & blk' & Hb' & E' & IL & Hr)].
      - destruct (DJ b bi (in_or_app _ _ _ (or_introl Hb)) (PAI bi Hbi) NE) as [D|D]; lia.
      - destruct (DJ b blk' (in_or_app _ _ _ (or_introl Hb)) (in_or_app _ _ _ (or_intror IL)) (LALBL b blk' Hb IL)) as [D|D];
          lia. }
    (* the statics and ihdr: client image, below the heap *)
    assert (KST : forall a, 0 <= a < 2^64 -> statics_rngA a \/ ihdr_rangeA a ->
                  m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)).
    { intros a Ha0 Ha. pose proof ACI_DSLC as (iv & IN & IL & IH). unfold A_DSLC_LO, A_DSLC_HI in IL, IH.
      assert (R : AddrAU.d_dsl_alloc_armed <= a < (AddrAU.d_sc_win + 0x8)) by (unfold statics_rngA, ihdr_rangeA in Ha; lia).
      apply ZP; [exact Ha0| right; left; exists iv; split; [exact IN| lia]| |
                 apply NOIMG; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI; lia].
      intros Xa. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BI0.
      destruct (XW a Xa) as [Hr|(b' & blk' & Hb' & E' & IL' & Hr)]; [lia|].
      pose proof (BB blk' (in_or_app _ _ _ (or_intror IL'))) as (B0 & _ & _).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B0. lia. }
    (* a block's shadow: pinned by the heap before and after *)
    assert (KBS : forall b a', In b (LA ++ LBL) -> ab3_addr b <= a' < ab3_addr b + ab3_size b ->
                  m' (Mem.wa (shadow_of a')) = m (Mem.wa (shadow_of a'))
                  /\ (wview psegs m (Mem.wa (shadow_of a')) <> None -> wview psegs m' (Mem.wa (shadow_of a')) <> None)).
    { intros [[p A] n] a' Hb Ha. unfold ab3_addr, ab3_size in Ha. cbn [fst snd] in Ha.
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p A n a' HP
                  (INB _ Hb) HP' (INC _ (INB _ Hb)) Ha) as [E W].
      split; [exact E| intros _; exact W]. }
    (* a client block of the list *)
    assert (CLB : forall b a, In b (LA ++ LBL) -> ab3_addr b <= a < ab3_addr b + ab3_size b ->
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) sp a).
    { intros [[p A] n] a Hb Ha. right; right; left. exists (to_ablock (p, A, n)). split; [exact (INB _ Hb)|].
      unfold ab3_addr, ab3_size in Ha. cbn [fst snd] in Ha. cbn. lia. }
    (* a scratch block is not a library-arena block nor an LBL block: the stream's footprint misses it *)
    assert (SNX : forall b a, In b (scr_tailA LA) -> ab3_addr b <= a < ab3_addr b + ab3_size b ->
                  ~ A_refileS.strm_XA (bmapA (d_blocks d) LBL) pv ds a).
    { intros b a Hb Ha Xa. pose proof (In_scr_tailA _ _ Hb) as HbL.
      assert (NEL : forall b', In b' (lib_arenaA LA) \/ In b' LBL -> b <> b').
      { intros b' Hb' ->. apply (scr_neqA AI _ _ _ F LA LBL m b' (to_ablock b') HP Hb); [| reflexivity].
        apply in_or_app; left; apply in_map.
        destruct Hb' as [Hb'|Hb']; [apply in_or_app; right; apply in_or_app; left; exact Hb'|
                                    apply in_or_app; right; apply in_or_app; right; exact Hb']. }
      destruct (XW a Xa) as [Hr|(b' & blk' & Hb' & E' & IL & Hr')].
      - destruct (DJ b bi (in_or_app _ _ _ (or_introl HbL)) (PAI bi Hbi)
                    (NEL bi (or_introl (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.pay_arenaA_sub _ _ Hbi))))
          as [D|D]; lia.
      - destruct (DJ b blk' (in_or_app _ _ _ (or_introl HbL)) (in_or_app _ _ _ (or_intror IL)) (NEL blk' (or_intror IL)))
          as [D|D]; lia. }
    split; [| split; [| split]].
    2: { intros b a Hb NE Ha. pose proof (In_scr_tailA _ _ Hb) as HbL.
         pose proof (BB b (in_or_app _ _ _ (or_introl HbL))) as (B0 & _ & B1).
         unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B0.
         apply ZP; [lia| exact (CLB b a (in_or_app _ _ _ (or_introl HbL)) Ha)| exact (SNX b a Hb Ha)|
                    exact (NOB b a (in_or_app _ _ _ (or_introl HbL)) NE Ha)]. }
    2: { intros a Ha. pose proof ACI_DSLC as (iv & IN & IL & IH).
         unfold A_DSLC_LO, A_DSLC_HI in *.
         apply ZP; [lia| right; left; exists iv; split; [exact IN| lia]| |
                    apply NOIMG; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI; lia].
         intros Xa. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BI0.
         destruct (XW a Xa) as [Hr|(b' & blk' & Hb' & E' & IL' & Hr)]; [lia|].
         pose proof (BB blk' (in_or_app _ _ _ (or_intror IL'))) as (B0 & _ & _).
         unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B0. lia. }
    2: { intros a Ha NO. pose proof (BB bo BOI) as (B0 & _ & B1).
         unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B0.
         apply ZP; [lia| exact (CLB bo a BOI Ha)| exact (SNX bo a HBO Ha)| exact NO]. }
    intros a Ha0 [HST|[HT|(j & Hj & NEj & HS)]].
    - exact (KST a Ha0 (or_introl HST)).
    - destruct (TFP m (d_t d) LA HA a TR HT) as [Hi|(b & Hb & Hr)]; [exact (KST a Ha0 (or_intror Hi))|].
      assert (HbL : In b LA) by (apply In_lib_arenaA; exact Hb).
      apply ZP; [exact Ha0| exact (CLB b a (in_or_app _ _ _ (or_introl HbL)) Hr)| |
                 exact (NOB b a (in_or_app _ _ _ (or_introl HbL)) (NOLB b (or_introl Hb)) Hr)].
      intros Xa. destruct (XW a Xa) as [_|(b' & blk' & Hb' & E' & IL & Hr')].
      + unfold A_refileS.strm_XA in Xa. destruct Xa as [Hs|(b' & blk' & Hb' & E' & Hr')].
        * apply (SAP i a HI); [rewrite EI; reflexivity| rewrite EPV; exact Hs| exact HT].
        * destruct (DJ b blk' (in_or_app _ _ _ (or_introl HbL)) (LBI _ _ E') (LALBL b blk' HbL (LBLI _ _ E'))) as [D|D];
            lia.
      + destruct (DJ b blk' (in_or_app _ _ _ (or_introl HbL)) (in_or_app _ _ _ (or_intror IL)) (LALBL b blk' HbL IL))
          as [D|D]; lia.
    - (* another slot's footprint *)
      assert (OCCj : h_p (nth j (d_h d) h_empty) <> None).
      { intros E. unfold slot_fpA in HS. rewrite E in HS. exact HS. }
      pose proof (SWA i j HI Hj (not_eq_sym NEj) OCCi OCCj) as NPV. rewrite EPV in NPV.
      pose proof (SLOTS j Hj) as SRj. unfold slot_repA in SRj. destruct SRj as (_ & _ & SRj). unfold slot_fpA in HS.
      (* the payload block of slot j is not bi *)
      assert (PBJ : forall bj, In bj (A_hsiteS.pay_arenaA LA) -> nth j ps 0 = ab3_addr bj + 16 -> bj <> bi).
      { intros bj Hbj Ej ->. apply NPV. rewrite Ej, Epi. reflexivity. }
      (* a slot-j state block: not one of slot i's *)
      assert (SBJ : forall bj blkj a1, In bj (obj_blksA (h_p (nth j (d_h d) h_empty))) ->
                    bmapA (d_blocks d) LBL bj = Some blkj -> ab3_addr blkj <= a1 < ab3_addr blkj + ab3_size blkj ->
                    ~ A_refileS.strm_XA (bmapA (d_blocks d) LBL) pv ds a1).
      { intros bj blkj a1 Hbj Ej Ha Xa. pose proof (LBLI _ _ Ej) as ILj.
        destruct (XW a1 Xa) as [Hr|(b' & blk' & Hb' & E' & IL & Hr')].
        - destruct (DJ bi blkj (PAI bi Hbi) (in_or_app _ _ _ (or_intror ILj)) (LALBL bi blkj (PAL bi Hbi) ILj)) as [D|D];
            lia.
        - destruct (ablk3_eq_dec blk' blkj) as [->|NE].
          + pose proof (bmapA_injA _ _ _ _ _ NDLBL E' Ej) as ->.
            apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.slots_disjointA (d_h d) i j bj NDS (not_eq_sym NEj)
                     ltac:(rewrite HL16; exact HI) ltac:(rewrite HL16; exact Hj)); [rewrite EI; exact Hb'| exact Hbj].
          + destruct (DJ blk' blkj (in_or_app _ _ _ (or_intror IL)) (in_or_app _ _ _ (or_intror ILj)) NE) as [D|D]; lia. }
      destruct (h_p (nth j (d_h d) h_empty)) as [[bs|bs|zj dsj|zj stj]|] eqn:EJ; try contradiction.
      + destruct SRj as (_ & _ & (bj & Hbj & Ej & Hnj)). assert (0 <= zlength bs) by (unfold zlength; lia).
        apply ZP; [exact Ha0| exact (CLB bj a (PAI bj Hbj) ltac:(lia))| |
          exact (NOB bj a (PAI bj Hbj) (NOLB bj (or_introl (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.pay_arenaA_sub _ _ Hbj)))
                   ltac:(lia))].
        exact (NXA bj a (PAL bj Hbj) (PBJ bj Hbj Ej) ltac:(lia)).
      + destruct SRj as (_ & _ & (bj & Hbj & Ej & Hnj)). assert (0 <= zlength bs) by (unfold zlength; lia).
        apply ZP; [exact Ha0| exact (CLB bj a (PAI bj Hbj) ltac:(lia))| |
          exact (NOB bj a (PAI bj Hbj) (NOLB bj (or_introl (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.pay_arenaA_sub _ _ Hbj)))
                   ltac:(lia))].
        exact (NXA bj a (PAL bj Hbj) (PBJ bj Hbj Ej) ltac:(lia)).
      + destruct SRj as ((bj & Hbj & Ej & Hnj) & _).
        destruct HS as [[Hs|(b' & blk' & Hb' & E' & Hr')]|(a' & [Hs|(b' & blk' & Hb' & E' & Hr')] & ->)].
        * unfold fp_strmA in Hs. apply ZP; [exact Ha0| exact (CLB bj a (PAI bj Hbj) ltac:(lia))| |
          exact (NOB bj a (PAI bj Hbj) (NOLB bj (or_introl (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.pay_arenaA_sub _ _ Hbj)))
                   ltac:(lia))].
          exact (NXA bj a (PAL bj Hbj) (PBJ bj Hbj Ej) ltac:(lia)).
        * apply ZP; [exact Ha0| exact (CLB blk' a (LBI _ _ E') Hr')| |
          exact (NOB blk' a (LBI _ _ E') (NOLB blk' (or_intror (LBLI _ _ E'))) Hr')].
          exact (SBJ b' blk' a ltac:(cbn [obj_blksA]; exact Hb') E' Hr').
        * unfold fp_strmA in Hs. exact (KBS bj a' (PAI bj Hbj) ltac:(lia)).
        * exact (KBS blk' a' (LBI _ _ E') Hr').
      + destruct SRj as ((bj & Hbj & Ej & Hnj) & _).
        destruct HS as [[Hs|(b' & blk' & Hb' & E' & Hr')]|(a' & [Hs|(b' & blk' & Hb' & E' & Hr')] & ->)].
        * unfold fp_strmA in Hs. apply ZP; [exact Ha0| exact (CLB bj a (PAI bj Hbj) ltac:(lia))| |
          exact (NOB bj a (PAI bj Hbj) (NOLB bj (or_introl (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.pay_arenaA_sub _ _ Hbj)))
                   ltac:(lia))].
          exact (NXA bj a (PAL bj Hbj) (PBJ bj Hbj Ej) ltac:(lia)).
        * apply ZP; [exact Ha0| exact (CLB blk' a (LBI _ _ E') Hr')| |
          exact (NOB blk' a (LBI _ _ E') (NOLB blk' (or_intror (LBLI _ _ E'))) Hr')].
          exact (SBJ b' blk' a ltac:(cbn [obj_blksA]; exact Hb') E' Hr').
        * unfold fp_strmA in Hs. exact (KBS bj a' (PAI bj Hbj) ltac:(lia)).
        * exact (KBS blk' a' (LBI _ _ E') Hr').
  Qed.

  (** the arm-level preservation over V's window from a call's frame rule whose write set X lies in heap blocks of
      LA ++ LBL (pc-inflate's PRI5 in A_wisiteA, for a call in place) *)
  Lemma presFA_refileA : forall F RNG s LA LBL sp m m' L' RNG' st' (X : Z -> Prop),
    actx_siteA F -> AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m -> ac_lo F <= sp -> sp <= ac_sp F ->
    (forall a, 0 <= a < 2^64 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) sp a -> ~ X a ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    AHEAPa L' RNG' st' (LBa F LA LBL) m' ->
    (forall a, X a -> exists b, In b (LA ++ LBL) /\ ab3_addr b <= a < ab3_addr b + ab3_size b) ->
    presFA AI F (winVA F) m m'.
  Proof.
    intros F RNG s LA LBL sp m m' L' RNG' st' X AOK HP SPL SPS ZP HP' XIN.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RV & VIM & VAB).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
    assert (XB : forall a, X a -> exists b, In b (LA ++ LBL) /\ ab3_addr b <= a < ab3_addr b + ab3_size b
                   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk (ab3_addr b) (ab3_addr b + ab3_size b)
                   /\ ab3_addr b + ab3_size b <= ATOP
                   /\ In (to_ablock b) (LBa F LA LBL)).
    { intros a Xa. destruct (XIN a Xa) as (b & Hb & Hr). exists b. split; [exact Hb|]. split; [exact Hr|].
      pose proof (blkA_range AI _ _ _ F LA LBL m b HP (in_or_app _ _ _ (or_intror Hb))) as (BK & _ & BT).
      split; [exact BK|]. split; [exact BT|]. apply in_or_app; left. apply in_map. apply in_or_app; right. exact Hb. }
    (* a block of the callers' list or a fake frame is not one of LA ++ LBL *)
    assert (NLB : forall bq b, In bq (ac_lb F) -> In b (LA ++ LBL) -> to_ablock bq <> to_ablock b).
    { intros bq b Hq Hb. pose proof ND as ND2. unfold LBa in ND2. rewrite map_app, <- app_assoc in ND2.
      eapply nodup_app_neq; [exact ND2| apply in_map; exact Hq|].
      apply in_or_app; left. apply in_map. exact Hb. }
    assert (NFK : forall bq b, In bq (ac_fk F) -> In b (LA ++ LBL) -> bq <> to_ablock b).
    { intros bq b Hq Hb E. pose proof ND as ND2. unfold LBa in ND2.
      apply (nodup_app_neq _ _ (to_ablock b) bq ND2); [apply in_map; apply in_or_app; right; exact Hb| exact Hq| symmetry; exact E]. }
    (* X is not in the shadow band *)
    assert (XNS : forall a', 0 <= a' < 2^47 -> ~ X (shadow_of a')).
    { intros a' Ha' Xa. destruct (XB _ Xa) as (b & Hb & Hr & BK & BT & _).
      assert (SR : SHB <= shadow_of a' < HIGHMEM_LO).
      { unfold shadow_of, SHB, HIGHMEM_LO. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. lia. }
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK. unfold SHB, HIGHMEM_LO in SR. lia. }
    intros a Ha HC. unfold aclientA in HC.
    destruct HC as [[H1 H2]|[(bq & Hb & Hr)|[(bq & Hb & Hr & NWa)|[[Hi NA]|(a' & Ha' & NWa & ->)]]]].
    - apply ZP; [exact Ha| left; lia|]. intros Xa. destruct (XB a Xa) as (b & _ & Hr & _ & BT & _). lia.
    - apply ZP; [exact Ha| |].
      + right; right; left. exists (to_ablock bq). split.
        * apply in_or_app; left; apply in_map. apply in_or_app; left; exact Hb.
        * destruct bq as [[pb Ab] kb]. unfold ab3_addr, ab3_size in Hr. cbn [fst snd] in Hr. cbn. exact Hr.
      + intros Xa. destruct (XB a Xa) as (b & Hb' & Hr' & _ & _ & INb).
        assert (INq : In (to_ablock bq) (LBa F LA LBL))
          by (apply in_or_app; left; apply in_map; apply in_or_app; left; exact Hb).
        destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INq INb
                    (NLB bq b Hb Hb')) as [D|D];
          destruct bq as [[pb Ab] kb]; destruct b as [[pb' Ab'] kb'];
          unfold ab3_addr, ab3_size in Hr, Hr'; cbn [fst snd] in Hr, Hr'; cbn in D; lia.
    - apply ZP; [exact Ha| right; right; left; exists bq; split; [apply in_or_app; right; exact Hb| exact Hr]|].
      intros Xa. destruct (XB a Xa) as (b & Hb' & Hr' & _ & _ & INb).
      assert (INq : In bq (LBa F LA LBL)) by (apply in_or_app; right; exact Hb).
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INq INb
                  (NFK bq b Hb Hb')) as [D|D];
        destruct b as [[pb' Ab'] kb']; unfold ab3_addr, ab3_size in Hr'; cbn [fst snd] in Hr'; cbn in D; lia.
    - apply ZP; [exact Ha| right; left; exact Hi|].
      intros Xa. destruct (XB a Xa) as (b & Hb' & Hr' & _ & _ & INb).
      destruct Hi as (iv & Hiv & Hri).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP INb) as (B0 & _ & _).
      destruct b as [[pb' Ab'] kb']. unfold ab3_addr, ab3_size in Hr'. cbn [fst snd] in Hr'. cbn in B0.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HI, B0. lia.
    - destruct Ha' as [X1|(bq & Hb & Hr)].
      + apply ZP; [exact Ha| |].
        * right; right; right. exists a'.
          split; [left; lia| symmetry; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.shad_shadow_of].
        * apply XNS. lia.
      + destruct bq as [[pq|cl] bA bn]; cbn in Hr.
        * destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ pq bA bn a' HP
                      (in_or_app _ _ _ (or_intror Hb)) HP' (in_or_app _ _ _ (or_intror Hb)) Hr) as [E W].
          split; [exact E| intros _; exact W].
        * pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP
                        (in_or_app _ _ _ (or_intror Hb))) as (B0 & _ & BB). cbn in B0, BB.
          apply ZP; [| |].
          -- unfold shadow_of, SHB. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B0.
             rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
          -- right; right; right. exists a'.
             split; [right; right; exists cl, bA, bn; split; [apply in_or_app; right; exact Hb| exact Hr]|].
             symmetry; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.shad_shadow_of.
          -- apply XNS. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B0. lia.
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** THE SITE                                                        *)
  (* ------------------------------------------------------------------ *)
  Variable hp : option zobj -> Z -> Prop.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation LIB := (librepA srep_defA srep_infA trepA tfpA).
  (** the representations' own laws (LibRepInstA.rep_lawsA_inst), for LibRepAP.lu_sameA *)
  Hypothesis REPL : rep_lawsA srep_defA srep_infA trepA tfpA.
  (** the VM's handle relation does not look into a deflate stream's state (hpA's form: only the payload word) *)
  Hypothesis HPD : forall z ds z' ds' pv, hp (Some (ZO_def z ds)) pv -> hp (Some (ZO_def z' ds')) pv.
  (** A_pendGA's laws, as there *)
  Hypothesis GS_ACI : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis ACI_SSP : exists iv, In iv CI /\ fst iv <= AddrAU.d___stack_chk_guard /\ AddrAU.d___stack_chk_guard + 8 <= snd iv.
  Hypothesis ACI_BUFH : exists iv, In iv CI /\ fst iv <= AddrAU.d_ofl_lock /\ (addr! (AddrAU.d_stdin__buf + 0x20)) <= snd iv.
  Hypothesis ACI_RSEG : exists iv, In iv CI /\ fst iv <= AddrAU.seg0_lo /\ (AddrAU.seg0_hi + 0x1000) <= snd iv.

  Theorem refile_def_outA : A_refileOS.refile_def_outA_stmt srep_defA srep_infA trepA tfpA hp AI glob_shzA.
  Proof.
    unfold A_refileOS.refile_def_outA_stmt.
    intros F RNG d s m m' c LA LBL errv HA slot z z' ds ds' hn hnL pv sp outp ocap AOK MO LX DI SLT NTH PWS SCO OPR OCR
           SPL SPS ZP JO HP' AEF' MI' RT' ST' SR' EBLK EGZ DSTEP.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & _).
    fold (LBa F LA LBL) in HP.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    (* ---- the output block: sc_out's scratch block, outp its payload's start ---- *)
    pose proof SCR as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA
                       & S1 & S2 & S3 & S4 & J1 & J2 & J3).
    assert (TL3 : scr_tailA LA = [(p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)])
      by (rewrite ELA; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_pendGLA.scr3_tailA).
    assert (HBO : In (p2, A2, 16400) (scr_tailA LA)) by (rewrite TL3; cbn; tauto).
    assert (HB1 : In (p1, A1, 8208) (scr_tailA LA)) by (rewrite TL3; cbn; tauto).
    assert (HB3 : In (p3, A3, 32784) (scr_tailA LA)) by (rewrite TL3; cbn; tauto).
    pose proof (blkA_range AI _ _ _ F LA LBL m (p2, A2, 16400) HP
                  ltac:(apply in_or_app; right; apply in_or_app; left; apply In_scr_tailA; exact HBO)) as (BKo & BSo & BTo).
    unfold ab3_addr, ab3_size in BKo, BSo, BTo. cbn [fst snd] in BKo, BSo, BTo.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BKo.
    assert (EO : outp = A2 + 16).
    { pose proof (C8_detO m _ _ _ S2 (proj1 SCO)) as E.
      apply (f_equal bv_unsigned) in E. rewrite !Z_to_bv_unsigned in E. unfold bv_wrap, bv_modulus in E.
      change (2 ^ Z.of_N 64) with (2 ^ 64) in E. rewrite !Z.mod_small in E by lia. lia. }
    subst outp.
    set (i := N.to_nat slot).
    assert (HI : (i < 16)%nat) by (unfold i; lia).
    assert (NTHi : nth i (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |})
      by (unfold i; rewrite <- nthN_nth; exact NTH).
    assert (PWi : nth i (pws c) 0 = pv) by (unfold i; rewrite <- nthN_nth; exact PWS).
    assert (EI : h_p (nth i (d_h d) h_empty) = Some (ZO_def z ds)) by (rewrite NTHi; reflexivity).
    pose proof (proj2 (di_ids _ DI)) as NDB.
    (* what the call keeps of the library and of the scratch blocks (refile_agreeOA) *)
    destruct (refile_agreeOA F RNG s LA LBL sp m m' d (pws c) HA (ac_L F) RNG (psa_m s) (LBa F LA LBL) i pv z ds
                (A2 + 16) ocap (p2, A2, 16400) AOK HP SPL ZP HP' (incl_refl _) LX NDB HI EI PWi HBO
                ltac:(unfold ab3_addr; cbn [fst snd]; lia) ltac:(unfold ab3_addr, ab3_size; cbn [fst snd]; lia))
      as (AG & KSC & KDS & KBO).
    pose proof LX as ((STA & FR1) & (TR & SLOTS) & LRL & PERM & SAP & LEN4 & HL16 & PL16 & SWA & ZTI & BTA).
    pose proof (SLOTS i HI) as SRi. unfold slot_repA in SRi. rewrite NTHi in SRi. cbn [h_kind h_p h_n kind_ofA] in SRi.
    destruct SRi as (_ & HPV & ILA & _).
    (* the library at the new entry, n = hnL (LibRepAP.lu_sameA) *)
    set (eN := {| h_kind := K_DEF; h_p := Some (ZO_def z' ds'); h_n := hnL |}).
    assert (LX' : librepAx srep_defA srep_infA trepA tfpA m' (sd_h d (set_nth i (d_h d) eN)) (set_nth i (pws c) pv)
                    LA LBL HA).
    { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.LU_SAME_A_ok srep_defA srep_infA trepA tfpA REPL
               m m' d (pws c) LA LBL HA i eN pv LX HI).
      - rewrite EI. unfold eN. cbn [h_p obj_blksA]. rewrite EBLK. apply Permutation_refl.
      - exact AG.
      - unfold slot_repA, eN. cbn [h_kind h_p h_n kind_ofA]. split; [reflexivity|].
        split; [rewrite <- PWi; exact HPV|]. split; [rewrite <- PWi; exact ILA| exact SR'].
      - intros _ a FS TF. apply (SAP i a HI); [rewrite EI; reflexivity| rewrite PWi; exact FS| exact TF].
      - intros _ j Hj NE Oj. rewrite <- PWi. apply (SWA j i Hj HI NE Oj). rewrite EI. discriminate.
      - apply (zt_slot_ok_refileA d (nth i (d_h d) h_empty) z ds z' ds' hnL ZTI); [| exact EI| exact EGZ|].
        + apply nth_In. rewrite HL16. exact HI.
        + rewrite NTHi. cbn [h_n]. exact DSTEP.
      - unfold bytes_tfp_newA, eN. cbn [h_p]. exact I. }
    assert (EDN : sd_h d (set_nth i (d_h d) eN) = A_refileS.refile_dA d slot z' ds' hnL)
      by (unfold A_refileS.refile_dA, eN, i; rewrite set_nthN_set_nth; reflexivity).
    assert (EPS : set_nth i (pws c) pv = pws c).
    { apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.set_nth_nth_errorA. rewrite <- PWi.
      apply nth_error_nth'. rewrite PL16. exact HI. }
    rewrite EDN, EPS in LX'.
    (* the VM side at the re-filed D-state (the VM's n kept: hn) *)
    set (dV := A_refileS.refile_dA d slot z' ds' hn).
    assert (HNR : 0 <= hn < 2^64).
    { pose proof (vw_h _ WF) as HW. rewrite Forall_forall in HW.
      assert (IN : In (nth i (d_h d) h_empty) (d_h d)) by (apply nth_In; rewrite (vw_h_len _ WF); exact HI).
      pose proof (HW _ IN) as X. rewrite NTHi in X. unfold h_wf in X. cbn in X. tauto. }
    assert (DIV : dinv dV).
    { unfold dV, A_refileS.refile_dA.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM2A.hstore_dinv; [exact DI| reflexivity| unfold K_DEF; lia| exact HNR]. }
    assert (RELV : vm_rel hp (ac_pay F) (ac_cfg F) dV c).
    { pose proof REL as (r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & r9 & r10 & r11 & r12 & r13 & r14 & r15 & r16 & r17 & r18
                         & r19 & r20 & r21 & r22 & r23 & r24 & r25 & r26 & HSR & r28 & r29).
      unfold dV, A_refileS.refile_dA. unfold vm_rel. cbn -[zlength set_nthN].
      repeat (split; [assumption|]). split; [| split; assumption].
      rewrite set_nthN_set_nth. fold i.
      assert (LC : length (mv_h c) = 16%nat) by (rewrite <- (hs_rel_length _ _ _ HSR); exact (vw_h_len _ WF)).
      assert (HR0 : h_rel hp (nth i (d_h d) h_empty) (nth i (mv_h c) hzero)) by (apply hs_rel_nth; [exact HSR| lia]).
      destruct (nth i (mv_h c) hzero) as [[k p] n] eqn:EC.
      rewrite NTHi in HR0. cbn in HR0. destruct HR0 as (Ek & Hp & Pr & En).
      rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.set_nth_nth_errorA (mv_h c) i (k, p, n))
        by (rewrite <- EC; apply nth_error_nth'; lia).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.hs_rel_putA; [exact HSR| lia|].
      cbn. split; [exact Ek|]. split; [exact (HPD _ _ _ _ _ Hp)|]. split; [lia| exact En]. }
    (* ---- the scratch blocks after the call ---- *)
    assert (KG : forall A0 cs, rw_cells psegs m A0 cs -> AddrAU.d_fa_n + 4 <= A0 ->
                 A0 + Z.of_nat (cells_size cs) <= AddrAU.d_tramp_armed + 8 -> rw_cells psegs m' A0 cs).
    { intros A0 cs RC L H. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact RC|].
      intros x Hx. destruct (KDS x ltac:(unfold A_DSLC_LO, A_DSLC_HI; lia)) as [E W].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.rd_keep_eq; assumption. }
    assert (KB : forall b A0 cs, In b (scr_tailA LA) -> b <> (p2, A2, 16400) -> rw_cells psegs m A0 cs ->
                 ab3_addr b <= A0 -> A0 + Z.of_nat (cells_size cs) <= ab3_addr b + ab3_size b -> rw_cells psegs m' A0 cs).
    { intros b A0 cs Hb NE RC L H. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact RC|].
      intros x Hx. destruct (KSC b x Hb NE ltac:(lia)) as [E W].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.rd_keep_eq; assumption. }
    assert (E1 : Z.of_nat 8192 = 8192) by (vm_compute; reflexivity).
    assert (E2 : Z.of_nat 16384 = 16384) by (vm_compute; reflexivity).
    assert (E3 : Z.of_nat 32768 = 32768) by (vm_compute; reflexivity).
    (* sc_out's payload: the output range from the call's post, its rest kept *)
    destruct JO as (jo & JO).
    pose proof (rw_cells_split_CB psegs m (A2 + 16) [] 16384 j2 [] [Z.to_nat ocap; (16384 - Z.to_nat ocap)%nat] J2
                  ltac:(cbn [sum_nat]; lia)) as J2s.
    cbn [mk_CB_cells app] in J2s.
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m (A2 + 16)
                         [CB (Z.to_nat ocap) (firstn (Z.to_nat ocap) j2)] _) J2s) as [_ J2b].
    cbn [cells_size csize] in J2b. rewrite Nat.add_0_r, Z2Nat.id in J2b by lia.
    assert (J2b' : rw_cells psegs m' (A2 + 16 + ocap)
                     [CB (16384 - Z.to_nat ocap) (firstn (16384 - Z.to_nat ocap) (skipn (Z.to_nat ocap) j2))]).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact J2b|].
      intros x Hx. cbn [cells_size csize] in Hx. rewrite Nat.add_0_r, Nat2Z.inj_sub, Z2Nat.id in Hx by lia.
      destruct (KBO x ltac:(unfold ab3_addr, ab3_size; cbn [fst snd]; lia) ltac:(lia)) as [E W].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.rd_keep_eq; assumption. }
    assert (J2m : rw_cells psegs m' (A2 + 16) [CB (Z.to_nat ocap) jo;
                                               CB (16384 - Z.to_nat ocap) (firstn (16384 - Z.to_nat ocap) (skipn (Z.to_nat ocap) j2))]).
    { apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m' (A2 + 16)
                      [CB (Z.to_nat ocap) jo] _)). split; [exact JO|].
      cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by lia. exact J2b'. }
    destruct (CB2_mergeO m' _ _ _ _ _ 16384%nat J2m ltac:(lia)) as (j2' & J2').
    assert (SCR' : scratch_okA m' dV LA).
    { unfold scratch_okA. split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
      exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2', j3. split; [exact ELA|].
      split; [apply KG; [exact S1| cbn; lia| cbn; lia]|]. split; [apply KG; [exact S2| cbn; lia| cbn; lia]|].
      split; [apply KG; [exact S3| cbn; lia| cbn; lia]|]. split; [apply KG; [exact S4| cbn; lia| cbn; lia]|].
      pose proof (blkA_range AI _ _ _ F LA LBL m (p1, A1, 8208) HP
                    ltac:(apply in_or_app; right; apply in_or_app; left; apply In_scr_tailA; exact HB1)) as (_ & _ & BT1).
      pose proof (blkA_range AI _ _ _ F LA LBL m (p3, A3, 32784) HP
                    ltac:(apply in_or_app; right; apply in_or_app; left; apply In_scr_tailA; exact HB3)) as (_ & _ & BT3).
      split; [| split; [exact J2'|]].
      - apply (KB (p1, A1, 8208)); [exact HB1| intros E; injection E; intros; lia| exact J1|
                                    unfold ab3_addr; cbn [fst snd]; lia|].
        rewrite E1. unfold ab3_addr, ab3_size; cbn [fst snd]. lia.
      - apply (KB (p3, A3, 32784)); [exact HB3| intros E; injection E; intros; lia| exact J3|
                                     unfold ab3_addr; cbn [fst snd]; lia|].
        rewrite E3. unfold ab3_addr, ab3_size; cbn [fst snd]. lia. }
    (* ---- where the call's write set lies ---- *)
    destruct ILA as (bi & Hbi & Epi & Hni). rewrite PWi in Epi.
    assert (XOK : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_pendGLO.call_X_okLO LA LBL
                    (A_refileOS.strm_XoA (bmapA (d_blocks d) LBL) pv ds (A2 + 16) ocap)).
    { intros a [[Hs|(b' & blk' & Hb' & E' & Hr')]|Ho].
      - left. exists bi. split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.pay_arenaA_sub; exact Hbi|].
        unfold fp_strmA in Hs. lia.
      - right; right; left. exists blk'.
        split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.bmapA_In; exact E'| exact Hr'].
      - right; right; right. exists (p2, A2, 16400). split; [exact HBO|]. unfold ab3_addr, ab3_size; cbn [fst snd]. lia. }
    assert (XIN : forall a, A_refileOS.strm_XoA (bmapA (d_blocks d) LBL) pv ds (A2 + 16) ocap a ->
                  exists b, In b (LA ++ LBL) /\ ab3_addr b <= a < ab3_addr b + ab3_size b).
    { intros a [[Hs|(b' & blk' & Hb' & E' & Hr')]|Ho].
      - exists bi. split; [apply in_or_app; left; apply pay_arena_InA; exact Hbi|].
        unfold fp_strmA in Hs. lia.
      - exists blk'. split; [| exact Hr']. apply in_or_app; right.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.bmapA_In; exact E'.
      - exists (p2, A2, 16400). split; [apply in_or_app; left; apply In_scr_tailA; exact HBO|].
        unfold ab3_addr, ab3_size; cbn [fst snd]. lia. }
    (* ---- the opened invariant after the call (A_pendGLO.minvc_close_callLO) ---- *)
    assert (MOV : MemInvAo (fun m0 (_ : DS) ps0 LA0 LBL0 => LIB m0 (A_refileS.refile_dA d slot z' ds' hnL) ps0 LA0 LBL0)
                    hp AI glob_shzA F RNG dV s m' c LA ([] ++ LBL) errv).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_pendGLO.minvc_close_callLO LIB hp AI glob_shzA GS_ACI
                ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF ACI_SSP ACI_BUFH ACI_RSEG
                (fun m0 (_ : DS) ps0 LA0 LBL0 => LIB m0 (A_refileS.refile_dA d slot z' ds' hnL) ps0 LA0 LBL0)
                F RNG RNG d dV s s m m' c LA LBL [] errv sp
                (A_refileOS.strm_XoA (bmapA (d_blocks d) LBL) pv ds (A2 + 16) ocap)).
      - exact AOK.
      - exact MO.
      - exact SPL.
      - exact SPS.
      - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le_refl.
      - exact ZP.
      - exact XOK.
      - exact HP'.
      - reflexivity.
      - exact AEF'.
      - exact MI'.
      - exact RT'.
      - exact ST'.
      - exact RELV.
      - exact (di_wf _ DIV).
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - exact SCR'.
      - exists HA. exact LX'. }
    split; [exact MOV|].
    split; [exact (presFA_refileA F RNG s LA LBL sp m m' (ac_L F) RNG (psa_m s) _ AOK HP SPL SPS ZP HP' XIN)|].
    split; [exact DIV| exact LX'].
  Qed.
End RefileA.
