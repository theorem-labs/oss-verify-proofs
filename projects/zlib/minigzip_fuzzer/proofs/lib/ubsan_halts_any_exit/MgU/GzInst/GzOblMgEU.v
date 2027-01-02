(** * MgU.GzInst.GzOblMgEU — minigzip's write-handle gz calls at the UBSan image MU, at the instance (              ,
      U2 (iv), 2026-11-04; TL 05:39Z item 3.  The plain twin is        's GzInst/GzOblMgE; the read twin is        's
      MgU/GzInst/GzOblMgRd, whose MU env pieces this file uses)

    U2's MU write walks (GzU/UGzInit, UGzCompE (both forms), UGzZeroE, UPWriteE, UGzCloseWE, UGzErrorH2, UGzLibP's
    gz_error) applied at minigzip's instance: [gr_opsMg vs], [gzio_pc_u],        's MU world (MgU/GzInst/GzEnvW's
    genvW / gframeW / gclientW), the MU stream relations [GzZrdU.gr_zrdU] (deflate) and pc-inflate's [zriUI gaddr]
    (inflate), and lps's write answers [GzOblMgE.wr_okE].
    - Proved here at MU: malloc / free / fresh, errno (4-aligned), strerror (       's [gu_*]); close (       's
      GzBridgesCloseU [br_close_wrW_u]); deflateInit2_ / deflate / deflateReset / deflateEnd (U2 (iii)'s GzDeflU);
      gz_error (UGzLibP); the env laws (       's GzEnvW).
    - Named premises (callee contracts at MU that no tree proves yet): [WRITE] write(2) (plain: GzBridgesWE's
      [br_write_eW]), [MEMSET] / [MEMCPY] (plain: GzBridgesTW), [STRLEN] / [SNPRINTF] for gz_error (U6 already has
      [up_strlen]).
    - The callee stack function is [gr_csMgU]: [gr_csMg] with deflateReset at 192 (MU's deflateReset is deeper than
      plain's 64; probe MgU/GzH/ZStkDeflMU).  The gz function table is a parameter [stk] with the MU write walks'
      budgets as one premise [mu_wr_budgets stk] (each conjunct is one walk's own stack hypothesis).
    Tops, in U6's field shapes: [gu_gz_write] (up_gz_write), [gu_gzclose_wr] (up_gzclose_wr), [gu_gzerror_w] /
    [gu_gzerror_r] (up_gzerror_w / up_gzerror_r, at [aclient gclientW]), [gu_gzerror_wfin] (up_gzerror_wfin, at
    [aclient gclientW]).  No Axiom, no Admitted.  NEW.
    zlib 1.4 (      , 2026-11-13): gz_comp at its four 1.4 E statements through S6's MgU/GzInst/GzCompEWU ([gu_gz_comp1],
    [gu_gz_comp], [gu_gz_compF], [gu_gz_compS]; errno's laws in place of UGzCompE's errno_spec_u); gz_zero and gz_write
    take the E1 statement; gzclose_w carries MU's refusal [GzBridgesWEU.wr_refusedW] and takes the stale retry;
    [gu_gzclose_wr] is at [wclose_ok0] (MgUPrem's up_gzclose_wr); the named premise [WRITE] is write_spec_e's 1.4 form. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Ceiling Tac.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzCallees GzCalleesE
  GzContractsE GzDeflCalls GzClose GzWrite GzLib.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzModelsRS GzOblMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require GzOblMgE GzErrMgE GzStrerrorW GzOpenMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require GzReadCalls.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require Import GzReadContractsG GzWriteApiE.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require PLeafGE2.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzEnv GzEnvW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require GzBridgesRW GzBridgesCloseU GzOblMgRd GzZrdU GzDeflU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require GzBridgesWEU GzCompEWU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require GzBridgesWR.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require GzStale.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require GzReadCallsG GzReadCallsU PLeafGE2S.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzP Require GzKeep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzC2W Require PGzcloseMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require IInstRUi.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require UCallees UGzLibP UGzInit UGzCompE UGzZeroE UPWriteE UGzCloseWE
  UGzErrorH2 UGzLeaf.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzUW Require UW_DReset.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.U Require Z_defl_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Gz Require Import GzPcU.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

(** MU's callee stack budgets: [gr_csMg], with deflateReset at MU's 192. *)
Definition gr_csMgU (c : gz_callee) : Z := match c with CDeflateReset => 192 | _ => gr_csMg c end.

(** What the MU write walks ask of the gz function table (each conjunct is one walk's own stack hypothesis). *)
Definition mu_wr_budgets (stk : gz_fn -> Z) : Prop :=
  (* gz_init, frame 32 *)
  32 + gr_csMgU CMalloc <= stk FGz_init /\ 32 + stk FGz_error <= stk FGz_init /\ 32 + gr_csMgU CFree <= stk FGz_init
  /\ 32 + gr_csMgU CDeflateInit2_ <= stk FGz_init
  (* gz_comp, frame 80; errno / strerror at        's gr_cs, 96 above each *)
  /\ 80 + stk FGz_init <= stk FGz_comp /\ 80 + gr_csMgU CWrite <= stk FGz_comp
  /\ 80 + gr_csMgU CDeflate <= stk FGz_comp /\ 80 + gr_csMgU CDeflateReset <= stk FGz_comp
  /\ 80 + stk FGz_error <= stk FGz_comp
  /\ 96 + gr_cs CErrno_location <= stk FGz_comp /\ 96 + gr_cs CStrerror <= stk FGz_comp
  (* gz_zero, frame 48 *)
  /\ 48 + stk FGz_init <= stk FGz_zero /\ 48 + stk FGz_comp <= stk FGz_zero /\ 48 + gr_csMgU CMemset <= stk FGz_zero
  (* gz_write, frame 64 *)
  /\ 64 + stk FGz_init <= stk FGz_write /\ 64 + stk FGz_comp <= stk FGz_write /\ 64 + stk FGz_zero <= stk FGz_write
  /\ 64 + gr_csMgU CMemcpy <= stk FGz_write
  (* gzclose_w, frame 32 *)
  /\ 32 + stk FGz_zero <= stk FGzclose_w /\ 32 + stk FGz_comp <= stk FGzclose_w /\ 32 + stk FGz_error <= stk FGzclose_w
  /\ 32 + gr_csMgU CFree <= stk FGzclose_w /\ 32 + gr_csMgU CDeflateEnd <= stk FGzclose_w
  /\ 32 + gr_csMgU CClose <= stk FGzclose_w
  (* gzclose's dispatch *)
  /\ stk FGzclose_r <= stk FGzclose /\ stk FGzclose_w <= stk FGzclose
  (* gz_error, frame 48 *)
  /\ 48 + gr_csMgU CFree <= stk FGz_error /\ 48 + gr_csMgU CMalloc <= stk FGz_error
  /\ 48 + gr_csMgU CStrlen <= stk FGz_error /\ gr_csMgU CSnprintf <= stk FGz_error.

(** lps answers every write, at MU's frame too. *)
Lemma wr_frameU : law_wr_frame gframeW GzOblMgE.wr_okE.
Proof. intros c s s' m m' sp X fd _ _. exact I. Qed.

Section LawsU.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

Lemma gu_posW : forall c s m O sp tp lo, genvW c s m O sp tp lo -> Forall (fun iv => 0 < fst iv) (fp_of gaddr O).
Proof. intros c s m O sp tp lo [E _]. exact (g_owned_pos c (gclean s) m O sp tp lo E). Qed.
Lemma gu_client_sepW : law_client_sep gaddr genvW gclientW.
Proof. destruct gW_env_laws as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L & _). exact L. Qed.
Lemma gu_client_writeW : law_client_write usegs genvW gframeW gclientW.
Proof. destruct gW_env_laws as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L). exact L. Qed.
Lemma gu_frame_reflW : law_frame_refl gframeW.
Proof. destruct gW_env_laws as (_ & _ & _ & _ & _ & _ & _ & _ & L & _). exact L. Qed.
Lemma gu_frame_localW : law_frame_local usegs genvW gframeW.
Proof. destruct gW_env_laws as (_ & _ & _ & _ & _ & _ & _ & L & _). exact L. Qed.

(** GzErrMgE's [grE_client_write] at MU, for a stream relation [zr] that writes outside the gz footprint keep. *)
Lemma guE_client_write : forall (zr : bool -> mem -> Z -> GDS -> Prop),
  zrd_keep_law usegs gaddr zr gr_dblocks ->
  forall c s m m' (f : option (gzst gptr GDS GISR)) file sp tp lo E n,
  genvW c s m (owned gr_dblocks gr_iblocks f) sp tp lo -> GzErrMgE.src_okf f ->
  gzf usegs gaddr zr (IInstRUi.zriUI gaddr) gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks s m file f ->
  gclientW c s sp E n -> munch [(E, E + n)] m m' -> wmono usegs m m' -> mem_inv usegs m' ->
  genvW c s m' (owned gr_dblocks gr_iblocks f) sp tp lo
  /\ gzf usegs gaddr zr (IInstRUi.zriUI gaddr) gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks s m' file f
  /\ gframeW c s s m m' sp [(E, E + n)].
Proof.
  intros zr Hzr c s m m' f file sp tp lo E n Henv SRC GZF CL MU WM MI'.
  destruct (gu_client_writeW c s m m' _ sp tp lo E n Henv CL MU WM MI') as [Henv' Hfr].
  split; [exact Henv'|]. split; [|exact Hfr].
  destruct f as [g|].
  - eapply (MgU.GzP.GzKeep.gzf_keeps gaddr zr (IInstRUi.zriUI gaddr) gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks
              gr_iblocks Hzr (IInstRUi.zriUI_keep gaddr)); [exact GZF | exact (SRC g eq_refl) |].
    apply (munch_keeps usegs [(E, E + n)] _ m m' MU WM).
    apply outside_one_of. eapply Forall_impl; [| exact (gu_client_sepW c s m _ sp tp lo E n Henv CL)].
    intros iv Hiv. cbv beta in Hiv. lia.
  - destruct GZF as [REL OK]. split; [exact REL | exact OK].
Qed.

(** The same, for the read handle's caller predicate [api_okG] (it gives [src_ok]). *)
Lemma guE_client_write_api : forall (zr : bool -> mem -> Z -> GDS -> Prop),
  zrd_keep_law usegs gaddr zr gr_dblocks ->
  forall c s m m' (f : option (gzst gptr GDS GISR)) file sp tp lo E n,
  genvW c s m (owned gr_dblocks gr_iblocks f) sp tp lo -> api_okG f ->
  gzf usegs gaddr zr (IInstRUi.zriUI gaddr) gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks s m file f ->
  gclientW c s sp E n -> munch [(E, E + n)] m m' -> wmono usegs m m' -> mem_inv usegs m' ->
  genvW c s m' (owned gr_dblocks gr_iblocks f) sp tp lo
  /\ gzf usegs gaddr zr (IInstRUi.zriUI gaddr) gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks s m' file f
  /\ gframeW c s s m m' sp [(E, E + n)].
Proof.
  intros zr Hzr c s m m' f file sp tp lo E n Henv API.
  apply (guE_client_write zr Hzr c s m m' f file sp tp lo E n Henv).
  intros g Eg. exact (proj1 (API g Eg)).
Qed.

End LawsU.

Section OblMgEU.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Local Notation gops := (gr_opsMg vsnprintf).
Variable stk : gz_fn -> Z.
Hypothesis STK_NN : forall f, 0 <= stk f.
Hypothesis BUD : mu_wr_budgets stk.

(** The callee contracts at MU that no tree proves yet (see the header). *)
Hypothesis WRITE : write_spec_e usegs gops gzio_callee_pc_u gr_csMgU gaddr genvW gframeW GzOblMgE.wr_okE
                     MgU.GzInst.GzBridgesWEU.wr_refusedW MgU.GzInst.GzBridgesRW.errno_atW.
Hypothesis MEMSET : UCallees.memset_cspec gr_csMgU gaddr genvW gframeW.
Hypothesis MEMCPY : UCallees.memcpy_cspec gr_csMgU gaddr genvW gframeW.
Hypothesis STRLEN : UGzLibP.strlen_cspec gr_csMgU gaddr genvW gframeW.
Hypothesis SNPRINTF : UGzLibP.snprintf3_cspec gr_csMgU gaddr genvW gframeW.

Local Ltac bud := solve [pose proof BUD as B; unfold mu_wr_budgets in B; lia].
Local Ltac cnum := first [ apply Z.leb_le; vm_compute; reflexivity
                         | intros cf; destruct cf; apply Z.leb_le; vm_compute; reflexivity ].

(** A section hypothesis of an MU write walk, picked by the goal's head (a failed [exact] between two callee
    statements unfolds both, which is slow: GzOblMgE's warning; the first build without this hung). *)
Local Ltac gu_law :=
  lazymatch goal with
  | |- env_laws _ _ _ _ _ => exact gW_env_laws
  | |- client_laws _ _ _ => exact gW_client_laws
  | |- law_client_sp _ => exact gW_client_sp
  | |- law_heap_below _ _ => exact gW_heap_below
  | |- law_heap_img _ _ _ _ => exact gW_heap_img
  | |- law_lo_img _ _ => exact gW_lo_img
  | |- law_sp_bound _ => exact gW_sp_bound
  | |- law_relro _ _ _ => exact gW_relro
  | |- law_owned_align _ _ => exact gW_owned_align
  | |- law_owned_slack _ _ _ => exact gW_owned_slack
  | |- law_frame_refl _ => exact gu_frame_reflW
  | |- law_frame_local _ _ _ => exact gu_frame_localW
  | |- law_wr_frame _ _ => exact wr_frameU
  | |- law_mem_inv _ _ => exact MgU.GzInst.GzOblMgRd.gu_mem_inv
  | |- law_stk _ _ => exact MgU.GzInst.GzOblMgRd.gu_stk
  | |- law_stack_sep _ _ => exact MgU.GzInst.GzOblMgRd.gu_stack_sep
  | |- law_perm _ => exact MgU.GzInst.GzOblMgRd.gu_perm
  | |- law_own_write _ _ _ _ => exact MgU.GzInst.GzOblMgRd.gu_own_write
  | |- law_push _ _ _ => exact MgU.GzInst.GzOblMgRd.gu_push
  | |- law_pop _ _ => exact MgU.GzInst.GzOblMgRd.gu_pop
  | |- law_frame_trans _ => exact MgU.GzInst.GzOblMgRd.gu_frame_trans
  | |- law_frame_mono _ => exact MgU.GzInst.GzOblMgRd.gu_frame_mono
  | |- law_frame_above _ => exact MgU.GzInst.GzOblMgRd.gu_frame_above
  | |- malloc_spec _ _ _ _ _ _ _ => exact (MgU.GzInst.GzOblMgRd.gu_malloc vsnprintf)
  | |- free_null_spec _ _ _ _ _ _ _ => exact (MgU.GzInst.GzOblMgRd.gu_free_null vsnprintf)
  | |- free_spec _ _ _ _ _ _ _ => exact (MgU.GzInst.GzOblMgRd.gu_free vsnprintf)
  | |- gfresh_spec _ _ _ => exact (MgU.GzInst.GzOblMgRd.gu_fresh vsnprintf)
  | |- MgU.GzR.GzReadCallsG.strerror_spec _ _ _ _ _ => exact (MgU.GzInst.GzOblMgRd.gu_strerror vsnprintf)
  | |- write_spec_e _ _ _ _ _ _ _ _ _ _ => exact WRITE
  | |- UCallees.memset_cspec _ _ _ _ => exact MEMSET
  | |- UCallees.memcpy_cspec _ _ _ _ => exact MEMCPY
  | |- UGzLibP.strlen_cspec _ _ _ _ => exact STRLEN
  | |- UGzLibP.snprintf3_cspec _ _ _ _ => exact SNPRINTF
  | |- zrd_keep_law _ _ _ _ => exact MgU.GzInst.GzZrdU.grU_zrd_keep
  | |- zri_keep_law _ _ _ _ => exact (IInstRUi.zriUI_keep gaddr)
  | |- zrd_weak_law _ => exact MgU.GzInst.GzZrdU.grU_zrd_weak
  | |- _ <= _ => first [bud | cnum]
  | |- _ < _ => first [bud | cnum]
  | |- _ = _ => reflexivity
  | |- forall (f : gz_fn), _ => exact STK_NN
  | |- forall (cf : gz_callee), _ => cnum
  | |- forall (A : Type), _ => intros; reflexivity
  | |- forall (b : bool) (W : list ivl), _ => exact MgU.GzInst.GzZrdU.grU_zrd_frame
  | |- forall (W : list ivl), _ => exact (IInstRUi.zriUI_frame gaddr)
  | |- forall (c : gcl) (s : GSt) (m : mem) (O : list (gptr * Z)), _ => exact gu_posW
  | |- ?G => fail "gu_law: no rule for" G
  end.

(** The deflate callees (U2 (iii)). *)
Lemma gu_dinit2 : dinit2_spec usegs gops gzio_callee_pc_u gr_csMgU gaddr MgU.GzInst.GzZrdU.gr_zrdU gr_d_tin gr_d_tout
                    gr_dblocks genvW gframeW.
Proof. eapply MgU.GzInst.GzDeflU.gr_dinit2_spec_U; gu_law. Qed.
Lemma gu_deflate : deflate_spec usegs gops gzio_callee_pc_u gr_csMgU gaddr MgU.GzInst.GzZrdU.gr_zrdU gr_d_tin gr_d_tout
                     gr_dblocks genvW gframeW.
Proof. eapply MgU.GzInst.GzDeflU.gr_deflate_spec_U; gu_law. Qed.
Lemma gu_dreset : dreset_spec usegs gops gzio_callee_pc_u gr_csMgU gaddr MgU.GzInst.GzZrdU.gr_zrdU gr_d_tin gr_d_tout
                    gr_dblocks genvW gframeW.
Proof. eapply MgU.GzInst.GzDeflU.gr_dreset_spec_U; gu_law. Qed.
Lemma gu_dend : dend_spec usegs gops gzio_callee_pc_u gr_csMgU gaddr MgU.GzInst.GzZrdU.gr_zrdU gr_dblocks genvW gframeW.
Proof. eapply MgU.GzInst.GzDeflU.gr_dend_spec_U; gu_law. Qed.

(** close(fd) of the write handle's fd (       's [br_close_wrW_u]). *)
Lemma gu_close_wr : UGzCloseWE.close_wr_spec usegs gops gr_csMgU gaddr genvW gframeW.
Proof.
  intros O fd Hfd.
  pose proof (MgU.GzInst.GzBridgesCloseU.br_close_wrW_u GzStrerrorW.gm_strerrorW vsnprintf gr_d_init2 gr_d_deflate
                gr_d_reset gr_d_params gr_d_end gr_i_init2 gr_i_inflate gr_i_reset gr_i_end gr_csMgU ltac:(cnum)
                O fd Hfd) as H.
  unfold c_close in H |- *. cbn [gsys_close gr_opsMg GzOpenMg.gzopsMg gzopsW] in H |- *.
  change (gzio_callee_pc_u CClose) with MgU.GzR.GzReadCalls.GZC_CLOSE.
  exact H.
Qed.

(** gz_error at MU (UGzLibP), both forms. *)
Lemma gu_gz_error : gz_error_stmt usegs gops gzio_pc_u stk gaddr genvW gframeW.
Proof. eapply UGzLibP.gz_error_ok with (cstack_of := gr_csMgU) (client := gclientW); gu_law. Qed.
Lemma gu_gz_error2 : gz_error_stmt2 usegs gops gzio_pc_u stk gaddr genvW gframeW.
Proof. eapply UGzLibP.gz_error_ok2 with (cstack_of := gr_csMgU) (client := gclientW); gu_law. Qed.

Local Ltac gu_hyp :=
  lazymatch goal with
  | |- dinit2_spec _ _ _ _ _ _ _ _ _ _ _ => exact gu_dinit2
  | |- deflate_spec _ _ _ _ _ _ _ _ _ _ _ => exact gu_deflate
  | |- dreset_spec _ _ _ _ _ _ _ _ _ _ _ => exact gu_dreset
  | |- dend_spec _ _ _ _ _ _ _ _ _ => exact gu_dend
  | |- UGzCloseWE.close_wr_spec _ _ _ _ _ _ => exact gu_close_wr
  | |- gz_error_stmt2 _ _ _ _ _ _ _ => exact gu_gz_error2
  | |- gz_error_stmt _ _ _ _ _ _ _ => exact gu_gz_error
  | |- _ => gu_law
  end.

Local Notation zri := (IInstRUi.zriUI gaddr).
Local Notation zrdU := MgU.GzInst.GzZrdU.gr_zrdU.

Lemma gu_gz_init : gz_init_stmt usegs gops gzio_pc_u stk gaddr zrdU zri gr_d_tin gr_d_tout gr_i_tin gr_i_tout
                     gr_dblocks gr_iblocks genvW gframeW.
Proof. eapply UGzInit.gz_init_ok with (cstack_of := gr_csMgU) (client := gclientW). all: gu_hyp. Qed.

(** zlib 1.4 (      , 2026-11-13): gz_comp's four E statements at MU's W world: E1 (1.4's again line: what gz_zero and
    gz_write take), E, Ef and Es (the stale retry: gzclose_w takes it), through S6's MgU/GzInst/GzCompEWU, where
    errno's four laws, the env laws and the keep variants of gz_error / strerror are discharged.  The E / E1 / Es
    statements carry MU's refusal [wr_refusedW] (MgU/GzInst/GzBridgesWEU).  As the plain GzInst/GzOblMgE's
    gwE_gz_comp1 / gwE_gz_comp / gwE_gz_compF / gwE_gz_compS. *)
Local Notation wr_refusedW := MgU.GzInst.GzBridgesWEU.wr_refusedW.

(** A premise of GzCompEWU's section, picked by the goal's head. *)
Local Ltac guc :=
  lazymatch goal with
  | |- context [gz_init_stmt] => exact gu_gz_init
  | |- context [write_spec_r] =>
      unfold write_spec_r;
      exact (MgU.GzInst.GzBridgesWEU.br_write_rW GzStrerrorW.gm_strerrorW vsnprintf gr_d_init2 gr_d_deflate gr_d_reset
               gr_d_params gr_d_end gr_i_init2 gr_i_inflate gr_i_reset gr_i_end gr_csMgU ltac:(vm_compute; discriminate))
  | |- context [write_spec_e] => exact WRITE
  | |- context [deflate_spec] => exact gu_deflate
  | |- context [dreset_spec] => exact gu_dreset
  | |- context [gz_error_stmt] => exact gu_gz_error
  | |- context [MgU.GzR.GzReadCallsG.strerror_spec] => exact (MgU.GzInst.GzOblMgRd.gu_strerror vsnprintf)
  | |- context [UGzCompE.es_room] => unfold UGzCompE.es_room; repeat split; [bud | bud | cnum | cnum]
  | |- context [@GzBridgesWR.fdfs_keep] =>
      first [ (intros n; exact (GzBridgesWR.fdfs_keep_g_malloc n)) | (intros o; exact (GzBridgesWR.fdfs_keep_g_free o)) ]
  | |- context [gfresh] =>
      exact (MgU.GzInst.GzBridgesWEU.gW_pick GzStrerrorW.gm_strerrorW vsnprintf gr_d_init2 gr_d_deflate gr_d_reset
               gr_d_params gr_d_end gr_i_init2 gr_i_inflate gr_i_reset gr_i_end)
  | |- _ => gu_law
  end.

Lemma gu_gz_comp1 : gz_comp_stmtE1 usegs gops gfuel gzio_pc_u stk gaddr zrdU zri gr_d_tin gr_d_tout gr_i_tin gr_i_tout
                      gr_dblocks gr_iblocks genvW gframeW GzOblMgE.wr_okE wr_refusedW.
Proof.
  eapply MgU.GzInst.GzCompEWU.gz_compE1_WU with (cs := gr_csMgU) (es := gr_cs CErrno_location)
    (ss := gr_cs CStrerror).
  all: guc.
Qed.

Lemma gu_gz_comp : gz_comp_stmtE usegs gops gfuel gzio_pc_u stk gaddr zrdU zri gr_d_tin gr_d_tout gr_i_tin gr_i_tout
                     gr_dblocks gr_iblocks genvW gframeW GzOblMgE.wr_okE wr_refusedW.
Proof.
  eapply MgU.GzInst.GzCompEWU.gz_compE_WU with (cs := gr_csMgU) (es := gr_cs CErrno_location)
    (ss := gr_cs CStrerror).
  all: guc.
Qed.

Lemma gu_gz_compF : gz_comp_stmtEf usegs gops gfuel gzio_pc_u stk gaddr zrdU zri gr_d_tin gr_d_tout gr_i_tin gr_i_tout
                      gr_dblocks gr_iblocks genvW gframeW GzOblMgE.wr_okE.
Proof.
  eapply MgU.GzInst.GzCompEWU.gz_compEf_WU with (cs := gr_csMgU) (es := gr_cs CErrno_location)
    (ss := gr_cs CStrerror).
  all: guc.
Qed.

(**       gz_comp's stale retry (gzclose_w after a failed large write), at the refusal kept. *)
Lemma gu_gz_compS : gz_comp_stmtEs usegs gops gfuel gzio_pc_u stk gaddr zrdU zri gr_d_tin gr_d_tout gr_i_tin gr_i_tout
                      gr_dblocks gr_iblocks genvW gframeW GzOblMgE.wr_okE wr_refusedW.
Proof.
  eapply MgU.GzInst.GzCompEWU.gz_compEs_WU with (cs := gr_csMgU) (es := gr_cs CErrno_location)
    (ss := gr_cs CStrerror).
  all: guc.
Qed.

(** zlib 1.4: gz_zero and gz_write take gz_comp at its E1 statement; the walks' [wr_refused] is MU's [wr_refusedW]. *)
Lemma gu_gz_zero : gz_zero_stmtE usegs gops gfuel gzio_pc_u stk gaddr zrdU zri gr_d_tin gr_d_tout gr_i_tin gr_i_tout
                     gr_dblocks gr_iblocks genvW gframeW GzOblMgE.wr_okE.
Proof.
  eapply UGzZeroE.gz_zero_okE with (cstack_of := gr_csMgU) (client := gclientW) (wr_refused := wr_refusedW).
  all: try match goal with
           | |- context [gz_init_stmt] => exact gu_gz_init
           | |- context [gz_comp_stmtE1] => exact gu_gz_comp1
           end.
  all: gu_hyp.
Qed.

(** U6's [up_gz_write] at MU. *)
Lemma gu_gz_write : gz_write_stmtE usegs gops gfuel gzio_pc_u stk gaddr zrdU zri gr_d_tin gr_d_tout gr_i_tin gr_i_tout
                      gr_dblocks gr_iblocks genvW gframeW GzOblMgE.wr_okE.
Proof.
  eapply UPWriteE.gz_write_okE with (cstack_of := gr_csMgU) (client := gclientW) (wr_refused := wr_refusedW).
  all: try match goal with
           | |- context [gz_init_stmt] => exact gu_gz_init
           | |- context [gz_comp_stmtE1] => exact gu_gz_comp1
           | |- context [gz_zero_stmtE] => exact gu_gz_zero
           end.
  all: gu_hyp.
Qed.

(** zlib 1.4 /       gzclose_w's statement carries the refusal, and its walk takes gz_comp's stale retry (Es). *)
Lemma gu_gzclose_w : gzclose_w_stmtE usegs gops gfuel gzio_pc_u stk gaddr zrdU zri gr_d_tin gr_d_tout gr_i_tin
                       gr_i_tout gr_dblocks gr_iblocks genvW gframeW GzOblMgE.wr_okE wr_refusedW.
Proof.
  eapply UGzCloseWE.gzclose_w_okE with (cstack_of := gr_csMgU) (client := gclientW).
  all: try match goal with
           | |- context [gz_comp_stmtEs] => exact gu_gz_compS
           | |- context [gz_zero_stmtE] => exact gu_gz_zero
           | |- context [gz_comp_stmtEf] => exact gu_gz_compF
           | |- context [gz_comp_stmtE] => exact gu_gz_comp
           end.
  all: gu_hyp.
Qed.

(** U6's [up_gzclose_wr] at MU: MU's gzclose dispatch at "some flag" over [zrdU], with gzclose_w's E contract; the
    read arm is vacuous.  zlib 1.4 /      (as the plain GzInst/GzOblMgE's gwE_gzclose_wr): the handle is at
    [wclose_ok0] ([wclose_ok] without its stale arm).  gzclose's dispatch reads the handle's head through [gzf], which
    a stale handle does not have; gzclose_w's contract asks [wclose_ok] and [stale_src_ok], and both follow from
    [wclose_ok0]. *)
Lemma gu_gzclose_wr : forall (f : option (gzst gptr GDS GISR)) (file : Z),
  gz_room f 0 -> (forall g, f = Some g -> g_mode g = GZ_WRITE) ->
  gz_contract usegs gzio_pc_u stk gr_dblocks gr_iblocks genvW gframeW FGzclose f (gzclose gops gfuel f) [] fst
    (fun _ s m _ a0 _ _ _ _ _ _ _ =>
       wclose_ok0 usegs gaddr zrdU zri gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks s m file f
       /\ a0 = Z_to_bv 64 file /\ wr_okf GzOblMgE.wr_okE s f)
    (fun r s' m' a0' =>
       res_file usegs gaddr zrdU zri gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks file r s' m' a0'
       /\ - 2 ^ 63 <= snd r < 2 ^ 63 /\ fst r = None).
Proof.
  intros f file Hroom Hmw.
  assert (Hweak : forall (s : GSt) (m : word -> option byte),
            gzf usegs gaddr zrdU zri gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks s m file f ->
            gzf usegs gaddr (fun _ m0 S d => exists b, zrdU b m0 S d) zri gr_d_tin gr_d_tout gr_i_tin gr_i_tout
              gr_dblocks gr_iblocks s m file f).
  { intros s m [Hr Hok]. split; [| exact Hok]. destruct f as [g|]; [| exact Hr].
    destruct Hr as [Ef Hrel]. split; [exact Ef|].
    eapply gz_rel_zrd_mono; [| exact Hrel]. intros b m0 S d H. exists b. exact H. }
  eapply MgU.GzC2W.PGzcloseMg.gzclose_dispatch with
    (zrd := fun _ m0 S d => exists b, zrdU b m0 S d)
    (P := fun c s m sp a0 =>
            wclose_ok0 usegs gaddr zrdU zri gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks s m file f
            /\ a0 = Z_to_bv 64 file /\ wr_okf GzOblMgE.wr_okE s f).
  - intros A a. reflexivity.
  - exact gW_env_laws.
  - exact gW_owned_align.
  - intros c s m sp a0 (Hcl & Ha0 & _). split; [| exact Ha0].
    destruct Hcl as [[Hf _]| [[Hf| [Hfe Hz]] _]]; [exact (Hweak s m Hf)| exact (Hweak s m Hf)|].
    (*       [gzf_e] is stale-aware; with nothing pending the handle is not short *)
    eapply gzf_e_to_ex; [exact Hfe|]. intros g Eg. exact (GzStale.in_short_ain0 g (proj1 (Hz g Eg))).
  - intros -> s m. split; [split; [reflexivity | exact I]|]. split; [cbn [snd]; unfold Z_STREAM_ERROR; lia|].
    reflexivity.
  - intros g E Hm. exfalso. rewrite (Hmw g E) in Hm. unfold GZ_WRITE, GZ_READ in Hm. discriminate.
  - intros g E Hm.
    (* gzclose_w's E contract asks [wclose_ok] and [stale_src_ok]: both follow from [wclose_ok0] *)
    pose proof (gu_gzclose_w f file Hroom Hmw) as HW. unfold gz_contract, call_contract in HW |- *.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m c s lo Henv (Hcl & Ha0 & Hwo) Hlo Hsp Hfc.
    eapply HW; [exact Henv| | exact Hlo| exact Hsp| exact Hfc].
    cbv beta. split; [eapply wclose_ok0_ok; exact Hcl|]. split; [exact Ha0|]. split; [exact Hwo|].
    eapply wclose_ok0_src. exact Hcl.
  - bud.
  - bud.
Qed.

(** U6's [up_gzerror_w] / [up_gzerror_r] at MU, at [aclient gclientW] (               05:17Z: MU's gzerror traps on an
    errnum that is not 4-aligned). *)
Lemma gu_gzerror_w :
  MgU.GzR.PLeafGE2S.gzerror_stmtH2_u gops stk gaddr zrdU zri gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks
    genvW gframeW (UGzLeaf.aclient gclientW) GzErrMgE.src_okf.
Proof.
  eapply UGzErrorH2.gzerror_okH2_u.
  all: first [ gu_law | exact gu_frame_reflW | exact MgU.GzInst.GzOblMgRd.gu_mem_inv
             | exact (guE_client_write zrdU MgU.GzInst.GzZrdU.grU_zrd_keep) | exact gu_client_sepW ].
Qed.

Lemma gu_gzerror_r :
  MgU.GzR.PLeafGE2S.gzerror_stmtH2_u gops stk gaddr zrdU zri gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks
    genvW gframeW (UGzLeaf.aclient gclientW) api_okG.
Proof.
  eapply UGzErrorH2.gzerror_okH2_u.
  all: first [ gu_law | exact gu_frame_reflW | exact MgU.GzInst.GzOblMgRd.gu_mem_inv
             | exact (guE_client_write_api zrdU MgU.GzInst.GzZrdU.grU_zrd_keep) | exact gu_client_sepW ].
Qed.

(** U6's [up_gzerror_wfin] at MU, at [aclient gclientW]. *)
Lemma gu_gzerror_wfin : forall (f : option (gzst gptr GDS GISR)) (file E : Z),
  GzErrMgE.src_okf f ->
  gz_contract usegs gzio_pc_u stk gr_dblocks gr_iblocks genvW gframeW FGzerror f (gret gops (gzerror f))
    (if E =? 0 then [] else [(E, E + 4)]) (fun _ => f)
    (fun c s m sp a0 a1 _ _ _ _ _ _ =>
       wfin usegs gaddr zrdU zri gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks s m file f
       /\ a0 = Z_to_bv 64 file /\ a1 = Z_to_bv 64 E
       /\ (E <> 0 -> UGzLeaf.aclient gclientW c s sp E 4 /\ exists v, rw_cells usegs m E [C4 v]))
    (fun r s' m' a0' =>
       wfin usegs gaddr zrdU zri gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks s' m' file f
       /\ match snd r with
          | Some e => E <> 0 -> rw_cells usegs m' E [C4 (gzw e)]
          | None => E <> 0 -> exists v, rw_cells usegs m' E [C4 v]
          end
       /\ match fst r with
          | None => a0' = Z_to_bv 64 0
          | Some bs => a0' = Z_to_bv 64 (PLeafGE2.errmsg_at gaddr f)
                       /\ bytes_at usegs m' (PLeafGE2.errmsg_at gaddr f) (gz_bytes (bs ++ [0]))
          end).
Proof.
  eapply UGzErrorH2.gzerror_wfin_u.
  all: first [ gu_law | exact gu_frame_reflW | exact MgU.GzInst.GzOblMgRd.gu_mem_inv
             | exact (guE_client_write zrdU MgU.GzInst.GzZrdU.grU_zrd_keep)
             | exact (guE_client_write MgU.GzInst.GzZrdU.gr_zrdEU MgU.GzInst.GzZrdU.grU_zrdE_keep)
             | exact gu_client_sepW ].
Qed.

End OblMgEU.
