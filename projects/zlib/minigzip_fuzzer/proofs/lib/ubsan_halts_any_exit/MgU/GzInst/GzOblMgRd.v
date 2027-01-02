(** * MgU.GzInst.GzOblMgRd — minigzip's read-handle gz calls at the UBSan image MU, at the instance (       , H-ubsan
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)
      U5 (a) (ii), 2026-11-04; the plain twin is        's GzInst/GzOblMg, its read half)

    The MU read walks (MgU/GzR: PAvailG, PLookG, PDecompG, PFetchG, PReadG, PApiG, PCloseRG, and MgU/GzC2W's gzclose
    dispatch) applied at minigzip's instance: [gr_opsMg vs], [gzio_pc_u], GzModelsRS's stream relations,        's MU
    world (MgU/GzInst/GzEnvW's genvW / gframeW / gclientW) and MReadG's [rd_file].  What is proved here, at MU:
    - read, errno (with the cell 4-aligned: [errno_spec4]), strerror:        's W bridges at MU (MgU/GzInst/GzBridgesRW,
      GzBridgesSW); malloc / free / free(NULL): MgU/GzInst/GzEnvWT; the fresh bytes;
    - the W world's laws at MU (MgU/GzInst/GzEnvW, GzSegsBridge).
    - r2: inflateInit2_ / inflateReset / inflateEnd at MU (MgU/GzI/IInitPMU [iinit2_specS_P], MgU/GzI/IInstRUiE
      [ireset_spec_U] / [iend_spec_U]) and close (MgU/GzInst/GzBridgesCloseU [gu_close_rd]).
    The read handle's inflate relation is pc-inflate's MU one, [IInstRUi.zriUI gaddr] (r1 used plain [(IInstRUi.zriUI gaddr)], which
    records minigzip-plain's zcalloc / zcfree and cannot hold at MU:         04:53Z, TL 04:57Z); the deflate relation
    is a section variable [zrdX] with its frame and keep laws, so U6 states the read fields at [zrdX] or at rme's
    MU [zrdXU].
    What is a named premise (statement-first; each is a callee contract at MU that another lane proves):
    - [GZERR] / [GZERR2]: gz_error at MU (U2's GzU/UGzLibP,               );
    - [INFL]: inflate at MU, N form, at [zriUI gaddr]: pc-inflate's GzI/IInflSpecU [inflate_spec_U_usegs].
    The stack table is a parameter [stk] with the MU read walks' budgets as one premise [mu_rd_budgets stk]; the
    plain table [gzio_stack_of gr_csMg gr_xs] does NOT meet it (        04:29Z: gz_avail, gz_read and gzread are
    16-32 bytes short at MU).
    Tops: [gu_gzread] (U6's [up_gzread] at MU's image bound, MgU.GzR.GzReadContractsGNr) and [gu_gzclose_rd]
    (U6's [up_gzclose_rd]).  No Axiom, no Admitted.  NEW.
    zlib 1.4 (      , 2026-11-13): the MU read walks read errno through its cell, so they take GzU/UErrno14's four
    laws (S6's MgU/GzInst/GzErrnoWU) and no [errno_spec4] ([gu_errno4] stays, used by no read walk); gz_decomp's and
    gz_fetch's statements are 1.4's ([gu_decomp14], [gu_decomp14_half], [gu_fetch]); [mu_rd_budgets] is the 1.4
    walks' stack hypotheses (gz_load's 64-byte frame, gz_decomp's 96, gzread's 48; no __errno_location rows). *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Image Ceiling
  SysStep Nodes ITree Exec Decode Tac.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMallocRep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMalloc_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes GzStackTable.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzH Require Import MuslSys.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzCallees GzClose.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MReadG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzModelsRS.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzOpenMg GzOblMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzEnv GzEnvW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require GzBridgesRW GzBridgesSW GzEnvWT GzSegsBridge.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require GzReadCalls GzReadCallsG GzReadCallsU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require GzReadContractsG GzReadContractsGN GzReadContractsGNr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require GzReadContractsG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require PAvailG PLookG PDecompG PFetchG PReadG PApiG PCloseRG.
(* zlib 1.4 (      , 2026-11-13): gz_decomp's and gz_fetch's 1.4 statements (MgU/GzR/PDecompGS, PFetchGS) and errno's
   four laws at MU's W world (S6's MgU/GzInst/GzErrnoWU over GzU/UErrno14).  Required, not imported: PDecompGS's
   context class has fields named rd_file, env, frame .. *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require PDecompGS PFetchGS.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require UErrno14.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require GzErrnoWU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzC2W Require PGzcloseMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require IRealS IInstRUi.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzI Require IInitPMU IInstRUiE.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require GzBridgesCloseU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzLawsW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Layout.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Import Tgt_minigzip_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Gz Require Import GzPcU.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** The plain read vocabulary (what U6's field texts name) and MU's (what the MU walks prove). *)
Local Notation P_api_okG := OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR.GzReadContractsG.api_okG.
Local Notation P_rd_okG := OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR.GzReadContractsG.rd_okG.
Local Notation P_rd_afterG := OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR.GzReadContractsG.rd_afterG.

(** What the MU read walks ask of the stack table, at minigzip's leaf budgets (each conjunct is one walk's own stack
    hypothesis: MgU/GzR/P*G and MgU/GzC2W/PGzcloseMg). *)
Definition mu_rd_budgets (stk : gz_fn -> Z) : Prop :=
  (* gz_avail (zlib 1.4: gz_load is out of line with a 64-byte frame under gz_avail's 32: 96 above its callees; errno
     is read through its cell, so __errno_location has no row) *)
  96 + gr_xs XRead <= stk FGz_avail
  /\ 96 + gr_cs CStrerror <= stk FGz_avail /\ 96 + stk FGz_error <= stk FGz_avail
  (* gz_decomp (1.4: a 96-byte frame) *)
  /\ 96 <= stk FGz_decomp /\ 96 + stk FGz_avail <= stk FGz_decomp /\ 96 + gr_xs XInflate <= stk FGz_decomp
  /\ 96 + stk FGz_error <= stk FGz_decomp
  (* gz_look *)
  /\ 64 <= stk FGz_look /\ 32 + gr_xs XInflateReset <= stk FGz_look /\ 32 + gr_csMg CMalloc <= stk FGz_look
  /\ 32 + gr_csMg CFree <= stk FGz_look /\ 32 + gr_xs XInflateInit2_ <= stk FGz_look
  /\ 32 + stk FGz_avail <= stk FGz_look /\ 32 + stk FGz_error <= stk FGz_look
  (* gz_fetch (1.4: gz_load's 64-byte frame under gz_fetch's 32: 96 above read / strerror / gz_error) *)
  /\ 96 <= stk FGz_fetch /\ 32 + stk FGz_look <= stk FGz_fetch /\ 32 + stk FGz_decomp <= stk FGz_fetch
  /\ 96 + gr_xs XRead <= stk FGz_fetch
  /\ 96 + gr_cs CStrerror <= stk FGz_fetch /\ 96 + stk FGz_error <= stk FGz_fetch
  (* gz_read (gz_skip out of line: 112 above gz_fetch; 1.4: gz_load's 64-byte frame under gz_read's 80: 144 above
     read / strerror / gz_error) *)
  /\ 128 <= stk FGz_read /\ 112 + stk FGz_fetch <= stk FGz_read /\ 80 + stk FGz_decomp <= stk FGz_read
  /\ 144 + gr_xs XRead <= stk FGz_read
  /\ 144 + gr_cs CStrerror <= stk FGz_read /\ 144 + stk FGz_error <= stk FGz_read
  (* gzread (1.4: a 48-byte frame), gzfread *)
  /\ 0 <= stk FGz_read /\ 48 + stk FGz_read <= stk FGzread /\ 16 + stk FGz_read <= stk FGzfread
  (* gzclose_r, gzclose *)
  /\ 64 <= stk FGzclose_r /\ 32 + gr_cs CInflateEnd <= stk FGzclose_r /\ 32 + gr_csMg CFree <= stk FGzclose_r
  /\ 32 + stk FGz_error <= stk FGzclose_r /\ 32 + gr_cs CClose <= stk FGzclose_r
  /\ stk FGzclose_r <= stk FGzclose /\ stk FGzclose_w <= stk FGzclose.

(* ------------------------------------------------------------------------- *)
(* The W world's facts at MU, in the read walks' shapes                     *)
(* ------------------------------------------------------------------------- *)

Section Laws.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

(** The read walks' [law_img] at MU: the free stack starts above MU's image, below 2^63. *)
Lemma gu_img : forall c s m O sp tp lo, genvW c s m O sp tp lo -> (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo /\ bv_unsigned sp < 2 ^ 63.
Proof.
  intros c s m O sp tp lo E. split; [exact (gW_lo_img c s m O sp tp lo E)|].
  pose proof (gW_sp_bound c s m O sp tp lo E). lia.
Qed.

(** GzOblMg's [gW_csub_mg] at MU's client. *)
Lemma gu_csub : forall c s sp a n a' n',
  gclientW c s sp a n -> a <= a' -> 0 <= n' -> a' + n' <= a + n -> gclientW c s sp a' n'.
Proof.
  intros c s sp a n a' n' [C L] H1 H2 H3. split; [exact (g_csub c (gclean s) sp a n a' n' C H1 H2 H3)|].
  unfold loc_away in *. lia.
Qed.

End Laws.

(** A leaf budget fact, by computation. *)
Ltac gu_num := first [ apply Z.leb_le; vm_compute; reflexivity
                     | intros cf; destruct cf; apply Z.leb_le; vm_compute; reflexivity
                     | split; apply Z.leb_le; vm_compute; reflexivity ].

(* ------------------------------------------------------------------------- *)
(* The leaf callees at gr_opsW, at MU                                        *)
(* ------------------------------------------------------------------------- *)

Section Leaves.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Local Notation gopsW := (gr_opsW vsnprintf).

Lemma gu_malloc : malloc_spec usegs gopsW gzio_callee_pc_u gr_csMg gaddr genvW gframeW.
Proof. unfold gr_opsW. eapply MgU.GzInst.GzEnvWT.g_malloc_specW. gu_num. Qed.

Lemma gu_free : free_spec usegs gopsW gzio_callee_pc_u gr_csMg gaddr genvW gframeW.
Proof. unfold gr_opsW. eapply MgU.GzInst.GzEnvWT.g_free_specW. gu_num. Qed.

Lemma gu_free_null : free_null_spec usegs gopsW gzio_callee_pc_u gr_csMg gaddr genvW gframeW.
Proof. unfold gr_opsW. eapply MgU.GzInst.GzEnvWT.g_free_null_specW. Qed.

(** GzModelsRSW's [grW_fresh] at MU. *)
Lemma gu_fresh : gfresh_spec usegs gopsW gaddr.
Proof.
  intros p n s Q ms bs _ Hn Hb HQ. cbn [gfresh gr_opsW gzopsW]. unfold g_fresh.
  apply (implM_pick usegs n (fun bs0 => mret (map byte_of bs0)) s Q ms bs).
  rewrite fit_id by (unfold zlen in Hn; lia). rewrite MgU.GzInst.GzMem.map_byte_of_id by exact Hb.
  apply implM_ret. apply evt_done. exact HQ.
Qed.

Lemma gu_read : MgU.GzR.GzReadCallsG.read_spec usegs gopsW (gr_xs XRead) gaddr genvW gframeW gclientW rd_file
                  MgU.GzInst.GzBridgesRW.errno_atW.
Proof. unfold gr_opsW. apply MgU.GzInst.GzBridgesRW.br_readW. gu_num. Qed.

(**        's [br_errnoW] at MU, with the cell's address: musl's errno cell is [RERRNO] (tp - 164 at the main
    thread's tp), nonnull and 4-aligned, which UBSan's gz_load checks before it loads errno. *)
Lemma gu_errno4 : MgU.GzR.GzReadCallsU.errno_spec4 usegs gopsW (gr_cs CErrno_location) genvW gframeW
                    MgU.GzInst.GzBridgesRW.errno_atW.
Proof.
  intros O Kx e ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
    m c s lo Henv Hpre Hlo Hsp Hfc.
  pose proof Henv as [E L]. pose proof E as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & TP & _). subst tp.
  unfold MgU.GzR.GzReadCallsG.GZC_ERRNO. cbn [gret gr_opsW gzopsW]. apply implM_ret.
  do 3 step.
  apply evt_done.
  do 18 eexists. split; [reflexivity|]. split; [exact Hfc|]. split; [exact Henv|].
  split; [split; [apply g_frame_refl| apply rd_keepW_refl]|].
  split; [intros x _; split; [reflexivity| exact (fun H => H)]|].
  exists RERRNO. split; [apply bv_eq; vm_compute; reflexivity|]. split; [exact Hpre|]. split; [exact Hpre|].
  split; [split|]; vm_compute; reflexivity.
Qed.

Lemma gu_strerror : MgU.GzR.GzReadCallsG.strerror_spec usegs gopsW (gr_cs CStrerror) genvW gframeW.
Proof. unfold gr_opsW. apply MgU.GzInst.GzBridgesSW.br_strerrorW. Qed.

(** r2: the W world's laws at MU one by one (GzModelsRSW's [grW_mem_inv] .. at MU), for the inflate trio. *)
Lemma gu_mem_inv : law_mem_inv usegs genvW.
Proof. destruct gW_env_laws as (L & _). exact L. Qed.
Lemma gu_stk : law_stk usegs genvW.
Proof. destruct gW_env_laws as (_ & L & _). exact L. Qed.
Lemma gu_stack_sep : law_stack_sep gaddr genvW.
Proof. destruct gW_env_laws as (_ & _ & L & _). exact L. Qed.
Lemma gu_perm : law_perm genvW.
Proof. destruct gW_env_laws as (_ & _ & _ & L & _). exact L. Qed.
Lemma gu_own_write : law_own_write usegs gaddr genvW gframeW.
Proof. destruct gW_env_laws as (_ & _ & _ & _ & L & _). exact L. Qed.
Lemma gu_push : law_push usegs gaddr genvW.
Proof. destruct gW_env_laws as (_ & _ & _ & _ & _ & L & _). exact L. Qed.
Lemma gu_pop : law_pop usegs genvW.
Proof. destruct gW_env_laws as (_ & _ & _ & _ & _ & _ & L & _). exact L. Qed.
Lemma gu_frame_trans : law_frame_trans gframeW.
Proof. destruct gW_env_laws as (_ & _ & _ & _ & _ & _ & _ & _ & _ & L & _). exact L. Qed.
Lemma gu_frame_mono : law_frame_mono gframeW.
Proof. destruct gW_env_laws as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L & _). exact L. Qed.
Lemma gu_frame_above : law_frame_above gframeW.
Proof. destruct gW_env_laws as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L & _). exact L. Qed.

Local Ltac gu_law := first [ solve [intros; reflexivity] | reflexivity
  | exact gu_malloc | exact gu_free | exact gu_fresh
  | exact gu_mem_inv | exact gu_stk | exact gu_stack_sep | exact gu_perm | exact gu_own_write | exact gu_push
  | exact gu_pop | exact gu_frame_trans | exact gu_frame_mono | exact gu_frame_above
  | exact gW_heap_below | exact gW_heap_img | exact gW_lo_img | exact gW_sp_bound | exact gW_relro
  | exact gW_owned_align | exact gW_heap_top
  | (split; apply Z.leb_le; vm_compute; reflexivity)
  | (apply Z.leb_le; vm_compute; reflexivity) ].

(** r2: inflateInit2_, inflateReset, inflateEnd at MU, at pc-inflate's MU relation. *)
Lemma gu_init2 : MgU.GzR.GzReadCallsG.iinit2_specS usegs gopsW (gr_xs XInflateInit2_) gaddr (IInstRUi.zriUI gaddr)
                   gr_i_tin gr_i_tout gr_iblocks genvW gframeW.
Proof. eapply MgU.GzI.IInitPMU.iinit2_specS_P with (cstack_of := gr_csMg). all: gu_law. Qed.

Lemma gu_ireset : MgU.GzR.GzReadCallsG.ireset_spec usegs gopsW (gr_xs XInflateReset) gaddr (IInstRUi.zriUI gaddr)
                    gr_i_tin gr_i_tout gr_iblocks genvW gframeW.
Proof. eapply MgU.GzI.IInstRUiE.ireset_spec_U. all: gu_law. Qed.

Lemma gu_iend : MgU.GzR.GzReadCalls.iend_spec usegs gopsW (gr_cs CInflateEnd) gaddr (IInstRUi.zriUI gaddr) gr_iblocks
                  genvW gframeW.
Proof. eapply MgU.GzI.IInstRUiE.iend_spec_U with (cstack_of := gr_csMg). all: gu_law. Qed.

End Leaves.

(* ------------------------------------------------------------------------- *)
(* The read calls at the instance                                            *)
(* ------------------------------------------------------------------------- *)

Section OblMgRd.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Local Notation gops := (gr_opsMg vsnprintf).
Variable stk : gz_fn -> Z.
Hypothesis BUD : mu_rd_budgets stk.
(** r2: the deflate relation (unused by the read walks but named by their statements) and its two laws. *)
Variable zrdX : bool -> mem -> Z -> GDS -> Prop.
Hypothesis ZRD_FRAME : forall b W (m m' : mem) S d, zrdX b m S d -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of gaddr (gr_dblocks d)) -> zrdX b m' S d.
Hypothesis ZRD_KEEP : zrd_keep_law usegs gaddr zrdX gr_dblocks.

(** The callee contracts at MU that other lanes prove (see the header). *)
Hypothesis GZERR : gz_error_stmt usegs gops gzio_pc_u stk gaddr genvW gframeW.
Hypothesis GZERR2 : gz_error_stmt2 usegs gops gzio_pc_u stk gaddr genvW gframeW.
Hypothesis INFL : MgU.GzR.GzReadCallsG.inflate_specN usegs gops (gr_xs XInflate) gaddr (IInstRUi.zriUI gaddr) gr_i_tin gr_i_tout
                    gr_iblocks genvW gframeW gclientW.

Local Ltac bud := solve [pose proof BUD as B; unfold mu_rd_budgets in B; lia].

(** A section hypothesis of an MU read walk, at the instance. *)
Local Ltac gu :=
  first [ solve [intros; reflexivity]
        | exact gW_env_laws | exact gW_client_laws | exact gW_client_sp | exact gu_img | exact gW_heap_below
        | exact ZRD_FRAME | exact (IInstRUi.zriUI_frame gaddr)
        | exact ZRD_KEEP | exact (IInstRUi.zriUI_keep gaddr)
        | exact gW_rd_frame | exact gW_owned_align | exact gu_csub
        | exact (gu_malloc vsnprintf) | exact (gu_free vsnprintf) | exact (gu_free_null vsnprintf)
        | exact (gu_fresh vsnprintf) | exact (gu_read vsnprintf)
        | exact MgU.GzInst.GzErrnoWU.gWU_errno_cell | exact MgU.GzInst.GzErrnoWU.gWU_errno_write
        | exact MgU.GzInst.GzErrnoWU.gWU_errno_at | exact MgU.GzInst.GzErrnoWU.gWU_errno_ptr
        | exact (gu_strerror vsnprintf)
        | exact GZERR | exact GZERR2 | exact INFL | exact (gu_init2 vsnprintf) | exact (gu_ireset vsnprintf)
        | exact (gu_iend vsnprintf) | exact (MgU.GzInst.GzBridgesCloseU.gu_close_rd vsnprintf rd_file)
        | bud | solve [gu_num] ].

Lemma gu_avail_d : MgU.GzR.GzReadContractsG.gz_avail_stmtGd usegs gops gfuel gzio_pc_u stk gaddr zrdX (IInstRUi.zriUI gaddr) gr_d_tin gr_d_tout
                     gr_i_tin gr_i_tout gr_dblocks gr_iblocks genvW gframeW rd_file.
Proof.
  eapply MgU.GzR.PAvailG.gz_avail_okGd with (read_stack := gr_xs XRead)
    (strerror_stack := gr_cs CStrerror) (client := gclientW) (errno_at := MgU.GzInst.GzBridgesRW.errno_atW).
  all: gu.
Qed.

Lemma gu_avail : MgU.GzR.GzReadContractsG.gz_avail_stmtG usegs gops gfuel gzio_pc_u stk gaddr zrdX (IInstRUi.zriUI gaddr) gr_d_tin gr_d_tout
                   gr_i_tin gr_i_tout gr_dblocks gr_iblocks genvW gframeW rd_file.
Proof.
  eapply MgU.GzR.PAvailG.gz_avail_okG with (read_stack := gr_xs XRead)
    (strerror_stack := gr_cs CStrerror) (client := gclientW) (errno_at := MgU.GzInst.GzBridgesRW.errno_atW).
  all: gu.
Qed.

Lemma gu_look : MgU.GzR.GzReadContractsG.gz_look_stmtG usegs gops gfuel gzio_pc_u stk gaddr zrdX (IInstRUi.zriUI gaddr) gr_d_tin gr_d_tout gr_i_tin
                  gr_i_tout gr_dblocks gr_iblocks genvW gframeW rd_file.
Proof.
  eapply MgU.GzR.PLookG.gz_look_okG with (cstack_of := gr_csMg) (init2_stack := gr_xs XInflateInit2_)
    (reset_stack := gr_xs XInflateReset) (client := gclientW).
  all: first [ gu | exact gu_avail ].
Qed.

(** zlib 1.4 (      , 2026-11-13; as the plain GzInst/GzOblMg): gz_decomp's statement is
    [MgU.GzR.PDecompGS.gz_decomp_stmt14] (both destinations in one statement; 1.3.1's gz_decomp_stmtGN / GrN and the
    theorems gz_decomp_okGN / okGrN are gone, so [gu_decompN] / [gu_decompGrN] are replaced by [gu_decomp14] and its
    halves); gz_fetch's is [MgU.GzR.PFetchGS.gz_fetch_stmtG14]; gz_read's is gz_read_stmtGN, unchanged. *)
Lemma gu_decomp14 : MgU.GzR.PDecompGS.gz_decomp_stmt14 usegs gops gfuel gzio_pc_u stk gaddr zrdX (IInstRUi.zriUI gaddr)
                      gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks genvW gframeW gclientW rd_file.
Proof.
  eapply MgU.GzR.PDecompG.gz_decomp_okG14 with (inflate_stack := gr_xs XInflate).
  all: first [ gu | exact gu_avail_d ].
Qed.

Lemma gu_decomp14_half : forall user : bool,
  MgU.GzR.PDecompGS.gz_decomp_half14 usegs gops gfuel gzio_pc_u stk gaddr zrdX (IInstRUi.zriUI gaddr) gr_d_tin gr_d_tout
    gr_i_tin gr_i_tout gr_dblocks gr_iblocks genvW gframeW gclientW rd_file user.
Proof. intros user g file Bo. exact (gu_decomp14 g file Bo user). Qed.

Lemma gu_fetch : MgU.GzR.PFetchGS.gz_fetch_stmtG14 usegs gops gfuel gzio_pc_u stk gaddr zrdX (IInstRUi.zriUI gaddr) gr_d_tin
                   gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks genvW gframeW rd_file.
Proof.
  eapply MgU.GzR.PFetchG.gz_fetch_okG14 with (read_stack := gr_xs XRead)
    (strerror_stack := gr_cs CStrerror) (client := gclientW) (errno_at := MgU.GzInst.GzBridgesRW.errno_atW).
  all: first [ gu | exact gu_look | exact (gu_decomp14_half false) ].
Qed.

Lemma gu_read_gn : MgU.GzR.GzReadContractsGNr.gz_read_stmtGN usegs gops gfuel gzio_pc_u stk gaddr zrdX (IInstRUi.zriUI gaddr)
                     gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks genvW gframeW gclientW rd_file.
Proof.
  eapply MgU.GzR.PReadG.gz_read_okGN with (read_stack := gr_xs XRead)
    (strerror_stack := gr_cs CStrerror) (errno_at := MgU.GzInst.GzBridgesRW.errno_atW).
  all: first [ gu | exact gu_fetch | exact (gu_decomp14_half true) ].
Qed.

(** gzread: minigzip's gz_uncompress (U6's [up_gzread], at MU's image bound). *)
Lemma gu_gzread : MgU.GzR.GzReadContractsGNr.gzread_stmtGN usegs gops gfuel gzio_pc_u stk gaddr zrdX (IInstRUi.zriUI gaddr)
                    gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks genvW gframeW gclientW rd_file.
Proof. eapply MgU.GzR.PApiG.gzread_okGN. all: first [ gu | exact gu_read_gn ]. Qed.

(** gzclose's read arm. *)
Lemma gu_gzclose_r : MgU.GzR.GzReadContractsG.gzclose_r_stmtG usegs gops gzio_pc_u stk gaddr zrdX (IInstRUi.zriUI gaddr) gr_d_tin gr_d_tout gr_i_tin
                       gr_i_tout gr_dblocks gr_iblocks genvW gframeW rd_file.
Proof.
  eapply MgU.GzR.PCloseRG.gzclose_r_okG with (cstack_of := gr_csMg) (end_stack := gr_cs CInflateEnd)
    (close_stack := gr_cs CClose) (client := gclientW).
  all: gu.
Qed.

(** gzclose of a read handle (U6's [up_gzclose_rd], in its own plain vocabulary): MU's dispatch with gzclose_r's
    contract; the write arm is vacuous.  minigzip's gz_uncompress. *)
Lemma gu_gzclose_rd : forall (f : option (gzst gptr GDS GISR)) (file : Z),
  P_api_okG f -> (forall g, f = Some g -> g_mode g = GZ_READ) ->
  gz_contract usegs gzio_pc_u stk gr_dblocks gr_iblocks genvW gframeW FGzclose f (gzclose gops gfuel f) [] fst
    (fun _ s m _ a0 _ _ _ _ _ _ _ =>
       at_file usegs gaddr zrdX (IInstRUi.zriUI gaddr) gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks f file s m a0
       /\ P_rd_okG rd_file f s)
    (fun r s' m' a0' => a0' = gzw (snd r) /\ - 2 ^ 63 <= snd r < 2 ^ 63
       /\ P_rd_afterG usegs gaddr zrdX (IInstRUi.zriUI gaddr) gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks rd_file file
            (fst r) s' m'
       /\ (forall g, f = Some g -> g_mode g = GZ_READ -> fst r = None)).
Proof.
  intros f file Hapi Hrd.
  eapply MgU.GzC2W.PGzcloseMg.gzclose_dispatch with
    (P := fun c s m sp a0 =>
            at_file usegs gaddr zrdX (IInstRUi.zriUI gaddr) gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks f file s m a0
            /\ P_rd_okG rd_file f s).
  - intros A a. reflexivity.
  - exact gW_env_laws.
  - exact gW_owned_align.
  - intros c s m sp a0 [H _]. exact H.
  - intros -> s m. split; [reflexivity|]. split; [cbn [snd]; unfold Z_STREAM_ERROR; lia|].
    split; [| intros g E; discriminate].
    split; [exact I|]. split; intros g E; discriminate.
  - intros g E Hm. exact (gu_gzclose_r f file Hapi).
  - intros g E Hm. exfalso. exact (Hm (Hrd g E)).
  - bud.
  - bud.
Qed.

End OblMgRd.
