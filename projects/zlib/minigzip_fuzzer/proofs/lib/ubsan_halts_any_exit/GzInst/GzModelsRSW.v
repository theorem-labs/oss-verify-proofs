(** * GzInst.GzModelsRSW — the read side's callees and laws at GzModelsRS's [gr_opsW], in GzEnvW's world
(* reloc_lits: moved to the unpatched link (             ) *)
      (       , 2026-11-03; TL 23:29Z:    's assembly, gzio row 1 at alloc_forced_cfg, plain)

    What GzInst/GzOblRW's fields take as section hypotheses of the generic read proofs, at
    [gr_opsW vsnprintf] (GzStW.gzopsW over IRealS's inflate side) and genvW / gframeW / gclientW:
    - the env and client laws one by one ([grW_mem_inv] ... [grW_ckeep]; GzEnvW's [gW_env_laws] /
      [gW_client_laws] taken apart), and the env facts the read proofs ask in their own shapes ([grW_img],
      [grW_pos], [grW_sp47]);
    - the stream relations' frame and keep laws at [gr_zrd] / [gr_zri] ([grW_zrd_frame], GzInst/GzObl's
      [gm_zrd_frame] at [gr_zrd]; IInstRSi's [zriPI_frame] / [zriPI_keep]);
    - the leaf callees: malloc / free / free(NULL) (GzEnvWT), the fresh bytes, read / errno / strerror / lseek
      (       's W bridges), inflateInit2_ (       's GzI/IInitP, S form), inflateReset / inflateEnd
      (GzI/IInstRSi), inflate (my GzI/IInflSpecP, N form).
    [grW_inflate] keeps IInflSpecP's ten walk premises (the J6P / J6U inflate core: LOOP6 ... ASKWB) as section
    hypotheses; they are the inflate core's own theorems, not facts about this instance. NEW. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Image Ceiling
  SysStep Nodes ITree Exec Tac.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd Z_drep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzCallees.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require GzReadCalls GzReadCallsG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzStackTable.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MReadG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzEnv GzMem GzEnvW GzEnvWT GzLawsW GzModelsRS.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require GzOpenP GzLibP.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require GzBrLib GzBridgesRW GzBridgesSW GzBridgesOW GzBridgesTW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzW Require DInstance.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require IRealS IInstRSi IInitP IInflSpecP.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require InflCtx6p Callee6cp CalleeAny6p Infl6Cp.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6U Require InflInvC InflCallC InflWb0.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.D6P Require Callee6p CalleeKits6p.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

(* ------------------------------------------------------------------------- *)
(* The W world's laws, one by one                                            *)
(* ------------------------------------------------------------------------- *)

Section Laws.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

Lemma grW_mem_inv : law_mem_inv psegs genvW.
Proof. destruct gW_env_laws as (L & _). exact L. Qed.
Lemma grW_stk : law_stk psegs genvW.
Proof. destruct gW_env_laws as (_ & L & _). exact L. Qed.
Lemma grW_stack_sep : law_stack_sep gaddr genvW.
Proof. destruct gW_env_laws as (_ & _ & L & _). exact L. Qed.
Lemma grW_perm : law_perm genvW.
Proof. destruct gW_env_laws as (_ & _ & _ & L & _). exact L. Qed.
Lemma grW_own_write : law_own_write psegs gaddr genvW gframeW.
Proof. destruct gW_env_laws as (_ & _ & _ & _ & L & _). exact L. Qed.
Lemma grW_push : law_push psegs gaddr genvW.
Proof. destruct gW_env_laws as (_ & _ & _ & _ & _ & L & _). exact L. Qed.
Lemma grW_pop : law_pop psegs genvW.
Proof. destruct gW_env_laws as (_ & _ & _ & _ & _ & _ & L & _). exact L. Qed.
Lemma grW_frame_local : law_frame_local psegs genvW gframeW.
Proof. destruct gW_env_laws as (_ & _ & _ & _ & _ & _ & _ & L & _). exact L. Qed.
Lemma grW_frame_refl : law_frame_refl gframeW.
Proof. destruct gW_env_laws as (_ & _ & _ & _ & _ & _ & _ & _ & L & _). exact L. Qed.
Lemma grW_frame_trans : law_frame_trans gframeW.
Proof. destruct gW_env_laws as (_ & _ & _ & _ & _ & _ & _ & _ & _ & L & _). exact L. Qed.
Lemma grW_frame_mono : law_frame_mono gframeW.
Proof. destruct gW_env_laws as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L & _). exact L. Qed.
Lemma grW_frame_above : law_frame_above gframeW.
Proof. destruct gW_env_laws as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L & _). exact L. Qed.
Lemma grW_client_sep : law_client_sep gaddr genvW gclientW.
Proof. destruct gW_env_laws as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L & _). exact L. Qed.
Lemma grW_client_write : law_client_write psegs genvW gframeW gclientW.
Proof. destruct gW_env_laws as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L). exact L. Qed.

Lemma grW_cframe : law_client_frame gframeW gclientW.
Proof. destruct gW_client_laws as (L & _). exact L. Qed.
Lemma grW_ckeep : law_client_keep gframeW gclientW.
Proof. destruct gW_client_laws as (_ & L & _). exact L. Qed.
Lemma grW_cstack : law_client_stack genvW gclientW.
Proof. destruct gW_client_laws as (_ & _ & L). exact L. Qed.

(** The read proofs' [law_img]: the free stack starts above the image, below 2^63. *)
Lemma grW_img : forall c s m O sp tp lo, genvW c s m O sp tp lo -> 0x5f000 <= lo /\ bv_unsigned sp < 2 ^ 63.
Proof.
  intros c s m O sp tp lo E. split; [exact (gW_lo_img c s m O sp tp lo E)|].
  pose proof (gW_sp_bound c s m O sp tp lo E). lia.
Qed.

(** Owned blocks are not at address 0 (GzEnv's [g_owned_pos] at the cleaned ghost). *)
Lemma grW_pos : forall c s m O sp tp lo, genvW c s m O sp tp lo -> Forall (fun iv => 0 < fst iv) (fp_of gaddr O).
Proof. intros c s m O sp tp lo [E _]. exact (g_owned_pos c (gclean s) m O sp tp lo E). Qed.

(** The stack pointer is at most 2^47 (GzEnv's [g_sp47] at the cleaned ghost). *)
Lemma grW_sp47 : forall c s m O sp tp lo, genvW c s m O sp tp lo -> bv_unsigned sp <= 2 ^ 47.
Proof. intros c s m O sp tp lo [E _]. exact (g_sp47 c (gclean s) m O sp tp lo E). Qed.

(** A call keeps the fd reading its file. *)
Lemma grW_rd_frame : forall c s s' m m' sp X fd, gframeW c s s' m m' sp X -> rd_file s fd -> rd_file s' fd.
Proof. exact gW_rd_frame. Qed.

End Laws.

(* ------------------------------------------------------------------------- *)
(* The stream relations                                                      *)
(* ------------------------------------------------------------------------- *)

(** The deflate stream relation survives writes that miss its private cells and its five blocks (GzInst/GzObl's
    [gm_zrd_frame], at [gr_zrd]). *)
Lemma grW_zrd_frame : forall b W m m' S d, gr_zrd b m S d -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of gaddr (gr_dblocks d)) ->
  gr_zrd b m' S d.
Proof.
  intros b W m m' S d [(PR & DS & INV) LV] MU WM D1 D2.
  unfold gr_dblocks, DInstance.dblocks, fp_of in D2. cbn [map fst snd] in D2.
  apply Forall_cons_iff in D2 as [Ds D2]. apply Forall_cons_iff in D2 as [Dw D2].
  apply Forall_cons_iff in D2 as [Dp D2]. apply Forall_cons_iff in D2 as [Dh D2].
  apply Forall_cons_iff in D2 as [Db _].
  replace (gaddr (DInstance.dd_s d) + 5968 - gaddr (DInstance.dd_s d)) with 5968 in Ds by lia.
  replace (gaddr (DInstance.dd_w d) + 65536 - gaddr (DInstance.dd_w d)) with 65536 in Dw by lia.
  replace (gaddr (DInstance.dd_p d) + 65536 - gaddr (DInstance.dd_p d)) with 65536 in Dp by lia.
  replace (gaddr (DInstance.dd_h d) + 65536 - gaddr (DInstance.dd_h d)) with 65536 in Dh by lia.
  replace (gaddr (DInstance.dd_b d) + 65536 - gaddr (DInstance.dd_b d)) with 65536 in Db by lia.
  split; [split; [| split; [| exact INV]] | exact LV].
  - destruct PR as (p3 & resv & PR). exists p3, resv.
    eapply rw_cells_transport; [exact PR | exact MU | exact WM |].
    unfold zs_priv_cells. cbn [cells_size csize Nat.add]. change (Z.of_nat 64) with 64.
    unfold ZSTREAM_PUB, ZSTREAM_SIZE in D1. exact D1.
  - eapply DST_agree; [exact DS |].
    eapply ag_blocks_munch; [exact (st_lay _ _ _ _ DS) | exact MU | exact WM | exact Ds | exact Dw | exact Dp
                            | exact Dh | exact Db].
Qed.

Lemma grW_zrd_keeps : forall b m m' S d, gr_zrd b m S d ->
  keeps psegs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of gaddr (gr_dblocks d)) m m' -> gr_zrd b m' S d.
Proof. exact (DInstance.zrdf_keep _ _). Qed.

Lemma grW_zri_frame : forall W m m' S i, gr_zri m S i -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of gaddr (gr_iblocks i)) ->
  gr_zri m' S i.
Proof. exact (IInstRSi.zriPI_frame gaddr). Qed.

Lemma grW_zri_keeps : forall m m' S i, gr_zri m S i ->
  keeps psegs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of gaddr (gr_iblocks i)) m m' -> gr_zri m' S i.
Proof. exact (IInstRSi.zriPI_keep gaddr). Qed.

Lemma grW_zrd_keep_law : zrd_keep_law psegs gaddr gr_zrd gr_dblocks.
Proof. exact (DInstance.zrdf_keep _ _). Qed.

Lemma grW_zri_keep_law : zri_keep_law psegs gaddr gr_zri gr_iblocks.
Proof. exact (IInstRSi.zriPI_keep gaddr). Qed.

(* ------------------------------------------------------------------------- *)
(* The leaf callees at gr_opsW                                               *)
(* ------------------------------------------------------------------------- *)

(** A budget fact at [gr_cs] / [gr_xs], by computation. *)
Ltac grm_num := first [ apply Z.leb_le; vm_compute; reflexivity
                      | intros cf; destruct cf; apply Z.leb_le; vm_compute; reflexivity
                      | split; apply Z.leb_le; vm_compute; reflexivity ].

Section Models.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Local Notation gops := (gr_opsW vsnprintf).

Lemma grW_malloc : malloc_spec psegs gops gzio_callee_pc gr_cs gaddr genvW gframeW.
Proof. unfold gr_opsW. eapply g_malloc_specW. grm_num. Qed.

Lemma grW_free : free_spec psegs gops gzio_callee_pc gr_cs gaddr genvW gframeW.
Proof. unfold gr_opsW. eapply g_free_specW. grm_num. Qed.

Lemma grW_free_null : free_null_spec psegs gops gzio_callee_pc gr_cs gaddr genvW gframeW.
Proof. unfold gr_opsW. eapply g_free_null_specW. Qed.

(** [GzMem.g_fresh_spec] for GzStW's record (its [gfresh] is GzSt's [g_fresh];        's [g_fresh_specW]). *)
Lemma grW_fresh : gfresh_spec psegs gops gaddr.
Proof.
  intros p n s Q ms bs _ Hn Hb HQ. cbn [gfresh gr_opsW gzopsW]. unfold g_fresh.
  apply (implM_pick psegs n (fun bs0 => mret (map byte_of bs0)) s Q ms bs).
  rewrite fit_id by (unfold zlen in Hn; lia). rewrite map_byte_of_id by exact Hb.
  apply implM_ret. apply evt_done. exact HQ.
Qed.

Lemma grW_read : GzReadCallsG.read_spec psegs gops (gr_xs XRead) gaddr genvW gframeW gclientW rd_file
                   GzBridgesRW.errno_atW.
Proof. unfold gr_opsW. apply GzBridgesRW.br_readW. grm_num. Qed.

Lemma grW_errno : GzReadCallsG.errno_spec psegs gops (gr_cs CErrno_location) genvW gframeW GzBridgesRW.errno_atW.
Proof. unfold gr_opsW. apply GzBridgesRW.br_errnoW. Qed.

Lemma grW_strerror : GzReadCallsG.strerror_spec psegs gops (gr_cs CStrerror) genvW gframeW.
Proof. unfold gr_opsW. apply GzBridgesSW.br_strerrorW. Qed.

Lemma grW_lseek : GzOpenP.lseek_cspec gops gr_cs gaddr genvW gframeW.
Proof. unfold gr_opsW. apply GzBridgesOW.br_lseekW. grm_num. Qed.

(** strlen / snprintf at W (       's GzBridgesTW), and gz_error's two contracts (GzP/GzLibP) from them. *)
Lemma grW_strlen : GzLibP.strlen_cspec gr_cs gaddr genvW gframeW.
Proof. exact (GzBridgesTW.br_strlenW gr_cs). Qed.

Lemma grW_snprintf3 : GzLibP.snprintf3_cspec gr_cs gaddr genvW gframeW.
Proof. apply GzBridgesTW.br_snprintf3W. grm_num. Qed.

Lemma grW_owned_slack : law_owned_slack psegs gaddr genvW.
Proof. exact gW_owned_slack. Qed.

Lemma grW_gz_error : gz_error_stmt psegs gops gzio_pc (gzio_stack_of gr_cs gr_xs) gaddr genvW gframeW.
Proof.
  eapply GzLibP.gz_error_ok with (cstack_of := gr_cs) (client := gclientW).
  all: first [ solve [intros; reflexivity] | exact gW_env_laws | exact grW_malloc | exact grW_free | exact grW_strlen
             | exact grW_snprintf3 | exact grW_owned_slack | grm_num ].
Qed.

Lemma grW_gz_error2 : gz_error_stmt2 psegs gops gzio_pc (gzio_stack_of gr_cs gr_xs) gaddr genvW gframeW.
Proof.
  eapply GzLibP.gz_error_ok2 with (cstack_of := gr_cs) (client := gclientW).
  all: first [ solve [intros; reflexivity] | exact gW_env_laws | exact grW_malloc | exact grW_free | exact grW_strlen
             | exact grW_snprintf3 | exact grW_owned_slack | grm_num ].
Qed.

(** A call contract holds for a stronger precondition (       's GzOblLibW [ccW_pre]). *)
Lemma grW_cc_pre : forall {A : Type} pc stk O (act : @M GSt A) X K O'
    (pre pre' : gcl -> GSt -> mem -> word -> word -> word -> word -> word -> word -> word -> word -> word -> Prop) R,
  (forall c s m sp a0 a1 a2 a3 a4 a5 a6 a7, pre' c s m sp a0 a1 a2 a3 a4 a5 a6 a7 -> pre c s m sp a0 a1 a2 a3 a4 a5 a6 a7) ->
  call_contract psegs genvW gframeW pc stk O act X K O' pre R ->
  call_contract psegs genvW gframeW pc stk O act X K O' pre' R.
Proof.
  intros A pc stk O act X K O' pre pre' R HP H. unfold call_contract in *.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv Hpre Hlo Hsp Hfc.
  exact (H ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m c s lo Henv (HP _ _ _ _ _ _ _ _ _ _ _ _ Hpre) Hlo Hsp Hfc).
Qed.

(** The read handle's close at W, for any fd fact (       's [gmW_close_rd]: [br_close_wrW] on any fd). *)
Lemma grW_close_rd : forall rd_eof : GSt -> Z -> Prop,
  GzReadCalls.close_rd_spec psegs gops (gr_cs CClose) gaddr genvW gframeW rd_eof.
Proof.
  intros rd_eof O fd Hfd. eapply grW_cc_pre; [| unfold gr_opsW; eapply GzBridgesOW.br_close_wrW; [grm_num | unfold in_int; lia]].
  intros c s m sp a0 a1 a2 a3 a4 a5 a6 a7 [_ Ha0]. cbv beta. rewrite Ha0. symmetry. apply GzBrLib.gzw_wz.
Qed.

Lemma grW_iinit2 : GzReadCallsG.iinit2_specS psegs gops (gr_xs XInflateInit2_) gaddr gr_zri gr_i_tin gr_i_tout
                     gr_iblocks genvW gframeW.
Proof.
  eapply IInitP.iinit2_specS_P with (cstack_of := gr_cs).
  all: first [ exact (gr_gi_init2W vsnprintf) | exact grW_malloc | exact grW_fresh | exact grW_mem_inv | exact grW_stk | exact grW_stack_sep
             | exact grW_perm | exact grW_own_write | exact grW_push | exact grW_pop | exact grW_frame_trans
             | exact grW_frame_mono | exact grW_frame_above | exact gW_heap_below | exact gW_heap_img
             | exact gW_lo_img | exact gW_sp_bound | exact gW_relro | exact gW_owned_align | exact gW_heap_top
             | grm_num ].
Qed.

Lemma grW_ireset : GzReadCallsG.ireset_spec psegs gops (gr_xs XInflateReset) gaddr gr_zri gr_i_tin gr_i_tout
                     gr_iblocks genvW gframeW.
Proof.
  eapply IInstRSi.ireset_spec_P.
  all: first [ exact (gr_gretW vsnprintf) | exact (gr_gi_resetW vsnprintf) | exact grW_free | exact grW_mem_inv | exact grW_stk | exact grW_stack_sep | exact grW_own_write
             | exact grW_push | exact grW_pop | exact grW_frame_trans | exact grW_frame_mono | exact grW_frame_above
             | exact gW_heap_below | exact gW_heap_img | exact gW_lo_img | exact gW_sp_bound
             | exact (gr_gi_endW vsnprintf) | grm_num ].
Qed.

Lemma grW_iend : GzReadCalls.iend_spec psegs gops (gr_cs CInflateEnd) gaddr gr_zri gr_iblocks genvW gframeW.
Proof.
  eapply IInstRSi.iend_spec_P with (cstack_of := gr_cs).
  all: first [ exact (gr_gretW vsnprintf) | exact (gr_gi_resetW vsnprintf) | exact (gr_gi_endW vsnprintf)
             | exact grW_free | exact grW_mem_inv | exact grW_stk | exact grW_stack_sep | exact grW_own_write
             | exact grW_push | exact grW_pop | exact grW_frame_trans | exact grW_frame_mono | exact grW_frame_above
             | exact gW_heap_below | exact gW_heap_img | exact gW_lo_img | exact gW_sp_bound | grm_num ].
Qed.

(** inflate, N form (my GzI/IInflSpecP), its walk premises kept. *)
Section Inflate.
Hypothesis LOOP6 : forall fx, @InflCtx6p.loop_stmt fx.
Hypothesis MEMCPY6 : forall fx, @Callee6p.memcpy_run6p fx.
Hypothesis ADLER6 : forall fx, @CalleeAny6p.adler32_any_run6p fx CalleeKits6p.ROM6p.
Hypothesis CRC6 : forall fx, @Callee6cp.crc32_run6pj fx CalleeKits6p.ROM6p.
Hypothesis DISPATCH : InflInvC.dispatch_okc_stmt.
Hypothesis ENTRYC : InflCallC.entryc_stmt.
Hypothesis PADC : Infl6Cp.padc14_stmt.  (* 1.4: S1's restated pad equation (d8) *)
Hypothesis RCC : InflCallC.rcc_stmt.
Hypothesis POSTC : InflCallC.postc_stmt.
Hypothesis ASKWB : InflWb0.askwb_stmt.

Lemma grW_inflate : GzReadCallsG.inflate_specN psegs gops (gr_xs XInflate) gaddr gr_zri gr_i_tin gr_i_tout gr_iblocks
                      genvW gframeW gclientW.
Proof.
  eapply IInflSpecP.inflate_spec_P with (cstack_of := gr_cs).
  all: first [ assumption | exact (gr_gi_inflateW vsnprintf) | exact gW_heap_below | exact gW_heap_img
             | exact gW_owned_align | exact grW_pos | exact grW_malloc | exact grW_fresh | exact grW_mem_inv
             | exact grW_stk | exact grW_perm | exact grW_own_write | exact grW_push | exact grW_pop
             | exact grW_frame_trans | exact grW_frame_mono | exact grW_frame_above | exact grW_client_sep
             | exact grW_client_write | exact grW_cframe | exact grW_ckeep | exact grW_cstack | exact gW_client_sp
             | exact gW_lo_img | exact grW_sp47 | grm_num ].
Qed.

End Inflate.

End Models.
