(** * GzInst.GzOblMgE — the write side at minigzip's instance with lps's write answers (       , minigzip S1,
      2026-11-03)

    GzOblMgW's chain on        's      error-tolerant forms: gz_comp (GzP/GzCompE, both forms), gz_zero (GzP/GzZeroE),
    gz_write (GzP/GzWriteE), gzclose_w (GzC2W/PGzCloseWE); then minigzip's gzwrite (GzC2W/PGzwriteMgE) and gzclose
    of a write handle (GzC2W/PGzcloseMg's dispatch).  write(2) is GzBridgesWE's [br_write_eW], at
    [wr_okE := fun _ _ => True]: lps answers every write the model makes, so [law_wr_frame gframeW wr_okE] holds
    and GzOblMgW's section hypothesis HWF is gone (TL 07:1xZ, yes to                     ).  gz_comp's failed-write
    arm reads errno (__errno_location) and calls strerror: GzModelsRSW's [grW_errno] / [grW_strerror] at
    GzBridgesRW's [errno_atW], as the read side's gz_avail.  gz_init, deflateInit2_, deflate, deflateReset and
    deflateEnd as in GzOblMgW (plain gz_init_stmt: the E forms take it). No section hypothesis. NEW.
    zlib 1.4 /      (             S1, 2026-11-12; the shape of        's gzio GzInst/GzOblWE at     ): the E forms
    take [wr_refused], here GzBridgesWE's [wr_refusedW]; write(2) at it is [br_write_eW] (write_spec_e) and
    [br_write_rW] (write_spec_r, the stale retry); gz_comp's error tail keeps the refusal through GzBridgesWR's keep
    variants ([errno_r_of_baseW], [strerror_r_of_baseW], [gz_error_r_of_baseW]); [gwE_gz_comp1] is 1.4's
    [gz_comp_stmtE1] (what gz_zero and gz_write take), [gwE_gz_compS] gz_comp's stale retry (gzclose_w takes it).
    minigzip's gzwrite at 1.4 has a 32-byte frame and calls gz_error first: stack 32 over gz_write's.
    This text imports GzInst/GzOblMgK (three items of GzOblMg), not GzOblMg: it does not wait for the read walks. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Image Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzCallees GzCalleesE
  GzContractsE.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzStackTable.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MReadG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzEnv GzEnvW GzModelsRS GzModelsRSW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzLawsW GzOpenMg GzOblMgK GzErrnoW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require GzBridgesTW GzBridgesWE GzBridgesRW GzBridgesOW GzStrerrorW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require GzBridgesWR.   (*       the refusal kept *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzDA Require Br_qz.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzW Require DInstance DSpecsI DInit2Spec.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require Import GzReadContractsG GzWriteApiE.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require GzReadCallsG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require GzInit GzCompE GzZeroE GzWriteE.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzC2W Require PGzCloseWE PGzwriteMg PGzwriteMgE PGzcloseMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzClose GzWrite.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require GzStale.
Import ListNotations.
Open Scope Z_scope.

(** The write fd's fact under lps's answers: none. *)
Definition wr_okE : GSt -> Z -> Prop := fun _ _ => True.

Lemma wr_frameE : law_wr_frame gframeW wr_okE.
Proof. intros c s s' m m' sp X fd _ _. exact I. Qed.

Section WriteMgE.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.

Local Notation gops := (gr_opsMg vsnprintf).
Local Notation stack_of := (gzio_stack_of gr_csMg gr_xs).

Local Ltac gw_law :=
  first [ exact grW_mem_inv | exact grW_stk | exact grW_stack_sep | exact grW_perm | exact grW_own_write
        | exact grW_push | exact grW_pop | exact grW_frame_local | exact grW_frame_refl | exact grW_frame_trans
        | exact grW_frame_mono | exact grW_frame_above | exact grW_client_sep | exact grW_client_write ].

(** A callee fact, picked by the goal's head (a failed [exact] between two callee statements unfolds both: slow).
    A bridge proved at gr_opsW: unfold the statement first, else the conversion compares the two records. *)
Local Ltac gw_callee :=
  match goal with
  (*       the keep variants of gz_comp's error tail, and the stale retry's write *)
  | |- context [GzWriteApiE.gz_error_stmt_r] =>
      eapply GzBridgesWR.gz_error_r_of_baseW;
      first [ intros; reflexivity | intros n; exact (GzBridgesWR.fdfs_keep_g_malloc n)
            | intros o; exact (GzBridgesWR.fdfs_keep_g_free o) | exact (grW_gz_error vsnprintf) ]
  | |- context [GzWriteApiE.errno_spec_r] =>
      eapply GzBridgesWR.errno_r_of_baseW; first [ intros; reflexivity | exact (grW_errno vsnprintf) ]
  | |- context [GzWriteApiE.strerror_spec_r] =>
      eapply GzBridgesWR.strerror_r_of_baseW; first [ intros; reflexivity | exact (grW_strerror vsnprintf) ]
  | |- context [write_spec_r] =>
      unfold write_spec_r;
      exact (GzBridgesWE.br_write_rW GzStrerrorW.gm_strerrorW vsnprintf gr_d_init2 gr_d_deflate gr_d_reset gr_d_params
               gr_d_end gr_i_init2 gr_i_inflate gr_i_reset gr_i_end gr_csMg ltac:(grM_num))
  | |- context [gz_error_stmt2] => exact (grW_gz_error2 vsnprintf)
  | |- context [gz_error_stmt] => exact (grW_gz_error vsnprintf)
  | |- context [free_null_spec] => exact (grW_free_null vsnprintf)
  | |- context [free_spec] => exact (grW_free vsnprintf)
  | |- context [malloc_spec] => exact (grW_malloc vsnprintf)
  | |- context [gfresh_spec] => exact (grW_fresh vsnprintf)
  | |- context [GzReadCallsG.errno_spec] => exact (grW_errno vsnprintf)
  | |- context [GzReadCallsG.strerror_spec] => exact (grW_strerror vsnprintf)
  | |- context [write_spec_e] =>
      unfold write_spec_e;
      exact (GzBridgesWE.br_write_eW GzStrerrorW.gm_strerrorW vsnprintf gr_d_init2 gr_d_deflate gr_d_reset gr_d_params
               gr_d_end gr_i_init2 gr_i_inflate gr_i_reset gr_i_end gr_csMg ltac:(grM_num))
  | |- context [GzZeroE.memset_cspec] => exact (GzBridgesTW.br_memsetW gr_csMg)
  | |- context [GzWriteE.memcpy_cspec] => exact (GzBridgesTW.br_memcpyW gr_csMg)
  | |- context [GzZero.memset_cspec] => exact (GzBridgesTW.br_memsetW gr_csMg)
  end.

Local Ltac gw_cheap :=
  first [ solve [intros; reflexivity] | gw_law | exact wr_frameE | exact gW_owned_align | exact grW_pos
        | exact gW_relro | exact gW_heap_img | exact gW_lo_img | exact gW_sp_bound | exact gW_env_laws
        | exact gW_client_laws | exact gW_client_sp | exact grW_img | exact gW_heap_below
        | exact grW_zrd_frame | exact grW_zri_frame | exact grW_zrd_keeps | exact grW_zri_keeps
        | exact grW_zrd_keep_law | exact grW_zri_keep_law | exact grW_rd_frame
        | exact gW_errno_cell | exact gW_errno_write | exact gW_errno_at   (* zlib 1.4: GzP.GzErrno14's laws *)
        | exact (DInstance.zrdf_weak _ _) | exact Br_qz.dinvq_init
        | solve [grM_num]
        | lazymatch goal with |- _ = _ => solve [vm_compute; reflexivity] end ].

Local Ltac gw_hyp := first [ gw_callee | gw_cheap ].

(** gz_init (GzOblMgW's proof; no write). *)
Lemma gwE_gz_init : gz_init_stmt psegs gops gzio_pc stack_of gaddr gr_zrd gr_zri gr_d_tin gr_d_tout gr_i_tin gr_i_tout
                      gr_dblocks gr_iblocks genvW gframeW.
Proof.
  eapply GzInit.gz_init_ok with (cstack_of := gr_csMg) (client := gclientW).
  all: try match goal with
           | |- context [GzDeflCalls.dinit2_spec] =>
               solve [eapply DInit2Spec.dinit2_spec_ok with (cstack_of := gr_csMg); gw_hyp]
           end.
  all: gw_hyp.
Qed.

(** gz_comp's E forms: 1.4's [gz_comp_stmtE1] (the again line), then the two older ones. *)
Lemma gwE_gz_comp1 : gz_comp_stmtE1 psegs gops gfuel gzio_pc stack_of gaddr gr_zrd gr_zri gr_d_tin gr_d_tout gr_i_tin
                       gr_i_tout gr_dblocks gr_iblocks genvW gframeW wr_okE GzBridgesWE.wr_refusedW.
Proof.
  eapply GzCompE.gz_comp_okE1 with (cstack_of := gr_csMg) (client := gclientW) (errno_at := GzBridgesRW.errno_atW)
    (errno_stack := gr_cs CErrno_location) (strerror_stack := gr_cs CStrerror).
  all: try match goal with
           | |- context [gz_init_stmt] => exact gwE_gz_init
           | |- context [GzDeflCalls.deflate_spec] =>
               solve [eapply DSpecsI.deflate_spec_i with (cstack_of := gr_csMg); gw_hyp]
           | |- context [GzDeflCalls.dreset_spec] =>
               solve [eapply DSpecsI.dreset_spec_i with (cstack_of := gr_csMg); gw_hyp]
           | |- GzCompE.es_room _ _ _ =>
               unfold GzCompE.es_room; repeat split; apply Z.leb_le; vm_compute; reflexivity
           end.
  all: gw_hyp.
Qed.

Lemma gwE_gz_comp : gz_comp_stmtE psegs gops gfuel gzio_pc stack_of gaddr gr_zrd gr_zri gr_d_tin gr_d_tout gr_i_tin
                      gr_i_tout gr_dblocks gr_iblocks genvW gframeW wr_okE GzBridgesWE.wr_refusedW.
Proof.
  eapply GzCompE.gz_comp_okE with (cstack_of := gr_csMg) (client := gclientW) (errno_at := GzBridgesRW.errno_atW)
    (errno_stack := gr_cs CErrno_location) (strerror_stack := gr_cs CStrerror).
  all: try match goal with
           | |- context [gz_init_stmt] => exact gwE_gz_init
           | |- context [GzDeflCalls.deflate_spec] =>
               solve [eapply DSpecsI.deflate_spec_i with (cstack_of := gr_csMg); gw_hyp]
           | |- context [GzDeflCalls.dreset_spec] =>
               solve [eapply DSpecsI.dreset_spec_i with (cstack_of := gr_csMg); gw_hyp]
           | |- GzCompE.es_room _ _ _ =>
               unfold GzCompE.es_room; repeat split; apply Z.leb_le; vm_compute; reflexivity
           end.
  all: gw_hyp.
Qed.

Lemma gwE_gz_compF : gz_comp_stmtEf psegs gops gfuel gzio_pc stack_of gaddr gr_zrd gr_zri gr_d_tin gr_d_tout gr_i_tin
                       gr_i_tout gr_dblocks gr_iblocks genvW gframeW wr_okE.
Proof.
  eapply GzCompE.gz_comp_okEf with (cstack_of := gr_csMg) (client := gclientW) (errno_at := GzBridgesRW.errno_atW)
    (errno_stack := gr_cs CErrno_location) (strerror_stack := gr_cs CStrerror).
  all: try match goal with
           | |- context [gz_init_stmt] => exact gwE_gz_init
           | |- context [GzDeflCalls.deflate_spec] =>
               solve [eapply DSpecsI.deflate_spec_i with (cstack_of := gr_csMg); gw_hyp]
           | |- context [GzDeflCalls.dreset_spec] =>
               solve [eapply DSpecsI.dreset_spec_i with (cstack_of := gr_csMg); gw_hyp]
           | |- GzCompE.es_room _ _ _ =>
               unfold GzCompE.es_room; repeat split; apply Z.leb_le; vm_compute; reflexivity
           end.
  all: gw_hyp.
Qed.

(**       gz_comp's stale retry (gzclose_w after a failed large write), at the refusal kept. *)
Lemma gwE_gz_compS : gz_comp_stmtEs psegs gops gfuel gzio_pc stack_of gaddr gr_zrd gr_zri gr_d_tin gr_d_tout gr_i_tin
                       gr_i_tout gr_dblocks gr_iblocks genvW gframeW wr_okE GzBridgesWE.wr_refusedW.
Proof.
  eapply GzCompE.gz_comp_okEs with (cstack_of := gr_csMg) (client := gclientW) (errno_at := GzBridgesRW.errno_atW)
    (errno_stack := gr_cs CErrno_location) (strerror_stack := gr_cs CStrerror).
  all: try match goal with
           | |- context [gz_init_stmt] => exact gwE_gz_init
           | |- context [GzDeflCalls.deflate_spec] =>
               solve [eapply DSpecsI.deflate_spec_i with (cstack_of := gr_csMg); gw_hyp]
           | |- context [GzDeflCalls.dreset_spec] =>
               solve [eapply DSpecsI.dreset_spec_i with (cstack_of := gr_csMg); gw_hyp]
           | |- GzCompE.es_room _ _ _ =>
               unfold GzCompE.es_room; repeat split; apply Z.leb_le; vm_compute; reflexivity
           | |- context [gfresh] =>
               exact (GzBridgesWE.gW_pick GzStrerrorW.gm_strerrorW vsnprintf gr_d_init2 gr_d_deflate gr_d_reset
                        gr_d_params gr_d_end gr_i_init2 gr_i_inflate gr_i_reset gr_i_end)
           end.
  all: gw_hyp.
Qed.

Lemma gwE_gz_zero : gz_zero_stmtE psegs gops gfuel gzio_pc stack_of gaddr gr_zrd gr_zri gr_d_tin gr_d_tout gr_i_tin
                      gr_i_tout gr_dblocks gr_iblocks genvW gframeW wr_okE.
Proof.
  eapply GzZeroE.gz_zero_okE with (cstack_of := gr_csMg) (client := gclientW).
  all: try match goal with
           | |- context [gz_init_stmt] => exact gwE_gz_init
           | |- context [gz_comp_stmtE1] => exact gwE_gz_comp1
           | |- context [gz_comp_stmtE] => exact gwE_gz_comp
           end.
  all: gw_hyp.
Qed.

Lemma gwE_gz_write : gz_write_stmtE psegs gops gfuel gzio_pc stack_of gaddr gr_zrd gr_zri gr_d_tin gr_d_tout gr_i_tin
                       gr_i_tout gr_dblocks gr_iblocks genvW gframeW wr_okE.
Proof.
  eapply GzWriteE.gz_write_okE with (cstack_of := gr_csMg) (client := gclientW).
  all: try match goal with
           | |- context [gz_init_stmt] => exact gwE_gz_init
           | |- context [gz_comp_stmtE1] => exact gwE_gz_comp1
           | |- context [gz_comp_stmtE] => exact gwE_gz_comp
           | |- context [gz_zero_stmtE] => exact gwE_gz_zero
           end.
  all: gw_hyp.
Qed.

(** gzclose_w (PGzCloseWE): deflateEnd by GzW/DSpecsI, close by GzBridgesOW's [br_close_wrW]. *)
Lemma gwE_gzclose_w : gzclose_w_stmtE psegs gops gfuel gzio_pc stack_of gaddr gr_zrd gr_zri gr_d_tin gr_d_tout
                        gr_i_tin gr_i_tout gr_dblocks gr_iblocks genvW gframeW wr_okE GzBridgesWE.wr_refusedW.
Proof.
  eapply PGzCloseWE.gzclose_w_okE with (cstack_of := gr_csMg) (client := gclientW).
  all: try match goal with
           | |- context [gz_comp_stmtEs] => exact gwE_gz_compS
           | |- context [gz_zero_stmtE] => exact gwE_gz_zero
           | |- context [gz_comp_stmtEf] => exact gwE_gz_compF
           | |- context [gz_comp_stmtE] => exact gwE_gz_comp
           | |- context [GzDeflCalls.dend_spec] =>
               solve [eapply DSpecsI.dend_spec_i with (cstack_of := gr_csMg); gw_hyp]
           | |- context [PGzCloseWE.close_wr_spec] =>
               unfold PGzCloseWE.close_wr_spec, c_close; intros O fd Hfd; cbn [gsys_close gr_opsMg gzopsMg];
               exact (GzBridgesOW.br_close_wrW GzStrerrorW.gm_strerrorW vsnprintf gr_d_init2 gr_d_deflate gr_d_reset
                        gr_d_params gr_d_end gr_i_init2 gr_i_inflate gr_i_reset gr_i_end gr_csMg ltac:(grM_num) O fd Hfd)
           end.
  all: gw_hyp.
Qed.

(** minigzip's gzwrite at the instance (GzC2W/PGzwriteMgE), stack 32 over gz_write's (1.4: a 32-byte frame;
    gz_error(state, Z_OK, NULL) is called first, under the same frame). *)
Lemma gwE_gzwrite :
  PGzwriteMgE.gzwrite_stmtE gops gfuel (32 + stack_of FGz_write) gaddr gr_zrd gr_zri gr_d_tin gr_d_tout gr_i_tin
    gr_i_tout gr_dblocks gr_iblocks genvW gframeW wr_okE GzBridgesWE.wr_refusedW.
Proof.
  eapply PGzwriteMgE.gzwrite_okE with (client := gclientW) (stack_of := stack_of).
  all: first [ gw_hyp | exact gwE_gz_write | lia | (intros f; apply Z.leb_le; destruct f; vm_compute; reflexivity) ].
Qed.

(** gzclose of a write handle at the instance: PGzcloseMg's dispatch, at the stream relation that [wfin]'s failed
    handles carry ([gzf_e]'s: some flag), with gzclose_w's E contract just proved; the read arm is vacuous.
          the handle is at [wclose_ok0] ([wclose_ok] without its stale arm: this statement's text before     ).
    gzclose's dispatch reads the handle's head through [gzf], which a stale handle (a failed large write's, its
    caller's buffer forgotten) does not have; minigzip never closes one (gz_compress exits on a short gzwrite). *)
Lemma gwE_gzclose_wr : forall (f : option (gzst gptr GDS GISR)) (file : Z),
  gz_room f 0 -> (forall g, f = Some g -> g_mode g = GZ_WRITE) ->
  gz_contract psegs gzio_pc stack_of gr_dblocks gr_iblocks genvW gframeW FGzclose f (gzclose gops gfuel f) [] fst
    (fun _ s m _ a0 _ _ _ _ _ _ _ =>
       wclose_ok0 psegs gaddr gr_zrd gr_zri gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks s m file f
       /\ a0 = Z_to_bv 64 file /\ wr_okf wr_okE s f)
    (fun r s' m' a0' =>
       res_file psegs gaddr gr_zrd gr_zri gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks file r s' m' a0'
       /\ - 2 ^ 63 <= snd r < 2 ^ 63 /\ fst r = None).
Proof.
  intros f file Hroom Hmw.
  assert (Hweak : forall (s : GSt) (m : word -> option byte),
            gzf psegs gaddr gr_zrd gr_zri gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks s m file f ->
            gzf psegs gaddr (fun _ m0 S d => exists b, gr_zrd b m0 S d) gr_zri gr_d_tin gr_d_tout gr_i_tin gr_i_tout
              gr_dblocks gr_iblocks s m file f).
  { intros s m [Hr Hok]. split; [| exact Hok]. destruct f as [g|]; [| exact Hr].
    destruct Hr as [Ef Hrel]. split; [exact Ef|].
    eapply gz_rel_zrd_mono; [| exact Hrel]. intros b m0 S d H. exists b. exact H. }
  eapply PGzcloseMg.gzclose_dispatch with
    (zrd := fun _ m0 S d => exists b, gr_zrd b m0 S d)
    (P := fun c s m sp a0 =>
            wclose_ok0 psegs gaddr gr_zrd gr_zri gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks s m file f
            /\ a0 = Z_to_bv 64 file /\ wr_okf wr_okE s f).
  - intros A a. reflexivity.
  - exact gW_env_laws.
  - intros c s m sp a0 (Hcl & Ha0 & _). split; [| exact Ha0].
    destruct Hcl as [[Hf _]| [[Hf| [Hfe Hz]] _]]; [exact (Hweak s m Hf)| exact (Hweak s m Hf)|].
    (*       [gzf_e] is stale-aware; with nothing pending the handle is not short *)
    eapply gzf_e_to_ex; [exact Hfe|]. intros g Eg. exact (GzStale.in_short_ain0 g (proj1 (Hz g Eg))).
  - intros -> s m. split; [split; [reflexivity | exact I]|]. split; [cbn [snd]; unfold Z_STREAM_ERROR; lia|].
    reflexivity.
  - intros g E Hm. exfalso. rewrite (Hmw g E) in Hm. unfold GZ_WRITE, GZ_READ in Hm. discriminate.
  - intros g E Hm.
    (* gzclose_w's E contract asks [wclose_ok] and [stale_src_ok]: both follow from [wclose_ok0] *)
    pose proof (gwE_gzclose_w f file Hroom Hmw) as HW. unfold gz_contract, call_contract in HW |- *.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m c s lo Henv (Hcl & Ha0 & Hwo) Hlo Hsp Hfc.
    eapply HW; [exact Henv| | exact Hlo| exact Hsp| exact Hfc].
    cbv beta. split; [eapply wclose_ok0_ok; exact Hcl|]. split; [exact Ha0|]. split; [exact Hwo|].
    eapply wclose_ok0_src. exact Hcl.
  - grM_num.
  - grM_num.
Qed.

End WriteMgE.
