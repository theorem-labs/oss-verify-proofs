(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.World Require Import Tgt_gzio_fuzzer_asan.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS
  ImageA Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Spec Require Import Monad Stdio.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.AS Require Import ShapeAlg SpinAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.AS Require AsanInit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require Import Shadow RT_iface RT_state RT_rep RT_malcore_stmt RT_refillstmt
  RT_sys_stmt RT_sys_fixed RT_sys_grant RT_sys_madvise RT_sys_munmap RT_refill RT_contracts RT_malsec RT_freestmt
  RT_drain_ldefs RT_drain_istmt RT_drain_fin RT_freeFin RT_dsec RT_artfacts I_iodefs X_xdefs L_libA D_defs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzA Require Import IcptGz I_strrchrL I_rtaGz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.FO Require Import RzCfg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzA Require Import GzContractsA GzReadContractsA GzLibContractsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzA Require IcptSnA StartupGz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzInst Require Import GzSt GzProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzM Require Import MSafeFO MOwn MDriver.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAH Require Import HarnessA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAT Require Import RzMustExitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation IMG :=
  (mkImage Tgt_gzio_fuzzer_asan.M.loaded_segments Tgt_gzio_fuzzer_asan.M.init_pc Tgt_gzio_fuzzer_asan.M.phdrs).

(** The runtime contracts at RTA, closed. *)
Definition RCA : rt_contracts RTA :=
  rta_contracts (refill_ok fixed_commit_ok) (mal_core_sec grant_node_ok fixed_commit_pab_ok)
    (rta_free (drain_ok fixed_commit_ok ((fun MN AN p HOK => item_sec_ok p MN AN HOK) munmap_ok madvise_ok))
       fixed_commit_ok).

(** The start-up certificate's limit is at or below the row's source budget (both are [source_alloc_limit]). *)
Lemma LIMIT_le_source : AsanInit.LIMIT <= ShippedBudgets.lim_source.
Proof. vm_compute. discriminate. Qed.

(** Halting at [rz_cfg] at budget [lim], from a realization of [T] over the run's list at every valid start
    (GzAT/RzMustExitA's run_segments form). *)
Lemma halts_core_of_srealizes : forall (T : list (list byte) -> Fs -> TSet) (lim : Z),
  (forall argv fs, no_kill (T argv fs)) -> (forall argv fs, exits_in AnyExit.codes (T argv fs)) ->
  (forall en inp, valid_entry IMG en inp -> valid_input inp ->
     srealizes (run_segments Tgt_gzio_fuzzer_asan.M.loaded_segments inp (en_sp en) (en_mmap_base en))
       (init_config (run_segments Tgt_gzio_fuzzer_asan.M.loaded_segments inp (en_sp en) (en_mmap_base en))
          Tgt_gzio_fuzzer_asan.M.init_pc Tgt_gzio_fuzzer_asan.M.phdrs (en_sp en) (en_brk en) (en_mmap_base en)
          (en_draw en) lim inp)
       (T (in_argv inp) (in_fs inp))) ->
  halts_core rz_cfg lim AnyExit.codes IMG.
Proof.
  intros T lim HNK HEX HS en inp Hve Hvi. pose proof (HS en inp Hve Hvi) as Hr.
  destruct en as [sp brk mb rnd]. cbn [en_sp en_brk en_mmap_base en_draw] in Hr.
  exact (realizes_must_exit_in Tgt_gzio_fuzzer_asan.M.loaded_segments AnyExit.codes _ _ sp brk mb rnd _ inp _
           (realizes_of_srealizes _ _ _ Hr) (HNK _ _) (HEX _ _)).
Qed.

(** The gz layer's statements, hypotheses here, one per field (copies of GzContracts' statements with
    [gz_contract] renamed; [gz_machine_obligations] of projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzInst/GzTop.v lists the same functions). *)
Record gz_open_A : Type := mk_gz_open_A {
  sA_gzopen : Prop; sA_gzclose : Prop; sA_gzclearerr : Prop; sA_gzrewind : Prop; sA_gzseek : Prop;
  sA_gzdirect : Prop; sA_gzungetc : Prop; sA_gzread : Prop; sA_gzgets : Prop; sA_gzfread : Prop;
  sA_gzflush : Prop; sA_gzputc : Prop; sA_gzsetparams : Prop; sA_gzputs : Prop; sA_gzfwrite : Prop;
  sA_case11 : Prop }.

Section HaltsA.
Context {DS IS : Type}.

(** The model functions, as projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzInst/GzHalts's (those that allocate or free take the ceiling). *)
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Ceiling -> Z -> Z -> M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : Ceiling -> DS -> M GSt Z.
Variable i_init2 : Ceiling -> M GSt (IS + Z).
(* 1.4: the model's i_inflate is monadic (Gz/GzOps' gi_inflate), as in GzInst/GzSt. *)
Variable i_inflate : Ceiling -> IS -> list Z -> Z -> M GSt (IS * Z * list Z * Z * option (list Z)).
Variable i_reset : IS -> IS.
Variable i_end : Ceiling -> IS -> M GSt Z.
Variable gfuel : nat.
(** The driver's result line ([emit_out] of projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzD/DrvGzDefs.v at the plain instance). *)
Variable emit : list Z -> M GSt unit.

Local Notation GOPS CE :=
  (@gzops CE DS IS strerror vsnprintf (d_init2 CE) d_deflate d_reset d_params (d_end CE) (i_init2 CE) (i_inflate CE)
     i_reset (i_end CE)).

(** The gz layer's instance on the ASan image: entries, stack budgets, stream relations and
    footprints, the world, the frame, the client, the node relation of [implMA], and the fake-stack counts. *)
Context {Cl : Type}.
Variables (gpc gstk : gz_fn -> Z).
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (gptr * Z)) (iblocks : IS -> list (gptr * Z)).
Variable genvA : Cl -> GSt -> mem -> list (gptr * Z) -> word -> word -> Z -> Prop.
Variable gframeA : Cl -> GSt -> GSt -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable gclientA : Cl -> GSt -> word -> Z -> Z -> Prop.
(** The client's own chunks and fake frames (kit (c), : env_A says they are live). *)
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable gnstep : node -> Model -> resp -> Model -> list event -> Prop.
Variables (fk_of : gz_fn -> nat) (cr_of : gz_fn -> Z) (lv_of : gz_fn -> nat).
(** The gz layer's statements, hypotheses here, at each ceiling. *)
Variable SA : Ceiling -> gz_open_A.

(** The gz layer's contracts on the ASan image, at the model taken at ceiling [CE]. *)
Record gz_obligations_A (CE : Ceiling) : Prop := {
  obA_gzeof : gzeof_stmtA (GOPS CE) gpc gstk gaddr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks genvA gframeA
                cl_live cl_frames RTA gnstep fk_of cr_of lv_of;
  obA_gztell : gztell_stmtA (GOPS CE) gpc gstk gaddr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks genvA gframeA
                 cl_live cl_frames RTA gnstep fk_of cr_of lv_of;
  obA_gzoffset : gzoffset_stmtA (GOPS CE) gpc gstk gaddr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks genvA
                   gframeA cl_live cl_frames RTA gnstep fk_of cr_of lv_of;
  obA_gzbuffer : gzbuffer_stmtA (GOPS CE) gpc gstk gaddr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks genvA
                   gframeA cl_live cl_frames RTA gnstep fk_of cr_of lv_of;
  obA_gzerror : gzerror_stmtA (GOPS CE) gpc gstk gaddr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks genvA
                  gframeA gclientA cl_live cl_frames RTA gnstep fk_of cr_of lv_of;
  obA_gzgetc : gzgetc_stmtA (GOPS CE) gfuel gpc gstk gaddr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks genvA
                 gframeA cl_live cl_frames rd_eof RTA gnstep fk_of cr_of lv_of;
  obA_gzgetc_ : gzgetc__stmtA (GOPS CE) gfuel gpc gstk gaddr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                  genvA gframeA cl_live cl_frames rd_eof RTA gnstep fk_of cr_of lv_of;
  obA_zrd_keep : zrd_keep_law asegs gaddr zrd dblocks;
  obA_zri_keep : zri_keep_law asegs gaddr zri iblocks;
  obA_gzopen : sA_gzopen (SA CE);
  obA_gzclose : sA_gzclose (SA CE);
  obA_gzclearerr : sA_gzclearerr (SA CE);
  obA_gzrewind : sA_gzrewind (SA CE);
  obA_gzseek : sA_gzseek (SA CE);
  obA_gzdirect : sA_gzdirect (SA CE);
  obA_gzungetc : sA_gzungetc (SA CE);
  obA_gzread : sA_gzread (SA CE);
  obA_gzgets : sA_gzgets (SA CE);
  obA_gzfread : sA_gzfread (SA CE);
  obA_gzflush : sA_gzflush (SA CE);
  obA_gzputc : sA_gzputc (SA CE);
  obA_gzsetparams : sA_gzsetparams (SA CE);
  obA_gzputs : sA_gzputs (SA CE);
  obA_gzfwrite : sA_gzfwrite (SA CE);
  obA_case11 : sA_case11 (SA CE) }.

(** The owned blocks are 8-aligned (plain's [GzEnvLaws.law_owned_align] gives 16). *)
Definition owned_align8 : Prop :=
  forall c s m O sp tp lo, genvA c s m O sp tp lo -> Forall (fun iv => fst iv mod 8 = 0) (fp_of gaddr O).

(** The stream relations are framed at [asegs] (as GzR.PRead takes them at [psegs]; GzA/PGzgetcOkA's hypotheses). *)
Definition zrd_framed : Prop :=
  forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono asegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of gaddr (dblocks d)) ->
  zrd b m' S d.
Definition zri_framed : Prop :=
  forall W m m' S i, zri m S i -> munch W m m' -> wmono asegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of gaddr (iblocks i)) ->
  zri m' S i.

(** The fake-frame orders: a function with its own fake frame nests one more frame and spends one more credit
    than its callees (gzgetc and gzgetc_ over gz_read, GzA/PGzgetcOkA's; gzputc's and gzprintf's join with their callees'
    walks), a function without one at most its callees' (gzdirect over gz_look, GzA/PGzdirectA's), and no
    function's credit count is negative. *)
Definition fake_frame_orders : Prop :=
  (fk_of FGz_read + 1 <= fk_of FGzgetc)%nat /\ cr_of FGz_read + 1 <= cr_of FGzgetc
  /\ (fk_of FGz_read + 1 <= fk_of FGzgetc_)%nat /\ cr_of FGz_read + 1 <= cr_of FGzgetc_
  /\ (fk_of FGz_look <= fk_of FGzdirect)%nat /\ cr_of FGz_look <= cr_of FGzdirect
  /\ (forall fn, 0 <= cr_of fn).

Definition live_orders : Prop :=
  (lv_of FGz_read <= lv_of FGzgetc)%nat /\ (lv_of FGz_read <= lv_of FGzgetc_)%nat
  /\ (lv_of FGz_look <= lv_of FGzdirect)%nat.

(** The node relation of [implMA] reads and writes only the fd table and the file system (GzA/NodeObs'
    [nstepF_obs], at the instance's node relation). *)
Definition nstep_obs_law : Prop :=
  forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> gnstep n mo1 rsp mo1' evs ->
  exists mo2', gnstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.

(** strrchr's flag byte (common_flags()->intercept_strchr) is a fact of the runtime invariant. *)
Definition sr_flag : Prop := forall (Σ : rts RTA) m, ART RTA Σ m -> ro_cells asegs m 0x1610a5 [C1 (Z_to_bv 8 1)].

(** The model side's spec of the harness at forced_only ([HRUN] of projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzInst/GzHalts.v, the driver's line abstracted). *)
Definition hrun_stmt : Prop :=
  forall (CE__ : Ceiling) X cfg payload FS, gzio_name_ok FS /\ gzio_name_canon FS ->
  Forall (fun b => 0 <= b < 256) payload ->
  mspec_fo (fun s mo => lownA (@own_g CE__) X s mo /\ ghost_is md_fds0 FS s)
    (run_g (GOPS CE__) (hzops emit) gfuel cfg payload)
    (fun _ => lownA (@own_w CE__) X).

(** The named initial-fs premises from a valid input ([NAME_OK] of projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzInst/GzHalts.v). *)
Definition name_ok_stmt : Prop :=
  forall inp, valid_input inp -> gzio_name_ok (in_fs inp) /\ gzio_name_canon (in_fs inp).

(** The run's trace set (the driver names it) and its two exit facts. *)
Variable T : list (list byte) -> Fs -> TSet.
Hypothesis T_NOKILL : forall argv fs, no_kill (T argv fs).
Hypothesis T_EXITS : forall argv fs, exits_in AnyExit.codes (T argv fs).
(** [T] holds the empty trace on the named file systems. *)
Hypothesis T_NIL : forall argv fs, gzio_name_ok fs /\ gzio_name_canon fs -> T argv fs [].

(** The items taken as section variables. *)
(** ICPT_SN at the instance's callee table (the callees' entries and budgets, vsnprintf's budget): GzA/IcptSnA's three
    contracts, vsnprintf's at the model taken at each ceiling. *)
Variables (cpc_of cstack_of : gz_callee -> Z) (vsn_stkA : Z).
Definition icpt_sn_A : Prop :=
  forall CE, IcptSnA.icpt_snA gaddr genvA gframeA cl_live cl_frames RTA gnstep cpc_of cstack_of (GOPS CE) vsn_stkA.
Variable icpt_alloca_A : Prop.    (* __asan_alloca_poison / __asan_allocas_unpoison *)
Variable zlib_gz_A : Prop.        (* the zlib core's A contracts at the gz layer's call sites *)
Variable art_ceiling : Prop.      (* the ART ceiling at the harness's VLAs *)

(** The harness's contract at LLVMFuzzerTestOneInput, the driver's premise: GzAH/HarnessA [fuzz_gz]
    (9221487985), at the model taken at each ceiling and the harness's h_ops of [hrun_stmt]. *)
Definition fuzz_gz_all : Prop :=
  forall CE, fuzz_gz (GOPS CE) (hzops emit) gfuel gaddr genvA gframeA gclientA cl_live cl_frames RTA gnstep.

Let STARTUP :
  (forall (argv : list (list byte)) (fs : Fs) (c : config), valid_argv argv ->
     gzio_name_ok fs /\ gzio_name_canon fs ->
     START RTA OUT_repA ERR_repA XENVA LIB_A argv fs c -> rz asegs c (T argv fs)) ->
  forall en inp, valid_entry IMG en inp -> valid_input inp ->
    gzio_name_ok (in_fs inp) /\ gzio_name_canon (in_fs inp) ->
    srealizes (run_segments Tgt_gzio_fuzzer_asan.M.loaded_segments inp (en_sp en) (en_mmap_base en))
      (init_config (run_segments Tgt_gzio_fuzzer_asan.M.loaded_segments inp (en_sp en) (en_mmap_base en))
         Tgt_gzio_fuzzer_asan.M.init_pc Tgt_gzio_fuzzer_asan.M.phdrs (en_sp en) (en_brk en) (en_mmap_base en)
         (en_draw en) source_alloc_limit inp)
      (T (in_argv inp) (in_fs inp))
  := fun MAIN => StartupGz.startup_gz_lim T T_NIL MAIN source_alloc_limit LIMIT_le_source.
Hypothesis DRV : rt_contracts RTA -> fuzz_gz_all ->
  forall (argv : list (list byte)) (fs : Fs) (c : config), valid_argv argv ->
    gzio_name_ok fs /\ gzio_name_canon fs ->
    START RTA OUT_repA ERR_repA XENVA LIB_A argv fs c -> rz asegs c (T argv fs).
Hypothesis HWALK :
  art_facts RTA -> rt_contracts RTA -> read_icontract_heap RTA -> write_icontract_fileW RTA ->
  write_icontract_fileA RTA -> memmove_icontract RTA e_memmove -> memmove_icontract RTA e_asan_memmove ->
  strrchr_icontract RTA -> icpt_sn_A -> icpt_alloca_A -> zlib_gz_A -> (forall CE, gz_obligations_A CE) ->
  env_laws asegs gaddr genvA gframeA gclientA -> law_wr_frame gframeA wr_ok -> nstep_obs_law ->
  law_A_keep gaddr genvA gframeA cl_live cl_frames RTA -> law_A_client gaddr genvA gclientA cl_live cl_frames RTA ->
  law_A_cl genvA cl_live -> owned_align8 -> law_heap_below gaddr genvA -> zrd_framed ->
  zri_framed ->
  fake_frame_orders -> live_orders -> credit_budget fk_of cr_of -> art_ceiling ->
  hrun_stmt -> name_ok_stmt -> fuzz_gz_all.

(** The gz layer. *)
Hypothesis GZA : forall CE, gz_obligations_A CE.
(** Runtime, interceptors and zlib. *)
Hypothesis SR_FLAG : sr_flag.
Hypothesis ICPT_SN : icpt_sn_A.
Hypothesis ICPT_ALLOCA : icpt_alloca_A.
Hypothesis ZLIB_A : zlib_gz_A.
(** The instance's laws and budgets. *)
Hypothesis ENVL : env_laws asegs gaddr genvA gframeA gclientA.
Hypothesis WRF : law_wr_frame gframeA wr_ok.
Hypothesis NOBS : nstep_obs_law.
Hypothesis LAWK : law_A_keep gaddr genvA gframeA cl_live cl_frames RTA.
Hypothesis LAWC : law_A_client gaddr genvA gclientA cl_live cl_frames RTA.
Hypothesis LAWCL : law_A_cl genvA cl_live.
Hypothesis AL8 : owned_align8.
Hypothesis HEAP : law_heap_below gaddr genvA.
Hypothesis ZRDF : zrd_framed.
Hypothesis ZRIF : zri_framed.
Hypothesis FKORD : fake_frame_orders.
Hypothesis LVORD : live_orders.
Hypothesis CRED : credit_budget fk_of cr_of.
Hypothesis ACEIL : art_ceiling.
(** The model side, shared with plain. *)
Hypothesis HRUN : hrun_stmt.
Hypothesis NAME_OK : name_ok_stmt.

Theorem gzio_halts_core_asan : halts_core rz_cfg source_alloc_limit AnyExit.codes IMG.
Proof.
  apply (halts_core_of_srealizes T source_alloc_limit T_NOKILL T_EXITS).
  intros en inp Hve Hvi.
  apply STARTUP; [| exact Hve| exact Hvi| exact (NAME_OK inp Hvi)].
  apply (DRV RCA).
  exact (HWALK rta_art_facts RCA rta_read_heap rta_write_fileW rta_write_fileA rta_memmove rta_asan_memmove
           (rta_strrchr SR_FLAG) ICPT_SN ICPT_ALLOCA ZLIB_A GZA ENVL WRF NOBS LAWK LAWC LAWCL AL8 HEAP ZRDF ZRIF FKORD LVORD
           CRED ACEIL HRUN NAME_OK).
Qed.

(** The issued row (its gate: the engine's Checker for [halts_allowed_zlib_gzio_fuzzer_halts_asan]). *)
Theorem gzio_halts_asan :
  HaltsAllowed.halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source AnyExit.codes
    (mkImage Tgt_gzio_fuzzer_asan.M.loaded_segments Tgt_gzio_fuzzer_asan.M.init_pc
             Tgt_gzio_fuzzer_asan.M.phdrs).
Proof.
  apply halts_allowed_T_scfg_budgets_of_core.
  exact gzio_halts_core_asan.
Qed.

End HaltsA.
