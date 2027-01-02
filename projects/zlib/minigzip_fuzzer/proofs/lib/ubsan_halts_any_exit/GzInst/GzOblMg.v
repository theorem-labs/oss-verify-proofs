(** * GzInst.GzOblMg — minigzip's gz calls at the instance (       , minigzip S1, 2026-11-03)

    The gz functions minigzip calls, each its generic proof applied at minigzip's instance:
    - [gr_opsMg]: GzOpenMg's [gzopsMg] (gzopsW with    's sealed open) over GzModelsRS's deflate / inflate side;
    - [gr_csMg]: GzModelsRS's [gr_cs] with COpen 192 (   's __wrap_open, 80, then musl's open, 112);
    - [gzio_stack_of gr_csMg gr_xs], [gaddr], GzModelsRS's stream relations, genvW / gframeW / gclientW, MReadG's
      [rd_file].
    The read side is GzInst/GzOblRW's (       , 2026-11-03) for the functions minigzip links (gz_avail, gz_look,
    gz_decomp, gz_fetch, gz_read, gzread, gzclose's read arm); gzopen is GzP/GzOpenP's [gzopen_ok] with
    GzOpenMg's [br_openMg].  [gW_csub] is a real copy of GzTopPinCW's (which needs gzio's harness). NEW.
    minigzip's calls (        06:00Z: plain for the write handle, G for the read handle):
    - both: [grM_gzopen] (plain, closed);
    - write handle: [grM_gzwrite] (from gz_write_stmt), [grM_gzerror_p] (plain, closed), [grM_gzclose_wr] (from
      gzclose_w_stmt): the two taken statements are the write side's deflate bridges at the instance;
    - read handle: [grM_gzread] (G, closed), [grM_gzerror] (G, closed), [grM_gzclose_rd] (G, closed). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Image Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzCallees.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzStackTable.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MReadG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzEnv GzEnvW GzModelsRS GzModelsRSW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzLawsW GzOpenMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Export GzOpsMg GzOblMgK.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require GzBridgesRW GzBridgesTW GzBridgesOW GzEnvWT.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require Import GzReadContractsG GzReadContractsGN GzReadContractsGNr.
(* zlib 1.4 (      , 2026-11-12): gz_decomp's and gz_fetch's 1.4 statements (S6's PDecompGS, S2's PFetchGS) and the
   errno laws at the W environment (GzInst/GzErrnoW) *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require Import PFetchGS.
(* PDecompGS is NOT imported: its context class DCtx has fields named rd_file, env, frame ..., which would shadow
   MReadG's [rd_file] here; its two statements are named by their full names *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require PDecompGS.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzErrnoW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require GzErrno14.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require GzStrerrorW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require PAvailG PLookG PCloseRG PDecompG PFetchG PReadGS PReadG PReadGC
  PApiG PLeafG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require GzOpenP GzLibP GzKeep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzC2W Require PGzwriteMg PGzcloseMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzClose.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require InflCtx6p Callee6cp CalleeAny6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6U Require InflInvC InflCallC InflWb0.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.D6P Require Callee6p CalleeKits6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require InfcWb0 InfcLoop InfcCall InflatePad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require InflBindZ6p CalleeAdlerAny6p Callee6cBp.
Import ListNotations.
Open Scope Z_scope.

(* s2 2026-11-12: [gr_csMg] and [gr_opsMg] live in GzInst/GzOpsMg.v (re-exported here), so that a text that
   needs only minigzip's gz record does not wait for the walks this text applies. *)

Section CSub.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

(** GzTopPinCW's [gW_csub] (real copy). *)
Lemma gW_csub_mg : forall c s sp a n a' n',
  gclientW c s sp a n -> a <= a' -> 0 <= n' -> a' + n' <= a + n -> gclientW c s sp a' n'.
Proof.
  intros c s sp a n a' n' [C L] H1 H2 H3. split; [exact (g_csub c (gclean s) sp a n a' n' C H1 H2 H3)|].
  unfold loc_away in *. lia.
Qed.
End CSub.

(*        2026-11-12 (lead 14:21Z RULED): [grM_client_write], [grM_own_write] and [Ltac grM_num] live in S1's kit
   GzInst/GzOblMgK.v (re-exported here), so that no module pair defines the same names and E's consumers
   (GzOblMgE, GzErrMgE, GzErrMgE2) do not wait for the walks this text applies. *)

Section Laws.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

(** [GzOblMgK.grM_client_write] at [api_ok] (GzLeaf's plain form). *)
Lemma grM_client_write_p : forall c s m m' (f : option (gzst gptr GDS GISR)) file sp tp lo E n,
  genvW c s m (owned gr_dblocks gr_iblocks f) sp tp lo -> api_ok f ->
  gzf psegs gaddr gr_zrd gr_zri gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks s m file f ->
  gclientW c s sp E n -> munch [(E, E + n)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  genvW c s m' (owned gr_dblocks gr_iblocks f) sp tp lo
  /\ gzf psegs gaddr gr_zrd gr_zri gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks s m' file f
  /\ gframeW c s s m m' sp [(E, E + n)].
Proof.
  intros c s m m' f file sp tp lo E n Henv API GZF CL MU WM MI'.
  destruct (grW_client_write c s m m' _ sp tp lo E n Henv CL MU WM MI') as [Henv' Hfr].
  split; [exact Henv'|]. split; [|exact Hfr].
  destruct f as [g|].
  - eapply GzKeep.gzf_keeps; [exact grW_zrd_keeps | exact grW_zri_keeps | exact GZF | exact (proj1 (API g eq_refl)) |].
    apply (munch_keeps psegs [(E, E + n)] _ m m' MU WM).
    apply outside_one_of. eapply Forall_impl; [| exact (grW_client_sep c s m _ sp tp lo E n Henv CL)].
    intros iv Hiv. cbv beta in Hiv. lia.
  - destruct GZF as [REL OK]. split; [exact REL | exact OK].
Qed.

End Laws.

(** zlib 1.4: errno's three laws (S1's GzInst/GzErrnoW), each tried ONLY on its own goal (a bare
    [exact gW_errno_..] among [grM_hyp]'s alternatives is tried on every goal the alternatives before it leave). *)
Ltac grM_errno :=
  match goal with
  | |- GzErrno14.errno_cell_law _ _ => exact gW_errno_cell
  | |- GzErrno14.errno_write_law _ _ _ => exact gW_errno_write
  | |- GzErrno14.errno_at_law _ _ => exact gW_errno_at
  end.

(** A section hypothesis of a generic proof, at the instance. *)
Ltac grM_hyp :=
  first [ grM_errno
        | solve [intros; reflexivity]
        | exact gW_env_laws | exact gW_client_laws | exact gW_client_sp | exact grW_img | exact gW_heap_below
        | exact grW_zrd_frame | exact grW_zri_frame | exact grW_zrd_keeps | exact grW_zri_keeps
        | exact grW_zrd_keep_law | exact grW_zri_keep_law | exact grW_rd_frame | exact gW_owned_align
        | exact gW_csub_mg
        | exact (grW_malloc _) | exact (grW_free _) | exact (grW_free_null _) | exact (grW_fresh _)
        | exact (grW_read _) | exact (grW_errno _) | exact (grW_strerror _) | exact (grW_lseek _)
        | exact (grW_iinit2 _) | exact (grW_ireset _) | exact (grW_iend _) | exact (grW_close_rd _ _)
        | exact (grW_gz_error _) | exact (grW_gz_error2 _)
        | solve [grM_num] ].

Section OblMg.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.


Local Notation gops := (gr_opsMg vsnprintf).
Local Notation stack_of := (gzio_stack_of gr_csMg gr_xs).

(** The callee facts at gr_opsW, read at gr_opsMg (the same fields but open). *)
Local Ltac grM_w :=
  first [ exact (grW_read vsnprintf) | exact (grW_errno vsnprintf) | exact (grW_strerror vsnprintf)
        | exact (grW_gz_error vsnprintf) | exact (grW_gz_error2 vsnprintf) | exact (grW_lseek vsnprintf)
        | exact (grW_iinit2 vsnprintf) | exact (grW_ireset vsnprintf) | exact (grW_iend vsnprintf)
        | exact (grW_malloc vsnprintf) | exact (grW_free vsnprintf) | exact (grW_free_null vsnprintf)
        | exact (grW_fresh vsnprintf) | exact (grW_close_rd vsnprintf _) ].
Local Ltac grM := first [ grM_hyp | grM_w ].

(** gz_avail, both forms. *)
Lemma grM_avail_d : gz_avail_stmtGd psegs gops gfuel gzio_pc stack_of gaddr gr_zrd gr_zri gr_d_tin gr_d_tout gr_i_tin
                      gr_i_tout gr_dblocks gr_iblocks genvW gframeW rd_file.
Proof.
  (* 1.4: the walk reads errno through its cell (the three errno laws), not through __errno_location *)
  eapply PAvailG.gz_avail_okGd with (read_stack := gr_xs XRead)
    (strerror_stack := gr_cs CStrerror) (client := gclientW) (errno_at := GzBridgesRW.errno_atW).
  all: grM.
Qed.

Lemma grM_avail : gz_avail_stmtG psegs gops gfuel gzio_pc stack_of gaddr gr_zrd gr_zri gr_d_tin gr_d_tout gr_i_tin
                    gr_i_tout gr_dblocks gr_iblocks genvW gframeW rd_file.
Proof.
  eapply PAvailG.gz_avail_okG with (read_stack := gr_xs XRead)
    (strerror_stack := gr_cs CStrerror) (client := gclientW) (errno_at := GzBridgesRW.errno_atW).
  all: grM.
Qed.

(** gz_look (inflateInit2_ at its S form). *)
Lemma grM_look : gz_look_stmtG psegs gops gfuel gzio_pc stack_of gaddr gr_zrd gr_zri gr_d_tin gr_d_tout gr_i_tin
                   gr_i_tout gr_dblocks gr_iblocks genvW gframeW rd_file.
Proof.
  eapply PLookG.gz_look_okG with (cstack_of := gr_csMg) (init2_stack := gr_xs XInflateInit2_)
    (reset_stack := gr_xs XInflateReset) (client := gclientW).
  all: first [ grM | exact grM_avail ].
Qed.

(** The calls that reach inflate (GzOblRW's Section InflCore: GzModelsRSW's [grW_inflate] with IInflSpecP's ten
    inflate-core premises wired to their closed theorems). *)
Section InflCore.

Local Notation INFL :=
  (grW_inflate vsnprintf (fun fx => @InflBindZ6p.LOOP6p fx) (fun fx => @CalleeKits6p.memcpy_run6p_ok fx)
     (fun fx => @CalleeAdlerAny6p.adler32_any_run6p_ok fx)
     (fun fx => @Callee6cBp.crc32_run6pj_rl fx CalleeKits6p.ROM6p CalleeKits6p.rom_local6p_ok)
     InfcLoop.dispatch_okc InfcCall.entryc InflatePad.inf_loop_padc InfcLoop.inf_loop_rcc InfcCall.postc InfcWb0.askwb).

(* zlib 1.4 (      , 2026-11-12): gz_decomp's statement is S6's [PDecompGS.gz_decomp_stmt14] (both destinations in
   one statement; 1.3.1's gz_decomp_stmtGN / GrN and the theorems gz_decomp_okGN / okGrN are gone); gz_fetch's is
   [PFetchGS.gz_fetch_stmtG14]; gz_read's is gz_read_stmtGN word for word (S6's PReadGS says so) *)
Lemma grM_decomp14 : PDecompGS.gz_decomp_stmt14 psegs gops gfuel gzio_pc stack_of gaddr gr_zrd gr_zri gr_d_tin gr_d_tout gr_i_tin
                       gr_i_tout gr_dblocks gr_iblocks genvW gframeW gclientW rd_file.
Proof.
  eapply PDecompG.gz_decomp_okG14 with (inflate_stack := gr_xs XInflate).
  all: first [ grM | exact grM_avail_d | exact INFL ].
Qed.

Lemma grM_decomp14_half : forall user : bool,
  PDecompGS.gz_decomp_half14 psegs gops gfuel gzio_pc stack_of gaddr gr_zrd gr_zri gr_d_tin gr_d_tout gr_i_tin gr_i_tout
    gr_dblocks gr_iblocks genvW gframeW gclientW rd_file user.
Proof. intros user g file Bo. exact (grM_decomp14 g file Bo user). Qed.

Lemma grM_fetch : gz_fetch_stmtG14 psegs gops gfuel gzio_pc stack_of gaddr gr_zrd gr_zri gr_d_tin gr_d_tout gr_i_tin
                    gr_i_tout gr_dblocks gr_iblocks genvW gframeW rd_file.
Proof.
  eapply PFetchG.gz_fetch_okG14 with (read_stack := gr_xs XRead)
    (strerror_stack := gr_cs CStrerror) (client := gclientW) (errno_at := GzBridgesRW.errno_atW).
  all: first [ grM | exact grM_look | exact (grM_decomp14_half false) ].
Qed.

(* gz_read at zlib 1.4: S6's PReadG.gz_read_okG14 (d5-read) with its one open premise, the direct COPY arm, given
   by S3's PReadGC.copy_arm_ok (r2-preadgc14) *)
Lemma grM_read14 : PReadGS.gz_read_stmtG14 psegs gops gfuel gzio_pc stack_of gaddr gr_zrd gr_zri gr_d_tin gr_d_tout
                     gr_i_tin gr_i_tout gr_dblocks gr_iblocks genvW gframeW gclientW rd_file.
Proof.
  eapply PReadG.gz_read_okG14 with (read_stack := gr_xs XRead)
    (strerror_stack := gr_cs CStrerror) (errno_at := GzBridgesRW.errno_atW).
  all: first [ grM | exact grM_fetch | exact (grM_decomp14_half true) | exact PReadGC.copy_arm_ok ].
Qed.

(* the same statement under its 1.3.1 name (PReadGS: word for word), as gzread's walk takes it *)
Lemma grM_read_gn : gz_read_stmtGN psegs gops gfuel gzio_pc stack_of gaddr gr_zrd gr_zri gr_d_tin gr_d_tout gr_i_tin
                      gr_i_tout gr_dblocks gr_iblocks genvW gframeW gclientW rd_file.
Proof. exact grM_read14. Qed.

(** gzread: minigzip's gz_uncompress. *)
Lemma grM_gzread : gzread_stmtGN psegs gops gfuel gzio_pc stack_of gaddr gr_zrd gr_zri gr_d_tin gr_d_tout gr_i_tin
                     gr_i_tout gr_dblocks gr_iblocks genvW gframeW gclientW rd_file.
Proof. eapply PApiG.gzread_okGN. all: first [ grM | exact grM_read_gn ]. Qed.

End InflCore.

(** gzclose's read arm. *)
Lemma grM_gzclose_r : gzclose_r_stmtG psegs gops gzio_pc stack_of gaddr gr_zrd gr_zri gr_d_tin gr_d_tout gr_i_tin
                        gr_i_tout gr_dblocks gr_iblocks genvW gframeW rd_file.
Proof.
  eapply PCloseRG.gzclose_r_okG with (cstack_of := gr_csMg) (end_stack := gr_cs CInflateEnd)
    (close_stack := gr_cs CClose) (client := gclientW).
  all: grM.
Qed.

(** gzopen (GzP/GzOpenP): open() is    's __wrap_open (GzOpenMg's [br_openMg]); strlen and snprintf("%s") by
    GzBridgesTW's W bridges; malloc, free and lseek by GzModelsRSW's, read at gr_opsMg. *)
Lemma grM_gzopen : gzopen_stmt psegs gops gzio_pc stack_of gaddr gr_zrd gr_zri gr_d_tin gr_d_tout gr_i_tin gr_i_tout
                     gr_dblocks gr_iblocks genvW gframeW.
Proof.
  eapply GzOpenP.gzopen_ok with (cstack_of := gr_csMg) (client := gclientW).
  (* zlib 1.4 (      , 2026-11-12): the open bridge is given with its arguments.  [apply br_openMg; grM_num] (the
     1.3.1 line) does not come back at 1.4: measured on this text's scratch twin, the whole text ran to two walls
     (40 and 15 minutes), a per-sentence timeout named this [all:] and a per-tactic one named [apply br_openMg] on
     the open_cspec goal (over 100 s); with the term below the text compiles in 30 s *)
  all: first [ grM
             | exact (GzBridgesTW.br_strlenW gr_csMg)
             | (apply GzBridgesTW.br_snprintf1W; grM_num)
             | exact (br_openMg GzStrerrorW.gm_strerrorW vsnprintf gr_d_init2 gr_d_deflate gr_d_reset gr_d_params
                        gr_d_end gr_i_init2 gr_i_inflate gr_i_reset gr_i_end gr_csMg
                        ltac:(apply Z.leb_le; vm_compute; reflexivity)) ].
Qed.

(** gzwrite (GzC2W/PGzwriteMg) at the instance, from gz_write's statement there (the write side's deflate
    callees are the cores' bridges, not this file's). *)
(* zlib 1.4: gzwrite's frame is 32 bytes and it calls gz_error(state, Z_OK, NULL) first, so the fd's write
   permission must cross a call ([law_wr_frame]) and the stack holds the larger of gz_write's and gz_error's *)
Lemma grM_gzwrite : forall wr_ok : GSt -> Z -> Prop,
  law_wr_frame gframeW wr_ok ->
  gz_write_stmt psegs gops gfuel gzio_pc stack_of gaddr gr_zrd gr_zri gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks
    gr_iblocks genvW gframeW wr_ok ->
  PGzwriteMg.gzwrite_stmt gops gfuel (32 + stack_of FGz_write) gaddr gr_zrd gr_zri gr_d_tin gr_d_tout gr_i_tin
    gr_i_tout gr_dblocks gr_iblocks genvW gframeW wr_ok.
Proof.
  intros wr_ok HWF HW.
  eapply PGzwriteMg.gzwrite_ok with (client := gclientW) (stack_of := stack_of).
  all: first [ grM | exact HW | exact HWF | lia | (intros f; apply Z.leb_le; destruct f; vm_compute; reflexivity) ].
Qed.

(** gzerror (       's GzR/PLeafG, moved: its "out of memory" and "" at 0x10766 / 0x103c6, read off the image). *)
Lemma grM_gzerror : gzerror_stmtG psegs gops gzio_pc stack_of gaddr gr_zrd gr_zri gr_d_tin gr_d_tout gr_i_tin
                      gr_i_tout gr_dblocks gr_iblocks genvW gframeW gclientW.
Proof.
  eapply PLeafG.gzerror_okG.
  all: first [ grM | exact grM_client_write | exact grM_own_write | exact grW_client_sep | exact grW_frame_refl
             | exact grW_mem_inv ].
Qed.

(** gzclose of a read handle (GzC2W/PGzcloseMg's dispatch with gzclose_r's G contract; the write arm is vacuous):
    minigzip's gz_uncompress. *)
Lemma grM_gzclose_rd : forall (f : option (gzst gptr GDS GISR)) (file : Z),
  api_okG f -> (forall g, f = Some g -> g_mode g = GZ_READ) ->
  gz_contract psegs gzio_pc stack_of gr_dblocks gr_iblocks genvW gframeW FGzclose f (gzclose gops gfuel f) [] fst
    (fun _ s m _ a0 _ _ _ _ _ _ _ =>
       at_file psegs gaddr gr_zrd gr_zri gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks f file s m a0
       /\ rd_okG rd_file f s)
    (fun r s' m' a0' => a0' = gzw (snd r) /\ - 2 ^ 63 <= snd r < 2 ^ 63
       /\ rd_afterG psegs gaddr gr_zrd gr_zri gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks rd_file file
            (fst r) s' m'
       /\ (forall g, f = Some g -> g_mode g = GZ_READ -> fst r = None)).
Proof.
  intros f file Hapi Hrd.
  eapply PGzcloseMg.gzclose_dispatch with
    (P := fun c s m sp a0 =>
            at_file psegs gaddr gr_zrd gr_zri gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks f file s m a0
            /\ rd_okG rd_file f s).
  - intros A a. reflexivity.
  - exact gW_env_laws.
  - intros c s m sp a0 [H _]. exact H.
  - intros -> s m. split; [reflexivity|]. split; [cbn [snd]; unfold Z_STREAM_ERROR; lia|].
    split; [| intros g E; discriminate].
    split; [exact I|]. split; intros g E; discriminate.
  - intros g E Hm. exact (grM_gzclose_r f file Hapi).
  - intros g E Hm. exfalso. exact (Hm (Hrd g E)).
  - grM_num.
  - grM_num.
Qed.

(** gzclose of a write handle (the dispatch with gzclose_w's plain contract at the instance, taken as given: the
    write side's deflate bridges; the read arm is vacuous): minigzip's gz_compress. *)
Lemma grM_gzclose_wr : forall wr_ok : GSt -> Z -> Prop,
  gzclose_w_stmt psegs gops gfuel gzio_pc stack_of gaddr gr_zrd gr_zri gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks
    gr_iblocks genvW gframeW wr_ok ->
  forall (f : option (gzst gptr GDS GISR)) (file : Z),
  gz_room f 0 -> (forall g, f = Some g -> g_mode g = GZ_WRITE) -> api_ok f ->
  gz_contract psegs gzio_pc stack_of gr_dblocks gr_iblocks genvW gframeW FGzclose f (gzclose gops gfuel f) [] fst
    (fun _ s m _ a0 _ _ _ _ _ _ _ =>
       at_file psegs gaddr gr_zrd gr_zri gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks f file s m a0
       /\ wr_okf wr_ok s f)
    (fun r s' m' a0' =>
       res_file psegs gaddr gr_zrd gr_zri gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks file r s' m' a0'
       /\ - 2 ^ 63 <= snd r < 2 ^ 63 /\ fst r = None).
Proof.
  intros wr_ok HCW f file Hroom Hmw Hapi.
  eapply PGzcloseMg.gzclose_dispatch with
    (P := fun c s m sp a0 =>
            at_file psegs gaddr gr_zrd gr_zri gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks f file s m a0
            /\ wr_okf wr_ok s f).
  - intros A a. reflexivity.
  - exact gW_env_laws.
  - intros c s m sp a0 [H _]. exact H.
  - intros -> s m. split; [split; [reflexivity | exact I]|]. split; [cbn [snd]; unfold Z_STREAM_ERROR; lia|].
    reflexivity.
  - intros g E Hm. exfalso. rewrite (Hmw g E) in Hm. unfold GZ_WRITE, GZ_READ in Hm. discriminate.
  - intros g E Hm. exact (HCW f file Hroom Hmw Hapi).
  - grM_num.
  - grM_num.
Qed.

(** gzerror, plain (GzP/GzLeaf), for the write handle. *)
Lemma grM_gzerror_p : gzerror_stmt psegs gops gzio_pc stack_of gaddr gr_zrd gr_zri gr_d_tin gr_d_tout gr_i_tin
                        gr_i_tout gr_dblocks gr_iblocks genvW gframeW gclientW.
Proof.
  eapply GzLeaf.gzerror_ok.
  all: first [ grM | exact grM_client_write_p | exact grM_own_write | exact grW_client_sep | exact grW_frame_refl
             | exact grW_mem_inv ].
Qed.

End OblMg.
