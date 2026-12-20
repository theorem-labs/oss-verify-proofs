(** * MgU.MgH.MgUPrem — minigzip H-ubsan U6 (       , 2026-11-04): the group (B) callee contracts at the UBSan image
      MU that the U4 walks (MgU/MgH/MgGzc, MgFc, MgGzu, MgFu, MgTop) take as Section hypotheses, as ONE record.

    Each field is word for word the Section hypothesis of the same role (                 's HYP_* texts); the
    plain instances (GzOblMg, GzOblMgE, GzErrMgE2, GzModelsRSW, MgGzopenRo, GzBridgesTW) are stated at [psegs] / MP's
    pcs, so at MU they are premises until U2 (              's relocation of the group (B) walks) and U5 (       's
    read walks) deliver them.  gzwrite is not among them: [up_gzwrite_of] proves its E statement from the record's
    gz_write contract and frame laws by        's MU E-walk (MgU/GzC2W/PGzwriteMgEU).  The stack budgets are the plain
    [MgU.GzH.GzStackTableMU.gzio_stack_of_mu] until rme's UStackTable lands.  No Axiom, no Admitted.  NEW. *)

From Stdlib Require Import ZArith NArith List Lia Bool Permutation String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac SysStep Mem Cells ZBridge Ceiling Frame ITreeLeaf MonadX.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad Prelim Stdio.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzContractsE GzEnvLaws GzWrite
  GzLib GzClose GzRead.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzStackTable.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzEnv GzEnvW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzModelsRS GzModelsRSW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzStdioMg GzOpenMg GzOblMg GzOblMgE GzErrMgE.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require Import GzReadContractsG GzWriteApiE.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MReadG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Gz Require Import GzPcU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require Import PLeafGE2.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import PLeafGE2S.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzP Require GzLibPS.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzC2W Require PGzwriteMgES PGzwriteMgEU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require MgFu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require GzReadContractsGNr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzH Require GzStackTableMU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require GzBridgesWE.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require IInstRUi.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require UGzLeaf.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require GzZrdU.
Import ListNotations.
Open Scope Z_scope.

Record u6_prem {CE__ : Ceiling} {RN__ : RunRnd} : Prop := {
  (** musl strlen's callee contract (GzBridgesTW's br_strlenW at [usegs]) *)
  up_strlen : forall cstk : gz_callee -> Z, MgU.GzP.GzLibPS.strlen_cspec cstk gaddr genvW gframeW;
  (** gzopen (GzOblMg's grM_gzopen), and its rodata form (MgFu's [mgc_gzopen_ro], MgGzopenRo's) *)
  up_gzopen : forall vs : list Z -> list gz_arg -> option (list Z),
    gzopen_stmt usegs (gr_opsMg vs) gzio_pc_u MgU.GzH.GzStackTableMU.gzio_stack_of_mu gaddr MgU.GzInst.GzZrdU.gr_zrdU (IInstRUi.zriUI gaddr) gr_d_tin gr_d_tout
      gr_i_tin gr_i_tout gr_dblocks gr_iblocks genvW gframeW;
  up_gzopen_ro : forall vs : list Z -> list gz_arg -> option (list Z), MgU.MgH.MgFu.mgc_gzopen_ro vs;
  (** the gz handle's keep laws (DInstance.zrdf_keep, IInstRSi.zriPI_keep, GzErrMgE's grE_zrdE_keep) *)
  up_zrd_keep : zrd_keep_law usegs gaddr MgU.GzInst.GzZrdU.gr_zrdU gr_dblocks;
  up_zri_keep : zri_keep_law usegs gaddr (IInstRUi.zriUI gaddr) gr_iblocks;
  up_zrdE_keep : zrd_keep_law usegs gaddr MgU.GzInst.GzZrdU.gr_zrdEU gr_dblocks;
  (** the gz handle's frame laws (GzModelsRSW's grW_zrd_frame / grW_zri_frame) *)
  up_zrd_frame : forall b W (m m' : word -> option byte) S d, MgU.GzInst.GzZrdU.gr_zrdU b m S d -> munch W m m' -> wmono usegs m m' ->
    disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
    Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of gaddr (gr_dblocks d)) -> MgU.GzInst.GzZrdU.gr_zrdU b m' S d;
  up_zri_frame : forall W (m m' : word -> option byte) S i, (IInstRUi.zriUI gaddr) m S i -> munch W m m' -> wmono usegs m m' ->
    disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
    Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of gaddr (gr_iblocks i)) -> (IInstRUi.zriUI gaddr) m' S i;
  (** the write handle: gz_write (GzOblMgE's gwE_gz_write; gzwrite itself is        's MU E-walk,
      MgU/GzC2W/PGzwriteMgEU, below), gzclose, the two gzerror sites *)
  up_gz_write : forall (vs : list Z -> list gz_arg -> option (list Z)) (gf : nat),
    gz_write_stmtE usegs (gr_opsMg vs) gf gzio_pc_u MgU.GzH.GzStackTableMU.gzio_stack_of_mu gaddr MgU.GzInst.GzZrdU.gr_zrdU (IInstRUi.zriUI gaddr) gr_d_tin
      gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks genvW gframeW wr_okE;
  (**        2026-11-12 (zlib 1.4): gz_error at its second form (GzOblMgEU's gu_gz_error2; GzU/UGzLibP's
      gz_error_ok2 at MU): 1.4's gzwrite clears the error first, so the MU E-walk takes it *)
  up_gz_error2 : forall (vs : list Z -> list gz_arg -> option (list Z)),
    gz_error_stmt2 usegs (gr_opsMg vs) gzio_pc_u MgU.GzH.GzStackTableMU.gzio_stack_of_mu gaddr genvW gframeW;
  (** zlib 1.4 /       gzclose's handle is at [wclose_ok0] (as the plain GzOblMgE.gwE_gzclose_wr) *)
  up_gzclose_wr : forall (vs : list Z -> list gz_arg -> option (list Z)) (gf : nat)
    (f : option (gzst gptr GDS GISR)) (file : Z),
    gz_room f 0 -> (forall g, f = Some g -> g_mode g = GZ_WRITE) ->
    gz_contract usegs gzio_pc_u MgU.GzH.GzStackTableMU.gzio_stack_of_mu gr_dblocks gr_iblocks genvW gframeW FGzclose f
      (gzclose (gr_opsMg vs) gf f) [] fst
      (fun _ s m _ a0 _ _ _ _ _ _ _ =>
         wclose_ok0 usegs gaddr MgU.GzInst.GzZrdU.gr_zrdU (IInstRUi.zriUI gaddr) gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks s m file f
         /\ a0 = Z_to_bv 64 file /\ wr_okf wr_okE s f)
      (fun r s' m' a0' =>
         res_file usegs gaddr MgU.GzInst.GzZrdU.gr_zrdU (IInstRUi.zriUI gaddr) gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks file r s' m' a0'
         /\ - 2 ^ 63 <= snd r < 2 ^ 63 /\ fst r = None);
  up_gzerror_w : forall (vs : list Z -> list gz_arg -> option (list Z)),
    gzerror_stmtH2_u (gr_opsMg vs) MgU.GzH.GzStackTableMU.gzio_stack_of_mu gaddr MgU.GzInst.GzZrdU.gr_zrdU (IInstRUi.zriUI gaddr) gr_d_tin gr_d_tout gr_i_tin
      gr_i_tout gr_dblocks gr_iblocks genvW gframeW (UGzLeaf.aclient gclientW) src_okf;
  up_gzerror_wfin : forall (vs : list Z -> list gz_arg -> option (list Z))
    (f : option (gzst gptr GDS GISR)) (file E : Z),
    src_okf f ->
    gz_contract usegs gzio_pc_u MgU.GzH.GzStackTableMU.gzio_stack_of_mu gr_dblocks gr_iblocks genvW gframeW FGzerror f
      (gret (gr_opsMg vs) (gzerror f))
      (if E =? 0 then [] else [(E, E + 4)]) (fun _ => f)
      (fun c s m sp a0 a1 _ _ _ _ _ _ =>
         wfin usegs gaddr MgU.GzInst.GzZrdU.gr_zrdU (IInstRUi.zriUI gaddr) gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks s m file f
         /\ a0 = Z_to_bv 64 file /\ a1 = Z_to_bv 64 E
         /\ (E <> 0 -> UGzLeaf.aclient gclientW c s sp E 4 /\ exists v, rw_cells usegs m E [C4 v]))
      (fun r s' m' a0' =>
         wfin usegs gaddr MgU.GzInst.GzZrdU.gr_zrdU (IInstRUi.zriUI gaddr) gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks s' m' file f
         /\ match snd r with
            | Some e => E <> 0 -> rw_cells usegs m' E [C4 (gzw e)]
            | None => E <> 0 -> exists v, rw_cells usegs m' E [C4 v]
            end
         /\ match fst r with
            | None => a0' = Z_to_bv 64 0
            | Some bs => a0' = Z_to_bv 64 (errmsg_at gaddr f)
                         /\ bytes_at usegs m' (errmsg_at gaddr f) (gz_bytes (bs ++ [0]))
            end);
  (** the read handle: gzclose, gzread, gzerror *)
  up_gzclose_rd : forall (vs : list Z -> list gz_arg -> option (list Z)) (gf : nat)
    (f : option (gzst gptr GDS GISR)) (file : Z),
    api_okG f -> (forall g, f = Some g -> g_mode g = GZ_READ) ->
    gz_contract usegs gzio_pc_u MgU.GzH.GzStackTableMU.gzio_stack_of_mu gr_dblocks gr_iblocks genvW gframeW FGzclose f
      (gzclose (gr_opsMg vs) gf f) [] fst
      (fun _ s m _ a0 _ _ _ _ _ _ _ =>
         at_file usegs gaddr MgU.GzInst.GzZrdU.gr_zrdU (IInstRUi.zriUI gaddr) gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks f file s m a0
         /\ rd_okG rd_file f s)
      (fun r s' m' a0' => a0' = gzw (snd r) /\ - 2 ^ 63 <= snd r < 2 ^ 63
         /\ rd_afterG usegs gaddr MgU.GzInst.GzZrdU.gr_zrdU (IInstRUi.zriUI gaddr) gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks rd_file file
              (fst r) s' m'
         /\ (forall g, f = Some g -> g_mode g = GZ_READ -> fst r = None));
  up_gzread : forall (vs : list Z -> list gz_arg -> option (list Z)) (gf : nat),
    MgU.GzR.GzReadContractsGNr.gzread_stmtGN usegs (gr_opsMg vs) gf gzio_pc_u MgU.GzH.GzStackTableMU.gzio_stack_of_mu gaddr MgU.GzInst.GzZrdU.gr_zrdU (IInstRUi.zriUI gaddr) gr_d_tin
      gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks genvW gframeW gclientW rd_file;
  up_gzerror_r : forall (vs : list Z -> list gz_arg -> option (list Z)),
    gzerror_stmtH2_u (gr_opsMg vs) MgU.GzH.GzStackTableMU.gzio_stack_of_mu gaddr MgU.GzInst.GzZrdU.gr_zrdU (IInstRUi.zriUI gaddr) gr_d_tin gr_d_tout gr_i_tin
      gr_i_tout gr_dblocks gr_iblocks genvW gframeW (UGzLeaf.aclient gclientW) api_okG
}.

Arguments u6_prem : clear implicits.

(** gzwrite's E statement at MU (what the U4 walks take as [gwE_gzwrite_u]):        's MU E-walk
    [gzwrite_okE_u] at the instance, from the record's gz_write and frame laws and MU's env / alignment laws. *)
Lemma up_gzwrite_of {CE__ : Ceiling} {RN__ : RunRnd} (UP : u6_prem CE__ RN__) :
  forall (vs : list Z -> list gz_arg -> option (list Z)) (gf : nat),
    MgU.GzC2W.PGzwriteMgES.gzwrite_stmtE (gr_opsMg vs) gf (32 + MgU.GzH.GzStackTableMU.gzio_stack_of_mu FGz_write) gaddr MgU.GzInst.GzZrdU.gr_zrdU
      (IInstRUi.zriUI gaddr) gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks genvW gframeW wr_okE
      GzBridgesWE.wr_refusedW.
Proof.
  intros vs gf.
  refine (@MgU.GzC2W.PGzwriteMgEU.gzwrite_okE_u _ _ _ _ _ (gr_opsMg vs) _ _ gf MgU.GzH.GzStackTableMU.gzio_stack_of_mu _ gaddr
            MgU.GzInst.GzZrdU.gr_zrdU (IInstRUi.zriUI gaddr) gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks genvW gframeW gclientW wr_okE
            GzBridgesWE.wr_refusedW _ _ _ _ _ _ _ _ _ _ _ _).
  (* zlib 1.4: the walk also takes the keep laws, the fd's write permission across a call (wr_okE is True) and
     gz_error's second form *)
  all: first [ solve [intros; reflexivity] | exact gW_env_laws | exact gW_owned_align | exact (@up_zrd_frame _ _ UP)
             | exact (@up_zri_frame _ _ UP) | exact (@up_zrd_keep _ _ UP) | exact (@up_zri_keep _ _ UP)
             | exact (@up_gz_error2 _ _ UP vs) | exact (@up_gz_write _ _ UP vs gf) | lia
             | (intros c s s' m m' sp X fd _ _; exact I)
             | (apply Z.leb_le; vm_compute; reflexivity)
             | (intros f; apply Z.leb_le; destruct f; vm_compute; reflexivity) ].
Qed.

(** What U6's closed impl takes: the record at every ceiling (the entry's [ceiling_of_sp] picks one). *)
Definition U6_PREM : Prop := forall (CE__ : Ceiling) (RN__ : RunRnd), u6_prem CE__ RN__.
