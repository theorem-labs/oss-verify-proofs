(** * MgH.MgFc — minigzip S2 (       ): file_compress (0x16ab4) refines [mg_file_compress].
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-ubsan) *)

    The frame (1072 bytes below the entry sp0, sp2 = sp0 - 1072): junk at sp2, outfile[1024] at sp2 + 16, the saves
    s2 s1 s0 ra at sp0 - 32.  file = IN_NAME in rodata (STR_IN), mode in the caller's frame.  strlen(file) is 24, so
    the name check passes; snprintf writes OUT_NAME into outfile; neither is a model step.  Then fopen(file, "rb")
    (perror and -1 on NULL), gzopen(outfile, mode) (the "can't gzopen" line, fclose and -1 on NULL), gz_compress
    (MgGzc), unlink(file), 0.  The callees are MgCallees' / MgCallees2's shapes (Section hypotheses until their
    bridges land), S1's gzopen (GzOblMg's [grM_gzopen]) and GzBridgesTW's strlen. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac SysStep Mem Cells ZBridge Ceiling Frame ITreeLeaf MonadX.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad Prelim Stdio.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Layout.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Stdio_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMallocRep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMalloc_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzContractsE GzEnvLaws GzWrite
  GzLib GzClose.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzLeaf.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzP Require Import GzKeep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzStackTable.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzStW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzEnv.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzEnvW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzModelsRS.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzModelsRSW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzStdioMg GzOpenMg GzOblMg GzOblMgE GzErrMgE.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzP Require GzLibPS.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require Import GzReadContractsG GzWriteApiE.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require F_fwritex.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import FileCells.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import Fdopen.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgEnvKit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgCallees.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgCallees2.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgFrame.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgStep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgGzLeaf.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgGzu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgGzc.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Gz Require Import GzPcU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require Import PLeafGE2.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import PLeafGE2S.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzC2W Require PGzwriteMgES.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require IInstRUi.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require UGzLeaf.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require GzZrdU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzH Require GzStackTableMU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require GzBridgesWE.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(** What file_compress may change of its caller's kept memory: stderr's FILE, the open-file list head, errno. *)
Definition FC_X0 : list (Z * Z) := MG_STDERR_IV ++ OFL_IV ++ ERRNO_IV.

(** IN_NAME and the literals in rodata. *)
Lemma ro_str_in : ro_str STR_IN IN_NAME.
Proof.
  split; [apply ro_chk_ok; vm_compute; reflexivity|].
  unfold IN_NAME. cbn. repeat constructor; lia.
Qed.

(** The four rodata bytes after IN_NAME's NUL ("w" and its NUL, "in" of "incompatible version"). *)
Lemma ro_slack_in : ro_slack STR_IN IN_NAME.
Proof.
  exists (map (Z_to_bv 8) [119; 0; 105; 110]). split; [apply ro_chk_ok; vm_compute; reflexivity|].
  split; [vm_compute; discriminate|]. split; vm_compute; discriminate.
Qed.

Lemma ro_str_dotgz : ro_str STR_DOTGZ (str ".gz").
Proof. split; [apply ro_chk_ok; vm_compute; reflexivity| cbn; repeat constructor; lia]. Qed.

(** The rodata bytes after ".gz"'s NUL up to the 8-byte boundary. *)
(* zlib 1.4 (      , 2026-11-12): the 1.4 image has ".gz" at another alignment (1.3.1: one byte to the boundary,
   "%" of "%s" at FMT_S), so the slack is read off the image ([MgGzu.rom_take], as MgBridges2's mode strings):
   7 bytes cover any alignment.  The statement is unchanged. *)
Lemma ro_slack_dotgz : ro_slack STR_DOTGZ (str ".gz").
Proof.
  exists (rom_take (STR_DOTGZ + zlen (str ".gz") + 1) 7). split; [apply ro_chk_ok; vm_compute; reflexivity|].
  split; [vm_compute; discriminate|]. split; vm_compute; discriminate.
Qed.

Lemma out_name_eq : IN_NAME ++ str ".gz" = OUT_NAME.
Proof. reflexivity. Qed.

Lemma out_name_bytes : Forall (fun c => 0 < c < 256) OUT_NAME.
Proof. unfold OUT_NAME. cbn. repeat constructor; lia. Qed.

Section Fc.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
(** U4: musl strlen's callee contract at MU (as MgFu's), gzopen's at MU (GzOblMg's grM_gzopen at [usegs] /
    [gzio_pc_u]; U2's), and MgGzc's write-side hypotheses, passed on. *)
Hypothesis br_strlenW_u : forall cstk : gz_callee -> Z, MgU.GzP.GzLibPS.strlen_cspec cstk gaddr genvW gframeW.
Hypothesis grM_gzopen_u : forall vs : list Z -> list gz_arg -> option (list Z),
  gzopen_stmt usegs (gr_opsMg vs) gzio_pc_u MgU.GzH.GzStackTableMU.gzio_stack_of_mu gaddr MgU.GzInst.GzZrdU.gr_zrdU (IInstRUi.zriUI gaddr) gr_d_tin gr_d_tout
    gr_i_tin gr_i_tout gr_dblocks gr_iblocks genvW gframeW.
(** U4: the gz handle's representation keeps under unchanged memory, at MU.  The plain proofs (DInstance.zrdf_keep,
    IInstRSi.zriPI_keep) are stated at the plain image; their MU forms come with U2 / U6's instance. *)
Hypothesis grW_zrd_keep_law : zrd_keep_law usegs gaddr MgU.GzInst.GzZrdU.gr_zrdU gr_dblocks.
Hypothesis grW_zri_keep_law : zri_keep_law usegs gaddr (IInstRUi.zriUI gaddr) gr_iblocks.
(** U4: the write handle's callees at MU, as Section hypotheses (the plain GzOblMgE / GzErrMgE2 instances are
    stated at [psegs] / MP's pcs).  gzwrite's is the E statement at [gzwrite_pc_u] (MgU/GzC2W/PGzwriteMgES; its MU
    walk from gz_write's contract is owed); gzclose's and gzerror's are U2's (group (B) code).  The E handle's keep
    law (GzOblMgE's grE_zrdE_keep, at [psegs]) likewise. *)
Hypothesis grE_zrdE_keep : zrd_keep_law usegs gaddr MgU.GzInst.GzZrdU.gr_zrdEU gr_dblocks.
Hypothesis gwE_gzwrite_u : forall (vs : list Z -> list gz_arg -> option (list Z)) (gf : nat),
  (*        2026-11-12 (zlib 1.4, as MgU/MgH/MgGzc): gzwrite's frame is 32 bytes; the E statement takes     's
     refusal predicate, the instance's [GzBridgesWE.wr_refusedW] *)
  MgU.GzC2W.PGzwriteMgES.gzwrite_stmtE (gr_opsMg vs) gf (32 + MgU.GzH.GzStackTableMU.gzio_stack_of_mu FGz_write) gaddr MgU.GzInst.GzZrdU.gr_zrdU
    (IInstRUi.zriUI gaddr) gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks genvW gframeW wr_okE
    GzBridgesWE.wr_refusedW.
Hypothesis gwE_gzclose_wr_u : forall (vs : list Z -> list gz_arg -> option (list Z)) (gf : nat)
  (f : option (gzst gptr GDS GISR)) (file : Z),
  gz_room f 0 -> (forall g, f = Some g -> g_mode g = GZ_WRITE) ->
  gz_contract usegs gzio_pc_u MgU.GzH.GzStackTableMU.gzio_stack_of_mu gr_dblocks gr_iblocks genvW gframeW FGzclose f
    (gzclose (gr_opsMg vs) gf f) [] fst
    (fun _ s m _ a0 _ _ _ _ _ _ _ =>
       wclose_ok0 usegs gaddr MgU.GzInst.GzZrdU.gr_zrdU (IInstRUi.zriUI gaddr) gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks s m file f
       /\ a0 = Z_to_bv 64 file /\ wr_okf wr_okE s f)
    (fun r s' m' a0' =>
       res_file usegs gaddr MgU.GzInst.GzZrdU.gr_zrdU (IInstRUi.zriUI gaddr) gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks file r s' m' a0'
       /\ - 2 ^ 63 <= snd r < 2 ^ 63 /\ fst r = None).
Hypothesis grE_gzerror2_u : forall (vs : list Z -> list gz_arg -> option (list Z)),
  gzerror_stmtH2_u (gr_opsMg vs) MgU.GzH.GzStackTableMU.gzio_stack_of_mu gaddr MgU.GzInst.GzZrdU.gr_zrdU (IInstRUi.zriUI gaddr) gr_d_tin gr_d_tout gr_i_tin
    gr_i_tout gr_dblocks gr_iblocks genvW gframeW (UGzLeaf.aclient gclientW) src_okf.
Hypothesis gwE_gzerror2_u : forall (vs : list Z -> list gz_arg -> option (list Z))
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
          end).
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Variable strerror : Z -> list Z.
Variable rf : mem -> mfile -> Prop.
Variable errno_is : mem -> Z -> Prop.
Variables stk_fprintf stk_fread stk_ferror stk_fclose_r stk_snprintf stk_fopen stk_perror stk_unlink : Z.
Hypothesis HER : mgc_errorS stk_fprintf.
Hypothesis HFR : mgc_fread rf stk_fread.
Hypothesis HFE : mgc_ferror rf stk_ferror.
Hypothesis HFC : mgc_fclose_r rf stk_fclose_r.
Hypothesis rf_agree : forall m m' f,
  rf m f -> agree_on m m' (RATP - 168) 4 -> agree_on m m' (mf_addr f) FILE_BLOCK -> rf m' f.
Hypothesis HSN : mgc_snprintf_ss stk_snprintf.
Hypothesis HFO : mgc_fopen_r rf errno_is stk_fopen.
Hypothesis HPE : mgc_perror errno_is strerror stk_perror.
Hypothesis HCG : mgc_cant_gzopen stk_fprintf.
Hypothesis HUL : mgc_unlink stk_unlink.

Local Notation gops := (gr_opsMg vsnprintf).
Local Notation G := (gzst gptr GDS GISR).
Local Notation stack_of := MgU.GzH.GzStackTableMU.gzio_stack_of_mu.
Local Notation owned' := (owned gr_dblocks gr_iblocks).
Local Notation wpre' := (wpre usegs gaddr MgU.GzInst.GzZrdU.gr_zrdU (IInstRUi.zriUI gaddr) gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks).

(** MgGzc's named msg_short hypothesis (       , route (a')). *)
Hypothesis HMSw : forall (s : GSt) (m : mem) (file : Z) (g : G), wpre' s m file (Some g) -> g_mode g = GZ_WRITE -> msg_okZ g.

(** The stack file_compress's callees need below sp2. *)
Definition fc_room (lo sp2 : Z) : Prop :=
  lo <= sp2 - gr_csMg CStrlen /\ lo <= sp2 - stk_snprintf /\ lo <= sp2 - stk_fopen /\ lo <= sp2 - stk_perror
  /\ lo <= sp2 - stk_fprintf /\ lo <= sp2 - stk_fclose_r /\ lo <= sp2 - stk_unlink /\ lo <= sp2 - stack_of FGzopen
  /\ gzc_room stk_fprintf stk_fread stk_ferror stk_fclose_r lo (sp2 - 16448) /\ lo <= sp2.

(** The frame's cells but outfile: junk, the four saves (s2 s1 s0 ra at entry). *)
Definition fc_cells (m : mem) (sp2 : Z) (r2 r1 r0 rr : word) : Prop :=
  (exists j : list byte, rw_cells usegs m sp2 [CB 16 j]) /\ rw_cells usegs m (sp2 + 1040) [C8 r2; C8 r1; C8 r0; C8 rr].

(** file_compress's return: the three saves back, sp back, nothing owned, the open-file list empty, stderr as perror
    needs it, the result in a0. *)
Definition fc_post (c : gcl) (si : GSt) (mi : mem) (sp0 lo : Z) (ra gp tp r0 r1 r2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    : Z -> GSt -> machine_state -> Prop :=
  gz_post usegs genvW gframeW ra (wz sp0) gp tp r0 r1 r2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c si mi lo FC_X0 []
    (fun _ => []) (fun r s' m' a0' => a0' = wz r /\ (r = 0 \/ r = -1) /\ ofl_cells m' 0 /\ stderr_wfileE m').

(** The frame's cells are free stack. *)
Lemma fc_cells_stk : forall m sp2 r2 r1 r0 rr,
  fc_cells m sp2 r2 r1 r0 rr -> (exists jb, rw_cells usegs m (sp2 + 16) [CB 1024 jb]) -> stk usegs m sp2 (sp2 + 1072).
Proof.
  intros m sp2 r2 r1 r0 rr ((j & Hj) & Hsv) (jb & Hb).
  pose proof (stk_of_rw_cells usegs _ _ _ Hj) as S1. pose proof (stk_of_rw_cells usegs _ _ _ Hb) as S2.
  pose proof (stk_of_rw_cells usegs _ _ _ Hsv) as S3.
  cbn [cells_size csize Nat.add] in S1, S2, S3.
  lazymatch type of S1 with stk _ _ _ ?h => replace h with (sp2 + 16) in S1 by lia end.
  lazymatch type of S2 with stk _ _ _ ?h => replace h with (sp2 + 1040) in S2 by lia end.
  lazymatch type of S3 with stk _ _ _ ?h => replace h with (sp2 + 1072) in S3 by lia end.
  pose proof (stk_merge usegs m _ _ _ S1 S2 ltac:(destruct S1 as (A & B & _); destruct S2 as (C & D & _); lia)) as S12.
  exact (stk_merge usegs m _ _ _ S12 S3 ltac:(destruct S12 as (A & B & _); destruct S3 as (C & D & _); lia)).
Qed.

(** The epilogue at 0x16b40: the four loads, sp back by 1072, ret; the result already in a0. *)
Lemma fc_epi : forall (c : gcl) (si s : GSt) (mi m : mem) (sp0 lo : Z) (O0 : list (gptr * Z)) (r : Z)
    (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (r2 r1 r0 rr : word) (F : bvmap 5 word) (fc : bv 32),
  (r = 0 \/ r = -1) ->
  fc_room lo (sp0 - 1072) -> sp0 <= cl_B c -> genvW c si mi O0 (wz sp0) tp lo ->
  genvW c s m [] (wz (sp0 - 1072)) tp lo -> ofl_cells m 0 -> stderr_wfileE m -> gframeW c si s mi m (wz sp0) FC_X0 ->
  fc_cells m (sp0 - 1072) r2 r1 r0 rr -> (exists jb, rw_cells usegs m (sp0 - 1072 + 16) [CB 1024 jb]) -> frm0 fc ->
  evt usegs (fc_post c si mi sp0 lo rr gp tp r0 r1 r2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r s)
    (MS (mkR ra (wz (sp0 - 1072)) gp tp t0 t1 t2 s0 s1 (wz r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6) F (wz (symaddr (Symbols.Ubsan.s_file_compress + 0x8c)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros c si s mi m sp0 lo O0 r ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
    t6 r2 r1 r0 rr F fc Hr Hroom HB Henv0 Henv Hofl Herr Hfrm Hcells Hbuf Hfc.
  pose proof gW_env_laws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono
                             & Labove & Lcsep & Lcw).
  pose proof (fc_cells_stk _ _ _ _ _ _ Hcells Hbuf) as Hstk.
  destruct Hcells as (Hj & Hsv).
  destruct Hroom as (Hr1 & Hr2 & Hr3 & Hr4 & Hr5 & Hr6 & Hr7 & Hr8 & Hr9 & Hr10).
  destruct (genvW_nums _ _ _ _ _ _ _ Henv) as (NGT & NAC & NLO & NB & NB62 & N47 & NTP).
  unfold GLOBALS_TOP in NGT. rewrite unsigned_lit in NLO, NB, N47 by lia.
  do 6 zstep.
  replace (sp0 - 1072 + 1072) with sp0 by lia.
  replace (sp0 - 1072 + 1072) with sp0 in Hstk by lia.
  apply evt_done. unfold fc_post, gz_post.
  do 18 eexists. split; [reflexivity|]. split; [exact Hfc|]. split.
  - apply (Lpop c s m [] (wz sp0) (wz (sp0 - 1072)) tp lo si mi O0 Henv Henv0);
      rewrite ?unsigned_lit by lia; [lia| exact Hstk].
  - split; [exact Hfrm|]. split; [apply keeps_nil|]. split; [reflexivity|]. split; [exact Hr|]. split; assumption.
Qed.

(** The failure return at 0x16bac: a0 = -1, then the epilogue. *)
Lemma fc_ret : forall (c : gcl) (si s : GSt) (mi m : mem) (sp0 lo : Z) (O0 : list (gptr * Z))
    (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (r2 r1 r0 rr : word) (F : bvmap 5 word) (fc : bv 32),
  fc_room lo (sp0 - 1072) -> sp0 <= cl_B c -> genvW c si mi O0 (wz sp0) tp lo ->
  genvW c s m [] (wz (sp0 - 1072)) tp lo -> ofl_cells m 0 -> stderr_wfileE m -> gframeW c si s mi m (wz sp0) FC_X0 ->
  fc_cells m (sp0 - 1072) r2 r1 r0 rr -> (exists jb, rw_cells usegs m (sp0 - 1072 + 16) [CB 1024 jb]) -> frm0 fc ->
  evt usegs (fc_post c si mi sp0 lo rr gp tp r0 r1 r2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (-1) s)
    (MS (mkR ra (wz (sp0 - 1072)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6) F (wz (symaddr (Symbols.Ubsan.s_file_compress + 0xf8)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros c si s mi m sp0 lo O0 ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
    t5 t6 r2 r1 r0 rr F fc Hroom HB Henv0 Henv Hofl Herr Hfrm Hcells Hbuf Hfc.
  do 2 zstep.
  apply (fc_epi c si s mi m sp0 lo O0 (-1)); try assumption. right; reflexivity.
Qed.

(** perror(file) at 0x16b78 (fopen gave NULL with errno [e]), then (j 0x16bac) -1. *)
Lemma fc_perror : forall (e : Z) (c : gcl) (si s : GSt) (mi m : mem) (sp0 lo : Z) (O0 : list (gptr * Z))
    (ra gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (r2 r1 r0 rr : word) (F : bvmap 5 word) (fc : bv 32),
  sp0 mod 16 = 0 -> fc_room lo (sp0 - 1072) -> sp0 <= cl_B c -> genvW c si mi O0 (wz sp0) tp lo ->
  genvW c s m [] (wz (sp0 - 1072)) tp lo -> ofl_cells m 0 -> stderr_wfileE m -> errno_is m e ->
  gframeW c si s mi m (wz sp0) FC_X0 ->
  fc_cells m (sp0 - 1072) r2 r1 r0 rr -> (exists jb, rw_cells usegs m (sp0 - 1072 + 16) [CB 1024 jb]) -> frm0 fc ->
  implM usegs (mbind (mg_perror strerror IN_NAME e) (fun _ => mret (-1))) s
    (fc_post c si mi sp0 lo rr gp tp r0 r1 r2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
    (MS (mkR ra (wz (sp0 - 1072)) gp tp t0 t1 t2 (wz STR_IN) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
             s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Ubsan.s_file_compress + 0xc4)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros e c si s mi m sp0 lo O0 ra gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
    t5 t6 r2 r1 r0 rr F fc Hsp Hroom HB Henv0 Henv Hofl Herr Hen Hfrm Hcells Hbuf Hfc.
  pose proof gW_env_laws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono
                             & Labove & Lcsep & Lcw).
  pose proof Hroom as (Hr1 & Hr2 & Hr3 & Hr4 & Hr5 & Hr6 & Hr7 & Hr8 & Hr9 & Hr10).
  destruct (genvW_nums _ _ _ _ _ _ _ Henv) as (NGT & NAC & NLO & NB & NB62 & N47 & NTP).
  unfold GLOBALS_TOP in NGT. rewrite unsigned_lit in NLO, NB, N47 by lia.
  unfold implM. apply impl_from_evt.
  zstep. zstep. ileave.
  eapply implM_bind.
  { pose proof (HPE IN_NAME STR_IN e s ltac:(vm_compute; reflexivity)) as HR. unfold call_contract in HR.
    eapply HR.
    - exact Henv.
    - split; [reflexivity|]. split; [exact Herr|]. split; [exact Hen|]. split; [exact ro_str_in|].
      split; [exact ro_slack_in| reflexivity].
    - rewrite unsigned_lit by lia. lia.
    - rewrite unsigned_lit by lia. replace (sp0 - 1072) with (sp0 + (-67) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    - exact Hfc. }
  intros [] s' ms' Hpost.
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc'
                     & m' & Ems & Hfc' & Henv' & Hfr & Hkp & Herr').
  subst ms'.
  replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_file_compress + 0xcc)%Z))) with (wz (symaddr (Symbols.Ubsan.s_file_compress + 0xcc)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  (* the world after perror *)
  assert (Hst : forall a, sp0 - 1072 <= a -> outside MG_STDERR_IV a)
    by (intros a Ha; unfold MG_STDERR_IV; cbn [outside]; split; [lia| exact I]).
  assert (Hofl' : ofl_cells m' 0).
  { apply (ofl_cells_agree m m' _ Hofl). apply (agree_gframeW _ _ _ m m' _ _ _ _ Hfr); [unfold OFL_LOCK; lia| unfold OFL_LOCK; lia|].
    intros a Ha. split; [exact (gkept_ofl c _ a Ha)|]. unfold MG_STDERR_IV, OFL_LOCK in *. cbn [outside]. split; [lia| exact I]. }
  assert (Hfr0 : gframeW c s s' m m' (wz sp0) FC_X0).
  { apply (gframeW_upE c s m [] (wz (sp0 - 1072)) tp lo s s' m m' (wz sp0) (wz (sp0 - 1072)) MG_STDERR_IV FC_X0);
      [exact Henv | exact Hfr | rewrite !unsigned_lit by lia; lia |].
    intros x Hx _. unfold FC_X0, MG_STDERR_IV, OFL_IV, ERRNO_IV in *. cbn [outside app] in *. tauto. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfrm Hfr0) as Hfrm'.
  assert (Hcells' : fc_cells m' (sp0 - 1072) r2 r1 r0 rr).
  { destruct Hcells as (Hj & Hsv). split.
    - destruct Hj as [j Hj]. exists j. apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr Hj); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. apply Hst. lia.
    - apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr Hsv); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. apply Hst. lia. }
  assert (Hbuf' : exists jb, rw_cells usegs m' (sp0 - 1072 + 16) [CB 1024 jb]).
  { destruct Hbuf as [jb Hb]. exists jb. apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr Hb); [rewrite unsigned_lit by lia; lia|].
    intros a Ha. apply Hst. lia. }
  (* j 0x16bac, the model's -1 *)
  apply implM_ret. zstep.
  apply (fc_ret c si s' mi m' sp0 lo O0); assumption.
Qed.

(** The "can't gzopen" line at 0x16b84 (gzopen gave NULL), fclose(in), then -1. *)
Lemma fc_cant : forall (fin : mfile) (c : gcl) (si s : GSt) (mi m : mem) (sp0 lo : Z) (O0 : list (gptr * Z))
    (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (r2 r1 r0 rr : word) (F : bvmap 5 word) (fc : bv 32) (j : list byte),
  mf_wr fin = false -> 3 <= mf_fd fin < 2 ^ 31 -> rblock_range (mf_addr fin) FILE_BLOCK ->
  sp0 mod 16 = 0 -> fc_room lo (sp0 - 1072) -> sp0 <= cl_B c -> genvW c si mi O0 (wz sp0) tp lo ->
  genvW c s m (mf_blk fin) (wz (sp0 - 1072)) tp lo -> rf m fin -> ofl_cells m (mf_addr fin) -> stderr_wfileE m ->
  gframeW c si s mi m (wz sp0) FC_X0 -> fc_cells m (sp0 - 1072) r2 r1 r0 rr ->
  rw_cells usegs m (sp0 - 1072 + 16)
    [CB (length (IN_NAME ++ str ".gz" ++ [0])) (to_bytes (IN_NAME ++ str ".gz" ++ [0]));
     CB (1024 - length (IN_NAME ++ str ".gz" ++ [0])) j] -> frm0 fc ->
  implM usegs (mbind (stderr_fprintf (pieces_cant_gzopen OUT_NAME)) (fun _ => mbind (mg_fclose fin) (fun _ => mret (-1))))
    s (fc_post c si mi sp0 lo rr gp tp r0 r1 r2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
    (MS (mkR ra (wz (sp0 - 1072)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz (mf_addr fin)) s3 s4 s5 s6 s7 s8 s9
             s10 s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Ubsan.s_file_compress + 0xd0)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros fin c si s mi m sp0 lo O0 ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
    t5 t6 r2 r1 r0 rr F fc j Hwr Hfd Hrb Hsp Hroom HB Henv0 Henv Hrf Hofl Herr Hfrm Hcells Hname Hfc.
  pose proof gW_env_laws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono
                             & Labove & Lcsep & Lcw).
  pose proof Hroom as (Hr1 & Hr2 & Hr3 & Hr4 & Hr5 & Hr6 & Hr7 & Hr8 & Hr9 & Hr10).
  destruct (genvW_nums _ _ _ _ _ _ _ Henv) as (NGT & NAC & NLO & NB & NB62 & N47 & NTP).
  unfold GLOBALS_TOP in NGT. rewrite unsigned_lit in NLO, NB, N47 by lia.
  destruct (genvW_blk _ _ _ _ _ _ _ (mf_ptr fin) FILE_BLOCK Henv ltac:(left; reflexivity)) as (HF0 & _ & HFlo).
  change (gaddr (mf_ptr fin)) with (mf_addr fin) in HF0, HFlo. unfold FILE_BLOCK in HFlo.
  pose proof (genvW_relro _ _ _ _ _ _ _ Henv) as Hrelro.
  pose proof (got_stderr_read m Hrelro) as HG1. pose proof (stderr_var_read m Hrelro) as HG2.
  assert (Hnb : exists sl, bytes_at usegs m (sp0 - 1072 + 16) (to_bytes (OUT_NAME ++ [0]) ++ sl)
                           /\ (7 <= length sl)%nat).
  { destruct Hname as [[Hwf Hb] _]. exists j. cbn [cells_wf cell_wf] in Hwf. destruct Hwf as (_ & Hj & _).
    cbn [cells_bytes cbytes] in Hb. rewrite app_nil_r in Hb. split; [exact Hb|].
    rewrite Hj. apply Nat.leb_le. vm_compute. reflexivity. }
  (* fprintf(stderr, "%s: can't gzopen %s\n", prog, outfile) *)
  unfold implM. apply impl_from_evt.
  do 8 zstep. ileave.
  eapply implM_bind.
  { pose proof (HCG OUT_NAME (sp0 - 1072 + 16) s ltac:(vm_compute; reflexivity)) as HR. unfold call_contract in HR.
    eapply HR.
    - apply genvW_split. rewrite app_nil_l. exact Henv.
    - split; [reflexivity|]. split; [exact (stderr_wfileE_wfile _ Herr)|]. split; [reflexivity|].
      split; [reflexivity|]. split; [reflexivity|]. split; [exact out_name_bytes|].
      split; [left; split; [rewrite unsigned_lit by lia; lia| exact Hnb]| reflexivity].
    - rewrite unsigned_lit by lia. lia.
    - rewrite unsigned_lit by lia. replace (sp0 - 1072) with (sp0 + (-67) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    - exact Hfc. }
  intros [] s' ms' Hpost.
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc'
                     & m' & Ems & Hfc' & Henv' & Hfr & Hkp & Herr').
  subst ms'.
  replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_file_compress + 0xf0)%Z))) with (wz (symaddr (Symbols.Ubsan.s_file_compress + 0xf0)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  apply genvW_split in Henv'. rewrite app_nil_l in Henv'.
  pose proof (gframeW_add _ _ _ _ _ _ _ _ Hfr) as Hfr1.
  assert (Hst : forall a, sp0 - 1072 <= a -> outside MG_STDERR_IV a)
    by (intros a Ha; unfold MG_STDERR_IV; cbn [outside]; split; [lia| exact I]).
  assert (Hrf' : rf m' fin).
  { apply (rf_agree m m' fin Hrf).
    { apply (tid_agree_after _ _ _ m m' _ _ Hfr1). exact tid_out_stderr. }
    apply (agree_gframeW _ _ _ m m' _ _ _ _ Hfr); [lia | unfold FILE_BLOCK; lia|].
    intros a Ha. split.
    - apply (gkept_add (mf_blk fin) c _ (mf_ptr fin) FILE_BLOCK a); [left; reflexivity| exact Ha].
    - unfold FILE_BLOCK in Ha. unfold MG_STDERR_IV. cbn [outside].
      pose proof (genvW_blk_img _ _ _ _ _ _ _ (mf_ptr fin) FILE_BLOCK Henv ltac:(left; reflexivity)) as HFimg.
      change (gaddr (mf_ptr fin)) with (mf_addr fin) in HFimg. unfold FILE_BLOCK in HFimg.
      split; [lia| exact I]. }
  assert (Hofl' : ofl_cells m' (mf_addr fin)).
  { apply (ofl_cells_agree m m' _ Hofl). apply (agree_gframeW _ _ _ m m' _ _ _ _ Hfr1); [unfold OFL_LOCK; lia| unfold OFL_LOCK; lia|].
    intros a Ha. split; [exact (gkept_ofl c _ a Ha)|]. unfold MG_STDERR_IV, OFL_LOCK in *. cbn [outside]. split; [lia| exact I]. }
  assert (Hfr0 : gframeW c s s' m m' (wz sp0) FC_X0).
  { apply (gframeW_upE c s m (mf_blk fin) (wz (sp0 - 1072)) tp lo s s' m m' (wz sp0) (wz (sp0 - 1072)) MG_STDERR_IV FC_X0);
      [exact Henv | exact Hfr1 | rewrite !unsigned_lit by lia; lia |].
    intros x Hx _. unfold FC_X0, MG_STDERR_IV, OFL_IV, ERRNO_IV in *. cbn [outside app] in *. tauto. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfrm Hfr0) as Hfrm'.
  assert (Hcells' : fc_cells m' (sp0 - 1072) r2 r1 r0 rr).
  { destruct Hcells as (Hj & Hsv). split.
    - destruct Hj as [j0 Hj]. exists j0. apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr1 Hj); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. apply Hst. lia.
    - apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr1 Hsv); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. apply Hst. lia. }
  assert (Hbuf' : exists jb, rw_cells usegs m' (sp0 - 1072 + 16) [CB 1024 jb]).
  { pose proof Hname as Hn. apply cb2_one in Hn.
    assert (E : Nat.add (length (IN_NAME ++ str ".gz" ++ [0])) (Nat.sub 1024%nat (length (IN_NAME ++ str ".gz" ++ [0])))
                = 1024%nat) by (vm_compute; reflexivity).
    rewrite E in Hn. eexists. apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr1 Hn); [rewrite unsigned_lit by lia; lia|].
    intros a Ha. apply Hst. lia. }
  (* fclose(in) *)
  unfold implM. apply impl_from_evt.
  zstep. zstep. ileave.
  eapply implM_bind.
  { pose proof (HFC fin s' Hwr Hfd) as HR. unfold call_contract in HR. eapply HR.
    - exact Henv'.
    - split; [reflexivity|]. split; [exact Hrf'|]. split; [exact Hrb|]. split; [exact Hofl'| reflexivity].
    - rewrite unsigned_lit by lia. lia.
    - rewrite unsigned_lit by lia. replace (sp0 - 1072) with (sp0 + (-67) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    - exact Hfc'. }
  intros r s'' ms'' Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F'' & fc''
                     & m'' & Ems & Hfc'' & Henv'' & Hfr' & Hkp' & (Ha0 & Hr01 & Hofl'' & Hrk)).
  subst ms'' e0.
  replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_file_compress + 0xf8)%Z))) with (wz (symaddr (Symbols.Ubsan.s_file_compress + 0xf8)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  assert (Hst' : forall a, sp0 - 1072 <= a -> outside OFL_IV a)
    by (intros a Ha; unfold OFL_IV; cbn [outside]; unfold OFL_HEAD; split; [lia| exact I]).
  assert (Herr'' : stderr_wfileE m'').
  { apply (stderr_wfileE_agree m' m'' Herr'). apply (agree_gframeW _ _ _ m' m'' _ _ _ _ Hfr'); [lia| lia|].
    intros a Ha. split; [exact (gkept_stderr c _ a Ha)|]. unfold OFL_IV. cbn [outside]. unfold OFL_HEAD. split; [lia| exact I]. }
  assert (Hfr0' : gframeW c s' s'' m' m'' (wz sp0) FC_X0).
  { apply (gframeW_upE c s' m' (mf_blk fin) (wz (sp0 - 1072)) tp lo s' s'' m' m'' (wz sp0) (wz (sp0 - 1072)) OFL_IV FC_X0);
      [exact Henv' | exact Hfr' | rewrite !unsigned_lit by lia; lia |].
    intros x Hx _. unfold FC_X0, MG_STDERR_IV, OFL_IV, ERRNO_IV in *. cbn [outside app] in *. tauto. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfrm' Hfr0') as Hfrm''.
  assert (Hcells'' : fc_cells m'' (sp0 - 1072) r2 r1 r0 rr).
  { destruct Hcells' as (Hj & Hsv). split.
    - destruct Hj as [j0 Hj]. exists j0. apply (rw_cells_after _ _ _ m' m'' _ _ _ _ Hfr' Hj); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. apply Hst'. lia.
    - apply (rw_cells_after _ _ _ m' m'' _ _ _ _ Hfr' Hsv); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. apply Hst'. lia. }
  assert (Hbuf'' : exists jb, rw_cells usegs m'' (sp0 - 1072 + 16) [CB 1024 jb]).
  { destruct Hbuf' as [jb Hb]. exists jb. apply (rw_cells_after _ _ _ m' m'' _ _ _ _ Hfr' Hb); [rewrite unsigned_lit by lia; lia|].
    intros a Ha. apply Hst'. lia. }
  (* li a0,-1, the epilogue; the model's -1 *)
  apply implM_ret.
  apply (fc_ret c si s'' mi m'' sp0 lo O0); assumption.
Qed.

(** gz_compress(in, out) at 0x16b28 (gzopen gave a write handle), unlink(file), then 0. *)
Lemma fc_main : forall (fuel : nat) (fin : mfile) (g : G) (file : Z) (c : gcl) (si s : GSt) (mi m : mem) (sp0 lo : Z)
    (O0 : list (gptr * Z))
    (ra gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (r2 r1 r0 rr : word) (F : bvmap 5 word) (fc : bv 32),
  mf_wr fin = false -> 3 <= mf_fd fin < 2 ^ 31 -> rblock_range (mf_addr fin) FILE_BLOCK ->
  16384 * Z.of_nat fuel <= POS_MAX -> gz_room (Some g) (16384 * Z.of_nat fuel) ->
  wpre' s m file (Some g) -> g_mode g = GZ_WRITE ->
  sp0 mod 16 = 0 -> fc_room lo (sp0 - 1072) -> sp0 <= cl_B c -> genvW c si mi O0 (wz sp0) tp lo ->
  genvW c s m (owned' (Some g) ++ mf_blk fin) (wz (sp0 - 1072)) tp lo -> rf m fin ->
  Forall (fun x => 0 <= x < 256) (mf_buf fin) -> ofl_cells m (mf_addr fin) -> stderr_wfileE m ->
  gframeW c si s mi m (wz sp0) FC_X0 -> fc_cells m (sp0 - 1072) r2 r1 r0 rr ->
  (exists jb, rw_cells usegs m (sp0 - 1072 + 16) [CB 1024 jb]) -> frm0 fc ->
  implM usegs (mbind (mg_gz_compress gops gfuel fuel fin (Some g)) (fun _ => mbind (mg_unlink IN_NAME) (fun _ => mret 0)))
    s (fc_post c si mi sp0 lo rr gp tp r0 r1 r2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
    (MS (mkR ra (wz (sp0 - 1072)) gp tp t0 t1 t2 (wz STR_IN) s1 (wz file) a1 a2 a3 a4 a5 a6 a7 (wz (mf_addr fin)) s3 s4
             s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Ubsan.s_file_compress + 0x74)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros fuel fin g file c si s mi m sp0 lo O0 ra gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 r2 r1 r0 rr F fc Hwr Hfd Hrb Hpm Hgr Hwp Hmd Hsp Hroom HB Henv0 Henv Hrf Hbyt Hofl Herr Hfrm Hcells
    Hbuf Hfc.
  pose proof gW_env_laws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono
                             & Labove & Lcsep & Lcw).
  pose proof Hroom as (Hr1 & Hr2 & Hr3 & Hr4 & Hr5 & Hr6 & Hr7 & Hr8 & Hr9 & Hr10).
  destruct (genvW_nums _ _ _ _ _ _ _ Henv) as (NGT & NAC & NLO & NB & NB62 & N47 & NTP).
  unfold GLOBALS_TOP in NGT. rewrite unsigned_lit in NLO, NB, N47 by lia.
  (* mv a1,a0; mv a0,s2; gz_compress(in, out) *)
  unfold implM. apply impl_from_evt.
  do 3 zstep. ileave.
  eapply implM_bind.
  { eapply (gzc_ok grW_zrd_keep_law grW_zri_keep_law grE_zrdE_keep gwE_gzwrite_u
              gwE_gzclose_wr_u grE_gzerror2_u gwE_gzerror2_u vsnprintf gfuel stk_fprintf rf stk_fread stk_ferror stk_fclose_r HER HFR HFE HFC rf_agree HMSw fuel fin
              (Some g) file);
      [ exact Henv | rewrite unsigned_lit by lia; exact Hr9
      | rewrite unsigned_lit by lia; replace (sp0 - 1072) with (sp0 + (-67) * 16) by lia; rewrite Z.mod_add by lia;
        exact Hsp
      | exact Hfc | exact Hwr | exact Hfd | exact Hrb | exact Hpm | exact Hgr | exact Hwp
      | intros g0 E; injection E as <-; exact Hmd | discriminate | exact Hrf | exact Hbyt | exact Hofl | exact Herr
      | reflexivity | reflexivity ]. }
  intros [] s' ms' Hpost.
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc'
                     & m' & Ems & Hfc' & Henv' & Hfr & Hkp & (Hofl' & Herr')).
  subst ms'.
  rewrite (unsigned_lit (sp0 - 1072)) in Henv', Hfr |- * by lia.
  replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_file_compress + 0x80)%Z))) with (wz (symaddr (Symbols.Ubsan.s_file_compress + 0x80)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  (* the world after gz_compress *)
  assert (Hst : forall a, sp0 - 1072 <= a -> outside GZU_X0 a)
    by (intros a Ha; unfold GZU_X0, MG_STDERR_IV, OFL_HEAD; cbn [outside app]; split; [lia| split; [lia| exact I]]).
  assert (Hfr0 : gframeW c s s' m m' (wz sp0) FC_X0).
  { apply (gframeW_upE c s m (owned' (Some g) ++ mf_blk fin) (wz (sp0 - 1072)) tp lo s s' m m' (wz sp0) (wz (sp0 - 1072))
             GZU_X0 FC_X0); [exact Henv | exact Hfr | rewrite !unsigned_lit by lia; lia |].
    intros x Hx _. unfold FC_X0, GZU_X0, MG_STDERR_IV, OFL_IV, ERRNO_IV in *. cbn [outside app] in *. tauto. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfrm Hfr0) as Hfrm'.
  assert (Hcells' : fc_cells m' (sp0 - 1072) r2 r1 r0 rr).
  { destruct Hcells as (Hj & Hsv). split.
    - destruct Hj as [j0 Hj]. exists j0. apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr Hj); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. apply Hst. lia.
    - apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr Hsv); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. apply Hst. lia. }
  assert (Hbuf' : exists jb, rw_cells usegs m' (sp0 - 1072 + 16) [CB 1024 jb]).
  { destruct Hbuf as [jb Hb]. exists jb. apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr Hb); [rewrite unsigned_lit by lia; lia|].
    intros a Ha. apply Hst. lia. }
  (* unlink(file) *)
  unfold implM. apply impl_from_evt.
  zstep. zstep. ileave.
  eapply implM_bind.
  { pose proof (HUL IN_NAME STR_IN s' ltac:(vm_compute; reflexivity)) as HR. unfold call_contract in HR. eapply HR.
    - exact Henv'.
    - split; [reflexivity|]. split; [exact ro_str_in|]. split; [exact ro_slack_in| reflexivity].
    - rewrite unsigned_lit by lia. lia.
    - rewrite unsigned_lit by lia. replace (sp0 - 1072) with (sp0 + (-67) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    - exact Hfc'. }
  intros r s'' ms'' Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F'' & fc''
                     & m'' & Ems & Hfc'' & Henv'' & Hfr' & Hkp' & Ha0).
  subst ms'' e0.
  replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_file_compress + 0x88)%Z))) with (wz (symaddr (Symbols.Ubsan.s_file_compress + 0x88)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  assert (Hst' : forall a, sp0 - 1072 <= a -> outside ERRNO_IV a)
    by (intros a Ha; unfold ERRNO_IV, RERRNO; cbn [outside]; split; [lia| exact I]).
  assert (Hsta : ofl_cells m'' 0 /\ stderr_wfileE m'').
  { apply (statics_afterE _ _ _ m' m'' _ _ _ Hfr'); try assumption; intros a Ha; unfold ERRNO_IV, RERRNO, OFL_LOCK in *;
      cbn [outside]; (split; [lia| exact I]). }
  destruct Hsta as [Hofl'' Herr''].
  assert (Hfr0' : gframeW c s' s'' m' m'' (wz sp0) FC_X0).
  { apply (gframeW_upE c s' m' [] (wz (sp0 - 1072)) tp lo s' s'' m' m'' (wz sp0) (wz (sp0 - 1072)) ERRNO_IV FC_X0);
      [exact Henv' | exact Hfr' | rewrite !unsigned_lit by lia; lia |].
    intros x Hx _. unfold FC_X0, MG_STDERR_IV, OFL_IV, ERRNO_IV in *. cbn [outside app] in *. tauto. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfrm' Hfr0') as Hfrm''.
  assert (Hcells'' : fc_cells m'' (sp0 - 1072) r2 r1 r0 rr).
  { destruct Hcells' as (Hj & Hsv). split.
    - destruct Hj as [j0 Hj]. exists j0. apply (rw_cells_after _ _ _ m' m'' _ _ _ _ Hfr' Hj); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. apply Hst'. lia.
    - apply (rw_cells_after _ _ _ m' m'' _ _ _ _ Hfr' Hsv); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. apply Hst'. lia. }
  assert (Hbuf'' : exists jb, rw_cells usegs m'' (sp0 - 1072 + 16) [CB 1024 jb]).
  { destruct Hbuf' as [jb Hb]. exists jb. apply (rw_cells_after _ _ _ m' m'' _ _ _ _ Hfr' Hb); [rewrite unsigned_lit by lia; lia|].
    intros a Ha. apply Hst'. lia. }
  (* li a0,0, the epilogue; the model's 0 *)
  apply implM_ret. zstep.
  apply (fc_epi c si s'' mi m'' sp0 lo O0 0); try assumption. left; reflexivity.
Qed.

(** file_compress(file, mode) at 0x16ab4: the prologue, strlen(file) and the name check, snprintf, fopen, gzopen, then
    [fc_perror], [fc_cant] or [fc_main]. *)
Theorem fc_ok : forall (fuel : nat) (mode : list Z) (Mo : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : gcl) (s : GSt) (lo : Z),
  genvW c s m [] sp tp lo ->
  fc_room lo (bv_unsigned sp - 1072) -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  ofl_cells m 0 -> stderr_wfileE m -> tid_cell m ->
  GzContracts.cstr usegs m Mo mode -> bv_unsigned sp <= Mo -> Mo + zlen mode + 1 <= 2 ^ 63 -> zlen mode < 2 ^ 20 ->
  (exists pm, parse_mode mode mode0 = Some pm /\ (if pm_mode pm =? GZ_APPEND then GZ_WRITE else pm_mode pm) = GZ_WRITE) ->
  16384 * Z.of_nat fuel <= POS_MAX ->
  a0 = wz STR_IN -> a1 = wz Mo ->
  implM usegs (mg_file_compress gops gfuel strerror fuel mode) s
    (fc_post c s m (bv_unsigned sp) lo ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz (symaddr Symbols.Ubsan.s_file_compress)) fc None m (seg_rom usegs)).
Proof.
  intros until lo. intros Henv Hroom Hsp Hfc Hofl Herr Htid Hmode HMo HMo2 Hml Hpm Hfuel Ha0 Ha1.
  subst a0 a1.
  pose proof gW_env_laws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono
                             & Labove & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi. pose proof (Lstk _ _ _ _ _ _ _ Henv) as Hst.
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  destruct (genvW_nums _ _ _ _ _ _ _ Henv) as (NGT & NAC & NLO & NB & NB62 & N47 & NTP).
  unfold GLOBALS_TOP in NGT.
  pose proof Hroom as Hroom0. destruct Hroom as (Hr1 & Hr2 & Hr3 & Hr4 & Hr5 & Hr6 & Hr7 & Hr8 & Hr9 & Hr10).
  pose proof Hst as (Hlo0 & _ & _).
  unfold implM. apply impl_from_evt.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  carve_frame 32%nat Hst.
  do 5 zstep.
  set (sp0 := bv_unsigned sp) in *.
  replace (sp0 + -1072) with (sp0 - 1072) by lia.
  (* outfile and junk, carved from the free stack *)
  destruct (stk_carve usegs m1 lo (sp0 + -32) (Z.to_nat 1024) Hst ltac:(lia)) as (STb & jb & FRb).
  replace (sp0 + -32 - Z.of_nat (Z.to_nat 1024)) with (sp0 - 1072 + 16) in STb, FRb by lia.
  destruct (stk_carve usegs m1 lo (sp0 - 1072 + 16) (Z.to_nat 16) STb ltac:(lia)) as (STj & jj & FRj).
  replace (sp0 - 1072 + 16 - Z.of_nat (Z.to_nat 16)) with (sp0 - 1072) in STj, FRj by lia.
  (* env at sp2 *)
  assert (MUt : munch ((lo, sp0) :: fp_of gaddr ([] : list (gptr * Z))) m m1).
  { apply (munch_weaken [(lo, sp0)]); [| exact MU]. intros x Hx. cbn [outside] in *. destruct Hx as [Hx _].
    split; [exact Hx| exact I]. }
  pose proof (Lpush c s m m1 [] sp (wz (sp0 - 1072)) tp lo Henv
                ltac:(rewrite unsigned_lit by lia; unfold sp0; lia) MUt WM Hmi) as Henv1.
  assert (Hlow : forall a, a < lo -> outside [(lo, sp0)] a) by (intros a Ha; cbn [outside]; split; [lia| exact I]).
  assert (Hofl1 : ofl_cells m1 0).
  { apply (ofl_cells_agree m m1 _ Hofl). apply (agree_of_munch _ _ _ _ _ MU). intros a Ha. apply Hlow.
    unfold OFL_LOCK in Ha. lia. }
  assert (Herr1 : stderr_wfileE m1).
  { apply (stderr_wfileE_agree m m1 Herr). apply (agree_of_munch _ _ _ _ _ MU). intros a Ha. apply Hlow. lia. }
  assert (Htid1 : tid_cell m1).
  { apply (tid_cell_agree m m1 Htid). apply (tid_agree_munch _ m m1 MU). intros a Ha. apply Hlow. unfold RATP in *. lia. }
  assert (Hfrm1 : gframeW c s s m m1 (wz sp0) FC_X0).
  { unfold sp0. rewrite Z_to_bv_bv_unsigned.
    apply (Lloc c s m m1 sp FC_X0 lo); [exact MU | exact WM | exists [], tp, lo; split; [exact Henv| lia]]. }
  assert (Hcells1 : fc_cells m1 (sp0 - 1072) s2 s1 s0 ra).
  { split.
    - exists jj. replace (Z.to_nat 16) with 16%nat in FRj by reflexivity. exact FRj.
    - replace (sp0 - 1072 + 1040) with (sp0 + -32) by lia. exact FR. }
  assert (Hbuf1 : exists jb, rw_cells usegs m1 (sp0 - 1072 + 16) [CB 1024 jb]) by (exists jb; exact FRb).
  clear STb STj FRb FRj FR Hst MUt.
  (* the mode string, in the caller's frame: kept by every call below *)
  assert (Hmode_at : forall s' m', gframeW c s s' m m' (wz sp0) FC_X0 -> GzContracts.cstr usegs m' Mo mode).
  { intros s' m' Hf. destruct Hmode as [Hb Hnz]. split; [| exact Hnz].
    apply (bytes_at_agree usegs m m' Mo _ Hb).
    unfold gz_bytes. rewrite length_map, length_app. cbn [length].
    apply (agree_gframeW _ _ _ m m' _ _ _ _ Hf); [lia| unfold zlen in HMo2; lia|].
    intros a Ha. rewrite unsigned_lit by lia. split; [apply gkept_above; unfold zlen in HMo2; lia|].
    unfold FC_X0, MG_STDERR_IV, OFL_IV, ERRNO_IV, OFL_HEAD, RERRNO. cbn [outside app].
    repeat split; lia. }
  (* mv s1,a1; mv s0,a0; strlen(file): 24, no model step *)
  do 3 zstep. ileave.
  unfold mg_file_compress.
  apply (implM_insert (zlen IN_NAME)).
  eapply implM_bind.
  { apply implM_reach.
    pose proof (br_strlenW_u gr_csMg [] STR_IN IN_NAME) as HR. unfold call_contract in HR. eapply HR.
    - exact Henv1.
    - split.
      + destruct ro_str_in as [Hro Hnz]. split; [| exact Hnz].
        apply (ro_bytes_at usegs m1 STR_IN _ Hmi); [unfold STR_IN; lia| vm_compute; discriminate| exact Hro].
      + split; [right; left; exact (proj1 ro_str_in)|]. split; [| reflexivity].
        exists (map (Z_to_bv 8) [119; 0; 105; 110]). split.
        * apply (ro_bytes_at usegs m1 _ _ Hmi); [vm_compute; discriminate| vm_compute; discriminate|].
          apply ro_chk_ok. vm_compute. reflexivity.
        * vm_compute. discriminate.
    - rewrite unsigned_lit by lia. lia.
    - rewrite unsigned_lit by lia. replace (sp0 - 1072) with (sp0 + (-67) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    - exact Hfc. }
  intros r s1' ms' [Hpost Hleaf].
  unfold mret in Hleaf. cbn [tleaf] in Hleaf. injection Hleaf as Er Es. subst r s1'.
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc'
                     & m2 & Ems & Hfc' & Henv2 & Hfr & Hkp & Ha0).
  subst ms' b0.
  replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_file_compress + 0x20)%Z))) with (wz (symaddr (Symbols.Ubsan.s_file_compress + 0x20)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  pose proof (Lmi _ _ _ _ _ _ _ Henv2) as Hmi2.
  assert (Hsta : ofl_cells m2 0 /\ stderr_wfileE m2).
  { apply (statics_afterE _ _ _ m1 m2 _ _ _ Hfr); try assumption; intros; exact I. }
  destruct Hsta as [Hofl2 Herr2].
  assert (Htid2 : tid_cell m2).
  { apply (tid_cell_agree m1 m2 Htid1). apply (tid_agree_after _ _ _ m1 m2 _ _ Hfr). intros; exact I. }
  assert (Hfr0 : gframeW c s s m1 m2 (wz sp0) FC_X0).
  { apply (gframeW_upE c s m1 [] (wz (sp0 - 1072)) tp lo s s m1 m2 (wz sp0) (wz (sp0 - 1072)) [] FC_X0);
      [exact Henv1 | exact Hfr | rewrite !unsigned_lit by lia; lia | intros; exact I]. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfrm1 Hfr0) as Hfrm2.
  assert (Hcells2 : fc_cells m2 (sp0 - 1072) s2 s1 s0 ra).
  { destruct Hcells1 as (Hj & Hsv). split.
    - destruct Hj as [j0 Hj]. exists j0. apply (rw_cells_after _ _ _ m1 m2 _ _ _ _ Hfr Hj);
        [rewrite unsigned_lit by lia; lia| intros; exact I].
    - apply (rw_cells_after _ _ _ m1 m2 _ _ _ _ Hfr Hsv); [rewrite unsigned_lit by lia; lia| intros; exact I]. }
  assert (Hbuf2 : exists jb, rw_cells usegs m2 (sp0 - 1072 + 16) [CB 1024 jb]).
  { destruct Hbuf1 as [jb0 Hb]. exists jb0.
    apply (rw_cells_after _ _ _ m1 m2 _ _ _ _ Hfr Hb); [rewrite unsigned_lit by lia; lia| intros; exact I]. }
  (* the name check: 24 + 3 < 1024, so bgeu is not taken *)
  replace (zlen IN_NAME) with 24 by reflexivity.
  unfold implM. apply impl_from_evt.
  zstep. zstep. zstep. first [if_lit | idtac].
  (* snprintf(outfile, 1024, "%s%s", file, ".gz"): no model step *)
  do 8 zstep. ileave.
  apply (implM_insert (zlen IN_NAME + zlen (str ".gz"))).
  eapply implM_bind.
  { apply implM_reach.
    pose proof (HSN (sp0 - 1072 + 16) STR_IN STR_DOTGZ IN_NAME (str ".gz") s ltac:(vm_compute; discriminate)) as HR.
    unfold call_contract in HR. eapply HR.
    - exact Henv2.
    - split; [reflexivity|]. split; [exact Hbuf2|]. split; [rewrite unsigned_lit by lia; lia|]. split; [lia|].
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact ro_str_in|].
      split; [exact ro_slack_in|].
      split; [reflexivity|]. split; [exact ro_str_dotgz|]. split; [exact ro_slack_dotgz| reflexivity].
    - rewrite unsigned_lit by lia. lia.
    - rewrite unsigned_lit by lia. replace (sp0 - 1072) with (sp0 + (-67) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    - exact Hfc'. }
  intros r s1' ms' [Hpost Hleaf].
  unfold mret in Hleaf. cbn [tleaf] in Hleaf. injection Hleaf as Er Es. subst r s1'.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F'' & fc''
                     & m3 & Ems & Hfc'' & Henv3 & Hfr' & Hkp' & (Ha0 & jn & Hname)).
  subst ms' e0.
  replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_file_compress + 0x4c)%Z))) with (wz (symaddr (Symbols.Ubsan.s_file_compress + 0x4c)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  assert (Hst3 : forall a, sp0 - 1072 <= a < sp0 - 1072 + 16 \/ sp0 - 32 <= a -> outside [(sp0 - 1072 + 16, sp0 - 1072 + 16 + 1024)] a)
    by (intros a Ha; cbn [outside]; split; [lia| exact I]).
  assert (Hsta : ofl_cells m3 0 /\ stderr_wfileE m3).
  { apply (statics_afterE _ _ _ m2 m3 _ _ _ Hfr'); try assumption; intros a Ha; unfold OFL_LOCK in *; cbn [outside];
      (split; [lia| exact I]). }
  destruct Hsta as [Hofl3 Herr3].
  assert (Htid3 : tid_cell m3).
  { apply (tid_cell_agree m2 m3 Htid2). apply (tid_agree_after _ _ _ m2 m3 _ _ Hfr'). intros a Ha. cbn [outside].
    unfold RATP in *. split; [lia| exact I]. }
  assert (Hfr0' : gframeW c s s m2 m3 (wz sp0) FC_X0).
  { apply (gframeW_upE c s m2 [] (wz (sp0 - 1072)) tp lo s s m2 m3 (wz sp0) (wz (sp0 - 1072))
             [(sp0 - 1072 + 16, sp0 - 1072 + 16 + 1024)] FC_X0); [exact Henv2 | exact Hfr' | rewrite !unsigned_lit by lia; lia |].
    intros x _ Hx. rewrite unsigned_lit in Hx by lia. cbn [outside]. split; [lia| exact I]. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfrm2 Hfr0') as Hfrm3.
  assert (Hcells3 : fc_cells m3 (sp0 - 1072) s2 s1 s0 ra).
  { destruct Hcells2 as (Hj & Hsv). split.
    - destruct Hj as [j0 Hj]. exists j0. apply (rw_cells_after _ _ _ m2 m3 _ _ _ _ Hfr' Hj); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. cbn [cells_size csize Nat.add] in Ha. apply Hst3. lia.
    - apply (rw_cells_after _ _ _ m2 m3 _ _ _ _ Hfr' Hsv); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. cbn [cells_size csize Nat.add] in Ha. apply Hst3. lia. }
  clear Hst3 Hfr0 Hfr0' Hfr Hfr' Hbuf1 Hbuf2 Hcells1 Hcells2.
  (* fopen(file, "rb") *)
  unfold implM. apply impl_from_evt.
  do 4 zstep. ileave.
  unfold mg_fopen_at.
  eapply implM_bind.
  { pose proof (HFO IN_NAME STR_IN s ltac:(vm_compute; reflexivity)) as HR. unfold call_contract in HR. eapply HR.
    - exact Henv3.
    - split; [reflexivity|]. split; [exact ro_str_in|]. split; [exact ro_slack_in|]. split; [reflexivity|].
      split; [reflexivity|]. split; [exact Hofl3| exact Htid3].
    - rewrite unsigned_lit by lia. lia.
    - rewrite unsigned_lit by lia. replace (sp0 - 1072) with (sp0 + (-67) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    - exact Hfc''. }
  intros o st4 ms' Hpost.
  destruct Hpost as (w0 & w1 & w2 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & F3 & fc3
                     & m4 & Ems & Hfc3 & Henv4 & Hfr & Hkp4 & HR').
  subst ms'.
  replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_file_compress + 0x5c)%Z))) with (wz (symaddr (Symbols.Ubsan.s_file_compress + 0x5c)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  assert (Hst4 : forall a, lo <= a -> outside (OFL_IV ++ ERRNO_IV) a)
    by (intros a Ha; unfold OFL_IV, ERRNO_IV, OFL_HEAD, RERRNO; cbn [outside app]; repeat split; lia).
  assert (Herr4 : stderr_wfileE m4).
  { apply (stderr_wfileE_agree m3 m4 Herr3). apply (agree_gframeW _ _ _ m3 m4 _ _ _ _ Hfr); [lia| lia|].
    intros a Ha. split; [exact (gkept_stderr c _ a Ha)|]. unfold OFL_IV, ERRNO_IV, OFL_HEAD, RERRNO. cbn [outside app].
    repeat split; lia. }
  assert (Hfr0 : gframeW c s st4 m3 m4 (wz sp0) FC_X0).
  { apply (gframeW_upE c s m3 [] (wz (sp0 - 1072)) tp lo s st4 m3 m4 (wz sp0) (wz (sp0 - 1072)) (OFL_IV ++ ERRNO_IV) FC_X0);
      [exact Henv3 | exact Hfr | rewrite !unsigned_lit by lia; lia |].
    intros x Hx _. unfold FC_X0, MG_STDERR_IV, OFL_IV, ERRNO_IV in *. cbn [outside app] in *. tauto. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfrm3 Hfr0) as Hfrm4.
  assert (Hcells4 : fc_cells m4 (sp0 - 1072) s2 s1 s0 ra).
  { destruct Hcells3 as (Hj & Hsv). split.
    - destruct Hj as [j0 Hj]. exists j0. apply (rw_cells_after _ _ _ m3 m4 _ _ _ _ Hfr Hj); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. apply Hst4. lia.
    - apply (rw_cells_after _ _ _ m3 m4 _ _ _ _ Hfr Hsv); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. apply Hst4. lia. }
  assert (Hname4 : rw_cells usegs m4 (sp0 - 1072 + 16)
                     [CB (length (IN_NAME ++ str ".gz" ++ [0])) (to_bytes (IN_NAME ++ str ".gz" ++ [0]));
                      CB (1024 - length (IN_NAME ++ str ".gz" ++ [0])) jn]).
  { apply (rw_cells_after _ _ _ m3 m4 _ _ _ _ Hfr Hname); [rewrite unsigned_lit by lia; lia|].
    intros a Ha. apply Hst4. lia. }
  assert (Hbuf4 : exists jb, rw_cells usegs m4 (sp0 - 1072 + 16) [CB 1024 jb]).
  { pose proof Hname4 as Hn. apply cb2_one in Hn.
    assert (E : Nat.add (length (IN_NAME ++ str ".gz" ++ [0])) (Nat.sub 1024%nat (length (IN_NAME ++ str ".gz" ++ [0])))
                = 1024%nat) by (vm_compute; reflexivity).
    rewrite E in Hn. eexists. exact Hn. }
  destruct o as [fin|e].
  2: { (* NULL: beqz a0 to perror *)
    destruct HR' as (Ha0' & Hen & Hofl4). subst d0.
    unfold implM. apply impl_from_evt.
    zstep. first [if_lit | idtac]. ileave. cbv_concl_beta_iota.
    apply (fc_perror e c s st4 m m4 sp0 lo []); try assumption.
    unfold sp0. rewrite Z_to_bv_bv_unsigned. exact Henv. }
  (* a read FILE *)
  destruct HR' as (Ha0' & Hrf & Hwr & Hmb & Hfd & Hrb & Hofl4). subst d0.
  destruct (genvW_blk _ _ _ _ _ _ _ (mf_ptr fin) FILE_BLOCK Henv4 ltac:(left; reflexivity)) as (HF0 & _ & HFlo).
  change (gaddr (mf_ptr fin)) with (mf_addr fin) in HF0, HFlo. unfold FILE_BLOCK in HFlo.
  assert (Hbyt : Forall (fun x => 0 <= x < 256) (mf_buf fin)) by (rewrite Hmb; constructor).
  unfold implM. apply impl_from_evt.
  zstep.
  rewrite (bv_eqb_wz0 (mf_addr fin)) by lia.
  replace (mf_addr fin =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  cbv_concl_beta_iota.
  (* mv s2,a0; add a0,sp,16; mv a1,s1; gzopen(outfile, mode) *)
  do 4 zstep. ileave.
  assert (Hnb : bytes_at usegs m4 (sp0 - 1072 + 16) (gz_bytes (OUT_NAME ++ [0]))).
  { pose proof Hname4 as Hn.
    lazymatch type of Hn with rw_cells _ _ _ [?c1; ?c2] => change [c1; c2] with ([c1] ++ [c2]) in Hn end.
    apply MgU.P.F_fwritex.rw_cells_app in Hn as [Hn _]. apply rw_cells_bytes_at in Hn.
    cbn [cells_bytes cbytes] in Hn. rewrite app_nil_r in Hn. exact Hn. }
  assert (Hsl : exists sl, bytes_at usegs m4 (sp0 - 1072 + 16 + zlen OUT_NAME + 1) sl
                           /\ (- (sp0 - 1072 + 16 + zlen OUT_NAME + 1)) mod 8 <= Z.of_nat (length sl)).
  { pose proof Hname4 as Hn.
    lazymatch type of Hn with rw_cells _ _ _ [?c1; ?c2] => change [c1; c2] with ([c1] ++ [c2]) in Hn end.
    apply MgU.P.F_fwritex.rw_cells_app in Hn as [_ Hn].
    pose proof Hn as Hn'. destruct Hn' as [[[Hlj _] _] _].
    apply rw_cells_bytes_at in Hn. cbn [cells_bytes cbytes] in Hn. rewrite app_nil_r in Hn.
    assert (E1 : zlen OUT_NAME = 27) by reflexivity.
    assert (E2 : Z.of_nat (cells_size [CB (length (IN_NAME ++ str ".gz" ++ [0])) (to_bytes (IN_NAME ++ str ".gz" ++ [0]))])
                 = 28) by reflexivity.
    assert (E3 : Z.of_nat (1024 - length (IN_NAME ++ str ".gz" ++ [0])) = 996) by reflexivity.
    rewrite E2 in Hn. rewrite E1.
    exists jn. split.
    - replace (sp0 - 1072 + 16 + 27 + 1) with (sp0 - 1072 + 16 + 28) by lia. exact Hn.
    - rewrite Hlj, E3. pose proof (Z.mod_pos_bound (- (sp0 - 1072 + 16 + 27 + 1)) 8 ltac:(lia)). lia. }
  eapply implM_bind.
  { apply implM_reach.
    pose proof (grM_gzopen_u vsnprintf OUT_NAME mode (sp0 - 1072 + 16) Mo ltac:(vm_compute; reflexivity) Hml) as HR.
    unfold gz_contract, call_contract in HR. eapply HR.
    - apply genvW_split. cbn [owned app]. exact Henv4.
    - split; [split; [exact Hnb| exact out_name_bytes]|].
      split; [right; rewrite unsigned_lit by lia; lia|].
      split; [destruct Hsl as (sl & Hsl1 & Hsl2); exists sl; split; [exact Hsl1| split; [exact Hsl2|]];
              rewrite unsigned_lit by lia; unfold zlen; lia|].
      split; [exact (Hmode_at st4 m4 Hfrm4)|].
      split; [right; rewrite unsigned_lit by lia; lia|].
      split; reflexivity.
    - rewrite unsigned_lit by lia. first [lia | (vm_compute (MgU.GzH.GzStackTableMU.gzio_stack_of_mu FGzopen) in *; lia)].
    - rewrite unsigned_lit by lia. replace (sp0 - 1072) with (sp0 + (-67) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    - exact Hfc3. }
  intros out st5 ms' [Hpost Hleaf].
  destruct Hpost as (x0 & x1 & x2 & f0 & f1 & f2 & f3 & f4 & f5 & f6 & f7 & x3 & x4 & x5 & x6 & F4 & fc4
                     & m5 & Ems & Hfc4 & Henv5 & Hfr' & Hkp5 & (file & Hgzf & Ha0'' & Hopen & Hapi)).
  subst ms' f0.
  replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_file_compress + 0x70)%Z))) with (wz (symaddr (Symbols.Ubsan.s_file_compress + 0x70)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  apply genvW_split in Henv5.
  pose proof (gframeW_add _ _ _ _ _ _ _ _ Hfr') as Hfr1'.
  assert (Hrf5 : rf m5 fin).
  { apply (rf_agree m4 m5 fin Hrf).
    { apply (tid_agree_after _ _ _ m4 m5 _ _ Hfr1'). intros; exact I. }
    apply (agree_gframeW _ _ _ m4 m5 _ _ _ _ Hfr'); [lia | unfold FILE_BLOCK; lia|].
    intros a Ha. split.
    - apply (gkept_add (mf_blk fin) c _ (mf_ptr fin) FILE_BLOCK a); [left; reflexivity| exact Ha].
    - cbn [outside]. exact I. }
  assert (Hsta : ofl_cells m5 (mf_addr fin) /\ stderr_wfileE m5).
  { apply (statics_afterE _ _ _ m4 m5 _ _ _ Hfr1'); try assumption; intros; exact I. }
  destruct Hsta as [Hofl5 Herr5].
  assert (Hfr0' : gframeW c st4 st5 m4 m5 (wz sp0) FC_X0).
  { apply (gframeW_upE c st4 m4 (mf_blk fin) (wz (sp0 - 1072)) tp lo st4 st5 m4 m5 (wz sp0) (wz (sp0 - 1072)) [] FC_X0);
      [exact Henv4 | exact Hfr1' | rewrite !unsigned_lit by lia; lia | intros; exact I]. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfrm4 Hfr0') as Hfrm5.
  assert (Hcells5 : fc_cells m5 (sp0 - 1072) s2 s1 s0 ra).
  { destruct Hcells4 as (Hj & Hsv). split.
    - destruct Hj as [j0 Hj]. exists j0. apply (rw_cells_after _ _ _ m4 m5 _ _ _ _ Hfr1' Hj);
        [rewrite unsigned_lit by lia; lia| intros; exact I].
    - apply (rw_cells_after _ _ _ m4 m5 _ _ _ _ Hfr1' Hsv); [rewrite unsigned_lit by lia; lia| intros; exact I]. }
  assert (Hname5 : rw_cells usegs m5 (sp0 - 1072 + 16)
                     [CB (length (IN_NAME ++ str ".gz" ++ [0])) (to_bytes (IN_NAME ++ str ".gz" ++ [0]));
                      CB (1024 - length (IN_NAME ++ str ".gz" ++ [0])) jn]).
  { apply (rw_cells_after _ _ _ m4 m5 _ _ _ _ Hfr1' Hname4); [rewrite unsigned_lit by lia; lia| intros; exact I]. }
  assert (Hbuf5 : exists jb, rw_cells usegs m5 (sp0 - 1072 + 16) [CB 1024 jb]).
  { destruct Hbuf4 as [jb0 Hb]. exists jb0.
    apply (rw_cells_after _ _ _ m4 m5 _ _ _ _ Hfr1' Hb); [rewrite unsigned_lit by lia; lia| intros; exact I]. }
  destruct out as [g|].
  2: { (* NULL: beqz a0 to the "can't gzopen" line *)
    destruct Hgzf as [Hfile _]. cbn [gzf_rel] in Hfile. subst file.
    unfold implM. apply impl_from_evt.
    zstep. first [if_lit | idtac]. ileave. cbv_concl_beta_iota.
    cbn [owned app] in Henv5.
    eapply (fc_cant fin c s st5 m m5 sp0 lo []); try eassumption.
    unfold sp0. rewrite Z_to_bv_bv_unsigned. exact Henv. }
  (* a write handle: gz_compress, unlink, 0 *)
  destruct Hgzf as [Hrel Hok]. destruct (Hok g eq_refl) as (_ & Hfile & Hfile2). unfold GZ_STATE_SIZE in Hfile2.
  destruct Hpm as (pm & Hpm1 & Hpm2).
  pose proof (gzopen_leaf vsnprintf OUT_NAME mode st4 st5 g pm Hleaf Hpm1) as Hgm. rewrite Hpm2 in Hgm.
  assert (Hwp : wpre' st5 m5 file (Some g)).
  { left. split; [split; [exact Hrel| exact Hok]|].
    intros g0 E. injection E as <-. destruct (Hapi g eq_refl) as (Hs & Hw & He). split; [exact Hs|].
    split; [exact Hw|]. intros Hm. rewrite Hgm in Hm. unfold GZ_WRITE, GZ_READ in Hm. lia. }
  assert (Hgr : gz_room (Some g) (16384 * Z.of_nat fuel)).
  { intros g0 E. injection E as <-. destruct Hopen as [_ Ho]. destruct (Ho g eq_refl) as [Hu _].
    unfold gz_used in Hu. lia. }
  unfold implM. apply impl_from_evt.
  zstep.
  rewrite (bv_eqb_wz0 file) by lia.
  replace (file =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  cbv_concl_beta_iota. ileave.
  apply (fc_main fuel fin g file c s st5 m m5 sp0 lo []); try assumption.
  unfold sp0. rewrite Z_to_bv_bv_unsigned. exact Henv.
Qed.

End Fc.
