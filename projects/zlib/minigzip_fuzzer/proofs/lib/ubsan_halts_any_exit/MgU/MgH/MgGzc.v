(** * MgH.MgGzc — minigzip S2 (       ): gz_compress (0x167c4) refines [mg_gz_compress].
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-ubsan) *)

    The frame (16448 bytes below the entry sp0, sp2 = sp0 - 16448): the six saves at sp0 - 48 .. sp0, err at
    sp2 + 12, buf (BUFLEN = 16384) at sp2 + 16; the prologue probes 3 pages (unrolled) and zeroes buf (memset).
    The loop head is 0x1685c, after a read ([mg_compress_body] of the bytes read); it exits at 0x168c4.  The
    callees: S1's write-handle gzwrite / gzerror / gzclose (GzOblMgE, GzErrMgE) and MgCallees' fread / ferror /
    fclose (read FILE) / error, the stdio ones as Section hypotheses until their bridges land. *)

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
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzStdioMg GzOpsMg GzOblMg GzOblMgE GzErrMgE.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require Import GzReadContractsG GzWriteApiE.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require PLeafGE.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzC2W Require PGzwriteMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzC2W Require PGzwriteMgE.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require F_fwritex.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require F_memset.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import FileCells.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import Fdopen.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgEnvKit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgCallees.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgFrame.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgStep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgProbe.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgGzu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require Import PLeafGE2.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzErrMgE2.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Gz Require Import GzPcU.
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

Section Gzc.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
(** U4: the gz handle's representation keeps under unchanged memory, at MU.  The plain proofs (DInstance.zrdf_keep,
    IInstRSi.zriPI_keep) are stated at the plain image; their MU forms come with U2 / U6's instance. *)
Hypothesis grW_zrd_keep_law : zrd_keep_law usegs gaddr MgU.GzInst.GzZrdU.gr_zrdU gr_dblocks.
Hypothesis grW_zri_keep_law : zri_keep_law usegs gaddr (IInstRUi.zriUI gaddr) gr_iblocks.
(** U4: the write handle's callees at MU, as Section hypotheses (the plain GzOblMgE / GzErrMgE2 instances are
    stated at [psegs] / MP's pcs).  gzwrite's is the E statement at [gzwrite_pc_u] (MgU/GzC2W/PGzwriteMgES; its MU
    walk from gz_write's contract is owed); gzclose's and gzerror's are U2's (group (B) code).  The E handle's keep
    law (GzOblMgE's grE_zrdE_keep, at [psegs]) likewise. *)
Hypothesis grE_zrdE_keep : zrd_keep_law usegs gaddr MgU.GzInst.GzZrdU.gr_zrdEU gr_dblocks.
(*        2026-11-12 (zlib 1.4, as the plain GzOblMgE.gwE_gzwrite): gzwrite's frame is 32 bytes (1.3.1: 16), and the
   E statement takes     's refusal predicate, the instance's [GzBridgesWE.wr_refusedW] (a fact of the fd table, no
   image in it). *)
Hypothesis gwE_gzwrite_u : forall (vs : list Z -> list gz_arg -> option (list Z)) (gf : nat),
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
Variable stk_fprintf : Z.
Variable rf : mem -> mfile -> Prop.
Variables stk_fread stk_ferror stk_fclose_r : Z.
Hypothesis HER : mgc_errorS stk_fprintf.
Hypothesis HFR : mgc_fread rf stk_fread.
Hypothesis HFE : mgc_ferror rf stk_ferror.
Hypothesis HFC : mgc_fclose_r rf stk_fclose_r.
(** A read FILE is where it is in memory. *)
(** [rf] reads the FILE block and the tid cell (road A: a lock word 0 needs [lock_okH],         12:40Z). *)
Hypothesis rf_agree : forall m m' f,
  rf m f -> agree_on m m' (RATP - 168) 4 -> agree_on m m' (mf_addr f) FILE_BLOCK -> rf m' f.

Local Notation gops := (gr_opsMg vsnprintf).
Local Notation G := (gzst gptr GDS GISR).
Local Notation stack_of := MgU.GzH.GzStackTableMU.gzio_stack_of_mu.
Local Notation gzf' := (gzf usegs gaddr MgU.GzInst.GzZrdU.gr_zrdU (IInstRUi.zriUI gaddr) gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks).
Local Notation gzfE := (gzf usegs gaddr MgU.GzInst.GzZrdU.gr_zrdEU (IInstRUi.zriUI gaddr) gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks).
Local Notation owned' := (owned gr_dblocks gr_iblocks).
Local Notation wpre' := (wpre usegs gaddr MgU.GzInst.GzZrdU.gr_zrdU (IInstRUi.zriUI gaddr) gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks).
Local Notation wfin' := (wfin usegs gaddr MgU.GzInst.GzZrdU.gr_zrdU (IInstRUi.zriUI gaddr) gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks).

(**        's msg_short (route (a'), TL 17:19Z), named here until it lands in the write handle's [wpre]. *)
Hypothesis HMSw : forall (s : GSt) (m : mem) (file : Z) (g : G), wpre' s m file (Some g) -> g_mode g = GZ_WRITE -> msg_okZ g.

(** The stack gz_compress's callees need below sp2. *)
Definition gzc_room (lo sp2 : Z) : Prop :=
  lo <= sp2 - stk_fread /\ lo <= sp2 - stk_ferror /\ lo <= sp2 - stk_fprintf /\ lo <= sp2 - stk_fclose_r
  (* zlib 1.4 (      , 2026-11-12): gzwrite's frame is 32 bytes (1.3.1: 16), as GzOblMgE.gwE_gzwrite states it *)
  /\ lo <= sp2 - (32 + stack_of FGz_write) /\ lo <= sp2 - stack_of FGzerror /\ lo <= sp2 - stack_of FGzclose
  /\ lo <= sp2.

(** The frame's cells but buf: junk, err, the six saves (s4 s3 s2 s1 s0 ra at entry). *)
Definition gzc_cells (m : mem) (sp2 : Z) (r4 r3 r2 r1 r0 rr : word) : Prop :=
  (exists j : list byte, rw_cells usegs m sp2 [CB 12 j])
  /\ (exists v : word, rw_cells usegs m (sp2 + 12) [C4 v])
  /\ rw_cells usegs m (sp2 + 16400) [C8 r4; C8 r3; C8 r2; C8 r1; C8 r0; C8 rr].

(** buf holding the bytes [bs] just read, then junk. *)
Definition gzc_buf (m : mem) (sp2 : Z) (bs : list Z) : Prop :=
  zlen bs <= 16384 /\ Forall (fun x => 0 <= x < 256) bs
  /\ exists jd, rw_cells usegs m (sp2 + 16) [CB (length bs) (to_bytes bs); CB (Z.to_nat 16384 - length bs) jd].

(** The loop's world: the env at sp2 owning the handle's and the FILE's blocks, the write handle, the read FILE, the
    open-file list, stderr, and the frame from the entry at sp0. *)
Definition gzc_inv (c : gcl) (si s : GSt) (mi m : mem) (fin : mfile) (out : option G) (file sp0 lo : Z) (tp : word)
    : Prop :=
  genvW c s m (owned' out ++ mf_blk fin) (wz (sp0 - 16448)) tp lo
  /\ wpre' s m file out /\ (forall g, out = Some g -> g_mode g = GZ_WRITE) /\ out <> None
  /\ rf m fin /\ Forall (fun x => 0 <= x < 256) (mf_buf fin) /\ mf_wr fin = false
  /\ ofl_cells m (mf_addr fin) /\ stderr_wfileE m /\ gframeW c si s mi m (wz sp0) GZU_X0.

(** The loop's exit at 0x168c4 (fclose(in)). *)
Definition gzc_exit (c : gcl) (si : GSt) (mi : mem) (file : Z) (fin0 : mfile) (sp0 lo : Z)
    (gp tp s5 s6 s7 s8 s9 s10 s11 r4 r3 r2 r1 r0 rr : word)
    : mfile * option G -> GSt -> machine_state -> Prop :=
  fun r s ms => exists (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
                       (m : mem),
    ms = MS (mkR ra (wz (sp0 - 16448)) gp tp t0 t1 t2 (wz file) (wz (mf_addr fin0)) a0 a1 a2 a3 a4 a5 a6 a7
                 (wz RSTDERR) (wz FMT_ERROR) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Ubsan.s_gz_compress + 0x100)%Z)) fc None m
            (seg_rom usegs)
    /\ frm0 fc /\ mf_ptr (fst r) = mf_ptr fin0 /\ mf_fd (fst r) = mf_fd fin0 /\ gz_room (snd r) 0
    /\ gzc_inv c si s mi m (fst r) (snd r) file sp0 lo tp /\ gzc_cells m (sp0 - 16448) r4 r3 r2 r1 r0 rr
    /\ (exists jb, rw_cells usegs m (sp0 - 16448 + 16) [CB 16384 jb]).

(** A write handle's precondition survives a call that keeps what the handle owns. *)
Lemma wpre_keeps : forall (s s' : GSt) (m m' : mem) (file : Z) (g : G),
  wpre' s m file (Some g) -> keeps usegs (fp_of gaddr (owned' (Some g))) m m' -> wpre' s' m' file (Some g).
Proof.
  intros s s' m m' file g H Hk.
  destruct H as [(H1 & H2) | (H1 & H3)].
  - left. split; [| exact H2].
    exact (gzf_keeps gaddr MgU.GzInst.GzZrdU.gr_zrdU (IInstRUi.zriUI gaddr) gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks
             grW_zrd_keep_law grW_zri_keep_law s s' m m' file g H1 (proj1 (H2 g eq_refl)) Hk).
  - destruct (H3 g eq_refl) as (Hw & Hs & Hr). right. split; [| exact H3].
    destruct H1 as [H1|(H1 & H4)].
    + left. exact (gzf_keeps gaddr MgU.GzInst.GzZrdU.gr_zrdU (IInstRUi.zriUI gaddr) gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks
                     grW_zrd_keep_law grW_zri_keep_law s s' m m' file g H1 Hs Hk).
    + right. split; [| exact H4].
      (* zlib 1.4 (      , 2026-11-12): the 1.4 tree's [gzf_e] is at     's relation ([GzStale.gzf_rel_e]); on a
         handle that is not short ([src_ok]) it is [gzf] at the open flag both ways (GzContractsE's [gzf_e_to_ex] /
         [gzf_e_of_ex]), where [gzf_keeps] applies as before (MU: at gr_zrdEU / gr_zrdU / zriUI) *)
      apply gzf_e_of_ex.
      refine (gzf_keeps gaddr MgU.GzInst.GzZrdU.gr_zrdEU (IInstRUi.zriUI gaddr) gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks
                grE_zrdE_keep grW_zri_keep_law s s' m m' file g _ Hs Hk).
      eapply gzf_e_to_ex with (zrd := MgU.GzInst.GzZrdU.gr_zrdU); [exact H1|].
      intros g0 E. injection E as <-. exact (src_ok_long_a g Hs).
Qed.


(** fread(buf, 1, BUFLEN, in) and ferror(in) at 0x16878, then (beqz) the loop head 0x1685c. *)
Lemma gzc_read : forall (Kp : list Z * mfile -> M GSt (mfile * option G)) (Q : mfile * option G -> GSt -> machine_state -> Prop)
    (c : gcl) (si s : GSt) (mi m : mem) (fin0 fin : mfile) (out : option G) (file sp0 lo : Z)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (r4 r3 r2 r1 r0 rr : word) (F : bvmap 5 word) (fc : bv 32),
  mf_ptr fin = mf_ptr fin0 -> mf_fd fin = mf_fd fin0 -> 3 <= mf_fd fin0 < 2 ^ 31 ->
  sp0 mod 16 = 0 -> gzc_room lo (sp0 - 16448) -> sp0 <= cl_B c -> sp0 <= 2 ^ 47 ->
  gzc_inv c si s mi m fin out file sp0 lo tp -> gzc_cells m (sp0 - 16448) r4 r3 r2 r1 r0 rr ->
  (exists jb, rw_cells usegs m (sp0 - 16448 + 16) [CB 16384 jb]) -> frm0 fc ->
  (forall (bs : list Z) (fin' : mfile) (s' : GSt) (m' : mem)
          (ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32),
     mf_ptr fin' = mf_ptr fin0 -> mf_fd fin' = mf_fd fin0 ->
     gzc_inv c si s' mi m' fin' out file sp0 lo tp -> gzc_cells m' (sp0 - 16448) r4 r3 r2 r1 r0 rr ->
     gzc_buf m' (sp0 - 16448) bs -> frm0 fc' ->
     implM usegs (Kp (bs, fin')) s' Q
       (MS (mkR ra' (wz (sp0 - 16448)) gp tp t0' t1' t2' (wz file) (wz (mf_addr fin0)) a0' a1' a2' a3' a4' a5' a6' a7'
                (wz RSTDERR) (wz FMT_ERROR) (wz (zlen bs)) s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F' (wz (symaddr (Symbols.Ubsan.s_gz_compress + 0x98)%Z)) fc'
           None m' (seg_rom usegs))) ->
  implM usegs (mbind (mg_fread fin MG_BUFLEN) Kp) s Q
    (MS (mkR ra (wz (sp0 - 16448)) gp tp t0 t1 t2 (wz file) (wz (mf_addr fin0)) a0 a1 a2 a3 a4 a5 a6 a7
             (wz RSTDERR) (wz FMT_ERROR) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Ubsan.s_gz_compress + 0xb4)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros Kp Q c si s mi m fin0 fin out file sp0 lo ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 r4 r3 r2 r1 r0 rr F fc Ep Efd Hfd Hsp Hroom HB H47 Hinv Hcells Hbuf Hfc K.
  pose proof gW_env_laws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono
                             & Labove & Lcsep & Lcw).
  destruct Hinv as (Henv & Hwp & Hmd & Hnn & Hrf & Hbyt & Hwr & Hofl & Herr & Hfrm).
  destruct Hcells as (Hj & Hev & Hsv).
  destruct Hroom as (Hr1 & Hr2 & Hr3 & Hr4 & Hr5 & Hr6 & Hr7 & Hr8).
  remember (sp0 - 16448) as sp2 eqn:Esp2.
  destruct (genvW_nums _ _ _ _ _ _ _ Henv) as (NGT & NAC & NLO & NB & NB62 & N47 & NTP).
  unfold GLOBALS_TOP in NGT. rewrite unsigned_lit in NLO, NB, N47 by lia.
  assert (Hma : mf_addr fin = mf_addr fin0) by (unfold mf_addr; rewrite Ep; reflexivity).
  destruct out as [g|]; [| exfalso; apply Hnn; reflexivity].
  (* fread *)
  unfold implM. apply impl_from_evt.
  do 5 zstep. ileave.
  eapply implM_bind.
  { pose proof (HFR fin (sp2 + 16) 16384 s ltac:(rewrite Efd; exact Hfd) Hwr ltac:(lia)) as HR.
    unfold call_contract in HR. eapply HR.
    - apply genvW_split. apply (Lperm c s m (owned' (Some g) ++ mf_blk fin)); [apply Permutation_app_comm| exact Henv].
    - split; [reflexivity|]. split; [exact Hrf|]. split; [exact Hbyt|].
      split; [destruct Hbuf as [jb Hb]; exists jb; exact Hb|].
      split; [rewrite unsigned_lit by lia; lia|]. split; [lia|].
      split; [first [lia | (unfold cl_add; cbn [cl_B]; lia)]|].
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity| rewrite Hma; reflexivity].
    - rewrite unsigned_lit by lia. lia.
    - rewrite unsigned_lit by lia. rewrite Esp2. replace (sp0 - 16448) with (sp0 + (-1028) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    - exact Hfc. }
  intros [bs fin'] s' ms' Hpost.
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc'
                     & m' & Ems & Hfc' & Henv' & Hfr & Hkp & HR').
  subst ms'. cbn [fst snd] in HR'.
  destruct HR' as (Ha0 & Hlen & Hbuf' & Ep' & Efd' & Ewr' & Hrf' & Hrk & Hbs & Hbyt').
  subst b0.
  replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_gz_compress + 0xc8)%Z))) with (wz (symaddr (Symbols.Ubsan.s_gz_compress + 0xc8)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  (* the world after fread *)
  apply genvW_split in Henv'.
  apply (Lperm _ _ _ _ (owned' (Some g) ++ mf_blk fin)) in Henv'; [| apply Permutation_app_comm].
  assert (Emb : mf_blk fin' = mf_blk fin) by (unfold mf_blk; rewrite Ep', Ep; reflexivity).
  assert (Ema : mf_addr fin' = mf_addr fin0) by (unfold mf_addr; rewrite Ep', Ep; reflexivity).
  pose proof (gframeW_add _ _ _ _ _ _ _ _ Hfr) as Hfr1.
  assert (Hwp' : wpre' s' m' file (Some g)).
  { apply (wpre_keeps s s' m m' file g Hwp).
    apply (keeps_add_gframeW (owned' (Some g)) c s s' m m' (wz sp2) _ Hfr).
    intros a Ha. assert (Ha' : ~ outside (fp_of gaddr (owned' (Some g) ++ mf_blk fin)) a)
      by (intros Ho; apply Ha; rewrite fp_of_app in Ho; exact (outside_app_l _ _ _ Ho)).
    destruct (genvW_fp _ _ _ _ _ _ _ a Henv Ha') as [A1 A2]. cbn [outside]. split; [lia| exact I]. }
  assert (Hst' : ofl_cells m' (mf_addr fin) /\ stderr_wfileE m').
  { apply (statics_afterE _ _ _ m m' _ _ _ Hfr1); try assumption; intros a Ha; cbn [outside];
      unfold OFL_LOCK in *; (split; [lia| exact I]). }
  destruct Hst' as [Hofl' Herr'].
  assert (Hfr0 : gframeW c s s' m m' (wz sp0) GZU_X0).
  { apply (gframeW_upE c s m (owned' (Some g) ++ mf_blk fin) (wz sp2) tp lo s s' m m' (wz sp0) (wz sp2)
             [(sp2 + 16, sp2 + 16 + 16384)] GZU_X0); [exact Henv | exact Hfr1 | rewrite !unsigned_lit by lia; lia |].
    intros x _ Hx. rewrite unsigned_lit in Hx by lia. cbn [outside]. split; [lia| exact I]. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfrm Hfr0) as Hfrm'.
  assert (Hcells' : gzc_cells m' sp2 r4 r3 r2 r1 r0 rr).
  { split; [| split].
    - destruct Hj as [j Hj]. exists j. apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr1 Hj); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. cbn [cells_size csize Nat.add] in Ha. cbn [outside]. split; [lia| exact I].
    - destruct Hev as [v Hev]. exists v. apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr1 Hev); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. cbn [cells_size csize Nat.add] in Ha. cbn [outside]. split; [lia| exact I].
    - apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr1 Hsv); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. cbn [cells_size csize Nat.add] in Ha. cbn [outside]. split; [lia| exact I]. }
  (* ferror(in): 0, not a model step *)
  unfold implM. apply impl_from_evt.
  do 3 zstep. ileave.
  apply (implM_insert 0).
  eapply implM_bind.
  { pose proof (HFE fin') as HR. unfold call_contract in HR. eapply HR.
    - rewrite Emb. apply genvW_split. apply (Lperm c s' m' (owned' (Some g) ++ mf_blk fin)); [apply Permutation_app_comm| exact Henv'].
    - split; [exact Hrf'| rewrite Ema, <- Hma; reflexivity].
    - rewrite unsigned_lit by lia. lia.
    - rewrite unsigned_lit by lia. rewrite Esp2. replace (sp0 - 16448) with (sp0 + (-1028) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    - exact Hfc'. }
  intros u s'' ms'' Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F'' & fc''
                     & m'' & Ems & Hfc'' & Henv'' & Hfr' & Hkp' & (He0 & Hrf'')).
  subst ms'' e0.
  replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_gz_compress + 0xd4)%Z))) with (wz (symaddr (Symbols.Ubsan.s_gz_compress + 0xd4)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  apply genvW_split in Henv''. rewrite Emb in Henv''.
  apply (Lperm _ _ _ _ (owned' (Some g) ++ mf_blk fin)) in Henv''; [| apply Permutation_app_comm].
  pose proof (gframeW_add _ _ _ _ _ _ _ _ Hfr') as Hfr1'.
  assert (Hwp'' : wpre' s'' m'' file (Some g)).
  { apply (wpre_keeps s' s'' m' m'' file g Hwp').
    apply (keeps_add_gframeW (owned' (Some g)) c s' s'' m' m'' (wz sp2) [] Hfr'); intros; exact I. }
  assert (Hst'' : ofl_cells m'' (mf_addr fin) /\ stderr_wfileE m'').
  { apply (statics_afterE _ _ _ m' m'' _ _ _ Hfr1'); try assumption; intros; exact I. }
  destruct Hst'' as [Hofl'' Herr''].
  assert (Hfr0' : gframeW c s' s'' m' m'' (wz sp0) GZU_X0).
  { apply (gframeW_upE c s m (owned' (Some g) ++ mf_blk fin) (wz sp2) tp lo s' s'' m' m'' (wz sp0) (wz sp2) [] GZU_X0);
      [exact Henv | exact Hfr1' | rewrite !unsigned_lit by lia; lia | intros; exact I]. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfrm' Hfr0') as Hfrm''.
  assert (Hcells'' : gzc_cells m'' sp2 r4 r3 r2 r1 r0 rr).
  { destruct Hcells' as (Hj' & Hev' & Hsv'). split; [| split].
    - destruct Hj' as [j Hj']. exists j. apply (rw_cells_after _ _ _ m' m'' _ _ _ _ Hfr1' Hj');
        [rewrite unsigned_lit by lia; lia| intros; exact I].
    - destruct Hev' as [v Hev']. exists v. apply (rw_cells_after _ _ _ m' m'' _ _ _ _ Hfr1' Hev');
        [rewrite unsigned_lit by lia; lia| intros; exact I].
    - apply (rw_cells_after _ _ _ m' m'' _ _ _ _ Hfr1' Hsv'); [rewrite unsigned_lit by lia; lia| intros; exact I]. }
  assert (Hbuf'' : gzc_buf m'' sp2 bs).
  { split; [lia|]. split; [exact Hbs|]. destruct Hbuf' as [jd Hb]. exists jd.
    apply (rw_cells_after _ _ _ m' m'' _ _ _ _ Hfr1' Hb); [rewrite unsigned_lit by lia; lia| intros; exact I]. }
  (* beqz a0: on to the loop head *)
  unfold implM. apply impl_from_evt.
  zstep. first [if_lit | idtac]. ileave.
  subst sp2.
  apply (K bs fin' s'' m''); try assumption.
  - rewrite Ep', Ep. reflexivity.
  - rewrite Efd', Efd. reflexivity.
  - split; [rewrite Emb; exact Henv''|]. split; [exact Hwp''|]. split; [exact Hmd|]. split; [discriminate|].
    split; [exact Hrf''|]. split; [exact Hbyt'|]. split; [rewrite Ewr'; exact Hwr|].
    split; [unfold mf_addr; rewrite Ep'; exact Hofl''|]. split; [exact Herr''| exact Hfrm''].
Qed.


Lemma wr_handle_ok_true : forall g : G, wr_handle_ok (Some g) = true -> src_ok g /\ room_ok g.
Proof.
  intros g H. cbn [wr_handle_ok] in H. apply andb_prop in H as [H1 H2]. split.
  - intros Hn. apply orb_prop in H1 as [H1|H1]; [apply Z.eqb_eq in H1; contradiction|].
    destruct (s_src (g_strm g)) as [off|bs off]; [exists off; reflexivity| discriminate H1].
  - intros Hs Hn. apply orb_prop in H2 as [H2|H2]; [apply orb_prop in H2 as [H2|H2]|].
    + apply Z.eqb_eq in H2. contradiction.
    + apply Z.eqb_eq in H2. contradiction.
    + apply Z.leb_le in H2. exact H2.
Qed.

(** gz_post at the W env, weakened in its result relation. *)
Lemma gz_postW_mono : forall {A : Type} (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : gcl) (s : GSt)
    (m : mem) (lo : Z) (X K : list (Z * Z)) (O' : A -> list (gptr * Z)) (R R' : A -> GSt -> mem -> word -> Prop)
    (r : A) (s' : GSt) (ms' : machine_state),
  gz_post usegs genvW gframeW ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R r s' ms' ->
  (forall r0 s0' m0 a0, R r0 s0' m0 a0 -> R' r0 s0' m0 a0) ->
  gz_post usegs genvW gframeW ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R' r s' ms'.
Proof.
  intros A ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R R' r s' ms' H HR.
  destruct H as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & m' & E & H1 & H2 & H3
                 & H4 & H5).
  exists t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F, fc, m'.
  split; [exact E|]. split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4| exact (HR _ _ _ _ H5)].
Qed.

(** error(gzerror(out, &err)) at 0x168a0 (after a short gzwrite), then (j 0x16878) the next read. *)
Lemma gzc_gzerr : forall (fuel : nat) (Q : mfile * option G -> GSt -> machine_state -> Prop)
    (c : gcl) (si s : GSt) (mi m : mem) (fin0 fin : mfile) (g : G) (file sp0 lo : Z)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (r4 r3 r2 r1 r0 rr : word) (F : bvmap 5 word) (fc : bv 32),
  mf_ptr fin = mf_ptr fin0 -> sp0 mod 16 = 0 -> gzc_room lo (sp0 - 16448) -> sp0 <= cl_B c -> sp0 <= 2 ^ 47 ->
  gzc_inv c si s mi m fin (Some g) file sp0 lo tp -> gzc_cells m (sp0 - 16448) r4 r3 r2 r1 r0 rr ->
  (exists jb, rw_cells usegs m (sp0 - 16448 + 16) [CB 16384 jb]) -> frm0 fc ->
  (forall (s' : GSt) (m' : mem) (ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s4' t3' t4' t5' t6' : word)
          (F' : bvmap 5 word) (fc' : bv 32),
     gzc_inv c si s' mi m' fin (Some g) file sp0 lo tp -> gzc_cells m' (sp0 - 16448) r4 r3 r2 r1 r0 rr ->
     (exists jb, rw_cells usegs m' (sp0 - 16448 + 16) [CB 16384 jb]) -> frm0 fc' ->
     implM usegs (mg_compress_loop gops gfuel fuel fin (Some g)) s' Q
       (MS (mkR ra' (wz (sp0 - 16448)) gp tp t0' t1' t2' (wz file) (wz (mf_addr fin0)) a0' a1' a2' a3' a4' a5' a6' a7'
                (wz RSTDERR) (wz FMT_ERROR) s4' s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F' (wz (symaddr (Symbols.Ubsan.s_gz_compress + 0xb4)%Z)) fc' None m'
           (seg_rom usegs))) ->
  implM usegs (mbind (mg_error (fst (GzLib.gzerror (Some g)))) (fun _ => mg_compress_loop gops gfuel fuel fin (Some g)))
    s Q
    (MS (mkR ra (wz (sp0 - 16448)) gp tp t0 t1 t2 (wz file) (wz (mf_addr fin0)) a0 a1 a2 a3 a4 a5 a6 a7
             (wz RSTDERR) (wz FMT_ERROR) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Ubsan.s_gz_compress + 0xdc)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros fuel Q c si s mi m fin0 fin g file sp0 lo ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 r4 r3 r2 r1 r0 rr F fc Ep Hsp Hroom HB H47 Hinv Hcells Hbuf Hfc K.
  pose proof gW_env_laws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono
                             & Labove & Lcsep & Lcw).
  destruct Hinv as (Henv & Hwp & Hmd & Hnn & Hrf & Hbyt & Hwr & Hofl & Herr & Hfrm).
  destruct Hcells as (Hj & Hev & Hsv).
  destruct Hroom as (Hr1 & Hr2 & Hr3 & Hr4 & Hr5 & Hr6 & Hr7 & Hr8).
  remember (sp0 - 16448) as sp2 eqn:Esp2.
  destruct (genvW_nums _ _ _ _ _ _ _ Henv) as (NGT & NAC & NLO & NB & NB62 & N47 & NTP).
  unfold GLOBALS_TOP in NGT. rewrite unsigned_lit in NLO, NB, N47 by lia.
  assert (Hma : mf_addr fin = mf_addr fin0) by (unfold mf_addr; rewrite Ep; reflexivity).
  destruct (genvW_blk _ _ _ _ _ _ _ (mf_ptr fin) FILE_BLOCK Henv ltac:(apply in_or_app; right; left; reflexivity))
    as (HF0 & _ & HFlo).
  change (gaddr (mf_ptr fin)) with (mf_addr fin) in HF0, HFlo. unfold FILE_BLOCK in HFlo.
  assert (Hsrc : src_okf (Some g)).
  { intros g0 E. injection E as <-. destruct Hwp as [(_ & Ha)|(_ & Hw)]; [exact (proj1 (Ha g eq_refl))|].
    exact (proj1 (proj2 (Hw g eq_refl))). }
  assert (HE : sp2 + 12 <> 0) by lia.
  set (E := sp2 + 12) in *.
  set (R' := fun (r : option (list Z) * option Z) (s' : GSt) (m' : mem) (a0' : word) =>
               wpre' s' m' file (Some g)
               /\ match snd r with
                  | Some e => E <> 0 -> rw_cells usegs m' E [C4 (gzw e)]
                  | None => E <> 0 -> exists v, rw_cells usegs m' E [C4 v]
                  end
               /\ match fst r with
                  | None => a0' = wz 0
                  | Some bs => a0' = wz (errmsg_at gaddr (Some g))
                               /\ bytes_at usegs m' (errmsg_at gaddr (Some g)) (gz_bytes (bs ++ [0]))
                  end).
  (* gzerror(out, &err) *)
  unfold implM. apply impl_from_evt.
  do 3 zstep. ileave.
  apply (implM_insert (GzLib.gzerror (Some g))).
  apply (implM_bind usegs _ _ s
           (fun r s' ms' =>
              gz_post usegs genvW gframeW (wz (symaddr (Symbols.Ubsan.s_gz_compress + 0xe8)%Z)) (wz sp2) gp tp (wz file) (wz (mf_addr fin0)) (wz RSTDERR)
                (wz FMT_ERROR) s4 s5 s6 s7 s8 s9 s10 s11 (cl_add (mf_blk fin) c) s m lo
                (if E =? 0 then [] else [(E, E + 4)]) [] (fun _ => owned' (Some g)) R' r s' ms'
              /\ tleaf (mret (GzLib.gzerror (Some g)) s) (Ok (r, s')))).
  { apply implM_reach.
    destruct Hwp as [(Hgz & Hapi)|(Hwf & Hw)].
    - pose proof (grE_gzerror2_u vsnprintf (Some g) file E Hsrc) as HR.
      unfold gz_contract, call_contract in HR.
      eapply implM_mono.
      + eapply HR.
        * apply genvW_split. exact Henv.
        * split; [split; [exact Hgz| reflexivity]|]. split; [reflexivity|].
          intros _. split.
          -- (*         (TL 05:20Z item 2): U6's gzerror client is aclient gclientW: also E mod 4 = 0 *)
             unfold UGzLeaf.aclient. split; [split; [left; rewrite unsigned_lit by lia; unfold cl_add; cbn [cl_B]; unfold E; lia|]|].
             ++ unfold loc_away, LOCALE_CELL, RATP, E. lia.
             ++ unfold E. rewrite Esp2. clear - Hsp. Z.div_mod_to_equations. lia.
          -- exact Hev.
        * rewrite unsigned_lit by lia. vm_compute (MgU.GzH.GzStackTableMU.gzio_stack_of_mu FGzerror). lia.
        * rewrite unsigned_lit by lia. rewrite Esp2. replace (sp0 - 16448) with (sp0 + (-1028) * 16) by lia.
          rewrite Z.mod_add by lia. exact Hsp.
        * exact Hfc.
      + intros r s' ms' H. apply (gz_postW_mono _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H).
        intros rx sx mx ax H0. destruct H0 as (H1 & H2 & H3). split; [left; split; [exact H1| exact Hapi]|].
        split; assumption.
    - pose proof (gwE_gzerror2_u vsnprintf (Some g) file E Hsrc) as HR.
      unfold gz_contract, call_contract in HR.
      eapply implM_mono.
      + eapply HR.
        * apply genvW_split. exact Henv.
        * split; [exact Hwf|]. split; [reflexivity|]. split; [reflexivity|].
          intros _. split.
          -- (*         (TL 05:20Z item 2): U6's gzerror client is aclient gclientW: also E mod 4 = 0 *)
             unfold UGzLeaf.aclient. split; [split; [left; rewrite unsigned_lit by lia; unfold cl_add; cbn [cl_B]; unfold E; lia|]|].
             ++ unfold loc_away, LOCALE_CELL, RATP, E. lia.
             ++ unfold E. rewrite Esp2. clear - Hsp. Z.div_mod_to_equations. lia.
          -- exact Hev.
        * rewrite unsigned_lit by lia. vm_compute (MgU.GzH.GzStackTableMU.gzio_stack_of_mu FGzerror). lia.
        * rewrite unsigned_lit by lia. rewrite Esp2. replace (sp0 - 16448) with (sp0 + (-1028) * 16) by lia.
          rewrite Z.mod_add by lia. exact Hsp.
        * exact Hfc.
      + intros r s' ms' H. apply (gz_postW_mono _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H).
        intros rx sx mx ax H0. destruct H0 as (H1 & H2 & H3). split; [right; split; [exact H1| exact Hw]|].
        split; assumption. }
  intros r s' ms' [Hpost Hleaf].
  unfold mret in Hleaf. cbn [tleaf] in Hleaf. injection Hleaf as Er Es. subst r s'.
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc'
                     & m' & Ems & Hfc' & Henv' & Hfr & Hkp & (Hwp' & Herrc & Hmsg)).
  subst ms'.
  (* the message in error()'s shape, before the handle's blocks go back to the client *)
  assert (Hmsg' : msg_atS m' sp2 stk_fprintf (fst (GzLib.gzerror (Some g))) b0).
  { apply (gzerr_msg_atS _ s m' (wz sp2) tp lo sp2 stk_fprintf g b0 Henv' (HMSw s m' file g Hwp' (Hmd g eq_refl)));
      [lia| exact Hmsg]. }
  assert (E0 : (E =? 0) = false) by (apply Z.eqb_neq; unfold E; lia). rewrite E0 in Hfr. cbv iota in Hfr.
  replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_gz_compress + 0xe8)%Z))) with (wz (symaddr (Symbols.Ubsan.s_gz_compress + 0xe8)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  (* the world after gzerror *)
  apply genvW_split in Henv'.
  pose proof (gframeW_add _ _ _ _ _ _ _ _ Hfr) as Hfr1.
  assert (Hrf' : rf m' fin).
  { apply (rf_agree m m' fin Hrf).
    { apply (tid_agree_after _ _ _ m m' _ _ Hfr1). intros a Ha. cbn [outside]. unfold E, RATP in *. split; [lia| exact I]. }
    apply (agree_gframeW _ _ _ m m' _ _ _ _ Hfr); [lia | unfold FILE_BLOCK; lia|].
    intros a Ha. split.
    - apply (gkept_add (mf_blk fin) c _ (mf_ptr fin) FILE_BLOCK a); [left; reflexivity| exact Ha].
    - cbn [outside]. unfold FILE_BLOCK in Ha. unfold E. split; [lia| exact I]. }
  assert (Hst' : ofl_cells m' (mf_addr fin) /\ stderr_wfileE m').
  { apply (statics_afterE _ _ _ m m' _ _ _ Hfr1); try assumption; intros a Ha; cbn [outside];
      unfold OFL_LOCK, E in *; (split; [lia| exact I]). }
  destruct Hst' as [Hofl' Herr'].
  assert (Hfr0 : gframeW c s s m m' (wz sp0) GZU_X0).
  { apply (gframeW_upE c s m (owned' (Some g) ++ mf_blk fin) (wz sp2) tp lo s s m m' (wz sp0) (wz sp2)
             [(E, E + 4)] GZU_X0); [exact Henv | exact Hfr1 | rewrite !unsigned_lit by lia; lia |].
    intros x _ Hx. rewrite unsigned_lit in Hx by lia. cbn [outside]. unfold E. split; [lia| exact I]. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfrm Hfr0) as Hfrm'.
  assert (Hcells' : gzc_cells m' sp2 r4 r3 r2 r1 r0 rr).
  { split; [| split].
    - destruct Hj as [j Hj]. exists j. apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr1 Hj); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. cbn [cells_size csize Nat.add] in Ha. cbn [outside]. unfold E. split; [lia| exact I].
    - revert Herrc. lazymatch goal with |- (match ?x with _ => _ end) -> _ => destruct x as [e|] end; intros Herrc.
      + exists (gzw e). exact (Herrc HE).
      + exact (Herrc HE).
    - apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr1 Hsv); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. cbn [cells_size csize Nat.add] in Ha. cbn [outside]. unfold E. split; [lia| exact I]. }
  assert (Hbuf' : exists jb, rw_cells usegs m' (sp2 + 16) [CB 16384 jb]).
  { destruct Hbuf as [jb Hb]. exists jb. apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr1 Hb); [rewrite unsigned_lit by lia; lia|].
    intros a Ha. cbn [outside]. unfold E. split; [lia| exact I]. }
  (* error(msg) *)
  unfold implM. apply impl_from_evt.
  do 5 zstep. ileave.
  eapply implM_bind.
  { pose proof (HER (fst (GzLib.gzerror (Some g))) s) as HR. unfold call_contract in HR.
    eapply HR.
    - apply genvW_split. rewrite app_nil_l. exact Henv'.
    - split; [reflexivity|]. split; [exact (stderr_wfileE_wfile _ Herr')|]. split; [reflexivity|]. split; [reflexivity|].
      split; [reflexivity|]. rewrite unsigned_lit by lia. exact Hmsg'.
    - rewrite unsigned_lit by lia. lia.
    - rewrite unsigned_lit by lia. rewrite Esp2. replace (sp0 - 16448) with (sp0 + (-1028) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    - exact Hfc'. }
  intros [] s' ms' Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F'' & fc''
                     & m'' & Ems & Hfc'' & Henv'' & Hfr' & Hkp' & Herr'' & Hrk).
  subst ms'.
  replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_gz_compress + 0xfc)%Z))) with (wz (symaddr (Symbols.Ubsan.s_gz_compress + 0xfc)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  apply genvW_split in Henv''. rewrite app_nil_l in Henv''.
  pose proof (gframeW_add _ _ _ _ _ _ _ _ Hfr') as Hfr1'.
  assert (Hst : forall a, lo <= a -> outside MG_STDERR_IV a)
    by (intros a Ha; unfold MG_STDERR_IV; cbn [outside]; split; [lia| exact I]).
  assert (Hheap : forall a, ~ outside (fp_of gaddr (owned' (Some g) ++ mf_blk fin)) a -> outside MG_STDERR_IV a).
  { intros a Ha. destruct (genvW_fp _ _ _ _ _ _ _ a Henv Ha) as [A1 A2]. unfold MG_STDERR_IV. cbn [outside].
    split; [lia| exact I]. }
  assert (Hwp'' : wpre' s' m'' file (Some g)).
  { apply (wpre_keeps s s' m' m'' file g Hwp').
    assert (Hk : keeps usegs (fp_of gaddr (owned' (Some g) ++ mf_blk fin)) m' m'')
      by (apply (keeps_add_gframeW _ c s s' m' m'' (wz sp2) MG_STDERR_IV Hfr'); exact Hheap).
    apply (keeps_incl usegs _ _ m' m'' Hk). rewrite fp_of_app. apply incl_appl. apply incl_refl. }
  assert (Hrf'' : rf m'' fin).
  { apply (rf_agree m' m'' fin Hrf').
    { apply (tid_agree_after _ _ _ m' m'' _ _ Hfr1'). exact tid_out_stderr. }
    apply (agree_gframeW _ _ _ m' m'' _ _ _ _ Hfr'); [lia | unfold FILE_BLOCK; lia|].
    intros a Ha. split.
    - apply (gkept_add (owned' (Some g) ++ mf_blk fin) c _ (mf_ptr fin) FILE_BLOCK a);
        [apply in_or_app; right; left; reflexivity| exact Ha].
    - unfold FILE_BLOCK in Ha. unfold MG_STDERR_IV. cbn [outside].
      pose proof (genvW_blk_img _ _ _ _ _ _ _ (mf_ptr fin) FILE_BLOCK Henv ltac:(apply in_or_app; right; left; reflexivity))
        as HFimg. change (gaddr (mf_ptr fin)) with (mf_addr fin) in HFimg. unfold FILE_BLOCK in HFimg.
      split; [lia| exact I]. }
  assert (Hofl'' : ofl_cells m'' (mf_addr fin)).
  { apply (ofl_cells_agree m' m'' _ Hofl'). apply (agree_gframeW _ _ _ m' m'' _ _ _ _ Hfr1'); [unfold OFL_LOCK; lia| unfold OFL_LOCK; lia|].
    intros a Ha. split; [exact (gkept_ofl c _ a Ha)|]. unfold MG_STDERR_IV, OFL_LOCK in *. cbn [outside]. split; [lia| exact I]. }
  assert (Hfr0' : gframeW c s s' m' m'' (wz sp0) GZU_X0).
  { apply (gframeW_upE c s m (owned' (Some g) ++ mf_blk fin) (wz sp2) tp lo s s' m' m'' (wz sp0) (wz sp2) MG_STDERR_IV
             GZU_X0); [exact Henv | exact Hfr1' | rewrite !unsigned_lit by lia; lia |].
    intros x Hx _. unfold GZU_X0, MG_STDERR_IV in *. cbn [outside app] in *. tauto. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfrm' Hfr0') as Hfrm''.
  assert (Hcells'' : gzc_cells m'' sp2 r4 r3 r2 r1 r0 rr).
  { destruct Hcells' as (Hj' & Hev' & Hsv'). split; [| split].
    - destruct Hj' as [j Hj']. exists j. apply (rw_cells_after _ _ _ m' m'' _ _ _ _ Hfr1' Hj'); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. apply Hst. lia.
    - destruct Hev' as [v Hev']. exists v. apply (rw_cells_after _ _ _ m' m'' _ _ _ _ Hfr1' Hev'); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. apply Hst. lia.
    - apply (rw_cells_after _ _ _ m' m'' _ _ _ _ Hfr1' Hsv'); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. apply Hst. lia. }
  assert (Hbuf'' : exists jb, rw_cells usegs m'' (sp2 + 16) [CB 16384 jb]).
  { destruct Hbuf' as [jb Hb]. exists jb. apply (rw_cells_after _ _ _ m' m'' _ _ _ _ Hfr1' Hb); [rewrite unsigned_lit by lia; lia|].
    intros a Ha. apply Hst. lia. }
  (* j 0x16878 *)
  unfold implM. apply impl_from_evt.
  zstep. ileave.
  subst sp2.
  apply (K s' m''); try assumption.
  split; [exact Henv''|]. split; [exact Hwp''|]. split; [exact Hmd|]. split; [discriminate|].
  split; [exact Hrf''|]. split; [exact Hbyt|]. split; [exact Hwr|]. split; [exact Hofl''|].
  split; [exact Herr''| exact Hfrm''].
Qed.

(** Two byte cells are one. *)
Lemma cb2_one : forall m A n1 n2 l1 l2, rw_cells usegs m A [CB n1 l1; CB n2 l2] ->
  rw_cells usegs m A [CB (n1 + n2) (l1 ++ l2)].
Proof.
  intros m A n1 n2 l1 l2 H. apply (rw_cells_merge usegs m A [] [CB n1 l1; CB n2 l2] []) in H.
  cbn [app cells_size csize cells_bytes cbytes] in H. rewrite Nat.add_0_r, app_nil_r in H. exact H.
Qed.

(** buf, whatever it holds, as one block. *)
Lemma gzc_buf_full : forall m sp2 bs, gzc_buf m sp2 bs -> exists jb, rw_cells usegs m (sp2 + 16) [CB 16384 jb].
Proof.
  intros m sp2 bs (Hl & _ & jd & Hb). apply cb2_one in Hb. exists (to_bytes bs ++ jd).
  assert (E : (length bs + (Z.to_nat 16384 - length bs))%nat = 16384%nat).
  { unfold zlen in Hl. rewrite Nat.add_comm, Nat.sub_add; [reflexivity|].
    apply Nat2Z.inj_le. rewrite Z2Nat.id by lia. lia. }
  rewrite E in Hb. exact Hb.
Qed.

(** buf's first [length bs] bytes, for gzwrite. *)
Lemma gzc_buf_bytes : forall m sp2 bs, gzc_buf m sp2 bs -> bytes_at usegs m (sp2 + 16) (gz_bytes bs).
Proof.
  intros m sp2 bs (_ & _ & jd & Hb).
  change [CB (length bs) (to_bytes bs); CB (Z.to_nat 16384 - length bs) jd]
    with ([CB (length bs) (to_bytes bs)] ++ [CB (Z.to_nat 16384 - length bs) jd]) in Hb.
  apply MgU.P.F_fwritex.rw_cells_app in Hb as [Hb _]. apply rw_cells_bytes_at in Hb.
  cbn [cells_bytes cbytes] in Hb. rewrite app_nil_r in Hb. exact Hb.
Qed.

(** werr's handle facts hold of the result itself. *)
Lemma werr_self : forall g g' : G, werr g g' -> werr g' g'.
Proof.
  intros g g' (Ho & Hr). split; [| exact Hr]. destruct Ho as [He _]. split; [exact He| right; reflexivity].
Qed.

(** A signed C value against a nonnegative one, through their 64-bit patterns. *)
Lemma bv_eqb_wz_nn : forall v z, - 2 ^ 63 <= v < 2 ^ 63 -> 0 <= z < 2 ^ 63 -> bv_eqb (wz v) (wz z) = (v =? z).
Proof.
  intros v z Hv Hz. destruct (Z.eqb_spec v z) as [->|Hne]; [unfold bv_eqb; apply Z.eqb_refl|].
  unfold bv_eqb. apply Z.eqb_neq. rewrite !unsigned_lit_wrap. rewrite (Z.mod_small z) by lia.
  intros E. apply Hne. destruct (Z.leb_spec 0 v) as [Hp|Hn].
  - rewrite Z.mod_small in E by lia. exact E.
  - assert (E2 : (v + 2 ^ 64) mod 2 ^ 64 = z).
    { rewrite <- (Z.mod_add (v + 2 ^ 64) (-1) (2 ^ 64)) by lia. replace (v + 2 ^ 64 + -1 * 2 ^ 64) with v by lia.
      exact E. }
    rewrite Z.mod_small in E2 by lia. lia.
Qed.

(** The loop head 0x1685c after a read of [bs]: no bytes end the loop (0x168c4); else gzwrite(out, buf, len), then
    (bne) error(gzerror) at 0x168a0 and on, or straight on, to the next read at 0x16878, which [IH] takes. *)
Lemma gzc_body : forall (fuel : nat) (c : gcl) (si s : GSt) (mi m : mem) (fin0 fin : mfile) (out : option G)
    (file sp0 lo : Z) (bs : list Z)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (r4 r3 r2 r1 r0 rr : word) (F : bvmap 5 word) (fc : bv 32),
  mf_ptr fin = mf_ptr fin0 -> mf_fd fin = mf_fd fin0 ->
  sp0 mod 16 = 0 -> gzc_room lo (sp0 - 16448) -> sp0 <= cl_B c -> sp0 <= 2 ^ 47 ->
  16384 * Z.of_nat (S fuel) <= POS_MAX -> gz_room out (16384 * Z.of_nat (S fuel)) ->
  gzc_inv c si s mi m fin out file sp0 lo tp -> gzc_cells m (sp0 - 16448) r4 r3 r2 r1 r0 rr ->
  gzc_buf m (sp0 - 16448) bs -> frm0 fc ->
  (forall (out' : option G) (s' : GSt) (m' : mem)
          (ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s4' t3' t4' t5' t6' : word) (F' : bvmap 5 word)
          (fc' : bv 32),
     gz_room out' (16384 * Z.of_nat fuel) ->
     gzc_inv c si s' mi m' fin out' file sp0 lo tp -> gzc_cells m' (sp0 - 16448) r4 r3 r2 r1 r0 rr ->
     (exists jb, rw_cells usegs m' (sp0 - 16448 + 16) [CB 16384 jb]) -> frm0 fc' ->
     implM usegs (mg_compress_loop gops gfuel fuel fin out') s'
       (gzc_exit c si mi file fin0 sp0 lo gp tp s5 s6 s7 s8 s9 s10 s11 r4 r3 r2 r1 r0 rr)
       (MS (mkR ra' (wz (sp0 - 16448)) gp tp t0' t1' t2' (wz file) (wz (mf_addr fin0)) a0' a1' a2' a3' a4' a5' a6'
                a7' (wz RSTDERR) (wz FMT_ERROR) s4' s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F' (wz (symaddr (Symbols.Ubsan.s_gz_compress + 0xb4)%Z)) fc' None
           m' (seg_rom usegs))) ->
  implM usegs (mg_compress_body gops gfuel fuel fin out bs) s
    (gzc_exit c si mi file fin0 sp0 lo gp tp s5 s6 s7 s8 s9 s10 s11 r4 r3 r2 r1 r0 rr)
    (MS (mkR ra (wz (sp0 - 16448)) gp tp t0 t1 t2 (wz file) (wz (mf_addr fin0)) a0 a1 a2 a3 a4 a5 a6 a7
             (wz RSTDERR) (wz FMT_ERROR) (wz (zlen bs)) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Ubsan.s_gz_compress + 0x98)%Z)) fc None m
        (seg_rom usegs)).
Proof.
  intros fuel c si s mi m fin0 fin out file sp0 lo bs ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10
    s11 t3 t4 t5 t6 r4 r3 r2 r1 r0 rr F fc Ep Efd Hsp Hroom HB H47 Hpm Hgr Hinv Hcells Hbuf Hfc IH.
  pose proof gW_env_laws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono
                             & Labove & Lcsep & Lcw).
  pose proof Hinv as (Henv & Hwp & Hmd & Hnn & Hrf & Hbyt & Hwr & Hofl & Herr & Hfrm).
  pose proof Hroom as (Hr1 & Hr2 & Hr3 & Hr4 & Hr5 & Hr6 & Hr7 & Hr8).
  pose proof Hbuf as (Hbl & Hbs & _).
  remember (sp0 - 16448) as sp2 eqn:Esp2.
  destruct (genvW_nums _ _ _ _ _ _ _ Henv) as (NGT & NAC & NLO & NB & NB62 & N47 & NTP).
  unfold GLOBALS_TOP in NGT. rewrite unsigned_lit in NLO, NB, N47 by lia.
  assert (Hma : mf_addr fin = mf_addr fin0) by (unfold mf_addr; rewrite Ep; reflexivity).
  destruct (genvW_blk _ _ _ _ _ _ _ (mf_ptr fin) FILE_BLOCK Henv ltac:(apply in_or_app; right; left; reflexivity))
    as (HF0 & _ & HFlo).
  change (gaddr (mf_ptr fin)) with (mf_addr fin) in HF0, HFlo. unfold FILE_BLOCK in HFlo.
  destruct out as [g|]; [| exfalso; apply Hnn; reflexivity].
  assert (Hz0 : 0 <= zlen bs) by (unfold zlen; lia).
  rewrite Nat2Z.inj_succ in Hpm, Hgr.
  (* sext.w s4; beqz *)
  unfold implM. apply impl_from_evt.
  zstep. zstep.
  assert (Ew : bv_swrap 32 (zlen bs + 0) = zlen bs).
  { rewrite Z.add_0_r. unfold bv_swrap, bv_wrap.
    change (bv_half_modulus 32) with (2 ^ 31). change (bv_modulus 32) with (2 ^ 32).
    rewrite Z.mod_small by lia. lia. }
  rewrite Ew. rewrite (bv_eqb_wz0 (zlen bs)) by lia.
  unfold mg_compress_body.
  destruct (Z.eqb_spec (zlen bs) 0) as [Hz|Hnz]; cbv_concl_iota.
  { (* no bytes: the loop's exit at 0x168c4 *)
    apply evt_done. ileave. apply implM_ret. apply evt_done.
    subst sp2. unfold gzc_exit.
    do 20 eexists. split; [reflexivity|]. split; [exact Hfc|]. split; [exact Ep|]. split; [exact Efd|].
    split; [exact (gz_room_le _ _ 0 Hgr ltac:(lia))|].
    split; [exact Hinv|]. split; [exact Hcells|]. exact (gzc_buf_full _ _ _ Hbuf). }
  (* gzwrite(out, buf, len) *)
  zstep. zstep. zstep. zstep. ileave.
  assert (Hgr1 : gz_room (Some g) (zlen bs)) by (apply (gz_room_le _ _ _ Hgr); lia).
  eapply implM_bind.
  { pose proof (gwE_gzwrite_u vsnprintf gfuel (Some g) file (sp2 + 16) (zlen bs) bs ltac:(lia) eq_refl Hbs Hgr1)
      as HR.
    unfold call_contract in HR. eapply HR.
    - apply genvW_split. exact Henv.
    - split; [exact Hwp|]. split; [reflexivity|]. split; [exact (gzc_buf_bytes _ _ _ Hbuf)|].
      split; [reflexivity|]. split; [reflexivity|]. split; [rewrite unsigned_lit by lia; lia|].
      split; [intros g0 _ _; exact I|]. split; lia.
    - rewrite unsigned_lit by lia. first [lia | (vm_compute (MgU.GzH.GzStackTableMU.gzio_stack_of_mu FGz_write) in *; lia)].
    - rewrite unsigned_lit by lia. rewrite Esp2. replace (sp0 - 16448) with (sp0 + (-1028) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    - exact Hfc. }
  intros [out' r] s' ms' Hpost.
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc'
                     & m' & Ems & Hfc' & Henv' & Hfr & Hkp & HR').
  subst ms'. cbn [fst snd] in HR'.
  assert (HA : b0 = gzw r /\ - 2 ^ 63 <= r < 2 ^ 63 /\ gz_step (Some g) out' (zlen bs)).
  { destruct HR' as [(Hrf0 & Hrng & Hstep & _)|(Ha & Hrng & Hstep & _)].
    - destruct Hrf0 as [Ha _]. cbn [fst snd] in *. tauto.
    - cbn [fst snd] in *. tauto. }
  destruct HA as (Ha0 & Hrng & Hstep). rewrite gzw_wz in Ha0 by lia. subst b0.
  replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_gz_compress + 0xb0)%Z))) with (wz (symaddr (Symbols.Ubsan.s_gz_compress + 0xb0)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  assert (Hn' : out' <> None) by (intros E; discriminate (proj1 Hstep E)).
  destruct out' as [g'|]; [| exfalso; apply Hn'; reflexivity].
  destruct Hstep as [_ Hstep]. destruct (Hstep g g' eq_refl eq_refl) as (Emd & _ & Hu & _).
  (* the world after gzwrite *)
  apply genvW_split in Henv'.
  pose proof (gframeW_add _ _ _ _ _ _ _ _ Hfr) as Hfr1.
  assert (Hrf' : rf m' fin).
  { apply (rf_agree m m' fin Hrf).
    { apply (tid_agree_after _ _ _ m m' _ _ Hfr1). intros; exact I. }
    apply (agree_gframeW _ _ _ m m' _ _ _ _ Hfr); [lia | unfold FILE_BLOCK; lia|].
    intros a Ha. split.
    - apply (gkept_add (mf_blk fin) c _ (mf_ptr fin) FILE_BLOCK a); [left; reflexivity| exact Ha].
    - cbn [outside]. exact I. }
  assert (Hst' : ofl_cells m' (mf_addr fin) /\ stderr_wfileE m').
  { apply (statics_afterE _ _ _ m m' _ _ _ Hfr1); try assumption; intros; exact I. }
  destruct Hst' as [Hofl' Herr'].
  assert (Hfr0 : gframeW c s s' m m' (wz sp0) GZU_X0).
  { apply (gframeW_upE c s m (owned' (Some g) ++ mf_blk fin) (wz sp2) tp lo s s' m m' (wz sp0) (wz sp2) [] GZU_X0);
      [exact Henv | exact Hfr1 | rewrite !unsigned_lit by lia; lia | intros; exact I]. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfrm Hfr0) as Hfrm'.
  assert (Hcells' : gzc_cells m' sp2 r4 r3 r2 r1 r0 rr).
  { destruct Hcells as (Hj & Hev & Hsv). split; [| split].
    - destruct Hj as [j Hj]. exists j. apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr1 Hj);
        [rewrite unsigned_lit by lia; lia| intros; exact I].
    - destruct Hev as [v Hev]. exists v. apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr1 Hev);
        [rewrite unsigned_lit by lia; lia| intros; exact I].
    - apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr1 Hsv); [rewrite unsigned_lit by lia; lia| intros; exact I]. }
  assert (Hbuf' : exists jb, rw_cells usegs m' (sp2 + 16) [CB 16384 jb]).
  { destruct (gzc_buf_full _ _ _ Hbuf) as [jb Hb]. exists jb.
    apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr1 Hb); [rewrite unsigned_lit by lia; lia| intros; exact I]. }
  assert (Hgr' : gz_room (Some g') (16384 * Z.of_nat fuel)).
  { intros g1 E. injection E as E. subst g1. specialize (Hgr g eq_refl). unfold gz_used in Hu. lia. }
  (* the model's assert: the handle holds nothing of the caller's *)
  cbv_concl_beta_iota.
  destruct (wr_handle_ok (Some g')) eqn:Hwh.
  2: { unfold massert. cbv_concl_iota. apply implM_munr_bind. }
  unfold massert. cbv_concl_iota. apply implM_retb.
  apply wr_handle_ok_true in Hwh as [Hso Hro].
  assert (Hwp' : wpre' s' m' file (Some g')).
  { destruct HR' as [(Hrf0 & _ & _ & Hapi')|(_ & _ & _ & Hwf' & g0 & g0' & E0 & E1 & Hwe)].
    - left. split; [| exact Hapi']. destruct Hrf0 as [_ Hgz]. exact Hgz.
    - (*       rerrE's handle is at [wfin_s] (wfin, or stale).  The model's assert just passed says the handle
         holds nothing of the caller's ([src_ok]), so it is not short and not the stale one *)
      cbn [fst snd] in E1. injection E1 as E1. subst g0'.
      destruct Hwf' as [Hwf'|[_ Hstale]].
      2:{ exfalso. destruct (Hstale g' eq_refl) as (Hshort & _).
          rewrite (src_ok_long_a g' Hso) in Hshort. discriminate Hshort. }
      right. split; [exact Hwf'|]. intros g1 E. injection E as E.
      subst g1. split; [exact (werr_self _ _ Hwe)|]. split; assumption. }
  assert (Hinv' : gzc_inv c si s' mi m' fin (Some g') file sp0 lo tp).
  { unfold gzc_inv. rewrite <- Esp2. split; [exact Henv'|]. split; [exact Hwp'|].
    split; [intros g1 E; injection E as E; subst g1; rewrite Emd; exact (Hmd g eq_refl)|].
    split; [discriminate|]. split; [exact Hrf'|]. split; [exact Hbyt|]. split; [exact Hwr|].
    split; [exact Hofl'| split; [exact Herr'| exact Hfrm']]. }
  (* bne a0,s4: a short write reports at 0x168a0, then the next read; a full one goes straight on *)
  unfold implM. apply impl_from_evt.
  zstep.
  rewrite (bv_eqb_wz_nn r (zlen bs)) by lia.
  destruct (Z.eqb_spec r (zlen bs)) as [Hr|Hr]; cbv [negb]; cbv_concl_iota.
  - apply evt_done. ileave. apply implM_retb.
    subst sp2. apply (IH (Some g') s' m'); assumption.
  - ileave. subst sp2.
    eapply (gzc_gzerr fuel); [exact Ep | exact Hsp | exact Hroom | exact HB | exact H47 | exact Hinv' | exact Hcells'
                             | exact Hbuf' | exact Hfc' |].
    intros s'' m'' ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s4' t3' t4' t5' t6' F'' fc'' Hinv'' Hcells''
      Hbuf'' Hfc''.
    apply (IH (Some g') s'' m''); assumption.
Qed.

(** The loop at its read (0x16878), on fuel: every round reads, then [gzc_body]. *)
Lemma gzc_loop : forall (fuel : nat) (c : gcl) (si s : GSt) (mi m : mem) (fin0 fin : mfile) (out : option G)
    (file sp0 lo : Z) (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (r4 r3 r2 r1 r0 rr : word) (F : bvmap 5 word) (fc : bv 32),
  mf_ptr fin = mf_ptr fin0 -> mf_fd fin = mf_fd fin0 -> 3 <= mf_fd fin0 < 2 ^ 31 ->
  sp0 mod 16 = 0 -> gzc_room lo (sp0 - 16448) -> sp0 <= cl_B c -> sp0 <= 2 ^ 47 ->
  16384 * Z.of_nat fuel <= POS_MAX -> gz_room out (16384 * Z.of_nat fuel) ->
  gzc_inv c si s mi m fin out file sp0 lo tp -> gzc_cells m (sp0 - 16448) r4 r3 r2 r1 r0 rr ->
  (exists jb, rw_cells usegs m (sp0 - 16448 + 16) [CB 16384 jb]) -> frm0 fc ->
  implM usegs (mg_compress_loop gops gfuel fuel fin out) s
    (gzc_exit c si mi file fin0 sp0 lo gp tp s5 s6 s7 s8 s9 s10 s11 r4 r3 r2 r1 r0 rr)
    (MS (mkR ra (wz (sp0 - 16448)) gp tp t0 t1 t2 (wz file) (wz (mf_addr fin0)) a0 a1 a2 a3 a4 a5 a6 a7
             (wz RSTDERR) (wz FMT_ERROR) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Ubsan.s_gz_compress + 0xb4)%Z)) fc None m
        (seg_rom usegs)).
Proof.
  induction fuel as [|fuel IHf]; intros c si s mi m fin0 fin out file sp0 lo ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6
    a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 r4 r3 r2 r1 r0 rr F fc Ep Efd Hfd Hsp Hroom HB H47 Hpm Hgr Hinv Hcells
    Hbuf Hfc.
  { cbn [mg_compress_loop]. apply implM_unr. }
  rewrite mg_compress_loop_S.
  eapply (gzc_read _ _ c si s mi m fin0 fin out file sp0 lo); try eassumption.
  intros bs fin' s' m' ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F' fc' Ep' Efd' Hinv' Hcells'
    Hbuf' Hfc'.
  apply (gzc_body fuel c si s' mi m' fin0 fin' out file sp0 lo bs); try assumption.
  intros out' s'' m'' ra'' t0'' t1'' t2'' a0'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' s4'' t3'' t4'' t5'' t6'' F'' fc''
    Hgr'' Hinv'' Hcells'' Hbuf'' Hfc''.
  assert (Hpm' : 16384 * Z.of_nat fuel <= POS_MAX) by (rewrite Nat2Z.inj_succ in Hpm; lia).
  apply (IHf c si s'' mi m'' fin0 fin' out' file sp0 lo); assumption.
Qed.

(* ------------------------------------------------------------------------- *)
(* The tail: fclose(in), gzclose(out), its error line, the epilogue         *)
(* ------------------------------------------------------------------------- *)

(** After fclose(in), before gzclose(out): the handle's blocks owned, the open-file list empty. *)
Definition gzt_inv (c : gcl) (si s : GSt) (mi m : mem) (out : option G) (file sp0 lo : Z) (tp : word) : Prop :=
  genvW c s m (owned' out) (wz (sp0 - 16448)) tp lo
  /\ wpre' s m file out /\ (forall g, out = Some g -> g_mode g = GZ_WRITE) /\ out <> None /\ gz_room out 0
  /\ ofl_cells m 0 /\ stderr_wfileE m /\ gframeW c si s mi m (wz sp0) GZU_X0.

(** After gzclose: no block owned. *)
Definition gzce_inv (c : gcl) (si s : GSt) (mi m : mem) (sp0 lo : Z) (tp : word) : Prop :=
  genvW c s m [] (wz (sp0 - 16448)) tp lo /\ ofl_cells m 0 /\ stderr_wfileE m /\ gframeW c si s mi m (wz sp0) GZU_X0.

(** gz_compress's return: the six saves back, sp back, nothing owned, the open-file list empty, stderr a write
    FILE. *)
Definition gzc_post (c : gcl) (si : GSt) (mi : mem) (sp0 lo : Z)
    (ra gp tp r0 r1 r2 r3 r4 s5 s6 s7 s8 s9 s10 s11 : word) : unit -> GSt -> machine_state -> Prop :=
  gz_post usegs genvW gframeW ra (wz sp0) gp tp r0 r1 r2 r3 r4 s5 s6 s7 s8 s9 s10 s11 c si mi lo GZU_X0 []
    (fun _ => []) (fun _ s' m' _ => ofl_cells m' 0 /\ stderr_wfileE m').

(** The model after the loop. *)
Definition gzc_tail_m (fin : mfile) (out : option G) : M GSt unit :=
  mbind (mg_fclose fin) (fun _ =>
  mbind (gzclose gops gfuel out) (fun p => let '(_, rc) := p in
  if rc =? Z_OK then mret tt else mg_error (Some (str "failed gzclose")))).

Lemma mg_gz_compress_tail : forall fuel fin out,
  mg_gz_compress gops gfuel fuel fin out
  = mbind (mg_compress_loop gops gfuel fuel fin out) (fun p => let '(fin', out') := p in gzc_tail_m fin' out').
Proof. reflexivity. Qed.

(** The frame's cells are free stack. *)
Lemma gzc_cells_stk : forall m sp2 r4 r3 r2 r1 r0 rr,
  gzc_cells m sp2 r4 r3 r2 r1 r0 rr -> (exists jb, rw_cells usegs m (sp2 + 16) [CB 16384 jb]) ->
  stk usegs m sp2 (sp2 + 16448).
Proof.
  intros m sp2 r4 r3 r2 r1 r0 rr ((j & Hj) & (v & Hv) & Hsv) (jb & Hb).
  pose proof (stk_of_rw_cells usegs _ _ _ Hj) as S1. pose proof (stk_of_rw_cells usegs _ _ _ Hv) as S2.
  pose proof (stk_of_rw_cells usegs _ _ _ Hb) as S3. pose proof (stk_of_rw_cells usegs _ _ _ Hsv) as S4.
  assert (E3 : Z.of_nat (cells_size [CB 16384 jb]) = 16384) by reflexivity.
  rewrite E3 in S3.
  cbn [cells_size csize Nat.add] in S1, S2, S4.
  lazymatch type of S1 with stk _ _ _ ?h => replace h with (sp2 + 12) in S1 by lia end.
  lazymatch type of S2 with stk _ _ _ ?h => replace h with (sp2 + 16) in S2 by lia end.
  replace (sp2 + 16 + 16384) with (sp2 + 16400) in S3 by lia.
  lazymatch type of S4 with stk _ _ _ ?h => replace h with (sp2 + 16448) in S4 by lia end.
  pose proof (stk_merge usegs m _ _ _ S1 S2 ltac:(destruct S1 as (A & B & _); destruct S2 as (C & D & _); lia)) as S12.
  pose proof (stk_merge usegs m _ _ _ S12 S3 ltac:(destruct S12 as (A & B & _); destruct S3 as (C & D & _); lia))
    as S123.
  exact (stk_merge usegs m _ _ _ S123 S4 ltac:(destruct S123 as (A & B & _); destruct S4 as (C & D & _); lia)).
Qed.

(** The epilogue at 0x168d8: a0 = 0, sp back by 14416, the six loads, sp back by 2032, ret. *)
Lemma gzc_epi : forall (c : gcl) (si s : GSt) (mi m : mem) (sp0 lo : Z) (O0 : list (gptr * Z))
    (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (r4 r3 r2 r1 r0 rr : word) (F : bvmap 5 word) (fc : bv 32),
  gzc_room lo (sp0 - 16448) -> sp0 <= cl_B c -> genvW c si mi O0 (wz sp0) tp lo ->
  gzce_inv c si s mi m sp0 lo tp -> gzc_cells m (sp0 - 16448) r4 r3 r2 r1 r0 rr ->
  (exists jb, rw_cells usegs m (sp0 - 16448 + 16) [CB 16384 jb]) -> frm0 fc ->
  evt usegs (gzc_post c si mi sp0 lo rr gp tp r0 r1 r2 r3 r4 s5 s6 s7 s8 s9 s10 s11 tt s)
    (MS (mkR ra (wz (sp0 - 16448)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6) F (wz (symaddr (Symbols.Ubsan.s_gz_compress + 0x114)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros c si s mi m sp0 lo O0 ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
    t6 r4 r3 r2 r1 r0 rr F fc Hroom HB Henv0 Hinv Hcells Hbuf Hfc.
  pose proof gW_env_laws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono
                             & Labove & Lcsep & Lcw).
  destruct Hinv as (Henv & Hofl & Herr & Hfrm).
  pose proof (gzc_cells_stk _ _ _ _ _ _ _ _ Hcells Hbuf) as Hstk.
  destruct Hcells as (Hj & Hev & Hsv).
  destruct Hroom as (Hr1 & Hr2 & Hr3 & Hr4 & Hr5 & Hr6 & Hr7 & Hr8).
  destruct (genvW_nums _ _ _ _ _ _ _ Henv) as (NGT & NAC & NLO & NB & NB62 & N47 & NTP).
  unfold GLOBALS_TOP in NGT. rewrite unsigned_lit in NLO, NB, N47 by lia.
  do 12 zstep.
  replace (sp0 - 16448 + 16448) with sp0 by lia.
  replace (sp0 - 16448 + 16448) with sp0 in Hstk by lia.
  apply evt_done. unfold gzc_post, gz_post.
  do 18 eexists. split; [reflexivity|]. split; [exact Hfc|]. split.
  - apply (Lpop c s m [] (wz sp0) (wz (sp0 - 16448)) tp lo si mi O0 Henv Henv0);
      rewrite ?unsigned_lit by lia; [lia| exact Hstk].
  - split; [exact Hfrm|]. split; [apply keeps_nil|]. split; assumption.
Qed.

(** error("failed gzclose") at 0x16918 (s2 = stderr), then (j 0x168d8) the epilogue. *)
Lemma gzce_err : forall (c : gcl) (si s : GSt) (mi m : mem) (sp0 lo : Z) (O0 : list (gptr * Z))
    (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (r4 r3 r2 r1 r0 rr : word) (F : bvmap 5 word) (fc : bv 32),
  sp0 mod 16 = 0 -> gzc_room lo (sp0 - 16448) -> sp0 <= cl_B c -> genvW c si mi O0 (wz sp0) tp lo ->
  gzce_inv c si s mi m sp0 lo tp -> gzc_cells m (sp0 - 16448) r4 r3 r2 r1 r0 rr ->
  (exists jb, rw_cells usegs m (sp0 - 16448 + 16) [CB 16384 jb]) -> frm0 fc ->
  implM usegs (mg_error (Some (str "failed gzclose"))) s
    (gzc_post c si mi sp0 lo rr gp tp r0 r1 r2 r3 r4 s5 s6 s7 s8 s9 s10 s11)
    (MS (mkR ra (wz (sp0 - 16448)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz RSTDERR) s3 s4 s5 s6 s7 s8 s9
             s10 s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Ubsan.s_gz_compress + 0x154)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros c si s mi m sp0 lo O0 ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    r4 r3 r2 r1 r0 rr F fc Hsp Hroom HB Henv0 Hinv Hcells Hbuf Hfc.
  pose proof gW_env_laws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono
                             & Labove & Lcsep & Lcw).
  pose proof Hroom as Hroom0.
  destruct Hinv as (Henv & Hofl & Herr & Hfrm).
  destruct Hcells as (Hj & Hev & Hsv).
  destruct Hroom as (Hr1 & Hr2 & Hr3 & Hr4 & Hr5 & Hr6 & Hr7 & Hr8).
  destruct (genvW_nums _ _ _ _ _ _ _ Henv) as (NGT & NAC & NLO & NB & NB62 & N47 & NTP).
  unfold GLOBALS_TOP in NGT. rewrite unsigned_lit in NLO, NB, N47 by lia.
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi.
  apply implM_post_evt.
  eapply implM_evt; [| intros ms' HP; exact HP].
  do 7 zstep. apply evt_done.
  eapply implM_mono.
  { pose proof (HER (Some (str "failed gzclose")) s) as HR. unfold call_contract in HR.
    eapply HR.
    - exact Henv.
    - split; [reflexivity|]. split; [exact (stderr_wfileE_wfile _ Herr)|]. split; [reflexivity|]. split; [reflexivity|].
      split; [reflexivity|]. apply msg_gzclose_atS; [exact Hmi| rewrite unsigned_lit by lia; lia].
    - rewrite unsigned_lit by lia. lia.
    - rewrite unsigned_lit by lia. replace (sp0 - 16448) with (sp0 + (-1028) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    - exact Hfc. }
  intros [] s' ms' Hpost.
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc'
                     & m' & Ems & Hfc' & Henv' & Hfr & Hkp & Herr' & Hrk).
  subst ms'.
  replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_gz_compress + 0x170)%Z))) with (wz (symaddr (Symbols.Ubsan.s_gz_compress + 0x170)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  assert (Hst : forall a, sp0 - 16448 <= a -> outside MG_STDERR_IV a)
    by (intros a Ha; unfold MG_STDERR_IV; cbn [outside]; split; [lia| exact I]).
  assert (Hofl' : ofl_cells m' 0).
  { apply (ofl_cells_agree m m' _ Hofl). apply (agree_gframeW _ _ _ m m' _ _ _ _ Hfr); [unfold OFL_LOCK; lia| unfold OFL_LOCK; lia|].
    intros a Ha. split; [exact (gkept_ofl c _ a Ha)|]. unfold MG_STDERR_IV, OFL_LOCK in *. cbn [outside]. split; [lia| exact I]. }
  assert (Hfr0 : gframeW c s s' m m' (wz sp0) GZU_X0).
  { apply (gframeW_upE c s m [] (wz (sp0 - 16448)) tp lo s s' m m' (wz sp0) (wz (sp0 - 16448)) MG_STDERR_IV GZU_X0);
      [exact Henv | exact Hfr | rewrite !unsigned_lit by lia; lia |].
    intros x Hx _. unfold GZU_X0, MG_STDERR_IV in *. cbn [outside app] in *. tauto. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfrm Hfr0) as Hfrm'.
  assert (Hcells' : gzc_cells m' (sp0 - 16448) r4 r3 r2 r1 r0 rr).
  { split; [| split].
    - destruct Hj as [j Hj]. exists j. apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr Hj); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. apply Hst. lia.
    - destruct Hev as [v Hev]. exists v. apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr Hev); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. apply Hst. lia.
    - apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr Hsv); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. apply Hst. lia. }
  assert (Hbuf' : exists jb, rw_cells usegs m' (sp0 - 16448 + 16) [CB 16384 jb]).
  { destruct Hbuf as [jb Hb]. exists jb. apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr Hb); [rewrite unsigned_lit by lia; lia|].
    intros a Ha. apply Hst. lia. }
  zstep.
  apply (gzc_epi c si s' mi m' sp0 lo O0); try assumption.
  split; [exact Henv'|]. split; [exact Hofl'|]. split; [exact Herr'| exact Hfrm'].
Qed.

(** A write API's handle is one gzclose_w takes.
    zlib 1.4 /      (      , 2026-11-12; lead 14:21Z): the conclusion is [wclose_ok0], the two-arm form (    's
    [wclose_ok] has a third, stale arm and takes [wr_refused]); the proof gave the two arms only already, and
    GzOblMgE.gwE_gzclose_wr's pre is [wclose_ok0]. *)
Lemma wpre_wclose : forall (s : GSt) (m : mem) (file : Z) (f : option G),
  wpre' s m file f ->
  wclose_ok0 usegs gaddr MgU.GzInst.GzZrdU.gr_zrdU (IInstRUi.zriUI gaddr) gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks s m file f.
Proof.
  intros s m file f [H|(H1 & H2)]; [left; exact H| right; split; [exact H1|]].
  intros g E. destruct (H2 g E) as ((_ & _ & Hf & Hm & Ho & _) & Hs & Hr). tauto.
Qed.

(** gzclose(out) at 0x168cc, its error line, the epilogue. *)
Lemma gzc_close : forall (out : option G) (c : gcl) (si s : GSt) (mi m : mem) (file sp0 lo : Z)
    (O0 : list (gptr * Z))
    (ra gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (r4 r3 r2 r1 r0 rr : word) (F : bvmap 5 word) (fc : bv 32),
  sp0 mod 16 = 0 -> gzc_room lo (sp0 - 16448) -> sp0 <= cl_B c -> genvW c si mi O0 (wz sp0) tp lo ->
  gzt_inv c si s mi m out file sp0 lo tp -> gzc_cells m (sp0 - 16448) r4 r3 r2 r1 r0 rr ->
  (exists jb, rw_cells usegs m (sp0 - 16448 + 16) [CB 16384 jb]) -> frm0 fc ->
  implM usegs (mbind (gzclose gops gfuel out) (fun p => let '(_, rc) := p in
                 if rc =? Z_OK then mret tt else mg_error (Some (str "failed gzclose")))) s
    (gzc_post c si mi sp0 lo rr gp tp r0 r1 r2 r3 r4 s5 s6 s7 s8 s9 s10 s11)
    (MS (mkR ra (wz (sp0 - 16448)) gp tp t0 t1 t2 (wz file) s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz RSTDERR) s3 s4 s5 s6 s7 s8
             s9 s10 s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Ubsan.s_gz_compress + 0x108)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros out c si s mi m file sp0 lo O0 ra gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
    t5 t6 r4 r3 r2 r1 r0 rr F fc Hsp Hroom HB Henv0 Hinv Hcells Hbuf Hfc.
  pose proof gW_env_laws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono
                             & Labove & Lcsep & Lcw).
  pose proof Hroom as (Hr1 & Hr2 & Hr3 & Hr4 & Hr5 & Hr6 & Hr7 & Hr8).
  destruct Hinv as (Henv & Hwp & Hmd & Hnn & Hgr & Hofl & Herr & Hfrm).
  destruct (genvW_nums _ _ _ _ _ _ _ Henv) as (NGT & NAC & NLO & NB & NB62 & N47 & NTP).
  unfold GLOBALS_TOP in NGT. rewrite unsigned_lit in NLO, NB, N47 by lia.
  unfold implM. apply impl_from_evt.
  zstep. zstep. ileave.
  eapply implM_bind.
  { pose proof (gwE_gzclose_wr_u vsnprintf gfuel out file Hgr Hmd) as HR.
    unfold gz_contract, call_contract in HR.
    eapply HR.
    - exact Henv.
    - split; [exact (wpre_wclose _ _ _ _ Hwp)|]. split; [reflexivity|]. intros g0 _ _; exact I.
    - rewrite unsigned_lit by lia. first [lia | (vm_compute (MgU.GzH.GzStackTableMU.gzio_stack_of_mu FGzclose) in *; lia)].
    - rewrite unsigned_lit by lia. replace (sp0 - 16448) with (sp0 + (-1028) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    - exact Hfc. }
  intros [out' rc] s' ms' Hpost.
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc'
                     & m' & Ems & Hfc' & Henv' & Hfr & Hkp & ((Ha0 & _) & Hrc & Hnone)).
  subst ms'. cbn [fst snd] in *. rewrite gzw_wz in Ha0 by lia. subst b0 out'.
  replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_gz_compress + 0x110)%Z))) with (wz (symaddr (Symbols.Ubsan.s_gz_compress + 0x110)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  cbn [owned] in Henv'.
  (* the world after gzclose *)
  assert (Hsta : ofl_cells m' 0 /\ stderr_wfileE m').
  { apply (statics_afterE _ _ _ m m' _ _ _ Hfr); try assumption; intros; exact I. }
  destruct Hsta as [Hofl' Herr'].
  assert (Hfr0 : gframeW c s s' m m' (wz sp0) GZU_X0).
  { apply (gframeW_upE c s m (owned' out) (wz (sp0 - 16448)) tp lo s s' m m' (wz sp0) (wz (sp0 - 16448)) [] GZU_X0);
      [exact Henv | exact Hfr | rewrite !unsigned_lit by lia; lia | intros; exact I]. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfrm Hfr0) as Hfrm'.
  assert (Hcells' : gzc_cells m' (sp0 - 16448) r4 r3 r2 r1 r0 rr).
  { destruct Hcells as (Hj & Hev & Hsv). split; [| split].
    - destruct Hj as [j Hj]. exists j. apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr Hj);
        [rewrite unsigned_lit by lia; lia| intros; exact I].
    - destruct Hev as [v Hev]. exists v. apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr Hev);
        [rewrite unsigned_lit by lia; lia| intros; exact I].
    - apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr Hsv); [rewrite unsigned_lit by lia; lia| intros; exact I]. }
  assert (Hbuf' : exists jb, rw_cells usegs m' (sp0 - 16448 + 16) [CB 16384 jb]).
  { destruct Hbuf as [jb Hb]. exists jb.
    apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr Hb); [rewrite unsigned_lit by lia; lia| intros; exact I]. }
  assert (Hinv' : gzce_inv c si s' mi m' sp0 lo tp).
  { split; [exact Henv'|]. split; [exact Hofl'|]. split; [exact Herr'| exact Hfrm']. }
  (* bnez a0 *)
  unfold implM. apply impl_from_evt.
  zstep.
  rewrite (bv_eqb_wz0 rc Hrc). unfold Z_OK.
  destruct (Z.eqb_spec rc 0) as [Hz|Hnz]; cbv [negb]; cbv_concl_iota.
  - apply evt_done. ileave. apply implM_ret.
    apply (gzc_epi c si s' mi m' sp0 lo O0); assumption.
  - apply evt_done. ileave.
    apply (gzce_err c si s' mi m' sp0 lo O0); assumption.
Qed.

(** fclose(in) at 0x168c4 (the loop's exit), then gzclose. *)
Lemma gzc_tail : forall (fin0 fin : mfile) (out : option G) (c : gcl) (si s : GSt) (mi m : mem) (file sp0 lo : Z)
    (O0 : list (gptr * Z))
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (r4 r3 r2 r1 r0 rr : word) (F : bvmap 5 word) (fc : bv 32),
  mf_ptr fin = mf_ptr fin0 -> mf_fd fin = mf_fd fin0 -> 3 <= mf_fd fin0 < 2 ^ 31 ->
  rblock_range (mf_addr fin0) FILE_BLOCK ->
  sp0 mod 16 = 0 -> gzc_room lo (sp0 - 16448) -> sp0 <= cl_B c -> genvW c si mi O0 (wz sp0) tp lo ->
  gz_room out 0 -> gzc_inv c si s mi m fin out file sp0 lo tp -> gzc_cells m (sp0 - 16448) r4 r3 r2 r1 r0 rr ->
  (exists jb, rw_cells usegs m (sp0 - 16448 + 16) [CB 16384 jb]) -> frm0 fc ->
  implM usegs (gzc_tail_m fin out) s
    (gzc_post c si mi sp0 lo rr gp tp r0 r1 r2 r3 r4 s5 s6 s7 s8 s9 s10 s11)
    (MS (mkR ra (wz (sp0 - 16448)) gp tp t0 t1 t2 (wz file) (wz (mf_addr fin0)) a0 a1 a2 a3 a4 a5 a6 a7
             (wz RSTDERR) (wz FMT_ERROR) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Ubsan.s_gz_compress + 0x100)%Z)) fc None m
        (seg_rom usegs)).
Proof.
  intros fin0 fin out c si s mi m file sp0 lo O0 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3
    t4 t5 t6 r4 r3 r2 r1 r0 rr F fc Ep Efd Hfd Hrb Hsp Hroom HB Henv0 Hgr Hinv Hcells Hbuf Hfc.
  pose proof gW_env_laws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono
                             & Labove & Lcsep & Lcw).
  pose proof Hroom as (Hr1 & Hr2 & Hr3 & Hr4 & Hr5 & Hr6 & Hr7 & Hr8).
  destruct Hinv as (Henv & Hwp & Hmd & Hnn & Hrf & Hbyt & Hwr & Hofl & Herr & Hfrm).
  destruct (genvW_nums _ _ _ _ _ _ _ Henv) as (NGT & NAC & NLO & NB & NB62 & N47 & NTP).
  unfold GLOBALS_TOP in NGT. rewrite unsigned_lit in NLO, NB, N47 by lia.
  assert (Hma : mf_addr fin = mf_addr fin0) by (unfold mf_addr; rewrite Ep; reflexivity).
  unfold implM. apply impl_from_evt.
  zstep. zstep. ileave.
  unfold gzc_tail_m. eapply implM_bind.
  { pose proof (HFC fin s Hwr ltac:(rewrite Efd; exact Hfd)) as HR.
    unfold call_contract in HR. eapply HR.
    - apply genvW_split. apply (Lperm c s m (owned' out ++ mf_blk fin)); [apply Permutation_app_comm| exact Henv].
    - split; [reflexivity|]. split; [exact Hrf|]. split; [rewrite Hma; exact Hrb|]. split; [exact Hofl|].
      rewrite Hma; reflexivity.
    - rewrite unsigned_lit by lia. lia.
    - rewrite unsigned_lit by lia. replace (sp0 - 16448) with (sp0 + (-1028) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    - exact Hfc. }
  intros r s' ms' Hpost.
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc'
                     & m' & Ems & Hfc' & Henv' & Hfr & Hkp & (Ha0 & Hr01 & Hofl' & Hrk)).
  subst ms' b0.
  replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_gz_compress + 0x108)%Z))) with (wz (symaddr (Symbols.Ubsan.s_gz_compress + 0x108)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  apply genvW_split in Henv'. rewrite app_nil_l in Henv'.
  pose proof (gframeW_add _ _ _ _ _ _ _ _ Hfr) as Hfr1.
  assert (Hst : forall a, sp0 - 16448 <= a -> outside [(OFL_HEAD, OFL_HEAD + 8)] a)
    by (intros a Ha; cbn [outside]; unfold OFL_HEAD; split; [lia| exact I]).
  assert (Herr' : stderr_wfileE m').
  { apply (stderr_wfileE_agree m m' Herr). apply (agree_gframeW _ _ _ m m' _ _ _ _ Hfr1); [lia| lia|].
    intros a Ha. split; [exact (gkept_stderr c _ a Ha)|]. cbn [outside]. unfold OFL_HEAD. split; [lia| exact I]. }
  assert (Hfr0 : gframeW c s s' m m' (wz sp0) GZU_X0).
  { apply (gframeW_upE c s m (owned' out ++ mf_blk fin) (wz (sp0 - 16448)) tp lo s s' m m' (wz sp0)
             (wz (sp0 - 16448)) [(OFL_HEAD, OFL_HEAD + 8)] GZU_X0); [exact Henv | exact Hfr1 | rewrite !unsigned_lit by lia; lia |].
    intros x Hx _. unfold GZU_X0, MG_STDERR_IV in *. cbn [outside app] in *. tauto. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfrm Hfr0) as Hfrm'.
  destruct out as [g|]; [| exfalso; apply Hnn; reflexivity].
  assert (Hwp' : wpre' s' m' file (Some g)).
  { apply (wpre_keeps s s' m m' file g Hwp).
    apply (keeps_add_gframeW (owned' (Some g)) c s s' m m' (wz (sp0 - 16448)) [(OFL_HEAD, OFL_HEAD + 8)] Hfr).
    intros a Ha. assert (Ha' : ~ outside (fp_of gaddr (owned' (Some g) ++ mf_blk fin)) a).
    { intros Ho. apply Ha. rewrite fp_of_app in Ho. exact (outside_app_l _ _ _ Ho). }
    destruct (genvW_fp _ _ _ _ _ _ _ a Henv Ha') as [A1 A2].
    cbn [outside]. unfold OFL_HEAD. split; [lia| exact I]. }
  assert (Hcells' : gzc_cells m' (sp0 - 16448) r4 r3 r2 r1 r0 rr).
  { destruct Hcells as (Hj & Hev & Hsv). split; [| split].
    - destruct Hj as [j Hj]. exists j. apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr1 Hj); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. apply Hst. lia.
    - destruct Hev as [v Hev]. exists v. apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr1 Hev); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. apply Hst. lia.
    - apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr1 Hsv); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. apply Hst. lia. }
  assert (Hbuf' : exists jb, rw_cells usegs m' (sp0 - 16448 + 16) [CB 16384 jb]).
  { destruct Hbuf as [jb Hb]. exists jb. apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr1 Hb); [rewrite unsigned_lit by lia; lia|].
    intros a Ha. apply Hst. lia. }
  assert (Hinv' : gzt_inv c si s' mi m' (Some g) file sp0 lo tp).
  { split; [exact Henv'|]. split; [exact Hwp'|]. split; [exact Hmd|]. split; [discriminate|]. split; [exact Hgr|].
    split; [exact Hofl'| split; [exact Herr'| exact Hfrm']]. }
  (* the model drops fclose's result; mv a0,s0 *)
  apply (gzc_close (Some g) c si s' mi m' file sp0 lo O0); assumption.
Qed.

(* ------------------------------------------------------------------------- *)
(* The entry: the prologue's probes, memset, the first round                 *)
(* ------------------------------------------------------------------------- *)

(** The loop's first fread / ferror, inline at 0x16824 (s2, s3 not loaded yet); ferror's 0 falls through (bnez) to
    the loads at 0x16848. *)
Lemma gzc_read0 : forall (Kp : list Z * mfile -> M GSt (mfile * option G))
    (Q : mfile * option G -> GSt -> machine_state -> Prop)
    (c : gcl) (si s : GSt) (mi m : mem) (fin0 fin : mfile) (out : option G) (file sp0 lo : Z)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (r4 r3 r2 r1 r0 rr : word) (F : bvmap 5 word) (fc : bv 32),
  mf_ptr fin = mf_ptr fin0 -> mf_fd fin = mf_fd fin0 -> 3 <= mf_fd fin0 < 2 ^ 31 ->
  sp0 mod 16 = 0 -> gzc_room lo (sp0 - 16448) -> sp0 <= cl_B c -> sp0 <= 2 ^ 47 ->
  gzc_inv c si s mi m fin out file sp0 lo tp -> gzc_cells m (sp0 - 16448) r4 r3 r2 r1 r0 rr ->
  (exists jb, rw_cells usegs m (sp0 - 16448 + 16) [CB 16384 jb]) -> frm0 fc ->
  (forall (bs : list Z) (fin' : mfile) (s' : GSt) (m' : mem)
          (ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32),
     mf_ptr fin' = mf_ptr fin0 -> mf_fd fin' = mf_fd fin0 ->
     gzc_inv c si s' mi m' fin' out file sp0 lo tp -> gzc_cells m' (sp0 - 16448) r4 r3 r2 r1 r0 rr ->
     gzc_buf m' (sp0 - 16448) bs -> frm0 fc' ->
     implM usegs (Kp (bs, fin')) s' Q
       (MS (mkR ra' (wz (sp0 - 16448)) gp tp t0' t1' t2' (wz file) (wz (mf_addr fin0)) a0' a1' a2' a3' a4' a5' a6' a7'
                s2 s3 (wz (zlen bs)) s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F' (wz (symaddr (Symbols.Ubsan.s_gz_compress + 0x84)%Z)) fc' None m'
           (seg_rom usegs))) ->
  implM usegs (mbind (mg_fread fin MG_BUFLEN) Kp) s Q
    (MS (mkR ra (wz (sp0 - 16448)) gp tp t0 t1 t2 (wz file) (wz (mf_addr fin0)) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Ubsan.s_gz_compress + 0x60)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros Kp Q c si s mi m fin0 fin out file sp0 lo ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
    s10 s11 t3 t4 t5 t6 r4 r3 r2 r1 r0 rr F fc Ep Efd Hfd Hsp Hroom HB H47 Hinv Hcells Hbuf Hfc K.
  pose proof gW_env_laws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono
                             & Labove & Lcsep & Lcw).
  destruct Hinv as (Henv & Hwp & Hmd & Hnn & Hrf & Hbyt & Hwr & Hofl & Herr & Hfrm).
  destruct Hcells as (Hj & Hev & Hsv).
  destruct Hroom as (Hr1 & Hr2 & Hr3 & Hr4 & Hr5 & Hr6 & Hr7 & Hr8).
  remember (sp0 - 16448) as sp2 eqn:Esp2.
  destruct (genvW_nums _ _ _ _ _ _ _ Henv) as (NGT & NAC & NLO & NB & NB62 & N47 & NTP).
  unfold GLOBALS_TOP in NGT. rewrite unsigned_lit in NLO, NB, N47 by lia.
  assert (Hma : mf_addr fin = mf_addr fin0) by (unfold mf_addr; rewrite Ep; reflexivity).
  destruct out as [g|]; [| exfalso; apply Hnn; reflexivity].
  (* fread *)
  unfold implM. apply impl_from_evt.
  do 5 zstep. ileave.
  eapply implM_bind.
  { pose proof (HFR fin (sp2 + 16) 16384 s ltac:(rewrite Efd; exact Hfd) Hwr ltac:(lia)) as HR.
    unfold call_contract in HR. eapply HR.
    - apply genvW_split. apply (Lperm c s m (owned' (Some g) ++ mf_blk fin)); [apply Permutation_app_comm| exact Henv].
    - split; [reflexivity|]. split; [exact Hrf|]. split; [exact Hbyt|].
      split; [destruct Hbuf as [jb Hb]; exists jb; exact Hb|].
      split; [rewrite unsigned_lit by lia; lia|]. split; [lia|].
      split; [first [lia | (unfold cl_add; cbn [cl_B]; lia)]|].
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity| rewrite Hma; reflexivity].
    - rewrite unsigned_lit by lia. lia.
    - rewrite unsigned_lit by lia. rewrite Esp2. replace (sp0 - 16448) with (sp0 + (-1028) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    - exact Hfc. }
  intros [bs fin'] s' ms' Hpost.
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc'
                     & m' & Ems & Hfc' & Henv' & Hfr & Hkp & HR').
  subst ms'. cbn [fst snd] in HR'.
  destruct HR' as (Ha0 & Hlen & Hbuf' & Ep' & Efd' & Ewr' & Hrf' & Hrk & Hbs & Hbyt').
  subst b0.
  replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_gz_compress + 0x74)%Z))) with (wz (symaddr (Symbols.Ubsan.s_gz_compress + 0x74)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  (* the world after fread *)
  apply genvW_split in Henv'.
  apply (Lperm _ _ _ _ (owned' (Some g) ++ mf_blk fin)) in Henv'; [| apply Permutation_app_comm].
  assert (Emb : mf_blk fin' = mf_blk fin) by (unfold mf_blk; rewrite Ep', Ep; reflexivity).
  assert (Ema : mf_addr fin' = mf_addr fin0) by (unfold mf_addr; rewrite Ep', Ep; reflexivity).
  pose proof (gframeW_add _ _ _ _ _ _ _ _ Hfr) as Hfr1.
  assert (Hwp' : wpre' s' m' file (Some g)).
  { apply (wpre_keeps s s' m m' file g Hwp).
    apply (keeps_add_gframeW (owned' (Some g)) c s s' m m' (wz sp2) _ Hfr).
    intros a Ha. assert (Ha' : ~ outside (fp_of gaddr (owned' (Some g) ++ mf_blk fin)) a)
      by (intros Ho; apply Ha; rewrite fp_of_app in Ho; exact (outside_app_l _ _ _ Ho)).
    destruct (genvW_fp _ _ _ _ _ _ _ a Henv Ha') as [A1 A2]. cbn [outside]. split; [lia| exact I]. }
  assert (Hst' : ofl_cells m' (mf_addr fin) /\ stderr_wfileE m').
  { apply (statics_afterE _ _ _ m m' _ _ _ Hfr1); try assumption; intros a Ha; cbn [outside];
      unfold OFL_LOCK in *; (split; [lia| exact I]). }
  destruct Hst' as [Hofl' Herr'].
  assert (Hfr0 : gframeW c s s' m m' (wz sp0) GZU_X0).
  { apply (gframeW_upE c s m (owned' (Some g) ++ mf_blk fin) (wz sp2) tp lo s s' m m' (wz sp0) (wz sp2)
             [(sp2 + 16, sp2 + 16 + 16384)] GZU_X0); [exact Henv | exact Hfr1 | rewrite !unsigned_lit by lia; lia |].
    intros x _ Hx. rewrite unsigned_lit in Hx by lia. cbn [outside]. split; [lia| exact I]. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfrm Hfr0) as Hfrm'.
  assert (Hcells' : gzc_cells m' sp2 r4 r3 r2 r1 r0 rr).
  { split; [| split].
    - destruct Hj as [j Hj]. exists j. apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr1 Hj); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. cbn [cells_size csize Nat.add] in Ha. cbn [outside]. split; [lia| exact I].
    - destruct Hev as [v Hev]. exists v. apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr1 Hev); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. cbn [cells_size csize Nat.add] in Ha. cbn [outside]. split; [lia| exact I].
    - apply (rw_cells_after _ _ _ m m' _ _ _ _ Hfr1 Hsv); [rewrite unsigned_lit by lia; lia|].
      intros a Ha. cbn [cells_size csize Nat.add] in Ha. cbn [outside]. split; [lia| exact I]. }
  (* ferror(in): 0, not a model step *)
  unfold implM. apply impl_from_evt.
  do 3 zstep. ileave.
  apply (implM_insert 0).
  eapply implM_bind.
  { pose proof (HFE fin') as HR. unfold call_contract in HR. eapply HR.
    - rewrite Emb. apply genvW_split. apply (Lperm c s' m' (owned' (Some g) ++ mf_blk fin)); [apply Permutation_app_comm| exact Henv'].
    - split; [exact Hrf'| rewrite Ema, <- Hma; reflexivity].
    - rewrite unsigned_lit by lia. lia.
    - rewrite unsigned_lit by lia. rewrite Esp2. replace (sp0 - 16448) with (sp0 + (-1028) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    - exact Hfc'. }
  intros u s'' ms'' Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F'' & fc''
                     & m'' & Ems & Hfc'' & Henv'' & Hfr' & Hkp' & (He0 & Hrf'')).
  subst ms'' e0.
  replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_gz_compress + 0x80)%Z))) with (wz (symaddr (Symbols.Ubsan.s_gz_compress + 0x80)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  apply genvW_split in Henv''. rewrite Emb in Henv''.
  apply (Lperm _ _ _ _ (owned' (Some g) ++ mf_blk fin)) in Henv''; [| apply Permutation_app_comm].
  pose proof (gframeW_add _ _ _ _ _ _ _ _ Hfr') as Hfr1'.
  assert (Hwp'' : wpre' s'' m'' file (Some g)).
  { apply (wpre_keeps s' s'' m' m'' file g Hwp').
    apply (keeps_add_gframeW (owned' (Some g)) c s' s'' m' m'' (wz sp2) [] Hfr'); intros; exact I. }
  assert (Hst'' : ofl_cells m'' (mf_addr fin) /\ stderr_wfileE m'').
  { apply (statics_afterE _ _ _ m' m'' _ _ _ Hfr1'); try assumption; intros; exact I. }
  destruct Hst'' as [Hofl'' Herr''].
  assert (Hfr0' : gframeW c s' s'' m' m'' (wz sp0) GZU_X0).
  { apply (gframeW_upE c s m (owned' (Some g) ++ mf_blk fin) (wz sp2) tp lo s' s'' m' m'' (wz sp0) (wz sp2) [] GZU_X0);
      [exact Henv | exact Hfr1' | rewrite !unsigned_lit by lia; lia | intros; exact I]. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfrm' Hfr0') as Hfrm''.
  assert (Hcells'' : gzc_cells m'' sp2 r4 r3 r2 r1 r0 rr).
  { destruct Hcells' as (Hj' & Hev' & Hsv'). split; [| split].
    - destruct Hj' as [j Hj']. exists j. apply (rw_cells_after _ _ _ m' m'' _ _ _ _ Hfr1' Hj');
        [rewrite unsigned_lit by lia; lia| intros; exact I].
    - destruct Hev' as [v Hev']. exists v. apply (rw_cells_after _ _ _ m' m'' _ _ _ _ Hfr1' Hev');
        [rewrite unsigned_lit by lia; lia| intros; exact I].
    - apply (rw_cells_after _ _ _ m' m'' _ _ _ _ Hfr1' Hsv'); [rewrite unsigned_lit by lia; lia| intros; exact I]. }
  assert (Hbuf'' : gzc_buf m'' sp2 bs).
  { split; [lia|]. split; [exact Hbs|]. destruct Hbuf' as [jd Hb]. exists jd.
    apply (rw_cells_after _ _ _ m' m'' _ _ _ _ Hfr1' Hb); [rewrite unsigned_lit by lia; lia| intros; exact I]. }
  (* bnez a0: falls through to the loads at 0x16848 *)
  unfold implM. apply impl_from_evt.
  zstep. first [if_lit | idtac]. try (cbv [negb]; cbv_concl_iota). ileave.
  subst sp2.
  apply (K bs fin' s'' m''); try assumption.
  - rewrite Ep', Ep. reflexivity.
  - rewrite Efd', Efd. reflexivity.
  - split; [rewrite Emb; exact Henv''|]. split; [exact Hwp''|]. split; [exact Hmd|]. split; [discriminate|].
    split; [exact Hrf''|]. split; [exact Hbyt'|]. split; [rewrite Ewr'; exact Hwr|].
    split; [unfold mf_addr; rewrite Ep'; exact Hofl''|]. split; [exact Herr''| exact Hfrm''].
Qed.

(** The loop's first round from 0x16824: fread and ferror inline, the GOT load of stderr and the format at 0x16848,
    then [gzc_body], with [gzc_loop] for the rounds after. *)
Lemma gzc_first : forall (fuel : nat) (c : gcl) (si s : GSt) (mi m : mem) (fin : mfile) (out : option G)
    (file sp0 lo : Z) (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (r4 r3 r2 r1 r0 rr : word) (F : bvmap 5 word) (fc : bv 32),
  3 <= mf_fd fin < 2 ^ 31 ->
  sp0 mod 16 = 0 -> gzc_room lo (sp0 - 16448) -> sp0 <= cl_B c -> sp0 <= 2 ^ 47 ->
  16384 * Z.of_nat (S fuel) <= POS_MAX -> gz_room out (16384 * Z.of_nat (S fuel)) ->
  gzc_inv c si s mi m fin out file sp0 lo tp -> gzc_cells m (sp0 - 16448) r4 r3 r2 r1 r0 rr ->
  (exists jb, rw_cells usegs m (sp0 - 16448 + 16) [CB 16384 jb]) -> frm0 fc ->
  implM usegs (mg_compress_loop gops gfuel (S fuel) fin out) s
    (gzc_exit c si mi file fin sp0 lo gp tp s5 s6 s7 s8 s9 s10 s11 r4 r3 r2 r1 r0 rr)
    (MS (mkR ra (wz (sp0 - 16448)) gp tp t0 t1 t2 (wz file) (wz (mf_addr fin)) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Ubsan.s_gz_compress + 0x60)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros fuel c si s mi m fin out file sp0 lo ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
    s11 t3 t4 t5 t6 r4 r3 r2 r1 r0 rr F fc Hfd Hsp Hroom HB H47 Hpm Hgr Hinv Hcells Hbuf Hfc.
  rewrite mg_compress_loop_S.
  eapply (gzc_read0 _ _ c si s mi m fin fin out file sp0 lo); try eassumption; try reflexivity.
  intros bs fin' s' m' ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F' fc' Ep' Efd' Hinv' Hcells'
    Hbuf' Hfc'.
  (* the loads: s2 = stderr through the GOT, s3 = "%s%s%s\n" *)
  pose proof Hinv' as (Henv' & _).
  pose proof (genvW_relro _ _ _ _ _ _ _ Henv') as Hrelro.
  pose proof (got_stderr_read m' Hrelro) as HG1. pose proof (stderr_var_read m' Hrelro) as HG2.
  unfold implM. apply impl_from_evt.
  do 5 zstep. ileave.
  apply (gzc_body fuel c si s' mi m' fin fin' out file sp0 lo bs); try assumption.
  intros out' s'' m'' ra'' t0'' t1'' t2'' a0'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' s4'' t3'' t4'' t5'' t6'' F'' fc''
    Hgr'' Hinv'' Hcells'' Hbuf'' Hfc''.
  assert (Hpm' : 16384 * Z.of_nat fuel <= POS_MAX) by (rewrite Nat2Z.inj_succ in Hpm; lia).
  apply (gzc_loop fuel c si s'' mi m'' fin fin' out' file sp0 lo); assumption.
Qed.

(** gz_compress's unrolled stack-clash probes at 0x167e0: three times [lui a2,0x1; sub sp,sp,a2; sd zero,0(sp)];
    every store lands in the free stack [lo, hi). *)
Lemma mg_probe3' : forall (P : machine_state -> Prop) (m0 m : mem) (lo hi S0 : Z)
    (ra gp tp t0 t1 t2 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  0 <= lo -> lo <= S0 - 12288 -> S0 - 4096 + 8 <= hi -> S0 < 2 ^ 64 ->
  stk usegs m lo hi -> mem_inv usegs m -> munch [(lo, hi)] m0 m -> wmono usegs m0 m ->
  (forall m' : mem, stk usegs m' lo hi -> mem_inv usegs m' -> munch [(lo, hi)] m0 m' -> wmono usegs m0 m' ->
     evt usegs P (MS (mkR ra (wz (S0 - 12288)) gp tp t0 t1 t2 s0v s1v a0 a1 (wz 4096) a3 a4 a5 a6 a7
                          s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6)
                     F (wz (symaddr (Symbols.Ubsan.s_gz_compress + 0x40)%Z)) fc None m' (seg_rom usegs))) ->
  evt usegs P (MS (mkR ra (wz S0) gp tp t0 t1 t2 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7
                       s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6)
                  F (wz (symaddr (Symbols.Ubsan.s_gz_compress + 0x1c)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros P m0 m lo hi S0 ra gp tp t0 t1 t2 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v
    t3 t4 t5 t6 F fc HLO HT HROOM HTOP ST MI MU WM K.
  (* page 1 *)
  zstep. step.
  remember (S0 + - (4096)) as A1 eqn:EA1.
  lazymatch goal with HS : stk usegs ?mm lo hi |- _ =>
    pose proof (mg_stk_store_ok mm lo hi A1 HS ltac:(lia) ltac:(lia)) as SOK end.
  step.
  lazymatch goal with |- context [Z_to_le_bytes 8 ?z] => change (Z_to_le_bytes 8 z) with (le8 (Z_to_bv 64 z)) end.
  store_done.
  (* page 2 *)
  zstep. step.
  remember (A1 + - (4096)) as A2 eqn:EA2.
  lazymatch goal with HS : stk usegs ?mm lo hi |- _ =>
    pose proof (mg_stk_store_ok mm lo hi A2 HS ltac:(lia) ltac:(lia)) as SOK end.
  step.
  lazymatch goal with |- context [Z_to_le_bytes 8 ?z] => change (Z_to_le_bytes 8 z) with (le8 (Z_to_bv 64 z)) end.
  store_done.
  (* page 3 *)
  zstep. step.
  remember (A2 + - (4096)) as A3 eqn:EA3.
  lazymatch goal with HS : stk usegs ?mm lo hi |- _ =>
    pose proof (mg_stk_store_ok mm lo hi A3 HS ltac:(lia) ltac:(lia)) as SOK end.
  step.
  lazymatch goal with |- context [Z_to_le_bytes 8 ?z] => change (Z_to_le_bytes 8 z) with (le8 (Z_to_bv 64 z)) end.
  store_done.
  subst A3 A2 A1.
  replace (S0 + - (4096) + - (4096) + - (4096)) with (S0 - 12288) by lia.
  apply K; assumption.
Qed.

Lemma mg_probe3 : forall (P : machine_state -> Prop) (m : mem) (lo hi S0 : Z)
    (ra gp tp t0 t1 t2 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  0 <= lo -> lo <= S0 - 12288 -> S0 - 4096 + 8 <= hi -> S0 < 2 ^ 64 ->
  stk usegs m lo hi -> mem_inv usegs m ->
  (forall m' : mem, stk usegs m' lo hi -> mem_inv usegs m' -> munch [(lo, hi)] m m' -> wmono usegs m m' ->
     evt usegs P (MS (mkR ra (wz (S0 - 12288)) gp tp t0 t1 t2 s0v s1v a0 a1 (wz 4096) a3 a4 a5 a6 a7
                          s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6)
                     F (wz (symaddr (Symbols.Ubsan.s_gz_compress + 0x40)%Z)) fc None m' (seg_rom usegs))) ->
  evt usegs P (MS (mkR ra (wz S0) gp tp t0 t1 t2 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7
                       s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6)
                  F (wz (symaddr (Symbols.Ubsan.s_gz_compress + 0x1c)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros P m lo hi S0 ra gp tp t0 t1 t2 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v
    t3 t4 t5 t6 F fc HLO HT HROOM HTOP ST MI K.
  apply (mg_probe3' P m m lo hi S0); try assumption.
  - apply munch_refl.
  - apply wmono_refl.
Qed.

(** gz_compress(in, out) at 0x167c4: the prologue and its probes, memset(buf, 0, BUFLEN), the loop, the tail. *)
Theorem gzc_ok : forall (fuel : nat) (fin : mfile) (out : option G) (file : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : gcl) (s : GSt) (lo : Z),
  genvW c s m (owned' out ++ mf_blk fin) sp tp lo ->
  gzc_room lo (bv_unsigned sp - 16448) -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  mf_wr fin = false -> 3 <= mf_fd fin < 2 ^ 31 -> rblock_range (mf_addr fin) FILE_BLOCK ->
  16384 * Z.of_nat fuel <= POS_MAX -> gz_room out (16384 * Z.of_nat fuel) ->
  wpre' s m file out -> (forall g, out = Some g -> g_mode g = GZ_WRITE) -> out <> None ->
  rf m fin -> Forall (fun x => 0 <= x < 256) (mf_buf fin) -> ofl_cells m (mf_addr fin) -> stderr_wfileE m ->
  a0 = wz (mf_addr fin) -> a1 = wz file ->
  implM usegs (mg_gz_compress gops gfuel fuel fin out) s
    (gzc_post c s m (bv_unsigned sp) lo ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz (symaddr Symbols.Ubsan.s_gz_compress)) fc None m (seg_rom usegs)).
Proof.
  intros until lo. intros Henv Hroom Hsp Hfc Hwr Hfd Hrb Hpm Hgr Hwp Hmd Hnn Hrf Hbyt Hofl Herr Ha0 Ha1.
  subst a0 a1.
  destruct fuel as [|fuel].
  { rewrite mg_gz_compress_tail. cbn [mg_compress_loop]. apply implM_munr_bind. }
  pose proof gW_env_laws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono
                             & Labove & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi. pose proof (Lstk _ _ _ _ _ _ _ Henv) as Hst.
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  destruct (genvW_nums _ _ _ _ _ _ _ Henv) as (NGT & NAC & NLO & NB & NB62 & N47 & NTP).
  unfold GLOBALS_TOP in NGT.
  pose proof Hroom as Hroom0. destruct Hroom as (Hr1 & Hr2 & Hr3 & Hr4 & Hr5 & Hr6 & Hr7 & Hr8).
  pose proof Hst as (Hlo0 & _ & _).
  unfold implM. apply impl_from_evt.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  carve_frame 48%nat Hst.
  do 7 zstep.
  (* the three probes *)
  eapply (mg_probe3 _ m1 lo (bv_unsigned sp + -48) (bv_unsigned sp + -2032)); try lia; try assumption.
  intros m2 ST2 MI2 MU2 WM2.
  do 2 zstep.
  set (sp0 := bv_unsigned sp) in *.
  replace (sp0 + -2032 - 12288 + -2128) with (sp0 - 16448) by lia.
  (* the saves survive the probes *)
  assert (FR2 : rw_cells usegs m2 (sp0 + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
  { apply (rw_cells_transport usegs [(lo, sp0 + -48)] m1 m2 _ _ FR MU2 WM2).
    cbn [disjoint_from cells_size csize Nat.add]. split; [lia| exact I]. }
  (* buf, err, junk carved from the free stack the probes leave *)
  destruct (stk_carve usegs m2 lo (sp0 + -48) (Z.to_nat 16384) ST2 ltac:(lia)) as (STb & jb & FRb).
  replace (sp0 + -48 - Z.of_nat (Z.to_nat 16384)) with (sp0 - 16448 + 16) in STb, FRb by lia.
  destruct (stk_carve usegs m2 lo (sp0 - 16448 + 16) (Z.to_nat 4) STb ltac:(lia)) as (STe & je & FRe).
  replace (sp0 - 16448 + 16 - Z.of_nat (Z.to_nat 4)) with (sp0 - 16448 + 12) in STe, FRe by lia.
  destruct (stk_carve usegs m2 lo (sp0 - 16448 + 12) (Z.to_nat 12) STe ltac:(lia)) as (STj & jj & FRj).
  replace (sp0 - 16448 + 12 - Z.of_nat (Z.to_nat 12)) with (sp0 - 16448) in STj, FRj by lia.
  (* mv s0,a1; mv s1,a0; memset(buf, 0, BUFLEN) *)
  do 6 zstep.
  eapply evt_cut; [eapply MgU.P.F_memset.memset_callZ; [exact FRb | exact MI2 | lia | lia | lia | lia] |].
  intros msm (q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & q8 & q9 & q10 & q11 & q12 & q13 & m3 & -> & MUM & WMM & MIM & FZ).
  replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_gz_compress + 0x60)%Z))) with (wz (symaddr (Symbols.Ubsan.s_gz_compress + 0x60)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  assert (FR3 : rw_cells usegs m3 (sp0 + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
  { apply (rw_cells_transport usegs _ m2 m3 _ _ FR2 MUM WMM).
    cbn [disjoint_from cells_size csize Nat.add]. split; [lia| exact I]. }
  assert (FRe3 : rw_cells usegs m3 (sp0 - 16448 + 12) [CB (Z.to_nat 4) je]).
  { apply (rw_cells_transport usegs _ m2 m3 _ _ FRe MUM WMM).
    cbn [disjoint_from cells_size csize]. split; [lia| exact I]. }
  assert (FRj3 : rw_cells usegs m3 (sp0 - 16448) [CB (Z.to_nat 12) jj]).
  { apply (rw_cells_transport usegs _ m2 m3 _ _ FRj MUM WMM).
    cbn [disjoint_from cells_size csize]. split; [lia| exact I]. }
  (* env at sp2, and what the probes, the saves and memset keep of the caller *)
  assert (MU03 : munch [(lo, sp0)] m m3).
  { apply (munch_trans _ m m1 m3 MU). apply (munch_trans _ m1 m2 m3).
    - apply (munch_weaken [(lo, sp0 + -48)]); [| exact MU2].
      intros x Hx. cbn [outside] in *. destruct Hx as [Hx _]. split; [lia| exact I].
    - apply (munch_weaken [(sp0 - 16448 + 16, sp0 - 16448 + 16 + 16384)]); [| exact MUM].
      intros x Hx. cbn [outside] in *. destruct Hx as [Hx _]. split; [lia| exact I]. }
  pose proof (wmono_trans usegs _ _ _ (wmono_trans usegs _ _ _ WM WM2) WMM) as WM03.
  assert (MUt : munch ((lo, sp0) :: fp_of gaddr (owned' out ++ mf_blk fin)) m m3).
  { apply (munch_weaken [(lo, sp0)]); [| exact MU03]. intros x Hx. cbn [outside] in *. destruct Hx as [Hx _].
    split; [exact Hx| exact I]. }
  pose proof (Lpush c s m m3 (owned' out ++ mf_blk fin) sp (wz (sp0 - 16448)) tp lo Henv
                ltac:(rewrite unsigned_lit by lia; unfold sp0; lia) MUt WM03 MIM) as Henv1.
  assert (Hlow : forall a, a < lo -> outside [(lo, sp0)] a) by (intros a Ha; cbn [outside]; split; [lia| exact I]).
  destruct (genvW_blk _ _ _ _ _ _ _ (mf_ptr fin) FILE_BLOCK Henv ltac:(apply in_or_app; right; left; reflexivity))
    as (HF0 & _ & HFlo).
  change (gaddr (mf_ptr fin)) with (mf_addr fin) in HF0, HFlo. unfold FILE_BLOCK in HFlo.
  destruct out as [g|]; [| exfalso; apply Hnn; reflexivity].
  assert (Hwp1 : wpre' s m3 file (Some g)).
  { apply (wpre_keeps s s m m3 file g Hwp).
    apply (munch_keeps usegs [(lo, sp0)] _ m m3 MU03 WM03).
    intros x Hx. apply Hlow.
    assert (Hx' : ~ outside (fp_of gaddr (owned' (Some g) ++ mf_blk fin)) x)
      by (intros Ho; apply Hx; rewrite fp_of_app in Ho; exact (outside_app_l _ _ _ Ho)).
    destruct (genvW_fp _ _ _ _ _ _ _ x Henv Hx') as [A1 A2]. lia. }
  assert (Hrf1 : rf m3 fin).
  { apply (rf_agree m m3 fin Hrf).
    { apply (tid_agree_munch _ m m3 MU03). intros a Ha. apply Hlow. unfold RATP in *. lia. }
    apply (agree_of_munch _ _ _ _ _ MU03). intros a Ha. apply Hlow.
    unfold FILE_BLOCK in Ha. lia. }
  assert (Hofl1 : ofl_cells m3 (mf_addr fin)).
  { apply (ofl_cells_agree m m3 _ Hofl). apply (agree_of_munch _ _ _ _ _ MU03). intros a Ha. apply Hlow.
    unfold OFL_LOCK in Ha. lia. }
  assert (Herr1 : stderr_wfileE m3).
  { apply (stderr_wfileE_agree m m3 Herr). apply (agree_of_munch _ _ _ _ _ MU03). intros a Ha. apply Hlow. lia. }
  assert (Hfrm1 : gframeW c s s m m3 (wz sp0) GZU_X0).
  { unfold sp0. rewrite Z_to_bv_bv_unsigned.
    apply (Lloc c s m m3 sp GZU_X0 lo); [exact MU03 | exact WM03 | exists (owned' (Some g) ++ mf_blk fin), tp, lo;
      split; [exact Henv| lia]]. }
  assert (Hinv1 : gzc_inv c s s m m3 fin (Some g) file sp0 lo tp).
  { split; [exact Henv1|]. split; [exact Hwp1|]. split; [exact Hmd|]. split; [discriminate|].
    split; [exact Hrf1|]. split; [exact Hbyt|]. split; [exact Hwr|].
    split; [exact Hofl1| split; [exact Herr1| exact Hfrm1]]. }
  assert (Hcells1 : gzc_cells m3 (sp0 - 16448) s4 s3 s2 s1 s0 ra).
  { split; [| split].
    - exists jj. replace (Z.to_nat 12) with 12%nat in FRj3 by reflexivity. exact FRj3.
    - exists (le_bytes_to_word je). apply rw_cells_cb4_c4.
      replace (Z.to_nat 4) with 4%nat in FRe3 by reflexivity. exact FRe3.
    - replace (sp0 - 16448 + 16400) with (sp0 + -48) by lia. exact FR3. }
  assert (Hbuf1 : exists jb, rw_cells usegs m3 (sp0 - 16448 + 16) [CB 16384 jb]) by (eexists; exact FZ).
  (* the loop, then the tail *)
  apply evt_done. ileave.
  rewrite mg_gz_compress_tail. eapply implM_bind.
  { eapply (gzc_first fuel c s s m m3 fin (Some g) file sp0 lo); eassumption. }
  intros [fin' out'] s' ms' Hex.
  destruct Hex as (ra' & u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & v4 & u3 & u4 & u5 & u6 & F' & fc'
                   & m' & Ems & Hfc' & Ep' & Efd' & Hgr' & Hinv' & Hcells' & Hbuf').
  subst ms'. cbn [fst snd] in *.
  apply (gzc_tail fin fin' out' c s s' m m' file sp0 lo (owned' (Some g) ++ mf_blk fin)); try assumption.
  unfold sp0. rewrite Z_to_bv_bv_unsigned. exact Henv.
Qed.

End Gzc.
