(** * MgT.TdInstC — B3: S3's top at [TDOW] with        's four gz TD facts discharged (       , 2026-11-03;
      TL 20:13Z item 3;        's census row B3)

    [C_gzread], [C_gzwrite], [C_gzclose_r], [C_gzclose_w]: MgT.TdInst's four gz hypotheses (by inode), proved by
           's package
                          (             9e82d1eb):
    - TD_gzread    := MgTG.TdGzReadE's [tdW_gzread];
    - TD_gzwrite   := MgTG.TdGzWriteTop's [tdW_gzwrite];
    - TD_gzclose_r := MgTG.TdGzCloseRS's [td_gzclose_r_s3];
    - TD_gzclose_w := MgTG.TdGzCloseW's [tdW_gzclose_w].
    TD_gzwrite / TD_gzclose_w carry        's 13:31Z fit item, [0 <= lv <= 9] and [0 <= st <= Z_FIXED], which this
    seat's copy of        's S3 (Mg3/MgS3C, MgS3T, MgS3J) now threads from file_compress's gzopen (handed back to
            by         ).  New Section premises:        's [GFUEL : 2 ^ 62 + 4 <= Z.of_nat gfuel] and the
    [RunRnd] context.  The Section hypotheses left: SE, FIN1 / FIN2, OUTB (       's [outb_ok] plugs it at the top) and
    R2L.  NEW. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Exec ITree Nodes Ceiling RelSpec RelSpecF.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad Stdio Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzDA Require Import Br_qz.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzW Require Import DInstance DInit2c.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzLib GzRead GzClose GzWrite.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzGhost GzStW GzModelsRS GzOpenMg GzOpsMg GzStdioMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require MFile.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgSAll MgWFile MgWLoop MgWInit MgS5Sess MgS5Call MgGzLemmas
  MgWSess MgWWrite MgWFirst MgWClose MgWFail MgWFail2 MgWOpen MgWHok MgWFrame MgRFile MgRInv MgStdioF MgStdioR
  MgS3TD MgS3U MgS3C MgS3T MgS3J.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require KStep MSafe.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require MOwn MHandle.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgT Require Import TdInst.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgTG Require TdGzReadE TdGzWriteTop TdGzCloseW TdGzCloseRS.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section TdInstC.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Variable strerror : Z -> list Z.
Local Notation gops := (gr_opsMg vsnprintf).
Local Notation G := (gzst gptr GDS GISR).
Local Notation pIN := (bytes_of (sealZ IN_NAME)).
Local Notation pOUT := (bytes_of (sealZ OUT_NAME)).
Local Notation TDO := (tdo TDOW).
Local Notation hblk := hblkW.
Local Notation ob := (oblk hblkW).

Hypothesis GFUEL : 2 ^ 62 + 4 <= Z.of_nat gfuel.
Hypothesis SE : forall e, zlen (strerror e) < 2 ^ 62.
(*         (B6, 2026-11-03): S5's Z_FINISH facts in session form (Mg3/MgWClose's FIN1T / FIN2T; Mg3/MgS3Fin
   discharges them); carried onto this file by          *)
Hypothesis FIN1 : FIN1T.
Hypothesis FIN2 : FIN2T.
Hypothesis OB : OUTB.
Hypothesis R2 : R2L.

(** The four facts, word for word TdInst's hypotheses (by inode). *)
Lemma C_gzread : forall (F x : list Z) (i : Fs.ino) (g : G) (s0 : GSt) (fd off : Z) (R : list Z),
  zlen F <= 4294967290 -> fmagic F -> (F <> [] -> r2_fit F x) -> (F <> [] -> istep_fit F) -> (F <> [] -> istep_prog F) ->
  rfile s0 fd i F off -> fd_rangeb fd = true -> rph fd F x g off R ->
  TDO (hblk g) (fun s => s = s0) (gzread gops gfuel (Some g) MG_BUFLENW) (fun r => ob (fst (fst r)))
      (fun _ _ => True).
Proof.
  intros F x i g s0 fd off R H1 H2 H3 H4 H5 H6 H7 H8.
  exact (TdGzReadE.tdW_gzread vsnprintf gfuel GFUEL i F x g s0 fd off R H1 H2 H3 H4 H5 H6 H7 H8).
Qed.

Lemma C_gzwrite : forall (g : G) (s0 : GSt) (iW : Fs.ino) (lv st : Z) (fed bs : list Z),
  0 <= lv <= 9 -> 0 <= st <= Z_FIXED -> WP iW lv st g s0 fed -> bytes_ok bs -> 0 < zlen bs < 2 ^ 31 ->
  zlen fed + zlen bs <= MG_MAXSIZE ->
  TDO (hblk g) (fun s => s = s0) (gzwrite gops gfuel (Some g) bs (zlen bs)) (fun r => ob (fst r)) (fun _ _ => True).
Proof.
  intros g s0 iW lv st fed bs Hlv Hst Hwp Hb Hl Hf.
  exact (TdGzWriteTop.tdW_gzwrite vsnprintf gfuel GFUEL iW g s0 lv st fed bs Hlv Hst Hwp Hb Hl Hf).
Qed.

Lemma C_gzclose_r : forall (g : G) (s0 : GSt),
  g_mode g = GZ_READ -> fd_rangeb (g_fd g) = true -> rzok g ->
  TDO (hblk g) (fun s => s = s0) (gzclose gops gfuel (Some g)) (fun _ => [])
      (fun _ s => fd_lookup (gs_fds s) (Z_to_bv 64 (g_fd g)) = None).
Proof.
  intros g s0 Hm Hfd Hz.
  exact (TdGzCloseRS.td_gzclose_r_s3 vsnprintf gfuel g s0 Hm Hfd Hz).
Qed.

Lemma C_gzclose_w : forall (g : G) (s0 : GSt) (iW : Fs.ino) (lv st : Z) (fed : list Z),
  0 <= lv <= 9 -> 0 <= st <= Z_FIXED -> bytes_ok fed -> WP iW lv st g s0 fed -> zlen fed <= MG_MAXSIZE ->
  TDO (hblk g) (fun s => s = s0) (gzclose gops gfuel (Some g)) (fun _ => [])
      (fun _ s => fd_lookup (gs_fds s) (Z_to_bv 64 (g_fd g)) = None).
Proof.
  intros g s0 iW lv st fed Hlv Hst HB Hwp Hf.
  exact (TdGzCloseW.tdW_gzclose_w vsnprintf gfuel GFUEL iW FIN1 FIN2 g s0 lv st fed Hlv Hst HB Hwp Hf).
Qed.

End TdInstC.
