(*         H-ubsan U3: the UBSan image MU for the MgU copies (the plain Lib/Image keeps psegs, the plain
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-ubsan) *)
(* reloc_lits: moved to the unpatched link (0004-ubsan) *)
   Lib/Stage keeps pstage). *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Import Tgt_minigzip_fuzzer_ubsan.

Definition usegs : list Segment := Tgt_minigzip_fuzzer_ubsan.M.loaded_segments.

(** the driver's read stage in MU (d_read_stage; plain Lib/Stage's pstage is MP's) *)
Definition ustage_mg : Z := (symaddr Symbols.Ubsan.s_read_stage).
