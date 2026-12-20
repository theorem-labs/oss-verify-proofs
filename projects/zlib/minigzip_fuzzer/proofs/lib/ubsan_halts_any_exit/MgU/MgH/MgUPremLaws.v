(** * MgU.MgH.MgUPremLaws — U6_PREM with its five laws PROVED (       , H-ubsan U6 option (a), 2026-11-04)

    [mk_u6_prem]: a [u6_prem] from its ten callee contracts alone; the three keep laws and the two frame laws are
    MgU/GzInst/GzSegsBridge's [grU_*] (the plain laws through the segment bridge).  So what U2 / U5 owe at MU is the
    ten arguments of [mk_u6_prem]: strlen, gzopen (both forms), gz_write, gzclose (both modes), the three gzerror sites
    and gzread.  No Axiom, no Admitted.  NEW.
           2026-11-12 (zlib 1.4): an eleventh argument, gz_error at its second form (MgUPrem's new field
    [up_gz_error2]: 1.4's gzwrite clears the error first). *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzSegsBridge.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require IInstRUi.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgUPrem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require GzZrdU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzH Require GzStackTableMU.

(**         (TL 04:57Z item 1): the read handle's inflate relation is pc-inflate's MU [IInstRUi.zriUI gaddr], so its
    keep and frame laws are pc-inflate's [zriUI_keep] / [zriUI_frame] (r1 used GzSegsBridge's, at plain gr_zri). *)
Definition mk_u6_prem {CE__ : Ceiling} {RN__ : RunRnd} strlen gzopen gzopen_ro gz_write gz_error2 gzclose_wr gzerror_w
    gzerror_wfin gzclose_rd gzread gzerror_r : u6_prem CE__ RN__ :=
  {| up_strlen := strlen; up_gzopen := gzopen; up_gzopen_ro := gzopen_ro;
     up_zrd_keep := MgU.GzInst.GzZrdU.grU_zrd_keep; up_zri_keep := IInstRUi.zriUI_keep gaddr; up_zrdE_keep := MgU.GzInst.GzZrdU.grU_zrdE_keep;
     up_zrd_frame := MgU.GzInst.GzZrdU.grU_zrd_frame; up_zri_frame := IInstRUi.zriUI_frame gaddr;
     up_gz_write := gz_write; up_gz_error2 := gz_error2; up_gzclose_wr := gzclose_wr; up_gzerror_w := gzerror_w;
     up_gzerror_wfin := gzerror_wfin; up_gzclose_rd := gzclose_rd; up_gzread := gzread; up_gzerror_r := gzerror_r |}.

Check @mk_u6_prem.
