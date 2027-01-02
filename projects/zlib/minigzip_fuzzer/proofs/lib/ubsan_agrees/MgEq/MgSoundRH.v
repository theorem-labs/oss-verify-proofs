(** * MgEq.MgSoundRH — RelHyps at minigzip's records and S5's relation (       , 2026-11-03; S5 P4)

    GzM/MRel's [RelHyps (gr_opsMg vsnprintf) (mrefops vsnprintf) RDz RI (@RMiE nameok ne)]: MgSoundZ's
    [relhyps_mg] at MgSound's [RMiE], with the monad / allocator laws (MgSound), the file fields (MgSoundF,
    MgSoundO) and the inflate fields at [RI] (section hypotheses: IJUNK,        's).  The facts read of [ne] and
    [nameok] are section hypotheses: [NE_NOMEM] and the name facts. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzOpenMg GzModelsRS GzOblMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.GzM Require Import MRel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MFile.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgEq Require Import MgRefuse MgEqStmt MgPDW MgPDPaths MgPDNodes MgRef MgSoundStmt MgSound MgSoundF MgSoundO MgSoundZ.
Import ListNotations.
Local Open Scope Z_scope.

Section RH.
Context {CE__ : Ceiling}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable nameok : Fs.Fs -> Prop.
Variable ne : node -> Model -> Prop.
Hypothesis NE_NOMEM : forall n mo, ne n mo -> no_enomemG n mo.
Hypothesis NAMEOK_OPEN : forall fs p fl, nameok fs -> nameok (open_fs fs p fl).
Hypothesis NAMEOK_SET : forall fs i d, nameok fs -> nameok (Fs.fs_set_ino_data fs i d).

Local Notation ops1 := (gr_opsMg vsnprintf).
Local Notation ops2 := (mrefops vsnprintf).

(** The inflate fields at [RI]. *)
Variable RI : GISR -> MRIS -> Prop.
Hypothesis HI_init2 : RMiE nameok ne (Rsum RI eq) (gi_init2 ops1) (gi_init2 ops2).
Hypothesis HI_inflate : forall i1 i2 inb ao, RI i1 i2 ->
  RMiE nameok ne
    (fun r1 r2 => RI (iz_st r1) (iz_st r2) /\ iz_used r1 = iz_used r2 /\ iz_out r1 = iz_out r2 /\ iz_rc r1 = iz_rc r2
                  /\ iz_msg r1 = iz_msg r2 /\ 0 <= iz_used r1 <= zlen inb /\ zlen (iz_out r1) <= Z.max 0 ao)
    (gi_inflate ops1 i1 inb ao) (gi_inflate ops2 i2 inb ao).
Hypothesis HI_reset : forall i1 i2, RI i1 i2 -> RI (gi_reset ops1 i1) (gi_reset ops2 i2).
Hypothesis HI_end : forall i1 i2, RI i1 i2 -> RMiE nameok ne eq (gi_end ops1 i1) (gi_end ops2 i2).

Theorem RH_mg : RelHyps ops1 ops2 RDz RI (@RMiE nameok ne).
Proof.
  apply relhyps_mg; intros;
    first [ exact HI_init2 | apply HI_inflate; assumption | apply HI_reset; assumption | apply HI_end; assumption
          | apply RMiE_ret; assumption
          | apply RMiE_malloc; exact NE_NOMEM | apply RMiE_free; exact NE_NOMEM | apply RMiE_fresh
          | apply RMiE_unr_bind | apply RMiE_unr
          | apply RMiE_assoc1; assumption | apply RMiE_assoc2; assumption
          | apply RMiE_write; exact NAMEOK_SET | apply RMiE_read | apply RMiE_lseek | apply RMiE_close
          | apply RMiE_open; first [exact NAMEOK_OPEN | assumption]
          | apply RMiE_fcntl
          | eapply RMiE_bind; eassumption | eapply RMiE_mono; eassumption ].
Qed.

End RH.
