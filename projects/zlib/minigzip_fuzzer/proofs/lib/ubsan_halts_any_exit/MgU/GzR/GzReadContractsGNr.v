(** * GzR.GzReadContractsGNr — plain gz_read / gzread / gzfread with the caller's buffer outside the image (       , R5;
                     19:34Z item 4,         20:08Z item 3; gzio row 1 at alloc_forced_cfg)

    gz_read's direct GZIP arm calls gz_decomp at user = true on a window of the caller's buffer, and plain gz_decomp now
    takes the buffer outside the image (       's GzR/MgU.GzR.GzReadContractsGN.gz_decomp_stmtGrN, [buf_offimg]; the old
    gz_decomp_stmtGr is unprovable: the inflate N forms' G3).  [rd_bufG] gives [0 < Bf] and the 2^63 bound, but the plain
    client admits statics inside the image, so the off-image fact is a premise here, carried up to gzread / gzfread,
    whose caller (the driver) passes VLAs on its stack (at or above lo, and lo >= 0x62000 at the plain env).
    [gz_read_stmtGN] / [gzread_stmtGN] / [gzfread_stmtGN]: R0's [MgU.GzR.GzReadContractsG.gz_read_stmtG] / [gzread_stmtG] /
    [gzfread_stmtG] word for word, plus [rd_offimgN Bf n ->] after the [gz_room] premise.  In R0's section vocabulary,
    for                to move into GzReadContractsG at assembly.  The ASan forms need none (buf_homeA gives it). *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRead GzClose GzRel GzContracts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import GzReadContracts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import GzReadContractsG.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(** The caller's buffer [Bf, Bf + n) outside the plain image [0x10000, 0x62000). *)
Definition rd_offimgN (Bf n : Z) : Prop := Bf + n <= 0x10000 \/ (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= Bf.

Section ReadContractsGNr.
Variable segs : list Segment.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Variable gfuel : nat.
Variable pc_of : gz_fn -> Z.
Variable stack_of : gz_fn -> Z.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable rd_file : St -> Z -> Prop.

Local Notation gzc := (gz_contract segs pc_of stack_of dblocks iblocks env frame).
Local Notation atf := (at_file segs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation rd_liveG := (MgU.GzR.GzReadContractsG.rd_liveG segs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_file).
Local Notation rd_afterG := (MgU.GzR.GzReadContractsG.rd_afterG segs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_file).
Local Notation rd_bufG := (MgU.GzR.GzReadContractsG.rd_bufG segs client).
Local Notation rd_arrG := (MgU.GzR.GzReadContractsG.rd_arrG segs).
Local Notation rd_okG := (MgU.GzR.GzReadContractsG.rd_okG rd_file).
Local Notation rapiG := (MgU.GzR.GzReadContractsG.rapiG segs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

Definition gz_read_stmtGN : Prop :=
  forall (g : G) (file Bf len : Z),
  0 <= len < 2 ^ 31 -> gz_room (Some g) len -> rd_offimgN Bf len ->
  gzc FGz_read (Some g) (gz_read gops gfuel g len) [(Bf, Bf + len)] (fun r => Some (fst r))
    (fun c s m sp a0 a1 a2 _ _ _ _ _ => rd_liveG g file s m a0 /\ a1 = wz Bf /\ a2 = wz len /\ rd_bufG c s m sp Bf len)
    (fun r s' m' a0' => a0' = wz (zlen (snd r)) /\ rd_afterG file (Some (fst r)) s' m'
                        /\ bytes_at segs m' Bf (gz_bytes (snd r))
                        /\ g_mode (fst r) = GZ_READ /\ gz_used (fst r) <= gz_used g + len /\ zlen (snd r) <= len
                        /\ rd_arrG m' Bf len /\ g_fd (fst r) = g_fd g /\ x_pos (g_x g) <= x_pos (g_x (fst r))).

Definition gzread_stmtGN : Prop :=
  forall (f : option G) (file Bf len : Z),
  0 <= len < 2 ^ 31 -> api_okG f -> gz_room f len -> rd_offimgN Bf len ->
  gzc FGzread f (gzread gops gfuel f len) [(Bf, Bf + len)] (fun r => fst (fst r))
    (fun c s m sp a0 a1 a2 _ _ _ _ _ => atf f file s m a0 /\ a1 = wz Bf /\ a2 = wz len /\ rd_bufG c s m sp Bf len
                                        /\ rd_okG f s)
    (fun r s' m' a0' => rapiG f len file (fst r) s' m' a0' /\ rd_okG (fst (fst r)) s'
                        /\ bytes_at segs m' Bf (gz_bytes (snd r)) /\ rd_arrG m' Bf len).

Definition gzfread_stmtGN : Prop :=
  forall (f : option G) (file Bf size nitems : Z),
  0 <= size < 2 ^ 31 -> 0 <= nitems < 2 ^ 31 -> size * nitems < 2 ^ 31 -> api_okG f -> gz_room f (size * nitems) ->
  rd_offimgN Bf (size * nitems) ->
  gzc FGzfread f (gzfread gops gfuel size nitems f) [(Bf, Bf + size * nitems)] (fun r => fst (fst r))
    (fun c s m sp a0 a1 a2 a3 _ _ _ _ => a0 = wz Bf /\ a1 = wz size /\ a2 = wz nitems /\ atf f file s m a3
                                         /\ rd_bufG c s m sp Bf (size * nitems) /\ rd_okG f s)
    (fun r s' m' a0' => rapiG f (size * nitems) file (fst r) s' m' a0' /\ rd_okG (fst (fst r)) s'
                        /\ bytes_at segs m' Bf (gz_bytes (snd r)) /\ rd_arrG m' Bf (size * nitems)).

(** The old forms give the new ones (the premise is extra). *)
Lemma gz_read_stmtGN_of :
  gz_read_stmtG segs gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client
    rd_file -> gz_read_stmtGN.
Proof. intros H g file Bf len E1 E2 _. exact (H g file Bf len E1 E2). Qed.

Lemma gzread_stmtGN_of :
  gzread_stmtG segs gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client
    rd_file -> gzread_stmtGN.
Proof. intros H f file Bf len E1 E2 E3 _. exact (H f file Bf len E1 E2 E3). Qed.

Lemma gzfread_stmtGN_of :
  gzfread_stmtG segs gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client
    rd_file -> gzfread_stmtGN.
Proof. intros H f file Bf size nitems E1 E2 E3 E4 E5 _. exact (H f file Bf size nitems E1 E2 E3 E4 E5). Qed.

End ReadContractsGNr.
