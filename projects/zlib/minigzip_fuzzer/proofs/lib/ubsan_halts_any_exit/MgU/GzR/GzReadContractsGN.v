(** * GzR.GzReadContractsGN — plain gz_decomp with the caller buffer outside the image (       , 2026-11-02; R0's
      19:34Z YES to        's 19:30Z proposal; gzio row 1 at alloc_forced_cfg)

    [gz_decomp_stmtGrN] / [gz_decomp_stmtGN]: R0's [MgU.GzR.GzReadContractsG.gz_decomp_stmtGr] / [gz_decomp_stmtG] word for word,
    plus one premise at user = true: the caller's buffer is outside the plain image [0x10000, 0x62000), with the bounds
    the inflate N forms' client case asks (               19:34Z item 4). gz_decomp hands a window of that buffer to
    inflate, whose N forms (MgU.GzR.GzReadCallsG.inflate_specN) ask G3: a client output buffer outside the image. The plain
    client admits statics inside it (GzInst/MgU.GzInst.GzEnv.v gclient's [gstatic]), so the fact comes from gz_decomp's caller:
    gz_read's direct branch, up to gzread / gzfread, where the driver's buffers are VLAs on its stack. In R0's section
    vocabulary, so                can move both into GzReadContractsG at assembly. *)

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

Section ReadContractsGN.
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
Local Notation rd_liveG := (MgU.GzR.GzReadContractsG.rd_liveG segs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_file).
Local Notation rd_afterG := (MgU.GzR.GzReadContractsG.rd_afterG segs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_file).
Local Notation rd_bufG := (MgU.GzR.GzReadContractsG.rd_bufG segs client).
Local Notation rd_arrG := (MgU.GzR.GzReadContractsG.rd_arrG segs).

(** The caller's buffer outside the plain image, with the client case's bounds. *)
Definition buf_offimg (g : G) (Bo : Z) : Prop :=
  (Bo + s_aout (g_strm g) <= 0x10000 \/ (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= Bo) /\ 0 < Bo /\ Bo + s_aout (g_strm g) < 2 ^ 63.

Definition gz_decomp_stmtGN : Prop :=
  forall (g : G) (file Bo : Z) (user : bool),
  g_how g = GZIP -> 0 < s_aout (g_strm g) < 2 ^ 31 -> (user = true -> buf_offimg g Bo) ->
  gzc FGz_decomp (Some g) (gz_decomp gops gfuel g user)
    (if user then [(Bo, Bo + s_aout (g_strm g))] else []) (fun r => Some (fst (fst r)))
    (fun c s m sp a0 _ _ _ _ _ _ _ =>
       rd_liveG g file s m a0
       /\ rw_cells segs m (file + GZ_OFF_STRM + 24) [C8 (wz Bo); C4 (wz (s_aout (g_strm g)))]
       /\ (user = false -> exists p, b_ptr (g_out g) = Some p /\ Bo = addr p + s_nout (g_strm g)
                                     /\ 0 <= s_nout (g_strm g) /\ s_nout (g_strm g) + s_aout (g_strm g) <= 2 * g_size g)
       /\ (user = true -> rd_bufG c s m sp Bo (s_aout (g_strm g))))
    (fun r s' m' a0' =>
       a0' = gzw (snd r) /\ (snd r = 0 \/ snd r = -1) /\ g_mode (fst (fst r)) = GZ_READ
       /\ (user = false -> rd_afterG file (Some (fst (fst r))) s' m')
       /\ (user = true -> bytes_at segs m' file (le4 (wz (x_have (g_x (fst (fst r))))))
                          /\ forall m'' : mem,
                             (forall a : word, bv_unsigned a < file \/ file + 4 <= bv_unsigned a -> m'' a = m' a) ->
                             bytes_at segs m'' file (le4 (wz 0)) ->
                             rd_afterG file (Some (set_have 0 (fst (fst r)))) s' m'')
       /\ same_posG g (fst (fst r))
       /\ (user = true -> bytes_at segs m' Bo (gz_bytes (snd (fst r))) /\ rd_arrG m' Bo (s_aout (g_strm g)))
       /\ look_resG (fst (fst r), snd r)
       /\ (user = true -> snd r = 0 -> x_have (g_x (fst (fst r))) = zlen (snd (fst r))
                                      /\ zlen (snd (fst r)) <= s_aout (g_strm g))).

Definition gz_decomp_stmtGrN : Prop :=
  forall (g : G) (file Bo : Z) (user : bool),
  g_how g = GZIP -> 0 < s_aout (g_strm g) < 2 ^ 31 -> (user = true -> buf_offimg g Bo) ->
  gzc FGz_decomp (Some g) (gz_decomp gops gfuel g user)
    (if user then [(Bo, Bo + s_aout (g_strm g))] else []) (fun r => Some (fst (fst r)))
    (fun c s m sp a0 _ _ _ _ _ _ _ =>
       rd_liveG g file s m a0
       /\ rw_cells segs m (file + GZ_OFF_STRM + 24) [C8 (wz Bo); C4 (wz (s_aout (g_strm g)))]
       /\ (user = false -> exists p, b_ptr (g_out g) = Some p /\ Bo = addr p + s_nout (g_strm g)
                                     /\ 0 <= s_nout (g_strm g) /\ s_nout (g_strm g) + s_aout (g_strm g) <= 2 * g_size g)
       /\ (user = true -> rd_bufG c s m sp Bo (s_aout (g_strm g))))
    (fun r s' m' a0' =>
       a0' = gzw (snd r) /\ (snd r = 0 \/ snd r = -1) /\ g_mode (fst (fst r)) = GZ_READ
       /\ (user = false -> rd_afterG file (Some (fst (fst r))) s' m')
       /\ (user = true -> rw_cells segs m' file [C4 (wz (x_have (g_x (fst (fst r)))))]
                          /\ forall m'' : mem,
                             (forall a : word, bv_unsigned a < file \/ file + 4 <= bv_unsigned a -> m'' a = m' a) ->
                             bytes_at segs m'' file (le4 (wz 0)) ->
                             rd_afterG file (Some (set_have 0 (fst (fst r)))) s' m'')
       /\ same_posG g (fst (fst r))
       /\ (user = true -> bytes_at segs m' Bo (gz_bytes (snd (fst r))) /\ rd_arrG m' Bo (s_aout (g_strm g)))
       /\ look_resG (fst (fst r), snd r)
       /\ (user = true -> snd r = 0 -> x_have (g_x (fst (fst r))) = zlen (snd (fst r))
                                      /\ zlen (snd (fst r)) <= s_aout (g_strm g))
       /\ (user = true -> snd r = -1 -> rd_afterG file (Some (fst (fst r))) s' m')).

(** The old forms give the new ones (the premise is extra). *)
Lemma gz_decomp_stmtGN_of :
  gz_decomp_stmtG segs gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client
    rd_file -> gz_decomp_stmtGN.
Proof. intros H g file Bo user E1 E2 _. exact (H g file Bo user E1 E2). Qed.

Lemma gz_decomp_stmtGrN_of :
  gz_decomp_stmtGr segs gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client
    rd_file -> gz_decomp_stmtGrN.
Proof. intros H g file Bo user E1 E2 _. exact (H g file Bo user E1 E2). Qed.

End ReadContractsGN.
