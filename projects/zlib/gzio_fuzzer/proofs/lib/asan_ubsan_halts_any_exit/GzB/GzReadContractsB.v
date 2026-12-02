(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRead GzClose GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzR Require Import GzReadContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzLibContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAW Require Import GzPotA.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Section ReadContractsA.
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
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable rd_eof : St -> Z -> Prop.
Variable RT : rt_sig.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Variable fk_of : gz_fn -> nat.
Variable cr_of : gz_fn -> Z.
Variable lv_of : gz_fn -> nat.

Local Notation gzc := (gz_contract_A pc_of stack_of addr dblocks iblocks env frame cl_live cl_frames RT nstep fk_of cr_of
                         lv_of).
Local Notation atf := (at_file bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation gzh := (gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation rd_ok := (GzReadContracts.rd_ok rd_eof).
Local Notation rd_after := (GzReadContracts.rd_after bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof).
Local Notation rd_live := (GzReadContracts.rd_live bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof).
Local Notation rd_buf := (GzReadContracts.rd_buf bsegs client).
Local Notation rd_arr := (GzReadContracts.rd_arr bsegs).
Local Notation rapi := (res_api bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

Definition buf_homeA (c : Cl) (sp : word) (Bf n : Z) : Prop :=
  0 < n -> (exists p k, In (p, k) (cl_live c) /\ p <= Bf /\ Bf + n <= p + k) \/ bv_unsigned sp <= Bf.

(** gzread(file, buf, len): [GzReadContracts.gzread_stmt]'s text; the caller's buffer [(Bf, len)]; errno (1.4). *)
Definition gzread_stmtA : Prop :=
  forall (f : option G) (file Bf len : Z),
  0 <= len < 2 ^ 31 -> api_ok f -> gz_room f len ->
  gzc FGzread f (gzread gops gfuel f len) ((Bf, Bf + len) :: ERRNO_IV) (fun r => fst (fst r))
    (fun c s m sp a0 a1 a2 _ _ _ _ _ => atf f file s m a0 /\ a1 = wz Bf /\ a2 = wz len /\ rd_buf c s m sp Bf len
                                        /\ rd_ok f s /\ buf_homeA c sp Bf len /\ errno_cellA m)
    (fun _ _ _ _ => [(Bf, len)])
    (fun r s' m' a0' => rapi f len file (fst r) s' m' a0' /\ rd_ok (fst (fst r)) s'
                        /\ bytes_at bsegs m' Bf (gz_bytes (snd r)) /\ rd_arr m' Bf len /\ pot_keep f (fst (fst r))
                        /\ errno_cellA m').

(** gzfread(buf, size, nitems, file): [GzReadContracts.gzfread_stmt]'s text; the caller's buffer
    [(Bf, size * nitems)]; errno (1.4). *)
Definition gzfread_stmtA : Prop :=
  forall (f : option G) (file Bf size nitems : Z),
  0 <= size < 2 ^ 31 -> 0 <= nitems < 2 ^ 31 -> size * nitems < 2 ^ 31 -> api_ok f -> gz_room f (size * nitems) ->
  gzc FGzfread f (gzfread gops gfuel size nitems f) ((Bf, Bf + size * nitems) :: ERRNO_IV) (fun r => fst (fst r))
    (fun c s m sp a0 a1 a2 a3 _ _ _ _ => a0 = wz Bf /\ a1 = wz size /\ a2 = wz nitems /\ atf f file s m a3
                                         /\ rd_buf c s m sp Bf (size * nitems) /\ rd_ok f s
                                         /\ buf_homeA c sp Bf (size * nitems) /\ errno_cellA m)
    (fun _ _ _ _ => [(Bf, size * nitems)])
    (fun r s' m' a0' => rapi f (size * nitems) file (fst r) s' m' a0' /\ rd_ok (fst (fst r)) s'
                        /\ bytes_at bsegs m' Bf (gz_bytes (snd r)) /\ rd_arr m' Bf (size * nitems)
                        /\ pot_keep f (fst (fst r)) /\ errno_cellA m').

(** gzungetc(c, file): [GzReadContracts.gzungetc_stmt]'s text; no caller buffer; errno (1.4: its gz_skip reaches
    gz_fetch). *)
Definition gzungetc_stmtA : Prop :=
  forall (f : option G) (file c : Z),
  in_int c -> api_ok f -> gz_room f 0 -> (forall g, f = Some g -> - POS_MAX < x_pos (g_x g)) ->
  gzc FGzungetc f (gzungetc gops gfuel c f) ERRNO_IV fst
    (fun _ s m _ a0 a1 _ _ _ _ _ _ => a0 = gzw c /\ atf f file s m a1 /\ rd_ok f s /\ errno_cellA m)
    (fun _ _ _ _ => [])
    (fun r s' m' a0' => rapi f 0 file r s' m' a0' /\ rd_ok (fst r) s' /\ pot_keep f (fst r) /\ errno_cellA m').

(** gzgets(file, buf, len): [GzReadContracts.gzgets_stmt]'s text; the caller's buffer [(Bf, max len 0)]; errno
    (1.4). *)
Definition gzgets_stmtA : Prop :=
  forall (f : option G) (file Bf len : Z),
  in_int len -> api_ok f -> gz_room f (Z.max len 0) ->
  gzc FGzgets f (gzgets gops gfuel f len) ((Bf, Bf + Z.max len 0) :: ERRNO_IV) fst
    (fun c s m sp a0 a1 a2 _ _ _ _ _ => atf f file s m a0 /\ a1 = wz Bf /\ a2 = gzw len
                                        /\ rd_buf c s m sp Bf (Z.max len 0) /\ rd_ok f s
                                        /\ buf_homeA c sp Bf (Z.max len 0) /\ errno_cellA m)
    (fun _ _ _ _ => [(Bf, Z.max len 0)])
    (fun r s' m' a0' => match fst r with Some _ => gzh s' m' file (fst r) | None => True end
                        /\ gz_step f (fst r) (Z.max len 0) /\ api_ok (fst r) /\ rd_ok (fst r) s'
                        /\ match snd r with
                           | None => a0' = wz 0
                           | Some bs => a0' = wz Bf /\ bytes_at bsegs m' Bf (gz_bytes (bs ++ [0]))
                           end
                        /\ rd_arr m' Bf (Z.max len 0) /\ pot_keep f (fst r) /\ errno_cellA m').

(** gzgetc / gzgetc_: [GzReadContracts.gzgetc_at_stmt]'s text; errno (1.4). *)
Definition gzgetc_at_stmtA (fn : gz_fn) : Prop :=
  forall (f : option G) (file : Z),
  api_ok f -> gz_room f 1 ->
  gzc fn f (gzgetc gops gfuel f) ERRNO_IV fst
    (fun _ s m _ a0 _ _ _ _ _ _ _ => atf f file s m a0 /\ rd_ok f s /\ errno_cellA m)
    (fun _ _ _ _ => [])
    (fun r s' m' a0' => rapi f 1 file r s' m' a0' /\ rd_ok (fst r) s' /\ pot_keep f (fst r) /\ errno_cellA m').

Definition gzgetc_stmtA : Prop := gzgetc_at_stmtA FGzgetc.
Definition gzgetc__stmtA : Prop := gzgetc_at_stmtA FGzgetc_.

(** gz_read with [x.have = 0]: [GzReadContracts.gz_read0_stmt]'s text.
    zlib 1.4: the premise
    [0 <= Bf < 2 ^ 63] is new.  1.4's gz_read hands [buf] to gz_decomp as next_out on a gzip handle with a large
    request (the direct arm, 0xa2d9c / 0xa2da4), and [gz_decomp_stmtA] wants its next_out in the lower half of the
    address space.  The one caller of this contract, gzgetc, passes a cell of its own frame.  errno (1.4).
    B ONLY: [gz_room (Some g) 0].  On the both image
    gz_skip is a call whose contract ([GzBS.BSkipStmtB.gz_skip_stmtB]) asks for room for the pending skip (UBSan's
    checks on x.pos); gzgetc, the one caller, has [gz_room f 1]. *)
Definition gz_read0_stmtA : Prop :=
  forall (g : G) (file Bf len : Z),
  0 <= len < 2 ^ 31 -> x_have (g_x g) = 0 -> 0 <= Bf < 2 ^ 63 -> gz_room (Some g) 0 ->
  gzc FGz_read (Some g) (gz_read gops gfuel g len) ERRNO_IV (fun r => Some (fst r))
    (fun _ s m _ a0 a1 a2 _ _ _ _ _ => rd_live g file s m a0 /\ a1 = wz Bf /\ a2 = wz len /\ errno_cellA m)
    (fun _ _ _ _ => [])
    (fun r s' m' a0' => a0' = wz 0 /\ snd r = [] /\ rd_after file (Some (fst r)) s' m'
                        /\ g_mode (fst r) = GZ_READ /\ gz_used (fst r) <= gz_used g /\ g_fd (fst r) = g_fd g
                        /\ x_pos (g_x g) <= x_pos (g_x (fst r)) /\ errno_cellA m').

(** gzdirect(file): [GzReadContracts.gzdirect_stmt]'s text; errno (1.4: it calls gz_look when how = LOOK). *)
Definition gzdirect_stmtA : Prop :=
  forall (f : option G) (file : Z),
  api_ok f ->
  gzc FGzdirect f (gzdirect gops gfuel f) ERRNO_IV fst
    (fun _ s m _ a0 _ _ _ _ _ _ _ => atf f file s m a0 /\ rd_ok f s /\ errno_cellA m)
    (fun _ _ _ _ => [])
    (fun r s' m' a0' => rapi f 0 file r s' m' a0' /\ rd_ok (fst r) s' /\ pot_keep f (fst r) /\ errno_cellA m').

Local Notation rd_pos := (GzReadContracts.rd_pos bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof).

(** [rd_pos] with errno's cell (1.4): the internal read contracts' post (a local abbreviation: the statements carry
    the lambda itself). *)
Local Notation rd_posE g file := (fun r s' m' a0' => rd_pos g file r s' m' a0' /\ errno_cellA m').

(** gz_look(state), called with [how = LOOK] and [x.have = 0]: [GzReadContracts.gz_look_stmt]'s text; errno (1.4). *)
Definition gz_look_stmtA : Prop :=
  forall (g : G) (file : Z),
  x_have (g_x g) = 0 ->
  gzc FGz_look (Some g) (gz_look gops gfuel g) ERRNO_IV (fun r => Some (fst r))
    (fun _ s m _ a0 _ _ _ _ _ _ _ => rd_live g file s m a0 /\ errno_cellA m) (fun _ _ _ _ => []) (rd_posE g file).

(** gz_avail(state), called once the buffers exist: [GzReadContracts.gz_avail_stmt]'s text; errno (1.4: gz_load). *)
Definition gz_avail_stmtA : Prop :=
  forall (g : G) (file : Z),
  g_size g <> 0 ->
  gzc FGz_avail (Some g) (gz_avail gops gfuel g) ERRNO_IV (fun r => Some (fst r))
    (fun _ s m _ a0 _ _ _ _ _ _ _ => rd_live g file s m a0 /\ errno_cellA m) (fun _ _ _ _ => []) (rd_posE g file).

(** gz_fetch(state), called with [x.have = 0]: [GzReadContracts.gz_fetch_stmt]'s text; errno (1.4). *)
Definition gz_fetch_stmtA : Prop :=
  forall (g : G) (file : Z),
  x_have (g_x g) = 0 ->
  gzc FGz_fetch (Some g) (gz_fetch gops gfuel g) ERRNO_IV (fun r => Some (fst r))
    (fun _ s m _ a0 _ _ _ _ _ _ _ => rd_live g file s m a0 /\ errno_cellA m) (fun _ _ _ _ => []) (rd_posE g file).

Local Notation owned := (GzContracts.owned dblocks iblocks).

Definition gz_avail_stmt2A : Prop :=
  forall (g : G) (file : Z),
  g_size g <> 0 ->
  call_contract_A addr env frame cl_live cl_frames RT nstep (pc_of FGz_avail) (stack_of FGz_avail) (fk_of FGz_avail) 0 0
    (owned (Some g)) (gz_avail gops gfuel g) ERRNO_IV [] (fun r => owned (Some (fst r)))
    (fun _ s m _ a0 _ _ _ _ _ _ _ => rd_live g file s m a0 /\ errno_cellA m) (fun _ _ _ _ => []) (rd_posE g file).

Definition gz_look_stmt2A : Prop :=
  forall (g : G) (file : Z),
  x_have (g_x g) = 0 -> g_size g <> 0 ->
  call_contract_A addr env frame cl_live cl_frames RT nstep (pc_of FGz_look) (stack_of FGz_look) (fk_of FGz_look) 0 0
    (owned (Some g)) (gz_look gops gfuel g) ERRNO_IV [] (fun r => owned (Some (fst r)))
    (fun _ s m _ a0 _ _ _ _ _ _ _ => rd_live g file s m a0 /\ errno_cellA m) (fun _ _ _ _ => []) (rd_posE g file).

(** [gz_er] no longer keeps how = LOOK.  1.4's gz_look turns
    a 'G' handle (direct = -1) into how = GZIP at its first look, even on the empty file (gzread.c l.127-139), and
    gz_fetch's do-while then calls gz_decomp, whose end-of-input arm calls gz_error, which mallocs: no zero-credit
    contract covers that.  So the zero-budget form covers only the rounds that stay at LOOK: [g_how g = LOOK] and
    [g_direct g <> -1] (with gz_look_stmt2A's post keeping how = LOOK for such a handle, gz_fetch returns after
    gz_look).  A GZIP round takes the full [gz_fetch_stmtA] and its budget; on the empty file there is at most one
    (it sets eof). *)
Definition gz_fetch_stmt2A : Prop :=
  forall (g : G) (file : Z),
  x_have (g_x g) = 0 -> g_size g <> 0 -> g_how g = LOOK -> g_direct g <> -1 ->
  call_contract_A addr env frame cl_live cl_frames RT nstep (pc_of FGz_fetch) (stack_of FGz_fetch) (fk_of FGz_fetch) 0 0
    (owned (Some g)) (gz_fetch gops gfuel g) ERRNO_IV [] (fun r => owned (Some (fst r)))
    (fun _ s m _ a0 _ _ _ _ _ _ _ => rd_live g file s m a0 /\ errno_cellA m) (fun _ _ _ _ => []) (rd_posE g file).

(** gz_decomp(state) on an empty-read GZIP handle.  zlib 1.4: gz_fetch's GZIP arm (0xa50e8) and gz_read's GZIP direct arm (0xa2da4)
    call it; [rd_live]'s [gz_er] allows how = GZIP since 1.4, and the harness's mode comes from its input, so 'G'
    handles happen.  On the empty file gz_decomp takes its end-of-input arm (gz_avail, then gz_error(Z_BUF_ERROR,
    "unexpected end of file")) and does not call inflate.  The window [Bo] / avail_out is the stream's [next_out] /
    [avail_out] cells ([out] for gz_fetch, the caller's buffer for gz_read's direct arm, [user]); nothing is
    produced.  errno (1.4: its gz_avail). *)
Definition gz_decomp_stmtA : Prop :=
  forall (g : G) (file Bo : Z) (user : bool),
  g_how g = GZIP -> x_have (g_x g) = 0 -> s_aout (g_strm g) < 2 ^ 31 -> 0 <= Bo < 2 ^ 63 ->
  gzc FGz_decomp (Some g) (gz_decomp gops gfuel g user) ERRNO_IV (fun r => Some (fst (fst r)))
    (fun _ s m _ a0 _ _ _ _ _ _ _ =>
       rd_live g file s m a0 /\ rw_cells bsegs m (file + GZ_OFF_STRM + 24) [C8 (wz Bo); C4 (wz (s_aout (g_strm g)))]
       /\ errno_cellA m)
    (fun _ _ _ _ => [])
    (fun r s' m' a0' => rd_pos g file (fst (fst r), snd r) s' m' a0' /\ (snd r = 0 -> g_eof (fst (fst r)) = 1)
                        /\ snd (fst r) = [] /\ errno_cellA m').

(** gz_read(state, buf, len): [GzReadContracts.gz_read_stmt]'s text; the caller's buffer [(Bf, len)]; errno
    (1.4). *)
Definition gz_read_stmtA : Prop :=
  forall (g : G) (file Bf len : Z),
  0 <= len < 2 ^ 31 -> gz_room (Some g) len ->
  gzc FGz_read (Some g) (gz_read gops gfuel g len) ((Bf, Bf + len) :: ERRNO_IV) (fun r => Some (fst r))
    (fun c s m sp a0 a1 a2 _ _ _ _ _ => rd_live g file s m a0 /\ a1 = wz Bf /\ a2 = wz len /\ rd_buf c s m sp Bf len
                                        /\ buf_homeA c sp Bf len /\ errno_cellA m)
    (fun _ _ _ _ => [(Bf, len)])
    (fun r s' m' a0' => a0' = wz (zlen (snd r)) /\ rd_after file (Some (fst r)) s' m'
                        /\ bytes_at bsegs m' Bf (gz_bytes (snd r))
                        /\ g_mode (fst r) = GZ_READ /\ gz_used (fst r) <= gz_used g + len /\ zlen (snd r) <= len
                        /\ rd_arr m' Bf len /\ g_fd (fst r) = g_fd g /\ x_pos (g_x g) <= x_pos (g_x (fst r))
                        /\ errno_cellA m').

End ReadContractsA.
