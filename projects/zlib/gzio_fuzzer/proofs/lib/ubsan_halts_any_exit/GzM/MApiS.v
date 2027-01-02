(* SPDX-License-Identifier: MIT *)
(** * GzM.MApiS — the model side's statements for the gz API, as the harness's spec takes them


    One statement shape for every API call the harness's [run_op] makes ([api_s]), from [MHandle.h_own]:
    - pre: the handle's assertion [h_own Y C f] at the call's state [s0]; the position has room for the call's [k]
      bytes ([gz_room]) and x.pos room below for one more unget ([gz_low1]); the handle's fd is on file [p]
      ([fd_on]); a write handle's file has room for the call under the cap ([w_cap], with the write side's [wcost]);
    - post: [h_own Y C] of the result handle, [gz_step f f' k], and the ghost moved only at the handle's
      fd and file ([gmove]: the fd re-inserted on the same file, the file's contents set); NULL stays NULL and moves
      nothing.
    [gmove] is what every file action of a handle does (a read, a write, an lseek), so a D lemma composes its calls'
    moves ([gmove_refl], [gmove_trans]).  gzclose and gzopen have their own rows ([gzclose_s], [gzopen_s]);
    [api_rows] bundles every row for the harness's spec (GzM/MHarness). *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState ITree Nodes Decode Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad MSafe STree Malloc Stdio Prog KInv KStep KStepC.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzLib GzRead GzWrite GzClose.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MOwn MHandle MDriver MFile.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

Section WithCeiling.
Context {CE__ : Ceiling}.

(* ------------------------------------------------------------------------- *)
(* The ghost's moves at one fd                                               *)
(* ------------------------------------------------------------------------- *)

(** The fd's entry is on file [p]. *)
Definition fd_on (s : GSt) (fd : Z) (p : path) : Prop :=
  exists e, gfd s fd = Some e /\ option_map fst (fe_file e) = Some p.

(** The ghost moved only at fd [fd] and its file [p]: the entry re-inserted on [p], the file's contents set. *)
Definition gmove (fd : Z) (p : path) (s0 s : GSt) : Prop :=
  ((exists e, option_map fst (fe_file e) = Some p /\ gs_fds s = fd_insert (gs_fds s0) (wz fd) e)
   \/ gs_fds s = gs_fds s0)
  /\ (gs_fs s = gs_fs s0 \/ exists d, gs_fs s = fs_set (gs_fs s0) p d).

Lemma gmove_refl : forall fd p s, gmove fd p s s.
Proof. intros fd p s. split; [right; reflexivity| left; reflexivity]. Qed.

Lemma ms_path_ltb_irrefl : forall p, path_ltb p p = false.
Proof.
  induction p as [|a p IH]; cbn [path_ltb]; [reflexivity|]. rewrite IH. unfold bv_ltu, bv_eqb.
  rewrite Z.ltb_irrefl, andb_false_r. reflexivity.
Qed.

Lemma ms_fs_set_set : forall fs p d1 d2, fs_set (fs_set fs p d1) p d2 = fs_set fs p d2.
Proof.
  induction fs as [|[q d] r IH]; intros p d1 d2.
  - cbn [fs_set]. rewrite ms_path_ltb_irrefl, path_eqb_refl. reflexivity.
  - cbn [fs_set]. destruct (path_ltb p q) eqn:L.
    + cbn [fs_set]. rewrite ms_path_ltb_irrefl, path_eqb_refl. reflexivity.
    + destruct (path_eqb p q) eqn:E.
      * cbn [fs_set]. rewrite ms_path_ltb_irrefl, path_eqb_refl. reflexivity.
      * cbn [fs_set]. rewrite L, E, IH. reflexivity.
Qed.

Lemma gmove_trans : forall fd p s1 s2 s3, gmove fd p s1 s2 -> gmove fd p s2 s3 -> gmove fd p s1 s3.
Proof.
  intros fd p s1 s2 s3 [F12 S12] [F23 S23]. split.
  - destruct F23 as [(e2 & He2 & E2)|E2]; destruct F12 as [(e1 & He1 & E1)|E1].
    + left. exists e2. split; [exact He2|]. rewrite E2, E1. apply md_insert_insert.
    + left. exists e2. split; [exact He2|]. rewrite E2, E1. reflexivity.
    + left. exists e1. split; [exact He1|]. rewrite E2, E1. reflexivity.
    + right. rewrite E2, E1. reflexivity.
  - destruct S23 as [E2|(d2 & E2)]; destruct S12 as [E1|(d1 & E1)].
    + left. rewrite E2, E1. reflexivity.
    + right. exists d1. rewrite E2, E1. reflexivity.
    + right. exists d2. rewrite E2, E1. reflexivity.
    + right. exists d2. rewrite E2, E1. apply ms_fs_set_set.
Qed.


End WithCeiling.

Section Stmt.
Context {CE__ : Ceiling}.
Context {DS IS : Type}.
Context {ISI__ : ISInv IS}.
Variables (dblocks : DS -> list (gptr * Z)) (iblocks : IS -> list (gptr * Z)).
Variables (dsinv : bool -> DS -> Prop) (obound : gzst gptr DS IS -> Z).
(** The most a write call with [k] input bytes adds to its file beyond what [obound] already counts (the write
    side's, from the output budget). *)
Variable wcost : Z -> Z.
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Z -> Z -> Monad.M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : DS -> Monad.M GSt Z.
Variable i_init2 : Monad.M GSt (IS + Z).
Variable i_inflate : IS -> list Z -> Z -> Monad.M GSt (IS * Z * list Z * Z * option (list Z)).
Variable i_reset : IS -> IS.
Variable i_end : IS -> Monad.M GSt Z.
Variable gfuel : nat.
Local Notation gops := (gzops strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                               i_reset i_end).
Local Notation G := (gzst gptr DS IS).
Local Notation h_own := (h_own dblocks iblocks dsinv obound).

(** x.pos has room for one more unget below (gzungetc lowers it by one: gz_step's last clause). *)
Definition gz_low1 (f : option G) : Prop := forall g, f = Some g -> - POS_MAX + 1 <= x_pos (g_x g).

(** A write handle's file has room for the call's [k] input bytes under the cap. *)
Definition w_cap (s : GSt) (f : option G) (k C : Z) : Prop :=
  forall g, f = Some g -> g_mode g = GZ_WRITE -> flen s (g_fd g) + obound g + wcost k <= C.

(** The row of an API call [m] with [k] bytes of position room, whose result handle is [hd f r]. *)
(** A write handle's file and pending output grew by at most the call's cost (so the harness keeps the cap's slack
    for the calls still to come). *)
Definition w_grow (s0 s : GSt) (f f' : option G) (k : Z) : Prop :=
  forall g g', f = Some g -> f' = Some g' -> g_mode g = GZ_WRITE ->
    flen s (g_fd g') + obound g' <= flen s0 (g_fd g) + obound g + wcost k.

Definition api_s {A} (k : Z) (hd : option G -> A -> option G) (m : option G -> Monad.M GSt A) : Prop :=
  forall Y C f p s0,
    gz_room f k -> gz_low1 f -> (forall g, f = Some g -> fd_on s0 (g_fd g) p) -> w_cap s0 f k C ->
    mspec (fun s mo => s = s0 /\ h_own Y C f s mo) (m f)
          (fun r s mo => h_own Y C (hd f r) s mo /\ gz_step f (hd f r) k /\ w_grow s0 s f (hd f r) k
                         /\ (forall g, f = Some g -> gmove (g_fd g) p s0 s)
                         /\ (f = None -> hd f r = None /\ gs_fds s = gs_fds s0 /\ gs_fs s = gs_fs s0)).

(** The result handle of a call returning it first, or first of a triple. *)
Definition hd1 {B} (_ : option G) (r : option G * B) : option G := fst r.
Definition hd2 {B D} (_ : option G) (r : option G * B * D) : option G := fst (fst r).
(** A call that keeps the handle (gzoffset), or returns only the handle (gzclearerr). *)
Definition hd0 {B} (f : option G) (_ : B) : option G := f.
Definition hdi (_ : option G) (r : option G) : option G := r.

(** The rows of the calls the harness's switch makes ([GzH.GzioHarness.run_op]), with their [k]. *)
Definition gzputc_s : Prop := forall c, api_s 1 hd1 (fun f => gzputc gops gfuel f c).
Definition gzputs_s : Prop := forall s, api_s (zlen s) hd1 (fun f => gzputs gops gfuel f s).
Definition gzfwrite_s : Prop :=
  forall buf sz n, 0 <= sz -> 0 <= n -> sz * n <= zlen buf -> sz * n < 2 ^ 31 ->
    api_s (sz * n) hd1 (fun f => gzfwrite gops gfuel buf sz n f).
Definition gzread_s : Prop := forall len, 0 <= len < 2 ^ 31 -> api_s len hd2 (fun f => gzread gops gfuel f len).
Definition gzfread_s : Prop :=
  forall sz n, 0 <= sz < 2 ^ 31 -> 0 <= n < 2 ^ 31 -> sz * n < 2 ^ 31 ->
    api_s (sz * n) hd2 (fun f => gzfread gops gfuel sz n f).
Definition gzgetc_s : Prop := api_s 1 hd1 (fun f => gzgetc gops gfuel f).
Definition gzungetc_s : Prop := forall c, api_s 1 hd1 (fun f => gzungetc gops gfuel c f).
Definition gzgets_s : Prop := forall len, 0 <= len -> api_s len hd1 (fun f => gzgets gops gfuel f len).
(** gzseek's offset at most POS_MAX: a SEEK_SET on a read handle at a negative x.pos (after gzungetc) leaves a
    pending skip of [off - x.pos], which stays a z_off64_t only so. *)
Definition gzseek_s : Prop :=
  forall off w, off <= POS_MAX -> api_s (Z.max 0 off) hd1 (fun f => gzseek gops f off w).
Definition gzsetparams_s : Prop :=
  forall l st, in_int l -> in_int st -> api_s 0 hd1 (fun f => gzsetparams gops gfuel f l st).
Definition gzflush_s : Prop := forall fl, api_s 0 hd1 (fun f => gzflush gops gfuel f fl).
Definition gzprintf_s : Prop :=
  forall fmt args, (forall out, vsnprintf fmt args = Some out -> zlen out <= 80) ->
    api_s 80 hd1 (fun f => gzprintf gops gfuel f fmt args).
Definition gzoffset_s : Prop := api_s 0 hd0 (fun f => gzoffset gops f).
Definition gzrewind_s : Prop := api_s 0 hd1 (fun f => gzrewind gops f).
Definition gzdirect_s : Prop := api_s 0 hd1 (fun f => gzdirect gops gfuel f).
(** gzbuffer's size at most 32256: [want] stays within gz_ok's bound, so want * 2 is within the ASan runtime's
    flat-charge malloc range (gap (e); gzbuffer_m; the harness passes at most 255). *)
Definition gzbuffer_s : Prop := forall sz, sz <= 32256 -> api_s 0 hd1 (fun f => gzbuffer gops f sz).
Definition gzclearerr_s : Prop := api_s 0 hdi (fun f => gzclearerr gops f).

(** gzopen(path, mode) on a plain name whose file, if any, is empty and not also an implied directory, with lps's
    lowest free fd in open's range and no fd on the name: NULL with the ghost as before (or the file created /
    truncated, only where no directory is implied), or a fresh handle on that fd, opened as [open_ok] says, of size
    0 with no seek pending on a file of length 0, the fd's entry on the name (so the name is no directory), under
    any cap [C] above a fresh handle's [obound] (counts a pending seek's zeros).  The name's bytes
    are not NUL and fewer than 32 ([gz_ok]'s path clause; the harness's name has 11). *)
Definition gzopen_s : Prop :=
  forall Y C path mode s0,
    name_okb (bytes_of path) = true -> Forall (fun c => 0 < c < 256) path -> zlen path < 32 ->
    3 <= bv_unsigned (alloc_fd (gs_fds s0)) <= 4096 ->
    fd_names_path (gs_fds s0) (bytes_of path) = false ->
    (forall d, fs_lookup (gs_fs s0) (bytes_of path) = Some d -> d = []) ->
    (fs_under (gs_fs s0) (bytes_of path) = true -> fs_lookup (gs_fs s0) (bytes_of path) = None) ->
    (forall g : G, g_size g = 0 -> s_ain (g_strm g) = 0 -> g_seek g = 0 -> obound g <= C) -> C < WFILE_MAX ->
    mspec (fun s mo => s = s0 /\ own_g Y s mo) (gzopen gops path mode)
          (fun f s mo => h_own Y C f s mo /\ open_ok f
             /\ (gs_fs s = gs_fs s0
                 \/ (fs_under (gs_fs s0) (bytes_of path) = false
                     /\ gs_fs s = fs_set (gs_fs s0) (bytes_of path) []))
             /\ (forall g, f = Some g ->
                   g_fd g = bv_unsigned (alloc_fd (gs_fds s0)) /\ fd_on s (g_fd g) (bytes_of path)
                   /\ (exists e, gs_fds s = fd_insert (gs_fds s0) (alloc_fd (gs_fds s0)) e)
                   /\ fs_under (gs_fs s0) (bytes_of path) = false /\ g_size g = 0 /\ g_seek g = 0
                   /\ flen s (g_fd g) = 0)
             /\ (f = None -> gs_fds s = gs_fds s0)).

(** gzclose: the handle gone, its blocks freed, its fd closed (the fd's entry removed after its moves). *)
Definition gzclose_s : Prop :=
  forall Y C f p s0,
    gz_room f 0 -> (forall g, f = Some g -> fd_on s0 (g_fd g) p) -> w_cap s0 f 0 C ->
    mspec (fun s mo => s = s0 /\ h_own Y C f s mo) (gzclose gops gfuel f)
          (fun r s mo => own_g Y s mo
                         /\ (forall g, f = Some g ->
                               gs_fds s = fd_remove (gs_fds s0) (wz (g_fd g))
                               /\ (gs_fs s = gs_fs s0 \/ exists d, gs_fs s = fs_set (gs_fs s0) p d))
                         /\ (f = None -> gs_fds s = gs_fds s0 /\ gs_fs s = gs_fs s0)).

(** gzclose's arms, as its dispatch composes them: gzclose_r on a read handle, gzclose_w on a write
    handle, each with [gzclose_s]'s post. *)
Definition gzclose_arm_s (mode : Z) (arm : option G -> Monad.M GSt (option G * Z)) : Prop :=
  forall Y C g p s0,
    g_mode g = mode -> fd_on s0 (g_fd g) p -> w_cap s0 (Some g) 0 C ->
    mspec (fun s mo => s = s0 /\ h_own Y C (Some g) s mo) (arm (Some g))
          (fun r s mo => own_g Y s mo
                         /\ gs_fds s = fd_remove (gs_fds s0) (wz (g_fd g))
                         /\ (gs_fs s = gs_fs s0 \/ exists d, gs_fs s = fs_set (gs_fs s0) p d)).
Definition gzclose_r_s : Prop := gzclose_arm_s GZ_READ (gzclose_r gops).
Definition gzclose_w_s : Prop :=
  forall Y C g p s0,
    g_mode g = GZ_WRITE -> gz_room (Some g) 0 -> fd_on s0 (g_fd g) p -> w_cap s0 (Some g) 0 C ->
    mspec (fun s mo => s = s0 /\ h_own Y C (Some g) s mo) (gzclose_w gops gfuel (Some g))
          (fun r s mo => own_g Y s mo
                         /\ gs_fds s = fd_remove (gs_fds s0) (wz (g_fd g))
                         /\ (gs_fs s = gs_fs s0 \/ exists d, gs_fs s = fs_set (gs_fs s0) p d)).

(** What the rows need of the write side's [obound] and [wcost] (on the instance: [obound] reads
    [direct], [size], [reset], the stream, [x.next] and a pending seek, [DW] per zero of it; [wcost k = DW * k + 9 *
    FK]). *)
Record ob_laws : Prop := {
  ob_frame : forall g g' : G, g_direct g' = g_direct g -> g_size g' = g_size g -> g_reset g' = g_reset g ->
    g_strm g' = g_strm g -> x_next (g_x g') = x_next (g_x g) -> g_seek g' = g_seek g -> g_skip g' = g_skip g ->
    obound g' = obound g;
  ob_unseek : forall g : G, 0 <= g_skip g -> obound (set_seek 0 g) <= obound g;
  ob_seek : forall (g : G) k, 0 <= k -> obound (set_skip k (set_seek 1 g)) <= obound (set_seek 0 g) + wcost k;
  wc_nn : forall k, 0 <= k -> 0 <= wcost k;
  wc_mono : forall k1 k2, 0 <= k1 <= k2 -> wcost k1 <= wcost k2
}.

(** Every row the harness's spec takes (GzM/MHarness), in one record. *)
Record api_rows : Prop := {
  r_putc : gzputc_s; r_puts : gzputs_s; r_fwrite : gzfwrite_s; r_read : gzread_s; r_fread : gzfread_s;
  r_getc : gzgetc_s; r_ungetc : gzungetc_s; r_gets : gzgets_s; r_seek : gzseek_s; r_setparams : gzsetparams_s;
  r_flush : gzflush_s; r_printf : gzprintf_s; r_offset : gzoffset_s; r_rewind : gzrewind_s;
  r_direct : gzdirect_s; r_buffer : gzbuffer_s; r_clearerr : gzclearerr_s; r_open : gzopen_s; r_close : gzclose_s
}.

End Stmt.
