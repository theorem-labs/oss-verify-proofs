(* SPDX-License-Identifier: MIT *)
(** * GzB.GzLibContractsB — The statements on gzio's ASan image

    [Gz.GzContracts]' statements of S2's functions, each its plain text word for word with [gz_contract] renamed
    [GzContractsB.gz_contract_A] ([gzeof_stmtA] form), plus the caller buffers [Bs]
    after the pre (kit (b)): the call starts at an ASTA config of the entry state and refines the model by
    [implMA], with no fake-stack frame ([fk_of fn] = 0 for all of S2's functions).  The runtime's free is
    [GzB.RtCalleesB.free_specA]. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRead GzWrite GzClose GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzR Require GzReadContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAW Require Import GzPotA GzSzA.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Definition errno_cellA (m : mem) : Prop := exists v : word, rw_cells bsegs m (TP_A - 164) [C4 v].

(** errno's cell across writes that miss it. *)
Lemma errno_munch : forall m m' W, errno_cellA m -> munch W m m' -> wmono bsegs m m' ->
  disjoint_from W (TP_A - 164) 4 -> errno_cellA m'.
Proof.
  intros m m' W [v Hv] MU WM D. exists v.
  eapply (rw_cells_transport bsegs _ m m'); [exact Hv| exact MU| exact WM| exact D].
Qed.

Section LibContractsA.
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
Variable cl_live : Cl -> list (Z * Z).
Variable cl_frames : Cl -> list (Z * nat).
Variable RT : rt_sig.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Variable fk_of : gz_fn -> nat.
Variable cr_of : gz_fn -> Z.
Variable lv_of : gz_fn -> nat.
(** The callees' entries on the ASan image and their stack budgets. *)
Variable cpc_of : gz_callee -> Z.
Variable cstack_of : gz_callee -> Z.

Local Notation ret := (gret gops).
Local Notation gz_contract_A :=
  (GzContractsB.gz_contract_A pc_of stack_of addr dblocks iblocks env frame cl_live cl_frames RT nstep fk_of cr_of
     lv_of).
Local Notation at_file := (GzContracts.at_file bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation res_same := (GzContracts.res_same bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation res_api := (GzContracts.res_api bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation gzf := (GzContracts.gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

(** gztell(file). *)
Definition gztell_stmtA : Prop :=
  forall (f : option G) (file : Z),
  gz_room f 0 -> api_ok f ->
  gz_contract_A FGztell f (ret (gztell f)) [] (fun _ => f)
    (fun _ s m _ a0 _ _ _ _ _ _ _ => at_file f file s m a0)
    (fun _ _ _ _ => [])
    (res_same f file).

(** gzbuffer(file, size). *)
Definition gzbuffer_stmtA : Prop :=
  forall (f : option G) (file size : Z),
  0 <= size <= 32256 -> api_ok f ->
  gz_contract_A FGzbuffer f (gzbuffer gops f size) [] fst
    (fun _ s m _ a0 a1 _ _ _ _ _ _ => at_file f file s m a0 /\ a1 = wz size)
    (fun _ _ _ _ => [])
    (fun r s' m' a0' => res_api f 0 file r s' m' a0' /\ pot_keep f (fst r)).

Definition gzerror_stmtA : Prop :=
  forall (f : option G) (file E : Z),
  api_ok f ->
  gz_contract_A FGzerror f (ret (gzerror f)) (if E =? 0 then [] else [(E, E + 4)]) (fun _ => f)
    (fun c s m sp a0 a1 _ _ _ _ _ _ => at_file f file s m a0 /\ a1 = wz E
                               /\ (E <> 0 -> client c s sp E 4 /\ E mod 4 = 0
                                             /\ exists v, rw_cells bsegs m E [C4 v]))
    (fun _ _ _ _ => if E =? 0 then [] else [(E, 4)])
    (fun r s' m' a0' =>
       gzf s' m' file f
       /\ match snd r with
          | Some e => E <> 0 -> rw_cells bsegs m' E [C4 (gzw e)]
          | None => E <> 0 -> exists v, rw_cells bsegs m' E [C4 v]
          end
       /\ match fst r with
          | None => a0' = wz 0
          | Some bs => exists P, a0' = wz P /\ bytes_at bsegs m' P (gz_bytes (bs ++ [0]))
          end).

Definition gzoffset_stmtA : Prop :=
  forall (f : option G) (file : Z),
  api_ok f ->
  gz_contract_A FGzoffset f (gzoffset gops f) ERRNO_IV (fun _ => f)
    (fun _ s m _ a0 _ _ _ _ _ _ _ => at_file f file s m a0 /\ errno_cellA m)
    (fun _ _ _ _ => [])
    (fun r s' m' a0' => res_same f file r s' m' a0' /\ errno_cellA m').

(** gzclearerr(file): its inlined gz_error frees the old message (the runtime's free, [RtCalleesB.free_specA]). *)
Definition gzclearerr_stmtA : Prop :=
  forall (f : option G) (file : Z),
  api_ok f ->
  gz_contract_A FGzclearerr f (gzclearerr gops f) [] (fun r => r)
    (fun _ s m _ a0 _ _ _ _ _ _ _ => at_file f file s m a0)
    (fun _ _ _ _ => [])
    (fun r s' m' _ => gzf s' m' file r /\ gz_step f r 0 /\ api_ok r /\ pot_keep f r).

(** gzrewind(file): gz_reset's gz_error frees the old message; X is ERRNO_IV (lseek). *)
Definition gzrewind_stmtA : Prop :=
  forall (f : option G) (file : Z),
  gz_room f 0 -> api_ok f ->
  gz_contract_A FGzrewind f (gzrewind gops f) ERRNO_IV fst
    (fun _ s m _ a0 _ _ _ _ _ _ _ => at_file f file s m a0 /\ errno_cellA m)
    (fun _ _ _ _ => [])
    (fun r s' m' a0' => res_api f 0 file r s' m' a0' /\ errno_cellA m' /\ pot_keep f (fst r)).

(** A successful gzrewind leaves x.pos and the pending seek at 0 (GzP.GzRewindP's [rw_shape]; gzseek64's call needs
    it). *)
Definition rw_shapeA (r : option G * Z) : Prop :=
  snd r <> -1 -> forall g', fst r = Some g' -> x_pos (g_x g') = 0 /\ g_seek g' = 0.

(** [gzrewind_stmtA] with [rw_shapeA] in the post (GzP.GzRewindP's [gzrewind_x_stmt]). *)
Definition gzrewind_x_stmtA : Prop :=
  forall (f : option G) (file : Z),
  gz_room f 0 -> api_ok f ->
  gz_contract_A FGzrewind f (gzrewind gops f) ERRNO_IV fst
    (fun _ s m _ a0 _ _ _ _ _ _ _ => at_file f file s m a0 /\ errno_cellA m)
    (fun _ _ _ _ => [])
    (fun r s' m' a0' => res_api f 0 file r s' m' a0' /\ rw_shapeA r /\ errno_cellA m' /\ pot_keep f (fst r)).

(** The write side's credit constants (GzAW/GzPotA's [cr_potw]). *)
Variables (C K : Z) (phi : DS -> Z).

Definition gzseek_at_stmtA (fn : gz_fn) : Prop :=
  forall (f : option G) (file off whence : Z),
  Z.abs off <= POS_MAX -> in_int whence -> gz_room f (Z.max off 0) -> api_ok f ->
  (forall g, f = Some g -> - POS_MAX < x_pos (g_x g)) -> sz_ok f ->
  GzContractsB.gz_contract_Acr pc_of stack_of addr dblocks iblocks env frame cl_live cl_frames RT nstep fk_of lv_of fn
    (cr_of FGzrewind + cr_potw C K phi f + (C + K) * Z.max off 0) (fun r => cr_potw C K phi (fst r))
    f (gzseek64 gops f off whence) ERRNO_IV fst
    (fun _ s m _ a0 a1 a2 _ _ _ _ _ => at_file f file s m a0 /\ a1 = gzw off /\ a2 = gzw whence /\ errno_cellA m)
    (fun _ _ _ _ => [])
    (fun r s' m' a0' => res_api f (Z.max off 0) file r s' m' a0' /\ errno_cellA m' /\ sz_keep f (fst r)).

Definition gzseek64_stmtA : Prop := gzseek_at_stmtA FGzseek64.
Definition gzseek_stmtA : Prop := gzseek_at_stmtA FGzseek.

(** The callees, as on plain ([GzP.GzOpenP]'s cspecs), in [call_contract_A]'s shape: a plain musl call (no fake
    frame, no runtime credit, no caller buffer). *)
Local Notation call_contract_A := (GzContractsB.call_contract_A addr env frame cl_live cl_frames RT nstep).

(** lseek(fd, off, whence): the offset (below 2^63), or -1; X is ERRNO_IV (a failed lseek writes errno). *)
Definition lseek_cspecA : Prop :=
  forall (O : list (ptr * Z)) (fd off whence : Z),
  in_int fd -> 0 <= whence <= 2 -> - 2 ^ 63 <= off < 2 ^ 63 ->
  call_contract_A (cpc_of CLseek) (cstack_of CLseek) 0 0 0 O (c_lseek gops fd off whence) ERRNO_IV
    (fp_of addr O) (fun _ => O)
    (fun _ _ m _ a0 a1 a2 _ _ _ _ _ => a0 = gzw fd /\ a1 = gzw off /\ a2 = wz whence /\ errno_cellA m)
    (fun _ _ _ _ => [])
    (fun r _ m' a0' => match r with inl o => a0' = wz o /\ 0 <= o < 2 ^ 63 | inr _ => a0' = wz (-1) end
                       /\ errno_cellA m').

(** A read-only literal at [P] of [n] bytes the runtime keeps addressable: in the image, and accessible in every
    memory the runtime's invariant holds of (ART's ACC_LITS rows give it, by [af_acc_lits]). *)
Definition ro_litA (P n : Z) : Prop :=
  0x10000 <= P /\ P + n <= SEGTOP_A /\ forall (Σ : rts RT) (m : mem), ART RT Σ m -> acc bsegs m P n.

(** gz_error(state, err, msg) (ASan 0x8867c): [GzContracts.gz_error_stmt2]'s text in [call_contract_A]'s shape
.  The old message goes back through the
    runtime's free, the new one "path: msg" comes from malloc (none for Z_MEM_ERROR or msg = NULL); the budget is
    gz_error's own table entries ([fk_of], [cr_of], [lv_of] at [FGz_error]).  The message (when gz_error reads it:
    not for Z_MEM_ERROR) is a literal the runtime knows addressable ([ro_litA]): strlen's and snprintf's
    interceptors check it after gz_error's own calls; the path is owned.  Every message lies
    in the image, since it is in s0 at free's call and the runtime's unwind premise asks s0 < sp.  At most 9 other
    blocks ([Orest]), so that malloc's room premise holds. *)
Definition gz_error_stmtA : Prop :=
  forall (g : G) (err : Z) (msg : option (list Z)) (M : Z) (Orest : list (ptr * Z))
         (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte),
  in_int err -> in_int (g_err g) ->
  0 < addr (g_self g) -> addr (g_self g) + GZ_STATE_SIZE < 2 ^ 63 ->
  zlen (snd (g_path g)) < 32 ->
  In (fst (g_path g), zlen (snd (g_path g)) + 1) Orest -> (length Orest <= 9)%nat ->
  Forall (fun iv => addr (g_self g) + GZ_STATE_SIZE <= fst iv \/ snd iv <= addr (g_self g)) (fp_of addr Orest) ->
  msg_ok g ->
  (forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63) ->
  let A := addr (g_self g) in
  call_contract_A (pc_of FGz_error) (stack_of FGz_error) (fk_of FGz_error) (cr_of FGz_error) (lv_of FGz_error)
    ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ Orest) (gz_error gops g err msg) []
    ((A + GZ_OFF_STRM, A + GZ_STATE_SIZE) :: fp_of addr Orest)
    (fun g' => (g_self g', GZ_STATE_SIZE) :: msg_allocs g' ++ Orest)
    (fun _ _ m _ a0 a1 a2 _ _ _ _ _ =>
       rw_cells bsegs m A (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1)
       /\ GzContracts.cstr bsegs m (addr (fst (g_path g))) (snd (g_path g))
       /\ a0 = wz A /\ a1 = gzw err
       /\ match msg with
          | None => a2 = wz 0
          | Some bs => GzContracts.cstr bsegs m M bs /\ ro_bytes bsegs M (gz_bytes (bs ++ [0])) /\ zlen bs <= 46
                       /\ a2 = wz M /\ 0x10000 <= M /\ M + zlen bs + 1 <= SEGTOP_A
                       /\ (err <> Z_MEM_ERROR -> ro_litA M (zlen bs + 1))
                       /\ (err <> Z_MEM_ERROR ->
                            exists sl, ro_bytes bsegs (M + zlen bs + 1) sl
                                       /\ (- (M + zlen bs + 1)) mod 8 <= Z.of_nat (length sl)
                                       /\ M + zlen bs + 1 + Z.of_nat (length sl) <= 2 ^ 64)
          end)
    (fun _ _ _ _ => [])
    (fun g' _ m' _ =>
       err_result g err g' /\ msg_ok g' /\ (msg = None -> g_msg g' = None)
       /\ rw_cells bsegs m' A (head_cells addr g' nxt inp outp start skip how eof past rst pad0 pad1)
       /\ forall p bs, g_msg g' = Some (p, bs) ->
            u8arr bsegs m' (addr p) (gz_bytes (bs ++ [0])) /\ 0 < addr p /\ addr p + zlen bs + 1 < 2 ^ 63
            /\ Forall (fun iv => addr p + zlen bs + 1 <= fst iv \/ snd iv <= addr p)
                      ((A, A + GZ_STATE_SIZE) :: fp_of addr Orest)).

(** The read side's file predicate (as in [GzR.GzReadContracts]). *)
Variable rd_eof : St -> Z -> Prop.

(** close(fd) of the read handle's fd (gzclose_r; musl's close at [cpc_of CClose]): [GzR.GzReadCalls.close_rd_spec]'s
    text in [call_contract_A]'s shape, with fk 0, credit 0, no new chunk and no caller buffer; X is ERRNO_IV (a failed
    close writes errno). *)
Definition close_rd_cspecA : Prop :=
  forall (O : list (ptr * Z)) (fd : Z),
  0 <= fd < 2 ^ 31 ->
  call_contract_A (cpc_of CClose) (cstack_of CClose) 0 0 0 O (c_close gops fd) ERRNO_IV (fp_of addr O) (fun _ => O)
    (fun _ s m _ a0 _ _ _ _ _ _ _ => rd_eof s fd /\ a0 = wz fd /\ errno_cellA m)
    (fun _ _ _ _ => [])
    (fun r _ m' a0' => match r with inl v => v = 0 /\ a0' = wz 0 | inr _ => a0' = gzw (-1) end
                       /\ errno_cellA m').

(** gzclose_r(file) (reached through gzclose): [GzR.GzReadContracts.gzclose_r_stmt]'s text; no caller buffer;
    X is ERRNO_IV (close). *)
Definition gzclose_r_stmtA : Prop :=
  forall (f : option G) (file : Z),
  api_ok f ->
  gz_contract_A FGzclose_r f (gzclose_r gops f) ERRNO_IV fst
    (fun _ s m _ a0 _ _ _ _ _ _ _ => at_file f file s m a0 /\ GzReadContracts.rd_ok rd_eof f s /\ errno_cellA m)
    (fun _ _ _ _ => [])
    (fun r s' m' a0' => a0' = gzw (snd r) /\ - 2 ^ 63 <= snd r < 2 ^ 63
                        /\ GzReadContracts.rd_after bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof
                             file (fst r) s' m'
                        /\ (forall g, f = Some g -> g_mode g = GZ_READ -> fst r = None) /\ errno_cellA m').

End LibContractsA.
