(* SPDX-License-Identifier: MIT *)


(* every 1.4 write API entry first clears the
   error stall with gz_error(state, Z_OK, NULL).  The refund forms' credits therefore
   gain gz_error's table entry, as gzclose_w_stmtAr's already had: [+ cr_of FGz_error] in gzfwrite_stmtA,
   gzputc_stmtAr, gzputs_stmtA, gzflush_stmtAr and gzsetparams_stmtAr, and [+ 2 * cr_of FGz_error] in
   gzprintf_stmtAr (the stall clear, then at most one "stalled" message on a path).  The table forms ([gzc]) and
   every other statement are unchanged. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import RT_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzWrite GzClose GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import GzContractsA GzLibContractsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require IcptSnA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzC3 Require GzPrintf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAW Require Import GzSzA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAW Require Import GzCreditA.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Section WriteContractsA.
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
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable wr_ok : St -> Z -> Prop.
Variable RT : rt_sig.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Variable fk_of : gz_fn -> nat.
Variable cr_of : gz_fn -> Z.
Variable lv_of : gz_fn -> nat.
Variables (C K : Z) (phi : DS -> Z) (PHI0 : Z).
(** deflateParams' constant (GzDeflCallsA's [dparams_cspecA]), for [gzsetparams_stmtAr] only. *)
Variable KP : Z.

Local Notation gzc :=
  (gz_contract_A pc_of stack_of addr dblocks iblocks env frame cl_live cl_frames RT nstep fk_of cr_of lv_of).
Local Notation car := (call_contract_Ar addr env frame cl_live cl_frames RT nstep).
Local Notation owned := (GzContracts.owned dblocks iblocks).
Local Notation comp := (cr_comp C K phi).
Local Notation compa := (cr_compa C K phi PHI0 (cr_of FGz_init)).
Local Notation bytes := (cr_bytes C K phi).
Local Notation bytesa := (cr_bytesa C K phi PHI0 (cr_of FGz_init)).
Local Notation byteso := (cr_byteso C K phi PHI0 (cr_of FGz_init)).
Local Notation flusho := (cr_flusho C K phi PHI0 (cr_of FGz_init)).
Local Notation back := (cr_back C K phi).
Local Notation backo := (cr_backo C K phi).
(** zlib 1.4's gz_comp / gz_zero forms (GzCreditA's [gz_PhiN]: the potential without the pending seek). *)
Local Notation compN := (cr_compN C K phi).
Local Notation compaN := (cr_compaN C K phi PHI0 (cr_of FGz_init)).
Local Notation backN := (cr_backN C K phi).
Local Notation zero := (cr_zero C K phi).
Local Notation zeroa := (cr_zeroa C K phi PHI0 (cr_of FGz_init)).
Local Notation at_file := (GzContracts.at_file asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation res_api := (GzContracts.res_api asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation res_w := (GzContracts.res_w asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation res_file := (GzContracts.res_file asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

Definition ubufA (c : Cl) (sp : word) (B n : Z) : Prop :=
  bv_unsigned sp <= B \/ (n < 8 /\ exists f k, In (f, k) (cl_frames c) /\ f <= B /\ B + n <= f + fs_size k - 8).

Definition user_srcA (c : Cl) (m : mem) (sp : word) (file : Z) (g : G) : Prop :=
  forall bs off ua, s_src (g_strm g) = SrcUser bs off -> s_ain (g_strm g) <> 0 -> 0 < ua -> ua + off < 2 ^ 63 ->
    bytes_at asegs m (file + GZ_OFF_STRM) (le8 (wz (ua + off))) ->
    bv_unsigned sp <= ua.


(** gzfwrite: [GzContracts.gzfwrite_stmt]'s text, at gz_write's credit for its bytes, with the refund. *)
Definition gzfwrite_stmtA : Prop :=
  forall (f : option G) (file Bf size nitems : Z) (bs : list Z),
  0 <= size -> 0 <= nitems -> size * nitems < 2 ^ 31 -> zlen bs = size * nitems ->
  gz_room f (size * nitems) -> api_ok f -> sz_ok f ->
  car (pc_of FGzfwrite) (stack_of FGzfwrite) (fk_of FGzfwrite) (byteso f (size * nitems) + cr_of FGz_error)
    (fun r => backo (fst r)) (lv_of FGzfwrite) (owned f) (gzfwrite gops gfuel bs size nitems f) ERRNO_IV []
    (fun r => owned (fst r))
    (fun _ s m sp a0 a1 a2 a3 _ _ _ _ =>
       bytes_at asegs m Bf (gz_bytes bs) /\ Forall (fun c => 0 <= c < 256) bs
       /\ a0 = wz Bf /\ a1 = wz size /\ a2 = wz nitems /\ at_file f file s m a3 /\ wr_okf wr_ok s f
       /\ bv_unsigned sp <= Bf /\ 0 < Bf /\ Bf + zlen bs < 2 ^ 63 /\ errno_cellA m)
    (fun _ _ _ _ => [(Bf, size * nitems)])
    (fun r s' m' a0' => res_api f (size * nitems) file r s' m' a0' /\ sz_keep f (fst r) /\ errno_cellA m').

(** gzputc: [GzContracts.gzputc_stmt]'s text (its one-byte buffer is in its own fake frame). *)
Definition gzputc_stmtA : Prop :=
  forall (f : option G) (file c : Z),
  in_int c -> gz_room f 1 -> api_ok f ->
  gzc FGzputc f (gzputc gops gfuel f c) ERRNO_IV fst
    (fun _ s m _ a0 a1 _ _ _ _ _ _ => at_file f file s m a0 /\ a1 = gzw c /\ wr_okf wr_ok s f /\ errno_cellA m)
    (fun _ _ _ _ => [])
    (fun r s' m' a0' => res_api f 1 file r s' m' a0' /\ errno_cellA m').

(** gzputc in the refund form: [gzputc_stmtA]'s text, at [cr_flusho] (a pending seek's gz_zero and the gz_write
    after it, gz_init's part counted twice as in gzflush) plus [C] for the byte and 1 for the fake frame, with the
    refund. *)
Definition gzputc_stmtAr : Prop :=
  forall (f : option G) (file c : Z),
  in_int c -> gz_room f 1 -> api_ok f -> sz_ok f ->
  car (pc_of FGzputc) (stack_of FGzputc) (fk_of FGzputc) (flusho f + C + 1 + cr_of FGz_error)
    (fun r => backo (fst r)) (lv_of FGzputc) (owned f) (gzputc gops gfuel f c) ERRNO_IV []
    (fun r => owned (fst r))
    (fun _ s m _ a0 a1 _ _ _ _ _ _ => at_file f file s m a0 /\ a1 = gzw c /\ wr_okf wr_ok s f /\ errno_cellA m)
    (fun _ _ _ _ => [])
    (fun r s' m' a0' => res_api f 1 file r s' m' a0' /\ sz_keep f (fst r) /\ errno_cellA m').

(** gzputs: [GzContracts.gzputs_stmt]'s text; its caller buffer is the string with its NUL (strlen's interceptor
    checks it, then gz_write its bytes); at gz_write's credit for the string, with the refund. *)
Definition gzputs_stmtA : Prop :=
  forall (f : option G) (file P : Z) (str : list Z),
  zlen str < 2 ^ 31 -> gz_room f (zlen str) -> api_ok f -> sz_ok f ->
  car (pc_of FGzputs) (stack_of FGzputs) (fk_of FGzputs) (byteso f (zlen str) + cr_of FGz_error)
    (fun r => backo (fst r)) (lv_of FGzputs) (owned f) (gzputs gops gfuel f str) ERRNO_IV []
    (fun r => owned (fst r))
    (fun _ s m sp a0 a1 _ _ _ _ _ _ => at_file f file s m a0 /\ GzContracts.cstr asegs m P str /\ a1 = wz P
                                        /\ bv_unsigned sp <= P /\ wr_okf wr_ok s f
                                        /\ (exists sl, bytes_at asegs m (P + zlen str + 1) sl
                                                        /\ (- (P + zlen str + 1)) mod 8 <= Z.of_nat (length sl))
                                        /\ 0 < P /\ P + zlen str < 2 ^ 63 /\ errno_cellA m)
    (fun _ _ _ _ => [(P, zlen str + 1)])
    (fun r s' m' a0' => res_api f (zlen str) file r s' m' a0' /\ sz_keep f (fst r) /\ errno_cellA m').

Definition gzprintf_stmtAr : Prop :=
  forall (f : option G) (file Fm : Z) (fmt : list Z) (args : list gz_arg) (slots : list word) (out : list Z),
  gvsnprintf gops fmt args = Some out -> IcptSnA.vsn_shapeA fmt args -> zlen out <= GzPrintf.SN_TEXT_MAX ->
  gz_room f GzPrintf.SN_TEXT_MAX -> api_ok f ->
  car (pc_of FGzprintf) (stack_of FGzprintf) (fk_of FGzprintf) (flusho f + (C + K) * zlen out + 1 + 2 * cr_of FGz_error)
    (fun r => backo (fst r)) (lv_of FGzprintf) (owned f) (gzprintf gops gfuel f fmt args) ERRNO_IV []
    (fun r => owned (fst r))
    (fun _ s m sp a0 a1 a2 a3 a4 a5 a6 a7 =>
       at_file f file s m a0 /\ IcptSnA.fmt_inA asegs m Fm (bv_unsigned sp) fmt /\ a1 = wz Fm
       /\ slots = [a2; a3; a4; a5; a6; a7] /\ GzPrintf.vargs_ok asegs m (bv_unsigned sp) slots args
       /\ (args <> [] -> Fm + zlen fmt + 1 <= GzPrintf.FMT_HI)
       /\ (forall str w ws, args = [GaStr str] -> slots = w :: ws -> bv_unsigned sp <= bv_unsigned w)
       /\ (IcptSnA.fmt_atA asegs Fm fmt -> exists L k, In (L, k) ACC_LITS /\ L <= Fm /\ Fm + zlen fmt + 1 <= L + k)
       /\ wr_okf wr_ok s f /\ errno_cellA m)
    (fun _ _ _ _ => (Fm, zlen fmt + 1) :: IcptSnA.str_bufs slots args)
    (fun r s' m' a0' => res_api f GzPrintf.SN_TEXT_MAX file r s' m' a0' /\ sz_keep f (fst r) /\ errno_cellA m').

(** gzflush: [GzContracts.gzflush_stmt]'s text, at [cr_flusho] (the potential and its gz_comp's [K]), with the refund. *)
Definition gzflush_stmtAr : Prop :=
  forall (f : option G) (file flush : Z),
  in_int flush -> gz_room f 0 -> api_ok f ->
  car (pc_of FGzflush) (stack_of FGzflush) (fk_of FGzflush) (flusho f + cr_of FGz_error)
    (fun r => backo (fst r)) (lv_of FGzflush) (owned f) (gzflush gops gfuel f flush) ERRNO_IV []
    (fun r => owned (fst r))
    (fun _ s m _ a0 a1 _ _ _ _ _ _ => at_file f file s m a0 /\ a1 = gzw flush /\ wr_okf wr_ok s f /\ errno_cellA m)
    (fun _ _ _ _ => [])
    (fun r s' m' a0' => res_api f 0 file r s' m' a0' /\ sz_keep f (fst r) /\ errno_cellA m').

(** gzflush at the table's credit, with no refund: the form HWALK's case 10 takes until the harness moves to the
    amortized credit.  Nothing here proves it now (its gz_comp is [gz_comp_stmtA], whose cost depends on the
    data); [gzflush_stmtAr] replaces it. *)
Definition gzflush_stmtA : Prop :=
  forall (f : option G) (file flush : Z),
  in_int flush -> gz_room f 0 -> api_ok f ->
  gzc FGzflush f (gzflush gops gfuel f flush) ERRNO_IV fst
    (fun _ s m _ a0 a1 _ _ _ _ _ _ => at_file f file s m a0 /\ a1 = gzw flush /\ wr_okf wr_ok s f /\ errno_cellA m)
    (fun _ _ _ _ => [])
    (fun r s' m' a0' => res_api f 0 file r s' m' a0' /\ errno_cellA m').

(** gzsetparams: [GzContracts.gzsetparams_stmt]'s text. *)
Definition gzsetparams_stmtA : Prop :=
  forall (f : option G) (file level strategy : Z),
  in_int level -> in_int strategy -> gz_room f 0 -> api_ok f ->
  gzc FGzsetparams f (gzsetparams gops gfuel f level strategy) ERRNO_IV fst
    (fun _ s m _ a0 a1 a2 _ _ _ _ _ => at_file f file s m a0 /\ a1 = gzw level /\ a2 = gzw strategy
                                       /\ wr_okf wr_ok s f /\ errno_cellA m)
    (fun _ _ _ _ => [])
    (fun r s' m' a0' => res_api f 0 file r s' m' a0' /\ errno_cellA m').

Definition gzsetparams_stmtAr : Prop :=
  forall (f : option G) (file level strategy : Z),
  in_int level -> in_int strategy -> gz_room f 0 -> api_ok f ->
  car (pc_of FGzsetparams) (stack_of FGzsetparams) (fk_of FGzsetparams) (flusho f + KP + cr_of FGz_error)
    (fun r => backo (fst r)) (lv_of FGzsetparams) (owned f) (gzsetparams gops gfuel f level strategy) ERRNO_IV []
    (fun r => owned (fst r))
    (fun _ s m _ a0 a1 a2 _ _ _ _ _ => at_file f file s m a0 /\ a1 = gzw level /\ a2 = gzw strategy
                                       /\ wr_okf wr_ok s f /\ errno_cellA m)
    (fun _ _ _ _ => [])
    (fun r s' m' a0' => res_api f 0 file r s' m' a0' /\ sz_keep f (fst r) /\ errno_cellA m').

(** gzclose_w: [GzContracts.gzclose_w_stmt]'s text. *)
Definition gzclose_w_stmtA : Prop :=
  forall (f : option G) (file : Z),
  gz_room f 0 -> (forall g, f = Some g -> g_mode g = GZ_WRITE) -> api_ok f ->
  gzc FGzclose_w f (gzclose_w gops gfuel f) ERRNO_IV fst
    (fun _ s m _ a0 _ _ _ _ _ _ _ => at_file f file s m a0 /\ wr_okf wr_ok s f /\ errno_cellA m)
    (fun _ _ _ _ => [])
    (fun r s' m' a0' => res_file file r s' m' a0' /\ - 2 ^ 63 <= snd r < 2 ^ 63 /\ fst r = None
                        /\ errno_cellA m').

(** gzclose_w: [GzContracts.gzclose_w_stmt]'s text, at gzflush's [cr_flusho] (the pending seek's gz_zero and the final
    gz_comp) plus gz_error's table entry (deflateEnd, free and close cost none), with the refund (none: the handle
    is gone).  Its close may fail, and musl writes errno then, so X is [GzContractsA.ERRNO_IV], with errno's cell in
    the pre and R. *)
Definition gzclose_w_stmtAr : Prop :=
  forall (f : option G) (file : Z),
  gz_room f 0 -> (forall g, f = Some g -> g_mode g = GZ_WRITE) -> api_ok f ->
  car (pc_of FGzclose_w) (stack_of FGzclose_w) (fk_of FGzclose_w) (flusho f + cr_of FGz_error)
    (fun r => backo (fst r)) (lv_of FGzclose_w) (owned f) (gzclose_w gops gfuel f) ERRNO_IV []
    (fun r => owned (fst r))
    (fun _ s m _ a0 _ _ _ _ _ _ _ => at_file f file s m a0 /\ wr_okf wr_ok s f /\ errno_cellA m)
    (fun _ _ _ _ => [])
    (fun r s' m' a0' => res_file file r s' m' a0' /\ - 2 ^ 63 <= snd r < 2 ^ 63 /\ fst r = None /\ errno_cellA m').

(** gz_init: [GzContracts.gz_init_stmt]'s text, and its result's deflate potential is at most [PHI0] (a fresh
    deflate state's, or none on a failure). *)
Definition gz_init_stmtA : Prop :=
  forall (g : G) (file : Z),
  g_size g = 0 -> g_mode g = GZ_WRITE -> s_ain (g_strm g) = 0 -> s_z (g_strm g) = ZNone ->
  (g_direct g <> 0 -> b_ptr (g_out g) = None) -> msg_ok g ->
  gzc FGz_init (Some g) (gz_init gops g) [] (fun r => Some (fst r))
    (fun _ s m _ a0 _ _ _ _ _ _ _ => at_file (Some g) file s m a0)
    (fun _ _ _ _ => [])
    (fun r s' m' a0' => res_w file r s' m' a0' /\ ((snd r = 0 /\ 8 <= g_size (fst r)) \/ (snd r = -1 /\ g_size (fst r) = g_size g))
                        /\ g_fd (fst r) = g_fd g /\ g_mode (fst r) = g_mode g
                        /\ s_ain (g_strm (fst r)) = s_ain (g_strm g)
                        /\ x_pos (g_x (fst r)) = x_pos (g_x g) /\ g_seek (fst r) = g_seek g
                        /\ g_skip (fst r) = g_skip g /\ s_src (g_strm (fst r)) = s_src (g_strm g)
                        /\ g_direct (fst r) = g_direct g /\ gz_phi phi (fst r) <= PHI0).

(** gz_comp: [GzContracts.gz_comp_stmt]'s text, plus the caller's buffer: [ua] is the buffer a caller's pending
    input lies in (next_in = ua + off), its [s_ain] bytes the call's [Bs]; [user_srcA] in place of [user_src] (the
    buffer may lie in one of the client's fake frames).  Its credit is [cr_compa g] (gz_init's part, and the handle's
    potential), and it gives back its result's potential. *)
Definition gz_comp_stmtA : Prop :=
  forall (g : G) (file flush ua : Z),
  0 <= flush <= Z_BLOCK -> g_mode g = GZ_WRITE -> fresh_ok g -> msg_ok g -> out_ok g -> s_ain (g_strm g) < 2 ^ 31 ->
  car (pc_of FGz_comp) (stack_of FGz_comp) (fk_of FGz_comp) (compaN g) (fun r => backN (fst r)) (lv_of FGz_comp)
    (owned (Some g)) (gz_comp gops gfuel g flush) ERRNO_IV [] (fun r => owned (Some (fst r)))
    (fun c s m sp a0 a1 _ _ _ _ _ _ =>
       at_file (Some g) file s m a0 /\ a1 = gzw flush /\ wr_ok s (g_fd g)
       /\ user_srcA c m sp file g
       /\ (forall bs off, s_src (g_strm g) = SrcUser bs off -> s_ain (g_strm g) <> 0 ->
             bytes_at asegs m (file + GZ_OFF_STRM) (le8 (wz (ua + off))))
       /\ errno_cellA m)
    (fun _ _ _ _ => match s_src (g_strm g) with
                    | SrcUser _ off => [(ua + off, s_ain (g_strm g))]
                    | SrcIn _ => []
                    end)
    (fun r s' m' a0' => res_w file r s' m' a0' /\ w_back g (fst r) /\ gz_used (fst r) = gz_used g
                        /\ (snd r = 0 \/ snd r = -1) /\ (g_size g <> 0 -> g_size (fst r) = g_size g)
                        /\ x_pos (g_x (fst r)) = x_pos (g_x g) /\ (snd r = 0 -> s_ain (g_strm (fst r)) = 0)
                        /\ g_direct (fst r) = g_direct g /\ s_ain (g_strm (fst r)) = 0
                        /\ (g_size g = 0 -> g_size (fst r) = 0 \/ 8 <= g_size (fst r)) /\ errno_cellA m').

Definition gz_comp_stmt2A : Prop :=
  forall (g : G) (file flush ua : Z),
  0 <= flush <= Z_BLOCK -> g_mode g = GZ_WRITE -> fresh_ok g -> msg_ok g -> out_ok g -> s_ain (g_strm g) < 2 ^ 31 ->
  g_size g <> 0 ->
  car (pc_of FGz_comp) (stack_of FGz_comp) (fk_of FGz_comp) (compN g) (fun r => backN (fst r)) 0
    (owned (Some g)) (gz_comp gops gfuel g flush) ERRNO_IV [] (fun r => owned (Some (fst r)))
    (fun c s m sp a0 a1 _ _ _ _ _ _ =>
       at_file (Some g) file s m a0 /\ a1 = gzw flush /\ wr_ok s (g_fd g)
       /\ user_srcA c m sp file g
       /\ (forall bs off, s_src (g_strm g) = SrcUser bs off -> s_ain (g_strm g) <> 0 ->
             bytes_at asegs m (file + GZ_OFF_STRM) (le8 (wz (ua + off))))
       /\ errno_cellA m)
    (fun _ _ _ _ => match s_src (g_strm g) with
                    | SrcUser _ off => [(ua + off, s_ain (g_strm g))]
                    | SrcIn _ => []
                    end)
    (fun r s' m' a0' => res_w file r s' m' a0' /\ w_back g (fst r) /\ gz_used (fst r) = gz_used g
                        /\ (snd r = 0 \/ snd r = -1) /\ (g_size g <> 0 -> g_size (fst r) = g_size g)
                        /\ x_pos (g_x (fst r)) = x_pos (g_x g) /\ (snd r = 0 -> s_ain (g_strm (fst r)) = 0)
                        /\ g_direct (fst r) = g_direct g /\ (g_size g <> 0 -> snd r = 0)
                        /\ s_ain (g_strm (fst r)) = 0 /\ errno_cellA m').

(** gz_zero: [GzContracts.gz_zero_stmt]'s text, at [cr_bytesa g (g_skip g)] with the refund (1.4: gz_zero(state)
    zeroes [state->skip] bytes; 1.3.1 took the count as an argument). *)
Definition gz_zero_stmtA : Prop :=
  forall (g : G) (file : Z),
  0 < g_skip g < 2 ^ 63 -> g_mode g = GZ_WRITE -> x_pos (g_x g) + g_skip g <= POS_MAX -> fresh_ok g -> msg_ok g ->
  out_ok g -> src_ok g -> room_ok g ->
  car (pc_of FGz_zero) (stack_of FGz_zero) (fk_of FGz_zero) (zeroa g) (fun r => back (fst r))
    (lv_of FGz_zero)
    (owned (Some g)) (gz_zero gops gfuel g) ERRNO_IV [] (fun r => owned (Some (fst r)))
    (fun c s m _ a0 _ _ _ _ _ _ _ => at_file (Some g) file s m a0 /\ wr_ok s (g_fd g) /\ errno_cellA m)
    (fun _ _ _ _ => [])
    (fun r s' m' a0' => res_w file r s' m' a0' /\ w_back g (fst r) /\ gz_used (fst r) <= x_pos (g_x g) + g_skip g
                        /\ (snd r = 0 \/ snd r = -1) /\ g_direct (fst r) = g_direct g
                        /\ x_pos (g_x g) <= x_pos (g_x (fst r))
                        /\ (snd r = 0 -> x_pos (g_x (fst r)) = x_pos (g_x g) + g_skip g /\ g_skip (fst r) = 0)
                        /\ (g_size g <> 0 -> g_size (fst r) = g_size g)
                        /\ (snd r = 0 -> s_ain (g_strm (fst r)) = 0)
                        /\ (g_size g <> 0 -> snd r = 0)
                        /\ s_ain (g_strm (fst r)) = 0
                        /\ (g_size g = 0 -> g_size (fst r) = 0 \/ 8 <= g_size (fst r)) /\ errno_cellA m').

(** gz_zero once the buffers exist: [gz_zero_stmtA]'s text at the premise [g_size g <> 0], at
    [cr_bytes g (g_skip g)] with the refund and no live chunk (it calls no gz_init then, and its gz_comp rounds are
    [gz_comp_stmt2A]'s). gz_write runs its pending seek through it, after its own gz_init. *)
Definition gz_zero_stmt2A : Prop :=
  forall (g : G) (file : Z),
  0 < g_skip g < 2 ^ 63 -> g_mode g = GZ_WRITE -> x_pos (g_x g) + g_skip g <= POS_MAX -> fresh_ok g -> msg_ok g ->
  out_ok g -> src_ok g -> room_ok g -> g_size g <> 0 ->
  car (pc_of FGz_zero) (stack_of FGz_zero) (fk_of FGz_zero) (zero g) (fun r => back (fst r)) 0
    (owned (Some g)) (gz_zero gops gfuel g) ERRNO_IV [] (fun r => owned (Some (fst r)))
    (fun c s m _ a0 _ _ _ _ _ _ _ => at_file (Some g) file s m a0 /\ wr_ok s (g_fd g) /\ errno_cellA m)
    (fun _ _ _ _ => [])
    (fun r s' m' a0' => res_w file r s' m' a0' /\ w_back g (fst r) /\ gz_used (fst r) <= x_pos (g_x g) + g_skip g
                        /\ (snd r = 0 \/ snd r = -1) /\ g_direct (fst r) = g_direct g
                        /\ x_pos (g_x g) <= x_pos (g_x (fst r))
                        /\ (snd r = 0 -> x_pos (g_x (fst r)) = x_pos (g_x g) + g_skip g /\ g_skip (fst r) = 0)
                        /\ (g_size g <> 0 -> g_size (fst r) = g_size g)
                        /\ (snd r = 0 -> s_ain (g_strm (fst r)) = 0)
                        /\ (g_size g <> 0 -> snd r = 0)
                        /\ s_ain (g_strm (fst r)) = 0
                        /\ (g_size g = 0 -> g_size (fst r) = 0 \/ 8 <= g_size (fst r)) /\ errno_cellA m').

(** gz_write: [GzContracts.gz_write_stmt]'s text, at [cr_bytesa g len] with the refund; the caller's buffer at or
    above [sp] or in one of the client's fake frames ([ubufA]). *)
Definition gz_write_stmtA : Prop :=
  forall (g : G) (file Bf len : Z) (buf : list Z),
  0 <= len < 2 ^ 31 -> zlen buf = len -> Forall (fun c => 0 <= c < 256) buf -> g_mode g = GZ_WRITE ->
  gz_room (Some g) len -> fresh_ok g -> msg_ok g -> out_ok g -> src_ok g -> room_ok g -> sz_ok (Some g) ->
  (* zlib 1.4: a pending skip is a counted seek (the ghost seek of [skip <> 0], GzContracts' gz_ok), so the handle's
     potential pays gz_zero's [cr_zeroa] *)
  (g_skip g <> 0 -> g_seek g <> 0) ->
  car (pc_of FGz_write) (stack_of FGz_write) (fk_of FGz_write) (bytesa g len) (fun r => back (fst r)) (lv_of FGz_write)
    (owned (Some g)) (gz_write gops gfuel g buf len) ERRNO_IV [] (fun r => owned (Some (fst r)))
    (fun c s m sp a0 a1 a2 _ _ _ _ _ =>
       at_file (Some g) file s m a0 /\ bytes_at asegs m Bf (gz_bytes buf) /\ a1 = wz Bf /\ a2 = wz len
       /\ ubufA c sp Bf len /\ wr_ok s (g_fd g) /\ 0 < Bf /\ Bf + len < 2 ^ 63 /\ errno_cellA m)
    (fun _ _ _ _ => [(Bf, len)])
    (fun r s' m' a0' => res_w file r s' m' a0' /\ w_back g (fst r) /\ gz_used (fst r) <= gz_used g + len
                        /\ (snd r = 0 \/ snd r = len) /\ g_direct (fst r) = g_direct g
                        /\ x_pos (g_x g) <= x_pos (g_x (fst r))
                        /\ ((s_ain (g_strm g) <> 0 -> in_off g = 0) ->
                            s_ain (g_strm (fst r)) <> 0 -> in_off (fst r) = 0)
                        /\ sz_keep (Some g) (Some (fst r)) /\ errno_cellA m').

End WriteContractsA.
