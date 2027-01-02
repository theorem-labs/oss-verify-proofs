(** * GzC3.GzPrintf — the machine contracts of gzvprintf and gzprintf (step c3), in GzContracts' shape
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-85kb) *)
(* reloc_lits: moved to the unpatched link (0004-plain) *)
(* reloc_lits: moved to the unpatched link (inv3) *)

    [gzvprintf_stmt] and [gzprintf_stmt] are [GzContracts.gz_contract]s against [GzWrite.gzvprintf], over the
    same section variables as the c1/c2 statements.  The text is the gz model's own [gvsnprintf gops fmt args]
    (the field GzWrite.gzvprintf calls):
    - at the instance it is [GzVsOf.gvs_of FPP], [PrintfModel.printf_pieces_f] of the format and the arguments
      ([gz_parg]), with [FPP] the fmt_fp pieces function (the fmt_fp contract is a named hypothesis of the
      vsnprintf proof, P/F_vsnprintf_sn.v, not proved here).  [gvs_of] lives in GzVsOf, so that this file needs
      from Spec.PrintfModel only [parg] and [pass1_ok], which the ASan tree's model has too (port-large 01:48Z,
      the team lead's GO 01:53Z);
    - the text is at most 80 bytes ([SN_TEXT_MAX]: musl's vfprintf formats into an 80-byte buffer and the
      snprintf sink is proved for one flush of it);
    - the call is one of the harness's five ([vsn_shape]: fmt_fp is proved only for "%f" of a promoted float);
    - the format is a C string in the static region ([fmt_at]), or in memory at or above the va_list's area
      ([fmt_in]: a caller's stack, as gzio_fuzzer's [gzprintf(file, input)]; c3 (a)'s printf_core premise).

    The callees are statements too, in [GzContracts.call_contract]'s shape: musl's vsnprintf ([vsn_call]) and
    memmove ([mmv_call]), gz_init ([GzContracts.gz_init_stmt]), and gz_zero / gz_comp (pc-deflate's
    [GzContracts.gz_zero_stmt] and [GzContracts.gz_comp_stmt2], batches E and F; this file's [gz_zero_c3] and
    [gz_comp_c3] were their texts until they landed).  The statements are in the API shape ([api_ok] in,
    [res_api] out); since pc-deflate's batch G (430b3da52f) [api_ok]'s [wr_api] has the flat clause, which
    [flat_ok] stated beside [api_ok] until then.  [wr_c3] is the write-side invariant they carry. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require PrintfModel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzWrite GzRel GzContracts.
From LinuxProcessSemantics.Riscv Require Import Fpu.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(** gzio_fuzzer's issued link (port/reloc/gzio/gzio.nm).  1.4 (g-residue 11:46Z; TL 11:48Z s3;         checked both
    against the symbolized 1.4 build and        's symbol map: vsnprintf 0x2a0f8 -> 0x2aa5c, memmove 0x2a770 ->
    0x2b34c, both moved with their code unchanged). *)
Definition VSNPRINTF_PC : Z := (symaddr Symbols.Plain.s_vsnprintf).
Definition MEMMOVE_PC : Z := (symaddr (Symbols.Plain.s_strcmp + 0x30)%Z).

(** The static region a format must lie in (submission 5's printf_core: 65536 <= A, A + |fmt| <= STATIC_SPLIT). *)
Definition FMT_LO : Z := 65536.
Definition FMT_HI : Z := 180224.

(** vsnprintf's text bound (P/F_vfprintf_sn.v: one flush of vfprintf's 80-byte buffer). *)
Definition SN_TEXT_MAX : Z := 80.

(** A gzprintf argument as printf's model takes it. *)
Definition gz_parg (a : gz_arg) : PrintfModel.parg :=
  match a with
  | GaInt v => PrintfModel.PA_i v
  | GaDouble b => PrintfModel.PA_g b
  | GaStr s => PrintfModel.PA_s s
  end.

(** The format: a C string in the image's read-only bytes (so in every memory), in the static region,
    which printf's first pass accepts. *)
Definition fmt_at (segs : list Segment) (Fm : Z) (fmt : list Z) : Prop :=
  ro_bytes segs Fm (gz_bytes (fmt ++ [0])) /\ Forall (fun c => 0 < c < 256) fmt
  /\ FMT_LO <= Fm /\ Fm + zlen fmt + 1 <= FMT_HI /\ PrintfModel.pass1_ok (fmt ++ [0]) = true.

(** The format either static ([fmt_at]) or a C string in memory at or above [VA] (the va_list's area) and
    below 2^63, which printf's first pass accepts: printf_core's [fmt_ok] (c3 (a)). *)
Definition fmt_in (segs : list Segment) (m : mem) (Fm VA : Z) (fmt : list Z) : Prop :=
  fmt_at segs Fm fmt
  \/ (bytes_at segs m Fm (gz_bytes (fmt ++ [0])) /\ Forall (fun c => 0 < c < 256) fmt
      /\ FMT_LO <= Fm /\ VA <= Fm /\ Fm + zlen fmt + 1 <= 2 ^ 63 /\ PrintfModel.pass1_ok (fmt ++ [0]) = true).

(** gzio_fuzzer's five gzprintf calls, the only ones vsnprintf is proved for (port-large 06:35Z: P's printf
    chain has the fmt_fp contract only for "%f" of a promoted float, F_fpglue.fpcalls_snf): "%d" / "%c" of an
    int, "%f" of a float widened to double (RISC-V fcvt.d.s, the form GzFP's fmt_fp contract takes), "%s" of a
    string, and a format with no '%' and no argument.  The ASan side's [GzA.IcptSnA.vsn_shapeA] is the same text. *)
Definition vsn_shape (fmt : list Z) (args : list gz_arg) : Prop :=
  ((fmt = [37; 100] \/ fmt = [37; 99]) /\ exists v, args = [GaInt v])
  \/ (fmt = [37; 102] /\ exists (md : rmode) (a : Z), args = [GaDouble (fst (fp_convert fmt_single fmt_double md a))])
  \/ (fmt = [37; 115] /\ exists s, args = [GaStr s])
  \/ (Forall (fun c => c <> 37) fmt /\ args = []).

(** One argument slot: an int (its low 32 bits), a double's bits, or a string in the caller's frame (at or
    above [sp]), readable up to the 8-byte boundary after its NUL (musl's strlen reads words). *)
Definition varg_ok (segs : list Segment) (m : mem) (sp : Z) (w : word) (a : gz_arg) : Prop :=
  match a with
  | GaInt v => in_int v /\ bv_unsigned w mod 2 ^ 32 = v mod 2 ^ 32
  | GaDouble b => bv_unsigned w = b
  | GaStr s => exists slack : list byte,
      bytes_at segs m (bv_unsigned w) (gz_bytes (s ++ [0]) ++ slack) /\ Forall (fun c => 0 < c < 256) s
      /\ (- (bv_unsigned w + zlen s + 1)) mod 8 <= zlen slack /\ sp <= bv_unsigned w
  end.

(** The arguments against the first slots. *)
Fixpoint vargs_ok (segs : list Segment) (m : mem) (sp : Z) (slots : list word) (args : list gz_arg) {struct args} : Prop :=
  match args with
  | [] => True
  | a :: args' => match slots with
                  | [] => False
                  | w :: slots' => varg_ok segs m sp w a /\ vargs_ok segs m sp slots' args'
                  end
  end.

(** A va_list: the slots at [VA], in the caller's frame, and the arguments in them. *)
Definition vargs (segs : list Segment) (m : mem) (sp VA : Z) (slots : list word) (args : list gz_arg) : Prop :=
  bytes_at segs m VA (u64s slots) /\ sp <= VA /\ vargs_ok segs m sp slots args.

Section Inv.
Context {ptr DS IS : Type}.
Local Notation G := (gzst ptr DS IS).

(** A write handle's pending input starts at [in] itself.  That is deflate taking all its input on a successful
    gz_comp (NO_FLUSH): gzvprintf only grows [avail_in] below [size], so pending input at an offset could leave
    [next_in + avail_in] past [in + size], and the next gzprintf's [size] bytes past the end of [in].  It is
    api_ok's flat clause (pc-deflate's batch G). *)
Definition flat_in (g : G) : Prop := g_mode g = GZ_WRITE -> s_ain (g_strm g) <> 0 -> in_off g = 0.

(* unused since batch G, whose [wr_api] has the flat clause; kept until a deletion word *)
Definition flat_ok (f : option G) : Prop := forall g, f = Some g -> flat_in g.

(** The write side's invariant gzvprintf carries: no caller buffer pending, [wr_api] (a handle before gz_init
    is fresh; the pending input leaves room in [in]; the message and [out] invariants), and [flat_in] (since
    batch G, [wr_api]'s own flat clause).  For a write handle it is [api_ok]. *)
Definition wr_c3 (g : G) : Prop := src_ok g /\ wr_api g /\ flat_in g.

(** The fields gzvprintf relies on across gz_init. *)
Definition keeps_hd (g g' : G) : Prop :=
  g_mode g' = g_mode g /\ g_fd g' = g_fd g /\ g_seek g' = g_seek g /\ g_skip g' = g_skip g
  /\ x_pos (g_x g') = x_pos (g_x g).

(** [wr_c3] for a write handle is the API invariant, both ways. *)
Lemma wr_c3_api : forall g, g_mode g = GZ_WRITE -> (wr_c3 g <-> api_ok (Some g)).
Proof.
  intros g Hm. split.
  - intros (Hs & Hw & _) g' E. injection E as <-. split; [exact Hs|]. split; [exact Hw|].
    intros Hr. rewrite Hm in Hr. unfold GZ_WRITE, GZ_READ in Hr. discriminate.
  - intros Ha. destruct (Ha g eq_refl) as (Hs & Hw & _). split; [exact Hs|]. split; [exact Hw|].
    destruct (Hw Hm) as (_ & _ & _ & _ & _ & Hfl & _). intros _. exact Hfl.
Qed.
End Inv.

Section Printf.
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
(** the stack budgets of vsnprintf and memmove *)
Variables (vsn_stk mmv_stk : Z).
(** a write handle's fd is open for writing (GzContracts' [wr_ok]) *)
Variable wr_ok : St -> Z -> Prop.

Local Notation contract := (gz_contract segs pc_of stack_of dblocks iblocks env frame).
Local Notation call := (call_contract segs env frame).
Local Notation at_file' := (at_file segs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation res_w' := (res_w segs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation res_api' := (res_api segs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

(* ------------------------------------------------------------------------- *)
(* The callees                                                               *)
(* ------------------------------------------------------------------------- *)

(** vsnprintf(D, n, fmt, va), n >= 1, into [n] bytes inside one block the gz layer owns: the text's first
    [min(|text|, n-1)] bytes, then a NUL; the rest of the [n] bytes kept.  The text is the model's
    [gvsnprintf]; the result in a0 is the text's length.  What it keeps ([Kx]) lies in the owned blocks, so off
    the free stack vsnprintf's frames use (port-large 2026-10-21, as the ASan side's [vsn_callA]). *)
Definition vsn_call : Prop :=
  forall (O : list (ptr * Z)) (D n Fm VA : Z) (bs fmt : list Z) (slots : list word) (args : list gz_arg)
         (out : list Z) (Kx : list (Z * Z)),
  1 <= n < 2 ^ 31 -> zlen bs = n -> gvsnprintf gops fmt args = Some out -> vsn_shape fmt args ->
  zlen out <= SN_TEXT_MAX ->
  (exists p k, In (p, k) O /\ addr p <= D /\ D + n <= addr p + k) ->
  disj_all [(D, D + n)] Kx ->
  Forall (fun iv => exists p k, In (p, k) O /\ addr p <= fst iv /\ snd iv <= addr p + k) Kx ->
  call VSNPRINTF_PC vsn_stk O (gret gops out) [] Kx (fun _ => O)
    (fun _ _ m sp a0 a1 a2 a3 _ _ _ _ =>
       u8arr segs m D (gz_bytes bs) /\ a0 = wz D /\ a1 = wz n
       /\ fmt_in segs m Fm VA fmt /\ a2 = wz Fm /\ a3 = wz VA /\ vargs segs m (bv_unsigned sp) VA slots args)
    (fun r _ m' a0' =>
       a0' = gzw (zlen r)
       /\ u8arr segs m' D (gz_bytes (lput bs 0 (firstn (Z.to_nat (Z.min (zlen r) (n - 1))) r ++ [0])))).

(** memmove(Dst, Src, n) between two disjoint runs, the destination inside one block the gz layer owns. *)
Definition mmv_call : Prop :=
  forall (O : list (ptr * Z)) (Dst Src n : Z) (dst src : list Z) (Kx : list (Z * Z)),
  0 <= n < 2 ^ 32 -> zlen dst = n -> zlen src = n -> Dst + n <= Src \/ Src + n <= Dst ->
  (exists p k, In (p, k) O /\ addr p <= Dst /\ Dst + n <= addr p + k) ->
  disj_all [(Dst, Dst + n)] Kx ->
  call MEMMOVE_PC mmv_stk O (gret gops tt) [] Kx (fun _ => O)
    (fun _ _ m _ a0 a1 a2 _ _ _ _ _ =>
       u8arr segs m Dst (gz_bytes dst) /\ bytes_at segs m Src (gz_bytes src)
       /\ a0 = wz Dst /\ a1 = wz Src /\ a2 = wz n)
    (fun _ _ m' a0' => a0' = wz Dst /\ u8arr segs m' Dst (gz_bytes src)).

(** gz_zero, as pc-deflate's [gz_zero_stmt] reads with batch E (E3's premises, E5's position) and batch F (F6's
    size and pending input, and no failure once the size is set: port-large's 21:33Z ask).  Unused since batch F
    landed (57ac0b8caf): PGzVprintf takes [GzContracts.gz_zero_stmt] itself. *)
(* zlib 1.4 (               2026-11-06, the gz_zero_stmt edit of          ; this copy is unused): no len, works off
   [g_skip g], skip cleared on success. *)
Definition gz_zero_c3 : Prop :=
  forall (g : G) (file : Z),
  0 < g_skip g < 2 ^ 63 -> g_mode g = GZ_WRITE -> x_pos (g_x g) + g_skip g <= POS_MAX -> fresh_ok g -> msg_ok g ->
  out_ok g -> src_ok g -> room_ok g ->
  contract FGz_zero (Some g) (gz_zero gops gfuel g) [] (fun r => Some (fst r))
    (fun _ s m _ a0 _ _ _ _ _ _ _ => at_file' (Some g) file s m a0 /\ wr_ok s (g_fd g))
    (fun r s' m' a0' => res_w' file r s' m' a0' /\ w_back g (fst r) /\ gz_used (fst r) <= gz_used g + g_skip g
                        /\ (snd r = 0 \/ snd r = -1) /\ g_direct (fst r) = g_direct g
                        /\ x_pos (g_x g) <= x_pos (g_x (fst r))
                        /\ (snd r = 0 -> x_pos (g_x (fst r)) = x_pos (g_x g) + g_skip g /\ g_skip (fst r) = 0)
                        /\ (g_size g <> 0 -> g_size (fst r) = g_size g)
                        /\ (snd r = 0 -> s_ain (g_strm (fst r)) = 0)
                        /\ (g_size g <> 0 -> snd r = 0)).

(** gz_comp, as pc-deflate's [gz_comp_stmt2] reads with batch F (F1: no failure once the buffers exist).  Unused
    since batch F landed: PGzVprintf takes [GzContracts.gz_comp_stmt2] itself. *)
Definition gz_comp_c3 : Prop :=
  forall (g : G) (file flush : Z),
  0 <= flush <= Z_BLOCK -> g_mode g = GZ_WRITE -> fresh_ok g -> msg_ok g -> out_ok g -> s_ain (g_strm g) < 2 ^ 31 ->
  contract FGz_comp (Some g) (gz_comp gops gfuel g flush) [] (fun r => Some (fst r))
    (fun _ s m sp a0 a1 _ _ _ _ _ _ =>
       at_file' (Some g) file s m a0 /\ a1 = gzw flush /\ wr_ok s (g_fd g) /\ user_src segs m sp file g)
    (fun r s' m' a0' => res_w' file r s' m' a0' /\ w_back g (fst r) /\ gz_used (fst r) = gz_used g
                        /\ (snd r = 0 \/ snd r = -1) /\ (g_size g <> 0 -> g_size (fst r) = g_size g)
                        /\ x_pos (g_x (fst r)) = x_pos (g_x g) /\ (snd r = 0 -> s_ain (g_strm (fst r)) = 0)
                        /\ g_direct (fst r) = g_direct g /\ (g_size g <> 0 -> snd r = 0)).

(* ------------------------------------------------------------------------- *)
(* c3: gzvprintf, gzprintf                                                   *)
(* ------------------------------------------------------------------------- *)

(** gzvprintf(file, format, va), in the API shape: the format static or at or above the va_list's area, the
    va_list's slots and strings in the caller's frame, the text at most 80 bytes, room for it in the position;
    [res_api] back. *)
Definition gzvprintf_stmt : Prop :=
  forall (f : option G) (file Fm VA : Z) (fmt : list Z) (args : list gz_arg) (slots : list word) (out : list Z),
  gvsnprintf gops fmt args = Some out -> vsn_shape fmt args -> zlen out <= SN_TEXT_MAX -> gz_room f SN_TEXT_MAX ->
  api_ok f ->
  contract FGzvprintf f (gzvprintf gops gfuel f fmt args) [] fst
    (fun _ s m sp a0 a1 a2 _ _ _ _ _ =>
       at_file' f file s m a0 /\ fmt_in segs m Fm VA fmt /\ a1 = wz Fm /\ a2 = wz VA
       /\ vargs segs m (bv_unsigned sp) VA slots args /\ wr_okf wr_ok s f)
    (fun r s' m' a0' => res_api' f SN_TEXT_MAX file r s' m' a0').

(** gzprintf(file, format, ...), in the API shape: the format static or in the caller's frame (at or above sp),
    the variadic arguments in a2..a7. *)
Definition gzprintf_stmt : Prop :=
  forall (f : option G) (file Fm : Z) (fmt : list Z) (args : list gz_arg) (out : list Z),
  gvsnprintf gops fmt args = Some out -> vsn_shape fmt args -> zlen out <= SN_TEXT_MAX -> gz_room f SN_TEXT_MAX ->
  api_ok f ->
  contract FGzprintf f (gzprintf gops gfuel f fmt args) [] fst
    (fun _ s m sp a0 a1 a2 a3 a4 a5 a6 a7 =>
       at_file' f file s m a0 /\ fmt_in segs m Fm (bv_unsigned sp) fmt /\ a1 = wz Fm
       /\ vargs_ok segs m (bv_unsigned sp) [a2; a3; a4; a5; a6; a7] args /\ wr_okf wr_ok s f)
    (fun r s' m' a0' => res_api' f SN_TEXT_MAX file r s' m' a0').

Definition c3_ok : Prop := gzvprintf_stmt /\ gzprintf_stmt.

End Printf.
