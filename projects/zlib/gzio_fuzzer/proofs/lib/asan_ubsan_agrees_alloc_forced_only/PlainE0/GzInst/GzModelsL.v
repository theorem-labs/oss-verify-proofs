(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image Cells Step Arr Frame Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzStackTable.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt GzTop GzHalts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW Require DInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDP Require DP_Bridge.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDA Require Br_qzd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzI Require IInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzI Require ILight.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

(** The zlib states. *)
Definition GDS : Type := DInstance.dstate gptr.
Definition GIS : Type := gptr.

(** The allocator's model takes the ceiling (GzSt's [g_malloc] / [g_free] / [g_fresh]), so the zlib calls that
    allocate or free do too. *)
Section WithCeiling.
Context {CE__ : Ceiling}.
Definition gm_d_init2 : Z -> Z -> M GSt (GDS + Z) := DInstance.gd_init2_of g_malloc g_free g_fresh.
Definition gm_d_end : GDS -> M GSt Z := DInstance.gd_end_of g_free.
Definition gm_i_init2 : M GSt (GIS + Z) := IInstance.gi_init2_of g_malloc.
Definition gm_i_end : GIS -> M GSt Z := IInstance.gi_end_of g_free.
End WithCeiling.

(** inflate itself and inflateReset never run.  The ceiling argument is GzModels' (unused here). *)
Definition gm_i_inflate {CE__ : Ceiling} (i : GIS) (_ : list Z) (_ : Z)
    : M GSt (GIS * Z * list Z * Z * option (list Z)) :=
  mret (i, 0, [], Z_DATA_ERROR, None).
Definition gm_i_reset (i : GIS) : GIS := i.

(** deflate's other calls (DInstance, DP_Bridge). *)
Definition gm_d_deflate : GDS -> list Z -> Z -> Z -> GDS * Z * list Z * Z := DInstance.gd_deflate_of.
Definition gm_d_reset : GDS -> GDS := DInstance.gd_reset_of.
Definition gm_d_params : GDS -> Z -> Z -> Z -> GDS * list Z * Z := DP_Bridge.gd_params_of.

(** strerror's text is never read. *)
Definition gm_strerror (_ : Z) : list Z := [].

(** The stream relations, footprints and totals. *)
Definition gm_zrd : bool -> mem -> Z -> GDS -> Prop := DInstance.zrdf gaddr Br_qzd.dinvq.
Definition gm_zri : mem -> Z -> GIS -> Prop := ILight.zriL gaddr.
Definition gm_d_tin : GDS -> Z := DInstance.d_tin.
Definition gm_d_tout : GDS -> Z := DInstance.d_tout.
Definition gm_i_tin : GIS -> Z := IInstance.i_tin.
Definition gm_i_tout : GIS -> Z := IInstance.i_tout.
Definition gm_dblocks : GDS -> list (gptr * Z) := DInstance.dblocks.
Definition gm_iblocks : GIS -> list (gptr * Z) := IInstance.iblocks.

(** The inflate relation's two laws (ILight's, at [gaddr]). *)
Lemma gm_zriL_keep : forall m m' S i, gm_zri m S i ->
  keeps psegs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of gaddr (gm_iblocks i)) m m' -> gm_zri m' S i.
Proof. exact (ILight.zriL_keep gaddr). Qed.

Lemma gm_zriL_frame : forall W m m' S i, gm_zri m S i -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of gaddr (gm_iblocks i)) ->
  gm_zri m' S i.
Proof. exact (ILight.zriL_frame gaddr). Qed.

(** The leaf callees' stack budgets (GzH/GzStackTable's [cs] / [xs]): GzInst/GzModelsRS' 1.4 tables. *)
Definition gm_cs (c : gz_callee) : Z :=
  match c with
  | CDeflateInit2_ => 8448
  | CDeflate => 720
  | CDeflateReset => 64
  | CDeflateParams => 768
  | CDeflateEnd => 8256
  | CInflateEnd => 8256
  | COpen => 112
  | CClose => 32
  | CLseek => 16
  | CWrite => 16
  | CMalloc => 8192
  | CFree => 8192
  | CSnprintf => 8192
  | CStrlen => 64
  | CMemcpy => 64
  | CMemset => 64
  | CStrerror => 64
  | CErrno_location => 64
  end.

Definition gm_xs (x : gz_xcallee) : Z :=
  match x with
  | XRead => 16
  | XInflateInit2_ => 8320
  | XInflate => 9216           (* never called: gz_decomp stops at the end of input on the empty file *)
  | XInflateReset => 64
  | XVsnprintf => 8192
  | XMemmove => 64
  | XMemchr => 64
  | XFcntl => 256              (* zlib 1.4: gz_open calls fcntl (GzModelsRS' number) *)
  end.

(** The harness's stack bound at these budgets (GzHalts' GZSB). *)
Lemma gm_gzsb : gzio_gz_stack gm_cs gm_xs <= 4194304.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.

Section Inst.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.

(** GzTop's open record at the instance. *)
Definition gm_obligations : Prop :=
  gz_machine_obligations gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset gm_d_params gm_d_end gm_i_init2
    gm_i_inflate gm_i_reset gm_i_end gfuel gm_cs gm_xs gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin gm_i_tout
    gm_dblocks gm_iblocks.

End Inst.

Section Halts.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.

(** The issued row at the instance: GzHalts.gzio_halts_plain from [OBL] (each ceiling and run draw's
    [gm_obligations]), the model side's [HRUN] and the named initial-fs premise [NAME_OK] at these model
    functions; the stack bound is [gm_gzsb]. *)
Definition gzio_halts_plain_gm :=
  fun (OBL : forall (CE__ : Ceiling) (RN__ : RunRnd), gm_obligations vsnprintf gfuel) HRUN NAME_OK =>
    @gzio_halts_plain GDS GIS gm_strerror vsnprintf (@gm_d_init2) gm_d_deflate gm_d_reset gm_d_params (@gm_d_end)
      (@gm_i_init2) (@gm_i_inflate) gm_i_reset (@gm_i_end) gfuel gm_cs gm_xs gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin
      gm_i_tout gm_dblocks gm_iblocks OBL HRUN NAME_OK gm_gzsb.

End Halts.
