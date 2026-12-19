(** * GzInst.GzModelsRS — gzio's R1 plain instance (       , 2026-11-02; TL 23:13Z item 1).

    GzInst/GzModels' deflate / strerror / allocator side, with        's GzI/IRealS on the inflate side: the
    inflate state is [istate gptr], inflateInit2 / inflate / inflateReset / inflateEnd are IRealS's
    [gi_init2_of] / [gi_inflate_of] / [gi_reset_of] / [gi_end_of] over GzSt's allocator, and the stream relation is
    IInstRSi's [zriPI] (IRepS's [zriSP]).  The definitions on the deflate side are GzModels' own, restated here so
    that this file does not import GzModels (which still pulls in the old lineage, GzInst/GzTop and GzHalts).
    The env (genv for the plain row, genvW for the W record) is NOT fixed here: it stays the users' argument.

    What the users read off:
    - [gr_ops vsnprintf] : the gz_ops record (GzSt.gzops at these models);
    - [gr_gi_inflate] / [gr_gi_reset] / [gr_gi_end] / [gr_gret]: the GI_* hypotheses of GzI/IInflSpecP and
      GzI/IInstRSi, by reflexivity;
    - [gr_zri] / [gr_iblocks] / [gr_i_tin] / [gr_i_tout] and the deflate side's [gr_zrd] / [gr_dblocks] / totals;
    - the leaf budgets [gr_cs] / [gr_xs] (GzModels' numbers) and the stack bound [gr_gzsb].
      [gr_xs XInflate] = 9216 covers GzI/IInflSpecP's inflate_stack premises:
      1024 <= 9216 (the walk's frame) and 272 + gr_cs CMalloc = 8464 <= 9216 (updatewindow's zalloc). NEW. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzContracts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzStackTable.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require GzStrerrorW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzW Require DInstance.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzDP Require DP_Bridge.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzDA Require Br_qzd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require IRealS IInstRSi.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

(** The zlib states. *)
Definition GDS : Type := DInstance.dstate gptr.
Definition GISR : Type := IRealS.istate gptr.

(** The calls that allocate or free take the ceiling (GzSt's [g_malloc] / [g_free] / [g_fresh]). *)
Section WithCeiling.
Context {CE__ : Ceiling}.
Definition gr_d_init2 : Z -> Z -> M GSt (GDS + Z) := DInstance.gd_init2_of g_malloc g_free g_fresh.
Definition gr_d_end : GDS -> M GSt Z := DInstance.gd_end_of g_free.
Definition gr_i_init2 : M GSt (GISR + Z) := IRealS.gi_init2_of g_malloc g_fresh.
Definition gr_i_inflate (i : GISR) (inb : list Z) (ao : Z) : M GSt (GISR * Z * list Z * Z * option (list Z)) :=
  IRealS.gi_inflate_of g_malloc g_fresh i inb ao.
Definition gr_i_end : GISR -> M GSt Z := IRealS.gi_end_of g_free.
End WithCeiling.

(** deflate's other calls (DInstance, DP_Bridge), as in GzModels. *)
Definition gr_d_deflate : GDS -> list Z -> Z -> Z -> GDS * Z * list Z * Z := DInstance.gd_deflate_of.
Definition gr_d_reset : GDS -> GDS := DInstance.gd_reset_of.
Definition gr_d_params : GDS -> Z -> Z -> Z -> GDS * list Z * Z := DP_Bridge.gd_params_of.

(** inflateReset: IRealS's. *)
Definition gr_i_reset : GISR -> GISR := IRealS.gi_reset_of.

(** strerror's text, as in GzModels. *)
Definition gr_strerror (_ : Z) : list Z := [].

(** The stream relations, footprints and totals. *)
Definition gr_zrd : bool -> mem -> Z -> GDS -> Prop := DInstance.zrdf gaddr Br_qzd.dinvq.
Definition gr_zri : mem -> Z -> GISR -> Prop := IInstRSi.zriPI gaddr.
Definition gr_d_tin : GDS -> Z := DInstance.d_tin.
Definition gr_d_tout : GDS -> Z := DInstance.d_tout.
Definition gr_i_tin : GISR -> Z := IRealS.i_tin.
Definition gr_i_tout : GISR -> Z := IRealS.i_tout.
Definition gr_dblocks : GDS -> list (gptr * Z) := DInstance.dblocks.
Definition gr_iblocks : GISR -> list (gptr * Z) := IRealS.iblocks.

(** The gz_ops record at these models. *)
Section Ops.
Context {CE__ : Ceiling}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).

Definition gr_ops : gz_ops (M GSt) gptr GDS GISR :=
  gzops gr_strerror vsnprintf gr_d_init2 gr_d_deflate gr_d_reset gr_d_params gr_d_end gr_i_init2 gr_i_inflate
    gr_i_reset gr_i_end.

(** GzI/IInflSpecP's GI_INFLATE and GzI/IInstRSi's gret_mret / GI_RESET / GI_END at [gr_ops]. *)
Lemma gr_gi_inflate : forall i inb ao,
  gi_inflate gr_ops i inb ao = IRealS.gi_inflate_of (gmalloc gr_ops) (gfresh gr_ops) i inb ao.
Proof. reflexivity. Qed.

Lemma gr_gi_reset : forall i, gi_reset gr_ops i = IRealS.gi_reset_of i.
Proof. reflexivity. Qed.

Lemma gr_gi_end : forall i, gi_end gr_ops i = IRealS.gi_end_of (gfree gr_ops) i.
Proof. reflexivity. Qed.

Lemma gr_gi_init2 : gi_init2 gr_ops = IRealS.gi_init2_of (gmalloc gr_ops) (gfresh gr_ops).
Proof. reflexivity. Qed.

Lemma gr_gret : forall (A : Type) (a : A), gret gr_ops a = mret a.
Proof. reflexivity. Qed.

End Ops.

(** The same models over GzStW's record (row 1's reads of a nonempty file; the W record,    , W6). strerror is
           's [GzStrerrorW.gm_strerrorW] here (musl's table, which GzBridgesSW's [br_strerrorW] proves), not
    GzModels' empty text (   , 2026-11-03). *)
Section OpsW.
Context {CE__ : Ceiling}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).

Definition gr_opsW : gz_ops (M GSt) gptr GDS GISR :=
  gzopsW GzStrerrorW.gm_strerrorW vsnprintf gr_d_init2 gr_d_deflate gr_d_reset gr_d_params gr_d_end gr_i_init2
    gr_i_inflate gr_i_reset gr_i_end.

Lemma gr_gi_inflateW : forall i inb ao,
  gi_inflate gr_opsW i inb ao = IRealS.gi_inflate_of (gmalloc gr_opsW) (gfresh gr_opsW) i inb ao.
Proof. reflexivity. Qed.

Lemma gr_gi_resetW : forall i, gi_reset gr_opsW i = IRealS.gi_reset_of i.
Proof. reflexivity. Qed.

Lemma gr_gi_endW : forall i, gi_end gr_opsW i = IRealS.gi_end_of (gfree gr_opsW) i.
Proof. reflexivity. Qed.

Lemma gr_gi_init2W : gi_init2 gr_opsW = IRealS.gi_init2_of (gmalloc gr_opsW) (gfresh gr_opsW).
Proof. reflexivity. Qed.

Lemma gr_gretW : forall (A : Type) (a : A), gret gr_opsW a = mret a.
Proof. reflexivity. Qed.

End OpsW.

(** The leaf callees' stack budgets: GzModels' gm_cs / gm_xs, number for number. *)
Definition gr_cs (c : gz_callee) : Z :=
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

Definition gr_xs (x : gz_xcallee) : Z :=
  match x with
  | XRead => 16
  | XInflateInit2_ => 8320
  | XInflate => 9216           (* GzI/IInflSpecP: >= 1024 and >= 272 + gr_cs CMalloc = 8464 *)
  | XInflateReset => 64
  | XVsnprintf => 8192
  | XMemmove => 64
  | XMemchr => 64
  (* 1.4 (        2026-11-07, r77's GzStackTable added XFcntl: 1.4's gz_open calls fcntl): musl's fcntl pushes 96
     bytes and calls __syscall_cp / __syscall_ret below it; 256 is the budget its leaf contract will meet *)
  | XFcntl => 256
  end.

(** inflate's budget meets GzI/IInflSpecP's two stack premises (STK_F, STK_M). *)
Lemma gr_inflate_stack : 1024 <= gr_xs XInflate /\ 272 + gr_cs CMalloc <= gr_xs XInflate.
Proof. cbn. lia. Qed.

(** The harness's stack bound at these budgets (GzModels' gm_gzsb). *)
Lemma gr_gzsb : gzio_gz_stack gr_cs gr_xs <= 4194304.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
