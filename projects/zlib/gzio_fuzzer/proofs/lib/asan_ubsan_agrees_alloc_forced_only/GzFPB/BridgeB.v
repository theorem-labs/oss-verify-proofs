(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/F_printf_iface.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed; 103 of its 139 lines of code are new or changed and 341 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/GzFPB/BridgeB.v of this fuzz target, with its module paths changed. *)
                                                  
From Stdlib Require Import ZArith NArith List Lia Bool Setoid.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
(* the port's copies first, so that the tree's modules (required below) own the short names *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Lib Require Cells Step Exec ITree.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPA.Lib Require Fcsr0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Spec Require Prelim Monad FmtFp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPA.P Require F_printf_snfp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPB.A Require FX_Layout F_fwritex F_achk F_fpA_kit I_memcpyw I_memsetw
  I_strnlenw R_m2s R_isPoisoned F_ifrexpl F_printf_iface F_printf_snfp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import SFModel Arr ITree Nodes Decode Cells Step Exec.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require FP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Monad PrintfModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import FX_lib F_memset F_memcpy F_fwritex F_pop_arg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import R_m2s F_achk I_memcpyw I_memsetw I_strnlenw F_printf_iface.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

Module GC := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Lib.Cells.
Module GSt := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Lib.Step.
Module GEx := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Lib.Exec.
Module GIT := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Lib.ITree.
Module GFc := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPA.Lib.Fcsr0.
Module GPr := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Spec.Prelim.
Module GMo := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Spec.Monad.
Module GFm := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Spec.FmtFp.
Module GPS := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPA.P.F_printf_snfp.
Module GLa := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPB.A.FX_Layout.
Module GFw := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPB.A.F_fwritex.
Module GAc := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPB.A.F_achk.
Module GKit := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPB.A.F_fpA_kit.
Module GI1 := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPB.A.I_memcpyw.
Module GI2 := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPB.A.I_memsetw.
Module GI3 := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPB.A.I_strnlenw.
Module GRm := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPB.A.R_m2s.
Module GRp := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPB.A.R_isPoisoned.
Module GIx := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPB.A.F_ifrexpl.
Module GPI := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPB.A.F_printf_iface.
Module GSF := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPB.A.F_printf_snfp.
Module PFP := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.FP.

(* ---- the statement: compress-A's fpcall_stmt plus libiec's per-call premises and the real frm0 ---- *)
Section SinkA.
  Context {St : Type}.
  Variables (Fp B BS : Z).
  Variable SINK : mem -> St -> Prop.
  Variable TOPOK : Z -> Prop.
  Variable OUTFP : Z -> Z -> Z -> Z -> Z -> M St Z.

  Definition fpcall_post_gz (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
      (lo : Z) (canary : word) (m : mem) : Z -> St -> machine_state -> Prop :=
    fun r st' ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Ft : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               Ft (ret_pc ra) fc' None m' (seg_rom bsegs)
      /\ munch ((lo, bv_unsigned sp) :: SR Fp B BS) m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ PFP.frm0 fc'
      /\ (forall k : reg, bv_unsigned k <> 10 -> reg_get Ft k = reg_get F k)
      /\ stk bsegs m' lo (bv_unsigned sp)
      /\ SINK m' st'
      /\ ssp_cells m' canary.

  Definition fpcall_stmt_gz (me : mem) (c : Z * Z * Z * Z * Z) : Prop :=
    let '(y, w, p, fl, t) := c in
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : St) (lo : Z) (canary : word),
      SINK m st ->
      y = bv_unsigned a1 + 2^64 * bv_unsigned a2 ->
      a0 = Z_to_bv 64 Fp -> a3 = Z_to_bv 64 w -> a4 = Z_to_bv 64 p -> a5 = Z_to_bv 64 fl -> a6 = Z_to_bv 64 t ->
      bv_unsigned a7 <> 5 ->
      (-2^31 <= w <= 1) -> (-2^31 <= p < 2^20) -> (0 <= fl < 2^32) -> (0 <= t < 256) -> Z.lor t 32 <> 97 ->
      stk bsegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - FMT_FP_DEPTH) -> (GLOBALS_TOP <= lo) ->
      (bv_unsigned sp < 2^63) -> TOPOK (bv_unsigned sp) ->
      ssp_cells m canary ->
      mem_inv bsegs m -> PFP.frm0 fc ->
      (Fp + 232 <= lo \/ bv_unsigned sp <= Fp) -> (B + BS <= lo \/ bv_unsigned sp <= B) ->
      (kHighShadowEnd + 8 <= lo) -> ictx m -> (forall p n, lo <= p -> p + n <= bv_unsigned sp -> chkr m p n) ->
      chkr m B BS ->
      (forall p n, chkr me p n -> chkr m p n) ->
      (forall a cs, ro_cells bsegs me a cs -> a + Z.of_nat (cells_size cs) <= SFILE_LO -> ro_cells bsegs m a cs) ->
      implM bsegs (OUTFP y w p fl t) st
            (fpcall_post_gz ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F lo canary m)
            (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 0xbf500) fc None m (seg_rom bsegs)).
End SinkA.

(* the formatter's facts about the entry memory: its read-only strings ("-0X+0X 0X-0x+0x 0x", ".", "inf", "INF",
   "NAN", "nan") are checkable, and the GOT cell of REAL(frexpl) holds frexpl's entry *)
Definition rod_chk_fp_gz (m : mem) : Prop :=
  chkr m GKit.FP_PFX_A 18 /\ chkr m GKit.FP_DOT_A 1 /\ chkr m GKit.FP_inf_A 3 /\ chkr m GKit.FP_INF_A 3
  /\ chkr m GKit.FP_NAN_A 3 /\ chkr m GKit.FP_nan_A 3.
Definition frx_cell_gz (m : mem) : Prop := ro_cells bsegs m 0xca7a8 [C8 (Z_to_bv 64 0xba714)].

(* ---- cells ---- *)
Definition c_to (c : GC.cell) : cell :=
  match c with GC.C8 v => C8 v | GC.C4 v => C4 v | GC.C2 v => C2 v | GC.C1 b => C1 b | GC.CB n bs => CB n bs end.
Definition c_of (c : cell) : GC.cell :=
  match c with C8 v => GC.C8 v | C4 v => GC.C4 v | C2 v => GC.C2 v | C1 b => GC.C1 b | CB n bs => GC.CB n bs end.


Lemma cells_size_to : forall cs, cells_size (map c_to cs) = GC.cells_size cs.
Proof. induction cs as [|c cs IH]; [reflexivity|]. cbn [map cells_size GC.cells_size]. rewrite IH. destruct c; reflexivity. Qed.

Lemma cells_bytes_to : forall cs, cells_bytes (map c_to cs) = GC.cells_bytes cs.
Proof. induction cs as [|c cs IH]; [reflexivity|]. cbn [map cells_bytes GC.cells_bytes]. rewrite IH. destruct c; reflexivity. Qed.

Lemma cells_wf_to : forall cs, cells_wf (map c_to cs) <-> GC.cells_wf cs.
Proof. induction cs as [|c cs IH]; [reflexivity|]. cbn [map cells_wf GC.cells_wf]. rewrite IH. destruct c; reflexivity. Qed.

Lemma rw_cells_to : forall segs m A cs, rw_cells segs m A (map c_to cs) <-> GSt.rw_cells segs m A cs.
Proof.
  intros. unfold rw_cells, GSt.rw_cells, cells_at, GC.cells_at.
  rewrite cells_wf_to, cells_bytes_to, cells_size_to. reflexivity.
Qed.

Lemma ro_cells_to : forall segs m A cs, ro_cells segs m A (map c_to cs) <-> GSt.ro_cells segs m A cs.
Proof.
  intros. unfold ro_cells, GSt.ro_cells, cells_at, GC.cells_at.
  rewrite cells_wf_to, cells_bytes_to, ?cells_size_to. reflexivity.
Qed.

(* ---- the ASan context ---- *)
Lemma chkr_to : forall m p n, chkr m p n <-> GAc.chkr m p n.
Proof. intros. unfold chkr, GAc.chkr. setoid_rewrite <- ro_cells_to. cbn [map c_to]. reflexivity. Qed.

Lemma ictx_to : forall m, ictx m <-> GAc.ictx m.
Proof.
  intros. unfold ictx, GAc.ictx, icells, GI1.icells, icells_ms, GI2.icells_ms, icells_sn, GI3.icells_sn,
    m2s_cells, GRm.m2s_cells.
  rewrite <- !ro_cells_to, <- !rw_cells_to. cbn [map c_to]. reflexivity.
Qed.

Lemma rod_to : forall m, rod_chk_fp_gz m -> GKit.rod_chk_fp m.
Proof. intros m (R1 & R2 & R3 & R4 & R5 & R6). unfold GKit.rod_chk_fp. rewrite <- !chkr_to. tauto. Qed.

Lemma frx_to : forall m, frx_cell_gz m -> GKit.frx_cell m.
Proof. intros m H. unfold GKit.frx_cell. apply ro_cells_to. exact H. Qed.

(* ---- the sink and the canary cells ---- *)


Lemma ssp_to : forall m c, GLa.ssp_cells m c <-> ssp_cells m c.
Proof. intros. unfold GLa.ssp_cells, ssp_cells. rewrite <- !ro_cells_to. reflexivity. Qed.

(* ---- runs ---- *)
Lemma msteps_to : forall segs a b, GEx.msteps segs a b -> msteps segs a b.
Proof. intros segs a b H. induction H as [ms|ms ms1 ms2 S _ IH]; [apply msteps_refl|]. eapply msteps_cons; [exact S|exact IH]. Qed.

Lemma evt_to : forall segs (P Q : machine_state -> Prop) ms,
  GEx.evt segs P ms -> (forall ms', P ms' -> Q ms') -> evt segs Q ms.
Proof. intros segs P Q ms (ms' & S & HP) H. exists ms'. split; [apply msteps_to; exact S|apply H; exact HP]. Qed.


(* ---- the formatter output and the statement ---- *)
Section GetPut.
  Variable segs : list Segment.
  Context {St : Type}.
  Lemma implM_get_l : forall {B} (k : St -> M St B) s Q ms,
    implM segs (k s) s Q ms -> implM segs (mbind mget k) s Q ms.
  Proof. intros. exact H. Qed.
  Lemma implM_put_l : forall {B} (s' : St) (k : unit -> M St B) s Q ms,
    implM segs (k tt) s' Q ms -> implM segs (mbind (mput s') k) s Q ms.
  Proof. intros. exact H. Qed.
End GetPut.

(* GzFPA's OUTFP_sn at a state where the formatter fits the buffer is a Ret *)

(* musl's fmt_fp output into the 80-byte vsnprintf buffer (libiec61850's OUTFP_sn over the tree's monad) *)
Definition OUTFP_snfA (y w p fl t : Z) : M (list Z) Z :=
  o <- mget ;;
  match GFm.fmt_fp o y w p fl t with
  | Some (o1, r) => if zlength o1 <=? SN_CAP then (mput o1 ;;; mret r) else munr
  | None => munr
  end.

