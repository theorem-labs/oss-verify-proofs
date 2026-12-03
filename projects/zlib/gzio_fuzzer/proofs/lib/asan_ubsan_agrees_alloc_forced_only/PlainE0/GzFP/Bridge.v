(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool Setoid.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
(* the port's copies first, so that the tree's modules (required below) own the short names *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Lib Require Cells Step Exec ITree.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Spec Require Monad FmtFp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzFP.P Require Layout F_fwritex F_printf_iface F_printf_snfp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import SFModel Arr ITree Nodes Decode Cells Step Exec.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.Spec Require Import PrintfModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.P Require Import Printf_lib.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import F_memset F_memcpy.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.P Require Import F_fwritex F_pop_arg F_printf_iface.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

Module GC := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Lib.Cells.
Module GSt := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Lib.Step.
Module GEx := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Lib.Exec.
Module GIT := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Lib.ITree.
Module GMo := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Spec.Monad.
Module GFm := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Spec.FmtFp.
Module GLa := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzFP.P.Layout.
Module GFw := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzFP.P.F_fwritex.
Module GPI := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzFP.P.F_printf_iface.
Module GSF := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzFP.P.F_printf_snfp.

(* ---- cells ---- *)
Definition c_to (c : GC.cell) : cell :=
  match c with GC.C8 v => C8 v | GC.C4 v => C4 v | GC.C2 v => C2 v | GC.C1 b => C1 b | GC.CB n bs => CB n bs end.
Definition c_of (c : cell) : GC.cell :=
  match c with C8 v => GC.C8 v | C4 v => GC.C4 v | C2 v => GC.C2 v | C1 b => GC.C1 b | CB n bs => GC.CB n bs end.

Lemma c_to_of : forall l, map c_to (map c_of l) = l.
Proof. induction l as [|c l IH]; [reflexivity|]. cbn [map]. rewrite IH. destruct c; reflexivity. Qed.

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

(* ---- the sink and the canary cells ---- *)
Lemma wfile_to : forall m Fp fl0 j1 j2 lbfw B content junk,
  GFw.wfile m Fp fl0 j1 j2 lbfw B content junk <-> wfile m Fp fl0 j1 j2 lbfw B content junk.
Proof. intros. unfold GFw.wfile, wfile. rewrite <- !rw_cells_to. reflexivity. Qed.

Lemma sink_to : forall Fp fl0 j1 j2 lbfw frest B TOP m o,
  GPI.SINK_sn Fp fl0 j1 j2 lbfw (map c_of frest) B TOP m o <-> SINK_sn Fp fl0 j1 j2 lbfw frest B TOP m o.
Proof.
  intros. unfold GPI.SINK_sn, SINK_sn.
  setoid_rewrite wfile_to. setoid_rewrite <- rw_cells_to. setoid_rewrite <- cells_size_to.
  rewrite c_to_of. reflexivity.
Qed.

Lemma ssp_to : forall m c, GLa.ssp_cells m c <-> ssp_cells m c.
Proof. intros. unfold GLa.ssp_cells, ssp_cells. rewrite <- !rw_cells_to. reflexivity. Qed.

(* ---- runs ---- *)
Lemma msteps_to : forall segs a b, GEx.msteps segs a b -> msteps segs a b.
Proof. intros segs a b H. induction H as [ms|ms ms1 ms2 S _ IH]; [apply msteps_refl|]. eapply msteps_cons; [exact S|exact IH]. Qed.

Lemma evt_to : forall segs (P Q : machine_state -> Prop) ms,
  GEx.evt segs P ms -> (forall ms', P ms' -> Q ms') -> evt segs Q ms.
Proof. intros segs P Q ms (ms' & S & HP) H. exists ms'. split; [apply msteps_to; exact S|apply H; exact HP]. Qed.

Lemma post_to : forall Fp fl0 j1 j2 lbfw frest B TOP ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F lo canary m
    r st ms,
  GPI.fpcall_post Fp B 80 (GPI.SINK_sn Fp fl0 j1 j2 lbfw (map c_of frest) B TOP)
    ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F lo canary m r st ms ->
  fpcall_post Fp B 80 (SINK_sn Fp fl0 j1 j2 lbfw frest B TOP)
    ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F lo canary m r st ms.
Proof.
  intros until ms.
  intros (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & Ft & fc' & m' &
          HMS & MU & WM & MI & FRM & REG & ST & SK & SSP).
  exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, Ft, fc', m'.
  split; [exact HMS|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact FRM|].
  split; [exact REG|]. split; [exact ST|]. split; [apply sink_to; exact SK|]. apply ssp_to; exact SSP.
Qed.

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

(* musl's fmt_fp output into the 80-byte vsnprintf buffer (libiec61850's OUTFP_sn over the tree's monad) *)
Definition OUTFP_snf (y w p fl t : Z) : M (list Z) Z :=
  o <- mget ;;
  match GFm.fmt_fp o y w p fl t with
  | Some (o1, r) => if zlength o1 <=? SN_CAP then (mput o1 ;;; mret r) else munr
  | None => munr
  end.

Theorem sn_fpcall_gz : forall Fp fl0 j1 j2 lbfw frest B TOP c, GSF.fpc_f c ->
  fpcall_stmt Fp B 80 (SINK_sn Fp fl0 j1 j2 lbfw frest B TOP) (TOPOK_sn TOP) OUTFP_snf c.
Proof.
  intros Fp fl0 j1 j2 lbfw frest B TOP c Hc.
  pose proof (GSF.sn_fpcall Fp fl0 j1 j2 lbfw (map c_of frest) B TOP c Hc) as G.
  destruct c as [[[[y w] p] fl] t].
  unfold fpcall_stmt. unfold GPI.fpcall_stmt in G.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st lo
         canary HS Hy Ha0 Ha3 Ha4 Ha5 Ha6 Ha7 Hw Hp Hfl Ht Hta ST LO GLO SPHI TQ SSP MI FRM D1 D2.
  specialize (G ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st
                lo canary (proj2 (sink_to _ _ _ _ _ _ _ _ _ _) HS) Hy Ha0 Ha3 Ha4 Ha5 Ha6 Ha7 Hw Hp Hfl Ht Hta ST LO GLO
                SPHI TQ (proj2 (ssp_to _ _) SSP) MI FRM D1 D2).
  unfold OUTFP_snf. apply implM_get_l.
  destruct (GFm.fmt_fp st y w p fl t) as [[o1 r]|] eqn:HM; [|apply implM_unr].
  unfold zlength, SN_CAP. destruct (Z.leb_spec0 (Z.of_nat (length o1)) 80) as [FIT|NOFIT]; [|apply implM_unr].
  apply implM_put_l. apply implM_ret.
  unfold GMo.implM in G. rewrite (GSF.OUTFP_sn_eq y w p fl t st o1 r HM FIT) in G.
  cbn [GIT.impl] in G.
  eapply evt_to; [exact G|]. intros ms' P. cbn [GIT.epost fst snd] in P. apply post_to. exact P.
Qed.
