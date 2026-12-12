(*          ZL2W/RtR1PGenB.v from           's ZL2W/RtR1PGen.v (                             ), A -> B names *)
(** * ZL2W.RtR1PGenB (unit-d,           ; for               's ZL2W/RtMSpecAR1D,           s3). NEW.
    ZL2W/RtPlainR1PB's prog_free walk at ANY allocator [al] whose four calls issue only memory requests (RtPairMem's
    [mtree]), at any read stage: the whole program [rt_whole_g al cu u2win stage fuel argv] issues only PIO nodes
    ([gm_rt_whole_g]), so it is prog_free from every INVF model ([gm_rt_whole_prog_free]). At [alP] this is
    RtPlainR1P's own walk; at the ASan allocator it is               's direct prog_free. *)

Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.SliaPin.S_W5P_P_Z_infl_defs.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Decode Ceiling NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Prog Driver.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop plain_halts.ZL2.RtMProg asan_ubsan_agrees.ZL2.RtMSpec asan_ubsan_agrees.ZL2.RtPairSim asan_ubsan_agrees.ZL2.RtPairA asan_ubsan_agrees.ZL2.RtPairMem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_ubsan_agrees.ZL2W.RtExit02 asan_agrees.ZL2W.RtR1PG.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Target_rt.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Target.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.ZTarget.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtExit02I.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainR1PB.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.SliaPin.S_W5P_P_Z_infl_defs.slia_W5P_P_Z_infl_defs. (* slia pin (        applier): winner W5P/P/Z_infl_defs.v *)
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

(* kitfix4 alias stage: Module DR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt expanded *)
(* kitfix4 alias stage: Module TR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Target_rt expanded *)
(* kitfix4 alias stage: Module TG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Target expanded *)
(* kitfix4 alias stage: Module ZT := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.ZTarget expanded *)
(* kitfix4 alias stage: Module IJ := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJA expanded *)
(* kitfix4 alias stage: Module E2I := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtExit02I expanded *)
(* kitfix4 alias stage: Module R1 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainR1PB expanded *)

Local Opaque OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.READ_FUEL WV_FUEL.
Local Notation PIO := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainR1PB.PIO.
Local Notation St := Prog.PState.

Create HintDb mokgdb.
#[local] Hint Constants Opaque : mokgdb.
#[local] Hint Resolve OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainR1PB.pmok_stdio_writev OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainR1PB.pmok_rd_so OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainR1PB.pmok_upd_so OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainR1PB.pmok_stdout_stdio_write
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainR1PB.pmok_stdout_writefn OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainR1PB.pmok_stdout_towrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainR1PB.pmok_stdout_fwritex OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainR1PB.pmok_out_pieces OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainR1PB.pmok_stdout_vprintf
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainR1PB.pmok_stdout_exit_flush OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainR1PB.pmok_stderr_pieces OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainR1PB.pmok_stderr_fprintf OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainR1PB.pmok_stderr_fwrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainR1PB.pmok_s_diag
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainR1PB.pmok_io_diag : mokgdb.

Ltac gmokstep :=
  first
  [ progress (cbv beta iota zeta)
  | match goal with
    | |- mok _ _ (mloop _ _ _) => apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtExit02I.mok_loopT PIO); intros ?
    | |- mok _ _ (mbind _ _) => apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtExit02I.mok_bindT PIO); [| intros ?]
    | |- mok _ _ (mret _) => solve [apply (mok_ret PIO); first [exact I| reflexivity| lia]]
    | |- mok _ _ munr => apply (mok_unr PIO)
    | |- mok _ _ mget => apply (mok_get PIO); intros; exact I
    | |- mok _ _ (mupd _) => apply (mok_upd PIO); exact I
    | |- mok _ _ (mput _) => apply (mok_put PIO); exact I
    | |- mok _ _ (mpick _) => apply (mok_pick PIO); intros; exact I
    | |- mok _ _ (msys _ _) =>
        apply (mok_sys PIO); [first [exact I| assumption| (cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainR1PB.PIO]; assumption)]| intros; exact I]
    end
  | solve [eauto 3 with mokgdb]
  | match goal with |- context [match ?x with _ => _ end] => destruct x end ].
Ltac gmokt := repeat gmokstep.

(** ** 1. The driver's main at any read stage (RtPlainR1P's Section Main, the stage a variable) *)
Section MainG.
Context {ptr : Type}.
Variable stage : Z.
Variable drv_malloc : Z -> @M St (option ptr).
Variable drv_free : ptr -> @M St unit.
Variable alloc_init : Z -> @M St unit.
Variable run : Z -> list Z -> @M St Z.
Variable alloc_count : @M St Z.
Hypothesis Hm : forall n, mok PIO (fun _ => True) (drv_malloc n).
Hypothesis Hf : forall p, mok PIO (fun _ => True) (drv_free p).
Hypothesis Hi : forall b, mok PIO (fun _ => True) (alloc_init b).
Hypothesis Hr : forall c p, mok PIO (fun r => r = 0 \/ r = 2) (run c p).
Hypothesis Hc : mok PIO (fun n => n = 0) alloc_count.
#[local] Hint Resolve Hm Hf Hi : mokgdb.

Lemma gm_read_all : forall path, mok PIO (fun _ => True) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.read_all OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.io drv_malloc drv_free stage path).
Proof.
  intros path. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.read_all.
  apply (mok_bind PIO _ _ (fun a => match a with SVal v => FDOK v | SErr _ => True end)).
  { apply (mok_sys PIO); [exact I|]. intros rsp a Ha. destruct a as [e|v]; [exact I| exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainR1PB.dec_open_fdok rsp v Ha)]. }
  intros [e|fd] Hfd; cbv beta iota.
  - gmokt.
  - gmokt; try unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.read_loop_body; gmokt.
Qed.
#[local] Hint Resolve gm_read_all : mokgdb.

Local Ltac dif := cbv beta iota zeta; match goal with |- mok _ _ (if ?b then _ else _) => destruct b end.

Lemma gm_main : forall argv,
  mok PIO (fun r => r = 0 \/ r = 2) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.main_model OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.io drv_malloc drv_free stage alloc_init run alloc_count argv).
Proof.
  intros argv. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.main_model. dif.
  { apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtExit02I.mok_bindT PIO); [apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainR1PB.pmok_io_diag|]. intros _. apply (mok_ret PIO). lia. }
  apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtExit02I.mok_bindT PIO); [apply gm_read_all|]. intros [|buf content]; cbv beta iota zeta.
  { apply (mok_ret PIO). lia. }
  dif.
  { apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtExit02I.mok_bindT PIO); [apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainR1PB.pmok_io_diag|]. intros _. apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtExit02I.mok_bindT PIO); [apply Hf|]. intros _.
    apply (mok_ret PIO). lia. }
  dif.
  { apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtExit02I.mok_bindT PIO); [apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainR1PB.pmok_io_diag|]. intros _. apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtExit02I.mok_bindT PIO); [apply Hf|]. intros _.
    apply (mok_ret PIO). lia. }
  apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtExit02I.mok_bindT PIO); [apply Hi|]. intros _. cbv beta.
  apply (mok_bind PIO _ _ (fun r => r = 0 \/ r = 2)); [apply Hr|]. intros status Hs. cbv beta.
  apply (mok_bind PIO _ _ (fun r => r = 0 \/ r = 2)).
  { dif.
    - apply (mok_bind PIO _ _ (fun n => n = 0)); [exact Hc|]. intros n ->. apply (mok_ret PIO).
      vm_compute. left. reflexivity.
    - apply (mok_ret PIO). exact Hs. }
  intros st' Hst. cbv beta. apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtExit02I.mok_bindT PIO); [apply Hf|]. intros _. apply (mok_ret PIO). exact Hst.
Qed.
End MainG.

(** ** 2. Any allocator of memory requests *)
Section Gen.
Context {CE__ : Ceiling}.
Variable al : rt_alloc.
Hypothesis Hdm : forall n, mtree (al_dm al n).
Hypothesis Hdf : forall p, mtree (al_df al p).
Hypothesis Hgm : forall n, mtree (al_gm al n).
Hypothesis Hgf : forall p, mtree (al_gf al p).

Lemma gm_dm : forall n, mok PIO (fun _ => True) (al_dm al n).
Proof. intros n. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainR1PB.mok_mtreeP _ (Hdm n)). Qed.
Lemma gm_df : forall p, mok PIO (fun _ => True) (al_df al p).
Proof. intros p. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainR1PB.mok_mtreeP _ (Hdf p)). Qed.
Lemma gm_gm : forall n, mok PIO (fun _ => True) (al_gm al n).
Proof. intros n. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainR1PB.mok_mtreeP _ (Hgm n)). Qed.
Lemma gm_gf : forall p, mok PIO (fun _ => True) (al_gf al p).
Proof. intros p. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainR1PB.mok_mtreeP _ (Hgf p)). Qed.
#[local] Hint Resolve gm_dm gm_df gm_gm gm_gf : mokgdb.

Lemma gm_zalloc_g : forall n, mok PIO (fun _ => True) (zalloc_g al n).
Proof. intros. unfold zalloc_g. gmokt. Qed.
#[local] Hint Resolve gm_zalloc_g : mokgdb.
Lemma gm_zcalloc_g : forall n, mok PIO (fun _ => True) (zcalloc_g al n).
Proof. intros. unfold zcalloc_g. gmokt. Qed.
#[local] Hint Resolve gm_zcalloc_g : mokgdb.
Lemma gm_try_free_g : forall p, mok PIO (fun _ => True) (try_free_g al p).
Proof. intros. unfold try_free_g. gmokt. Qed.
#[local] Hint Resolve gm_try_free_g : mokgdb.
Lemma gm_dalloc_g : forall wb ml, mok PIO (fun _ => True) (dalloc_g al wb ml).
Proof. intros. unfold dalloc_g. gmokt. Qed.
#[local] Hint Resolve gm_dalloc_g : mokgdb.
Lemma gm_dfree_g : forall b, mok PIO (fun _ => True) (dfree_g al b).
Proof. intros. unfold dfree_g. gmokt. Qed.
#[local] Hint Resolve gm_dfree_g : mokgdb.

Section Zc.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Local Notation zc := (rzc_g al cu u2win).

Lemma gm_dinit : forall a b c d, mok PIO (fun _ => True) (zc_dinit zc a b c d).
Proof. intros. unfold rzc_g. cbn [zc_dinit]. gmokt. Qed.
Lemma gm_dcall : forall d i r f, mok PIO (fun _ => True) (zc_dcall zc d i r f).
Proof. intros. unfold rzc_g. cbn [zc_dcall]. gmokt. Qed.
Lemma gm_dend : forall d, mok PIO (fun _ => True) (zc_dend zc d).
Proof. intros. unfold rzc_g. cbn [zc_dend]. gmokt. Qed.
Lemma gm_iinit : forall w, mok PIO (fun _ => True) (zc_iinit zc w).
Proof. intros. unfold rzc_g. cbn [zc_iinit]. gmokt. Qed.
Lemma gm_icall : forall i inb ao fl, mok PIO (fun _ => True) (zc_icall zc i inb ao fl).
Proof. intros. unfold rzc_g. cbn [zc_icall]. gmokt. Qed.
Lemma gm_iend : forall i, mok PIO (fun _ => True) (zc_iend zc i).
Proof. intros. unfold rzc_g. cbn [zc_iend]. gmokt. Qed.
Lemma gm_compress2 : forall s r l, mok PIO (fun _ => True) (zc_compress2 zc s r l).
Proof. intros. unfold rzc_g. cbn [zc_compress2]. gmokt. Qed.
Lemma gm_uncompress2 : forall s r, mok PIO (fun _ => True) (zc_uncompress2 zc s r).
Proof. intros. unfold rzc_g. cbn [zc_uncompress2]. gmokt. Qed.

Theorem gm_rt_prog_g : forall fuel d, mok PIO (fun r => r = 0) (rt_prog_g al cu u2win fuel d).
Proof.
  intros fuel d. unfold rt_prog_g.
  apply (OKF_rt_fuzz_one (reff_g al) zc (fun A Q m => mok PIO Q m)).
  - intros A Q a H. exact (mok_ret PIO Q a H).
  - intros A B m f Q1 Q2 H1 H2. exact (mok_bind PIO m f Q1 Q2 H1 H2).
  - intros A Q. exact (mok_unr PIO Q).
  - intros A Q. exact (mok_unr PIO Q).
  - exact gm_gm.
  - exact gm_gf.
  - exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainR1PB.pmok_s_open.
  - exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainR1PB.pmok_s_read.
  - exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainR1PB.pmok_s_close.
  - exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainR1PB.pmok_s_fstat.
  - exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainR1PB.pmok_s_getcwd.
  - exact gm_dinit.
  - exact gm_dcall.
  - exact gm_dend.
  - exact gm_iinit.
  - exact gm_icall.
  - exact gm_iend.
  - exact gm_compress2.
  - exact gm_uncompress2.
Qed.
End Zc.

Section Run.
Variable fz : list Z -> @M St Z.
Hypothesis Hfz : forall d, mok PIO (fun r => r = 0) (fz d).
Local Notation ops := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Target.ops (al_dm al) (al_df al) Prog.ps_so Prog.set_so_ps).

Lemma gm_run_calls : forall d n rc, rc = 0 -> mok PIO (fun r => r = 0) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Target_rt.run_calls_g ops fz d n rc).
Proof.
  intros d n. induction n as [|n IH]; intros rc Hrc; cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Target_rt.run_calls_g].
  - cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Target.ops OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.ZTarget.ret]. apply (mok_ret PIO). exact Hrc.
  - cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Target.ops OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.ZTarget.ret OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.ZTarget.bind OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.ZTarget.out_stdout].
    apply (mok_bind PIO _ _ (fun r => r = 0)); [apply Hfz|]. intros rc' Hrc'.
    apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtExit02I.mok_bindT PIO); [apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainR1PB.pmok_stdout_vprintf|]. intros _. apply IH. exact Hrc'.
Qed.

Lemma gm_target_run : forall cfg payload, mok PIO (fun r => r = 0 \/ r = 2) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Target_rt.target_run_g ops fz payload [cfg]).
Proof.
  intros cfg payload. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Target_rt.target_run_g. cbv zeta.
  cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Target.ops OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.ZTarget.ret OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.ZTarget.bind OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.ZTarget.lib_malloc OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.ZTarget.lib_free].
  apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtExit02I.mok_bindT PIO).
  { destruct (zlength payload =? 0); [apply (mok_ret PIO); exact I|].
    apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtExit02I.mok_bindT PIO); [apply gm_dm|]. intros r. apply (mok_ret PIO). exact I. }
  intros [owned|]; cbv beta iota.
  - apply (mok_bind PIO _ _ (fun r => r = 0)); [apply gm_run_calls; reflexivity|]. intros rc ->. cbv beta.
    apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtExit02I.mok_bindT PIO).
    + destruct owned as [q|]; cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Target.lib_free_opt OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Target.ops OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.ZTarget.lib_free]; [apply gm_df| apply (mok_ret PIO); exact I].
    + intros _. apply (mok_ret PIO). left. reflexivity.
  - apply (mok_ret PIO). right. reflexivity.
Qed.
End Run.

(** the whole program at [al]: every node is a PIO node *)
Theorem gm_rt_whole_g : forall cu u2win stage fuel argv,
  mok PIO (fun _ => True) (rt_whole_g al cu u2win stage fuel argv).
Proof using al Hdm Hdf Hgm Hgf.
  intros cu u2win stage fuel argv. unfold rt_whole_g, rt_main_g.
  apply (mok_bind PIO _ _ (fun r => r = 0 \/ r = 2)).
  - apply gm_main.
    + exact gm_dm.
    + exact gm_df.
    + intros b. unfold Prog.alloc_init. apply (mok_ret PIO). exact I.
    + intros c p. apply gm_target_run. intros d. apply gm_rt_prog_g.
    + unfold Prog.alloc_count. apply (mok_ret PIO). reflexivity.
  - intros code _. apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainR1PB.pmok_exit_model.
Qed.

(** so it is prog_free from every model whose fd table holds only the std channels, folders, files and the two
    read-only devices, where the whole program is safe (          , lps Nb902: RtPlainR1P.tok_prog_free's tsafe) *)
Corollary gm_rt_whole_prog_free : forall cu u2win stage fuel argv (s : St) mo, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainR1PB.INVF mo ->
  tsafe nstep_rt nsafe_rt (rt_whole_g al cu u2win stage fuel argv s) mo ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJA.prog_free nstep_ok nexit mem_node (rt_whole_g al cu u2win stage fuel argv s) mo.
Proof using al Hdm Hdf Hgm Hgf. intros cu u2win stage fuel argv s mo HI HS. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainR1PB.tok_prog_free _ _ mo (gm_rt_whole_g cu u2win stage fuel argv s) HI HS). Qed.
End Gen.

(** at the plain allocator: RtPlainR1P's walk again, through the generic one *)
Corollary gm_rt_whole_prog_free_P {CE__ : Ceiling} : forall cu u2win stage fuel argv (s : St) mo, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainR1PB.INVF mo ->
  tsafe nstep_rt nsafe_rt (rt_whole_g alP cu u2win stage fuel argv s) mo ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJA.prog_free nstep_ok nexit mem_node (rt_whole_g alP cu u2win stage fuel argv s) mo.
Proof. exact (gm_rt_whole_prog_free alP mtree_raw_malloc mtree_raw_free mtree_g_malloc_s mtree_g_free_s). Qed.
