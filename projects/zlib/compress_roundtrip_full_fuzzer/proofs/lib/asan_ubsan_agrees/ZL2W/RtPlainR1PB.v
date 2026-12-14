(*          ZL2W/RtPlainR1PB.v from           's ZL2W/RtPlainR1P.v (                             ), A -> B names *)
(** * ZL2W.RtPlainR1PB (unit-d,           ;           s5,        (C)        s1). NEW.
    R1P_PLAIN at       's        slot (W5D/R1PInstA r1p_plain_stmt r2), at RtCuSpec's cu_spec / u2win_spec, WITHOUT
    its no-tcut conjunct (ruling (C): the consumers take the angelic no-cut, RtPlainAngV.EVW_all). From the plain
    partner (RtPlainTop.sP0, RtPlainP1.moP inp t), for a valid argv and a tid in range, the plain whole program
    has a fuel with
    - [tglob nstep_ok PhiPl]: PhiPl is True;
    - no Unr: RtWireModel's main_spec and exit_spec at the partner (as RtWireTop.rt_whole_fo), from RT_MODEL;
    - [prog_free nstep_ok nexit mem_node]: every node the whole program issues is in [PIO] (a walk: ZL2W/RtR1PG for
      the harness, the Stdio / driver / allocator pieces here), and at every PIO node but a memory request lps has
      a granted answer or it is the exit, from any model whose fd table holds only the std channels (keys 0..2),
      directories and files present in the file system ([INVF]); every granted step keeps INVF ([INVF_keep]).
      read and close appear only at an fd in 3..4096 (Lib/Decode dec_open's range).
    THE RESULT: [r1p_plain_three] (from RT_MODEL's text) and [r1p_plain_three131] (closed at 1.3.1). *)

Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.SliaPin.S_W5P_P_Z_infl_defs.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Specs Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Decode Ceiling NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Prog Driver.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop plain_halts.ZL2.RtMProg asan_ubsan_agrees.ZL2.RtMSpec asan_ubsan_agrees.ZL2.RtPairSim asan_ubsan_agrees.ZL2.RtPairA asan_ubsan_agrees.ZL2.RtPairMem asan_ubsan_agrees.ZL2.MSafeFORt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_ubsan_agrees.ZL2W.RtHeapInst2 asan_ubsan_agrees.ZL2W.RtExit02 asan_agrees.ZL2W.RtR1PG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Z2IH17 Z2HaltsPlain.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.MState.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Target_rt.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Zlib_iface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Target.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.ZTarget.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairPlain.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtImage.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainP1.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTopB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireModel.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireTop.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireHarn.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireHarnB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireMain.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtHeapFO.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtExit02I.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainNilB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RelSpec.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RelSpecF.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.OpenShort.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.OpenGuard.
Require LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.Fs.Stat.
Require LinuxProcessSemantics.LinuxProcessSem.Checks.Witness.Fs.Stat.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.MSafeFORt.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.SliaPin.S_W5P_P_Z_infl_defs.slia_W5P_P_Z_infl_defs. (* slia pin (        applier): winner W5P/P/Z_infl_defs.v *)
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

(* kitfix4 alias stage: Module DR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt expanded *)
(* kitfix4 alias stage: Module TR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Target_rt expanded *)
(* kitfix4 alias stage: Module ZI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Zlib_iface expanded *)
(* kitfix4 alias stage: Module TG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Target expanded *)
(* kitfix4 alias stage: Module ZT := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.ZTarget expanded *)
(* kitfix4 alias stage: Module IJ := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJA expanded *)
(* kitfix4 alias stage: Module RPP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairPlain expanded *)
(* kitfix4 alias stage: Module P1 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainP1 expanded *)
(* kitfix4 alias stage: Module PT := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTopB expanded *)
(* kitfix4 alias stage: Module WMd := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireModel expanded *)
(* kitfix4 alias stage: Module WT := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireTop expanded *)
(* kitfix4 alias stage: Module WH := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireHarn expanded *)
(* kitfix4 alias stage: Module WB := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireHarnB expanded *)
(* kitfix4 alias stage: Module WN := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireMain expanded *)
(* kitfix4 alias stage: Module CS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec expanded *)
(* kitfix4 alias stage: Module HFO := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtHeapFO expanded *)
(* kitfix4 alias stage: Module HI2 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtHeapInst2 expanded *)
(* kitfix4 alias stage: Module E2I := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtExit02I expanded *)
(* kitfix4 alias stage: Module PN := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainNilB expanded *)
(* kitfix4 alias stage: Module MSt := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.MState expanded *)

(** the two loop fuels are never computed here *)
Local Opaque OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.READ_FUEL WV_FUEL.

(* ------------------------------------------------------------------------- *)
(** * 1. The node reading: what the whole program issues *)

(*         (the v6 driver opens its input by NOpenR, Driver_rt.read_all): NOpenR is an issued node as NOpen *)
Definition PIO (n : node) : Prop :=
  match n with
  | NRead fd _ _ | NClose fd | NFstat fd _ => FDOK fd
  | NWritev _ _ | NOpen _ | NOpenR _ | NGetcwd _ _ | NIoctl _ _ | NSetTid | NExit _ => True
  | NBrk _ | NMmap _ _ _ _ | NMunmap _ _ | NMprotect _ _ _ | NMadvise _ _ _ => True
  | _ => False
  end.

Lemma memtree_tokP : forall {A} (t : itree node (exc A)), memtree t -> tok PIO (fun _ => True) t.
Proof.
  intros A t. induction t as [r|n k IH|k IH]; intros H; cbn [tok memtree] in *.
  - destruct r; exact I.
  - destruct H as [Hn Hk]. split; [destruct n; cbn [mem_node PIO] in *; tauto|]. intros rsp. exact (IH rsp (Hk rsp)).
  - intros bs. exact (IH bs (H bs)).
Qed.

Lemma mok_mtreeP : forall {St A} (m : @M St A), mtree m -> mok PIO (fun _ => True) m.
Proof. intros St A m H s. exact (memtree_tokP (m s) (H s)). Qed.

Lemma dec_open_fdok : forall rsp v, dec_open rsp = Some (SVal v) -> FDOK v.
Proof.
  intros [r ws zs us cs ci] v H. unfold dec_open, dec_plain in H.
  destruct ws; [|discriminate]. destruct zs; [|discriminate]. destruct us; [|discriminate].
  destruct cs; [|discriminate]. destruct ci; [|discriminate].
  destruct (errno_of r); [discriminate|]. cbv beta in H.
  destruct ((3 <=? bv_unsigned r) && (bv_unsigned r <=? 4096)) eqn:E; [|discriminate].
  injection H as <-. apply andb_prop in E as [E1 E2]. apply Z.leb_le in E1, E2. unfold FDOK. lia.
Qed.

Create HintDb mokpdb.
#[local] Hint Constants Opaque : mokpdb.

Ltac pmokstep :=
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
        apply (mok_sys PIO); [first [exact I| assumption| (cbn [PIO]; assumption)]| intros; exact I]
    end
  | solve [eauto 3 with mokpdb]
  | match goal with |- context [match ?x with _ => _ end] => destruct x end ].
Ltac pmokt := repeat pmokstep.

(* ------------------------------------------------------------------------- *)
(** * 2. Stdio, at the program state *)
Local Notation St := Prog.PState.
Local Notation gs := Prog.ps_so.
Local Notation ss := Prog.set_so_ps.

Lemma pmok_stdio_writev : forall fd buf s, mok PIO (fun _ => True) (@stdio_writev St fd buf s).
Proof. intros. unfold stdio_writev. apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtExit02I.mok_loopT PIO). intros x. unfold wv_body. pmokt. Qed.
#[local] Hint Resolve pmok_stdio_writev : mokpdb.

Lemma pmok_rd_so : mok PIO (fun _ => True) (@rd_so St gs).
Proof. unfold rd_so. pmokt. Qed.
#[local] Hint Resolve pmok_rd_so : mokpdb.

Lemma pmok_upd_so : forall f, mok PIO (fun _ => True) (@upd_so St gs ss f).
Proof. intros. unfold upd_so. pmokt. Qed.
#[local] Hint Resolve pmok_upd_so : mokpdb.

Lemma pmok_stdout_stdio_write : forall s, mok PIO (fun _ => True) (@stdout_stdio_write St gs ss s).
Proof. intros. unfold stdout_stdio_write. pmokt. Qed.
#[local] Hint Resolve pmok_stdout_stdio_write : mokpdb.

Lemma pmok_stdout_writefn : forall s, mok PIO (fun _ => True) (@stdout_writefn St gs ss s).
Proof. intros. unfold stdout_writefn. pmokt. Qed.
#[local] Hint Resolve pmok_stdout_writefn : mokpdb.

Lemma pmok_stdout_towrite : mok PIO (fun _ => True) (@stdout_towrite St gs ss).
Proof. unfold stdout_towrite. pmokt. Qed.
#[local] Hint Resolve pmok_stdout_towrite : mokpdb.

Lemma pmok_stdout_fwritex : forall s, mok PIO (fun _ => True) (@stdout_fwritex St gs ss s).
Proof. intros. unfold stdout_fwritex. pmokt. Qed.
#[local] Hint Resolve pmok_stdout_fwritex : mokpdb.

Lemma pmok_out_pieces : forall ps, mok PIO (fun _ => True) (@out_pieces St gs ss ps).
Proof. intros ps. induction ps as [|p ps IH]; cbn [out_pieces]; pmokt. Qed.
#[local] Hint Resolve pmok_out_pieces : mokpdb.

Lemma pmok_stdout_vprintf : forall ps, mok PIO (fun _ => True) (@stdout_vprintf St gs ss ps).
Proof. intros. unfold stdout_vprintf. pmokt. Qed.
#[local] Hint Resolve pmok_stdout_vprintf : mokpdb.

Lemma pmok_stdout_exit_flush : mok PIO (fun _ => True) (@stdout_exit_flush St gs ss).
Proof. unfold stdout_exit_flush. pmokt. Qed.
#[local] Hint Resolve pmok_stdout_exit_flush : mokpdb.

Lemma pmok_stderr_pieces : forall ps buf, mok PIO (fun _ => True) (@stderr_pieces St buf ps).
Proof. intros ps. induction ps as [|p ps IH]; intros buf; cbn [stderr_pieces]; pmokt. Qed.
#[local] Hint Resolve pmok_stderr_pieces : mokpdb.

Lemma pmok_stderr_fprintf : forall ps, mok PIO (fun _ => True) (@stderr_fprintf St ps).
Proof. intros. unfold stderr_fprintf. pmokt. Qed.
#[local] Hint Resolve pmok_stderr_fprintf : mokpdb.

Lemma pmok_stderr_fwrite : forall s, mok PIO (fun _ => True) (@stderr_fwrite St s).
Proof. intros. unfold stderr_fwrite. pmokt. Qed.
#[local] Hint Resolve pmok_stderr_fwrite : mokpdb.

Lemma pmok_s_diag : forall d, mok PIO (fun _ => True) (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.s_diag St d).
Proof. intros d. destruct d; cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.s_diag]; first [apply pmok_stderr_fprintf| apply pmok_stderr_fwrite]. Qed.
#[local] Hint Resolve pmok_s_diag : mokpdb.

Lemma pmok_io_diag : forall d, mok PIO (fun _ => True) (Driver.io_diag OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.io d).
Proof. intros d. cbn [Driver.io_diag OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.io OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.io_S]. apply pmok_s_diag. Qed.
#[local] Hint Resolve pmok_io_diag : mokpdb.

(* ------------------------------------------------------------------------- *)
(** * 3. The driver's main: its read and close come only at the descriptor its open returned *)
Section Main.
Context {ptr : Type}.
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
#[local] Hint Resolve Hm Hf Hi : mokpdb.

Lemma pmok_read_all : forall path, mok PIO (fun _ => True) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.read_all OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.io drv_malloc drv_free OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.pstage path).
Proof.
  intros path. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.read_all.
  apply (mok_bind PIO _ _ (fun a => match a with SVal v => FDOK v | SErr _ => True end)).
  { apply (mok_sys PIO); [exact I|]. intros rsp a Ha. destruct a as [e|v]; [exact I| exact (dec_open_fdok rsp v Ha)]. }
  intros [e|fd] Hfd; cbv beta iota.
  - pmokt.
  - pmokt; try unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.read_loop_body; pmokt.
Qed.
#[local] Hint Resolve pmok_read_all : mokpdb.

Local Ltac dif := cbv beta iota zeta; match goal with |- mok _ _ (if ?b then _ else _) => destruct b end.

Lemma pmok_main : forall argv,
  mok PIO (fun r => r = 0 \/ r = 2) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.main_model OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.io drv_malloc drv_free OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.pstage alloc_init run alloc_count argv).
Proof.
  intros argv. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.main_model. dif.
  { apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtExit02I.mok_bindT PIO); [apply pmok_io_diag|]. intros _. apply (mok_ret PIO). lia. }
  apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtExit02I.mok_bindT PIO); [apply pmok_read_all|]. intros [|buf content]; cbv beta iota zeta.
  { apply (mok_ret PIO). lia. }
  dif.
  { apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtExit02I.mok_bindT PIO); [apply pmok_io_diag|]. intros _. apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtExit02I.mok_bindT PIO); [apply Hf|]. intros _.
    apply (mok_ret PIO). lia. }
  dif.
  { apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtExit02I.mok_bindT PIO); [apply pmok_io_diag|]. intros _. apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtExit02I.mok_bindT PIO); [apply Hf|]. intros _.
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
End Main.

(* ------------------------------------------------------------------------- *)
(** * 4. The allocator, the harness's effects and its zlib calls *)
Section Inst.
Context {CE__ : Ceiling}.

Lemma pmok_raw_malloc : forall n, mok PIO (fun _ => True) (Prog.raw_malloc n).
Proof. intros n. apply mok_mtreeP. apply mtree_raw_malloc. Qed.
Lemma pmok_raw_free : forall p, mok PIO (fun _ => True) (Prog.raw_free p).
Proof. intros p. apply mok_mtreeP. apply mtree_raw_free. Qed.
Lemma pmok_g_malloc_s : forall n, mok PIO (fun _ => True) (g_malloc_s n).
Proof. intros n. apply mok_mtreeP. apply mtree_g_malloc_s. Qed.
Lemma pmok_g_free_s : forall p, mok PIO (fun _ => True) (g_free_s p).
Proof. intros p. apply mok_mtreeP. apply mtree_g_free_s. Qed.
#[local] Hint Resolve pmok_raw_malloc pmok_raw_free pmok_g_malloc_s pmok_g_free_s : mokpdb.

Lemma pmok_s_open : forall nm, mok PIO (fun v => v < 0 \/ FDOK v) (s_open nm).
Proof.
  intros nm. unfold s_open.
  apply (mok_bind PIO _ _ (fun a => match a with SVal v => FDOK v | SErr _ => True end)).
  { apply (mok_sys PIO); [exact I|]. intros rsp a Ha. destruct a as [e|v]; [exact I| exact (dec_open_fdok rsp v Ha)]. }
  intros [e|v] Hv; apply (mok_ret PIO); cbv beta iota; [left; lia| right; exact Hv].
Qed.
Lemma pmok_s_read : forall fd b w, FDOK fd -> mok PIO (fun _ => True) (s_read fd b w).
Proof. intros fd b w Hfd. unfold s_read. pmokt. Qed.
Lemma pmok_s_close : forall fd, FDOK fd -> mok PIO (fun _ => True) (s_close fd).
Proof. intros fd Hfd. unfold s_close. pmokt. Qed.
(*         (the v6 harness's file pass calls fstat at an opened descriptor and getcwd: RtR1PG's OK_fstat / OK_getcwd) *)
Lemma pmok_s_fstat : forall fd, FDOK fd -> mok PIO (fun _ => True) (s_fstat fd).
Proof. intros fd Hfd. unfold s_fstat. pmokt. Qed.
Lemma pmok_s_getcwd : mok PIO (fun _ => True) s_getcwd.
Proof. unfold s_getcwd. pmokt. Qed.

Lemma pmok_zalloc_s : forall n, mok PIO (fun _ => True) (zalloc_s n).
Proof. intros. unfold zalloc_s. pmokt. Qed.
#[local] Hint Resolve pmok_zalloc_s : mokpdb.
Lemma pmok_zcalloc_s : forall n, mok PIO (fun _ => True) (zcalloc_s n).
Proof. intros. unfold zcalloc_s. pmokt. Qed.
#[local] Hint Resolve pmok_zcalloc_s : mokpdb.
Lemma pmok_try_free_s : forall p, mok PIO (fun _ => True) (try_free_s p).
Proof. intros. unfold try_free_s. pmokt. Qed.
#[local] Hint Resolve pmok_try_free_s : mokpdb.
Lemma pmok_dalloc_s : forall wb ml, mok PIO (fun _ => True) (dalloc_s wb ml).
Proof. intros. unfold dalloc_s. pmokt. Qed.
#[local] Hint Resolve pmok_dalloc_s : mokpdb.
Lemma pmok_dfree_s : forall b, mok PIO (fun _ => True) (dfree_s b).
Proof. intros. unfold dfree_s. pmokt. Qed.
#[local] Hint Resolve pmok_dfree_s : mokpdb.

Section Zc.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Local Notation zc := (rzc_spec cu u2win).

Lemma pmok_dinit : forall a b c d, mok PIO (fun _ => True) (zc_dinit zc a b c d).
Proof. intros. unfold rzc_spec. cbn [zc_dinit]. pmokt. Qed.
Lemma pmok_dcall : forall d i r f, mok PIO (fun _ => True) (zc_dcall zc d i r f).
Proof. intros. unfold rzc_spec. cbn [zc_dcall]. pmokt. Qed.
Lemma pmok_dend : forall d, mok PIO (fun _ => True) (zc_dend zc d).
Proof. intros. unfold rzc_spec. cbn [zc_dend]. pmokt. Qed.
Lemma pmok_iinit : forall w, mok PIO (fun _ => True) (zc_iinit zc w).
Proof. intros. unfold rzc_spec. cbn [zc_iinit]. pmokt. Qed.
Lemma pmok_icall : forall i inb ao fl, mok PIO (fun _ => True) (zc_icall zc i inb ao fl).
Proof. intros. unfold rzc_spec. cbn [zc_icall]. pmokt. Qed.
Lemma pmok_iend : forall i, mok PIO (fun _ => True) (zc_iend zc i).
Proof. intros. unfold rzc_spec. cbn [zc_iend]. pmokt. Qed.
Lemma pmok_compress2 : forall s r l, mok PIO (fun _ => True) (zc_compress2 zc s r l).
Proof. intros. unfold rzc_spec. cbn [zc_compress2]. pmokt. Qed.
Lemma pmok_uncompress2 : forall s r, mok PIO (fun _ => True) (zc_uncompress2 zc s r).
Proof. intros. unfold rzc_spec. cbn [zc_uncompress2]. pmokt. Qed.

(** the harness program returns 0, its reads and closes at opened descriptors (ZL2W/RtR1PG at OK := mok PIO) *)
Theorem pmok_rt_prog_s : forall fuel d, mok PIO (fun r => r = 0) (rt_prog_s cu u2win fuel d).
Proof.
  intros fuel d. unfold rt_prog_s.
  apply (OKF_rt_fuzz_one reff zc (fun A Q m => mok PIO Q m)).
  - intros A Q a H. exact (mok_ret PIO Q a H).
  - intros A B m f Q1 Q2 H1 H2. exact (mok_bind PIO m f Q1 Q2 H1 H2).
  - intros A Q. exact (mok_unr PIO Q).
  - intros A Q. exact (mok_unr PIO Q).
  - exact pmok_g_malloc_s.
  - exact pmok_g_free_s.
  - exact pmok_s_open.
  - exact pmok_s_read.
  - exact pmok_s_close.
  - exact pmok_s_fstat.
  - exact pmok_s_getcwd.
  - exact pmok_dinit.
  - exact pmok_dcall.
  - exact pmok_dend.
  - exact pmok_iinit.
  - exact pmok_icall.
  - exact pmok_iend.
  - exact pmok_compress2.
  - exact pmok_uncompress2.
Qed.
End Zc.

(** target_run returns 0 or 2 when every call returns 0 *)
Section Run.
Variable fz : list Z -> @M St Z.
Hypothesis Hfz : forall d, mok PIO (fun r => r = 0) (fz d).

Lemma pmok_run_calls : forall d n rc, rc = 0 -> mok PIO (fun r => r = 0) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Target_rt.run_calls_g OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Zlib_iface.lops fz d n rc).
Proof.
  intros d n. induction n as [|n IH]; intros rc Hrc; cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Target_rt.run_calls_g].
  - cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Zlib_iface.lops OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Target.ops OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.ZTarget.ret]. apply (mok_ret PIO). exact Hrc.
  - cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Zlib_iface.lops OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Target.ops OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.ZTarget.ret OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.ZTarget.bind OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.ZTarget.out_stdout].
    apply (mok_bind PIO _ _ (fun r => r = 0)); [apply Hfz|]. intros rc' Hrc'.
    apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtExit02I.mok_bindT PIO); [apply pmok_stdout_vprintf|]. intros _. apply IH. exact Hrc'.
Qed.

Lemma pmok_run_g : forall cfg payload, mok PIO (fun r => r = 0 \/ r = 2) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Target_rt.run_g fz cfg payload).
Proof.
  intros cfg payload. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Target_rt.run_g, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Target_rt.target_run_g. cbv zeta.
  cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Zlib_iface.lops OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Target.ops OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.ZTarget.ret OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.ZTarget.bind OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.ZTarget.lib_malloc OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.ZTarget.lib_free].
  apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtExit02I.mok_bindT PIO).
  { destruct (zlength payload =? 0); [apply (mok_ret PIO); exact I|].
    apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtExit02I.mok_bindT PIO); [apply pmok_raw_malloc|]. intros r. apply (mok_ret PIO). exact I. }
  intros [owned|]; cbv beta iota.
  - apply (mok_bind PIO _ _ (fun r => r = 0)); [apply pmok_run_calls; reflexivity|]. intros rc ->. cbv beta.
    apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtExit02I.mok_bindT PIO).
    + destruct owned as [q|]; cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Target.lib_free_opt]; [apply pmok_raw_free| apply (mok_ret PIO); exact I].
    + intros _. apply (mok_ret PIO). left. reflexivity.
  - apply (mok_ret PIO). right. reflexivity.
Qed.
End Run.

(** the exit: stdout's flush, then the exit node *)
Lemma pmok_exit_model : forall code, mok PIO (fun _ => True) (Driver.exit_model OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.io code).
Proof.
  intros code. unfold Driver.exit_model. apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtExit02I.mok_bindT PIO).
  - cbn [Driver.io_exit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.io OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.io_S]. apply pmok_stdout_exit_flush.
  - intros _. apply (mok_sys PIO); [exact I| intros; exact I].
Qed.

(** the whole plain program: every node is a PIO node *)
Theorem pmok_rt_whole_g : forall cu u2win fuel argv,
  mok PIO (fun _ => True) (rt_whole_g alP cu u2win OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.pstage fuel argv).
Proof.
  intros cu u2win fuel argv. unfold rt_whole_g. rewrite (rt_main_g_P cu u2win fuel argv).
  apply (mok_bind PIO _ _ (fun r => r = 0 \/ r = 2)).
  - apply pmok_main.
    + exact pmok_raw_malloc.
    + exact pmok_raw_free.
    + intros b. unfold Prog.alloc_init. apply (mok_ret PIO). exact I.
    + intros c p. apply pmok_run_g. intros d. apply pmok_rt_prog_s.
    + unfold Prog.alloc_count. apply (mok_ret PIO). reflexivity.
  - intros code _. apply pmok_exit_model.
Qed.
End Inst.

(* ------------------------------------------------------------------------- *)
(** * 5. lps answers every PIO node but a memory request that the program reaches SAFELY ([nsafe_rt]), from an fd
    table of channels, folders, files and the two read-only devices *)

(*            (lps Nb902,                group A11): the Nb902 read opens (RelSpec.open_rel at NOpen,
   OpenShort.orel0x at NOpenR) resolve the name from the working folder and may bind a folder, an inode, or one of
   the two devices (RelSpec.resolved_rel: FdDevNull / FdUrandom); so INVF admits the two device kinds. Lib/Nodes'
   nstep has no answer for a read of a device (nsafe excludes it) and fstat answers only on a usable stat pin
   (nsafe's fstat_safe): PIO_recv takes the node's nsafe_rt, and tok_prog_free the tree's tsafe (at the plain
   partner from RtWireModel.main_spec, r1p_unr_tsafe below). *)
Definition INVF (mo : Model) : Prop :=
  forall k e, fd_lookup (m_fds mo) k = Some e ->
    bv_unsigned k < 3 \/
    match e with FdDir _ => True | FdFile _ _ => True | FdDevNull _ _ => True | FdUrandom _ _ => True | _ => False end.

Lemma m_fds_with_fds : forall f mo, m_fds (with_fds f mo) = f.
Proof. reflexivity. Qed.
Lemma m_fs_with_fds : forall f mo, m_fs (with_fds f mo) = m_fs mo.
Proof. reflexivity. Qed.

(** a granted open binds the lowest free descriptor to a read-open kind *)
Lemma open_keep : forall mo ent unpin rsp mo', INVF mo ->
  match ent with FdDir _ => True | FdFile _ _ => True | FdDevNull _ _ => True | FdUrandom _ _ => True | _ => False end ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RelSpec.open_ok_rel mo ent unpin rsp mo' -> INVF mo'.
Proof.
  intros mo ent unpin rsp mo' HI Hent [(e & _ & _ & ->) | (_ & _ & ->)]; [exact HI|].
  intros k e0. rewrite m_fds_with_fds, fd_lookup_insert.
  destruct (bv_eqb (alloc_fd (m_fds mo)) k).
  - intros He. injection He as <-. right. exact Hent.
  - intros He. exact (HI k e0 He).
Qed.

(** every answer of the resolved arm keeps INVF *)
Lemma resolved_keep : forall mo r rsp mo', INVF mo ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RelSpec.resolved_rel mo r rsp mo' -> INVF mo'.
Proof.
  intros mo r rsp mo' HI H.
  destruct r; cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RelSpec.resolved_rel] in H;
    repeat (match type of H with context [match ?x with _ => _ end] => is_var x; destruct x end; cbv beta iota in H);
    first [ contradiction
          | destruct H as [_ ->]; exact HI
          | refine (open_keep _ _ _ _ _ HI _ H); exact I ].
Qed.

Lemma open_rel_keep : forall p mo rsp mo', INVF mo -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RelSpec.open_rel p mo rsp mo' -> INVF mo'.
Proof.
  intros p mo rsp mo' HI [(e & _ & _ & ->) | H]; [exact HI|]. exact (resolved_keep _ _ _ _ HI H).
Qed.

Lemma orel0x_keep : forall p mo rsp mo', INVF mo -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.OpenShort.orel0x p mo rsp mo' -> INVF mo'.
Proof.
  intros p mo rsp mo' HI H. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.OpenShort.orel0x in H.
  destruct (path_max <=? length p)%nat; [destruct H as [_ ->]; exact HI|].
  destruct p as [|b q]; [destruct H as [_ ->]; exact HI|].
  destruct H as [(e & _ & _ & ->) | H]; [exact HI|].
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RelSpecF.oarm_rel in H. rewrite Z.eqb_refl in H.
  exact (resolved_keep mo (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RelSpecF.ores_of 0 mo (b :: q)) rsp mo' HI H).
Qed.

(** every granted step at a PIO node keeps INVF *)
Lemma INVF_keep : forall n mo rsp mo' evs, PIO n -> INVF mo -> nstep_ok n mo rsp mo' evs -> INVF mo'.
Proof.
  intros n mo rsp mo' evs HP HI [Hst _].
  assert (Hmem : mem_node n -> INVF mo').
  { intros Hm. assert (Hn : nstep n mo rsp mo' evs) by (destruct n; try contradiction; exact Hst).
    destruct (mem_nstep_obs n mo rsp mo' evs Hm Hn) as [_ (Efd & _ & Efs & _)].
    unfold INVF, m_fds. rewrite <- Efd. exact HI. }
  destruct n; cbn [PIO] in HP; try contradiction; try (apply Hmem; exact I);
    try (exfalso; cbn [nstep_rt nstep] in Hst; exact Hst).
  - (* NWritev *) cbn [nstep_rt nstep] in Hst. destruct Hst as [-> _]. exact HI.
  - (* NOpen *) cbn [nstep_rt] in Hst.
    destruct (path_max <=? length path)%nat; [destruct Hst as (_ & -> & _); exact HI|].
    cbn [nstep] in Hst. destruct Hst as [_ Hst]. exact (open_rel_keep path mo rsp mo' HI Hst).
  - (* NRead *) cbn [nstep_rt nstep] in Hst. destruct Hst as [_ Hst]. revert Hst.
    destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)) as [ent|] eqn:El; [| intros [_ ->]; exact HI].
    destruct ent; try (intros [_ ->]; exact HI); try (intros []).
    (* FdFile: the read moves the inode's offset *)
    match goal with |- (if rw_pos_einvalb ?o ?c then _ else _) -> _ => destruct (rw_pos_einvalb o c) end;
      [intros [_ ->]; exact HI|].
    intros Hr. cbv zeta in Hr. destruct Hr as [_ ->]. intros k e0. rewrite m_fds_with_fds, fd_lookup_insert.
    destruct (bv_eqb (Z_to_bv 64 fd) k).
    + intros He. injection He as <-. right. exact I.
    + intros He. exact (HI k e0 He).
  - (* NClose *) cbn [nstep_rt nstep] in Hst. destruct Hst as (_ & _ & Hst). revert Hst.
    destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)); [| intros [_ ->]; exact HI].
    intros [_ ->]. intros k e0. rewrite m_fds_with_fds, fd_lookup_remove.
    destruct (bv_eqb (Z_to_bv 64 fd) k); [intros He; discriminate He| exact (HI k e0)].
  - (* NIoctl *) cbn [nstep_rt nstep] in Hst. destruct Hst as (_ & _ & ->). exact HI.
  - (* NSetTid *) cbn [nstep_rt nstep] in Hst. destruct Hst as (_ & t & _ & Hst). revert Hst.
    destruct (m_tid mo); intros [_ ->]; [exact HI|].
    intros k e0. rewrite m_fds_with_tid. exact (HI k e0).
  - (* NFstat: fstat moves at most a stat pin *) cbn [nstep_rt nstep] in Hst. destruct Hst as (e & _ & Hc).
    destruct (check_fstat_shape _ _ _ _ _ _ _ Hc) as [-> | (id & sp & ->)]; [exact HI|].
    intros k e0 He. exact (HI k e0 He).
  - (* NGetcwd *) cbn [nstep_rt nstep] in Hst. destruct Hst as (_ & -> & _). exact HI.
  - (* NOpenR *) cbn [nstep_rt nstep] in Hst. destruct Hst as [_ Hst]. exact (orel0x_keep path mo rsp mo' HI Hst).
Qed.

Lemma r1p_writev_any : forall fd bufs mo, exists rsp evs, nstep_ok (NWritev fd bufs) mo rsp mo evs.
Proof.
  intros fd bufs mo.
  destruct (Nat.eq_dec (length (concat bufs)) 0) as [E0|E0].
  - exists (eff0 (Z_to_bv 64 0)), []. split; [| exact I]. cbn [nstep_rt nstep]. split; [reflexivity|]. left.
    split; [apply length_zero_iff_nil; exact E0|]. split; reflexivity.
  - exists (eff0 (Z_to_bv 64 (Z.of_nat (length (concat bufs))))),
      (map (WriteEv (Z_to_bv 64 fd)) (firstn (length (concat bufs)) (concat bufs))).
    split; [| exact I]. cbn [nstep_rt nstep]. split; [reflexivity|]. right.
    exists (length (concat bufs)). split; [lia|]. split; reflexivity.
Qed.

Lemma four096_lt : 4096 < 2 ^ 32.
Proof. reflexivity. Qed.
Lemma four096_lt64 : 4096 < 2 ^ 64.
Proof. reflexivity. Qed.

(** fstat answers at a descriptor whose stat pin is usable (nsafe's fstat_safe): the model's fstat witness
    (LinuxProcessSemantics.LinuxProcessSem.Checks.Witness.Fs.Stat.fstat_witness_ok) is an Ok outcome there, and check_fstat accepts it *)
Lemma r1p_fstat_any : forall fd sb mo, fstat_safe mo (Z_to_bv 64 fd) ->
  exists rsp mo' evs, nstep_ok (NFstat fd sb) mo rsp mo' evs.
Proof.
  (* the NFstat guard of nstep_ok is nsafe (NFstat fd sb) mo = fstat_safe, this lemma's own premise *)
  intros fd sb mo Hfs. pose proof Hfs as (e & id & ok & Fd & Pin & Us).
  pose proof (LinuxProcessSemantics.LinuxProcessSem.Checks.Witness.Fs.Stat.fstat_witness_ok (Z_to_bv 64 fd) (Z_to_bv 64 sb) fstat_in0 mo) as H.
  destruct (LinuxProcessSemantics.LinuxProcessSem.Checks.Witness.Fs.Stat.fstat_witness (Z_to_bv 64 fd) (Z_to_bv 64 sb) fstat_in0 mo) as [eff mo' evs|] eqn:Wt.
  - apply LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.Fs.Stat.check_fstat_complete_ok in H.
    exists (strip eff), mo', evs. split; [| exact Hfs]. cbn [nstep_rt nstep]. exists eff. split; [reflexivity| exact H].
  - exfalso. clear H. revert Wt Us.
    unfold LinuxProcessSemantics.LinuxProcessSem.Checks.Witness.Fs.Stat.fstat_witness. rewrite Fd.
    destruct e; cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.OpenGuard.open_pin] in Pin; try discriminate Pin; injection Pin as <- <-;
      unfold LinuxProcessSemantics.LinuxProcessSem.Checks.Witness.Fs.Stat.fstat_file_witness, LinuxProcessSemantics.LinuxProcessSem.Checks.Witness.Fs.Stat.fstat_dir_witness, LinuxProcessSemantics.LinuxProcessSem.Checks.Witness.Fs.Stat.fstat_devnull_witness, LinuxProcessSemantics.LinuxProcessSem.Checks.Witness.Fs.Stat.fstat_urandom_witness,
        LinuxProcessSemantics.LinuxProcessSem.Checks.Witness.Fs.Stat.fstat_devfd_witness, LinuxProcessSemantics.LinuxProcessSem.Checks.Witness.Fs.Stat.fstat_chrdev_witness, LinuxProcessSemantics.LinuxProcessSem.Checks.Witness.Fs.Stat.fstat_pinned_witness, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.OpenGuard.dev_stat_id;
      cbv beta iota zeta;
      repeat match goal with
      | |- context [dev_sole_node ?a ?b ?c] => destruct (dev_sole_node a b c)
      | |- context [access_okb ?a ?n] => destruct (access_okb a n)
      | |- context [read_bytes_map (in_wmem fstat_in0) ?a ?n] =>
          let w := fresh "w" in let Hw := fresh "Hw" in destruct (fstat_in0_total a n) as [w Hw]; rewrite Hw
      | |- context [statpin_lookup (m_statpins mo) ?d] =>
          let sp := fresh "sp" in let Hp := fresh "Hp" in destruct (statpin_lookup (m_statpins mo) d) as [sp|] eqn:Hp
      end;
      cbn [negb]; intros Wt Us;
      first [ discriminate Wt | rewrite (Us _ ltac:(eassumption)) in Wt; discriminate Wt ].
Qed.

(** at every PIO node but a memory request, reached safely: a granted answer, or the exit *)
Lemma PIO_recv : forall n mo, PIO n -> INVF mo -> nsafe_rt n mo -> ~ mem_node n ->
  (exists rsp mo' evs, nstep_ok n mo rsp mo' evs) \/ (exists code mo', nexit n mo code mo').
Proof.
  intros n mo HP HI HS Hm.
  destruct n; cbn [PIO] in HP; try contradiction; try (exfalso; apply Hm; exact I).
  - (* NWritev *) left. destruct (r1p_writev_any fd bufs mo) as (rsp & evs & H). exists rsp, mo, evs. exact H.
  - (* NOpen *) left. destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainNilB.pn_nopen_err path mo HS) as (e & _ & H). exists (efferr e), mo, []. exact H.
  - (* NRead *) left. unfold FDOK in HP. pose proof four096_lt64 as L64.
    assert (Hk : bv_unsigned (Z_to_bv 64 fd) = fd) by (apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.MState.unsigned_lit; lia).
    cbn [nsafe_rt nsafe] in HS.
    destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)) as [ent|] eqn:El.
    + destruct (HI _ _ El) as [Hlt|Hent]; [rewrite Hk in Hlt; lia|].
      try rewrite El in HS.
      destruct ent; cbv beta iota in Hent, HS; try contradiction.
      * (* FdFile *)
        match type of El with _ = Some (FdFile _ ?o) => destruct (rw_pos_einvalb o count) eqn:Ev end.
        -- exists (efferr EINVAL), mo, []. split; [| exact I]. cbn [nstep_rt nstep]. rewrite El. cbv beta iota.
           rewrite Ev. split; [reflexivity|]. split; reflexivity.
        -- do 2 eexists. exists []. split; [| exact I]. cbn [nstep_rt nstep]. rewrite El. cbv beta iota.
           rewrite Ev. split; [reflexivity|]. split; reflexivity.
      * (* FdDir *) exists (efferr EISDIR), mo, []. split; [| exact I]. cbn [nstep_rt nstep]. rewrite El.
        cbv beta iota. split; [reflexivity|]. split; reflexivity.
    + exists (efferr EBADF), mo, []. split; [| exact I]. cbn [nstep_rt nstep]. rewrite El. cbv beta iota.
      split; [reflexivity|]. split; reflexivity.
  - (* NClose *) left. unfold FDOK in HP. pose proof four096_lt as L32.
    destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)) as [ent|] eqn:El.
    + exists (eff0 (Z_to_bv 64 0)), (with_fds (fd_remove (m_fds mo) (Z_to_bv 64 fd)) mo), [].
      split; [| exact I]. cbn [nstep_rt nstep]. rewrite El. cbv beta iota.
      split; [reflexivity|]. split; [lia|]. split; reflexivity.
    + exists (efferr EBADF), mo, []. split; [| exact I]. cbn [nstep_rt nstep]. rewrite El. cbv beta iota.
      split; [reflexivity|]. split; [lia|]. split; reflexivity.
  - (* NIoctl *) left. exists (efferr ENOTTY), mo, []. split; [| exact I]. cbn [nstep_rt nstep].
    split; [reflexivity|]. split; reflexivity.
  - (* NSetTid *) left. destruct (m_tid mo) as [t0|] eqn:Et.
    + exists (eff0 t0), mo, []. split; [| exact I]. cbn [nstep_rt nstep]. split; [reflexivity|].
      exists t0. split; [reflexivity|]. rewrite Et. split; reflexivity.
    + exists (eff0 (Z_to_bv 64 1)), (with_tid (Z_to_bv 64 1) mo), []. split; [| exact I]. cbn [nstep_rt nstep].
      split; [reflexivity|]. exists (Z_to_bv 64 1). split; [reflexivity|]. rewrite Et.
      split; [exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainNilB.pn_tid_one| reflexivity].
  - (* NExit *) right. exists (bv_and (Z_to_bv 64 code) (Z_to_bv 64 255)), (with_halted (bv_and (Z_to_bv 64 code) (Z_to_bv 64 255)) mo).
    cbn [nexit]. split; reflexivity.
  - (* NFstat *) left. cbn [nsafe_rt nsafe] in HS. exact (r1p_fstat_any fd statbuf mo HS).
  - (* NGetcwd: the injected -ENOMEM *) left. exists (efferr ENOMEM), mo, []. split; [| exact I]. cbn [nstep_rt nstep].
    split; [reflexivity|]. split; [reflexivity|]. left. reflexivity.
  - (* NOpenR *) left. destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainNilB.pn_nopenr_err path mo HS) as (e & _ & H). exists (efferr e), mo, []. exact H.
Qed.

(** a PIO tree that is safe from an INVF model is prog_free there *)
Lemma tok_prog_free : forall {A} (t : itree node (exc A)) (Q : A -> Prop) mo,
  tok PIO Q t -> INVF mo -> tsafe nstep_rt nsafe_rt t mo ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJA.prog_free nstep_ok nexit mem_node t mo.
Proof.
  intros A t. induction t as [r|n k IH|k IH]; intros Q mo H HI HS;
    cbn [tok tsafe OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJA.prog_free] in *.
  - exact I.
  - destruct H as [Hn Hk]. destruct HS as [Hs Hks]. split.
    + intros Hm. exact (PIO_recv n mo Hn HI Hs Hm).
    + intros rsp mo' evs Hst.
      exact (IH rsp Q mo' (Hk rsp) (INVF_keep n mo rsp mo' evs Hn HI Hst) (Hks rsp mo' evs (proj1 Hst))).
  - intros bs. exact (IH bs Q mo (H bs) HI (HS bs)).
Qed.

(** the plain partner's fd table: the three std channels *)
Lemma INVF_moP {CE__ : Ceiling} : forall inp t, INVF (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainP1.moP inp t).
Proof.
  intros inp t k e H. left. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainP1.moP in H. rewrite m_fds_with_tid, m_fds_init_model in H.
  cbn [fd_lookup] in H.
  destruct (bv_eqb (Z_to_bv 64 0) k) eqn:E0. { apply bv_eqb_eq in E0. subst k. vm_compute. reflexivity. }
  destruct (bv_eqb (Z_to_bv 64 1) k) eqn:E1. { apply bv_eqb_eq in E1. subst k. vm_compute. reflexivity. }
  destruct (bv_eqb (Z_to_bv 64 2) k) eqn:E2. { apply bv_eqb_eq in E2. subst k. vm_compute. reflexivity. }
  discriminate H.
Qed.

Lemma tglob_true : forall (step : node -> Model -> resp -> Model -> list event -> Prop) {R} (t : itree node R) mo,
  tglob step (fun _ _ => True) t mo.
Proof.
  intros step R t. induction t as [r|n k IH|k IH]; intros mo; cbn [tglob].
  - exact I.
  - split; [exact I|]. intros rsp mo' evs _. apply IH.
  - intros bs. apply IH.
Qed.

(* ------------------------------------------------------------------------- *)
(** * 6. R1P_PLAIN's three conjuncts *)
Section Three.
Context {CE__ : Ceiling}.

(** the exit through either IOStyle, by three cheap equations: never by converting DR.io against Driver.io_S (their
    diagnostic halves differ, and that conversion runs for minutes; build r1pt1) *)
Lemma r1p_exit_unf : forall (io : Driver.IOStyle Prog.PState) code,
  Driver.exit_model io code = mbind (Driver.io_exit io) (fun _ => msys (NExit code) dec_exit).
Proof. intros. reflexivity. Qed.
Lemma r1p_io_exit_rt : Driver.io_exit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.io = stdout_exit_flush Prog.ps_so Prog.set_so_ps.
Proof. reflexivity. Qed.
Lemma r1p_io_exit_spec : Driver.io_exit (Driver.io_S Prog.ps_so Prog.set_so_ps) = stdout_exit_flush Prog.ps_so Prog.set_so_ps.
Proof. reflexivity. Qed.

(** no Unr, and the whole program's SAFETY: main_spec, then exit_spec, at the partner.            (lps Nb902):
    the fuel and the premise as RtPlainNil.pn_unr (        ): one fuel for the bytes of every inode
    (RtWireTop.fuel_all_inodes) and the launch premise RtWireTop.LC_RT_prop of the driver's open, at a valid input
    (the plain heap entry RtPlainP1.heap_entry2_P takes its channel-reader and image clauses); the safety half is
    MSafeFORt.twf_fo_tsafe of the same twf_fo *)
Theorem r1p_unr_tsafe : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireHarn.RT_MODEL_txt -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireTop.LC_RT_prop ->
  forall inp t, valid_input inp -> 0 < bv_unsigned t < PID_MAX_ENVELOPE ->
  exists fuel, (forall tr mo', ~ tpath nstep_ok
    (rt_whole_g alP OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.cu_spec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.u2win_spec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.pstage fuel (Prog.argv_Z (in_argv inp)) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTopB.sP0) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainP1.moP inp t) tr Unr mo')
    /\ tsafe nstep_rt nsafe_rt
    (rt_whole_g alP OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.cu_spec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.u2win_spec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.pstage fuel (Prog.argv_Z (in_argv inp)) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTopB.sP0) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainP1.moP inp t).
Proof.
  intros HRTM HLC inp t VI Ht. pose proof VI as (VARGV & _ & VIM & _ & _ & _ & _ & _ & _ & _ & _ & RDR & _).
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireTop.fuel_all_inodes OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireHarn.FOKr
              (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireHarn.HRT_of_RT HRTM) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireMain.FOKr_mono
              (in_fs inp)) as [fuel Hfuel].
  exists fuel.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireTop.argv_facts (in_argv inp) VARGV) as [Ha1 Ha0].
  pose proof (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireModel.main_spec CE__ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtHeapInst2.BUD2 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtHeapInst2.NLIVE2 (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtHeapInst2.rt_heap2 CE__) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireMain.BUD2_ok OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireMain.NLIVE2_ok
                (hk2_model _ _ (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtHeapInst2.rt_heap2 CE__)) (hk2_minv _ _ (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtHeapInst2.rt_heap2 CE__))
                (hk2_other _ _ (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtHeapInst2.rt_heap2 CE__)) (in_fs inp) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireTop.fzr fuel) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireHarn.FOKr (in_fs inp) fuel)
                (fun Y d H1 H2 H3 H4 H5 =>
                   @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireHarnB.HFZ_rt CE__ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtHeapInst2.BUD2 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtHeapInst2.NLIVE2 (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtHeapInst2.rt_heap2 CE__) (in_fs inp) fuel Y d H1 H2 H3 H4 H5)
                (in_cwd inp) (Prog.argv_Z (in_argv inp)) Ha1 Ha0 (fun _ => HLC inp VI) Hfuel) as HM.
  pose proof (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireModel.exit_spec CE__ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtHeapInst2.BUD2 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtHeapInst2.NLIVE2 (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtHeapInst2.rt_heap2 CE__) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireMain.BUD2_ok OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireMain.NLIVE2_ok
                (hk2_model _ _ (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtHeapInst2.rt_heap2 CE__)) (hk2_minv _ _ (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtHeapInst2.rt_heap2 CE__))
                (hk2_other _ _ (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtHeapInst2.rt_heap2 CE__))) as HE.
  pose proof (HM OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTopB.sP0 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainP1.moP inp t)) as HW0.
  lazymatch type of HW0 with ?P -> _ => assert (PRE : P) end.
  { cbv beta. split; [| split; [| split; [| split]]].
    - apply (hk2_init _ _ (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtHeapInst2.rt_heap2 CE__) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtImage.rt_psegs (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainP1.moP inp t) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireModel.Gso (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainP1.heap_entry2_P inp t Ht RDR VIM)).
      reflexivity.
    - unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainP1.moP. rewrite m_fds_with_tid, m_fds_init_model. reflexivity.
    - unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainP1.moP. rewrite m_fs_with_tid, m_fs_init_model. reflexivity.
    - unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainP1.moP. reflexivity.
    - unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainP1.moP. exact (Forall_nil _). }
  clear HW0.
  assert (HW : mspec_fo (fun s mo => s = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTopB.sP0 /\ mo = (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainP1.moP inp t))
                 (rt_whole_g alP OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.cu_spec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.u2win_spec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.pstage fuel (Prog.argv_Z (in_argv inp)))
                 (fun _ _ _ => False)).
  { unfold rt_whole_g. rewrite (rt_main_g_P OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.cu_spec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.u2win_spec fuel (Prog.argv_Z (in_argv inp))).
    eapply mspec_fo_bind.
    - eapply mspec_fo_pre; [exact HM|]. intros s mo [-> ->]. exact PRE.
    - intros code. cbv beta. pose proof (HE code) as HX. apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtHeapFO.mspec_fo_of_mspec in HX.
      rewrite r1p_exit_unf, r1p_io_exit_spec in HX. rewrite r1p_exit_unf, r1p_io_exit_rt. exact HX. }
  pose proof (HW OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTopB.sP0 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainP1.moP inp t) (conj eq_refl eq_refl)) as HW'. unfold etwf_fo in HW'.
  split.
  - intros tr mo' Hp.
    exact (twf_fo_tpath _ _ _ tr Unr mo' HW'
             (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainNilB.pn_mono nstep_ok nstep_rt _ _ _ _ _ (fun n m r m' e H => proj1 H) Hp)).
  - exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.MSafeFORt.twf_fo_tsafe _ _ _ HW').
Qed.

(** no Unr: main_spec, then exit_spec, at the partner (RtWireTop.rt_whole_fo's two halves; RtPlainNil.pn_unr's
    fuel and premise) *)
Theorem r1p_unr : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireHarn.RT_MODEL_txt -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireTop.LC_RT_prop ->
  forall inp t, valid_input inp -> 0 < bv_unsigned t < PID_MAX_ENVELOPE ->
  exists fuel, forall tr mo', ~ tpath nstep_ok
    (rt_whole_g alP OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.cu_spec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.u2win_spec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.pstage fuel (Prog.argv_Z (in_argv inp)) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTopB.sP0) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainP1.moP inp t) tr Unr mo'.
Proof.
  intros HRTM HLC inp t VI Ht. destruct (r1p_unr_tsafe HRTM HLC inp t VI Ht) as (fuel & HU & _). exists fuel. exact HU.
Qed.

(** R1P_PLAIN at       's slot, without its no-tcut conjunct (ruling (C)) *)
Theorem r1p_plain_three : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireHarn.RT_MODEL_txt -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireTop.LC_RT_prop ->
  forall (inp : ProcInput) (t : word), valid_input inp -> 0 < bv_unsigned t < PID_MAX_ENVELOPE ->
  exists fuel : nat,
    tglob nstep_ok OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairPlain.PhiPl
      (rt_whole_g alP OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.cu_spec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.u2win_spec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.pstage fuel (Prog.argv_Z (in_argv inp)) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTopB.sP0) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainP1.moP inp t)
    /\ (forall tr mo', ~ tpath nstep_ok
          (rt_whole_g alP OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.cu_spec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.u2win_spec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.pstage fuel (Prog.argv_Z (in_argv inp)) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTopB.sP0) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainP1.moP inp t)
          tr Unr mo')
    /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJA.prog_free nstep_ok nexit mem_node
         (rt_whole_g alP OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.cu_spec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.u2win_spec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.pstage fuel (Prog.argv_Z (in_argv inp)) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTopB.sP0) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainP1.moP inp t).
Proof.
  intros HRTM HLC inp t VI Ht. destruct (r1p_unr_tsafe HRTM HLC inp t VI Ht) as (fuel & HU & HS). exists fuel.
  split; [exact (tglob_true nstep_ok _ (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainP1.moP inp t))|]. split; [exact HU|].
  exact (tok_prog_free _ _ (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainP1.moP inp t)
           (pmok_rt_whole_g OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.cu_spec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.u2win_spec fuel (Prog.argv_Z (in_argv inp)) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTopB.sP0) (INVF_moP inp t) HS).
Qed.

(** closed at 1.3.1 (RT_MODEL by Z2HaltsPlain.rt_model, RtPlainNil.RTM131); the launch premise stays a premise, as
    RtPlainNil.plain_nil1 carries it *)
Theorem r1p_plain_three131 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireTop.LC_RT_prop ->
  forall (inp : ProcInput) (t : word), valid_input inp -> 0 < bv_unsigned t < PID_MAX_ENVELOPE ->
  exists fuel : nat,
    tglob nstep_ok OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairPlain.PhiPl
      (rt_whole_g alP OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.cu_spec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.u2win_spec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.pstage fuel (Prog.argv_Z (in_argv inp)) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTopB.sP0) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainP1.moP inp t)
    /\ (forall tr mo', ~ tpath nstep_ok
          (rt_whole_g alP OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.cu_spec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.u2win_spec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.pstage fuel (Prog.argv_Z (in_argv inp)) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTopB.sP0) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainP1.moP inp t)
          tr Unr mo')
    /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJA.prog_free nstep_ok nexit mem_node
         (rt_whole_g alP OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.cu_spec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.u2win_spec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.pstage fuel (Prog.argv_Z (in_argv inp)) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTopB.sP0) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainP1.moP inp t).
Proof. exact (r1p_plain_three OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainNilB.RTM131). Qed.
End Three.
