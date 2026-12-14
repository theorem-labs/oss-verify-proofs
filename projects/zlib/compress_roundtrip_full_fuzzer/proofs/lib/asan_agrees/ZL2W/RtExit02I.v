(** * ZL2W.RtExit02I (unit-d,           ; route (A),           s1). NEW.
    The round trip's whole plain model (ZL2W/RtWire131.rt_whole) at "no bad node" (ZL2W/RtExit02's [tok]):
    - [NOX]: no exit node; every allocator call (ZL2/RtPairMem's memtree), every Stdio output, the driver's
      read_all, the harness (RtMSpec's effects and zlib calls, through ZL2W/RtExit02G) issue none;
    - main returns 0 or 2 ([mok_main]): the four error sites return 2, count mode returns the plain build's
      alloc_count (0), and target_run returns 2 (no payload copy) or 0 (every LLVMFuzzerTestOneInput returns 0);
    - [P02]: the one exit node of [rt_whole] carries status 0 or 2 ([mok_rt_whole]); hence [tsafe] at P02. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import ITree Nodes Decode Ceiling NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Prog Driver.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop plain_halts.ZL2.RtMProg asan_agrees.ZL2.RtMSpec asan_agrees.ZL2.RtPairSim asan_agrees.ZL2.RtPairA asan_agrees.ZL2.RtPairMem.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Target_rt.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Zlib_iface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Target.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.ZTarget.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtWire131.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2W.RtExit02 plain_halts.ZL2W.RtExit02G.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Z_infl_defs.slia_W5P_P_Z_infl_defs. (* slia pin (        applier): winner W5P/P/Z_infl_defs.v *)
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

(* kitfix4 alias stage: Module DR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt expanded *)
(* kitfix4 alias stage: Module TR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Target_rt expanded *)
(* kitfix4 alias stage: Module ZI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Zlib_iface expanded *)
(* kitfix4 alias stage: Module TG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Target expanded *)
(* kitfix4 alias stage: Module ZT := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.ZTarget expanded *)
(* kitfix4 alias stage: Module W := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtWire131 expanded *)

(** the two loop fuels are never computed here *)
Local Opaque OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.READ_FUEL WV_FUEL.

(** ** 1. The two node readings, and the generic facts *)
Definition NOX (n : node) : Prop := match n with NExit _ => False | _ => True end.
Definition P02 (n : node) : Prop := match n with NExit c => c = 0 \/ c = 2 | _ => True end.

Lemma NOX_P02 : forall n, NOX n -> P02 n.
Proof. intros n H. destruct n; cbn [NOX P02] in *; tauto. Qed.

Lemma tok_monoP : forall (P P' : node -> Prop) {A} (t : itree node (exc A)) (Q : A -> Prop),
  (forall n, P n -> P' n) -> tok P Q t -> tok P' Q t.
Proof.
  intros P P' A t. induction t as [r|n k IH|k IH]; intros Q HP H; cbn [tok] in *.
  - exact H.
  - destruct H as [Hn Hk]. split; [exact (HP n Hn)|]. intros rsp. exact (IH rsp Q HP (Hk rsp)).
  - intros bs. exact (IH bs Q HP (H bs)).
Qed.

Lemma mok_monoP : forall (P P' : node -> Prop) {St A} (m : @M St A) (Q : A -> Prop),
  (forall n, P n -> P' n) -> mok P Q m -> mok P' Q m.
Proof. intros P P' St A m Q HP H s. exact (tok_monoP P P' (m s) _ HP (H s)). Qed.

Lemma mok_bindT : forall (P : node -> Prop) {St A B} (m : @M St A) (f : A -> @M St B) (Q2 : B -> Prop),
  mok P (fun _ => True) m -> (forall a, mok P Q2 (f a)) -> mok P Q2 (mbind m f).
Proof. intros P St A B m f Q2 H1 H2. apply (mok_bind P m f (fun _ => True) Q2 H1). intros a _. exact (H2 a). Qed.

Lemma mok_loopT : forall (P : node -> Prop) {St X R} (body : X -> @M St (X + R)%type) fuel x,
  (forall x, mok P (fun _ => True) (body x)) -> mok P (fun _ => True) (mloop fuel body x).
Proof.
  intros P St X R body fuel x H. apply (mok_loop P (fun _ => True) (fun _ => True)); [| exact I].
  intros y _. eapply mok_mono; [exact (H y)|]. intros [a|a] _; exact I.
Qed.

Lemma memtree_tok : forall {A} (t : itree node (exc A)), memtree t -> tok NOX (fun _ => True) t.
Proof.
  intros A t. induction t as [r|n k IH|k IH]; intros H; cbn [tok memtree] in *.
  - destruct r; exact I.
  - destruct H as [Hn Hk]. split; [destruct n; cbn [mem_node NOX] in *; tauto|]. intros rsp. exact (IH rsp (Hk rsp)).
  - intros bs. exact (IH bs (H bs)).
Qed.

Lemma mok_mtree : forall {St A} (m : @M St A), mtree m -> mok NOX (fun _ => True) m.
Proof. intros St A m H s. exact (memtree_tok (m s) (H s)). Qed.

Lemma tok_tsafe : forall (P : node -> Prop) {A} (t : itree node (exc A)) (Q : A -> Prop)
    (step : node -> Model -> resp -> Model -> list event -> Prop) mo,
  tok P Q t -> tsafe step (fun n _ => P n) t mo.
Proof.
  intros P A t. induction t as [r|n k IH|k IH]; intros Q step mo H; cbn [tsafe tok] in *.
  - exact I.
  - destruct H as [Hn Hk]. split; [exact Hn|]. intros rsp mo' evs _. exact (IH rsp Q step mo' (Hk rsp)).
  - intros bs. exact (IH bs Q step mo (H bs)).
Qed.

Lemma tsafe_and : forall (step : node -> Model -> resp -> Model -> list event -> Prop) (N1 N2 : node -> Model -> Prop)
    {R} (t : itree node R) mo,
  tsafe step N1 t mo -> tsafe step N2 t mo -> tsafe step (fun n mo1 => N1 n mo1 /\ N2 n mo1) t mo.
Proof.
  intros step N1 N2 R t. induction t as [r|n k IH|k IH]; intros mo H1 H2; cbn [tsafe] in *.
  - exact I.
  - destruct H1 as [A1 B1]. destruct H2 as [A2 B2]. split; [exact (conj A1 A2)|].
    intros rsp mo' evs Hs. exact (IH rsp mo' (B1 rsp mo' evs Hs) (B2 rsp mo' evs Hs)).
  - intros bs. exact (IH bs mo (H1 bs) (H2 bs)).
Qed.

Create HintDb mokdb.
(** hints never unfold a constant: the driver's READ_FUEL is Z.to_nat (2^29 + 16), and a unification that unfolds
    an mloop at it builds that unary nat (x023: killed at 33 GB) *)
#[local] Hint Constants Opaque : mokdb.

(** one step, dispatched on the SYNTACTIC head of the monadic term, so no rule is tried by unfolding *)
Ltac mokstep :=
  first
  [ progress (cbv beta iota zeta)
  | match goal with
    | |- mok _ _ (mloop _ _ _) => apply (mok_loopT NOX); intros ?
    | |- mok _ _ (mbind _ _) => apply (mok_bindT NOX); [| intros ?]
    | |- mok _ _ (mret _) => solve [apply (mok_ret NOX); first [exact I| reflexivity| lia]]
    | |- mok _ _ munr => apply (mok_unr NOX)
    | |- mok _ _ mget => apply (mok_get NOX); intros; exact I
    | |- mok _ _ (mupd _) => apply (mok_upd NOX); exact I
    | |- mok _ _ (mput _) => apply (mok_put NOX); exact I
    | |- mok _ _ (mpick _) => apply (mok_pick NOX); intros; exact I
    | |- mok _ _ (msys _ _) => apply (mok_sys NOX); [exact I| intros; exact I]
    end
  | solve [eauto 3 with mokdb]
  | match goal with |- context [match ?x with _ => _ end] => destruct x end ].
Ltac mokt := repeat mokstep.

(** ** 2. Stdio, at the program state *)
Local Notation St := Prog.PState.
Local Notation gs := Prog.ps_so.
Local Notation ss := Prog.set_so_ps.

Lemma mok_stdio_writev : forall fd buf s, mok NOX (fun _ => True) (@stdio_writev St fd buf s).
Proof. intros. unfold stdio_writev. apply (mok_loopT NOX). intros x. unfold wv_body. mokt. Qed.
#[local] Hint Resolve mok_stdio_writev : mokdb.

Lemma mok_rd_so : mok NOX (fun _ => True) (@rd_so St gs).
Proof. unfold rd_so. mokt. Qed.
#[local] Hint Resolve mok_rd_so : mokdb.

Lemma mok_upd_so : forall f, mok NOX (fun _ => True) (@upd_so St gs ss f).
Proof. intros. unfold upd_so. mokt. Qed.
#[local] Hint Resolve mok_upd_so : mokdb.

Lemma mok_stdout_stdio_write : forall s, mok NOX (fun _ => True) (@stdout_stdio_write St gs ss s).
Proof. intros. unfold stdout_stdio_write. mokt. Qed.
#[local] Hint Resolve mok_stdout_stdio_write : mokdb.

Lemma mok_stdout_writefn : forall s, mok NOX (fun _ => True) (@stdout_writefn St gs ss s).
Proof. intros. unfold stdout_writefn. mokt. Qed.
#[local] Hint Resolve mok_stdout_writefn : mokdb.

Lemma mok_stdout_towrite : mok NOX (fun _ => True) (@stdout_towrite St gs ss).
Proof. unfold stdout_towrite. mokt. Qed.
#[local] Hint Resolve mok_stdout_towrite : mokdb.

Lemma mok_stdout_fwritex : forall s, mok NOX (fun _ => True) (@stdout_fwritex St gs ss s).
Proof. intros. unfold stdout_fwritex. mokt. Qed.
#[local] Hint Resolve mok_stdout_fwritex : mokdb.

Lemma mok_out_pieces : forall ps, mok NOX (fun _ => True) (@out_pieces St gs ss ps).
Proof. intros ps. induction ps as [|p ps IH]; cbn [out_pieces]; mokt. Qed.
#[local] Hint Resolve mok_out_pieces : mokdb.

Lemma mok_stdout_vprintf : forall ps, mok NOX (fun _ => True) (@stdout_vprintf St gs ss ps).
Proof. intros. unfold stdout_vprintf. mokt. Qed.
#[local] Hint Resolve mok_stdout_vprintf : mokdb.

Lemma mok_stdout_exit_flush : mok NOX (fun _ => True) (@stdout_exit_flush St gs ss).
Proof. unfold stdout_exit_flush. mokt. Qed.
#[local] Hint Resolve mok_stdout_exit_flush : mokdb.

Lemma mok_stderr_pieces : forall ps buf, mok NOX (fun _ => True) (@stderr_pieces St buf ps).
Proof. intros ps. induction ps as [|p ps IH]; intros buf; cbn [stderr_pieces]; mokt. Qed.
#[local] Hint Resolve mok_stderr_pieces : mokdb.

Lemma mok_stderr_fprintf : forall ps, mok NOX (fun _ => True) (@stderr_fprintf St ps).
Proof. intros. unfold stderr_fprintf. mokt. Qed.
#[local] Hint Resolve mok_stderr_fprintf : mokdb.

Lemma mok_stderr_fwrite : forall s, mok NOX (fun _ => True) (@stderr_fwrite St s).
Proof. intros. unfold stderr_fwrite. mokt. Qed.
#[local] Hint Resolve mok_stderr_fwrite : mokdb.

Lemma mok_s_diag : forall d, mok NOX (fun _ => True) (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.s_diag St d).
Proof. intros d. destruct d; cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.s_diag]; first [apply mok_stderr_fprintf| apply mok_stderr_fwrite]. Qed.
#[local] Hint Resolve mok_s_diag : mokdb.

Lemma mok_io_diag : forall d, mok NOX (fun _ => True) (Driver.io_diag OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.io d).
Proof. intros d. cbn [Driver.io_diag OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.io OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.io_S]. apply mok_s_diag. Qed.
#[local] Hint Resolve mok_io_diag : mokdb.

(** ** 3. The driver's main returns 0 or 2 *)
Section Main.
Context {ptr : Type}.
Variable drv_malloc : Z -> @M St (option ptr).
Variable drv_free : ptr -> @M St unit.
Variable alloc_init : Z -> @M St unit.
Variable run : Z -> list Z -> @M St Z.
Variable alloc_count : @M St Z.
Hypothesis Hm : forall n, mok NOX (fun _ => True) (drv_malloc n).
Hypothesis Hf : forall p, mok NOX (fun _ => True) (drv_free p).
Hypothesis Hi : forall b, mok NOX (fun _ => True) (alloc_init b).
Hypothesis Hr : forall c p, mok NOX (fun r => r = 0 \/ r = 2) (run c p).
Hypothesis Hc : mok NOX (fun n => n = 0) alloc_count.
#[local] Hint Resolve Hm Hf Hi : mokdb.

Lemma mok_read_all : forall path, mok NOX (fun _ => True) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.read_all OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.io drv_malloc drv_free OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.pstage path).
Proof. intros. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.read_all. mokt; try unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.read_loop_body; mokt. Qed.
#[local] Hint Resolve mok_read_all : mokdb.

Local Ltac dif := cbv beta iota zeta; match goal with |- mok _ _ (if ?b then _ else _) => destruct b end.

Lemma mok_main : forall argv,
  mok NOX (fun r => r = 0 \/ r = 2) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.main_model OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.io drv_malloc drv_free OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.pstage alloc_init run alloc_count argv).
Proof.
  intros argv. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.main_model. dif.
  { apply (mok_bindT NOX); [apply mok_io_diag|]. intros _. apply (mok_ret NOX). lia. }
  apply (mok_bindT NOX); [apply mok_read_all|]. intros [|buf content]; cbv beta iota zeta.
  { apply (mok_ret NOX). lia. }
  dif.
  { apply (mok_bindT NOX); [apply mok_io_diag|]. intros _. apply (mok_bindT NOX); [apply Hf|]. intros _.
    apply (mok_ret NOX). lia. }
  dif.
  { apply (mok_bindT NOX); [apply mok_io_diag|]. intros _. apply (mok_bindT NOX); [apply Hf|]. intros _.
    apply (mok_ret NOX). lia. }
  apply (mok_bindT NOX); [apply Hi|]. intros _. cbv beta.
  apply (mok_bind NOX _ _ (fun r => r = 0 \/ r = 2)); [apply Hr|]. intros status Hs. cbv beta.
  apply (mok_bind NOX _ _ (fun r => r = 0 \/ r = 2)).
  { dif.
    - apply (mok_bind NOX _ _ (fun n => n = 0)); [exact Hc|]. intros n ->. apply (mok_ret NOX).
      vm_compute. left. reflexivity.
    - apply (mok_ret NOX). exact Hs. }
  intros st' Hst. cbv beta. apply (mok_bindT NOX); [apply Hf|]. intros _. apply (mok_ret NOX). exact Hst.
Qed.
End Main.

(** ** 4. The allocator, the harness's effects and its zlib calls (ZL2/RtMSpec) *)
Section Inst.
Context {CE__ : Ceiling}.

Lemma mok_raw_malloc : forall n, mok NOX (fun _ => True) (Prog.raw_malloc n).
Proof. intros n. apply mok_mtree. apply mtree_raw_malloc. Qed.
Lemma mok_raw_free : forall p, mok NOX (fun _ => True) (Prog.raw_free p).
Proof. intros p. apply mok_mtree. apply mtree_raw_free. Qed.
Lemma mok_g_malloc_s : forall n, mok NOX (fun _ => True) (g_malloc_s n).
Proof. intros n. apply mok_mtree. apply mtree_g_malloc_s. Qed.
Lemma mok_g_free_s : forall p, mok NOX (fun _ => True) (g_free_s p).
Proof. intros p. apply mok_mtree. apply mtree_g_free_s. Qed.
#[local] Hint Resolve mok_raw_malloc mok_raw_free mok_g_malloc_s mok_g_free_s : mokdb.

Lemma mok_s_open : forall nm, mok NOX (fun _ => True) (s_open nm).
Proof. intros. unfold s_open. mokt. Qed.
Lemma mok_s_read : forall fd b w, mok NOX (fun _ => True) (s_read fd b w).
Proof. intros. unfold s_read. mokt. Qed.
Lemma mok_s_close : forall fd, mok NOX (fun _ => True) (s_close fd).
Proof. intros. unfold s_close. mokt. Qed.
Lemma mok_s_fstat : forall fd, mok NOX (fun _ => True) (s_fstat fd).
Proof. intros. unfold s_fstat. mokt. Qed.
Lemma mok_s_getcwd : mok NOX (fun _ => True) s_getcwd.
Proof. unfold s_getcwd. mokt. Qed.

Lemma mok_zalloc_s : forall n, mok NOX (fun _ => True) (zalloc_s n).
Proof. intros. unfold zalloc_s. mokt. Qed.
#[local] Hint Resolve mok_zalloc_s : mokdb.
Lemma mok_zcalloc_s : forall n, mok NOX (fun _ => True) (zcalloc_s n).
Proof. intros. unfold zcalloc_s. mokt. Qed.
#[local] Hint Resolve mok_zcalloc_s : mokdb.
Lemma mok_try_free_s : forall p, mok NOX (fun _ => True) (try_free_s p).
Proof. intros. unfold try_free_s. mokt. Qed.
#[local] Hint Resolve mok_try_free_s : mokdb.
Lemma mok_dalloc_s : forall wb ml, mok NOX (fun _ => True) (dalloc_s wb ml).
Proof. intros. unfold dalloc_s. mokt. Qed.
#[local] Hint Resolve mok_dalloc_s : mokdb.
Lemma mok_dfree_s : forall b, mok NOX (fun _ => True) (dfree_s b).
Proof. intros. unfold dfree_s. mokt. Qed.
#[local] Hint Resolve mok_dfree_s : mokdb.

Section Zc.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Local Notation zc := (rzc_spec cu u2win).

Lemma mok_dinit : forall a b c d, mok NOX (fun _ => True) (zc_dinit zc a b c d).
Proof. intros. unfold rzc_spec. cbn [zc_dinit]. mokt. Qed.
Lemma mok_dcall : forall d i r f, mok NOX (fun _ => True) (zc_dcall zc d i r f).
Proof. intros. unfold rzc_spec. cbn [zc_dcall]. mokt. Qed.
Lemma mok_dend : forall d, mok NOX (fun _ => True) (zc_dend zc d).
Proof. intros. unfold rzc_spec. cbn [zc_dend]. mokt. Qed.
Lemma mok_iinit : forall w, mok NOX (fun _ => True) (zc_iinit zc w).
Proof. intros. unfold rzc_spec. cbn [zc_iinit]. mokt. Qed.
Lemma mok_icall : forall i inb ao fl, mok NOX (fun _ => True) (zc_icall zc i inb ao fl).
Proof. intros. unfold rzc_spec. cbn [zc_icall]. mokt. Qed.
Lemma mok_iend : forall i, mok NOX (fun _ => True) (zc_iend zc i).
Proof. intros. unfold rzc_spec. cbn [zc_iend]. mokt. Qed.
Lemma mok_compress2 : forall s r l, mok NOX (fun _ => True) (zc_compress2 zc s r l).
Proof. intros. unfold rzc_spec. cbn [zc_compress2]. mokt. Qed.
Lemma mok_uncompress2 : forall s r, mok NOX (fun _ => True) (zc_uncompress2 zc s r).
Proof. intros. unfold rzc_spec. cbn [zc_uncompress2]. mokt. Qed.

(** the harness program returns 0 (ZL2W/RtExit02G at OK := mok NOX) *)
Theorem mok_rt_prog_s : forall fuel d, mok NOX (fun r => r = 0) (rt_prog_s cu u2win fuel d).
Proof.
  intros fuel d. unfold rt_prog_s.
  apply (OK_rt_fuzz_one reff zc (fun A Q m => mok NOX Q m)).
  - intros A Q a H. exact (mok_ret NOX Q a H).
  - intros A B m f Q1 Q2 H1 H2. exact (mok_bind NOX m f Q1 Q2 H1 H2).
  - intros A Q. exact (mok_unr NOX Q).
  - intros A Q. exact (mok_unr NOX Q).
  - exact mok_g_malloc_s.
  - exact mok_g_free_s.
  - exact mok_s_open.
  - exact mok_s_read.
  - exact mok_s_close.
  - exact mok_s_fstat.
  - exact mok_s_getcwd.
  - exact mok_dinit.
  - exact mok_dcall.
  - exact mok_dend.
  - exact mok_iinit.
  - exact mok_icall.
  - exact mok_iend.
  - exact mok_compress2.
  - exact mok_uncompress2.
Qed.
End Zc.

(** ** 5. target_run returns 0 or 2 when every call returns 0 *)
Section Run.
Variable fz : list Z -> @M St Z.
Hypothesis Hfz : forall d, mok NOX (fun r => r = 0) (fz d).

Lemma mok_run_calls : forall d n rc, rc = 0 -> mok NOX (fun r => r = 0) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Target_rt.run_calls_g OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Zlib_iface.lops fz d n rc).
Proof.
  intros d n. induction n as [|n IH]; intros rc Hrc; cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Target_rt.run_calls_g].
  - cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Zlib_iface.lops OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Target.ops OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.ZTarget.ret]. apply (mok_ret NOX). exact Hrc.
  - cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Zlib_iface.lops OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Target.ops OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.ZTarget.ret OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.ZTarget.bind OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.ZTarget.out_stdout].
    apply (mok_bind NOX _ _ (fun r => r = 0)); [apply Hfz|]. intros rc' Hrc'.
    apply (mok_bindT NOX); [apply mok_stdout_vprintf|]. intros _. apply IH. exact Hrc'.
Qed.

Lemma mok_run_g : forall cfg payload, mok NOX (fun r => r = 0 \/ r = 2) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Target_rt.run_g fz cfg payload).
Proof.
  intros cfg payload. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Target_rt.run_g, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Target_rt.target_run_g. cbv zeta.
  cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Zlib_iface.lops OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Target.ops OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.ZTarget.ret OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.ZTarget.bind OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.ZTarget.lib_malloc OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.ZTarget.lib_free].
  apply (mok_bindT NOX).
  { destruct (zlength payload =? 0); [apply (mok_ret NOX); exact I|].
    apply (mok_bindT NOX); [apply mok_raw_malloc|]. intros r. apply (mok_ret NOX). exact I. }
  intros [owned|]; cbv beta iota.
  - apply (mok_bind NOX _ _ (fun r => r = 0)); [apply mok_run_calls; reflexivity|]. intros rc ->. cbv beta.
    apply (mok_bindT NOX).
    + destruct owned as [q|]; cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Target.lib_free_opt]; [apply mok_raw_free| apply (mok_ret NOX); exact I].
    + intros _. apply (mok_ret NOX). left. reflexivity.
  - apply (mok_ret NOX). right. reflexivity.
Qed.
End Run.

(** ** 6. The whole program: its one exit carries 0 or 2 *)
Lemma mok_exit_model : forall code, code = 0 \/ code = 2 ->
  mok P02 (fun _ => True) (Driver.exit_model (Driver.io_S gs ss) code).
Proof.
  intros code Hc. unfold Driver.exit_model. apply (mok_bindT P02).
  - apply (mok_monoP NOX P02); [exact NOX_P02|]. cbn [Driver.io_exit Driver.io_S]. apply mok_stdout_exit_flush.
  - intros _. apply (mok_sys P02); [exact Hc| intros; exact I].
Qed.

Theorem mok_rt_whole : forall fuel argv, mok P02 (fun _ => True) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtWire131.rt_whole fuel argv).
Proof.
  intros fuel argv. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtWire131.rt_whole. apply (mok_bindT P02); [apply (mok_sys P02); [exact I| intros; exact I]|].
  intros _. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtWire131.rt_main_exit. apply (mok_bind P02 _ _ (fun r => r = 0 \/ r = 2)).
  - apply (mok_monoP NOX P02); [exact NOX_P02|]. apply mok_main.
    + exact mok_raw_malloc.
    + exact mok_raw_free.
    + intros b. unfold Prog.alloc_init. apply (mok_ret NOX). exact I.
    + intros c p. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtWire131.rt_run. apply mok_run_g. intros d. apply mok_rt_prog_s.
    + unfold Prog.alloc_count. apply (mok_ret NOX). reflexivity.
  - intros code Hc. apply mok_exit_model. exact Hc.
Qed.

(** the tsafe form the exit lemma takes *)
Corollary tsafe_rt_whole_P02 : forall fuel argv s mo,
  tsafe nstep_rt (fun n _ => P02 n) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtWire131.rt_whole fuel argv s) mo.
Proof. intros fuel argv s mo. exact (tok_tsafe P02 _ _ nstep_rt mo (mok_rt_whole fuel argv s)). Qed.

End Inst.
