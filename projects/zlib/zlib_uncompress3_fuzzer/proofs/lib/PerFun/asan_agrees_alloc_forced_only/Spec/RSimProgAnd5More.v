(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/StepB.v, SHA-256
   481537c71702f67be3b826a01df3d208936ddc5d3d941f66beba2b56efbea314 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/EquivShared.v, SHA-256
   00f5040c71b31a6f131fd365871ae6348211f5579f34ab03ce781508ecc86be9 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/MSafeP.v, SHA-256
   3f7479afaada8293cc2d25f9c6224f9c8b261aff659216991bb45dce6186abde and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/TargetSafe.v, SHA-256
   fd46611c9950aefe937ab6924c2dcd0a0aae01be2d380fc8855b0b91b094fd4e and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/EquivProg.v, SHA-256
   3734477cd73751b54c2c20b9a51ded0852435a4463b4c393df57df11a2c3d450 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/RSimProg.v, SHA-256
   545b749b804b33ba663b144a36c1f562fc9f1d113b72f66fd41b7a90457369cb and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_Logic.v, SHA-256
   228e89db16d29ff59298b5b6d7482578580f395a79193c5899f796b0934698e2 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/CLogic.v, SHA-256
   794ce967512552c492668a436fcb43d78bbfe88d886c9c4f91348c7e05ddcf24 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/JLedger.v, SHA-256
   96285351616772e25b807075931c0a33817d8a1eedbee9c90956a822ec6be9fd and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_PStdio.v, SHA-256
   737ae06e37ed1af59e157c7621f590259ceddee64b91886f244c9b35b9f6aca7; 10 files joined in one, each a module with its old
   name; the library's path; names of files that are joined now; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/RSimProgAnd9More.v, SHA-256
   0631b4378705a9cfc20ef77f37649d9e3211520ccb4f85312864a97e46f0f405 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_SumAndSizeHist.v, SHA-256
   092936d03c06911746833e5da57dd0ad1746cecd29baf2d001e98415ed3a75c3; 6 modules of those files joined in this one;
   lemmas, definitions and tactics that nothing uses left out; loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/RSimProgAnd5More.v, SHA-256
   81186c80ec9c99c125fc4970caa0a0db1c480126e9c4029b47596f901ba9e487; with the module paths of this target. *)
(* 6 modules, each named after the file that it was; other files name them RSimProgAnd5More.<module>: EquivShared,
   EquivProg, LB_Sum, SizeHist, RSimProg, LB_PStdio. *)
From Stdlib Require Strings.String ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool Sorting.Permutation.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.Fs LinuxProcessSem.State LinuxProcessSem.Specs LinuxProcessSem.Run.
From stdpp Require gmap.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec ITree Nodes Decode CTree.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Prelim
  StdioAnd5More
  STree MallocAnd3More Harness AsanProgDepsAnd2More RSimAnd8More MI_Inv LB_Inv CRSimAnd7More KStepAnd2More Prog.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require MI_Inv_general.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  Printf_piecesAnd4More.

Module EquivShared.
Import Stdlib.Strings.String.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Sorting.Permutation.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.Fs
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.MachineSteps_MStateAndPropExec.PropExec.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.MachineSteps_MStateAndPropExec.MState.
Import ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode.
Import Prelim StdioAnd5More.Monad StdioAnd5More.MSafe StdioAnd5More.Sim StdioAnd5More.MPaths STree
  MallocAnd3More.Malloc StdioAnd5More.Stdio
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.Harness
  AsanProgDepsAnd2More.Adapter StdioAnd5More.Driver RSimAnd8More.StepB.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

Local Notation M := StdioAnd5More.Monad.M.

Section FsimEq.
Context {StG StC : Type}.
Variables (debtG : StG -> list event) (debtC : StC -> list event).
Variable stepG : node -> Model -> resp -> Model -> list event -> Prop.
Local Notation rel := (rel StG StC).
Local Notation fsim := (fsim debtG debtC stepG).

Definition fsimeq {A} (R : rel) (mG : M StG A) (mC : M StC A) (Q : A -> rel) : Prop :=
  fsim R mG mC (fun a b sG moG sC moC => a = b /\ Q a sG moG sC moC).

End FsimEq.


Definition E1 (l : list Z) : list event := map (WriteEv (Z_to_bv 64 1)) (to_bytes l).
Definition E2 (l : list Z) : list event := map (WriteEv (Z_to_bv 64 2)) (to_bytes l).
Lemma to_bytes_length : forall l, length (to_bytes l) = length l.
Proof. intros. unfold to_bytes. apply length_map. Qed.
Definition PIECE_MAX : Z := 1048576.

Section Det.
Context {St : Type}.
Context {stp : node -> Model -> resp -> Model -> list event -> Prop}.

Definition detio {A} (t : itree node (exc (A * St))) (mo : Model) (P : list event -> A -> St -> Prop) : Prop :=
  exists tr a s', tpath stp t mo tr (Ok (a, s')) mo /\ P tr a s'
    /\ (forall tr' x mo', tpath stp t mo tr' x mo' -> x = Ok (a, s') /\ mo' = mo /\ tr' = tr)
    /\ (forall tr', ~ texit stp nexit t mo tr').

End Det.

Section StdioChar.
Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
Hypothesis get_set : forall v s, get_so (set_so v s) = v.
Hypothesis set_set : forall v w s, set_so v (set_so w s) = set_so v s.
Hypothesis set_get : forall s, set_so (get_so s) s = s.
Context {stp : node -> Model -> resp -> Model -> list event -> Prop}.
Hypothesis st_sub : forall n mo r mo' e, ~ nf_node n -> stp n mo r mo' e -> nstep n mo r mo' e.
Hypothesis st_same : forall n mo r e, ~ nf_node n -> nstep n mo r mo e -> stp n mo r mo e.
Local Notation detio := (detio (stp:=stp)).

Lemma to_bytes_skipn : forall n l, to_bytes (skipn n l) = skipn n (to_bytes l).
Proof. intros n l. unfold to_bytes. rewrite skipn_map. reflexivity. Qed.
Lemma to_bytes_app : forall a b, to_bytes (a ++ b) = to_bytes a ++ to_bytes b.
Proof. intros. unfold to_bytes. apply map_app. Qed.

Lemma iov_advance_concat : forall iov cnt, (length iov <= 2)%nat -> 0 <= cnt <= Z.of_nat (length (concat iov)) ->
  concat (map to_bytes (iov_advance iov cnt)) = skipn (Z.to_nat cnt) (concat (map to_bytes iov))
  /\ (length (iov_advance iov cnt) <= 2)%nat.
Proof.
  intros iov cnt Hl Hc. destruct iov as [|a [|b [|c rest]]]; cbn in Hl, Hc |- *; [| | |lia].
  - split; [destruct (Z.to_nat cnt); reflexivity| lia].
  - rewrite !app_nil_r. split; [apply to_bytes_skipn| cbn; lia].
  - rewrite app_nil_r in *. rewrite length_app in Hc. destruct (Z.ltb_spec (zlength a) cnt); cbn; rewrite ?app_nil_r.
    + unfold zlength in *. split; [|lia]. rewrite to_bytes_skipn, skipn_app, to_bytes_length.
      replace (skipn (Z.to_nat cnt) (to_bytes a)) with (@nil byte) by (symmetry; apply skipn_all2; rewrite to_bytes_length; lia).
      cbn. f_equal. lia.
    + unfold zlength in *. split; [|lia]. rewrite to_bytes_skipn, skipn_app, to_bytes_length.
      replace (Z.to_nat cnt - length a)%nat with 0%nat by lia. reflexivity.
Qed.

Lemma length_concat_to_bytes' : forall iov, length (concat (map to_bytes iov)) = length (concat iov).
Proof. induction iov as [|a iov IH]; cbn; [reflexivity|]. rewrite !length_app, to_bytes_length, IH. reflexivity. Qed.

Lemma stdio_write_loop_det : forall fuel fd iov (st : St) mo,
  (length (concat (map to_bytes iov)) < fuel)%nat -> (length iov <= 2)%nat -> Z.of_nat (length (concat (map to_bytes iov))) < 2^63 ->
  detio (stdio_write_loop (St:=St) fuel fd iov st) mo
        (fun tr _ s' => s' = st /\ tr = map (WriteEv (Z_to_bv 64 fd)) (concat (map to_bytes iov))).
Proof.
  induction fuel as [|fuel IH]; intros fd iov st mo Hf Hl Hb; [lia|]. cbn [stdio_write_loop].
  set (all := concat (map to_bytes iov)) in *. set (T := Z.of_nat (length all)) in *.
  assert (Htot : iov_total iov = T). { unfold iov_total, zlength. subst T all. rewrite length_concat_to_bytes'. reflexivity. }
  rewrite Htot.
  assert (Hans : forall rsp mo' evs, stp (NWritev fd (map to_bytes iov)) mo rsp mo' evs ->
            mo' = mo /\ exists k, 0 <= k <= T /\ (k = T \/ 1 <= k < T) /\ dec_writev T rsp = Some k /\
                             evs = map (WriteEv (Z_to_bv 64 fd)) (firstn (Z.to_nat k) all)).
  { intros rsp mo' evs Hst. apply st_sub in Hst; [|cbn; tauto]. pose proof (nstep_dec_writev fd (map to_bytes iov) mo rsp mo' evs ltac:(fold all T; lia) Hst) as (k & Hd & Hk & -> & ->).
    fold all in Hd, Hk |- *. fold T in Hd, Hk. split; [reflexivity|]. exists k. split; [lia|]. split; [lia|]. split; [exact Hd| reflexivity]. }
  assert (HstF : stp (NWritev fd (map to_bytes iov)) mo (eff0 (Z_to_bv 64 T)) mo (map (WriteEv (Z_to_bv 64 fd)) all)).
  { apply st_same; [cbn; tauto|]. cbn [nstep]. split; [reflexivity|]. fold all. fold T. destruct (Z.eqb_spec T 0) as [E|NE].
    - split; [rewrite E; reflexivity|]. subst T. destruct all; [reflexivity| cbn in E; lia].
    - exists T. split; [lia|]. split; [reflexivity|]. subst T. rewrite Nat2Z.id, firstn_all. reflexivity. }
  assert (HdF : dec_writev T (eff0 (Z_to_bv 64 T)) = Some T).
  { unfold dec_writev, dec_count, dec_count0, eff0. rewrite unsigned_lit by lia. destruct (Z.eqb_spec T 0) as [E|NE].
    - rewrite E. reflexivity.
    - replace (1 <=? T) with true by (symmetry; apply Z.leb_le; lia). rewrite Z.leb_refl. reflexivity. }
  exists (map (WriteEv (Z_to_bv 64 fd)) all), tt, st. split; [|split; [auto|split]].
  - apply tpath_mbind_ok. exists (map (WriteEv (Z_to_bv 64 fd)) all), T, st, mo, []. split; [apply tpath_msys_ok; exists (eff0 (Z_to_bv 64 T)); auto|].
    rewrite Z.eqb_refl, app_nil_r. split; [apply tpath_mret; auto| reflexivity].
  - intros tr' x mo' Hp. apply tpath_mbind_any in Hp as [[Hp ->]|(tr1 & cnt & s1 & mo1 & tr2 & Hp1 & Hp2 & ->)].
    + exfalso. apply tpath_msys_any in Hp as (rsp & Hst & E). destruct (Hans _ _ _ Hst) as (_ & k & _ & _ & Hd & _). rewrite Hd in E. discriminate.
    + apply tpath_msys_ok in Hp1 as (rsp & Hst & Hd & ->). destruct (Hans _ _ _ Hst) as (-> & k & Hk & Hcase & Hd' & ->).
      rewrite Hd in Hd'. injection Hd' as <-.
      destruct (Z.eqb_spec cnt T) as [->|NE].
      * apply tpath_mret in Hp2 as (-> & -> & ->). rewrite app_nil_r. subst T. rewrite Nat2Z.id, firstn_all. auto.
      * destruct Hcase as [->|Hlt]; [congruence|].
        destruct (iov_advance_concat iov cnt Hl ltac:(fold all T; rewrite <- length_concat_to_bytes'; fold all; lia)) as [Ec Hl'].
        fold all in Ec.
        assert (Hlen' : length (concat (map to_bytes (iov_advance iov cnt))) = (length all - Z.to_nat cnt)%nat).
        { rewrite Ec, length_skipn. reflexivity. }
        destruct (IH fd (iov_advance iov cnt) st mo ltac:(rewrite Hlen'; lia) Hl' ltac:(rewrite Hlen'; lia)) as (trI & [] & sI & _ & [-> ->] & HuI & _).
        destruct (HuI _ _ _ Hp2) as (-> & -> & ->). rewrite Ec, <- map_app, firstn_skipn. auto.
  - intros tr' Hx. apply texit_mbind in Hx as [Hx|(tr1 & cnt & s1 & mo1 & tr2 & Hp1 & Hx2 & ->)].
    + exact (texit_msys_nonexit (NWritev fd (map to_bytes iov)) _ _ _ _ I Hx).
    + apply tpath_msys_ok in Hp1 as (rsp & Hst & Hd & ->). destruct (Hans _ _ _ Hst) as (-> & k & Hk & Hcase & Hd' & ->).
      rewrite Hd in Hd'. injection Hd' as <-.
      destruct (Z.eqb_spec cnt T) as [->|NE]; [exact Hx2|].
      destruct Hcase as [->|Hlt]; [congruence|].
      destruct (iov_advance_concat iov cnt Hl ltac:(fold all T; rewrite <- length_concat_to_bytes'; fold all; lia)) as [Ec Hl']. fold all in Ec.
      assert (Hlen' : length (concat (map to_bytes (iov_advance iov cnt))) = (length all - Z.to_nat cnt)%nat).
      { rewrite Ec, length_skipn. reflexivity. }
      destruct (IH fd (iov_advance iov cnt) st mo ltac:(rewrite Hlen'; lia) Hl' ltac:(rewrite Hlen'; lia)) as (trI & aI & sI & _ & _ & _ & HxI).
      exact (HxI _ Hx2).
Qed.

Lemma stdio_write_det : forall fd buf s (st : St) mo, zlength buf + zlength s <= WRITE_MAX ->
  detio (stdio_write (St:=St) fd buf s st) mo (fun tr _ s' => s' = st /\ tr = map (WriteEv (Z_to_bv 64 fd)) (to_bytes (buf ++ s))).
Proof.
  intros fd buf s st mo Hlen. unfold stdio_write.
  destruct (Z.ltb_spec WRITE_MAX (zlength buf + zlength s)); [lia|].
  set (iov := match buf with [] => [s] | _ :: _ => [buf; s] end).
  assert (Hc : concat (map to_bytes iov) = to_bytes (buf ++ s)). { subst iov. destruct buf; cbn; rewrite ?app_nil_r, ?to_bytes_app; reflexivity. }
  assert (Hl : (length iov <= 2)%nat) by (subst iov; destruct buf; cbn; lia).
  rewrite <- Hc. apply stdio_write_loop_det; [| exact Hl|]; rewrite Hc, to_bytes_length, length_app; unfold zlength, WRITE_MAX in *; lia.
Qed.

Let upd_so := (upd_so get_so set_so).
Let rd_so := (rd_so (St:=St) get_so).

End StdioChar.

Local Open Scope list_scope. Local Open Scope Z_scope.

Definition diag_short (d : diag_msg) : Prop :=
  match d with
  | DUsage a | DCannotOpen a | DReadError a => zlength a <= PIECE_MAX
  | _ => True
  end.
End EquivShared.

Module EquivProg.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool Stdlib.Sorting.Permutation.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.Fs
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.MachineSteps_MStateAndPropExec.PropExec.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.MachineSteps_MStateAndPropExec.MState.
Import ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode.
Import Prelim StdioAnd5More.Monad StdioAnd5More.MSafe StdioAnd5More.Sim StdioAnd5More.MPaths
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.Harness
  AsanProgDepsAnd2More.Adapter StdioAnd5More.Driver StdioAnd5More.Stdio RSimAnd8More.StepB EquivShared.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

Local Notation M := StdioAnd5More.Monad.M.

Section DriverSim.
Context {St ptr : Type}.
Variables (debtG debtC : St -> list event).
Variable stepG : node -> Model -> resp -> Model -> list event -> Prop.
Variables (ioG ioC : IOStyle St).
Variable drv_malloc : Z -> M St (option ptr).
Variable drv_free : ptr -> M St unit.
Variables (rsG rsC : Z).
Variable alloc_init : Z -> M St unit.
Variables (runG runC : Z -> list Z -> M St Z).
Variable alloc_count : M St Z.
Variables (R0 R1 : list ptr -> rel St St).
Local Notation fsimeq := (fsimeq debtG debtC stepG).

Hypothesis H01 : forall X sG moG sC moC, R0 X sG moG sC moC -> R1 X sG moG sC moC.
Hypothesis Hdm0 : forall X n, 0 <= n ->
  fsimeq (R0 X) (drv_malloc n) (drv_malloc n)
         (fun r => match r with Some p => fun sG moG sC moC => R0 (p :: X) sG moG sC moC /\ n < 2^63 | None => R0 X end).
Hypothesis Hdf0 : forall X p, fsimeq (R0 (p :: X)) (drv_free p) (drv_free p) (fun _ => R0 X).
Hypothesis Hdf1 : forall X p, fsimeq (R1 (p :: X)) (drv_free p) (drv_free p) (fun _ => R1 X).
Hypothesis Hperm0 : forall X Y sG moG sC moC, Permutation X Y -> R0 X sG moG sC moC -> R0 Y sG moG sC moC.
Hypothesis Hdiag0 : forall X d, diag_short d -> fsimeq (R0 X) (io_diag ioG d) (io_diag ioC d) (fun _ => R0 X).
Hypothesis Hinit : forall X bm, fsimeq (R0 X) (alloc_init bm) (alloc_init bm) (fun _ => R0 X).
Hypothesis Hcount : forall X, fsimeq (R1 X) alloc_count alloc_count (fun _ => R1 X).
Hypothesis Hrun : forall X cfg payload, fsimeq (R1 X) (runG cfg payload) (runC cfg payload) (fun _ => R1 X).
Hypothesis Hopen : forall X path, fsimeq (R0 X) (msys (NOpen path) dec_open) (msys (NOpen path) dec_open) (fun _ => R0 X).
Hypothesis Hclose : forall X fd, fsimeq (R0 X) (msys (NClose fd) dec_close) (msys (NClose fd) dec_close) (fun _ => R0 X).
Hypothesis Hread : forall X fd bufG bufC cnt, 0 <= cnt < 2^64 ->
  fsimeq (R0 X) (msys (NRead fd bufG cnt) (dec_read bufG cnt)) (msys (NRead fd bufC cnt) (dec_read bufC cnt))
         (fun a => match a with RdData bs => fun sG moG sC moC => R0 X sG moG sC moC /\ zlength bs <= cnt | RdErr _ => R0 X end).

Lemma zlength_app' {A} (l1 l2 : list A) : zlength (l1 ++ l2) = zlength l1 + zlength l2.
Proof. unfold zlength. rewrite length_app. lia. Qed.
Lemma zlength_u8s' : forall bs, zlength (u8s_of_bytes bs) = zlength bs.
Proof. intros. unfold u8s_of_bytes, zlength. rewrite length_map. reflexivity. Qed.

End DriverSim.


Lemma with_fds_self : forall mo, with_fds (m_fds mo) mo = mo.
Proof. intros [[t p] ? ? ? ? ? ?]. reflexivity. Qed.

Lemma nstep_open_xfer : forall path moG rsp moG' evs moC,
  nstep (NOpen path) moG rsp moG' evs -> m_fds moG = m_fds moC -> m_fs moG = m_fs moC ->
  nstep (NOpen path) moC rsp (with_fds (m_fds moG') moC) evs /\ moG' = with_fds (m_fds moG') moG.
Proof.
  intros path moG rsp moG' evs moC H Ef Es. cbn [nstep] in H |- *. destruct H as [-> H].
  rewrite <- Es.
  destruct (path_max <=? length path)%nat; [destruct H as [-> ->]; rewrite (with_fds_self moG), Ef, with_fds_self; repeat split; reflexivity|].
  destruct path as [|c p]; [destruct H as [-> ->]; rewrite (with_fds_self moG), Ef, with_fds_self; repeat split; reflexivity|].
  assert (OR : forall ent, open_result moG ent rsp moG' -> open_result moC ent rsp (with_fds (m_fds moG') moC) /\ moG' = with_fds (m_fds moG') moG).
  { intros ent [(e & He & -> & ->)|(Hlk & -> & ->)].
    - rewrite (with_fds_self moG), Ef, with_fds_self. split; [left; exists e; auto| reflexivity].
    - split; [right|reflexivity]. unfold open_result. rewrite !m_fds_with_fds, <- Ef. repeat split; auto. }
  destruct (Open.path_is_dirref (c :: p)); [split; [split; [reflexivity| exact (proj1 (OR _ H))]| exact (proj2 (OR _ H))]|].
  destruct (Fs.fs_lookup (m_fs moG) (c :: p)); [|destruct H as [-> ->]; rewrite (with_fds_self moG), Ef, with_fds_self; repeat split; reflexivity].
  split; [split; [reflexivity| exact (proj1 (OR _ H))]| exact (proj2 (OR _ H))].
Qed.

Lemma nstep_close_xfer : forall fd moG rsp moG' evs moC,
  nstep (NClose fd) moG rsp moG' evs -> m_fds moG = m_fds moC ->
  nstep (NClose fd) moC rsp (with_fds (m_fds moG') moC) evs /\ moG' = with_fds (m_fds moG') moG.
Proof.
  intros fd moG rsp moG' evs moC (-> & Hfd & H) Ef. cbn [nstep]. rewrite <- Ef.
  destruct (fd_lookup (m_fds moG) (Z_to_bv 64 fd)); destruct H as [-> ->]; rewrite ?m_fds_with_fds; [|rewrite (with_fds_self moG), Ef, with_fds_self]; repeat split; auto; lia.
Qed.

Lemma nstep_read_xfer : forall fd bufG bufC cnt moG rsp moG' evs moC,
  nstep (NRead fd bufG cnt) moG rsp moG' evs -> m_fds moG = m_fds moC -> m_fs moG = m_fs moC ->
  exists rspC, nstep (NRead fd bufC cnt) moC rspC (with_fds (m_fds moG') moC) evs /\ moG' = with_fds (m_fds moG') moG
    /\ dec_read bufC cnt rspC = dec_read bufG cnt rsp.
Proof.
  intros fd bufG bufC cnt moG rsp moG' evs moC [-> H] Ef Es. cbn [nstep]. rewrite <- Ef, <- Es.
  destruct (fd_lookup (m_fds moG) (Z_to_bv 64 fd)) as [[ch|p off|p off|p off|p off| |sk|id wr|dnr dnw| |id side st|ctx|fam|id af]|].
  - destruct H.
  - destruct (Fs.fs_lookup (m_fs moG) p) as [data|]; [|destruct H]. destruct H as [-> ->].
    eexists. split; [split; [reflexivity|]; split; [reflexivity| rewrite m_fds_with_fds; reflexivity]|]. split; [rewrite m_fds_with_fds; reflexivity|].
    unfold dec_read. cbn. unfold Uaccess.delivered_writes. destruct (Fs.file_read data off (Z_to_bv 64 cnt)); cbn; [reflexivity|].
    rewrite !bv_eqb_refl. reflexivity.
  - destruct H.
  - destruct H.
  - destruct H.
  - destruct H as [-> ->]. exists (efferr EISDIR). rewrite (with_fds_self moG), Ef, with_fds_self. repeat split; reflexivity.
  - destruct H.
  - destruct H.
  - destruct H.
  - destruct H.
  (* linux-process-semantics' four fd kinds (FdStream / FdEventfd / FdDgram / FdAnon): the NRead step has none on them
     (Lib/Nodes: Some _ => False) *)
  - destruct H.
  - destruct H.
  - destruct H.
  - destruct H.
  - destruct H as [-> ->]. exists (efferr EBADF). rewrite (with_fds_self moG), Ef, with_fds_self. repeat split; reflexivity.
Qed.
End EquivProg.

Module LB_Sum.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia
  Stdlib.Sorting.Permutation.
Import stdpp.gmap.
Import MI_Inv_general.MI_Inv.
Import STree MallocAnd3More.Malloc
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MI_Inv
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.LB_Inv.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.


Lemma zsum_nil : zsum [] = 0. Proof. reflexivity. Qed.
Lemma zsum_cons x l : zsum (x :: l) = x + zsum l. Proof. reflexivity. Qed.
Lemma zsum_app l1 l2 : zsum (l1 ++ l2) = zsum l1 + zsum l2.
Proof. induction l1 as [|x l1 IH]; [cbn [app]; rewrite zsum_nil; lia|]. cbn [app]. rewrite !zsum_cons, IH. lia. Qed.

Lemma zsum_perm l l' : Permutation l l' -> zsum l = zsum l'.
Proof. induction 1; rewrite ?zsum_cons; lia. Qed.

Lemma zsum_map_perm {A} (f : A -> Z) l l' : Permutation l l' -> zsum (map f l) = zsum (map f l').
Proof. intros P. apply zsum_perm. apply Permutation_map. exact P. Qed.

Lemma zsum_map_ext {A} (f g : A -> Z) l : (forall x, In x l -> f x = g x) -> zsum (map f l) = zsum (map g l).
Proof. intros H. f_equal. apply map_ext_in. exact H. Qed.

Lemma zsum_map_le {A} (f g : A -> Z) l : (forall x, In x l -> f x <= g x) -> zsum (map f l) <= zsum (map g l).
Proof.
  induction l as [|x l IH]; intros H; cbn [map]; [rewrite zsum_nil; lia|]. rewrite !zsum_cons.
  pose proof (H x (or_introl eq_refl)). assert (zsum (map f l) <= zsum (map g l)) by (apply IH; intros y Hy; apply H; right; exact Hy). lia.
Qed.

Lemma zsum_map_nonneg {A} (f : A -> Z) l : (forall x, In x l -> 0 <= f x) -> 0 <= zsum (map f l).
Proof. intros H. induction l as [|x l IH]; cbn [map]; [rewrite zsum_nil; lia|]. rewrite zsum_cons. pose proof (H x (or_introl eq_refl)). assert (0 <= zsum (map f l)) by (apply IH; intros y Hy; apply H; right; exact Hy). lia. Qed.

Lemma zsum_map_add {A} (f g : A -> Z) l : zsum (map (fun x => f x + g x) l) = zsum (map f l) + zsum (map g l).
Proof. induction l as [|x l IH]; cbn [map]; [rewrite !zsum_nil; reflexivity|]. rewrite !zsum_cons, IH. lia. Qed.

Lemma zsum_map_mul {A} (k : Z) (f : A -> Z) l : zsum (map (fun x => k * f x) l) = k * zsum (map f l).
Proof. induction l as [|x l IH]; cbn [map]; [rewrite !zsum_nil; lia|]. rewrite !zsum_cons, IH. lia. Qed.

Lemma zsum_map_const {A} (k : Z) (l : list A) : zsum (map (fun _ => k) l) = k * zlen l.
Proof. unfold zlen. induction l as [|x l IH]; cbn [map length]; [rewrite zsum_nil; lia|]. rewrite zsum_cons, IH. lia. Qed.

Lemma zsum_map_filter {A} (p : A -> bool) (f : A -> Z) l :
  zsum (map f (List.filter p l)) = zsum (map (fun x => if p x then f x else 0) l).
Proof. induction l as [|x l IH]; cbn [map List.filter]; [reflexivity|]. destruct (p x); cbn [map]; rewrite ?zsum_cons, IH; lia. Qed.

Lemma zsum_flat_map {A B} (g : A -> list B) (f : B -> Z) l :
  zsum (map f (flat_map g l)) = zsum (map (fun a => zsum (map f (g a))) l).
Proof. induction l as [|x l IH]; cbn [map flat_map]; [reflexivity|]. rewrite map_app, zsum_app, zsum_cons, IH. reflexivity. Qed.

Lemma zsum_map_remove {A} (eq_dec : forall x y : A, {x = y} + {x <> y}) (g : A -> Z) y l :
  In y l -> (forall x, In x l -> 0 <= g x) -> exists l', Permutation l (y :: l') /\ zsum (map g l) = g y + zsum (map g l').
Proof.
  intros Hin Hg. apply in_split in Hin as (l1 & l2 & ->). exists (l1 ++ l2). split; [apply Permutation_sym; apply Permutation_middle|].
  rewrite !map_app, !zsum_app. cbn [map]. rewrite zsum_cons. lia.
Qed.

Lemma zsum_inj_le {A B} (eqB : forall x y : B, {x = y} + {x <> y}) (f : A -> Z) (g : B -> Z) (h : A -> B) :
  forall (l1 : list A) (l2 : list B),
  List.NoDup l1 -> (forall x, In x l1 -> In (h x) l2 /\ f x <= g (h x)) ->
  (forall x y, In x l1 -> In y l1 -> h x = h y -> x = y) ->
  (forall y, In y l2 -> 0 <= g y) ->
  zsum (map f l1) <= zsum (map g l2).
Proof.
  induction l1 as [|a l1 IH]; intros l2 ND H INJ POS; cbn [map].
  - rewrite zsum_nil. apply zsum_map_nonneg. exact POS.
  - rewrite zsum_cons. apply List.NoDup_cons_iff in ND as [NI ND].
    destruct (H a (or_introl eq_refl)) as [Hin Hle].
    destruct (zsum_map_remove eqB g (h a) l2 Hin POS) as (l2' & P & E). rewrite E.
    assert (IH' : zsum (map f l1) <= zsum (map g l2')).
    { apply IH; [exact ND| | intros x y Hx Hy; apply INJ; right; assumption| intros y Hy; apply POS; eapply Permutation_in; [apply Permutation_sym; exact P| right; exact Hy]].
      intros x Hx. destruct (H x (or_intror Hx)) as [Hin2 Hle2]. split; [| exact Hle2].
      pose proof (Permutation_in _ P Hin2) as [E2|Hin3]; [| exact Hin3].
      exfalso. apply NI. rewrite (INJ a x (or_introl eq_refl) (or_intror Hx) E2). exact Hx. }
    lia.
Qed.


Lemma zlen_nil {A} : zlen (@nil A) = 0. Proof. reflexivity. Qed.
Lemma zlen_cons {A} (x : A) l : zlen (x :: l) = 1 + zlen l. Proof. unfold zlen. cbn. lia. Qed.
Lemma zlen_app {A} (l1 l2 : list A) : zlen (l1 ++ l2) = zlen l1 + zlen l2. Proof. unfold zlen. rewrite length_app. lia. Qed.
Lemma zlen_nonneg {A} (l : list A) : 0 <= zlen l. Proof. unfold zlen. lia. Qed.
Lemma zlen_perm {A} (l l' : list A) : Permutation l l' -> zlen l = zlen l'. Proof. intros P. unfold zlen. rewrite (Permutation_length P). reflexivity. Qed.
Lemma zlen_map {A B} (f : A -> B) l : zlen (map f l) = zlen l. Proof. unfold zlen. rewrite length_map. reflexivity. Qed.

Lemma zcount_eq_zsum {A} (p : A -> bool) l : zcount p l = zsum (map (fun x => if p x then 1 else 0) l).
Proof. unfold zcount, zlen. induction l as [|x l IH]; cbn [map List.filter length]; [rewrite zsum_nil; reflexivity|]. destruct (p x); cbn [length]; rewrite ?zsum_cons, <- IH; lia. Qed.
Lemma zcount_nil {A} (p : A -> bool) : zcount p [] = 0. Proof. reflexivity. Qed.
Lemma zcount_cons {A} (p : A -> bool) x l : zcount p (x :: l) = (if p x then 1 else 0) + zcount p l.
Proof. rewrite !zcount_eq_zsum. cbn [map]. rewrite zsum_cons. reflexivity. Qed.
Lemma zcount_app {A} (p : A -> bool) l1 l2 : zcount p (l1 ++ l2) = zcount p l1 + zcount p l2.
Proof. rewrite !zcount_eq_zsum, map_app, zsum_app. reflexivity. Qed.
Lemma zcount_nonneg {A} (p : A -> bool) l : 0 <= zcount p l. Proof. unfold zcount. apply zlen_nonneg. Qed.
Lemma zcount_le_len {A} (p : A -> bool) l : zcount p l <= zlen l.
Proof. induction l as [|x l IH]; [cbv; discriminate|]. rewrite zcount_cons, zlen_cons. destruct (p x); lia. Qed.
Lemma zcount_perm {A} (p : A -> bool) l l' : Permutation l l' -> zcount p l = zcount p l'.
Proof. intros P. rewrite !zcount_eq_zsum. apply zsum_map_perm. exact P. Qed.
Lemma zcount_ext {A} (p q : A -> bool) l : (forall x, In x l -> p x = q x) -> zcount p l = zcount q l.
Proof. intros H. rewrite !zcount_eq_zsum. apply zsum_map_ext. intros x Hx. rewrite (H x Hx). reflexivity. Qed.
Lemma zcount_mono {A} (p q : A -> bool) l : (forall x, In x l -> p x = true -> q x = true) -> zcount p l <= zcount q l.
Proof.
  intros H. rewrite !zcount_eq_zsum. apply zsum_map_le. intros x Hx. specialize (H x Hx). destruct (p x); [rewrite H by reflexivity; lia| destruct (q x); lia].
Qed.
Lemma zcount_false {A} (p : A -> bool) l : (forall x, In x l -> p x = false) -> zcount p l = 0.
Proof. intros H. rewrite zcount_eq_zsum. induction l as [|x l IH]; cbn [map]; [apply zsum_nil|]. rewrite zsum_cons, (H x (or_introl eq_refl)), IH; [lia|]. intros y Hy; apply H; right; exact Hy. Qed.
Lemma zcount_inj_le {A B} (eqB : forall x y : B, {x = y} + {x <> y}) (p : A -> bool) (q : B -> bool) (h : A -> B) l1 l2 :
  List.NoDup l1 -> (forall x, In x l1 -> p x = true -> In (h x) l2 /\ q (h x) = true) ->
  (forall x y, In x l1 -> In y l1 -> p x = true -> p y = true -> h x = h y -> x = y) ->
  zcount p l1 <= zcount q l2.
Proof.
  intros ND H INJ. unfold zcount at 1. unfold zlen.
  transitivity (zsum (map (fun _ => 1) (List.filter p l1))); [rewrite zsum_map_const; unfold zlen; lia|].
  rewrite zcount_eq_zsum. apply (zsum_inj_le eqB (fun _ => 1) _ h).
  - apply List.NoDup_filter. exact ND.
  - intros x Hx. apply filter_In in Hx as [Hx Hp]. destruct (H x Hx Hp) as [Hin Hq]. rewrite Hq. auto with zarith.
  - intros x y Hx Hy. apply filter_In in Hx as [Hx Hp]. apply filter_In in Hy as [Hy Hq]. apply INJ; assumption.
  - intros y _. destruct (q y); lia.
Qed.


Section MTL.
Context `{Countable K} `{EqDecision K} {V : Type}.
Implicit Types m : gmap K V.

Lemma mtl_nodup m : List.NoDup (map_to_list m).
Proof. apply NoDup_ListNoDup. apply NoDup_map_to_list. Qed.
Lemma mtl_nodup_keys m : List.NoDup (map fst (map_to_list m)).
Proof. apply NoDup_ListNoDup. apply NoDup_fst_map_to_list. Qed.
Lemma mtl_in m k v : In (k, v) (map_to_list m) <-> m !! k = Some v.
Proof. rewrite <- list_elem_of_In. apply elem_of_map_to_list. Qed.
Lemma mtl_insert m k v : m !! k = None -> Permutation (map_to_list (<[k := v]> m)) ((k, v) :: map_to_list m).
Proof. intros Hk. apply map_to_list_insert. exact Hk. Qed.
Lemma mtl_delete m k v : m !! k = Some v -> Permutation (map_to_list m) ((k, v) :: map_to_list (delete k m)).
Proof. intros Hk. rewrite <- (insert_delete_id m k v Hk) at 1. apply map_to_list_insert. apply lookup_delete_eq. Qed.
Lemma mtl_insert_old m k v v0 : m !! k = Some v0 ->
  Permutation (map_to_list (<[k := v]> m)) ((k, v) :: map_to_list (delete k m)).
Proof. intros Hk. rewrite <- (insert_delete_eq m k v). apply map_to_list_insert. apply lookup_delete_eq. Qed.

Definition msum (f : K * V -> Z) m : Z := zsum (map f (map_to_list m)).
Lemma msum_insert f m k v : m !! k = None -> msum f (<[k := v]> m) = f (k, v) + msum f m.
Proof. intros Hk. unfold msum. rewrite (zsum_map_perm f _ _ (mtl_insert m k v Hk)). cbn [map]. apply zsum_cons. Qed.
Lemma msum_delete f m k v : m !! k = Some v -> msum f m = f (k, v) + msum f (delete k m).
Proof. intros Hk. unfold msum. rewrite (zsum_map_perm f _ _ (mtl_delete m k v Hk)). cbn [map]. apply zsum_cons. Qed.
Lemma msum_insert_old f m k v v0 : m !! k = Some v0 -> msum f (<[k := v]> m) = f (k, v) + msum f m - f (k, v0).
Proof. intros Hk. unfold msum. rewrite (zsum_map_perm f _ _ (mtl_insert_old m k v v0 Hk)). cbn [map]. rewrite zsum_cons. pose proof (msum_delete f m k v0 Hk) as E. unfold msum in E. lia. Qed.
Lemma msum_ext f g m : (forall k v, m !! k = Some v -> f (k, v) = g (k, v)) -> msum f m = msum g m.
Proof. intros Hfg. unfold msum. apply zsum_map_ext. intros [k v] Hin. apply Hfg. apply mtl_in. exact Hin. Qed.
Lemma msum_nonneg f m : (forall k v, m !! k = Some v -> 0 <= f (k, v)) -> 0 <= msum f m.
Proof. intros Hf. unfold msum. apply zsum_map_nonneg. intros [k v] Hin. apply Hf. apply mtl_in. exact Hin. Qed.
End MTL.
End LB_Sum.

Module SizeHist.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool Stdlib.Sorting.Permutation.
Import MI_Inv_general.MI_Inv.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MI_Inv
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.LB_Inv LB_Sum.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition itemsz (z : Z) : Prop := z = 24 \/ exists l, 0 <= l /\ z = 4 * (l + 1).
Definition YWs (L : list Z) : Prop := Forall itemsz L.
Definition bcs (z : Z) : Z := if z =? 24 then 1 else z / 4 - 1.
Definition BCs (L : list Z) : Z := zsum (map bcs L).
Definition N24s (L : list Z) : Z := zcount (fun z => z =? 24) L.
Definition N4s (L : list Z) : Z := zcount (fun z => z =? 4) L.

Definition HB : Z := 2^24 + 2.

Definition HISTOK (M : list Z) : Prop :=
  exists I Z, Permutation M (I ++ Z) /\ YWs I /\ BCs I <= HB /\ N4s I <= 2 * N24s I + 2 /\ (length Z <= 4)%nat.

Lemma BCs_cons z L : BCs (z :: L) = bcs z + BCs L. Proof. reflexivity. Qed.
Lemma N24s_cons z L : N24s (z :: L) = (if z =? 24 then 1 else 0) + N24s L. Proof. unfold N24s. rewrite zcount_cons. reflexivity. Qed.
Lemma N4s_cons z L : N4s (z :: L) = (if z =? 4 then 1 else 0) + N4s L. Proof. unfold N4s. rewrite zcount_cons. reflexivity. Qed.
Lemma bcs_kv l : 0 <= l -> bcs (4 * (l + 1)) = (if l =? 5 then 1 else l).
Proof. intros Hl. unfold bcs. destruct (Z.eqb_spec (4 * (l + 1)) 24); destruct (Z.eqb_spec l 5); lia. Qed.
Lemma bcs_24 : bcs 24 = 1. Proof. reflexivity. Qed.

Lemma HISTOK_intro I Z M : Permutation M (I ++ Z) -> YWs I -> BCs I <= HB -> N4s I <= 2 * N24s I + 2 -> (length Z <= 4)%nat -> HISTOK M.
Proof. intros. exists I, Z. repeat split; assumption. Qed.

Lemma HISTOK_amb n I Z : YWs I -> BCs I <= HB -> N4s I <= 2 * N24s I + 2 -> (length Z <= 3)%nat -> HISTOK (n :: I ++ Z).
Proof.
  intros HW HB0 H42 HL. apply (HISTOK_intro I (n :: Z)); auto; [| cbn; lia].
  apply Permutation_middle.
Qed.

Lemma zcount_items_lin (f : Z -> bool) (a b c : Z) I : YWs I ->
  (forall z, itemsz z -> (if f z then 1 else 0) <= a * (if z =? 4 then 1 else 0) + b * bcs z + c * (if z =? 24 then 1 else 0)) ->
  zcount f I <= a * N4s I + b * BCs I + c * N24s I.
Proof.
  induction I as [|z I IH]; intros HW Hf.
  - unfold N4s, N24s, BCs, zsum. rewrite !zcount_nil. cbn. lia.
  - apply Forall_cons_iff in HW as [Hz HW]. rewrite zcount_cons, N4s_cons, BCs_cons, N24s_cons.
    specialize (IH HW Hf). specialize (Hf z Hz). lia.
Qed.

Lemma zlen_le_4 {A} (Z : list A) : (length Z <= 4)%nat -> zlen Z <= 4.
Proof. unfold zlen. lia. Qed.

Lemma HISTOK_small M : HISTOK M -> zcount (fun z => z <=? 16) M <= 2 * HB + 6.
Proof.
  intros (I & Z & HP & HW & HBC & H42 & HL). rewrite (zcount_perm _ _ _ HP), zcount_app.
  pose proof (zcount_le_len (fun z => z <=? 16) Z). pose proof (zlen_le_4 Z HL).
  pose proof (zcount_items_lin (fun z => z <=? 16) 1 1 (-1) I HW) as HI.
  assert (N24 : N24s I <= BCs I).
  { pose proof (zcount_items_lin (fun z => z =? 24) 0 1 0 I HW) as H24. unfold N24s at 1.
    enough (E : forall z, itemsz z -> (if z =? 24 then 1 else 0) <= 0 * (if z =? 4 then 1 else 0) + 1 * bcs z + 0 * (if z =? 24 then 1 else 0)) by (specialize (H24 E); lia).
    intros z [->|(l & Hl & ->)]; [rewrite bcs_24; cbn; lia|]. rewrite bcs_kv by lia.
    destruct (Z.eqb_spec (4 * (l + 1)) 24); destruct (Z.eqb_spec l 5); lia. }
  enough (E : forall z, itemsz z -> (if z <=? 16 then 1 else 0) <= 1 * (if z =? 4 then 1 else 0) + 1 * bcs z + (-1) * (if z =? 24 then 1 else 0)) by (specialize (HI E); lia).
  intros z [->|(l & Hl & ->)]; [rewrite bcs_24; cbn; lia|]. rewrite bcs_kv by lia.
  destruct (Z.leb_spec (4 * (l + 1)) 16); destruct (Z.eqb_spec (4 * (l + 1)) 4); destruct (Z.eqb_spec (4 * (l + 1)) 24); destruct (Z.eqb_spec l 5); lia.
Qed.

Lemma HISTOK_mid M : HISTOK M -> zcount (fun z => (16 <? z) && (z <=? 48)) M <= HB + 4.
Proof.
  intros (I & Z & HP & HW & HBC & H42 & HL). rewrite (zcount_perm _ _ _ HP), zcount_app.
  pose proof (zcount_le_len (fun z => (16 <? z) && (z <=? 48)) Z). pose proof (zlen_le_4 Z HL).
  pose proof (zcount_items_lin (fun z => (16 <? z) && (z <=? 48)) 0 1 0 I HW) as HI.
  enough (E : forall z, itemsz z -> (if (16 <? z) && (z <=? 48) then 1 else 0) <= 0 * (if z =? 4 then 1 else 0) + 1 * bcs z + 0 * (if z =? 24 then 1 else 0)) by (specialize (HI E); lia).
  intros z [->|(l & Hl & ->)]; [rewrite bcs_24; cbn; lia|]. rewrite bcs_kv by lia.
  destruct (Z.ltb_spec 16 (4 * (l + 1))); destruct (Z.leb_spec (4 * (l + 1)) 48); destruct (Z.eqb_spec l 5); cbn [andb]; lia.
Qed.

Lemma HISTOK_large M : HISTOK M -> forall m, 6 <= m -> zcount (fun z => 4 * (m + 1) <=? z) M <= HB / m + 4.
Proof.
  intros (I & Z & HP & HW & HBC & H42 & HL) m Hm. rewrite (zcount_perm _ _ _ HP), zcount_app.
  pose proof (zcount_le_len (fun z => 4 * (m + 1) <=? z) Z). pose proof (zlen_le_4 Z HL).
  enough (HI : zcount (fun z => 4 * (m + 1) <=? z) I <= HB / m) by lia.
  apply Z.div_le_lower_bound; [lia|].
  pose proof (zcount_items_lin (fun z => 4 * (m + 1) <=? z) 0 1 0 I HW) as HI.
  enough (E : forall I', YWs I' -> m * zcount (fun z => 4 * (m + 1) <=? z) I' <= BCs I').
  { specialize (E I HW). lia. }
  clear - Hm. induction I' as [|z I' IH]; intros HW'.
  - rewrite zcount_nil. unfold BCs, zsum. cbn -[Z.mul]. lia.
  - apply Forall_cons_iff in HW' as [Hz HW']. rewrite zcount_cons, BCs_cons. specialize (IH HW').
    destruct Hz as [->|(l & Hl & ->)]; [rewrite bcs_24; replace (4 * (m + 1) <=? 24) with false by (symmetry; apply Z.leb_gt; lia); lia|].
    rewrite bcs_kv by lia. destruct (Z.leb_spec (4 * (m + 1)) (4 * (l + 1))); destruct (Z.eqb_spec l 5); lia.
Qed.

Lemma HISTOK_big_sum M : HISTOK M -> Forall (fun z => 0 <= z <= 2^30) M ->
  zsum (map (fun z => if 64512 <? z then z else 0) M) <= 5 * HB + 4 * 2^30.
Proof.
  intros (I & Z & HP & HW & HBC & H42 & HL) HF.
  rewrite (zsum_map_perm _ _ _ HP), map_app, zsum_app.
  assert (HI : zsum (map (fun z => if 64512 <? z then z else 0) I) <= 5 * BCs I).
  { unfold BCs. rewrite <- (zsum_map_mul 5 bcs I). apply zsum_map_le. intros z Hz.
    pose proof (proj1 (Forall_forall _ _) HW z Hz) as [->|(l & Hl & ->)]; [rewrite bcs_24; cbn; lia|].
    rewrite bcs_kv by lia. destruct (Z.ltb_spec 64512 (4 * (l + 1))); destruct (Z.eqb_spec l 5); lia. }
  assert (HZ : zsum (map (fun z => if 64512 <? z then z else 0) Z) <= 2^30 * zlen Z).
  { rewrite <- (zsum_map_const (2^30) Z). apply zsum_map_le. intros z Hz.
    assert (Hin : In z M) by (eapply Permutation_in; [apply Permutation_sym; exact HP| apply in_or_app; right; exact Hz]).
    pose proof (proj1 (Forall_forall _ _) HF z Hin) as Hb. cbn beta in Hb. destruct (64512 <? z); lia. }
  pose proof (zlen_le_4 Z HL). pose proof (zlen_nonneg Z). nia.
Qed.

Lemma HISTOK_big_sum' M : HISTOK M -> Forall (fun z => 0 <= z <= 2^30) M ->
  zsum (filter (fun z => 64512 <? z) M) <= 5 * HB + 4 * 2^30.
Proof.
  intros H1 H2. rewrite <- (map_id (filter _ M)). rewrite (zsum_map_filter (fun z => 64512 <? z) (fun z => z) M). exact (HISTOK_big_sum M H1 H2).
Qed.
End SizeHist.

Module RSimProg.
Import Stdlib.Strings.String.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Sorting.Permutation.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.Fs
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.MachineSteps_MStateAndPropExec.PropExec.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.MachineSteps_MStateAndPropExec.MState.
Import ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode.
Import MI_Inv_general.MI_Inv.
Import Prelim StdioAnd5More.Monad StdioAnd5More.MSafe StdioAnd5More.MPaths STree StdioAnd5More.Stdio
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.Harness
  AsanProgDepsAnd2More.Adapter StdioAnd5More.Driver RSimAnd8More.StepB EquivShared EquivProg RSimAnd8More.RSim
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MI_Inv
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.LB_Inv LB_Sum SizeHist.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import Printf_piecesAnd4More.Keeps.
Import CTree.
Import RSimAnd8More.CMonad CRSimAnd7More.CRSim.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

Local Notation M := StdioAnd5More.Monad.M.
Ltac splits := repeat (lazymatch goal with |- _ /\ _ => split | |- _ => fail end).

Definition io_node (n : node) : Prop :=
  match n with
  | NWrite _ _ | NWritev _ _ | NOpen _ | NRead _ _ _ | NClose _ | NIoctl _ _ | NSetTid | NExit _ => True
  | _ => False
  end.

Definition REQMAX : Z := 2^29 - 2^16.

Section Prog.
Context {S1 S2 : Type}.
Variables (step1 step2 : node -> Model -> resp -> Model -> list event -> Prop).
Variables (Phi1 Phi2 : node -> Model -> Prop).
Hypothesis sub1 : forall n mo r mo' e, ~ nf_node n -> step1 n mo r mo' e -> nstep n mo r mo' e.
Hypothesis same1 : forall n mo r e, ~ nf_node n -> nstep n mo r mo e -> step1 n mo r mo e.
Hypothesis io1 : forall n mo r mo' e, io_node n -> nstep n mo r mo' e -> step1 n mo r mo' e.
Hypothesis sub2 : forall n mo r mo' e, ~ nf_node n -> step2 n mo r mo' e -> nstep n mo r mo' e.
Hypothesis same2 : forall n mo r e, ~ nf_node n -> nstep n mo r mo e -> step2 n mo r mo e.
Hypothesis io2 : forall n mo r mo' e, io_node n -> nstep n mo r mo' e -> step2 n mo r mo' e.

Local Notation rel := (rel S1 S2).
Local Notation rsim := (rsim step1 step2 nexit nexit Phi1 Phi2).

Definition rsimeq {A} (R : rel) (m1 : M S1 A) (m2 : M S2 A) (Q : A -> rel) : Prop :=
  rsim R m1 m2 (fun a b s1 mo1 s2 mo2 => a = b /\ Q a s1 mo1 s2 mo2).

Lemma rsimeq_bind {A B} (R : rel) (m1 : M S1 A) (m2 : M S2 A) (Q1 : A -> rel) (k1 : A -> M S1 B) (k2 : A -> M S2 B) Q :
  rsimeq R m1 m2 Q1 -> (forall a, rsimeq (Q1 a) (k1 a) (k2 a) Q) -> rsimeq R (mbind m1 k1) (mbind m2 k2) Q.
Proof. intros H1 H2. unfold rsimeq. eapply rsim_bind_eq; [exact H1| exact H2]. Qed.

Lemma rsimeq_bind_r {A B C} (R : rel) (m1 : M S1 A) (m2 : M S2 B) (Q1 : A -> B -> rel) (k1 : A -> M S1 C) (k2 : B -> M S2 C) Q :
  rsim R m1 m2 Q1 -> (forall a b, rsimeq (Q1 a b) (k1 a) (k2 b) Q) -> rsimeq R (mbind m1 k1) (mbind m2 k2) Q.
Proof. intros H1 H2. unfold rsimeq. eapply rsim_bind; [exact H1| exact H2]. Qed.

Lemma rsimeq_ret {A} (R : rel) (a : A) (Q : A -> rel) :
  (forall s1 mo1 s2 mo2, R s1 mo1 s2 mo2 -> Q a s1 mo1 s2 mo2) -> rsimeq R (mret a) (mret a) Q.
Proof. intros H. unfold rsimeq. apply rsim_ret. intros; split; [reflexivity| apply H; assumption]. Qed.

Lemma rsimeq_munr {A} (R : rel) (Q : A -> rel) : rsimeq R (munr (A:=A)) (munr (A:=A)) Q.
Proof. unfold rsimeq. apply rsim_munr. Qed.

Lemma rsimeq_seq {A B} (R R1 : rel) (m1 : M S1 A) (m2 : M S2 A) (k1 : A -> M S1 B) (k2 : A -> M S2 B) Q :
  rsimeq R m1 m2 (fun _ => R1) -> (forall a, rsimeq R1 (k1 a) (k2 a) Q) -> rsimeq R (mbind m1 k1) (mbind m2 k2) Q.
Proof. intros H1 H2. eapply rsimeq_bind; [exact H1| exact H2]. Qed.

Lemma rsimeq_seq_r {A B C} (R R1 : rel) (m1 : M S1 A) (m2 : M S2 B) (k1 : A -> M S1 C) (k2 : B -> M S2 C) Q :
  rsim R m1 m2 (fun _ _ => R1) -> (forall a b, rsimeq R1 (k1 a) (k2 b) Q) -> rsimeq R (mbind m1 k1) (mbind m2 k2) Q.
Proof. intros H1 H2. eapply rsimeq_bind_r; [exact H1| exact H2]. Qed.

Lemma rsimeq_if {A} (b : bool) (R : rel) (m1 m1' : M S1 A) (m2 m2' : M S2 A) Q :
  (b = true -> rsimeq R m1 m2 Q) -> (b = false -> rsimeq R m1' m2' Q) -> rsimeq R (if b then m1 else m1') (if b then m2 else m2') Q.
Proof. intros H1 H2. destruct b; auto. Qed.

Local Notation crsim := (crsim step1 step2 nexit nexit Phi1 Phi2).

Definition crsimeq {A} (R : rel) (mc1 : MC S1 A) (mc2 : MC S2 A) (Q : A -> rel) : Prop :=
  crsim R mc1 mc2 (fun a b s1 mo1 s2 mo2 => a = b /\ Q a s1 mo1 s2 mo2).

Lemma crsimeq_lift {A} (R : rel) (m1 : M S1 A) (m2 : M S2 A) (Q : A -> rel) : rsimeq R m1 m2 Q -> crsimeq R (clift m1) (clift m2) Q.
Proof. intros H. unfold crsimeq. apply crsim_lift. exact H. Qed.

Lemma crsimeq_ret {A} (R : rel) (a : A) (Q : A -> rel) :
  (forall s1 mo1 s2 mo2, R s1 mo1 s2 mo2 -> Q a s1 mo1 s2 mo2) -> crsimeq R (cmret a) (cmret a) Q.
Proof. intros H. unfold crsimeq. apply crsim_ret. intros; split; [reflexivity| apply H; assumption]. Qed.

Lemma crsimeq_bind {A B} (R : rel) (m1 : MC S1 A) (m2 : MC S2 A) (Q1 : A -> rel) (k1 : A -> MC S1 B) (k2 : A -> MC S2 B) Q :
  crsimeq R m1 m2 Q1 -> (forall a, crsimeq (Q1 a) (k1 a) (k2 a) Q) -> crsimeq R (cmbind m1 k1) (cmbind m2 k2) Q.
Proof.
  intros H1 H2. unfold crsimeq in *. eapply crsim_bind; [exact H1|]. intros a b.
  apply (crsim_pure _ _ _ _ _ _ (Q1 a) (a = b)). intros <-. apply H2.
Qed.

Lemma crsimeq_bind_r {A B C} (R : rel) (m1 : MC S1 A) (m2 : MC S2 B) (Q1 : A -> B -> rel) (k1 : A -> MC S1 C) (k2 : B -> MC S2 C) Q :
  crsim R m1 m2 Q1 -> (forall a b, crsimeq (Q1 a b) (k1 a) (k2 b) Q) -> crsimeq R (cmbind m1 k1) (cmbind m2 k2) Q.
Proof. intros H1 H2. unfold crsimeq. eapply crsim_bind; [exact H1| exact H2]. Qed.

Lemma crsimeq_conseq {A} (R R' : rel) (m1 : MC S1 A) (m2 : MC S2 A) (Q Q' : A -> rel) :
  crsimeq R m1 m2 Q -> (forall s1 mo1 s2 mo2, R' s1 mo1 s2 mo2 -> R s1 mo1 s2 mo2) ->
  (forall a s1 mo1 s2 mo2, Q a s1 mo1 s2 mo2 -> Q' a s1 mo1 s2 mo2) -> crsimeq R' m1 m2 Q'.
Proof. intros H HR HQ. unfold crsimeq in *. eapply crsim_conseq; [exact H| exact HR|]. intros a b s1 mo1 s2 mo2 [-> HQa]. auto. Qed.

Lemma crsimeq_post {A} (R : rel) (m1 : MC S1 A) (m2 : MC S2 A) (Q Q' : A -> rel) :
  crsimeq R m1 m2 Q -> (forall a s1 mo1 s2 mo2, Q a s1 mo1 s2 mo2 -> Q' a s1 mo1 s2 mo2) -> crsimeq R m1 m2 Q'.
Proof. intros H HQ. eapply crsimeq_conseq; eauto. Qed.

Lemma crsimeq_seq {A B} (R R1 : rel) (m1 : MC S1 A) (m2 : MC S2 A) (k1 : A -> MC S1 B) (k2 : A -> MC S2 B) Q :
  crsimeq R m1 m2 (fun _ => R1) -> (forall a, crsimeq R1 (k1 a) (k2 a) Q) -> crsimeq R (cmbind m1 k1) (cmbind m2 k2) Q.
Proof. intros H1 H2. eapply crsimeq_bind; [exact H1| exact H2]. Qed.

Lemma crsimeq_seq_r {A B C} (R R1 : rel) (m1 : MC S1 A) (m2 : MC S2 B) (k1 : A -> MC S1 C) (k2 : B -> MC S2 C) Q :
  crsim R m1 m2 (fun _ _ => R1) -> (forall a b, crsimeq R1 (k1 a) (k2 b) Q) -> crsimeq R (cmbind m1 k1) (cmbind m2 k2) Q.
Proof. intros H1 H2. eapply crsimeq_bind_r; [exact H1| exact H2]. Qed.

Lemma crsimeq_if {A} (b : bool) (R : rel) (m1 m1' : MC S1 A) (m2 m2' : MC S2 A) Q :
  (b = true -> crsimeq R m1 m2 Q) -> (b = false -> crsimeq R m1' m2' Q) -> crsimeq R (if b then m1 else m1') (if b then m2 else m2') Q.
Proof. intros H1 H2. destruct b; auto. Qed.

Lemma crsimeq_false {A} (m1 : MC S1 A) (m2 : MC S2 A) Q : crsimeq (fun _ _ _ _ => False) m1 m2 Q.
Proof. unfold crsimeq. apply crsim_false. Qed.

Lemma crsimeq_exI {A X} (R : X -> rel) (m1 : MC S1 A) (m2 : MC S2 A) Q :
  (forall x, crsimeq (R x) m1 m2 Q) -> crsimeq (fun s1 mo1 s2 mo2 => exists x, R x s1 mo1 s2 mo2) m1 m2 Q.
Proof. intros H. unfold crsimeq. apply crsim_exI. exact H. Qed.

Lemma crsim_pure_r {A B} (R : rel) (phi : Prop) (m1 : MC S1 A) (m2 : MC S2 B) Q :
  (phi -> crsim R m1 m2 Q) -> crsim (fun s1 mo1 s2 mo2 => R s1 mo1 s2 mo2 /\ phi) m1 m2 Q.
Proof. intros H. eapply crsim_pre; [apply (crsim_pure _ _ _ _ _ _ R phi m1 m2 Q H)|]. intros ? ? ? ? [HR Hphi]. split; assumption. Qed.
Lemma crsimeq_pure_r {A} (R : rel) (phi : Prop) (m1 : MC S1 A) (m2 : MC S2 A) Q :
  (phi -> crsimeq R m1 m2 Q) -> crsimeq (fun s1 mo1 s2 mo2 => R s1 mo1 s2 mo2 /\ phi) m1 m2 Q.
Proof. intros H. unfold crsimeq. apply crsim_pure_r. exact H. Qed.

Lemma rsim_of_detio {A B} (R : rel) (m1 : M S1 A) (m2 : M S2 B) (Q : A -> B -> rel) :
  (forall s1 mo1 s2 mo2, R s1 mo1 s2 mo2 ->
     exists PG PC, detio (stp:=step1) (m1 s1) mo1 PG /\ detio (stp:=step2) (m2 s2) mo2 PC /\
       forall trG a s1' trC b s2', PG trG a s1' -> PC trC b s2' -> trG = trC /\ Q a b s1' mo1 s2' mo2) ->
  rsim R m1 m2 Q.
Proof.
  intros H. split.
  - intros s1 mo1 s2 mo2 HR _ _.
    destruct (H _ _ _ _ HR) as (PG & PC & (trG & a & s1' & HpG & HPG & HuG & HxG) & (trC & b & s2' & HpC & HPC & HuC & HxC) & HQ).
    destruct (HQ _ _ _ _ _ _ HPG HPC) as [<- HQ']. split.
    + intros tr r1 mo1' Hp. destruct (HuG _ _ _ Hp) as (-> & -> & ->). exists (Ok (b, s2')), mo2. split; [exact HpC| exact HQ'].
    + intros tr Hx. destruct (HxG _ Hx).
  - intros s2 mo2 s1 mo1 HR _ _.
    destruct (H _ _ _ _ HR) as (PG & PC & (trG & a & s1' & HpG & HPG & HuG & HxG) & (trC & b & s2' & HpC & HPC & HuC & HxC) & HQ).
    destruct (HQ _ _ _ _ _ _ HPG HPC) as [<- HQ']. split.
    + intros tr r2 mo2' Hp. destruct (HuC _ _ _ Hp) as (-> & -> & ->). exists (Ok (a, s1')), mo1. split; [exact HpG| exact HQ'].
    + intros tr Hx. destruct (HxC _ Hx).
Qed.


Section Stdio.
Variables (get1 : S1 -> stdout_st) (set1 : stdout_st -> S1 -> S1).
Variables (get2 : S2 -> stdout_st) (set2 : stdout_st -> S2 -> S2).
Hypothesis get_set1 : forall v s, get1 (set1 v s) = v.
Hypothesis set_set1 : forall v w s, set1 v (set1 w s) = set1 v s.
Hypothesis set_get1 : forall s, set1 (get1 s) s = s.
Hypothesis get_set2 : forall v s, get2 (set2 v s) = v.
Hypothesis set_set2 : forall v w s, set2 v (set2 w s) = set2 v s.
Hypothesis set_get2 : forall s, set2 (get2 s) s = s.
Variable R : rel.
Hypothesis HRget : forall s1 mo1 s2 mo2, R s1 mo1 s2 mo2 -> get1 s1 = get2 s2.
Hypothesis HRset : forall s1 mo1 s2 mo2 v, R s1 mo1 s2 mo2 -> R (set1 v s1) mo1 (set2 v s2) mo2.

Local Ltac ret_same := apply rsimeq_ret; intros ? ? ? ? HH; exact HH.

Lemma rd_so_sim : rsimeq R (rd_so get1) (rd_so get2) (fun _ => R).
Proof.
  unfold StdioAnd5More.Stdio.rd_so, rsimeq. eapply rsim_bind; [apply rsim_get|]. intros a b. cbn beta.
  apply rsim_ret. intros s1 mo1 s2 mo2 (-> & -> & HR). split; [apply (HRget _ _ _ _ HR)| exact HR].
Qed.

Lemma upd_so_sim : forall f, rsimeq R (upd_so get1 set1 f) (upd_so get2 set2 f) (fun _ => R).
Proof.
  intros f. unfold StdioAnd5More.Stdio.upd_so, rsimeq. apply rsim_upd. intros s1 mo1 s2 mo2 HR.
  split; [reflexivity|]. rewrite (HRget _ _ _ _ HR). apply HRset. exact HR.
Qed.

Lemma stdio_write_sim : forall fd buf s, rsimeq R (stdio_write fd buf s) (stdio_write fd buf s) (fun _ => R).
Proof.
  intros fd buf s. destruct (Z.ltb_spec WRITE_MAX (zlength buf + zlength s)) as [Hbig|Hok].
  - unfold stdio_write. replace (WRITE_MAX <? zlength buf + zlength s) with true by (symmetry; apply Z.ltb_lt; exact Hbig). apply rsimeq_munr.
  - unfold rsimeq. apply rsim_of_detio. intros s1 mo1 s2 mo2 HR.
    eexists _, _. split; [apply (stdio_write_det sub1 same1); exact Hok|]. split; [apply (stdio_write_det sub2 same2); exact Hok|].
    intros trG [] s1' trC [] s2' [-> ->] [-> ->]. auto.
Qed.

Lemma stdout_stdio_write_sim : forall s, rsimeq R (stdout_stdio_write get1 set1 s) (stdout_stdio_write get2 set2 s) (fun _ => R).
Proof.
  intros s. unfold stdout_stdio_write.
  eapply rsimeq_bind; [apply rd_so_sim|]. intros so.
  eapply rsimeq_seq; [apply stdio_write_sim|]. intros _. apply upd_so_sim.
Qed.

Lemma ioctl_sim : rsimeq R (msys (NIoctl 1 TIOCGWINSZ) dec_ioctl) (msys (NIoctl 1 TIOCGWINSZ) dec_ioctl) (fun _ => R).
Proof.
  unfold rsimeq. apply rsim_node. intros s1 mo1 s2 mo2 HR _ _. splits.
  - intros rsp1 mo1' evs Hst. apply sub1 in Hst; [|cbn; tauto]. destruct Hst as (-> & -> & ->).
    exists (efferr ENOTTY), mo2. split; [apply io2; [exact I| cbn; auto]|]. destruct (dec_ioctl (efferr ENOTTY)); auto.
  - intros rsp2 mo2' evs Hst. apply sub2 in Hst; [|cbn; tauto]. destruct Hst as (-> & -> & ->).
    exists (efferr ENOTTY), mo1. split; [apply io1; [exact I| cbn; auto]|]. destruct (dec_ioctl (efferr ENOTTY)); auto.
  - intros code mo1' Hx. destruct Hx.
  - intros code mo2' Hx. destruct Hx.
Qed.

Lemma stdout_writefn_sim : forall s, rsimeq R (stdout_writefn get1 set1 s) (stdout_writefn get2 set2 s) (fun _ => R).
Proof.
  intros s. unfold stdout_writefn.
  eapply rsimeq_bind; [apply rd_so_sim|]. intros so.
  eapply rsimeq_seq.
  - apply rsimeq_if; intros _; [|ret_same].
    eapply rsimeq_seq; [apply upd_so_sim|]. intros _.
    eapply rsimeq_bind; [apply ioctl_sim|]. intros [e|v]; [apply upd_so_sim| apply rsimeq_munr].
  - intros _. apply stdout_stdio_write_sim.
Qed.

Lemma stdout_towrite_sim : rsimeq R (stdout_towrite get1 set1) (stdout_towrite get2 set2) (fun _ => R).
Proof. unfold stdout_towrite. apply upd_so_sim. Qed.

Lemma stdout_fwritex_sim : forall s, rsimeq R (stdout_fwritex get1 set1 s) (stdout_fwritex get2 set2 s) (fun _ => R).
Proof.
  intros s. unfold stdout_fwritex.
  eapply rsimeq_seq; [apply stdout_towrite_sim|]. intros _.
  eapply rsimeq_bind; [apply rd_so_sim|]. intros so.
  apply rsimeq_if; intros _; [apply stdout_writefn_sim|].
  apply rsimeq_if; intros _; [|apply upd_so_sim].
  eapply rsimeq_seq; [apply rsimeq_if; intros _; [apply stdout_writefn_sim| ret_same]|]. intros _. apply upd_so_sim.
Qed.

Lemma out_pieces_sim : forall ps, rsimeq R (out_pieces get1 set1 ps) (out_pieces get2 set2 ps) (fun _ => R).
Proof.
  induction ps as [|p ps IH]; cbn [out_pieces]; [ret_same|].
  eapply rsimeq_seq; [apply stdout_fwritex_sim|]. intros _. apply IH.
Qed.

Lemma stdout_vprintf_sim : forall ps, rsimeq R (stdout_vprintf get1 set1 ps) (stdout_vprintf get2 set2 ps) (fun _ => R).
Proof. intros ps. unfold stdout_vprintf. eapply rsimeq_seq; [apply stdout_towrite_sim|]. intros _. apply out_pieces_sim. Qed.

Lemma stdout_exit_flush_sim : rsimeq R (stdout_exit_flush get1 set1) (stdout_exit_flush get2 set2) (fun _ => R).
Proof.
  unfold stdout_exit_flush. eapply rsimeq_bind; [apply rd_so_sim|]. intros so.
  apply rsimeq_if; intros _; [apply stdout_writefn_sim| ret_same].
Qed.

Lemma stderr_pieces_sim : forall ps buf, rsimeq R (stderr_pieces (St:=S1) buf ps) (stderr_pieces (St:=S2) buf ps) (fun _ => R).
Proof.
  induction ps as [|p ps IH]; intros buf; cbn [stderr_pieces]; [ret_same|].
  apply rsimeq_if; intros _; [|apply IH].
  eapply rsimeq_seq; [apply stdio_write_sim|]. intros _. apply IH.
Qed.

Lemma stderr_fprintf_sim : forall ps, rsimeq R (stderr_fprintf (St:=S1) ps) (stderr_fprintf (St:=S2) ps) (fun _ => R).
Proof. intros ps. unfold stderr_fprintf. eapply rsimeq_bind; [apply stderr_pieces_sim|]. intros buf. apply stdio_write_sim. Qed.

Lemma stderr_fwrite_sim : forall s, rsimeq R (stderr_fwrite (St:=S1) s) (stderr_fwrite (St:=S2) s) (fun _ => R).
Proof. intros s. unfold stderr_fwrite. apply rsimeq_if; intros _; [apply stdio_write_sim| ret_same]. Qed.

Lemma s_diag_sim : forall d, rsimeq R (s_diag d) (s_diag d) (fun _ => R).
Proof. intros d. destruct d; cbn [s_diag]; first [apply stderr_fprintf_sim | apply stderr_fwrite_sim]. Qed.

Lemma s_emit_sim : forall v, rsimeq R (s_emit get1 set1 v) (s_emit get2 set2 v) (fun _ => R).
Proof. intros v. unfold s_emit. apply stdout_vprintf_sim. Qed.

End Stdio.


Section FdNodes.
Variables (MI1 MI2 : Model -> Prop).
Hypothesis MI1_pres : forall n mo rsp mo' evs, nstep n mo rsp mo' evs -> io_node n -> MI1 mo -> m_halted mo = None -> MI1 mo' /\ m_halted mo' = None.
Hypothesis MI2_pres : forall n mo rsp mo' evs, nstep n mo rsp mo' evs -> io_node n -> MI2 mo -> m_halted mo = None -> MI2 mo' /\ m_halted mo' = None.
Variable R : rel.
Hypothesis Rmodels : forall s1 mo1 s2 mo2, R s1 mo1 s2 mo2 ->
  MI1 mo1 /\ MI2 mo2 /\ m_halted mo1 = None /\ m_halted mo2 = None /\ m_fds mo1 = m_fds mo2 /\ m_fs mo1 = m_fs mo2.
Hypothesis Rtables : forall s1 mo1 s2 mo2 f, R s1 mo1 s2 mo2 ->
  MI1 (with_fds f mo1) -> MI2 (with_fds f mo2) -> m_halted (with_fds f mo1) = None -> m_halted (with_fds f mo2) = None ->
  R s1 (with_fds f mo1) s2 (with_fds f mo2).

Lemma open_sim : forall path,
  rsimeq R (msys (NOpen path) dec_open) (msys (NOpen path) dec_open) (fun _ => R).
Proof.
  intros path. unfold rsimeq. apply rsim_node. intros s1 mo1 s2 mo2 HR _ _. pose proof (Rmodels _ _ _ _ HR) as (Mi1 & Mi2 & Hh1 & Hh2 & Hfds & Hfs). splits.
  - intros rsp1 mo1' evs Hst. apply sub1 in Hst; [|cbn; tauto].
    destruct (nstep_open_xfer _ _ _ _ _ mo2 Hst Hfds Hfs) as [Hst2 E].
    pose proof (MI1_pres _ _ _ _ _ Hst I Mi1 Hh1) as [M1' Hh1']. pose proof (MI2_pres _ _ _ _ _ Hst2 I Mi2 Hh2) as [M2' Hh2'].
    exists rsp1, (with_fds (m_fds mo1') mo2). split; [apply io2; [exact I| exact Hst2]|].
    destruct (dec_open rsp1); [| exact I]. split; [reflexivity|]. rewrite E in M1', Hh1' |- *. apply Rtables; auto.
  - intros rsp2 mo2' evs Hst. apply sub2 in Hst; [|cbn; tauto].
    destruct (nstep_open_xfer _ _ _ _ _ mo1 Hst (eq_sym Hfds) (eq_sym Hfs)) as [Hst1 E].
    pose proof (MI2_pres _ _ _ _ _ Hst I Mi2 Hh2) as [M2' Hh2']. pose proof (MI1_pres _ _ _ _ _ Hst1 I Mi1 Hh1) as [M1' Hh1'].
    exists rsp2, (with_fds (m_fds mo2') mo1). split; [apply io1; [exact I| exact Hst1]|].
    destruct (dec_open rsp2); [| exact I]. split; [reflexivity|]. rewrite E in M2', Hh2' |- *. apply Rtables; auto.
  - intros code mo1' Hx. destruct Hx.
  - intros code mo2' Hx. destruct Hx.
Qed.

Lemma close_sim : forall fd,
  rsimeq R (msys (NClose fd) dec_close) (msys (NClose fd) dec_close) (fun _ => R).
Proof.
  intros fd. unfold rsimeq. apply rsim_node. intros s1 mo1 s2 mo2 HR _ _. pose proof (Rmodels _ _ _ _ HR) as (Mi1 & Mi2 & Hh1 & Hh2 & Hfds & Hfs). splits.
  - intros rsp1 mo1' evs Hst. apply sub1 in Hst; [|cbn; tauto].
    destruct (nstep_close_xfer _ _ _ _ _ mo2 Hst Hfds) as [Hst2 E].
    pose proof (MI1_pres _ _ _ _ _ Hst I Mi1 Hh1) as [M1' Hh1']. pose proof (MI2_pres _ _ _ _ _ Hst2 I Mi2 Hh2) as [M2' Hh2'].
    exists rsp1, (with_fds (m_fds mo1') mo2). split; [apply io2; [exact I| exact Hst2]|].
    destruct (dec_close rsp1); [| exact I]. split; [reflexivity|]. rewrite E in M1', Hh1' |- *. apply Rtables; auto.
  - intros rsp2 mo2' evs Hst. apply sub2 in Hst; [|cbn; tauto].
    destruct (nstep_close_xfer _ _ _ _ _ mo1 Hst (eq_sym Hfds)) as [Hst1 E].
    pose proof (MI2_pres _ _ _ _ _ Hst I Mi2 Hh2) as [M2' Hh2']. pose proof (MI1_pres _ _ _ _ _ Hst1 I Mi1 Hh1) as [M1' Hh1'].
    exists rsp2, (with_fds (m_fds mo2') mo1). split; [apply io1; [exact I| exact Hst1]|].
    destruct (dec_close rsp2); [| exact I]. split; [reflexivity|]. rewrite E in M2', Hh2' |- *. apply Rtables; auto.
  - intros code mo1' Hx. destruct Hx.
  - intros code mo2' Hx. destruct Hx.
Qed.

Lemma read_sim : forall fd buf1 buf2 cnt, 0 <= cnt < 2^64 ->
  rsimeq R (msys (NRead fd buf1 cnt) (dec_read buf1 cnt)) (msys (NRead fd buf2 cnt) (dec_read buf2 cnt))
         (fun a => match a with RdData bs => fun s1 mo1 s2 mo2 => R s1 mo1 s2 mo2 /\ zlength bs <= cnt | RdErr _ => R end).
Proof.
  intros fd buf1 buf2 cnt Hcnt. unfold rsimeq. apply rsim_node. intros s1 mo1 s2 mo2 HR _ _. pose proof (Rmodels _ _ _ _ HR) as (Mi1 & Mi2 & Hh1 & Hh2 & Hfds & Hfs).
  assert (LEN : forall bufX mo rsp mo' evs bs, nstep (NRead fd bufX cnt) mo rsp mo' evs -> dec_read bufX cnt rsp = Some (RdData bs) -> zlength bs <= cnt).
  { intros bufX mo rsp mo' evs bs Hst Hd.
    pose proof (nstep_dec_read fd bufX cnt _ _ _ _ Hcnt Hst) as (_ & a' & Hd' & Ha'). rewrite Hd in Hd'. injection Hd' as <-.
    destruct Ha' as (p & off & data & _ & _ & -> & _). unfold zlength. pose proof (length_file_read_le_count data off cnt Hcnt). lia. }
  splits.
  - intros rsp1 mo1' evs Hst. apply sub1 in Hst; [|cbn; tauto].
    destruct (nstep_read_xfer fd buf1 buf2 cnt _ _ _ _ mo2 Hst Hfds Hfs) as (rsp2 & Hst2 & E & Hd).
    pose proof (MI1_pres _ _ _ _ _ Hst I Mi1 Hh1) as [M1' Hh1']. pose proof (MI2_pres _ _ _ _ _ Hst2 I Mi2 Hh2) as [M2' Hh2'].
    exists rsp2, (with_fds (m_fds mo1') mo2). split; [apply io2; [exact I| exact Hst2]|]. rewrite Hd.
    destruct (dec_read buf1 cnt rsp1) as [[e|bs]|] eqn:Hd1; [| | exact I]; split; try reflexivity; rewrite E in M1', Hh1' |- *.
    + apply Rtables; auto.
    + split; [apply Rtables; auto| eapply LEN; [exact Hst| exact Hd1]].
  - intros rsp2 mo2' evs Hst. apply sub2 in Hst; [|cbn; tauto].
    destruct (nstep_read_xfer fd buf2 buf1 cnt _ _ _ _ mo1 Hst (eq_sym Hfds) (eq_sym Hfs)) as (rsp1 & Hst1 & E & Hd).
    pose proof (MI2_pres _ _ _ _ _ Hst I Mi2 Hh2) as [M2' Hh2']. pose proof (MI1_pres _ _ _ _ _ Hst1 I Mi1 Hh1) as [M1' Hh1'].
    exists rsp1, (with_fds (m_fds mo2') mo1). split; [apply io1; [exact I| exact Hst1]|]. rewrite Hd.
    destruct (dec_read buf2 cnt rsp2) as [[e|bs]|] eqn:Hd2; [| | exact I]; split; try reflexivity; rewrite E in M2', Hh2' |- *.
    + apply Rtables; auto.
    + split; [apply Rtables; auto| eapply LEN; [exact Hst| exact Hd2]].
  - intros code mo1' Hx. destruct Hx.
  - intros code mo2' Hx. destruct Hx.
Qed.

Lemma exit_node_sim : forall c (Q : Empty_set -> Empty_set -> rel),
  rsim R (msys (NExit c) dec_exit) (msys (NExit c) dec_exit) Q.
Proof.
  intros c Q. apply rsim_node. intros s1 mo1 s2 mo2 HR _ _. pose proof (Rmodels _ _ _ _ HR) as (_ & _ & _ & _ & _ & Hfs). splits.
  - intros rsp1 mo1' evs Hst. apply sub1 in Hst; [destruct Hst| cbn; tauto].
  - intros rsp2 mo2' evs Hst. apply sub2 in Hst; [destruct Hst| cbn; tauto].
  - intros code mo1' [Hc ->]. exists (with_halted code mo2). split; [split; [exact Hc| reflexivity]|]. rewrite !m_fs_with_halted. symmetry. exact Hfs.
  - intros code mo2' [Hc ->]. exists (with_halted code mo1). split; [split; [exact Hc| reflexivity]|]. rewrite !m_fs_with_halted. exact Hfs.
Qed.
End FdNodes.

Lemma rsim_pure_r {A B} (R : rel) (phi : Prop) (m1 : M S1 A) (m2 : M S2 B) Q :
  (phi -> rsim R m1 m2 Q) -> rsim (fun s1 mo1 s2 mo2 => R s1 mo1 s2 mo2 /\ phi) m1 m2 Q.
Proof. intros H. eapply rsim_pre; [apply (rsim_pure _ _ _ _ _ _ R phi m1 m2 Q H)|]. intros ? ? ? ? [HR Hphi]. split; assumption. Qed.

Section Target.
Context {P1 P2 : Type}.
Variable RX : Z -> list (P1 * P2 * Z) -> rel.
Variables (QOV CMAX : Z).
Variables (malloc1 : Z -> M S1 (option P1)) (malloc2 : Z -> M S2 (option P2)).
Variables (free1 : P1 -> M S1 unit) (free2 : P2 -> M S2 unit).
Variables (emit1 : Z -> M S1 unit) (emit2 : Z -> M S2 unit).

Local Notation sizes := (map (@snd (P1 * P2) Z)).

Definition Qm (C : Z) (X : list (P1 * P2 * Z)) (n : Z) (r1 : option P1) (r2 : option P2) : rel :=
  match r1, r2 with
  | Some p, Some q => fun s1 mo1 s2 mo2 => RX (C + n + QOV) ((p, q, n) :: X) s1 mo1 s2 mo2 /\ n < 2^63
  | None, None => RX (C + n + QOV) X
  | _, _ => fun _ _ _ _ => False
  end.

Hypothesis Hm : forall C X n, 0 <= n <= REQMAX -> HISTOK (n :: sizes X) -> C + n + QOV <= CMAX -> rsim (RX C X) (malloc1 n) (malloc2 n) (Qm C X n).
Hypothesis Hf : forall C X p q n, rsim (RX C ((p, q, n) :: X)) (free1 p) (free2 q) (fun _ _ => RX C X).
Hypothesis Hemit : forall C X v, rsimeq (RX C X) (emit1 v) (emit2 v) (fun _ => RX C X).
Hypothesis Hmono : forall C C' X s1 mo1 s2 mo2, C <= C' -> RX C X s1 mo1 s2 mo2 -> RX C' X s1 mo1 s2 mo2.

Local Ltac ret_same := apply rsimeq_ret; intros ? ? ? ? HH; exact HH.
Local Ltac ret_rel := apply rsim_ret; intros ? ? ? ? HH.

Lemma HISTOK_amb0 n (Z : list Z) : (length Z <= 3)%nat -> HISTOK (n :: Z).
Proof. intros HL. apply (HISTOK_amb n [] Z); [apply Forall_nil| unfold BCs, zsum; cbn; unfold HB; lia| unfold N4s, N24s, zcount, zlen; cbn; lia| exact HL]. Qed.


Variable script : list Z -> list Z.
Variables (NREQ : nat) (RMAX : Z).
Hypothesis Hscript : forall data, (length (script data) <= NREQ)%nat /\ Forall (fun n => 0 <= n <= RMAX) (script data).
Hypothesis HNREQ : (NREQ <= 2)%nat.
Hypothesis HRMAX : 0 <= RMAX <= REQMAX.
Hypothesis HQ0 : 0 <= QOV.

Definition FC : Z := Z.of_nat NREQ * (RMAX + QOV).
Lemma FC_nonneg : 0 <= FC. Proof. unfold FC. nia. Qed.

Definition RUNX : Z := 4 * FC.

Variables (fuzz1c : list Z -> MC S1 Z) (fuzz2c : list Z -> MC S2 Z).
Hypothesis HfuzzC : forall C X data, (length X <= 2)%nat -> C + FC <= CMAX ->
  crsimeq (RX C X) (fuzz1c data) (fuzz2c data) (fun _ => RX (C + FC) X).

Lemma run_callsC_sim : forall n C X payload rc, (length X <= 2)%nat -> zlength payload <= MAX_INPUT ->
  C + Z.of_nat n * FC <= CMAX ->
  crsimeq (RX C X) (CRSimAnd7More.AdapterC.run_calls fuzz1c emit1 n payload rc) (CRSimAnd7More.AdapterC.run_calls fuzz2c
    emit2 n payload rc)
          (fun _ => RX (C + Z.of_nat n * FC) X).
Proof.
  pose proof FC_nonneg as F0.
  induction n as [|n IH]; intros C X payload rc HLX Hp HC; cbn [CRSimAnd7More.AdapterC.run_calls].
  - apply crsimeq_ret. intros s1 mo1 s2 mo2 HR. eapply Hmono; [|exact HR]. lia.
  - eapply crsimeq_bind; [apply HfuzzC; [exact HLX| nia]|]. intros rc'.
    eapply crsimeq_seq; [apply crsimeq_lift; apply Hemit|]. intros _.
    eapply crsimeq_post; [apply IH; [exact HLX| exact Hp| nia]|].
    intros a s1 mo1 s2 mo2 HR. eapply Hmono; [|exact HR]. nia.
Qed.

Theorem target_runC_sim : forall C X cfg payload, (length X <= 1)%nat -> zlength payload <= MAX_INPUT ->
  C + zlength payload + QOV + RUNX <= CMAX ->
  crsimeq (RX C X) (CRSimAnd7More.AdapterC.target_run malloc1 free1 fuzz1c emit1 cfg payload)
    (CRSimAnd7More.AdapterC.target_run malloc2 free2 fuzz2c emit2 cfg payload)
          (fun _ => RX (C + zlength payload + QOV + RUNX) X).
Proof.
  intros C X cfg payload HLX Hp HC. unfold CRSimAnd7More.AdapterC.target_run.
  assert (PL0 : 0 <= zlength payload) by (unfold zlength; lia).
  pose proof FC_nonneg as F0. unfold RUNX in *.
  assert (HN : 0 <= Z.of_nat (Z.to_nat (1 + Z.land cfg 3)) <= 4).
  { assert (HL3 : Z.land cfg 3 = cfg mod 4) by (apply (Z.land_ones cfg 2); lia).
    pose proof (Z.mod_pos_bound cfg 4 ltac:(lia)). lia. }
  set (NC := Z.to_nat (1 + Z.land cfg 3)) in *.
  eapply crsimeq_bind_r with (Q1 := fun a1 a2 => match a1, a2 with
                                                | None, None => RX (C + zlength payload + QOV) X
                                                | Some None, Some None => RX (C + zlength payload + QOV) X
                                                | Some (Some p), Some (Some q) => RX (C + zlength payload + QOV) ((p, q, zlength payload) :: X)
                                                | _, _ => fun _ _ _ _ => False
                                                end).
  { apply crsim_lift. unfold CRSimAnd7More.AdapterC.payload_copy.
    apply rsim_if; intros _; [ret_rel; eapply Hmono; [| exact HH]; lia|].
    eapply rsim_bind; [apply Hm; [unfold zlength, REQMAX, MAX_INPUT in *; lia| apply HISTOK_amb0; rewrite length_map; lia| nia]|].
    intros [p|] [q|]; cbn [Qm]; [| apply rsim_false| apply rsim_false|]; ret_rel; [exact (proj1 HH)| exact HH]. }
  intros [[p|]|] [[q|]|]; cbn beta iota; try apply crsimeq_false.
  - eapply crsimeq_seq; [apply (run_callsC_sim NC); [cbn; lia| exact Hp| nia]|]. intros rc.
    eapply crsimeq_seq_r; [apply crsim_lift; apply Hf|]. intros _ _.
    apply crsimeq_ret. intros s1 mo1 s2 mo2 HR. eapply Hmono; [|exact HR]. nia.
  - eapply crsimeq_seq; [apply (run_callsC_sim NC); [lia| exact Hp| nia]|]. intros rc.
    eapply crsimeq_seq; [apply crsimeq_lift; ret_same|]. intros _.
    apply crsimeq_ret. intros s1 mo1 s2 mo2 HR. eapply Hmono; [|exact HR]. nia.
  - apply crsimeq_ret. intros s1 mo1 s2 mo2 HR. eapply Hmono; [|exact HR]. nia.
Qed.

End Target.


Section Driver.
Context {P1 P2 : Type}.
Variables (io1_ : IOStyle S1) (io2_ : IOStyle S2).
Variables (malloc1 : Z -> M S1 (option P1)) (malloc2 : Z -> M S2 (option P2)).
Variables (free1 : P1 -> M S1 unit) (free2 : P2 -> M S2 unit).
Variables (rs1 rs2 : Z).
Variables (alloc_init1 : Z -> M S1 unit) (alloc_init2 : Z -> M S2 unit).
Variables (run1 : Z -> list Z -> M S1 Z) (run2 : Z -> list Z -> M S2 Z).
Variables (alloc_count1 : M S1 Z) (alloc_count2 : M S2 Z).
Variable RX : Z -> list (P1 * P2 * Z) -> rel.
Variables (QOV CMAX : Z).
Variable RUNX : Z.
Hypothesis HRUNX : 0 <= RUNX.

Definition CK (k : nat) : Z := 65536 * (2 ^ (Z.of_nat k + 1) - 1) + QOV * (Z.of_nat k + 1).
Definition CDONE : Z := CK 10.
Hypothesis HQ0 : 0 <= QOV.
Hypothesis HCMAX : CDONE + MAX_INPUT + QOV + RUNX <= CMAX.

Local Notation sizes := (map (@snd (P1 * P2) Z)).
Local Notation Qm := (Qm RX QOV).
Hypothesis Hm : forall C X n, 0 <= n <= REQMAX -> HISTOK (n :: sizes X) -> C + n + QOV <= CMAX -> rsim (RX C X) (malloc1 n) (malloc2 n) (Qm C X n).
Hypothesis Hf : forall C X p q n, rsim (RX C ((p, q, n) :: X)) (free1 p) (free2 q) (fun _ _ => RX C X).
Hypothesis Hperm : forall C X Y s1 mo1 s2 mo2, Permutation X Y -> RX C X s1 mo1 s2 mo2 -> RX C Y s1 mo1 s2 mo2.
Hypothesis Hmono : forall C C' X s1 mo1 s2 mo2, C <= C' -> RX C X s1 mo1 s2 mo2 -> RX C' X s1 mo1 s2 mo2.
Hypothesis Hdiag : forall C X d, diag_short d -> rsimeq (RX C X) (io_diag io1_ d) (io_diag io2_ d) (fun _ => RX C X).
Hypothesis Hinit : forall C X bm, rsimeq (RX C X) (alloc_init1 bm) (alloc_init2 bm) (fun _ => RX C X).
Hypothesis Hcount : forall C X, rsimeq (RX C X) alloc_count1 alloc_count2 (fun _ => RX C X).
Hypothesis Hrun : forall C X cfg payload, (length X <= 1)%nat -> zlength payload <= MAX_INPUT -> C + zlength payload + QOV + RUNX <= CMAX ->
  rsimeq (RX C X) (run1 cfg payload) (run2 cfg payload) (fun _ => RX (C + zlength payload + QOV + RUNX) X).
Hypothesis Hopen : forall C X path, rsimeq (RX C X) (msys (NOpen path) dec_open) (msys (NOpen path) dec_open) (fun _ => RX C X).
Hypothesis Hclose : forall C X fd, rsimeq (RX C X) (msys (NClose fd) dec_close) (msys (NClose fd) dec_close) (fun _ => RX C X).
Hypothesis Hread : forall C X fd buf1 buf2 cnt, 0 <= cnt < 2^64 ->
  rsimeq (RX C X) (msys (NRead fd buf1 cnt) (dec_read buf1 cnt)) (msys (NRead fd buf2 cnt) (dec_read buf2 cnt))
         (fun a => match a with RdData bs => fun s1 mo1 s2 mo2 => RX C X s1 mo1 s2 mo2 /\ zlength bs <= cnt | RdErr _ => RX C X end).

Lemma pow2_le_1024' : forall k, (k <= 10)%nat -> 1 <= 2 ^ Z.of_nat k <= 1024.
Proof. intros k Hk. split; [pose proof (Z.pow_pos_nonneg 2 (Z.of_nat k) ltac:(lia) ltac:(lia)); lia|]. change 1024 with (2 ^ 10). apply Z.pow_le_mono_r; lia. Qed.

Lemma CK_succ : forall k, CK (S k) = CK k + 65536 * 2 ^ Z.of_nat k * 2 + QOV.
Proof.
  intros k. unfold CK. rewrite Nat2Z.inj_succ. replace (Z.succ (Z.of_nat k) + 1) with (Z.succ (Z.succ (Z.of_nat k))) by lia.
  replace (Z.of_nat k + 1) with (Z.succ (Z.of_nat k)) by lia. rewrite !Z.pow_succ_r by lia. lia.
Qed.
Lemma CK_le : forall k, (k <= 10)%nat -> CK k <= CDONE.
Proof.
  intros k Hk. unfold CDONE, CK. pose proof (pow2_le_1024' k Hk) as P.
  assert (2 ^ (Z.of_nat k + 1) <= 2 ^ (Z.of_nat 10 + 1)) by (apply Z.pow_le_mono_r; lia). nia.
Qed.
Lemma CK_0 : CK 0 = 0 + 65536 + QOV. Proof. unfold CK. cbn. lia. Qed.

Definition rd_rel (st1 : @rd_st P1) (st2 : @rd_st P2) : rel := fun s1 mo1 s2 mo2 =>
  rd_cap st2 = rd_cap st1 /\ rd_content st2 = rd_content st1
  /\ zlength (rd_content st1) <= rd_cap st1 /\ exists k, (k <= 10)%nat /\ rd_cap st1 = 65536 * 2 ^ Z.of_nat k
  /\ RX (CK k) [(rd_buf st1, rd_buf st2, rd_cap st1)] s1 mo1 s2 mo2.

Definition QR (r1 : @rd_result P1) (r2 : @rd_result P2) : rel :=
  match r1, r2 with
  | RdExit, RdExit => fun s1 mo1 s2 mo2 => exists C' X', RX C' X' s1 mo1 s2 mo2
  | RdDone b1 c1, RdDone b2 c2 => fun s1 mo1 s2 mo2 => (exists cap, RX CDONE [(b1, b2, cap)] s1 mo1 s2 mo2) /\ c2 = c1 /\ zlength c1 <= MAX_INPUT
  | _, _ => fun _ _ _ _ => False
  end.

Local Ltac ret_rel := apply rsim_ret; intros ? ? ? ? HH.

Lemma HISTOK_amb0' n (Z : list Z) : (length Z <= 3)%nat -> HISTOK (n :: Z).
Proof. intros HL. apply (HISTOK_amb n [] Z); [apply Forall_nil| unfold BCs, zsum; cbn; unfold HB; lia| unfold N4s, N24s, zcount, zlen; cbn; lia| exact HL]. Qed.

Lemma read_loop_body_sim : forall fd path st1 st2, zlength path <= PIECE_MAX ->
  rsim (rd_rel st1 st2) (read_loop_body io1_ malloc1 free1 rs1 fd path st1) (read_loop_body io2_ malloc2 free2 rs2 fd path st2)
       (fun r1 r2 => match r1, r2 with
                     | inl st1', inl st2' => rd_rel st1' st2'
                     | inr res1, inr res2 => QR res1 res2
                     | _, _ => fun _ _ _ _ => False
                     end).
Proof.
  intros fd path st1 st2 Hpath. unfold read_loop_body.
  apply rsim_pointwise. intros s10 mo10 s20 mo20 (Ecap & Ect & Hlen & (k & Hk & Hcap & Ho0)). rewrite Ecap, Ect.
  pose proof (pow2_le_1024' k Hk) as Hp2.
  eapply rsim_bind with
    (Q1 := fun g1 g2 => match g1, g2 with
                       | None, None => fun s1 mo1 s2 mo2 => exists C' X', RX C' X' s1 mo1 s2 mo2
                       | Some st1', Some st2' => fun s1 mo1 s2 mo2 => rd_rel st1' st2' s1 mo1 s2 mo2 /\ rd_content st1' = rd_content st1 /\ zlength (rd_content st1) < rd_cap st1'
                       | _, _ => fun _ _ _ _ => False
                       end).
  { destruct (Z.eqb_spec (zlength (rd_content st1)) (rd_cap st1)) as [Heq|Hne].
    - destruct (Z.leb_spec MAX_INPUT (rd_cap st1)) as [Hbig|Hsmall].
      + eapply rsim_bind; [eapply rsim_pre; [apply Hdiag; exact I| intros ? ? ? ? (-> & -> & -> & ->); exact Ho0]|].
        intros ? ?. apply rsim_pure. intros _. ret_rel. exists (CK k), [(rd_buf st1, rd_buf st2, rd_cap st1)]. exact HH.
      + assert (Hk9 : (k <= 9)%nat).
        { destruct (Nat.le_gt_cases k 9) as [|Hgt]; [assumption|]. exfalso. assert (k = 10%nat) as -> by lia. unfold MAX_INPUT in Hsmall. cbn in Hcap. lia. }
        assert (HCk : CK k + rd_cap st1 * 2 + QOV <= CMAX).
        { pose proof (CK_le (S k) ltac:(lia)) as L. rewrite CK_succ in L. rewrite Hcap. unfold MAX_INPUT in HCMAX. lia. }
        eapply rsim_bind. { eapply (rsim_pre _ _ _ _ _ _ (RX (CK k) [(rd_buf st1, rd_buf st2, rd_cap st1)])); [apply Hm; [unfold REQMAX, MAX_INPUT in *; lia| apply HISTOK_amb0'; cbn; lia| exact HCk]| intros ? ? ? ? (-> & -> & -> & ->); exact Ho0]. }
        intros [nb1|] [nb2|]; cbn beta iota; [| apply rsim_false| apply rsim_false|].
        * eapply rsim_seq.
          { eapply rsim_pre; [apply (Hf (CK k + rd_cap st1 * 2 + QOV) [(nb1, nb2, rd_cap st1 * 2)] (rd_buf st1) (rd_buf st2) (rd_cap st1))|]. intros ? ? ? ? [Ho _]. eapply Hperm; [apply perm_swap| exact Ho]. }
          intros _ _. ret_rel. cbn. unfold rd_rel. cbn.
          splits; auto; try lia.
          exists (S k). split; [lia|]. split; [rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia; lia|].
          rewrite CK_succ, <- Hcap. exact HH.
        * eapply rsim_bind; [apply Hdiag; exact I|]. intros ? ?. apply rsim_pure. intros _. ret_rel. exists (CK k + rd_cap st1 * 2 + QOV), [(rd_buf st1, rd_buf st2, rd_cap st1)]. exact HH.
    - ret_rel. destruct HH as (-> & -> & -> & ->). unfold rd_rel. splits; auto; try lia. exists k; auto. }
  intros [st1'|] [st2'|]; cbn beta iota; [| apply rsim_false| apply rsim_false| ret_rel; exact HH].
  apply rsim_pointwise. intros s11 mo11 s21 mo21 ((Ecap' & Ect' & Hlen' & (k' & Hk' & Hcap' & Ho)) & Hct & Hlt). rewrite Ecap', Ect', Hct.
  pose proof (pow2_le_1024' k' Hk') as Hp2'.
  set (want0 := rd_cap st1' - zlength (rd_content st1)).
  set (want := if 65536 <? want0 then 65536 else want0).
  assert (Hwant : 0 <= want <= want0 /\ want < 2^64). { subst want want0. destruct (Z.ltb_spec 65536 (rd_cap st1' - zlength (rd_content st1))); lia. }
  eapply rsim_bind_eq.
  { eapply rsim_pre; [apply (Hread (CK k') [(rd_buf st1', rd_buf st2', rd_cap st1')] fd _ _ want); lia|].
    intros ? ? ? ? (-> & -> & -> & ->). exact Ho. }
  intros [e|bs]; cbn beta iota.
  - eapply rsim_bind; [apply Hdiag; exact Hpath|]. intros ? ?. apply rsim_pure. intros _. ret_rel. exists (CK k'), [(rd_buf st1', rd_buf st2', rd_cap st1')]. exact HH.
  - destruct (length bs =? 0)%nat eqn:C.
    + ret_rel. destruct HH as [Ho' _]. cbn. split; [exists (rd_cap st1'); eapply Hmono; [apply (CK_le k' Hk')| exact Ho']|]. split; [reflexivity|]. unfold MAX_INPUT in *. lia.
    + ret_rel. destruct HH as [Ho' Hbs]. unfold rd_rel. cbn. rewrite zlength_app', zlength_u8s', ?Hct. splits; auto; [lia| exists k'; auto].
Qed.

Lemma read_all_sim : forall path, zlength path <= PIECE_MAX ->
  rsim (RX 0 []) (read_all io1_ malloc1 free1 rs1 path) (read_all io2_ malloc2 free2 rs2 path) QR.
Proof.
  intros path Hpath. unfold read_all.
  eapply rsim_bind_eq; [apply Hopen|]. intros [e|fd]; cbn beta iota.
  - eapply rsim_bind; [apply Hdiag; exact Hpath|]. intros ? ?. apply rsim_pure. intros _. ret_rel. exists 0, []. exact HH.
  - assert (HC0 : 0 + 65536 + QOV <= CMAX).
    { pose proof (CK_le 0 ltac:(lia)) as L. rewrite CK_0 in L. unfold MAX_INPUT in HCMAX. lia. }
    eapply rsim_bind; [apply Hm; [unfold REQMAX; lia| apply HISTOK_amb0'; cbn; lia| exact HC0]|]. intros [buf1|] [buf2|]; cbn beta iota; [| apply rsim_false| apply rsim_false|].
    2:{ eapply rsim_bind; [apply Hdiag; exact I|]. intros ? ?. apply rsim_pure. intros _. ret_rel. exists (0 + 65536 + QOV), []. exact HH. }
    eapply rsim_bind.
    + eapply rsim_pre.
      * apply (rsim_loop step1 step2 nexit nexit Phi1 Phi2 rd_rel QR).
        intros st1 st2. eapply rsim_post; [apply read_loop_body_sim; exact Hpath|]. intros [st1'|r1] [st2'|r2] s1 mo1 s2 mo2 H; exact H.
      * intros s1 mo1 s2 mo2 [Ho _]. unfold rd_rel. cbn. split; [reflexivity|]. split; [reflexivity|]. split; [unfold zlength; cbn; lia|]. exists 0%nat. split; [lia|]. split; [reflexivity|]. rewrite CK_0. exact Ho.
    + intros [|buf1' c1] [|buf2' c2]; cbn beta iota; [ret_rel; exact HH| apply rsim_false| apply rsim_false|].
      apply rsim_pure_r. intros [-> Hlen].
      eapply rsim_bind with (Q1 := fun _ _ s1 mo1 s2 mo2 => exists cap, RX CDONE [(buf1', buf2', cap)] s1 mo1 s2 mo2).
      { apply rsim_exI. intros cap. eapply rsim_post; [apply Hclose|]. intros ? ? ? ? ? ? [_ HR]. exists cap. exact HR. }
      intros ? ?. ret_rel. cbn. auto.
Qed.

Variables (run1c : Z -> list Z -> MC S1 Z) (run2c : Z -> list Z -> MC S2 Z).
Hypothesis HrunC : forall C X cfg payload, (length X <= 1)%nat -> zlength payload <= MAX_INPUT -> C + zlength payload + QOV + RUNX <= CMAX ->
  crsimeq (RX C X) (run1c cfg payload) (run2c cfg payload) (fun _ => RX (C + zlength payload + QOV + RUNX) X).

Lemma main_modelC_sim : forall argv, Forall (fun a => zlength a <= PIECE_MAX) argv ->
  crsimeq (RX 0 []) (CRSimAnd7More.DriverC.main_model io1_ malloc1 free1 rs1 alloc_init1 run1c alloc_count1 argv)
                    (CRSimAnd7More.DriverC.main_model io2_ malloc2 free2 rs2 alloc_init2 run2c alloc_count2 argv)
          (fun _ s1 mo1 s2 mo2 => exists C' X', RX C' X' s1 mo1 s2 mo2).
Proof.
  intros argv Hargv. unfold CRSimAnd7More.DriverC.main_model.
  assert (Hnth : forall i, zlength (nth i argv []) <= PIECE_MAX).
  { intros i. destruct (nth_in_or_default i argv []) as [Hin| ->]; [exact (proj1 (Forall_forall _ _) Hargv _ Hin)| unfold zlength, PIECE_MAX; cbn; lia]. }
  apply crsimeq_if; intros C.
  { apply crsimeq_lift. eapply rsimeq_seq; [apply Hdiag; cbn; apply Hnth|]. intros _. apply rsimeq_ret. intros s1 mo1 s2 mo2 Ho. exists 0, []. exact Ho. }
  eapply crsimeq_bind_r; [apply crsim_lift; apply read_all_sim; apply Hnth|]. intros [|buf1 c1] [|buf2 c2]; cbn beta iota; [| apply crsimeq_false| apply crsimeq_false|].
  { apply crsimeq_ret. intros s1 mo1 s2 mo2 (C' & X' & Ho). exists C', X'. exact Ho. }
  apply crsimeq_pure_r. intros [-> Hlen]. apply crsimeq_exI. intros cap.
  apply crsimeq_if; intros C1.
  { apply crsimeq_lift. eapply rsimeq_seq; [apply Hdiag; exact I|]. intros _. eapply rsimeq_seq_r; [apply Hf|]. intros _ _. apply rsimeq_ret. intros s1 mo1 s2 mo2 Ho. exists CDONE, []. exact Ho. }
  apply crsimeq_if; intros C2.
  { apply crsimeq_lift. eapply rsimeq_seq; [apply Hdiag; exact I|]. intros _. eapply rsimeq_seq_r; [apply Hf|]. intros _ _. apply rsimeq_ret. intros s1 mo1 s2 mo2 Ho. exists CDONE, []. exact Ho. }
  eapply crsimeq_seq; [apply crsimeq_lift; apply Hinit|]. intros _.
  set (payload := skipn (Z.to_nat (6 + Z.land (le16 c1) 32767)) c1).
  assert (Hpl : zlength payload <= MAX_INPUT) by (etransitivity; [| exact Hlen]; unfold payload, zlength; rewrite length_skipn; lia).
  eapply crsimeq_seq; [apply (HrunC CDONE [(buf1, buf2, cap)]); [cbn; lia| exact Hpl| lia]|]. intros status.
  eapply crsimeq_bind with (Q1 := fun _ => RX (CDONE + zlength payload + QOV + RUNX) [(buf1, buf2, cap)]).
  { apply crsimeq_lift. destruct (Z.testbit _ 15).
    - eapply rsimeq_seq; [apply Hcount|]. intros n. apply rsimeq_ret. auto.
    - apply rsimeq_ret. auto. }
  intros status'. eapply crsimeq_seq_r; [apply crsim_lift; apply Hf|]. intros _ _.
  apply crsimeq_ret. intros s1 mo1 s2 mo2 Ho. exists (CDONE + zlength payload + QOV + RUNX), []. exact Ho.
Qed.

Hypothesis Hioexit : forall C X, rsimeq (RX C X) (io_exit io1_) (io_exit io2_) (fun _ => RX C X).
Hypothesis Hexitnode : forall C X c (Q : Empty_set -> Empty_set -> rel), rsim (RX C X) (msys (NExit c) dec_exit) (msys (NExit c) dec_exit) Q.

Lemma exit_model_sim : forall code (Q : Empty_set -> Empty_set -> rel),
  rsim (fun s1 mo1 s2 mo2 => exists C X, RX C X s1 mo1 s2 mo2) (exit_model io1_ code) (exit_model io2_ code) Q.
Proof.
  intros code Q. unfold exit_model. apply rsim_exI. intros C. apply rsim_exI. intros X.
  eapply rsim_bind; [apply Hioexit|]. intros ? ?. apply rsim_pure. intros _. apply Hexitnode.
Qed.

Theorem main_exitC_sim : forall argv (Q : Empty_set -> Empty_set -> rel), Forall (fun a => zlength a <= PIECE_MAX) argv ->
  crsim (RX 0 []) (cmbind (CRSimAnd7More.DriverC.main_model io1_ malloc1 free1 rs1 alloc_init1 run1c alloc_count1 argv)
    (fun code => CRSimAnd7More.DriverC.exit_model io1_ code))
                  (cmbind (CRSimAnd7More.DriverC.main_model io2_ malloc2 free2 rs2 alloc_init2 run2c alloc_count2 argv)
                    (fun code => CRSimAnd7More.DriverC.exit_model io2_ code)) Q.
Proof.
  intros argv Q Hargv. eapply crsim_bind; [apply main_modelC_sim; exact Hargv|]. intros c1 c2.
  apply (crsim_pure _ _ _ _ _ _ _ (c1 = c2)). intros <-. unfold CRSimAnd7More.DriverC.exit_model. apply crsim_lift.
    apply exit_model_sim.
Qed.
End Driver.

End Prog.

Lemma CDONE_nonneg : forall QOV, 0 <= QOV -> 0 <= CDONE QOV.
Proof. intros Q HQ. unfold CDONE, CK. change (2 ^ (Z.of_nat 10 + 1)) with 2048. lia. Qed.
End RSimProg.

Module LB_PStdio.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Sorting.Permutation.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run.
Import ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode.
Import Prelim StdioAnd5More.Monad StdioAnd5More.MSafe StdioAnd5More.Stdio StdioAnd5More.Driver KStepAnd2More.PState
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.Prog RSimAnd8More.StepB
  RSimAnd8More.LB_Logic.
Import CTree.
Import RSimAnd8More.CMonad RSimAnd8More.CLogic.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Ltac splits := repeat (lazymatch goal with |- _ /\ _ => split | |- _ => fail end).


Section StdioL.
Variable B : Z.
Variable I : assn PState.
Hypothesis I_minv : forall s mo, I s mo -> minv mo /\ m_halted mo = None.
Hypothesis I_fds : forall s mo mo', I s mo -> m_vmmaps mo' = m_vmmaps mo -> minv mo' -> m_halted mo' = None -> I s mo'.
Hypothesis I_live : forall s mo, I s mo -> live mo <= B.
Hypothesis I_so : forall s mo v, I s mo -> I (set_so_ps v s) mo.

Lemma I_after_node : forall s mo n rsp mo' evs,
  I s mo -> nstep n mo rsp mo' evs -> m_vmmaps mo' = m_vmmaps mo -> I s mo' /\ live mo' <= B.
Proof.
  intros s mo n rsp mo' evs Ho Hst Hvm. destruct (I_minv _ _ Ho) as [Hmi Hh].
  destruct (minv_preserved n mo rsp mo' evs Hmi Hh Hst) as [Hh' Hmi'].
  assert (Ho' : I s mo') by (eapply I_fds; eauto). split; [exact Ho'| exact (I_live _ _ Ho')].
Qed.

Local Notation mspecL := (mspecL B).
Local Ltac ret_I := apply mspecL_ret; intros ? ? HH; exact HH.

Lemma upd_so_L : forall f, mspecL I (upd_so ps_so set_so_ps f) (fun _ => I).
Proof. intros f. unfold upd_so. apply mspecL_upd'. intros s mo Ho. apply I_so. exact Ho. Qed.

Lemma rd_so_L : mspecL I (rd_so ps_so) (fun _ => I).
Proof. unfold rd_so. eapply mspecL_bind; [apply mspecL_get|]. intros s0. apply mspecL_ret. intros s mo [_ H]. exact H. Qed.

Lemma stdio_write_loop_L : forall fd fuel iov, mspecL I (stdio_write_loop fuel fd iov) (fun _ => I).
Proof.
  intros fd fuel. induction fuel as [|fuel IH]; intros iov; cbn [stdio_write_loop]; [apply mspecL_munr|].
  eapply mspecL_seq.
  - apply mspecL_sys; [intros; exact Logic.I|]. intros s mo Ho rsp mo' evs Hst.
    assert (Hvm : mo' = mo) by (destruct Hst as [-> _]; reflexivity). subst mo'.
    split; [exact (I_live _ _ Ho)| intros; exact Ho].
  - intros cnt. apply mspecL_if; intros _; [ret_I| apply IH].
Qed.

Lemma stdio_write_L : forall fd buf s, mspecL I (stdio_write fd buf s) (fun _ => I).
Proof. intros fd buf s. unfold stdio_write. apply mspecL_if; intros _; [apply mspecL_munr| apply stdio_write_loop_L]. Qed.

Lemma stdout_stdio_write_L : forall s, mspecL I (stdout_stdio_write ps_so set_so_ps s) (fun _ => I).
Proof.
  intros s. unfold stdout_stdio_write. eapply mspecL_seq; [apply rd_so_L|]. intros so.
  eapply mspecL_seq; [apply stdio_write_L|]. intros _. apply upd_so_L.
Qed.

Lemma stdout_writefn_L : forall s, mspecL I (stdout_writefn ps_so set_so_ps s) (fun _ => I).
Proof.
  intros s. unfold stdout_writefn. eapply mspecL_seq; [apply rd_so_L|]. intros so.
  eapply mspecL_seq; [| intros _; apply stdout_stdio_write_L].
  apply mspecL_if; intros _; [|ret_I].
  eapply mspecL_seq; [apply upd_so_L|]. intros _.
  eapply mspecL_seq with (R := I).
  - apply mspecL_sys; [intros; exact Logic.I|]. intros st mo Ho rsp mo' evs (-> & -> & ->). split; [exact (I_live _ _ Ho)| intros; exact Ho].
  - intros [e|v]; [apply upd_so_L| apply mspecL_munr].
Qed.

Lemma stdout_towrite_L : mspecL I (stdout_towrite ps_so set_so_ps) (fun _ => I).
Proof. unfold stdout_towrite. apply upd_so_L. Qed.

Lemma stdout_fwritex_L : forall s, mspecL I (stdout_fwritex ps_so set_so_ps s) (fun _ => I).
Proof.
  intros s. unfold stdout_fwritex. eapply mspecL_seq; [apply stdout_towrite_L|]. intros _.
  eapply mspecL_seq; [apply rd_so_L|]. intros so.
  apply mspecL_if; intros _; [apply stdout_writefn_L|].
  apply mspecL_if; intros _; [|apply upd_so_L].
  eapply mspecL_seq; [apply mspecL_if; intros _; [apply stdout_writefn_L| ret_I]|]. intros _. apply upd_so_L.
Qed.

Lemma out_pieces_L : forall ps, mspecL I (out_pieces ps_so set_so_ps ps) (fun _ => I).
Proof.
  induction ps as [|p ps IH]; cbn [out_pieces]; [ret_I|]. eapply mspecL_seq; [apply stdout_fwritex_L|]. intros _. apply IH.
Qed.

Lemma stdout_vprintf_L : forall ps, mspecL I (stdout_vprintf ps_so set_so_ps ps) (fun _ => I).
Proof. intros ps. unfold stdout_vprintf. eapply mspecL_seq; [apply stdout_towrite_L|]. intros _. apply out_pieces_L. Qed.

Lemma stdout_exit_flush_L : mspecL I (stdout_exit_flush ps_so set_so_ps) (fun _ => I).
Proof. unfold stdout_exit_flush. eapply mspecL_seq; [apply rd_so_L|]. intros so. apply mspecL_if; intros _; [apply stdout_writefn_L| ret_I]. Qed.

Lemma stderr_pieces_L : forall ps buf, mspecL I (stderr_pieces (St:=PState) buf ps) (fun _ => I).
Proof.
  induction ps as [|p ps IH]; intros buf; cbn [stderr_pieces]; [ret_I|].
  apply mspecL_if; intros _; [|apply IH]. eapply mspecL_seq; [apply stdio_write_L|]. intros _. apply IH.
Qed.

Lemma stderr_fprintf_L : forall ps, mspecL I (stderr_fprintf (St:=PState) ps) (fun _ => I).
Proof. intros ps. unfold stderr_fprintf. eapply mspecL_seq; [apply stderr_pieces_L|]. intros buf. apply stdio_write_L. Qed.

Lemma stderr_fwrite_L : forall s, mspecL I (stderr_fwrite (St:=PState) s) (fun _ => I).
Proof. intros s. unfold stderr_fwrite. apply mspecL_if; intros _; [apply stdio_write_L| ret_I]. Qed.

Lemma s_diag_L : forall d, mspecL I (s_diag d) (fun _ => I).
Proof. intros d. destruct d; cbn [s_diag]; first [apply stderr_fprintf_L | apply stderr_fwrite_L]. Qed.

Lemma s_emit_L : forall v, mspecL I (s_emit ps_so set_so_ps v) (fun _ => I).
Proof. intros v. unfold s_emit. apply stdout_vprintf_L. Qed.


Lemma startup_L : mspecL I startup (fun _ => I).
Proof.
  unfold startup. eapply mspecL_seq; [|intros _; ret_I].
  apply mspecL_sys; [intros; exact Logic.I|]. intros s mo Ho rsp mo' evs Hst.
  destruct (I_minv _ _ Ho) as [Hmi Hh].
  pose proof (nstep_dec_set_tid mo rsp mo' evs Hmi Hst) as (_ & t & Hdec & _ & Hmo).
  assert (Hvm : m_vmmaps mo' = m_vmmaps mo). { destruct Hmo as [[_ ->]|[_ ->]]; [reflexivity| apply m_vmmaps_with_tid]. }
  destruct (I_after_node _ _ _ _ _ _ Ho Hst Hvm) as [Ho' LB]. split; [exact LB|]. intros; exact Ho'.
Qed.

End StdioL.


Section DriverL.
Context {ptr : Type}.
Variable B : Z.
Variable io : IOStyle PState.
Variable drv_malloc : Z -> StdioAnd5More.Monad.M PState (option ptr).
Variable drv_free : ptr -> StdioAnd5More.Monad.M PState unit.
Variable read_stage : Z.
Variable alloc_init : Z -> StdioAnd5More.Monad.M PState unit.
Variable run : Z -> list Z -> StdioAnd5More.Monad.M PState Z.
Variable alloc_count : StdioAnd5More.Monad.M PState Z.
Variable own : list (ptr * Z) -> assn PState.
Variable own' : list (ptr * Z) -> assn PState.
Hypothesis Hoo' : forall X s mo, own X s mo -> own' X s mo.
Variable mal_ok : list (ptr * Z) -> Z -> Prop.
Local Notation mspecL := (mspecL B).

Hypothesis Hdm : forall X n, 0 <= n ->
  mspecL (fun s mo => own X s mo /\ mal_ok X n) (drv_malloc n)
         (fun r s mo => match r with Some p => own ((p, n) :: X) s mo /\ n < 2^63 | None => own X s mo end).
Hypothesis Hdf : forall X p n, mspecL (own ((p, n) :: X)) (drv_free p) (fun _ => own X).
Hypothesis Hdf' : forall X p n, mspecL (own' ((p, n) :: X)) (drv_free p) (fun _ => own' X).
Hypothesis Hperm : forall X Y s mo, Permutation X Y -> own X s mo -> own Y s mo.
Hypothesis Hdiag : forall X d, mspecL (own X) (io_diag io d) (fun _ => own X).
Hypothesis Hexit : forall X, mspecL (own' X) (io_exit io) (fun _ => own' X).
Hypothesis Hinit : forall X bm, mspecL (own X) (alloc_init bm) (fun _ => own X).
Hypothesis Hcount : forall X, mspecL (own' X) alloc_count (fun _ => own' X).
Hypothesis Hrun : forall b cap cfg payload, 65536 <= cap <= MAX_INPUT -> zlength payload <= MAX_INPUT ->
  mspecL (own [(b, cap)]) (run cfg payload) (fun _ => own' [(b, cap)]).
Hypothesis Hown_minv : forall X s mo, own X s mo -> minv mo /\ m_halted mo = None.
Hypothesis Hown_fds : forall X s mo mo', own X s mo ->
  m_vmmaps mo' = m_vmmaps mo -> minv mo' -> m_halted mo' = None -> own X s mo'.
Hypothesis Hown_live : forall X s mo, own X s mo -> live mo <= B.
Hypothesis OK_first : mal_ok [] 65536.
Hypothesis OK_grow : forall b k, (k <= 9)%nat -> mal_ok [(b, 65536 * 2 ^ Z.of_nat k)] (65536 * 2 ^ Z.of_nat k * 2).

Lemma own_after_nodeL : forall X s mo n rsp mo' evs,
  own X s mo -> nstep n mo rsp mo' evs -> m_vmmaps mo' = m_vmmaps mo -> own X s mo' /\ live mo' <= B.
Proof.
  intros X s mo n rsp mo' evs Ho Hst Hvm. destruct (Hown_minv _ _ _ Ho) as [Hmi Hh].
  destruct (minv_preserved n mo rsp mo' evs Hmi Hh Hst) as [Hh' Hmi'].
  assert (Ho' : own X s mo') by (eapply Hown_fds; eauto). split; [exact Ho'| exact (Hown_live _ _ _ Ho')].
Qed.

Definition rd_invL (st : rd_st) : assn PState := fun s mo =>
  own [(rd_buf st, rd_cap st)] s mo
  /\ zlength (rd_content st) <= rd_cap st
  /\ (exists k, (k <= 10)%nat /\ rd_cap st = 65536 * 2 ^ (Z.of_nat k)).

Lemma zlength_app_rd {A} (l1 l2 : list A) : zlength (l1 ++ l2) = zlength l1 + zlength l2.
Proof. unfold zlength. rewrite length_app. lia. Qed.
Lemma zlength_u8s_rd : forall bs, zlength (u8s_of_bytes bs) = zlength bs.
Proof. intros. unfold u8s_of_bytes, zlength. rewrite length_map. reflexivity. Qed.
Lemma pow2_le_1024_rd : forall k, (k <= 10)%nat -> 2 ^ Z.of_nat k <= 1024.
Proof. intros k Hk. change 1024 with (2 ^ 10). apply Z.pow_le_mono_r; lia. Qed.

Lemma read_loop_body_L : forall fd path st, 0 <= fd ->
  mspecL (rd_invL st) (read_loop_body io drv_malloc drv_free read_stage fd path st)
        (fun r s mo => match r with
                       | inl st' => rd_invL st' s mo
                       | inr RdExit => exists X', own X' s mo
                       | inr (RdDone buf content) => (exists k, (k <= 10)%nat /\ own [(buf, 65536 * 2 ^ Z.of_nat k)] s mo /\ zlength content <= 65536 * 2 ^ Z.of_nat k)
                                                     /\ zlength content <= MAX_INPUT
                       end).
Proof.
  intros fd path st Hfd. unfold read_loop_body.
  eapply mspecL_bind with
    (Q1 := fun g s mo => match g with
                         | None => exists X', own X' s mo
                         | Some st1 => rd_invL st1 s mo /\ rd_content st1 = rd_content st /\ zlength (rd_content st) < rd_cap st1
                         end).
  { apply mspecL_if_pre.
    - apply mspecL_if_pre.
      + eapply mspecL_seq; [eapply mspecL_pre; [apply Hdiag|]|].
        { intros s mo [[[Ho _] _] _]. exact Ho. }
        intros _. apply mspecL_ret. intros s mo Ho. exists [(rd_buf st, rd_cap st)]. exact Ho.
      + apply mspecL_pointwise. intros s0 mo0 [[(Ho0 & Hlen & k & Hk & Hcap) Heq] Hlt].
        apply Z.eqb_eq in Heq. apply Z.leb_gt in Hlt.
        pose proof (pow2_le_1024_rd k Hk) as Hp.
        assert (Hk9 : (k <= 9)%nat) by (unfold MAX_INPUT in Hlt; assert (k <> 10)%nat by (intros ->; cbn in Hcap; lia); lia).
        eapply mspecL_bind. { eapply mspecL_pre; [apply Hdm; lia|]. intros s mo [-> ->]. split; [exact Ho0|]. rewrite Hcap. apply OK_grow. exact Hk9. }
        intros [nb|]; cbn beta iota.
        * apply mspecL_pure. intros _. eapply mspecL_seq.
          { eapply mspecL_pre; [apply (Hdf [(nb, rd_cap st * 2)] (rd_buf st) (rd_cap st))|].
            intros s mo Ho. eapply Hperm; [apply perm_swap| exact Ho]. }
          intros _. apply mspecL_ret. intros s mo Ho. cbn. unfold rd_invL. cbn. splits; auto; try lia.
          exists (S k). split; [lia|]. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. lia.
        * eapply mspecL_seq; [apply Hdiag|]. intros _. apply mspecL_ret. intros s mo Ho. exists [(rd_buf st, rd_cap st)]. exact Ho.
    - apply mspecL_ret. intros s mo [[Ho [Hlen Hk]] Hne]. apply Z.eqb_neq in Hne. split; [|split; [reflexivity|lia]]. split; [exact Ho|]. auto. }
  intros [st1|]; cbn beta iota.
  2:{ apply mspecL_ret. intros s mo H. exact H. }
  apply mspecL_pointwise. intros s1 mo1 ((Ho & Hlen & k & Hk & Hcap) & Hct & Hlt).
  pose proof (pow2_le_1024_rd k Hk) as Hp.
  set (want0 := rd_cap st1 - zlength (rd_content st)).
  set (want := if 65536 <? want0 then 65536 else want0).
  assert (Hwant : 0 < want <= want0 /\ want <= 65536).
  { subst want want0. destruct (Z.ltb_spec 65536 (rd_cap st1 - zlength (rd_content st))); lia. }
  apply mspecL_bind with (Q1 := fun a s mo => s = s1 /\ own [(rd_buf st1, rd_cap st1)] s mo /\
                       match a with RdErr _ => True | RdData bs => zlength bs <= want end).
  { apply mspecL_sys; [intros; exact Logic.I|]. intros s mo [-> ->].
    intros rsp mo' evs Hst.
    pose proof (nstep_dec_read fd _ want mo1 rsp mo' evs ltac:(unfold MAX_INPUT, zlength in *; lia) Hst) as (_ & a & Hdec & Ha).
    assert (Hvm : m_vmmaps mo' = m_vmmaps mo1).
    { destruct a as [e|bs]; [destruct Ha as [-> _]; reflexivity|].
      destruct Ha as (p & off & data & _ & _ & _ & ->). apply m_vmmaps_with_fds. }
    destruct (own_after_nodeL _ _ _ _ _ _ _ Ho Hst Hvm) as [Ho' LB]. split; [exact LB|].
    intros a' Ha'. rewrite Hdec in Ha'. inversion Ha'. subst a'.
    cbn beta. split; [reflexivity|]. split; [exact Ho'|].
    destruct a as [e|bs]; [exact I|]. destruct Ha as (p & off & data & _ & _ & -> & _).
    unfold zlength. pose proof (length_file_read_le_count data off want ltac:(unfold zlength, MAX_INPUT in *; lia)). lia. }
  intros [e|bs]; cbn beta iota.
  - eapply mspecL_seq. { eapply mspecL_pre; [apply Hdiag|]. intros s mo (_ & Ho' & _). exact Ho'. }
    intros _. apply mspecL_ret. intros s mo Ho'. exists [(rd_buf st1, rd_cap st1)]. exact Ho'.
  - apply mspecL_if; intros C.
    + apply mspecL_ret. intros s mo (-> & Ho' & _). split; [| rewrite Hct; unfold MAX_INPUT in *; lia].
      exists k. split; [exact Hk|]. rewrite <- Hcap. split; [exact Ho'|]. rewrite Hct. lia.
    + apply mspecL_ret. intros s mo (-> & Ho' & Hbs). apply Nat.eqb_neq in C.
      assert (1 <= zlength bs) by (unfold zlength in *; destruct bs; cbn in *; [congruence|lia]).
      unfold rd_invL. cbn. split; [exact Ho'|]. rewrite zlength_app_rd, zlength_u8s_rd, Hct. split; [lia|]. exists k. auto.
Qed.

Lemma read_all_L : forall path,
  mspecL (own []) (read_all io drv_malloc drv_free read_stage path)
        (fun r s mo => match r with
                       | RdExit => exists X', own X' s mo
                       | RdDone buf content => (exists k, (k <= 10)%nat /\ own [(buf, 65536 * 2 ^ Z.of_nat k)] s mo /\ zlength content <= 65536 * 2 ^ Z.of_nat k)
                                               /\ zlength content <= MAX_INPUT
                       end).
Proof.
  intros path. unfold read_all.
  apply mspecL_bind with (Q1 := fun r s mo => own [] s mo /\ match r with SVal fd => 0 <= fd | SErr _ => True end).
  { apply mspecL_sys; [intros; exact Logic.I|]. intros s mo Ho. intros rsp mo' evs Hst.
    destruct (Hown_minv _ _ _ Ho) as [Hmi Hh].
    pose proof (nstep_dec_open _ mo rsp mo' evs Hmi Hst) as (_ & a & Hdec & Ha).
    assert (Hvm : m_vmmaps mo' = m_vmmaps mo).
    { destruct a as [e|fd]; [destruct Ha as [-> _]; reflexivity|]. destruct Ha as (_ & _ & _ & ent & _ & ->). apply m_vmmaps_with_fds. }
    destruct (own_after_nodeL _ _ _ _ _ _ _ Ho Hst Hvm) as [Ho' LB]. split; [exact LB|].
    intros a' Ha'. rewrite Hdec in Ha'. inversion Ha'. subst a'. cbn beta.
    split; [exact Ho'|]. destruct a as [e|fd]; [exact I|]. lia. }
  intros [e|fd]; cbn beta iota.
  - apply mspecL_pure. intros _. eapply mspecL_seq; [apply Hdiag|]. intros _. apply mspecL_ret. intros s mo Ho. exists []. exact Ho.
  - apply mspecL_pure. intros Hfd. eapply mspecL_bind; [eapply mspecL_pre; [apply Hdm; lia| intros s mo Ho; split; [exact Ho| exact OK_first]]|]. intros [buf|]; cbn beta iota.
    2:{ eapply mspecL_seq; [apply Hdiag|]. intros _. apply mspecL_ret. intros s mo Ho. exists []. exact Ho. }
    apply mspecL_pure. intros _.
    eapply mspecL_bind.
    + eapply mspecL_pre.
      * apply (mspecL_loop B (read_loop_body io drv_malloc drv_free read_stage fd path) rd_invL
                 (fun r s mo => match r with RdExit => exists X', own X' s mo
                                | RdDone buf content => (exists k, (k <= 10)%nat /\ own [(buf, 65536 * 2 ^ Z.of_nat k)] s mo /\ zlength content <= 65536 * 2 ^ Z.of_nat k)
                                                        /\ zlength content <= MAX_INPUT end)).
        intros st. eapply mspecL_post; [apply read_loop_body_L; exact Hfd|].
        intros [st'|[|b c]] s mo H; exact H.
      * intros s mo Ho. unfold rd_invL. cbn. split; [exact Ho|]. split; [unfold zlength; cbn; lia|]. exists 0%nat. split; [lia|reflexivity].
    + intros [|buf' content]; cbn beta iota; [apply mspecL_ret; intros s mo H; exact H|].
      apply mspecL_pointwise. intros s1 mo1 [(k & Hk & Ho1 & Hck) Hlen].
      eapply mspecL_bind with (Q1 := fun _ s mo => own [(buf', 65536 * 2 ^ Z.of_nat k)] s mo).
      * apply mspecL_sys; [intros; exact Logic.I|]. intros s mo [-> ->]. intros rsp mo' evs Hst.
        pose proof (nstep_dec_close fd mo1 rsp mo' evs Hst) as (_ & a & Hdec & Ha).
        assert (Hvm : m_vmmaps mo' = m_vmmaps mo1).
        { destruct a as [e|v]; [destruct Ha as (_ & -> & _); reflexivity|]. destruct Ha as (_ & _ & ->). apply m_vmmaps_with_fds. }
        destruct (own_after_nodeL _ _ _ _ _ _ _ Ho1 Hst Hvm) as [Ho' LB]. split; [exact LB|]. intros; exact Ho'.
      * intros _. apply mspecL_ret. intros s mo Ho. split; [| exact Hlen]. exists k. auto.
Qed.

Variable runc : Z -> list Z -> MC PState Z.
Hypothesis Hrunc : forall b cap cfg payload, 65536 <= cap <= MAX_INPUT -> zlength payload <= MAX_INPUT ->
  cspecL B (own [(b, cap)]) (runc cfg payload) (fun _ => own' [(b, cap)]).

Lemma main_modelC_L : forall argv,
  cspecL B (own []) (CRSimAnd7More.DriverC.main_model io drv_malloc drv_free read_stage alloc_init runc alloc_count
    argv)
         (fun _ s mo => exists X', own' X' s mo).
Proof.
  intros argv. unfold CRSimAnd7More.DriverC.main_model.
  apply cspecL_if; intros _.
  { apply cspecL_lift. eapply mspecL_seq; [apply Hdiag|]. intros _. apply mspecL_ret. intros s mo Ho. exists []; apply Hoo'; exact Ho. }
  eapply cspecL_bind; [apply cspecL_lift; apply read_all_L|].
  intros [|buf content]; cbn beta iota; [apply cspecL_ret; intros s mo [X' H]; exists X'; apply Hoo'; exact H|].
  apply cspecL_pure. intros Hlen. apply cspecL_exI. intros k. apply cspecL_pure_l. intros Hk.
  apply (cspecL_pre B _ (fun s mo => own [(buf, 65536 * 2 ^ Z.of_nat k)] s mo /\ zlength content <= 65536 * 2 ^ Z.of_nat k)); [| intros s mo H; exact H].
  apply cspecL_pointwise. intros s0 mo0 [Ho0 Hck]. apply (cspecL_pre B _ (own [(buf, 65536 * 2 ^ Z.of_nat k)])); [| intros s mo [-> ->]; exact Ho0].
  pose proof (pow2_le_1024_rd k Hk) as Hp.
  apply cspecL_if; intros _.
  { apply cspecL_lift. eapply mspecL_seq; [apply Hdiag|]. intros _. eapply mspecL_seq; [apply Hdf|]. intros _. apply mspecL_ret. intros s mo Ho; exists []; apply Hoo'; exact Ho. }
  apply cspecL_if; intros _.
  { apply cspecL_lift. eapply mspecL_seq; [apply Hdiag|]. intros _. eapply mspecL_seq; [apply Hdf|]. intros _. apply mspecL_ret. intros s mo Ho; exists []; apply Hoo'; exact Ho. }
  eapply cspecL_seq; [apply cspecL_lift; apply Hinit|]. intros _.
  assert (Hcap : 65536 <= 65536 * 2 ^ Z.of_nat k <= MAX_INPUT) by (pose proof (Z.pow_pos_nonneg 2 (Z.of_nat k) ltac:(lia) ltac:(lia)); unfold MAX_INPUT; lia).
  eapply cspecL_seq; [apply Hrunc; [exact Hcap| etransitivity; [| exact Hlen]; unfold zlength; rewrite length_skipn; lia]|]. intros status.
  eapply cspecL_seq with (R := own' [(buf, 65536 * 2 ^ Z.of_nat k)]).
  { apply cspecL_lift. destruct (Z.testbit _ 15); [|apply mspecL_ret; intros s mo H; exact H].
    eapply mspecL_seq; [apply Hcount|]. intros n. apply mspecL_ret. intros s mo H; exact H. }
  intros status'. eapply cspecL_seq; [apply cspecL_lift; apply Hdf'|]. intros _. apply cspecL_ret. intros s mo Ho. exists []. exact Ho.
Qed.

Lemma exit_model_L' : forall code,
  mspecL (fun s mo => exists X, own' X s mo) (exit_model io code) (fun _ _ _ => False).
Proof.
  intros code. unfold exit_model. eapply mspecL_seq with (R := fun s mo => exists X, own' X s mo).
  - apply mspecL_exI. intros X. eapply mspecL_post; [apply Hexit|]. intros a s mo Ho. exists X. exact Ho.
  - intros _. apply mspecL_sys; [intros; exact Logic.I|]. intros s mo _ rsp mo' evs Hst. destruct (nstep_exit_none _ _ _ _ _ Hst).
Qed.
End DriverL.
End LB_PStdio.
