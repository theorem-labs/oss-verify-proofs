(** * ZL2W.RtPlainNil (unit-d,           ;           s2: PLAIN_NIL, standalone). NEW.
           's StartupRtA5 premise [T_NIL : exists t, tid_ok t /\ T t []] at T := RtPlainTop.Tdef cu_spec u2win_spec
    inp, for every valid input:
    - [] is in the plain whole program's tsem because ONE complete granted path exists from the plain partner
      (sP0, moP inp t): lps's open may always fail with an openat errno (Lib/Nodes [open_result]'s left arm; too
      long / empty / not found are errno answers already), so cli prints "cannot open" (or the usage line when
      argc <> 2), main returns 2, and the exit's stdout flush issues nothing before NExit 2 ([pn_whole_texit]). No
      memory request is on that path. tsem counts a step only through a nonempty continuation, which the rest of
      the path supplies ([pn_texit_tsem_nil]).
    - unrP (the main reaches no Unr at some fuel): ZL2W/RtWireModel.main_spec at the plain partner (heap_entry2_P),
      at the fuel RtWireTop.rt_whole_fo picks from RT_MODEL's text, since nstep_ok is inside nstep_rt ([pn_unr]).
    THE RESULTS:
    - [plain_nil_all]: from RT_MODEL's text, at EVERY tid in range;
    - [plain_nil_one_of_RT] / [plain_nil_of_RT]: the same at t := Z_to_bv 64 1, and in T_NIL's existential form;
    - [plain_nil1] / [plain_nil1_one]: closed at 1.3.1 (RT_MODEL by Z2HaltsPlain.rt_model). *)

Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.SliaPin.S_W5P_P_Z_infl_defs.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Specs Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Decode Ceiling NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Prog Driver.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Import RtPairSim RtPairA MSafeFORt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtHeapInst2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.ZL2.RtLoop asan_ubsan_agrees.ZL2.Z2IH17 asan_ubsan_agrees.ZL2.Z2HaltsPlain asan_ubsan_agrees.ZL2.RtMSpec.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5D.ImplJA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtImage.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainP1.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainAngW.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireModel.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireTop.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireHarn.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireHarnB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireMain.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.
(*         (B): the A tree's text (        's     twin + Z2HaltsPlain RTM131) under the name map RtOpenSafe -> RtOpenSafeB *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtOpenSafeB.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.SliaPin.S_W5P_P_Z_infl_defs.slia_W5P_P_Z_infl_defs. (* slia pin (        applier): winner W5P/P/Z_infl_defs.v *)
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

(* kitfix4 alias stage: Module DR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt expanded *)
(* kitfix4 alias stage: Module IJ := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5D.ImplJA expanded *)
(* kitfix4 alias stage: Module RI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtImage expanded *)
(* kitfix4 alias stage: Module P1 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainP1 expanded *)
(* kitfix4 alias stage: Module PT := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop expanded *)
(* kitfix4 alias stage: Module W := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainAngW expanded *)
(* kitfix4 alias stage: Module WMd := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireModel expanded *)
(* kitfix4 alias stage: Module WT := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireTop expanded *)
(* kitfix4 alias stage: Module WH := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireHarn expanded *)
(* kitfix4 alias stage: Module WB := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireHarnB expanded *)
(* kitfix4 alias stage: Module WN := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireMain expanded *)
(* kitfix4 alias stage: Module CS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec expanded *)
(* kitfix4 alias stage: Module RMS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec expanded *)
(* kitfix4 alias stage: Module HI2 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtHeapInst2 expanded *)

Local Notation psegs := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtImage.rt_psegs.

(* ------------------------------------------------------------------------- *)
(** * 1. Paths and complete paths, generic *)

Lemma pn_mono : forall (s1 s2 : node -> Model -> resp -> Model -> list event -> Prop) {R} (t : itree node R)
    mo tr r mo',
  (forall n m rsp m' evs, s1 n m rsp m' evs -> s2 n m rsp m' evs) -> tpath s1 t mo tr r mo' -> tpath s2 t mo tr r mo'.
Proof.
  intros s1 s2 R t. induction t as [r0|n k IH|k IH]; intros mo tr r mo' Hs Hp; cbn [tpath] in *.
  - exact Hp.
  - destruct Hp as (rsp & mo1 & evs & tr' & Hst & Hp & ->). exists rsp, mo1, evs, tr'.
    split; [exact (Hs _ _ _ _ _ Hst)|]. split; [exact (IH rsp mo1 tr' r mo' Hs Hp)| reflexivity].
  - destruct Hp as [bs Hp]. exists bs. exact (IH bs mo tr r mo' Hs Hp).
Qed.

Lemma pn_texit_ebind : forall (step : node -> Model -> resp -> Model -> list event -> Prop)
    (nx : node -> Model -> word -> Model -> Prop) {A B} (t : itree node (exc A)) (f : A -> itree node (exc B))
    mo tr1 a mo1 tr2,
  tpath step t mo tr1 (Ok a) mo1 -> texit step nx (f a) mo1 tr2 -> texit step nx (ebind t f) mo (tr1 ++ tr2).
Proof.
  intros step nx A B t. induction t as [r|n k IH|k IH]; intros f mo tr1 a mo1 tr2 Hp He;
    unfold ebind in *; cbn [ITree.bind tpath texit] in *.
  - destruct Hp as (-> & -> & ->). cbn [app]. exact He.
  - destruct Hp as (rsp & mo2 & evs & tr' & Hst & Hp & ->). right. exists rsp, mo2, evs, (tr' ++ tr2).
    split; [exact Hst|]. split; [exact (IH rsp f mo2 tr' a mo1 tr2 Hp He)| symmetry; apply app_assoc].
  - destruct Hp as [bs Hp]. exists bs. exact (IH bs f mo tr1 a mo1 tr2 Hp He).
Qed.

(** a complete granted path puts [] in tsem, whatever the continuation *)
Lemma pn_texit_tsem_nil : forall {R} (t : itree node R) mo tr (K : R -> Model -> TSet),
  texit nstep_ok nexit t mo tr -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5D.ImplJA.tsem nstep_ok nexit t mo K [].
Proof.
  intros R t. induction t as [r|n k IH|k IH]; intros mo tr K He; cbn [texit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5D.ImplJA.tsem] in *.
  - destruct He.
  - destruct He as [(code & mo' & Hx & _)|(rsp & mo1 & evs & tr' & Hst & He & _)].
    + left. exists code, mo'. split; [exact Hx| exact I].
    + right. exists rsp, mo1, evs. split; [exact Hst|].
      split; [exists []; exact (IH rsp mo1 tr' K He)| exact (or_introl I)].
  - destruct He as [bs He]. exists bs. exact (IH bs mo tr K He).
Qed.

(** the monad's path kit, in "some trace" form *)
Lemma pn_tpb : forall {St A B} (m : M St A) (f : A -> M St B) s mo a s1 mo1 r mo2,
  (exists tr1, tpath nstep_ok (m s) mo tr1 (Ok (a, s1)) mo1) ->
  (exists tr2, tpath nstep_ok (f a s1) mo1 tr2 (Ok r) mo2) ->
  exists tr, tpath nstep_ok (mbind m f s) mo tr (Ok r) mo2.
Proof.
  intros St A B m f s mo a s1 mo1 r mo2 [tr1 H1] [tr2 H2]. exists (tr1 ++ tr2). unfold mbind.
  rewrite tpath_ebind. right. exists tr1, (a, s1), mo1, tr2. split; [exact H1|]. split; [exact H2| reflexivity].
Qed.

Lemma pn_tp_eq : forall {St A} (t : itree node (exc (A * St))) (a : A) (s : St) mo,
  t = Ret (Ok (a, s)) -> exists tr, tpath nstep_ok t mo tr (Ok (a, s)) mo.
Proof. intros St A t a s mo ->. exists []. cbn [tpath]. repeat split. Qed.

Lemma pn_tpr : forall {St A} (a : A) (s : St) mo, exists tr, tpath nstep_ok (mret a s) mo tr (Ok (a, s)) mo.
Proof. intros St A a s mo. apply pn_tp_eq. reflexivity. Qed.

Lemma pn_tps : forall {St A} n (dec : resp -> option A) (s : St) mo rsp mo' evs a,
  nstep_ok n mo rsp mo' evs -> dec rsp = Some a -> exists tr, tpath nstep_ok (msys n dec s) mo tr (Ok (a, s)) mo'.
Proof.
  intros St A n dec s mo rsp mo' evs a Hs Hd. exists evs. unfold msys. rewrite tpath_enode.
  exists rsp. split; [exact Hs|]. cbv beta. rewrite Hd. reflexivity.
Qed.

Lemma pn_texit_mbind : forall {St A B} (m : M St A) (f : A -> M St B) s mo a s1 mo1,
  (exists tr1, tpath nstep_ok (m s) mo tr1 (Ok (a, s1)) mo1) ->
  (exists tr2, texit nstep_ok nexit (f a s1) mo1 tr2) ->
  exists tr, texit nstep_ok nexit (mbind m f s) mo tr.
Proof.
  intros St A B m f s mo a s1 mo1 [tr1 H1] [tr2 H2]. exists (tr1 ++ tr2). unfold mbind.
  exact (pn_texit_ebind nstep_ok nexit (m s) (fun p => f (fst p) (snd p)) mo tr1 (a, s1) mo1 tr2 H1 H2).
Qed.

Lemma pn_texit_exit : forall {St A} c (dec : resp -> option A) (s : St) mo,
  exists tr, texit nstep_ok nexit (msys (NExit c) dec s) mo tr.
Proof.
  intros St A c dec s mo. unfold msys, enode.
  exists [ExitEv (bv_and (Z_to_bv 64 c) (Z_to_bv 64 255))
            (fs_observe (m_fs (with_halted (bv_and (Z_to_bv 64 c) (Z_to_bv 64 255)) mo)))].
  cbn [texit]. left.
  exists (bv_and (Z_to_bv 64 c) (Z_to_bv 64 255)), (with_halted (bv_and (Z_to_bv 64 c) (Z_to_bv 64 255)) mo).
  split; [cbn [nexit]; split; reflexivity| reflexivity].
Qed.

(* ------------------------------------------------------------------------- *)
(** * 2. The I/O answers the short path takes *)

Lemma pn_zlength_app : forall {A} (l1 l2 : list A), zlength (l1 ++ l2) = zlength l1 + zlength l2.
Proof. intros. unfold zlength. rewrite length_app. lia. Qed.

Lemma pn_zlength_nonneg : forall {A} (l : list A), 0 <= zlength l.
Proof. intros. unfold zlength. lia. Qed.

Lemma pn_zlength_nil : forall {A}, zlength (@nil A) = 0.
Proof. reflexivity. Qed.

Lemma pn_iov_total_start : forall buf p, iov_total (iov_start buf p) = zlength buf + zlength p.
Proof.
  intros buf p. unfold iov_total, iov_start, zlength.
  destruct buf as [|b buf']; cbn [concat]; rewrite ?app_nil_r, ?length_app; cbn [length]; lia.
Qed.

Lemma pn_iov_total_nonneg : forall iovs, 0 <= iov_total iovs.
Proof. intros. unfold iov_total, zlength. lia. Qed.

Lemma pn_length_concat_to_bytes : forall l : list (list Z), length (concat (map to_bytes l)) = length (concat l).
Proof.
  induction l as [|x l IH]; cbn [map concat]; [reflexivity|].
  rewrite !length_app, IH. unfold to_bytes. rewrite length_map. reflexivity.
Qed.

Lemma pn_dec_writev_full : forall total, 0 <= total < 2 ^ 64 ->
  dec_writev total (eff0 (Z_to_bv 64 total)) = Some total.
Proof.
  intros total Ht. unfold dec_writev, eff0. cbv beta iota. rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainAngW.u64_small by exact Ht.
  destruct (Z.eq_dec total 0) as [->|Hn]; [reflexivity|].
  replace ((1 <=? total) && (total <=? total)) with true; [rewrite orb_true_r; reflexivity|].
  symmetry. apply andb_true_intro. split; apply Z.leb_le; lia.
Qed.

(** lps's writev may write everything *)
Lemma pn_writev_all : forall fd (iovs : list (list Z)) mo,
  exists evs, nstep_ok (NWritev fd (map to_bytes iovs)) mo (eff0 (Z_to_bv 64 (iov_total iovs))) mo evs.
Proof.
  intros fd iovs mo.
  pose proof (pn_length_concat_to_bytes iovs) as EL.
  assert (Et : iov_total iovs = Z.of_nat (length (concat iovs))) by reflexivity.
  destruct (Nat.eq_dec (length (concat iovs)) 0) as [E0|E0].
  - exists []. split; [| exact I]. cbn [nstep_rt nstep]. split; [reflexivity|]. left.
    split; [apply length_zero_iff_nil; lia|]. rewrite Et, E0. split; reflexivity.
  - exists (map (WriteEv (Z_to_bv 64 fd)) (firstn (length (concat iovs)) (concat (map to_bytes iovs)))).
    split; [| exact I]. cbn [nstep_rt nstep]. split; [reflexivity|]. right.
    exists (length (concat iovs)). split; [lia|]. rewrite Et. split; reflexivity.
Qed.

Lemma pn_stdio_writev : forall {St} fd buf s0 (s : St) mo, iov_total (iov_start buf s0) < 2 ^ 63 ->
  exists tr, tpath nstep_ok (@stdio_writev St fd buf s0 s) mo tr (Ok (tt, s)) mo.
Proof.
  intros St fd buf s0 s mo HL. unfold stdio_writev, WV_FUEL. cbn [mloop].
  destruct (pn_writev_all fd (iov_start buf s0) mo) as [evs Hst].
  pose proof (pn_iov_total_nonneg (iov_start buf s0)) as N.
  apply (pn_tpb _ _ s mo (inr tt) s mo).
  - unfold wv_body. apply (pn_tpb _ _ s mo (iov_total (iov_start buf s0)) s mo).
    + apply (pn_tps _ _ s mo _ mo evs _ Hst). apply pn_dec_writev_full. lia.
    + cbv beta. rewrite Z.eqb_refl. cbv iota. apply pn_tpr.
  - cbv beta iota. apply pn_tpr.
Qed.

Lemma pn_stderr_pieces : forall {St} ps buf (s : St) mo, zlength buf + zlength (concat ps) < 2 ^ 63 ->
  exists buf', (exists tr, tpath nstep_ok (@stderr_pieces St buf ps s) mo tr (Ok (buf', s)) mo)
               /\ zlength buf' <= zlength buf + zlength (concat ps).
Proof.
  intros St ps. induction ps as [|p ps IH]; intros buf s mo HL.
  - exists buf. split; [cbn [stderr_pieces]; apply pn_tpr|]. cbn [concat].
    pose proof (@pn_zlength_nil Z). lia.
  - assert (Ec : zlength (concat (p :: ps)) = zlength p + zlength (concat ps))
      by (cbn [concat]; apply pn_zlength_app).
    pose proof (pn_zlength_nonneg buf) as N1. pose proof (pn_zlength_nonneg p) as N2.
    pose proof (pn_zlength_nonneg (concat ps)) as N3. pose proof (@pn_zlength_nil Z) as N0.
    rewrite Ec in *. cbn [stderr_pieces].
    match goal with |- context [if ?b then _ else _] => destruct b end.
    + destruct (IH [] s mo) as (buf' & Hp & Hb); [lia|].
      exists buf'. split; [| lia].
      apply (pn_tpb _ _ s mo tt s mo); [| exact Hp].
      apply pn_stdio_writev. rewrite pn_iov_total_start. lia.
    + destruct (IH (buf ++ p) s mo) as (buf' & Hp & Hb); [rewrite pn_zlength_app; lia|].
      exists buf'. split; [exact Hp|]. rewrite pn_zlength_app in Hb. lia.
Qed.

Lemma pn_stderr_fprintf : forall {St} ps (s : St) mo, zlength (concat ps) < 2 ^ 63 ->
  exists tr, tpath nstep_ok (@stderr_fprintf St ps s) mo tr (Ok (tt, s)) mo.
Proof.
  intros St ps s mo HL. unfold stderr_fprintf. pose proof (@pn_zlength_nil Z) as N0.
  destruct (pn_stderr_pieces ps [] s mo) as (buf' & Hp & Hb); [lia|].
  apply (pn_tpb _ _ s mo buf' s mo); [exact Hp|].
  cbv beta. apply pn_stdio_writev. rewrite pn_iov_total_start. pose proof (pn_zlength_nonneg buf'). lia.
Qed.

Lemma pn_zl_usage : forall a0, zlength (concat (pieces_usage a0)) = zlength a0 + 14.
Proof.
  intros a0. assert (E : zlength (concat (pieces_usage [])) = 14) by reflexivity.
  unfold pieces_usage in *. cbn [concat] in *. rewrite !pn_zlength_app in *.
  pose proof (@pn_zlength_nil Z). lia.
Qed.

Lemma pn_zl_cannot_open : forall p, zlength (concat (pieces_cannot_open p)) = zlength p + 18.
Proof.
  intros p. assert (E : zlength (concat (pieces_cannot_open [])) = 18) by reflexivity.
  unfold pieces_cannot_open in *. cbn [concat] in *. rewrite !pn_zlength_app in *.
  pose proof (@pn_zlength_nil Z). lia.
Qed.

Lemma pn_diag_usage : forall a0 (s : Prog.PState) mo, zlength a0 < 2 ^ 62 ->
  exists tr, tpath nstep_ok (Driver.io_diag OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.io (Driver.DUsage a0) s) mo tr (Ok (tt, s)) mo.
Proof. intros a0 s mo HL. apply (pn_stderr_fprintf (pieces_usage a0) s mo). rewrite pn_zl_usage. lia. Qed.

Lemma pn_diag_cannot_open : forall p (s : Prog.PState) mo, zlength p < 2 ^ 62 ->
  exists tr, tpath nstep_ok (Driver.io_diag OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.io (Driver.DCannotOpen p) s) mo tr (Ok (tt, s)) mo.
Proof.
  intros p s mo HL. apply (pn_stderr_fprintf (pieces_cannot_open p) s mo). rewrite pn_zl_cannot_open. lia.
Qed.

(** lps's open may fail with an errno at every name (        ,     /     (a),           's A form: where the open is
    safe, the guard of RtPairA.nstep_ok's NOpen arm) *)
Lemma pn_nopen_err : forall p mo, nsafe_rt (NOpen p) mo -> exists e, (1 <= e <= 4095) /\ nstep_ok (NOpen p) mo (efferr e) mo [].
Proof.
  intros p mo Hs.
  assert (OR : forall ent, open_result mo ent (efferr ENOMEM) mo).
  { intros ent. left. exists ENOMEM. split; [exact (or_introl eq_refl)| split; reflexivity]. }
  assert (R1 : 1 <= ENAMETOOLONG <= 4095) by (unfold ENAMETOOLONG; lia).
  assert (R2 : 1 <= ENOENT <= 4095) by (unfold ENOENT; lia).
  assert (R3 : 1 <= ENOMEM <= 4095) by (unfold ENOMEM; lia).
  unfold nstep_ok. cbn [nstep_rt mem_granted].
  destruct (Nat.leb path_max (length p)); cbv beta iota.
  - exists ENAMETOOLONG. split; [exact R1|]. split; [| exact Hs]. split; [reflexivity|]. split; [reflexivity| left; reflexivity].
  - (*         (7706 open_rel): ENOMEM is always among the walk's refusals (RelSpec.enomem_open_errs) *)
    exists ENOMEM. split; [exact R3|]. split; [| exact Hs]. split; [reflexivity|].
    left. exists ENOMEM. split; [apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RelSpec.enomem_open_errs| split; reflexivity].
    
    
      
      
        
        
Qed.

Lemma pn_dec_open_err : forall e, 1 <= e <= 4095 -> dec_open (efferr e) = Some (SErr e).
Proof.
  intros e He. unfold dec_open, dec_plain, efferr, eff0. cbv beta iota.
  rewrite errno_of_errno_ret by exact He. reflexivity.
Qed.

(**         (the v6 driver opens its file by NOpenR, Lib/OpenShort.orel0x): ENOMEM is an answer at every name *)
Lemma pn_nopenr_err : forall p mo, nsafe (NOpenR p) mo -> exists e, (1 <= e <= 4095) /\ nstep_ok (NOpenR p) mo (efferr e) mo [].
Proof.
  intros p mo Hs. exists ENOMEM. split; [unfold ENOMEM; lia|].
  unfold nstep_ok. cbn [nstep_rt mem_granted]. split; [| exact Hs]. split; [reflexivity|].
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.OpenShort.orel0x.
  destruct (Nat.leb path_max (length p)); [split; [right; reflexivity| reflexivity]|].
  destruct p as [|b q]; [split; [right; reflexivity| reflexivity]|].
  left. exists ENOMEM. split; [apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RelSpecF.enomem_oerrs| split; reflexivity].
Qed.

(* ------------------------------------------------------------------------- *)
(** * 3. The short path: main returns 2, then the exit *)

Theorem pn_main_fail : forall {ptr : Type} (dm : Z -> M Prog.PState (option ptr)) df rs ai run ac argv
    (s : Prog.PState) mo,
  zlength (nth 0 argv []) < 2 ^ 62 ->
  (Z.of_nat (length argv) = 2 -> zlength (nth 1 argv []) < 2 ^ 62) ->
  (Z.of_nat (length argv) = 2 -> nsafe (NOpenR (map (Z_to_bv 8) (nth 1 argv []))) mo) ->
  exists tr, tpath nstep_ok (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.main_model OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.io dm df rs ai run ac argv s) mo tr (Ok (2, s)) mo.
Proof.
  intros ptr dm df rs ai run ac argv s mo H0 H1 H2. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.main_model.
  destruct (Z.of_nat (length argv) =? 2) eqn:E; cbn [negb]; cbv iota.
  - apply Z.eqb_eq in E. specialize (H1 E). specialize (H2 E).
    apply (pn_tpb _ _ s mo Driver.RdExit s mo); [| cbv beta iota; apply pn_tpr].
    unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.read_all. destruct (pn_nopenr_err (map (Z_to_bv 8) (nth 1 argv [])) mo H2) as (e & He & Hst).
    apply (pn_tpb _ _ s mo (SErr e) s mo); [exact (pn_tps _ _ s mo _ mo [] _ Hst (pn_dec_open_err e He))|].
    cbv beta iota. apply (pn_tpb _ _ s mo tt s mo); [| cbv beta; apply pn_tpr].
    apply pn_diag_cannot_open. exact H1.
  - apply (pn_tpb _ _ s mo tt s mo); [| cbv beta; apply pn_tpr].
    apply pn_diag_usage. exact H0.
Qed.

Lemma pn_so_buf_init : forall r, so_buf (Prog.ps_so (Prog.ps_init r)) = [].
Proof. reflexivity. Qed.

Lemma pn_exit_flush : forall (s : Prog.PState) mo, so_buf (Prog.ps_so s) = [] ->
  exists tr, tpath nstep_ok (@stdout_exit_flush Prog.PState Prog.ps_so Prog.set_so_ps s) mo tr (Ok (tt, s)) mo.
Proof.
  intros s mo Hb. unfold stdout_exit_flush.
  apply (pn_tpb _ _ s mo (Prog.ps_so s) s mo).
  - unfold rd_so. apply (pn_tpb _ _ s mo s s mo); apply pn_tp_eq; reflexivity.
  - cbv beta. rewrite Hb. apply pn_tp_eq. reflexivity.
Qed.

Lemma pn_exit_texit : forall code (s : Prog.PState) mo, so_buf (Prog.ps_so s) = [] ->
  exists tr, texit nstep_ok nexit (Driver.exit_model OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Driver_rt.io code s) mo tr.
Proof.
  intros code s mo Hb. unfold Driver.exit_model.
  apply (pn_texit_mbind _ _ s mo tt s mo).
  - exact (pn_exit_flush s mo Hb).
  - cbv beta. apply pn_texit_exit.
Qed.

(* ------------------------------------------------------------------------- *)
(** * 4. RT_MODEL at 1.3.1 (Z2HaltsPlain.rt_model, as ZL2W/RtExit02T uses it) *)

Lemma RTM131 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireHarn.RT_MODEL_txt.
Proof.
  intros p junk grant fs Hfs inp Hb Hl.
  exact (@Z2HaltsPlain.rt_model OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr (fun _ => RtLoop.RZ_OK) (Z2IH17.ie_ok_const OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr)
           p junk grant fs Hfs inp Hb Hl).
Qed.

(* ------------------------------------------------------------------------- *)
(** * 5. PLAIN_NIL *)

Section Nil.
Context {CE__ : Ceiling}.

(** the plain whole program from the plain partner has a complete granted path, at every fuel *)
Theorem pn_whole_texit : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireTop.LC_RT_prop -> forall fuel inp t, valid_input inp ->
  exists tr, texit nstep_ok nexit (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.wholeP OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.cu_spec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.u2win_spec fuel inp OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.sP0) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainP1.moP inp t) tr.
Proof.
  (*          (   , A twin of RtPlainNilB         ): the open's guard at the starting model, RtOpenSafe.open_safe_moP *)
  intros HLC fuel inp t VI. pose proof VI as (VARGV & _).
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireTop.argv_facts (in_argv inp) VARGV) as [Ha1 Ha0].
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.wholeP, rt_whole_g.
  apply (pn_texit_mbind _ _ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.sP0 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainP1.moP inp t) 2 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.sP0 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainP1.moP inp t)).
  - unfold rt_main_g. apply pn_main_fail; [exact Ha0| intros E; exact (proj1 (Ha1 E))|].
    intros E. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtOpenSafeB.open_safe_moP HLC inp t VI E).
  - cbv beta. apply pn_exit_texit. apply pn_so_buf_init.
Qed.

(** the plain main reaches no Unr at the fuel RT_MODEL gives (RtWireTop.rt_whole_fo's choice), from the partner *)
Theorem pn_unr : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireHarn.RT_MODEL_txt -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireTop.LC_RT_prop -> forall inp t, valid_input inp -> 0 < bv_unsigned t < PID_MAX_ENVELOPE ->
  exists fuel, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.unrP OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.cu_spec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.u2win_spec fuel inp t.
Proof.
  (*         (lps         , the plain top's form RtWireTop.rt_whole_fo): one fuel for every inode, and the launch
     premise LC_RT_prop of the driver's open, as RtWireMain.rt_halts_plain_of_RT takes it *)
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
  pose proof (HM OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.sP0 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainP1.moP inp t)) as HW.
  lazymatch type of HW with ?P -> _ => assert (PRE : P) end.

  { cbv beta. split; [| split; [| split; [| split]]].
    - apply (hk2_init _ _ (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtHeapInst2.rt_heap2 CE__) psegs (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainP1.moP inp t) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireModel.Gso (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainP1.heap_entry2_P inp t Ht RDR VIM)).
      reflexivity.
    - unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainP1.moP. rewrite m_fds_with_tid, m_fds_init_model. reflexivity.
    - unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainP1.moP. rewrite m_fs_with_tid, m_fs_init_model. reflexivity.
    - unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainP1.moP. reflexivity.
    - unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainP1.moP. exact (Forall_nil _). }
  specialize (HW PRE). unfold etwf_fo in HW.
  intros tr mo' Hp.
  exact (twf_fo_tpath _ _ _ tr Unr mo' HW
           (pn_mono nstep_ok nstep_rt _ _ _ _ _ (fun n m r m' e H => proj1 H) Hp)).
Qed.

(** PLAIN_NIL at every tid in range, from RT_MODEL's text *)
Theorem plain_nil_all : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireHarn.RT_MODEL_txt -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireTop.LC_RT_prop ->
  forall inp t, valid_input inp -> 0 < bv_unsigned t < PID_MAX_ENVELOPE ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.Tdef OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.cu_spec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.u2win_spec inp t [].
Proof.
  intros HRTM HLC inp t VI Ht. destruct (pn_unr HRTM HLC inp t VI Ht) as [fuel HU].
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.Tdef. exists fuel. split; [exact HU|].
  destruct (pn_whole_texit HLC fuel inp t VI) as [tr He].
  exact (pn_texit_tsem_nil _ _ tr _ He).
Qed.

Lemma pn_tid_one : 0 < bv_unsigned (Z_to_bv 64 1) < PID_MAX_ENVELOPE.
Proof. rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainAngW.u64_small by lia. split; [lia| apply Z.ltb_lt; reflexivity]. Qed.

(** at the one tid        's witness names (tid_ok_one's Z_to_bv 64 1) *)
Theorem plain_nil_one_of_RT : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireHarn.RT_MODEL_txt -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireTop.LC_RT_prop ->
  forall inp, valid_input inp -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.Tdef OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.cu_spec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.u2win_spec inp (Z_to_bv 64 1) [].
Proof. intros HRTM HLC inp VI. exact (plain_nil_all HRTM HLC inp (Z_to_bv 64 1) VI pn_tid_one). Qed.

(** T_NIL's existential form *)
Theorem plain_nil_of_RT : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireHarn.RT_MODEL_txt -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireTop.LC_RT_prop ->
  forall inp, valid_input inp ->
  exists t, 0 < bv_unsigned t < PID_MAX_ENVELOPE /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.Tdef OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.cu_spec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.u2win_spec inp t [].
Proof.
  intros HRTM HLC inp VI. exists (Z_to_bv 64 1). split; [exact pn_tid_one| exact (plain_nil_one_of_RT HRTM HLC inp VI)].
Qed.

(** closed at 1.3.1 *)
Theorem plain_nil1_one : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireTop.LC_RT_prop -> forall inp, valid_input inp -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.Tdef OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.cu_spec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.u2win_spec inp (Z_to_bv 64 1) [].
Proof. intros HLC. exact (plain_nil_one_of_RT RTM131 HLC). Qed.

Theorem plain_nil1 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireTop.LC_RT_prop -> forall inp, valid_input inp ->
  exists t, 0 < bv_unsigned t < PID_MAX_ENVELOPE /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainTop.Tdef OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.cu_spec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.u2win_spec inp t [].
Proof. intros HLC. exact (plain_nil_of_RT RTM131 HLC). Qed.

End Nil.
