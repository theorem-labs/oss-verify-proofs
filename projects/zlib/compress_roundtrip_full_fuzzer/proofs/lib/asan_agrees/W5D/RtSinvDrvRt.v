(** * W5D.RtSinvDrvRt —                   (row 1 step 1, G2; unit-d        /       ,           s7).  NEW.
    W5D/RtSinvDrv (       's sinv driver) at the ROW-1 PLAIN run's own step relation [nstep_rt] (every answer lps
    gives, refusals included) instead of [nstep_ok] (granted answers only), with the allocator laws at nstep_rt
    ([alloc_laws_rt], unit-d's ZL2W/RtPlainLawsRt) on BOTH sides.  Why: the plain machine can take a FORCED brk refusal
    (a mapping placed right above the break; unit-d's        finding), so the plain tree's junk-Pick invariance must
    hold over every nstep_rt path; RtSinvDrv's [~ tstuck nstep_ok] premise is the demonic no-stop fact that fails there.
    Made by a three-way merge onto the base ZL2/RtPairADrv (        ) of
    - RtSinvDrv's edits (the SJ judgment, the junk-blind inflate handle relation, not-silent at the observable sites),
    - ZL2/RtPairADrvN's r5b count bookkeeping (a count reserve [Z.of_nat (length X) + k <= PAIR_NLIVE] beside every
      byte reserve), which alloc_laws_rt's budgeted malloc fields need on both sides
    (                 , then by hand: the conflicts; the allocator pairs [pair_dm] .. [pair_gf] are RtSinvDrv's
    two-sided ones with both sides' budgets; the law names; nstep_ok -> nstep_rt).
    The top: [rt_sinv_rt], the whole program keeps [sinv] at nstep_rt from any empty-heap state of a law-abiding
    allocator, under its [tglob] and with no reachable stop (both free at the plain instance: ZL2W/RtPlainSinvRt). *)

Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5B.SliaPin.S_W5P_P_Z_infl_defs.
From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Uaccess.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import ITree Nodes Decode Ceiling NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Prog Driver.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateState Inflate HarnessFacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzI Require Import IRealS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop asan_agrees.ZL2.DhRt asan_agrees.ZL2.D4dLoop asan_agrees.ZL2.D5Compress2 asan_agrees.ZL2.I3Init asan_agrees.ZL2.I4bRun plain_halts.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2 Require Z2WbAsk Z2JunkRI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2 Require D4d14 RtDeflate14.   (* [14] as RtMSpec / RtPairA *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.Spec.PngModel.Deflate plain_halts.Spec.PngModel.Chunk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2 Require Import RtMSpec RtPairSim RtPairA RtPairSimN RtPairAN.
(*         (               (c)): the fstat checker's modules, for [FstatVm] below (no Import at top level) *)
Require LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.Prelude LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.Fs.Stat
        LinuxProcessSemantics.LinuxProcessSem.Sys.Fs.Stat.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS Require ShapeAlg.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtSinvKit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainLawsRt.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5B.SliaPin.S_W5P_P_Z_infl_defs.slia_W5P_P_Z_infl_defs. (* slia pin (        applier): winner W5P/P/Z_infl_defs.v *)
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

(* kitfix4 alias stage: Module DRD := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt expanded *)
(* kitfix4 alias stage: Module SPT := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Target expanded *)
(* kitfix4 alias stage: Module ZT := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.ZTarget expanded *)
(* kitfix4 alias stage: Module TRD := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Target_rt expanded *)
(* kitfix4 alias stage: Module PD := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.PngModel.Deflate expanded *)
(* kitfix4 alias stage: Module PC := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.PngModel.Chunk expanded *)

Section SinvDrv.
(** J's silent nodes (the instance: the memory requests and madvise): no observable node, and not the exit *)
Variable silentJ : node -> Prop.
Hypothesis NSo : forall n, obs_node n -> ~ silentJ n.
Hypothesis NSx : forall c, ~ silentJ (NExit c).
Hypothesis NSe : forall n mo1 rsp mo2 evs, silentJ n -> nstep_rt n mo1 rsp mo2 evs -> evs = [].

(** ** 1. Two models that agree but for the address space *)

Definition with_vm (v : VmState) (m : Model) : Model :=
  mkModelOf (m_fd m) v (m_io m) (m_fsys m) (m_proc m) (m_lim m) (m_time m).

Lemma obs_eq_refl : forall mo, obs_eq mo mo.
Proof. intros mo. unfold obs_eq. repeat split. Qed.

Lemma obs_eq_sym : forall mo1 mo2, obs_eq mo1 mo2 -> obs_eq mo2 mo1.
Proof. intros mo1 mo2 (E1 & E2 & E3 & E4 & E5 & E6). unfold obs_eq. repeat split; symmetry; assumption. Qed.

Lemma obs_eq_trans : forall mo1 mo2 mo3, obs_eq mo1 mo2 -> obs_eq mo2 mo3 -> obs_eq mo1 mo3.
Proof.
  intros mo1 mo2 mo3 (E1 & E2 & E3 & E4 & E5 & E6) (F1 & F2 & F3 & F4 & F5 & F6). unfold obs_eq.
  repeat split; etransitivity; eassumption.
Qed.

Lemma obs_eq_with_vm : forall mo1 mo2, obs_eq mo1 mo2 -> mo2 = with_vm (m_vm mo2) mo1.
Proof.
  intros [a1 b1 c1 d1 e1 f1 g1] [a2 b2 c2 d2 e2 f2 g2] (E1 & E2 & E3 & E4 & E5 & E6). cbn in *. subst. reflexivity.
Qed.

Lemma obs_eq_vm : forall v m, obs_eq m (with_vm v m).
Proof. intros. unfold obs_eq. cbn. repeat split. Qed.

Lemma open_result_vm : forall mo ent eff mo' v,
  open_result mo ent eff mo' -> m_vm mo' = m_vm mo /\ open_result (with_vm v mo) ent eff (with_vm v mo').
Proof.
  intros mo ent eff mo' v H. destruct H as [(e & Hin & -> & ->)|H].
  - split; [reflexivity|]. left. exists e. auto.
  - cbv zeta in H. destruct H as (Hl & -> & ->). split; [reflexivity|]. right. cbv zeta.
    split; [exact Hl|]. split; reflexivity.
Qed.

(**         (7706 move): the #2049 open is the relation [open_rel] (resolved from the working directory). *)
Lemma open_rel_vm : forall path mo rsp mo' v,
  open_rel path mo rsp mo' -> m_vm mo' = m_vm mo /\ open_rel path (with_vm v mo) rsp (with_vm v mo').
Proof.
  intros path mo rsp mo' v [(e & Hin & -> & ->) | Hr].
  - split; [reflexivity|]. left. exists e. split; [exact Hin| split; reflexivity].
  - assert (Hres : open_res_of (with_vm v mo) path = open_res_of mo path) by reflexivity.
    unfold open_rel. rewrite Hres. unfold resolved_rel in Hr |- *.
    destruct (open_res_of mo path) as [k e| | | | | |]; [destruct e as [ino| |d|b]; [| |destruct d|] | | | | | |];
      try contradiction; try (destruct Hr as [-> ->]; split; [reflexivity| right; split; reflexivity]).
    all: unfold open_ok_rel in Hr |- *; destruct Hr as [(e & Hin & -> & ->) | (Hf & -> & ->)];
      [split; [reflexivity| right; left; exists e; split; [exact Hin| split; reflexivity]]
      | split; [reflexivity| right; right; split; [exact Hf| split; reflexivity]]].
Qed.

(**         (          ,                item (c)): fstat (the v6 harness's file pass) reads no part of the address
    space: its answer and its model (at most one stat pin, [check_fstat_shape]) move to a model that differs only
    there. *)
Section FstatVm.  (*          a Section here (this file's with_vm lives in Section SinvDrv); the Import ends with it *)
Import LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.Prelude LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.Fs.Stat
       LinuxProcessSemantics.LinuxProcessSem.Sys.Fs.Stat.

Lemma deliver_gen_vm : forall ok sb held (post post' : _ -> Model) (f : Model -> Model) eff m' evs,
  check_fstat_deliver_gen ok sb held post eff = CheckOk m' evs ->
  (forall bs, post' bs = f (post bs)) ->
  check_fstat_deliver_gen ok sb held post' eff = CheckOk (f m') evs.
Proof.
  intros ok sb held post post' f [r ws zs us cs cps] m' evs H Hp. unfold check_fstat_deliver_gen in H |- *.
  destruct ws as [|[a bs] [|? ?]]; destruct zs as [|? ?]; destruct us as [|? ?]; destruct cs as [|? ?];
    destruct cps as [|? ?]; cbn beta iota in H |- *; try discriminate H.
  destruct held as [b0|];
    repeat match type of H with context [if ?b then _ else _] => destruct b end; try discriminate H;
    injection H as <- <-; rewrite Hp; reflexivity.
Qed.

Lemma check_fstat_vm : forall i fd sb eff mo mo' evs v,
  check_fstat i fd sb eff mo = CheckOk mo' evs -> check_fstat i fd sb eff (with_vm v mo) = CheckOk (with_vm v mo') evs.
Proof.
  intros i fd sb eff mo mo' evs v H.
  assert (E1 : m_fds (with_vm v mo) = m_fds mo) by reflexivity.
  assert (E2 : m_fs (with_vm v mo) = m_fs mo) by reflexivity.
  assert (E3 : m_statpins (with_vm v mo) = m_statpins mo) by reflexivity.
  unfold check_fstat in H |- *. rewrite E1.
  destruct (fd_lookup (m_fds mo) fd) as [e|].
  2: { apply check_ret_only_ok_iff in H as (He & -> & ->). apply check_ret_only_ok_iff.
       split; [exact He| split; reflexivity]. }
  destruct e; try discriminate H;
    unfold check_fstat_devnull, check_fstat_urandom, check_fstat_devfd, check_fstat_chrdev,
      check_fstat_pinned, check_fstat_file, check_fstat_dir in H |- *;
    rewrite ?E2, ?E3;
    repeat match type of H with
      | context [if ?b then _ else _] => destruct b
      | context [match read_bytes_map ?w ?a ?n with _ => _ end] => destruct (read_bytes_map w a n)
      | context [match statpin_lookup ?pins ?id with _ => _ end] => destruct (statpin_lookup pins id)
    end;
    first [ discriminate H
          | apply check_ret_only_ok_iff in H as (He & -> & ->); apply check_ret_only_ok_iff;
            split; [exact He| split; reflexivity]
          | eapply (deliver_gen_vm _ _ _ _ _ (with_vm v)); [exact H|]; intros bs;
            try unfold file_pin_after; try unfold pinned_after; try unfold dir_pin_after;
            repeat match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity ].
Qed.
(**         (shared item,           ): [bv_eqb_refl64] below, here for the fstat lemmas *)
Lemma bv_eqb_refl64_fs : forall w : bv 64, bv_eqb w w = true.
Proof. intros w. apply bv_eqb_eq. reflexivity. Qed.

(**          the fstat delivery at another destination: the same bytes, the same model, the same events *)
Lemma deliver_gen_reloc : forall ok sb1 sb2 held (post : list byte -> Model) eff m' evs,
  check_fstat_deliver_gen ok sb1 held post eff = CheckOk m' evs ->
  exists bs, eff = mkEffect (Z_to_bv 64 0) [(sb1, bs)] [] /\
    check_fstat_deliver_gen ok sb2 held post (mkEffect (Z_to_bv 64 0) [(sb2, bs)] []) = CheckOk m' evs.
Proof.
  intros ok sb1 sb2 held post eff m' evs H.
  destruct (check_fstat_deliver_gen_ok _ _ _ _ _ _ _ H) as (bs & -> & -> & HWF & HOK & HH & ->).
  exists bs. split; [reflexivity|].
  unfold check_fstat_deliver_gen. cbv beta iota. rewrite !bv_eqb_refl64_fs. cbn [andb negb]. rewrite HWF, HOK.
  cbn [andb negb]. destruct held as [b0|]; [rewrite (HH b0 eq_refl)|]; reflexivity.
Qed.

(**          fstat at another destination of the same access class: a refusal stays the same refusal, a delivery
    moves to the new destination with the same bytes; the model and the events are the same *)
Lemma check_fstat_reloc : forall fd sb1 sb2 eff mo mo' evs,
  access_okb sb1 STAT_SIZE = access_okb sb2 STAT_SIZE ->
  check_fstat fstat_in0 fd sb1 eff mo = CheckOk mo' evs ->
  (exists r, eff = mkEffect r [] [] /\ check_fstat fstat_in0 fd sb2 eff mo = CheckOk mo' evs)
  \/ (exists bs, eff = mkEffect (Z_to_bv 64 0) [(sb1, bs)] [] /\
        check_fstat fstat_in0 fd sb2 (mkEffect (Z_to_bv 64 0) [(sb2, bs)] []) mo = CheckOk mo' evs).
Proof.
  intros fd sb1 sb2 eff mo mo' evs Ha H.
  destruct (fstat_in0_total sb1 (Z_to_bv 64 STAT_SIZE)) as [w1 W1].
  destruct (fstat_in0_total sb2 (Z_to_bv 64 STAT_SIZE)) as [w2 W2].
  unfold check_fstat in H |- *.
  destruct (fd_lookup (m_fds mo) fd) as [e|].
  2: { left. apply check_ret_only_ok_iff in H as (-> & -> & ->). eexists. split; [reflexivity|].
       apply check_ret_only_ok_iff. split; [reflexivity| split; reflexivity]. }
  destruct e; try discriminate H;
    unfold check_fstat_devnull, check_fstat_urandom, check_fstat_devfd, check_fstat_chrdev,
      check_fstat_pinned, check_fstat_file, check_fstat_dir in H |- *;
    rewrite ?W1 in H; rewrite ?W2; rewrite <- ?Ha;
    repeat match type of H with
      | context [if ?b then _ else _] => destruct b
      | context [match statpin_lookup ?pins ?id with _ => _ end] => destruct (statpin_lookup pins id)
    end;
    first [ discriminate H
          | left; apply check_ret_only_ok_iff in H as (-> & -> & ->); eexists; split; [reflexivity|];
            apply check_ret_only_ok_iff; split; [reflexivity| split; reflexivity]
          | right; destruct (deliver_gen_reloc _ sb1 sb2 _ _ _ _ _ H) as (bs & -> & H2);
            exists bs; split; [reflexivity| exact H2] ].
Qed.

(**          two fstat buffers of the same access class (the kernel's [access_okb] test of every fstat arm) *)
Definition fstat_bufs_ok (b1 b2 : Z) : Prop :=
  access_okb (Z_to_bv 64 b1) STAT_SIZE = access_okb (Z_to_bv 64 b2) STAT_SIZE.

(**         (Fix B): two picks of the spec's fstat are always of one access class *)
Lemma fstat_kb_class : forall kb1 kb2, fstat_bufs_ok (fstat_kb kb1) (fstat_kb kb2).
Proof. intros kb1 kb2. exact (eq_trans (fstat_kb_ok kb1) (eq_sym (fstat_kb_ok kb2))). Qed.

(**          the NFstat node at another buffer of the same access class: the same events, and an answer that decodes
    the same (step_read_vm's twin) *)
Lemma step_fstat_vm : forall fd b1 b2 mo eff mo' evs v, fstat_bufs_ok b1 b2 ->
  nstep_rt (NFstat fd b1) mo eff mo' evs ->
  m_vm mo' = m_vm mo /\
  exists eff2, nstep_rt (NFstat fd b2) (with_vm v mo) eff2 (with_vm v mo') evs /\ dec_fstat_rt b2 eff2 = dec_fstat_rt b1 eff.
Proof.
  intros fd b1 b2 mo eff mo' evs v Ha H. unfold fstat_bufs_ok in Ha. cbn [nstep_rt nstep] in H |- *.
  destruct H as (e & He & Hc). split.
  - destruct (check_fstat_shape _ _ _ _ _ _ _ Hc) as [-> | (id & sp & ->)]; reflexivity.
  - destruct (check_fstat_reloc _ _ _ _ _ _ _ Ha Hc) as [(r & -> & H2) | (bs & -> & H2)].
    + exists (strip (mkEffect r [] [])). split.
      * exists (mkEffect r [] []). split; [reflexivity| exact (check_fstat_vm _ _ _ _ _ _ _ v H2)].
      * subst eff. reflexivity.
    + exists (strip (mkEffect (Z_to_bv 64 0) [(Z_to_bv 64 b2, bs)] [])). split.
      * eexists. split; [reflexivity| exact (check_fstat_vm _ _ _ _ _ _ _ v H2)].
      * subst eff. cbv [dec_fstat_rt strip eff_ret eff_writes eff_zeros eff_unmaps eff_copies].
        rewrite !bv_eqb_refl64_fs. reflexivity.
Qed.

End FstatVm.

(**         (               (c)): the 7706 driver main's open ([orel0x] at the read word), as [open_rel_vm] *)
Lemma orel0x_vm : forall path mo rsp mo' v,
  orel0x path mo rsp mo' -> m_vm mo' = m_vm mo /\ orel0x path (with_vm v mo) rsp (with_vm v mo').
Proof.
  intros path mo rsp mo' v H. destruct (orel0x_cases path) as [(Hne & Hl) | Hs].
  - apply (orel0x_plain _ _ _ _ Hne Hl) in H.
    assert (Hm : m_vm mo' = m_vm mo /\ orel 0 path (with_vm v mo) rsp (with_vm v mo')).
    { destruct H as [(e & Hin & -> & ->) | Hr].
      - split; [reflexivity|]. left. exists e. split; [exact Hin| split; reflexivity].
      - unfold oarm_rel in Hr. rewrite Z.eqb_refl in Hr.
        assert (Hres : ores_of 0 (with_vm v mo) path = ores_of 0 mo path) by reflexivity.
        unfold orel, oarm_rel. rewrite Hres, Z.eqb_refl. unfold resolved_rel in Hr |- *.
        destruct (ores_of 0 mo path) as [k e| | | | | |]; [destruct e as [ino| |d|b]; [| |destruct d|] | | | | | |];
          try contradiction; try (destruct Hr as [-> ->]; split; [reflexivity| right; split; reflexivity]).
        all: unfold open_ok_rel in Hr |- *; destruct Hr as [(e & Hin & -> & ->) | (Hf & -> & ->)];
          [split; [reflexivity| right; left; exists e; split; [exact Hin| split; reflexivity]]
          | split; [reflexivity| right; right; split; [exact Hf| split; reflexivity]]]. }
    destruct Hm as [Hm1 Hm2]. split; [exact Hm1| apply (orel0x_plain _ _ _ _ Hne Hl); exact Hm2].
  - destruct (orel0x_short _ _ _ _ Hs H) as [-> _]. split; [reflexivity|].
    unfold orel0x in H |- *. destruct (path_max <=? length path)%nat eqn:Ep.
    + destruct H as [Hr _]. split; [exact Hr| reflexivity].
    + destruct path as [|b q].
      * destruct H as [Hr _]. split; [exact Hr| reflexivity].
      * apply Nat.leb_gt in Ep. destruct Hs as [Hs|Hs]; [discriminate Hs| lia].
Qed.

(** writev, open, close and ioctl: the same answer from a model that differs only in its address space;        
    (               (c)): also the v6 file pass's fstat and getcwd, and the 7706 driver main's open *)
Definition same_obs (n : node) : Prop :=
  match n with
  | NWritev _ _ | NOpen _ | NClose _ | NIoctl _ _ | NFstat _ _ | NGetcwd _ _ | NOpenR _ => True
  | _ => False
  end.

Lemma step_obs_vm : forall n mo rsp mo' evs v, same_obs n ->
  nstep_rt n mo rsp mo' evs -> m_vm mo' = m_vm mo /\ nstep_rt n (with_vm v mo) rsp (with_vm v mo') evs.
Proof.
  intros n mo rsp mo' evs v Hn H. destruct n; try contradiction; cbn [nstep_rt nstep] in H |- *.
  - (* NWritev *) destruct H as [-> H]. split; [reflexivity|]. split; [reflexivity| exact H].
  - (* NOpen,          the 7706 [nstep_rt] *)
    destruct (path_max <=? length path)%nat.
    + destruct H as (-> & -> & He). split; [reflexivity| split; [reflexivity| split; [reflexivity| exact He]]].
    + destruct H as [-> H]. destruct (open_rel_vm _ _ _ _ v H) as [E H']. split; [exact E| split; [reflexivity| exact H']].
  - (* NClose *)
    destruct H as (-> & Hfd & H). change (m_fds (with_vm v mo)) with (m_fds mo).
    destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)); destruct H as [-> ->];
      (split; [reflexivity| split; [reflexivity| split; [exact Hfd| split; reflexivity]]]).
  - (* NIoctl *) destruct H as (-> & -> & ->). split; [reflexivity|]. repeat split.
  - (* NFstat,         (               (c)) *)
    destruct H as (e & He & Hc). split.
    + destruct (check_fstat_shape _ _ _ _ _ _ _ Hc) as [-> | (id & sp & ->)]; reflexivity.
    + exists e. split; [exact He| exact (check_fstat_vm _ _ _ _ _ _ _ v Hc)].
  - (* NGetcwd,          the answer reads only the working directory *)
    destruct H as (-> & -> & Hg). split; [reflexivity|]. split; [reflexivity| split; [reflexivity| exact Hg]].
  - (* NOpenR,          the 7706 driver main's open *)
    destruct H as [-> H]. destruct (orel0x_vm _ _ _ _ v H) as [E H']. split; [exact E| split; [reflexivity| exact H']].
Qed.

Lemma bv_eqb_refl64 : forall w : bv 64, bv_eqb w w = true.
Proof. intros w. apply bv_eqb_eq. reflexivity. Qed.

(** a read into another buffer: the same bytes, decoded the same *)
Lemma step_read_vm : forall fd b1 b2 c mo eff mo' evs v,
  nstep_rt (NRead fd b1 c) mo eff mo' evs ->
  m_vm mo' = m_vm mo /\
  exists eff2, nstep_rt (NRead fd b2 c) (with_vm v mo) eff2 (with_vm v mo') evs /\ dec_read b2 c eff2 = dec_read b1 c eff.
Proof.
  intros fd b1 b2 c mo eff mo' evs v H. cbn [nstep_rt nstep] in H |- *.
  destruct H as [-> H].
  change (m_fds (with_vm v mo)) with (m_fds mo). change (m_fs (with_vm v mo)) with (m_fs mo).
  destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)) as [ent|].
  2: { destruct H as [-> ->]. split; [reflexivity|]. exists (efferr EBADF). split; [repeat split| reflexivity]. }
  destruct ent; try contradiction.
  - (* FdFile (         the 7706 inode file node) *)
    match type of H with (if ?b then _ else _) => destruct b end.
    { destruct H as [-> ->]. split; [reflexivity|]. exists (efferr EINVAL). split; [repeat split| reflexivity]. }
    cbv zeta in H |- *.
    match type of H with eff = mkEffectU (len_word ?bs) _ _ _ _ _ /\ _ => remember bs as BS eqn:EBS end.
    destruct H as [-> ->]. split; [reflexivity|].
    exists (mkEffect (len_word BS) (Uaccess.delivered_writes (Z_to_bv 64 b2) BS) []).
    split; [repeat split|].
    unfold dec_read. destruct BS as [|x xs]; cbn [Uaccess.delivered_writes]; [reflexivity|].
    cbv beta iota. rewrite !bv_eqb_refl64. reflexivity.
  - (* FdDir *) destruct H as [-> ->]. split; [reflexivity|]. exists (efferr EISDIR). split; [repeat split| reflexivity].
Qed.

(**         (shared item): a read-shaped answer at another buffer decodes the same *)
Lemma dec_read_reloc : forall b1 b2 c r bs,
  dec_read b2 c (mkEffect r (Uaccess.delivered_writes (Z_to_bv 64 b2) bs) []) =
  dec_read b1 c (mkEffect r (Uaccess.delivered_writes (Z_to_bv 64 b1) bs) []).
Proof.
  intros b1 b2 c r bs. unfold dec_read. destruct bs as [|x xs]; cbn [Uaccess.delivered_writes]; [reflexivity|].
  cbv beta iota. rewrite !bv_eqb_refl64. reflexivity.
Qed.

(**          getcwd at another buffer: the same refusal, or the same name written at the new buffer ([getcwd_rel]
    does not test the buffer) *)
Lemma getcwd_rel_reloc : forall b1 b2 sz mo eff, getcwd_rel b1 sz mo eff ->
  exists eff2, getcwd_rel b2 sz mo eff2 /\ dec_getcwd_rt b2 eff2 = dec_getcwd_rt b1 eff.
Proof.
  intros b1 b2 sz mo eff H. unfold getcwd_rel in H |- *.
  destruct H as [-> | H].
  - exists (efferr ENOMEM). split; [left; reflexivity| reflexivity].
  - repeat match type of H with context [if ?b then _ else _] => destruct b end;
      subst eff; eexists; (split; [right; reflexivity|]);
      first [ reflexivity | unfold dec_getcwd_rt; rewrite (dec_read_reloc b1 b2); reflexivity ].
Qed.

(**          the NGetcwd node at another buffer: the same events, and an answer that decodes the same *)
Lemma step_getcwd_vm : forall b1 b2 sz mo eff mo' evs v,
  nstep_rt (NGetcwd b1 sz) mo eff mo' evs ->
  m_vm mo' = m_vm mo /\
  exists eff2, nstep_rt (NGetcwd b2 sz) (with_vm v mo) eff2 (with_vm v mo') evs
               /\ dec_getcwd_rt b2 eff2 = dec_getcwd_rt b1 eff.
Proof.
  intros b1 b2 sz mo eff mo' evs v H. cbn [nstep_rt nstep] in H |- *.
  destruct H as (-> & -> & Hg). split; [reflexivity|].
  destruct (getcwd_rel_reloc b1 b2 sz mo eff Hg) as (eff2 & Hg2 & Ed).
  exists eff2. split; [split; [reflexivity| split; [reflexivity| exact Hg2]]| exact Ed].
Qed.

Lemma nexit_same_obs : forall n mo code mo', same_obs n -> nexit n mo code mo' -> False.
Proof. intros n mo code mo' Hn Hx. destruct n; cbn in Hn, Hx; contradiction. Qed.

(** ** 2. The observable nodes pair with themselves *)

Section Obs.
Context {CE__ : Ceiling}.
Local Notation St := Prog.PState.
Variables (PhiP PhiA : node -> Model -> Prop).

Local Notation rsimP := (SJ nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_conseq := (SJ_conseq nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_pre := (SJ_pre nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_post := (SJ_post nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_ret := (SJ_ret nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_munr := (SJ_munr nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_false := (SJ_false nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_pure := (SJ_pure nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_exI := (SJ_exI nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_if := (SJ_if nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_get := (SJ_get nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_upd := (SJ_upd nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_node := (SJ_node nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_bind := (SJ_bind nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_bind_eq := (SJ_bind_eq nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_pick_cross := (SJ_pick_cross nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_loop := (SJ_loop nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_silent := (SJ_silent nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ NSe NSe).

(** a relation that implies OBS and survives an observable node on each side (to models that agree again) *)
Definition obs_stable (R : rel St St) : Prop :=
  (forall s1 mo1 s2 mo2, R s1 mo1 s2 mo2 -> OBS s1 mo1 s2 mo2)
  /\ (forall s1 mo1 s2 mo2 n1 n2 rsp1 rsp2 mo1' mo2' evs1 evs2, R s1 mo1 s2 mo2 -> obs_node n1 -> obs_node n2 ->
        PhiP n1 mo1 -> PhiA n2 mo2 -> nstep_rt n1 mo1 rsp1 mo1' evs1 -> nstep_rt n2 mo2 rsp2 mo2' evs2 ->
        obs_eq mo1' mo2' -> R s1 mo1' s2 mo2').

Lemma obs_node_same : forall n, same_obs n -> obs_node n.
Proof. intros n H. destruct n; cbn in *; tauto. Qed.

Lemma sj_same_obs {A} (R : rel St St) (n : node) (dec : resp -> option A) :
  obs_stable R -> same_obs n -> rsimP R (msys n dec) (msys n dec) (fun a b s1 mo1 s2 mo2 => a = b /\ R s1 mo1 s2 mo2).
Proof.
  intros [HO HS] Hn.
  apply sj_node; [apply NSo; apply obs_node_same; exact Hn| apply NSo; apply obs_node_same; exact Hn|]. intros s1 mo1 s2 mo2 HR P1 P2.
  destruct (HO _ _ _ _ HR) as [Hso Hobs]. split; [| split; [| split]].
  - intros rsp1 mo1' evs Hst. destruct (step_obs_vm n mo1 rsp1 mo1' evs (m_vm mo2) Hn Hst) as [Ev Hst2].
    rewrite <- (obs_eq_with_vm _ _ Hobs) in Hst2.
    exists rsp1, (with_vm (m_vm mo2) mo1'). split; [exact Hst2|].
    destruct (dec rsp1); [| exact I]. split; [reflexivity|].
    eapply HS; [exact HR| apply obs_node_same; exact Hn| apply obs_node_same; exact Hn| exact P1| exact P2
               | exact Hst| exact Hst2|].
    apply obs_eq_vm.
  - intros rsp2 mo2' evs Hst. destruct (step_obs_vm n mo2 rsp2 mo2' evs (m_vm mo1) Hn Hst) as [Ev Hst1].
    rewrite <- (obs_eq_with_vm _ _ (obs_eq_sym _ _ Hobs)) in Hst1.
    exists rsp2, (with_vm (m_vm mo1) mo2'). split; [exact Hst1|].
    destruct (dec rsp2); [| exact I]. split; [reflexivity|].
    eapply HS; [exact HR| apply obs_node_same; exact Hn| apply obs_node_same; exact Hn| exact P1| exact P2
               | exact Hst1| exact Hst|].
    apply obs_eq_sym, obs_eq_vm.
  - intros code mo1' Hx. destruct (nexit_same_obs _ _ _ _ Hn Hx).
  - intros code mo2' Hx. destruct (nexit_same_obs _ _ _ _ Hn Hx).
Qed.

Lemma sj_read (R : rel St St) (fd b1 b2 c : Z) :
  obs_stable R ->
  rsimP R (msys (NRead fd b1 c) (dec_read b1 c)) (msys (NRead fd b2 c) (dec_read b2 c))
        (fun a b s1 mo1 s2 mo2 => a = b /\ R s1 mo1 s2 mo2).
Proof.
  intros [HO HS].
  apply sj_node; [apply NSo; exact I| apply NSo; exact I|]. intros s1 mo1 s2 mo2 HR P1 P2.
  destruct (HO _ _ _ _ HR) as [Hso Hobs]. split; [| split; [| split]].
  - intros rsp1 mo1' evs Hst.
    destruct (step_read_vm fd b1 b2 c mo1 rsp1 mo1' evs (m_vm mo2) Hst) as [Ev (eff2 & Hst2 & Ed)].
    rewrite <- (obs_eq_with_vm _ _ Hobs) in Hst2.
    exists eff2, (with_vm (m_vm mo2) mo1'). split; [exact Hst2|]. rewrite Ed.
    destruct (dec_read b1 c rsp1); [| exact I]. split; [reflexivity|].
    eapply HS with (n1 := NRead fd b1 c) (n2 := NRead fd b2 c);
      [exact HR| exact I| exact I| exact P1| exact P2| exact Hst| exact Hst2|]. apply obs_eq_vm.
  - intros rsp2 mo2' evs Hst.
    destruct (step_read_vm fd b2 b1 c mo2 rsp2 mo2' evs (m_vm mo1) Hst) as [Ev (eff1 & Hst1 & Ed)].
    rewrite <- (obs_eq_with_vm _ _ (obs_eq_sym _ _ Hobs)) in Hst1.
    exists eff1, (with_vm (m_vm mo1) mo2'). split; [exact Hst1|]. rewrite Ed.
    destruct (dec_read b2 c rsp2); [| exact I]. split; [reflexivity|].
    eapply HS with (n1 := NRead fd b1 c) (n2 := NRead fd b2 c);
      [exact HR| exact I| exact I| exact P1| exact P2| exact Hst1| exact Hst|]. apply obs_eq_sym, obs_eq_vm.
  - intros code mo1' Hx. cbn in Hx. contradiction.
  - intros code mo2' Hx. cbn in Hx. contradiction.
Qed.

(**         (shared item): getcwd at two buffers, in the style of [sj_read]: the same answer and the same events
    whatever buffers the two sides pick *)
Lemma sj_getcwd (R : rel St St) (b1 b2 sz : Z) :
  obs_stable R ->
  rsimP R (msys (NGetcwd b1 sz) (dec_getcwd_rt b1)) (msys (NGetcwd b2 sz) (dec_getcwd_rt b2))
        (fun a b s1 mo1 s2 mo2 => a = b /\ R s1 mo1 s2 mo2).
Proof.
  intros [HO HS].
  apply sj_node; [apply NSo; exact I| apply NSo; exact I|]. intros s1 mo1 s2 mo2 HR P1 P2.
  destruct (HO _ _ _ _ HR) as [Hso Hobs]. split; [| split; [| split]].
  - intros rsp1 mo1' evs Hst.
    destruct (step_getcwd_vm b1 b2 sz mo1 rsp1 mo1' evs (m_vm mo2) Hst) as [Ev (e2 & Hst2 & Ed)].
    rewrite <- (obs_eq_with_vm _ _ Hobs) in Hst2.
    exists e2, (with_vm (m_vm mo2) mo1'). split; [exact Hst2|]. rewrite Ed.
    destruct (dec_getcwd_rt b1 rsp1); [| exact I]. split; [reflexivity|].
    eapply HS with (n1 := NGetcwd b1 sz) (n2 := NGetcwd b2 sz);
      [exact HR| exact I| exact I| exact P1| exact P2| exact Hst| exact Hst2|]. apply obs_eq_vm.
  - intros rsp2 mo2' evs Hst.
    destruct (step_getcwd_vm b2 b1 sz mo2 rsp2 mo2' evs (m_vm mo1) Hst) as [Ev (e1 & Hst1 & Ed)].
    rewrite <- (obs_eq_with_vm _ _ (obs_eq_sym _ _ Hobs)) in Hst1.
    exists e1, (with_vm (m_vm mo1) mo2'). split; [exact Hst1|]. rewrite Ed.
    destruct (dec_getcwd_rt b2 rsp2); [| exact I]. split; [reflexivity|].
    eapply HS with (n1 := NGetcwd b1 sz) (n2 := NGetcwd b2 sz);
      [exact HR| exact I| exact I| exact P1| exact P2| exact Hst1| exact Hst|]. apply obs_eq_sym, obs_eq_vm.
  - intros code mo1' Hx. cbn in Hx. contradiction.
  - intros code mo2' Hx. cbn in Hx. contradiction.
Qed.

(**          fstat at two buffers of the same access class ([fstat_bufs_ok]), in the style of [sj_read].  Two
    buffers of different classes answer differently (-EFAULT against a delivery), so the premise cannot go. *)
Lemma sj_fstat (R : rel St St) (fd b1 b2 : Z) :
  fstat_bufs_ok b1 b2 -> obs_stable R ->
  rsimP R (msys (NFstat fd b1) (dec_fstat_rt b1)) (msys (NFstat fd b2) (dec_fstat_rt b2))
        (fun a b s1 mo1 s2 mo2 => a = b /\ R s1 mo1 s2 mo2).
Proof.
  intros Hc [HO HS].
  apply sj_node; [apply NSo; exact I| apply NSo; exact I|]. intros s1 mo1 s2 mo2 HR P1 P2.
  destruct (HO _ _ _ _ HR) as [Hso Hobs]. split; [| split; [| split]].
  - intros rsp1 mo1' evs Hst.
    destruct (step_fstat_vm fd b1 b2 mo1 rsp1 mo1' evs (m_vm mo2) Hc Hst) as [Ev (e2 & Hst2 & Ed)].
    rewrite <- (obs_eq_with_vm _ _ Hobs) in Hst2.
    exists e2, (with_vm (m_vm mo2) mo1'). split; [exact Hst2|]. rewrite Ed.
    destruct (dec_fstat_rt b1 rsp1); [| exact I]. split; [reflexivity|].
    eapply HS with (n1 := NFstat fd b1) (n2 := NFstat fd b2);
      [exact HR| exact I| exact I| exact P1| exact P2| exact Hst| exact Hst2|]. apply obs_eq_vm.
  - intros rsp2 mo2' evs Hst.
    destruct (step_fstat_vm fd b2 b1 mo2 rsp2 mo2' evs (m_vm mo1) (eq_sym Hc) Hst) as [Ev (e1 & Hst1 & Ed)].
    rewrite <- (obs_eq_with_vm _ _ (obs_eq_sym _ _ Hobs)) in Hst1.
    exists e1, (with_vm (m_vm mo1) mo2'). split; [exact Hst1|]. rewrite Ed.
    destruct (dec_fstat_rt b2 rsp2); [| exact I]. split; [reflexivity|].
    eapply HS with (n1 := NFstat fd b1) (n2 := NFstat fd b2);
      [exact HR| exact I| exact I| exact P1| exact P2| exact Hst1| exact Hst|]. apply obs_eq_sym, obs_eq_vm.
  - intros code mo1' Hx. cbn in Hx. contradiction.
  - intros code mo2' Hx. cbn in Hx. contradiction.
Qed.

(** the exit node: the same code, and the file system at the exit is the same *)
Lemma sj_exit (R : rel St St) (c : Z) (Q : Empty_set -> Empty_set -> rel St St) :
  obs_stable R -> rsimP R (msys (NExit c) dec_exit) (msys (NExit c) dec_exit) Q.
Proof.
  intros [HO _].
  apply sj_node; [apply NSx| apply NSx|]. intros s1 mo1 s2 mo2 HR P1 P2.
  destruct (HO _ _ _ _ HR) as [_ (E1 & E2 & E3 & E4 & E5 & E6)]. split; [| split; [| split]].
  - intros rsp1 mo1' evs Hst. cbn in Hst. contradiction.
  - intros rsp2 mo2' evs Hst. cbn in Hst. contradiction.
  - intros code mo1' (-> & ->). exists (with_halted (bv_and (Z_to_bv 64 c) (Z_to_bv 64 255)) mo2).
    split; [split; reflexivity|]. change (fsst_image (m_fsys mo2) = fsst_image (m_fsys mo1)). rewrite E3. reflexivity.
  - intros code mo2' (-> & ->). exists (with_halted (bv_and (Z_to_bv 64 c) (Z_to_bv 64 255)) mo1).
    split; [split; reflexivity|]. change (fsst_image (m_fsys mo1) = fsst_image (m_fsys mo2)). rewrite E3. reflexivity.
Qed.

End Obs.

(** ** 3. The allocator pairs *)

Section Alloc.
Context {CE__ : Ceiling}.
Local Notation St := Prog.PState.
Variables (PhiP PhiA : node -> Model -> Prop) (HP HA : list (Prog.bptr * Z) -> St -> Model -> Prop)
          (alP' alA : rt_alloc).
(** G2: both sides' laws at nstep_rt, the malloc fields budgeted (unit-d's alloc_laws_rt) *)
Hypothesis LP : alloc_laws_rt PhiP HP alP'.
Hypothesis LA : alloc_laws_rt PhiA HA alA.

Local Notation rsimP := (SJ nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_conseq := (SJ_conseq nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_pre := (SJ_pre nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_post := (SJ_post nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_ret := (SJ_ret nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_munr := (SJ_munr nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_false := (SJ_false nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_pure := (SJ_pure nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_exI := (SJ_exI nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_if := (SJ_if nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_get := (SJ_get nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_upd := (SJ_upd nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_node := (SJ_node nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_bind := (SJ_bind nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_bind_eq := (SJ_bind_eq nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_pick_cross := (SJ_pick_cross nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_loop := (SJ_loop nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_silent := (SJ_silent nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ NSe NSe).

(** a live block on both sides: the plain block, the ASan block, the size *)
Definition tri : Type := (Prog.bptr * Prog.bptr * Z)%type.
Definition pl (t : tri) : Prog.bptr * Z := (fst (fst t), snd t).
Definition ql (t : tri) : Prog.bptr * Z := (snd (fst t), snd t).

Definition RX (X : list tri) : rel St St := fun s1 mo1 s2 mo2 =>
  HP (map pl X) s1 mo1 /\ HA (map ql X) s2 mo2 /\ OBS s1 mo1 s2 mo2.

Lemma RX_perm : forall X Y s1 mo1 s2 mo2, Permutation X Y -> RX X s1 mo1 s2 mo2 -> RX Y s1 mo1 s2 mo2.
Proof.
  intros X Y s1 mo1 s2 mo2 HXY (H1 & H2 & HO). split; [|split; [|exact HO]].
  - eapply (lawR_perm _ _ _ LP); [apply Permutation_map; exact HXY| exact H1].
  - eapply (lawR_perm _ _ _ LA); [apply Permutation_map; exact HXY| exact H2].
Qed.

Lemma RX_obs_stable : forall X, obs_stable PhiP PhiA (RX X).
Proof.
  intros X. split.
  - intros s1 mo1 s2 mo2 (_ & _ & HO). exact HO.
  - intros s1 mo1 s2 mo2 n1 n2 rsp1 rsp2 mo1' mo2' evs1 evs2 (H1 & H2 & Hso & _) N1 N2 P1 P2 S1 S2 Hobs.
    split; [exact (lawR_obs _ _ _ LP _ _ _ _ _ _ _ H1 N1 P1 S1)|].
    split; [exact (lawR_obs _ _ _ LA _ _ _ _ _ _ _ H2 N2 P2 S2)|].
    split; [exact Hso| exact Hobs].
Qed.

Lemma RX_so : forall X so s1 mo1 s2 mo2, RX X s1 mo1 s2 mo2 ->
  RX X (Prog.set_so_ps so s1) mo1 (Prog.set_so_ps so s2) mo2.
Proof.
  intros X so s1 mo1 s2 mo2 (H1 & H2 & _ & Hobs). split; [exact (lawR_so _ _ _ LP _ _ _ so H1)|].
  split; [exact (lawR_so _ _ _ LA _ _ _ so H2)|]. split; [reflexivity| exact Hobs].
Qed.

(** the posts of two silent steps put back together *)
Lemma obs_join : forall s1 mo1 s2 mo2 s1' mo1' s2' mo2',
  OBS s1 mo1 s2 mo2 -> Prog.ps_so s1' = Prog.ps_so s1 -> obs_eq mo1 mo1' ->
  Prog.ps_so s2' = Prog.ps_so s2 -> obs_eq mo2 mo2' -> OBS s1' mo1' s2' mo2'.
Proof.
  intros s1 mo1 s2 mo2 s1' mo1' s2' mo2' [Hso Hobs] E1 O1 E2 O2. split; [congruence|].
  eapply obs_eq_trans; [apply obs_eq_sym; exact O1|]. eapply obs_eq_trans; [exact Hobs| exact O2].
Qed.

(** the live bytes of the triples (the same on both sides: one size per block) *)
Definition hsumT (X : list tri) : Z := fold_right (fun t acc => snd t + acc) 0 X.

(** the program's live-byte bound, the proof's own bookkeeping (RtPairADrv r3) *)
Definition PAIR_BUDGET : Z := 2 ^ 31.

(** the budgeted laws' premises on EACH side, read off the bookkeeping (RtPairADrvN r5b's, for both maps) *)
Lemma hsumT_pl : forall X, hsumT X = hsumP (map pl X).
Proof.
  induction X as [|t X IH]; [reflexivity|].
  change (hsumT (t :: X)) with (snd t + hsumT X).
  change (hsumP (map pl (t :: X))) with (snd t + hsumP (map pl X)).
  rewrite IH. reflexivity.
Qed.

Lemma hsumT_ql : forall X, hsumT X = hsumP (map ql X).
Proof.
  induction X as [|t X IH]; [reflexivity|].
  change (hsumT (t :: X)) with (snd t + hsumT X).
  change (hsumP (map ql (t :: X))) with (snd t + hsumP (map ql X)).
  rewrite IH. reflexivity.
Qed.

Lemma bud_pl : forall X n, hsumT X + n <= PAIR_BUDGET -> hsumP (map pl X) + n <= PAIR_BUDGETA.
Proof. intros X n H. rewrite <- hsumT_pl. exact H. Qed.

Lemma bud_ql : forall X n, hsumT X + n <= PAIR_BUDGET -> hsumP (map ql X) + n <= PAIR_BUDGETA.
Proof. intros X n H. rewrite <- hsumT_ql. exact H. Qed.

Lemma cnt_pl : forall X, Z.of_nat (length X) + 1 <= PAIR_NLIVE -> Z.of_nat (length (map pl X)) < PAIR_NLIVE.
Proof. intros X H. rewrite length_map. lia. Qed.

Lemma cnt_ql : forall X, Z.of_nat (length X) + 1 <= PAIR_NLIVE -> Z.of_nat (length (map ql X)) < PAIR_NLIVE.
Proof. intros X H. rewrite length_map. lia. Qed.

Lemma pair_dm : forall X n, 1 <= n <= PAIR_NMAX -> hsumT X + n <= PAIR_BUDGET -> Z.of_nat (length X) + 1 <= PAIR_NLIVE ->
  rsimP (RX X) (al_dm alP' n) (al_dm alA n)
        (fun r1 r2 s1 mo1 s2 mo2 => exists b1 b2, r1 = Some b1 /\ r2 = Some b2 /\ RX ((b1, b2, n) :: X) s1 mo1 s2 mo2).
Proof.
  intros X n Hn Hb Hc.
  apply sj_silent. intros s1 mo1 s2 mo2 (H1 & H2 & HO) G1 G2.
  eexists _, _. split; [exact (lawR_dm _ _ _ LP (map pl X) n Hn (bud_pl X n Hb) (cnt_pl X Hc) s1 mo1 H1 G1)|].
  split; [exact (lawR_dm _ _ _ LA (map ql X) n Hn (bud_ql X n Hb) (cnt_ql X Hc) s2 mo2 H2 G2)|].
  intros r1 s1' mo1' r2 s2' mo2' ((b1 & -> & K1) & E1 & O1) ((b2 & -> & K2) & E2 & O2).
  exists b1, b2. split; [reflexivity|]. split; [reflexivity|].
  split; [exact K1|]. split; [exact K2|]. exact (obs_join _ _ _ _ _ _ _ _ HO E1 O1 E2 O2).
Qed.

Lemma pair_df : forall X b1 b2 n,
  rsimP (RX ((b1, b2, n) :: X)) (al_df alP' b1) (al_df alA b2) (fun _ _ => RX X).
Proof.
  intros X b1 b2 n. apply sj_silent. intros s1 mo1 s2 mo2 (H1 & H2 & HO) G1 G2.
  eexists _, _. split; [exact (lawR_df _ _ _ LP (map pl X) b1 n s1 mo1 H1 G1)|].
  split; [exact (lawR_df _ _ _ LA (map ql X) b2 n s2 mo2 H2 G2)|].
  intros r1 s1' mo1' r2 s2' mo2' (K1 & E1 & O1) (K2 & E2 & O2).
  split; [exact K1|]. split; [exact K2|]. exact (obs_join _ _ _ _ _ _ _ _ HO E1 O1 E2 O2).
Qed.

Lemma pair_gm : forall X n, 1 <= n <= PAIR_NMAX -> hsumT X + n <= PAIR_BUDGET -> Z.of_nat (length X) + 1 <= PAIR_NLIVE ->
  rsimP (RX X) (al_gm alP' n) (al_gm alA n)
        (fun r1 r2 s1 mo1 s2 mo2 => exists p q, r1 = Some p /\ r2 = Some q /\ RX ((fst p, fst q, n) :: X) s1 mo1 s2 mo2).
Proof.
  intros X n Hn Hb Hc.
  apply sj_silent. intros s1 mo1 s2 mo2 (H1 & H2 & HO) G1 G2.
  eexists _, _. split; [exact (lawR_gm _ _ _ LP (map pl X) n Hn (bud_pl X n Hb) (cnt_pl X Hc) s1 mo1 H1 G1)|].
  split; [exact (lawR_gm _ _ _ LA (map ql X) n Hn (bud_ql X n Hb) (cnt_ql X Hc) s2 mo2 H2 G2)|].
  intros r1 s1' mo1' r2 s2' mo2' ((p & -> & K1) & E1 & O1) ((q & -> & K2) & E2 & O2).
  exists p, q. split; [reflexivity|]. split; [reflexivity|].
  split; [exact K1|]. split; [exact K2|]. exact (obs_join _ _ _ _ _ _ _ _ HO E1 O1 E2 O2).
Qed.

Lemma pair_gf : forall X (p q : gptr) n,
  rsimP (RX ((fst p, fst q, n) :: X)) (al_gf alP' p) (al_gf alA q) (fun _ _ => RX X).
Proof.
  intros X p q n. apply sj_silent. intros s1 mo1 s2 mo2 (H1 & H2 & HO) G1 G2.
  eexists _, _. split; [exact (lawR_gf _ _ _ LP (map pl X) p n s1 mo1 H1 G1)|].
  split; [exact (lawR_gf _ _ _ LA (map ql X) q n s2 mo2 H2 G2)|].
  intros r1 s1' mo1' r2 s2' mo2' (K1 & E1 & O1) (K2 & E2 & O2).
  split; [exact K1|]. split; [exact K2|]. exact (obs_join _ _ _ _ _ _ _ _ HO E1 O1 E2 O2).
Qed.

End Alloc.

(** ** 4. The stdio functions pair with themselves, under any relation that implies OBS and survives the observable
    nodes and a stdout update made on both sides *)



Lemma skipn_len_le : forall {A} n (l : list A), (length (skipn n l) <= length l)%nat.
Proof. intros A n l. rewrite length_skipn. lia. Qed.

Section Stdio.
Context {CE__ : Ceiling}.
Local Notation St := Prog.PState.
Variables (PhiP PhiA : node -> Model -> Prop).
Local Notation rsimP := (SJ nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_conseq := (SJ_conseq nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_pre := (SJ_pre nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_post := (SJ_post nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_ret := (SJ_ret nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_munr := (SJ_munr nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_false := (SJ_false nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_pure := (SJ_pure nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_exI := (SJ_exI nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_if := (SJ_if nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_get := (SJ_get nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_upd := (SJ_upd nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_node := (SJ_node nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_bind := (SJ_bind nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_bind_eq := (SJ_bind_eq nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_pick_cross := (SJ_pick_cross nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_loop := (SJ_loop nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_silent := (SJ_silent nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ NSe NSe).
Variable R : rel St St.
Hypothesis HO : obs_stable PhiP PhiA R.
Hypothesis HS : forall so s1 mo1 s2 mo2, R s1 mo1 s2 mo2 -> R (Prog.set_so_ps so s1) mo1 (Prog.set_so_ps so s2) mo2.

Local Notation QE := (fun a b (s1 : St) (mo1 : Model) (s2 : St) (mo2 : Model) => a = b /\ R s1 mo1 s2 mo2).

Lemma rs_ret {A} (a : A) : rsimP R (mret a) (mret a) QE.
Proof. apply sj_ret. intros; split; [reflexivity| assumption]. Qed.

Lemma rs_bind {A B C} (m1 m2 : Monad.M St A) (k1 : A -> Monad.M St B) (k2 : A -> Monad.M St C) Q :
  rsimP R m1 m2 QE -> (forall a, rsimP R (k1 a) (k2 a) Q) -> rsimP R (mbind m1 k1) (mbind m2 k2) Q.
Proof.
  intros H1 H2. eapply sj_bind; [exact H1|]. intros a b. cbv beta. apply sj_pure. intros <-. apply H2.
Qed.

Lemma rs_rd_so : rsimP R (rd_so Prog.ps_so) (rd_so Prog.ps_so) QE.
Proof.
  unfold rd_so. eapply sj_bind; [apply sj_get|]. intros a b. apply sj_ret.
  intros s1 mo1 s2 mo2 (-> & -> & HR). split; [exact (proj1 (proj1 HO _ _ _ _ HR))| exact HR].
Qed.

Lemma rs_upd_so (f : stdout_st -> stdout_st) :
  rsimP R (upd_so Prog.ps_so Prog.set_so_ps f) (upd_so Prog.ps_so Prog.set_so_ps f) QE.
Proof.
  unfold upd_so. apply sj_upd. intros s1 mo1 s2 mo2 HR. cbv beta. split; [reflexivity|].
  rewrite (proj1 (proj1 HO _ _ _ _ HR)). apply HS. exact HR.
Qed.

Lemma rs_wv_body (fd : Z) (iovs : list (list Z)) : rsimP R (wv_body fd iovs) (wv_body fd iovs) QE.
Proof.
  unfold wv_body. eapply rs_bind; [apply sj_same_obs; [exact HO| exact I]|].
  intros k. cbv beta. destruct (k =? iov_total iovs); apply rs_ret.
Qed.

Lemma rs_stdio_writev (fd : Z) (buf s : list Z) : rsimP R (stdio_writev fd buf s) (stdio_writev fd buf s) QE.
Proof.
  unfold stdio_writev. eapply sj_pre.
  - apply (sj_loop (fun x y s1 mo1 s2 mo2 => x = y /\ R s1 mo1 s2 mo2) QE).
    intros x y. cbv beta. apply sj_pure. intros <-. eapply sj_post; [apply rs_wv_body|].
    intros [x'|a] [y'|b] s1 mo1 s2 mo2 [E HR]; inversion E; subst; cbv beta iota; split; auto.
  - intros s1 mo1 s2 mo2 HR. cbv beta. split; [reflexivity| exact HR].
Qed.

Lemma rs_stdout_stdio_write (s : list Z) :
  rsimP R (stdout_stdio_write Prog.ps_so Prog.set_so_ps s) (stdout_stdio_write Prog.ps_so Prog.set_so_ps s) QE.
Proof.
  unfold stdout_stdio_write. eapply rs_bind; [apply rs_rd_so|]. intros so. cbv beta.
  eapply rs_bind; [apply rs_stdio_writev|]. intros _. apply rs_upd_so.
Qed.

Lemma rs_stdout_writefn (s : list Z) :
  rsimP R (stdout_writefn Prog.ps_so Prog.set_so_ps s) (stdout_writefn Prog.ps_so Prog.set_so_ps s) QE.
Proof.
  unfold stdout_writefn. eapply rs_bind; [apply rs_rd_so|]. intros so. cbv beta.
  eapply rs_bind; [| intros _; apply rs_stdout_stdio_write].
  destruct (so_first so).
  - eapply rs_bind; [apply rs_upd_so|]. intros _. cbv beta.
    eapply rs_bind; [apply sj_same_obs; [exact HO| exact I]|]. intros r. cbv beta.
    destruct r; first [apply sj_munr| apply rs_upd_so].
  - apply rs_ret.
Qed.

Lemma rs_stdout_towrite : rsimP R (stdout_towrite Prog.ps_so Prog.set_so_ps) (stdout_towrite Prog.ps_so Prog.set_so_ps) QE.
Proof. unfold stdout_towrite. apply rs_upd_so. Qed.

Lemma rs_stdout_fwritex (s : list Z) :
  rsimP R (stdout_fwritex Prog.ps_so Prog.set_so_ps s) (stdout_fwritex Prog.ps_so Prog.set_so_ps s) QE.
Proof.
  unfold stdout_fwritex. eapply rs_bind; [apply rs_stdout_towrite|]. intros _. cbv beta.
  eapply rs_bind; [apply rs_rd_so|]. intros so. cbv beta zeta.
  destruct (STDOUT_BUFSIZ - zlength (so_buf so) <? zlength s); [apply rs_stdout_writefn|].
  destruct (so_lbf_nl so); [|apply rs_upd_so].
  eapply rs_bind; [| intros _; apply rs_upd_so].
  destruct (0 <? after_last_nl s); [apply rs_stdout_writefn| apply rs_ret].
Qed.

Lemma rs_out_pieces (ps : list (list Z)) :
  rsimP R (out_pieces Prog.ps_so Prog.set_so_ps ps) (out_pieces Prog.ps_so Prog.set_so_ps ps) QE.
Proof.
  induction ps as [|p ps IH]; cbn [out_pieces]; [apply rs_ret|].
  eapply rs_bind; [apply rs_stdout_fwritex|]. intros _. exact IH.
Qed.

Lemma rs_stdout_vprintf (ps : list (list Z)) :
  rsimP R (stdout_vprintf Prog.ps_so Prog.set_so_ps ps) (stdout_vprintf Prog.ps_so Prog.set_so_ps ps) QE.
Proof. unfold stdout_vprintf. eapply rs_bind; [apply rs_stdout_towrite|]. intros _. apply rs_out_pieces. Qed.

Lemma rs_stdout_exit_flush :
  rsimP R (stdout_exit_flush Prog.ps_so Prog.set_so_ps) (stdout_exit_flush Prog.ps_so Prog.set_so_ps) QE.
Proof.
  unfold stdout_exit_flush. eapply rs_bind; [apply rs_rd_so|]. intros so. cbv beta.
  destruct (0 <? zlength (so_buf so)); [apply rs_stdout_writefn| apply rs_ret].
Qed.

Lemma rs_stderr_pieces (ps : list (list Z)) :
  forall buf, rsimP R (stderr_pieces buf ps) (stderr_pieces buf ps) QE.
Proof.
  induction ps as [|p ps IH]; intros buf; cbn [stderr_pieces]; [apply rs_ret|].
  destruct (INTERNAL_BUFSIZ - zlength buf <? zlength p); [| apply IH].
  eapply rs_bind; [apply rs_stdio_writev|]. intros _. apply IH.
Qed.

Lemma rs_stderr_fprintf (ps : list (list Z)) : rsimP R (stderr_fprintf ps) (stderr_fprintf ps) QE.
Proof. unfold stderr_fprintf. eapply rs_bind; [apply rs_stderr_pieces|]. intros buf. apply rs_stdio_writev. Qed.

Lemma rs_stderr_fwrite (s : list Z) : rsimP R (stderr_fwrite s) (stderr_fwrite s) QE.
Proof. unfold stderr_fwrite. destruct (0 <? zlength s); [apply rs_stdio_writev| apply rs_ret]. Qed.

Lemma rs_io_diag (d : Driver.diag_msg) : rsimP R (Driver.io_diag OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.io d) (Driver.io_diag OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.io d) QE.
Proof.
  cbn [Driver.io_diag OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.io OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.io_S]. destruct d; cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.s_diag]; first [apply rs_stderr_fprintf| apply rs_stderr_fwrite].
Qed.

Lemma rs_exit_model (code : Z) (Q : Empty_set -> Empty_set -> rel St St) :
  rsimP R (Driver.exit_model OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.io code) (Driver.exit_model OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.io code) Q.
Proof.
  unfold Driver.exit_model. eapply rs_bind; [cbn [Driver.io_exit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.io OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.io_S]; apply rs_stdout_exit_flush|].
  intros _. apply sj_exit. exact HO.
Qed.

End Stdio.

(** ** 5. The zlib-call ops of [rzc_g], plain against ASan *)


Definition tg (p q : gptr) (n : Z) : tri := (fst p, fst q, n).
Definition zsz (n : Z) : Z := if n =? 0 then 1 else n.

(** the five deflate blocks of the two sides, newest first (deflateEnd's free order) *)
Definition dbR (Xd : list tri) (b1 b2 : dblk) : Prop :=
  let '(p0, p1, p2, p3, p4) := b1 in let '(q0, q1, q2, q3, q4) := b2 in
  exists n0 n1 n2 n3 n4, Xd = [tg p4 q4 n4; tg p3 q3 n3; tg p2 q2 n2; tg p1 q1 n1; tg p0 q0 n0]
    /\ 0 <= n0 <= 131072 /\ 0 <= n1 <= 131072 /\ 0 <= n2 <= 131072 /\ 0 <= n3 <= 131072 /\ 0 <= n4 <= 131072.

Definition dsR (Xd : list tri) (d1 d2 : option dblk * OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.DSt) : Prop :=
  snd d1 = snd d2 /\
  match fst d1, fst d2 with
  | Some b1, Some b2 => dbR Xd b1 b2
  | None, None => Xd = []
  | _, _ => False
  end.

(** the inflate handles (       , sinv: JUNK-BLIND): each is Z2JunkRI.RIW-related to ONE zero-junk reference
    handle, so their junk (inflateInit2's state junk, every grant's window junk) may differ; their blocks, window
    first (inflateEnd's free order) *)
Definition isR (Xi : list tri) (i1 i2 : istate gptr) : Prop :=
  (exists c : istate gptr, Z2JunkRI.RIW i1 c /\ Z2JunkRI.RIW i2 c) /\
  match ii_w i1, ii_w i2 with
  (* [14] zlib 1.4 (              ): sizeof(inflate_state) is 7176 (1.3.1: 7160), RtMSpec / InflateState *)
  | Some w1, Some w2 => exists nw ns, Xi = [tg w1 w2 nw; tg (ii_s i1) (ii_s i2) ns] /\ 0 <= nw <= 32768 /\ 0 <= ns <= 7176
  | None, None => exists ns, Xi = [tg (ii_s i1) (ii_s i2) ns] /\ 0 <= ns <= 7176
  | _, _ => False
  end.

Lemma dinit_ok_range : forall lv wb ml stg, fst (rt_dinit lv wb ml stg) = RZ_OK -> 1 <= ml <= 9 /\ 9 <= wb9 wb <= 15.
Proof.
  intros lv wb ml stg H. unfold rt_dinit in H.
  match type of H with context [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.defl_new ?a ?b ?c ?d ?e] => destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.defl_new a b c d e) as [t|] eqn:E end;
    [| cbn in H; unfold RZ_OK in H; lia].
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.defl_new, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Chunk.defl_init2 in E. cbv zeta in E.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Chunk.defl_wrap wb) as [[wrap w]|] eqn:EW; [| discriminate E].
  match type of E with context [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Chunk.defl_args_ok ?a ?b ?c ?d ?e ?f] => destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Chunk.defl_args_ok a b c d e f) eqn:EA end;
    [| discriminate E].
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Chunk.defl_args_ok in EA.
  repeat match type of EA with (_ && _)%bool = true => apply andb_prop in EA; destruct EA as [EA ?] end.
  repeat match goal with Hb : (_ <=? _) = true |- _ => apply Z.leb_le in Hb end.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Chunk.defl_wrap in EW. unfold wb9. cbv zeta.
  destruct (Z.ltb_spec wb 0) as [Hn|Hn]; cbv iota in EW |- *.
  - destruct (Z.ltb_spec wb (-15)); cbv iota in EW; [discriminate EW|]. injection EW as <- <-.
    destruct (Z.eqb_spec (- wb) 8); cbv iota; lia.
  - destruct (Z.ltb_spec 15 wb); cbv iota in EW |- *; injection EW as <- <-;
      [destruct (Z.eqb_spec (wb - 16) 8)| destruct (Z.eqb_spec wb 8)]; cbv iota; lia.
Qed.

Lemma dsizes_le : forall wb ml, 1 <= ml <= 9 -> 9 <= wb9 wb <= 15 ->
  let '(n0, n1, n2, n3, n4) := dsizes wb ml in
  1 <= n0 <= 131072 /\ 1 <= n1 <= 131072 /\ 1 <= n2 <= 131072 /\ 1 <= n3 <= 131072 /\ 1 <= n4 <= 131072.
Proof.
  intros wb ml Hml Hwb. unfold dsizes, SIZEOF_deflate_state.
  assert (A1 : 2 ^ wb9 wb <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia).
  assert (A2 : 2 ^ (ml + 7) <= 2 ^ 16) by (apply Z.pow_le_mono_r; lia).
  assert (A3 : 2 ^ (ml + 6) <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia).
  assert (B1 : 0 < 2 ^ wb9 wb) by (apply Z.pow_pos_nonneg; lia).
  assert (B2 : 0 < 2 ^ (ml + 7)) by (apply Z.pow_pos_nonneg; lia).
  assert (B3 : 0 < 2 ^ (ml + 6)) by (apply Z.pow_pos_nonneg; lia).
  change (2 ^ 15) with 32768 in *. change (2 ^ 16) with 65536 in *.
  repeat split; lia.
Qed.

Lemma izc_eq : forall (i1 i2 : istate gptr) inb ao, ii_z i1 = ii_z i2 -> izc i1 inb ao = izc i2 inb ao.
Proof. intros i1 i2 inb ao E. unfold izc. rewrite E. reflexivity. Qed.

Lemma iask_eq : forall (i1 i2 : istate gptr) inb ao fl,
  ii_x i1 = ii_x i2 -> ii_z i1 = ii_z i2 -> (ii_w i1 = None <-> ii_w i2 = None) -> iask i1 inb ao fl = iask i2 inb ao fl.
Proof.
  intros i1 i2 inb ao fl Ex Ez Ew. unfold iask. destruct (izc_ok inb ao); cbn [negb]; [| reflexivity].
  rewrite Ex, (izc_eq i1 i2 inb ao Ez).
  destruct (ii_w i1) eqn:W1; destruct (ii_w i2) eqn:W2; try reflexivity;
    first [discriminate (proj2 Ew eq_refl)| discriminate (proj1 Ew eq_refl)].
Qed.

(** an inflate call with no window grant: the same answer, the blocks kept *)
Lemma zstep_none_pair : forall (i1 i2 : istate gptr) inb ao fl,
  ii_x i1 = ii_x i2 -> ii_z i1 = ii_z i2 -> (ii_w i1 = None <-> ii_w i2 = None) ->
  forall i1' u1 o1 c1 m1 i2' u2 o2 c2 m2,
    zstep ivar_ref i1 inb ao None fl = (i1', u1, o1, c1, m1) -> zstep ivar_ref i2 inb ao None fl = (i2', u2, o2, c2, m2) ->
    u1 = u2 /\ o1 = o2 /\ c1 = c2 /\ ii_x i1' = ii_x i2' /\ ii_z i1' = ii_z i2' /\
    ii_s i1' = ii_s i1 /\ ii_s i2' = ii_s i2 /\ ii_w i1' = ii_w i1 /\ ii_w i2' = ii_w i2.
Proof.
  intros i1 i2 inb ao fl Ex Ez Ew i1' u1 o1 c1 m1 i2' u2 o2 c2 m2 Z1 Z2. unfold zstep in Z1, Z2.
  destruct (izc_ok inb ao); cbn [negb] in Z1, Z2.
  2: { injection Z1 as <- <- <- <- <-. injection Z2 as <- <- <- <- <-. repeat split; first [reflexivity| assumption]. }
  cbv zeta in Z1, Z2. rewrite Ex, (izc_eq i1 i2 inb ao Ez) in Z1.
  destruct (ii_w i1) as [g1|] eqn:W1; destruct (ii_w i2) as [g2|] eqn:W2.
  - unfold ifin in Z1, Z2.
    destruct (fst (inflate_p ivar_ref None (ii_x i2) (izc i2 inb ao) fl)) as [s' zr].
    injection Z1 as <- <- <- <- <-. injection Z2 as <- <- <- <- <-. cbn. repeat split; first [reflexivity| assumption].
  - discriminate (proj2 Ew eq_refl).
  - discriminate (proj1 Ew eq_refl).
  - destruct (snd (inflate_p ivar_ref None (ii_x i2) (izc i2 inb ao) fl)); unfold ifin in Z1, Z2.
    + match type of Z1 with context [inflate_den ?a ?b ?c ?d] => destruct (inflate_den a b c d) as [s' zr] end.
      injection Z1 as <- <- <- <- <-. injection Z2 as <- <- <- <- <-. cbn. repeat split; first [reflexivity| assumption].
    + destruct (fst (inflate_p ivar_ref None (ii_x i2) (izc i2 inb ao) fl)) as [s' zr].
      injection Z1 as <- <- <- <- <-. injection Z2 as <- <- <- <- <-. cbn. repeat split; first [reflexivity| assumption].
Qed.

(** an inflate call that asks a window, granted on each side: the same answer, the window block added *)
Lemma zstep_grant_pair : forall (i1 i2 : istate gptr) inb ao fl n (w1 w2 : gptr) (jw : list Z),
  ii_x i1 = ii_x i2 -> ii_z i1 = ii_z i2 -> ii_w i1 = None -> ii_w i2 = None -> iask i1 inb ao fl = Some n ->
  forall i1' u1 o1 c1 m1 i2' u2 o2 c2 m2,
    zstep ivar_ref i1 inb ao (Some (w1, jw)) fl = (i1', u1, o1, c1, m1) ->
    zstep ivar_ref i2 inb ao (Some (w2, jw)) fl = (i2', u2, o2, c2, m2) ->
    u1 = u2 /\ o1 = o2 /\ c1 = c2 /\ ii_x i1' = ii_x i2' /\ ii_z i1' = ii_z i2' /\
    ii_s i1' = ii_s i1 /\ ii_s i2' = ii_s i2 /\ ii_w i1' = Some w1 /\ ii_w i2' = Some w2.
Proof.
  intros i1 i2 inb ao fl n w1 w2 jw Ex Ez W1 W2 HA i1' u1 o1 c1 m1 i2' u2 o2 c2 m2 Z1 Z2.
  unfold iask in HA. unfold zstep in Z1, Z2.
  destruct (izc_ok inb ao); cbn [negb] in HA, Z1, Z2; [| discriminate HA].
  cbv zeta in Z1, Z2. rewrite W1 in HA, Z1. rewrite W2 in Z2. cbv iota in HA, Z1, Z2.
  rewrite HA in Z1. assert (HA2 := HA). rewrite Ex, (izc_eq i1 i2 inb ao Ez) in HA2. rewrite HA2 in Z2.
  cbv iota in Z1, Z2. rewrite Ex, (izc_eq i1 i2 inb ao Ez) in Z1. unfold ifin in Z1, Z2.
  destruct (fst (inflate_p ivar_ref (Some (IB_WINDOW, jorc jw)) (ii_x i2) (izc i2 inb ao) fl)) as [s' zr].
  injection Z1 as <- <- <- <- <-. injection Z2 as <- <- <- <- <-. cbn. repeat split; first [reflexivity| assumption].
Qed.

Lemma iask_some_nowin_g : forall (i : istate gptr) inb ao fl n, iask i inb ao fl = Some n -> ii_w i = None.
Proof.
  intros i inb ao fl n H. unfold iask in H. destruct (izc_ok inb ao); cbn [negb] in H; [| discriminate H].
  destruct (ii_w i); [discriminate H| reflexivity].
Qed.

Lemma NMAX_eq : PAIR_NMAX = 1073741824.
Proof. reflexivity. Qed.

(** a fresh inflate handle on both sides (never let a conversion reach initW: every fact is taken in its own form) *)
Lemma iW_x_eq : forall j (p q : gptr) iwb, ii_x (iW j p iwb) = ii_x (iW j q iwb).
Proof. intros. unfold iW. cbn [ii_x]. reflexivity. Qed.

Lemma iW_z_eq : forall j (p q : gptr) iwb, ii_z (iW j p iwb) = ii_z (iW j q iwb).
Proof. intros. unfold iW. cbn [ii_z]. reflexivity. Qed.

Lemma iW_w : forall j (p : gptr) iwb, ii_w (iW j p iwb) = None.
Proof. intros. unfold iW. cbn [ii_w]. reflexivity. Qed.

Lemma iW_s : forall j (p : gptr) iwb, ii_s (iW j p iwb) = p.
Proof. intros. unfold iW. cbn [ii_s]. reflexivity. Qed.

Lemma isR_iW : forall j1 j2 (p q : gptr) iwb, iwb_okb iwb = true ->
  0 <= zsz SIZEOF_inflate_state <= 7176 -> isR [tg p q (zsz SIZEOF_inflate_state)] (iW j1 p iwb) (iW j2 q iwb).
Proof.
  intros j1 j2 p q iwb Eok Hns. unfold isR. split.
  - exists (iW [] p iwb). split; [exact (Z2JunkRI.RI_initW p j1 p iwb Eok)| exact (Z2JunkRI.RI_initW p j2 q iwb Eok)].
  - rewrite (iW_w j1 p iwb), (iW_w j2 q iwb), (iW_s j1 p iwb), (iW_s j2 q iwb). cbv iota.
    exists (zsz SIZEOF_inflate_state). split; [reflexivity| exact Hns].
Qed.

(* [14] zlib 1.4 (              ): sizeof(deflate_state) is 5968 (1.3.1: 5952), RtMSpec.SIZEOF_deflate_state *)
Lemma dsizes_15_8 : dsizes 15 8 = (5968, 65536, 65536, 65536, 65536).
Proof. reflexivity. Qed.

Lemma BUD_eq : PAIR_BUDGET = 2147483648.
Proof. reflexivity. Qed.

Lemma hsumT_cons : forall t X, hsumT (t :: X) = snd t + hsumT X.
Proof. reflexivity. Qed.

Lemma hsumT_app : forall X Y, hsumT (X ++ Y) = hsumT X + hsumT Y.
Proof.
  induction X as [|t X IH]; intros Y.
  - cbn [app]. change (hsumT []) with 0. lia.
  - rewrite <- app_comm_cons, !hsumT_cons, IH. lia.
Qed.

Lemma zsz_rng : forall n, 0 <= n -> 1 <= zsz n <= Z.max 1 n.
Proof. intros n H. unfold zsz. destruct (Z.eqb_spec n 0); lia. Qed.

Lemma zsz_id : forall n, 1 <= n -> zsz n = n.
Proof. intros n H. unfold zsz. destruct (Z.eqb_spec n 0); lia. Qed.

(** r5b: a block-count goal, from the count reserves in the context *)
Ltac cnt := cbn [length] in *; repeat rewrite length_app in *; cbn [length] in *; lia.

(** r5b: the hidden stream blocks are few *)
Lemma dsR_len : forall Xd d1 d2, dsR Xd d1 d2 -> (length Xd <= 5)%nat.
Proof.
  intros Xd d1 d2 [_ Hd]. destruct (fst d1) as [b1|], (fst d2) as [b2|]; try contradiction.
  - destruct b1 as [[[[p0 p1] p2] p3] p4], b2 as [[[[q0 q1] q2] q3] q4].
    destruct Hd as (n0 & n1 & n2 & n3 & n4 & -> & _). cbn [length]. lia.
  - subst Xd. cbn [length]. lia.
Qed.

Lemma isR_len : forall Xi i1 i2, isR Xi i1 i2 -> (length Xi <= 2)%nat.
Proof.
  (* G2: the junk-blind isR (RtSinvDrv): the reference-handle conjunct, then the blocks *)
  intros Xi i1 i2 (_ & Hi). destruct (ii_w i1), (ii_w i2); try contradiction.
  - destruct Hi as (nw & ns & -> & _). cbn [length]. lia.
  - destruct Hi as (ns & -> & _). cbn [length]. lia.
Qed.

Section Lock.
Context {CE__ : Ceiling}.
Local Notation St := Prog.PState.
Local Notation MP := (Monad.M Prog.PState).
Variables (PhiP PhiA : node -> Model -> Prop) (HP HA : list (Prog.bptr * Z) -> St -> Model -> Prop)
          (alP' alA : rt_alloc).
Hypothesis LP : alloc_laws_rt PhiP HP alP'.
Hypothesis LA : alloc_laws_rt PhiA HA alA.
Variables (cu : list Z -> Z -> Z * list Z * Z) (u2win : list Z -> Z -> bool).

Local Notation rsimP := (SJ nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_conseq := (SJ_conseq nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_pre := (SJ_pre nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_post := (SJ_post nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_ret := (SJ_ret nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_munr := (SJ_munr nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_false := (SJ_false nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_pure := (SJ_pure nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_exI := (SJ_exI nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_if := (SJ_if nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_get := (SJ_get nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_upd := (SJ_upd nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_node := (SJ_node nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_bind := (SJ_bind nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_bind_eq := (SJ_bind_eq nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_pick_cross := (SJ_pick_cross nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_loop := (SJ_loop nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ).
Local Notation sj_silent := (SJ_silent nstep_rt nstep_rt nexit nexit PhiP PhiA silentJ NSe NSe).
Local Notation RX := (RX HP HA).
Local Notation pgm := (pair_gm PhiP PhiA HP HA alP' alA LP LA).
Local Notation pgf := (pair_gf PhiP PhiA HP HA alP' alA LP LA).
Local Notation RXperm := (RX_perm PhiP PhiA HP HA alP' alA LP LA).
Local Notation Z1 := (rzc_g alP' cu u2win).
Local Notation Z2 := (rzc_g alA cu u2win).

(** *** combinators *)

Lemma sj_ex2 {A B X1 X2} (R : X1 -> X2 -> rel St St) (m1 : MP A) (m2 : MP B) Q :
  (forall x1 x2, rsimP (R x1 x2) m1 m2 Q) -> rsimP (fun s1 mo1 s2 mo2 => exists x1 x2, R x1 x2 s1 mo1 s2 mo2) m1 m2 Q.
Proof. intros H. apply sj_exI. intros x1. cbv beta. apply sj_exI. intros x2. apply H. Qed.

Lemma bind_eq {A B C} (R : rel St St) (m1 m2 : MP A) (k1 : A -> MP B) (k2 : A -> MP C) Q :
  rsimP R m1 m2 (fun a b s1 mo1 s2 mo2 => a = b /\ R s1 mo1 s2 mo2) -> (forall a, rsimP R (k1 a) (k2 a) Q) ->
  rsimP R (mbind m1 k1) (mbind m2 k2) Q.
Proof. intros H1 H2. eapply sj_bind; [exact H1|]. intros a b. cbv beta. apply sj_pure. intros <-. apply H2. Qed.

Lemma ret_eq {A} (R : rel St St) (a : A) : rsimP R (mret a) (mret a) (fun x y s1 mo1 s2 mo2 => x = y /\ R s1 mo1 s2 mo2).
Proof. apply sj_ret. intros; split; [reflexivity| assumption]. Qed.

(**         (sinv): the junk Pick pairs ANY two choices of its length *)
Lemma pick_bind {B C} (R : rel St St) (n : Z) (k1 : list Z -> MP B) (k2 : list Z -> MP C) Q :
  (forall bs1 bs2, length bs1 = Z.to_nat n -> length bs2 = Z.to_nat n -> rsimP R (k1 bs1) (k2 bs2) Q) ->
  rsimP R (mbind (mpick n) k1) (mbind (mpick n) k2) Q.
Proof. exact (sj_pick_cross R n k1 k2 Q). Qed.

Lemma gm_bind {B C} (X : list tri) (n : Z) (k1 : option gptr -> MP B) (k2 : option gptr -> MP C) Q :
  1 <= n <= PAIR_NMAX -> hsumT X + n <= PAIR_BUDGET -> Z.of_nat (length X) + 1 <= PAIR_NLIVE ->
  (forall p q, rsimP (RX (tg p q n :: X)) (k1 (Some p)) (k2 (Some q)) Q) ->
  rsimP (RX X) (mbind (al_gm alP' n) k1) (mbind (al_gm alA n) k2) Q.
Proof.
  intros Hn Hb Hc Hk. eapply sj_bind; [apply pgm; [exact Hn| exact Hb| exact Hc]|]. intros r1 r2. cbv beta.
  apply sj_ex2. intros p q. cbv beta.
  apply sj_pure. intros ->. apply sj_pure. intros ->. apply Hk.
Qed.

Lemma free_bind {B C} (X Y : list tri) (p q : gptr) (n : Z) (k1 : unit -> MP B) (k2 : unit -> MP C) Q :
  Permutation X (tg p q n :: Y) -> rsimP (RX Y) (k1 tt) (k2 tt) Q ->
  rsimP (RX X) (mbind (al_gf alP' p) k1) (mbind (al_gf alA q) k2) Q.
Proof.
  intros HPm Hk. eapply sj_bind.
  - eapply sj_pre; [apply (pgf Y p q n)| intros s1 mo1 s2 mo2 H; exact (RXperm _ _ _ _ _ _ HPm H)].
  - intros [] []. exact Hk.
Qed.

Lemma zalloc_pair (X : list tri) (n : Z) : 0 <= n <= 1048576 -> hsumT X + n + 1 <= PAIR_BUDGET ->
  Z.of_nat (length X) + 1 <= PAIR_NLIVE ->
  rsimP (RX X) (zalloc_g alP' n) (zalloc_g alA n) (fun p q s1 mo1 s2 mo2 => RX (tg p q (zsz n) :: X) s1 mo1 s2 mo2).
Proof.
  intros Hn Hb Hc. pose proof (zsz_rng n (proj1 Hn)) as Hz. unfold zalloc_g.
  apply (gm_bind X (zsz n)); [rewrite NMAX_eq; lia| lia| exact Hc|].
  intros p q. cbv beta iota. apply sj_ret. intros s1 mo1 s2 mo2 H. exact H.
Qed.

(** *** deflate *)

Lemma dalloc_pair (X : list tri) (wb ml : Z) : 1 <= ml <= 9 -> 9 <= wb9 wb <= 15 -> hsumT X + 2097152 <= PAIR_BUDGET ->
  Z.of_nat (length X) + 5 <= PAIR_NLIVE ->
  rsimP (RX X) (dalloc_g alP' wb ml) (dalloc_g alA wb ml)
        (fun b1 b2 s1 mo1 s2 mo2 => exists Xd, dbR Xd b1 b2 /\ RX (Xd ++ X) s1 mo1 s2 mo2).
Proof.
  intros Hml Hwb Hb Hc. pose proof (dsizes_le wb ml Hml Hwb) as HB. unfold dalloc_g.
  destruct (dsizes wb ml) as [[[[n0 n1] n2] n3] n4]. destruct HB as (H0 & H1 & H2 & H3 & H4). cbv beta iota.
  rewrite BUD_eq in Hb.
  eapply sj_bind; [apply zalloc_pair; [lia| rewrite BUD_eq; lia| cnt]|]. intros p0 q0. cbv beta.
  eapply sj_bind; [apply zalloc_pair; [lia| rewrite hsumT_cons, BUD_eq, (zsz_id n0) by lia; cbn [snd tg]; lia| cnt]|].
  intros p1 q1. cbv beta.
  eapply sj_bind;
    [apply zalloc_pair; [lia| rewrite !hsumT_cons, BUD_eq, (zsz_id n0), (zsz_id n1) by lia; cbn [snd tg]; lia| cnt]|].
  intros p2 q2. cbv beta.
  eapply sj_bind;
    [apply zalloc_pair; [lia| rewrite !hsumT_cons, BUD_eq, (zsz_id n0), (zsz_id n1), (zsz_id n2) by lia; cbn [snd tg]; lia
                        | cnt]|].
  intros p3 q3. cbv beta.
  eapply sj_bind;
    [apply zalloc_pair; [lia| rewrite !hsumT_cons, BUD_eq, (zsz_id n0), (zsz_id n1), (zsz_id n2), (zsz_id n3) by lia;
                               cbn [snd tg]; lia| cnt]|].
  intros p4 q4. cbv beta.
  apply sj_ret. intros s1 mo1 s2 mo2 HR.
  exists [tg p4 q4 (zsz n4); tg p3 q3 (zsz n3); tg p2 q2 (zsz n2); tg p1 q1 (zsz n1); tg p0 q0 (zsz n0)].
  split; [| exact HR]. unfold dbR. cbv beta iota. exists (zsz n0), (zsz n1), (zsz n2), (zsz n3), (zsz n4).
  rewrite (zsz_id n0), (zsz_id n1), (zsz_id n2), (zsz_id n3), (zsz_id n4) by lia. split; [reflexivity| lia].
Qed.

Lemma dfree_pair (X : list tri) (p0 p1 p2 p3 p4 q0 q1 q2 q3 q4 : gptr) (n0 n1 n2 n3 n4 : Z) :
  rsimP (RX ([tg p4 q4 n4; tg p3 q3 n3; tg p2 q2 n2; tg p1 q1 n1; tg p0 q0 n0] ++ X))
        (dfree_g alP' (p0, p1, p2, p3, p4)) (dfree_g alA (q0, q1, q2, q3, q4)) (fun _ _ => RX X).
Proof.
  unfold dfree_g. cbv beta iota.
  apply (free_bind _ ([tg p3 q3 n3; tg p2 q2 n2; tg p1 q1 n1; tg p0 q0 n0] ++ X) p4 q4 n4); [apply Permutation_refl|].
  apply (free_bind _ ([tg p2 q2 n2; tg p1 q1 n1; tg p0 q0 n0] ++ X) p3 q3 n3); [apply Permutation_refl|].
  apply (free_bind _ ([tg p1 q1 n1; tg p0 q0 n0] ++ X) p2 q2 n2); [apply Permutation_refl|].
  apply (free_bind _ ([tg p0 q0 n0] ++ X) p1 q1 n1); [apply Permutation_refl|].
  exact (pgf X p0 q0 n0).
Qed.

Lemma dinit_pair (X : list tri) lv wb ml stg : hsumT X + 2097152 <= PAIR_BUDGET ->
  Z.of_nat (length X) + 5 <= PAIR_NLIVE ->
  rsimP (RX X) (zc_dinit Z1 lv wb ml stg) (zc_dinit Z2 lv wb ml stg)
    (fun r1 r2 s1 mo1 s2 mo2 => fst r1 = fst r2 /\ exists Xd, dsR Xd (snd r1) (snd r2) /\ RX (Xd ++ X) s1 mo1 s2 mo2).
Proof.
  intros Hb Hc. cbn [zc_dinit rzc_g]. cbv zeta.
  destruct (fst (rt_dinit lv wb ml stg) =? RZ_OK) eqn:E.
  - apply Z.eqb_eq in E. destruct (dinit_ok_range _ _ _ _ E) as [Hml Hwb].
    eapply sj_bind; [apply (dalloc_pair X wb ml Hml Hwb Hb Hc)|]. intros b1 b2. cbv beta.
    apply sj_exI. intros Xd. cbv beta. apply sj_ret. intros s1 mo1 s2 mo2 [Hd HR].
    split; [reflexivity|]. exists Xd. split; [split; [reflexivity| exact Hd]| exact HR].
  - apply sj_ret. intros s1 mo1 s2 mo2 HR. split; [reflexivity|]. exists []. split; [split; reflexivity| exact HR].
Qed.

Lemma dcall_pair (Y Xd : list tri) d1 d2 inb room fl : dsR Xd d1 d2 ->
  rsimP (RX Y) (zc_dcall Z1 d1 inb room fl) (zc_dcall Z2 d2 inb room fl)
    (fun r1 r2 s1 mo1 s2 mo2 => exists rc d1' d2' u o, r1 = (rc, d1', u, o) /\ r2 = (rc, d2', u, o)
                                 /\ dsR Xd d1' d2' /\ RX Y s1 mo1 s2 mo2).
Proof.
  intros [Es Hm]. cbn [zc_dcall rzc_g]. rewrite <- Es.
  (* [14] zlib 1.4 (              ): rzc_g's deflate call is the 1.4 one (RtPairA l.143) *)
  destruct (D4d14.rt_dcall14 RtDeflate14.deflate (snd d1) inb room fl) as [[[rc s'] used] outb].
  apply sj_ret. intros s1 mo1 s2 mo2 HR. exists rc, (fst d1, s'), (fst d2, s'), used, outb.
  split; [reflexivity|]. split; [reflexivity|]. split; [split; [reflexivity| exact Hm]| exact HR].
Qed.

Lemma dsR_tin : forall Xd d1 d2, dsR Xd d1 d2 -> zc_dtin Z1 d1 = zc_dtin Z2 d2 /\ zc_dtout Z1 d1 = zc_dtout Z2 d2.
Proof. intros Xd d1 d2 [Es _]. cbn [zc_dtin zc_dtout rzc_g]. rewrite Es. split; reflexivity. Qed.

Lemma dend_pair (X Xd : list tri) d1 d2 : dsR Xd d1 d2 ->
  rsimP (RX (Xd ++ X)) (zc_dend Z1 d1) (zc_dend Z2 d2) (fun c1 c2 s1 mo1 s2 mo2 => c1 = c2 /\ RX X s1 mo1 s2 mo2).
Proof.
  intros [Es Hm]. cbn [zc_dend rzc_g]. rewrite <- Es.
  destruct d1 as [[b1|] x1], d2 as [[b2|] x2]; cbn [fst snd] in Hm |- *; try contradiction.
  - destruct b1 as [[[[p0 p1] p2] p3] p4], b2 as [[[[q0 q1] q2] q3] q4].
    destruct Hm as (n0 & n1 & n2 & n3 & n4 & -> & _).
    eapply sj_bind; [apply dfree_pair|]. intros [] []. cbv beta. apply sj_ret. intros; split; [reflexivity| assumption].
  - subst Xd. apply bind_eq; [apply ret_eq|]. intros []. apply sj_ret. intros; split; [reflexivity| assumption].
Qed.

(** *** inflate *)

Lemma iinit_pair (X : list tri) iwb : hsumT X + 2097152 <= PAIR_BUDGET ->
  Z.of_nat (length X) + 1 <= PAIR_NLIVE ->
  rsimP (RX X) (zc_iinit Z1 iwb) (zc_iinit Z2 iwb)
    (fun r1 r2 s1 mo1 s2 mo2 => fst r1 = fst r2 /\
       (fst r1 = RZ_OK -> exists Xi, isR Xi (snd r1) (snd r2) /\ RX (Xi ++ X) s1 mo1 s2 mo2) /\
       (fst r1 <> RZ_OK -> RX X s1 mo1 s2 mo2)).
Proof.
  intros Hb Hc. cbn [zc_iinit rzc_g].
  eapply sj_bind; [apply zalloc_pair; [unfold SIZEOF_inflate_state; lia
                                         | unfold SIZEOF_inflate_state; rewrite BUD_eq in *; lia| exact Hc]|].
  intros p q. cbv beta.
  apply pick_bind. intros j1 j2 _ _.
  destruct (iwb_okb iwb) eqn:Eok.
  - apply sj_ret. intros s1 mo1 s2 mo2 HR. cbv beta. cbn [fst snd].
    split; [exact eq_refl|]. split; [| intros N; exfalso; apply N; exact eq_refl].
    intros _. exists [tg p q (zsz SIZEOF_inflate_state)]. split; [| exact HR].
    apply isR_iW; [exact Eok|].
    rewrite (zsz_id SIZEOF_inflate_state) by (unfold SIZEOF_inflate_state; lia). unfold SIZEOF_inflate_state. lia.
  - apply (free_bind _ X p q (zsz SIZEOF_inflate_state)); [apply Permutation_refl|]. cbv beta.
    apply sj_ret. intros s1 mo1 s2 mo2 HR. cbv beta. cbn [fst snd]. split; [exact eq_refl|].
    split; [intros E; unfold RZ_OK in E; lia| intros _; exact HR].
Qed.

Lemma icall_pair (X Xi : list tri) (i1 i2 : istate gptr) inb ao fl : isR Xi i1 i2 ->
  hsumT (Xi ++ X) + 2097152 <= PAIR_BUDGET -> Z.of_nat (length (Xi ++ X)) + 1 <= PAIR_NLIVE ->
  rsimP (RX (Xi ++ X)) (zc_icall Z1 i1 inb ao fl) (zc_icall Z2 i2 inb ao fl)
    (fun r1 r2 s1 mo1 s2 mo2 => exists rc u o i1' i2' Xi', r1 = (rc, i1', u, o) /\ r2 = (rc, i2', u, o)
       /\ isR Xi' i1' i2' /\ RX (Xi' ++ X) s1 mo1 s2 mo2).
Proof.
  (*         (sinv): both handles against ONE reference handle c (Z2JunkRI's RI laws), at ANY two junks *)
  intros ((c & Hc1 & Hc2) & Hw) HB HC. cbn [zc_icall rzc_g].
  assert (EQA : iask i1 inb ao fl = iask i2 inb ao fl).
  { change (Z2JunkRI.iaskJ i1 inb ao fl = Z2JunkRI.iaskJ i2 inb ao fl).
    rewrite <- (Z2JunkRI.rj_ask c i1 inb ao fl (proj1 Hc1)). exact (Z2JunkRI.rj_ask c i2 inb ao fl (proj1 Hc2)). }
  rewrite EQA.
  destruct (iask i2 inb ao fl) as [n|] eqn:EA.
  - assert (EA1 : iask i1 inb ao fl = Some n) by exact EQA.
    pose proof (iask_some_nowin_g _ _ _ _ _ EA1) as W1. pose proof (iask_some_nowin_g _ _ _ _ _ EA) as W2.
    assert (Hn : 1 <= n <= 32768) by exact (Z2JunkRI.ask_boundJ i1 inb ao fl n (proj2 Hc1) EA1).
    rewrite W1, W2 in Hw. destruct Hw as (ns & -> & Hns).
    eapply sj_bind; [apply zalloc_pair; [lia| rewrite BUD_eq in *; lia| exact HC]|]. intros w1 w2. cbv beta.
    apply pick_bind. intros wj1 wj2 L1 L2. cbv beta. unfold ic_at.
    destruct (Z2JunkRI.RI_askW (ii_s i1) i1 c inb ao fl n w1 wj1 Hc1 EA1 L1) as (O1 & R1 & _).
    destruct (Z2JunkRI.RI_askW (ii_s i1) i2 c inb ao fl n w2 wj2 Hc2 EA L2) as (O2 & R2 & _).
    unfold Z2JunkRI.ic_obsJ, Z2JunkRI.ic_stJ, Z2JunkRI.ic_atJ, Z2JunkRI.ic_refJ in O1, O2, R1, R2.
    destruct (zstep ivar_ref i1 inb ao (Some (w1, wj1)) fl) as [[[[i1' u1] o1] c1] m1] eqn:ZS1.
    destruct (zstep ivar_ref i2 inb ao (Some (w2, wj2)) fl) as [[[[i2' u2] o2] c2] m2] eqn:ZS2.
    destruct (zstep ivar_ref c inb ao (Some (ii_s i1, [])) fl) as [[[[cr ur] orr] ccr] mr] eqn:ZR.
    rewrite ?ZS1 in O1, R1. rewrite ?ZS2 in O2, R2. rewrite ?ZR in O1, O2, R1, R2.
    cbn [fst snd] in O1, O2, R1, R2.
    injection O1 as E11 E12 E13. injection O2 as E21 E22 E23. subst c1 u1 o1 c2 u2 o2.
    destruct (zstep_grant_pair i1 i1 inb ao fl n w1 w1 wj1 eq_refl eq_refl W1 W1 EA1 _ _ _ _ _ _ _ _ _ _ ZS1 ZS1)
      as (_ & _ & _ & _ & _ & Es1 & _ & Ew1 & _).
    destruct (zstep_grant_pair i2 i2 inb ao fl n w2 w2 wj2 eq_refl eq_refl W2 W2 EA _ _ _ _ _ _ _ _ _ _ ZS2 ZS2)
      as (_ & _ & _ & _ & _ & Es2 & _ & Ew2 & _).
    apply sj_ret. intros s1 mo1 s2 mo2 HR.
    exists ccr, ur, orr, i1', i2', [tg w1 w2 (zsz n); tg (ii_s i1) (ii_s i2) ns].
    split; [reflexivity|]. split; [reflexivity|]. split; [| exact HR].
    split; [exists cr; split; [exact R1| exact R2]|].
    rewrite Ew1, Ew2, Es1, Es2. exists (zsz n), ns. rewrite (zsz_id n) by lia. split; [reflexivity| lia].
  - assert (EA1 : iask i1 inb ao fl = None) by exact EQA.
    unfold ic_at.
    destruct (Z2JunkRI.RI_noaskW (ii_s i1) i1 c inb ao fl Hc1 EA1) as (O1 & R1 & _).
    destruct (Z2JunkRI.RI_noaskW (ii_s i1) i2 c inb ao fl Hc2 EA) as (O2 & R2 & _).
    unfold Z2JunkRI.ic_obsJ, Z2JunkRI.ic_stJ, Z2JunkRI.ic_atJ, Z2JunkRI.ic_refJ in O1, O2, R1, R2.
    destruct (zstep ivar_ref i1 inb ao None fl) as [[[[i1' u1] o1] c1] m1] eqn:ZS1.
    destruct (zstep ivar_ref i2 inb ao None fl) as [[[[i2' u2] o2] c2] m2] eqn:ZS2.
    destruct (zstep ivar_ref c inb ao (Some (ii_s i1, [])) fl) as [[[[cr ur] orr] ccr] mr] eqn:ZR.
    rewrite ?ZS1 in O1, R1. rewrite ?ZS2 in O2, R2. rewrite ?ZR in O1, O2, R1, R2.
    cbn [fst snd] in O1, O2, R1, R2.
    injection O1 as E11 E12 E13. injection O2 as E21 E22 E23. subst c1 u1 o1 c2 u2 o2.
    destruct (zstep_none_pair i1 i1 inb ao fl eq_refl eq_refl (iff_refl _) _ _ _ _ _ _ _ _ _ _ ZS1 ZS1)
      as (_ & _ & _ & _ & _ & Es1 & _ & Ew1 & _).
    destruct (zstep_none_pair i2 i2 inb ao fl eq_refl eq_refl (iff_refl _) _ _ _ _ _ _ _ _ _ _ ZS2 ZS2)
      as (_ & _ & _ & _ & _ & Es2 & _ & Ew2 & _).
    apply sj_ret. intros s1 mo1 s2 mo2 HR.
    exists ccr, ur, orr, i1', i2', Xi. split; [reflexivity|]. split; [reflexivity|]. split; [| exact HR].
    split; [exists cr; split; [exact R1| exact R2]|].
    rewrite Ew1, Ew2, Es1, Es2. exact Hw.
Qed.

Lemma isR_tin : forall Xi i1 i2, isR Xi i1 i2 -> zc_itin Z1 i1 = zc_itin Z2 i2 /\ zc_itout Z1 i1 = zc_itout Z2 i2.
Proof.
  intros Xi i1 i2 ((c & H1 & H2) & _). cbn [zc_itin zc_itout rzc_g].
  destruct (Z2JunkRI.RI_cntW i1 c H1) as [A1 B1]. destruct (Z2JunkRI.RI_cntW i2 c H2) as [A2 B2].
  split; congruence.
Qed.

Lemma iend_pair (X Xi : list tri) (i1 i2 : istate gptr) : isR Xi i1 i2 ->
  rsimP (RX (Xi ++ X)) (zc_iend Z1 i1) (zc_iend Z2 i2) (fun c1 c2 s1 mo1 s2 mo2 => c1 = c2 /\ RX X s1 mo1 s2 mo2).
Proof.
  intros (_ & Hw). cbn [zc_iend rzc_g].
  destruct (ii_w i1) as [w1|] eqn:W1, (ii_w i2) as [w2|] eqn:W2; try contradiction.
  - destruct Hw as (nw & ns & -> & _). unfold try_free_g. cbv iota.
    apply (free_bind _ ([tg (ii_s i1) (ii_s i2) ns] ++ X) w1 w2 nw); [apply Permutation_refl|]. cbv beta.
    apply (free_bind _ X (ii_s i1) (ii_s i2) ns); [apply Permutation_refl|]. cbv beta.
    apply sj_ret. intros; split; [reflexivity| assumption].
  - destruct Hw as (ns & -> & _). unfold try_free_g. cbv iota.
    apply bind_eq; [apply ret_eq|]. intros [].
    apply (free_bind _ X (ii_s i1) (ii_s i2) ns); [apply Permutation_refl|]. cbv beta.
    apply sj_ret. intros; split; [reflexivity| assumption].
Qed.

(** *** compress2 / uncompress2: allocations inside, the pure answer out *)

Lemma compress2_pair (X : list tri) src room lv : hsumT X + 2097152 <= PAIR_BUDGET ->
  Z.of_nat (length X) + 5 <= PAIR_NLIVE ->
  rsimP (RX X) (zc_compress2 Z1 src room lv) (zc_compress2 Z2 src room lv)
    (fun r1 r2 s1 mo1 s2 mo2 => r1 = r2 /\ RX X s1 mo1 s2 mo2).
Proof.
  intros Hb Hc. rewrite BUD_eq in Hb. cbn [zc_compress2 rzc_g].
  destruct (negb (lv =? -1) && ((lv <? 0) || (9 <? lv))); [apply ret_eq|].
  unfold zcalloc_g.
  apply (gm_bind X SIZEOF_deflate_state); [unfold SIZEOF_deflate_state; rewrite NMAX_eq; lia|
                                          unfold SIZEOF_deflate_state; rewrite BUD_eq; lia| cnt|]. intros p0 q0.
  cbv beta iota. rewrite dsizes_15_8. cbv beta iota.
  apply (gm_bind _ 65536); [rewrite NMAX_eq; lia| rewrite !hsumT_cons, BUD_eq; cbn [snd tg]; unfold SIZEOF_deflate_state; lia
                           | cnt|].
  intros p1 q1. cbv beta.
  apply (gm_bind _ 65536); [rewrite NMAX_eq; lia| rewrite !hsumT_cons, BUD_eq; cbn [snd tg]; unfold SIZEOF_deflate_state; lia
                           | cnt|].
  intros p2 q2. cbv beta.
  apply (gm_bind _ 65536); [rewrite NMAX_eq; lia| rewrite !hsumT_cons, BUD_eq; cbn [snd tg]; unfold SIZEOF_deflate_state; lia
                           | cnt|].
  intros p3 q3. cbv beta.
  apply (gm_bind _ 65536); [rewrite NMAX_eq; lia| rewrite !hsumT_cons, BUD_eq; cbn [snd tg]; unfold SIZEOF_deflate_state; lia
                           | cnt|].
  intros p4 q4. cbv beta iota.
  eapply sj_bind; [apply (dfree_pair X p0 p1 p2 p3 p4 q0 q1 q2 q3 q4 SIZEOF_deflate_state 65536 65536 65536 65536)|].
  intros [] []. cbv beta. apply sj_ret. intros; split; [reflexivity| assumption].
Qed.

Lemma uncompress2_pair (X : list tri) src room : hsumT X + 2097152 <= PAIR_BUDGET ->
  Z.of_nat (length X) + 5 <= PAIR_NLIVE ->
  rsimP (RX X) (zc_uncompress2 Z1 src room) (zc_uncompress2 Z2 src room)
    (fun r1 r2 s1 mo1 s2 mo2 => r1 = r2 /\ RX X s1 mo1 s2 mo2).
Proof.
  intros Hb Hc. rewrite BUD_eq in Hb. cbn [zc_uncompress2 rzc_g]. unfold zcalloc_g.
  apply (gm_bind X SIZEOF_inflate_state); [unfold SIZEOF_inflate_state; rewrite NMAX_eq; lia|
                                          unfold SIZEOF_inflate_state; rewrite BUD_eq; lia| cnt|]. intros ps qs.
  cbv beta iota. destruct (u2win src room).
  - apply (gm_bind _ 32768); [rewrite NMAX_eq; lia| rewrite hsumT_cons, BUD_eq; cbn [snd tg]; unfold SIZEOF_inflate_state; lia
                             | cnt|].
    intros pw qw. cbv beta iota.
    apply (free_bind _ (tg ps qs SIZEOF_inflate_state :: X) pw qw 32768); [apply Permutation_refl|]. cbv beta.
    apply (free_bind _ X ps qs SIZEOF_inflate_state); [apply Permutation_refl|]. cbv beta.
    apply sj_ret. intros; split; [reflexivity| assumption].
  - apply (free_bind _ X ps qs SIZEOF_inflate_state); [apply Permutation_refl|]. cbv beta.
    apply sj_ret. intros; split; [reflexivity| assumption].
Qed.

(** ** 6. RtMProg's program, plain against ASan *)

Local Notation E1 := (reff_g alP').
Local Notation E2 := (reff_g alA).
Local Notation OSX := (RX_obs_stable PhiP PhiA HP HA alP' alA LP LA).

(** *** the harness's own effects *)

Lemma sread_pair (R : rel St St) fd (b1 b2 : gptr) want : obs_stable PhiP PhiA R ->
  rsimP R (s_read fd b1 want) (s_read fd b2 want) (fun a b s1 mo1 s2 mo2 => a = b /\ R s1 mo1 s2 mo2).
Proof.
  intros HO. unfold s_read. eapply sj_bind; [exact (sj_read PhiP PhiA R fd (gaddr b1) (gaddr b2) want HO)|].
  intros a b. cbv beta. apply sj_pure. intros <-. apply ret_eq.
Qed.

Lemma sopen_pair (R : rel St St) name : obs_stable PhiP PhiA R ->
  rsimP R (s_open name) (s_open name) (fun a b s1 mo1 s2 mo2 => a = b /\ R s1 mo1 s2 mo2).
Proof.
  intros HO. unfold s_open. eapply sj_bind; [exact (sj_same_obs PhiP PhiA R (NOpen (map (Z_to_bv 8) name)) dec_open HO I)|].
  intros a b. cbv beta. apply sj_pure. intros <-. apply ret_eq.
Qed.

Lemma sclose_pair (R : rel St St) fd : obs_stable PhiP PhiA R ->
  rsimP R (s_close fd) (s_close fd) (fun a b s1 mo1 s2 mo2 => a = b /\ R s1 mo1 s2 mo2).
Proof.
  intros HO. unfold s_close. eapply sj_bind; [exact (sj_same_obs PhiP PhiA R (NClose fd) dec_close HO I)|].
  intros a b. cbv beta. apply sj_pure. intros <-. apply ret_eq.
Qed.

(**         (               (c)): the v6 file pass's fstat and getcwd: the same picked buffer on both sides, then the
    same observable node *)
Lemma sfstat_pair (R : rel St St) fd : obs_stable PhiP PhiA R ->
  rsimP R (s_fstat fd) (s_fstat fd) (fun a b s1 mo1 s2 mo2 => a = b /\ R s1 mo1 s2 mo2).
Proof.
  (*         (Fix B): the junk Pick pairs ANY two buffers; both are in fstat's access range ([fstat_kb_ok]), so
     fstat answers alike at both ([sj_fstat]) *)
  intros HO. unfold s_fstat. apply pick_bind. intros kb1 kb2 _ _. cbv beta.
  eapply sj_bind; [exact (sj_fstat PhiP PhiA R fd (fstat_kb kb1) (fstat_kb kb2) (fstat_kb_class kb1 kb2) HO)|].
  intros a b. cbv beta. apply sj_pure. intros <-. apply ret_eq.
Qed.

Lemma sgetcwd_pair (R : rel St St) : obs_stable PhiP PhiA R ->
  rsimP R s_getcwd s_getcwd (fun a b s1 mo1 s2 mo2 => a = b /\ R s1 mo1 s2 mo2).
Proof.
  (*          the junk Pick pairs ANY two buffers; getcwd answers alike at both ([sj_getcwd]) *)
  intros HO. unfold s_getcwd. apply pick_bind. intros kb1 kb2 _ _. cbv beta.
  eapply sj_bind; [exact (sj_getcwd PhiP PhiA R (hd 0 kb1) (hd 0 kb2) 2 HO)|].
  intros a b. cbv beta. apply sj_pure. intros <-. apply ret_eq.
Qed.

Lemma mchk_pair (R : rel St St) r a b c : rsimP R (mchk E1 r a b c) (mchk E2 r a b c) (fun _ _ => R).
Proof.
  unfold mchk. cbn [e_ret e_abort reff_g].
  destruct ((r =? a) || (r =? b) || (r =? c)); [apply sj_ret; intros; assumption| apply sj_munr].
Qed.

Lemma xmalloc_pair (X : list tri) n : 0 <= n <= PAIR_NMAX -> hsumT X + n + 1 <= PAIR_BUDGET ->
  Z.of_nat (length X) + 1 <= PAIR_NLIVE ->
  rsimP (RX X) (xmalloc E1 n) (xmalloc E2 n) (fun p q s1 mo1 s2 mo2 => RX (tg p q (zsz n) :: X) s1 mo1 s2 mo2).
Proof.
  intros Hn Hb Hc. assert (Hn0 : 0 <= n) by lia. pose proof (zsz_rng n Hn0) as Hz.
  unfold xmalloc. cbn [e_bind e_malloc e_ret e_abort reff_g].
  apply (gm_bind X (zsz n)); [rewrite NMAX_eq in *; lia| lia| exact Hc|].
  intros p q. cbv beta iota. apply sj_ret. intros s1 mo1 s2 mo2 H. exact H.
Qed.

(** *** the run record: equal but for its blocks; its blocks are, newest first, the inflate handle's, obuf, cbuf, then
    the deflate stream's *)

Definition esR (a1 a2 : @RtMProg.msrc gptr) : Prop :=
  match a1, a2 with
  | RtMProg.MWhole e1 o1, RtMProg.MWhole e2 o2 => e1 = e2 /\ o1 = o2
  | RtMProg.MFile f1 _ b1, RtMProg.MFile f2 _ b2 => f1 = f2 /\ b1 = b2
  | _, _ => False
  end.

Definition RRp (r1 : mrun Z1) (r2 : mrun Z2) : Prop :=
  m_din Z1 r1 = m_din Z2 r2 /\ m_iin Z1 r1 = m_iin Z2 r2 /\ m_ik Z1 r1 = m_ik Z2 r2 /\ m_end Z1 r1 = m_end Z2 r2 /\
  esR (m_es Z1 r1) (m_es Z2 r2).

Definition RRX (X : list tri) (r1 : mrun Z1) (r2 : mrun Z2) : rel St St := fun s1 mo1 s2 mo2 =>
  RRp r1 r2 /\ exists Xd Xi nc no, dsR Xd (m_ds Z1 r1) (m_ds Z2 r2) /\ isR Xi (m_is Z1 r1) (m_is Z2 r2)
    /\ 0 <= nc <= 65536 /\ 0 <= no <= 65536
    /\ RX (Xi ++ [tg (m_obuf Z1 r1) (m_obuf Z2 r2) no; tg (m_cbuf Z1 r1) (m_cbuf Z2 r2) nc] ++ Xd ++ X) s1 mo1 s2 mo2.

Lemma rrx_intro {A B} (X : list tri) r1 r2 (m1 : MP A) (m2 : MP B) Q :
  (forall Xd Xi nc no, RRp r1 r2 -> dsR Xd (m_ds Z1 r1) (m_ds Z2 r2) -> isR Xi (m_is Z1 r1) (m_is Z2 r2) ->
     0 <= nc <= 65536 -> 0 <= no <= 65536 ->
     rsimP (RX (Xi ++ [tg (m_obuf Z1 r1) (m_obuf Z2 r2) no; tg (m_cbuf Z1 r1) (m_cbuf Z2 r2) nc] ++ Xd ++ X)) m1 m2 Q) ->
  rsimP (RRX X r1 r2) m1 m2 Q.
Proof.
  intros H. unfold RRX. apply sj_pure. intros HRp.
  apply sj_exI. intros Xd. cbv beta. apply sj_exI. intros Xi. cbv beta.
  apply sj_exI. intros nc. cbv beta. apply sj_exI. intros no. cbv beta.
  apply sj_pure. intros Hd. apply sj_pure. intros Hi. apply sj_pure. intros Hc. apply sj_pure. intros Ho.
  apply H; assumption.
Qed.

Lemma rrx_mk (X : list tri) r1 r2 Xd Xi nc no s1 mo1 s2 mo2 :
  RRp r1 r2 -> dsR Xd (m_ds Z1 r1) (m_ds Z2 r2) -> isR Xi (m_is Z1 r1) (m_is Z2 r2) ->
  0 <= nc <= 65536 -> 0 <= no <= 65536 ->
  RX (Xi ++ [tg (m_obuf Z1 r1) (m_obuf Z2 r2) no; tg (m_cbuf Z1 r1) (m_cbuf Z2 r2) nc] ++ Xd ++ X) s1 mo1 s2 mo2 ->
  RRX X r1 r2 s1 mo1 s2 mo2.
Proof.
  intros H1 H2 H3 H4 H5 H6. split; [exact H1|]. exists Xd, Xi, nc, no.
  split; [exact H2|]. split; [exact H3|]. split; [exact H4|]. split; [exact H5| exact H6].
Qed.

(** the run's blocks are under 2^20 bytes *)
Lemma run_sum : forall (X Xd Xi : list tri) d1 d2 (i1 i2 : istate gptr) (o1 o2 c1 c2 : gptr) nc no,
  dsR Xd d1 d2 -> isR Xi i1 i2 -> 0 <= nc <= 65536 -> 0 <= no <= 65536 ->
  hsumT (Xi ++ [tg o1 o2 no; tg c1 c2 nc] ++ Xd ++ X) <= 1048576 + hsumT X.
Proof.
  intros X Xd Xi d1 d2 i1 i2 o1 o2 c1 c2 nc no [_ Hd] (_ & Hi) Hc Ho.
  rewrite !hsumT_app, !hsumT_cons. cbn [snd tg]. change (hsumT []) with 0.
  assert (HD : 0 <= hsumT Xd <= 655360).
  { destruct (fst d1) as [b1|], (fst d2) as [b2|]; try contradiction.
    - destruct b1 as [[[[p0 p1] p2] p3] p4], b2 as [[[[q0 q1] q2] q3] q4].
      destruct Hd as (n0 & n1 & n2 & n3 & n4 & -> & B). rewrite !hsumT_cons. cbn [snd tg]. change (hsumT []) with 0. lia.
    - subst Xd. change (hsumT []) with 0. lia. }
  assert (HI : 0 <= hsumT Xi <= 39944).   (* [14] 32768 + 7176 (1.3.1: 39928) *)
  { destruct (ii_w i1), (ii_w i2); try contradiction.
    - destruct Hi as (nw & ns & -> & B1 & B2). rewrite !hsumT_cons. cbn [snd tg]. change (hsumT []) with 0. lia.
    - destruct Hi as (ns & -> & B). rewrite !hsumT_cons. cbn [snd tg]. change (hsumT []) with 0. lia. }
  lia.
Qed.

Lemma RRp_es : forall r1 r2 a1 a2, RRp r1 r2 -> esR a1 a2 -> RRp (mset_es Z1 r1 a1) (mset_es Z2 r2 a2).
Proof. intros r1 r2 a1 a2 (E1 & E2 & E3 & E4 & _) Hs. unfold RRp, mset_es. cbn. repeat split; assumption. Qed.

Lemma RRp_iin : forall r1 r2 x, RRp r1 r2 -> RRp (mset_iin Z1 r1 x) (mset_iin Z2 r2 x).
Proof. intros r1 r2 x (E1 & E2 & E3 & E4 & E5). unfold RRp, mset_iin. cbn. repeat split; assumption. Qed.

Lemma RRp_din : forall r1 r2 x, RRp r1 r2 -> RRp (mset_din Z1 r1 x) (mset_din Z2 r2 x).
Proof. intros r1 r2 x (E1 & E2 & E3 & E4 & E5). unfold RRp, mset_din. cbn. repeat split; assumption. Qed.

Lemma RRp_ds_din : forall r1 r2 d1 d2 x, RRp r1 r2 -> RRp (mset_ds_din Z1 r1 d1 x) (mset_ds_din Z2 r2 d2 x).
Proof. intros r1 r2 d1 d2 x (E1 & E2 & E3 & E4 & E5). unfold RRp, mset_ds_din. cbn. repeat split; assumption. Qed.

(** *** expect *)

Lemma mexpect_file_pair (X : list tri) fuel : forall r1 r2 q,
  rsimP (RRX X r1 r2) (mexpect_file E1 Z1 fuel r1 q) (mexpect_file E2 Z2 fuel r2 q)
        (fun a1 a2 s1 mo1 s2 mo2 => fst a1 = fst a2 /\ RRX X (snd a1) (snd a2) s1 mo1 s2 mo2).
Proof.
  induction fuel as [|fuel IH]; intros r1 r2 q; cbn [mexpect_file e_unr e_ret e_bind e_read e_abort reff_g].
  - apply sj_munr.
  - destruct q as [|x q'].
    + apply sj_ret. intros; split; [reflexivity| assumption].
    + apply rrx_intro. intros Xd Xi nc no HRp Hd Hi Hc Ho. pose proof HRp as (Ed & Ei & Ek & Ee & Es).
      destruct (m_es Z1 r1) as [e1 o1|f1 eb1 b1] eqn:M1, (m_es Z2 r2) as [e2 o2|f2 eb2 b2] eqn:M2;
        cbn [esR] in Es; try contradiction.
      * apply sj_ret. intros s1 mo1 s2 mo2 HR. split; [reflexivity|]. exact (rrx_mk X _ _ Xd Xi nc no s1 mo1 s2 mo2 HRp Hd Hi Hc Ho HR).
      * destruct Es as [<- <-]. destruct b1 as [|y b1'].
        -- eapply sj_bind; [apply sread_pair; apply OSX|].
           intros a b. cbv beta. apply sj_pure. intros <-. destruct a as [bs|].
           ++ destruct (rlen bs =? 0); [apply sj_munr|].
              eapply sj_pre; [apply IH|]. intros s1 mo1 s2 mo2 HR.
              eapply rrx_mk; [apply RRp_es; [exact HRp| cbn; split; reflexivity]| exact Hd| exact Hi| exact Hc| exact Ho| exact HR].
           ++ apply sj_ret. intros s1 mo1 s2 mo2 HR. split; [reflexivity|]. exact (rrx_mk X _ _ Xd Xi nc no s1 mo1 s2 mo2 HRp Hd Hi Hc Ho HR).
        -- cbv zeta. match goal with |- context [leqb ?a ?b] => destruct (leqb a b) end; [| apply sj_munr].
           eapply sj_pre; [apply IH|]. intros s1 mo1 s2 mo2 HR.
           eapply rrx_mk; [apply RRp_es; [exact HRp| cbn; split; reflexivity]| exact Hd| exact Hi| exact Hc| exact Ho| exact HR].
Qed.

Lemma mexpect_pair (X : list tri) fuel r1 r2 q :
  rsimP (RRX X r1 r2) (mexpect E1 Z1 fuel r1 q) (mexpect E2 Z2 fuel r2 q)
        (fun a1 a2 s1 mo1 s2 mo2 => fst a1 = fst a2 /\ RRX X (snd a1) (snd a2) s1 mo1 s2 mo2).
Proof.
  unfold mexpect. apply rrx_intro. intros Xd Xi nc no HRp Hd Hi Hc Ho. pose proof HRp as (Ed & Ei & Ek & Ee & Es).
  destruct (m_es Z1 r1) as [e1 o1|f1 eb1 b1] eqn:M1, (m_es Z2 r2) as [e2 o2|f2 eb2 b2] eqn:M2;
    cbn [esR] in Es; try contradiction.
  - destruct Es as [<- <-]. cbn [e_abort e_ret reff_g].
    destruct (rlen e1 - o1 <? rlen q); [apply sj_munr|].
    match goal with |- context [leqb ?a ?b] => destruct (leqb a b) end; [| apply sj_munr].
    apply sj_ret. intros s1 mo1 s2 mo2 HR. split; [reflexivity|]. cbn [snd].
    eapply rrx_mk; [apply RRp_es; [exact HRp| cbn; split; reflexivity]| exact Hd| exact Hi| exact Hc| exact Ho| exact HR].
  - eapply sj_pre; [apply mexpect_file_pair|]. intros s1 mo1 s2 mo2 HR. exact (rrx_mk X _ _ Xd Xi nc no s1 mo1 s2 mo2 HRp Hd Hi Hc Ho HR).
Qed.

(** *** one inflate call and its check *)

Lemma minflate_call_pair (X : list tri) pl fuel r1 r2 : hsumT X + 4194304 <= PAIR_BUDGET ->
  Z.of_nat (length X) + 16 <= PAIR_NLIVE ->
  rsimP (RRX X r1 r2) (minflate_call E1 Z1 pl fuel r1) (minflate_call E2 Z2 pl fuel r2)
        (fun a1 a2 s1 mo1 s2 mo2 => fst (fst a1) = fst (fst a2) /\ snd (fst a1) = snd (fst a2)
                                     /\ RRX X (snd a1) (snd a2) s1 mo1 s2 mo2).
Proof.
  intros HXB HXC. unfold minflate_call. cbn [e_bind e_ret reff_g]. cbv zeta. apply rrx_intro.
  intros Xd Xi nc no HRp Hd Hi Hc Ho.
  pose proof HRp as (Ed & Ei & Ek & Ee & Es). rewrite <- Ek, <- Ei.
  pose proof (run_sum X Xd Xi _ _ _ _ (m_obuf Z1 r1) (m_obuf Z2 r2) (m_cbuf Z1 r1) (m_cbuf Z2 r2) nc no Hd Hi Hc Ho) as HS.
  pose proof (dsR_len _ _ _ Hd) as LD. pose proof (isR_len _ _ _ Hi) as LI.
  eapply sj_bind; [apply icall_pair; [exact Hi| lia| cnt]|]. intros a1 a2. cbv beta.
  apply sj_ex2. intros rc u. cbv beta. apply sj_ex2. intros o i1'. cbv beta. apply sj_ex2. intros i2' Xi'. cbv beta.
  apply sj_pure. intros ->. apply sj_pure. intros ->. apply sj_pure. intros Hi'. cbv beta iota.
  eapply sj_bind; [apply mchk_pair|]. intros [] []. cbv beta.
  eapply sj_bind.
  - eapply sj_pre; [apply mexpect_pair|]. intros s1 mo1 s2 mo2 HR.
    eapply (rrx_mk X _ _ Xd Xi' nc no); [| exact Hd| exact Hi'| exact Hc| exact Ho| exact HR].
    unfold RRp. cbn. split; [exact Ed|]. split; [reflexivity|]. split; [reflexivity|].
    split; [rewrite Ee; reflexivity| exact Es].
  - intros [g1 ra] [g2 rb]. cbv beta iota. apply sj_pure. intros Eg. cbn [fst] in Eg. subst g2.
    apply sj_ret. intros s1 mo1 s2 mo2 HR. split; [reflexivity|]. split; [reflexivity| exact HR].
Qed.

(** RRX survives the run updates that keep the blocks *)
Lemma rrx_din : forall X r1 r2 p s1 mo1 s2 mo2, RRX X r1 r2 s1 mo1 s2 mo2 ->
  RRX X (mset_din Z1 r1 p) (mset_din Z2 r2 p) s1 mo1 s2 mo2.
Proof.
  intros X r1 r2 p s1 mo1 s2 mo2 (HRp & Xd & Xi & nc & no & Hd & Hi & Hc & Ho & HR).
  eapply rrx_mk; [apply RRp_din; exact HRp| exact Hd| exact Hi| exact Hc| exact Ho| exact HR].
Qed.

(** after an inflate call: go on, stop, or the stall check *)
Ltac call_tail IH :=
  intros [[g1 m1] ra'] [[g2 m2] rb']; cbv beta iota; apply sj_pure; intros Eg; apply sj_pure; intros Em;
  cbn [fst snd] in Eg, Em; subst g2 m2;
  destruct (negb g1); [apply sj_ret; intros; split; [reflexivity| assumption]|];
  cbv zeta;
  match goal with |- context [if RT_STALL_MAX <? ?st then _ else _] => destruct (RT_STALL_MAX <? st) end;
  [apply sj_munr| apply IH].

(** *** feed, drain *)

Lemma minflate_feed_pair (X : list tri) pl last : hsumT X + 4194304 <= PAIR_BUDGET -> Z.of_nat (length X) + 16 <= PAIR_NLIVE -> forall fuel r1 r2 rest stall,
  rsimP (RRX X r1 r2) (minflate_feed E1 Z1 pl fuel r1 rest stall last) (minflate_feed E2 Z2 pl fuel r2 rest stall last)
        (fun a1 a2 s1 mo1 s2 mo2 => fst a1 = fst a2 /\ RRX X (snd a1) (snd a2) s1 mo1 s2 mo2).
Proof.
  intros HXB HXC fuel. induction fuel as [|fuel IH]; intros r1 r2 rest stall;
    cbn [minflate_feed e_unr e_ret e_bind e_abort reff_g].
  - apply sj_munr.
  - apply rrx_intro. intros Xd Xi nc no HRp Hd Hi Hc Ho. pose proof HRp as (Ed & Ei & Ek & Ee & Es).
    rewrite <- Ei, <- Ek.
    destruct (m_iin Z1 r1) as [|y iin] eqn:MI; destruct rest as [|z rst]; cbv beta iota;
      cbn [m_iin m_end mset_iin]; try rewrite MI; try rewrite <- Ee; try rewrite <- Ei;
      [ pose proof HRp as HRQ | pose proof (RRp_iin _ _ (firstn (Z.to_nat (Z.min (st_in (istep pl (m_ik Z1 r1)))
                                                                         (rlen (z :: rst)))) (z :: rst)) HRp) as HRQ
      | pose proof HRp as HRQ | pose proof HRp as HRQ ];
      (match goal with |- context [if ?c then Monad.mret (true, _) else _] => destruct c end;
       [ apply sj_ret; intros s1 mo1 s2 mo2 HR; split; [reflexivity|];
         eapply rrx_mk; [exact HRQ| exact Hd| exact Hi| exact Hc| exact Ho| exact HR]
       | match goal with |- context [if m_end _ ?ra then _ else _] => destruct (m_end _ ra) end;
         [ apply sj_munr
         | eapply sj_bind;
           [ eapply sj_pre;
             [ apply minflate_call_pair; [exact HXB| exact HXC]
             | intros s1 mo1 s2 mo2 HR; eapply rrx_mk; [exact HRQ| exact Hd| exact Hi| exact Hc| exact Ho| exact HR]]
           | call_tail IH ] ] ]).
Qed.

Lemma minflate_drain_pair (X : list tri) pl : hsumT X + 4194304 <= PAIR_BUDGET -> Z.of_nat (length X) + 16 <= PAIR_NLIVE -> forall fuel r1 r2 stall,
  rsimP (RRX X r1 r2) (minflate_drain E1 Z1 pl fuel r1 stall) (minflate_drain E2 Z2 pl fuel r2 stall)
        (fun a1 a2 s1 mo1 s2 mo2 => fst a1 = fst a2 /\ RRX X (snd a1) (snd a2) s1 mo1 s2 mo2).
Proof.
  intros HXB HXC fuel. induction fuel as [|fuel IH]; intros r1 r2 stall;
    cbn [minflate_drain e_unr e_ret e_bind e_abort reff_g].
  - apply sj_munr.
  - apply rrx_intro. intros Xd Xi nc no HRp Hd Hi Hc Ho. pose proof HRp as (Ed & Ei & Ek & Ee & Es).
    destruct (isR_tin _ _ _ Hi) as [Eti Eto]. destruct (dsR_tin _ _ _ Hd) as [Edt Edo].
    rewrite <- Eto, <- Edt, <- Ee.
    destruct (zc_itout Z1 (m_is Z1 r1) <? zc_dtin Z1 (m_ds Z1 r1)).
    + destruct (m_end Z1 r1); [apply sj_munr|].
      eapply sj_bind;
        [ eapply sj_pre;
          [ apply minflate_call_pair; [exact HXB| exact HXC]
          | intros s1 mo1 s2 mo2 HR; eapply rrx_mk; [exact HRp| exact Hd| exact Hi| exact Hc| exact Ho| exact HR]]
        | call_tail IH ].
    + destruct (zc_itout Z1 (m_is Z1 r1) =? zc_dtin Z1 (m_ds Z1 r1)); [| apply sj_munr].
      apply sj_ret. intros s1 mo1 s2 mo2 HR. split; [reflexivity|].
      eapply rrx_mk; [exact HRp| exact Hd| exact Hi| exact Hc| exact Ho| exact HR].
Qed.

(** *** the deflate loop and one deflate step *)

Lemma mdloop_pair (X : list tri) pl : hsumT X + 4194304 <= PAIR_BUDGET -> Z.of_nat (length X) + 16 <= PAIR_NLIVE -> forall fuel r1 r2 fl room stall,
  rsimP (RRX X r1 r2) (mdloop E1 Z1 pl fuel r1 fl room stall) (mdloop E2 Z2 pl fuel r2 fl room stall)
        (fun a1 a2 s1 mo1 s2 mo2 => fst a1 = fst a2 /\ RRX X (snd a1) (snd a2) s1 mo1 s2 mo2).
Proof.
  intros HXB HXC fuel. induction fuel as [|fuel IH]; intros r1 r2 fl room stall;
    cbn [mdloop e_unr e_ret e_bind e_abort reff_g].
  - apply sj_munr.
  - apply rrx_intro. intros Xd Xi nc no HRp Hd Hi Hc Ho. pose proof HRp as (Ed & Ei & Ek & Ee & Es).
    rewrite <- Ed.
    eapply sj_bind; [apply (dcall_pair _ Xd); exact Hd|]. intros a1 a2. cbv beta.
    apply sj_ex2. intros rc d1'. cbv beta. apply sj_ex2. intros d2' u. cbv beta. apply sj_exI. intros o. cbv beta.
    apply sj_pure. intros ->. apply sj_pure. intros ->. apply sj_pure. intros Hd'. cbv beta iota.
    eapply sj_bind; [apply mchk_pair|]. intros [] []. cbv beta zeta.
    eapply sj_bind.
    + eapply sj_pre; [apply minflate_feed_pair; [exact HXB| exact HXC]|]. intros s1 mo1 s2 mo2 HR.
      eapply (rrx_mk X _ _ Xd Xi nc no); [apply RRp_ds_din; exact HRp| exact Hd'| exact Hi| exact Hc| exact Ho| exact HR].
    + intros [g1 ra] [g2 rb]. cbv beta iota. apply sj_pure. intros Eg. cbn [fst] in Eg. subst g2.
      destruct (negb g1); [apply sj_ret; intros; split; [reflexivity| assumption]|].
      destruct (rc =? RZ_STREAM_END); [apply sj_ret; intros; split; [reflexivity| assumption]|].
      apply rrx_intro. intros Xd2 Xi2 nc2 no2 HRp2 Hd2 Hi2 Hc2 Ho2. pose proof HRp2 as (Ed2 & _). cbn [snd] in Ed2.
      rewrite <- Ed2.
      match goal with |- context [if (negb ?a && is_nil ?b && negb ?c) then _ else _] =>
        destruct (negb a && is_nil b && negb c) end.
      * apply sj_ret. intros s1 mo1 s2 mo2 HR. split; [reflexivity|].
        eapply rrx_mk; [exact HRp2| exact Hd2| exact Hi2| exact Hc2| exact Ho2| exact HR].
      * match goal with |- context [if RT_STALL_MAX <? ?st then _ else _] => destruct (RT_STALL_MAX <? st) end;
          [apply sj_munr|].
        eapply sj_pre; [apply IH|]. intros s1 mo1 s2 mo2 HR.
        eapply rrx_mk; [exact HRp2| exact Hd2| exact Hi2| exact Hc2| exact Ho2| exact HR].
Qed.

Lemma mdeflate_step_pair (X : list tri) pl fuel r1 r2 p fl room : hsumT X + 4194304 <= PAIR_BUDGET -> Z.of_nat (length X) + 16 <= PAIR_NLIVE ->
  rsimP (RRX X r1 r2) (mdeflate_step E1 Z1 pl fuel r1 p fl room) (mdeflate_step E2 Z2 pl fuel r2 p fl room)
        (fun a1 a2 s1 mo1 s2 mo2 => fst a1 = fst a2 /\ RRX X (snd a1) (snd a2) s1 mo1 s2 mo2).
Proof.
  intros HXB HXC. unfold mdeflate_step. cbn [e_bind e_ret reff_g].
  eapply sj_bind.
  - eapply sj_pre; [apply mdloop_pair; [exact HXB| exact HXC]| intros s1 mo1 s2 mo2 HR; apply rrx_din; exact HR].
  - intros [x1 ra] [x2 rb]. cbv beta iota. apply sj_pure. intros Ex. cbn [fst] in Ex. subst x2.
    destruct x1.
    + apply sj_ret. intros; split; [reflexivity| assumption].
    + apply sj_ret. intros; split; [reflexivity| assumption].
    + match goal with |- context [if ?c then minflate_drain _ _ _ _ _ _ else _] => destruct c end.
      * apply minflate_drain_pair; [exact HXB| exact HXC].
      * apply sj_ret. intros; split; [reflexivity| assumption].
Qed.

Lemma mstream_done_pair (X : list tri) r1 r2 total :
  rsimP (RRX X r1 r2) (mstream_done E1 Z1 r1 total) (mstream_done E2 Z2 r2 total) (fun _ _ => RRX X r1 r2).
Proof.
  unfold mstream_done. cbn [e_ret e_abort reff_g]. apply rrx_intro. intros Xd Xi nc no HRp Hd Hi Hc Ho.
  pose proof HRp as (Ed & Ei & Ek & Ee & Es).
  destruct (isR_tin _ _ _ Hi) as [Eti Eto]. destruct (dsR_tin _ _ _ Hd) as [Edt Edo].
  rewrite <- Ee, <- Edt, <- Eto, <- Eti, <- Edo, <- Ei.
  destruct (negb (m_end Z1 r1)); [apply sj_munr|].
  match goal with |- context [if negb ?c then Monad.munr else _] => destruct c end; [| apply sj_munr].
  destruct (is_nil (m_iin Z1 r1)); [| apply sj_munr].
  apply sj_ret. intros s1 mo1 s2 mo2 HR. eapply rrx_mk; [exact HRp| exact Hd| exact Hi| exact Hc| exact Ho| exact HR].
Qed.

(** *** the run's set-up and tear-down *)

Lemma dsR_sum : forall Xd d1 d2, dsR Xd d1 d2 -> 0 <= hsumT Xd <= 655360.
Proof.
  intros Xd d1 d2 [_ Hd]. destruct (fst d1) as [b1|], (fst d2) as [b2|]; try contradiction.
  - destruct b1 as [[[[p0 p1] p2] p3] p4], b2 as [[[[q0 q1] q2] q3] q4].
    destruct Hd as (n0 & n1 & n2 & n3 & n4 & -> & B). rewrite !hsumT_cons. cbn [snd tg]. change (hsumT []) with 0. lia.
  - subst Xd. change (hsumT []) with 0. lia.
Qed.

(* [14] zlib 1.4 (              ): 32768 + 7176 (1.3.1: 39928) *)
Lemma isR_sum : forall Xi i1 i2, isR Xi i1 i2 -> 0 <= hsumT Xi <= 39944.
Proof.
  intros Xi i1 i2 (_ & Hi). destruct (ii_w i1), (ii_w i2); try contradiction.
  - destruct Hi as (nw & ns & -> & B1 & B2). rewrite !hsumT_cons. cbn [snd tg]. change (hsumT []) with 0. lia.
  - destruct Hi as (ns & -> & B). rewrite !hsumT_cons. cbn [snd tg]. change (hsumT []) with 0. lia.
Qed.

Lemma rx_perm_pre {A B} (X Y : list tri) (m1 : MP A) (m2 : MP B) Q :
  Permutation Y X -> rsimP (RX X) m1 m2 Q -> rsimP (RX Y) m1 m2 Q.
Proof. intros HPm H. eapply sj_pre; [exact H|]. intros s1 mo1 s2 mo2 HR. exact (RXperm _ _ _ _ _ _ HPm HR). Qed.

(** a bind whose first part never returns: the rest is never reached *)
Lemma unr_bind {A B C D} (k1 : A -> MP C) (k2 : B -> MP D) (R : rel St St) Q :
  rsimP R (mbind (munr (A:=A)) k1) (mbind (munr (A:=B)) k2) Q.
Proof.
  eapply sj_bind with (Q1 := fun _ _ _ _ _ _ => False); [apply sj_munr|]. intros a b. apply sj_false.
Qed.

Lemma mrun_init_pair (X : list tri) pl : hsumT X + 4194304 <= PAIR_BUDGET -> Z.of_nat (length X) + 16 <= PAIR_NLIVE ->
  rsimP (RX X) (mrun_init E1 Z1 pl) (mrun_init E2 Z2 pl) (fun r1 r2 s1 mo1 s2 mo2 => RRX X r1 r2 s1 mo1 s2 mo2).
Proof.
  intros HXB HXC. unfold mrun_init. cbn [e_bind e_ret reff_g]. cbv zeta.
  eapply sj_bind; [apply dinit_pair; lia|]. intros [dr1 ds1] [dr2 ds2]. cbv beta iota.
  apply sj_pure. intros Edr. cbn [fst snd] in Edr. subst dr2.
  apply sj_exI. intros Xd. cbv beta. apply sj_pure. intros Hd. cbn [snd] in Hd.
  pose proof (dsR_sum _ _ _ Hd) as HD.
  eapply sj_bind; [apply mchk_pair|]. intros [] []. cbv beta.
  pose proof (dsR_len _ _ _ Hd) as LD.
  eapply sj_bind; [apply iinit_pair; [rewrite hsumT_app; lia| cnt]|]. intros [ir1 is1] [ir2 is2]. cbv beta iota.
  apply sj_pure. intros Eir. cbn [fst snd] in Eir. subst ir2.
  destruct (Z.eq_dec ir1 RZ_OK) as [Eok|Ene].
  - eapply sj_pre with (R := fun s1 mo1 s2 mo2 => exists Xi, isR Xi is1 is2 /\ RX (Xi ++ Xd ++ X) s1 mo1 s2 mo2);
      [| intros s1 mo1 s2 mo2 [HOK _]; exact (HOK Eok)].
    apply sj_exI. intros Xi. cbv beta. apply sj_pure. intros Hi.
    pose proof (isR_sum _ _ _ Hi) as HI. pose proof (isR_len _ _ _ Hi) as LI.
    eapply sj_bind; [apply mchk_pair|]. intros [] []. cbv beta.
    eapply sj_bind; [apply xmalloc_pair; [unfold RT_PIECE_MAX; rewrite ?NMAX_eq, ?hsumT_app; lia
                                            | unfold RT_PIECE_MAX; rewrite ?NMAX_eq, ?hsumT_app; lia| cnt]|].
    intros c1 c2. cbv beta.
    eapply sj_bind; [apply xmalloc_pair; [unfold RT_PIECE_MAX; rewrite ?NMAX_eq, ?hsumT_cons, ?hsumT_app; cbn [snd tg];
                                             unfold zsz; cbn; lia
                                            | unfold RT_PIECE_MAX; rewrite ?NMAX_eq, ?hsumT_cons, ?hsumT_app; cbn [snd tg];
                                             unfold zsz; cbn; lia| cnt]|].
    intros o1 o2. cbv beta. apply sj_ret. intros s1 mo1 s2 mo2 HR.
    eapply (rrx_mk X _ _ Xd Xi (zsz RT_PIECE_MAX) (zsz RT_PIECE_MAX)).
    + unfold RRp. cbn. repeat split.
    + exact Hd.
    + exact Hi.
    + unfold zsz, RT_PIECE_MAX. cbn. lia.
    + unfold zsz, RT_PIECE_MAX. cbn. lia.
    + eapply RXperm; [| exact HR]. cbn [m_obuf m_cbuf].
      exact (Permutation_app_swap_app [tg o1 o2 (zsz RT_PIECE_MAX); tg c1 c2 (zsz RT_PIECE_MAX)] Xi (Xd ++ X)).
  - unfold mchk. cbn [e_ret e_abort reff_g].
    replace ((ir1 =? RZ_OK) || (ir1 =? RZ_OK) || (ir1 =? RZ_OK)) with false
      by (symmetry; apply Bool.orb_false_iff; split; [apply Bool.orb_false_iff; split|]; apply Z.eqb_neq; exact Ene).
    apply unr_bind.
Qed.

Lemma mrun_end_pair (X : list tri) r1 r2 finished :
  rsimP (RRX X r1 r2) (mrun_end E1 Z1 r1 finished) (mrun_end E2 Z2 r2 finished) (fun _ _ => RX X).
Proof.
  unfold mrun_end. cbn [e_bind e_free reff_g]. apply rrx_intro. intros Xd Xi nc no HRp Hd Hi Hc Ho.
  apply (rx_perm_pre (Xd ++ Xi ++ [tg (m_obuf Z1 r1) (m_obuf Z2 r2) no; tg (m_cbuf Z1 r1) (m_cbuf Z2 r2) nc] ++ X)).
  { rewrite (app_assoc Xi _ (Xd ++ X)), (app_assoc Xi _ X). apply Permutation_app_swap_app. }
  eapply sj_bind; [apply dend_pair; exact Hd|]. intros c1 c2. cbv beta. apply sj_pure. intros <-.
  eapply sj_bind; [destruct finished; apply mchk_pair|]. intros [] []. cbv beta.
  eapply sj_bind; [apply iend_pair; exact Hi|]. intros c3 c4. cbv beta. apply sj_pure. intros <-.
  eapply sj_bind; [apply mchk_pair|]. intros [] []. cbv beta.
  apply (free_bind _ (tg (m_obuf Z1 r1) (m_obuf Z2 r2) no :: X) (m_cbuf Z1 r1) (m_cbuf Z2 r2) nc); [apply perm_swap|].
  exact (pgf X (m_obuf Z1 r1) (m_obuf Z2 r2) no).
Qed.

(** *** the in-memory round trip: oneshot, then the streaming loop *)

Lemma cbound_le : forall n, 0 <= n <= 268435456 -> 0 <= rt_cbound n <= 268517400.
Proof.
  intros n Hn. unfold rt_cbound, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZRepro.zr_deflate_bound.
  change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZRepro.zr_wraplen 15) with 6.
  rewrite !Z.shiftr_div_pow2 by lia.
  change (2 ^ 12) with 4096. change (2 ^ 14) with 16384. change (2 ^ 25) with 33554432.
  assert (A1 : 0 <= n / 4096 <= 65536) by (split; [apply Z.div_pos; lia| apply Z.div_le_upper_bound; lia]).
  assert (A2 : 0 <= n / 16384 <= 16384) by (split; [apply Z.div_pos; lia| apply Z.div_le_upper_bound; lia]).
  assert (A3 : 0 <= n / 33554432 <= 8) by (split; [apply Z.div_pos; lia| apply Z.div_le_upper_bound; lia]).
  lia.
Qed.

Lemma rrx_es : forall X r1 r2 a1 a2 s1 mo1 s2 mo2, RRX X r1 r2 s1 mo1 s2 mo2 -> esR a1 a2 ->
  RRX X (mset_es Z1 r1 a1) (mset_es Z2 r2 a2) s1 mo1 s2 mo2.
Proof.
  intros X r1 r2 a1 a2 s1 mo1 s2 mo2 (HRp & Xd & Xi & nc & no & Hd & Hi & Hc & Ho & HR) Ha.
  eapply rrx_mk; [apply RRp_es; [exact HRp| exact Ha]| exact Hd| exact Hi| exact Hc| exact Ho| exact HR].
Qed.

Lemma moneshot_pair (X : list tri) pl data : hsumT X + 1073741824 <= PAIR_BUDGET ->
  Z.of_nat (length X) + 16 <= PAIR_NLIVE ->
  rsimP (RX X) (moneshot E1 Z1 pl data) (moneshot E2 Z2 pl data) (fun _ _ => RX X).
Proof.
  intros HXB HXC. unfold moneshot. cbn [e_bind e_ret e_abort e_free reff_g]. cbv zeta.
  destruct (RT_INPUT_CAP <? rlen data) eqn:Ecap; [apply sj_ret; intros; assumption|].
  apply Z.ltb_ge in Ecap. unfold RT_INPUT_CAP in Ecap. change (2 ^ 28) with 268435456 in Ecap.
  assert (Hn : 0 <= rlen data) by (unfold rlen; lia).
  change (zc_bound Z2 (rlen data)) with (zc_bound Z1 (rlen data)).
  assert (Hb : 0 <= zc_bound Z1 (rlen data) <= 268517400) by (cbn [zc_bound rzc_g]; apply cbound_le; lia).
  pose proof (zsz_rng _ (proj1 Hb)) as Zb. pose proof (zsz_rng _ Hn) as Zn.
  rewrite BUD_eq in HXB.
  eapply sj_bind; [apply xmalloc_pair; rewrite ?NMAX_eq, ?BUD_eq; lia|]. intros c1 c2. cbv beta.
  eapply sj_bind; [apply compress2_pair; [rewrite hsumT_cons, BUD_eq; cbn [snd tg]; lia| cnt]|].
  intros [cr1 cb1] [cr2 cb2]. cbv beta iota. apply sj_pure. intros E. injection E as <- <-.
  eapply sj_bind; [apply mchk_pair|]. intros [] []. cbv beta.
  eapply sj_bind; [apply xmalloc_pair; [rewrite ?NMAX_eq, ?BUD_eq, ?hsumT_cons; cbn [snd tg]; lia
                                          | rewrite ?NMAX_eq, ?BUD_eq, ?hsumT_cons; cbn [snd tg]; lia| cnt]|].
  intros o1 o2. cbv beta.
  eapply sj_bind; [apply uncompress2_pair; [rewrite !hsumT_cons, BUD_eq; cbn [snd tg]; lia| cnt]|].
  intros [[ur1 ob1] sl1] [[ur2 ob2] sl2]. cbv beta iota. apply sj_pure. intros E. injection E as <- <- <-.
  eapply sj_bind; [apply mchk_pair|]. intros [] []. cbv beta.
  match goal with |- context [if negb ?c then Monad.munr else _] => destruct c end; cbn [negb]; [| apply sj_munr].
  match goal with |- context [if negb ?c then Monad.munr else _] => destruct c end; cbn [negb]; [| apply sj_munr].
  apply (free_bind _ (tg c1 c2 (zsz (zc_bound Z1 (rlen data))) :: X) o1 o2 (zsz (rlen data))); [apply Permutation_refl|].
  exact (pgf X c1 c2 (zsz (zc_bound Z1 (rlen data)))).
Qed.

Lemma mmem_loop_pair (X : list tri) pl : hsumT X + 4194304 <= PAIR_BUDGET -> Z.of_nat (length X) + 16 <= PAIR_NLIVE -> forall fuel r1 r2 data off dk finished,
  rsimP (RRX X r1 r2) (mmem_loop E1 Z1 pl fuel r1 data off dk finished) (mmem_loop E2 Z2 pl fuel r2 data off dk finished)
        (fun a1 a2 s1 mo1 s2 mo2 => snd (fst a1) = snd (fst a2) /\ snd a1 = snd a2
                                     /\ RRX X (fst (fst a1)) (fst (fst a2)) s1 mo1 s2 mo2).
Proof.
  intros HXB HXC fuel. induction fuel as [|fuel IH]; intros r1 r2 data off dk finished;
    cbn [mmem_loop e_unr e_ret e_bind reff_g].
  - apply sj_munr.
  - cbv zeta. destruct (off <? rlen data).
    + eapply sj_bind; [apply mdeflate_step_pair; [exact HXB| exact HXC]|]. intros [g1 ra] [g2 rb]. cbv beta iota.
      apply sj_pure. intros _. apply IH.
    + apply sj_ret. intros s1 mo1 s2 mo2 HR. split; [reflexivity|]. split; [reflexivity| exact HR].
Qed.

Lemma mstream_mem_pair (X : list tri) pl fuel data : hsumT X + 4194304 <= PAIR_BUDGET -> Z.of_nat (length X) + 16 <= PAIR_NLIVE ->
  rsimP (RX X) (mstream_mem E1 Z1 pl fuel data) (mstream_mem E2 Z2 pl fuel data) (fun _ _ => RX X).
Proof.
  intros HXB HXC. unfold mstream_mem. cbn [e_bind e_ret e_abort reff_g].
  eapply sj_bind; [apply mrun_init_pair; [exact HXB| exact HXC]|]. intros r01 r02. cbv beta.
  eapply sj_bind.
  { eapply sj_pre; [apply mmem_loop_pair; [exact HXB| exact HXC]|].
    intros s1 mo1 s2 mo2 HR. apply rrx_es; [exact HR| cbn; split; reflexivity]. }
  intros [[ra dk1] f1] [[rb dk2] f2]. cbv beta iota. apply sj_pure. intros Edk. apply sj_pure. intros Ef.
  cbn [fst snd] in Edk, Ef. subst dk2 f2.
  eapply sj_bind with (Q1 := fun x y s1 mo1 s2 mo2 => RRX X x y s1 mo1 s2 mo2).
  { destruct f1.
    - apply sj_ret. intros; assumption.
    - eapply sj_bind; [apply mdeflate_step_pair; [exact HXB| exact HXC]|]. intros [g1 x1] [g2 x2]. cbv beta iota.
      apply sj_pure. intros _. apply sj_ret. intros; assumption. }
  intros x1 x2. cbv beta.
  eapply sj_bind; [apply mstream_done_pair|]. intros [] []. cbv beta.
  apply rrx_intro. intros Xd Xi nc no HRp Hd Hi Hc Ho. pose proof HRp as (_ & _ & _ & _ & Es).
  eapply sj_bind with (Q1 := fun _ _ s1 mo1 s2 mo2 => RRX X x1 x2 s1 mo1 s2 mo2).
  { destruct (m_es Z1 x1) as [e1 o1|f1' eb1 b1], (m_es Z2 x2) as [e2 o2|f2' eb2 b2]; cbn [esR] in Es;
      try contradiction.
    - destruct Es as [<- <-]. destruct (o1 =? rlen data).
      + apply sj_ret. intros s1 mo1 s2 mo2 HR. exact (rrx_mk X _ _ Xd Xi nc no s1 mo1 s2 mo2 HRp Hd Hi Hc Ho HR).
      + apply sj_munr.
    - apply sj_ret. intros s1 mo1 s2 mo2 HR. exact (rrx_mk X _ _ Xd Xi nc no s1 mo1 s2 mo2 HRp Hd Hi Hc Ho HR). }
  intros [] []. cbv beta. apply mrun_end_pair.
Qed.

(** *** the streaming-file round trip *)

Lemma hsumT_tg : forall (p q : gptr) n Y, hsumT (tg p q n :: Y) = n + hsumT Y.
Proof. reflexivity. Qed.

Lemma zsz_piece : zsz RT_PIECE_MAX = 65536.
Proof. reflexivity. Qed.

Lemma perm_two_back : forall (a b : tri) (Xi L Xd X : list tri),
  Permutation (a :: b :: Xi ++ L ++ Xd ++ X) (Xi ++ L ++ Xd ++ a :: b :: X).
Proof.
  intros a b Xi L Xd X. rewrite !app_assoc. generalize ((Xi ++ L) ++ Xd) as W. intros W.
  exact (Permutation_app_swap_app [a; b] W X).
Qed.

Lemma mfile_loop_pair (X : list tri) pl : hsumT X + 4194304 <= PAIR_BUDGET -> Z.of_nat (length X) + 16 <= PAIR_NLIVE -> forall fuel r1 r2 fd1 rb1 rb2 total dk,
  rsimP (RRX X r1 r2) (mfile_loop E1 Z1 pl fuel r1 fd1 rb1 total dk) (mfile_loop E2 Z2 pl fuel r2 fd1 rb2 total dk)
        (fun a1 a2 s1 mo1 s2 mo2 => fst (fst a1) = fst (fst a2) /\ snd a1 = snd a2
                                     /\ RRX X (snd (fst a1)) (snd (fst a2)) s1 mo1 s2 mo2).
Proof.
  intros HXB HXC fuel. induction fuel as [|fuel IH]; intros r1 r2 fd1 rb1 rb2 total dk;
    cbn [mfile_loop e_unr e_ret e_bind e_read e_abort reff_g].
  - apply sj_munr.
  - cbv zeta. apply rrx_intro. intros Xd Xi nc no HRp Hd Hi Hc Ho.
    eapply sj_bind; [apply sread_pair; apply OSX|]. intros a b. cbv beta. apply sj_pure. intros <-.
    destruct a as [bs|].
    + destruct (rlen bs =? 0).
      * eapply sj_bind;
          [ eapply sj_pre;
            [ apply mdeflate_step_pair; [exact HXB| exact HXC]
            | intros s1 mo1 s2 mo2 HR; exact (rrx_mk X _ _ Xd Xi nc no s1 mo1 s2 mo2 HRp Hd Hi Hc Ho HR)]|].
        intros [g1 ra] [g2 rb]. cbv beta iota. apply sj_pure. intros Eg. cbn [fst] in Eg. subst g2.
        apply sj_ret. intros s1 mo1 s2 mo2 HR. split; [reflexivity|]. split; [reflexivity| exact HR].
      * destruct (2 ^ 63 - 1 <? total + rlen bs); [apply sj_munr|].
        eapply sj_bind;
          [ eapply sj_pre;
            [ apply mdeflate_step_pair; [exact HXB| exact HXC]
            | intros s1 mo1 s2 mo2 HR; exact (rrx_mk X _ _ Xd Xi nc no s1 mo1 s2 mo2 HRp Hd Hi Hc Ho HR)]|].
        intros [g1 ra] [g2 rb]. cbv beta iota. apply sj_pure. intros Eg. cbn [fst] in Eg. subst g2.
        destruct g1; [apply IH|].
        apply sj_ret. intros s1 mo1 s2 mo2 HR. split; [reflexivity|]. split; [reflexivity| exact HR].
    + apply sj_ret. intros s1 mo1 s2 mo2 HR. split; [reflexivity|]. split; [reflexivity|].
      exact (rrx_mk X _ _ Xd Xi nc no s1 mo1 s2 mo2 HRp Hd Hi Hc Ho HR).
Qed.

Lemma mfile_tail_pair (X : list tri) r1 r2 total :
  rsimP (RRX X r1 r2) (mfile_tail E1 Z1 r1 total) (mfile_tail E2 Z2 r2 total)
        (fun a1 a2 s1 mo1 s2 mo2 => fst a1 = fst a2 /\ RRX X (snd a1) (snd a2) s1 mo1 s2 mo2).
Proof.
  unfold mfile_tail. cbn [e_bind e_ret e_abort e_read reff_g].
  eapply sj_bind; [apply mstream_done_pair|]. intros [] []. cbv beta.
  apply rrx_intro. intros Xd Xi nc no HRp Hd Hi Hc Ho. pose proof HRp as (_ & _ & _ & _ & Es).
  destruct (m_es Z1 r1) as [e1 o1|f1 eb1 b1] eqn:M1, (m_es Z2 r2) as [e2 o2|f2 eb2 b2] eqn:M2;
    cbn [esR] in Es; try contradiction.
  - apply sj_ret. intros s1 mo1 s2 mo2 HR. split; [reflexivity|].
    exact (rrx_mk X _ _ Xd Xi nc no s1 mo1 s2 mo2 HRp Hd Hi Hc Ho HR).
  - destruct Es as [<- <-]. destruct (negb (is_nil b1)); [apply sj_munr|].
    eapply sj_bind; [apply sread_pair; apply OSX|]. intros a b. cbv beta. apply sj_pure. intros <-.
    destruct a as [bs|].
    + destruct (0 <? rlen bs); [apply sj_munr|].
      apply sj_ret. intros s1 mo1 s2 mo2 HR. split; [reflexivity|].
      exact (rrx_mk X _ _ Xd Xi nc no s1 mo1 s2 mo2 HRp Hd Hi Hc Ho HR).
    + apply sj_ret. intros s1 mo1 s2 mo2 HR. split; [reflexivity|].
      exact (rrx_mk X _ _ Xd Xi nc no s1 mo1 s2 mo2 HRp Hd Hi Hc Ho HR).
Qed.

Lemma mstream_file_pair (X : list tri) pl fuel name : rlen name <= 536870912 ->
  hsumT X + 1073741824 <= PAIR_BUDGET -> Z.of_nat (length X) + 20 <= PAIR_NLIVE ->
  rsimP (RX X) (mstream_file E1 Z1 pl fuel name) (mstream_file E2 Z2 pl fuel name) (fun _ _ => RX X).
Proof.
  intros Hn HXB HXC. unfold mstream_file. cbn [e_bind e_ret e_open e_close e_free e_read e_fstat e_getcwd reff_g].
  destruct ((rlen name =? 0) || existsb (Z.eqb 47) name || existsb (Z.eqb 0) name);
    [apply sj_ret; intros; assumption|].
  (*         (               (c)): the v6 getcwd test before the names "sys" and "proc" *)
  apply bind_eq; [destruct (rt_sysproc name); [apply sgetcwd_pair; apply OSX| apply ret_eq]|]. intros cw. cbv beta.
  destruct (negb cw); [apply sj_ret; intros; assumption|].
  assert (Hl : 0 <= rlen name <= 536870912) by (split; [unfold rlen; lia| exact Hn]).
  rewrite BUD_eq in HXB.
  eapply sj_bind; [apply xmalloc_pair; rewrite ?NMAX_eq, ?BUD_eq; lia|]. intros p1 p2. cbv beta.
  eapply sj_bind; [apply sopen_pair; apply OSX|]. intros fd1 fd1'. cbv beta. apply sj_pure. intros <-.
  destruct (fd1 <? 0).
  - exact (pgf X p1 p2 (zsz (rlen name + 1))).
  - (*          the v6 fstat of the first descriptor and its S_ISREG test *)
    apply bind_eq; [apply sfstat_pair; apply OSX|]. intros st1. cbv beta.
    destruct (negb st1).
    { apply bind_eq; [apply sclose_pair; apply OSX|]. intros u. cbv beta. exact (pgf X p1 p2 (zsz (rlen name + 1))). }
    eapply sj_bind; [apply sopen_pair; apply OSX|]. intros fd2 fd2'. cbv beta. apply sj_pure. intros <-.
    apply (free_bind _ X p1 p2 (zsz (rlen name + 1))); [apply Permutation_refl|]. cbv beta.
    destruct (fd2 <? 0).
    + eapply sj_post; [apply sclose_pair; apply OSX|]. intros a b s1 mo1 s2 mo2 [_ HR]. exact HR.
    + (*          the v6 fstat of the second descriptor and its S_ISREG test *)
      apply bind_eq; [apply sfstat_pair; apply OSX|]. intros st2. cbv beta.
      destruct (negb st2).
      { apply bind_eq; [apply sclose_pair; apply OSX|]. intros u. cbv beta.
        eapply sj_post; [apply sclose_pair; apply OSX|]. intros a b s1 mo1 s2 mo2 [_ HR]. exact HR. }
      eapply sj_bind; [apply mrun_init_pair; [rewrite BUD_eq; lia| lia]|]. intros r01 r02. cbv beta.
      apply rrx_intro. intros Xd Xi nc no HRp Hd Hi Hc Ho.
      pose proof (run_sum X Xd Xi _ _ _ _ (m_obuf Z1 r01) (m_obuf Z2 r02) (m_cbuf Z1 r01) (m_cbuf Z2 r02) nc no Hd Hi Hc Ho)
        as HS.
      pose proof (dsR_len _ _ _ Hd) as LD. pose proof (isR_len _ _ _ Hi) as LI.
      eapply sj_bind; [apply xmalloc_pair; [unfold RT_PIECE_MAX; rewrite ?NMAX_eq, ?BUD_eq; lia
                                              | unfold RT_PIECE_MAX; rewrite ?NMAX_eq, ?BUD_eq; lia| cnt]|].
      intros rb1 rb2. cbv beta.
      eapply sj_bind; [apply xmalloc_pair; [rewrite ?hsumT_tg, ?zsz_piece, ?NMAX_eq, ?BUD_eq; unfold RT_PIECE_MAX; lia
                                              | rewrite ?hsumT_tg, ?zsz_piece, ?NMAX_eq, ?BUD_eq; unfold RT_PIECE_MAX; lia
                                              | cnt]|].
      intros eb1 eb2. cbv beta.
      apply (rx_perm_pre (Xi ++ [tg (m_obuf Z1 r01) (m_obuf Z2 r02) no; tg (m_cbuf Z1 r01) (m_cbuf Z2 r02) nc] ++ Xd
                          ++ tg eb1 eb2 (zsz RT_PIECE_MAX) :: tg rb1 rb2 (zsz RT_PIECE_MAX) :: X));
        [apply perm_two_back|].
      assert (HX2 : hsumT (tg eb1 eb2 (zsz RT_PIECE_MAX) :: tg rb1 rb2 (zsz RT_PIECE_MAX) :: X) + 4194304 <= PAIR_BUDGET)
        by (rewrite !hsumT_tg, zsz_piece, BUD_eq; lia).
      assert (HX2c : Z.of_nat (length (tg eb1 eb2 (zsz RT_PIECE_MAX) :: tg rb1 rb2 (zsz RT_PIECE_MAX) :: X)) + 16
                     <= PAIR_NLIVE) by cnt.
      eapply sj_bind.
      { eapply sj_pre; [apply (mfile_loop_pair _ pl HX2 HX2c)|].
        intros s1 mo1 s2 mo2 HR.
        eapply (rrx_mk _ _ _ Xd Xi nc no);
          [apply RRp_es; [exact HRp| cbn; split; reflexivity]| exact Hd| exact Hi| exact Hc| exact Ho| exact HR]. }
      intros [[g1 ra] t1] [[g2 rb] t2]. cbv beta iota. apply sj_pure. intros Eg. apply sj_pure. intros Et.
      cbn [fst snd] in Eg, Et. subst g2 t2.
      eapply sj_bind with
        (Q1 := fun a1 a2 s1 mo1 s2 mo2 =>
                 fst a1 = fst a2
                 /\ RRX (tg eb1 eb2 (zsz RT_PIECE_MAX) :: tg rb1 rb2 (zsz RT_PIECE_MAX) :: X) (snd a1) (snd a2)
                        s1 mo1 s2 mo2).
      { destruct g1; [apply mfile_tail_pair|]. apply sj_ret. intros s1 mo1 s2 mo2 HR. split; [reflexivity| exact HR]. }
      intros [f1 x1] [f2 x2]. cbv beta iota. apply sj_pure. intros Ef. cbn [fst] in Ef. subst f2.
      eapply sj_bind; [apply mrun_end_pair|]. intros [] []. cbv beta.
      apply (free_bind _ (tg eb1 eb2 (zsz RT_PIECE_MAX) :: X) rb1 rb2 (zsz RT_PIECE_MAX)); [apply perm_swap|].
      cbv beta.
      apply (free_bind _ X eb1 eb2 (zsz RT_PIECE_MAX)); [apply Permutation_refl|]. cbv beta.
      eapply sj_bind; [apply sclose_pair; apply OSX|]. intros a b. cbv beta. apply sj_pure. intros _.
      eapply sj_post; [apply sclose_pair; apply OSX|]. intros a' b' s1 mo1 s2 mo2 [_ HR]. exact HR.
Qed.

(** *** the fuzz entry: the decoded plan leaves at most the input *)

Lemma rd8_len : forall c, (length (snd (rd8 c)) <= length c)%nat.
Proof. intros [|x c]; cbn; lia. Qed.

Lemma rd16_len : forall c, (length (snd (rd16 c)) <= length c)%nat.
Proof.
  intros c. unfold rd16.
  destruct (rd8 c) as [lo c1] eqn:E1. pose proof (rd8_len c) as L1. rewrite E1 in L1. cbn [snd] in L1.
  destruct (rd8 c1) as [hi c2] eqn:E2. pose proof (rd8_len c1) as L2. rewrite E2 in L2. cbn [snd] in L2.
  cbn [snd]. lia.
Qed.

Lemma piece_of_len : forall c m, (length (snd (piece_of c m)) <= length c)%nat.
Proof.
  intros c m. unfold piece_of.
  destruct (rd8 c) as [s c1] eqn:E1. pose proof (rd8_len c) as L1. rewrite E1 in L1. cbn [snd] in L1.
  destruct (rd16 c1) as [v c2] eqn:E2. pose proof (rd16_len c1) as L2. rewrite E2 in L2. cbn [snd] in L2.
  cbv zeta. cbn [snd]. lia.
Qed.

Lemma steps_of_len : forall n fl c, (length (snd (steps_of n fl c)) <= length c)%nat.
Proof.
  induction n as [|n IH]; intros fl c; cbn [steps_of]; [cbn [snd]; lia|].
  destruct (piece_of c RT_PIECE_MAX) as [i c1] eqn:E1.
  pose proof (piece_of_len c RT_PIECE_MAX) as L1. rewrite E1 in L1. cbn [snd] in L1.
  destruct (piece_of c1 RT_PIECE_MAX) as [o c2] eqn:E2.
  pose proof (piece_of_len c1 RT_PIECE_MAX) as L2. rewrite E2 in L2. cbn [snd] in L2.
  destruct (rd8 c2) as [f c3] eqn:E3. pose proof (rd8_len c2) as L3. rewrite E3 in L3. cbn [snd] in L3.
  destruct (steps_of n fl c3) as [rest c4] eqn:E4. pose proof (IH fl c3) as L4. rewrite E4 in L4. cbn [snd] in L4.
  cbn [snd]. lia.
Qed.

Lemma settings_decode_len : forall c, (length (snd (settings_decode c)) <= length c)%nat.
Proof.
  intros c. unfold settings_decode.
  destruct (rd8 c) as [b0 c1] eqn:E1. pose proof (rd8_len c) as L1. rewrite E1 in L1. cbn [snd] in L1.
  destruct (rd8 c1) as [b1 c2] eqn:E2. pose proof (rd8_len c1) as L2. rewrite E2 in L2. cbn [snd] in L2.
  destruct (rd8 c2) as [b2 c3] eqn:E3. pose proof (rd8_len c2) as L3. rewrite E3 in L3. cbn [snd] in L3.
  destruct (rd8 c3) as [b3 c4] eqn:E4. pose proof (rd8_len c3) as L4. rewrite E4 in L4. cbn [snd] in L4.
  destruct (rd8 c4) as [b4 c5] eqn:E5. pose proof (rd8_len c4) as L5. rewrite E5 in L5. cbn [snd] in L5.
  destruct (rd8 c5) as [b5 c6] eqn:E6. pose proof (rd8_len c5) as L6. rewrite E6 in L6. cbn [snd] in L6.
  cbv zeta. cbn [snd]. lia.
Qed.

Lemma plan_decode_len : forall c, (length (snd (plan_decode c)) <= length c)%nat.
Proof.
  intros c. unfold plan_decode.
  destruct (settings_decode c) as [s c1] eqn:E1.
  pose proof (settings_decode_len c) as L1. rewrite E1 in L1. cbn [snd] in L1.
  destruct (rd8 c1) as [m c2] eqn:E2. pose proof (rd8_len c1) as L2. rewrite E2 in L2. cbn [snd] in L2.
  destruct (rd8 c2) as [bd c3] eqn:E3. pose proof (rd8_len c2) as L3. rewrite E3 in L3. cbn [snd] in L3.
  destruct (steps_of RT_STEPS dflush_of c3) as [dsx c4] eqn:E4.
  pose proof (steps_of_len RT_STEPS dflush_of c3) as L4. rewrite E4 in L4. cbn [snd] in L4.
  destruct (rd8 c4) as [bi c5] eqn:E5. pose proof (rd8_len c4) as L5. rewrite E5 in L5. cbn [snd] in L5.
  destruct (steps_of RT_STEPS iflush_of c5) as [isx c6] eqn:E6.
  pose proof (steps_of_len RT_STEPS iflush_of c5) as L6. rewrite E6 in L6. cbn [snd] in L6.
  cbn [snd]. lia.
Qed.

Lemma rt_fuzz_one_pair (X : list tri) fuel d : rlen d <= 536870912 -> hsumT X + 1073741824 <= PAIR_BUDGET ->
  Z.of_nat (length X) + 20 <= PAIR_NLIVE ->
  rsimP (RX X) (rt_fuzz_one E1 Z1 fuel d) (rt_fuzz_one E2 Z2 fuel d)
        (fun a b s1 mo1 s2 mo2 => a = b /\ RX X s1 mo1 s2 mo2).
Proof.
  intros Hd HXB HXC. unfold rt_fuzz_one. cbn [e_bind e_ret reff_g].
  destruct (plan_decode d) as [pl rest] eqn:EP.
  pose proof (plan_decode_len d) as Lp. rewrite EP in Lp. cbn [snd] in Lp.
  eapply sj_bind with (Q1 := fun _ _ s1 mo1 s2 mo2 => RX X s1 mo1 s2 mo2).
  - destruct (p_file pl).
    + apply mstream_file_pair; [unfold rlen in *; lia| exact HXB| exact HXC].
    + eapply sj_bind; [apply moneshot_pair; [exact HXB| lia]|]. intros [] []. cbv beta.
      apply mstream_mem_pair; [rewrite BUD_eq in *; lia| lia].
  - intros [] []. cbv beta. apply sj_ret. intros; split; [reflexivity| assumption].
Qed.

(** ** 7. target_run and the driver, plain against ASan *)

Local Notation RXso := (RX_so PhiP PhiA HP HA alP' alA LP LA).
Local Notation pdm := (pair_dm PhiP PhiA HP HA alP' alA LP LA).
Local Notation pdf := (pair_df PhiP PhiA HP HA alP' alA LP LA).
Local Notation TO1 := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Target.ops (al_dm alP') (al_df alP') Prog.ps_so Prog.set_so_ps).
Local Notation TO2 := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Target.ops (al_dm alA) (al_df alA) Prog.ps_so Prog.set_so_ps).

(** a read node, with the decoder's own bound on the bytes it delivers *)
Lemma sj_read_len (R : rel St St) (fd b1 b2 c : Z) : 0 <= c -> obs_stable PhiP PhiA R ->
  rsimP R (msys (NRead fd b1 c) (dec_read b1 c)) (msys (NRead fd b2 c) (dec_read b2 c))
        (fun a b s1 mo1 s2 mo2 => a = b /\ (forall bs, a = RdData bs -> Z.of_nat (length bs) <= c) /\ R s1 mo1 s2 mo2).
Proof.
  intros Hc [HO HS].
  apply sj_node; [apply NSo; exact I| apply NSo; exact I|]. intros s1 mo1 s2 mo2 HR P1 P2.
  destruct (HO _ _ _ _ HR) as [Hso Hobs]. split; [| split; [| split]].
  - intros rsp1 mo1' evs Hst.
    destruct (step_read_vm fd b1 b2 c mo1 rsp1 mo1' evs (m_vm mo2) Hst) as [Ev (eff2 & Hst2 & Ed)].
    rewrite <- (obs_eq_with_vm _ _ Hobs) in Hst2.
    exists eff2, (with_vm (m_vm mo2) mo1'). split; [exact Hst2|]. rewrite Ed.
    destruct (dec_read b1 c rsp1) as [a|] eqn:E1; [| exact I]. split; [reflexivity|].
    split; [intros bs ->; exact (proj2 (dec_read_Some b1 c rsp1 (RdData bs) Hc E1))|].
    eapply HS with (n1 := NRead fd b1 c) (n2 := NRead fd b2 c);
      [exact HR| exact I| exact I| exact P1| exact P2| exact Hst| exact Hst2|]. apply obs_eq_vm.
  - intros rsp2 mo2' evs Hst.
    destruct (step_read_vm fd b2 b1 c mo2 rsp2 mo2' evs (m_vm mo1) Hst) as [Ev (eff1 & Hst1 & Ed)].
    rewrite <- (obs_eq_with_vm _ _ (obs_eq_sym _ _ Hobs)) in Hst1.
    exists eff1, (with_vm (m_vm mo1) mo2'). split; [exact Hst1|]. rewrite Ed.
    destruct (dec_read b2 c rsp2) as [a|] eqn:E2; [| exact I]. split; [reflexivity|].
    split; [intros bs ->; exact (proj2 (dec_read_Some b2 c rsp2 (RdData bs) Hc E2))|].
    eapply HS with (n1 := NRead fd b1 c) (n2 := NRead fd b2 c);
      [exact HR| exact I| exact I| exact P1| exact P2| exact Hst1| exact Hst|]. apply obs_eq_sym, obs_eq_vm.
  - intros code mo1' Hx. cbn in Hx. contradiction.
  - intros code mo2' Hx. cbn in Hx. contradiction.
Qed.

(** *** target_run: the payload copy, the calls, their decimal lines *)

Lemma rcalls_pair (X : list tri) fuel d : rlen d <= 536870912 -> hsumT X + 1073741824 <= PAIR_BUDGET ->
  Z.of_nat (length X) + 20 <= PAIR_NLIVE ->
  forall n rc, rsimP (RX X) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Target_rt.run_calls_g TO1 (rt_prog_g alP' cu u2win fuel) d n rc)
                            (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Target_rt.run_calls_g TO2 (rt_prog_g alA cu u2win fuel) d n rc)
                     (fun a b s1 mo1 s2 mo2 => a = b /\ RX X s1 mo1 s2 mo2).
Proof.
  intros Hd HXB HXC n. induction n as [|n IH]; intros rc; cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Target_rt.run_calls_g OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Target.ops OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.ZTarget.ret OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.ZTarget.bind OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.ZTarget.out_stdout].
  - apply ret_eq.
  - eapply sj_bind; [apply (rt_fuzz_one_pair X fuel d Hd HXB HXC)|]. intros a b. cbv beta. apply sj_pure. intros <-.
    eapply sj_bind; [apply (rs_stdout_vprintf PhiP PhiA (RX X) (OSX X) (RXso X))|].
    intros u v. cbv beta. apply sj_pure. intros _. apply IH.
Qed.

Lemma target_run_pair (X : list tri) fuel d cfg : rlen d <= 536870912 -> hsumT X + 1610612736 <= PAIR_BUDGET ->
  Z.of_nat (length X) + 24 <= PAIR_NLIVE ->
  rsimP (RX X) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Target_rt.target_run_g TO1 (rt_prog_g alP' cu u2win fuel) d [cfg])
               (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Target_rt.target_run_g TO2 (rt_prog_g alA cu u2win fuel) d [cfg])
        (fun a b s1 mo1 s2 mo2 => a = b /\ RX X s1 mo1 s2 mo2).
Proof.
  intros Hd HXB HXC. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Target_rt.target_run_g.
  cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Target.ops OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.ZTarget.ret OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.ZTarget.bind OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.ZTarget.lib_malloc OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.ZTarget.lib_free OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Target.lib_free_opt]. cbv zeta.
  change (zlength d) with (rlen d).
  assert (Hd0 : 0 <= rlen d) by (unfold rlen; lia).
  rewrite BUD_eq in HXB.
  destruct (rlen d =? 0) eqn:E0.
  - eapply sj_bind with (Q1 := fun a b s1 mo1 s2 mo2 => a = Some None /\ b = Some None /\ RX X s1 mo1 s2 mo2).
    { apply sj_ret. intros s1 mo1 s2 mo2 HR. split; [reflexivity| split; [reflexivity| exact HR]]. }
    intros a b. cbv beta. apply sj_pure. intros ->. apply sj_pure. intros ->. cbv beta iota.
    eapply sj_bind; [apply (rcalls_pair X fuel d Hd); [rewrite BUD_eq; lia| lia]|].
    intros r r'. cbv beta. apply sj_pure. intros <-.
    eapply sj_bind; [apply ret_eq|]. intros u u'. cbv beta. apply sj_pure. intros _. apply ret_eq.
  - assert (Hp : 1 <= rlen d <= 536870912) by (apply Z.eqb_neq in E0; lia).
    eapply sj_bind with (Q1 := fun a b s1 mo1 s2 mo2 =>
      exists b1 b2, a = Some (Some b1) /\ b = Some (Some b2) /\ RX ((b1, b2, rlen d) :: X) s1 mo1 s2 mo2).
    { eapply sj_bind; [apply pdm; rewrite ?NMAX_eq, ?BUD_eq; lia|]. intros r1 r2. cbv beta.
      apply sj_ex2. intros b1 b2. cbv beta. apply sj_pure. intros ->. apply sj_pure. intros ->. cbv beta iota.
      apply sj_ret. intros s1 mo1 s2 mo2 HR. exists b1, b2. split; [reflexivity|]. split; [reflexivity| exact HR]. }
    intros a b. cbv beta. apply sj_ex2. intros b1 b2. cbv beta.
    apply sj_pure. intros ->. apply sj_pure. intros ->. cbv beta iota.
    eapply sj_bind; [apply (rcalls_pair _ fuel d Hd); [rewrite hsumT_cons, BUD_eq; cbn [snd]; lia| cnt]|].
    intros r r'. cbv beta. apply sj_pure. intros <-.
    eapply sj_bind; [apply pdf|]. intros [] []. cbv beta. apply ret_eq.
Qed.

(** *** the driver's read loop: the buffer doubles from 64 KiB up to 2^29; the content stays within it *)

Definition capok (c : Z) : Prop := exists k, 0 <= k <= 13 /\ c = 65536 * 2 ^ k.

Lemma capok_range : forall c, capok c -> 65536 <= c <= 536870912.
Proof.
  intros c (k & Hk & ->).
  assert (P0 : 0 < 2 ^ k) by (apply Z.pow_pos_nonneg; lia).
  assert (P1 : 2 ^ k <= 2 ^ 13) by (apply Z.pow_le_mono_r; lia).
  change (2 ^ 13) with 8192 in P1. lia.
Qed.

Lemma capok_double : forall c, capok c -> c < 536870912 -> capok (c * 2) /\ c <= 268435456.
Proof.
  intros c (k & Hk & ->) Hc.
  assert (Hk' : k < 13).
  { destruct (Z.lt_ge_cases k 13) as [H|H]; [exact H|].
    assert (k = 13) by lia. subst k. change (2 ^ 13) with 8192 in Hc. lia. }
  split.
  - exists (k + 1). split; [lia|]. rewrite Z.pow_add_r by lia. change (2 ^ 1) with 2. lia.
  - assert (P1 : 2 ^ k <= 2 ^ 12) by (apply Z.pow_le_mono_r; lia). change (2 ^ 12) with 4096 in P1. lia.
Qed.

Definition RI (X : list tri) (st1 st2 : @Driver.rd_st Prog.bptr) : rel St St := fun s1 mo1 s2 mo2 =>
  Driver.rd_cap st1 = Driver.rd_cap st2 /\ Driver.rd_content st1 = Driver.rd_content st2 /\ capok (Driver.rd_cap st1)
  /\ zlength (Driver.rd_content st1) <= Driver.rd_cap st1
  /\ RX ((Driver.rd_buf st1, Driver.rd_buf st2, Driver.rd_cap st1) :: X) s1 mo1 s2 mo2.

Definition RQ (X : list tri) (r1 r2 : @Driver.rd_result Prog.bptr) : rel St St :=
  match r1, r2 with
  | Driver.RdExit, Driver.RdExit => fun s1 mo1 s2 mo2 => exists Y, RX Y s1 mo1 s2 mo2
  | Driver.RdDone b1 c1, Driver.RdDone b2 c2 => fun s1 mo1 s2 mo2 =>
      c1 = c2 /\ exists cap, capok cap /\ zlength c1 <= cap /\ RX ((b1, b2, cap) :: X) s1 mo1 s2 mo2
  | _, _ => fun _ _ _ _ => False
  end.

Lemma rloop_body_pair (X : list tri) stP stA fd path : hsumT X + 1073741824 <= PAIR_BUDGET ->
  Z.of_nat (length X) + 2 <= PAIR_NLIVE ->
  forall st1 st2, rsimP (RI X st1 st2)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.read_loop_body OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.io (al_dm alP') (al_df alP') stP fd path st1)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.read_loop_body OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.io (al_dm alA) (al_df alA) stA fd path st2)
    (fun r r' s1 mo1 s2 mo2 => match r, r' with
                               | inl x', inl y' => RI X x' y' s1 mo1 s2 mo2
                               | inr a, inr b => RQ X a b s1 mo1 s2 mo2
                               | _, _ => False
                               end).
Proof.
  intros HXB HXC [b1 c1 t1] [b2 c2 t2]. unfold RI. cbn [Driver.rd_cap Driver.rd_content Driver.rd_buf].
  apply sj_pure. intros <-. apply sj_pure. intros <-. apply sj_pure. intros Hk. apply sj_pure. intros Hlen.
  pose proof (capok_range _ Hk) as Hc. rewrite BUD_eq in HXB.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.read_loop_body. cbn [Driver.rd_cap Driver.rd_content Driver.rd_buf]. cbv zeta.
  eapply sj_bind with (Q1 := fun g1 g2 s1 mo1 s2 mo2 =>
     match g1, g2 with
     | None, None => exists Y, RX Y s1 mo1 s2 mo2
     | Some x, Some y => Driver.rd_content x = t1 /\ RI X x y s1 mo1 s2 mo2
     | _, _ => False
     end).
  { destruct (zlength t1 =? c1) eqn:Ecap.
    - destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.MAX_INPUT <=? c1) eqn:Emax.
      + eapply sj_bind; [apply (rs_io_diag PhiP PhiA _ (OSX _))|].
        intros u v. cbv beta. apply sj_pure. intros _.
        apply sj_ret. intros s1 mo1 s2 mo2 HR. cbv beta iota. eexists; exact HR.
      + unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.MAX_INPUT in Emax. apply Z.leb_gt in Emax.
        (*          the v6 driver's MAX_INPUT is below capok_double's bound *)
        destruct (capok_double _ Hk ltac:(lia)) as [Hk2 Hc2].
        eapply sj_bind; [apply pdm; [rewrite ?NMAX_eq, ?BUD_eq, ?hsumT_cons; cbn [snd]; lia
                                       | rewrite ?NMAX_eq, ?BUD_eq, ?hsumT_cons; cbn [snd]; lia| cnt]|].
        intros r1 r2. cbv beta. apply sj_ex2. intros n1 n2. cbv beta.
        apply sj_pure. intros ->. apply sj_pure. intros ->. cbv beta iota.
        apply (rx_perm_pre ((b1, b2, c1) :: (n1, n2, c1 * 2) :: X)); [apply perm_swap|].
        eapply sj_bind; [apply pdf|]. intros [] []. cbv beta.
        apply sj_ret. intros s1 mo1 s2 mo2 HR. cbv beta iota. unfold RI.
        cbn [Driver.rd_cap Driver.rd_content Driver.rd_buf].
        split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact Hk2|]. split; [lia| exact HR].
    - apply sj_ret. intros s1 mo1 s2 mo2 HR. cbv beta iota. unfold RI.
      cbn [Driver.rd_cap Driver.rd_content Driver.rd_buf].
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact Hk|]. split; [exact Hlen| exact HR]. }
  intros g1 g2. destruct g1 as [[nb1 cp1 ct1]|], g2 as [[nb2 cp2 ct2]|]; cbv beta iota; try apply sj_false.
  - cbn [Driver.rd_content]. apply sj_pure. intros ->.
    unfold RI. cbn [Driver.rd_cap Driver.rd_content Driver.rd_buf].
    apply sj_pure. intros <-. apply sj_pure. intros <-. apply sj_pure. intros Hk1. apply sj_pure. intros Hl1.
    pose proof (capok_range _ Hk1) as Hc1.
    eapply sj_bind; [apply sj_get|]. intros sa sb. cbv beta.
    eapply sj_pre with (R := RX ((nb1, nb2, cp1) :: X)); [| intros s1 mo1 s2 mo2 (_ & _ & HR); exact HR].
    eapply sj_bind; [apply sj_read_len; [lia| apply OSX]|].
    intros a b. cbv beta. apply sj_pure. intros <-. apply sj_pure. intros Hbs.
    destruct a as [e|bs].
    + eapply sj_bind; [apply (rs_io_diag PhiP PhiA _ (OSX _))|].
      intros u v. cbv beta. apply sj_pure. intros _.
      apply sj_ret. intros s1 mo1 s2 mo2 HR. cbv beta iota. cbn [RQ]. eexists; exact HR.
    + destruct (length bs =? 0)%nat.
      * apply sj_ret. intros s1 mo1 s2 mo2 HR. cbv beta iota. cbn [RQ].
        split; [reflexivity|]. exists cp1. split; [exact Hk1|]. split; [exact Hl1| exact HR].
      * apply sj_ret. intros s1 mo1 s2 mo2 HR. cbv beta iota. unfold RI.
        cbn [Driver.rd_cap Driver.rd_content Driver.rd_buf].
        split; [reflexivity|]. split; [reflexivity|]. split; [exact Hk1|]. split; [| exact HR].
        specialize (Hbs bs eq_refl). unfold zlength, Driver.u8s_of_bytes in *. rewrite length_app, length_map. lia.
  - apply sj_ret. intros s1 mo1 s2 mo2 HR. cbv beta iota. cbn [RQ]. exact HR.
Qed.

Lemma read_all_pair (X : list tri) stP stA path : hsumT X + 1073741824 <= PAIR_BUDGET ->
  Z.of_nat (length X) + 2 <= PAIR_NLIVE ->
  rsimP (RX X) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.read_all OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.io (al_dm alP') (al_df alP') stP path)
               (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.read_all OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.io (al_dm alA) (al_df alA) stA path) (RQ X).
Proof.
  intros HXB HXC. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.read_all.
  eapply sj_bind; [apply (sj_same_obs PhiP PhiA); [apply OSX| exact I]|].
  intros r r'. cbv beta. apply sj_pure. intros <-.
  destruct r as [e|fd].
  - eapply sj_bind; [apply (rs_io_diag PhiP PhiA _ (OSX _))|].
    intros u v. cbv beta. apply sj_pure. intros _.
    apply sj_ret. intros s1 mo1 s2 mo2 HR. cbn [RQ]. exists X. exact HR.
  - eapply sj_bind; [apply pdm; rewrite ?NMAX_eq, ?BUD_eq in *; lia|].
    intros r1 r2. cbv beta. apply sj_ex2. intros b1 b2. cbv beta.
    apply sj_pure. intros ->. apply sj_pure. intros ->. cbv beta iota.
    eapply sj_bind.
    { eapply sj_pre;
        [ apply (sj_loop (RI X) (RQ X)); apply rloop_body_pair;
          [exact HXB| exact HXC] |].
      intros s1 mo1 s2 mo2 HR. unfold RI. cbn [Driver.rd_cap Driver.rd_content Driver.rd_buf].
      split; [reflexivity|]. split; [reflexivity|]. split; [exists 0; split; [lia| reflexivity]|].
      split; [unfold zlength; cbn [length]; lia| exact HR]. }
    intros r1 r2. destruct r1 as [|q1 t1], r2 as [|q2 t2]; cbn [RQ]; try apply sj_false.
    + apply sj_ret. intros; assumption.
    + apply sj_pure. intros <-. apply sj_exI. intros cap. cbv beta.
      apply sj_pure. intros Hk. apply sj_pure. intros Hl.
      eapply sj_bind; [apply (sj_same_obs PhiP PhiA); [apply OSX| exact I]|].
      intros u v. cbv beta. apply sj_pure. intros _.
      apply sj_ret. intros s1 mo1 s2 mo2 HR. cbn [RQ]. split; [reflexivity|].
      exists cap. split; [exact Hk|]. split; [exact Hl| exact HR].
Qed.

(** *** main: argv, the read, the header, the run, the free *)

Lemma main_pair stP stA fuel argv :
  rsimP (fun s1 mo1 s2 mo2 => HP [] s1 mo1 /\ HA [] s2 mo2 /\ OBS s1 mo1 s2 mo2)
        (rt_main_g alP' cu u2win stP fuel argv) (rt_main_g alA cu u2win stA fuel argv)
        (fun c1 c2 s1 mo1 s2 mo2 => c1 = c2 /\ OBS s1 mo1 s2 mo2).
Proof.
  eapply sj_pre with (R := RX []); [| intros s1 mo1 s2 mo2 H; exact H].
  unfold rt_main_g, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.main_model.
  destruct (negb (Z.of_nat (length argv) =? 2)).
  - eapply sj_bind; [apply (rs_io_diag PhiP PhiA _ (OSX _))|].
    intros u v. cbv beta. apply sj_pure. intros _.
    apply sj_ret. intros s1 mo1 s2 mo2 (_ & _ & HO). split; [reflexivity| exact HO].
  - eapply sj_bind; [apply read_all_pair; [rewrite BUD_eq; change (hsumT []) with 0; lia
                                             | cbn [length]; unfold PAIR_NLIVE; lia]|].
    intros r1 r2. destruct r1 as [|q1 t1], r2 as [|q2 t2]; cbn [RQ]; try apply sj_false.
    + apply sj_ret. intros s1 mo1 s2 mo2 [Y (_ & _ & HO)]. split; [reflexivity| exact HO].
    + apply sj_pure. intros <-. apply sj_exI. intros cap. cbv beta.
      apply sj_pure. intros Hk. apply sj_pure. intros Hl.
      pose proof (capok_range _ Hk) as Hc. cbv zeta.
      match goal with |- context [if zlength t1 <? ?b then _ else _] => destruct (zlength t1 <? b) eqn:Eh end.
      * eapply sj_bind; [apply (rs_io_diag PhiP PhiA _ (OSX _))|].
        intros u v. cbv beta. apply sj_pure. intros _.
        eapply sj_bind; [apply pdf|]. intros [] []. cbv beta.
        apply sj_ret. intros s1 mo1 s2 mo2 (_ & _ & HO). split; [reflexivity| exact HO].
      * match goal with |- context [if zlength t1 <? ?b then _ else _] => destruct (zlength t1 <? b) eqn:Ec end.
        -- eapply sj_bind; [apply (rs_io_diag PhiP PhiA _ (OSX _))|].
           intros u v. cbv beta. apply sj_pure. intros _.
           eapply sj_bind; [apply pdf|]. intros [] []. cbv beta.
           apply sj_ret. intros s1 mo1 s2 mo2 (_ & _ & HO). split; [reflexivity| exact HO].
        -- eapply sj_bind; [apply ret_eq|]. intros u v. cbv beta. apply sj_pure. intros _.
           eapply sj_bind.
           { apply target_run_pair.
             - match goal with |- rlen (skipn ?n t1) <= _ => pose proof (skipn_len_le n t1) as Ls end.
               unfold rlen, zlength in *. lia.
             - rewrite hsumT_cons, BUD_eq. cbn [snd]. change (hsumT []) with 0. lia.
             - cbn [length]. unfold PAIR_NLIVE. lia. }
           intros st st'. cbv beta. apply sj_pure. intros <-.
           eapply sj_bind with (Q1 := fun a b s1 mo1 s2 mo2 => a = b /\ RX [(q1, q2, cap)] s1 mo1 s2 mo2).
           { match goal with |- context [if Z.testbit ?w 15 then _ else _] => destruct (Z.testbit w 15) end.
             - eapply sj_bind; [apply ret_eq|]. intros n n'. cbv beta. apply sj_pure. intros <-. apply ret_eq.
             - apply ret_eq. }
           intros a b. cbv beta. apply sj_pure. intros <-.
           eapply sj_bind; [apply pdf|]. intros [] []. cbv beta.
           apply sj_ret. intros s1 mo1 s2 mo2 (_ & _ & HO). split; [reflexivity| exact HO].
Qed.

End Lock.

(** ** 8. THE TOP: the whole program keeps sinv at nstep_rt *)

Section Top.
Context {CE__ : Ceiling}.
Local Notation St := Prog.PState.

Lemma OBS_obs_stable : forall PhiP PhiA : node -> Model -> Prop, obs_stable PhiP PhiA OBS.
Proof.
  intros PhiP PhiA. split.
  - intros s1 mo1 s2 mo2 H. exact H.
  - intros s1 mo1 s2 mo2 n1 n2 rsp1 rsp2 mo1' mo2' evs1 evs2 [Hso _] _ _ _ _ _ _ Hobs. split; [exact Hso| exact Hobs].
Qed.

Lemma OBS_so : forall so (s1 : St) mo1 (s2 : St) mo2, OBS s1 mo1 s2 mo2 ->
  OBS (Prog.set_so_ps so s1) mo1 (Prog.set_so_ps so s2) mo2.
Proof. intros so s1 mo1 s2 mo2 [_ Hobs]. split; [reflexivity| exact Hobs]. Qed.

(** the whole program against itself (one law-abiding allocator on both sides), from two empty-heap states *)
Lemma rt_whole_SJ_rt : forall (PhiA : node -> Model -> Prop) (HA : list (Prog.bptr * Z) -> St -> Model -> Prop)
    (alA : rt_alloc), alloc_laws_rt PhiA HA alA ->
  forall cu u2win (stage : Z) (fuel : nat) (argv : list (list Z)),
    SJ nstep_rt nstep_rt nexit nexit PhiA PhiA silentJ
       (fun s1 mo1 s2 mo2 => HA [] s1 mo1 /\ HA [] s2 mo2 /\ OBS s1 mo1 s2 mo2)
       (rt_whole_g alA cu u2win stage fuel argv) (rt_whole_g alA cu u2win stage fuel argv)
       (fun (_ _ : Empty_set) _ _ _ _ => True).
Proof.
  intros PhiA HA alA LA cu u2win stage fuel argv. unfold rt_whole_g.
  eapply (SJ_bind nstep_rt nstep_rt nexit nexit PhiA PhiA silentJ).
  - eapply (main_pair PhiA PhiA HA HA alA alA LA LA).
  - intros c c'. cbv beta. apply (SJ_pure nstep_rt nstep_rt nexit nexit PhiA PhiA silentJ). intros <-.
    apply rs_exit_model; [apply OBS_obs_stable| apply OBS_so].
Qed.

Theorem rt_sinv_rt_sec : forall (PhiA : node -> Model -> Prop) (HA : list (Prog.bptr * Z) -> St -> Model -> Prop)
    (alA : rt_alloc), alloc_laws_rt PhiA HA alA ->
  forall cu u2win (stage : Z) (fuel : nat) (argv : list (list Z)) (s : St) (mo : Model),
    HA [] s mo ->
    tglob nstep_rt PhiA (rt_whole_g alA cu u2win stage fuel argv s) mo ->
    (forall tr, ~ tstuck nstep_rt (rt_whole_g alA cu u2win stage fuel argv s) mo tr) ->
    ImplJA.sinv nstep_rt nexit silentJ (rt_whole_g alA cu u2win stage fuel argv s) mo
      (ImplJA.kexc (fun (_ : Empty_set) (_ : St) (_ : Model) => ShapeAlg.t_nil)).
Proof.
  intros PhiA HA alA LA cu u2win stage fuel argv s mo H0 G PF.
  assert (K1 : KOK nstep_rt (rt_whole_g alA cu u2win stage fuel argv s) mo
                   (fun (_ : Empty_set) (_ : St) (_ : Model) => ShapeAlg.t_nil)).
  { intros tr a. destruct a. }
  refine (proj1 (SJ_sinv1 nstep_rt nstep_rt nexit nexit PhiA PhiA silentJ _ _ _ _ s mo s mo _ _
                   (rt_whole_SJ_rt PhiA HA alA LA cu u2win stage fuel argv)
                   (conj H0 (conj H0 (conj eq_refl (obs_eq_refl mo)))) G G PF PF K1 K1 _)).
  intros tr1 a. destruct a.
Qed.
End Top.
End SinvDrv.

(** THE TOP, with J's silent instance's three facts as premises *)
Theorem rt_sinv_rt {CE__ : Ceiling} : forall (silentJ : node -> Prop),
  (forall n, obs_node n -> ~ silentJ n) -> (forall c, ~ silentJ (NExit c)) ->
  (forall n mo1 rsp mo2 evs, silentJ n -> nstep_rt n mo1 rsp mo2 evs -> evs = []) ->
  forall (PhiA : node -> Model -> Prop) (HA : list (Prog.bptr * Z) -> Prog.PState -> Model -> Prop) (alA : rt_alloc),
    alloc_laws_rt PhiA HA alA ->
  forall cu u2win (stage : Z) (fuel : nat) (argv : list (list Z)) (s : Prog.PState) (mo : Model),
    HA [] s mo ->
    tglob nstep_rt PhiA (rt_whole_g alA cu u2win stage fuel argv s) mo ->
    (forall tr, ~ tstuck nstep_rt (rt_whole_g alA cu u2win stage fuel argv s) mo tr) ->
    ImplJA.sinv nstep_rt nexit silentJ (rt_whole_g alA cu u2win stage fuel argv s) mo
      (ImplJA.kexc (fun (_ : Empty_set) (_ : Prog.PState) (_ : Model) => ShapeAlg.t_nil)).
Proof. intros silentJ NSo NSx NSe. eapply rt_sinv_rt_sec; eassumption. Qed.
