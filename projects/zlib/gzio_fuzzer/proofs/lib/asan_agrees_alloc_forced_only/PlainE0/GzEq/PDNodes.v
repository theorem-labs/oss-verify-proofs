(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/Spec/ProgDetNodes.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 146 of its 256 lines of code are new or changed and 199 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: made from lib/ubsan_agrees_alloc_forced_only/PlainE0/GzEq/PDNodes.v of this fuzz target, with its module paths changed; 5 of its 255 lines of code are new or changed and 6 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem ITree Nodes Decode.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import FO.FOCore.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Monad Stdio Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzH.GzioNodesFO PlainE0.GzH.GzioNodesMF.  (* E0's, as PDW's wrest *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import PlainE0.GzEq.GzCanon PlainE0.GzEq.PDW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_PDNodes () := KReplay.lz_vm "##D:I99OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Nodes4node00I4ELinuxProcessSemantics?!s<25State5Model00C!t[mITree4respI47Corelib4Init9Datatypes4list!tyTevent00C:!tyg7PlainE04GzEq7PD!va$:no_enomemGC!wdr5nstep!u2~6ans_ok!w:,7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3K!{ex1K!z215Logic4True01!tAy2!s}y!v?z4!s}y5!s}y6!s}y7!s}y8!s}y9I!{:72eq00C56Stdlib6ZArith6BinInt1Z4land!#4rh4Spec4Prog;MAP_FIXED_Z!#3,=Z!|x{:!s}y;!s}y<!s}y=!s}y>!s}y?!#>B<bool00!tEy@!s}yA!s}yB".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(** The source's no-ENOMEM fact at a node. *)
Definition no_enomemG (n : node) (mo : Model) : Prop :=
  match n with
  | NMmap _ _ _ flags => Z.land flags MAP_FIXED_Z = 0%Z ->
      forall rsp mo' evs, nstep n mo rsp mo' evs -> errno_of (eff_ret rsp) = None
  | NMprotect _ _ _ => forall rsp mo' evs, nstep n mo rsp mo' evs -> errno_of (eff_ret rsp) = None
  | _ => True
  end.

Notation PnG := (Pn no_enomemG).
Notation stepG := (stepW no_enomemG).

Definition ans_ok (n : node) (rsp : resp) : Prop :=
  match n with
  | NMmap _ _ _ flags => Z.land flags MAP_FIXED_Z = 0%Z -> errno_of (eff_ret rsp) = None
  | NMprotect _ _ _ => errno_of (eff_ret rsp) = None
  | _ => True
  end.

Lemma ans_ok_of_no_enomem : forall n mo rsp mo' evs, no_enomemG n mo -> nstep n mo rsp mo' evs -> ans_ok n rsp.
Proof.
  ltac2:(KReplay.run1z (kr_t_PDNodes ()) [] "##A@p%1p'2g0000S10g001GS11g002=Q!s-$3RS12g0042O1g004hS13f4f3O2g006NS14f5f4f3f2f1O5Q10Q13f0f6O2Q14f1f7f6f5f4O5g007dS15f2f7O2i203HstpB1120i212Hn!s2$1f6g009FS16Q12Q!tI$9dg00:Gg00:eS17Q!s%$g00;JO1!s$,S18O1Q13g00;oS19f1f0O2f9!tW$Q19!to$2f:f9f8f7!t^$=FS1:Q15Q19f3f2O2f:O2epB0120!s+$1i224bufs!s4$2i232fd!s2$3!t,%Q18!tA%=bS1;f0O1f7!t?&;f1O1f8!uw%O5Q!t8&;f2O1f8!t6444path!s4$4f0O1Q16!s%'3g00?9S1<f2!tD$3f;!t2&<!w>&3f<f;f:f9!t6,<!w[%O3f<!t:455count!s5$5i263buf!s3$6!uR&!t6&!tL+@PS1=!uT0=!uT9=!uT8!s|&!uL-3g00AgS1>!wl2>!wl3!t#'>!wg<73req!s3$7!w`13g00C>S1?f5!t+&?!zJ%f3!s~,?f6!sx2!tn+DUS1@!uk0@!uk9@!xA:84cod!s:%8!us+3g00ElS1A!t$0A!t$9A!vm=7!y;2!t%&GCS1Bf!x0'4f=!t/&B!}Z+4f>f=f<f;!{i$HZQ16g00I4f2g00IR!~6$JnO3f2f0f?!sS$1O5i292H!y;%9!ti$B!~U'O4f>!uq4:5flag!|E%:i2;4pro!z-%;i2<3len!s3$<i2=4addr!s4$=!u-,!uI/KLS1C!y>2C!y>;C!y>:!t=%!t5&!y7&!vW0LcS1D!|o4D!|o5f1!s2&!tu$5Q1D!|x<!ug%!tI0!|h+8!tH+N:S1E!uV2E!uV;E!{n<>2fl!s2$>!s+$4!u\-!#4R%OQS1F!t72F!t7;F!t7<?2b!xG%?!s+$3!vm8PhS1G!vm4G!#4^<G!#4^=@6whenc!s<%@i2A3of!zJ%A!tQ&!#4_2R?S1H!|p0H!|p9H!#4_C8g00SV!s}%T6S1I!v`2I!v`;I!v`<B5rmdi!{[%B!wt13g00UMS1J!#4c'J!#4c4J!#4c8!ur&VdS1K!ts2K!ts;K!ts<C1!}Z%C!v'&!sw$n0112C000B20123122101243!s3%612510123!sC&70010128101274012=12<12;12:2!s4&3!s<,2012412>!sc&?!s{&A12@!s{+412B00!sH&!~s&!u,1D3ev!z]%Di2E3mo'!s3$Ei2F3rsp!s3$Fi2G2mo!s2$G!u[%o").
Qed.

Lemma stepG_ans_ok : forall n mo w rsp mo' evs, stepG n mo w rsp mo' evs -> ans_ok n rsp.
Proof. intros n mo w rsp mo' evs ((_ & Hn & _) & Hst & _). eapply ans_ok_of_no_enomem; eassumption. Qed.

(** lps's model invariant and halting flag along a tree that is safe at [nsafe] and [no_enomemG]. *)
Lemma tsafe_PnG : forall {R} (t : itree node R) mo,
  tsafe nstep nsafe t mo -> tsafe nstep no_enomemG t mo -> minv mo -> m_halted mo = None -> tsafe nstep PnG t mo.
Proof.
  intros R t. induction t as [r0|n k IH|k IH]; intros mo H1 H2 Hmi Hh; cbn in *; [exact I| |].
  - destruct H1 as [Hs1 Hk1]. destruct H2 as [Hs2 Hk2].
    split; [split; [exact Hs1| split; [exact Hs2| split; assumption]]|].
    intros rsp mo' evs Hst. destruct (minv_preserved n mo rsp mo' evs Hmi Hh Hs1 Hst) as [Hh' Hmi'].
    apply IH; eauto.
  - intros bs. apply IH; auto.
Qed.

(* ------------------------------------------------------------------------- *)
(* Nodes that read no bit                                                    *)
(* ------------------------------------------------------------------------- *)

Lemma plain_refusable : forall n mo, file_nodeb n = false -> fs_refusable n mo = false.
Proof.
  intros n mo H. destruct (fs_refusable n mo) eqn:E; [|reflexivity].
  rewrite (refusable_file n mo E) in H. discriminate H.
Qed.

Lemma wrest_plain : forall n mo w, file_nodeb n = false -> wrest n mo w = w.
Proof. intros n mo w H. unfold wrest. rewrite (plain_refusable n mo H). reflexivity. Qed.

Definition is_mm (n : node) : Prop :=
  match n with NBrk _ | NMmap _ _ _ _ | NMunmap _ _ | NMprotect _ _ _ => True | _ => False end.

Lemma errno_of_efferr : forall e, 1 <= e <= 4095 -> errno_of (eff_ret (efferr e)) = Some e.
Proof. intros e He. unfold efferr, eff0. cbn [eff_ret]. apply errno_of_errno_ret. exact He. Qed.

(* ------------------------------------------------------------------------- *)
(* The Hoare rules for one node                                              *)
(* ------------------------------------------------------------------------- *)

Lemma msysW_node {St A} X n (dec : resp -> option A) (P : assnW (St:=St)) (Q : A -> assnW) :
  match n with NExit _ => False | _ => True end ->
  (forall s mo w tr rsp mo' evs a, P s mo w tr -> stepG n mo w rsp mo' evs -> dec rsp = Some a ->
     Q a s mo' (wrest n mo w) (tr ++ evs)) ->
  mspecW no_enomemG X P (msys n dec) Q.
Proof.
  intros Hn Hk. apply mspecW_sys. intros s mo w tr HP. split.
  - intros code mo' Hex. destruct n; try contradiction; destruct Hex.
  - intros rsp mo' evs a Hst Hd. exact (Hk s mo w tr rsp mo' evs a HP Hst Hd).
Qed.

(** The same at a node that reads no bit: the word goes on unchanged. *)
Lemma msysW_plain {St A} X n (dec : resp -> option A) (P : assnW (St:=St)) (Q : A -> assnW) :
  match n with NExit _ => False | _ => True end -> file_nodeb n = false ->
  (forall s mo w tr rsp mo' evs a, P s mo w tr -> stepG n mo w rsp mo' evs -> dec rsp = Some a ->
     Q a s mo' w (tr ++ evs)) ->
  mspecW no_enomemG X P (msys n dec) Q.
Proof.
  intros Hn Hf Hk. apply msysW_node; [exact Hn|].
  intros s mo w tr rsp mo' evs a HP Hst Hd. rewrite (wrest_plain n mo w Hf). exact (Hk s mo w tr rsp mo' evs a HP Hst Hd).
Qed.

Lemma msysW_exit {St A} X c (P : assnW (St:=St)) (Q : A -> assnW) :
  (forall s mo w tr, P s mo w tr -> X (tr ++ [ExitEv (exit_code c) (m_fs mo)])) ->
  mspecW no_enomemG X P (msys (NExit c) (fun _ => @None A)) Q.
Proof.
  intros H. apply mspecW_sys. intros s mo w tr HP. split.
  - intros code mo' (-> & ->). rewrite m_fs_with_halted. exact (H s mo w tr HP).
  - intros rsp mo' evs a _ Hd. discriminate Hd.
Qed.

(* ------------------------------------------------------------------------- *)
(* What a step does                                                          *)
(* ------------------------------------------------------------------------- *)

Lemma stepG_mm : forall n mo w rsp mo' evs, is_mm n -> stepG n mo w rsp mo' evs ->
  evs = [] /\ m_fds mo' = m_fds mo /\ m_fs mo' = m_fs mo /\ ans_ok n rsp.
Proof.
  intros n mo w rsp mo' evs Hn Hst. pose proof (stepG_ans_ok _ _ _ _ _ _ Hst) as Hok.
  destruct Hst as ((Hs & _) & Hst & _).
  assert (Hn' : match n with NBrk _ | NMunmap _ _ | NMprotect _ _ _ => True
             | NMmap _ _ _ flags => mmap_noreserve_b (Z_to_bv 64 flags) = false | _ => False end).
  { destruct n; try exact I; try contradiction. cbn [nsafe] in Hs. eapply mmap_safe_noreserve. exact (proj1 Hs). }
  destruct (nstep_mm_vm_only n mo rsp mo' evs Hn' Hst) as ((Hfd & Hfs & _) & -> & _). auto.
Qed.

Lemma concat_to_bytes : forall iovs, concat (map to_bytes iovs) = to_bytes (concat iovs).
Proof. intros. unfold to_bytes. rewrite concat_map. reflexivity. Qed.

Lemma evw_to_bytes : forall fd l, map (WriteEv (Z_to_bv 64 fd)) (to_bytes l) = evw fd l.
Proof. intros. unfold to_bytes, evw. rewrite map_map. reflexivity. Qed.

Lemma length_concat_to_bytes : forall iovs, length (concat (map to_bytes iovs)) = length (concat iovs).
Proof. intros. rewrite concat_to_bytes. unfold to_bytes. apply length_map. Qed.

Lemma stepG_writev : forall fd iovs mo w rsp mo' evs k,
  zlength (concat iovs) < 2^64 ->
  stepG (NWritev fd (map to_bytes iovs)) mo w rsp mo' evs -> dec_writev (iov_total iovs) rsp = Some k ->
  mo' = mo /\ ((iov_total iovs = 0 /\ k = 0) \/ (1 <= k <= iov_total iovs))
  /\ evs = evw fd (firstn (Z.to_nat k) (concat iovs)).
Proof.
  intros fd iovs mo w rsp mo' evs k Hl (_ & Hst & _) Hd.
  assert (Hl' : Z.of_nat (length (concat (map to_bytes iovs))) < 2^64).
  { rewrite length_concat_to_bytes. exact Hl. }
  destruct (nstep_dec_writev fd _ mo rsp mo' evs Hl' Hst) as (-> & k0 & Hd0 & Hk0 & Hz & ->).
  rewrite length_concat_to_bytes in Hd0. change (Z.of_nat (length (concat iovs))) with (iov_total iovs) in Hd0.
  rewrite Hd in Hd0. injection Hd0 as ->. split; [reflexivity|].
  rewrite length_concat_to_bytes in Hk0.
  split.
  - unfold iov_total, zlength in *. destruct (Nat.eq_dec k0 0) as [->|NE].
    + left. split; [|reflexivity]. destruct Hz as [Hz _]. specialize (Hz eq_refl).
      rewrite concat_to_bytes in Hz. unfold to_bytes in Hz. apply map_eq_nil in Hz. rewrite Hz. reflexivity.
    + right. lia.
  - rewrite Nat2Z.id. rewrite concat_to_bytes. unfold to_bytes at 1. rewrite firstn_map. apply evw_to_bytes.
Qed.

Lemma stepG_ioctl : forall fd req mo w rsp mo' evs a,
  stepG (NIoctl fd req) mo w rsp mo' evs -> dec_ioctl rsp = Some a -> a = SErr ENOTTY /\ mo' = mo /\ evs = [].
Proof.
  intros fd req mo w rsp mo' evs a (_ & Hst & _) Hd.
  destruct (nstep_dec_ioctl fd req mo rsp mo' evs Hst) as (Hd' & -> & ->). rewrite Hd in Hd'. injection Hd' as ->. auto.
Qed.

Lemma stepG_set_tid : forall mo w rsp mo' evs,
  stepG NSetTid mo w rsp mo' evs -> evs = [] /\ m_fds mo' = m_fds mo /\ m_fs mo' = m_fs mo.
Proof.
  intros mo w rsp mo' evs (_ & (-> & t & _ & H) & _). split; [reflexivity|].
  destruct (m_tid mo); destruct H as [_ ->]; [auto|]. rewrite m_fds_with_tid, m_fs_with_tid. auto.
Qed.


(** The close of a descriptor that is open: the fd table loses it. *)
Lemma stepG_close_open : forall fd mo w rsp mo' evs,
  fd_lookup (m_fds mo) (Z_to_bv 64 fd) <> None ->
  stepG (NClose fd) mo w rsp mo' evs -> evs = [] /\ mo' = with_fds (fd_remove (m_fds mo) (Z_to_bv 64 fd)) mo.
Proof.
  intros fd mo w rsp mo' evs Hlk (_ & (-> & _ & H) & _). split; [reflexivity|].
  destruct (fd_lookup _ _); [destruct H as [_ ->]; reflexivity| contradiction].
Qed.

Lemma stepG_read_file : forall fd buf cnt mo w rsp mo' evs a p off data,
  0 <= cnt < 2^64 ->
  fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some (FdFile p off) -> fs_lookup (m_fs mo) p = Some data ->
  rw_pos_einvalb off cnt = false ->   (* 1.4 / R1 (the rw lps): the read's EINVAL branch is off; PDDriver passes it *)
  stepG (NRead fd buf cnt) mo w rsp mo' evs -> dec_read buf cnt rsp = Some a ->
  evs = [] /\ a = RdData (file_read data off (Z_to_bv 64 cnt))
  /\ mo' = with_fds (fd_insert (m_fds mo) (Z_to_bv 64 fd) (FdFile p (off + len_word (file_read data off (Z_to_bv 64 cnt)))%bv)) mo.
Proof.
  intros fd buf cnt mo w rsp mo' evs a p off data Hc Hlk Hfs Hpos (_ & Hst & _) Hd.
  destruct (nstep_dec_read fd buf cnt mo rsp mo' evs Hc Hst) as (-> & a' & Hd' & Ha). rewrite Hd in Hd'. injection Hd' as <-.
  split; [reflexivity|]. destruct a as [e|bs].
  - destruct Ha as (_ & [(_ & H)|[(_ & H)|[(_ & p' & off' & [H|H])|(_ & p' & off' & H & Hb)]]]); congruence.
  - destruct Ha as (p' & off' & data' & Hlk' & Hfs' & -> & ->). rewrite Hlk in Hlk'. injection Hlk' as <- <-.
    rewrite Hfs in Hfs'. injection Hfs' as <-. auto.
Qed.

Lemma stepG_read_dir : forall fd buf cnt mo w rsp mo' evs a,
  0 <= cnt < 2^64 -> fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some FdDir ->
  stepG (NRead fd buf cnt) mo w rsp mo' evs -> dec_read buf cnt rsp = Some a ->
  evs = [] /\ mo' = mo /\ exists e, a = RdErr e.
Proof.
  intros fd buf cnt mo w rsp mo' evs a Hc Hlk (_ & Hst & _) Hd.
  destruct (nstep_dec_read fd buf cnt mo rsp mo' evs Hc Hst) as (-> & a' & Hd' & Ha). rewrite Hd in Hd'. injection Hd' as <-.
  split; [reflexivity|]. destruct a as [e|bs].
  - destruct Ha as (-> & _). split; [reflexivity| eauto].
  - destruct Ha as (p' & off' & data' & Hlk' & _). congruence.
Qed.

(* ------------------------------------------------------------------------- *)
(* The driver's open                                                         *)
(* ------------------------------------------------------------------------- *)

(** The source's [openable_b]: the read open of [p] finds a file or ".". *)
Definition openable_b (p : list byte) (fs : Fs) : bool :=
  if (path_max <=? length p)%nat then false
  else match p with
       | [] => false
       | _ :: _ => if path_eqb p dot_path then true
                   else match fs_lookup fs p with None => false | Some _ => true end
       end.

Lemma refusable_open : forall p mo, fs_refusable (NOpen p) mo = fd_freeb mo && openable_b p (m_fs mo).
Proof.
  intros p mo. cbn [fs_refusable]. unfold openable_b.
  destruct (path_max <=? length p)%nat; cbn [negb]; [rewrite !andb_false_r; reflexivity|].
  rewrite andb_true_r. destruct p as [|c p']; [reflexivity|].
  destruct (path_eqb (c :: p') dot_path); [reflexivity|]. cbn [orb]. reflexivity.
Qed.

Lemma nstep_open_success : forall p mo rsp mo' evs,
  nstep (NOpen p) mo rsp mo' evs -> errno_of (eff_ret rsp) = None ->
  openable_b p (m_fs mo) = true /\ rsp = eff0 (alloc_fd (m_fds mo))
  /\ mo' = with_fds (fd_insert (m_fds mo) (alloc_fd (m_fds mo)) (if path_eqb p dot_path then FdDir else FdFile p (Z_to_bv 64 0))) mo.
Proof.
  intros p mo rsp mo' evs [_ Hst] Hne.
  assert (Herr : forall e, 1 <= e <= 4095 -> rsp = efferr e -> False).
  { intros e He ->. rewrite errno_of_efferr in Hne by exact He. discriminate. }
  assert (Hres : forall ent, open_result mo ent rsp mo' ->
            rsp = eff0 (alloc_fd (m_fds mo)) /\ mo' = with_fds (fd_insert (m_fds mo) (alloc_fd (m_fds mo)) ent) mo).
  { intros ent [(e & HIn & -> & _)|(_ & -> & ->)]; [|auto]. exfalso. apply (Herr e); [apply openat_errnos_range; exact HIn| reflexivity]. }
  unfold openable_b. destruct (path_max <=? length p)%nat.
  { exfalso. destruct Hst as [He _]. apply (Herr ENAMETOOLONG); [unfold ENAMETOOLONG; lia| exact He]. }
  destruct p as [|c p'].
  { exfalso. destruct Hst as [He _]. apply (Herr ENOENT); [unfold ENOENT; lia| exact He]. }
  destruct (path_eqb (c :: p') dot_path).
  - destruct (Hres _ Hst) as [-> ->]. auto.
  - destruct (fs_lookup (m_fs mo) (c :: p')).
    + destruct (Hres _ Hst) as [-> ->]. auto.
    + exfalso. destruct Hst as [He _]. apply (Herr ENOENT); [unfold ENOENT; lia| exact He].
Qed.

(** A forced-only answer at a refusable read open is the success. *)
Lemma fo_open_ok : forall p mo rsp mo' evs,
  fs_refusable (NOpen p) mo = true -> nstep_fo (NOpen p) mo rsp mo' evs -> rsp = eff0 (alloc_fd (m_fds mo)).
Proof.
  intros p mo rsp mo' evs Hr H. rewrite refusable_open in Hr. apply andb_prop in Hr as [Hf Ho].
  unfold fd_freeb in Hf. destruct (fd_lookup (m_fds mo) (alloc_fd (m_fds mo))) eqn:Ef; [discriminate Hf|].
  apply nstep_fo_open in H as [_ H]. unfold openable_b in Ho.
  destruct (path_max <=? length p)%nat; [discriminate Ho|].
  destruct p as [|c p']; [discriminate Ho|]. cbv beta iota in H.
  destruct (path_eqb (c :: p') dot_path).
  - unfold open_result_fo in H. cbv zeta in H. rewrite Ef in H. exact (proj1 H).
  - destruct (fs_lookup (m_fs mo) (c :: p')); [|discriminate Ho].
    unfold open_result_fo in H. cbv zeta in H. rewrite Ef in H. exact (proj1 H).
Qed.

Lemma eff0_not_efferr : forall v e, 0 <= v <= 2^64 - 4096 -> 1 <= e <= 4095 -> eff0 (Z_to_bv 64 v) <> efferr e.
Proof.
  intros v e Hv He E. apply (f_equal (fun r => errno_of (eff_ret r))) in E.
  rewrite errno_of_efferr in E by exact He. cbn [eff_ret eff0] in E. rewrite errno_of_lit in E by lia. discriminate E.
Qed.

(** The read open's step: an error at a refusable open was refused (its bit is [true]); a success was refusable and
    unrefused (its bit is [false]). *)
Lemma stepW_open : forall p mo w rsp mo' evs a,
  stepG (NOpen p) mo w rsp mo' evs -> dec_open rsp = Some a ->
  evs = [] /\
  match a with
  | SErr _ => mo' = mo /\ (fs_refusable (NOpen p) mo = true -> hd false w = true)
  | SVal v => Z_to_bv 64 v = alloc_fd (m_fds mo) /\ 3 <= v <= 4096 /\ fs_refusable (NOpen p) mo = true
      /\ hd false w = false
      /\ mo' = with_fds (fd_insert (m_fds mo) (Z_to_bv 64 v) (if path_eqb p dot_path then FdDir else FdFile p (Z_to_bv 64 0))) mo
  end.
Proof.
  intros p mo w rsp mo' evs a ((_ & _ & Hmi & _) & Hst & Hb) Hd.
  destruct (nstep_dec_open p mo rsp mo' evs Hmi Hst) as (-> & a' & Hd' & Ha). rewrite Hd in Hd'. injection Hd' as <-.
  split; [reflexivity|].
  pose proof (dec_plain_Some _ _ _ Hd) as Hrsp. unfold wbit in Hb.
  destruct a as [e|v].
  - destruct Ha as (-> & He). split; [reflexivity|]. intros Hr. rewrite Hr in Hb. rewrite <- Hb.
    destruct (refused (NOpen p) mo rsp) eqn:Ef; [reflexivity|]. exfalso.
    pose proof (fo_open_ok p mo rsp mo [] Hr (unrefused_fo _ _ _ _ _ Hst Ef)) as E.
    destruct Hrsp as (Hrsp & _). rewrite Hrsp in E.
    assert (Hfree : fd_lookup (m_fds mo) (alloc_fd (m_fds mo)) = None).
    { rewrite refusable_open in Hr. apply andb_prop in Hr as [Hf _]. unfold fd_freeb in Hf.
      destruct (fd_lookup (m_fds mo) (alloc_fd (m_fds mo))); [discriminate Hf| reflexivity]. }
    pose proof (alloc_fd_range mo Hmi Hfree) as Hrg.
    apply (eff0_not_efferr (bv_unsigned (alloc_fd (m_fds mo))) e); [lia| exact He|].
    rewrite Z_to_bv_bv_unsigned. symmetry. exact E.
  - destruct Ha as (Hfd & Hv & Hlk & _). destruct Hrsp as (Erv & _ & Hv').
    assert (Hne : errno_of (eff_ret rsp) = None) by (rewrite Erv; cbn [eff_ret eff0]; apply errno_of_lit; lia).
    destruct (nstep_open_success p mo rsp mo' [] Hst Hne) as (Hop & _ & ->).
    assert (Hr : fs_refusable (NOpen p) mo = true).
    { rewrite refusable_open, Hop, andb_true_r. unfold fd_freeb. rewrite <- Hfd, Hlk. reflexivity. }
    rewrite Hr in Hb.
    assert (Hu : refused (NOpen p) mo rsp = false).
    { destruct (refused (NOpen p) mo rsp) eqn:Ef; [|reflexivity]. exfalso.
      destruct (refused_refusal _ _ _ _ _ Hst Ef) as (e' & Hin & Ee & _ & _).
      apply (eff0_not_efferr v e'); [lia| apply openat_errnos_range; exact Hin|]. rewrite <- Erv. exact Ee. }
    rewrite <- Hfd. split; [reflexivity|]. split; [exact Hv|]. split; [exact Hr|]. split; [|reflexivity].
    rewrite <- Hb. exact Hu.
Qed.
