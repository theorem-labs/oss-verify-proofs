(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* ZL2W.RtWireModelU (                  , remade): the UBSan twin of                  in its current (lps         )
   form, with ONE substitution: cli.c's read_stage ubsan_halts.W5P.P.Driver_rt.pstage -> ZL2W/RtMainUStmt.PSTAGE_U at
     its 5 sites.
   Every other line is RtWireModel's. *)
(** * ZL2W.RtWireModel
    The round trip's WIRING, the MODEL half (S2): the whole plain model [ZL2W.RtWire14.rt_whole] is forced-only
    from lps's initial model, at every valid entry and input, at a fuel read off the round trip's RT_MODEL.
    Generic in the heap kit ([K : rt_heap_kit2 BUD NLIVE]) and in the harness's law ([HFZ] below).
    - [read_all_spec]: cli.c's read_all on ANY input name, at Spec/MSafe's [mspec], on lps #2049's read-only open:
      it ends in [RdExit] with the heap, or in [RdDone b c] where [c] is the bytes of the inode the open bound,
      the descriptors are lookup-equal to the start's, and the one live block is the read buffer, at most
      MAX_INPUT bytes.  Premise: the name resolves to a folder or a file ([in_res], [Nodes.ores_safe]);
    - [main_spec] / [exit_spec]: Driver_rt.main_model and the exit, at the harness law [HFZ] (one call of the
      harness per round, with the kit's count premise: the run's live blocks plus 16 at most NLIVE).  The
      harness's frame [HI] also keeps the stat pins well formed ([RtMNodes.PINS]) and the descriptor table. *)

From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Fs Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.MState
  ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes ubsan_halts.Lib.Decode ubsan_halts.Lib.Ceiling Core.Lib.NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.Monad ubsan_halts.Spec.MSafe ubsan_halts.Spec.Stdio ubsan_halts.Spec.Driver ubsan_halts.Spec.Prog
  ubsan_halts.Spec.KInv ubsan_halts.Spec.ZHarness.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.MSafeFORt Core.ZL2.RtHeapKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2W.RtHeapInst2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5P.P.Driver_rt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5P.P.Target_rt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5P.P.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Target.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.ZTarget.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.GzM.MStdio.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.RtHeapFO.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require NoAsan.ZL2.RtMNodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Lib.OpenGuard.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Lib.RelSpecF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2W.RtMainUStmt.
Import ListNotations.
Import ubsan_halts.Lib.ITree.Exc.
Local Open Scope Z_scope.


(* ------------------------------------------------------------------------- *)
(** * 1. List and word facts *)

Lemma firstn_skipn_len : forall {A} (k : nat) (s : list A), firstn k s ++ skipn (length (firstn k s)) s = s.
Proof.
  intros A k s. rewrite length_firstn. destruct (Nat.le_ge_cases k (length s)) as [Hk|Hk].
  - rewrite Nat.min_l by exact Hk. apply firstn_skipn.
  - rewrite Nat.min_r by exact Hk. rewrite firstn_all2 by exact Hk. rewrite skipn_all. apply app_nil_r.
Qed.

Lemma firstn_nil_pos : forall {A} (k : nat) (s : list A), (1 <= k)%nat -> firstn k s = [] -> s = [].
Proof. intros A k s Hk H. destruct s as [|a s]; [reflexivity|]. destruct k as [|k]; [lia|]. discriminate H. Qed.

Lemma zlength_app' {A} (l1 l2 : list A) : zlength (l1 ++ l2) = zlength l1 + zlength l2.
Proof. unfold zlength. rewrite length_app. lia. Qed.

Lemma zlength_u8s' : forall bs, zlength (u8s_of_bytes bs) = zlength bs.
Proof. intros. unfold u8s_of_bytes, zlength. rewrite length_map. reflexivity. Qed.

Lemma off_add : forall a b, 0 <= a -> 0 <= b -> a + b < 2 ^ 64 ->
  (Z_to_bv 64 a + Z_to_bv 64 b)%bv = Z_to_bv 64 (a + b).
Proof.
  intros a b Ha Hb Hab. apply bv_eq. rewrite bv_add_unsigned, !unsigned_lit by lia.
  apply bv_wrap_small. change (bv_modulus 64) with (2 ^ 64). lia.
Qed.

(** a read at the content's end of a file: the next bytes, keeping "the content is a prefix" *)
Lemma read_prefix : forall (c : list Z) (d0 : list byte) (cnt : Z),
  0 <= cnt < 2 ^ 64 -> zlength c < 2 ^ 64 ->
  c ++ skipn (length c) (u8s_of_bytes d0) = u8s_of_bytes d0 ->
  let bs := file_read d0 (Z_to_bv 64 (zlength c)) (Z_to_bv 64 cnt) in
  u8s_of_bytes bs = firstn (Z.to_nat cnt) (skipn (length c) (u8s_of_bytes d0))
  /\ (c ++ u8s_of_bytes bs) ++ skipn (length (c ++ u8s_of_bytes bs)) (u8s_of_bytes d0) = u8s_of_bytes d0.
Proof.
  intros c d0 cnt Hc Hl Hp bs.
  assert (E : u8s_of_bytes bs = firstn (Z.to_nat cnt) (skipn (length c) (u8s_of_bytes d0))).
  { unfold bs. rewrite file_read_unguarded. unfold word_to_nat. rewrite !unsigned_lit by (unfold zlength in *; lia).
    unfold u8s_of_bytes, zlength. rewrite skipn_map, firstn_map, Nat2Z.id. reflexivity. }
  split; [exact E|].
  rewrite E. set (s := skipn (length c) (u8s_of_bytes d0)) in *.
  rewrite length_app, (Nat.add_comm (length c)), <- skipn_skipn, <- app_assoc. fold s.
  rewrite (firstn_skipn_len (Z.to_nat cnt) s). exact Hp.
Qed.

(* ------------------------------------------------------------------------- *)
(** * 2. The driver's read of its input, at any file *)

Section Drv.
Context {CE__ : Ceiling}.

Variable BUD : Z.
Variable NLIVE : Z.
Variable K : rt_heap_kit2 BUD NLIVE.
Hypothesis BUD_ok : 2 ^ 31 <= BUD.
Hypothesis NL_ok : 18 <= NLIVE.

(** the heap instance's three facts (RtHeapInst.hH_model / hH_minv / hH_other) *)
Hypothesis KM : forall X G s mo mo', hk2_H BUD NLIVE K X G s mo -> minv mo' -> m_halted mo' = None ->
  m_vmmaps mo' = m_vmmaps mo -> m_kernel mo' = m_kernel mo -> G s mo' -> hk2_H BUD NLIVE K X G s mo'.
Hypothesis KI : forall X G s mo, hk2_H BUD NLIVE K X G s mo -> minv mo /\ m_halted mo = None.
Hypothesis KO : forall X G s s' mo, hk2_H BUD NLIVE K X G s mo -> ps_m s' = ps_m s -> ps_brk s' = ps_brk s -> G s' mo ->
  hk2_H BUD NLIVE K X G s' mo.

(** the frames: stdout at its start; stdout's buffer in range; and with the descriptors and files fixed *)
Definition Gso : PState -> Model -> Prop := fun s _ => ps_so s = stdout_init.
Definition Gok : PState -> Model -> Prop := fun s _ => MStdio.so_ok (ps_so s).
Definition Gm (fds : list (word * FdEntry)) (F : Fs) : PState -> Model -> Prop :=
  fun s mo => ps_so s = stdout_init /\ m_fds mo = fds /\ m_fs mo = F.

Lemma Gso_frame : frame_ok Gso.
Proof. intros s s' mo mo' _ Hso _ H. unfold Gso in *. rewrite Hso. exact H. Qed.
Lemma Gok_frame : frame_ok Gok.
Proof. intros s s' mo mo' _ Hso _ H. unfold Gok in *. rewrite Hso. exact H. Qed.
Lemma Gm_frame : forall fds F, frame_ok (Gm fds F).
Proof.
  intros fds F s s' mo mo' _ Hso (E1 & E2 & _) (H1 & H2 & H3). unfold Gm. rewrite Hso, E1, E2. auto.
Qed.

(** lps #2049: the stat pins well formed ([RtMNodes.PINS]); a memory step keeps the pins (Lib/Nodes vm_only) *)
Lemma PINS_vm : forall mo mo', vm_only mo mo' -> NoAsan.ZL2.RtMNodes.PINS mo -> NoAsan.ZL2.RtMNodes.PINS mo'.
Proof.
  intros mo mo' Hvm H. destruct Hvm as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Esp).
  unfold NoAsan.ZL2.RtMNodes.PINS in *. rewrite Esp. exact H.
Qed.

Definition GmP (fds : list (word * FdEntry)) (F : Fs) : PState -> Model -> Prop :=
  fun s mo => Gm fds F s mo /\ NoAsan.ZL2.RtMNodes.PINS mo.
Lemma GmP_frame : forall fds F, frame_ok (GmP fds F).
Proof.
  intros fds F s s' mo mo' Hfa Hso Hvm [H1 H2].
  split; [exact (Gm_frame fds F s s' mo mo' Hfa Hso Hvm H1)| exact (PINS_vm mo mo' Hvm H2)].
Qed.

(** the harness's frame: stdout's buffer in range and the stat pins well formed *)
Definition Gp : PState -> Model -> Prop := fun s mo => Gok s mo /\ NoAsan.ZL2.RtMNodes.PINS mo.
Lemma Gp_frame : frame_ok Gp.
Proof.
  intros s s' mo mo' Hfa Hso Hvm [H1 H2].
  split; [exact (Gok_frame s s' mo mo' Hfa Hso Hvm H1)| exact (PINS_vm mo mo' Hvm H2)].
Qed.

Lemma so_ok_init : MStdio.so_ok stdout_init.
Proof. unfold MStdio.so_ok, stdout_init. cbn. unfold zlength, STDOUT_BUFSIZ. cbn. lia. Qed.

Lemma Gso_Gok : forall X s mo, hk2_H BUD NLIVE K X Gso s mo -> hk2_H BUD NLIVE K X Gok s mo.
Proof.
  intros X s mo H. apply (hk2_reG _ _ _ _ _ _ _ _ H). pose proof (hk2_G _ _ _ _ _ _ _ H) as Hso. unfold Gso in Hso.
  unfold Gok. rewrite Hso. exact so_ok_init.
Qed.

(** the heap rides a driver node that keeps the address space *)
Lemma hk_step : forall X G s mo n rsp mo' evs, (forall s0 m0 m1, G s0 m0 -> G s0 m1) ->
  hk2_H BUD NLIVE K X G s mo -> nstep n mo rsp mo' evs -> nsafe n mo -> m_vmmaps mo' = m_vmmaps mo ->
  hk2_H BUD NLIVE K X G s mo'.
Proof.
  intros X G s mo n rsp mo' evs HG H Hst Hs Hvm. destruct (KI _ _ _ _ H) as [Hmi Hh].
  destruct (minv_preserved n mo rsp mo' evs Hmi Hh Hs Hst) as [Hh' Hmi'].
  apply (KM _ _ s mo); [exact H| exact Hmi'| exact Hh'| exact Hvm| exact (nstep_kernel _ _ _ _ _ Hs Hst)|]. exact (HG s mo mo' (hk2_G _ _ _ _ _ _ _ H)).
Qed.

(** the diagnostics: stderr only, at the frame "stdout in range" *)
Definition diag_ok (d : diag_msg) : Prop :=
  match d with DUsage a | DCannotOpen a | DReadError a => zlength a < 2 ^ 62 | _ => True end.

Lemma diag_spec : forall X d, diag_ok d ->
  mspec (hk2_H BUD NLIVE K X Gok) (io_diag ubsan_halts.W5P.P.Driver_rt.io d) (fun _ => hk2_H BUD NLIVE K X Gok).
Proof.
  intros X d Hd.
  assert (RS : forall s mo, hk2_H BUD NLIVE K X Gok s mo -> MStdio.so_ok (ps_so s)) by (intros s mo H; exact (hk2_G _ _
    _ _ _ _ _ H)).
  assert (RT : forall s mo v, hk2_H BUD NLIVE K X Gok s mo -> MStdio.so_ok v -> hk2_H BUD NLIVE K X Gok (set_so_ps v s)
    mo)
    by (intros s mo v H Hv; apply (KO _ _ s); [exact H| reflexivity| reflexivity| exact Hv]).
  assert (GS : forall v s, ps_so (set_so_ps v s) = v) by reflexivity.
  destruct d as [a|a|a| | | |]; cbn [io_diag ubsan_halts.W5P.P.Driver_rt.io ubsan_halts.W5P.P.Driver_rt.io_S
    ubsan_halts.W5P.P.Driver_rt.s_diag].
  - apply (MStdio.stderr_fprintf_R (hk2_H BUD NLIVE K X Gok)). unfold pieces_usage. cbn in Hd.
    repeat constructor; unfold zlength in *; cbn; lia.
  - apply (MStdio.stderr_fprintf_R (hk2_H BUD NLIVE K X Gok)). unfold pieces_cannot_open. cbn in Hd.
    repeat constructor; unfold zlength in *; cbn; lia.
  - apply (MStdio.stderr_fprintf_R (hk2_H BUD NLIVE K X Gok)). unfold pieces_read_error. cbn in Hd.
    repeat constructor; unfold zlength in *; cbn; lia.
  - apply (MStdio.stderr_fwrite_R (hk2_H BUD NLIVE K X Gok)). vm_compute. reflexivity.
  - apply (MStdio.stderr_fprintf_R (hk2_H BUD NLIVE K X Gok)). unfold ubsan_halts.W5P.P.Driver_rt.pieces_too_big.
    repeat constructor; unfold zlength; cbn; lia.
  - apply (MStdio.stderr_fwrite_R (hk2_H BUD NLIVE K X Gok)). vm_compute. reflexivity.
  - apply (MStdio.stderr_fwrite_R (hk2_H BUD NLIVE K X Gok)). vm_compute. reflexivity.
Qed.

Lemma diag_exit : forall X d, diag_ok d ->
  mspec (hk2_H BUD NLIVE K X Gso) (io_diag ubsan_halts.W5P.P.Driver_rt.io d) (fun _ s mo => exists X', hk2_H BUD NLIVE K
    X' Gok s mo).
Proof.
  intros X d Hd. eapply mspec_conseq; [apply (diag_spec X d Hd)| intros s mo H; exact (Gso_Gok _ _ _ H)|].
  intros u s mo H. exists X. exact H.
Qed.

(** ** The read loop at the descriptor [fd] of the name [p] *)
Section Read.
Variable F : Fs.
Variable path : list Z.
Local Notation p := (map (Z_to_bv 8) path).
Hypothesis Hpath : zlength path < 2 ^ 62.
Variable K0 : list (word * FdEntry).
Variable fd : Z.
Hypothesis Hfd : 3 <= fd <= 4096.
Local Notation kw := (Z_to_bv 64 fd).
Hypothesis Hkw0 : fd_lookup K0 kw = None.

(** every other descriptor is the start's *)
Definition OTH (mo : Model) : Prop := forall g, bv_eqb kw g = false -> fd_lookup (m_fds mo) g = fd_lookup K0 g.

(** the descriptor (lps #2049): a folder (nothing read), or an inode at the content's end, the content a prefix of
    the inode's bytes *)
Definition FILEC (c : list Z) (mo : Model) : Prop :=
  (exists k, fd_lookup (m_fds mo) kw = Some (FdDir k) /\ c = [])
  \/ (exists ino, fd_lookup (m_fds mo) kw = Some (FdFile ino (Z_to_bv 64 (zlength c)))
      /\ c ++ skipn (length c) (u8s_of_bytes (fs_ino_data F ino)) = u8s_of_bytes (fs_ino_data F ino)).

Definition capok (cap : Z) : Prop := exists j, (j <= 10)%nat /\ cap = 65536 * 2 ^ Z.of_nat j.

Lemma capok_rng : forall cap, capok cap -> 65536 <= cap <= ubsan_halts.W5P.P.Driver_rt.MAX_INPUT.
Proof.
  intros cap (j & Hj & ->). unfold ubsan_halts.W5P.P.Driver_rt.MAX_INPUT.
  assert (H1 : 0 < 2 ^ Z.of_nat j) by (apply Z.pow_pos_nonneg; lia).
  assert (H2 : 2 ^ Z.of_nat j <= 2 ^ 10) by (apply Z.pow_le_mono_r; lia).
  change (2 ^ 10) with 1024 in H2. lia.
Qed.

Definition rI (x : @rd_st bptr) : assn PState := fun s mo =>
  hk2_H BUD NLIVE K [(rd_buf x, rd_cap x)] Gso s mo /\ m_fs mo = F /\ OTH mo /\ FILEC (rd_content x) mo
  /\ zlength (rd_content x) <= rd_cap x /\ capok (rd_cap x) /\ NoAsan.ZL2.RtMNodes.PINS mo.

Definition rQ (r : @rd_result bptr) : assn PState := fun s mo =>
  match r with
  | RdExit => exists X, hk2_H BUD NLIVE K X Gok s mo
  | RdDone b c => exists cap ino, hk2_H BUD NLIVE K [(b, cap)] Gso s mo /\ m_fs mo = F /\ OTH mo
      /\ fd_lookup (m_fds mo) kw = Some (FdFile ino (Z_to_bv 64 (zlength c)))
      /\ c = u8s_of_bytes (fs_ino_data F ino) /\ zlength c < ubsan_halts.W5P.P.Driver_rt.MAX_INPUT /\ capok cap /\
        NoAsan.ZL2.RtMNodes.PINS mo
  end.

Definition rmeas (x : @rd_st bptr) : nat := Z.to_nat (ubsan_halts.W5P.P.Driver_rt.MAX_INPUT + 1 - zlength (rd_content
  x)).

Lemma OTH_ins : forall mo e, OTH mo -> OTH (with_fds (fd_insert (m_fds mo) kw e) mo).
Proof.
  intros mo e H g Hg. rewrite m_fds_with_fds, fd_lookup_insert, Hg. exact (H g Hg).
Qed.

Lemma read_loop_spec : forall x,
  mspec (rI x) (ubsan_halts.W5P.P.Driver_rt.read_loop_body ubsan_halts.W5P.P.Driver_rt.io raw_malloc raw_free
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtMainUStmt.PSTAGE_U fd path x)
    (fun r s mo => match r with
                   | inl x' => rI x' s mo /\ (rmeas x' < rmeas x)%nat
                   | inr v => rQ v s mo
                   end).
Proof.
  intros [b cap c]. unfold ubsan_halts.W5P.P.Driver_rt.read_loop_body. cbn [rd_content rd_cap rd_buf]. cbv zeta.
  eapply mspec_bind with
    (Q1 := fun g s mo => match g with
                         | None => exists X, hk2_H BUD NLIVE K X Gok s mo
                         | Some st1 => rI st1 s mo /\ rd_content st1 = c /\ zlength c < rd_cap st1
                         end).
  { apply mspec_if_pre.
    - apply mspec_if_pre.
      + eapply mspec_seq; [eapply mspec_pre; [apply (diag_exit [(b, cap)] DTooBig I)|]|].
        { intros s mo [[(Hh & _) _] _]. exact Hh. }
        intros _. apply mspec_ret. intros s mo H. exact H.
      + apply mspec_pointwise. intros s0 mo0 [[(Hh0 & Hfs0 & Ho0 & Hc0 & Hlen & Hcap & Hp0) Heq] Hlt].
        cbn [rd_content rd_cap rd_buf] in *. apply Z.eqb_eq in Heq. apply Z.leb_gt in Hlt. pose proof (capok_rng cap Hcap) as Hcr.
        destruct Hcap as (j & Hj & Ecap).
        assert (Hj' : (j <= 9)%nat).
        { destruct (Nat.eq_dec j 10) as [->|NE]; [| lia]. exfalso. rewrite Ecap in Hlt. unfold
          ubsan_halts.W5P.P.Driver_rt.MAX_INPUT in Hlt.
          cbn in Hlt. lia. }
        set (fds0 := m_fds mo0).
        assert (HhG : hk2_H BUD NLIVE K [(b, cap)] (GmP fds0 F) s0 mo0).
        { apply (hk2_reG _ _ _ _ _ _ _ _ Hh0).
          split; [split; [exact (hk2_G _ _ _ _ _ _ _ Hh0)| split; [reflexivity| exact Hfs0]]| exact Hp0]. }
        eapply mspec_bind.
        { eapply mspec_pre; [apply (hk2_malloc BUD NLIVE K [(b, cap)] (GmP fds0 F) (cap * 2) (GmP_frame fds0 F))|].
          - lia.
          - unfold hsumB. cbn [fold_right fst snd]. unfold ubsan_halts.W5P.P.Driver_rt.MAX_INPUT in *. lia.
          - cbn [length]. lia.
          - intros s mo [-> ->]. exact HhG. }
        intros r. apply mspec_pointwise. intros s1 mo1 (nb & -> & Hh1). cbv beta iota.
        eapply mspec_seq.
        { eapply mspec_pre; [apply (hk2_free BUD NLIVE K [(nb, cap * 2)] (GmP fds0 F) b cap (GmP_frame fds0 F))|].
          intros s mo [-> ->]. apply (hk2_perm _ _ _ _ _ _ _ _ (perm_swap _ _ _) Hh1). }
        intros u. apply mspec_ret. intros s mo Hh2. pose proof (hk2_G _ _ _ _ _ _ _ Hh2) as ((Hso2 & Hfd2 & Hfs2) & Hp2).
        unfold rI. cbn [rd_content rd_cap rd_buf]. split; [| split; [reflexivity| lia]].
        split; [apply (hk2_reG _ _ _ _ _ _ _ _ Hh2); exact Hso2|].
        split; [exact Hfs2|]. split; [intros g Hg; rewrite Hfd2; exact (Ho0 g Hg)|].
        split; [unfold FILEC; rewrite Hfd2; exact Hc0|].
        split; [lia|].
        split; [| exact Hp2].
        exists (S j). split; [lia|]. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. lia.
    - apply mspec_ret. intros s mo [Hi Hne]. apply Z.eqb_neq in Hne.
      destruct Hi as (Hh & Hfs & Ho & Hc & Hlen & Hcap & Hp). cbn [rd_content rd_cap rd_buf] in *.
      split; [exact (conj Hh (conj Hfs (conj Ho (conj Hc (conj Hlen (conj Hcap Hp))))))| split; [reflexivity| lia]]. }
  intros [st1|]; cbv beta iota.
  2:{ apply mspec_ret. intros s mo H. exact H. }
  destruct st1 as [b1 cap1 c1]. cbn [rd_content rd_cap rd_buf].
  eapply mspec_bind; [apply mspec_get|]. intros sg. cbv beta iota.
  apply mspec_pointwise. intros s1 mo1 [Hsg ((Hh & Hfs & Ho & Hc & Hlen & Hcap & Hpn) & -> & Hlt)]. subst sg.
  cbn [rd_content rd_cap rd_buf] in *. pose proof (capok_rng cap1 Hcap) as Hcr. unfold
    ubsan_halts.W5P.P.Driver_rt.MAX_INPUT in Hcr.
  set (cnt := Z.min (cap1 - zlength c) 65536).
  assert (Hcnt : 1 <= cnt <= 65536) by (unfold cnt; lia).
  assert (Hcl : 0 <= zlength c) by (unfold zlength; lia).
  (* the descriptor is a folder or a file, so Lib/Nodes models its read *)
  assert (Hns : nsafe (NRead fd OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtMainUStmt.PSTAGE_U
    cnt) mo1).
  { cbn [nsafe]. destruct Hc as [(k & Hk & _)|(ino & Hk & _)]; rewrite Hk; exact I. }
  eapply mspec_bind with
    (Q1 := fun a s mo => s = s1 /\
             match a with
             | RdErr _ => hk2_H BUD NLIVE K [(b1, cap1)] Gso s mo
             | RdData bs => exists ino,
                 u8s_of_bytes bs = firstn (Z.to_nat cnt) (skipn (length c) (u8s_of_bytes (fs_ino_data F ino)))
                 /\ rI (mkRd b1 cap1 (c ++ u8s_of_bytes bs)) s mo
                 /\ fd_lookup (m_fds mo) kw = Some (FdFile ino (Z_to_bv 64 (zlength (c ++ u8s_of_bytes bs))))
                 /\ (c ++ u8s_of_bytes bs) ++ skipn (length (c ++ u8s_of_bytes bs)) (u8s_of_bytes (fs_ino_data F ino))
                    = u8s_of_bytes (fs_ino_data F ino)
             end).
  { apply mspec_sys. intros s mo [-> ->]. split; [exact Hns|]. intros rsp mo' evs Hst.
    pose proof Hst as Hst'.
    destruct (nstep_dec_read fd OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtMainUStmt.PSTAGE_U
      cnt mo1 rsp mo' evs ltac:(lia) Hst) as (_ & a & Hdec & Ha).
    exists a. split; [exact Hdec|]. split; [reflexivity|].
    destruct a as [e|bs].
    - destruct Ha as [-> _]. exact Hh.
    - destruct Ha as (ino' & off & Hlk & _ & Ebs & Emo).
      destruct Hc as [(k & Hdir & _)|(ino & Hfile & Hpre)]; [rewrite Hlk in Hdir; discriminate Hdir|].
      rewrite Hlk in Hfile. injection Hfile as Ep Eo. subst ino' off. rewrite Hfs in Ebs.
      set (data := fs_ino_data F ino) in *.
      assert (Hp : zlength c < 2 ^ 64) by lia.
      destruct (read_prefix c data cnt ltac:(lia) Hp Hpre) as [Eu Hpre'].
      exists ino. subst bs. split; [exact Eu|].
      assert (Hbl : Z.of_nat (length (file_read data (Z_to_bv 64 (zlength c)) (Z_to_bv 64 cnt))) <= cnt).
      { pose proof (f_equal (@length Z) Eu) as L. unfold u8s_of_bytes in L. rewrite length_map, length_firstn in L.
        rewrite L. lia. }
      assert (Hvm : m_vmmaps mo' = m_vmmaps mo1) by (rewrite Emo; apply m_vmmaps_with_fds).
      assert (Hlk' : fd_lookup (m_fds mo') kw
                     = Some (FdFile ino (Z_to_bv 64 (zlength (c ++ u8s_of_bytes
                         (file_read data (Z_to_bv 64 (zlength c)) (Z_to_bv 64 cnt))))))).
      { rewrite Emo, m_fds_with_fds, fd_lookup_insert, bv_eqb_refl. f_equal. f_equal.
        unfold len_word. rewrite off_add by (unfold zlength in *; lia). f_equal.
        rewrite zlength_app', zlength_u8s'. unfold zlength. reflexivity. }
      split; [| split; [exact Hlk'| exact Hpre']].
      unfold rI. cbn [rd_content rd_cap rd_buf].
      split; [exact (hk_step _ Gso _ _ _ _ _ _ (fun _ _ _ H => H) Hh Hst' Hns Hvm)|].
      split; [rewrite Emo, m_fs_with_fds; exact Hfs|].
      split; [rewrite Emo; apply OTH_ins; exact Ho|].
      split.
      + right. exists ino. split; [exact Hlk'| exact Hpre'].
      + cbn [rd_content rd_cap rd_buf]. rewrite zlength_app', zlength_u8s'. unfold zlength in *.
        split; [lia|]. split; [exact Hcap|]. rewrite Emo. apply NoAsan.ZL2.RtMNodes.PINS_with_fds. exact Hpn. }
  intros [e|bs]; cbv beta iota.
  - apply mspec_pointwise. intros s2 mo2 (-> & Hh2).
    eapply mspec_seq; [eapply mspec_pre; [apply (diag_exit [(b1, cap1)] (DReadError path) Hpath)|]|].
    { intros s mo [-> ->]. exact Hh2. }
    intros _. apply mspec_ret. intros s mo H. exact H.
  - apply mspec_pointwise. intros s2 mo2 (-> & ino & Eu & Hi & Hlk2 & Hpre2).
    apply mspec_if; intros C.
    + apply mspec_ret. intros s mo [-> ->]. apply Nat.eqb_eq in C. apply length_zero_iff_nil in C. subst bs.
      cbn [u8s_of_bytes map] in Eu. rewrite app_nil_r in Hi, Hlk2, Hpre2.
      destruct Hi as (Hh2 & Hfs2 & Ho2 & _ & Hlen2 & Hcap2 & Hp2). cbn [rd_content rd_cap rd_buf] in *.
      assert (Es : skipn (length c) (u8s_of_bytes (fs_ino_data F ino)) = []).
      { apply (firstn_nil_pos (Z.to_nat cnt)); [lia| symmetry; exact Eu]. }
      exists cap1, ino. split; [exact Hh2|]. split; [exact Hfs2|]. split; [exact Ho2|].
      split; [exact Hlk2|].
      split; [rewrite Es, app_nil_r in Hpre2; exact Hpre2|].
      split; [unfold ubsan_halts.W5P.P.Driver_rt.MAX_INPUT in *; lia|]. split; [exact Hcap2| exact Hp2].
    + apply mspec_ret. intros s mo [-> ->]. apply Nat.eqb_neq in C. split; [exact Hi|].
      unfold rmeas. cbn [rd_content]. rewrite zlength_app', zlength_u8s'.
      assert (1 <= zlength bs) by (unfold zlength; destruct bs; [contradiction C; reflexivity| cbn; lia]).
      destruct Hi as (_ & _ & _ & _ & Hlen2 & _). cbn [rd_content rd_cap] in Hlen2. rewrite zlength_app', zlength_u8s' in Hlen2.
      apply Z2Nat.inj_lt; unfold ubsan_halts.W5P.P.Driver_rt.MAX_INPUT in *; lia.
Qed.

End Read.

(** the descriptors, lookup-equal to [K0] *)
Definition FDX (K0 : list (word * FdEntry)) (mo : Model) : Prop := forall g, fd_lookup (m_fds mo) g = fd_lookup K0 g.

Lemma rmeas0_lt : forall b, (rmeas (mkRd b 65536 []) < ubsan_halts.W5P.P.Driver_rt.READ_FUEL)%nat.
Proof.
  intros b. unfold rmeas, ubsan_halts.W5P.P.Driver_rt.READ_FUEL. cbn [rd_content]. change (zlength (@nil Z)) with 0.
  apply Z2Nat.inj_lt; unfold ubsan_halts.W5P.P.Driver_rt.MAX_INPUT; lia.
Qed.

(** the read-only open's resolution of the input name [nm], at the files [F] and the working folder [C] *)
Definition in_res (F : Fs) (C : list byte) (nm : list Z) : Fs.Resolved :=
  Fs.wr_res (Fs.resolve_res (ubsan_halts.Lib.RelSpecF.oword_md 0) F C (map (Z_to_bv 8) nm)).

(** a name with no slash has no slash byte *)
Lemma noslash_bytes : forall p, LinuxProcessSemantics.LinuxProcessSem.Sys.Fs.Namei.path_has_slash p = false ->
  forall b, In b p -> bv_eqb b path_slash_byte = false.
Proof.
  intros p H b Hb. destruct (bv_eqb b path_slash_byte) eqn:E; [|reflexivity]. exfalso.
  assert (Hx : existsb (fun c => bv_eqb c LinuxProcessSemantics.LinuxProcessSem.Sys.Fs.Namei.slash_byte) p = true)
    by (apply existsb_exists; exists b; split; [exact Hb| exact E]).
  unfold LinuxProcessSemantics.LinuxProcessSem.Sys.Fs.Namei.path_has_slash in H. congruence.
Qed.

(** ** read_all at any name with no slash and not "..": [RdExit] with the heap, or [RdDone] with the bytes of the
    inode the open bound.  lps #2049's read-only open: the premise [Hres] (the name resolves to a folder or a file,
    [Nodes.ores_safe]) is a launch premise (a lemma hypothesis until #2049's launch clauses land); [K0]'s lowest
    descriptor free *)
Lemma read_all_spec : forall (F : Fs) (C : list byte) (path : list Z) (K0 : list (word * FdEntry)),
  zlength path < 2 ^ 62 -> path_okZ path -> fd_lookup K0 (alloc_fd K0) = None ->
  (map (Z_to_bv 8) path <> [] -> (length (map (Z_to_bv 8) path) < path_max)%nat -> ores_safe (in_res F C path)) ->
  mspec (fun s mo => hk2_H BUD NLIVE K [] Gso s mo /\ m_fds mo = K0 /\ m_fs mo = F /\ m_cwd mo = C /\
    NoAsan.ZL2.RtMNodes.PINS mo)
    (ubsan_halts.W5P.P.Driver_rt.read_all ubsan_halts.W5P.P.Driver_rt.io raw_malloc raw_free
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtMainUStmt.PSTAGE_U path)
    (fun ra s mo => match ra with
       | RdExit => exists X, hk2_H BUD NLIVE K X Gok s mo
       | RdDone b c => exists cap ino, hk2_H BUD NLIVE K [(b, cap)] Gso s mo /\ m_fs mo = F /\ FDX K0 mo
           /\ c = u8s_of_bytes (fs_ino_data F ino) /\ zlength c < ubsan_halts.W5P.P.Driver_rt.MAX_INPUT /\ capok cap /\
             NoAsan.ZL2.RtMNodes.PINS mo
       end).
Proof.
  intros F C path K0 Hpath Hok Hfree0 Hres. unfold ubsan_halts.W5P.P.Driver_rt.read_all.
  eapply mspec_bind with
    (Q1 := fun r s mo => match r with
       | SErr _ => hk2_H BUD NLIVE K [] Gso s mo
       | SVal v => 3 <= v <= 4096 /\ fd_lookup K0 (Z_to_bv 64 v) = None /\ hk2_H BUD NLIVE K [] Gso s mo
                   /\ m_fs mo = F /\ OTH K0 v mo /\ FILEC F v [] mo /\ NoAsan.ZL2.RtMNodes.PINS mo
       end).
  { apply mspec_sys. intros s mo (Hh & Hfd & Hfs & Hcwd & Hp).
    destruct (KI _ _ _ _ Hh) as [Hmi _].
    assert (Hsafe : map (Z_to_bv 8) path <> [] -> (length (map (Z_to_bv 8) path) < path_max)%nat ->
                    ores_safe (ubsan_halts.Lib.RelSpecF.ores_of 0 mo (map (Z_to_bv 8) path))).
    { intros Hne Hl. unfold ubsan_halts.Lib.RelSpecF.ores_of. rewrite Hfs, Hcwd. exact (Hres Hne Hl). }
    assert (Hns : nsafe (NOpenR (map (Z_to_bv 8) path)) mo).
    { cbn [nsafe].
      destruct (Nat.lt_ge_cases (length (map (Z_to_bv 8) path)) path_max) as [Hl|Hl]; [|left; right; exact Hl].
      destruct path as [|z0 r0]; [left; left; reflexivity|].
      assert (Hne : map (Z_to_bv 8) (z0 :: r0) <> []) by discriminate.
      right. split; [exact Hne|]. split; [exact Hl|].
      split; [apply (ubsan_halts.Lib.OpenGuard.no_slash_procfd _ Hne); apply noslash_bytes; exact (proj1 Hok)|].
      split; [apply ores_safe_modeled; apply Hsafe; [exact Hne| exact Hl]|].
      unfold LinuxProcessSemantics.LinuxProcessSem.Sys.Fs.File.lowest_fd_none. rewrite Hfd, Hfree0. reflexivity. }
    split; [exact Hns|].
    intros rsp mo' evs Hst. pose proof Hst as Hst'.
    destruct (nstep_dec_openr _ mo rsp mo' evs Hmi Hsafe Hst) as (_ & a & Hdec & Ha).
    exists a. split; [exact Hdec|]. destruct a as [e|v].
    - destruct Ha as [-> _]. exact Hh.
    - destruct Ha as (Ev & Hv & Hfree & ent & Hent & Emo).
      assert (Hvm : m_vmmaps mo' = m_vmmaps mo) by (rewrite Emo; apply m_vmmaps_with_fds).
      split; [exact Hv|]. split; [rewrite <- Hfd; exact Hfree|].
      split; [exact (hk_step _ Gso _ _ _ _ _ _ (fun _ _ _ H => H) Hh Hst' Hns Hvm)|].
      split; [rewrite Emo, m_fs_with_fds; exact Hfs|].
      split; [intros g Hg; rewrite Emo, m_fds_with_fds, fd_lookup_insert, Hg, Hfd; reflexivity|].
      split; [| rewrite Emo; apply NoAsan.ZL2.RtMNodes.PINS_with_fds; exact Hp].
      revert Hent. unfold open_ent.
      destruct (ubsan_halts.Lib.RelSpecF.ores_of 0 mo (map (Z_to_bv 8) path)) as [k0 [ino| |d|b]| | | | | |]; intros
        Hent;
        try contradiction; subst ent.
      + right. exists ino. split; [| reflexivity].
        rewrite Emo, m_fds_with_fds, fd_lookup_insert, bv_eqb_refl. reflexivity.
      + left. exists k0. split; [| reflexivity].
        rewrite Emo, m_fds_with_fds, fd_lookup_insert, bv_eqb_refl. reflexivity. }
  intros [e|v]; cbv beta iota.
  - eapply mspec_seq; [apply (diag_exit [] (DCannotOpen path) Hpath)|].
    intros _. apply mspec_ret. intros s mo H. exact H.
  - apply mspec_pointwise. intros s0 mo0 (Hv & Hkw0 & Hh0 & Hfs0 & Ho0 & Hc0 & Hp0).
    eapply mspec_bind.
    { eapply mspec_pre; [apply (hk2_malloc BUD NLIVE K [] (GmP (m_fds mo0) F) 65536 (GmP_frame _ _))|].
      - lia.
      - cbn. lia.
      - cbn [length]. lia.
      - intros s mo [-> ->]. apply (hk2_reG _ _ _ _ _ _ _ _ Hh0).
        split; [split; [exact (hk2_G _ _ _ _ _ _ _ Hh0)| split; [reflexivity| exact Hfs0]]| exact Hp0]. }
    intros r. apply mspec_pointwise. intros s1 mo1 (buf & -> & Hh1). cbv beta iota.
    pose proof (hk2_G _ _ _ _ _ _ _ Hh1) as ((Hso1 & Hfd1 & Hfs1) & Hp1).
    eapply mspec_bind.
    { eapply mspec_pre.
      - apply (mspec_loop _ (rI F K0 v) (rQ F K0 v) rmeas).
        + intros x. eapply read_loop_spec; eassumption.
        + apply rmeas0_lt.
      - intros s mo [-> ->]. unfold rI. cbn [rd_content rd_cap rd_buf].
        split; [apply (hk2_reG _ _ _ _ _ _ _ _ Hh1); exact Hso1|].
        split; [exact Hfs1|]. split; [intros g Hg; unfold OTH in *; rewrite Hfd1; exact (Ho0 g Hg)|].
        split; [unfold FILEC in *; rewrite Hfd1; exact Hc0|].
        split; [change (zlength (@nil Z)) with 0; lia|].
        split; [exists 0%nat; split; [lia| reflexivity]| exact Hp1]. }
    intros [|b c]; cbv beta iota.
    + apply mspec_ret. intros s mo H. exact H.
    + apply mspec_pointwise. intros s2 mo2 (cap & ino & Hh2 & Hfs2 & Ho2 & Hlk2 & Ec & Hlen & Hcap & Hp2).
      eapply mspec_bind with
        (Q1 := fun _ s mo => hk2_H BUD NLIVE K [(b, cap)] Gso s mo /\ m_fs mo = F /\ FDX K0 mo /\
          NoAsan.ZL2.RtMNodes.PINS mo).
      { apply mspec_sys. intros s mo [-> ->]. split; [exact I|]. intros rsp mo' evs Hst. pose proof Hst as Hst'.
        destruct (nstep_dec_close v mo2 rsp mo' evs Hst) as (_ & a & Hdec & Ha). exists a. split; [exact Hdec|].
        destruct a as [e|u].
        - destruct Ha as (_ & _ & Hn). rewrite Hlk2 in Hn. discriminate Hn.
        - destruct Ha as (_ & _ & Emo).
          assert (Hvm : m_vmmaps mo' = m_vmmaps mo2) by (rewrite Emo; apply m_vmmaps_with_fds).
          split; [exact (hk_step _ Gso _ _ _ _ _ _ (fun _ _ _ H => H) Hh2 Hst' I Hvm)|].
          split; [rewrite Emo, m_fs_with_fds; exact Hfs2|].
          split; [| rewrite Emo; apply NoAsan.ZL2.RtMNodes.PINS_with_fds; exact Hp2].
          intros g. rewrite Emo, m_fds_with_fds, fd_lookup_remove.
          destruct (bv_eqb (Z_to_bv 64 v) g) eqn:E.
          + apply bv_eqb_eq in E. subst g. symmetry. exact Hkw0.
          + exact (Ho2 g E). }
      intros _. apply mspec_ret. intros s mo (Hh & Hfs & Hx & Hp). exists cap, ino. auto 10.
Qed.

(* ------------------------------------------------------------------------- *)
(** * 3. main, at a harness law [HFZ]; then the exit *)

(** lps's starting descriptors (State.init_model) *)
Definition fds0 : list (word * FdEntry) :=
  [(Z_to_bv 64 0, FdChannel (Z_to_bv 64 0)); (Z_to_bv 64 1, FdChannel (Z_to_bv 64 1));
   (Z_to_bv 64 2, FdChannel (Z_to_bv 64 2))].

(** lps's starting descriptors leave a descriptor free *)
Lemma fds0_free : fd_lookup fds0 (alloc_fd fds0) = None.
Proof. vm_compute. reflexivity. Qed.

(** the payload main hands the harness *)
Definition payload_of (c : list Z) : list Z := skipn (Z.to_nat (6 + Z.land (le16 c) 0x7fff)) c.

Lemma u8s_bytes : forall d0, Forall (fun c => 0 <= c < 256) (u8s_of_bytes d0).
Proof.
  intros d0. unfold u8s_of_bytes. apply Forall_map. apply Forall_forall. intros b _.
  pose proof (bv_unsigned_in_range 8 b) as R. change (bv_modulus 8) with 256 in R. exact R.
Qed.

Lemma Forall_skipn' : forall {A} (P : A -> Prop) n l, Forall P l -> Forall P (skipn n l).
Proof.
  intros A P n. induction n as [|n IH]; intros l Hl; [exact Hl|]. destruct l as [|a l]; [constructor|].
  inversion Hl; subst. cbn. apply IH. assumption.
Qed.

Lemma zlength_skipn_le : forall {A} n (l : list A), zlength (skipn n l) <= zlength l.
Proof. intros. unfold zlength. rewrite length_skipn. lia. Qed.

Section Main.
Variable F : Fs.
Variable fz : list Z -> M PState Z.
Variable FOK : list Z -> Prop.

(** the harness's frame (lps #2049): the heap at "stdout in range" with the stat pins well formed, the files, and the
    descriptor table lookup-equal to lps's start (the harness's file mode needs two free descriptors and gives its
    own back, RtMFoSF.rt_fuzz_one_file_fo) *)
Definition HI (Y : list (bptr * Z)) : assn PState := fun s mo =>
  hk2_H BUD NLIVE K Y Gp s mo /\ m_fs mo = F /\ FDX fds0 mo.

(** THE HARNESS LAW (discharged by RtMFoSRI's memory mode and the file-mode copy): on a payload it covers, with the
    outer blocks [Y] and 2^30 bytes of room, every forced-only path returns 0 with the frame as it was *)
Hypothesis HFZ : forall Y d, FOK d -> Forall (fun c => 0 <= c < 256) d -> zlength d <
  ubsan_halts.W5P.P.Driver_rt.MAX_INPUT ->
  hsumB Y + 2 ^ 30 <= BUD -> Z.of_nat (length Y) + 16 <= NLIVE ->
  mspec_fo (HI Y) (fz d) (fun r s mo => r = 0 /\ HI Y s mo).

Definition Gk (fds : list (word * FdEntry)) : PState -> Model -> Prop :=
  fun s mo => (MStdio.so_ok (ps_so s) /\ NoAsan.ZL2.RtMNodes.PINS mo) /\ m_fds mo = fds /\ m_fs mo = F.
Lemma Gk_frame : forall fds, frame_ok (Gk fds).
Proof.
  intros fds s s' mo mo' Hfa Hso Hvm (H1 & H2 & H3). pose proof Hvm as (E1 & E2 & _). unfold Gk.
  rewrite E1, E2. split; [exact (Gp_frame s s' mo mo' Hfa Hso Hvm H1)| auto].
Qed.

(** a malloc / free inside HI: at the frame that also fixes the descriptors and files *)
Lemma HI_malloc : forall Y n, 1 <= n -> hsumB Y + n <= BUD -> Z.of_nat (length Y) < NLIVE ->
  mspec (HI Y) (raw_malloc n) (fun r s mo => exists p, r = Some p /\ HI ((p, n) :: Y) s mo).
Proof.
  intros Y n Hn Hb Hc. apply mspec_pointwise. intros s0 mo0 (Hh0 & Hf0 & Hx0).
  eapply mspec_conseq; [apply (hk2_malloc BUD NLIVE K Y (Gk (m_fds mo0)) n (Gk_frame _) Hn Hb Hc)| |].
  - intros s mo [-> ->]. apply (hk2_reG _ _ _ _ _ _ _ _ Hh0).
    split; [exact (hk2_G _ _ _ _ _ _ _ Hh0)| split; [reflexivity| exact Hf0]].
  - intros r s mo (p & -> & Hh). exists p. pose proof (hk2_G _ _ _ _ _ _ _ Hh) as (Hgp & Hfd & Hfs).
    split; [reflexivity|]. split; [apply (hk2_reG _ _ _ _ _ _ _ _ Hh); exact Hgp|].
    split; [exact Hfs| intros g; rewrite Hfd; exact (Hx0 g)].
Qed.

Lemma HI_free : forall Y p n, mspec (HI ((p, n) :: Y)) (raw_free p) (fun _ => HI Y).
Proof.
  intros Y p n. apply mspec_pointwise. intros s0 mo0 (Hh0 & Hf0 & Hx0).
  eapply mspec_conseq; [apply (hk2_free BUD NLIVE K Y (Gk (m_fds mo0)) p n (Gk_frame _))| |].
  - intros s mo [-> ->]. apply (hk2_reG _ _ _ _ _ _ _ _ Hh0).
    split; [exact (hk2_G _ _ _ _ _ _ _ Hh0)| split; [reflexivity| exact Hf0]].
  - intros u s mo Hh. pose proof (hk2_G _ _ _ _ _ _ _ Hh) as (Hgp & Hfd & Hfs).
    split; [apply (hk2_reG _ _ _ _ _ _ _ _ Hh); exact Hgp|].
    split; [exact Hfs| intros g; rewrite Hfd; exact (Hx0 g)].
Qed.

Lemma out0_ok : Forall (fun p => zlength p < 2 ^ 62) (ubsan_halts.Spec.Target.pieces_emit_of (Zdecimal 0 ++ [10])).
Proof.
  assert (E : ubsan_halts.Spec.Target.pieces_emit_of (Zdecimal 0 ++ [10]) = [[]; []; [48]; []; [10]]) by reflexivity.
    rewrite E.
  repeat (apply Forall_cons; [unfold zlength; cbn; lia|]). apply Forall_nil.
Qed.

Lemma out_stdout_spec : forall Y,
  mspec_fo (HI Y) (stdout_vprintf ps_so set_so_ps (ubsan_halts.Spec.Target.pieces_emit_of (Zdecimal 0 ++ [10]))) (fun _
    => HI Y).
Proof.
  intros Y. apply RtHeapFO.mspec_fo_of_mspec.
  apply (MStdio.stdout_vprintf_R ps_so set_so_ps (HI Y)).
  - intros s mo (H & _). exact (proj1 (hk2_G _ _ _ _ _ _ _ H)).
  - intros s mo v (H & Hf & Hx) Hv. split; [| exact (conj Hf Hx)].
    apply (KO _ _ s); [exact H| reflexivity| reflexivity|]. split; [exact Hv| exact (proj2 (hk2_G _ _ _ _ _ _ _ H))].
  - intros v s. reflexivity.
  - exact out0_ok.
Qed.

(** the harness's call loop: [calls] runs of the harness on the same payload, each followed by its "0\n" *)
Lemma run_calls_spec : forall Y d n rc, FOK d -> Forall (fun c => 0 <= c < 256) d -> zlength d <
  ubsan_halts.W5P.P.Driver_rt.MAX_INPUT ->
  hsumB Y + 2 ^ 30 <= BUD -> Z.of_nat (length Y) + 16 <= NLIVE ->
  mspec_fo (HI Y) (P.Target_rt.run_calls_g ubsan_halts.W5P.P.Zlib_iface.lops fz d n rc) (fun _ => HI Y).
Proof.
  intros Y d n. induction n as [|n IH]; intros rc Hok Hb Hl HB HC; cbn [P.Target_rt.run_calls_g].
  - cbn [ubsan_halts.W5P.P.Zlib_iface.lops ubsan_halts.Spec.Target.ops ubsan_halts.Spec.ZTarget.ret]. apply
    mspec_fo_ret. intros s mo H. exact H.
  - cbn [ubsan_halts.W5P.P.Zlib_iface.lops ubsan_halts.Spec.Target.ops ubsan_halts.Spec.ZTarget.ret
    ubsan_halts.Spec.ZTarget.bind ubsan_halts.Spec.ZTarget.out_stdout].
    eapply mspec_fo_bind; [exact (HFZ Y d Hok Hb Hl HB HC)|]. intros rc'.
    apply mspec_fo_pointwise. intros s mo [-> HY].
    eapply mspec_fo_bind.
    + eapply mspec_fo_pre; [apply out_stdout_spec|]. intros s' mo' [-> ->]. exact HY.
    + intros u. cbv beta. apply IH; assumption.
Qed.

(** target_run: the payload's copy, the calls, the copy's free *)
Lemma run_spec : forall buf cap cfg d, capok cap -> FOK d -> Forall (fun c => 0 <= c < 256) d ->
  zlength d < ubsan_halts.W5P.P.Driver_rt.MAX_INPUT ->
  mspec_fo (HI [(buf, cap)]) (P.Target_rt.run_g fz cfg d) (fun _ => HI [(buf, cap)]).
Proof.
  intros buf cap cfg d Hcap Hok Hb Hl. pose proof (capok_rng cap Hcap) as Hcr. unfold
    ubsan_halts.W5P.P.Driver_rt.MAX_INPUT in Hcr, Hl.
  assert (Hd0 : 0 <= zlength d) by (unfold zlength; lia).
  unfold P.Target_rt.run_g, P.Target_rt.target_run_g. cbv zeta. cbn [ubsan_halts.W5P.P.Zlib_iface.lops
    ubsan_halts.Spec.Target.ops ubsan_halts.Spec.ZTarget.ret ubsan_halts.Spec.ZTarget.bind
    ubsan_halts.Spec.ZTarget.lib_malloc ubsan_halts.Spec.ZTarget.lib_free].
  eapply (mspec_fo_bind _ _ _ (fun a s mo => match a with
      | None => False
      | Some None => HI [(buf, cap)] s mo
      | Some (Some p) => HI [(p, zlength d); (buf, cap)] s mo end)).
  { apply mspec_fo_if; intros E.
    - apply mspec_fo_ret. intros s mo H. exact H.
    - apply Z.eqb_neq in E. eapply mspec_fo_bind.
      + apply RtHeapFO.mspec_fo_of_mspec. apply HI_malloc; [lia| unfold hsumB; cbn [fold_right fst snd]; lia|].
        cbn [length]. lia.
      + intros r. apply mspec_fo_pointwise. intros s1 mo1 (p & -> & Hh1). apply mspec_fo_ret.
        intros s mo [-> ->]. exact Hh1. }
  intros [[p|]|]; cbv beta iota.
  - eapply mspec_fo_bind.
    + apply run_calls_spec; [exact Hok| exact Hb| unfold ubsan_halts.W5P.P.Driver_rt.MAX_INPUT; exact Hl| |].
      * unfold hsumB. cbn [fold_right fst snd]. lia.
      * cbn [length]. lia.
    + intros rc. cbn [ubsan_halts.Spec.Target.lib_free_opt]. eapply mspec_fo_seq.
      * apply RtHeapFO.mspec_fo_of_mspec. apply HI_free.
      * intros _. apply mspec_fo_ret. intros s mo H. exact H.
  - eapply mspec_fo_bind.
    + apply run_calls_spec; [exact Hok| exact Hb| unfold ubsan_halts.W5P.P.Driver_rt.MAX_INPUT; exact Hl| |].
      * unfold hsumB. cbn [fold_right fst snd]. lia.
      * cbn [length]. lia.
    + intros rc. cbn [ubsan_halts.Spec.Target.lib_free_opt]. eapply mspec_fo_seq.
      * apply mspec_fo_ret. intros s mo H. exact H.
      * intros _. apply mspec_fo_ret. intros s mo H. exact H.
  - intros s mo [].
Qed.

(** main: usage, the read, the header checks, the run, the read buffer's free.  lps #2049: the input name resolves to a
    folder or a file (the launch premise of [read_all_spec]); the harness law at the bytes of every inode *)
Theorem main_spec : forall (Cw : list byte) argv,
  (Z.of_nat (length argv) = 2 -> zlength (nth 1 argv []) < 2 ^ 62 /\ path_okZ (nth 1 argv [])) ->
  zlength (nth 0 argv []) < 2 ^ 62 ->
  (Z.of_nat (length argv) = 2 -> map (Z_to_bv 8) (nth 1 argv []) <> [] ->
     (length (map (Z_to_bv 8) (nth 1 argv [])) < path_max)%nat -> ores_safe (in_res F Cw (nth 1 argv []))) ->
  (forall ino, zlength (u8s_of_bytes (fs_ino_data F ino)) < ubsan_halts.W5P.P.Driver_rt.MAX_INPUT ->
     FOK (payload_of (u8s_of_bytes (fs_ino_data F ino)))) ->
  mspec_fo (fun s mo => hk2_H BUD NLIVE K [] Gso s mo /\ m_fds mo = fds0 /\ m_fs mo = F /\ m_cwd mo = Cw
                        /\ NoAsan.ZL2.RtMNodes.PINS mo)
    (ubsan_halts.W5P.P.Driver_rt.main_model ubsan_halts.W5P.P.Driver_rt.io raw_malloc raw_free
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtMainUStmt.PSTAGE_U alloc_init
      (P.Target_rt.run_g fz) alloc_count argv)
    (fun _ s mo => exists X, hk2_H BUD NLIVE K X Gok s mo).
Proof using All.
  intros Cw argv Hargv H0 Hres Hfok. unfold ubsan_halts.W5P.P.Driver_rt.main_model.
  apply mspec_fo_if; intros C.
  { eapply mspec_fo_seq.
    - apply RtHeapFO.mspec_fo_of_mspec. eapply mspec_pre; [apply (diag_exit [] (DUsage (nth 0 argv [])) H0)|].
      intros s mo (H & _). exact H.
    - intros _. apply mspec_fo_ret. intros s mo H. exact H. }
  apply Bool.negb_false_iff in C. apply Z.eqb_eq in C. destruct (Hargv C) as [Hp Hok].
  eapply mspec_fo_bind;
    [apply RtHeapFO.mspec_fo_of_mspec; exact (read_all_spec F Cw (nth 1 argv []) fds0 Hp Hok fds0_free (Hres C))|].
  intros [|b c]; cbv beta iota.
  - apply mspec_fo_ret. intros s mo H. exact H.
  - apply mspec_fo_pointwise. intros s0 mo0 (cap & ino & Hh0 & Hfs0 & Hx0 & -> & Hlen & Hcap & Hp0).
    cbv zeta.
    assert (Hfree : mspec_fo (fun s mo => s = s0 /\ mo = mo0) (raw_free b) (fun _ s mo => exists X, hk2_H BUD NLIVE K X Gok s mo)).
    { apply RtHeapFO.mspec_fo_of_mspec. eapply mspec_conseq; [apply (hk2_free BUD NLIVE K [] Gok b cap Gok_frame)| |].
      - intros s mo [-> ->]. exact (Gso_Gok _ _ _ Hh0).
      - intros u s mo H. exists []. exact H. }
    apply mspec_fo_if; intros C1.
    { eapply mspec_fo_seq.
      - apply RtHeapFO.mspec_fo_of_mspec. eapply mspec_conseq; [apply (diag_spec [(b, cap)] DShortHdr I)| |].
        + intros s mo [-> ->]. exact (Gso_Gok _ _ _ Hh0).
        + intros u s mo H. exact H.
      - intros _. eapply mspec_fo_seq.
        + apply RtHeapFO.mspec_fo_of_mspec. apply (hk2_free BUD NLIVE K [] Gok b cap Gok_frame).
        + intros _. apply mspec_fo_ret. intros s mo H. exists []. exact H. }
    apply mspec_fo_if; intros C2.
    { eapply mspec_fo_seq.
      - apply RtHeapFO.mspec_fo_of_mspec. eapply mspec_conseq; [apply (diag_spec [(b, cap)] DCfgOverrun I)| |].
        + intros s mo [-> ->]. exact (Gso_Gok _ _ _ Hh0).
        + intros u s mo H. exact H.
      - intros _. eapply mspec_fo_seq.
        + apply RtHeapFO.mspec_fo_of_mspec. apply (hk2_free BUD NLIVE K [] Gok b cap Gok_frame).
        + intros _. apply mspec_fo_ret. intros s mo H. exists []. exact H. }
    unfold alloc_init.
    eapply mspec_fo_seq with (R := HI [(b, cap)]).
    { apply mspec_fo_ret. intros s mo [-> ->]. pose proof (Gso_Gok _ _ _ Hh0) as Hk0.
      split; [apply (hk2_reG _ _ _ _ _ _ _ _ Hk0); split; [exact (hk2_G _ _ _ _ _ _ _ Hk0)| exact Hp0]|].
      split; [exact Hfs0| exact Hx0]. }
    intros _.
    eapply mspec_fo_bind.
    { apply run_spec; [exact Hcap| exact (Hfok ino Hlen)| apply Forall_skipn'; apply u8s_bytes|].
      pose proof (zlength_skipn_le (Z.to_nat (6 + Z.land (le16 (u8s_of_bytes (fs_ino_data F ino))) 0x7fff))
                    (u8s_of_bytes (fs_ino_data F ino))). lia. }
    intros st.
    eapply mspec_fo_bind with (Q1 := fun _ => HI [(b, cap)]).
    { destruct (Z.testbit _ 15).
      - eapply (mspec_fo_bind _ _ _ (fun _ => HI [(b, cap)]));
          [unfold alloc_count; apply mspec_fo_ret; intros s mo H; exact H|].
        intros n. apply mspec_fo_ret. intros s mo H. exact H.
      - apply mspec_fo_ret. intros s mo H. exact H. }
    intros st'. eapply mspec_fo_seq.
    + apply RtHeapFO.mspec_fo_of_mspec. eapply mspec_pre; [apply (hk2_free BUD NLIVE K [] Gok b cap Gok_frame)|].
      intros s mo (H & _). apply (hk2_reG _ _ _ _ _ _ _ _ H). exact (proj1 (hk2_G _ _ _ _ _ _ _ H)).
    + intros _. apply mspec_fo_ret. intros s mo H. exists []. exact H.
Qed.

End Main.

(** the exit: stdout's flush, then the exit node (no step) *)
Lemma exit_spec : forall code,
  mspec (fun s mo => exists X, hk2_H BUD NLIVE K X Gok s mo) (Driver.exit_model (Driver.io_S ps_so set_so_ps) code)
    (fun _ _ _ => False).
Proof using All.
  intros code. unfold Driver.exit_model.
  eapply mspec_seq with (R := fun s mo => exists X, hk2_H BUD NLIVE K X Gok s mo).
  - cbn [io_exit Driver.io_S]. apply (MStdio.stdout_exit_flush_R ps_so set_so_ps).
    + intros s mo (X & H). exact (hk2_G _ _ _ _ _ _ _ H).
    + intros s mo v (X & H) Hv. exists X. apply (KO _ _ s); [exact H| reflexivity| reflexivity| exact Hv].
    + intros v s. reflexivity.
  - intros _. apply mspec_sys. intros s mo _. split; [exact I|]. intros rsp mo' evs Hst.
    destruct (nstep_exit_none _ _ _ _ _ Hst).
Qed.

End Drv.
