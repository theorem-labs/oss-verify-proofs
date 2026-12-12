(** * ZL2W.RtWireTop
    The round-trip wiring, S1 + S2 composed (the machine half is ZL2W/RtWire14): the plain round-trip image halts
    (FOCore.halts_core at forced_only_cfg, every exit status) from these laws, each a Section hypothesis here:
    - [K]: a count-aware heap kit (RtHeapInst2.rt_heap_kit2) at a budget of at least 2^31 bytes and at least 18
      live blocks, under every Ceiling, with the instance's three facts [KM] / [KI] / [KO];
    - [HFZ]: the harness law of RtWireModel at every fuel and file system, for the payloads [FOK] covers
      (RtMFoSF's memory and file modes);
    - [HRT]: every byte payload below MAX_INPUT is covered at some fuel (the round trip's RT_MODEL, at zoU);
    - [HMO]: a payload covered at a fuel is covered at every larger fuel;
    - [LC_RT]: lps #2049, the LAUNCH PREMISE of the driver's open (a lemma hypothesis until #2049's launch clauses
      land): at every valid input, the input name argv[1] resolves to a folder or a file ([RtWireModel.in_res],
      [Nodes.ores_safe]).
    The machine half is RtWire14.rt_halts_core_of_model; the model half is RtWireModel.main_spec / exit_spec, with
    the startup's set_tid and the heap's entry (RtHeapKit.hk_init) here. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Specs Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Lib.MState asan_agrees.Lib.ITree asan_agrees.Lib.Nodes asan_agrees.Lib.Decode asan_agrees.Lib.Ceiling plain_halts.Lib.NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.FO.FOCore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts Require Import TopLevel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Spec.Prelim asan_agrees.Spec.Monad asan_agrees.Spec.MSafe asan_agrees.Spec.Stdio asan_agrees.Spec.Driver asan_agrees.Spec.Malloc plain_halts.Spec.Prog plain_halts.Spec.KInv plain_halts.Spec.Unforced.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2 Require Import MSafeFORt RtHeapKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2W Require Import RtHeapInst2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.LBC Require Import LB_Alloc2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2W.RtWire14.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2W.RtWireModel.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtImage.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2W.RtHeapFO.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.P.Driver_rt.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtMSpec.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2W.RtCuSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_agrees.World.Src_zlib_compress_roundtrip_full_fuzzer_repro.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Module W := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2W.RtWire14.
Module WM := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2W.RtWireModel.
Module RI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtImage.
Module HFO := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2W.RtHeapFO.
Module DR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.P.Driver_rt.
Module RMS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtMSpec.
Module CS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2W.RtCuSpec.

Local Notation psegs := RI.rt_psegs.
Local Notation PC := Src_zlib_compress_roundtrip_full_fuzzer_repro.M.init_pc.
Local Notation PH := Src_zlib_compress_roundtrip_full_fuzzer_repro.M.phdrs.

(** the harness at fuel [fuel] (RtWire131.rt_run's argument) *)
Definition fzr {CE__ : Ceiling} (fuel : nat) : list Z -> Monad.M PState Z := RMS.rt_prog_s CS.cu_spec CS.u2win_spec fuel.

Lemma resv_facts : 0 < reserved_top (segments_reserved psegs)
  /\ reserved_top (segments_reserved psegs) + brk_aslr_max + 4 * PGSZ <= 0x7fff7f800000
  /\ reserved_top (segments_reserved psegs) + brk_aslr_max <= 2 ^ 33.
Proof.
  split; [apply Z.ltb_lt; vm_compute; reflexivity|].
  split; apply Z.leb_le; vm_compute; reflexivity.
Qed.

Lemma map_Z_to_bv_unsigned : forall a : list byte, map (Z_to_bv 8) (map bv_unsigned a) = a.
Proof.
  induction a as [|x a IH]; [reflexivity|]. cbn [map]. rewrite IH. f_equal.
  apply bv_eq. rewrite Z_to_bv_unsigned. apply bv_wrap_small. apply bv_unsigned_in_range.
Qed.

Lemma zlength_map_bv : forall a : list byte, zlength (map bv_unsigned a) = Z.of_nat (length a).
Proof. intros a. unfold zlength. rewrite length_map. reflexivity. Qed.

(** valid_argv gives main's argument facts *)
Lemma argv_facts : forall argv, valid_argv argv ->
  (Z.of_nat (length (argv_Z argv)) = 2 ->
     zlength (nth 1 (argv_Z argv) []) < 2 ^ 62 /\ path_okZ (nth 1 (argv_Z argv) []))
  /\ zlength (nth 0 (argv_Z argv) []) < 2 ^ 62.
Proof.
  intros argv (_ & _ & HL & _ & HP).
  assert (Hn : forall i, zlength (nth i (argv_Z argv) []) < 2 ^ 62).
  { intros i. unfold argv_Z. change (@nil Z) with (map bv_unsigned (@nil byte)). rewrite map_nth.
    rewrite zlength_map_bv. destruct (nth_in_or_default i argv []) as [Hin| ->]; [|cbn; lia].
    pose proof (proj1 (Forall_forall _ _) HL _ Hin) as Hb. cbv beta in Hb. lia. }
  split; [| exact (Hn 0%nat)]. intros H2. split; [exact (Hn 1%nat)|].
  unfold argv_Z in *. rewrite length_map in H2.
  destruct argv as [|a0 [|a1 [|a2 r]]]; cbn [length] in H2; try lia.
  cbn [tl] in HP. inversion HP as [|x l Hx _]; subst. cbn [nth map]. unfold path_okZ.
  rewrite map_Z_to_bv_unsigned. exact Hx.
Qed.

(** the launch premise of the driver's open (a lemma hypothesis until lps #2049's launch clauses land): at every
    valid input, the input name argv[1] resolves to a folder or a file *)
Definition LC_RT_prop : Prop := forall inp, valid_input inp ->
  map (Z_to_bv 8) (nth 1 (argv_Z (in_argv inp)) []) <> [] ->
  (length (map (Z_to_bv 8) (nth 1 (argv_Z (in_argv inp)) [])) < path_max)%nat ->
  ores_safe (WM.in_res (in_fs inp) (in_cwd inp) (nth 1 (argv_Z (in_argv inp)) [])).

Section Top.
Variable BUD : Z.
Variable NLIVE : Z.
Hypothesis BUD_ok : 2 ^ 31 <= BUD.
Hypothesis NL_ok : 18 <= NLIVE.
Variable K : forall CE : Ceiling, @rt_heap_kit2 CE BUD NLIVE.

Variable FOK : Fs -> nat -> list Z -> Prop.
Hypothesis HFZ : forall (CE : Ceiling) (F : Fs) (fuel : nat) (Y : list (bptr * Z)) (d : list Z),
  FOK F fuel d -> Forall (fun c => 0 <= c < 256) d -> zlength d < DR.MAX_INPUT -> hsumB Y + 2 ^ 30 <= BUD ->
  Z.of_nat (length Y) + 16 <= NLIVE ->
  mspec_fo (@WM.HI CE BUD NLIVE (K CE) F Y) (fzr fuel d) (fun r s mo => r = 0 /\ @WM.HI CE BUD NLIVE (K CE) F Y s mo).
Hypothesis HRT : forall F d, Forall (fun c => 0 <= c < 256) d -> zlength d < DR.MAX_INPUT -> exists fuel, FOK F fuel d.
Hypothesis HMO : forall F f1 f2 d, (f1 <= f2)%nat -> FOK F f1 d -> FOK F f2 d.
Hypothesis LC_RT : LC_RT_prop.

(** one fuel for the bytes of every inode: an inode's bytes are those of a row of the inode table, or the empty
    file (Fs.fs_inode), so finitely many payloads occur; [HRT] covers each at some fuel and [HMO] keeps it *)
Lemma fuel_all_inodes : forall F, exists fuel, forall ino, zlength (u8s_of_bytes (fs_ino_data F ino)) < DR.MAX_INPUT ->
  FOK F fuel (WM.payload_of (u8s_of_bytes (fs_ino_data F ino))).
Proof.
  intros F.
  assert (ONE : forall dat : list byte, exists fuel, zlength (u8s_of_bytes dat) < DR.MAX_INPUT ->
            FOK F fuel (WM.payload_of (u8s_of_bytes dat))).
  { intros dat. destruct (Z_lt_dec (zlength (u8s_of_bytes dat)) DR.MAX_INPUT) as [Hl|Hl].
    - destruct (HRT F (WM.payload_of (u8s_of_bytes dat))) as [fuel Hf].
      + apply WM.Forall_skipn'. apply WM.u8s_bytes.
      + unfold WM.payload_of.
        pose proof (WM.zlength_skipn_le (Z.to_nat (6 + Z.land (le16 (u8s_of_bytes dat)) 0x7fff))
                      (u8s_of_bytes dat)). lia.
      + exists fuel. intros _. exact Hf.
    - exists 0%nat. intros Hl'. contradiction. }
  assert (MANY : forall L : list (list byte), exists fuel, forall dat, In dat L ->
            zlength (u8s_of_bytes dat) < DR.MAX_INPUT -> FOK F fuel (WM.payload_of (u8s_of_bytes dat))).
  { induction L as [|dat L IH].
    - exists O. intros dat [].
    - destruct (ONE dat) as (f1 & E1). destruct IH as (f2 & E2).
      exists (Nat.max f1 f2). intros dat' [<- | Hin] Hl.
      + apply (HMO F f1); [lia| exact (E1 Hl)].
      + apply (HMO F f2); [lia| exact (E2 dat' Hin Hl)]. }
  destruct (MANY ([] :: map (fun e => ino_data (snd e)) (fs_inodes F))) as (fuel & Hf).
  exists fuel. intros ino. apply (Hf (fs_ino_data F ino)).
  unfold fs_ino_data, fs_inode. destruct (itab_find (fs_inodes F) ino) as [n|] eqn:E; [right| left; reflexivity].
  apply in_map_iff. exists (ino, n). split; [reflexivity|].
  revert E. generalize (fs_inodes F) as t. intros t E.
  induction t as [|[j m] t IH]; cbn [itab_find] in E; [discriminate E|].
  destruct (Z.eqb ino j) eqn:Ej.
  - injection E as <-. apply Z.eqb_eq in Ej. subst j. left. reflexivity.
  - right. exact (IH E).
Qed.

(** S2 at one entry: the whole model is forced-only from lps's initial model *)
Theorem rt_whole_fo : forall lim en inp, LIM2 <= lim ->
  valid_entry (mkImage psegs PC PH) en inp -> valid_input inp ->
  exists fuel,
    mspec_fo (fun s mo => s = ps_init (reservedZ psegs) /\ mo = mo0 psegs lim en inp)
      (@W.rt_whole (ceiling_of_sp (bv_unsigned (en_sp en))) fuel (in_argv inp)) (fun _ _ _ => False).
Proof using All.
  intros lim [sp brk mbase draw] inp Hlim VE VI. cbn [en_sp].
  rewrite (valid_entry_sv48 _ _ _ (valid_input_va_size _ VI)) in VE.
  destruct VE as (VSP & VBRK & VMB & _).
  pose proof VI as (VARGV & _ & VIM & _ & _ & _ & _ & _ & _ & _ & _ & RDR & _).
  set (CE0 := ceiling_of_sp (bv_unsigned sp)).
  assert (CEQ : @alloc_ceiling CE0 = bv_unsigned sp - stack_max_size).
  { subst CE0. destruct VSP as (SPL & SPH & SP16). unfold sp_window_lo, sp_window_hi in *.
    rewrite (ceiling_of_sp_eq (bv_unsigned sp)) by lia. unfold stack_max_size. lia. }
  set (F := in_fs inp). set (argv := in_argv inp).
  destruct (fuel_all_inodes F) as [fuel Hfuel]. exists fuel.
  set (mo0' := mo0 psegs lim (mkEntry sp brk mbase draw) inp).
  unfold W.rt_whole.
  eapply (mspec_fo_bind _ _ _ (fun _ s mo => s = ps_init (reservedZ psegs)
            /\ exists t, mo = with_tid (Z_to_bv 64 t) mo0' /\ 0 < t < PID_MAX_ENVELOPE)).
  { apply mspec_fo_sys. intros s mo [-> ->]. split; [exact I|]. intros rsp mo' evs Hst.
    cbn [nstep_rt] in Hst.
    destruct (nstep_dec_set_tid mo0' rsp mo' evs (minv_init _ _ _ _ _ _ RDR VIM) Hst) as (_ & t & Hdec & Ht & Hcase).
    exists t. split; [exact Hdec|]. split; [reflexivity|].
    destruct Hcase as [[Htid _]|[_ ->]].
    - unfold mo0', mo0 in Htid.
      (* the vDSO setter keeps the process subsystem: the thread id is the initial model's *)
      change (m_tid (with_vdso _ ?mm)) with (m_tid mm) in Htid.
      rewrite m_tid_init_model in Htid. discriminate Htid.
    - exists t. split; [reflexivity| exact Ht]. }
  intros u. apply mspec_fo_pointwise. intros s mo (-> & t & -> & Ht).
  unfold W.rt_main_exit. eapply mspec_fo_bind.
  - eapply mspec_fo_pre.
    + destruct (argv_facts argv VARGV) as [Ha1 Ha0].
      exact (@WM.main_spec CE0 BUD NLIVE (K CE0) BUD_ok NL_ok (hk2_model _ _ (K CE0)) (hk2_minv _ _ (K CE0))
               (hk2_other _ _ (K CE0)) F (fzr fuel) (FOK F fuel)
               (fun Y d H1 H2 H3 H4 H5 => HFZ CE0 F fuel Y d H1 H2 H3 H4 H5) (in_cwd inp) (argv_Z argv) Ha1 Ha0
               (fun _ => LC_RT inp VI) Hfuel).
    + intros s' mo' [-> ->].
      split; [| split; [unfold mo0', mo0; rewrite m_fds_with_tid;
                        change (m_fds (with_vdso _ ?mm)) with (m_fds mm); rewrite m_fds_init_model; reflexivity
                       | split; [unfold mo0', mo0; rewrite m_fs_with_tid;
                                 change (m_fs (with_vdso _ ?mm)) with (m_fs mm); rewrite m_fs_init_model; reflexivity
                                | split; [unfold mo0', mo0; reflexivity| unfold mo0', mo0; exact (Forall_nil _)]]]].
      apply (hk2_init BUD NLIVE (K CE0)); [| reflexivity].
      destruct resv_facts as (R1 & R2 & R3). pose proof (@alloc_ceiling_ge CE0) as Hge.
      exists brk, mbase, sp, lim, inp, (Z_to_bv 64 t). eexists.
      split; [reflexivity|]. split; [rewrite unsigned_lit by (unfold PID_MAX_ENVELOPE in *; lia); exact Ht|].
      split; [exact VBRK|]. split; [exact R1|]. split; [lia|]. split; [lia|]. split; [exact R3|]. split; [exact Hlim|]. split; [exact (proj1 VMB)|]. split; [exact RDR| exact VIM].
  - intros code. apply HFO.mspec_fo_of_mspec.
    exact (@WM.exit_spec CE0 BUD NLIVE (K CE0) BUD_ok NL_ok (hk2_model _ _ (K CE0)) (hk2_minv _ _ (K CE0))
             (hk2_other _ _ (K CE0)) code).
Qed.

(** S1 + S2: the plain image halts *)
Theorem rt_halts_core_of_laws : forall lim, LIM2 <= lim ->
  halts_core forced_only_cfg lim AnyExit.codes (mkImage psegs PC PH).
Proof using All.
  intros lim Hlim. apply W.rt_halts_core_of_model. intros en inp Hve Hvi.
  destruct (rt_whole_fo lim en inp Hlim Hve Hvi) as [fuel Hw]. exists fuel.
  apply etwf_fo_leaves. exact (Hw _ _ (conj eq_refl eq_refl)).
Qed.

(** the graded halts_plain row's budget (its skeleton: Equivalence.ShippedBudgets.lim_source = lps State's
    source_alloc_limit = 0x400000000, 16 GiB) meets the heap entry's premise, by computation (the live heap's
    KLIM + SMALLREQ, and the count-based copy's LIM2 = 2^33 + 2^24) *)
Lemma lim_source_ok : KLIM + SMALLREQ <= Equivalence.ShippedBudgets.lim_source.
Proof. unfold KLIM, SMALLREQ, Equivalence.ShippedBudgets.lim_source, source_alloc_limit. lia. Qed.
Lemma lim2_source_ok : LIM2 <= Equivalence.ShippedBudgets.lim_source.
Proof. pose proof LIM2_le_2p34. unfold Equivalence.ShippedBudgets.lim_source, source_alloc_limit. lia. Qed.

Corollary rt_halts_core_shipped :
  halts_core forced_only_cfg Equivalence.ShippedBudgets.lim_source AnyExit.codes (mkImage psegs PC PH).
Proof using All. exact (rt_halts_core_of_laws _ lim2_source_ok). Qed.

End Top.
