(* ONE START's start facts
   MokA.mok_startA, and the start's accounting ITreeAU2.acct_ok, at
   - A0 := the page-aligned words of the start-up's allowed intervals (allow_of ASHOFF V asan_vis, am_mat's set) and
     of the allocator space's shadow band (j2p_fp's last-but-two range: the ledger's lazy HighShadow, which asan_vis does
     not list - it lists only the space's extra page);
   - RNG0 := nw (ExecF.fp_ok (m_vm_lazy mo) A0) (MokInvA's K17 my_nw): only items in [0, 2^64).
   Every j2p_fp range lies inside one interval of A0's list ([rng_a0]), so it holds at fp_ok lazy or not, and at nw of it
   ([j2p_fp_nw]).
   Premises: MOK_A's (j2at, ATOP) and HFIT, the run's bound that the initial stack image fits below 2^47
   (A_j2pStack.fits_of_valid; AsanTopI has it): the argv strings' shadow window must end inside the stack's allowed
   interval, which stops at 2^47.
   [acct_startA]: A0 has at most A0_PAGES pages (asan_abytes / 4096 + 2^22 + 3), so acct_ok holds at any NMAX at or above
   that whose pages fit under the limit beside the eager bytes; [a0_fits]: A0_PAGES itself fits under
   target_alloc_limit. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require Import MainExport MainFactsAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require MainEntry.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import MState Mem Nodes RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import AcctCore ExecF ModelX.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ITreeAU2 NodesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase ALayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_j2pBase A_j2pStack A_j2pLay A_j2pRep4 A_j2pRep5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_j2pHeap A_j2pMain AsanTopDefs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(** the allocator space's shadow band (j2p_fp's range at shad space_beg - 4096), page-rounded *)
Definition sps_iv (L : ABase.alayout) : Z * Z :=
  (MainExport.pagedown (shad (ABase.al_space_beg L) - 4096),
   MainExport.pageup (shad (ABase.al_space_beg L) - 4096 + (shlen K_SPACE_SIZE + 4096))).

(** A0's interval list: the start-up's allowed intervals and that band *)
Definition al0 (V : nat -> Z) (L : ABase.alayout) : list (Z * Z) :=
  allow_of MainEntry.ASHOFF V asan_vis ++ [sps_iv L].

(** the allowed set of an interval list: its page-aligned words inside one interval *)
Definition a0of (AL : list (Z * Z)) : ITreeAU2.alw := fun p => bv_unsigned p mod 4096 = 0 /\ aallowed AL p.

(** the closed bound on A0's page count: the start-up's allowed bytes, and 2^34 + 2 pages of band *)
Definition A0_PAGES : Z := asan_abytes / 4096 + 4194307.

Lemma a0_fits : asan_eager + A0_PAGES * 4096 <= target_alloc_limit.
Proof. vm_compute. discriminate. Qed.

Lemma shlen_space : shlen K_SPACE_SIZE = 17179869184.
Proof. reflexivity. Qed.

Lemma ivz_bytes_app : forall l1 l2, ivz_bytes (l1 ++ l2) = ivz_bytes l1 + ivz_bytes l2.
Proof. induction l1 as [|iv r IH]; intros l2; cbn; [reflexivity | rewrite IH; ring]. Qed.

(** a range inside one interval of a well-formed list is a range of fp_ok at its allowed set *)
Lemma rng_a0 : forall lz AL lo len iv, ivz_wf AL -> In iv AL -> fst iv <= lo -> lo + len <= snd iv ->
  0 <= lo -> lo + len <= 2 ^ 64 -> rng (fp_ok lz (a0of AL)) lo len.
Proof.
  intros lz AL lo len iv W I L1 L2 H0 H1. apply rng_fp_ok_allowed; [exact H0 | exact H1|].
  intros p (z & Hz & ->). pose proof (proj1 (Forall_forall _ _) W iv I) as (W1 & W2 & W3).
  unfold a0of, aallowed, page_base_of, page_size.
  rewrite !Z_to_bv_unsigned, !bv_wrap_small by (unfold bv_modulus; Z.div_mod_to_equations; lia).
  split; [Z.div_mod_to_equations; lia|]. exists iv. split; [exact I|]. Z.div_mod_to_equations. lia.
Qed.

Lemma allow_in_app : forall shoff V vis bn, In bn vis ->
  In (MainExport.pagedown (zv V (fst bn)), MainExport.pageup (zv V (fst bn) + zv V (snd bn))) (allow_of shoff V vis).
Proof. intros shoff V vis bn H. unfold allow_of. apply in_flat_map. exists bn. split; [exact H | left; reflexivity]. Qed.

Lemma allow_in_shd : forall shoff V vis bn, In bn vis ->
  In (MainExport.pagedown (shoff + zv V (fst bn) / 8), MainExport.pageup (shoff + (zv V (fst bn) + zv V (snd bn)) / 8))
     (allow_of shoff V vis).
Proof.
  intros shoff V vis bn H. unfold allow_of. apply in_flat_map. exists bn. split; [exact H | right; left; reflexivity].
Qed.

(** a range inside an asan_vis entry, or inside its shadow *)
Lemma rng_vis : forall lz V L bn lo len, In bn asan_vis -> ivz_wf (al0 V L) ->
  zv V (fst bn) <= lo -> lo + len <= zv V (fst bn) + zv V (snd bn) -> 0 <= lo -> lo + len <= 2 ^ 64 ->
  rng (fp_ok lz (a0of (al0 V L))) lo len.
Proof.
  intros lz V L bn lo len I W L1 L2 H0 H1.
  apply (rng_a0 lz (al0 V L) lo len _ W (in_or_app _ _ _ (or_introl (allow_in_app MainEntry.ASHOFF V asan_vis bn I))));
    cbn [fst snd]; unfold MainExport.pagedown, MainExport.pageup; Z.div_mod_to_equations; lia.
Qed.

Lemma rng_vis_shd : forall lz V L bn lo len, In bn asan_vis -> ivz_wf (al0 V L) ->
  MainEntry.ASHOFF + zv V (fst bn) / 8 <= lo -> lo + len <= MainEntry.ASHOFF + (zv V (fst bn) + zv V (snd bn)) / 8 ->
  0 <= lo -> lo + len <= 2 ^ 64 -> rng (fp_ok lz (a0of (al0 V L))) lo len.
Proof.
  intros lz V L bn lo len I W L1 L2 H0 H1.
  apply (rng_a0 lz (al0 V L) lo len _ W (in_or_app _ _ _ (or_introl (allow_in_shd MainEntry.ASHOFF V asan_vis bn I))));
    cbn [fst snd]; unfold MainExport.pagedown, MainExport.pageup; Z.div_mod_to_equations; lia.
Qed.

(** the space's shadow band *)
Lemma rng_sps : forall lz V L, ivz_wf (al0 V L) -> 0 <= shad (ABase.al_space_beg L) - 4096 ->
  shad (ABase.al_space_beg L) - 4096 + (shlen K_SPACE_SIZE + 4096) <= 2 ^ 64 ->
  rng (fp_ok lz (a0of (al0 V L))) (shad (ABase.al_space_beg L) - 4096) (shlen K_SPACE_SIZE + 4096).
Proof.
  intros lz V L W H0 H1. apply (rng_a0 lz (al0 V L) _ _ (sps_iv L) W); [apply in_or_app; right; left; reflexivity | | |
    exact H0 | exact H1]; unfold sps_iv, MainExport.pagedown, MainExport.pageup; cbn [fst snd]; Z.div_mod_to_equations; lia.
Qed.

Lemma al0_wf : forall V L, ivz_wf (allow_of MainEntry.ASHOFF V asan_vis) -> ivz_wf (al0 V L).
Proof.
  intros V L W. unfold al0, ivz_wf. apply Forall_app. split; [exact W|]. constructor; [|constructor].
  unfold sps_iv, MainExport.pagedown, MainExport.pageup. cbn [fst snd]. rewrite shlen_space.
  Z.div_mod_to_equations. lia.
Qed.

(** the asan_vis entries j2p_fp's ranges lie in *)
Definition bn_stk : zexp * zexp :=
  (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZMul (ZLit 4096) (ZV 10))) (ZLit (-8388608)),
   ZAdd (ZAdd (ZMul (ZLit (-32768)) (ZV 0)) (ZMul (ZLit (-4096)) (ZV 10))) (ZLit 140737496743936)).
(* the program image's entry: the ONE entry of asan_vis_app with a literal base and a literal size,
   read off the list *)
Definition vis_litlit (p : zexp * zexp) : bool := match p with (ZLit _, ZLit _) => true | _ => false end.
Definition bn_img : zexp * zexp :=
  match find vis_litlit asan_vis_app with Some p => p | None => (ZLit 0, ZLit 0) end.
Lemma bn_img_unique : length (filter vis_litlit asan_vis_app) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Definition bn_obj (k : nat) (n : Z) : zexp * zexp := (ZMul (ZLit 4096) (ZV k), ZLit n).
Definition bn_ext : zexp * zexp :=
  (ZAdd (ZAdd (ZMul (ZLit 4096) (ZV 208)) (ZMul (ZLit (-4096)) (ZV 209))) (ZLit 137439019008), ZLit 4096).

Ltac invis := unfold asan_vis; apply in_or_app; left; unfold asan_vis_app; cbn [In];
  repeat (first [left; reflexivity | right]).

(** shadow arithmetic: the shadow maps' offset (one value, three names), shifts as divisions *)
Ltac shz := unfold ShadowA.shadow_of, ShadowA.SHB, shad, shlen;
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF, MainEntry.ASHOFF;
  rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia.

Lemma in_stk : In bn_stk asan_vis. Proof. invis. Qed.
Lemma in_img : In bn_img asan_vis. Proof. invis. Qed.
Lemma in_ext : In bn_ext asan_vis. Proof. invis. Qed.
Lemma in_t : In (bn_obj 227 4096) asan_vis. Proof. invis. Qed.
Lemma in_ctx : In (bn_obj 228 65536) asan_vis. Proof. invis. Qed.
Lemma in_nodes : In (bn_obj 453 1048576) asan_vis. Proof. invis. Qed.
Lemma in_store : In (bn_obj 454 8388608) asan_vis. Proof. invis. Qed.
Lemma in_fake : In (bn_obj 377 11571200) asan_vis. Proof. invis. Qed.
Lemma in_dtls : In (bn_obj 310 4096) asan_vis. Proof. invis. Qed.

(** minvA at the dematerialized start: the three channels, tid 1, no lazy / materialized pages, the sp window *)
(* (the model's minv, as Lib/Nodes.minv_init and J3StartA): + the working folder, the file
   cap and the channel reader; no stack-pointer window. The input's launch facts give the folder's EDir, the
   cap and in_channel_reader = true (NodesEvs.vie_image / vie_reader); the start-up's model must carry the input's
   working folder and channel reader (HCWD / HRDR: the start-up facts). *)
Lemma minvA_demat : forall V sp inp mo, valid_input_either inp ->
  MainEntry.amodel V sp (in_fs inp) (in_cwd inp) (in_channel_reader inp) mo -> NodesA.minvA (AsanTopDefs.demat mo).
Proof.
  intros V sp inp mo HVI AM. split; [|reflexivity].
  (* the working folder and the channel reader come from amodel *)
  pose proof (MainEntry.am_cwd _ _ _ _ AM) as HCWD. pose proof (MainEntry.am_chan _ _ _ _ AM) as HRDR.
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.NodesEvs.vie_image _ HVI)
    as (_ & _ & Hcwd & _ & _ & _ & _ & _ & Hcap & _).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.NodesEvs.vie_reader _ HVI) as Hrd.
  unfold minv.
  change (m_fds (ModelX.strip (AsanTopDefs.demat mo))) with (m_fds mo).
  change (m_tid (ModelX.strip (AsanTopDefs.demat mo))) with (Some (Z_to_bv 64 1)).
  change (m_fs (ModelX.strip (AsanTopDefs.demat mo))) with (m_fs mo).
  change (m_cwd (ModelX.strip (AsanTopDefs.demat mo))) with (m_cwd mo).
  change (m_channel_reader (ModelX.strip (AsanTopDefs.demat mo))) with (m_channel_reader mo).
  rewrite (MainEntry.am_fds _ _ _ _ AM), (MainEntry.am_fs _ _ _ _ AM), HCWD, HRDR.
  repeat split; try reflexivity; try exact Hcwd; try exact Hcap; try exact Hrd.
  all: first
    [ (* the thread id: [repeat split] already took apart [0 < t < PID_MAX_ENVELOPE] *)
      match goal with H : Some _ = Some _ |- _ => injection H as <- end; vm_compute; reflexivity
    | match goal with H : Some _ = Some _ |- _ => injection H as <- end;
      rewrite unsigned_lit by lia; unfold PID_MAX_ENVELOPE; lia
    | intros k c Hk; cbn [fd_lookup] in Hk;
      repeat (destruct (bv_eqb _ k) eqn:E in Hk;
              [apply bv_eqb_eq in E; subst k; vm_compute; reflexivity| clear E]);
      discriminate
    | intros k; intros * Hk; cbn [fd_lookup] in Hk;
      repeat (destruct (bv_eqb _ k) eqn:E in Hk; [discriminate| clear E]); discriminate ].

Qed.

(** (MokInvA's K17 my_nw): the footprint cut to items that do not wrap past 2^64. fp_ok alone
    holds of every (b, 0) and of every b outside [0, 2^64), so RNG0 is [nw] of it *)
Definition nw (R : footprint) : footprint := fun b j => 0 <= b /\ b + Z.of_nat j <= 2 ^ 64 /\ R b j.

Lemma nw_bound : forall R b j, nw R b j -> 0 <= b /\ b + Z.of_nat j <= 2 ^ 64.
Proof. intros R b j (H0 & H1 & _). split; assumption. Qed.

Lemma rng_nw : forall R lo len, rng R lo len -> rng (nw R) lo len.
Proof.
  intros R lo len (H0 & H1 & H2). split; [exact H0|]. split; [exact H1|]. intros b j Hb Hj.
  split; [lia|]. split; [lia| exact (H2 b j Hb Hj)].
Qed.

Lemma footprint_ok_nw : forall lz AL, footprint_ok lz AL (nw (fp_ok lz AL)).
Proof. intros lz AL b j k (_ & _ & Hf) Hk Hb. exact (Hf k Hk Hb). Qed.

Ltac nw_chain H :=
  lazymatch type of H with
  | ?A /\ ?B => let Hx := fresh "Hx" in let Hy := fresh "Hy" in
               destruct H as [Hx Hy]; split; [exact (rng_nw _ _ _ Hx) | nw_chain Hy]
  | _ => exact (rng_nw _ _ _ H)
  end.

Lemma j2p_fp_nw `{rc : runConstT} : forall R usp L argv envp top execfn,
  A_j2pMain.j2p_fp R usp L argv envp top execfn -> A_j2pMain.j2p_fp (nw R) usp L argv envp top execfn.
Proof.
  intros R usp L argv envp top execfn H. unfold A_j2pMain.j2p_fp, CalleeF6a.win_shad_rng in *.
  destruct H as [H0 H]. split; [intros b Hb; split; [lia|]; split; [lia| exact (H0 b Hb)]|].
  nw_chain H.
Qed.

Section MokStartA.
  Context {rc : runConstT}.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : word -> option byte) (mo : Model).
  Hypothesis J : j2at en inp w V m mo.
  Hypothesis HAT : ATOP = bv_unsigned (en_sp en) - stack_max_size.
  (* (K2): A_j2pStack's launch hypotheses, in place of HFIT *)
  Hypothesis HSP : valid_sp (en_sp en).
  Hypothesis HVA : valid_argv (in_argv inp).
  Hypothesis HVE : valid_envp (in_envp inp).
  Hypothesis LOK : entry_launch_ok_va Sv48 (mkEntry (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en)) inp.
  (* (the model's minv; J3StartA's Section J3Start has the same three): the input's launch
     facts, and the working folder and channel reader of the start-up's model at main's entry.
     minvA_start uses them. *)
  Hypothesis HVI : valid_input_either inp.
  (* HCWD / HRDR are no hypotheses: minvA_demat reads them from j_mod's amodel
     (MainEntry.am_cwd / am_chan) *)
  Local Notation usp := (bv_unsigned (en_sp en)).
  Local Notation LL := (AsanTopDefs.L_start en V).

  (** A0 and RNG0 *)
  Definition A0s : ITreeAU2.alw := a0of (al0 V LL).
  Definition RNG0f : footprint := fp_ok (m_vm_lazy mo) A0s.
  Definition RNG0s : footprint := nw RNG0f.   (* no item wraps (MokInvA's my_nw) *)

  Lemma rng0_nw : forall b j, RNG0s b j -> 0 <= b /\ b + Z.of_nat j <= 2 ^ 64.
  Proof. exact (nw_bound RNG0f). Qed.

  Lemma al0_wf_s : ivz_wf (al0 V LL).
  Proof. apply al0_wf. exact (MainEntry.am_allow_wf _ _ _ _ (j_mod _ _ _ _ _ _ J)). Qed.

  (** MAT_A0: every materialized page is in A0 (am_mat) *)
  Lemma mat_A0s : forall p, In p (m_vm_materialized mo) -> A0s p.
  Proof.
    intros p Hp. destruct (MainEntry.am_mat _ _ _ _ (j_mod _ _ _ _ _ _ J) p Hp) as (A & _ & (iv & I & B)).
    split; [exact A|]. exists iv. split; [apply in_or_app; left; exact I | exact B].
  Qed.

  (** FP_J at fp_ok, then at RNG0 *)
  Lemma fp_startF : A_j2pMain.j2p_fp RNG0f usp LL (in_argv inp) (in_envp inp) (ed_top (en_draw en)) (in_execfn inp).
  Proof.
    pose proof (j_alayout_ok en inp w V m mo J HAT A_j2pHeap.A_J2P_U A_j2pHeap.A_J2P_U_len) as AO.
    pose proof (j_space_ok en inp w V m mo J HAT A_j2pHeap.A_J2P_U) as (_ & SO1 & SO2).
    pose proof (j_space en V A_j2pHeap.A_J2P_U) as SB.
    (* (K2): the launch block's bounds, in place of j_sizes *)
    pose proof (MainEntry.launch_bounds en inp HSP HVA HVE LOK) as (S1 & S2 & S3 & S4 & S5).
    pose proof (j_usp en inp w V m mo J) as (U1 & U2).
    pose proof (j_Vsp _ _ _ _ _ _ J) as SP. pose proof (j_V6 _ _ _ _ _ _ J) as E6.
    pose proof (j_V _ _ _ _ _ _ J 6%nat) as B6.
    assert (B6' : 0 <= 16 * V 6%nat <= 4080) by (rewrite E6; Z.div_mod_to_equations; lia).
    pose proof (ALayout.ao_stack _ AO) as OS.
    pose proof (ALayout.ao_t _ AO) as Ot. pose proof (ALayout.ao_ctx _ AO) as Oc.
    pose proof (ALayout.ao_nodes _ AO) as On. pose proof (ALayout.ao_store _ AO) as Os.
    pose proof (ALayout.ao_fake _ AO) as Of. pose proof (ALayout.ao_dtls _ AO) as Od.
    unfold ALayout.aobj in Ot, Oc, On, Os, Of, Od.
    unfold A_j2pMain.j2p_fp, RNG0f, A0s, AsanTopDefs.L_start.
    set (L := jL usp V A_j2pHeap.A_J2P_U) in *.
    assert (W : ivz_wf (al0 V L)) by (apply al0_wf; exact (MainEntry.am_allow_wf _ _ _ _ (j_mod _ _ _ _ _ _ J))).
    assert (Et : ABase.al_t L = 4096 * V 227%nat) by reflexivity.
    assert (Ec : ABase.al_ctx L = 4096 * V 228%nat) by reflexivity.
    assert (En : ABase.al_nodes L = 4096 * V 453%nat) by reflexivity.
    assert (Es : ABase.al_store L = 4096 * V 454%nat) by reflexivity.
    assert (Ef : ABase.al_fake L = 4096 * V 377%nat) by reflexivity.
    assert (Ed : ALayout.al_dtls L = 4096 * V 310%nat) by reflexivity.
    rewrite Et, Ec, En, Es, Ef, Ed in *.
    assert (KS : K_SPACE_SIZE = 137438953472) by reflexivity.
    assert (KE : K_SPACE_EXTRA = 4096) by reflexivity.
    pose proof (total_arg_bytes_nonneg (in_argv inp)) as TA.
    (* j2p_fp's stack ranges start at the floor usp - A_STKW; lia reads it unfolded *)
    unfold MainEntry.A_STKW in *.
    refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _
              (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))))))))))))).
    - (* the empty access *) intros b _ k Hk. clear - Hk. lia.
    - (* main's stack, to al_top *)
      apply (rng_vis _ V L bn_stk); [exact in_stk | exact W | ..]; cbn [bn_stk fst snd zv]; clear - U1 U2 SP E6 B6 B6' S1 S2 S3 S4 S5 TA HAT OS KS KE; lia.
    - (* main's stack, to argv's pointers *)
      apply (rng_vis _ V L bn_stk); [exact in_stk | exact W | ..]; cbn [bn_stk fst snd zv]; clear - U1 U2 SP E6 B6 B6' S1 S2 S3 S4 S5 TA HAT OS KS KE; lia.
    - (* the stack's shadow, to al_top *)
      apply (rng_vis_shd _ V L bn_stk); [exact in_stk | exact W | ..]; cbn [bn_stk fst snd zv]; clear - U1 U2 SP E6 B6 B6' S1 S2 S3 S4 S5 TA HAT OS KS KE; shz.
    - (* the stack's shadow, to usp - 48 *)
      apply (rng_vis_shd _ V L bn_stk); [exact in_stk | exact W | ..]; cbn [bn_stk fst snd zv]; clear - U1 U2 SP E6 B6 B6' S1 S2 S3 S4 S5 TA HAT OS KS KE; shz.
    - (* the image *)
      apply (rng_vis _ V L bn_img); [exact in_img | exact W | ..];
        let x := eval vm_compute in bn_img in change bn_img with x; cbn [fst snd zv]; clear - U1 U2 SP E6 B6 B6' S1 S2 S3 S4 S5 TA HAT OS KS KE; lia.
    - (* the image's shadow *)
      apply (rng_vis_shd _ V L bn_img); [exact in_img | exact W | ..];
        let x := eval vm_compute in bn_img in change bn_img with x; cbn [fst snd zv]; clear - U1 U2 SP E6 B6 B6' S1 S2 S3 S4 S5 TA HAT OS KS KE; shz.
    - (* the image's start-up range *)
      apply (rng_vis _ V L bn_img); [exact in_img | exact W | ..];
        let x := eval vm_compute in bn_img in change bn_img with x; cbn [fst snd zv]; clear - U1 U2 SP E6 B6 B6' S1 S2 S3 S4 S5 TA HAT OS KS KE; lia.
    - (* al_t *)
      apply (rng_vis _ V L (bn_obj 227 4096)); [exact in_t | exact W | ..]; cbn [bn_obj fst snd zv]; clear - Ot; lia.
    - (* al_ctx *)
      apply (rng_vis _ V L (bn_obj 228 65536)); [exact in_ctx | exact W | ..]; cbn [bn_obj fst snd zv]; clear - Oc; lia.
    - (* al_nodes *)
      apply (rng_vis _ V L (bn_obj 453 1048576)); [exact in_nodes | exact W | ..]; cbn [bn_obj fst snd zv]; clear - On; lia.
    - (* al_store *)
      apply (rng_vis _ V L (bn_obj 454 8388608)); [exact in_store | exact W | ..]; cbn [bn_obj fst snd zv]; clear - Os; lia.
    - (* the space's extra page *)
      rewrite KS, KE in *. rewrite SB in *.
      apply (rng_vis _ V L bn_ext); [exact in_ext | exact W | ..]; cbn [bn_ext fst snd zv]; clear - SB SO1 SO2 KS KE; lia.
    - (* al_fake *)
      apply (rng_vis _ V L (bn_obj 377 11571200)); [exact in_fake | exact W | ..]; cbn [bn_obj fst snd zv]; clear - Of; lia.
    - (* al_fake's shadow *)
      apply (rng_vis_shd _ V L (bn_obj 377 11571200)); [exact in_fake | exact W | ..]; cbn [bn_obj fst snd zv]; clear - Of; shz.
    - (* al_dtls *)
      apply (rng_vis _ V L (bn_obj 310 4096)); [exact in_dtls | exact W | ..]; cbn [bn_obj fst snd zv]; clear - Od; lia.
    - (* the space's shadow band *)
      apply rng_sps; [exact W | ..]; rewrite ?shlen_space; rewrite KS, KE in *; clear - SB SO1 SO2 KS KE; shz.
    - (* argv's strings *)
      apply (rng_vis _ V L bn_stk); [exact in_stk | exact W | ..]; cbn [bn_stk fst snd zv]; clear - U1 U2 SP E6 B6 B6' S1 S2 S3 S4 S5 TA HAT OS KS KE; lia.
    - (* argv's strings' shadow window *)
      unfold CalleeF6a.win_shad_rng.
      apply (rng_vis_shd _ V L bn_stk); [exact in_stk | exact W | ..]; cbn [bn_stk fst snd zv]; clear - U1 U2 SP E6 B6 B6' S1 S2 S3 S4 S5 TA HAT OS KS KE; shz.
  Qed.

  Lemma fp_startA : A_j2pMain.j2p_fp RNG0s usp LL (in_argv inp) (in_envp inp) (ed_top (en_draw en)) (in_execfn inp).
  Proof. exact (j2p_fp_nw _ _ _ _ _ _ _ fp_startF). Qed.

  (** MINV_A *)
  Lemma minvA_start : NodesA.minvA (AsanTopDefs.demat mo).
  Proof. exact (minvA_demat _ _ _ _ HVI (j_mod _ _ _ _ _ _ J)). Qed.

  (** J1's three start facts at RNG0 / A0 *)
  Lemma mok_startA_ok : MokA.mok_startA en inp V mo RNG0s A0s.
  Proof. split; [exact fp_startA | split; [exact mat_A0s | exact minvA_start]]. Qed.

  (** the start's accounting: A0's pages are at most A0_PAGES *)
  Lemma a0_pages : exists Lp : list word, List.NoDup Lp /\ Z.of_nat (length Lp) <= A0_PAGES /\ forall p, A0s p -> In p Lp.
  Proof.
    pose proof (j_mod _ _ _ _ _ _ J) as AM. pose proof al0_wf_s as W.
    destruct (aallowed_fin (al0 V LL) W) as (Lp & ND & LEN & IN).
    exists Lp. split; [exact ND|]. split; [|intros p (Al & Hp); exact (IN p Al Hp)].
    pose proof (MainEntry.am_allow_wf _ _ _ _ AM) as WA.
    pose proof (ivz_bytes_pages _ WA) as (_ & PA1 & PA2).
    pose proof (MainEntry.am_abytes _ _ _ _ AM) as AB.
    unfold al0 in LEN. rewrite ivz_bytes_app in LEN. cbn [ivz_bytes] in LEN.
    unfold sps_iv, MainExport.pagedown, MainExport.pageup in LEN. cbn [fst snd] in LEN. rewrite shlen_space in LEN.
    unfold A0_PAGES. Z.div_mod_to_equations. lia.
  Qed.

  Lemma acct_startA : forall NMAX : nat, A0_PAGES <= Z.of_nat NMAX ->
    asan_eager + Z.of_nat NMAX * 4096 <= vm_limit (m_vmmaps mo) ->
    ITreeAU2.acct_ok NMAX RNG0s A0s (AsanTopDefs.demat mo).
  Proof.
    intros NMAX HN HL. pose proof (j_mod _ _ _ _ _ _ J) as AM. split; [|split].
    - exact (footprint_ok_nw (m_vm_lazy mo) A0s).
    - destruct a0_pages as (Lp & ND & LEN & IN). exists Lp. split; [exact ND|]. split; [lia | exact IN].
    - pose proof (MainEntry.am_nonlazy _ _ _ _ AM) as NL.
      change (nonlazy_bytes (AsanTopDefs.demat mo)) with (nonlazy_bytes mo).
      change (vm_limit (m_vmmaps (AsanTopDefs.demat mo))) with (vm_limit (m_vmmaps mo)).
      unfold page_size. lia.
  Qed.

  (** both, at one NMAX under the ASan side's limit (MOK_A's premise) *)
  Lemma mok_start_acctA : forall NMAX : nat, A0_PAGES <= Z.of_nat NMAX ->
    asan_eager + Z.of_nat NMAX * 4096 <= target_alloc_limit -> target_alloc_limit <= vm_limit (m_vmmaps mo) ->
    MokA.mok_startA en inp V mo RNG0s A0s /\ ITreeAU2.acct_ok NMAX RNG0s A0s (AsanTopDefs.demat mo).
  Proof.
    intros NMAX HN HT HL. split; [exact mok_startA_ok|]. apply acct_startA; [exact HN | lia].
  Qed.
End MokStartA.

(** MOK_A (with HFIT) from the walk: the start facts are MokStartA's, so only tsafeA2 at RNG0s / A0s
    is left *)
Lemma MOK_A_of_tsafe `{rc : runConstT} : forall en inp w V m mo,
  (* MokStartA's HVI / HCWD / HRDR (minvA_start): no premise;
     HVI from MOK_A's own premise, HCWD / HRDR from j_mod *)
  (j2at en inp w V m mo -> ATOP = bv_unsigned (en_sp en) - stack_max_size -> SECRET = entry_secret en ->
   valid_argv (in_argv inp) -> target_alloc_limit <= vm_limit (m_vmmaps mo) ->
   valid_sp (en_sp en) -> valid_envp (in_envp inp) ->   (* (K2): MokA.MOK_A's launch facts *)
   entry_launch_ok_va Sv48 (mkEntry (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en)) inp ->
   exists NMAX : nat,
     MokA.tsafeA2 NMAX (RNG0s en V mo) (A0s en V) (AsanTopDefs.t_start en inp V) (AsanTopDefs.demat mo)) ->
  MokA.MOK_A en inp w V m mo.
Proof.
  intros en inp w V m mo T J HAT HSEC HVA HVI HLIM HSP HVE LOK.   (* MOK_A's valid_input_either *)
  destruct (T J HAT HSEC HVA HLIM HSP HVE LOK) as (NMAX & TS).
  exists (RNG0s en V mo), (A0s en V), NMAX.
  split; [exact (mok_startA_ok en inp w V m mo J HAT HSP HVA HVE LOK HVI) | exact TS].
Qed.
