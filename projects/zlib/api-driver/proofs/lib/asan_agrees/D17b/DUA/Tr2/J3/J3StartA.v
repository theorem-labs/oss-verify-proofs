(*         (J3-D,           item 2; g-residue's        statement, word for word): side 2 at main's entry owns nothing.
   J3TopA's Section hypothesis START_A, proved from the start-up's facts at main's entry (A_j2pBase.j2at) and
   ATOP = sp - 8 MiB:
   - the allocator half: the state is ainit at J2-P's layout (AsanQTotM.akeep_init, AsanQTot.qshape_init); no chunk, so
     the ownership clauses at X = [] and AFreeKT.sec_ok hold vacuously;
   - the kernel agreement AKLw RESV: alloc_top is init_sp - 8 MiB; each of RESV_of's 15 ranges is held by the start-up's
     ledger (MainEntry.amodel's am_maps / am_reserved): the image by the four reserved segments, the shadow by three
     ledger maps end to end, the other 13 by one ledger entry each; vm_wf by lps' maps_wf_cons_free from am_sep;
   - minv of the stripped model from am_fds / am_usp, halted from am_halted;
   - the plain start's fd table and file system (TopLevel.mo0's init_model) are am_fds / am_fs. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import VmMapsDisjoint.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require Import MainExport MainFactsAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require MainEntry.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import MState Mem Nodes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import AsanCtrl AsanCtrlProps KLink.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanQTot AsanQTotM.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import TopLevel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AImg ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ModelX.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA OwnA J3CapSites.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require AKl AFreeK AFreeKT.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_j2pBase A_j2pFldC A_j2pLay A_j2pRep1 A_j2pRep4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_j2pHeap AsanTopDefs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J3 Require Import RunDA.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation PSEGS := DPImg.psegs.
#[local] Abbreviation LIM := SanitizerBudgets.lim_source.

(** a ledger entry the start-up mapped is in the maps *)
Lemma ledger_inJ : forall V l maps, ledger_den V l maps ->
  forall b n k, In (LMap b n k) l -> In (wa (zv V b), wa n) maps.
Proof.
  intros V l. induction l as [|e l IH]; intros maps H b n k Hin; [destruct Hin|].
  destruct e as [b0 n0 k0|n0]; cbn [ledger_den] in H.
  - destruct H as (maps' & -> & H'). destruct Hin as [E|Hin].
    + injection E as <- <- <-. left. reflexivity.
    + right. exact (IH maps' H' b n k Hin).
  - destruct Hin as [E|Hin]; [discriminate|].
    destruct H as [H|(iv & maps' & -> & _ & H)].
    + exact (IH maps H b n k Hin).
    + right. exact (IH maps' H b n k Hin).
Qed.

(** one map holds a range *)
Lemma cov_entJ : forall maps a n lo hi, In (wa a, wa n) maps -> 0 <= a -> 0 <= n -> a + n < 2 ^ 64 ->
  a <= lo -> hi <= a + n -> lo < hi -> lo < hi /\ wcov maps lo hi.
Proof.
  intros maps a n lo hi Hin A0 N0 AN L1 L2 L3. split; [exact L3|].
  intros x Hx. exists (wa a, wa n). split; [exact Hin|].
  unfold elo, ehi. cbn [fst snd]. rewrite !wa_unsigned by lia. lia.
Qed.

(** pairwise apart maps, each of nonzero size, are well formed (lps' maps_wf) *)
Lemma maps_wf_sepJ : forall l, ivs_sep l -> Forall (fun iv => 0 < bv_unsigned (snd iv)) l -> maps_wf l.
Proof.
  induction l as [|e l IH]; intros SEP P.
  - split; [constructor|]. intros p _. cbn. lia.
  - apply Forall_cons_iff in P as [Pe P].
    assert (Sl : ivs_sep l).
    { intros i j p q Hij Hp Hq. exact (SEP (S i) (S j) p q ltac:(lia) Hp Hq). }
    assert (D : forall q, In q l -> bv_unsigned (fst e) + bv_unsigned (snd e) <= bv_unsigned (fst q)
                                   \/ bv_unsigned (fst q) + bv_unsigned (snd q) <= bv_unsigned (fst e)).
    { intros q Hq. apply In_nth_error in Hq as (j & Hj). exact (SEP 0%nat (S j) e q ltac:(lia) eq_refl Hj). }
    destruct e as [a n]. cbn [fst snd] in Pe, D.
    apply maps_wf_cons_free; [exact (IH Sl P)| lia|].
    clear - D. induction l as [|[b k] l IHl]; [reflexivity|]. cbn [region_free].
    apply andb_true_intro. split.
    + pose proof (D (b, k) (or_introl eq_refl)) as Dq. cbn [fst snd] in Dq. unfold iv_overlap.
      apply negb_true_iff. apply andb_false_iff. destruct Dq as [Dq|Dq]; [right| left]; apply Z.ltb_ge; lia.
    + apply IHl. intros q Hq. exact (D q (or_intror Hq)).
Qed.

(** a membership in a literal list, by its first equal entry *)
Local Ltac inl_tac := cbn [In]; repeat (first [left; reflexivity| right]).

(** the size of the first ledger map at base [b] *)
Definition jS_lmap_size (b : zexp) (l : list lentry) : option Z :=
  match find (fun e => match e with LMap b' _ _ => zexp_eqb b b' | LFog _ => false end) l with
  | Some (LMap _ n _) => Some n
  | _ => None
  end.

Lemma jS_lmap_size_in : forall b n l, jS_lmap_size b l = Some n -> exists k, In (LMap b n k) l.
Proof.
  intros b n l. unfold jS_lmap_size.
  destruct (find _ l) as [e|] eqn:F; [|discriminate].
  apply find_some in F as (Hin & He).
  destruct e as [b' n' k'|n']; [|discriminate].
  intros E. injection E as <-. apply zexp_eqb_eq in He. subst b'. exists k'. exact Hin.
Qed.

(** the ledger's maps at a literal base, as words *)
Fixpoint jS_lit_maps (l : list lentry) : list (word * word) :=
  match l with
  | LMap (ZLit b) n _ :: l' => (wa b, wa n) :: jS_lit_maps l'
  | _ :: l' => jS_lit_maps l'
  | [] => []
  end.

Lemma jS_lit_maps_incl : forall V l maps, ledger_den V l maps -> incl (jS_lit_maps l) maps.
Proof.
  intros V l. induction l as [|e l IH]; intros maps H; [intros x []|].
  destruct e as [b n k|n]; cbn [ledger_den] in H.
  - destruct H as (maps' & -> & H').
    destruct b; cbn [jS_lit_maps];
      [intros x [<-|Hx]; [left; reflexivity| right; exact (IH maps' H' x Hx)]
      | intros x Hx; right; exact (IH maps' H' x Hx) ..].
  - cbn [jS_lit_maps]. destruct H as [H|(iv & maps' & -> & _ & H)].
    + exact (IH maps H).
    + intros x Hx. right. exact (IH maps' H x Hx).
Qed.

(** [lo, hi) is covered by maps of [ms], found by computation: a map that holds lo, then on from its end *)
Fixpoint jS_wcovers (fuel : nat) (ms : list (word * word)) (lo hi : Z) : bool :=
  match fuel with
  | O => false
  | S f => (hi <=? lo) ||
           match find (fun e => (elo e <=? lo) && (lo <? ehi e)) ms with
           | Some e => jS_wcovers f ms (ehi e) hi
           | None => false
           end
  end.

Lemma jS_wcovers_ok : forall fuel ms lo hi, jS_wcovers fuel ms lo hi = true -> wcov ms lo hi.
Proof.
  induction fuel as [|f IH]; intros ms lo hi H; [discriminate|].
  cbn [jS_wcovers] in H. apply orb_true_iff in H as [H|H].
  - apply Z.leb_le in H. intros x Hx. exfalso. lia.
  - destruct (find _ ms) as [e|] eqn:F; [|discriminate].
    apply find_some in F as (Hin & He). apply andb_true_iff in He as [H1 H2].
    apply Z.leb_le in H1. apply Z.ltb_lt in H2.
    intros x Hx. destruct (Z_lt_le_dec x (ehi e)) as [Lt|Ge].
    + exists e. split; [exact Hin| lia].
    + exact (IH ms (ehi e) hi H x ltac:(lia)).
Qed.

Lemma jS_wcov_incl : forall ms ms' lo hi, incl ms ms' -> wcov ms lo hi -> wcov ms' lo hi.
Proof.
  intros ms ms' lo hi I W x Hx. destruct (W x Hx) as (e & He & R). exists e. split; [exact (I e He)| exact R].
Qed.

Section J3Start.
  Context {rc : runConstT}.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : word -> option byte) (mo : Model)
    (enS : ExecEntry).
  Hypothesis J : j2at en inp w V m mo.
  Hypothesis HAT : ATOP = bv_unsigned (en_sp en) - stack_max_size.
  (*                       (lps         's minv, and J3AsanB's STARTX at m_fsys): the input's launch facts (STARTX
     has them), and two facts about the ASan start-up's model at main's entry that MainEntry.amodel does not carry
     yet: its working folder (tree T,            item 3: am_cwd) and its channel reader (NOT in item 3). J3AsanC
     discharges these premises once the start-up states them. *)
  Hypothesis HVI : valid_input_either inp.
  (*             (     ): tree T's start-up states them now (MainEntry.am_cwd / am_chan of j_mod): HCWD / HRDR are
     no hypotheses any more *)

  #[local] Notation LL := (AsanTopDefs.L_start en V).
  #[local] Notation RESV := (A_j2pHeap.RESV_of LL).
  #[local] Notation MO1_0 := (mo0 PSEGS LIM enS inp).

  (** a ledger range: its map found by computation, its bounds from the start-up's pure fact on its page index *)
  Lemma j_led : forall b n lo hi, jS_lmap_size b asan_ledger = Some n ->
    0 <= zv V b -> 0 <= n -> zv V b + n < 2 ^ 64 -> zv V b <= lo -> hi <= zv V b + n -> lo < hi ->
    lo < hi /\ wcov (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo)) lo hi.
  Proof using rc J.
    intros b n lo hi Hs B0 N0 BN L1 L2 L3.
    destruct (jS_lmap_size_in _ _ _ Hs) as (k & Hk).
    apply (cov_entJ _ (zv V b) n); [| lia ..].
    apply in_or_app. right.
    exact (ledger_inJ V _ _ (MainEntry.am_maps _ _ _ _ (j_mod _ _ _ _ _ _ J)) b n k Hk).
  Qed.

  Local Ltac jreif V t :=
    lazymatch t with
    | ?a + ?b => let x := jreif V a in let y := jreif V b in constr:(ZAdd x y)
    | ?a * ?b => let x := jreif V a in let y := jreif V b in constr:(ZMul x y)
    | V ?k => constr:(ZV k)
    | _ => let z := eval vm_compute in t in constr:(ZLit z)
    end.

  Local Ltac jled V J :=
    lazymatch goal with
    | |- ?lo < ?hi /\ _ =>
        let b := jreif V lo in
        let o := eval vm_compute in (jS_lmap_size b asan_ledger) in
        lazymatch o with
        | Some ?n =>
            lazymatch b with
            | ZMul _ (ZV ?k) =>
                let P := fresh "P" in
                jpvar V J k P;
                apply (j_led b n); [vm_compute; reflexivity| cbn [zv]; clear - P; lia ..]
            end
        end
    end.

  (** the start-up's kernel ledger holds every range the allocator must avoid *)
  Lemma j_aklw : AFreeK.AKLw RESV (AsanTopDefs.demat mo).
  Proof using HAT J m w inp.
    pose proof (j_mod _ _ _ _ _ _ J) as AMD.
    pose proof (MainEntry.am_usp _ _ _ _ AMD) as (U1 & U2 & U3).
    unfold AFreeK.AKLw, AKl.AKLc. change (m_vmmaps (AsanTopDefs.demat mo)) with (m_vmmaps mo). split; [split|].
    - unfold alloc_top. rewrite (MainEntry.am_top _ _ _ _ AMD), HAT. unfold stack_max_size. lia.
    - intros lo hi Hin.
      pose proof (MainEntry.am_maps _ _ _ _ AMD) as LD.
      assert (INM : forall b n k, In (LMap b n k) asan_ledger ->
                      In (wa (zv V b), wa n) (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo)))
        by (intros b n k H; apply in_or_app; right; exact (ledger_inJ V _ _ LD b n k H)).
      unfold A_j2pHeap.RESV_of, AsanTopDefs.L_start, ABase.al_ptr_array, ABase.al_t, ABase.al_ctx, ABase.al_nodes,
        ABase.al_store, ABase.al_fake, A_j2pBase.jL in Hin.
      cbn [ABase.al_V] in Hin. unfold A_j2pBase.jV in Hin. cbv [Nat.eqb A_j2pBase.jV_top_idx asan_ledger] in Hin.
      cbn [In] in Hin.
      repeat destruct Hin as [Hin|Hin]; try contradiction; injection Hin as <- <-.
      1: { (* the image: its reserved segments cover it, by computation *)
        split; [apply Z.ltb_lt; vm_compute; reflexivity|].
        destruct (MainEntry.am_reserved _ _ _ _ AMD) as (rx & Erx & _). rewrite Erx, <- app_assoc.
        match goal with |- wcov (?R ++ _) _ _ => apply (jS_wcov_incl R) end.
        * intros e He. apply in_or_app. left. exact He.
        * apply (jS_wcovers_ok 8). vm_compute. reflexivity. }
      1: { (* the shadow: the ledger's maps at literal bases cover it, by computation *)
        split; [apply Z.ltb_lt; vm_compute; reflexivity|].
        apply (jS_wcov_incl (jS_lit_maps asan_ledger)).
        * intros e He. apply in_or_app. right.
          exact (jS_lit_maps_incl V _ _ (MainEntry.am_maps _ _ _ _ AMD) e He).
        * apply (jS_wcovers_ok 8). vm_compute. reflexivity. }
      (* the other ranges: one ledger map each, found by computation *)
      1-5: jled V J.
      1-4: jled V J.
      all: jled V J.
    - (* the ledger's well-formedness *)
      unfold vm_wf. apply maps_wf_sepJ; [exact (MainEntry.am_sep _ _ _ _ AMD)|].
      eapply Forall_impl; [| exact (MainEntry.am_bounds _ _ _ _ AMD)]. intros iv (H & _). exact H.
  Qed.

  Theorem j3_startA : OWN_A RESV PRIM_CAP_A ALLOC_CAP_A CNT_CAP_A [] (AsanTopDefs.s0A LL) (AsanTopDefs.demat mo)
      /\ m_fds MO1_0 = m_fds (AsanTopDefs.demat mo) /\ m_fsys MO1_0 = m_fsys (AsanTopDefs.demat mo).
  Proof using HVI HAT J m w.
    pose proof (j_mod _ _ _ _ _ _ J) as AMD.
    pose proof (MainEntry.am_usp _ _ _ _ AMD) as (U1 & U2 & U3).
    pose proof (j_space_rng en inp w V m mo J A_j2pHeap.A_J2P_U) as (SB1 & SB2).
    jpvar V J 226%nat P226.
    assert (PA : ABase.al_ptr_array LL = PG * V 226%nat).
    { unfold ABase.al_ptr_array, AsanTopDefs.L_start, A_j2pBase.jL. cbn [ABase.al_V]. reflexivity. }
    unfold PG in PA.
    assert (ACH : achunks (jst LL) = []).
    { unfold achunks, jst, ainit. cbn [a_live a_qloc a_qglob app flat_map]. rewrite map_to_list_empty. reflexivity. }
    unfold OWN_A, AsanTopDefs.s0A. cbn [psa_m].
    split.
    { split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split;
             [| split; [| split]]]]]]]]]]]].
      - unfold jst. apply AsanQTotM.akeep_init.
        + unfold AsanTopDefs.L_start. lia.
        + unfold AsanTopDefs.L_start. unfold K_REGION, TWO64. lia.
        + rewrite PA. lia.
        + rewrite PA. unfold K_PTRARR_RESERVE, TWO64. lia.
        + rewrite PA. unfold PG. rewrite Z.mul_comm. apply Z.mod_mul. lia.
      - unfold jst. apply AsanQTot.qshape_init.
      - rewrite ACH. constructor.
      - intros c Hc. unfold get_cls, jst, ainit. cbn [a_cls]. rewrite lookup_empty.
        cbn [default aclass0 c_allocated_user c_mapped_user]. unfold ALLOC_CAP_A, UWIN, K_USER_MAP. lia.
      - unfold jst, ainit. cbn [a_nres]. unfold CNT_CAP_A, QSEC, K_CHUNKS_BLOCK. lia.
      - cbn. unfold PRIM_CAP_A. lia.
      - unfold asec_ranges. rewrite ACH. cbn [flat_map]. rewrite app_nil_r. exact j_aklw.
      - unfold AFreeKT.sec_ok, asec_ranges. rewrite ACH. cbn [flat_map].
        split; [constructor|]. split; constructor.
      - (* minv of the stripped model (                       lps         's minv, as Lib/Nodes.minv_init: + the
           working folder, the file cap, the stream / eventfd / dgram kinds and the channel reader; no stack-pointer
           window any more) *)
        destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.NodesEvs.vie_image _ HVI)
          as (_ & _ & Hcwd & _ & _ & _ & _ & _ & Hcap & _).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.NodesEvs.vie_reader _ HVI) as Hrd.
        unfold minv.
        change (m_fds (ModelX.strip (AsanTopDefs.demat mo))) with (m_fds mo).
        change (m_tid (ModelX.strip (AsanTopDefs.demat mo))) with (Some (Z_to_bv 64 1)).
        change (m_fs (ModelX.strip (AsanTopDefs.demat mo))) with (m_fs mo).
        change (m_cwd (ModelX.strip (AsanTopDefs.demat mo))) with (m_cwd mo).
        change (m_channel_reader (ModelX.strip (AsanTopDefs.demat mo))) with (m_channel_reader mo).
        rewrite (MainEntry.am_fds _ _ _ _ AMD), (MainEntry.am_fs _ _ _ _ AMD), (MainEntry.am_cwd _ _ _ _ AMD),
          (MainEntry.am_chan _ _ _ _ AMD).
        repeat split; try reflexivity; try exact Hcwd; try exact Hcap; try exact Hrd.
        all: first
          [ (* the thread id: [repeat split] already took apart [0 < t < PID_MAX_ENVELOPE] *)
            match goal with H : Some _ = Some _ |- _ => injection H as <- end;
            rewrite unsigned_lit by lia; unfold PID_MAX_ENVELOPE; lia
          | intros k c Hk; cbn [fd_lookup] in Hk;
            repeat (destruct (bv_eqb _ k) eqn:E in Hk;
                    [apply bv_eqb_eq in E; subst k; rewrite unsigned_lit by lia; lia| clear E]);
            discriminate
          | intros k; intros * Hk; cbn [fd_lookup] in Hk;
            repeat (destruct (bv_eqb _ k) eqn:E in Hk; [discriminate| clear E]); discriminate ].
      - exact (MainEntry.am_halted _ _ _ _ AMD).
      - intros p n [].
      - intros p ch Hp. unfold jst, ainit in Hp. cbn [a_live] in Hp. rewrite lookup_empty in Hp. discriminate.
      - constructor.
      - constructor. }
    split.
    - change (m_fds (AsanTopDefs.demat mo)) with (m_fds mo). rewrite (MainEntry.am_fds _ _ _ _ AMD). reflexivity.
    - (*             at m_fsys (STARTX's form): the image from am_fs, the working folder from HCWD *)
      change (m_fsys (AsanTopDefs.demat mo)) with (m_fsys mo).
      transitivity (mkFsState (m_fs mo) (m_cwd mo)).
      + rewrite (MainEntry.am_fs _ _ _ _ AMD), (MainEntry.am_cwd _ _ _ _ AMD). reflexivity.
      + unfold m_fs, m_cwd. destruct (m_fsys mo). reflexivity.
  Qed.
End J3Start.
