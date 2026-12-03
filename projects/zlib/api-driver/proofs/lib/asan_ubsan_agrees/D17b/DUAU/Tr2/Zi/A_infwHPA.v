(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* BOTH-image text Both/DUA/Zi/A_infwHPA.v (b5 (                ), seat of             ,           ), handed in in
                          NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a twin by conversion from today's template: Require lines and module paths of bound texts
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none *)
(* reloc14 587ed8eaf43bc7ebe8e392d1cdeeef0b *)
(* g-residue (inflate() on ASan, the G4 lift "rH" (b),             ,           ): G4's heap fact at an allocator AI.
   HPI v RNG M packs the call's constants (hctxI: what InflA_ItBra.itcall_ia_of_itable asks of the context, which no
   frame moves) with `exists st, ItRec6a.itb_mem (AHEAP AI) (ca_L v) RNG st (ca_LB v) (ca_CSP v) M` (the heap at the
   context's layout and live blocks, inflate_table's static tables' shadows, the callees' stack shadow writable).
   - ITCI: G4's ITC at HPI, from itcall_ia_of_itable (the state st is the call's own, kept by the call);
   - HP_mfI: G4's HP_mf at HPI (MFRAMEA0), HP_mfX with no XW;
   - HP_mfX: HPI across a frame that may change MFRAMEA's ranges, the scratch ranges but keepA, and a list XW of
     ranges each inside a live block or inside the fake region's shadow (xw_okI), through          's frame_sh_a
     (FSH): the scratch ranges lie in the fake region and its shadow (SCRF); the fake stack's header and flags are
     keepA's fk_metaA and lie apart from every other range (ia_fkapart; NFB and XW's blocks through frame_blk_a; the
     fake region apart from its shadow); the static tables' shadows lie apart from the fake region, its shadow and
     every block (the context's ablk facts, itb_cst);
   - HP_mfSI: HPI across MFRAMEA (InflLoopTH6a's KH), HP_mfX with no XW;
   - HP_mfSHI: HPI across MFRAMEAH (InflHdLoopATH's KH), HP_mfX with XW the header record's ranges (hfp_ivlsA), which
     lie in live blocks (the top's head_rangesA in blocks);
   - HP_enI: HPI across the entry's change (InflA_En6a.en_F and the mode word, InflA_CallA's CKK form), HP_mfX with
     XW the hbuf frame's first 24 bytes (a live block) and its shadow (the fake region's shadow). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Arr Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InflateArms Inflate
  GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require FrameShA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AInstanceF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import Callee6iaF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import ItRec6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ItBra. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdSA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_En6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.   (*           port: the table end as addr! (AddrAU.d_inflate_table__dext + 0x40) *)
Import ListNotations.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

(** itcall_ia with a memory-free fact packed next to the heap's state, given the call for every state *)
Lemma itcall_ia_pack : forall (v : icvA) (RNG : footprint) (Q : Prop)
    (P : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate -> (word -> option byte) -> Prop),
  (Q -> forall st, itcall_ia v (P st) RNG) -> itcall_ia v (fun M => Q /\ exists st, P st M) RNG.
Proof using .   (*           R-pin (            (b)): the list its proof uses *)
  intros v RNG Q P H. unfold itcall_ia in *.
  intros w M R ty lo codes nx bits pb ra HM [HQ [st HPs]].
  pose proof (H HQ st w M R ty lo codes nx bits pb ra HM HPs) as K. clear H.
  repeat match goal with |- forall _ : _, _ => let x := fresh "x" in intros x; specialize (K x) end.
  cbv zeta in K |- *.
  destruct K as (R' & M' & K1 & K2 & K3 & K4 & K5 & K6 & K7).
  exists R', M'. split; [exact K1|]. split; [exact K2|]. split; [exact K3|]. split; [exact K4|]. split; [exact K5|].
  split; [exact (conj HQ (ex_intro _ st K6)) | exact K7].
Qed.

Lemma shad_shadow_ofI : forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad x = shadow_of x.
Proof using .   (*           R-pin (            (b)): the list its proof uses *)
  intros x. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, shadow_of, SHB.
  rewrite Z.add_comm. reflexivity.
Qed.

(** an object [P, P + n) inside a block of the list (aclient_range's second case) *)
Definition inblkI (LB : list ABase.ablock) (P n : Z) : Prop :=
  exists b, In b LB /\ ABase.ab_addr b <= P /\ P + n <= ABase.ab_addr b + ABase.ab_size b.

(** an interval list as franges *)
Definition ivl_fr (W : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.ivl) : franges :=
  map (fun iv => (fst iv, snd iv - fst iv)) W.

Lemma outside_appI : forall W1 W2 x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside (W1 ++ W2) x ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside W1 x /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside W2 x.
Proof using .   (*           R-pin (            (b)): the list its proof uses *)
  induction W1 as [|[lo hi] W1 IH]; intros W2 x H; cbn [app OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside] in *.
  - split; [exact I | exact H].
  - destruct H as [H1 H2]. destruct (IH W2 x H2) as [A B]. split; [split; [exact H1 | exact A] | exact B].
Qed.

Lemma outside_of_frI : forall W x, ~ in_franges (ivl_fr W) x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside W x.
Proof using .   (*           R-pin (            (b)): the list its proof uses *)
  induction W as [|[lo hi] W IH]; intros x H; cbn [ivl_fr map in_franges OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside fst snd] in *.
  - exact I.
  - split; [intros Hx; apply H; left; lia | apply IH; intros H'; apply H; right; exact H'].
Qed.

(** the non-empty intervals of a list *)
Definition ivl_ne (W : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.ivl) :
  list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.ivl := List.filter (fun iv => Z.ltb (fst iv) (snd iv)) W.

Lemma outside_neI : forall W x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside (ivl_ne W) x ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside W x.
Proof using .   (*           R-pin (            (b)): the list its proof uses *)
  unfold ivl_ne. induction W as [|[lo hi] W IH]; intros x H; [exact I|].
  simpl List.filter in H. revert H. destruct (Z.ltb lo hi) eqn:E; intros H;
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside] in H |- *.
  - destruct H as [H1 H2]. split; [exact H1 | exact (IH x H2)].
  - apply Z.ltb_ge in E. split; [lia | exact (IH x H)].
Qed.

Lemma Forall_neI : forall (P : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.ivl -> Prop) W,
  Forall (fun iv => fst iv < snd iv -> P iv) W -> Forall P (ivl_ne W).
Proof using .   (*           R-pin (            (b)): the list its proof uses *)
  intros P W HF. unfold ivl_ne. induction HF as [|[lo hi] W Hh Ht IH]; [constructor|].
  simpl List.filter. cbn [fst snd] in Hh. destruct (Z.ltb lo hi) eqn:E; [|exact IH].
  apply Z.ltb_lt in E. constructor; [exact (Hh E) | exact IH].
Qed.

(** a range a frame may change next to MFRAMEA's: inside a live block, or inside the fake region's shadow *)
Definition xw_okI (LB : list ABase.ablock) (L : ABase.alayout) (iv : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.ivl)
  : Prop :=
  inblkI LB (fst iv) (snd iv - fst iv)
  \/ (shadow_of (ABase.al_fake L) <= fst iv /\ snd iv <= shadow_of (ABase.al_fake L) + AFake_iface.FAKESZ / 8).

Lemma xw_frI : forall (P : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.ivl -> Prop) W x, Forall P W ->
  in_franges (ivl_fr W) x -> exists iv, P iv /\ fst iv <= x < snd iv.
Proof using .   (*           R-pin (            (b)): the list its proof uses *)
  intros P W x HF. induction HF as [|[lo hi] W Hh Ht IH]; cbn [ivl_fr map in_franges fst snd] in *; intros H.
  - contradiction.
  - destruct H as [H|H]; [|exact (IH H)]. exists (lo, hi). cbn [fst snd]. split; [exact Hh | lia].
Qed.

Lemma xw_outsideI : forall LB L W a, Forall (xw_okI LB L) W ->
  (forall b, In b LB -> ABase.ab_addr b + ABase.ab_size b <= a \/ a < ABase.ab_addr b) ->
  ~ (shadow_of (ABase.al_fake L) <= a < shadow_of (ABase.al_fake L) + AFake_iface.FAKESZ / 8) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside W a.
Proof using .   (*           R-pin (            (b)): the list its proof uses *)
  intros LB L W a HF HB HS. induction HF as [|[lo hi] W Hh Ht IH]; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside].
  - exact I.
  - split; [|exact IH]. destruct Hh as [(b & Hin & B1 & B2)|[B1 B2]]; cbn [fst snd] in B1, B2.
    + destruct (HB b Hin); lia.
    + intros Ha. apply HS. lia.
Qed.

(** the header record's ranges (InflHdSA.hfpA6) as an interval list *)
Definition oivlA (p : Z) (o : option (list Z)) : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.ivl :=
  match o with Some l => [(p, p + zlength l)] | None => [] end.
Definition hfp_ivlsA (H : Z) (hb : hbufsA) (g : gz_header) : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.ivl :=
  (H, H + 80) :: oivlA (hba_x hb) (gzh_extra g) ++ oivlA (hba_n hb) (gzh_name g) ++ oivlA (hba_c hb) (gzh_comment g).

Lemma oivl_outsideA : forall p o x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside (oivlA p o) x -> ~ obuf_inA p o x.
Proof using .   (*           R-pin (            (b)): the list its proof uses *)
  intros p [l|] x H; cbn [oivlA obuf_inA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside] in *; [exact (proj1 H)|].
  intros [].
Qed.

Lemma hfp_outsideA : forall H hb g x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside (hfp_ivlsA H hb g) x ->
  ~ hfpA6 H hb g x.
Proof using .   (*           R-pin (            (b)): the list its proof uses *)
  intros H hb g x Hout. unfold hfp_ivlsA in Hout. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside] in Hout.
  destruct Hout as [O0 Hout]. apply outside_appI in Hout. destruct Hout as [Ox Hout].
  apply outside_appI in Hout. destruct Hout as [On Oc].
  unfold hfpA6. intros [Hx|[Hx|[Hx|Hx]]].
  - exact (O0 Hx).
  - exact (oivl_outsideA _ _ _ Ox Hx).
  - exact (oivl_outsideA _ _ _ On Hx).
  - exact (oivl_outsideA _ _ _ Oc Hx).
Qed.

Section HPA.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  (** inflate_table's contract (       ) and the fake stack's fixed bytes across the heap (         's frame_fixed_a) *)
  Hypothesis ITF : itable_run6aF AHEAPa.
  Hypothesis FFIX : forall L0 RNG0 RNG1 st0 st1 LB0 (m m' : word -> option byte),
    AHEAPa L0 RNG0 st0 LB0 m -> AHEAPa L0 RNG1 st1 LB0 m' ->
    (forall a, ABase.al_fake L0 + 88 <= a < ABase.al_fake L0 + 97 -> m' (Mem.wa a) = m (Mem.wa a))
    /\ (forall c pos, 0 <= c < AFake_iface.FK_NCLS -> 0 <= pos < AFake_iface.fk_nframes c ->
          m' (Mem.wa (AFake_iface.fk_flag L0 c pos)) = m (Mem.wa (AFake_iface.fk_flag L0 c pos))).

  (** the call's constants, which no frame moves (itcall_ia_of_itable's and itb_mem_mfA's context premises) *)
  Definition hctxI (v : icvA) (RNG : footprint) : Prop :=
    itb_cst (ca_L v) (ca_LB v) (ca_CSP v) (ca_S v) (getr (ca_R0 v) 4)
    /\ itb_fp (ca_L v) RNG
    /\ (forall x, in_franges (fake_out (ca_L v)) x -> ~ (ca_NF v + 56 <= x < ca_NF v + 64) -> in_franges (ca_SCR v) x)
    /\ ia_fkapart v (ca_L v)
    /\ ((forall a', ca_NF v <= a' < ca_NF v + IA_NFR -> ABase.in_fake (ca_LB v) a')
        \/ (disj_franges (fake_out (ca_L v)) (shadow_of (ca_NF v)) 8 /\ disj_franges (fake_out (ca_L v)) (ca_NF v) IA_NFR))
    (* every non-empty range MFRAMEA0 lets change is a client range of the heap (the output may be empty) *)
    /\ Forall (fun iv => fst iv < snd iv ->
                 AMalloc_iface.aclient_range CI (ca_LB v) (ATOP + 4096) (fst iv) (snd iv - fst iv)) (ia_mf_ivls v)
    /\ (forall x, in_franges (ca_SCR v) x -> in_franges (fake_out (ca_L v)) x).

  Definition HPI (v : icvA) (RNG : footprint) (M : word -> option byte) : Prop :=
    hctxI v RNG /\ exists st, itb_mem AHEAPa (ca_L v) RNG st (ca_LB v) (ca_CSP v) M.

  Theorem ITCI : forall v RNG, ictxA v -> IAFP v RNG -> itcall_ia v (HPI v RNG) RNG.
  Proof using ITF FFIX.
    intros v RNG C FP. apply itcall_ia_pack. intros (CST & FPK & SCR & DJF & NFB & _ & _) st.
    exact (itcall_ia_of_itable v C RNG FP AHEAPa ITF (ca_L v) st (ca_LB v) CST FPK SCR DJF NFB eq_refl eq_refl FFIX).
  Qed.

  (**          's laws over AI (DUA/FrameShA; for the instance FrameShA.frame_sh_AI_of / frame_blk_AI_of) *)
  Hypothesis FSH : FrameShA.frame_sh_a AI.
  Hypothesis FBLK : FrameShA.frame_blk_a AI.

  (** HPI across a frame that may change MFRAMEA's ranges, the scratch ranges but keepA, and XW (in live blocks or in
      the fake region's shadow) *)
  Lemma HP_mfX : forall (v : icvA) (RNG : footprint) (put0 put1 : Z) (M M' : word -> option byte)
      (XW : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.ivl),
    ictxA v -> HPI v RNG M -> Forall (xw_okI (ca_LB v) (ca_L v)) XW ->
    (forall x : word, M x <> None -> M' x <> None) ->
    (forall x : word,
       ~ (fa_ofA (ca_sp v) <= bv_unsigned x < ca_sp v) -> ~ (ca_NF v + 32 <= bv_unsigned x < ca_NF v + 36)
       -> ~ (ca_CSP v - IA_CSTK <= bv_unsigned x < ca_CSP v)
       -> ~ (shadow_of (ca_CSP v - IA_CSTK) <= bv_unsigned x
             < shadow_of (ca_CSP v - IA_CSTK) + Z.of_nat (nshz (ca_CSP v - IA_CSTK) IA_CSTK))
       -> ~ (ca_S v <= bv_unsigned x < ca_S v + 7176) -> ~ (ca_ZP v <= bv_unsigned x < ca_ZP v + 112)
       -> ~ (ca_P0 v + put0 <= bv_unsigned x < ca_P0 v + put1)
       -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside XW (bv_unsigned x)
       -> scr_keepA v (bv_unsigned x) -> M' x = M x) ->
    0 <= put0 -> put1 <= ca_NO v -> HPI v RNG M'.
  Proof using FBLK FSH.   (*           R-pin (            (b)): the list its proof uses *)
    intros v RNG put0 put1 M M' XW C (HC & st & HM) HXB G E H0 H1. split; [exact HC|]. exists st.
    destruct HC as (CST & _ & _ & DJF & NFB & HCL & SCRF). destruct HM as [Hh T1 T2 T3 T4 Sw].
    pose proof (ic_fk _ _ _ _ _ CST) as GBLK. pose proof (ic_lb _ _ _ _ _ CST) as CLB.
    pose proof (ABase.ablk_lin _ _ GBLK) as (GL1 & GL2 & GL3 & GL4).
    (* the fake stack's fixed bytes: keepA's, and apart from every other range the frame lets change *)
    assert (FIX : forall a, ABase.al_fake (ca_L v) + 88 <= a < ABase.al_fake (ca_L v) + 36864 ->
              fk_metaA v a -> M' (Mem.wa a) = M (Mem.wa a)).
    { intros a Ha Hk.
      assert (Ua : bv_unsigned (Mem.wa a) = a).
      { apply Mem.wa_unsigned. unfold AFake_iface.FAKESZ in GL4. change (2 ^ 47) with 140737488355328 in GL4.
        change (2 ^ 64) with 18446744073709551616. lia. }
      assert (Fa : in_franges (fake_out (ca_L v)) a)
        by (unfold fake_out; cbn [in_franges]; left; unfold AFake_iface.FAKESZ; lia).
      apply E; rewrite Ua.
      - intros Hx. refine (DJF (fa_ofA (ca_sp v)) (ca_sp v - fa_ofA (ca_sp v)) _ a _ Fa); [|lia].
        right. left. lia.
      - intros Hx. destruct NFB as [NFK|[_ NFR]].
        + destruct (NFK a ltac:(unfold IA_NFR; lia)) as (cls & A & n & Hin & Ha').
          destruct (FBLK _ _ _ _ _ _ Hh Hin) as [B|B]; cbn [ABase.ab_addr ABase.ab_size] in B; lia.
        + exact (NFR a ltac:(unfold IA_NFR; lia) Fa).
      - intros Hx. refine (DJF (ca_CSP v - IA_CSTK) IA_CSTK _ a _ Fa); [|lia].
        right. right. left. split; reflexivity.
      - intros Hx. refine (DJF (shadow_of (ca_CSP v - IA_CSTK)) (Z.of_nat (nshz (ca_CSP v - IA_CSTK) IA_CSTK)) _ a _ Fa);
          [|lia].
        right. right. right. split; reflexivity.
      - intros Hx. refine (DJF (ca_S v) 7176 _ a _ Fa); [|lia].
        left. unfold ia_rdn. right. right. right. left. lia.
      - intros Hx. refine (DJF (ca_ZP v) 112 _ a _ Fa); [|lia].
        left. unfold ia_rdn. right. right. left. lia.
      - intros Hx. refine (DJF (ca_P0 v) (ca_NO v) _ a _ Fa); [|lia].
        left. unfold ia_rdn. right. right. right. right. right. left. lia.
      - apply (xw_outsideI (ca_LB v) (ca_L v) XW a HXB).
        + intros b Hin. destruct (FBLK _ _ _ _ _ _ Hh Hin) as [B|B]; lia.
        + (* the fake region lies apart from its shadow *)
          clear -Ha GBLK. rewrite ShadowSym.shadow_of_div. change (2 ^ 3) with 8.
          unfold ABase.ablk, ABase.KLS, ABase.AIMG_HI, AFake_iface.FAKESZ in *.
          Z.to_euclidean_division_equations; lia.
      - right. right. right. exact Hk. }
    assert (HDR : AInstanceF.fk_hdr_same (ca_L v) M M').
    { intros a Ha. apply FIX; [lia | left; exact Ha]. }
    assert (FLG : AInstanceF.fk_flags_same (ca_L v) M M').
    { intros c pos Hc Hp. pose proof (AFake_iface.fk_flag_range (ca_L v) c pos Hc Hp).
      apply FIX; [lia|]. right. exists c, pos. split; [exact Hc|]. split; [exact Hp | reflexivity]. }
    (* the frame's ranges, XW, and the fake region with its shadow, as an agree_out list *)
    assert (HA : agree_out (ia_mf_rngs v ++ ivl_fr XW ++ fake_out (ca_L v)) M M').
    { intros x Hn.
      assert (Hn1 : ~ in_franges (ia_mf_rngs v) (bv_unsigned x))
        by (intros H; apply Hn, in_franges_appA; left; exact H).
      assert (Hn2 : ~ in_franges (ivl_fr XW) (bv_unsigned x))
        by (intros H; apply Hn, in_franges_appA; right; apply in_franges_appA; left; exact H).
      assert (Hn3 : ~ in_franges (fake_out (ca_L v)) (bv_unsigned x))
        by (intros H; apply Hn, in_franges_appA; right; apply in_franges_appA; right; exact H).
      clear Hn. unfold ia_mf_rngs in Hn1. cbn [in_franges] in Hn1.
      apply E; try (intros H; apply Hn1; lia).
      - exact (outside_of_frI XW _ Hn2).
      - left. intros Hin. exact (Hn3 (SCRF _ Hin)). }
    (* the static tables' shadows: apart from the frame's ranges (tab_sh_apartA), from every block (ablk) and from the
       fake region and its shadow (ablk) *)
    assert (TD : forall P n, AddrAU.d_inflate_table__lbase <= P -> P + n <= (addr! (AddrAU.d_inflate_table__dext + 0x40)) -> 0 < n ->
              disj_franges (ia_mf_rngs v ++ ivl_fr XW ++ fake_out (ca_L v)) (shadow_of P) (Z.of_nat (nshz P n))).
    { intros P n Hp1 Hp2 Hn x Hx Hin.
      (*           port (   ,                 ): the bounds were the 11-15 shadow offsets of the tables (19032 / 19076);
         now the A twin's named form on AU *)
      assert (Hx' : 2147450880 + addr! (AddrAU.d_inflate_table__lbase / 8) <= x
                    < 2147450880 + addr! ((AddrAU.d_inflate_table__dext + 0x40 - 1) / 8 + 1)).
      { rewrite ShadowSym.shadow_of_div in Hx. unfold nshz in Hx. rewrite !Z.shiftr_div_pow2 in Hx by lia.
        change (2 ^ 3) with 8 in Hx. rewrite Z2Nat.id in Hx by (Z.to_euclidean_division_equations; lia).
        Z.to_euclidean_division_equations; lia. }
      apply in_franges_appA in Hin. destruct Hin as [Hin|Hin]; [exact (tab_sh_apartA v C P n Hp1 Hp2 Hn x Hx Hin)|].
      apply in_franges_appA in Hin. destruct Hin as [Hin|Hin].
      - destruct (xw_frI _ XW x HXB Hin) as ([lo hi] & [(b & Hb & B1 & B2)|[B1 B2]] & Bx); cbn [fst snd] in *.
        + pose proof (CLB b Hb) as AB. clear -Hx' B1 B2 Bx AB. unfold ABase.ablk, ABase.KLS, ABase.AIMG_HI in AB. lia.
        + clear -Hx' B1 B2 Bx GBLK. rewrite ShadowSym.shadow_of_div in B1, B2. change (2 ^ 3) with 8 in B1, B2.
          unfold ABase.ablk, ABase.KLS, ABase.AIMG_HI, AFake_iface.FAKESZ in *.
          Z.to_euclidean_division_equations; lia.
      - unfold fake_out in Hin. cbn [in_franges] in Hin. rewrite ShadowSym.shadow_of_div in Hin.
        change (2 ^ 3) with 8 in Hin.
        clear -Hx' Hin GBLK. unfold ABase.ablk, ABase.KLS, ABase.AIMG_HI, AFake_iface.FAKESZ in *.
        Z.to_euclidean_division_equations; lia. }
    constructor.
    - refine (FSH (ca_L v) RNG st (ca_LB v) M M'
                (ivl_ne (ia_mf_ivls v) ++ XW ++ [(ABase.al_fake (ca_L v), ABase.al_fake (ca_L v) + AFake_iface.FAKESZ);
                                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad (ABase.al_fake (ca_L v)),
                                          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad (ABase.al_fake (ca_L v))
                                          + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen AFake_iface.FAKESZ)])
                Hh _ _ _ HDR FLG).
      + intros x Hout. apply outside_appI in Hout. destruct Hout as [Hout HoutF].
        apply outside_neI in Hout.
        apply outside_appI in HoutF. destruct HoutF as [OX HoutF].
        unfold ia_mf_ivls in Hout. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside] in Hout, HoutF.
        destruct Hout as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & _). destruct HoutF as (O8 & O9 & _).
        apply E; [exact O1 | exact O2 | exact O3 | exact O4 | exact O5 | exact O6 | intros Hp; apply O7; lia | exact OX |].
        left. intros Hin. apply SCRF in Hin. unfold fake_out in Hin. cbn [in_franges] in Hin.
        rewrite shad_shadow_ofI in O9. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen in O9.
        change (Z.shiftr AFake_iface.FAKESZ 3) with (AFake_iface.FAKESZ / 8) in O9. lia.
      + intros x Hx. exact (wview_grows _ M M' x G Hx).
      + apply Forall_app. split; [apply Forall_neI; refine (Forall_impl _ _ HCL); intros iv Hiv Hne; left; exact (Hiv Hne)|].
        apply Forall_app. split.
        * refine (Forall_impl _ _ HXB). intros iv [Hiv|[B1 B2]]; [left; right; left; exact Hiv|].
          right. right. rewrite shad_shadow_ofI. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen.
          change (Z.shiftr AFake_iface.FAKESZ 3) with (AFake_iface.FAKESZ / 8). lia.
        * constructor; [cbv beta; right; left; cbn [fst snd]; lia|].
          constructor; [cbv beta; right; right; cbn [fst snd]; lia|]. constructor.
    - exact (shz_agree s6a_segs _ M M' AddrAU.d_inflate_table__lbase 62 ltac:(lia) ltac:(lia) HA (TD AddrAU.d_inflate_table__lbase 62 ltac:(lia) ltac:(lia) ltac:(lia)) T1).
    - exact (shz_agree s6a_segs _ M M' AddrAU.d_inflate_table__lext 62 ltac:(lia) ltac:(lia) HA (TD AddrAU.d_inflate_table__lext 62 ltac:(lia) ltac:(lia) ltac:(lia)) T2).
    - exact (shz0_agree s6a_segs _ M M' AddrAU.d_inflate_table__dbase 64 HA (TD AddrAU.d_inflate_table__dbase 64 ltac:(lia) ltac:(lia) ltac:(lia)) T3).
    - exact (shz0_agree s6a_segs _ M M' AddrAU.d_inflate_table__dext 64 HA (TD AddrAU.d_inflate_table__dext 64 ltac:(lia) ltac:(lia) ltac:(lia)) T4).
    - unfold stk_shw, shw, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at in *. destruct Sw as (A1 & A2 & A3).
      split; [exact A1|]. split; [exact A2|]. intros i Hi. exact (wview_grows s6a_segs M M' _ G (A3 i Hi)).
  Qed.

  (** G4's HP_mf: HPI across an arm's own writes MFRAMEA0 *)
  Theorem HP_mfI : forall (v : icvA) (RNG : footprint) (put0 put1 : Z) (M M' : word -> option byte),
    ictxA v -> HPI v RNG M -> MFRAMEA0 v put0 put1 M M' -> 0 <= put0 -> put1 <= ca_NO v -> HPI v RNG M'.
  Proof using FBLK FSH.   (*           R-pin (            (b)): the list its proof uses *)
    intros v RNG put0 put1 M M' C HM (_ & G & E) H0 H1.
    refine (HP_mfX v RNG put0 put1 M M' [] C HM (Forall_nil _) G _ H0 H1).
    intros x O1 O2 O3 O4 O5 O6 O7 _ _. exact (E x O1 O2 O3 O4 O5 O6 O7).
  Qed.

  (** the loop's KH (InflLoopTH6a): HPI across any arm's frame MFRAMEA *)
  Theorem HP_mfSI : forall (v : icvA) (RNG : footprint) (put0 put1 : Z) (M M' : word -> option byte),
    ictxA v -> HPI v RNG M -> MFRAMEA v put0 put1 M M' -> 0 <= put0 -> put1 <= ca_NO v -> HPI v RNG M'.
  Proof using FBLK FSH.   (*           R-pin (            (b)): the list its proof uses *)
    intros v RNG put0 put1 M M' C HM (_ & G & E) H0 H1.
    refine (HP_mfX v RNG put0 put1 M M' [] C HM (Forall_nil _) G _ H0 H1).
    intros x O1 O2 O3 O4 O5 O6 O7 _ K. exact (E x O1 O2 O3 O4 O5 O6 O7 K).
  Qed.

  (** the header loop's KH (InflHdLoopATH): HPI across MFRAMEAH, the record's ranges in live blocks *)
  Theorem HP_mfSHI : forall (v : icvA) (RNG : footprint) (hb : hbufsA) (g : gz_header) (put0 put1 : Z)
      (M M' : word -> option byte),
    ictxA v -> Forall (fun iv => inblkI (ca_LB v) (fst iv) (snd iv - fst iv)) (hfp_ivlsA (ca_hd v) hb g) ->
    HPI v RNG M -> MFRAMEAH v hb g put0 put1 M M' -> 0 <= put0 -> put1 <= ca_NO v -> HPI v RNG M'.
  Proof using FBLK FSH.   (*           R-pin (            (b)): the list its proof uses *)
    intros v RNG hb g put0 put1 M M' C HB HM (_ & G & E) H0 H1.
    refine (HP_mfX v RNG put0 put1 M M' (hfp_ivlsA (ca_hd v) hb g) C HM
              (Forall_impl _ (fun iv H => or_introl H) HB) G _ H0 H1).
    intros x O1 O2 O3 O4 O5 O6 O7 OX K. exact (E x O1 O2 O3 O4 O5 O6 O7 (hfp_outsideA _ _ _ _ OX) K).
  Qed.

  (** the entry's change (InflA_En6a.en_F and the mode word: InflA_CallA's CKK premise form), from the stack_malloc
      return memory to the loop's entry: HPI kept, the hbuf frame's first 24 bytes in a live block and its shadow in the
      fake region's shadow *)
  Theorem HP_enI : forall (v : icvA) (RNG : footprint) (M M1 : word -> option byte),
    ictxA v -> HPI v RNG M ->
    inblkI (ca_LB v) (ca_NF v) 24 ->
    shadow_of (ABase.al_fake (ca_L v)) <= shadow_of (ca_NF v) ->
    shadow_of (ca_NF v) + 8 <= shadow_of (ABase.al_fake (ca_L v)) + AFake_iface.FAKESZ / 8 ->
    agree_out (InflA_En6a.en_F v ++ [(ca_S v + 8, 4)]) M M1 -> (forall x, M x <> None -> M1 x <> None) ->
    HPI v RNG M1.
  Proof using FBLK FSH.   (*           R-pin (            (b)): the list its proof uses *)
    intros v RNG M M1 C HM HB HS1 HS2 AG G.
    pose proof (ia_P0 v C) as (_ & _ & HNO & _).
    refine (HP_mfX v RNG 0 0 M M1 [(ca_NF v, ca_NF v + 24); (shadow_of (ca_NF v), shadow_of (ca_NF v) + 8)] C HM _ G _
              ltac:(lia) ltac:(lia)).
    - constructor; [left; cbn [fst snd]; replace (ca_NF v + 24 - ca_NF v) with 24 by lia; exact HB|].
      constructor; [right; cbn [fst snd]; lia|]. constructor.
    - intros x O1 O2 O3 O4 O5 O6 _ OX _. apply AG. unfold InflA_En6a.en_F.
      cbn [app in_franges OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside] in *.
      destruct OX as (OX1 & OX2 & _). intros [H|[H|[H|[H|[H|[]]]]]].
      + apply O1. lia.
      + apply OX1. lia.
      + apply OX2. lia.
      + apply O3. lia.
      + apply O5. lia.
  Qed.
End HPA.
End FXG.
