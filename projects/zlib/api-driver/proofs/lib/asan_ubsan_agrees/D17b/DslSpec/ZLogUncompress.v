(* [comment removed for export]







 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate Uncompr GzHeader
     InflateHead HarnessFacts InflateLeave DeflateState Deflate.
Import -(notations) ZIface InflateState Inftrees InflateFast InflateArms Inflate Uncompr GzHeader InflateHead HarnessFacts InflateLeave DeflateState Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZLogFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZLiftFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZArmsFacts12. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZInfKeep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZLogCompress.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation HK := (hooksD req_zc G0).

(** the two requests *)
Definition RSI : Z := req_zc 1 SIZEOF_inflate_state.
Definition RWI : Z := req_zc (shl32 1 15) 1.
Lemma req_RSI : 1 <= RSI <= LIBREQ_MAX.  Proof. vm_compute. split; discriminate. Qed.
Lemma req_RWI : 1 <= RWI <= LIBREQ_MAX.  Proof. vm_compute. split; discriminate. Qed.

(** what the calls keep of an inflate state (besides the window block, tracked by the log bookkeeping): its own block id,
    wbits = 15, no header struct, a legal mode *)
Definition JST (b0 : N) (s : inflate_state) : Prop := is_self_blk s = b0 /\ is_wbits s = 15 /\ is_head s = 0 /\ gmode s.

Lemma JST_ibk : forall b0 s s', ibk s' = ibk s -> gmode s' -> JST b0 s -> JST b0 s'.
Proof.
  intros b0 s s' E G' (A & B & C & D). unfold ibk in E. injection E as E1 E2 E3 E4.
  unfold JST. rewrite E1, E3, E4. auto.
Qed.
Lemma JST_wbnz : forall b0 s, JST b0 s -> wbnz s.
Proof. intros b0 s (_ & B & _). unfold wbnz. rewrite B. reflexivity. Qed.

Section Ghost.
  Variables (t sc : Z) (cf : list Z).
  #[local] Abbreviation GH := (gh t sc cf).
  #[local] Abbreviation DEN := (den t sc cf).
  #[local] Abbreviation GR := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.gr t sc cf).
  #[local] Abbreviation EV := (ev t sc cf).
  #[local] Abbreviation TK := (tk t).

  (* ------------------------------------------------------------------- *)
  (** *** inflateInit2_ with windowBits = DEF_WBITS: one call *)
  (* ------------------------------------------------------------------- *)
  Lemma inflateInit2_gh : forall i L zc,
    inflateInit2_m ivar_16 HK zc DEF_WBITS (GH i L)
    = Prog.MRet (match GR i with
                 | Some (b, g) => let '(s, z) := iinit_state ivar_16 g b (zs_set_msg MSG_NULL (zc_strm zc)) in (Some s, zret0 z Z_OK)
                 | None => (None, zret0 (zs_set_msg MSG_NULL (zc_strm zc)) Z_MEM_ERROR)
                 end, GH (S i) (EV i RSI :: L)).
  Proof.
    intros i L zc. unfold inflateInit2_m. rewrite (sbind_run _ _ _ _ _ (zalloc_gh t sc cf i L 1 SIZEOF_inflate_state)).
    fold RSI. destruct (GR i) as [[b g]|]; [| reflexivity].
    change (iset_mode (iset_window (iset_window_blk (is_of_oracle (iv_lay ivar_16) g b) None) (arr_make 0 0)) HEAD)
      with (iinit_pre ivar_16 g b).
    rewrite (sbind_run _ _ _ _ _ (inflateReset2_pre ivar_16 HK g b _ (GH (S i) (EV i RSI :: L)))).
    cbn [Z.eqb Z_OK negb]. unfold sret. destruct (iinit_state _ _ _ _); reflexivity.
  Qed.

  (** the fresh stream's frame facts *)
  Lemma iinit_JST : forall g b z, JST b (fst (iinit_state ivar_16 g b z)) /\ is_window_blk (fst (iinit_state ivar_16 g b z)) = None.
  Proof.
    intros g b z. unfold JST, gmode, pmode.
    repeat split; reflexivity.
  Qed.

  (* ------------------------------------------------------------------- *)
  (** *** state facts: the setters the leave path applies keep [JST]; which touch the window block *)
  (* ------------------------------------------------------------------- *)
  Ltac jst_set := intros; unfold JST, gmode, pmode in *; match goal with s : inflate_state |- _ => destruct s end; cbn in *; tauto.
  Lemma JST_total b0 s v : JST b0 s -> JST b0 (iset_total s v).  Proof. jst_set. Qed.
  Lemma JST_check b0 s v : JST b0 s -> JST b0 (iset_check s v).  Proof. jst_set. Qed.
  Lemma JST_hold b0 s v : JST b0 s -> JST b0 (iset_hold s v).  Proof. jst_set. Qed.
  Lemma JST_bits b0 s v : JST b0 s -> JST b0 (iset_bits s v).  Proof. jst_set. Qed.
  Lemma JST_wsize b0 s v : JST b0 s -> JST b0 (iset_wsize s v).  Proof. jst_set. Qed.
  Lemma JST_whave b0 s v : JST b0 s -> JST b0 (iset_whave s v).  Proof. jst_set. Qed.
  Lemma JST_wnext b0 s v : JST b0 s -> JST b0 (iset_wnext s v).  Proof. jst_set. Qed.
  Lemma JST_window b0 s v : JST b0 s -> JST b0 (iset_window s v).  Proof. jst_set. Qed.
  Lemma JST_window_blk b0 s v : JST b0 s -> JST b0 (iset_window_blk s v).  Proof. jst_set. Qed.
  Lemma JST_MEM b0 s : JST b0 s -> JST b0 (iset_mode s MEM).
  Proof. intros (A & B & C & D). unfold JST, gmode, pmode in *. destruct s; cbn in *. repeat split; try assumption; try reflexivity. Qed.
  Lemma JST_TYPEDO b0 s : JST b0 s -> JST b0 (iset_mode s TYPEDO).
  Proof. intros (A & B & C & D). unfold JST, gmode, pmode in *. destruct s; cbn in *. repeat split; try assumption; try reflexivity. Qed.
  Lemma JST_uw_core b0 s src e c : JST b0 s -> JST b0 (uw_core s src e c).
  Proof.
    intros J. destruct (uw_core_shape s src e c) as (ws & wh & wn & w & ->).
    apply JST_whave, JST_wnext, JST_window, JST_wsize. exact J.
  Qed.
  Lemma JST_uw_fresh b0 s b g : JST b0 s -> JST b0 (uw_fresh s b g).
  Proof. intros J. unfold uw_fresh. apply JST_window, JST_window_blk. exact J. Qed.

  Ltac wb_set := intros; match goal with s : inflate_state |- _ => destruct s end; reflexivity.
  Lemma wb_total s v : is_window_blk (iset_total s v) = is_window_blk s.  Proof. wb_set. Qed.
  Lemma wb_check s v : is_window_blk (iset_check s v) = is_window_blk s.  Proof. wb_set. Qed.
  Lemma wb_hold s v : is_window_blk (iset_hold s v) = is_window_blk s.  Proof. wb_set. Qed.
  Lemma wb_bits s v : is_window_blk (iset_bits s v) = is_window_blk s.  Proof. wb_set. Qed.
  Lemma wb_mode s v : is_window_blk (iset_mode s v) = is_window_blk s.  Proof. wb_set. Qed.
  Lemma wb_uw_core s src e c : is_window_blk (uw_core s src e c) = is_window_blk s.
  Proof. destruct (uw_core_shape s src e c) as (ws & wh & wn & w & ->). destruct s; reflexivity. Qed.
  Lemma wb_uw_fresh s b g : is_window_blk (uw_fresh s b g) = Some b.
  Proof. unfold uw_fresh. destruct s; reflexivity. Qed.
  Lemma wbits_total s v : is_wbits (iset_total s v) = is_wbits s.  Proof. wb_set. Qed.
  Lemma wbits_check s v : is_wbits (iset_check s v) = is_wbits s.  Proof. wb_set. Qed.
  Lemma wbits_hold s v : is_wbits (iset_hold s v) = is_wbits s.  Proof. wb_set. Qed.
  Lemma wbits_bits s v : is_wbits (iset_bits s v) = is_wbits s.  Proof. wb_set. Qed.

  (* ------------------------------------------------------------------- *)
  (** *** updatewindow and the leave path under the ghost hooks *)
  (* ------------------------------------------------------------------- *)
  Lemma updatewindow_gh : forall i L s src e c,
    updatewindow HK s src e c (GH i L)
    = match is_window_blk s with
      | Some _ => Prog.MRet (Some (uw_core s src e c), GH i L)
      | None => Prog.MRet (match GR i with
                           | Some (b, g) => Some (uw_core (uw_fresh s b g) src e c)
                           | None => None
                           end, GH (S i) (EV i (req_zc (shl32 1 (is_wbits s)) 1) :: L))
      end.
  Proof.
    intros i L s src e c. unfold updatewindow. destruct (is_window_blk s) as [b|].
    - rewrite (sbind_run _ _ (GH i L) (Some s) (GH i L)) by reflexivity. apply uw_core_run.
    - rewrite (sbind_run _ _ (GH i L) (match GR i with Some (b, g) => Some (uw_fresh s b g) | None => None end)
                 (GH (S i) (EV i (req_zc (shl32 1 (is_wbits s)) 1) :: L))).
      + destruct (GR i) as [[b g]|]; [apply uw_core_run| reflexivity].
      + rewrite (sbind_run _ _ (GH i L) _ _ (zalloc_gh t sc cf i L _ _)). unfold sret.
        destruct (GR i) as [[b g]|]; reflexivity.
  Qed.

  (** the leave path: keeps [JST]; allocates at most the window, and only when there is none yet *)
  Lemma inf_leave_h_post : forall flush w i L b0, JST b0 (w_s w) ->
    exists s' zr i' L', inf_leave_h HK flush w (GH i L) = Prog.MRet ((s', zr), GH i' L') /\ JST b0 s' /\
      ((i' = i /\ L' = L /\ is_window_blk s' = is_window_blk (w_s w))
       \/ (is_window_blk (w_s w) = None /\ i' = S i /\ L' = EV i RWI :: L
           /\ is_window_blk s' = option_map fst (GR i)
           /\ (GR i = None -> zr_rc zr = Z_MEM_ERROR))).
  Proof.
    intros flush [s c r] i L b0 J. cbn [w_s] in J. unfold inf_leave_h. rewrite RESTORE_eq. cbn [w_s w_c w_r]. cbv zeta.
    match goal with |- context [match (if ?b then _ else _) with pair _ _ => _ end] => destruct b end; cbv beta iota.
    all: match goal with |- context [sbind (if ?b then _ else _) _ _] => destruct b end.
    all: try (rewrite (sbind_run _ _ (GH i L) _ (GH i L)) by reflexivity; unfold sret;
              eexists _, _, i, L; split; [reflexivity|]; split; [| left; split; [reflexivity| split; [reflexivity|]]];
              [repeat first [apply JST_check| apply JST_total| apply JST_bits| apply JST_hold| exact J]
              | rewrite ?wb_check, ?wb_total, ?wb_bits, ?wb_hold; reflexivity]).
    all: unfold sbind at 1; rewrite updatewindow_gh; rewrite ?wb_check, ?wb_total, ?wb_bits, ?wb_hold, ?wbits_check, ?wbits_total, ?wbits_bits, ?wbits_hold;
         (replace (is_wbits s) with 15 by (destruct J as (_ & B & _); symmetry; exact B)); fold RWI;
         destruct (is_window_blk s) as [bw|] eqn:W; cbn [Prog.mbind fst snd]; unfold sret.
    all: try (eexists _, _, i, L; split; [reflexivity|]; split; [| left; split; [reflexivity| split; [reflexivity| rewrite wb_uw_core, ?wb_check, ?wb_total, ?wb_bits, ?wb_hold; exact W]]];
              apply JST_uw_core; repeat first [apply JST_check| apply JST_total| apply JST_bits| apply JST_hold| exact J]).
    all: destruct (GR i) as [[b g]|] eqn:G; cbn [option_map fst];
         (eexists _, _, (S i), _; split; [reflexivity|]; split;
          [| right; split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [| intros X; first [discriminate X| reflexivity]]]]]]).
    all: first [ apply JST_uw_core; apply JST_uw_fresh | apply JST_MEM | rewrite wb_uw_core, wb_uw_fresh; reflexivity | rewrite wb_mode, ?wb_check, ?wb_total, ?wb_bits, ?wb_hold; exact W ];
         repeat first [apply JST_check| apply JST_total| apply JST_bits| apply JST_hold| exact J].
  Qed.

  (* ------------------------------------------------------------------- *)
  (** *** one inflate() call (head-less): keeps [JST]; allocates at most the window *)
  (* ------------------------------------------------------------------- *)
  Definition WPOST (s : inflate_state) (i : nat) (L : list zev) (s' : inflate_state) (zr : ZRet) (i' : nat) (L' : list zev) : Prop :=
    (i' = i /\ L' = L /\ is_window_blk s' = is_window_blk s)
    \/ (is_window_blk s = None /\ i' = S i /\ L' = EV i RWI :: L
        /\ is_window_blk s' = option_map fst (GR i)
        /\ (GR i = None -> zr_rc zr = Z_MEM_ERROR)).

  Lemma inflate_h0_post : forall s zc flush i L b0, JST b0 s ->
    exists s' zr i' L', inflate_h0 ivar_16 HK s zc flush (GH i L) = Prog.MRet ((s', zr), GH i' L') /\ JST b0 s' /\ WPOST s i L s' zr i' L'.
  Proof.
    intros s zc flush i L b0 J. unfold inflate_h0.
    rewrite (inflate_hm_headless' ivar_16 HK flush s zc gz_header_zero) by (destruct J as (_ & _ & C & _); exact C).
    unfold inflate_mh. rewrite (proj1 (gmode_check s)) by (destruct J as (_ & _ & _ & D); exact D). cbv zeta.
    set (s1 := if is_mode s =? TYPE then iset_mode s TYPEDO else s).
    assert (J1 : JST b0 s1) by (subst s1; destruct (is_mode s =? TYPE); [apply JST_TYPEDO; exact J| exact J]).
    assert (W1 : is_window_blk s1 = is_window_blk s) by (subst s1; destruct (is_mode s =? TYPE); [apply wb_mode| reflexivity]).
    clearbody s1.
    match goal with |- context [inf_loop ivar_16 flush ?w] =>
      pose proof (inf_loop_keepsB ivar_16 flush w (JST_wbnz b0 s1 J1)) as [KB KW];
      pose proof (inf_loop_mode ivar_16 flush w (proj2 (proj2 (proj2 J1)))) as KM;
      destruct (inf_loop ivar_16 flush w) as [stop w1] end.
    cbn [fst snd w_s] in KB, KW, KM.
    assert (J2 : JST b0 (w_s w1)) by (eapply JST_ibk; [exact KB| exact KM| exact J1]).
    assert (W2 : is_window_blk (w_s w1) = is_window_blk s) by (rewrite <- W1; exact (ibk_wblk _ _ KB)).
    destruct stop as [|rc].
    - (* leave path *)
      destruct (inf_leave_h_post flush w1 i L b0 J2) as (s' & zr & i' & L' & E & J' & W').
      unfold sbind. rewrite E. cbn [Prog.mbind fst snd]. unfold sret.
      eexists s', zr, i', L'. split; [reflexivity|]. split; [exact J'|].
      unfold WPOST. rewrite <- W2. exact W'.
    - (* return from inside the loop *)
      unfold sbind, sret. cbn [Prog.mbind fst snd].
      eexists _, _, i, L. split; [reflexivity|]. split; [exact J2|]. left. auto.
  Qed.

  (* ------------------------------------------------------------------- *)
  (** *** uncompress2's do-while body and loop *)
  (* ------------------------------------------------------------------- *)
  Definition WPOSTx (s : inflate_state) (i : nat) (L : list zev) (x' : u2st) (i' : nat) (L' : list zev) : Prop :=
    (i' = i /\ L' = L /\ is_window_blk (u2_s x') = is_window_blk s)
    \/ (is_window_blk s = None /\ i' = S i /\ L' = EV i RWI :: L
        /\ is_window_blk (u2_s x') = option_map fst (GR i)
        /\ (GR i = None -> u2_err x' = Z_MEM_ERROR)).

  Lemma hbody_post : forall source x i L b0, JST b0 (u2_s x) ->
    exists x' i' L', uncompress2_hbody ivar_16 HK source x (GH i L) = Prog.MRet (x', GH i' L') /\ JST b0 (u2_s x') /\ WPOSTx (u2_s x) i L x' i' L'.
  Proof.
    intros source x i L b0 J. unfold uncompress2_hbody.
    destruct (u2_avail_out x =? 0); destruct (u2_avail_in x =? 0);
    match goal with |- context [inflate_h0 ivar_16 HK (u2_s x) ?zc Z_NO_FLUSH] =>
      destruct (inflate_h0_post (u2_s x) zc Z_NO_FLUSH i L b0 J) as (s' & zr & i' & L' & E & J' & W');
      rewrite (sbind_run _ _ (GH i L) _ _ E); unfold sret;
      eexists _, i', L'; split; [reflexivity|]; cbn [u2_s u2_err]; split; [exact J'|];
      destruct W' as [W'|(W1 & W2 & W3 & W4 & W5)]; [left; exact W'| right; repeat (split; [assumption|]); intros X; cbn [zr_rc] in W5; exact (W5 X)]
    end.
  Qed.

  (** loop states: before any window attempt (A) or with the window granted at tick [iw] (B); after a denied attempt (C) the loop exits *)
  Definition stA (x : u2st) (i : nat) (L : list zev) (i0 : nat) (L0 : list zev) : Prop := is_window_blk (u2_s x) = None /\ i = i0 /\ L = L0.
  Definition stB (x : u2st) (i : nat) (L : list zev) (i0 : nat) (L0 : list zev) : Prop :=
    is_window_blk (u2_s x) = Some (Z.to_N (TK i0)) /\ DEN i0 = false /\ i = S i0 /\ L = EV i0 RWI :: L0.
  Definition stC (x : u2st) (i : nat) (L : list zev) (i0 : nat) (L0 : list zev) : Prop :=
    is_window_blk (u2_s x) = None /\ DEN i0 = true /\ i = S i0 /\ L = EV i0 RWI :: L0.

  Lemma GR_some : forall i b g, GR i = Some (b, g) -> DEN i = false /\ b = Z.to_N (TK i).
  Proof. intros i b g. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.gr. destruct (DEN i); [discriminate| intros E; injection E; auto]. Qed.
  Lemma GR_none : forall i, GR i = None -> DEN i = true.
  Proof. intros i. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.gr. destruct (DEN i); [reflexivity| discriminate]. Qed.

  Lemma hloop_post : forall k source n x i L b0 i0 L0, Z.to_nat n = k -> JST b0 (u2_s x) -> (stA x i L i0 L0 \/ stB x i L i0 L0) ->
    exists x' i' L', uncompress2_hloop ivar_16 HK source n x (GH i L) = Prog.MRet (x', GH i' L') /\ JST b0 (u2_s x')
                    /\ (stA x' i' L' i0 L0 \/ stB x' i' L' i0 L0 \/ stC x' i' L' i0 L0).
  Proof.
    induction k as [|k IH]; intros source n x i L b0 i0 L0 Hn J ST.
    - exists x, i, L. unfold uncompress2_hloop. rewrite sloopZ_le0 by lia. split; [reflexivity|]. split; [exact J| tauto].
    - unfold uncompress2_hloop. rewrite sloopZ_step by lia. fold (uncompress2_hloop ivar_16 HK source (n - 1)).
      destruct (hbody_post source x i L b0 J) as (x1 & i1 & L1 & E1 & J1 & W1).
      rewrite (sbind_run _ _ (GH i L) (u2_err x1 =? Z_OK, x1) (GH i1 L1)) by (rewrite (sbind_run _ _ (GH i L) _ _ E1); reflexivity).
      cbn [fst snd].
      (* where we stand after the body *)
      assert (ST1 : stA x1 i1 L1 i0 L0 \/ stB x1 i1 L1 i0 L0 \/ (stC x1 i1 L1 i0 L0 /\ u2_err x1 = Z_MEM_ERROR)).
      { destruct ST as [(SA & -> & ->)|(SB & DB & -> & ->)]; destruct W1 as [(-> & -> & W)|(W0 & -> & -> & W & WR)].
        - left. unfold stA. rewrite W, SA. auto.
        - destruct (GR i0) as [[b g]|] eqn:G.
          + destruct (GR_some _ _ _ G) as [D ->]. right; left. unfold stB. cbn [option_map fst] in W. auto.
          + right; right. unfold stC. cbn [option_map] in W. pose proof (GR_none _ G). auto.
        - right; left. unfold stB. rewrite W, SB. auto.
        - rewrite SB in W0. discriminate W0. }
      destruct (u2_err x1 =? Z_OK) eqn:EZ.
      + (* another trip: not the denied case *)
        destruct ST1 as [S1|[S1|[S1 ER]]]; [| | rewrite ER in EZ; discriminate EZ].
        * apply (IH source (n - 1) x1 i1 L1 b0 i0 L0); [lia| exact J1| left; exact S1].
        * apply (IH source (n - 1) x1 i1 L1 b0 i0 L0); [lia| exact J1| right; exact S1].
      + unfold sret. exists x1, i1, L1. split; [reflexivity|]. split; [exact J1|]. destruct ST1 as [S1|[S1|[S1 _]]]; tauto.
  Qed.

  (* ------------------------------------------------------------------- *)
  (** *** THE RUN of uncompress2 from the empty log: <= 2 calls, allocations then their frees *)
  (* ------------------------------------------------------------------- *)
  Theorem uncompress2_run : forall dl inb n,
    exists a g', uncompress2_hm ivar_16 HK dl inb n (GH 0 []) = Prog.MRet (a, g')
      /\ zg_sched32 g' = sc /\ zg_cfg g' = cf
      /\ (exists k, zg_tick g' = ticks k t /\ (k <= 2)%nat)
      /\ (exists es, allocs_only es /\ Forall req_okT es /\ (nZA es <= 2)%nat /\ rev (zg_log g') = es ++ frees_of es).
  Proof.
    intros dl inb n. unfold uncompress2_hm. rewrite (sbind_run _ _ (GH 0 []) _ _ (inflateInit2_gh 0 [] _)).
    destruct (GR 0) as [[b g]|] eqn:G0'.
    2: { (* the state block denied: no stream *)
      unfold sret. eexists _, _. split; [reflexivity|]. cbn [zg_sched32 zg_cfg zg_tick zg_log gh]. split; [reflexivity|]. split; [reflexivity|].
      split; [exists 1%nat; split; [reflexivity| lia]|].
      exists [EV 0 RSI]. pose proof (GR_none 0 G0') as D0. unfold ev. rewrite D0. cbn.
      split; [repeat constructor| split; [repeat constructor| split; [cbn; lia| reflexivity]]]. }
    destruct (GR_some _ _ _ G0') as [D0 ->].
    destruct (iinit_state ivar_16 g (Z.to_N (TK 0)) (zs_set_msg MSG_NULL (zc_strm (mkZCall [] 0 zstrm0)))) as [s0 z0] eqn:EI.
    pose proof (iinit_JST g (Z.to_N (TK 0)) (zs_set_msg MSG_NULL (zc_strm (mkZCall [] 0 zstrm0)))) as [J0 W0]. rewrite EI in J0, W0. cbn [fst] in J0, W0.
    cbv beta iota.
    match goal with |- context [uncompress2_hloop ivar_16 HK inb ?fuel ?x0 ] =>
      destruct (hloop_post (Z.to_nat fuel) inb fuel x0 1%nat [EV 0 RSI] (Z.to_N (TK 0)) 1%nat [EV 0 RSI] eq_refl J0
                  (or_introl (conj W0 (conj eq_refl eq_refl)))) as (x' & i' & L' & EL & J' & ST') end.
    rewrite (sbind_run _ _ (GH 1 [EV 0 RSI]) _ _ EL). cbv beta iota zeta.
    match goal with |- context [inflateEnd_m HK (u2_s x') ?zc] =>
      destruct (inflateEnd_log req_zc G0 (u2_s x') zc (GH i' L')) as [r ER] end.
    assert (CK : inflateStateCheck (u2_s x') = false) by (apply (proj1 (gmode_check _)); destruct J' as (_ & _ & _ & D); exact D).
    rewrite CK in ER.
    (* zlib 1.4 (model move M3,                  ): the 1.4 body has no (destLen_out, lft) case split before
       inflateEnd (the 1.3.1 text destructed its two tests here) *)
    rewrite (sbind_run _ _ (GH i' L') _ _ ER); unfold sret;
      (eexists _, _; split; [reflexivity|]); cbn [zg_sched32 zg_cfg zg_tick zg_log gh]; (split; [reflexivity|]); (split; [reflexivity|]);
      unfold iend_frees; (destruct J' as (SB & _ & _ & _)); rewrite SB;
      (destruct ST' as [(WA & -> & ->)|[(WB & DB & -> & ->)|(WC & DC & -> & ->)]]);
      first [rewrite WA| rewrite WB| rewrite WC]; cbn [ofree app rev];
      (split; [first [exists 1%nat; split; [reflexivity| lia]| exists 2%nat; split; [reflexivity| lia]]|]);
      unfold ev; rewrite ?D0, ?DB, ?DC; cbn [rev app];
      first [ exists [ZA (Z.to_N (TK 0)) RSI]; cbn; split; [repeat constructor| split; [repeat constructor; apply req_RSI| split; [lia| reflexivity]]]
            | exists [ZA (Z.to_N (TK 0)) RSI; ZA (Z.to_N (TK 1)) RWI]; cbn; split; [repeat constructor| split; [repeat constructor; first [apply req_RSI| apply req_RWI]| split; [lia| reflexivity]]]
            | exists [ZA (Z.to_N (TK 0)) RSI; ZD (TK 1)]; cbn; split; [repeat constructor| split; [repeat constructor; apply req_RSI| split; [lia| reflexivity]]] ].
  Qed.
End Ghost.

(* ===================================================================== *)
(** ** THE PREMISE of the top assembly: [ZArmsFacts12.LOGU2_stmt] *)
(* ===================================================================== *)
Theorem LOGU2 : LOGU2_stmt.
Proof.
  split.
  - intros dl inb n t sc cf a g' E.
    destruct (uncompress2_run t sc cf dl inb n) as (a0 & g0 & E0 & _ & _ & _ & es & HA & HR & Hn & HL).
    change (gh t sc cf 0 []) with (mkG t sc cf []) in E0. rewrite E0 in E. injection E; intros <- <-.
    split.   (* J3 (e): the requests, and the per-call count (log_reqsN 2) *)
    + rewrite <- (rev_involutive (zg_log g0)), HL, rev_app_distr. apply Forall_app. split; apply Forall_rev; [apply frees_onlyZ_reqT, frees_of_onlyZ| exact HR].
    + rewrite <- nZA_rev, HL, nZA_app, (frees_onlyZ_nZA _ (frees_of_onlyZ es)). lia.
  - intros dl inb n _ _ [t sc cf lg] Hlg. cbn [zg_log] in Hlg. subst lg.
    destruct (uncompress2_run t sc cf dl inb n) as (a0 & g0 & E0 & Hsc & Hcf & (k & Htk & Hk) & es & HA & HR & Hn & HL).
    exists a0, g0. split; [exact E0|]. split; [| exact I].
    constructor; cbn [zg_sched32 zg_cfg zg_tick zg_log].
    + exact Hsc.
    + exact Hcf.
    + exists k. split; [exact Htk| lia].
    + rewrite <- (rev_involutive (zg_log g0)), HL, rev_app_distr. apply Forall_app. split; apply Forall_rev; [apply frees_onlyZ_reqT, frees_of_onlyZ| exact HR].
    + rewrite <- nZA_rev, HL, nZA_app, (frees_onlyZ_nZA _ (frees_of_onlyZ es)). lia.
    + apply (balanced_lifo (zg_log g0) es HA HL).
Qed.


(* ===================================================================== *)
(** ** the              obligation of uncompress2 (pf m0090,           ): the scalars the arm prints / the byte count it copies.
    NOT provable by the shallow passes of this file: every conjunct needs the put+left / next+have / total_out / ret bookkeeping
    through the 31 inflate arms plus fuel sufficiency = mz's deep lane [InflateInvCall.inflate_ui] (leaf predicate [zret_ok]),
    whose leave obligation [leave_ui_stmt] is open.  Recorded here as the ONE shared text; a named pure premise [U2SHAPE] of the
    arm-2 walk until M2's inflate lane (or a relational pass here) discharges it. *)
(* ===================================================================== *)
Definition uncompress_shape (dl n : Z) (a : (Z * list Z * Z) * Z) : Prop :=
  let '((rc, out, dl'), slen') := a in
  - 2^31 <= rc < 2^31 /\ 0 <= slen' <= n /\ 0 <= dl' < 2^64 /\ zlength out <= dl /\ (rc = Z_OK -> dl' = zlength out).

Definition U2SHAPE_stmt : Prop :=
  forall t sc cf dl inb a g', 0 <= dl < 2^63 -> bytesZ inb ->
    uncompress2_hm ivar_16 HK dl inb (zlength inb) (mkG t sc cf []) = Prog.MRet (a, g') -> uncompress_shape dl (zlength inb) a.
