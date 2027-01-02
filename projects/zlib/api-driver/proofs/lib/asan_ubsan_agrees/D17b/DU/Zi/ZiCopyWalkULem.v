(*        (seat of             )             A LABELLED TRIAL EDITION of u0's cut (        , whose own header
   follows): NOT THE ROW OWNER's EDITION (the Orig row is           's), UNREAD. It ADDS, where u0's marker lines
   stand, the walk of the ORIGINAL (issued zlib 1.4, no patch 02) inflateCopy's changed code at the UBSan build:
   `issued_dist_in`, `issued_dist_out` and `lendist_step` (+ 0x188 .. + 0x1f8: ONE range test, lencode's, and both
   stores under it: in the place of the patched lencode_step AND distcode_step). Every other line is u0's cut. *)
(* u0             A              CUT of the patched DU/Zi/ZiCopyWalkULem.v for the ORIGINAL UBSan image, on
               's decision of           (                                                                            
   two-walk-pieces-need-an-owner-2014). NOT THE ROW OWNER's EDITION (the Orig row is           's), NOT OWNER-BUILT,
   UNREAD. The mover refuses the whole text because two of its 57 items cite code of inflateCopy that differs between
   the patched and the original zlib (inflateCopy + 0x188, + 0x1d8). This cut keeps, VERBATIM, the 53 items that name
   no image address and memcpy_Z (which names memcpy's entry by its symbol only), and DROPS three items: lencode_step,
   distcode_step (the changed code) and copy_tail (its proof calls the two). Each dropped range is one marker line.
   Nothing else is changed. The three dropped lemmas need an owner for the original inflateCopy; Orig/DU/Zi/
   ZiCopyTailU.v cites two of them and stays red until then.
   the                                             , 729 lines. *)
(** * DU/Zi/ZiCopyWalkULem: helper lemmas of ZiCopyWalkUProof (pc-inflate). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateApi2.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From stdpp Require list_basics.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import USpPres. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require Import HookRawU ZiCopyU ZiCopyWalkU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import HookU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require H_uwrunU.   (* zlib 1.4: memcpy_Z0 (whave may be 0), cb_split3 / cb_merge3 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require F_fmt_fp_lib Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.   (* rw_cells_app *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require F_memcpy.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Ltac bf K := first [br_f K; try clear K | idtac].
Ltac bt K := first [br_t K; try clear K | idtac].

(** a window list inside another (sub_fp), by lia *)
Ltac subfp := let x := fresh "x" in let Hx := fresh "Hx" in
  intros x Hx; cbn [outside] in *; repeat match goal with |- _ /\ _ => split end; try exact I; lia.

(** carry every visible cell of memory [m0] to [m1] across [munch W m0 m1] (the ones whose range misses W, by lia) *)
Ltac xport_all m0 m1 MU WM :=
  repeat match goal with
  | H : rw_cells ?sg m0 ?A ?cs |- _ =>
      let H' := fresh "Hx" in
      first [ assert (H' : rw_cells sg m1 A cs)
                by (eapply rw_cells_transport; [exact H| exact MU| exact WM| cbn [disjoint_from]; simpl_sizes; lia]);
              clear H; rename H' into H
            | idtac "xport: dropping" H; clear H ]
  end.

Section L.
  Context {rc : runConstT}.

  Lemma implM_prefix' : forall {A} (c : Monad.M PState A) s Q ms,
    evt psegs (fun ms' => implM psegs c s Q ms') ms -> implM psegs c s Q ms.
  Proof. intros A c s Q ms H0. eapply implM_evt; [exact H0|]. intros ms' H'; exact H'. Qed.
  Lemma implM_getD' : forall {A} (f : DS -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PState bptr DslZlib.zt DslZlib.zobj A) d s Q ms,
    implM psegs (f d d) s Q ms -> implM psegs (bindD getD f d) s Q ms.
  Proof.
    intros A f d s Q ms H0. unfold bindD, getD.
    eapply implM_bind with (Q1 := fun a s' ms' => a = (d, d) /\ s' = s /\ ms' = ms).
    - apply implM_ret. apply evt_done. auto.
    - intros a s' ms' (-> & -> & ->). cbn [fst snd]. exact H0.
  Qed.
  #[local] Abbreviation MDZ := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PState bptr DslZlib.zt DslZlib.zobj).
  Lemma implM_ret_then : forall {B} (X : unit -> MDZ B) d s Q ms,
    implM psegs (X tt d) s Q ms -> implM psegs (bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret tt) X d) s Q ms.
  Proof.
    intros B X d s Q ms H0.
    eapply implMD_bind with (Q1 := fun p s' ms' => p = (tt, d) /\ s' = s /\ ms' = ms).
    - apply implMD_ret. apply evt_done. auto.
    - intros a d' s' ms' (E & -> & ->). inversion E; subst. exact H0.
  Qed.
  Lemma implM_modify_ret' : forall {B} (f : DS -> DS) (b : B) d s (Q : B * DS -> PState -> machine_state -> Prop) ms,
    evt psegs (Q (b, f d) s) ms -> implM psegs (bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify f) (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret b) d) s Q ms.
  Proof.
    intros B f b d s Q ms H0. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret.
    eapply implMD_bind with (Q1 := fun p s' ms' => p = (tt, f d) /\ s' = s /\ ms' = ms).
    - apply implMD_modify. apply evt_done. auto.
    - intros a d' s' ms' (E & -> & ->). inversion E; subst. apply implMD_ret. exact H0.
  Qed.

  (** a client range lies above the stack pointer or below ATOP (an image static or a heap block) *)
  Lemma rclient_below_or_above : forall st LB m SP A n, RHEAP st LB m -> rclient_range LB SP A n ->
    SP <= A \/ A + n <= ATOP.
  Proof.
    intros st LB m SP A n HP [H|[H|(b & Hb & H1 & H2)]].
    - left; lia.
    - right. destruct H as (H1 & H2 & _). pose proof (@ATOP_lo rc). lia.
    - right. pose proof (DU.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb) as (R1 & R2 & R3 & R4 & R5). lia.
  Qed.

  Lemma sd_alloc_n_self0 : forall (d : DS), sd_alloc_n d (d_alloc_n d) = sd_alloc_n (sd_blocks d ([] ++ d_blocks d)) (d_alloc_n (sd_alloc_n d (d_alloc_n d))).
  Proof. intros []; reflexivity. Qed.

  (** cell lists, field by field (the stepper finds a load's cell by its exact address, and computes a cell's size in
      unary: a big byte run is kept apart, see [hide]) *)
  Lemma rw_cells_cons2 : forall m A c1 c2 cs,
    rw_cells psegs m A (c1 :: c2 :: cs) <-> rw_cells psegs m A [c1] /\ rw_cells psegs m (A + Z.of_nat (csize c1)) (c2 :: cs).
  Proof.
    intros. change (c1 :: c2 :: cs) with ([c1] ++ (c2 :: cs)). rewrite rw_cells_app. cbn [cells_size].
    rewrite Nat.add_0_r. reflexivity.
  Qed.

  (* zlib 1.4 (                 ): 14 cells (ZiCopyWalkU.is_cells: whave at S + 76 between two byte runs) *)
  Lemma is_cells_split : forall m S strm mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5,
    rw_cells psegs m S (is_cells strm mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5) <->
    rw_cells psegs m S [C8 (Z_to_bv 64 strm)] /\ rw_cells psegs m (S + 8) [C4 (Z_to_bv 64 mode)]
    /\ rw_cells psegs m (S + 12) [CB 56 b1] /\ rw_cells psegs m (S + 68) [C4 (Z_to_bv 64 wbits)]
    /\ rw_cells psegs m (S + 72) [CB 4 b2] /\ rw_cells psegs m (S + 76) [C4 (Z_to_bv 64 whave)]
    /\ rw_cells psegs m (S + 80) [CB 8 b2'] /\ rw_cells psegs m (S + 88) [C8 (Z_to_bv 64 win)]
    /\ rw_cells psegs m (S + 96) [CB 24 b3] /\ rw_cells psegs m (S + 120) [C8 (Z_to_bv 64 lc)]
    /\ rw_cells psegs m (S + 128) [C8 (Z_to_bv 64 dc)] /\ rw_cells psegs m (S + 136) [CB 24 b4]
    /\ rw_cells psegs m (S + 160) [C8 (Z_to_bv 64 nx)] /\ rw_cells psegs m (S + 168) [CB 7008 b5].
  Proof.
    intros. unfold is_cells. rewrite !rw_cells_cons2. cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ].
    replace (S + 8 + 4) with (S + 12) by lia. replace (S + 12 + 56) with (S + 68) by lia.
    replace (S + 68 + 4) with (S + 72) by lia. replace (S + 72 + 4) with (S + 76) by lia.
    replace (S + 76 + 4) with (S + 80) by lia. replace (S + 80 + 8) with (S + 88) by lia.
    replace (S + 88 + 8) with (S + 96) by lia. replace (S + 96 + 24) with (S + 120) by lia.
    replace (S + 120 + 8) with (S + 128) by lia. replace (S + 128 + 8) with (S + 136) by lia.
    replace (S + 136 + 24) with (S + 160) by lia. replace (S + 160 + 8) with (S + 168) by lia.
    reflexivity.
  Qed.

  Lemma zs_cells_split : forall m A z0 state za zf opq z1,
    rw_cells psegs m A (zs_cells z0 state za zf opq z1) <->
    rw_cells psegs m A [CB 56 z0] /\ rw_cells psegs m (A + 56) [C8 (Z_to_bv 64 state)]
    /\ rw_cells psegs m (A + 64) [C8 (Z_to_bv 64 za)] /\ rw_cells psegs m (A + 72) [C8 (Z_to_bv 64 zf)]
    /\ rw_cells psegs m (A + 80) [C8 (Z_to_bv 64 opq)] /\ rw_cells psegs m (A + 88) [CB 24 z1].
  Proof.
    intros. unfold zs_cells. rewrite !rw_cells_cons2. cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ].
    replace (A + 56 + 8) with (A + 64) by lia. replace (A + 64 + 8) with (A + 72) by lia.
    replace (A + 72 + 8) with (A + 80) by lia. replace (A + 80 + 8) with (A + 88) by lia.
    reflexivity.
  Qed.

  (** a fact the stepper must not see (it would compute a big cell's size in unary and drop it): carried by hand *)
  Definition hide (P : Prop) : Prop := P.

  (** inflateStateCheck's mode test: addw mode, -16212 (lw sign-extends; 0 <= mode < 2^31) *)
  Lemma swrap_mode : forall mode, 0 <= mode < 2^31 -> bv_swrap 32 (mode + 18446744073709535404) = mode - 16212.
  Proof.
    intros mode H. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
    change (2 ^ Z.of_N 32) with (2^32). change (2 ^ 32 `div` 2) with (2^31).
    ZBridge.mlia.
  Qed.

  Lemma mode_ltu : forall mode, 0 <= mode < 2^31 ->
    bv_ltu (Z_to_bv 64 (mode - 16212)) (Z_to_bv 64 (-32)) = ((mode <? 16180) || (16211 <? mode)).
  Proof.
    intros mode H. unfold bv_ltu. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
    change (2 ^ Z.of_N 64) with (2^64).
    destruct (Z.ltb_spec mode 16180), (Z.ltb_spec 16211 mode); cbn [orb]; apply Z.ltb_lt || apply Z.ltb_ge; ZBridge.mlia.
  Qed.

  Lemma m32_small : forall x, 0 <= x < 2^32 -> DslBytes.m32 x = x.
  Proof.
    intros x H. unfold DslBytes.m32. change DslBytes.ones32 with (Z.ones 32). rewrite Z.land_ones by lia.
    apply Z.mod_small; lia.
  Qed.

  Lemma sd_alloc_n_selfx : forall (d : DS) x, sd_alloc_n d x = sd_alloc_n (sd_blocks d ([] ++ d_blocks d)) (d_alloc_n (sd_alloc_n d x)).
  Proof. intros [] x; reflexivity. Qed.
  Lemma d_alloc_n_sd : forall (d : DS) x, d_alloc_n (sd_alloc_n d x) = x.
  Proof. intros [] x; reflexivity. Qed.

  Lemma is_cells_size : forall strm mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5,
    Z.of_nat (cells_size (is_cells strm mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5)) = 7176.
  Proof. reflexivity. Qed.
  Lemma zs_cells_size : forall z0 state za zf opq z1, Z.of_nat (cells_size (zs_cells z0 state za zf opq z1)) = 112.
  Proof. reflexivity. Qed.

  (** whole-region transports, the size given (never computed in unary) *)
  Lemma rw_cells_transport_n : forall W (m m' : mem) A cs n, Z.of_nat (cells_size cs) = n ->
    rw_cells psegs m A cs -> munch W m m' -> wmono psegs m m' -> disjoint_from W A n -> rw_cells psegs m' A cs.
  Proof. intros W m m' A cs n E H MU WM D. eapply rw_cells_transport; [exact H| exact MU| exact WM|]. rewrite E. exact D. Qed.
  Lemma rpres_rw_cells_n : forall LB SP X (m m' : mem) A cs n, Z.of_nat (cells_size cs) = n ->
    rpres LB SP X m m' -> rw_cells psegs m A cs -> rclient_range LB SP A n -> (forall a, A <= a < A + n -> ~ X a) ->
    rw_cells psegs m' A cs.
  Proof. intros LB SP X m m' A cs n E HP H R NX. eapply rpres_rw_cells; [exact HP| exact H| rewrite E; exact R| rewrite E; exact NX]. Qed.

  (** the D-monad's bind with the continuation as the post (continuation-passing) *)
  Lemma implMD_bind_cps : forall {A B} (mm : MDZ A) (k : A -> MDZ B) d s Q ms,
    implM psegs (mm d) s (fun pr s' ms' => implM psegs (k (fst pr) (snd pr)) s' Q ms') ms -> implM psegs (bindD mm k d) s Q ms.
  Proof. intros A B mm k d s Q ms H. eapply implMD_bind; [exact H|]. intros a d' s' ms' H'. exact H'. Qed.
  Lemma implM_modify_seq : forall {B} (f : DS -> DS) (X : unit -> MDZ B) d s Q ms,
    implM psegs (X tt (f d)) s Q ms -> implM psegs (bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify f) X d) s Q ms.
  Proof.
    intros B f X d s Q ms H. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify.
    eapply implMD_bind with (Q1 := fun p s' ms' => p = (tt, f d) /\ s' = s /\ ms' = ms).
    - apply implMD_modify. apply evt_done. auto.
    - intros a d' s' ms' (E & -> & ->). inversion E; subst. exact H.
  Qed.

  (** a client range for a stack pointer is one for any lower stack pointer *)
  Lemma rclient_range_mono : forall LB SP SP' A n, SP' <= SP -> rclient_range LB SP A n -> rclient_range LB SP' A n.
  Proof. intros LB SP SP' A n HS [H|[H|H]]; [left; lia| right; left; exact H| right; right; exact H]. Qed.

  (* u0 CUT: lines 200 to 241 of the source stood here (42 lines): lencode_step and its comment: it cites CHANGED code of inflateCopy (+ 0x188, + 0x1d8); to be proved anew for the original *)

  (* u0 CUT: lines 243 to 281 of the source stood here (39 lines): distcode_step and its comment: it cites CHANGED code of inflateCopy (+ 0x1d8, + 0x230); to be proved anew for the original *)

  (*                  , FOR THE ORIGINAL inflateCopy (a labelled trial): the issued law of distcode (ZiCopyU's
     rebase_issued_dist), by lencode's side of the source's codes[] *)
  Lemma issued_dist_in : forall S NB lp dp, in_codes S lp ->
    rebase_issued_dist S NB lp dp = NB + IS_CODES + (dp - codes_lo S).
  Proof.
    intros S NB lp dp [H1 H2]. unfold rebase_issued_dist.
    rewrite (proj2 (Z.leb_le _ _) H1), (proj2 (Z.leb_le _ _) H2). reflexivity.
  Qed.

  Lemma issued_dist_out : forall S NB lp dp, ~ in_codes S lp -> rebase_issued_dist S NB lp dp = dp.
  Proof.
    intros S NB lp dp H. unfold rebase_issued_dist, in_codes in *.
    destruct (Z.leb_spec (codes_lo S) lp); destruct (Z.leb_spec lp (codes_last S)); cbn; try reflexivity. lia.
  Qed.

  (**                  , read off the ORIGINAL 1.4 UBSan image (                                             ,
      inflateCopy =        ): the ISSUED rebase of lencode and distcode, + 0x188 (       ) .. + 0x1f8 (       ): ONE
      range test, lencode's; under it lencode := the copy's codes + (lencode - codes) and distcode := the copy's
      codes + (distcode - codes), the source's distcode read from S + 128. UBSan's guard on the distcode sum (`srl
      a5,a4,2 ; li a7,1444 ; bltu a7,a5,<unimp>`) traps unless codes <= distcode < codes + 4 * (ENOUGH + 1): THE
      PREMISE [NT]. s0 = the copy NS, s1 = the source state S, a1 = NS + 1384, a2 = S + 1384, a3 = lencode, s4 =
      8192; scratch a3 .. a7. In the place of the patched text's lencode_step and distcode_step. *)
  Lemma lendist_step : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 a0 a4 a5 a6 a7 s2 s3 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (S NS lc dc : Z),
    0 < S -> S + 7176 <= 2^47 -> 0 < NS -> NS + 7176 <= 2^47 -> 0 <= lc < 2^64 -> 0 <= dc < 2^64 ->
    (NS + 7176 <= S \/ S + 7176 <= NS) ->
    (in_codes S lc -> codes_lo S <= dc < codes_lo S + CODE_SIZE * (ENOUGH + 1)) ->
    rw_cells psegs m (S + 128) [C8 (Z_to_bv 64 dc)] ->
    rw_cells psegs m (NS + 120) [C8 (Z_to_bv 64 lc)] -> rw_cells psegs m (NS + 128) [C8 (Z_to_bv 64 dc)] ->
    mem_inv psegs m ->
    (forall a3' a4' a5' a6' a7' m', munch [(NS + 120, NS + 136)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (NS + 120) [C8 (Z_to_bv 64 (rebase S NS lc))] ->
       rw_cells psegs m' (NS + 128) [C8 (Z_to_bv 64 (rebase_issued_dist S NS lc dc))] ->
       evt psegs Q (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) (Z_to_bv 64 S) a0 (Z_to_bv 64 (NS + 1384)) (Z_to_bv 64 (S + 1384))
                  a3' a4' a5' a6' a7' s2 s3 (Z_to_bv 64 8192) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 (addr! (AddrU.f_inflateCopy + 0x1f8))) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) (Z_to_bv 64 S) a0 (Z_to_bv 64 (NS + 1384)) (Z_to_bv 64 (S + 1384))
               (Z_to_bv 64 lc) a4 a5 a6 a7 s2 s3 (Z_to_bv 64 8192) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrU.f_inflateCopy + 0x188))) fc None m (seg_rom psegs)).
  Proof.
    intros until dc. intros S0 SH N0 NH LC0 DC0 DJ NT SD CL CD MI K.
    pose proof (munch_refl [(NS + 120, NS + 136)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* bltu a3,a2,+ 0x1f8 *)
    zstep.
    destruct (Z_lt_le_dec lc (S + 1384)) as [L1|L1].
    - bt BB1.
      assert (NI : ~ in_codes S lc)
        by (unfold in_codes, codes_lo, codes_last, IS_CODES, CODE_SIZE, ENOUGH, ENOUGH_LENS, ENOUGH_DISTS; cbn; lia).
      eapply K; [exact MU| exact WM| exact MI| |].
      + rewrite (rebase_out S NS lc) by exact NI. exact CL.
      + rewrite (issued_dist_out S NS lc dc) by exact NI. exact CD.
    - (* lui ; addw ; bltu <trap> *)
      bf BB1. zstep. zstep. zstep. bf BB2.
      (* addw a4,s4,-1032 (s4 = 8192) ; add ; li ; bgeu <trap> *)
      zstep. zstep. zstep. zstep. bf BB3.
      (* lui ; addw ; add ; bltu a4,a3,+ 0x1f8 *)
      zstep. zstep. zstep. zstep.
      destruct (Z_lt_le_dec (S + 7156) lc) as [L2|L2].
      + bt BB4.
        assert (NI : ~ in_codes S lc)
          by (unfold in_codes, codes_lo, codes_last, IS_CODES, CODE_SIZE, ENOUGH, ENOUGH_LENS, ENOUGH_DISTS; cbn; lia).
        eapply K; [exact MU| exact WM| exact MI| |].
        * rewrite (rebase_out S NS lc) by exact NI. exact CL.
        * rewrite (issued_dist_out S NS lc dc) by exact NI. exact CD.
      + bf BB4.
        assert (IC : in_codes S lc)
          by (unfold in_codes, codes_lo, codes_last, IS_CODES, CODE_SIZE, ENOUGH, ENOUGH_LENS, ENOUGH_DISTS; cbn; lia).
        (* the no-trap premise, in numbers *)
        assert (DB : S + 1384 <= dc < S + 1384 + 5780).
        { specialize (NT IC). unfold codes_lo, IS_CODES, CODE_SIZE, ENOUGH, ENOUGH_LENS, ENOUGH_DISTS in NT.
          cbn in NT. lia. }
        (* sub ; srl ; li ; bltu <trap> *)
        zstep. zstep. zstep. zstep.
        rewrite Z.shiftr_div_pow2 by lia.
        br_f_by BB5 ltac:(ZBridge.mlia). try clear BB5.
        (* not ; bltu <trap> *)
        zstep. rewrite (ZBridge.zb_lxor_ones (NS + 1384)) by lia. zstep. bf BB6.
        (* ld a5,128(s1) ; add a6,a1,a4 ; sub a4,a5,a2 ; srl a5,a4,2 ; li a7,1444 ; sd a6,120(s0) ; bltu a7,a5,<trap> *)
        zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        rewrite ?Z.shiftr_div_pow2 by lia.
        br_f_by BB7 ltac:(ZBridge.mlia). try clear BB7.
        (* bltu a3,a4,<trap> *)
        zstep. bf BB8.
        (* add a4,a1,a4 ; sd a4,128(s0) *)
        zstep. zstep.
        eapply K; [exact MU| exact WM| exact MI| |].
        * rewrite (rebase_in S NS lc) by exact IC. unfold codes_lo, IS_CODES. exact CL.
        * rewrite (issued_dist_in S NS lc dc) by exact IC. unfold codes_lo, IS_CODES. exact CD.
  Qed.

  (** memcpy_spec with Z arguments and the post handed to a continuation *)
  Lemma memcpy_Z : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (D Sr n : Z) (src junk : list byte),
    0 <= D -> D + n <= 2^64 -> 0 <= Sr -> Sr + n <= 2^64 -> 0 < n < 2^64 ->
    bytes_at psegs m Sr src -> length src = Z.to_nat n -> rw_cells psegs m D [CB (Z.to_nat n) junk] ->
    (Sr + n <= D \/ D + n <= Sr) -> mem_inv psegs m ->
    (forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
       munch [(D, D + n)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' D [CB (Z.to_nat n) src] -> bytes_at psegs m' Sr src ->
       evt psegs Q (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 D) a1' a2' a3' a4' a5' a6' a7'
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (ret_pc ra) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 Sr) (Z_to_bv 64 n) a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrU.f_memcpy) fc None m (seg_rom psegs)).
  Proof.
    intros until junk. intros D0 DH S0 SH N0 SRC LEN DST SEP MI K.
    eapply evt_cut.
    { eapply DU.F_memcpy.memcpy_spec with (src := src) (junk := junk);
        rewrite ?(unsigned_lit D), ?(unsigned_lit Sr), ?(unsigned_lit n) by lia; [exact SRC| exact LEN| exact DST| exact SEP| exact MI]. }
    cbv beta. intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & E & MU & WM & MI' & DC & SB).
    subst ms'. rewrite ?(unsigned_lit D), ?(unsigned_lit Sr), ?(unsigned_lit n) in * by lia.
    eapply K; eassumption.
  Qed.

  Lemma rw_cells_wf : forall (m : mem) A cs, rw_cells psegs m A cs -> cells_wf cs.
  Proof. intros m A cs [[W _] _]. exact W. Qed.

  Lemma sll_wbits : forall w, 0 <= w <= 15 -> Z.shiftl 1 (Z.land w 63) = 2^w.
  Proof.
    intros w H. change 63 with (Z.ones 6). rewrite Z.land_ones by lia. rewrite Z.mod_small by lia.
    apply Z.shiftl_1_l.
  Qed.

  (** the model's window request: shl32 1 wbits *)
  Lemma shl32_pow : forall w, 0 <= w <= 15 -> shl32 1 w = 2^w.
  Proof.
    intros w H. unfold shl32, wrap32. rewrite Z.shiftl_1_l. change 4294967295 with (Z.ones 32).
    rewrite Z.land_ones by lia. apply Z.mod_small.
    assert (2^w <= 2^15) by (apply Z.pow_le_mono_r; lia). assert (0 < 2^w) by (apply Z.pow_pos_nonneg; lia). lia.
  Qed.

  (** the window request in a1: sllw 1, wbits (32-bit shift, sign-extended) *)
  Lemma sllw_pow : forall w, 0 <= w <= 15 -> bv_swrap 32 (Z.shiftl 1 (w mod 32)) = 2^w.
  Proof.
    intros w H. rewrite Z.mod_small by lia. rewrite Z.shiftl_1_l.
    assert (2^w <= 2^15) by (apply Z.pow_le_mono_r; lia). assert (0 < 2^w) by (apply Z.pow_pos_nonneg; lia).
    unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
    change (2 ^ Z.of_N 32) with (2^32). change (2 ^ 32 `div` 2) with (2^31).
    rewrite Z.mod_small by lia. lia.
  Qed.

  Lemma zx32_small : forall x, 0 <= x < 2^32 -> zx32 (Z_to_bv 64 x) = Z_to_bv 64 x.
  Proof. intros x H. unfold zx32. rewrite unsigned_lit by lia. rewrite Z.mod_small by lia. reflexivity. Qed.

  Lemma cb_size : forall n bs, 0 <= n -> Z.of_nat (cells_size [CB (Z.to_nat n) bs]) = n.
  Proof. intros n bs H. cbn [cells_size csize]. rewrite Nat.add_0_r. apply Z2Nat.id. exact H. Qed.

  Lemma sub_fp_in : forall W lo hi, In (lo, hi) W -> sub_fp [(lo, hi)] W.
  Proof.
    intros W lo hi HI x Hx. cbn. split; [| exact I].
    induction W as [|[l h] W IH]; [destruct HI|]. cbn in Hx. destruct Hx as [H1 H2].
    destruct HI as [E|HI]; [inversion E; subst; exact H1| apply IH; assumption].
  Qed.

  Lemma recast_CB : forall (m : mem) A n bs cs, rw_cells psegs m A [CB n bs] -> cells_wf cs -> bs = cells_bytes cs ->
    cells_size cs = n -> rw_cells psegs m A cs.
  Proof.
    intros m A n bs cs H W E Sz. eapply rw_cells_recast; [exact H| exact W| |].
    - cbn [cells_bytes cbytes]. rewrite app_nil_r. symmetry. exact E.
    - cbn [cells_size csize]. rewrite Nat.add_0_r. exact Sz.
  Qed.

  (** a block that just joined the heap lies apart from every client range of the old heap (stack, image statics, old
      blocks) *)
  Lemma fresh_apart : forall st LB (m : mem) q A n SP R k, RHEAP st ((q, A, n) :: LB) m -> rclient_range LB SP R k ->
    0 <= k -> ATOP <= SP -> (A + n <= R \/ R + k <= A).
  Proof.
    intros st LB m q A n SP R k HP HR K0 AS.
    pose proof (DU.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (q, A, n) HP (or_introl eq_refl)) as (R1 & R2 & R3 & R4 & R5).
    cbn [blk_addr blk_size fst snd] in *.
    destruct HR as [H|[H|(b & Hb & H1 & H2)]].
    - left; lia.
    - destruct H as (H1 & H2 & _). lia.
    - pose proof (DU.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND. cbn [map] in ND.
      apply List.NoDup_cons_iff in ND. destruct ND as [NI _].
      assert (NE : blk_id (q, A, n) <> blk_id b) by (intros E; apply NI; rewrite E; apply in_map; exact Hb).
      pose proof (DU.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP (or_introl eq_refl) (or_intror Hb) NE) as DJ.
      cbn [blk_addr blk_size fst snd] in DJ. lia.
  Qed.

  (** a client range may be written without breaking the heap (RHEAP_frame_proof's side condition) *)
  Lemma rclient_range_wok : forall LB SP A n, ATOP <= SP -> 0 <= n -> rclient_range LB SP A n -> rclient_write_ok LB (A, A + n).
  Proof.
    intros LB SP A n AS N0 [H|[H|(b & Hb & H1 & H2)]]; unfold rclient_write_ok; cbn [fst snd].
    - left; lia.
    - right; left. destruct H as (H1 & H2 & H3 & H4 & H5 & H6). repeat split; lia.
    - right; right. exists b. split; [exact Hb| lia].
  Qed.

  (** a client range misses musl's errno and auxv cells *)
  Lemma rclient_range_statics : forall st LB (m : mem) SP A n, RHEAP st LB m -> rclient_range LB SP A n -> 0 <= n -> ATOP <= SP ->
    (A + n <= RERRNO \/ RERRNO + 4 <= A) /\ (A + n <= RAUXV_CELL \/ RAUXV_CELL + 8 <= A).
  Proof.
    intros st LB m SP A n HP HR N0 AS. pose proof (@ATOP_lo rc) as AL.
    destruct HR as [H|[H|(b & Hb & H1 & H2)]]; unfold RERRNO, RAUXV_CELL, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP in *.
    - split; right; lia.
    - destruct H as (H1 & H2 & H3 & H4 & H5 & H6). split; lia.
    - pose proof (DU.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb) as (R1 & R2 & R3 & R4 & R5). split; lia.
  Qed.

  (** a fresh block holds no client address of the old heap *)
  Lemma fresh_apart_addr : forall st LB (m : mem) q A n SP a, RHEAP st ((q, A, n) :: LB) m -> rclient_addr LB SP a ->
    ATOP <= SP -> ~ (A <= a < A + n).
  Proof.
    intros st LB m q A n SP a HP HC AS.
    pose proof (DU.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (q, A, n) HP (or_introl eq_refl)) as (R1 & R2 & R3 & R4 & R5).
    cbn [blk_addr blk_size fst snd] in *.
    destruct HC as [H|[[H1 H2]|(b & Hb & Hr)]].
    - lia.
    - lia.
    - pose proof (DU.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND. cbn [map] in ND.
      apply List.NoDup_cons_iff in ND. destruct ND as [NI _].
      assert (NE : blk_id (q, A, n) <> blk_id b) by (intros E; apply NI; rewrite E; apply in_map; exact Hb).
      pose proof (DU.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP (or_introl eq_refl) (or_intror Hb) NE) as DJ.
      cbn [blk_addr blk_size fst snd] in DJ. lia.
  Qed.

  Lemma sd_blocks_sd_blocks : forall (d : DS) X Y, sd_blocks (sd_blocks d X) Y = sd_blocks d Y.
  Proof. intros [] X Y; reflexivity. Qed.
  Lemma d_blocks_sd : forall (d : DS) X, d_blocks (sd_blocks d X) = X.
  Proof. intros [] X; reflexivity. Qed.

  Lemma rclient_range_cons : forall b LB SP A n, rclient_range LB SP A n -> rclient_range (b :: LB) SP A n.
  Proof.
    intros b LB SP A n [H|[H|(b' & Hb & H1 & H2)]]; [left; exact H| right; left; exact H|].
    right; right. exists b'. split; [right; exact Hb| split; assumption].
  Qed.
  Lemma rclient_addr_cons : forall b LB SP a, rclient_addr LB SP a -> rclient_addr (b :: LB) SP a.
  Proof.
    intros b LB SP a [H|[H|(b' & Hb & H1)]]; [left; exact H| right; left; exact H|].
    right; right. exists b'. split; [right; exact Hb| exact H1].
  Qed.

  (** freeing the head block of a heap list whose ids are distinct (bptr_eqb / stdpp filter, as in HookUProof) *)
  Lemma bptr_eqb_true' : forall p q, bptr_eqb p q = true -> p = q.
  Proof.
    intros [[r o] z] [[r' o'] z'] H. unfold bptr_eqb, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Malloc.aptr_eqb in H. cbn in H.
    apply andb_true_iff in H. destruct H as [H1 H2]. apply andb_true_iff in H1. destruct H1 as [H0 H1].
    apply N.eqb_eq in H0. apply Z.eqb_eq in H1. apply Z.eqb_eq in H2. subst. reflexivity.
  Qed.
  Lemma bptr_eqb_self' : forall p, bptr_eqb p p = true.
  Proof. intros [[r o] z]. unfold bptr_eqb, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Malloc.aptr_eqb. cbn. rewrite N.eqb_refl, !Z.eqb_refl. reflexivity. Qed.
  Lemma lb_remove_keep' : forall p b L, blk_id b <> p -> lb_remove p (b :: L) = b :: lb_remove p L.
  Proof.
    intros p b L NE. unfold lb_remove. rewrite stdpp.list_basics.list.filter_cons_True; [reflexivity|].
    cbv beta. destruct (bptr_eqb (blk_id b) p) eqn:E; [apply bptr_eqb_true' in E; contradiction| exact I].
  Qed.
  Lemma lb_remove_notin'' : forall p L, ~ In p (map blk_id L) -> lb_remove p L = L.
  Proof.
    intros p L. induction L as [|b L IH]; intros H; [reflexivity|].
    cbn [map In] in H. rewrite lb_remove_keep' by (intros E; apply H; left; exact E).
    rewrite IH; [reflexivity| intros H'; apply H; right; exact H'].
  Qed.
  Lemma lb_remove_head' : forall b L, List.NoDup (map blk_id (b :: L)) -> lb_remove (blk_id b) (b :: L) = L.
  Proof.
    intros b L ND. cbn [map] in ND. apply List.NoDup_cons_iff in ND. destruct ND as [NI _].
    unfold lb_remove. rewrite stdpp.list_basics.list.filter_cons_False.
    - fold (lb_remove (blk_id b) L). apply lb_remove_notin''. exact NI.
    - cbv beta. rewrite bptr_eqb_self'. cbn [negb Is_true]. intros [].
  Qed.

  (** two ranges with no common point are apart *)
  Lemma apart_of_pointwise : forall A n B k, 0 < n -> 0 < k ->
    (forall a, A <= a < A + n -> ~ (B <= a < B + k)) -> A + n <= B \/ B + k <= A.
  Proof.
    intros A n B k N K H. destruct (Z_le_dec (A + n) B) as [L|L]; [left; exact L|].
    destruct (Z_le_dec (B + k) A) as [L2|L2]; [right; exact L2|].
    exfalso. apply (H (Z.max A B)); lia.
  Qed.

  Lemma rclient_write_ok_cons : forall b LB iv, rclient_write_ok LB iv -> rclient_write_ok (b :: LB) iv.
  Proof.
    intros b LB iv [H|[H|(b' & Hb & H1)]]; [left; exact H| right; left; exact H|].
    right; right. exists b'. split; [right; exact Hb| exact H1].
  Qed.

  (** rpres from a munch whose windows miss every client address outside X *)
  Lemma rpres_of_munch' : forall LB SP (X : Z -> Prop) W (m m' : mem),
    munch W m m' -> wmono psegs m m' ->
    (forall a, 0 <= a < 2^64 -> rclient_addr LB SP a -> ~ X a -> outside W a) -> rpres LB SP X m m'.
  Proof.
    intros LB SP X W m m' MU WM H a Ha HC HX. split.
    - apply MU. rewrite wa_unsigned by lia. apply H; assumption.
    - intros W0. apply WM. exact W0.
  Qed.

  (** the walk's write set: dest, the new state, the new window (empty when there is none) *)
  Definition wlen (W wbits : Z) : Z := if W =? 0 then 0 else 2^wbits.
  Definition WALL (dst NS W wbits : Z) : list (Z * Z) := [(dst, dst + 112); (NS, NS + 7176); (W, W + wlen W wbits)].

  (* u0 CUT: lines 486 to 727 of the source stood here (242 lines): copy_tail and its comment: its proof calls lencode_step and distcode_step; it comes back with them *)

End L.
