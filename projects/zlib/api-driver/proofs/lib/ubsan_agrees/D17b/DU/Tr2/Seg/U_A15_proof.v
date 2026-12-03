(*                      (api r2         , UBSAN pin            , lps         ): THE PROOF of segment U_A15 = ARM 15
   (OP_INF_RESET) of the r2 UBSan target_run: D17b/DU/Tr2/Seg/U_A15.U_A15_stmt = arm_stmtPxB 15.
   Route (        UBSan section: dsl_step is INLINED in the r2 UBSan target_run, so the walk has the plain shape): the 11-15
   plain arm 15 proof w2 D17b/DP/Sp/P_resetOW.v (reset_O_whole) = P_resetO.reset_O (entry, want_inf, the which byte, the
   dispatch) + the branch tails P_resetO0.r0_tailO (which = 0, inflateReset) / P_resetO2.r2_tailO (Reset2); the 11-15 which = 1
   (inflateResetKeep) branch is gone in r2 (dsl.c fa6ddf48 l.1223-1247; model                            , RULING R4).
   Machine pieces: src/U_A15_head.v. Shared facts as Section Hypotheses (        R1,    , R3,    ,    ,    ; list below and in
               / the INDEX line). Symbol plus offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate InflateApi2 InflateSync.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Exec Frame MState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres USpVm U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_zfmts.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import U_zlines.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import DrvAgree Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep DriverD ArmSpec DslPrimD DslRunD DslZlibD SpinePure KitFacts ArmKitP DslMonad.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require ExitKitU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import BudDef BudLift BlkLift.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib PA_minv PA_lib PA_model.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ZArmsGen ZHooksD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites.Ops Require Import Op15_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites Require Import LibRepDef_r2 LibRepInf_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import want_inf_site_stmtO_r2 inflateReset_siteP_r2 inflateReset2_siteP_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import hset_siteA_r2 note_siteG_r2 acct_tailK_r2 ArmBud_r2 minvc_reframe_h_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_A15_head.   (* tree path D17b/DU/Tr2/Seg/U_A15_head.v *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import SegBase U_A15.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** small pure lemmas without a built r2 UBSan twin (          ; same names as their 11-15 sources) *)
(* ===================================================================== *)
Section Small.
  Context {rc : runConstT}.
  (** 11-15 D17b/DP/Sp/PA_hnO.v:42 *)
  Lemma presP_weakenO : forall F (W W' : Z -> Prop) m m', (forall a, W a -> W' a) -> presP F W m m' -> presP F W' m m'.
  Proof.
    intros F W W' m m' HW PR a Ha HC. apply PR; [exact Ha|].
    destruct HC as [[H1 H2]|HC]; [left; split; [exact H1| intros X; exact (H2 (HW a X))]| right; exact HC].
  Qed.

  (** 11-15 D17b/DP/Sp/PA_hnO.v:50 (the UBSan RHEAP range lemma) *)
  Lemma presP_storeO : forall F st (L : list block) m m' (W : Z -> Prop) l h,
    RHEAP st (ac_lb F ++ L) m -> pactx_ok F -> ac_sp F <= l ->
    munch [(l, h)] m m' -> wmono psegs m m' -> (forall a, l <= a < h -> W a) ->
    presP F W m m'.
  Proof.
    intros F st L m m' W l h HP AOK SPL MU WM HW a Ha HC.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold ARM_STACK_P in ALO.
    split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia. cbn. split; [| exact I]. intros Hin.
    unfold pclient, GLOBALS_TOP in HC. destruct HC as [[H1 H2]|[HC|[HC _]]].
    - exact (H2 (HW a Hin)).
    - destruct HC as (b & Hb & Hr).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact Hb)) as (Q1 & _ & _ & Q4 & _). lia.
    - lia.
  Qed.

  (** 11-15 D17b/DP/Sp/PA_hnO.v:67 *)
  Lemma rw_cells_presP_keepO : forall F (Wn : Z -> Prop) m m' A cs,
    rw_cells psegs m A cs -> presP F Wn m m' -> ac_sp F <= A -> A + Z.of_nat (cells_size cs) <= 2^64 ->
    (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ Wn a) -> rw_cells psegs m' A cs.
  Proof.
    intros F Wn m m' A cs [[Hwf HB] HW0] PR LoA HiA NW. split; [split; [exact Hwf|]|].
    - destruct HB as (B0 & B1 & B2). split; [exact B0|]. split; [exact B1|]. intros i Hi.
      rewrite <- (B2 i Hi). unfold mrd. rewrite cells_bytes_length in Hi, B1 by exact Hwf.
      destruct (PR (A + Z.of_nat i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [E _]. rewrite E. reflexivity.
    - destruct HW0 as (W0 & W1 & W2). split; [exact W0|]. split; [exact W1|]. intros i Hi.
      destruct (PR (A + i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [_ X]. apply X. apply W2. exact Hi.
  Qed.


  (** the bind in continuation form (11-15 D17b/DP/Sp/P_arm_lib.implMD_bind_cps) *)
  Lemma implMD_bind_cps : forall {A B} (m0 : MD PState bptr DslZlib.zt DslZlib.zobj A) (f : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) d s Q ms,
    implM psegs (m0 d) s (fun r s' ms' => implM psegs (f (fst r) (snd r)) s' Q ms') ms -> implM psegs (bindD m0 f d) s Q ms.
  Proof.
    intros A B m0 f d s Q ms H. eapply implMD_bind; [exact H|]. intros a d' s' ms' H'. exact H'.
  Qed.

  (** the model's byte read against V's: a corollary of the UBSan D17b/DU/Tr2/Sp/PA_model.v u8_sim, u8D_prstep, prstep_mf,
      prstep_dinv (             for       ,         ) in the form the walk uses *)
  Lemma u8_sim_u15 : forall (hp : option DslZlib.zobj -> Z -> Prop) PAY CFG (d : DS) c, vm_rel hp PAY CFG d c -> vm_wf d ->
    fst (u8D d) = u8_val c (to_bytes (d_prog d)) /\ vm_rel hp PAY CFG (snd (u8D d)) (set_pc c (u8_pc c)) /\ vm_wf (snd (u8D d))
    /\ mf 0 d (snd (u8D d)) /\ (dinv d -> dinv (snd (u8D d)))
    /\ d_h (snd (u8D d)) = d_h d /\ d_t (snd (u8D d)) = d_t d /\ d_arena (snd (u8D d)) = d_arena d /\ d_blocks (snd (u8D d)) = d_blocks d
    /\ d_alloc_n (snd (u8D d)) = d_alloc_n d /\ d_out_bytes (snd (u8D d)) = d_out_bytes d.
  Proof.
    intros hp PAY CFG d c R WF.
    pose proof (u8_sim hp PAY CFG d c R WF) as (A1 & R1 & W1 & K1).
    pose proof (u8D_prstep d) as PS. pose proof (vw_cur _ WF) as CUR.
    pose proof K1 as (Kp & Kc & Kfe & Kh & Kt & Ka & Kb & Ks & Kn & Kob & _).
    split; [exact A1|]. split; [exact R1|]. split; [exact W1|].
    split; [apply prstep_mf; [exact PS| lia]|].
    split; [intros DI; apply (prstep_dinv _ _ PS); [lia| exact DI]|].
    repeat split; assumption.
  Qed.


  (** 11-15 D17b/DP/Sp/P_infO_lib.v:111 *)
  Lemma rw_cells_nil17 : forall m A, 0 <= A <= 2^64 -> rw_cells psegs m A [].
  Proof.
    intros m A HA. split.
    - split; [exact I| apply bytes_at_nil; lia].
    - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
  Qed.
  (** 11-15 D17b/DP/Sp/P_infO_lib.v:101 *)
  Lemma mod64_mod32_gdO : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
  Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.
  (** 11-15 D17b/DslSpec/ArmGrowP.v:38 *)
  Lemma hstore_dinv : forall (d : DS) i kind (o' : DslZlib.zobj) n',
    dinv d -> lib_payload (Some o') = true -> 1 <= kind <= 64 -> 0 <= n' < 2^64 ->
    dinv (sd_h d (set_nthN i (d_h d) {| h_kind := kind; h_p := Some o'; h_n := n' |})).
  Proof.
    intros d i kind o' n' D Hl Hk Hn'. pose proof (vw_h_len _ (di_wf _ D)) as Hlen.
    apply dinv_set_h; [exact D| rewrite length_set_nthN; exact Hlen| | |].
    - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (vw_h _ (di_wf _ D))| cbn; lia].
    - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_h0 _ D)| cbn; intros; lia].
    - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_bytes _ D)| intros bs [E|E]; injection E as E2; subst o'; discriminate Hl].
  Qed.
  (** re-filing a slot twice is re-filing it once; a D-state's table set twice is set once *)
  Lemma set_nth_twice {A} : forall (l : list A) i x y, set_nth i (set_nth i l x) y = set_nth i l y.
  Proof. induction l as [|a l IH]; intros [|i] x y; cbn; try reflexivity. rewrite IH. reflexivity. Qed.
  Lemma set_nthN_twice {A} : forall (l : list A) i x y, set_nthN i (set_nthN i l x) y = set_nthN i l y.
  Proof. intros l i x y. rewrite !set_nthN_set_nth. apply set_nth_twice. Qed.
  Lemma sd_h_twice : forall (d : DS) l1 l2, sd_h (sd_h d l1) l2 = sd_h d l2.
  Proof. intros d l1 l2. destruct d; reflexivity. Qed.
  Lemma sd_h_set_twice : forall (d : DS) i e1 e2,
    sd_h (sd_h d (set_nthN i (d_h d) e1)) (set_nthN i (d_h (sd_h d (set_nthN i (d_h d) e1))) e2) = sd_h d (set_nthN i (d_h d) e2).
  Proof. intros d i e1 e2. destruct d; cbn. rewrite set_nthN_twice. reflexivity. Qed.
  Lemma nthN_set_nthN_same {A} : forall (l : list A) i v dflt, (N.to_nat i < length l)%nat -> nthN i (set_nthN i l v) dflt = v.
  Proof. intros l i v dflt H. rewrite nthN_nth, set_nthN_set_nth. apply nth_set_nth_same. exact H. Qed.
  Lemma nthN_set_nthN_other {A} : forall (l : list A) i j v dflt, i <> j -> nthN j (set_nthN i l v) dflt = nthN j l dflt.
  Proof. intros l i j v dflt H. rewrite !nthN_nth, set_nthN_set_nth. apply nth_set_nth_other. lia. Qed.
  (** the Reset2 path's windowBits: the machine's [u15_nwb] (src/U_A15_head.v) is the model's ZArmsGen.iwb_of at the two
      choice values (dsl_choice 8 = byte mod 8, dsl_choice 5 = byte mod 5) *)
  Lemma u15_nwb_iwb : forall b0 b1, 0 <= b0 -> 0 <= b1 ->
    ZArmsGen.iwb_of (8 + Z.of_N (Z.to_N b0 mod 8)) (Z.to_N b1 mod 5) = u15_nwb b0 b1.
  Proof.
    intros b0 b1 H0 H1. unfold ZArmsGen.iwb_of, u15_nwb.
    rewrite N2Z.inj_mod, Z2N.id by lia.
    assert (H5 : (Z.to_N b1 mod 5)%N = Z.to_N (b1 mod 5)) by (rewrite Z2N.inj_mod by lia; reflexivity).
    rewrite H5. pose proof (Z.mod_pos_bound b1 5 ltac:(lia)) as R5.
    assert (C : b1 mod 5 = 0 \/ b1 mod 5 = 1 \/ b1 mod 5 = 2 \/ b1 mod 5 = 3 \/ b1 mod 5 = 4) by lia.
    destruct C as [E|[E|[E|[E|E]]]]; rewrite E; cbn; reflexivity.
  Qed.
  Lemma u15_nwb_range : forall b0 b1, -16 <= u15_nwb b0 b1 <= 48.
  Proof.
    intros b0 b1. unfold u15_nwb. pose proof (Z.mod_pos_bound b0 8 ltac:(lia)).
    destruct (b1 mod 5 =? 0); [lia|]. destruct (b1 mod 5 =? 1); [lia|]. destruct (b1 mod 5 =? 2); [lia|]. destruct (b1 mod 5 =? 3); lia.
  Qed.
  (** a slot's handle and V's cell agree on the slot's word (VmRep.hs_rel_nth, by index) *)
  Lemma hs_rel_word : forall (hp : option DslZlib.zobj -> Z -> Prop) PAY CFG (d : DS) c (j : N),
    vm_rel hp PAY CFG d c -> (N.to_nat j < length (d_h d))%nat -> hp (h_p (nthN j (d_h d) h_empty)) (nthN j (pws c) 0).
  Proof.
    intros hp PAY CFG d c j R Hj. pose proof R as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HS & _).
    pose proof (hs_rel_length _ _ _ HS) as HL.
    pose proof (hs_rel_nth hp _ _ (N.to_nat j) h_empty (0, 0, 0) HS Hj) as HR.
    unfold pws. rewrite !nthN_nth.
    assert (E : forall (l : list (Z * Z * Z)) k, (k < length l)%nat ->
                  nth k (map (fun x : Z * Z * Z => snd (fst x)) l) 0 = snd (fst (nth k l (0, 0, 0)))).
    { induction l as [|x l IH]; intros [|k] Hk; cbn in *; try lia; auto. apply IH. lia. }
    rewrite E by lia.
    destruct (nth (N.to_nat j) (mv_h c) (0, 0, 0)) as [[k p] n]. cbn in HR |- *. tauto.
  Qed.
  (** the note site's D-state (sites/du/note_siteG_r2.vnote_d_r2): the 11-15 PA_model.vnote_d_mf / vnote_d_dinv over it *)
  Lemma vnote_d_r2_mf : forall fold l (d : DS), zlength l <= 239 -> d_pc d <= d_fe d -> mf 1 d (vnote_d_r2 fold l d).
  Proof.
    intros fold l d HL LE. assert (L0 : 0 <= zlength l) by (unfold zlength; lia).
    unfold vnote_d_r2. destruct d; cbn -[Z.ltb Z.add fnv_fold zlength] in *.
    destruct d_terse; cbn -[Z.add fnv_fold zlength].
    - constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; exists []; reflexivity.
    - destruct (Z.ltb_spec 262144 (d_out_written + zlength l)).
      + constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; exists []; reflexivity.
      + constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; [eexists [_]; reflexivity| exists []; reflexivity].
  Qed.
  Lemma vnote_d_r2_dinv : forall fold l (d : DS), zlength l <= 239 -> d_out_bytes d + 239 < 2^63 -> dinv d -> dinv (vnote_d_r2 fold l d).
  Proof.
    intros fold l d HL OB [W L A H00 HB HI]. assert (L0 : 0 <= zlength l) by (unfold zlength; lia).
    pose proof (vw_digest _ W) as DG. pose proof (fnv_fold_range l _ DG) as FG.
    unfold vnote_d_r2. destruct W. destruct d; cbn -[Z.ltb Z.add fnv_fold zlength] in *.
    destruct d_terse; cbn -[Z.add fnv_fold zlength].
    - constructor; [constructor| | | | |]; cbn -[Z.add fnv_fold zlength ids_ok]; try assumption; try lia. destruct fold; cbn; lia.
    - destruct (Z.ltb_spec 262144 (d_out_written + zlength l)).
      + constructor; [constructor| | | | |]; cbn -[Z.add fnv_fold zlength ids_ok]; try assumption; try lia. destruct fold; cbn; lia.
      + constructor; [constructor| | | | |]; cbn -[Z.add fnv_fold zlength ids_ok]; try assumption; try lia. destruct fold; cbn; lia.
  Qed.
  (** the arm's note line (dsl.c fa6ddf48 l.1245, the r2 op model's text) is short and is bytes (11-15 P_resetO0.v
      reset_lineR0_len / reset_lineR0_bytes, over the line itself) *)
  Lemma u15_line_len : forall (w : N) b r,
    1 <= zlength (s"inf_reset which=" ++ udecN w ++ s" wb=" ++ sdecZ b ++ s" rc=" ++ sdecZ r ++ nl) <= 239.
  Proof.
    intros w b r. unfold udecN, zlength, nl. cbv delta [DslBytes.byte].
    pose proof (udecZ_length (Z.of_N w)) as L1. pose proof (sdecZ_length b) as L2. pose proof (sdecZ_length r) as L3. cbv delta [DslBytes.byte] in L1, L2, L3.
    generalize dependent (udecZ (Z.of_N w)). generalize dependent (sdecZ b). generalize dependent (sdecZ r). intros.
    repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
  Qed.
  Lemma u15_line_bytes : forall (w : N) b r,
    Forall (fun ch => 0 <= ch < 256) (s"inf_reset which=" ++ udecN w ++ s" wb=" ++ sdecZ b ++ s" rc=" ++ sdecZ r ++ nl).
  Proof.
    intros w b r. unfold udecN, nl.
    repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
  Qed.

  (** the arm's window: V and the hn word at SPF+264 lie inside winArmP's [SPF+264, SPF+1208) *)
  Lemma u15_presP_arm : forall F m0 m4, presP F (hnWinO F (ac_sp F + 264)) m0 m4 -> presP F (winArmP F) m0 m4.
  Proof.
    intros F m0 m4 PR. eapply presP_weakenO; [| exact PR].
    intros a [X|[_ X]]; right; right; right; unfold winVP, P_V_OFF, P_S_OFF, P_SAVES_OFF in *; lia.
  Qed.

  (** pscratch at the arm's end: the four bands outside the window ride across it from the entry memory, the        band is
      the hn word plus the 232 bytes after it *)
  Lemma u15_pscratch : forall F m0 m4 (scr sc2 sc3 loc h2 : list byte) (hnw : word),
    pactx_ok F -> rw_cells psegs m0 (ac_sp F) [CB 48 scr] -> rw_cells psegs m0 (ac_sp F + 64) [CB 32 sc2] ->
    rw_cells psegs m0 (ac_sp F + 144) [CB 8 sc3] -> rw_cells psegs m0 (ac_sp F + 1152) [CB 56 loc] ->
    presP F (hnWinO F (ac_sp F + 264)) m0 m4 ->
    rw_cells psegs m4 (ac_sp F + 264) [C8 hnw] -> rw_cells psegs m4 (ac_sp F + 272) [CB 232 h2] -> pscratch F m4.
  Proof.
    intros F m0 m4 scr sc2 sc3 loc h2 hnw AOK S0 S1 S2 S3 PR N H2.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    assert (NW : forall lo hi, (hi <= ac_sp F + 264 \/ ac_sp F + 1152 <= lo) -> forall a, lo <= a < hi -> ac_sp F + 1152 <= lo -> ~ hnWinO F (ac_sp F + 264) a).
    { intros lo hi _ a Ha Hlo [X|[_ X]]; unfold winVP, P_V_OFF in X; lia. }
    split; [| split; [| split; [| split]]].
    - exists scr. eapply rw_cells_presP_keepO; [exact S0| exact PR| lia| cbn; lia|].
      intros a Ha [X|[_ X]]; unfold winVP, P_V_OFF in X; cbn in Ha; lia.
    - exists sc2. eapply rw_cells_presP_keepO; [exact S1| exact PR| lia| cbn; lia|].
      intros a Ha [X|[_ X]]; unfold winVP, P_V_OFF in X; cbn in Ha; lia.
    - exists sc3. eapply rw_cells_presP_keepO; [exact S2| exact PR| lia| cbn; lia|].
      intros a Ha [X|[_ X]]; unfold winVP, P_V_OFF in X; cbn in Ha; lia.
    - unfold P_S_OFF.
      pose proof (proj2 (rw_cells_app psegs m4 (ac_sp F + 264) [C8 hnw] [CB 232 h2])) as J.
      cbn [cells_size csize Nat.add app] in J. change (Z.of_nat 8) with 8 in J. replace (ac_sp F + 264 + 8) with (ac_sp F + 272) in J by lia.
      pose proof (J (conj N H2)) as J3.
      pose proof (rw_cells_merge psegs m4 (ac_sp F + 264) [] [C8 hnw; CB 232 h2] [] ltac:(rewrite app_nil_r; exact J3)) as J4.
      cbn [cells_size csize Nat.add app] in J4. eexists. exact J4.
    - exists loc. unfold P_LOCALS_OFF. eapply rw_cells_presP_keepO; [exact S3| exact PR| lia| cbn; lia|].
      intros a Ha [X|[_ X]]; unfold winVP, P_V_OFF in X; cbn in Ha; lia.
  Qed.
End Small.

(* ===================================================================== *)
(** ** THE ARM *)
(* ===================================================================== *)
Section Arm15U.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  #[local] Abbreviation MINVC := (MemInvPc librep hp).

  (**      the two arm_machP field laws the walk uses (11-15 P_resetO.v l.110-111: LR_FRAME := lr_frame_ok .., LR_VM := lr_vm_ok ..,
      from srep_def_frame l.89, srep_inf_frame l.91, trep_frame l.97, trep_fp l.99) *)
  Hypothesis LR_FRAME : LR_FRAME_law librep.
  Hypothesis LR_VM : LR_VM_law librep.
  (**      11-15 P_resetOW.v l.83 *)
  Hypothesis TW : towrite_stmt.
  (** R3 /     sites: 11-15 P_resetOW.v l.88 (WI), l.86 (ZI_RESET0), l.87 (ZI_RESET2); A_noteGO.note_siteG (proved in 11-15) *)
  Hypothesis want_inf_site_stmtO_r2 : want_inf_site_stmtO_r2_stmt librep hp.
  Hypothesis inflateReset_siteP_r2 : inflateReset_siteP_r2_stmt librep hp.
  Hypothesis inflateReset2_siteP_r2 : inflateReset2_siteP_r2_stmt librep hp.
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.
  (** the UBSan pin CALLS dsl_hset (the plain pins inline it; 11-15 P_resetO2.v walked it inline) *)
  Hypothesis hset_siteA_r2 : hset_siteA_r2_stmt hp.
  (** R3.5: the accounting tail (11-15 P_resetO.v l.112, ACCT := P_infO_lib.acct_from_tailK; P_tails.tail_generic) *)
  Hypothesis tail_generic_r2 : tail_generic_r2_stmt.
  Hypothesis acct_from_tailK_r2 : acct_from_tailK_r2_stmt librep hp.
  (**      11-15 P_resetO2.v l.516-542 (LibRepP.lu_same at the re-filed n) and the inlined hset's scan (lux_words_apart) *)
  Hypothesis LR_INF_HN_SET : LR_INF_HN_SET_stmt librep.
  Hypothesis LR_WORDS_APART : LR_WORDS_APART_stmt librep.
  (** the c-keeping re-packaging after the UBSan dsl_hset CALL (sites/du/minvc_reframe_h_r2.v; 11-15 A_sitesHP.minvc_reframe_h) *)
  Hypothesis minvc_reframe_h_r2 : minvc_reframe_h_r2_stmt librep hp.
  (**      arm_machP fields lr_hp_none / lr_hp_some (the hset scan's FIRST premise and its hp premise; 11-15 P_resetO2.v took
      them from LibRepP's concrete hpP) *)
  Hypothesis LR_HP_NONE : forall pv, hp None pv <-> pv = 0.
  Hypothesis LR_HP_SOME : forall o pv, 0 < pv < 2^64 -> hp (Some o) pv.
  (** R4: 11-15 P_resetOW.v l.89 (Z15 : zstepD 15 = ZArmsGen.op_inf_reset ..) carried to the r2 op *)
  Hypothesis Z15 : zstepD 15%N = op_inf_reset_r2P.
            
  Hypothesis BK15 : bud_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 15%N.
  Hypothesis BKK15 : blk_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 15%N.

  (** the arm's end, shared by the three note paths (which = 0; Reset2 with rc = Z_OK; Reset2 with rc <> Z_OK): at dsl_note
      with which in s0 / a2, wb in s2 / a3, rc in s4 / a4: the note, ret (rc_okZ rc), the accounting, u15_post, the tail *)
  Lemma u15_finish : forall F (d : DS) (st : PState) (m : mem) (which : N) (wbv rcv hnv : Z) (d5 : DS) (st5 : PState) (m5 : mem)
      (c5 : vmc) (FR5 : bvmap 5 word) (fc5 : bv 32) (scr sc2 sc3 loc h2 : list byte)
      (x5 x6 x7 x9 x15 x16 x17 x19 x26 x28 x29 x30 x31 : word),
    pactx_ok F -> arm_room d -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    rw_cells psegs m (ac_sp F) [CB 48 scr] -> rw_cells psegs m (ac_sp F + 64) [CB 32 sc2] ->
    rw_cells psegs m (ac_sp F + 144) [CB 8 sc3] -> rw_cells psegs m (ac_sp F + 1152) [CB 56 loc] ->
    MINVC F d5 st5 m5 c5 -> dinv d5 -> mf 3 d d5 -> presP F (hnWinO F (ac_sp F + 264)) m m5 ->
    rw_cells psegs m5 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)] -> rw_cells psegs m5 (ac_sp F + 272) [CB 232 h2] ->
    (which < 2)%N -> -2^31 <= wbv < 2^31 -> -2^31 <= rcv < 2^31 -> frm0 fc5 ->
    implM psegs (bindD (znote ps_so set_so_ps (s"inf_reset which=" ++ udecN which ++ s" wb=" ++ sdecZ wbv ++ s" rc=" ++ sdecZ rcv ++ nl))
                       (fun _ => DslPrimD.ret (ZArmsD.rc_okZ rcv)) d5) st5
      (fun r s' ms' => implM psegs (accountD (Z.of_N 15) (fst r) (snd r)) s'
                         (arm_postP librep hp F 15 d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms')
      (MS (mkR (Z_to_bv 64 U15_RET_NOTE) (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7 (Z_to_bv 64 (Z.of_N which)) x9
               (Z_to_bv 64 (ac_sp F + 504)) (Z_to_bv 64 U15_FMT) (Z_to_bv 64 (Z.of_N which)) (Z_to_bv 64 wbv) (Z_to_bv 64 rcv) x15 x16 x17
               (Z_to_bv 64 wbv) x19 (Z_to_bv 64 rcv) (Z_to_bv 64 (Z.of_N 15)) (Z_to_bv 64 (ac_sp F + P_VH_OFF)) (Z_to_bv 64 255)
               (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 (ac_sp F + P_VH_END)) x26 (Z_to_bv 64 1) x28 x29 x30 x31)
           FR5 (Z_to_bv 64 AddrU.f_dsl_note) fc5 None m5 (seg_rom psegs)).
  Proof.
    intros F d st m which wbv rcv hnv d5 st5 m5 c5 FR5 fc5 scr sc2 sc3 loc h2 x5 x6 x7 x9 x15 x16 x17 x19 x26 x28 x29 x30 x31
           AOK ROOM NOK NLE NSK SB0 SB0b SB0c SB2 MC5 DI5 MF05 PR05 N5 SH25 WL WBR RCR FRM5.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. unfold ARM_TICKS_MAX in RM2.
    assert (OB5 : d_out_bytes d5 + 239 < 2^63) by (pose proof (mf_out_bytes _ _ _ MF05); clear -RM3 H; lia).
    assert (WN : 0 <= Z.of_N which < 2^32) by lia.
    eapply implMD_bind.
    { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d5 st5 m5 c5 ZF_inf_reset_which _
                [PA_u (Z.of_N which); PA_i wbv; PA_i rcv] U15_FMT [] []);
        [ exact AOK | exact MC5 | apply rw_cells_nil17; lia | cbn; lia | exact A16 | unfold P_VNOTE_DEPTH_r2; lia
        | cbn [u64s map app]; apply bytes_at_nil; lia
        | vm_compute; reflexivity
        | cbn [args_static_r2 arg_static_r2 app]
        | unfold nl, udecN; apply zline_inf_reset; [exact WN| exact WBR| exact RCR]
        | vm_compute; reflexivity
        | apply u15_line_len
        | apply u15_line_bytes
        | unfold zlength; cbn [length Z.of_nat]; lia
        | exact OB5
        | exact FRM5 ].
      split; [split; [exact WN| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); rewrite mod64_mod32_gdO; apply Z.mod_small; exact WN]|].
      split; [split; [lia| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); apply mod64_mod32_gdO]|].
      split; [split; [lia| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); apply mod64_mod32_gdO]| exact I]. }
    cbv beta. intros [] d6 st6 ms6 PO6.
    destruct PO6 as (o0' & o1' & o2' & q0' & q1' & q2' & q3' & q4' & q5' & q6' & q7' & o3' & o4' & o5' & o6' & FR6 & fc6 & m6 & -> & FRM6 & Ed6 & MC6 & FRc6 & PR56 & MU6 & WM6).
    cbn [snd] in Ed6. subst d6. cbn [snd] in MC6.
    set (l1 := s"inf_reset which=" ++ _ ++ _) in *.
    assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply u15_line_len).
    pose proof (mf_pc _ _ _ MF05) as PC5. pose proof (mf_fe _ _ _ MF05) as FE5.
    assert (DI6 : dinv (vnote_d_r2 true l1 d5)) by (apply vnote_d_r2_dinv; [lia| exact OB5| exact DI5]).
    assert (MF06 : mf 4 d (vnote_d_r2 true l1 d5)).
    { replace 4 with (3 + 1) by reflexivity. eapply mf_trans; [exact MF05| apply vnote_d_r2_mf; lia| lia| lia]. }
    set (d6 := vnote_d_r2 true l1 d5) in *.
    set (c6 := vnote_vmc_f_r2 true l1 c5 (zlength l1) (vnote_emitted_r2 c5 (zlength l1))) in *.
    rewrite (ret_pc_even U15_RET_NOTE) by (unfold U15_RET_NOTE; cbn; lia).
    assert (N6 : rw_cells psegs m6 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]).
    { eapply (rw_cells_presP_keepO F (winVP F) m5 m6); [exact N5| exact PR56| lia| cbn; lia|]. intros a Ha X; unfold winVP, P_V_OFF in X; cbn in Ha; lia. }
    assert (SH26 : rw_cells psegs m6 (ac_sp F + 272) [CB 232 h2]).
    { eapply (rw_cells_presP_keepO F (winVP F) m5 m6); [exact SH25| exact PR56| lia| cbn; lia|]. intros a Ha X; unfold winVP, P_V_OFF in X; cbn in Ha; lia. }
    assert (PR06 : presP F (hnWinO F (ac_sp F + 264)) m m6).
    { eapply presP_trans; [exact PR05|]. eapply presP_weakenO; [| exact PR56]. intros a X; left; exact X. }
    pose proof (u15_pscratch F m m6 scr sc2 sc3 loc h2 _ AOK SB0 SB0b SB0c SB2 PR06 N6 SH26) as PSCR6.
    pose proof (u15_presP_arm F m m6 PR06) as PRA6.
    assert (AF6 : arm_frame d d6) by (eapply mf_arm_frame; [exact MF06| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
    assert (RCB : 0 <= ZArmsD.rc_okZ rcv <= 2) by (unfold ZArmsD.rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (rcv =? 0); lia).
    pose proof MC6 as (_ & _ & _ & _ & _ & _ & BAND6 & _).
    apply implMD_ret. apply evt_done. cbn [fst snd].
    rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
    destruct (acct_from_tailK_r2 LR_FRAME LR_VM F 15%N d d6 m m6 st6 c6 (ZArmsD.rc_okZ rcv) AOK NOK NLE NSK RCB MC6 PSCR6 PRA6 DI6 AF6)
      as (WFC6 & V6' & MEMI6' & SP0 & SPB & PRM6 & TK).
    destruct BAND6 as (af6 & rp6 & PC6').
    eapply (u15_post _ (ac_sp F) (ac_k F) af6 rp6 rcv m6 FR6 fc6); [lia| lia| exact RCR| exact MEMI6'| exact PC6'|].
    replace (if rcv =? 0 then 0 else 1) with (ZArmsD.rc_okZ rcv) by (unfold ZArmsD.rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (rcv =? 0); reflexivity).
    eapply (tail_generic_r2 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c6 FR6 fc6 WFC6 m6 15 (ZArmsD.rc_okZ rcv)); [lia| exact RCB| exact V6'| exact PRM6| exact MEMI6'|].
    eapply TK. exact FRM6.
  Qed.

  Theorem U_A15_core : arm_stmtP zstepD zkill_def zkill_inf zser_def zser_inf librep hp 15%N.
  Proof.
    unfold arm_stmtP.
    intros F d st ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s10 t3 t4 t5 t6 FR fc m
           AOK [c MI] PSCR DI ROOM NOK NLE NSK NB0 -> -> -> FRM.
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. unfold ARM_TICKS_MAX in RM2.
    pose proof (vw_cur _ WF) as CUR0.
    destruct PSCR as ((scr & SB0) & (sc2 & SB0b) & (sc3 & SB0c) & (hl & SB1) & (loc & SB2)). unfold P_S_OFF, P_LOCALS_OFF in SB1, SB2.
    apply implMD_bind_cps.
    change (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) 15%N d) with (zstepD 15%N d).
    rewrite Z15. unfold op_inf_reset_r2P, op_inf_reset_r2.
    change (ZArmsGen.want_inf raw_malloc raw_free ps_so set_so_ps) with want_inf_mP.
    unfold arm_regsP. rewrite <- U15_ENTRY_arm. unfold wz in *.
    (* the hn band at m: hn at [264, 272) | [272, 504) *)
    pose proof (rw_cells_split_CB psegs m (ac_sp F + 264) [] 240 hl [] [8; 232]%nat SB1 ltac:(reflexivity)) as SBs.
    cbn [mk_CB_cells app] in SBs.
    lazymatch type of SBs with rw_cells _ _ _ (CB 8 ?a :: CB 232 ?b :: _) => set (hn0 := a) in SBs; set (h2 := b) in SBs end.
    pose proof (rw_cells_cb_words m (ac_sp F + 264) [] 1 hn0 [CB 232 h2] SBs) as SBw.
    cbn [zcells zjunks app map firstn skipn] in SBw. clear SBs.
    set (w264 := zjunk _) in SBw.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SBw) as [N0 SH2]. cbn [cells_size csize Nat.add] in SH2. change (Z.of_nat 8) with 8 in SH2.
    replace (ac_sp F + 264 + 8) with (ac_sp F + 272) in SH2 by lia.
    clear SBw.
    (* ==== +0xc98: hn := 0 ; want_inf(V, &hn) ==== *)
    apply implM_prefix'. eapply (u15_s0 _ (ac_sp F) (Z_to_bv 64 w264) m FR fc); [lia| lia| exact MEMI| exact N0|].
    intros m1 N1 MU1 WM1 MI1. apply evt_done.
    assert (V1 : VAT psegs m1 (ac_sp F + P_V_OFF) c).
    { unfold VAT, P_V_OFF in *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1| rewrite vcells_size; cbn; lia]. }
    assert (ST1 : stk psegs m1 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn; lia]).
    assert (BAND1 : PCONSTS_any F m1).
    { eapply pconsts_transport; [exact BAND| exact MU1| exact WM1| ..]; unfold P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF; cbn; lia. }
    assert (MC1 : MINVC F d st m1 c).
    { eapply (minvc_step librep hp LR_FRAME LR_VM F d d st m m1 _ c c);
        try first [exact AOK| exact MI| exact BAND1| exact MU1| exact WM1| exact MI1| exact ST1| exact V1| exact REL| exact WF| reflexivity].
      unfold wbelow, P_LOCALS_OFF; repeat constructor; cbn; lia. }
    assert (SH21 : rw_cells psegs m1 (ac_sp F + 272) [CB 232 h2]) by (eapply rw_cells_transport; [exact SH2| exact MU1| exact WM1| cbn; lia]).
    assert (PR01 : presP F (hnWinO F (ac_sp F + 264)) m m1).
    { eapply (presP_storeO F st (LA ++ LBL) m m1 _ (ac_sp F + 264) (ac_sp F + 272)); [exact HP| exact AOK| lia| exact MU1| exact WM1|].
      intros a Ha. right. split; lia. }
    clear V REL CH SCR HP LR ALLOCINJ SO PAY CFG ERR UP UR MEMI ST AUX BAND V1 ST1 BAND1 SH2.
    pose proof MC1 as (LA1 & LBL1 & errv1 & V & REL & WF1 & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1' & IB2' & IB3' & ERR & UP & UR & MEMI & ST & AUX).
    (* ==== w <- want_inf (hn = SPF + 264) ==== *)
    eapply implMD_bind.
    { eapply (want_inf_site_stmtO_r2 F d st m1 c LA1 LBL1 errv1 (ac_sp F + 264));
        first [ exact AOK| exact V| exact REL| exact WF1| exact BAND| exact CH| exact SCR| exact HP| exact LR| exact ALLOCINJ| exact SO| exact PAY| exact CFG
              | exact IB1'| exact IB2'| exact IB3'| exact ERR| exact UP| exact UR| exact MEMI| exact AUX| exact ST| exact DI
              | (unfold ZI_TICKS_P; lia)| lia| (right; split; [reflexivity| eexists; exact N1])| exact FRM| idtac]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (o0 & o1 & o2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR2 & fc2 & m2 & c2 & pv & -> & FRM2 & MC2 & PR2 & DI2 & MF2 & HNC & WRES).
    rewrite (ret_pc_even U15_RET_WI) by (unfold U15_RET_WI; cbn; lia).
    pose proof MC2 as (LA2 & LBL2 & errv2 & V2 & REL2 & WF2 & BAND2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32 & ERR2 & UP2 & UR2 & MEMI2 & ST2 & AUX2).
    pose proof (u8_pre_ofA hp F d2 st2 m2 c2 LA2 LBL2 AOK V2 REL2 WF2 CH2 HP2 IB12 IB22 IB32) as (WFC2 & PRE2 & PAYP & PTOP2).
    pose proof REL2 as (F1 & F2 & F3 & F4 & F5 & Frest).
    set (P := to_bytes (d_prog d2)) in *.
    assert (PB2 : u8ro psegs m2 (mv_prog c2) P) by (rewrite F1; unfold u8ro; subst P; exact PAY2).
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
    destruct (HNC ltac:(lia)) as (w' & N2 & W'E). clear HNC.
    pose proof (bv_unsigned_in_range 64 w') as W'R. unfold bv_modulus in W'R. change (2 ^ Z.of_N 64) with (2^64) in W'R.
    assert (N2' : rw_cells psegs m2 (ac_sp F + 264) [C8 (Z_to_bv 64 (bv_unsigned w'))]) by (rewrite MState.Z_to_bv_bv_unsigned; exact N2).
    assert (SH22 : rw_cells psegs m2 (ac_sp F + 272) [CB 232 h2]).
    { eapply (rw_cells_presP_keepO F (hnWinO F (ac_sp F + 264)) m1 m2); [exact SH21| exact PR2| lia| cbn; lia|].
      intros a Ha [X|[_ X]]; [unfold winVP, P_V_OFF in X; cbn in Ha; lia| cbn in Ha; lia]. }
    assert (PR02 : presP F (hnWinO F (ac_sp F + 264)) m m2) by (eapply presP_trans; [exact PR01| exact PR2]).
    (* ==== which <- dsl_choice 2 ==== *)
    eapply (implMD_run_bind (DslPrimD.dsl_choice 2) (choiceD 2)); [intros st0; apply dsl_choice_run|].
    pose proof (u8_sim_u15 hp (ac_pay F) (ac_cfg F) d2 c2 REL2 WF2) as (UB3 & REL3 & WF3 & MF23 & DI23 & E3H & E3T & E3A & E3B & E3N & E3OB).
    unfold choiceD. destruct (u8D d2) as [b d3] eqn:EU3. cbn [fst snd N.eqb] in UB3, REL3, WF3, MF23, DI23, E3H, E3T, E3A, E3B, E3N, E3OB |- *.
    fold P in UB3.
    pose proof (DI23 DI2) as DI3. clear DI23.
    pose proof (u8_val_range c2 P) as BR. rewrite <- UB3 in BR.
    pose proof (mf_trans _ _ _ _ _ MF2 MF23 ltac:(lia) ltac:(lia)) as MF03. change (1 + 0) with 1 in MF03.
    (* ==== +0xca8: back from want_inf: the which byte (dsl_u8), NULL, WB_OF hn, the dispatch ==== *)
    apply implM_prefix'.
    eapply (u15_s1 _ (ac_sp F) pv (bv_unsigned w') c2 P m2 FR2 fc2); [lia| lia| exact PVR| exact V2| exact PB2| exact MEMI2| exact PRE2| exact N2' | | |].
    - (* ===== want_inf gave NULL: SKIP (+0x2178 li s10,2 ; j P_ACCT) ===== *)
      intros m4 z1 z10 z11 z12 z13 PV0 V4 PB4 MI4 N4 MU24 WM24.
      destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); exfalso; clear -X PV0; lia|].
      apply evt_done. cbn beta iota zeta. apply implMD_ret. apply evt_done. cbn [fst snd].
      set (c3 := set_pc c2 (u8_pc c2)) in *.
      assert (ST4 : stk psegs m4 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST2| exact MU24| exact WM24| cbn; lia]).
      assert (BAND4 : PCONSTS_any F m4).
      { eapply pconsts_transport; [exact BAND2| exact MU24| exact WM24| ..]; unfold P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF; cbn; lia. }
      assert (MC4 : MINVC F d3 st2 m4 c3).
      { eapply (minvc_step librep hp LR_FRAME LR_VM F d2 d3 st2 m2 m4 _ c2 c3);
          try first [exact AOK| exact MC2| exact BAND4| exact MU24| exact WM24| exact MI4| exact ST4| exact V4| exact REL3| exact WF3
                    | exact E3A| exact E3H| exact E3T| exact E3B| exact E3N| exact (mf_prog _ _ _ MF23)| exact (mf_cfg _ _ _ MF23)
                    | exact (mf_sched32 _ _ _ MF23)| reflexivity].
        unfold wbelow, P_LOCALS_OFF; repeat constructor; cbn; lia. }
      assert (PR24 : presP F (hnWinO F (ac_sp F + 264)) m2 m4).
      { eapply (presP_storeO F st2 (LA2 ++ LBL2) m2 m4 _ (ac_sp F + 504 + 16) (ac_sp F + 504 + 24)); [exact HP2| exact AOK| lia| exact MU24| exact WM24|].
        intros a Ha. left. unfold winVP, P_V_OFF. lia. }
      assert (PR04 : presP F (hnWinO F (ac_sp F + 264)) m m4) by (eapply presP_trans; [exact PR02| exact PR24]).
      assert (SH24 : rw_cells psegs m4 (ac_sp F + 272) [CB 232 h2]) by (eapply rw_cells_transport; [exact SH22| exact MU24| exact WM24| cbn; lia]).
      pose proof (u15_pscratch F m m4 scr sc2 sc3 loc h2 _ AOK SB0 SB0b SB0c SB2 PR04 N4 SH24) as PSCR4.
      pose proof (u15_presP_arm F m m4 PR04) as PRA4.
      assert (AF4 : arm_frame d d3) by (eapply mf_arm_frame; [exact MF03| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      destruct (acct_from_tailK_r2 LR_FRAME LR_VM F 15%N d d3 m m4 st2 c3 DSL_SKIP AOK NOK NLE NSK ltac:(unfold DSL_SKIP; lia) MC4 PSCR4 PRA4 DI3 AF4)
        as (WFC4 & V4'' & MEMI4' & SP0 & SPB & PRM & TK).
      eapply (tail_generic_r2 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c3 FR2 fc2 WFC4 m4 15 DSL_SKIP); [lia| unfold DSL_SKIP; lia| exact V4''| exact PRM| exact MEMI4'|].
      eapply TK. exact FRM2.
    - (* ===== which = 0: inflateReset ===== *)
      intros m4 z11 z12 z13 PNZ W0 V4 PB4 MI4 N4 MU24 WM24.
      destruct w as [[[[slot hnv] z] ist]|]; [| exfalso; exact (PNZ WRES)].
      destruct WRES as (PVP & SLT & HNR & NTH & PWSL). cbv beta iota in W'E. unfold wz in W'E. subst w'. rewrite (unsigned_lit hnv) in * by lia.
      apply evt_done. cbn beta iota zeta.
      assert (EW : (Z.to_N b mod 2)%N = Z.to_N (u8_val c2 P mod 2)) by (rewrite UB3, Z2N.inj_mod by lia; reflexivity).
      rewrite EW, W0. cbn [Z.to_N N.eqb].
      set (c3 := set_pc c2 (u8_pc c2)) in *.
      assert (ST4 : stk psegs m4 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST2| exact MU24| exact WM24| cbn; lia]).
      assert (BAND4 : PCONSTS_any F m4).
      { eapply pconsts_transport; [exact BAND2| exact MU24| exact WM24| ..]; unfold P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF; cbn; lia. }
      assert (MC4 : MINVC F d3 st2 m4 c3).
      { eapply (minvc_step librep hp LR_FRAME LR_VM F d2 d3 st2 m2 m4 _ c2 c3);
          try first [exact AOK| exact MC2| exact BAND4| exact MU24| exact WM24| exact MI4| exact ST4| exact V4| exact REL3| exact WF3
                    | exact E3A| exact E3H| exact E3T| exact E3B| exact E3N| exact (mf_prog _ _ _ MF23)| exact (mf_cfg _ _ _ MF23)
                    | exact (mf_sched32 _ _ _ MF23)| reflexivity].
        unfold wbelow, P_LOCALS_OFF; repeat constructor; cbn; lia. }
      assert (PR24 : presP F (hnWinO F (ac_sp F + 264)) m2 m4).
      { eapply (presP_storeO F st2 (LA2 ++ LBL2) m2 m4 _ (ac_sp F + 504 + 16) (ac_sp F + 504 + 24)); [exact HP2| exact AOK| lia| exact MU24| exact WM24|].
        intros a Ha. left. unfold winVP, P_V_OFF. lia. }
      assert (PR04 : presP F (hnWinO F (ac_sp F + 264)) m m4) by (eapply presP_trans; [exact PR02| exact PR24]).
      assert (SH24 : rw_cells psegs m4 (ac_sp F + 272) [CB 232 h2]) by (eapply rw_cells_transport; [exact SH22| exact MU24| exact WM24| cbn; lia]).
      assert (NTH3 : nthN slot (d_h d3) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |}) by (rewrite E3H; exact NTH).
      assert (PWS3 : nthN slot (pws c3) 0 = pv) by exact PWSL.
      pose proof (mf_pc _ _ _ MF03) as PC3. pose proof (mf_fe _ _ _ MF03) as FE3. pose proof (mf_alloc_n _ _ _ MF03) as AN3.
      pose proof (mf_out_bytes _ _ _ MF03) as OB3.
      (* ==== inflateReset (the hooked site) ==== *)
      apply implMD_bind_cps.
      pose proof (inflateReset_siteP_r2 F d3 st2 m4 c3 slot hnv z ist) as SITE. rewrite PWS3 in SITE.
      eapply implMD_bind.
      { eapply SITE; [exact AOK| exact MC4| exact DI3| lia| unfold ZI2_TICKS_r2; lia| exact SLT| exact NTH3
                     | rewrite unsigned_lit by (unfold U15_RET_R0; cbn; lia); unfold U15_RET_R0; cbn; reflexivity| exact FRM2]. }
      clear SITE.
      cbv beta. intros [[ist' z'] rcv] d1 st5 ms5 PO5. cbv beta iota in PO5.
      destruct PO5 as (u0 & u1 & u2 & p1 & p2 & p3 & p4 & p5 & p6 & p7 & u3 & u4 & u5 & u6 & FR5 & fc5 & m5 & -> & FRM5 & RCR & DI1 & MF31 & MC5 & PR45).
      apply implMD_ret. apply evt_done. cbn [fst snd]. cbv beta iota.
      (* ==== the model re-files the slot at n = hnv ==== *)
      unfold ZArmsGen.hstore. apply implMD_modify_bind.
      set (d5 := sd_h d1 (set_nthN slot (d_h d1) {| h_kind := K_INF; h_p := Some (ZO_inf z' ist'); h_n := hnv |})) in *.
      pose proof (mf_pc _ _ _ MF31) as PC1. pose proof (mf_fe _ _ _ MF31) as FE1. pose proof (mf_out_bytes _ _ _ MF31) as OB1.
      assert (MF05 : mf 3 d d5).
      { replace 3 with (1 + 2 + 0) by reflexivity.
        eapply mf_trans; [eapply mf_trans; [exact MF03| exact MF31| lia| lia]| subst d5; apply sd_h_mf; lia| lia| lia]. }
      assert (DI5 : dinv d5) by (subst d5; apply hstore_dinv; [exact DI1| reflexivity| unfold K_INF; lia| exact HNR]).
      (* ==== +0xcd8: mv s4,a0 ; j +0x284c ; the note's arguments ==== *)
      rewrite (ret_pc_even U15_RET_R0) by (unfold U15_RET_R0; cbn; lia).
      apply implM_prefix'.
      eapply (u15_r0back _ (ac_sp F) (Z_to_bv 64 0) (Z_to_bv 64 (WB_OF hnv)) (Z_to_bv 64 rcv) m5 FR5 fc5). apply evt_done.
      assert (N5 : rw_cells psegs m5 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]).
      { eapply (rw_cells_presP_keepO F (winVP F) m4 m5); [exact N4| exact PR45| lia| cbn; lia|]. intros a Ha X; unfold winVP, P_V_OFF in X; cbn in Ha; lia. }
      assert (SH25 : rw_cells psegs m5 (ac_sp F + 272) [CB 232 h2]).
      { eapply (rw_cells_presP_keepO F (winVP F) m4 m5); [exact SH24| exact PR45| lia| cbn; lia|]. intros a Ha X; unfold winVP, P_V_OFF in X; cbn in Ha; lia. }
      assert (PR05 : presP F (hnWinO F (ac_sp F + 264)) m m5).
      { eapply presP_trans; [exact PR04|]. eapply presP_weakenO; [| exact PR45]. intros a X; left; exact X. }
      assert (WBR : -64 <= WB_OF hnv < 192) by (unfold WB_OF, WB_BIAS; change 255 with (Z.ones 8); rewrite Z.land_ones by lia; pose proof (Z.mod_pos_bound hnv (2^8) ltac:(lia)); lia).
      cbv beta.
      eapply (u15_finish F d st m 0%N (WB_OF hnv) rcv hnv d5 st5 m5 c3 FR5 fc5 scr sc2 sc3 loc h2);
        [exact AOK| exact ROOM| exact NOK| exact NLE| exact NSK| exact SB0| exact SB0b| exact SB0c| exact SB2| exact MC5| exact DI5| exact MF05
        | exact PR05| exact N5| exact SH25| lia| lia| exact RCR| exact FRM5].
    - (* ===== which = 1: the Reset2 path (+0x1e14) ===== *)
      intros m4 z1 z10 z11 z12 z13 PNZ W1 V4 PB4 MI4 N4 MU24 WM24.
      destruct w as [[[[slot hnv] z] ist]|]; [| exfalso; exact (PNZ WRES)].
      destruct WRES as (PVP & SLT & HNR & NTH & PWSL). cbv beta iota in W'E. unfold wz in W'E. subst w'. rewrite (unsigned_lit hnv) in * by lia.
      apply evt_done. cbn beta iota zeta.
      assert (EW : (Z.to_N b mod 2)%N = Z.to_N (u8_val c2 P mod 2)) by (rewrite UB3, Z2N.inj_mod by lia; reflexivity).
      rewrite EW, W1. cbn [Z.to_N N.eqb].
      set (c3 := set_pc c2 (u8_pc c2)) in *.
      assert (WBR : -64 <= WB_OF hnv < 192) by (unfold WB_OF, WB_BIAS; change 255 with (Z.ones 8); rewrite Z.land_ones by lia; pose proof (Z.mod_pos_bound hnv (2^8) ltac:(lia)); lia).
      assert (PR24 : presP F (hnWinO F (ac_sp F + 264)) m2 m4).
      { eapply (presP_storeO F st2 (LA2 ++ LBL2) m2 m4 _ (ac_sp F + 504 + 16) (ac_sp F + 504 + 24)); [exact HP2| exact AOK| lia| exact MU24| exact WM24|].
        intros a Ha. left. unfold winVP, P_V_OFF. lia. }
      assert (PR04 : presP F (hnWinO F (ac_sp F + 264)) m m4) by (eapply presP_trans; [exact PR02| exact PR24]).
      assert (SH24 : rw_cells psegs m4 (ac_sp F + 272) [CB 232 h2]) by (eapply rw_cells_transport; [exact SH22| exact MU24| exact WM24| cbn; lia]).
      apply implMD_bind_cps.
      (* ==== bs <- dsl_choice 8 ==== *)
      eapply (implMD_run_bind (DslPrimD.dsl_choice 8) (choiceD 8)); [intros st0; apply dsl_choice_run|].
      pose proof (u8_sim_u15 hp (ac_pay F) (ac_cfg F) d3 c3 REL3 WF3) as (UB4 & REL4 & WF4 & MF34 & DI34 & E4H & E4T & E4A & E4B & E4N & E4OB).
      unfold choiceD. destruct (u8D d3) as [b0 d4] eqn:EU4.
      cbn [fst snd N.eqb] in UB4, REL4, WF4, MF34, DI34, E4H, E4T, E4A, E4B, E4N, E4OB |- *.
      rewrite (mf_prog _ _ _ MF23) in UB4. fold P in UB4.
      pose proof (DI34 DI3) as DI4. clear DI34.
      set (c4 := set_pc c3 (u8_pc c3)) in *.
      (* ==== md <- dsl_choice 5 ==== *)
      eapply (implMD_run_bind (DslPrimD.dsl_choice 5) (choiceD 5)); [intros st0; apply dsl_choice_run|].
      pose proof (u8_sim_u15 hp (ac_pay F) (ac_cfg F) d4 c4 REL4 WF4) as (UB5 & REL5 & WF5 & MF45 & DI45 & E5H & E5T & E5A & E5B & E5N & E5OB).
      unfold choiceD. destruct (u8D d4) as [b1 d5] eqn:EU5.
      cbn [fst snd N.eqb] in UB5, REL5, WF5, MF45, DI45, E5H, E5T, E5A, E5B, E5N, E5OB |- *.
      rewrite (mf_prog _ _ _ MF34), (mf_prog _ _ _ MF23) in UB5. fold P in UB5.
      pose proof (DI45 DI4) as DI5. clear DI45.
      set (c5 := set_pc c4 (u8_pc c4)) in *.
      pose proof (u8_val_range c3 P) as BR0. pose proof (u8_val_range c4 P) as BR1.
      subst b0 b1.
      rewrite (u15_nwb_iwb (u8_val c3 P) (u8_val c4 P)) by lia.
      pose proof (u15_nwb_range (u8_val c3 P) (u8_val c4 P)) as NWR.
      set (nwb := u15_nwb (u8_val c3 P) (u8_val c4 P)) in *.
      (* ==== machine: +0x1e14 the two bytes (dsl_u8 calls), the md cases, jal inflateReset2 ==== *)
      apply implM_prefix'.
      eapply (u15_r2 _ (ac_sp F) pv (Z_to_bv 64 (WB_OF hnv)) c3 P m4 FR2 fc2); [lia| lia| exact V4| exact PB4| exact MI4| exact (u8_pre_next _ _ _ PRE2)|].
      intros m5 y12 y13 V5 PB5 MI5 MU45 WM45. apply evt_done.
      pose proof (munch_trans _ _ _ _ MU24 MU45) as MU25. pose proof (wmono_trans psegs _ _ _ WM24 WM45) as WM25.
      assert (ST5 : stk psegs m5 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST2| exact MU25| exact WM25| cbn; lia]).
      assert (BAND5 : PCONSTS_any F m5).
      { eapply pconsts_transport; [exact BAND2| exact MU25| exact WM25| ..]; unfold P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF; cbn; lia. }
      assert (EA5 : d_arena d5 = d_arena d2) by (rewrite E5A, E4A; exact E3A).
      assert (EH5 : d_h d5 = d_h d2) by (rewrite E5H, E4H; exact E3H).
      assert (ET5 : d_t d5 = d_t d2) by (rewrite E5T, E4T; exact E3T).
      assert (EB5 : d_blocks d5 = d_blocks d2) by (rewrite E5B, E4B; exact E3B).
      assert (EN5 : d_alloc_n d5 = d_alloc_n d2) by (rewrite E5N, E4N; exact E3N).
      assert (EP5 : d_prog d5 = d_prog d2) by (rewrite (mf_prog _ _ _ MF45), (mf_prog _ _ _ MF34); exact (mf_prog _ _ _ MF23)).
      assert (EC5 : d_cfg d5 = d_cfg d2) by (rewrite (mf_cfg _ _ _ MF45), (mf_cfg _ _ _ MF34); exact (mf_cfg _ _ _ MF23)).
      assert (ES5 : d_sched32 d5 = d_sched32 d2) by (rewrite (mf_sched32 _ _ _ MF45), (mf_sched32 _ _ _ MF34); exact (mf_sched32 _ _ _ MF23)).
      assert (MC5 : MINVC F d5 st2 m5 c5).
      { eapply (minvc_step librep hp LR_FRAME LR_VM F d2 d5 st2 m2 m5 _ c2 c5);
          try first [exact AOK| exact MC2| exact BAND5| exact MU25| exact WM25| exact MI5| exact ST5| exact V5| exact REL5| exact WF5
                    | exact EA5| exact EH5| exact ET5| exact EB5| exact EN5| exact EP5| exact EC5| exact ES5| reflexivity].
        unfold wbelow, P_LOCALS_OFF; repeat constructor; cbn; lia. }
      assert (PR25 : presP F (hnWinO F (ac_sp F + 264)) m2 m5).
      { eapply (presP_storeO F st2 (LA2 ++ LBL2) m2 m5 _ (ac_sp F + 504 + 16) (ac_sp F + 504 + 24)); [exact HP2| exact AOK| lia| exact MU25| exact WM25|].
        intros a Ha. left. unfold winVP, P_V_OFF. lia. }
      assert (PR05 : presP F (hnWinO F (ac_sp F + 264)) m m5) by (eapply presP_trans; [exact PR02| exact PR25]).
      assert (N5 : rw_cells psegs m5 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]) by (eapply rw_cells_transport; [exact N4| exact MU45| exact WM45| cbn; lia]).
      assert (SH25 : rw_cells psegs m5 (ac_sp F + 272) [CB 232 h2]) by (eapply rw_cells_transport; [exact SH24| exact MU45| exact WM45| cbn; lia]).
      assert (NTH5 : nthN slot (d_h d5) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |}) by (rewrite EH5; exact NTH).
      assert (PWS5 : nthN slot (pws c5) 0 = pv) by exact PWSL.
      pose proof (mf_trans _ _ _ _ _ MF34 MF45 ltac:(lia) ltac:(lia)) as MF35. change (0 + 0) with 0 in MF35.
      pose proof (mf_trans _ _ _ _ _ MF03 MF35 ltac:(lia) ltac:(lia)) as MF05. change (1 + 0) with 1 in MF05.
      pose proof (mf_pc _ _ _ MF05) as PC5. pose proof (mf_fe _ _ _ MF05) as FE5. pose proof (mf_alloc_n _ _ _ MF05) as AN5.
      (* ==== inflateReset2(s, nwb) (the hooked site) ==== *)
      pose proof (inflateReset2_siteP_r2 F d5 st2 m5 c5 slot hnv z ist nwb) as SITE. rewrite PWS5 in SITE.
      eapply implMD_bind.
      { eapply SITE; [exact AOK| exact MC5| exact DI5| lia| unfold ZI2_TICKS_R2_r2; lia| exact SLT| exact NTH5| lia
                     | rewrite unsigned_lit by (unfold U15_RET_R2; cbn; lia); unfold U15_RET_R2; cbn; reflexivity| exact FRM2]. }
      clear SITE.
      cbv beta. intros [[ist' z'] rcv] d6 st6 ms6 PO6. cbv beta iota in PO6.
      destruct PO6 as (u0 & u1 & u2 & p1 & p2 & p3 & p4 & p5 & p6 & p7 & u3 & u4 & u5 & u6 & FR6 & fc6 & m6 & -> & FRM6 & RCR & DI6 & MF56 & MC6 & PR56).
      rewrite (ret_pc_even U15_RET_R2) by (unfold U15_RET_R2; cbn; lia).
      pose proof (mf_trans _ _ _ _ _ MF05 MF56 ltac:(lia) ltac:(lia)) as MF06. change (1 + 2) with 3 in MF06.
      pose proof (mf_pc _ _ _ MF56) as PC6. pose proof (mf_fe _ _ _ MF56) as FE6.
      assert (N6 : rw_cells psegs m6 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]).
      { eapply (rw_cells_presP_keepO F (winVP F) m5 m6); [exact N5| exact PR56| lia| cbn; lia|]. intros a Ha X; unfold winVP, P_V_OFF in X; cbn in Ha; lia. }
      assert (SH26 : rw_cells psegs m6 (ac_sp F + 272) [CB 232 h2]).
      { eapply (rw_cells_presP_keepO F (winVP F) m5 m6); [exact SH25| exact PR56| lia| cbn; lia|]. intros a Ha X; unfold winVP, P_V_OFF in X; cbn in Ha; lia. }
      assert (PR06 : presP F (hnWinO F (ac_sp F + 264)) m m6).
      { eapply presP_trans; [exact PR05|]. eapply presP_weakenO; [| exact PR56]. intros a X; left; exact X. }
      apply implM_prefix'.
      eapply (u15_r2back _ (ac_sp F) nwb (Z_to_bv 64 1) (Z_to_bv 64 (WB_OF hnv)) (Z_to_bv 64 pv) rcv m6 FR6 fc6); [exact RCR| |].
      + (* ---- rc <> Z_OK: the slot keeps n = hnv; the note with the old wb ---- *)
        intros RNZ. apply evt_done.
        replace (rcv =? Z_OK) with false by (symmetry; apply Z.eqb_neq; unfold Z_OK; exact RNZ).
        apply implMD_ret. apply evt_done. cbn [fst snd]. cbv beta iota.
        unfold ZArmsGen.hstore. apply implMD_modify_bind.
        assert (DI7 : dinv (sd_h d6 (set_nthN slot (d_h d6) {| h_kind := K_INF; h_p := Some (ZO_inf z' ist'); h_n := hnv |})))
          by (apply hstore_dinv; [exact DI6| reflexivity| unfold K_INF; lia| exact HNR]).
        assert (MF07 : mf 3 d (sd_h d6 (set_nthN slot (d_h d6) {| h_kind := K_INF; h_p := Some (ZO_inf z' ist'); h_n := hnv |}))).
        { replace 3 with (3 + 0) by reflexivity. eapply mf_trans; [exact MF06| apply sd_h_mf; lia| lia| lia]. }
        cbv beta.
        eapply (u15_finish F d st m 1%N (WB_OF hnv) rcv hnv _ st6 m6 c5 FR6 fc6 scr sc2 sc3 loc h2);
          [exact AOK| exact ROOM| exact NOK| exact NLE| exact NSK| exact SB0| exact SB0b| exact SB0c| exact SB2| exact MC6| exact DI7| exact MF07
          | exact PR06| exact N6| exact SH26| lia| lia| exact RCR| exact FRM6].
      + (* ---- rc = Z_OK: dsl_hset(V, K_INF, s, s, nwb + 64), the slot re-filed at n = nwb + 64; the note with wb = nwb ---- *)
        intros RZ w14 Ew14. subst rcv w14.
        set (e1 := {| h_kind := K_INF; h_p := Some (ZO_inf z' ist'); h_n := hnv |}) in *.
        set (e2 := {| h_kind := K_INF; h_p := Some (ZO_inf z' ist'); h_n := nwb + WB_BIAS |}).
        set (d7 := sd_h d6 (set_nthN slot (d_h d6) e1)) in *.
        set (d8 := sd_h d6 (set_nthN slot (d_h d6) e2)).
        pose proof MC6 as (LA6 & LBL6 & errv6 & V6 & REL6 & WF6 & BAND6 & CH6 & SCR6 & HP6 & LR6 & AEF6 & SO6 & PAY6 & CFG6 & IB16 & IB26 & IB36 & ERR6 & UP6 & UR6 & MEMI6 & ST6 & AUX6).
        pose proof (u8_pre_ofA hp F d7 st6 m6 c5 LA6 LBL6 AOK V6 REL6 WF6 CH6 HP6 IB16 IB26 IB36) as (WFC5 & _ & _ & _).
        pose proof (vw_h_len _ WF6) as HL7.
        assert (DH7 : d_h d7 = set_nthN slot (d_h d6) e1) by (subst d7; destruct d6; reflexivity).
        assert (HL6 : length (d_h d6) = 16%nat) by (rewrite DH7, length_set_nthN in HL7; exact HL7).
        assert (NTH7 : nthN slot (d_h d7) h_empty = e1) by (rewrite DH7; apply nthN_set_nthN_same; lia).
        assert (FIRST : forall j, (j < slot)%N -> h_kind (nthN j (d_h d7) h_empty) = h_kind e2 -> nthN j (pws c5) 0 <> pv).
        { intros j Hj Kj Ej.
          destruct (h_p (nthN j (d_h d7) h_empty)) as [oj|] eqn:HPj.
          - apply (LR_WORDS_APART m6 d7 (pws c5) LA6 LBL6 j slot LR6 ltac:(lia) SLT ltac:(lia)).
            + rewrite HPj. discriminate.
            + rewrite NTH7. unfold e1. cbn. discriminate.
            + rewrite Ej, PWS5. reflexivity.
          - pose proof (hs_rel_word hp (ac_pay F) (ac_cfg F) d7 c5 j REL6 ltac:(lia)) as HW. rewrite HPj, Ej in HW.
            apply (proj1 (LR_HP_NONE pv)) in HW. lia. }
        eapply evt_cut.
        { assert (VA8 : (ac_sp F + 504) mod 8 = 0) by lia.
          assert (VAB : ac_sp F + 504 + VSIZE <= 2^64) by (unfold VSIZE; lia).
          assert (NR : 0 <= nwb + WB_BIAS < 2^64) by (unfold WB_BIAS; lia).
          assert (HPS : hp (h_p e2) pv) by (apply LR_HP_SOME; lia).
          assert (KND : h_kind (nthN slot (d_h d7) h_empty) = h_kind e2) by (rewrite NTH7; reflexivity).
          assert (KR : 0 <= h_kind e2 < 2^31) by (cbn; unfold K_INF; lia).
          assert (PR : 0 <= pv < 2^64) by lia. assert (VP : 0 < ac_sp F + 504) by lia.
          eapply (hset_siteA_r2 (ac_pay F) (ac_cfg F) d7 c5 slot e2 (ac_sp F + 504) pv (nwb + WB_BIAS) m6 FR6 fc6
                    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ V6 REL6 WF6 WFC5 VA8 VP VAB MEMI6 SLT PWS5 KND FIRST eq_refl HPS PR NR KR). }
        intros ms7 (y5 & y6 & y7 & y10 & y15 & y16 & y17 & m7 & -> & MU67 & WM67 & MI7 & V7 & REL7 & WFC7 & PWS7).
        rewrite (ret_pc_even U15_RET_HS) by (unfold U15_RET_HS; cbn; lia).
        eapply u15_hsback. apply evt_done.
        replace (0 =? Z_OK) with true by reflexivity.
        apply implMD_ret. apply evt_done. cbn [fst snd]. cbv beta iota.
        unfold ZArmsGen.hstore. apply implMD_modify_bind.
        assert (ED8 : sd_h d7 (set_nthN slot (d_h d7) e2) = d8) by (subst d7 d8; apply sd_h_set_twice).
        rewrite ED8 in REL7.
        assert (DI8 : dinv d8) by (subst d8 e2; apply hstore_dinv; [exact DI6| reflexivity| unfold K_INF; lia| unfold WB_BIAS; lia]).
        assert (MF08 : mf 3 d d8) by (replace 3 with (3 + 0) by reflexivity; eapply mf_trans; [exact MF06| subst d8; apply sd_h_mf; lia| lia| lia]).
        assert (LR8 : librep m6 d8 (pws (VmCells.set_h c5 (set_nth (N.to_nat slot) (mv_h c5) (h_kind e2, pv, nwb + WB_BIAS)))) LA6 LBL6).
        { rewrite PWS7. pose proof (LR_INF_HN_SET m6 d7 (pws c5) LA6 LBL6 slot z' ist' hnv (nwb + WB_BIAS) LR6 SLT NTH7 ltac:(unfold WB_BIAS; lia)) as X.
          unfold inf_slot_set in X. subst d7 d8 e2. rewrite sd_h_set_twice in X. exact X. }
        assert (ST7 : stk psegs m7 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST6| exact MU67| exact WM67| cbn; lia]).
        assert (BAND7 : PCONSTS_any F m7).
        { eapply pconsts_transport; [exact BAND6| exact MU67| exact WM67| ..]; unfold P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF; cbn; lia. }
        assert (MC8 : MINVC F d8 st6 m7 (VmCells.set_h c5 (set_nth (N.to_nat slot) (mv_h c5) (h_kind e2, pv, nwb + WB_BIAS)))).
        { eapply (minvc_reframe_h_r2 LR_FRAME LR_VM F d7 d8 st6 m6 m7 [(ac_sp F + 504 + 192, ac_sp F + 504 + 576)] c5 _ LA6 LBL6 errv6);
            try first [exact V6| exact REL6| exact WF6| exact CH6| exact SCR6| exact HP6| exact LR8| exact AEF6| exact SO6| exact PAY6| exact CFG6
                      | exact IB16| exact IB26| exact IB36| exact ERR6| exact UP6| exact UR6| exact AUX6| exact AOK| exact BAND7| exact MU67| exact WM67
                      | exact MI7| exact ST7| exact V7| exact REL7| exact (di_wf _ DI8)| reflexivity].
          repeat constructor; cbn; unfold P_LOCALS_OFF; lia. }
        assert (PR67 : presP F (hnWinO F (ac_sp F + 264)) m6 m7).
        { eapply (presP_storeO F st6 (LA6 ++ LBL6) m6 m7 _ (ac_sp F + 504 + 192) (ac_sp F + 504 + 576)); [exact HP6| exact AOK| lia| exact MU67| exact WM67|].
          intros a Ha. left. unfold winVP, P_V_OFF. lia. }
        assert (PR07 : presP F (hnWinO F (ac_sp F + 264)) m m7) by (eapply presP_trans; [exact PR06| exact PR67]).
        assert (N7 : rw_cells psegs m7 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]) by (eapply rw_cells_transport; [exact N6| exact MU67| exact WM67| cbn; lia]).
        assert (SH27 : rw_cells psegs m7 (ac_sp F + 272) [CB 232 h2]) by (eapply rw_cells_transport; [exact SH26| exact MU67| exact WM67| cbn; lia]).
        cbv beta.
        eapply (u15_finish F d st m 1%N nwb 0 hnv d8 st6 m7 _ FR6 fc6 scr sc2 sc3 loc h2);
          [exact AOK| exact ROOM| exact NOK| exact NLE| exact NSK| exact SB0| exact SB0b| exact SB0c| exact SB2| exact MC8| exact DI8| exact MF08
          | exact PR07| exact N7| exact SH27| lia| lia| lia| exact FRM6].
  Qed.

  (** THE SEGMENT: U_A15_stmt = arm_stmtPxB 15, by the shared budget lift (RULING    , sites/du/ArmBud_r2.v) *)
  Theorem U_A15_proof : U_A15_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    unfold U_A15_stmt.
    apply (arm_stmtPxB_of0 zstepD zkill_def zkill_inf zser_def zser_inf librep hp 15%N).
    - apply arm_stmtPx_of. exact U_A15_core.
    - exact BK15.
    - exact BKK15.
  Qed.
End Arm15U.
