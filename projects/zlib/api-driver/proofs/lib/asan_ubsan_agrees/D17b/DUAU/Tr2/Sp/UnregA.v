(*                         (claim              ,            's offer       ,      /     ): D17b/DUAU/Tr2/Sp/UnregA.v, the
   AU (ASan+UBSan, pin 82286177) twin of the 11-15 Both                            The       copy holds 26 replay lines, so it
   was read only through             's filter (                     ; statements only survive). The text is             's
   replay-free ASan r2 port D17b/DUA/Tr2/Sp/UnregA.v (        ; every lemma re-proved over the r2 code) carried to AU by
                         The AU __asan_unregister_globals is byte-equal to the r2 ASan one (BYTECMP: same sha, 371/371;
   PoisonShadow 319/319), so the walks are unchanged: loop head + 0x1bc, after the loop + 0x3c0, the same register roles,
   frame 176. AU changes: the vocabulary paths (D17b/DUAU/Tr2, AddrAU, DAUImg; ExitA =            's AU ExitA dc05748d);
   the descriptor table from the AU pin (                       171 rows, ODR rows 136 137 161 162, every beg an exact AddrAU
   name; 56 names differ from r2 ASan only in the .str number); the .got slots (+ 0x50 .. + 0x80, + 0x40) and the unlock
   mask (.rodata + 0xf0) checked on the AU pin (                  ); the RELRO globals' shadow block of unreg_loopA /
   unreg_restA is the AU ABase.artcells' [shadow_of seg2_lo, + 1024) (the ASan text's configuration_table - 92 * 8 is the
   ASan layout; AU's configuration_table is at seg2_lo + 0xd80). UPRE_A's three shadow windows keep the r2 ASan terms; their
   AU values equal the AU GlobShzA.glob_windowsA's (                       ).
   CROSS-TREE REQUIRE (                  , the SerStreamU rule): the placed ASan                         , Required WITHOUT
   Import, for its image-free c8_split1A only (a cells lemma over any segment list,     one home), written fully qualified at
   its one use; no ASan image name (AddrA / DAImg) appears in this text. Statements: UPRE_A (10 conjuncts, the 11-15 order),
   UADDR_A, UDESCS_A_len 171, udescsA_magree as          's EkitPresA needs them. Section hypotheses: none (data Variables
   only).     list APPROVED by                     Symbol + offset only. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require F_memset RtCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPremA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require DrvAgree Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ExitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require SysStep.   (* rw_cells_wr_at *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.Sp Require ASegKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Notation mem := (word -> option byte).
(* the image's shadow: ExitA's notations (     one copy) *)
Local Notation IMGSH_LO := ExitA.IMGSH_LO (only parsing).
Local Notation IMGSH_HI := ExitA.IMGSH_HI (only parsing).

Ltac xbr := first [ if_true | if_false
                  | let B := fresh "Br" in brF_t B; clear B
                  | let B := fresh "Br" in brF_f B; clear B ].
Ltac zclosed t := let v := eval vm_compute in t in is_Zlit v; change t with v in *.
Ltac znorm1 :=
  match goal with
  | |- context [bv_swrap 32 ?e] => zclosed (bv_swrap 32 e)
  | H : context [bv_swrap 32 ?e] |- _ => zclosed (bv_swrap 32 e)
  | |- context [Z.land ?a ?b] => zclosed (Z.land a b)
  | |- context [Z.lor ?a ?b] => zclosed (Z.lor a b)
  | |- context [Z.b2z ?a] => zclosed (Z.b2z a)
  end.
Ltac xstep := zstep; repeat znorm1; try xbr.
(** a branch on x & 7: the land as a mod, then lia *)
Ltac land_mod_in K :=
  rewrite ?Z_to_bv_unsigned in K; unfold bv_wrap, bv_modulus in K;
  rewrite ?Z.shiftr_div_pow2 in K by lia;
  repeat match type of K with context [Z.land ?x 7] =>
    replace (Z.land x 7) with (x mod 8) in K
      by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity)
  end.
Ltac xbrl := first [ let B := fresh "Br" in brF_t_by B ltac:(land_mod_in B; Z.div_mod_to_equations; lia); clear B
                   | let B := fresh "Br" in brF_f_by B ltac:(land_mod_in B; Z.div_mod_to_equations; lia); clear B ].
Ltac at_pc p := lazymatch goal with |- evtF _ _ _ (MS _ _ (Z_to_bv 64 ?q) _ _ _ _) => constr_eq q p end.
Ltac steps_to p := let p' := eval vm_compute in p in repeat (tryif at_pc p' then fail else xstep).

Notation UMAX := 18446744073709551615%Z (only parsing).   (** clear_shadow_mmap_threshold, and an absent ODR (-1) *)

(** an address is in a write set or outside it (A_armexitA's copy) *)
Lemma outside_decU : forall W x, outside W x \/ exists lo hi, In (lo, hi) W /\ lo <= x < hi.
Proof.
  induction W as [|[lo hi] W IH]; intros x; cbn [outside]; [left; exact I|].
  destruct (IH x) as [O|(l & h & IN & R)].
  - destruct (Z.lt_ge_cases x lo); [left; split; [lia| exact O]|].
    destruct (Z.lt_ge_cases x hi); [right; exists lo, hi; split; [left; reflexivity| lia]| left; split; [lia| exact O]].
  - right. exists l, h. split; [right; exact IN| exact R].
Qed.

(** mem_inv across writes to bytes that are not read-only *)
Lemma mem_inv_munchU : forall W (m m' : mem), mem_inv psegs m -> munch W m m' ->
  (forall x : word, (exists lo hi, In (lo, hi) W /\ lo <= bv_unsigned x < hi) -> ro_addr psegs x = false) ->
  mem_inv psegs m'.
Proof.
  intros W m m' MI MU RW a b E. destruct (outside_decU W (bv_unsigned a)) as [O|IN].
  - rewrite (MU a O) in E. exact (MI a b E).
  - exact (RW a IN).
Qed.

(** the loop's write sets are not read-only: inside the image's shadow (no segment there) or the ODR bytes (.bss) *)
Definition uw_okA (W : list (Z * Z)) : Prop :=
  Forall (fun iv => (IMGSH_LO <= fst iv /\ snd iv <= IMGSH_HI) \/ (AddrAU.d___odr_asan_gen_fa_n <= fst iv /\ snd iv <= AddrAU.d_tramp_ext)) W.

Lemma uw_rwU : forall W (x : word), uw_okA W ->
  (exists lo hi, In (lo, hi) W /\ lo <= bv_unsigned x < hi) -> ro_addr psegs x = false.
Proof.
  intros W x HW (lo & hi & IN & R). rewrite p_ro_addr.
  unfold uw_okA in HW. rewrite Forall_forall in HW. specialize (HW (lo, hi) IN). cbn [fst snd] in HW.
  apply Bool.andb_false_iff. right. apply Z.ltb_ge.
  destruct HW as [[H1 H2]|[H1 H2]]; lia.
Qed.

(** a descriptor's size_with_redzone field, seen as its low byte and the 7 above (the loop reads both ways) *)
Lemma desc_szr_byteA : forall (m : mem) G b s r j o,
  rw_cells psegs m G [C8 b; C8 s; C8 (Z_to_bv 64 r); CB 32 j; C8 o] ->
  rw_cells psegs m (G + 16)
    [CB 1 [Z_to_bv 8 (bv_unsigned (Z_to_bv 64 r))];
     CB 7 (Z_to_le_bytes 7 (Z.shiftr (bv_unsigned (Z_to_bv 64 r)) 8))].
Proof.
  intros m G b s r j o H.
  change [C8 b; C8 s; C8 (Z_to_bv 64 r); CB 32 j; C8 o] with ([C8 b; C8 s] ++ [C8 (Z_to_bv 64 r)] ++ [CB 32 j; C8 o]) in H.
  apply Startup_kit.rw_cells_app in H. destruct H as [_ H].
  apply Startup_kit.rw_cells_app in H. destruct H as [H _].
  cbn [cells_size csize] in H.
  replace (G + Z.of_nat (8 + (8 + 0))) with (G + 16) in H by lia.
  exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.Sp.ASegKitA.c8_split1A psegs m (G + 16) _ H).
Qed.

(** descriptors from G on: (beg, size, size_with_redzone, odr_indicator) each; name, module, has_dynamic_init and
    location unread *)
Fixpoint udescsA (m : mem) (G : Z) (gs : list (Z * Z * Z * Z)) : Prop :=
  match gs with
  | [] => True
  | (beg, size, szr, odr) :: gs' =>
      (exists j, rw_cells psegs m G [C8 (Z_to_bv 64 beg); C8 (Z_to_bv 64 size); C8 (Z_to_bv 64 szr); CB 32 j;
                                     C8 (Z_to_bv 64 odr)])
      /\ udescsA m (G + 64) gs'
  end.
(** a descriptor the loop handles in LowMem with no ODR indicator *)
Definition desc0_okA (g : Z * Z * Z * Z) : Prop :=
  let '(beg, size, szr, odr) := g in
  AddrAU.img_lo <= beg /\ beg + szr <= AddrAU.img_hi /\ beg mod 8 = 0 /\ szr mod 8 = 0 /\ 0 < szr /\ 0 <= size < 2 ^ 64
  /\ odr = UMAX.
Definition desc0_okb (g : Z * Z * Z * Z) : bool :=
  let '(beg, size, szr, odr) := g in
  (AddrAU.img_lo <=? beg) && (beg + szr <=? AddrAU.img_hi) && (beg mod 8 =? 0) && (szr mod 8 =? 0) && (0 <? szr)
  && (0 <=? size) && (size <? 2 ^ 64) && (odr =? UMAX).
Lemma desc0_ok_of_b : forall gs, forallb desc0_okb gs = true -> Forall desc0_okA gs.
Proof.
  induction gs as [|[[[beg size] szr] odr] gs IH]; intros H; [constructor|].
  cbn [forallb] in H. apply andb_prop in H as [H1 H2]. constructor; [| exact (IH H2)].
  unfold desc0_okb in H1. unfold desc0_okA.
  rewrite !Bool.andb_true_iff, !Z.leb_le, !Z.ltb_lt, !Z.eqb_eq in H1. tauto.
Qed.

Lemma udescsA_app : forall l1 l2 (m : mem) G,
  udescsA m G (l1 ++ l2) -> udescsA m G l1 /\ udescsA m (G + 64 * Z.of_nat (length l1)) l2.
Proof.
  induction l1 as [|[[[beg size] szr] odr] l1 IH]; intros l2 m G H.
  - cbn [app length] in *. split; [exact I|]. replace (G + 64 * Z.of_nat 0) with G by lia. exact H.
  - cbn [app udescsA] in H. destruct H as [H0 H1]. destruct (IH l2 m (G + 64) H1) as [A B].
    split; [cbn [udescsA]; split; [exact H0| exact A]|].
    cbn [length]. replace (G + 64 * Z.of_nat (S (length l1))) with (G + 64 + 64 * Z.of_nat (length l1)) by lia. exact B.
Qed.

Lemma udescsA_magree : forall gs P (m m' : mem) G, udescsA m G gs -> DrvAgree.magree psegs P m m' ->
  (forall a, G <= a < G + 64 * Z.of_nat (length gs) -> P a) -> udescsA m' G gs.
Proof.
  induction gs as [|[[[beg size] szr] odr] gs IH]; intros P m m' G H MA HP; [exact I|].
  cbn [udescsA] in H |- *. destruct H as [(j & H0) H1]. cbn [length] in HP.
  split.
  - exists j. eapply DrvAgree.rw_cells_magree; [exact MA| exact H0|].
    intros a Ha. apply HP. cbn [cells_size csize] in Ha. lia.
  - eapply IH; [exact H1| exact MA|]. intros a Ha. apply HP. lia.
Qed.

Lemma udescsA_frame : forall gs W (m m' : mem) G, udescsA m G gs -> munch W m m' -> wmono psegs m m' ->
  Forall (fun iv => fst iv < snd iv) W ->
  (forall x, G <= x < G + 64 * Z.of_nat (length gs) -> outside W x) -> 0 <= G -> udescsA m' G gs.
Proof.
  intros gs W m m' G H MU WM _ HO _.
  exact (udescsA_magree gs (fun a => outside W a) m m' G H (DrvAgree.magree_of_munch psegs W m m' MU WM) HO).
Qed.

(** r1: a descriptor's own shadow window [shadow(beg), shadow(beg) + szr / 8) writable *)
Definition row_wrA (m : mem) (g : Z * Z * Z * Z) : Prop :=
  let '(beg, size, szr, odr) := g in wr_at psegs m (0x7fff8000 + beg / 8) (szr / 8).

Lemma rows_wr_mono : forall gs (m m' : mem), wmono psegs m m' -> Forall (row_wrA m) gs -> Forall (row_wrA m') gs.
Proof.
  intros gs m m' WM H. eapply Forall_impl; [| exact H].
  intros [[[beg size] szr] odr] Hr. unfold row_wrA in *. eapply wr_at_transport; [exact Hr| exact WM].
Qed.

Lemma shr3_8x : forall x, Z.shiftr (8 * x) 3 = x.
Proof.
  intros x. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. rewrite Z.mul_comm. apply Z.div_mul. lia.
Qed.

(** the shadow window of a row, above the image: present bytes, as one cell of unknown contents (for memset) *)
Lemma wr_at_cellsU : forall (m : mem) a n, wr_at psegs m a n -> AddrAU.img_hi <= a -> 0 <= n ->
  exists junk, rw_cells psegs m a [CB (Z.to_nat n) junk].
Proof.
  intros m a n (H0 & H1 & H) HI HN.
  assert (ST : stk psegs m a (a + n)).
  { split; [lia|]. split; [lia|]. intros x Hx.
    assert (W : wview psegs m (wa x) <> None) by (replace x with (a + (x - a)) by lia; apply H; lia).
    split; [exact W|].
    rewrite ref_wview_overlay in W by (rewrite wa_unsigned by lia; lia).
    rewrite ref_mrd_overlay by (rewrite wa_unsigned by lia; lia).
    destruct (m (wa x)) as [b|] eqn:E; [exists b; reflexivity| congruence]. }
  destruct (stk_carve psegs m a (a + n) (Z.to_nat n) ST ltac:(lia)) as [_ (junk & C)].
  exists junk. replace (a + n - Z.of_nat (Z.to_nat n)) with a in C by lia. exact C.
Qed.

(** the state at the loop head, [a1115]: s1 = common flags, s2 = 2, s4 = the descriptor, s7 = &REAL(memset),
    s9 = asan flags, s10 = &__asan_shadow_memory_dynamic_address, s11 = descriptors left *)
Section Iter. Context {rc : runConstT}.
  Variables (RNG : footprint) (sp gp tp s3 s5 s6 s8 : word) (F : bvmap 5 word) (fc : bv 32).

  Definition iter_postA (W : list (Z * Z)) (G k : Z) (m : mem) : machine_state -> Prop :=
    fun ms' => exists (x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (m' : mem),
      ms' = MS (mkR x1 sp gp tp x5 x6 x7 x8 (Z_to_bv 64 AddrAU.d__ZN11__sanitizer21common_flags_dont_useE) x10 x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 2) s3 (Z_to_bv 64 (G + 64)) s5 s6 (Z_to_bv 64 AddrAU.d__ZN14__interception11real_memsetE) s8 (Z_to_bv 64 AddrAU.d__ZN6__asan28asan_flags_dont_use_directlyE)
                    (Z_to_bv 64 AddrAU.d___asan_shadow_memory_dynamic_address) (Z_to_bv 64 (k - 1)) x28 x29 x30 x31)
               F (Z_to_bv 64 (if k =? 1 then (AddrAU.f___asan_unregister_globals + 0x3c0) else (AddrAU.f___asan_unregister_globals + 0x1bc))) fc None m' (seg_rom psegs)
      /\ munch W m m' /\ wmono psegs m m' /\ mem_inv psegs m'.

  Lemma unreg_iter0A : forall (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
      (m : mem) (G k beg szr sb ln size : Z) (j : list byte),
    1 <= k < 2 ^ 32 -> AddrAU.img_lo <= G -> G + 64 <= AddrAU.img_hi ->
    beg = 8 * (sb - 0x7fff8000) -> szr = 8 * ln ->
    IMGSH_LO <= sb -> sb + ln <= IMGSH_HI -> 0 < ln -> 0 <= size < 2 ^ 64 ->
    rw_cells psegs m G [C8 (Z_to_bv 64 beg); C8 (Z_to_bv 64 size); C8 (Z_to_bv 64 szr);
                        CB 32 j; C8 (Z_to_bv 64 UMAX)] ->
    rw_cells psegs m AddrAU.d__ZN6__asanL11asan_initedE [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1)] -> rw_cells psegs m (AddrAU.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x18) [C4 (Z_to_bv 64 1)] ->
    rw_cells psegs m AddrAU.d___asan_shadow_memory_dynamic_address [C8 (Z_to_bv 64 0x7fff8000)] -> rw_cells psegs m AddrAU.d__ZN6__asanL17can_poison_memoryE [C1 (Z_to_bv 8 1)] ->
    rw_cells psegs m (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0x78) [C8 (Z_to_bv 64 UMAX)] ->
    rw_cells psegs m AddrAU.d__ZN14__interception11real_memcpyE [C8 (Z_to_bv 64 AddrAU.f_memcpy); C8 (Z_to_bv 64 AddrAU.f_memset)] ->
    wr_at psegs m sb ln -> mem_inv psegs m ->
    rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> rng RNG IMGSH_LO (IMGSH_HI - IMGSH_LO) ->
    evtF psegs RNG (iter_postA [(sb, sb + ln)] G k m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 AddrAU.d__ZN11__sanitizer21common_flags_dont_useE) a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 2) s3 (Z_to_bv 64 G) s5 s6 (Z_to_bv 64 AddrAU.d__ZN14__interception11real_memsetE) s8 (Z_to_bv 64 AddrAU.d__ZN6__asan28asan_flags_dont_use_directlyE)
               (Z_to_bv 64 AddrAU.d___asan_shadow_memory_dynamic_address) (Z_to_bv 64 k) t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAU.f___asan_unregister_globals + 0x1bc)) fc None m (seg_rom psegs)).
  Proof.
    intros until j. intros K1 GL GH EB ES SBL SBH LN SZ D AI FL SD CP CF RM WR MI RIMG RSH.
    pose proof (desc_szr_byteA m G _ _ _ _ _ D) as DB.
    destruct (wr_at_cellsU m sb ln WR ltac:(lia) ltac:(lia)) as (junk & SC).
    pose proof (munch_refl [(sb, sb + ln)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* the two field cells' addresses as literals, for the stepper's read facts *)
    zclosed (AddrAU.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x18).
    zclosed (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0x78).
    (* beg and szr are 8-aligned: the two `& 7` tests *)
    assert (BL : Z.land beg 7 = 0).
    { change 7 with (Z.ones 3). rewrite Z.land_ones by lia. change (2 ^ 3) with 8. rewrite EB, Z.mul_comm. apply Z.mod_mul. lia. }
    assert (BL2 : Z.land (bv_unsigned (Z_to_bv 8 szr)) 7 = 0).
    { rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change 7 with (Z.ones 3). rewrite Z.land_ones by lia.
      change (2 ^ Z.of_N 8) with 256. change (2 ^ 3) with 8. rewrite ES. Z.div_mod_to_equations. lia. }
    steps_to (AddrAU.f___asan_unregister_globals + 0x1e0).
    steps_to (AddrAU.f___asan_unregister_globals + 0x2e0). rewrite BL.
    steps_to (AddrAU.f___asan_unregister_globals + 0x2ec). rewrite BL2.
    (* the shadow range [sb, sb + ln): the two shifts *)
    assert (SH1 : Z.shiftr beg 3 = sb - 0x7fff8000) by (rewrite EB; apply shr3_8x).
    assert (SH2 : Z.shiftr (beg + szr + -8) 3 = sb - 0x7fff8000 + ln - 1).
    { replace (beg + szr + -8) with (8 * (sb - 0x7fff8000 + ln - 1)) by (rewrite EB, ES; lia). apply shr3_8x. }
    steps_to (AddrAU.f___asan_unregister_globals + 0x328). rewrite SH1, SH2.
    steps_to (AddrAU.f_memset + 0).
    (* REAL(memset)(shadow(beg) = sb, 0, ln): the arguments in that form *)
    replace (2147450880 + (sb - 2147450880 + ln - 1) + 1 - (2147450880 + (sb - 2147450880))) with ln by lia.
    replace (2147450880 + (sb - 2147450880 + ln - 1) + 1) with (sb + ln) by lia.
    replace (2147450880 + (sb - 2147450880)) with sb by lia.
    (* the callee's window is [bv_unsigned a0, + bv_unsigned a2): its two ends as the caller's, for the transports' lia *)
    assert (U1 : bv_unsigned (Z_to_bv 64 sb) = sb) by (apply unsigned_lit; lia).
    assert (U2 : bv_unsigned (Z_to_bv 64 ln) = ln) by (apply unsigned_lit; lia).
    call (F_memset.memset_spec RNG).
    - rewrite U1, U2. exact SC.
    - exact MI.
    - (* back at + 0x1a4: the ODR word (none: UMAX), the count, the loop test *)
      steps_to (AddrAU.f___asan_unregister_globals + 0x1b8).
      destruct (Z.eq_dec k 1) as [KE|KN].
      + subst k. xstep.
        apply evtF_done. unfold iter_postA.
        do 18 eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact WM| exact MI0].
      + xstep.
        apply evtF_done. unfold iter_postA.
        replace (k =? 1) with false by (symmetry; apply Z.eqb_neq; exact KN).
        do 18 eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact WM| exact MI0].
  Qed.

  (** the same for a global with an ODR indicator byte (_dist_code, _length_code, z_errmsg, fa_n): cleared *)
  Lemma unreg_iter1A : forall (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
      (m : mem) (G k beg szr sb ln size odr : Z) (j : list byte) (ob : byte),
    1 <= k < 2 ^ 32 -> AddrAU.img_lo <= G -> G + 64 <= AddrAU.img_hi ->
    beg = 8 * (sb - 0x7fff8000) -> szr = 8 * ln ->
    IMGSH_LO <= sb -> sb + ln <= IMGSH_HI -> 0 < ln -> 0 <= size < 2 ^ 64 ->
    AddrAU.d___odr_asan_gen_fa_n <= odr < AddrAU.d_tramp_ext -> rw_cells psegs m odr [C1 ob] ->
    rw_cells psegs m G [C8 (Z_to_bv 64 beg); C8 (Z_to_bv 64 size); C8 (Z_to_bv 64 szr);
                        CB 32 j; C8 (Z_to_bv 64 odr)] ->
    rw_cells psegs m AddrAU.d__ZN6__asanL11asan_initedE [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1)] -> rw_cells psegs m (AddrAU.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x18) [C4 (Z_to_bv 64 1)] ->
    rw_cells psegs m AddrAU.d___asan_shadow_memory_dynamic_address [C8 (Z_to_bv 64 0x7fff8000)] -> rw_cells psegs m AddrAU.d__ZN6__asanL17can_poison_memoryE [C1 (Z_to_bv 8 1)] ->
    rw_cells psegs m (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0x78) [C8 (Z_to_bv 64 UMAX)] ->
    rw_cells psegs m AddrAU.d__ZN14__interception11real_memcpyE [C8 (Z_to_bv 64 AddrAU.f_memcpy); C8 (Z_to_bv 64 AddrAU.f_memset)] ->
    wr_at psegs m sb ln -> mem_inv psegs m ->
    rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> rng RNG IMGSH_LO (IMGSH_HI - IMGSH_LO) ->
    evtF psegs RNG (iter_postA [(sb, sb + ln); (odr, odr + 1)] G k m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 AddrAU.d__ZN11__sanitizer21common_flags_dont_useE) a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 2) s3 (Z_to_bv 64 G) s5 s6 (Z_to_bv 64 AddrAU.d__ZN14__interception11real_memsetE) s8 (Z_to_bv 64 AddrAU.d__ZN6__asan28asan_flags_dont_use_directlyE)
               (Z_to_bv 64 AddrAU.d___asan_shadow_memory_dynamic_address) (Z_to_bv 64 k) t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAU.f___asan_unregister_globals + 0x1bc)) fc None m (seg_rom psegs)).
  Proof.
    intros until ob. intros K1 GL GH EB ES SBL SBH LN SZ OR OB D AI FL SD CP CF RM WR MI RIMG RSH.
    pose proof (desc_szr_byteA m G _ _ _ _ _ D) as DB.
    destruct (wr_at_cellsU m sb ln WR ltac:(lia) ltac:(lia)) as (junk & SC).
    pose proof (munch_refl [(sb, sb + ln); (odr, odr + 1)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* mem_inv of the entry memory, unfolded, so the call's transport keeps it (for the window argument after the store) *)
    assert (MIo : forall a b, m a = Some b -> ro_addr psegs a = false) by exact MI.
    zclosed (AddrAU.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x18).
    zclosed (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0x78).
    assert (BL : Z.land beg 7 = 0).
    { change 7 with (Z.ones 3). rewrite Z.land_ones by lia. change (2 ^ 3) with 8. rewrite EB, Z.mul_comm. apply Z.mod_mul. lia. }
    assert (BL2 : Z.land (bv_unsigned (Z_to_bv 8 szr)) 7 = 0).
    { rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change 7 with (Z.ones 3). rewrite Z.land_ones by lia.
      change (2 ^ Z.of_N 8) with 256. change (2 ^ 3) with 8. rewrite ES. Z.div_mod_to_equations. lia. }
    steps_to (AddrAU.f___asan_unregister_globals + 0x1e0).
    steps_to (AddrAU.f___asan_unregister_globals + 0x2e0). rewrite BL.
    steps_to (AddrAU.f___asan_unregister_globals + 0x2ec). rewrite BL2.
    assert (SH1 : Z.shiftr beg 3 = sb - 0x7fff8000) by (rewrite EB; apply shr3_8x).
    assert (SH2 : Z.shiftr (beg + szr + -8) 3 = sb - 0x7fff8000 + ln - 1).
    { replace (beg + szr + -8) with (8 * (sb - 0x7fff8000 + ln - 1)) by (rewrite EB, ES; lia). apply shr3_8x. }
    steps_to (AddrAU.f___asan_unregister_globals + 0x328). rewrite SH1, SH2.
    steps_to (AddrAU.f_memset + 0).
    replace (2147450880 + (sb - 2147450880 + ln - 1) + 1 - (2147450880 + (sb - 2147450880))) with ln by lia.
    replace (2147450880 + (sb - 2147450880 + ln - 1) + 1) with (sb + ln) by lia.
    replace (2147450880 + (sb - 2147450880)) with sb by lia.
    assert (U1 : bv_unsigned (Z_to_bv 64 sb) = sb) by (apply unsigned_lit; lia).
    assert (U2 : bv_unsigned (Z_to_bv 64 ln) = ln) by (apply unsigned_lit; lia).
    call (F_memset.memset_spec RNG).
    - rewrite U1, U2. exact SC.
    - exact MI.
    - (* back at + 0x1a4: the ODR word (a .bss byte), cleared; the count, the loop test *)
      steps_to (AddrAU.f___asan_unregister_globals + 0x27c).
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mz _) => rename mz into m2 end.
      (* mem_inv after the store: the whole window is writable (the image's shadow and the ODR bytes) *)
      assert (MI2 : mem_inv psegs m2).
      { eapply mem_inv_munchU; [exact MIo| exact MU|]. intros xw Hxw. apply (uw_rwU [(sb, sb + ln); (odr, odr + 1)] xw); [| exact Hxw].
        unfold uw_okA. constructor; [left; cbn [fst snd]; lia| constructor; [right; cbn [fst snd]; lia| constructor]]. }
      destruct (Z.eq_dec k 1) as [KE|KN].
      + subst k. steps_to (AddrAU.f___asan_unregister_globals + 0x3c0).
        apply evtF_done. unfold iter_postA.
        do 18 eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact WM| exact MI2].
      + xstep.
        apply evtF_done. unfold iter_postA.
        replace (k =? 1) with false by (symmetry; apply Z.eqb_neq; exact KN).
        do 18 eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact WM| exact MI2].
  Qed.

  (** a run of n descriptors with no ODR byte, from the loop head with k left: to the loop head with k - n left (or to
      + 0x3c0 when none is left); the shadow written, nothing else *)
  Definition run_postA (G k n : Z) (m : mem) : machine_state -> Prop :=
    fun ms' => exists (x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (m' : mem),
      ms' = MS (mkR x1 sp gp tp x5 x6 x7 x8 (Z_to_bv 64 AddrAU.d__ZN11__sanitizer21common_flags_dont_useE) x10 x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 2) s3 (Z_to_bv 64 (G + 64 * n)) s5 s6 (Z_to_bv 64 AddrAU.d__ZN14__interception11real_memsetE) s8 (Z_to_bv 64 AddrAU.d__ZN6__asan28asan_flags_dont_use_directlyE)
                    (Z_to_bv 64 AddrAU.d___asan_shadow_memory_dynamic_address) (Z_to_bv 64 (k - n)) x28 x29 x30 x31)
               F (Z_to_bv 64 (if k - n =? 0 then (AddrAU.f___asan_unregister_globals + 0x3c0) else (AddrAU.f___asan_unregister_globals + 0x1bc))) fc None m' (seg_rom psegs)
      /\ munch [(IMGSH_LO, IMGSH_HI)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'.

  Lemma unreg_run0A : forall gs (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem) (G k : Z),
    Forall desc0_okA gs -> udescsA m G gs ->
    Z.of_nat (length gs) <= k < 2 ^ 32 -> 1 <= k ->
    AddrAU.img_lo <= G -> G + 64 * Z.of_nat (length gs) <= AddrAU.d___odr_asan_gen_fa_n ->
    rw_cells psegs m AddrAU.d__ZN6__asanL11asan_initedE [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1)] -> rw_cells psegs m (AddrAU.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x18) [C4 (Z_to_bv 64 1)] ->
    rw_cells psegs m AddrAU.d___asan_shadow_memory_dynamic_address [C8 (Z_to_bv 64 0x7fff8000)] -> rw_cells psegs m AddrAU.d__ZN6__asanL17can_poison_memoryE [C1 (Z_to_bv 8 1)] ->
    rw_cells psegs m (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0x78) [C8 (Z_to_bv 64 UMAX)] ->
    rw_cells psegs m AddrAU.d__ZN14__interception11real_memcpyE [C8 (Z_to_bv 64 AddrAU.f_memcpy); C8 (Z_to_bv 64 AddrAU.f_memset)] ->
    Forall (row_wrA m) gs -> mem_inv psegs m ->
    rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> rng RNG IMGSH_LO (IMGSH_HI - IMGSH_LO) ->
    evtF psegs RNG (run_postA G k (Z.of_nat (length gs)) m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 AddrAU.d__ZN11__sanitizer21common_flags_dont_useE) a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 2) s3 (Z_to_bv 64 G) s5 s6 (Z_to_bv 64 AddrAU.d__ZN14__interception11real_memsetE) s8 (Z_to_bv 64 AddrAU.d__ZN6__asan28asan_flags_dont_use_directlyE)
               (Z_to_bv 64 AddrAU.d___asan_shadow_memory_dynamic_address) (Z_to_bv 64 k) t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAU.f___asan_unregister_globals + 0x1bc)) fc None m (seg_rom psegs)).
  Proof.
    induction gs as [|[[[beg size] szr] odr] gs IH];
      intros ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m G k OK UD KL K1 GL GE AI FL SD CP CF RM RW MI RIMG RSH.
    - (* no descriptor: already there *)
      apply evtF_done. unfold run_postA. cbn [length] in *. change (Z.of_nat 0) with 0 in *.
      exists ra, t0, t1, t2, s0, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, m.
      rewrite Z.mul_0_r, Z.add_0_r, Z.sub_0_r.
      replace (k =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
      split; [reflexivity|].
      split; [apply munch_refl|]. split; [apply wmono_refl| exact MI].
    - apply Forall_cons_iff in OK as [OK0 OKs]. unfold desc0_okA in OK0. destruct OK0 as (B1 & B2 & B3 & B4 & B5 & B6 & B7). subst odr.
      cbn [udescsA] in UD. destruct UD as [(j & D) UDs].
      apply Forall_cons_iff in RW as [RW0 RWs]. unfold row_wrA in RW0.
      cbn [length] in KL, GE |- *. rewrite Nat2Z.inj_succ in KL, GE |- *.
      remember (0x7fff8000 + beg / 8) as sb eqn:Esb. remember (szr / 8) as ln eqn:Eln.
      assert (BE : beg = 8 * (sb - 0x7fff8000)) by (subst sb; Z.div_mod_to_equations; lia).
      assert (SE : szr = 8 * ln) by (subst ln; Z.div_mod_to_equations; lia).
      assert (SB1 : IMGSH_LO <= sb) by (subst sb; Z.div_mod_to_equations; lia).
      assert (SB2 : sb + ln <= IMGSH_HI) by (subst sb ln; Z.div_mod_to_equations; lia).
      assert (LN0 : 0 < ln) by (subst ln; Z.div_mod_to_equations; lia).
      eapply evtF_cut.
      { exact (unreg_iter0A ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m G k beg szr sb ln size j
                 ltac:(lia) GL ltac:(lia) BE SE SB1 SB2 LN0 B6 D AI FL SD CP CF RM RW0 MI RIMG RSH). }
      intros ms' (y1 & y5 & y6 & y7 & y8 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & m' & -> & MU & WM & MI').
      assert (MUs : munch [(IMGSH_LO, IMGSH_HI)] m m').
      { eapply munch_weaken; [| exact MU]. unfold sub_fp. cbn [outside]. intros x (Hx & _). split; [lia| exact I]. }
      destruct gs as [|g gs'].
      + (* the last one *)
        apply evtF_done. unfold run_postA. cbn [length] in *. change (Z.succ (Z.of_nat 0)) with 1 in *.
        exists y1, y5, y6, y7, y8, y10, y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, m'.
        replace (G + 64 * 1) with (G + 64) by lia.
        replace (k - 1 =? 0) with (k =? 1) by (destruct (Z.eqb_spec k 1); destruct (Z.eqb_spec (k - 1) 0); lia).
        split; [reflexivity|]. split; [exact MUs|]. split; [exact WM| exact MI'].
      + (* more: k >= 2, back at the loop head; the rest by induction *)
        replace (k =? 1) with false by (symmetry; apply Z.eqb_neq; cbn [length] in KL; lia).
        assert (TR : forall A cs, rw_cells psegs m A cs -> 0 <= A -> A + Z.of_nat (cells_size cs) <= AddrAU.img_hi ->
                     rw_cells psegs m' A cs).
        { intros A cs H HA0 HA. eapply rw_cells_transport; [exact H| exact MU| exact WM|].
          cbn [disjoint_from]. split; [left; lia| exact I]. }
        eapply evtF_mono.
        { eapply (IH y1 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 m' (G + 64) (k - 1)).
          - exact OKs.
          - eapply udescsA_frame; [exact UDs| exact MU| exact WM| repeat constructor; cbn; lia| | lia].
            intros x Hx. cbn [outside]. split; [lia| exact I].
          - lia.
          - cbn [length] in KL. lia.
          - lia.
          - lia.
          - apply TR; [exact AI| lia| cbn [cells_size csize]; lia].
          - apply TR; [exact FL| lia| cbn [cells_size csize]; lia].
          - apply TR; [exact SD| lia| cbn [cells_size csize]; lia].
          - apply TR; [exact CP| lia| cbn [cells_size csize]; lia].
          - apply TR; [exact CF| lia| cbn [cells_size csize]; lia].
          - apply TR; [exact RM| lia| cbn [cells_size csize]; lia].
          - exact (rows_wr_mono _ m m' WM RWs).
          - exact MI'.
          - exact RIMG.
          - exact RSH. }
        intros ms'' (z1 & z5 & z6 & z7 & z8 & z10 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31 & m'' & -> & MU2 & WM2 & MI2).
        exists z1, z5, z6, z7, z8, z10, z11, z12, z13, z14, z15, z16, z17, z28, z29, z30, z31, m''.
        replace (G + 64 * Z.succ (Z.of_nat (length (g :: gs')))) with (G + 64 + 64 * Z.of_nat (length (g :: gs'))) by lia.
        replace (k - Z.succ (Z.of_nat (length (g :: gs')))) with (k - 1 - Z.of_nat (length (g :: gs'))) by lia.
        split; [reflexivity|]. split; [eapply munch_trans; [exact MUs| exact MU2]|]. split; [eapply wmono_trans; [exact WM| exact WM2]| exact MI2].
  Qed.
End Iter.

(** the runtime's .got slots the unregistering reads (RELRO, so the ROM's): common flags, asan flags,
    &__asan_shadow_memory_dynamic_address, kMidMemBeg / kMidMemEnd / kHighMemEnd, &REAL(memset)
    (r2: .got + 0x50 .. + 0x88, the 11-15 order) *)
Lemma unreg_gotA : forall (m : mem), DeflPremA.relro_noneA m ->
  ro_cells psegs m (addr! (AddrAU.sec_got_lo + 0x50))
    [C8 (Z_to_bv 64 AddrAU.d__ZN11__sanitizer21common_flags_dont_useE); C8 (Z_to_bv 64 AddrAU.d__ZN6__asan28asan_flags_dont_use_directlyE); C8 (Z_to_bv 64 AddrAU.d___asan_shadow_memory_dynamic_address); C8 (Z_to_bv 64 AddrAU.d__ZN6__asan10kMidMemBegE);
     C8 (Z_to_bv 64 AddrAU.d__ZN6__asan10kMidMemEndE); C8 (Z_to_bv 64 AddrAU.d__ZN6__asan11kHighMemEndE); C8 (Z_to_bv 64 AddrAU.d__ZN14__interception11real_memsetE)].
Proof.
  intros m HR. apply ExitA.ro_cells_relroA; [exact HR| | | |];
    first [vm_compute; reflexivity | vm_compute; exact I | vm_compute; congruence | cbn; repeat constructor].
Qed.

(** the .got slot of GetPageSize's cache (RELRO) *)
Lemma unreg_got30A : forall (m : mem), DeflPremA.relro_noneA m ->
  ro_cells psegs m (addr! (AddrAU.sec_got_lo + 0x40)) [C8 (Z_to_bv 64 AddrAU.d__ZN11__sanitizer14PageSizeCachedE)].
Proof.
  intros m HR. apply ExitA.ro_cells_relroA; [exact HR| | | |];
    first [vm_compute; reflexivity | vm_compute; exact I | vm_compute; congruence | cbn; repeat constructor].
Qed.

(** PoisonShadow(asan_globals, 171 * 64, 0): unpoison the descriptors' shadow [shadow_of __start_asan_globals, + 1368),
    by the tail call to REAL(memset) (r2: the 11-15 path; a LowMem range, value 0, below clear_shadow_mmap_threshold) *)
Definition poison_postA (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(bv_unsigned sp - 64, bv_unsigned sp); (addr! (shadow_of AddrAU.sec_asan_globals_lo), addr! (shadow_of AddrAU.sec_asan_globals_lo + 1368))] m m'
    /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp).

Section Poison. Context {rc : runConstT}.
  Lemma poison_metaA : forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 64 -> HIGHMEM_LO <= lo -> bv_unsigned sp <= 2 ^ 47 ->
    DeflPremA.relro_noneA m ->
    rw_cells psegs m AddrAU.d___asan_shadow_memory_dynamic_address [C8 (Z_to_bv 64 0x7fff8000)] ->
    rw_cells psegs m AddrAU.d__ZN14__interception11real_memcpyE [C8 (Z_to_bv 64 AddrAU.f_memcpy); C8 (Z_to_bv 64 AddrAU.f_memset)] ->
    rw_cells psegs m (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0x78) [C8 (Z_to_bv 64 UMAX)] ->
    wr_at psegs m (addr! (shadow_of AddrAU.sec_asan_globals_lo)) 1368 -> mem_inv psegs m ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    rng RNG IMGSH_LO (IMGSH_HI - IMGSH_LO) ->
    evtF psegs RNG (poison_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 AddrAU.sec_asan_globals_lo) (Z_to_bv 64 10944) (Z_to_bv 64 0) a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAU.f__ZN6__asan12PoisonShadowEmmh) fc None m (seg_rom psegs)).
  Proof.
    intros until lo. intros ST LO HL SPH HR SD RM CF WR MI FSTK FIMG FSH.
    pose proof (unreg_gotA m HR) as GOT.
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    unfold HIGHMEM_LO in HL.
    destruct (wr_at_cellsU m _ 1368 WR ltac:(lia) ltac:(lia)) as (junk & SC).
    pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp); (addr! (shadow_of AddrAU.sec_asan_globals_lo), addr! (shadow_of AddrAU.sec_asan_globals_lo + 1368))] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    zclosed (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0x78).
    xstep. carve_frame 64%nat ST.
    steps_to (AddrAU.f__ZN6__asan12PoisonShadowEmmh + 0x230).
    steps_to (AddrAU.f__ZN6__asan12PoisonShadowEmmh + 0x2ac).
    steps_to (AddrAU.f__ZN6__asan12PoisonShadowEmmh + 0x398).
    release_frame FR ST (bv_unsigned sp).
    xstep. xstep.
    (* REAL(memset)(shadow_of globals, 0, 1368), a tail call: memset returns to ra. The callee's window ends as
       literals, for the transports' lia *)
    repeat match goal with |- context [Z_to_bv 64 ?e] => tryif is_Zlit e then fail else zclosed e end.
    assert (U1 : bv_unsigned (Z_to_bv 64 (addr! (shadow_of AddrAU.sec_asan_globals_lo))) = addr! (shadow_of AddrAU.sec_asan_globals_lo))
      by (vm_compute; reflexivity).
    assert (U2 : bv_unsigned (Z_to_bv 64 1368) = 1368) by (vm_compute; reflexivity).
    call (F_memset.memset_spec RNG).
    - rewrite U1, U2. exact SC.
    - exact MI.
    - finish.
  Qed.
End Poison.

(** ** the whole call: UPRE_A, its addresses, the frame law, and unreg_stmtA UPRE_A *)
(** r2's 171 descriptors (                      +                  over the r2 ASan ELF's asan_globals section, every
    address an AddrA name; the same rows as GlobShzA.ASAN_GLOBALS_A), cut at the four with an ODR indicator (rows 136,
    137, 161, 162: _dist_code, _length_code, z_errmsg, fa_n; 11-15: 137, 138, 162, 163 of 172) *)
(** rows 0 .. 135 (136), no ODR indicator *)
Definition UDESCS_A_R0 : list (Z * Z * Z * Z) :=
  [(AddrAU.d_dsl____str__1, 85, 128, UMAX); (AddrAU.d_dsl____str__2, 5, 32, UMAX); (AddrAU.d_dsl____str__3, 25, 64, UMAX); (AddrAU.d_dsl____str__4, 13, 32, UMAX);
   (AddrAU.d_dsl____str__5, 26, 64, UMAX); (AddrAU.d_dsl____str__6, 43, 96, UMAX); (AddrAU.d_dsl____str__7, 5, 32, UMAX); (AddrAU.d_dsl____str__8, 5, 32, UMAX);
   (AddrAU.d_dsl____str__9, 25, 64, UMAX); (AddrAU.d_dsl____str__10, 34, 96, UMAX); (AddrAU.d_dsl____str__11, 41, 96, UMAX); (AddrAU.d_dsl____str__12, 24, 64, UMAX);
   (AddrAU.d_dsl____str__13, 34, 96, UMAX); (AddrAU.d_dsl____str__14, 31, 64, UMAX); (AddrAU.d_dsl____str__15, 24, 64, UMAX); (AddrAU.d_dsl____str__16, 32, 64, UMAX);
   (AddrAU.d_dsl____str__17, 39, 96, UMAX); (AddrAU.d_dsl____str__18, 24, 64, UMAX); (AddrAU.d___str__19, 32, 64, UMAX); (AddrAU.d___str__20, 39, 96, UMAX);
   (AddrAU.d___str__21, 23, 64, UMAX); (AddrAU.d___str__22, 31, 64, UMAX); (AddrAU.d___str__23, 30, 64, UMAX); (AddrAU.d___str__24, 50, 96, UMAX);
   (AddrAU.d___str__25, 45, 96, UMAX); (AddrAU.d___str__26, 66, 128, UMAX); (AddrAU.d___str__27, 7, 32, UMAX); (AddrAU.d___str__28, 1, 32, UMAX);
   (AddrAU.d___str__29, 25, 64, UMAX); (AddrAU.d___str__30, 34, 96, UMAX); (AddrAU.d___str__31, 28, 64, UMAX); (AddrAU.d___str__32, 71, 128, UMAX);
   (AddrAU.d___str__33, 28, 64, UMAX); (AddrAU.d___str__34, 40, 96, UMAX); (AddrAU.d___str__36, 40, 96, UMAX); (AddrAU.d___str__37, 29, 64, UMAX);
   (AddrAU.d___str__38, 10, 32, UMAX); (AddrAU.d___str__39, 24, 64, UMAX); (AddrAU.d___str__40, 6, 32, UMAX); (AddrAU.d___str__41, 18, 64, UMAX);
   (AddrAU.d___str__42, 41, 96, UMAX); (AddrAU.d___str__43, 4, 32, UMAX); (AddrAU.d___str__44, 49, 96, UMAX); (AddrAU.d___str__45, 47, 96, UMAX);
   (AddrAU.d___str__46, 36, 96, UMAX); (AddrAU.d___str__47, 37, 96, UMAX); (AddrAU.d___str__48, 24, 64, UMAX); (AddrAU.d___str__49, 7, 32, UMAX);
   (AddrAU.d___str__50, 62, 96, UMAX); (AddrAU.d___str__51, 49, 96, UMAX); (AddrAU.d_dsl_step__flushes, 28, 64, UMAX); (AddrAU.d___str__52, 55, 96, UMAX);
   (AddrAU.d___str__53, 68, 128, UMAX); (AddrAU.d___str__54, 16, 32, UMAX); (AddrAU.d___str__55, 29, 64, UMAX); (AddrAU.d___str__56, 30, 64, UMAX);
   (AddrAU.d___str__57, 32, 64, UMAX); (AddrAU.d___str__58, 25, 64, UMAX); (AddrAU.d___str__59, 24, 64, UMAX); (AddrAU.d___str__60, 48, 96, UMAX);
   (AddrAU.d___str__61, 32, 64, UMAX); (AddrAU.d_dsl_step__flushes__62, 20, 64, UMAX); (AddrAU.d___str__63, 55, 96, UMAX); (AddrAU.d___str__64, 4, 32, UMAX);
   (AddrAU.d___str__65, 20, 64, UMAX); (AddrAU.d___str__66, 40, 96, UMAX); (AddrAU.d___str__67, 16, 32, UMAX); (AddrAU.d___str__68, 27, 64, UMAX);
   (AddrAU.d___str__69, 43, 96, UMAX); (AddrAU.d___str__70, 43, 96, UMAX); (AddrAU.d___str__71, 24, 64, UMAX); (AddrAU.d___str__72, 4, 32, UMAX);
   (AddrAU.d___str__73, 4, 32, UMAX); (AddrAU.d___str__74, 55, 96, UMAX); (AddrAU.d___str__75, 46, 96, UMAX); (AddrAU.d___str__76, 63, 96, UMAX);
   (AddrAU.d___str__77, 58, 96, UMAX); (AddrAU.d___str__78, 5, 32, UMAX); (AddrAU.d___str__79, 4, 32, UMAX); (AddrAU.d___str__80, 26, 64, UMAX);
   (AddrAU.d___str__81, 6, 32, UMAX); (AddrAU.d___str__82, 12, 32, UMAX); (AddrAU.d___str__83, 41, 96, UMAX); (AddrAU.d___str__94, 9, 32, UMAX);
   (AddrAU.d___str__104, 9, 32, UMAX); (AddrAU.d___str__113, 41, 96, UMAX); (AddrAU.d___str__114, 22, 64, UMAX); (AddrAU.d___str__115, 59, 96, UMAX);
   (AddrAU.d___str__116, 12, 32, UMAX); (AddrAU.d___str__117, 11, 32, UMAX); (AddrAU.d___str__118, 11, 32, UMAX); (AddrAU.d_switch__table__target_run, 28, 64, UMAX);
   (AddrAU.d_compress____str, 4, 32, UMAX); (AddrAU.d_crc_table, 1024, 1280, UMAX); (AddrAU.d_crc_braid_table, 4096, 5120, UMAX); (AddrAU.d_x2n_table, 128, 160, UMAX);
   (AddrAU.d_inflate__order, 38, 96, UMAX); (AddrAU.d_inflate____str__1, 23, 64, UMAX); (AddrAU.d_inflate____str__2, 27, 64, UMAX); (AddrAU.d_inflate____str__3, 20, 64, UMAX);
   (AddrAU.d_inflate____str__4, 25, 64, UMAX); (AddrAU.d_inflate____str__5, 20, 64, UMAX); (AddrAU.d_inflate____str__6, 19, 64, UMAX); (AddrAU.d_inflate____str__7, 29, 64, UMAX);
   (AddrAU.d_inflate____str__8, 36, 96, UMAX); (AddrAU.d_inflate____str__9, 25, 64, UMAX); (AddrAU.d_inflate____str__10, 26, 64, UMAX); (AddrAU.d_inflate____str__11, 37, 96, UMAX);
   (AddrAU.d_inflate____str__12, 28, 64, UMAX); (AddrAU.d_inflate____str__13, 22, 64, UMAX); (AddrAU.d_inflate____str__14, 28, 64, UMAX); (AddrAU.d_inflate____str__15, 22, 64, UMAX);
   (AddrAU.d_inflate____str__16, 30, 64, UMAX); (AddrAU.d_inflate____str__17, 21, 64, UMAX); (AddrAU.d_inflate____str__18, 23, 64, UMAX); (AddrAU.d_inflateBack__order, 38, 96, UMAX);
   (AddrAU.d_infback____str__1, 19, 64, UMAX); (AddrAU.d_infback____str__2, 29, 64, UMAX); (AddrAU.d_infback____str__3, 36, 96, UMAX); (AddrAU.d_infback____str__4, 25, 64, UMAX);
   (AddrAU.d_infback____str__5, 26, 64, UMAX); (AddrAU.d_infback____str__6, 37, 96, UMAX); (AddrAU.d_infback____str__7, 28, 64, UMAX); (AddrAU.d_infback____str__8, 22, 64, UMAX);
   (AddrAU.d_infback____str__9, 28, 64, UMAX); (AddrAU.d_infback____str__10, 22, 64, UMAX); (AddrAU.d_infback____str__11, 30, 64, UMAX); (AddrAU.d_inflate_table__lbase, 62, 96, UMAX);
   (AddrAU.d_inflate_table__lext, 62, 96, UMAX); (AddrAU.d_inflate_table__dbase, 64, 96, UMAX); (AddrAU.d_inflate_table__dext, 64, 96, UMAX); (AddrAU.d_lenfix, 2048, 2560, UMAX);
   (AddrAU.d_distfix, 128, 160, UMAX); (AddrAU.d_inffast____str, 30, 64, UMAX); (AddrAU.d_inffast____str__1, 22, 64, UMAX); (AddrAU.d_inffast____str__2, 28, 64, UMAX)].
(** row 136, with an ODR indicator *)
Definition UDESCS_A_O136 : list (Z * Z * Z * Z) :=
  [(AddrAU.d__dist_code, 512, 640, AddrAU.d___odr_asan_gen__dist_code)].
(** row 137, with an ODR indicator *)
Definition UDESCS_A_O137 : list (Z * Z * Z * Z) :=
  [(AddrAU.d__length_code, 256, 320, AddrAU.d___odr_asan_gen__length_code)].
(** rows 138 .. 160 (23), no ODR indicator *)
Definition UDESCS_A_R138 : list (Z * Z * Z * Z) :=
  [(AddrAU.d_static_ltree, 1152, 1440, UMAX); (AddrAU.d_static_dtree, 120, 160, UMAX); (AddrAU.d_extra_lbits, 116, 160, UMAX); (AddrAU.d_extra_dbits, 120, 160, UMAX);
   (AddrAU.d_extra_blbits, 76, 128, UMAX); (AddrAU.d_bl_order, 19, 64, UMAX); (AddrAU.d_base_length, 116, 160, UMAX); (AddrAU.d_base_dist, 120, 160, UMAX);
   (AddrAU.d_uncompr____str, 4, 32, UMAX); (AddrAU.d_zutil____str, 16, 32, UMAX); (AddrAU.d_zutil____str__1, 11, 32, UMAX); (AddrAU.d_zutil____str__2, 1, 32, UMAX);
   (AddrAU.d_zutil____str__3, 11, 32, UMAX); (AddrAU.d_zutil____str__4, 13, 32, UMAX); (AddrAU.d_zutil____str__5, 11, 32, UMAX); (AddrAU.d_zutil____str__6, 20, 64, UMAX);
   (AddrAU.d_zutil____str__7, 13, 32, UMAX); (AddrAU.d_zutil____str__8, 21, 64, UMAX); (AddrAU.d_zutil____str__9, 4, 32, UMAX); (AddrAU.d_configuration_table, 160, 192, UMAX);
   (AddrAU.d_static_l_desc, 32, 64, UMAX); (AddrAU.d_static_d_desc, 32, 64, UMAX); (AddrAU.d_static_bl_desc, 32, 64, UMAX)].
(** row 161, with an ODR indicator *)
Definition UDESCS_A_O161 : list (Z * Z * Z * Z) :=
  [(AddrAU.d_z_errmsg, 80, 128, AddrAU.d___odr_asan_gen_z_errmsg)].
(** row 162, with an ODR indicator *)
Definition UDESCS_A_O162 : list (Z * Z * Z * Z) :=
  [(AddrAU.d_fa_n, 4, 32, AddrAU.d___odr_asan_gen_fa_n)].
(** rows 163 .. 170 (8), no ODR indicator *)
Definition UDESCS_A_R163 : list (Z * Z * Z * Z) :=
  [(AddrAU.d_dsl_alloc_armed, 1, 32, UMAX); (AddrAU.d_ser_win, 32768, 40960, UMAX); (AddrAU.d_fa_ready, 1, 32, UMAX); (AddrAU.d_ihdr, 48, 96, UMAX);
   (AddrAU.d_sc_in, 8, 32, UMAX); (AddrAU.d_sc_out, 8, 32, UMAX); (AddrAU.d_sc_dict, 8, 32, UMAX); (AddrAU.d_sc_win, 8, 32, UMAX)].
Definition UDESCS_A : list (Z * Z * Z * Z) :=
  UDESCS_A_R0 ++ UDESCS_A_O136 ++ UDESCS_A_O137 ++ UDESCS_A_R138 ++ UDESCS_A_O161 ++ UDESCS_A_O162 ++ UDESCS_A_R163.

Lemma UDESCS_A_len : length UDESCS_A = 171%nat.
Proof. reflexivity. Qed.
Lemma UD_R0_len : length UDESCS_A_R0 = 136%nat.
Proof. reflexivity. Qed.
Lemma UD_R138_len : length UDESCS_A_R138 = 23%nat.
Proof. reflexivity. Qed.
Lemma UD_R163_len : length UDESCS_A_R163 = 8%nat.
Proof. reflexivity. Qed.

(** what __asan_unregister_globals(asan_globals, 171) reads and writes besides its stack, RELRO and ABase.artcells:
    flags()->report_globals = 1, mu_for_globals unlocked, the 171 descriptors, the four ODR indicator bytes, and the
    shadow of the two aci ranges the other globals sit in and of the descriptors writable (GlobShzA r2's glob_windowsA,
    the same three terms) *)
Definition UPRE_A (m : mem) : Prop :=
  rw_cells psegs m (AddrAU.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x18) [C4 (Z_to_bv 64 1)]
  /\ rw_cells psegs m AddrAU.d__ZN6__asanL14mu_for_globalsE [C8 (Z_to_bv 64 0)]
  /\ udescsA m AddrAU.sec_asan_globals_lo UDESCS_A
  /\ (exists o, rw_cells psegs m AddrAU.d___odr_asan_gen_fa_n [C1 o]) /\ (exists o, rw_cells psegs m AddrAU.d___odr_asan_gen__dist_code [C1 o])
  /\ (exists o, rw_cells psegs m AddrAU.d___odr_asan_gen__length_code [C1 o]) /\ (exists o, rw_cells psegs m AddrAU.d___odr_asan_gen_z_errmsg [C1 o])
  /\ Mem.wr_at psegs m (ShadowA.shadow_of AddrAU.img_lo) 0x5000
  /\ Mem.wr_at psegs m (ShadowA.shadow_of (AddrAU.d_read_stage + 0xfff0)) 0x1430
  /\ Mem.wr_at psegs m (ShadowA.shadow_of AddrAU.sec_asan_globals_lo) 1368.

(** the bytes UPRE_A covers *)
Definition UADDR_A (a : Z) : Prop :=
  ((AddrAU.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x18) <= a < (AddrAU.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x1c))
  \/ (AddrAU.d__ZN6__asanL14mu_for_globalsE <= a < (AddrAU.d__ZN6__asanL14mu_for_globalsE + 0x8))
  \/ (AddrAU.sec_asan_globals_lo <= a < AddrAU.sec_asan_globals_hi) \/ (AddrAU.d___odr_asan_gen_fa_n <= a < AddrAU.d_tramp_ext)
  \/ (ShadowA.shadow_of AddrAU.img_lo <= a < ShadowA.shadow_of AddrAU.img_lo + 0x5000)
  \/ (ShadowA.shadow_of (AddrAU.d_read_stage + 0xfff0) <= a < ShadowA.shadow_of (AddrAU.d_read_stage + 0xfff0) + 0x1430)
  \/ (ShadowA.shadow_of AddrAU.sec_asan_globals_lo <= a < ShadowA.shadow_of AddrAU.sec_asan_globals_lo + 1368).

(** ExitA's UADDR_ok (the image, or its shadow; apart from exit_lock, the atexit head and __finalized) *)
Lemma UADDR_A_ok : forall a, UADDR_A a ->
  (AddrAU.img_lo <= a < AddrAU.img_hi \/ ExitA.IMGSH_LO <= a < ExitA.IMGSH_HI)
  /\ ~ (ExitA.EX_LOCK <= a < ExitA.EX_LOCK + 4) /\ ~ (ExitA.EX_ATX <= a < ExitA.EX_ATX + 24)
  /\ ~ (ExitA.EX_FIN <= a < ExitA.EX_FIN + 1).
Proof.
  intros a H. unfold UADDR_A in H.
  zclosed (ShadowA.shadow_of AddrAU.img_lo). zclosed (ShadowA.shadow_of (AddrAU.d_read_stage + 0xfff0)).
  zclosed (ShadowA.shadow_of AddrAU.sec_asan_globals_lo).
  lia.
Qed.

Lemma UPRE_A_frame : forall (m m' : mem), UPRE_A m -> DrvAgree.magree psegs UADDR_A m m' -> UPRE_A m'.
Proof.
  intros m m' (H1 & H2 & D & (o1 & O1) & (o2 & O2) & (o3 & O3) & (o4 & O4) & W1 & W2 & W3) AG.
  assert (TR : forall A cs, rw_cells psegs m A cs -> (forall a, A <= a < A + Z.of_nat (cells_size cs) -> UADDR_A a) ->
                            rw_cells psegs m' A cs)
    by (intros A cs H HA; exact (DrvAgree.rw_cells_magree psegs _ _ _ _ _ AG H HA)).
  assert (TW : forall A n, Mem.wr_at psegs m A n -> (forall a, A <= a < A + n -> UADDR_A a) -> Mem.wr_at psegs m' A n)
    by (intros A n H HA; exact (DrvAgree.wr_at_magree psegs _ _ _ _ _ AG H HA)).
  unfold UPRE_A.
  split; [apply TR; [exact H1| intros a Ha; cbn [cells_size csize Nat.add] in Ha; unfold UADDR_A; lia]|].
  split; [apply TR; [exact H2| intros a Ha; cbn [cells_size csize Nat.add] in Ha; unfold UADDR_A; lia]|].
  split; [eapply udescsA_magree; [exact D| exact AG|]; rewrite UDESCS_A_len; intros a Ha; unfold UADDR_A; lia|].
  split; [exists o1; apply TR; [exact O1| intros a Ha; cbn [cells_size csize Nat.add] in Ha; unfold UADDR_A; lia]|].
  split; [exists o2; apply TR; [exact O2| intros a Ha; cbn [cells_size csize Nat.add] in Ha; unfold UADDR_A; lia]|].
  split; [exists o3; apply TR; [exact O3| intros a Ha; cbn [cells_size csize Nat.add] in Ha; unfold UADDR_A; lia]|].
  split; [exists o4; apply TR; [exact O4| intros a Ha; cbn [cells_size csize Nat.add] in Ha; unfold UADDR_A; lia]|].
  split; [apply TW; [exact W1| intros a Ha; unfold UADDR_A; lia]|].
  split; [apply TW; [exact W2| intros a Ha; unfold UADDR_A; lia]|].
  apply TW; [exact W3| intros a Ha; unfold UADDR_A; lia].
Qed.

(** the .got slot of GetPageSize's cache: unused on the path taken (11-15 kept it; r2 artcells has it too) *)
(** the read-only word the unlock loads (a mask; unused on the unlock path taken): .rodata + 0xf0 in r2 *)
Lemma unreg_rodataA : forall (m : mem), mem_inv psegs m ->
  ro_cells psegs m (addr! (AddrAU.sec_rodata_lo + 0xf0))
    [CB 8 [Z_to_bv 8 0xff; Z_to_bv 8 0xff; Z_to_bv 8 0x0f; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0xff; Z_to_bv 8 0xff; Z_to_bv 8 0xaf]].
Proof.
  intros m MI.
  apply (ro_cells_image psegs m (addr! (AddrAU.sec_rodata_lo + 0xf0))
           [Z_to_bv 8 0xff; Z_to_bv 8 0xff; Z_to_bv 8 0x0f; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0xff; Z_to_bv 8 0xff; Z_to_bv 8 0xaf] MI);
    [vm_compute; reflexivity| lia| cbn [length Z.of_nat]; lia].
Qed.

(** r2: every row's shadow window inside one of three writable windows, by one boolean check *)
Definition row_inb (lo n : Z) (g : Z * Z * Z * Z) : bool :=
  let '(beg, size, szr, odr) := g in (lo <=? 0x7fff8000 + beg / 8) && (0x7fff8000 + beg / 8 + szr / 8 <=? lo + n).
Lemma rows_wr_of_b : forall (m : mem) gs l1 n1 l2 n2 l3 n3,
  wr_at psegs m l1 n1 -> wr_at psegs m l2 n2 -> wr_at psegs m l3 n3 ->
  forallb (fun g => row_inb l1 n1 g || row_inb l2 n2 g || row_inb l3 n3 g) gs = true ->
  Forall (row_wrA m) gs.
Proof.
  intros m gs l1 n1 l2 n2 l3 n3 H1 H2 H3 B. rewrite forallb_forall in B. rewrite Forall_forall.
  intros [[[beg size] szr] odr] I. specialize (B _ I). cbn [row_wrA]. unfold row_inb in B.
  apply orb_true_iff in B as [B|B]; [apply orb_true_iff in B as [B|B]|];
    apply andb_true_iff in B as [Ba Bb]; apply Z.leb_le in Ba, Bb.
  - eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.wr_at_sub psegs m l1 n1); [exact H1| exact Ba| exact Bb].
  - eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.wr_at_sub psegs m l2 n2); [exact H2| exact Ba| exact Bb].
  - eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.wr_at_sub psegs m l3 n3); [exact H3| exact Ba| exact Bb].
Qed.

(** __asan_unregister_globals' frame of 176 bytes as 22 FRESH 8-byte pieces (      stores into one carved CB grow nested
    firstn terms; ud38: the prologue's Qed 2.2 s u) *)
Lemma carve176U : forall (m : mem) lo hi, stk psegs m lo hi -> lo <= hi - 176 ->
  stk psegs m lo (hi + -176) /\
  exists b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 : list byte,
    rw_cells psegs m (hi + -176)
      [CB 8 b0; CB 8 b1; CB 8 b2; CB 8 b3; CB 8 b4; CB 8 b5; CB 8 b6; CB 8 b7; CB 8 b8; CB 8 b9; CB 8 b10;
       CB 8 b11; CB 8 b12; CB 8 b13; CB 8 b14; CB 8 b15; CB 8 b16; CB 8 b17; CB 8 b18; CB 8 b19; CB 8 b20; CB 8 b21].
Proof.
  intros m lo hi ST H. destruct (stk_carve psegs m lo hi 176 ST ltac:(lia)) as [ST' [junk FR]].
  replace (hi - Z.of_nat 176) with (hi + -176) in ST', FR by lia.
  split; [exact ST'|].
  pose proof (rw_cells_split_CB psegs m (hi + -176) [] 176 junk [] (repeat 8%nat 22) FR eq_refl) as S.
  cbn [app mk_CB_cells repeat] in S.
  do 22 eexists. exact S.
Qed.

(** ExitA's local closers (its Section's), for the calls below *)
Ltac relro_nowU HR MU := eapply ExitA.relro_keepA; [exact HR| exact MU| intros i Hi;
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_LO,
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_HI in Hi; cbn [outside]; repeat split; try exact I; lia].
Ltac closersU HR MU := try solve [assumption | reflexivity | lia | unfold HIGHMEM_LO; lia
  | lazymatch goal with |- @eq _ _ _ => vm_compute; reflexivity end
  | lazymatch goal with |- DeflPremA.relro_noneA _ => relro_nowU HR MU end].
Ltac at_callU := match goal with |- evtF _ _ _ _ => idtac | |- ?G => fail 100 "UNSOLVED-PREMISE" G end.
Ltac st_againU ST := try clear ST; lazymatch goal with H : stk psegs _ _ _ |- _ => rename H into ST end.
(** StepF's call with the callee given by a tactic (for `eapply .. with (x := ..)` bindings) *)
Ltac callw tac :=
  lazymatch goal with
  | |- evtF ?segs _ _ (MS _ _ _ _ _ ?m _) =>
      eapply evtF_cut; [ tac | post_call segs m ];
      try (lazymatch goal with |- rng _ _ _ => solve_rng end)
  end.

Section Top. Context {rc : runConstT}.
  (** closers for the loop calls' premises: the descriptor runs and rows' windows from the entry memory (by the master
      MU / WM), the windows of one row, the ODR byte cells, the runtime cells *)
  Ltac gnormU H := lazymatch type of H with udescsA _ ?g _ => zclosed g end.
  Ltac zlitsU := repeat match goal with |- context [Z_to_bv 64 ?e] => tryif is_Zlit e then fail else zclosed e end.
  Ltac grpU MU WM HR W1 W2 W4 :=
    first [ solve [apply desc0_ok_of_b; vm_compute; reflexivity]
          | solve [eapply udescsA_frame; [eassumption| exact MU| exact WM
                   | repeat (apply Forall_cons; [cbn [fst snd]; lia|]); apply Forall_nil
                   | let xq := fresh "xq" in let Hxq := fresh "Hxq" in
                     intros xq Hxq; rewrite ?UDESCS_A_len, ?UD_R0_len, ?UD_R138_len, ?UD_R163_len in Hxq; cbn [outside];
                     repeat split; try exact I; lia
                   | lia]]
          | solve [eapply rows_wr_mono; [exact WM| eassumption]]
          | lazymatch goal with |- rw_cells _ _ _ _ => solve [eassumption] end
          | solve [rewrite ?UD_R0_len, ?UD_R138_len, ?UD_R163_len; lia]
          | solve [first [ eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.wr_at_sub psegs _ _ _ _ _ W1); lia
                         | eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.wr_at_sub psegs _ _ _ _ _ W2); lia
                         | eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.wr_at_sub psegs _ _ _ _ _ W4); lia ]]
          | solve [eapply wr_at_transport; [| exact WM];
                   first [ eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.wr_at_sub psegs _ _ _ _ _ W1); lia
                         | eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.wr_at_sub psegs _ _ _ _ _ W2); lia
                         | eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.wr_at_sub psegs _ _ _ _ _ W4); lia ]]
          | solve [eapply wr_at_transport; [eassumption| exact WM]]
          | closersU HR MU ].

  (** after the loop, + 0x3c0: the count 0, s4 past the table; the loop's writes: the image's shadow and the ODR bytes *)
  Definition loop_postA (sp gp tp s3 s5 s6 s8 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
    fun ms' => exists (x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (m' : mem),
      ms' = MS (mkR x1 sp gp tp x5 x6 x7 x8 (Z_to_bv 64 AddrAU.d__ZN11__sanitizer21common_flags_dont_useE) x10 x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 2) s3 (Z_to_bv 64 AddrAU.sec_asan_globals_hi) s5 s6 (Z_to_bv 64 AddrAU.d__ZN14__interception11real_memsetE) s8 (Z_to_bv 64 AddrAU.d__ZN6__asan28asan_flags_dont_use_directlyE)
                    (Z_to_bv 64 AddrAU.d___asan_shadow_memory_dynamic_address) (Z_to_bv 64 0) x28 x29 x30 x31)
               F (Z_to_bv 64 (AddrAU.f___asan_unregister_globals + 0x3c0)) fc None m' (seg_rom psegs)
      /\ munch [(IMGSH_LO, IMGSH_HI); (AddrAU.d___odr_asan_gen_fa_n, AddrAU.d_tramp_ext)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'.

  (** the loop over the 171 descriptors from the loop head, in seven groups (      its own lemma, so that neither Qed
      checks the whole walk; ud34: one Qed of 3.1 s u). RETARGET (AU,             ): the premise on the RELRO globals'
      shadow block is addr! (shadow_of seg2_lo), 1024 bytes, the AU ABase.artcells' last conjunct (r2 ASan: shadow_of
      of configuration_table - 92 * 8; on AU configuration_table is at seg2_lo + 0xd80) *)
  Lemma unreg_loopA : forall RNG (sp gp tp s3 s5 s6 s8 : word) (F : bvmap 5 word) (fc : bv 32)
      (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem) (o1 o2 o3 o4 : byte),
    udescsA m AddrAU.sec_asan_globals_lo UDESCS_A ->
    rw_cells psegs m AddrAU.d___odr_asan_gen_fa_n [C1 o1] -> rw_cells psegs m AddrAU.d___odr_asan_gen__dist_code [C1 o2] ->
    rw_cells psegs m AddrAU.d___odr_asan_gen__length_code [C1 o3] -> rw_cells psegs m AddrAU.d___odr_asan_gen_z_errmsg [C1 o4] ->
    rw_cells psegs m AddrAU.d__ZN6__asanL11asan_initedE [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1)] -> rw_cells psegs m (AddrAU.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x18) [C4 (Z_to_bv 64 1)] ->
    rw_cells psegs m AddrAU.d___asan_shadow_memory_dynamic_address [C8 (Z_to_bv 64 0x7fff8000)] -> rw_cells psegs m AddrAU.d__ZN6__asanL17can_poison_memoryE [C1 (Z_to_bv 8 1)] ->
    rw_cells psegs m (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0x78) [C8 (Z_to_bv 64 UMAX)] ->
    rw_cells psegs m AddrAU.d__ZN14__interception11real_memcpyE [C8 (Z_to_bv 64 AddrAU.f_memcpy); C8 (Z_to_bv 64 AddrAU.f_memset)] ->
    wr_at psegs m (addr! (ShadowA.shadow_of AddrAU.img_lo)) 0x5000 -> wr_at psegs m (addr! (ShadowA.shadow_of (AddrAU.d_read_stage + 0xfff0))) 0x1430 ->
    wr_at psegs m (addr! (ShadowA.shadow_of AddrAU.seg2_lo)) 1024 -> mem_inv psegs m ->
    rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> rng RNG IMGSH_LO (IMGSH_HI - IMGSH_LO) ->
    evtF psegs RNG (loop_postA sp gp tp s3 s5 s6 s8 F fc m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 AddrAU.d__ZN11__sanitizer21common_flags_dont_useE) a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 2) s3 (Z_to_bv 64 AddrAU.sec_asan_globals_lo) s5 s6 (Z_to_bv 64 AddrAU.d__ZN14__interception11real_memsetE) s8 (Z_to_bv 64 AddrAU.d__ZN6__asan28asan_flags_dont_use_directlyE)
               (Z_to_bv 64 AddrAU.d___asan_shadow_memory_dynamic_address) (Z_to_bv 64 171) t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAU.f___asan_unregister_globals + 0x1bc)) fc None m (seg_rom psegs)).
  Proof.
    intros RNG sp gp tp s3 s5 s6 s8 F fc ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m o1 o2 o3 o4
      UD O1 O2 O3 O4 AI FL SD CP CF78 RMC W1 W2 W4 MI FIMG FSH.
    (* the descriptor table in its seven groups, each at its literal address; the four ODR rows as cells *)
    unfold UDESCS_A in UD.
    apply udescsA_app in UD as [UR0 UD]. apply udescsA_app in UD as [U136 UD]. apply udescsA_app in UD as [U137 UD].
    apply udescsA_app in UD as [UR138 UD]. apply udescsA_app in UD as [U161 UD]. apply udescsA_app in UD as [U162 UR163].
    gnormU UR0. gnormU U136. gnormU U137. gnormU UR138. gnormU U161. gnormU U162. gnormU UR163.
    unfold UDESCS_A_O136 in U136. unfold UDESCS_A_O137 in U137. unfold UDESCS_A_O161 in U161. unfold UDESCS_A_O162 in U162.
    cbn [udescsA] in U136, U137, U161, U162.
    destruct U136 as [(j136 & D136) _]. destruct U137 as [(j137 & D137) _].
    destruct U161 as [(j161 & D161) _]. destruct U162 as [(j162 & D162) _].
    (* every plain row's own shadow window, at the entry memory *)
    assert (RW0 : Forall (row_wrA m) UDESCS_A_R0) by (eapply rows_wr_of_b; [exact W1| exact W2| exact W4| vm_compute; reflexivity]).
    assert (RW138 : Forall (row_wrA m) UDESCS_A_R138) by (eapply rows_wr_of_b; [exact W1| exact W2| exact W4| vm_compute; reflexivity]).
    assert (RW163 : Forall (row_wrA m) UDESCS_A_R163) by (eapply rows_wr_of_b; [exact W1| exact W2| exact W4| vm_compute; reflexivity]).
    pose proof (munch_refl [(IMGSH_LO, IMGSH_HI); (AddrAU.d___odr_asan_gen_fa_n, AddrAU.d_tramp_ext)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    zclosed (AddrAU.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x18).
    zclosed (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0x78).
    call (unreg_run0A _ _ _ _ _ _ _ _ _ _ UDESCS_A_R0). all: grpU MU WM MU W1 W2 W4. 1: at_callU. zlitsU.
    callw ltac:(eapply unreg_iter1A with (G := addr! (AddrAU.sec_asan_globals_lo + 64 * 136)) (k := 35)
                  (beg := AddrAU.d__dist_code) (szr := 640) (sb := addr! (ShadowA.shadow_of AddrAU.d__dist_code)) (ln := 80)
                  (size := 512) (odr := AddrAU.d___odr_asan_gen__dist_code) (j := j136) (ob := o2)).
    all: grpU MU WM MU W1 W2 W4. 1: at_callU. zlitsU.
    callw ltac:(eapply unreg_iter1A with (G := addr! (AddrAU.sec_asan_globals_lo + 64 * 137)) (k := 34)
                  (beg := AddrAU.d__length_code) (szr := 320) (sb := addr! (ShadowA.shadow_of AddrAU.d__length_code)) (ln := 40)
                  (size := 256) (odr := AddrAU.d___odr_asan_gen__length_code) (j := j137) (ob := o3)).
    all: grpU MU WM MU W1 W2 W4. 1: at_callU. zlitsU.
    (* the next run's descriptors at this memory, step by step *)
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      assert (UR138c : udescsA mc (addr! (AddrAU.sec_asan_globals_lo + 64 * 138)) UDESCS_A_R138) end.
    { eapply udescsA_frame. exact UR138. exact MU. exact WM.
      repeat (apply Forall_cons; [cbn [fst snd]; lia|]). apply Forall_nil.
      intros xq Hxq. rewrite UD_R138_len in Hxq. cbn [outside]. repeat split; try exact I; lia.
      lia. }
    call (unreg_run0A _ _ _ _ _ _ _ _ _ _ UDESCS_A_R138). all: grpU MU WM MU W1 W2 W4. 1: at_callU. zlitsU.
    callw ltac:(eapply unreg_iter1A with (G := addr! (AddrAU.sec_asan_globals_lo + 64 * 161)) (k := 10)
                  (beg := AddrAU.d_z_errmsg) (szr := 128) (sb := addr! (ShadowA.shadow_of AddrAU.d_z_errmsg)) (ln := 16)
                  (size := 80) (odr := AddrAU.d___odr_asan_gen_z_errmsg) (j := j161) (ob := o4)).
    all: grpU MU WM MU W1 W2 W4. 1: at_callU. zlitsU.
    callw ltac:(eapply unreg_iter1A with (G := addr! (AddrAU.sec_asan_globals_lo + 64 * 162)) (k := 9)
                  (beg := AddrAU.d_fa_n) (szr := 32) (sb := addr! (ShadowA.shadow_of AddrAU.d_fa_n)) (ln := 4)
                  (size := 4) (odr := AddrAU.d___odr_asan_gen_fa_n) (j := j162) (ob := o1)).
    all: grpU MU WM MU W1 W2 W4. 1: at_callU. zlitsU.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      assert (UR163c : udescsA mc (addr! (AddrAU.sec_asan_globals_lo + 64 * 163)) UDESCS_A_R163) end.
    { eapply udescsA_frame. exact UR163. exact MU. exact WM.
      repeat (apply Forall_cons; [cbn [fst snd]; lia|]). apply Forall_nil.
      intros xq Hxq. rewrite UD_R163_len in Hxq. cbn [outside]. repeat split; try exact I; lia.
      lia. }
    call (unreg_run0A _ _ _ _ _ _ _ _ _ _ UDESCS_A_R163). all: grpU MU WM MU W1 W2 W4. 1: at_callU. zlitsU.
    finish.
  Qed.

  (** from the loop head to the return: the loop, PoisonShadow, the unlock, the restores (      the walk cut at the loop
      head, so that neither Qed checks it all; ud35: one Qed of 3.0 s u). The frame as the prologue leaves it: the saved
      registers, mu_for_globals' base, the count and the table; the words at + 8 and + 40 .. + 64 are not read on the
      path taken. RETARGET (AU): the RELRO shadow block premise as in unreg_loopA *)
  Lemma unreg_restA : forall RNG (ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (m m1 : mem) (lo : Z) (j : list byte) (v8 v40 v48 v56 v64 : word) (o1 o2 o3 o4 : byte)
      (t0 t1 t2 y8 a0 a1 a2 a3 a4 a5 a6 a7 y19 y21 t3 t4 t5 t6 : word),
    rw_cells psegs m1 (bv_unsigned sp + -176)
      [CB 8 j; C8 v8; C8 (Z_to_bv 64 AddrAU.d_allow_after_dynamic_init); C8 (Z_to_bv 64 171); C8 (Z_to_bv 64 AddrAU.sec_asan_globals_lo);
       C8 v40; C8 v48; C8 v56; C8 v64;
       C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    stk psegs m1 lo (bv_unsigned sp + -176) -> lo <= bv_unsigned sp - ExitA.UNREG_DEPTH -> HIGHMEM_LO <= lo ->
    bv_unsigned sp <= 2 ^ 47 ->
    rw_cells psegs m1 AddrAU.d__ZN6__asanL14mu_for_globalsE [C8 (Z_to_bv 64 (2 ^ 60))] ->
    munch ((bv_unsigned sp - ExitA.UNREG_DEPTH, bv_unsigned sp) :: ExitA.UW_A) m m1 -> wmono psegs m m1 ->
    DeflPremA.relro_noneA m -> udescsA m AddrAU.sec_asan_globals_lo UDESCS_A ->
    rw_cells psegs m1 AddrAU.d___odr_asan_gen_fa_n [C1 o1] -> rw_cells psegs m1 AddrAU.d___odr_asan_gen__dist_code [C1 o2] ->
    rw_cells psegs m1 AddrAU.d___odr_asan_gen__length_code [C1 o3] -> rw_cells psegs m1 AddrAU.d___odr_asan_gen_z_errmsg [C1 o4] ->
    rw_cells psegs m1 AddrAU.d__ZN6__asanL11asan_initedE [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1)] -> rw_cells psegs m1 (AddrAU.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x18) [C4 (Z_to_bv 64 1)] ->
    rw_cells psegs m1 AddrAU.d___asan_shadow_memory_dynamic_address [C8 (Z_to_bv 64 0x7fff8000)] -> rw_cells psegs m1 AddrAU.d__ZN6__asanL17can_poison_memoryE [C1 (Z_to_bv 8 1)] ->
    rw_cells psegs m1 (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0x78) [C8 (Z_to_bv 64 UMAX)] ->
    rw_cells psegs m1 AddrAU.d__ZN14__interception11real_memcpyE [C8 (Z_to_bv 64 AddrAU.f_memcpy); C8 (Z_to_bv 64 AddrAU.f_memset)] ->
    wr_at psegs m1 (addr! (ShadowA.shadow_of AddrAU.img_lo)) 0x5000 -> wr_at psegs m1 (addr! (ShadowA.shadow_of (AddrAU.d_read_stage + 0xfff0))) 0x1430 ->
    wr_at psegs m1 (addr! (ShadowA.shadow_of AddrAU.sec_asan_globals_lo)) 1368 ->
    wr_at psegs m1 (addr! (ShadowA.shadow_of AddrAU.seg2_lo)) 1024 ->
    ro_cells psegs m1 (addr! (AddrAU.sec_rodata_lo + 0xf0))
      [CB 8 [Z_to_bv 8 0xff; Z_to_bv 8 0xff; Z_to_bv 8 0x0f; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0xff; Z_to_bv 8 0xff; Z_to_bv 8 0xaf]] ->
    mem_inv psegs m1 ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    rng RNG IMGSH_LO (IMGSH_HI - IMGSH_LO) ->
    evtF psegs RNG
      (ExitA.ret_postFA ((bv_unsigned sp - ExitA.UNREG_DEPTH, bv_unsigned sp) :: ExitA.UW_A)
                        ra sp gp (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo m)
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -176)) gp (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A)
               t0 t1 t2 y8 (Z_to_bv 64 AddrAU.d__ZN11__sanitizer21common_flags_dont_useE) a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 2) y19 (Z_to_bv 64 AddrAU.sec_asan_globals_lo) y21 (Z_to_bv 64 AddrAU.d_allow_after_dynamic_init)
               (Z_to_bv 64 AddrAU.d__ZN14__interception11real_memsetE) (Z_to_bv 64 AddrAU.d__ZN6__asanL14mu_for_globalsE)
               (Z_to_bv 64 AddrAU.d__ZN6__asan28asan_flags_dont_use_directlyE) (Z_to_bv 64 AddrAU.d___asan_shadow_memory_dynamic_address)
               (Z_to_bv 64 171) t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAU.f___asan_unregister_globals + 0x1bc)) fc None m1 (seg_rom psegs)).
  Proof.
    intros RNG ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m m1 lo j v8 v40 v48 v56 v64 o1 o2 o3 o4
      t0 t1 t2 y8 a0 a1 a2 a3 a4 a5 a6 a7 y19 y21 t3 t4 t5 t6
      FR ST LO HL SPH MUG MU WM HR UD O1 O2 O3 O4 AI FL SD CP CF78 RMC W1 W2 W3 W4 ROD MI FSTK FIMG FSH.
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof HL as HL'. unfold HIGHMEM_LO in HL'.
    zclosed (AddrAU.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x18).
    zclosed (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0x78).
    zclosed (2 ^ 60).
    (* the loop over the 171 descriptors *)
    call (unreg_loopA _ _ _ _ _ _ _ _ _ _).
    all: grpU MU WM HR W1 W2 W4. 1: at_callU. zlitsU.
    (* PoisonShadow(asan_globals, 171 * 64, 0) *)
    steps_to (AddrAU.f__ZN6__asan12PoisonShadowEmmh + 0).
    call_sp (poison_metaA _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ lo).
    all: grpU MU WM HR W1 W2 W4. 1: at_callU. st_againU ST.
    (* mu_for_globals.Unlock(): state 1 << 60, one CAS to 0; the restores; ret *)
    steps_to (AddrAU.f___asan_unregister_globals + 0x418).
    amo_step. xstep. amo_step.
    steps_to (AddrAU.f___asan_unregister_globals + 0x4c8).
    release_frame FR ST (bv_unsigned sp).
    xstep. xstep.
    finish.
  Qed.

  Lemma unreg_specA : ExitA.unreg_stmtA UPRE_A.
  Proof.
    unfold ExitA.unreg_stmtA.
    intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
      UP ART ST LO HL SPH MI HR TP A0 A1 FSTK FIMG FSH.
    subst tp a0 a1.
    destruct UP as (FL & MUG & UD & (o1 & O1) & (o2 & O2) & (o3 & O3) & (o4 & O4) & W1 & W2 & W3).
    destruct ART as (G40 & G50 & GBC8 & RMC & SD & DSU & AI & KHE & CP & MCS & PSC & CF20 & CF78 & RVF & RMCH & RRD & RFW
                     & RSN & RMCH2 & CF50 & CFF8 & AF60 & CV & RSL & RSH).
    clear GBC8 DSU KHE MCS PSC CF20 RVF RMCH RRD RFW RSN RMCH2 CF50 CFF8 AF60 CV RSL G40 G50.
    (* artcells is stated over ABase's segment list: the same list, in the stepper's name *)
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs with psegs in RMC, SD, AI, CP, CF78, RSH.
    (* the .got slots read: the seven at + 0x50 and PageSizeCached's at + 0x40 (loaded into the frame) *)
    pose proof (unreg_gotA m HR) as GOT. pose proof (unreg_got30A m HR) as GOT30. pose proof (unreg_rodataA m MI) as ROD.
    (* the three writable shadow windows and the RELRO globals' block, at literal addresses *)
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.SysStep.rw_cells_wr_at psegs m _ _ 1024 RSH) as W4. specialize (W4 ltac:(cbn; lia)). clear RSH.
    zclosed (ShadowA.shadow_of AddrAU.img_lo). zclosed (ShadowA.shadow_of (AddrAU.d_read_stage + 0xfff0)).
    zclosed (ShadowA.shadow_of AddrAU.sec_asan_globals_lo).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof HL as HL'. unfold HIGHMEM_LO in HL'.
    pose proof (munch_refl ((bv_unsigned sp - ExitA.UNREG_DEPTH, bv_unsigned sp) :: ExitA.UW_A) m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    zclosed (AddrAU.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x18).
    zclosed (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0x78).
    (* the prologue (a frame of 176, as fresh 8-byte pieces), report_globals = 1, mu_for_globals.Lock(): state 0, one
       CAS to 1 << 60 *)
    xstep.
    destruct (carve176U _ _ _ ST ltac:(lia))
      as [ST' (b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & b8 & b9 & b10 & b11 & b12 & b13 & b14 & b15 & b16 & b17 & b18 & b19
               & b20 & b21 & FR)].
    clear ST. rename ST' into ST.
    (*       the straight runs cut into short stops (ud31: one steps_to over the prologue took 4.0 s u) *)
    steps_to (AddrAU.f___asan_unregister_globals + 0x20).
    steps_to (AddrAU.f___asan_unregister_globals + 0x3c).
    steps_to (AddrAU.f___asan_unregister_globals + 0x60).
    steps_to (AddrAU.f___asan_unregister_globals + 0x84).
    steps_to (AddrAU.f___asan_unregister_globals + 0xa8).
    amo_step. xstep. amo_step.
    steps_to (AddrAU.f___asan_unregister_globals + 0x138).
    steps_to (AddrAU.f___asan_unregister_globals + 0x15c).
    steps_to (AddrAU.f___asan_unregister_globals + 0x178).
    steps_to (AddrAU.f___asan_unregister_globals + 0x1bc).
    (* the rest, from the loop head *)
    eapply (unreg_restA RNG ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m).
    all: first [ exact FR | exact ST | exact MU | exact WM | exact HR | exact UD | exact MUG | exact LO | exact HL | exact SPH
               | exact MI | exact FSTK | exact FIMG | exact FSH | exact ROD | exact W1 | exact W2 | exact W3 | exact W4
               | eassumption ].
  Qed.

  (** ExitA's exit(code) with UnregA supplied: UPRE := UPRE_A, UADDR := UADDR_A *)
  Definition exit_specU := ExitA.exit_specA UPRE_A UADDR_A UADDR_A_ok UPRE_A_frame unreg_specA.
End Top.
