(*                           (                       ; planner               's written             ;           ): C5 DUA
   relabel of the UNREPLAYED 11-15 ASan text       D17b/D6A/BtA_26.v by port_r4 (          ) + retarget_r5 (      AddrA ->
   r2 AddrA, qualifier AddrA). RETARGET notes (values by meaning;               's                       STATEMENT FORMS and
   its           map):
   - d_extra_dbits AUTO;
   - the image's high end in cell1_byte / wr_at_mapped / fake_place / the DI assert -> AddrA.img_hi (the image's low end
     there -> AddrA.img_lo); HRI as the image range `rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo)`;
   - fake_place's and ext_rng's ASan layout bounds in ABase's own forms: (addr! (LibA.Shadow.KLOW - 4096)),
     (addr! LibA.Shadow.KHIGH), (addr! LibA.Shadow.KLOW);
   - desc_rng / tab_rng stated in the forms BtA_1 / BtA_22 state; their proofs rewrite the stated bound to the Section's
     DESC_SH_LO / TAB_SH_LO with `replace .. by (vm_compute; reflexivity)`.
   Otherwise the 11-15 statements with module paths renamed only.
   SPEED (    ; its first r2 build: one sentence 3.5 s u): gcp_disj_cl's last lia ran over the whole Section context, where
   `unfold amem_rng .. in *` makes every amem_rng fact a disjunction. It now starts with `clear -` of all but the ten facts it
   uses (HA HF HK Hx Hin SH1 SH2 SA1 SA2 FP). This is the only speed edit. *)
(*            (shared C5               , rules               ):                          ,                 11-15 text                   (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 a6cc2c35663157ae94140b6f690ec5ca *)
(*         (ASan trees.c,          ): build_tree on the dsl ASan image, part 26: the assembly. The head (BtA_24), the
   stack_malloc call (stack_malloc_run6aPFk 1), the frame selection (BtA_24), the walk (BtA_23, with F widened by the
   frame's shadow), the epilogue (BtA_20) and the heap predicate (FrameHeapA.aheap_frame_a, fake_release_a), against
   TreesApiF6a.build_tree_run6aF with the r6 premises asked of unit-d (aheap_frame_a; the pending buffer, the frame
   window and the fake region in the client windows). F4 (         , build_tree_run6aF r8): call_phase also gives the
   keep of the live blocks up to +0x74 (the head's stack stores, stack_malloc's fk_keep) and the fresh frame's
   placement apart from them, which the two paths turn into the post's fk_keep_out. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel DSLayout BitsLib BuildTreeLib TreesRod MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees TreeModel SendModel GenBitlenModel
  CompressModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem Frame Step CellBridge Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TrInitApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import BtFrameFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesRodA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameHeapA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_10. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_18. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_20. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_23. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_24. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_25.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtKeepA.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.RunConst.runConstT}.

Local Abbreviation FKBa c F := (ABase.mkABlock (ABase.ABFake c) F (AFake_iface.fk_fsize c)).

(* ---------------- small facts ---------------- *)
Lemma cell1_byte : forall m a, cell s6a_segs m a 1 0 -> AddrA.img_hi <= a < 2 ^ 64 -> m (zw a) = Some (Z_to_bv 8 0).
Proof.
  intros m a H Ha. unfold cell in H. rewrite Mem.rdn_unfold in H.
  destruct (Mem.mrd s6a_segs m (zw a)) as [b|] eqn:E; [|discriminate].
  cbn in H. injection H as Hb. subst b.
  change s6a_segs with DAImg.psegs in E. rewrite DAImg.ref_mrd_overlay in E; [exact E|].
  right. rewrite u_zw_small by lia. lia.
Qed.

Lemma wr_at_mapped : forall m a n, Mem.wr_at s6a_segs m a n -> AddrA.img_hi <= a -> a + n <= 2 ^ 64 -> mapped m a n.
Proof.
  intros m a n (H0 & H1 & H) Ha Hn x Hx. specialize (H (bv_unsigned x - a) ltac:(lia)).
  replace (Mem.wa (a + (bv_unsigned x - a))) with x in H.
  - change s6a_segs with DAImg.psegs in H. rewrite DAImg.ref_wview_overlay in H; [exact H|].
    right. lia.
  - apply bv_eq. pose proof (bv_unsigned_in_range 64 x) as Rx. change (bv_modulus 64) with (2 ^ 64) in Rx.
    rewrite Mem.wa_unsigned by lia. lia.
Qed.

Lemma rom_clear_far : forall (G : franges) m m' lo hi, RomRead.rom_clear m lo hi -> agree_out G m m' ->
  (forall x, in_franges G x -> ~ (lo <= x < hi)) -> RomRead.rom_clear m' lo hi.
Proof. intros G m m' lo hi H HA HG x Hx. rewrite (HA x); [exact (H x Hx)|]. intro Hin. exact (HG _ Hin Hx). Qed.

Lemma trees_rod_far : forall (G : franges) m m', trees_rod_clearA m -> agree_out G m m' ->
  (forall x, in_franges G x -> ~ (IMG6A_LO <= x < IMG6A_HI)) -> trees_rod_clearA m'.
Proof.
  intros G m m' (H1 & H2) HA HG. split; (eapply rom_clear_far; [eassumption | exact HA |]);
    intros x Hx Hr; apply (HG x Hx); unfold IMG6A_LO, IMG6A_HI, SDL_A in *; cbn [tr_lo tr_hi R6a] in Hr; lia.
Qed.

Lemma agree_app_l : forall (G E : franges) m m', agree_out G m m' -> agree_out (G ++ E) m m'.
Proof. intros G E m m' H. eapply agree_out_weaken; [exact H | intros x Hx; apply BtA_25.in_franges_app_l; exact Hx]. Qed.
Lemma agree_app_r : forall (G E : franges) m m', agree_out E m m' -> agree_out (G ++ E) m m'.
Proof.
  intros G E m m' H. eapply agree_out_weaken; [exact H|].
  intros x Hx. apply BtA_25.in_franges_app. right. exact Hx.
Qed.

(* BR across a change inside F that misses the state and the pending buffer (BtA_11.BR_win, its F explicit) *)
Lemma BR_winX : forall (F : franges) mem0 S p PBL m m' s (G : franges), BRH F S p PBL ->
  BR6a F mem0 S p PBL m s -> agree_out G m m' -> (forall x, in_franges G x -> in_franges F x) ->
  disj_franges G S dsl_SIZE -> disj_franges G (p_pending_buf p) PBL -> (forall x, m x <> None -> m' x <> None) ->
  BR6a F mem0 S p PBL m' s.
Proof.
  intros F mem0 S p PBL m m' s G HLb (A & B & C & D & E & H & I & J & K) Hag HGF HdS HdP Hgr.
  pose proof HLb as (HS & HPB & _). unfold dsl_SIZE in *.
  assert (Dsub : forall a n, S <= a -> a + n <= S + 5968 -> disj_franges G a n).
  { intros a n H1 H2 x Hx. apply HdS. lia. }
  unfold BR. split; [eapply dsl_scalars_agree; [exact A | exact Hag | exact HdS | lia | unfold dsl_SIZE; lia]|].
  split.
  { destruct B as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9). unfold dsl_arrays.
    repeat split; (eapply cells_agree_out; [exact Hag | apply Dsub; lia | cbn; lia | lia | lia | eassumption]). }
  split; [exact C|].
  split; [eapply cells_agree_out; [exact Hag | replace (1 * PBL) with PBL by lia; exact HdP | cbn; lia | lia | lia | exact D]|].
  split; [exact E|].
  split; [eapply agree_out_trans; [exact H | eapply agree_out_weaken; [exact Hag | exact HGF]]|].
  split; [intros x Hx; apply Hgr; apply I; exact Hx|]. split; [intros x Hx; apply Hgr; apply J; exact Hx|].
  intros x Hx. apply Hgr. apply K. exact Hx.
Qed.

Section Asm.
Variable AHEAPa : ABase.alayout -> footprint -> AsanCtrl.astate -> list ABase.ablock -> (word -> option byte) -> Prop.
Variable CI : list (Z * Z).
Hypothesis HFH : FrameHeapA.aheap_frame_a AHEAPa CI.

(* the heap predicate across writes to client ranges *)
Lemma heap_keep : forall L RNG st LB (m m' : word -> option byte) (G : franges),
  AHEAPa L RNG st LB m -> agree_out G m m' -> mem_grows m m' ->
  (forall r, In r G -> AMalloc_iface.aclient_range CI LB (ATOP + 4096) (fst r) (snd r)) ->
  AHEAPa L RNG st LB m'.
Proof.
  intros L RNG st LB m m' G H HA Hg HG.
  apply (HFH L RNG st LB m m' (map (fun r => (fst r, fst r + snd r)) G) H).
  - intros x Hx. apply HA. clear - Hx. induction G as [|[a n] G IH]; [intros []|].
    cbn [map fst snd Frame.outside] in Hx. destruct Hx as [H1 H2]. intros [H|H]; [lia | exact (IH H2 H)].
  - apply ShadowKitA.wmono_grow. exact Hg.
  - apply Forall_forall. intros iv Hiv. apply in_map_iff in Hiv. destruct Hiv as ([a n] & <- & Hin).
    cbn [fst snd]. replace (a + n - a) with n by lia. exact (HG (a, n) Hin).
Qed.

(* the client ranges build_tree writes: the real stack, the shadow of the real stack, a live block (the state, the
   fake frame), the shadow of a live fake frame *)
Lemma acr_stack : forall LB' a n, ATOP + 4096 <= a -> a + n <= 2 ^ 47 ->
  AMalloc_iface.aclient_range CI LB' (ATOP + 4096) a n.
Proof. intros LB' a n H1 H2. left. left. lia. Qed.
Lemma acr_stack_sh : forall LB' A n, ATOP <= 8 * (A - AsanEmbed.ASHOFF) -> 8 * (A - AsanEmbed.ASHOFF) + 8 * n <= 2 ^ 47 ->
  AMalloc_iface.aclient_range CI LB' (ATOP + 4096) A n.
Proof. intros LB' A n H1 H2. right. right. left. lia. Qed.
Lemma acr_block : forall LB' b a n, In b LB' -> ABase.ab_addr b <= a -> a + n <= ABase.ab_addr b + ABase.ab_size b ->
  AMalloc_iface.aclient_range CI LB' (ATOP + 4096) a n.
Proof. intros LB' b a n Hb H1 H2. right. left. exists b. auto. Qed.
Lemma acr_fake_sh : forall LB' c FA A n, In (FKBa c FA) LB' -> FA <= 8 * (A - AsanEmbed.ASHOFF) ->
  8 * (A - AsanEmbed.ASHOFF) + 8 * n <= FA + AFake_iface.fk_fsize c ->
  AMalloc_iface.aclient_range CI LB' (ATOP + 4096) A n.
Proof. intros LB' c FA A n Hb H1 H2. right. right. right. right. exists c, FA, (AFake_iface.fk_fsize c). auto. Qed.

(* ---------------- the call's context: TreesApiF6a r8's build_tree_run6aF premises ---------------------- *)
Section Main.
Variables (RNG : footprint) (L : ABase.alayout) (st : AsanCtrl.astate) (LB : list ABase.ablock)
          (F : franges) (mem0 mem : word -> option byte) (S : Z) (p : ds_ptrs) (PBL : Z)
          (ds : deflate_state) (ra : word) (sp : Z) (t : tree_id) (regs : bvmap 5 word).
Local Abbreviation PB := (p_pending_buf p).
Hypothesis HSM : stack_malloc_run6aPFk AHEAPa 1.
Hypothesis HFR : fake_release_a AHEAPa.
Hypothesis HAM : asan_memset_run6aFk.
Hypothesis HLb : BRH F S p PBL.
Hypothesis HFS : sub_franges F S dsl_SIZE.
Hypothesis Hret : ret_ok ra.
Hypothesis HS8 : S mod 8 = 0.
Hypothesis HBR : BR6a F mem0 S p PBL mem ds.
Hypothesis HRC : trees_rod_clearA mem.
Hypothesis HSAFE : GenBitlenModel.bt_safe ds t.
Hypothesis Hcf : call_frame F mem S PB PBL sp BT_FRAME6a.
Hypothesis P10 : getr regs 10 = zw S.
Hypothesis P11 : getr regs 11 = zw (S + dsc_off t).
Hypothesis P2 : getr regs 2 = zw sp.
Hypothesis P1 : getr regs 1 = ra.
Hypothesis HAH : AHEAPa L RNG st LB mem.
Hypothesis HFK : forall x, in_franges (fake_out L) x -> in_franges F x.
Hypothesis HSF : S + dsl_SIZE <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= S.
Hypothesis HPF : PB + PBL <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= PB.
Hypothesis P4 : getr regs 4 = zw RATP_A.
Hypothesis HLIVE : exists b, In b LB /\ ABase.ab_addr b <= S /\ S + dsl_SIZE <= ABase.ab_addr b + ABase.ab_size b.
Hypothesis HRT : rt_cellsA mem.
Hypothesis HMI : Mem.mem_inv s6a_segs mem.
Hypothesis HSB : shbase_ok s6a_segs mem.
Hypothesis HSZ : shz0 s6a_segs mem S dsl_SIZE.
Hypothesis HAS : amem_rng S dsl_SIZE.
Hypothesis HRW : rwin mem S dsl_SIZE.
Hypothesis HTT : trees_tab_shz mem.
Hypothesis HSK : stk_shz0 s6a_segs mem sp BT_FRAME6a.
Hypothesis HSW : stk_shw s6a_segs mem sp BT_FRAME6a.
Hypothesis HIMG : forall x, in_franges F x -> ~ (IMG6A_LO <= x < IMG6A_HI).
Hypothesis HSP1 : ATOP + 4096 + BT_FRAME6a <= sp.
Hypothesis HSP2 : sp <= ABase.al_top L.
Hypothesis HRI : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo).
Hypothesis HRF : rng RNG (sp - BT_FRAME6a) BT_FRAME6a.
Hypothesis HRFs : rng RNG (shadow_of (sp - BT_FRAME6a)) (Z.of_nat (nshz (sp - BT_FRAME6a) BT_FRAME6a)).
Hypothesis HRS : rng RNG S dsl_SIZE.
Hypothesis HRSs : rng RNG (shadow_of S) (Z.of_nat (nshz S dsl_SIZE)).
Hypothesis HWS : win_shad_rng RNG S dsl_SIZE.
Hypothesis HAFK : AFake_iface.afake_rng L RNG.
Hypothesis HRTAB : rng RNG TAB_SH_LO (TAB_SH_HI - TAB_SH_LO).
Hypothesis HRDESC : rng RNG DESC_SH_LO (DESC_SH_HI - DESC_SH_LO).
(* r6 *)
Hypothesis HPBA : amem_rng PB PBL.
Hypothesis HAF : amem_rng (sp - BT_FRAME6a) BT_FRAME6a.
Hypothesis HFKB : ABase.ablk (ABase.al_fake L) (ABase.al_fake L + AFake_iface.FAKESZ).

Lemma sp_hi : HIGHMEM_LO <= sp - BT_FRAME6a /\ sp <= 2 ^ 47.
Proof.
  pose proof ATOP_range as AR. pose proof HAF as X. pose proof HSP1 as Y.
  unfold ATOP_MIN, ATOP_MAX, amem_rng, SHB, HIGHMEM_LO, BT_FRAME6a in *. lia.
Qed.

Definition sa : Z := Z.land (sp - 288) (-32).
Lemma sa_f : sa mod 32 = 0 /\ sp - 320 <= sa <= sp - 288.
Proof.
  pose proof sp_hi as H. unfold sa. rewrite land_m32. unfold HIGHMEM_LO, BT_FRAME6a in H.
  clear - H. pose proof (Z.mod_pos_bound (sp - 288) 32 ltac:(lia)) as M.
  replace (sp - 288 - (sp - 288) mod 32) with (32 * ((sp - 288) / 32)) by (rewrite Z.mod_eq by lia; lia).
  split; [rewrite Z.mul_comm, Z.mod_mul by lia; reflexivity|].
  pose proof (Z.mod_eq (sp - 288) 32 ltac:(lia)). lia.
Qed.

Lemma fake_place : (AddrA.img_hi <= ABase.al_fake L
                     /\ ABase.al_fake L + AFake_iface.FAKESZ <= (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.Shadow.KLOW - 4096)))
  \/ ((addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.Shadow.KHIGH) <= ABase.al_fake L /\ ABase.al_fake L + AFake_iface.FAKESZ <= ATOP).
Proof. pose proof HFKB as H. unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS in H. exact H. Qed.

(* entry .. +0x74: the head, then stack_malloc_1 (n = 96, class 1) *)
Definition CALLCLOB : list reg :=
  [1; 2; 5; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19; 26; 28; 29; 30; 31]%bv.

Lemma call_phase : exists R1 m2 Fk,
  mstepsF s6a_segs RNG (mkst regs (zw A6A_BUILD_TREE) mem s6a_rom)
          (mkst R1 ((waddr! (AddrA.f_build_tree + 0x74)) : word) m2 s6a_rom)
  /\ getr R1 10 = zw Fk /\ getr R1 2 = zw sa /\ getr R1 8 = zw sp /\ getr R1 9 = zw sa
  /\ getr R1 18 = zw (S + dsc_off t) /\ getr R1 19 = zw S /\ getr R1 26 = zw 2147450880
  /\ (forall r : reg, reg_in r CALLCLOB = false -> getr R1 r = getr regs r)
  /\ BtA_20.SAV sp m2 regs
  /\ agree_out ([(sp - 288, 288)] ++ fake_out L ++ stk_out sa SM_STK) mem m2
  /\ mem_grows mem m2
  /\ stk_shz0 s6a_segs m2 sa SM_STK /\ Mem.mem_inv s6a_segs m2
  /\ FrameA.fk_keep_out [(sp - 288, 288)] LB mem m2
  /\ ((Fk = 0 /\ AHEAPa L RNG st LB m2)
      \/ (0 < Fk /\ Fk mod 64 = 0 /\ ABase.ablk Fk (Fk + AFake_iface.fk_fsize 1)
          /\ AHEAPa L RNG st (FKBa 1 Fk :: LB) m2
          /\ shz0 s6a_segs m2 Fk (AFake_iface.fk_fsize 1) /\ shw s6a_segs m2 Fk (AFake_iface.fk_fsize 1)
          /\ (exists (j0 j1 j2 : word) (junk : list byte),
                OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Step.rw_cells s6a_segs m2 Fk
                  [Cells.C8 j0; Cells.C8 j1; Cells.C8 j2; Cells.CB (Z.to_nat (AFake_iface.fk_fsize 1 - 32)) junk;
                   Cells.C8 (Z_to_bv 64 (AFake_iface.fflag L 1 Fk))])
          /\ ABase.al_fake L + 36864 <= Fk
          /\ Fk + AFake_iface.fk_fsize 1 <= ABase.al_fake L + AFake_iface.FAKESZ
          /\ ABase.al_fake L + 4096 <= AFake_iface.fflag L 1 Fk < ABase.al_fake L + 36864
          /\ (forall a, (Fk <= a < Fk + AFake_iface.fk_fsize 1 \/ a = AFake_iface.fflag L 1 Fk) ->
                        ~ ABase.in_block LB a)
          /\ Mem.wr_at s6a_segs m2 (AFake_iface.fflag L 1 Fk) 1)).
Proof.
  pose proof sp_hi as (SH1 & SH2). pose proof sa_f as (SA1 & SA2).
  pose proof Hcf as (Hsp' & HFf & MF0 & HfS & HfP). unfold BT_FRAME6a in *.
  pose proof HLb as (HS' & HPB' & _). unfold dsl_SIZE in HS'.
  pose proof (BuildTree6u_1.dsc_off_val t) as (Hdo & _).
  pose proof ATOP_range as AR. unfold ATOP_MIN, ATOP_MAX, HIGHMEM_LO in *.
  destruct (BtA_24.hd_A mem S (S + dsc_off t) ra sp RNG HRT ltac:(unfold HIGHMEM_LO; lia)
              ltac:(eapply mapped_sub; [exact MF0 | lia | lia]) HRI ltac:(eapply rng_sub; [exact HRF | lia | lia])
              regs P10 P11 P1 P2 ltac:(lia) ltac:(lia))
    as (R0 & m1 & Hms0 & HSAV1 & HAG1 & G1 & G2 & G8 & G9 & G18 & G19 & G26 & G10 & Hfr0).
  fold sa in G2, G9.
  assert (NOI1 : forall x, in_franges [(sp - 288, 288)] x -> ~ (IMG6A_LO <= x < IMG6A_HI)).
  { intros x Hx Hi. cbn [in_franges] in Hx. unfold IMG6A_LO, IMG6A_HI in Hi. lia. }
  pose proof (DeflKitA6a.rt_cellsA_agree _ mem m1 HRT HAG1 NOI1) as HRT1.
  pose proof HRT1 as (HSB1 & HUO1 & _).
  assert (HMI1 : Mem.mem_inv s6a_segs m1).
  { apply (proj1 rom_local6a_mem_inv mem m1 HMI). intros x Hx. apply HAG1. intro Hin. exact (NOI1 _ Hin Hx). }
  assert (G01 : mem_grows mem m1) by exact (BtA_23.grows_of RNG _ _ _ _ _ _ Hms0).
  assert (HAH1 : AHEAPa L RNG st LB m1).
  { apply (heap_keep L RNG st LB mem m1 _ HAH HAG1 G01).
    intros r [<-|[]]. cbn [fst snd]. apply acr_stack; lia. }
  (* the frame's shadow is 0 at entry, and the head's stores are client bytes *)
  assert (HSK1 : stk_shz0 s6a_segs m1 sa SM_STK).
  { unfold stk_shz0, SM_STK. apply BtA_25.shz0_of_bytes; [lia | lia | lia |].
    intros x Hx. rewrite (HAG1 x).
    - apply (BtA_25.shz0_bytes mem (sp - 4608) 4608 ltac:(lia) ltac:(lia) ltac:(lia) HSK).
      rewrite !shadow_of_div in Hx |- *. unfold nshz in Hx |- *. rewrite !Z.shiftr_div_pow2 in Hx |- * by lia.
      rewrite !Z2Nat.id in Hx |- * by (Z.div_mod_to_equations; lia). change (2 ^ 3) with 8 in Hx |- *.
      Z.div_mod_to_equations. lia.
    - cbn [in_franges]. rewrite !shadow_of_div in Hx. unfold nshz in Hx. rewrite !Z.shiftr_div_pow2 in Hx by lia.
      rewrite !Z2Nat.id in Hx by (Z.div_mod_to_equations; lia). change (2 ^ 3) with 8 in Hx.
      Z.div_mod_to_equations. lia. }
  assert (EPC : zw (A_STKMALLOC 1) = ((waddr! AddrA.f___asan_stack_malloc_1) : word)) by (apply bv_eq; vm_compute; reflexivity).
  assert (ERA : ret_ok (zw (addr! (AddrA.f_build_tree + 0x74)))) by (unfold ret_ok; apply bv_eq; vm_compute; reflexivity).
  destruct (HSM L RNG st LB m1 R0 sa 96 (zw (addr! (AddrA.f_build_tree + 0x74)))
              ltac:(unfold stkm_class; lia) HAH1 HUO1 HSB1 HMI1 ltac:(unfold SM_STK; lia) ltac:(lia) HSK1
              ltac:(unfold SM_STK; intros x Hx; apply G01; apply MF0; lia)
              ltac:(unfold AFake_iface.fk_fsize; cbn; lia) ERA G1 G2
              (eq_trans (Hfr0 4%bv eq_refl) P4) G10 HRI HAFK
              ltac:(eapply rng_sub; [exact HRF | unfold SM_STK; lia | unfold SM_STK; lia]))
    as (R1 & m2 & Fk & Hms1 & G10' & G2' & Hfr1 & HAG2 & HFK2 & HGR2 & HSK2 & HMI2 & HCASE).
  exists R1, m2, Fk.
  split.
  { replace (zw A6A_BUILD_TREE) with ((waddr! AddrA.f_build_tree) : word) by (apply bv_eq; vm_compute; reflexivity).
    eapply mstepsF_trans; [exact Hms0|]. rewrite <- EPC.
    replace ((waddr! (AddrA.f_build_tree + 0x74)) : word) with (zw (addr! (AddrA.f_build_tree + 0x74)))
      by (apply bv_eq; vm_compute; reflexivity).
    exact Hms1. }
  split; [exact G10'|]. split; [exact G2'|].
  split; [rewrite (Hfr1 8%bv eq_refl); exact G8|]. split; [rewrite (Hfr1 9%bv eq_refl); exact G9|].
  split; [rewrite (Hfr1 18%bv eq_refl); exact G18|]. split; [rewrite (Hfr1 19%bv eq_refl); exact G19|].
  split; [rewrite (Hfr1 26%bv eq_refl); exact G26|].
  split.
  { intros r Hr. rewrite (Hfr1 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
    apply Hfr0. eapply reg_in_sub; [|exact Hr]; reflexivity. }
  split.
  { (* the saved registers lie in [sp - 104, sp), apart from the fake region, its shadow, and stack_malloc's window *)
    pose proof fake_place as FP.
    destruct HSAV1 as (V1 & V8 & V9 & V18 & V19 & V20 & V21 & V22 & V23 & V24 & V25 & V26 & V27).
    assert (Ho : forall a v, sp - 104 <= a -> a + 8 <= sp -> cell s6a_segs m1 a 8 v -> cell s6a_segs m2 a 8 v).
    { intros a v Ha1 Ha2 Hc. apply (cell_agree_out s6a_segs _ m1 m2 a 8 v HAG2); [| lia | cbn; lia | exact Hc].
      intros x Hx Hin. unfold fake_out, stk_out, SM_STK in Hin. apply BtA_25.in_franges_app in Hin.
      cbn [in_franges] in Hin. rewrite !shadow_of_div in Hin. unfold nshz in Hin. rewrite !Z.shiftr_div_pow2 in Hin by lia.
      unfold AFake_iface.FAKESZ in *. change (2 ^ 3) with 8 in Hin. Z.div_mod_to_equations. lia. }
    unfold BtA_20.SAV. repeat split; (apply Ho; [lia | lia | assumption]). }
  split.
  { eapply BtA_23.ag_step; [apply agree_app_l; exact HAG1 | exact HAG2 |].
    intros x Hx. apply BtA_25.in_franges_app. right. exact Hx. }
  split; [intros x Hx; apply HGR2; apply G01; exact Hx|].
  split; [exact HSK2|]. split; [exact HMI2|].
  split; [exact (BtKeepA.fk_out_trans _ LB _ _ _ (BtKeepA.fk_out_of_agree _ LB _ _ HAG1) (BtKeepA.fk_out_keep _ LB _ _ HFK2))|].
  destruct HCASE as [HC0 | (P0 & P1' & P2' & P3 & P4' & P5 & P6 & P7 & P8 & P9 & P10' & P11')].
  - left. exact HC0.
  - right. repeat (split; [assumption|]). exact P11'.
Qed.

(* the walk's F: F and the real frame's shadow (stack_malloc's window shadow, the redzones, memset's window shadow) *)
Definition EXT : franges := [(shadow_of (sp - BT_FRAME6a), Z.of_nat (nshz (sp - BT_FRAME6a) BT_FRAME6a))].
Definition GC : franges := [(sp - 288, 288)] ++ fake_out L ++ stk_out sa SM_STK.

(* the frame's shadow bytes: in the gap, above the fake region's shadow *)
Lemma ext_rng : forall x, in_franges EXT x ->
  (sp - BT_FRAME6a) / 8 + SHB <= x < sp / 8 + SHB + 1
  /\ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.Shadow.KLOW) <= x < (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.Shadow.KHIGH).
Proof.
  intros x Hx. pose proof sp_hi as (SH1 & SH2). unfold EXT in Hx. cbn [in_franges] in Hx.
  destruct Hx as [Hx|[]]. rewrite shadow_of_div in Hx. unfold nshz in Hx. rewrite !Z.shiftr_div_pow2 in Hx by (unfold BT_FRAME6a, HIGHMEM_LO in *; lia).
  rewrite Z2Nat.id in Hx by (unfold BT_FRAME6a, HIGHMEM_LO in *; Z.div_mod_to_equations; lia).
  unfold BT_FRAME6a, HIGHMEM_LO, SHB in *. change (2 ^ 3) with 8 in Hx. split; Z.div_mod_to_equations; lia.
Qed.

(* every range of GC ++ more is apart from the image, its shadow; and lies inside F ++ EXT *)
Lemma gc_noimg : forall x, in_franges GC x -> ~ (IMG6A_LO <= x < IMG6A_HI).
Proof.
  intros x Hx Hi. pose proof sp_hi as (SH1 & SH2). pose proof sa_f as (SA1 & SA2). pose proof fake_place as FP.
  unfold GC, fake_out, stk_out, SM_STK in Hx. rewrite !BtA_25.in_franges_app in Hx. cbn [in_franges] in Hx.
  rewrite !shadow_of_div in Hx. unfold nshz in Hx. rewrite !Z.shiftr_div_pow2 in Hx by lia.
  unfold IMG6A_LO, IMG6A_HI, AFake_iface.FAKESZ, BT_FRAME6a, HIGHMEM_LO in *. change (2 ^ 3) with 8 in Hx.
  Z.div_mod_to_equations. lia.
Qed.

Lemma gc_in_F' : forall x, in_franges GC x -> in_franges (F ++ EXT) x.
Proof.
  intros x Hx. pose proof sp_hi as (SH1 & SH2). pose proof sa_f as (SA1 & SA2).
  pose proof Hcf as (_ & HFf & _). unfold BT_FRAME6a in HFf.
  unfold GC in Hx. apply BtA_25.in_franges_app in Hx. destruct Hx as [Hx|Hx].
  - apply BtA_25.in_franges_app_l. apply HFf. cbn [in_franges] in Hx. lia.
  - apply BtA_25.in_franges_app in Hx. destruct Hx as [Hx|Hx].
    + apply BtA_25.in_franges_app_l. apply HFK. exact Hx.
    + unfold stk_out, SM_STK in Hx. cbn [in_franges] in Hx. destruct Hx as [Hx|[Hx|[]]].
      * apply BtA_25.in_franges_app_l. apply HFf. lia.
      * apply BtA_25.in_franges_app. right. unfold EXT. cbn [in_franges]. left.
        rewrite !shadow_of_div in *. unfold nshz in *. rewrite !Z.shiftr_div_pow2 in * by (unfold BT_FRAME6a, HIGHMEM_LO in *; lia).
        rewrite !Z2Nat.id in * by (unfold BT_FRAME6a, HIGHMEM_LO in *; Z.div_mod_to_equations; lia).
        unfold BT_FRAME6a, HIGHMEM_LO in *. change (2 ^ 3) with 8 in *. Z.div_mod_to_equations. lia.
Qed.

(* the image's static data's shadow, for this tree *)
Lemma tab_facts : forall m, trees_tab_shz m ->
  shz0 s6a_segs m (SDAa t) 32 /\ (STP R6a t <> 0 -> shz0 s6a_segs m (STP R6a t) (4 * BtA_2.slenA t))
  /\ shz s6a_segs m (EXP R6a t) (4 * (sd_elems t - sd_extra_base t)).
Proof.
  intros m (T1 & T2 & T3 & T4 & T5 & T6 & T7 & T8 & T9 & T10 & T11 & T12 & T13).
  clear - t T1 T2 T7 T8 T9 T11 T12 T13. destruct t.
  - split; [exact T11|]. split; [intros _; exact T1 | exact T7].
  - split; [exact T12|]. split; [intros _; exact T2 | exact (shz0_shz s6a_segs m AddrA.d_extra_dbits 120 ltac:(lia) ltac:(lia) T8)].
  - split; [exact T13|]. split; [intros H; exfalso; apply H; reflexivity | exact T9].
Qed.

Lemma al_fake8 : ABase.al_fake L mod 8 = 0.
Proof. unfold ABase.al_fake. Z.div_mod_to_equations. lia. Qed.

(* the call's writes and the       miss a client range apart from the frame and the fake region, and its shadow *)
Lemma gcp_disj_cl : forall a n, amem_rng a n -> (a + n <= sp - BT_FRAME6a \/ sp <= a) ->
  (a + n <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= a) ->
  disj_franges (GC ++ [(sa - 4096, 8)]) a n.
Proof.
  intros a n HA HF HK x Hx Hin. pose proof sp_hi as (SH1 & SH2). pose proof sa_f as (SA1 & SA2).
  pose proof fake_place as FP.
  unfold GC, fake_out, stk_out, SM_STK in Hin. rewrite !BtA_25.in_franges_app in Hin. cbn [in_franges] in Hin.
  rewrite !shadow_of_div in Hin. unfold nshz in Hin. rewrite !Z.shiftr_div_pow2 in Hin by lia.
  unfold amem_rng, SHB, AFake_iface.FAKESZ, BT_FRAME6a, HIGHMEM_LO in *. change (2 ^ 3) with 8 in Hin.
  clear - HA HF HK Hx Hin SH1 SH2 SA1 SA2 FP; Z.div_mod_to_equations; lia.
Qed.

Lemma gcp_disj_sh : forall P n, amem_rng P n -> 0 < n -> (P + n <= sp - BT_FRAME6a \/ sp <= P) ->
  (P + n <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= P) ->
  disj_franges (GC ++ [(sa - 4096, 8)]) (shadow_of P) (Z.of_nat (nshz P n)).
Proof.
  intros P n HA Hn HF HK x Hx Hin. pose proof sp_hi as (SH1 & SH2). pose proof sa_f as (SA1 & SA2).
  pose proof fake_place as FP. pose proof al_fake8 as AF8.
  assert (HP : 0 <= P /\ P + n <= 2 ^ 47) by (unfold amem_rng, SHB, HIGHMEM_LO in HA; lia).
  rewrite shadow_of_div in Hx. unfold nshz in Hx. rewrite !Z.shiftr_div_pow2 in Hx by lia.
  rewrite Z2Nat.id in Hx by (Z.div_mod_to_equations; lia). change (2 ^ 3) with 8 in Hx.
  assert (XB : P / 8 + 2147450880 <= x <= (P + n - 1) / 8 + 2147450880) by lia.
  assert (XG : 2147450880 <= x < 17592186044416 + 2147450880)
    by (clear - XB HP Hn; Z.div_mod_to_equations; lia).
  clear Hx.
  unfold GC, fake_out, stk_out, SM_STK in Hin. rewrite !BtA_25.in_franges_app in Hin. cbn [in_franges] in Hin.
  unfold AFake_iface.FAKESZ, BT_FRAME6a, HIGHMEM_LO in *.
  destruct Hin as [[[H|[]]|[[H|[H|[]]]|[H|[H|[]]]]]|[H|[]]].
  - lia.
  - destruct FP as [FP|FP]; lia.
  - rewrite shadow_of_div in H. change (2 ^ 3) with 8 in H. clear - H XB HK AF8 HP Hn.
    Z.div_mod_to_equations. lia.
  - lia.
  - rewrite shadow_of_div in H. unfold nshz in H. rewrite !Z.shiftr_div_pow2 in H by lia.
    change (2 ^ 3) with 8 in H. clear - H XB HF SA1 SA2 HP Hn SH1.
    Z.div_mod_to_equations. lia.
  - lia.
Qed.

(* the real frame's window for __asan_memset ([sa - 4192, sa - 96)) has zero shadow after the        its top 4 KiB
   from stack_malloc's post, the rest from the entry *)
Lemma win_real : forall m2 m3, agree_out GC mem m2 -> stk_shz0 s6a_segs m2 sa SM_STK ->
  agree_out [(sa - 4096, 8)] m2 m3 -> stk_shz0 s6a_segs m3 (sa - 96) Callee6a.AM_STK.
Proof.
  intros m2 m3 HAG2 HSK2 HAG3. pose proof sp_hi as (SH1 & SH2). pose proof sa_f as (SA1 & SA2).
  pose proof fake_place as FP. pose proof al_fake8 as AF8.
  unfold stk_shz0, Callee6a.AM_STK. apply BtA_25.shz0_of_bytes; [unfold BT_FRAME6a, HIGHMEM_LO in *; lia | lia | lia |].
  intros x Hx. rewrite shadow_of_div in Hx. unfold nshz in Hx. rewrite !Z.shiftr_div_pow2 in Hx by (unfold BT_FRAME6a, HIGHMEM_LO in *; lia).
  rewrite Z2Nat.id in Hx by (Z.div_mod_to_equations; lia). change (2 ^ 3) with 8 in Hx.
  rewrite (HAG3 x) by (cbn [in_franges]; unfold BT_FRAME6a, HIGHMEM_LO in *; Z.div_mod_to_equations; lia).
  destruct (Z_lt_dec (bv_unsigned x) ((sa - 4096) / 8 + 2147450880)) as [Lo|Hi].
  - rewrite (HAG2 x).
    + apply (BtA_25.shz0_bytes mem (sp - BT_FRAME6a) BT_FRAME6a); [unfold BT_FRAME6a, HIGHMEM_LO in *; lia | lia | unfold BT_FRAME6a; lia | exact HSK |].
      rewrite shadow_of_div. unfold nshz. rewrite !Z.shiftr_div_pow2 by (unfold BT_FRAME6a, HIGHMEM_LO in *; lia).
      rewrite Z2Nat.id by (unfold BT_FRAME6a, HIGHMEM_LO in *; Z.div_mod_to_equations; lia).
      unfold BT_FRAME6a, HIGHMEM_LO in *. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
    + unfold GC, fake_out, stk_out, SM_STK. rewrite !BtA_25.in_franges_app. cbn [in_franges].
      rewrite !shadow_of_div. unfold nshz. rewrite !Z.shiftr_div_pow2 by (unfold BT_FRAME6a, HIGHMEM_LO in *; lia).
      unfold AFake_iface.FAKESZ, BT_FRAME6a, HIGHMEM_LO in *. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia.
  - apply (BtA_25.shz0_bytes m2 (sa - SM_STK) SM_STK); [unfold SM_STK, BT_FRAME6a, HIGHMEM_LO in *; lia
                                                     | unfold SM_STK; lia | unfold SM_STK; lia | exact HSK2 |].
    rewrite shadow_of_div. unfold nshz, SM_STK. rewrite !Z.shiftr_div_pow2 by (unfold BT_FRAME6a, HIGHMEM_LO in *; lia).
    rewrite Z2Nat.id by (unfold BT_FRAME6a, HIGHMEM_LO in *; Z.div_mod_to_equations; lia).
    change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

Lemma desc_rng : rng RNG (AddrA.d_static_l_desc / 2 ^ 3 + 2147450880) 25.
Proof.
  replace (AddrA.d_static_l_desc / 2 ^ 3 + 2147450880) with DESC_SH_LO by (vm_compute; reflexivity).
  replace 25 with (DESC_SH_HI - DESC_SH_LO) by (vm_compute; reflexivity).
  exact HRDESC.
Qed.
Lemma tab_rng : rng RNG (shadow_of AddrA.d__dist_code) 425.
Proof.
  replace (shadow_of AddrA.d__dist_code) with TAB_SH_LO by (vm_compute; reflexivity).
  replace 425 with (TAB_SH_HI - TAB_SH_LO) by (vm_compute; reflexivity).
  exact HRTAB.
Qed.

(* the walk's context on either frame: everything but the frame-specific facts *)
Lemma walk_ctx : forall m3, agree_out (GC ++ [(sa - 4096, 8)]) mem m3 -> mem_grows mem m3 ->
  BtA_1.BTHa (F ++ EXT) mem0 m3 S p PBL ds ra sp sa RNG.
Proof.
  intros m3 HAG3 G03. pose proof sp_hi as (SH1 & SH2). pose proof sa_f as SA.
  pose proof Hcf as (Hsp' & HFf & MF0 & HfS & HfP).
  constructor.
  - exact Hret.
  - exact (BtA_25.BRH_widen F EXT S p PBL HLb).
  - intros x Hx. apply BtA_25.in_franges_app_l. apply HFS. exact Hx.
  - exact HS8.
  - split; [exact Hsp'|]. split; [intros x Hx; apply BtA_25.in_franges_app_l; apply HFf; exact Hx|].
    split; [intros x Hx; apply G03; apply MF0; exact Hx|]. split; [exact HfS | exact HfP].
  - apply (BR_winX (F ++ EXT) mem0 S p PBL mem m3 ds (GC ++ [(sa - 4096, 8)]) (BtA_25.BRH_widen F EXT S p PBL HLb)
             (BtA_25.BR_widen F EXT mem0 S p PBL mem ds HBR) HAG3); [| | | exact G03].
    + intros x Hx. apply BtA_25.in_franges_app in Hx. destruct Hx as [Hx|Hx]; [exact (gc_in_F' x Hx)|].
      apply BtA_25.in_franges_app_l. apply HFf. cbn [in_franges] in Hx. pose proof SA. unfold BT_FRAME6a in *. lia.
    + apply gcp_disj_cl; [exact HAS | exact HfS | exact HSF].
    + apply gcp_disj_cl; [exact HPBA | exact HfP | exact HPF].
  - apply (trees_rod_far _ mem m3 HRC HAG3). intros x Hx. apply BtA_25.in_franges_app in Hx.
    destruct Hx as [Hx|Hx]; [exact (gc_noimg x Hx)|]. cbn [in_franges] in Hx. pose proof SA.
    unfold IMG6A_LO, IMG6A_HI, BT_FRAME6a, HIGHMEM_LO in *. lia.
  - apply (shz0_agree s6a_segs _ mem m3 S dsl_SIZE HAG3); [| exact HSZ].
    apply gcp_disj_sh; [exact HAS | unfold dsl_SIZE; lia | exact HfS | exact HSF].
  - exact HAS.
  - exact HAF.
  - exact SA.
  - exact HRI.
  - exact HRF.
  - exact HRS.
  - exact HRSs.
Qed.

(* the walk's other premises that hold on either frame *)
Lemma walk_pre : forall m3, agree_out (GC ++ [(sa - 4096, 8)]) mem m3 -> mem_grows mem m3 ->
  shz0 s6a_segs m3 (SDAa t) 32 /\ (STP R6a t <> 0 -> shz0 s6a_segs m3 (STP R6a t) (4 * BtA_2.slenA t))
  /\ shz s6a_segs m3 (EXP R6a t) (4 * (sd_elems t - sd_extra_base t))
  /\ rt_cellsA m3 /\ Mem.mem_inv s6a_segs m3 /\ rwin m3 S dsl_SIZE.
Proof.
  intros m3 HAG3 G03. pose proof sp_hi as (SH1 & SH2). pose proof sa_f as SA.
  pose proof Hcf as (Hsp' & HFf & MF0 & HfS & HfP). unfold BT_FRAME6a in *.
  destruct (tab_facts mem HTT) as (TSD & TST & TEX).
  assert (DI : forall a n, AddrA.img_lo <= a -> a + n <= AddrA.img_hi -> 0 < n ->
             disj_franges (GC ++ [(sa - 4096, 8)]) (shadow_of a) (Z.of_nat (nshz a n))).
  { intros a n H1 H2 H3. pose proof fake_place as FP. apply gcp_disj_sh; [unfold amem_rng, SHB; lia | lia | unfold BT_FRAME6a, HIGHMEM_LO in *; lia |].
    destruct FP as [FP|FP]; unfold AFake_iface.FAKESZ, HIGHMEM_LO in *; lia. }
  assert (NOI : forall x, in_franges (GC ++ [(sa - 4096, 8)]) x -> ~ (IMG6A_LO <= x < IMG6A_HI)).
  { intros x Hx. apply BtA_25.in_franges_app in Hx. destruct Hx as [Hx|Hx]; [exact (gc_noimg x Hx)|].
    cbn [in_franges] in Hx. unfold IMG6A_LO, IMG6A_HI, HIGHMEM_LO in *. lia. }
  pose proof (BtA_23.EXP_rngW t) as REX. pose proof (BtA_23.SDA_rngA t) as RSD.
  split; [apply (shz0_agree s6a_segs _ mem m3 _ _ HAG3 (DI (SDAa t) 32 ltac:(lia) ltac:(lia) ltac:(lia)) TSD)|].
  split.
  { intros Hs. pose proof (BtA_2.STP_rodA t Hs) as RST. pose proof (BtA_23.slen_posA t) as RSL.
    apply (shz0_agree s6a_segs _ mem m3 _ _ HAG3
             (DI (STP R6a t) (4 * BtA_2.slenA t) ltac:(lia) ltac:(lia) ltac:(lia)) (TST Hs)). }
  split; [apply (shz_agree s6a_segs _ mem m3 (EXP R6a t) (4 * (sd_elems t - sd_extra_base t)) ltac:(lia) ltac:(lia) HAG3
                   (DI (EXP R6a t) (4 * (sd_elems t - sd_extra_base t)) ltac:(lia) ltac:(lia) ltac:(lia)) TEX)|].
  split; [exact (DeflKitA6a.rt_cellsA_agree _ mem m3 HRT HAG3 NOI)|].
  split.
  { apply (proj1 rom_local6a_mem_inv mem m3 HMI). intros x Hx. apply HAG3. intro Hin. exact (NOI _ Hin Hx). }
  exact (BtA_23.rwin_grow S mem m3 dsl_SIZE HRW G03).
Qed.

End Main.
End Asm.
End FXG.
