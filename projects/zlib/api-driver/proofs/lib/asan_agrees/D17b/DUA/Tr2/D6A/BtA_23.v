(*                           (                       ; planner               's written             ;           ): C5 DUA
   relabel of the UNREPLAYED 11-15 ASan text       D17b/D6A/BtA_23.v by port_r4 (          ) + retarget_r5 (      AddrA ->
   r2 AddrA, qualifier AddrA). RETARGET notes (values by meaning;               's                       STATEMENT FORMS and
   its           map):
   - SDA_rngA: d_static_l_desc AUTO; the descriptors' end -> (addr! (AddrA.d_static_bl_desc + 0x20)) (REVIEW decided);
   - EXP_rngW: d_extra_lbits AUTO; the extra-bits tables' end -> (addr! (AddrA.d_extra_blbits + 0x4c)) (REVIEW decided);
   - the main lemma's three range premises as BtA_1 / BtA_22 state them: `rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo)`,
     `rng RNG (AddrA.d_static_l_desc / 2 ^ 3 + 2147450880) 25`, `rng RNG (shadow_of AddrA.d__dist_code) 425` (they are passed
     unchanged to BtA_1 / BtA_22 / BtA_10 / BtA_12 lemmas stating the same forms).
   Otherwise the 11-15 statements with module paths renamed only.
   SPEED (    , a Qed over 2.0 s): bt_walkA's proof is split at +0x6d4 (before BtA_9.e_loopA). The new Section lemma
   bt_walk_tailA states the proof context there (written from a rocq context dump, image values written back as AddrA
   names / addr! forms that elaborate to the same numerals, `< 65536` u16 bounds kept). Its proof is the old proof text from
   that point, moved VERBATIM. bt_walkA's statement is unchanged; its proof ends with `exact (bt_walk_tailA ...)`. *)
(*            (shared C5               , rules               ):                          ,                 11-15 text                   (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 f76da5b6afefba7338dbba11b32c44b0 *)
(*         (ASan trees.c,          ): build_tree on the dsl ASan image, part 23: the walk from the frame's header
   (+0xac, either frame) to the epilogue (+0x1928) as one lemma against the model's build_tree: U's
   BuildTree6u_11.build_tree_run with the ASan blocks (BtA_1 .. BtA_22), __asan_memset as a Section hypothesis. The
   walk's writes are summarized as WW (the state, the spills, the frame and its shadow, memset's window). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 MemFill
  RomRead TreesRod BitsLib BuildTreeLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel TreesTab BuildTreeModel GenBitlenModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F GenCodesModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.IK Require MstepsGrows.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesRodA6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CalleeFk6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import BtA_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_9. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_10. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_11. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_12. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_15. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_16. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_17. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_18. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_21. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_22.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require BuildTree6u_1 BuildTree6u_2 BuildTree6u_6.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section Walk.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp sa : Z).
Variable (t : tree_id).
Variable (RNG : footprint).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation T := (S + toff t).
Local Abbreviation E := (sd_elems t).
Local Abbreviation U := (bt_upd ds t).
Local Abbreviation ML := (sd_max_length t).
Local Abbreviation BASE := (sd_extra_base t).

Hypothesis HH : BTHa F mem0 mem S p PBL ds ra sp sa RNG.
Hypothesis AMEMSET : CalleeFk6a.asan_memset_run6aFk.
(* F apart from the image (TreesApiF6a r5's premise) *)
Hypothesis HIMG : forall x, in_franges F x -> ~ (DKBase6a.IMG6A_LO <= x < DKBase6a.IMG6A_HI).

Let HLb : BRH F S p PBL := bta_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HFS : sub_franges F S dsl_SIZE := bta_FS _ _ _ _ _ _ _ _ _ _ _ HH.
Let HS8 : S mod 8 = 0 := bta_al _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hcf : call_frame F mem S PB PBL sp BT_FRAME6a := bta_fr _ _ _ _ _ _ _ _ _ _ _ HH.
Let HBR0 : BR6a F mem0 S p PBL mem ds := bta_br _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRC0 : trees_rod_clearA mem := bta_rod _ _ _ _ _ _ _ _ _ _ _ HH.
Let HSZ0 : shz0 s6a_segs mem S dsl_SIZE := bta_shz _ _ _ _ _ _ _ _ _ _ _ HH.
Let HAS : amem_rng S dsl_SIZE := bta_amS _ _ _ _ _ _ _ _ _ _ _ HH.
Let HAF : amem_rng (sp - BT_FRAME6a) BT_FRAME6a := bta_amF _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hsa : sa mod 32 = 0 /\ sp - 320 <= sa <= sp - 288 := bta_sa _ _ _ _ _ _ _ _ _ _ _ HH.
Let Htt : 212 <= toff t /\ toff t + 4 * tsize t <= 2904 /\ 1 <= tsize t <= 573 := toff_tsize t.

Local Abbreviation CI := (BtA_1.CI F mem0 S p PBL sp).
Local Abbreviation LOC := (BtA_1.LOC S sa t).
Local Abbreviation LOC3 := (BtA_3.LOC3 S sa t).
Local Abbreviation LOCG := (BtA_10.LOCG S sa t).
Local Abbreviation SHF FBa := (FBa / 2 ^ 3 + 2147450880).
Local Abbreviation FBF := (BtA_18.FBF F S p PBL sa RNG).
Local Abbreviation FBM := BtA_18.FBM.
Local Abbreviation CIN := (BtA_18.CIN F mem0 S p PBL sp).
Local Abbreviation GCB := (BtA_18.GCB S sa t).
Local Abbreviation X0 := (BuildTree6u_1.X0 ds t).

(* the walk's writes up to __asan_memset, and all of them *)
Definition W0 (FBa : Z) : franges := [(S, dsl_SIZE); (sa, 184); (FBa, 96); (SHF FBa, 12)].
Definition WW (FBa SPC : Z) : franges :=
  [(S, dsl_SIZE); (sa, 184); (FBa, 96); (SHF FBa, 12); (SPC - Callee6a.AM_STK, Callee6a.AM_STK)].
(* the registers the walk may change: all but sp, gp, tp and s0 *)
Definition CLOBW : list reg :=
  [1; 5; 6; 7; 9; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.

(* the shadow of a client range apart from the frame misses every range the walk writes *)
Lemma ww_disj : forall FBa SPC X n, FBF FBa -> sp - BT_FRAME6a <= SPC - Callee6a.AM_STK -> SPC <= sa ->
  amem_rng X n -> 0 < n -> apz X n FBa 96 -> disj_franges (WW FBa SPC) (shadow_of X) (Z.of_nat (nshz X n)).
Proof.
  intros FBa SPC X n HFB0 HW1 HW2 HAX Hn HXF.
  pose proof HFB0 as (H32 & Himg & HAFB & _).
  pose proof HAS as HS'. pose proof HAF as HF'. pose proof Hsa as Hsa'.
  unfold amem_rng, SHB, HIGHMEM_LO, BT_FRAME6a, dsl_SIZE, Callee6a.AM_STK in *.
  assert (NE : Z.of_nat (nshz X n) = Z.shiftr (X + n - 1) 3 - Z.shiftr X 3 + 1).
  { unfold nshz. rewrite Z2Nat.id; [reflexivity|]. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    Z.div_mod_to_equations. lia. }
  intros x Hx Hin. rewrite NE in Hx. unfold shadow_of, SHB in Hx. rewrite !Z.shiftr_div_pow2 in Hx by lia.
  change (2 ^ 3) with 8 in Hx.
  assert (B1 : 2147450880 <= x < 2147450880 + 2 ^ 44) by (Z.div_mod_to_equations; lia).
  unfold WW in Hin. cbn [in_franges] in Hin. unfold dsl_SIZE, Callee6a.AM_STK in Hin.
  destruct Hin as [Hi|[Hi|[Hi|[Hi|[Hi|[]]]]]]; try lia.
  unfold apz in HXF. change (2 ^ 3) with 8 in Hi. Z.div_mod_to_equations. lia.
Qed.

(* the walk's writes are all apart from the image *)
Lemma w0_noimg : forall FBa, FBF FBa -> HIGHMEM_LO <= sp - BT_FRAME6a ->
  forall x, in_franges (W0 FBa) x -> ~ (DKBase6a.IMG6A_LO <= x < DKBase6a.IMG6A_HI).
Proof.
  intros FBa HFB0 HHM x Hin Hx.
  pose proof HFB0 as (H32 & Himg & _). pose proof Hsa as Hsa'. pose proof Hcf as (Hsp' & _).
  unfold DKBase6a.IMG6A_LO, DKBase6a.IMG6A_HI, HIGHMEM_LO, BT_FRAME6a in *.
  unfold W0 in Hin. cbn [in_franges] in Hin.
  destruct Hin as [Hi|[Hi|[Hi|[Hi|[]]]]].
  - exact (HIMG x (HFS x Hi) ltac:(lia)).
  - lia.
  - lia.
  - change (2 ^ 3) with 8 in Hi. Z.div_mod_to_equations. lia.
Qed.

(* the spills across __asan_memset's writes *)
Lemma locg_keep_w : forall m m' Fv FBa mc SPC,
  agree_out [(S, dsl_SIZE); (SPC - Callee6a.AM_STK, Callee6a.AM_STK)] m m' -> SPC <= sa ->
  LOCG m Fv FBa mc -> LOCG m' Fv FBa mc.
Proof.
  intros m m' Fv FBa mc SPC HAG HW HL.
  pose proof Hcf as (Hsp' & _ & _ & HfS & _). pose proof Hsa as Hsa'.
  unfold BT_FRAME6a, dsl_SIZE in Hsp', HfS.
  assert (Ho : forall a v, sa <= a -> a + 8 <= sa + 184 -> cell s6a_segs m a 8 v -> cell s6a_segs m' a 8 v).
  { intros a v Ha1 Ha2 Hc. apply (cell_agree_out s6a_segs _ m m' a 8 v HAG); [| lia | cbn; lia | exact Hc].
    intros x Hx [H|[H|[]]]; cbn [fst snd] in H; unfold Callee6a.AM_STK, dsl_SIZE in *; lia. }
  destruct HL as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & D1 & D2 & D3 & D4 & D5 & D6 & D7).
  repeat split; (apply Ho; [lia | lia | assumption]).
Qed.

(* the state's window across a run: its shadow stays writable *)
Lemma rwin_grow : forall m m' n, DeflKitA6a.rwin m S n -> mem_grows m m' -> DeflKitA6a.rwin m' S n.
Proof.
  intros m m' n (Ha & RLO & RHI & H1 & H2 & H3 & H4 & H4' & H5) G.
  split; [exact Ha|]. exists RLO, RHI. repeat (split; [assumption|]).
  unfold ShadowWrA.shw in *. eapply Frame.wr_at_transport; [exact H5|].
  apply ShadowKitA.wmono_grow. exact G.
Qed.

Lemma exec_grows : forall ms ms', Exec.msteps s6a_segs ms ms' -> mem_grows (ms_mem ms) (ms_mem ms').
Proof.
  intros ms ms' H. induction H as [ms|ms ms1 ms2 [_ Hs] _ IH]; [apply mem_grows_refl|].
  eapply mem_grows_trans; [exact (MstepsGrows.step_mem_grows s6a_segs _ _ Hs) | exact IH].
Qed.

Lemma grows_of : forall R1 R2 pc1 pc2 m1 m2,
  mstepsF s6a_segs RNG (mkst R1 pc1 m1 s6a_rom) (mkst R2 pc2 m2 s6a_rom) -> mem_grows m1 m2.
Proof.
  intros R1 R2 pc1 pc2 m1 m2 H. exact (exec_grows _ _ (mstepsF_msteps s6a_segs RNG _ _ H)).
Qed.

Lemma ag_step : forall (W G : franges) m1 m2 m3, agree_out W m1 m2 -> agree_out G m2 m3 ->
  (forall x, in_franges G x -> in_franges W x) -> agree_out W m1 m3.
Proof.
  intros W G m1 m2 m3 H1 H2 HG. eapply agree_out_trans; [exact H1|]. eapply agree_out_weaken; [exact H2 | exact HG].
Qed.

Lemma disj_weaken : forall (W G : franges) a n, disj_franges W a n ->
  (forall x, in_franges G x -> in_franges W x) -> disj_franges G a n.
Proof. intros W G a n H HG x Hx Hin. exact (H x Hx (HG x Hin)). Qed.

(* a register fact through a block's frame, or dropped *)
Ltac carry Hfr R :=
  repeat match goal with
  | H : getr R ?r = _ |- _ => first [ rewrite <- (Hfr r) in H by reflexivity | clear H ]
  end.
Ltac rsplit :=
  repeat match goal with
  | H : getr _ _ = _ /\ _ |- _ => let H1 := fresh "G" in destruct H as [H1 H]
  | H : (getr _ _ = _ /\ _) /\ _ |- _ => let H1 := fresh "G" in destruct H as [H1 H]
  end.
Ltac runf H :=
  unfold BtA_1.L1REGS, BtA_1.P2REGS, BtA_3.DREGS, BtA_3.Q0REGS, BtA_4.QPRE, BtA_5.MREGS, BtA_10.G1REGS,
    BtA_10.G3REGS, BtA_12.GLR, BtA_12.GBASE, BtA_12.GLL, BtA_12.GLB, BtA_12.GLX, BtA_16.H1O, BtA_16.H1C,
    BtA_17.O3, BtA_17.OB, BtA_18.GCB in H.
Ltac rprove := repeat split; assumption.
Ltac fw Hfr := let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [|exact Hr]; reflexivity.
Ltac incl := let x := fresh "x" in let Hx := fresh "Hx" in
  intros x Hx; unfold W0, WW, BtA_1.WP2, BtA_1.GB, BtA_18.GC, Callee6a.AM_STK, dsl_SIZE in Hx |- *;
  cbn [in_franges] in Hx |- *; clear - Hx; lia.

(* the static data's places (t's cases) *)
Lemma SDA_rngA : AddrA.d_static_l_desc <= SDAa t /\ SDAa t + 32 <= (addr! (AddrA.d_static_bl_desc + 0x20)).
Proof. clear - t. destruct t; cbn; unfold SDL_A, SDD_A, SDB_A; lia. Qed.
Lemma EXP_rngW : AddrA.d_extra_lbits <= EXP R6a t /\ EXP R6a t + 4 * (E - BASE) <= (addr! (AddrA.d_extra_blbits + 0x4c)) /\ 19 <= E - BASE.
Proof. clear - t. destruct t; cbn; unfold L_CODES, D_CODES, BL_CODES, LITERALS, LENGTH_CODES; lia. Qed.
Lemma slen_posA : 1 <= BtA_2.slenA t.
Proof. clear - t. destruct t; cbn; unfold SDL_A, SDD_A, SDB_A; lia. Qed.

  Lemma bt_walk_tailA : forall (regs : bvmap 5 word)
      (FBa Fv SPC : Z)
      (RFC0 : forall i : Z, 0 <= i < tsize t -> 0 <= arr_get (tree_fc ds t) i < 65536)
      (ROL0 : 0 <= ds_opt_len ds < 2 ^ 64)
      (RSL0 : 0 <= ds_static_len ds < 2 ^ 64)
      (DL1 HP1 : arr)
      (HL1 : Z)
      (DP1 : arr)
      (mc1 : Z)
      (FC2 HP2 : arr)
      (HL2 : Z)
      (DP2 : arr)
      (OL2 SL2 mc2 : Z)
      (Hheap3 : forall i : Z, 1 <= i <= HL2 -> 0 <= heap_get (U FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) i < tsize t)
      (Hdepth3 : forall i : Z, 0 <= i < 573 -> 0 <= depth_get (U FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) i < 256)
      (Hfreq3 : forall i : Z, 0 <= i < tsize t -> 0 <= Freq (U FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t i < 65536)
      (HP4 : arr)
      (HS4 : (forall h : Z, ds_heap_max (heap_set (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1))) (heap_get (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1)) SMALLEST)) + 1 <= h < HEAP_SIZE -> 0 <= heap_get (heap_set (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1))) (heap_get (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1)) SMALLEST)) h < tsize t) /\ (forall i : Z, 0 <= i < tsize t -> 0 <= arr_get (tree_dl (heap_set (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1))) (heap_get (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1)) SMALLEST)) t) i < 65536) /\ gb1_ok t mc2 573 (set_Len (set_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1))) (heap_get (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1)) SMALLEST)) (arr_fill (ds_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1))) (heap_get (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1)) SMALLEST))) 0 (MAX_BITS + 1) 0)) t (heap_get (set_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1))) (heap_get (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1)) SMALLEST)) (arr_fill (ds_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1))) (heap_get (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1)) SMALLEST))) 0 (MAX_BITS + 1) 0)) (ds_heap_max (set_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1))) (heap_get (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1)) SMALLEST)) (arr_fill (ds_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1))) (heap_get (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1)) SMALLEST))) 0 (MAX_BITS + 1) 0)))) 0) (ds_heap_max (set_Len (set_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1))) (heap_get (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1)) SMALLEST)) (arr_fill (ds_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1))) (heap_get (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1)) SMALLEST))) 0 (MAX_BITS + 1) 0)) t (heap_get (set_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1))) (heap_get (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1)) SMALLEST)) (arr_fill (ds_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1))) (heap_get (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1)) SMALLEST))) 0 (MAX_BITS + 1) 0)) (ds_heap_max (set_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1))) (heap_get (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1)) SMALLEST)) (arr_fill (ds_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1))) (heap_get (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1)) SMALLEST))) 0 (MAX_BITS + 1) 0)))) 0) + 1) 0 /\ (let '(s10, ovf) := gen_bitlen_loop1 573 (set_Len (set_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1))) (heap_get (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1)) SMALLEST)) (arr_fill (ds_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1))) (heap_get (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1)) SMALLEST))) 0 (MAX_BITS + 1) 0)) t (heap_get (set_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1))) (heap_get (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1)) SMALLEST)) (arr_fill (ds_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1))) (heap_get (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1)) SMALLEST))) 0 (MAX_BITS + 1) 0)) (ds_heap_max (set_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1))) (heap_get (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1)) SMALLEST)) (arr_fill (ds_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1))) (heap_get (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1)) SMALLEST))) 0 (MAX_BITS + 1) 0)))) 0) t mc2 BASE ML (ds_heap_max (set_Len (set_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1))) (heap_get (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1)) SMALLEST)) (arr_fill (ds_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1))) (heap_get (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1)) SMALLEST))) 0 (MAX_BITS + 1) 0)) t (heap_get (set_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1))) (heap_get (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1)) SMALLEST)) (arr_fill (ds_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1))) (heap_get (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1)) SMALLEST))) 0 (MAX_BITS + 1) 0)) (ds_heap_max (set_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1))) (heap_get (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1)) SMALLEST)) (arr_fill (ds_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1))) (heap_get (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1)) SMALLEST))) 0 (MAX_BITS + 1) 0)))) 0) + 1) 0 in ovf <> 0 -> gb2_ok ML 573 s10 ovf /\ gb3_ok t mc2 (Z.to_nat ML) (gen_bitlen_loop2 573 s10 ML ovf) ML HEAP_SIZE) /\ forall i : Z, 0 <= i <= mc2 -> 0 <= Len (gen_bitlen (heap_set (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1))) (heap_get (set_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) (ds_heap_max (build_tree_loop4 573 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t E) - 1)) SMALLEST)) t) t i <= 15)
      (HSD : shz0 s6a_segs mem (SDAa t) 32)
      (HST : STP R6a t <> 0 -> shz0 s6a_segs mem (STP R6a t) (4 * BtA_2.slenA t))
      (HEX : shz s6a_segs mem (EXP R6a t) (4 * (E - BASE)))
      (HRT : RtCellsA.rt_cellsA mem)
      (HMI : Mem.mem_inv s6a_segs mem)
      (HRW : DeflKitA6a.rwin mem S dsl_SIZE)
      (HWS : CalleeF6a.win_shad_rng RNG S dsl_SIZE)
      (HSK : stk_shz0 s6a_segs mem SPC Callee6a.AM_STK)
      (HDW : disj_franges (W0 FBa) (shadow_of (SPC - Callee6a.AM_STK)) (Z.of_nat (nshz (SPC - Callee6a.AM_STK) Callee6a.AM_STK)))
      (HSP1 : sp - BT_FRAME6a <= SPC - Callee6a.AM_STK)
      (HSP2 : SPC <= sa)
      (HHM : HIGHMEM_LO <= sp - BT_FRAME6a)
      (HFB0 : FBF FBa)
      (HFM : FBM mem FBa)
      (HRI : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo))
      (HRD : rng RNG (SHF AddrA.d_static_l_desc) 25)
      (HRT2 : rng RNG (shadow_of AddrA.d__dist_code) 425)
      (R0 R1 R2 R3 R4 R5 : bvmap 5 word)
      (P25 : getr R5 25 = zw FBa)
      (P9 : getr R5 9 = zw sa)
      (P26 : getr R5 26 = zw 2147450880)
      (P2 : getr R5 2 = zw SPC)
      (HFv : 0 <= Fv < 2 ^ 64)
      (He : 19 <= E <= 286)
      (Hte : tsize t = 2 * E + 1)
      (Htt' : 212 <= toff t /\ toff t + 4 * tsize t <= 2904 /\ 1 <= tsize t <= 573)
      (Hml : 7 <= ML <= 15)
      (Hsa' : sa mod 32 = 0 /\ sp - 320 <= sa <= sp - 288)
      (Hsp' : BT_FRAME6a <= sp <= 2 ^ 63)
      (HFf : sub_franges F (sp - BT_FRAME6a) BT_FRAME6a)
      (MF0 : mapped mem (sp - BT_FRAME6a) BT_FRAME6a)
      (HfS : S + dsl_SIZE <= sp - BT_FRAME6a \/ sp <= S)
      (HfP : PB + PBL <= sp - BT_FRAME6a \/ sp <= PB)
      (HTL : tree_lens ds)
      (LFC0 : arr_len (tree_fc ds t) = tsize t)
      (LDL0 : arr_len (tree_dl ds t) = tsize t)
      (LBC0 : arr_len (ds_bl_count ds) = 16)
      (LHP0 : arr_len (ds_heap ds) = 573)
      (LDP0 : arr_len (ds_depth ds) = 573)
      (H32 : FBa mod 32 = 0)
      (Himg : AddrA.img_hi <= FBa)
      (HAFB : amem_rng FBa 96)
      (Ap1 : apz S 5968 FBa 96)
      (Ap2 : apz PB PBL FBa 96)
      (Ap3 : apz FBa 96 sa 184)
      (Ap4 : apz S 5968 (SHF FBa) 12)
      (Ap5 : apz PB PBL (SHF FBa) 12)
      (HFB : sub_franges F FBa 96)
      (HFBs : sub_franges F (SHF FBa) 12)
      (RFB : rng RNG FBa 96)
      (RFBs : rng RNG (SHF FBa) 12)
      (MFB : mapped mem FBa 96)
      (MFS : mapped mem (SHF FBa) 12)
      (HFBa : 0 <= FBa < 2 ^ 63)
      (RSD : AddrA.d_static_l_desc <= SDAa t /\ SDAa t + 32 <= (addr! (AddrA.d_static_bl_desc + 0x20)))
      (REX : AddrA.d_extra_lbits <= EXP R6a t /\ EXP R6a t + 4 * (E - BASE) <= (addr! (AddrA.d_extra_blbits + 0x4c)) /\ 19 <= E - BASE)
      (RSL1 : 1 <= BtA_2.slenA t)
      (DSD : disj_franges (WW FBa SPC) (shadow_of (SDAa t)) (Z.of_nat (nshz (SDAa t) 32)))
      (DST : STP R6a t <> 0 -> disj_franges (WW FBa SPC) (shadow_of (STP R6a t)) (Z.of_nat (nshz (STP R6a t) (4 * BtA_2.slenA t))))
      (DEX : disj_franges (WW FBa SPC) (shadow_of (EXP R6a t)) (Z.of_nat (nshz (EXP R6a t) (4 * (E - BASE)))))
      (DSS : disj_franges (WW FBa SPC) (shadow_of S) (Z.of_nat (nshz S dsl_SIZE)))
      (E0 : set_heap_max (set_heap_len ds 0) HEAP_SIZE = X0)
      (m1 : word -> option byte)
      (Hms0 : mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0xac)) : word) mem s6a_rom) (mkst R0 ((waddr! (AddrA.f_build_tree + 0x254)) : word) m1 s6a_rom))
      (HC0 : CI m1 m1 X0)
      (G14 : getr R5 11 = zw (S + 5300))
      (G15 : getr R5 28 = zw (SHF (S + 5300)))
      (G16 : getr R5 26 = zw 2147450880)
      (HLOC : LOC m1 Fv FBa)
      (G : getr R5 9 = zw sa)
      (G0 : getr R5 18 = zw T)
      (G2 : getr R5 20 = zw (S + 5912))
      (G3 : getr R5 24 = zw (S + 5304))
      (G4 : getr R5 30 = zw (SHF (S + 5304)))
      (G5 : getr R5 25 = zw FBa)
      (HP0 : getr R5 29 = zw E)
      (HAG0 : agree_out (WP2 S sa FBa) mem m1)
      (Hfr0 : forall r : reg, reg_in r CLOBP2 = false -> getr R0 r = getr regs r)
      (W01 : agree_out (W0 FBa) mem m1)
      (WW1 : agree_out (WW FBa SPC) mem m1)
      (HZ1 : shz0 s6a_segs m1 S dsl_SIZE)
      (HZT1 : STP R6a t <> 0 -> shz0 s6a_segs m1 (STP R6a t) (4 * BtA_2.slenA t))
      (m2 : word -> option byte)
      (E1 : build_tree_loop1 (Z.to_nat E) (U (tree_fc ds t) (tree_dl ds t) (ds_heap ds) 0 573 (ds_depth ds) (ds_bl_count ds) (ds_opt_len ds) (ds_static_len ds) (max_code ds t)) t E 0 (-1) = (U (tree_fc ds t) DL1 HP1 HL1 573 DP1 (ds_bl_count ds) (ds_opt_len ds) (ds_static_len ds) (max_code ds t), mc1))
      (Hms1 : mstepsF s6a_segs RNG (mkst R0 ((waddr! (AddrA.f_build_tree + 0x254)) : word) m1 s6a_rom) (mkst R1 ((waddr! (AddrA.f_build_tree + 0x318)) : word) m2 s6a_rom))
      (HC1 : CI m1 m2 (U (tree_fc ds t) DL1 HP1 HL1 573 DP1 (ds_bl_count ds) (ds_opt_len ds) (ds_static_len ds) (max_code ds t)))
      (G18 : getr R5 11 = zw (S + 5300))
      (G19 : getr R5 28 = zw (SHF (S + 5300)))
      (G20 : getr R5 26 = zw 2147450880)
      (Hhl1 : 0 <= HL1 <= E)
      (LDL1 : arr_len DL1 = tsize t)
      (LHP1 : arr_len HP1 = 573)
      (LDP1 : arr_len DP1 = 573)
      (Hinv1 : mc1 = -1 /\ HL1 = 0 \/ 0 <= mc1 < E /\ 1 <= HL1)
      (Hfr1 : forall r : reg, reg_in r CLOB1 = false -> getr R1 r = getr R0 r)
      (m3 : word -> option byte)
      (E2 : build_tree_loop2 2 (U (tree_fc ds t) DL1 HP1 HL1 573 DP1 (ds_bl_count ds) (ds_opt_len ds) (ds_static_len ds) (max_code ds t)) t mc1 = (U FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 (max_code ds t), mc2))
      (Hms2 : mstepsF s6a_segs RNG (mkst R1 ((waddr! (AddrA.f_build_tree + 0x318)) : word) m2 s6a_rom) (mkst R2 ((waddr! (AddrA.f_build_tree + 0x334)) : word) m3 s6a_rom))
      (HC2 : CI m1 m3 (U FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 (max_code ds t)))
      (G8 : getr R5 9 = zw sa)
      (G9 : getr R5 26 = zw 2147450880)
      (G10 : getr R5 25 = zw FBa)
      (G12 : getr R5 28 = zw (SHF (S + 5300)))
      (G13 : getr R5 11 = zw (S + 5300))
      (G17 : getr R5 18 = zw T)
      (G22 : getr R5 20 = zw (S + 5912))
      (G23 : getr R5 24 = zw (S + 5304))
      (G24 : getr R5 30 = zw (SHF (S + 5304)))
      (HD2 : getr R5 29 = zw E)
      (Hhl2 : 2 <= HL2 <= E)
      (Hmc2 : 0 <= mc2 < E)
      (LFC2 : arr_len FC2 = tsize t)
      (LHP2 : arr_len HP2 = 573)
      (LDP2 : arr_len DP2 = 573)
      (ROL2 : 0 <= OL2 < 2 ^ 64)
      (RSL2 : 0 <= SL2 < 2 ^ 64)
      (Hfr2 : forall r : reg, reg_in r BtA_22.CLOBPK = false -> getr R2 r = getr R1 r)
      (PQ2 : BuildTree6u_pq.PQ t HL2 HP2)
      (RDP2 : forall i : Z, 0 <= i < 573 -> 0 <= arr_get DP2 i < 256)
      (RFC2 : forall i : Z, 0 <= i < tsize t -> 0 <= arr_get FC2 i < 65536)
      (m4 : word -> option byte)
      (Hms3 : mstepsF s6a_segs RNG (mkst R2 ((waddr! (AddrA.f_build_tree + 0x334)) : word) m3 s6a_rom) (mkst R3 ((waddr! (AddrA.f_build_tree + 0x39c)) : word) m4 s6a_rom))
      (HC3 : CI m4 m4 (U FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2))
      (HZ4 : shz0 s6a_segs m4 S dsl_SIZE)
      (HLOC4 : LOC m4 Fv FBa)
      (HL34 : LOC3 m4 FBa mc2)
      (G7 : getr R5 5 = zw 1)
      (G25 : getr R5 27 = zw (S + 3008))
      (G28 : getr R5 9 = zw sa)
      (G29 : getr R5 26 = zw 2147450880)
      (G30 : getr R5 25 = zw FBa)
      (G31 : getr R5 28 = zw (SHF (S + 5300)))
      (G32 : getr R5 11 = zw (S + 5300))
      (G33 : getr R5 18 = zw T)
      (G35 : getr R5 20 = zw (S + 5912))
      (G36 : getr R5 24 = zw (S + 5304))
      (G37 : getr R5 30 = zw (SHF (S + 5304)))
      (HQ3 : getr R5 29 = zw E)
      (HAG3 : agree_out [(S, dsl_SIZE); (sa, 184)] m3 m4)
      (Hfr3 : forall r : reg, reg_in r BtA_3.CLOBD = false -> getr R3 r = getr R2 r)
      (W04 : agree_out (W0 FBa) mem m4)
      (Hdiv : 1 <= HL2 / 2 /\ HL2 / 2 * 2 <= HL2)
      (m5 : word -> option byte)
      (E4 : build_tree_loop3 (Z.to_nat (HL2 / 2)) (U FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (HL2 / 2) = U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2)
      (Hms4 : mstepsF s6a_segs RNG (mkst R3 ((waddr! (AddrA.f_build_tree + 0x39c)) : word) m4 s6a_rom) (mkst R4 ((waddr! (AddrA.f_build_tree + 0x68c)) : word) m5 s6a_rom))
      (HC4 : CI m4 m5 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2))
      (PQ4 : BuildTree6u_pq.PQ t HL2 HP4)
      (LHP4 : arr_len HP4 = 573)
      (G6 : getr R5 5 = zw 1)
      (G26 : getr R5 27 = zw (S + 3008))
      (G27 : getr R5 11 = zw (S + 5300))
      (G34 : getr R5 28 = zw (SHF (S + 5300)))
      (G38 : getr R5 26 = zw 2147450880)
      (G39 : getr R5 18 = zw T)
      (HQ4 : getr R5 9 = zw sa)
      (Hfr4 : forall r : reg, reg_in r BtA_4.CLOBQA = false -> getr R4 r = getr R3 r)
      (m6 : word -> option byte)
      (Hms5 : mstepsF s6a_segs RNG (mkst R4 ((waddr! (AddrA.f_build_tree + 0x68c)) : word) m5 s6a_rom) (mkst R5 ((waddr! (AddrA.f_build_tree + 0x6d4)) : word) m6 s6a_rom))
      (HC5 : CI m6 m6 (U FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2))
      (HZ6 : shz0 s6a_segs m6 S dsl_SIZE)
      (HLOC6 : LOC m6 Fv FBa)
      (HL36 : LOC3 m6 FBa mc2)
      (G1 : getr R5 15 = zw HL2)
      (G11 : getr R5 29 = zw E)
      (G21 : getr R5 13 = zw (S + 3012))
      (G40 : getr R5 6 = zw (SHF (S + 3012)))
      (G41 : getr R5 12 = zw 1)
      (G42 : getr R5 7 = zw (S + 5308))
      (G43 : getr R5 27 = zw (S + 3008))
      (G44 : getr R5 18 = zw T)
      (G45 : getr R5 26 = zw 2147450880)
      (G46 : getr R5 28 = zw (SHF (S + 5300)))
      (G47 : getr R5 11 = zw (S + 5300))
      (G48 : getr R5 9 = zw sa)
      (G49 : getr R5 24 = zw (S + 5304))
      (HM5 : getr R5 30 = zw (SHF (S + 5304)))
      (HAG5 : agree_out [(S, dsl_SIZE); (sa, 184)] m5 m6)
      (Hfr5 : forall r : reg, reg_in r BtA_10.CLOBM = false -> getr R5 r = getr R4 r)
      (W06 : agree_out (W0 FBa) mem m6),
    exists (R : bvmap 5 word) (m' : word -> option byte) (mc : Z), mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0xac)) : word) mem s6a_rom) (mkst R ((waddr! (AddrA.f_build_tree + 0x1928)) : word) m' s6a_rom) /\ CIN FBa m' m' (build_tree ds t) /\ LOCG m' Fv FBa mc /\ FBM m' FBa /\ GCB R FBa mc /\ agree_out (WW FBa SPC) mem m' /\ stk_shz0 s6a_segs m' SPC Callee6a.AM_STK /\ forall r : reg, reg_in r CLOBW = false -> getr R r = getr regs r.
  Proof.
    intros regs FBa Fv SPC RFC0 ROL0 RSL0 DL1 HP1 HL1 DP1 mc1 FC2 HP2 HL2 DP2 OL2 SL2 mc2 Hheap3 Hdepth3 Hfreq3 HP4 HS4 HSD HST HEX HRT HMI HRW HWS HSK HDW HSP1 HSP2 HHM HFB0 HFM HRI HRD HRT2 R0 R1 R2 R3 R4 R5 P25 P9 P26 P2 HFv He Hte Htt' Hml Hsa' Hsp' HFf MF0 HfS HfP HTL LFC0 LDL0 LBC0 LHP0 LDP0 H32 Himg HAFB Ap1 Ap2 Ap3 Ap4 Ap5 HFB HFBs RFB RFBs MFB MFS HFBa RSD REX RSL1 DSD DST DEX DSS E0 m1 Hms0 HC0 G14 G15 G16 HLOC G G0 G2 G3 G4 G5 HP0 HAG0 Hfr0 W01 WW1 HZ1 HZT1 m2 E1 Hms1 HC1 G18 G19 G20 Hhl1 LDL1 LHP1 LDP1 Hinv1 Hfr1 m3 E2 Hms2 HC2 G8 G9 G10 G12 G13 G17 G22 G23 G24 HD2 Hhl2 Hmc2 LFC2 LHP2 LDP2 ROL2 RSL2 Hfr2 PQ2 RDP2 RFC2 m4 Hms3 HC3 HZ4 HLOC4 HL34 G7 G25 G28 G29 G30 G31 G32 G33 G35 G36 G37 HQ3 HAG3 Hfr3 W04 Hdiv m5 E4 Hms4 HC4 PQ4 LHP4 G6 G26 G27 G34 G38 G39 HQ4 Hfr4 m6 Hms5 HC5 HZ6 HLOC6 HL36 G1 G11 G21 G40 G41 G42 G43 G44 G45 G46 G47 G48 G49 HM5 HAG5 Hfr5 W06.
  (* ---- +0x6d4 .. +0xef8: the main loop ---- *)
  destruct (BtA_9.e_loopA F mem0 mem S p PBL ds ra sp sa t RNG HH (ds_bl_count ds) OL2 SL2 mc2 573%nat R5 m6 m6
              FC2 DL1 HP4 HL2 573 DP2 E HC5 HZ6 PQ4 LHP4 (conj RFC2 (conj RDP2 (conj LFC2 LDP2))) LDL1
              ltac:(unfold BtA_5.MREGS; rprove) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
    as (R6 & m7 & FC5 & DL5 & HP5 & K & DP5 & E5 & Hms6 & HC6 & PQ6 & LHP6 & HRN6 & LDL6 & HR6 & EK & Hfr6).
  rewrite E5 in HS4.
  rewrite !(bt_heap_max ds t), !(bt_set_heap_max ds t), !(bt_heap_max ds t) in HS4. unfold SMALLEST in HS4.
  rewrite !(bt_heap_get ds t), !(bt_heap_set ds t) in HS4.
  pose proof HRN6 as (RFC6 & RDP6 & LFC6 & LDP6).
  assert (Rh1 : 0 <= arr_get HP5 1 < tsize t) by (apply PQ6; lia).
  rewrite !(bt_heap_max ds t) in HS4.
  destruct HS4 as (PQH & RDL5 & HSg).
  rewrite !(bt_tree_dl ds t) in RDL5.
  rewrite !(bt_bl_count ds t), !(bt_set_bl_count ds t) in HSg. change (MAX_BITS + 1) with 16 in HSg.
  rewrite !(bt_heap_max ds t), !(bt_heap_get ds t) in HSg.
  rewrite (arr_get_set HP5 (K - 1) (K - 1)) in HSg. unfold arr_inb in HSg. rewrite LHP6 in HSg.
  replace ((K - 1 =? K - 1) && ((0 <=? K - 1) && (K - 1 <? 573))) with true in HSg
    by (symmetry; rewrite !Bool.andb_true_iff, Z.eqb_eq, Z.leb_le, Z.ltb_lt; lia).
  rewrite !(bt_set_Len ds t) in HSg. rewrite !(bt_heap_max ds t) in HSg. replace (K - 1 + 1) with K in HSg by lia.
  destruct HSg as (HOK1 & HS10).
  assert (HK' : 2 <= K <= 571) by lia. assert (HK'' : 1 <= K <= 573) by lia.
  assert (PQH' : forall h, K <= h < 573 -> 0 <= arr_get (arr_set HP5 (K - 1) (arr_get HP5 1)) h < tsize t).
  { intros h Hh. pose proof (PQH h ltac:(unfold HEAP_SIZE, L_CODES, LITERALS, LENGTH_CODES; lia)) as X.
    rewrite bt_heap_get in X. exact X. }
  set (HP' := arr_set HP5 (K - 1) (arr_get HP5 1)) in *.
  carry Hfr6 R5. runf HR6. rsplit.
  (* ---- +0xef8 .. +0xf3c: heap[          ] = heap[1] ---- *)
  destruct (BtA_10.g1A F mem0 mem S p PBL ds ra sp sa t RNG HH R6 m6 m7 FC5 DL5 HP5 K DP5 (ds_bl_count ds) OL2 SL2 mc2
              Fv FBa (E + HL2 - 1) HC6 HZ6 HLOC6 LHP6 ltac:(lia) ltac:(lia) ltac:(lia)
              ltac:(unfold BtA_5.MREGS; rprove))
    as (R7 & m8 & Hms7 & HC7 & HG7 & Hfr7).
  fold HP' in HC7.
  assert (W08 : agree_out (W0 FBa) mem m8).
  { eapply ag_step; [exact W06 | exact (proj1 (proj2 (proj2 HC7))) | incl]. }
  carry Hfr7 R6. runf HG7. rsplit.
  (* ---- +0xf3c .. __asan_memset: gen_bitlen's prologue ---- *)
  assert (HSD8 : shz0 s6a_segs m8 (SDAa t) 32).
  { apply (shz0_agree s6a_segs (W0 FBa) mem m8 (SDAa t) 32 W08); [eapply disj_weaken; [exact DSD | incl] | exact HSD]. }
  destruct (BtA_10.g3A F mem0 mem S p PBL ds ra sp sa t RNG HH R7 m6 m8 FC5 DL5 HP' 1 (K - 1) DP5 (ds_bl_count ds)
              OL2 SL2 mc2 Fv FBa mc2 HC7 HZ6 HLOC6 HL36 HSD8 ltac:(lia) HRD ltac:(unfold BtA_10.G1REGS; rprove))
    as (R8 & m9 & Hms8 & HC8 & HZ9 & HLG9 & HG8 & HAG8 & Hfr8).
  assert (W09 : agree_out (W0 FBa) mem m9) by (eapply ag_step; [exact W08 | exact HAG8 | incl]).
  carry Hfr8 R7. runf HG8. rsplit.
  (* ---- __asan_memset(&bl_count, 0, 32) ---- *)
  assert (Hms08 : mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0xac)) : word) mem s6a_rom)
                    (mkst R8 ((waddr! AddrA.f___asan_memset) : word) m9 s6a_rom)).
  { eapply mstepsF_trans; [exact Hms0|]. eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|].
    eapply mstepsF_trans; [exact Hms3|]. eapply mstepsF_trans; [exact Hms4|]. eapply mstepsF_trans; [exact Hms5|].
    eapply mstepsF_trans; [exact Hms6|]. eapply mstepsF_trans; [exact Hms7 | exact Hms8]. }
  pose proof (grows_of _ _ _ _ _ _ Hms08) as G09.
  destruct (BtA_11.gm_callA F mem0 mem S p PBL ds ra sp sa t RNG HH AMEMSET R8 m9 FC5 DL5 HP' 1 (K - 1) DP5
              (ds_bl_count ds) OL2 SL2 mc2 SPC HC8 HZ9 LBC0
              (DeflKitA6a.rt_cellsA_agree _ mem m9 HRT W09 (w0_noimg FBa HFB0 HHM))
              (proj1 DKBase6a.rom_local6a_mem_inv mem m9 HMI
                 ltac:(intros x Hx; apply W09; intro Hin; exact (w0_noimg FBa HFB0 HHM _ Hin Hx)))
              (rwin_grow mem m9 dsl_SIZE HRW G09)
              (stk_shz0_agree s6a_segs _ mem m9 SPC Callee6a.AM_STK W09 HDW HSK)
              HSP1 HSP2 HHM HWS ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption)
              ltac:(assumption))
    as (R9 & m10 & Hms9 & HC9 & HZ10 & HAG9 & HSK10 & G2' & Hfr9).
  assert (WW10 : agree_out (WW FBa SPC) mem m10).
  { eapply ag_step; [eapply ag_step; [apply agree_out_refl | exact W09 | incl] | exact HAG9 | incl]. }
  pose proof (locg_keep_w m9 m10 Fv FBa mc2 SPC HAG9 HSP2 HLG9) as HLG10.
  carry Hfr9 R8.
  set (BC' := arr_fill (ds_bl_count ds) 0 16 0) in *.
  (* ---- +0xff4 .. +0x10a4: tree[heap[heap_max]].Len = 0, gen_bitlen's loop set-up ---- *)
  assert (LHP' : arr_len HP' = 573) by (subst HP'; rewrite arr_len_set; exact LHP6).
  assert (Eh1 : arr_get HP' (K - 1) = arr_get HP5 1).
  { subst HP'. rewrite arr_get_set. unfold arr_inb. rewrite LHP6.
    replace ((K - 1 =? K - 1) && ((0 <=? K - 1) && (K - 1 <? 573))) with true
      by (symmetry; rewrite !Bool.andb_true_iff, Z.eqb_eq, Z.leb_le, Z.ltb_lt; lia). reflexivity. }
  destruct (BtA_12.hA F mem0 mem S p PBL ds ra sp sa t RNG HH R9 m10 m10 FC5 DL5 HP' 1 (K - 1) DP5 BC' OL2 SL2 mc2
              Fv FBa mc2 HC9 HZ10 HLG10 LHP' ltac:(lia) ltac:(rewrite Eh1; exact Rh1) HFBa
              ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption)
              ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption))
    as (R10 & m11 & Hms10 & HC10 & HGL10 & Hfr10).
  rewrite Eh1 in HC10. replace (K - 1 + 1) with K in HGL10 by lia.
  set (DL' := arr_set DL5 (arr_get HP5 1) (wrap16 0)) in *.
  assert (W0_11 : agree_out (W0 FBa) m10 m11) by (eapply ag_step; [apply agree_out_refl | exact (proj1 (proj2 (proj2 HC10))) | incl]).
  assert (GI0 : CI m10 m11 (U FC5 DL' HP' 1 (K - 1) DP5 BC' OL2 SL2 mc2)
                /\ (forall i, 0 <= i < tsize t -> 0 <= arr_get DL' i < 65536) /\ arr_len DL' = tsize t
                /\ (forall i, 0 <= i < 16 -> 0 <= arr_get BC' i < 65536) /\ arr_len BC' = 16
                /\ 0 <= OL2 < 2 ^ 64 /\ 0 <= SL2 < 2 ^ 64).
  { split; [exact HC10|]. split.
    { intros i Hi. subst DL'. rewrite arr_get_set. destruct (_ && _); [pose proof (wrap16_range' 0); lia | apply RDL5; exact Hi]. }
    split; [subst DL'; rewrite arr_len_set; exact LDL6|]. split.
    { intros i Hi. subst BC'. rewrite arr_get_fill. unfold arr_inb. rewrite LBC0.
      replace ((0 <=? i) && (i <? 0 + Z.max 0 16) && ((0 <=? i) && (i <? 16))) with true
        by (symmetry; rewrite !Bool.andb_true_iff, !Z.leb_le, !Z.ltb_lt; lia).
      lia. }
    split; [subst BC'; rewrite arr_len_fill; exact LBC0|]. split; [exact ROL2 | exact RSL2]. }
  assert (GIMG10 : shz s6a_segs m10 (EXP R6a t) (4 * (E - BASE))
                   /\ (STP R6a t <> 0 -> shz0 s6a_segs m10 (STP R6a t) (4 * BtA_2.slenA t))).
  { split.
    - apply (shz_agree s6a_segs _ mem m10 (EXP R6a t) (4 * (E - BASE)) ltac:(lia) ltac:(lia) WW10 DEX HEX).
    - intros Hs. exact (shz0_agree s6a_segs _ mem m10 _ _ WW10 (DST Hs) (HST Hs)). }
  carry Hfr10 R9. runf HGL10. rsplit.
  (* ---- +0x10a4 .. +0x1624 | +0x1268: gen_bitlen's first loop ---- *)
  destruct (BtA_15.g_loopA F mem0 mem S p PBL ds ra sp sa t RNG HH FC5 HP' 1 (K - 1) DP5 mc2 Fv FBa mc2 RFC6 LFC6 Hmc2
              ltac:(lia) LHP' (fun h Hh => PQH' h ltac:(lia)) 573%nat K R10 m10 m11 DL' BC' OL2 SL2 0 ltac:(lia) GI0 HZ10
              HLG10 GIMG10 HRT2 ltac:(lia) ltac:(lia) HOK1 ltac:(unfold BtA_12.GLR, BtA_12.GBASE; rprove))
    as (R11 & m12 & DL7 & BC7 & OL7 & SL7 & ovf & E7 & Hms11 & GI7 & HGL11 & Hovf & Hfr11).
  rewrite E7 in HS10. cbv beta iota in HS10. destruct HS10 as [HOK23 HLEN].
  assert (EGB0 : gen_bitlen (U FC5 DL5 HP' 1 (K - 1) DP5 (ds_bl_count ds) OL2 SL2 mc2) t
               = (if ovf =? 0 then U FC5 DL7 HP' 1 (K - 1) DP5 BC7 OL7 SL7 mc2
                  else gen_bitlen_loop3 (Z.to_nat ML) (gen_bitlen_loop2 573%nat (U FC5 DL7 HP' 1 (K - 1) DP5 BC7 OL7 SL7 mc2) ML ovf) t mc2 ML HEAP_SIZE)).
  { unfold gen_bitlen. rewrite !(bt_max_code ds t), !(bt_bl_count ds t), !(bt_set_bl_count ds t). change (MAX_BITS + 1) with 16.
    rewrite !(bt_heap_max ds t), !(bt_heap_get ds t). fold BC'. rewrite Eh1.
    rewrite !(bt_set_Len ds t), !(bt_heap_max ds t). replace (K - 1 + 1) with K by lia. fold DL'.
    rewrite E7. reflexivity. }
  carry Hfr11 R10. runf HGL11. rsplit.
  pose proof GI7 as (HC11 & _).
  assert (W0_12 : agree_out (W0 FBa) m10 m12) by (eapply ag_step; [apply agree_out_refl | exact (proj1 (proj2 (proj2 HC11))) | incl]).
  (* ---- the overflow fix-up when ovf <> 0: +0x1268 .. +0x1624 ---- *)
  assert (HPH : exists R12 m13 DL8 BC8 OL8,
            gen_bitlen (U FC5 DL5 HP' 1 (K - 1) DP5 (ds_bl_count ds) OL2 SL2 mc2) t = U FC5 DL8 HP' 1 (K - 1) DP5 BC8 OL8 SL7 mc2
            /\ mstepsF s6a_segs RNG (mkst R11 (if ovf =? 0 then ((waddr! (AddrA.f_build_tree + 0x1624)) : word)
                                            else ((waddr! (AddrA.f_build_tree + 0x1268)) : word)) m12 s6a_rom)
                       (mkst R12 ((waddr! (AddrA.f_build_tree + 0x1624)) : word) m13 s6a_rom)
            /\ CI m10 m13 (U FC5 DL8 HP' 1 (K - 1) DP5 BC8 OL8 SL7 mc2)
            /\ (forall i, 0 <= i < tsize t -> 0 <= arr_get DL8 i < 65536) /\ arr_len DL8 = tsize t
            /\ (forall i, 0 <= i < 16 -> 0 <= arr_get BC8 i < 65536) /\ arr_len BC8 = 16
            /\ getr R12 24 = zw (S + 2976) /\ getr R12 26 = zw 2147450880 /\ getr R12 9 = zw sa
            /\ getr R12 18 = zw T /\ getr R12 27 = zw FBa
            /\ (forall r : reg, reg_in r CLOBW = false -> getr R12 r = getr R11 r)).
  { rewrite EGB0. destruct (Z.eqb_spec ovf 0) as [Co|Co].
    - pose proof GI7 as (_ & RDL7 & LDL7 & RBC7 & LBC7 & _).
      exists R11, m12, DL7, BC7, OL7. split; [reflexivity|]. split; [apply mstepsF_refl|]. split; [exact HC11|].
      split; [exact RDL7|]. split; [exact LDL7|]. split; [exact RBC7|]. split; [exact LBC7|].
      split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [assumption|].
      intros r _; reflexivity.
    - specialize (HOK23 Co). destruct HOK23 as [HOK2 HOK3].
      pose proof GI7 as (_ & RDL7 & LDL7 & RBC7 & LBC7 & ROL7 & RSL7).
      destruct (BtA_16.p1_setupA F mem0 mem S p PBL ds ra sp sa t RNG HH FC5 DL7 HP' 1 (K - 1) DP5 OL7 SL7 mc2 Fv FBa mc2
                  R11 m10 m12 BC7 ovf HC11 HLG10 ltac:(lia) ltac:(lia) HFBa
                  ltac:(unfold BtA_12.GLR, BtA_12.GBASE; rprove))
        as (R12 & Hms12 & HH12 & Hfr12).
      destruct (BtA_16.p1_loopA F mem0 mem S p PBL ds ra sp sa t RNG HH FC5 DL7 HP' 1 (K - 1) DP5 OL7 SL7 mc2 FBa
                  573%nat R12 m10 m12 BC7 ovf ltac:(lia) HC11 HZ10 RBC7 LBC7 ltac:(lia) ltac:(lia) HFBa HOK2 HH12)
        as (R13 & m13 & BC8 & ovf' & E13 & Hms13 & HC13 & RBC8 & LBC8 & HH13 & Hfr13).
      rewrite E13 in HOK3 |- *.
      destruct (BtA_17.q2_entryA F mem0 mem S p PBL ds ra sp sa t RNG HH FC5 HP' 1 (K - 1) DP5 BC8 SL7 mc2 Fv FBa mc2 Hmc2
                  R13 m10 m13 DL7 OL7 ovf' (conj HC13 (conj RDL7 (conj LDL7 ROL7))) HLG10 HFBa HH13)
        as (R14 & Hms14 & HO14 & Hfr14).
      destruct (BtA_17.q2_loopA F mem0 mem S p PBL ds ra sp sa t RNG HH FC5 HP' 1 (K - 1) DP5 BC8 SL7 mc2 RFC6 LFC6 Hmc2
                  RBC8 LBC8 (Z.to_nat ML) ML R14 m10 m13 DL7 OL7 573 ltac:(lia) (conj HC13 (conj RDL7 (conj LDL7 ROL7)))
                  HZ10 ltac:(lia) ltac:(lia) HOK3 HO14)
        as (R15 & m15 & DL8 & OL8 & h' & E15 & Hms15 & GI15 & HO15 & Hfr15).
      pose proof GI15 as (HC15 & RDL8 & LDL8 & _).
      exists R15, m15, DL8, BC8, OL8. split; [exact E15|].
      split; [eapply mstepsF_trans; [exact Hms12|]; eapply mstepsF_trans; [exact Hms13|];
              eapply mstepsF_trans; [exact Hms14 | exact Hms15]|].
      split; [exact HC15|]. split; [exact RDL8|]. split; [exact LDL8|]. split; [exact RBC8|]. split; [exact LBC8|].
      runf HH12. runf HH13. runf HO14. runf HO15. rsplit.
      carry Hfr12 R11. carry Hfr13 R12. carry Hfr14 R13. carry Hfr15 R14.
      split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [assumption|].
      intros r Hr.
      rewrite (Hfr15 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
      rewrite (Hfr14 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
      rewrite (Hfr13 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
      apply Hfr12. eapply reg_in_sub; [|exact Hr]; reflexivity. }
  destruct HPH as (R12 & m13 & DL8 & BC8 & OL8 & EGB & Hms12 & HC13 & RDL8 & LDL8 & RBC8 & LBC8 & Q24 & Q26 & Q9 & Q18
                   & Q27 & Hfr12).
  carry Hfr12 R11.
  assert (W0_13 : agree_out (W0 FBa) m10 m13) by (eapply ag_step; [apply agree_out_refl | exact (proj1 (proj2 (proj2 HC13))) | incl]).
  assert (HLEN' : forall i, 0 <= i <= mc2 -> 0 <= arr_get DL8 i <= 15).
  { intros i Hi. pose proof (HLEN i Hi) as X. rewrite EGB, bt_Len in X. exact X. }
  assert (Hms013 : mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0xac)) : word) mem s6a_rom)
                     (mkst R12 ((waddr! (AddrA.f_build_tree + 0x1624)) : word) m13 s6a_rom)).
  { eapply mstepsF_trans; [exact Hms08|]. eapply mstepsF_trans; [exact Hms9|]. eapply mstepsF_trans; [exact Hms10|].
    eapply mstepsF_trans; [exact Hms11 | exact Hms12]. }
  pose proof (grows_of _ _ _ _ _ _ Hms013) as G013.
  assert (HFM13 : FBM m13 FBa) by (split; intros x Hx; apply G013; [apply MFB | apply MFS]; exact Hx).
  (* ---- +0x1624 .. +0x1928: gen_codes ---- *)
  destruct (BtA_21.c_phaseGA F mem0 mem S p PBL ds ra sp sa t RNG HH R12 m10 m13 FC5 DL8 HP' 1 (K - 1) DP5 BC8 OL8 SL7 mc2
              Fv FBa HC13 HZ10 HLG10 RBC8 LBC8 Hmc2 RDL8 LDL8 HLEN' LFC6 HFB0 HFM13 Q24 Q26 Q9 Q18 Q27)
    as (R13 & m14 & FC9 & E14 & Hms13 & HC14 & HLG14 & HFM14 & HGB14 & HAG14 & Hfr13).
  exists R13, m14, mc2.
  split; [eapply mstepsF_trans; [exact Hms013 | exact Hms13]|].
  split.
  { replace (build_tree ds t) with (U FC9 DL8 HP' 1 (K - 1) DP5 BC8 OL8 SL7 mc2); [exact HC14|].
    symmetry. unfold build_tree. rewrite E0. unfold BuildTree6u_1.X0. rewrite E1. cbv beta iota.
    rewrite E2. cbv beta iota. rewrite (bt_set_max_code ds t), !(bt_heap_len ds t), E4, E5.
    rewrite !(bt_heap_max ds t), !(bt_set_heap_max ds t), !(bt_heap_max ds t). unfold SMALLEST.
    rewrite !(bt_heap_get ds t), !(bt_heap_set ds t). fold HP'. rewrite EGB. exact E14. }
  split; [exact HLG14|]. split; [exact HFM14|]. split; [exact HGB14|].
  split.
  { eapply ag_step; [eapply ag_step; [exact WW10 | exact W0_13 | incl] | exact HAG14 | incl]. }
  split.
  { apply (stk_shz0_agree s6a_segs (W0 FBa) m10 m14 SPC Callee6a.AM_STK); [| exact HDW | exact HSK10].
    eapply ag_step; [exact W0_13 | exact HAG14 | incl]. }
  intros r Hr.
  rewrite (Hfr13 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr12 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr11 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr10 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr9 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr8 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr7 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr6 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr5 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr4 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr3 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr2 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr1 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  apply Hfr0. eapply reg_in_sub; [|exact Hr]; reflexivity.
  Qed.

Lemma bt_walkA : forall regs FBa Fv SPC,
  GenBitlenModel.bt_safe ds t ->
  shz0 s6a_segs mem (SDAa t) 32 -> (STP R6a t <> 0 -> shz0 s6a_segs mem (STP R6a t) (4 * BtA_2.slenA t)) ->
  shz s6a_segs mem (EXP R6a t) (4 * (E - BASE)) ->
  RtCellsA.rt_cellsA mem -> Mem.mem_inv s6a_segs mem -> DeflKitA6a.rwin mem S dsl_SIZE ->
  CalleeF6a.win_shad_rng RNG S dsl_SIZE ->
  StackA.stk_shz0 s6a_segs mem SPC Callee6a.AM_STK ->
  disj_franges (W0 FBa) (shadow_of (SPC - Callee6a.AM_STK)) (Z.of_nat (nshz (SPC - Callee6a.AM_STK) Callee6a.AM_STK)) ->
  sp - BT_FRAME6a <= SPC - Callee6a.AM_STK -> SPC <= sa -> HIGHMEM_LO <= sp - BT_FRAME6a ->
  FBF FBa -> FBM mem FBa ->
  rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) -> rng RNG (AddrA.d_static_l_desc / 2 ^ 3 + 2147450880) 25 ->
  rng RNG (shadow_of AddrA.d__dist_code) 425 ->
  getr regs 25 = zw FBa -> getr regs 15 = zw Fv -> getr regs 9 = zw sa -> getr regs 18 = zw (S + dsc_off t) ->
  getr regs 19 = zw S -> getr regs 26 = zw 2147450880 -> getr regs 2 = zw SPC -> 0 <= Fv < 2 ^ 64 ->
  exists R m' mc,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0xac)) : word) mem s6a_rom)
            (mkst R ((waddr! (AddrA.f_build_tree + 0x1928)) : word) m' s6a_rom)
    /\ CIN FBa m' m' (build_tree ds t) /\ LOCG m' Fv FBa mc /\ FBM m' FBa /\ GCB R FBa mc
    /\ agree_out (WW FBa SPC) mem m'
    /\ StackA.stk_shz0 s6a_segs m' SPC Callee6a.AM_STK
    /\ (forall r : reg, reg_in r CLOBW = false -> getr R r = getr regs r).
Proof.
  intros regs FBa Fv SPC HSAFE HSD HST HEX HRT HMI HRW HWS HSK HDW HSP1 HSP2 HHM HFB0 HFM HRI HRD HRT2
         P25 P15 P9 P18 P19 P26 P2 HFv.
  pose proof (BuildTree6u_1.elems_range t) as He. pose proof (BuildTree6u_1.tsize_elems t) as Hte.
  pose proof Htt as Htt'. pose proof (BuildTree6u_6.ml_range t) as Hml.
  pose proof Hsa as Hsa'.
  pose proof Hcf as (Hsp' & HFf & MF0 & HfS & HfP).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HBR0) as (_ & _ & HTL & _).
  pose proof (tree_lens_fc ds t HTL) as LFC0. pose proof (tree_lens_dl ds t HTL) as LDL0.
  pose proof HTL as (_ & _ & _ & _ & _ & _ & LBC0 & LHP0 & LDP0).
  pose proof HFB0 as (H32 & Himg & HAFB & Ap1 & Ap2 & Ap3 & Ap4 & Ap5 & HFB & HFBs & RFB & RFBs).
  pose proof HFM as (MFB & MFS).
  assert (HFBa : 0 <= FBa < 2 ^ 63) by (unfold amem_rng, SHB, HIGHMEM_LO in HAFB; lia).
  (* the walk's write summaries keep the image's shadow and the state's *)
  pose proof SDA_rngA as RSD. pose proof EXP_rngW as REX. pose proof slen_posA as RSL1.
  assert (DSD : disj_franges (WW FBa SPC) (shadow_of (SDAa t)) (Z.of_nat (nshz (SDAa t) 32))).
  { apply ww_disj; [exact HFB0 | exact HSP1 | exact HSP2 | unfold amem_rng, SHB; lia | lia | unfold apz; lia]. }
  assert (DST : STP R6a t <> 0 -> disj_franges (WW FBa SPC) (shadow_of (STP R6a t)) (Z.of_nat (nshz (STP R6a t) (4 * BtA_2.slenA t)))).
  { intros Hs. pose proof (BtA_2.STP_rodA t Hs) as RST.
    apply ww_disj; [exact HFB0 | exact HSP1 | exact HSP2 | unfold amem_rng, SHB; lia | lia | unfold apz; lia]. }
  assert (DEX : disj_franges (WW FBa SPC) (shadow_of (EXP R6a t)) (Z.of_nat (nshz (EXP R6a t) (4 * (E - BASE))))).
  { apply ww_disj; [exact HFB0 | exact HSP1 | exact HSP2 | unfold amem_rng, SHB; lia | lia | unfold apz; lia]. }
  assert (DSS : disj_franges (WW FBa SPC) (shadow_of S) (Z.of_nat (nshz S dsl_SIZE))).
  { apply ww_disj; [exact HFB0 | exact HSP1 | exact HSP2 | exact HAS | unfold dsl_SIZE; lia | exact Ap1]. }
  unfold GenBitlenModel.bt_safe in HSAFE. cbv zeta in HSAFE.
  destruct HSAFE as (RFC0 & ROL0 & RSL0 & HS1).
  assert (E0 : set_heap_max (set_heap_len ds 0) HEAP_SIZE = X0).
  { unfold BuildTree6u_1.X0. rewrite <- (bt_upd_self ds t) at 1. rewrite bt_set_heap_len, bt_set_heap_max. reflexivity. }
  rewrite E0 in HS1. unfold BuildTree6u_1.X0 in HS1.
  (* ---- +0xac .. +0x254: the frame's header, its shadow, the spills ---- *)
  destruct (BtA_1.pro2 F mem0 mem S p PBL ds ra sp sa t RNG HH regs mem FBa Fv
              HBR0 HRC0 HSZ0 HSD MF0 ltac:(eapply mapped_sub; [exact MFB | lia | lia]) MFS H32 Himg HAFB Ap1 Ap2 Ap3
              Ap4 Ap5 ltac:(eapply sub_franges_mono; [exact HFB | lia | lia]) HFBs
              ltac:(eapply rng_sub; [exact RFB | lia | lia]) RFBs HRI HRD P25 P15 P9 P18 P19 P26 HFv)
    as (R0 & m1 & Hms0 & HC0 & HR0 & HLOC & HP0 & HAG0 & Hfr0).
  assert (W01 : agree_out (W0 FBa) mem m1) by (eapply ag_step; [apply agree_out_refl | exact HAG0 | incl]).
  assert (WW1 : agree_out (WW FBa SPC) mem m1) by (eapply ag_step; [apply agree_out_refl | exact HAG0 | incl]).
  assert (HZ1 : shz0 s6a_segs m1 S dsl_SIZE) by exact (shz0_agree s6a_segs _ mem m1 S dsl_SIZE WW1 DSS HSZ0).
  assert (HZT1 : STP R6a t <> 0 -> shz0 s6a_segs m1 (STP R6a t) (4 * BtA_2.slenA t))
    by (intros Hs; exact (shz0_agree s6a_segs _ mem m1 _ _ WW1 (DST Hs) (HST Hs))).
  carry Hfr0 regs.
  runf HR0. runf HP0. rsplit.
  (* ---- +0x254 .. +0x318: the heap build ---- *)
  destruct (BtA_1.l1_loop F mem0 mem S p PBL ds ra sp sa t RNG HH (tree_fc ds t) (ds_bl_count ds) 573 (ds_opt_len ds)
              (ds_static_len ds) (max_code ds t) RFC0 (Z.to_nat E) 0 R0 m1 m1 (tree_dl ds t) (ds_heap ds) 0 (ds_depth ds) (-1)
              ltac:(lia) ltac:(lia) ltac:(lia) ltac:(left; split; reflexivity) LDL0 LHP0 LDP0 HC0 HZ1
              ltac:(unfold BtA_1.L1REGS; rprove))
    as (R1 & m2 & DL1 & HP1 & HL1 & DP1 & mc1 & E1 & Hms1 & HC1 & HR1 & Hhl1 & LDL1 & LHP1 & LDP1 & Hinv1 & Hfr1).
  unfold BuildTree6u_1.L1 in E1. rewrite Z.sub_0_r in E1.
  rewrite E1 in HS1. cbv beta iota in HS1.
  carry Hfr1 R0. runf HR1. rsplit.
  (* ---- +0x318 .. +0x334: the pkzip phase ---- *)
  destruct (BtA_22.pk_phaseA F mem0 mem S p PBL ds ra sp sa t RNG HH R1 m1 m2 (tree_fc ds t) DL1 HP1 HL1 573 DP1
              (ds_bl_count ds) (ds_opt_len ds) (ds_static_len ds) (max_code ds t) mc1 Fv FBa
              HC1 HZ1 HLOC HZT1 HRI HRT2 Hhl1 Hinv1 LFC0 LHP1 LDP1 ROL0 RSL0
              ltac:(unfold BtA_1.L1REGS; rprove) ltac:(unfold BtA_1.P2REGS; rprove))
    as (R2 & m3 & FC2 & HP2 & HL2 & DP2 & OL2 & SL2 & mc2 & E2 & Hms2 & HC2 & HD2 & Hhl2 & Hmc2 & LFC2 & LHP2 & LDP2
        & ROL2 & RSL2 & Hfr2).
  unfold BuildTree6u_2.L2 in E2. rewrite E2 in HS1. cbv beta iota zeta in HS1.
  rewrite (bt_set_max_code ds t) in HS1. rewrite !(bt_heap_len ds t) in HS1.
  destruct HS1 as (Hheap3 & Hdepth3 & Hfreq3 & HS4).
  assert (PQ2 : BuildTree6u_pq.PQ t HL2 HP2).
  { intros i Hi. pose proof (Hheap3 i Hi) as X. rewrite bt_heap_get in X. exact X. }
  assert (RDP2 : forall i, 0 <= i < 573 -> 0 <= arr_get DP2 i < 256).
  { intros i Hi. pose proof (Hdepth3 i Hi) as X. rewrite bt_depth_get in X. exact X. }
  assert (RFC2 : forall i, 0 <= i < tsize t -> 0 <= arr_get FC2 i < 65536).
  { intros i Hi. pose proof (Hfreq3 i Hi) as X. rewrite bt_Freq in X. exact X. }
  carry Hfr2 R1. runf HD2. rsplit.
  (* ---- +0x334 .. +0x39c: the d phase's prologue ---- *)
  destruct (BtA_3.d_proA F mem0 mem S p PBL ds ra sp sa t RNG HH R2 m1 m3 FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2
              (max_code ds t) mc2 Fv FBa HC2 HZ1 HLOC ltac:(lia) ltac:(lia) HFBa ltac:(unfold BtA_3.DREGS; rprove))
    as (R3 & m4 & Hms3 & HC3 & HZ4 & HLOC4 & HL34 & HQ3 & HAG3 & Hfr3).
  assert (W04 : agree_out (W0 FBa) mem m4).
  { eapply ag_step; [eapply ag_step; [exact W01 | exact (proj1 (proj2 (proj2 HC2))) | incl] | exact HAG3 | incl]. }
  carry Hfr3 R2. runf HQ3. rsplit.
  (* ---- +0x39c .. +0x68c: the heap's set-up (pqdownheap n = heap_len/2 .. 1) ---- *)
  assert (Hdiv : 1 <= HL2 / 2 /\ HL2 / 2 * 2 <= HL2)
    by (pose proof (Z.div_mod HL2 2 ltac:(lia)); pose proof (Z.mod_pos_bound HL2 2 ltac:(lia)); lia).
  destruct (BtA_4.d_loopA F mem0 mem S p PBL ds ra sp sa t RNG HH FC2 DL1 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2
              RFC2 RDP2 ltac:(lia) LFC2 LDP2 (Z.to_nat (HL2 / 2)) (HL2 / 2) R3 m4 m4 HP2 ltac:(lia) HC3 HZ4 PQ2 LHP2
              ltac:(unfold BtA_4.QPRE; rprove) ltac:(lia) ltac:(lia))
    as (R4 & m5 & HP4 & E4 & Hms4 & HC4 & PQ4 & LHP4 & HQ4 & Hfr4).
  unfold BtA_4.L3A in E4. rewrite E4 in HS4.
  carry Hfr4 R3. runf HQ4. rsplit.
  (* ---- +0x68c .. +0x6d4: the main loop's prologue ---- *)
  destruct (BtA_10.m_proA F mem0 mem S p PBL ds ra sp sa t RNG HH R4 m4 m5 FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds) OL2 SL2
              mc2 Fv FBa mc2 HC4 HZ4 HLOC4 HL34 ltac:(lia) ltac:(unfold BtA_4.QPRE; rprove)
              ltac:(assumption) ltac:(assumption) ltac:(assumption))
    as (R5 & m6 & Hms5 & HC5 & HZ6 & HLOC6 & HL36 & HM5 & HAG5 & Hfr5).
  assert (W06 : agree_out (W0 FBa) mem m6).
  { eapply ag_step; [eapply ag_step; [exact W04 | exact (proj1 (proj2 (proj2 HC4))) | incl] | exact HAG5 | incl]. }
  carry Hfr5 R4. runf HM5. rsplit.
  exact (bt_walk_tailA regs FBa Fv SPC RFC0 ROL0 RSL0 DL1 HP1 HL1 DP1 mc1 FC2 HP2 HL2 DP2 OL2 SL2 mc2 Hheap3 Hdepth3 Hfreq3 HP4 HS4 HSD HST HEX HRT HMI HRW HWS HSK HDW HSP1 HSP2 HHM HFB0 HFM HRI HRD HRT2 R0 R1 R2 R3 R4 R5 P25 P9 P26 P2 HFv He Hte Htt' Hml Hsa' Hsp' HFf MF0 HfS HfP HTL LFC0 LDL0 LBC0 LHP0 LDP0 H32 Himg HAFB Ap1 Ap2 Ap3 Ap4 Ap5 HFB HFBs RFB RFBs MFB MFS HFBa RSD REX RSL1 DSD DST DEX DSS E0 m1 Hms0 HC0 G14 G15 G16 HLOC G G0 G2 G3 G4 G5 HP0 HAG0 Hfr0 W01 WW1 HZ1 HZT1 m2 E1 Hms1 HC1 G18 G19 G20 Hhl1 LDL1 LHP1 LDP1 Hinv1 Hfr1 m3 E2 Hms2 HC2 G8 G9 G10 G12 G13 G17 G22 G23 G24 HD2 Hhl2 Hmc2 LFC2 LHP2 LDP2 ROL2 RSL2 Hfr2 PQ2 RDP2 RFC2 m4 Hms3 HC3 HZ4 HLOC4 HL34 G7 G25 G28 G29 G30 G31 G32 G33 G35 G36 G37 HQ3 HAG3 Hfr3 W04 Hdiv m5 E4 Hms4 HC4 PQ4 LHP4 G6 G26 G27 G34 G38 G39 HQ4 Hfr4 m6 Hms5 HC5 HZ6 HLOC6 HL36 G1 G11 G21 G40 G41 G42 G43 G44 G45 G46 G47 G48 G49 HM5 HAG5 Hfr5 W06).
Qed.

End Walk.
End FXG.
