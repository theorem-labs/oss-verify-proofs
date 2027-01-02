(*                           (                       ; planner               's written             ;           ): C5 DUA
   relabel of the UNREPLAYED 11-15 ASan text       D17b/D6A/BtA_27.v by port_r4 (          ) + retarget_r5 (      AddrA ->
   r2 AddrA, qualifier AddrA). RETARGET notes: HRI as the image range `rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo)`
   (the form BtA_23.bt_walkA takes). Otherwise the 11-15 statements with module paths renamed only.
   SPEED (    ; its first r2 build: file 124 s u, 8 sentences over 2.0 s u): eight sentences ran tauto / lia over the whole
   context, where `unfold amem_rng .. in *` makes every amem_rng fact a disjunction:
   - the six `tauto` steps (membership in appended frame lists, 2.6-13.9 s u) are now `clear - Hx; tauto`;
   - path_realA's two frame-shadow side goals (lia 21.7 / 25.2 s u) are now `clear - <the 10 / 12 range facts they use>;
     Z.div_mod_to_equations; lia`.
   These are the only speed edits. *)
(*            (shared C5               , rules               ):                          ,                 11-15 text                   (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 2b5a37c866b7827d008af176e5a159d2 *)
(*         (ASan trees.c,          ): build_tree on the dsl ASan image, part 27: the real frame's path,
   +0x74 .. the return (the      , the walk, the epilogue, the frame's shadow at the end, the heap); BtA_26's
   context and facts. F4 (build_tree_run6aF r8): the live blocks' keep, as every write off the state is the stack or
   its shadow (BtKeepA, the live blocks in the client windows). NEW. *)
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
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.

From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_26. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtKeepA.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.RunConst.runConstT}.

Local Abbreviation FKBa c F := (ABase.mkABlock (ABase.ABFake c) F (AFake_iface.fk_fsize c)).
Local Abbreviation cell1_byte := BtA_26.cell1_byte.
Local Abbreviation wr_at_mapped := BtA_26.wr_at_mapped.
Local Abbreviation agree_app_l := BtA_26.agree_app_l.

Section Asm.
Variable AHEAPa : ABase.alayout -> footprint -> AsanCtrl.astate -> list ABase.ablock -> (word -> option byte) -> Prop.
Variable CI : list (Z * Z).
Hypothesis HFH : FrameHeapA.aheap_frame_a AHEAPa CI.

Local Abbreviation heap_keep := (BtA_26.heap_keep AHEAPa CI HFH).
Local Abbreviation acr_stack := (BtA_26.acr_stack CI).
Local Abbreviation acr_stack_sh := (BtA_26.acr_stack_sh CI).
Local Abbreviation acr_block := (BtA_26.acr_block CI).
Local Abbreviation acr_fake_sh := (BtA_26.acr_fake_sh CI).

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
(* r8: every live block in the client windows *)
Hypothesis HLBK : BtKeepA.lb_ablk LB.

(* BtA_26's facts over this Section's context *)
Local Abbreviation sa := (BtA_26.sa sp).
Local Abbreviation EXT := (BtA_26.EXT sp).
Local Abbreviation GC := (BtA_26.GC L sp).
Local Abbreviation CALLCLOB := BtA_26.CALLCLOB.
Local Abbreviation sp_hi := (BtA_26.sp_hi S sp HAS HSP1 HAF).
Local Abbreviation sa_f := (BtA_26.sa_f S sp HAS HSP1 HAF).
Local Abbreviation fake_place := (BtA_26.fake_place L HFKB).
Local Abbreviation al_fake8 := (BtA_26.al_fake8 L S).
Local Abbreviation ext_rng := (BtA_26.ext_rng S sp HAS HSP1 HAF).
Local Abbreviation win_real := (BtA_26.win_real L mem S sp HAS HSK HSP1 HAF HFKB).
Local Abbreviation desc_rng := (BtA_26.desc_rng RNG HRDESC).
Local Abbreviation tab_rng := (BtA_26.tab_rng RNG HRTAB).
Local Abbreviation walk_ctx := (BtA_26.walk_ctx RNG L F mem0 mem S p PBL ds ra sp HLb HFS Hret HS8 HBR HRC Hcf HFK
  HSF HPF HSZ HAS HSP1 HRI HRF HRFs HRS HRSs HPBA HAF HFKB).
Local Abbreviation walk_pre := (BtA_26.walk_pre L F mem S p PBL sp t Hcf HRT HMI HAS HRW HTT HSP1 HAF HFKB).
Local Abbreviation call_phase := (BtA_26.call_phase AHEAPa CI HFH RNG L st LB F mem S p PBL ra sp t regs HSM HLb Hcf
  P10 P11 P2 P1 HAH P4 HRT HMI HAS HSK HSP1 HSP2 HRI HRF HAFK HAF HFKB).

Local Abbreviation SHF FBa := (FBa / 2 ^ 3 + 2147450880).

(* r8: the real path's writes off the state are the stack and its shadow, so the live blocks keep their bytes *)
Lemma keep_realA : forall m2 m',
  agree_out ([(sa - 4096, 8)] ++ BtA_23.WW S sa (sa - 96) (sa - 96) ++ [(SHF (sa - 96), 12); (sa - 96, 8)]) m2 m' ->
  FrameA.fk_keep_out [(sp - 288, 288)] LB mem m2 -> FrameA.fk_keep_out [(S, dsl_SIZE)] LB mem m'.
Proof.
  intros m2 m' HAGW HKO2. pose proof sp_hi as (SH1 & SH2). pose proof sa_f as (SA1 & SA2).
  pose proof ATOP_range as AR. unfold ATOP_MIN, ATOP_MAX in AR.
  apply (BtKeepA.fk_out_trans _ LB _ m2 _).
  - apply (BtKeepA.fk_out_shrink _ _ LB _ _ HKO2). intros x _ Hin _. cbn [in_franges] in Hin.
    apply BtKeepA.not_lbkeep_hi; [exact HLBK | unfold BT_FRAME6a, HIGHMEM_LO in *; lia].
  - apply (BtKeepA.fk_out_agree _ LB _ m2 m' HAGW). intros x _ Hin NW.
    rewrite !BtA_25.in_franges_app in Hin. unfold BtA_23.WW, Callee6a.AM_STK in Hin.
    cbn [in_franges] in Hin, NW. change (2 ^ 3) with 8 in Hin.
    destruct Hin as [[H|[]]|[[H|[H|[H|[H|[H|[]]]]]]|[H|[H|[]]]]];
      [| exfalso; apply NW; left; exact H | | | | | |];
      first [ apply BtKeepA.not_lbkeep_hi; [exact HLBK | unfold BT_FRAME6a, HIGHMEM_LO in *; lia]
            | apply (BtKeepA.not_lbkeep_stk_sh LB x (sa - 96) HLBK); unfold BT_FRAME6a, HIGHMEM_LO in *;
              Z.div_mod_to_equations; lia ].
Qed.

(* ---------------- the real frame: +0x74 .. the return ---------------- *)
Lemma path_realA : forall R1 m2,
  mstepsF s6a_segs RNG (mkst regs (zw A6A_BUILD_TREE) mem s6a_rom)
          (mkst R1 ((waddr! (AddrA.f_build_tree + 0x74)) : word) m2 s6a_rom) ->
  getr R1 10 = zw 0 -> getr R1 2 = zw sa -> getr R1 8 = zw sp -> getr R1 9 = zw sa ->
  getr R1 18 = zw (S + dsc_off t) -> getr R1 19 = zw S -> getr R1 26 = zw 2147450880 ->
  (forall r : reg, reg_in r CALLCLOB = false -> getr R1 r = getr regs r) ->
  BtA_20.SAV sp m2 regs -> agree_out GC mem m2 -> mem_grows mem m2 ->
  stk_shz0 s6a_segs m2 sa SM_STK -> AHEAPa L RNG st LB m2 ->
  FrameA.fk_keep_out [(sp - 288, 288)] LB mem m2 ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs (zw A6A_BUILD_TREE) mem s6a_rom) (mkst R ra m' s6a_rom)
    /\ BR6a F mem0 S p PBL m' (build_tree ds t)
    /\ trees_rod_clearA m' /\ AHEAPa L RNG st LB m'
    /\ FrameA.fk_keep_out [(S, dsl_SIZE)] LB mem m'
    /\ stk_shz0 s6a_segs m' sp BT_FRAME6a
    /\ getr R 2 = getr regs 2
    /\ (forall r : reg, reg_in r BT_CLOB6a = false -> getr R r = getr regs r).
Proof.
  intros R1 m2 Hms01 G10 G2 G8 G9 G18 G19 G26 Hfr01 HSAV2 HAG2 HGR2 HSK2 HAH2 HKO2.
  pose proof sp_hi as (SH1 & SH2). pose proof sa_f as (SA1 & SA2). pose proof fake_place as FP.
  assert (SPB : 17594333495296 + 4608 <= sp) by (clear - SH1; unfold HIGHMEM_LO, BT_FRAME6a in SH1; lia).
  pose proof al_fake8 as AF8.
  pose proof Hcf as (Hsp' & HFf & MF0 & HfS & HfP).
  pose proof HLb as (HS' & HPB' & HDSP & _).
  pose proof ATOP_range as AR. unfold ATOP_MIN, ATOP_MAX in AR.
  (* ---- the selection: the real frame below sa, after the       ---- *)
  destruct (BtA_24.sel_realA m2 sa RNG R1 G10 G2 SA1 ltac:(unfold BT_FRAME6a, HIGHMEM_LO in *; lia)
              ltac:(intros x Hx; apply HGR2; apply MF0; unfold BT_FRAME6a in *; lia)
              ltac:(eapply rng_sub; [exact HRF | unfold BT_FRAME6a in *; lia | unfold BT_FRAME6a in *; lia]))
    as (R2 & m3 & Hms2 & HAG3 & G15 & G25 & G2b & Hfr2).
  set (FBa := sa - 96).
  pose proof (BtA_23.grows_of RNG _ _ _ _ _ _ Hms2) as G23.
  assert (G03 : mem_grows mem m3) by (intros x Hx; apply G23; apply HGR2; exact Hx).
  assert (HAG03 : agree_out (GC ++ [(sa - 4096, 8)]) mem m3).
  { eapply BtA_23.ag_step; [apply agree_app_l; exact HAG2 | exact HAG3 |].
    intros x Hx. apply BtA_25.in_franges_app. right. exact Hx. }
  pose proof (walk_ctx m3 HAG03 G03) as HH.
  destruct (walk_pre m3 HAG03 G03) as (HSD3 & HST3 & HEX3 & HRT3 & HMI3 & HRW3).
  assert (HSK3 : stk_shz0 s6a_segs m3 (sa - 96) Callee6a.AM_STK) by exact (win_real m2 m3 HAG2 HSK2 HAG3).
  assert (HDW : disj_franges (BtA_23.W0 S sa FBa) (shadow_of (FBa - Callee6a.AM_STK))
                  (Z.of_nat (nshz (FBa - Callee6a.AM_STK) Callee6a.AM_STK))).
  { intros x Hx Hin. subst FBa. unfold BtA_23.W0, Callee6a.AM_STK in *. cbn [in_franges] in Hin.
    rewrite shadow_of_div in Hx. unfold nshz in Hx. rewrite !Z.shiftr_div_pow2 in Hx by (unfold BT_FRAME6a, HIGHMEM_LO in *; lia).
    rewrite Z2Nat.id in Hx by (unfold BT_FRAME6a, HIGHMEM_LO in *; Z.div_mod_to_equations; lia).
    unfold amem_rng, SHB, BT_FRAME6a, HIGHMEM_LO, dsl_SIZE in *. change (2 ^ 3) with 8 in *.
    Z.div_mod_to_equations. lia. }
  assert (HFB0 : BtA_18.FBF (F ++ EXT) S p PBL sa RNG FBa).
  { subst FBa. unfold BtA_18.FBF. unfold BT_FRAME6a in *.
    split; [Z.div_mod_to_equations; lia|]. split; [unfold HIGHMEM_LO in *; lia|].
    split; [unfold amem_rng, SHB, HIGHMEM_LO in *; lia|].
    split; [unfold BtA_1.apz, dsl_SIZE in *; lia|]. split; [unfold BtA_1.apz; lia|]. split; [unfold BtA_1.apz; lia|].
    split; [unfold BtA_1.apz, amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in *; Z.div_mod_to_equations; lia|].
    split; [unfold BtA_1.apz, amem_rng, SHB, HIGHMEM_LO in *; Z.div_mod_to_equations; lia|].
    split; [intros x Hx; apply BtA_25.in_franges_app_l; apply HFf; lia|].
    split.
    { intros x Hx. apply BtA_25.in_franges_app. right. unfold EXT. cbn [in_franges]. left.
      rewrite shadow_of_div. unfold nshz, BT_FRAME6a. rewrite !Z.shiftr_div_pow2 by (unfold HIGHMEM_LO in *; lia).
      rewrite Z2Nat.id by (unfold HIGHMEM_LO in *; Z.div_mod_to_equations; lia).
      unfold HIGHMEM_LO in *. change (2 ^ 3) with 8 in *. Z.div_mod_to_equations. lia. }
    split; [eapply rng_sub; [exact HRF | unfold BT_FRAME6a; lia | unfold BT_FRAME6a; lia]|].
    eapply rng_sub; [exact HRFs|
      rewrite !shadow_of_div; unfold BT_FRAME6a, HIGHMEM_LO in *; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia|].
    rewrite !shadow_of_div. unfold nshz, BT_FRAME6a. rewrite !Z.shiftr_div_pow2 by (unfold HIGHMEM_LO in *; lia).
    rewrite Z2Nat.id by (unfold HIGHMEM_LO in *; Z.div_mod_to_equations; lia).
    unfold HIGHMEM_LO in *. change (2 ^ 3) with 8 in *. Z.div_mod_to_equations. lia. }
  assert (HFM3 : BtA_18.FBM m3 FBa).
  { subst FBa. split.
    - intros x Hx. apply G03. apply MF0. unfold BT_FRAME6a in *. lia.
    - pose proof (wr_at_mapped mem _ _ HSW) as MS. intros x Hx. apply G03. apply MS.
      + rewrite shadow_of_div. unfold BT_FRAME6a, HIGHMEM_LO in *. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
      + rewrite shadow_of_div. unfold nshz. rewrite !Z.shiftr_div_pow2 by (unfold BT_FRAME6a, HIGHMEM_LO in *; lia).
        rewrite Z2Nat.id by (unfold BT_FRAME6a, HIGHMEM_LO in *; Z.div_mod_to_equations; lia).
        unfold BT_FRAME6a, HIGHMEM_LO in *. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
      + rewrite shadow_of_div. unfold nshz. rewrite !Z.shiftr_div_pow2 by (unfold BT_FRAME6a, HIGHMEM_LO in *; lia).
        rewrite !Z2Nat.id by (unfold BT_FRAME6a, HIGHMEM_LO in *; Z.div_mod_to_equations; lia).
        unfold BT_FRAME6a, HIGHMEM_LO in *. change (2 ^ 3) with 8 in Hx |- *. Z.div_mod_to_equations. lia. }
  assert (HIMG' : forall x, in_franges (F ++ EXT) x -> ~ (IMG6A_LO <= x < IMG6A_HI)).
  { intros x Hx. apply BtA_25.in_franges_app in Hx. destruct Hx as [Hx|Hx]; [exact (HIMG x Hx)|].
    pose proof (ext_rng x Hx) as (_ & E2). unfold IMG6A_LO, IMG6A_HI. lia. }
  (* ---- the walk ---- *)
  assert (WA1 : sp - BT_FRAME6a <= FBa - Callee6a.AM_STK) by (subst FBa; unfold Callee6a.AM_STK, BT_FRAME6a; lia).
  assert (WA2 : FBa <= sa) by (subst FBa; lia).
  assert (WA3 : HIGHMEM_LO <= sp - BT_FRAME6a) by exact SH1.
  destruct (BtA_23.bt_walkA (F ++ EXT) mem0 m3 S p PBL ds ra sp sa t RNG HH HAM HIMG' R2 FBa 0 FBa HSAFE
              HSD3 HST3 HEX3 HRT3 HMI3 HRW3 HWS HSK3 HDW WA1 WA2 WA3 HFB0 HFM3 HRI desc_rng tab_rng
              G25 G15 ltac:(rewrite (Hfr2 9%bv eq_refl); exact G9) ltac:(rewrite (Hfr2 18%bv eq_refl); exact G18)
              ltac:(rewrite (Hfr2 19%bv eq_refl); exact G19) ltac:(rewrite (Hfr2 26%bv eq_refl); exact G26)
              G2b ltac:(lia))
    as (R3 & m4 & mc & Hms3 & HCIN & HLG & HFM4 & HGCB & HWW & HSK4 & Hfr3).
  (* ---- the saved registers survive the       and the walk ---- *)
  assert (HSAV4 : BtA_20.SAV sp m4 regs).
  { destruct HSAV2 as (V1 & V8 & V9 & V18 & V19 & V20 & V21 & V22 & V23 & V24 & V25 & V26 & V27).
    assert (Ho : forall a v, sp - 104 <= a -> a + 8 <= sp -> cell s6a_segs m2 a 8 v -> cell s6a_segs m4 a 8 v).
    { intros a v Ha1 Ha2 Hc.
      apply (cell_agree_out s6a_segs _ m3 m4 a 8 v HWW); [| lia | cbn; lia |].
      - intros x Hx Hin. subst FBa. unfold BtA_23.WW, Callee6a.AM_STK in Hin. cbn [in_franges] in Hin.
        unfold amem_rng, SHB, BT_FRAME6a, HIGHMEM_LO, dsl_SIZE in *. change (2 ^ 3) with 8 in Hin.
        Z.div_mod_to_equations. lia.
      - apply (cell_agree_out s6a_segs _ m2 m3 a 8 v HAG3); [| lia | cbn; lia | exact Hc].
        intros x Hx Hin. cbn [in_franges] in Hin. lia. }
    unfold BtA_20.SAV. repeat split; (apply Ho; [lia | lia | assumption]). }
  pose proof HGCB as (C7 & C6 & C13 & C14 & C18 & C26 & C9 & C27).
  assert (C8 : getr R3 8 = zw sp) by (rewrite (Hfr3 8%bv eq_refl), (Hfr2 8%bv eq_refl); exact G8).
  (* ---- the epilogue on the real frame ---- *)
  destruct (BtA_20.ep_realA (F ++ EXT) mem0 m3 S p PBL ds ra sp sa t RNG HH R3 regs m4 m4 (build_tree ds t) FBa mc
              HCIN HLG HFB0 HFM4 HSAV4 P1 eq_refl C6 C27 C9 C8)
    as (R & m' & Hms4 & HB' & HRC' & MF' & HAG4 & HZC & HRES & HR1 & HfrE).
  (* ---- the frame's shadow at the end: 0 again ---- *)
  assert (HALL : agree_out (GC ++ [(sa - 4096, 8)] ++ BtA_23.WW S sa FBa FBa ++ [(SHF FBa, 12); (FBa, 8)]) mem m').
  { eapply BtA_23.ag_step.
    - eapply BtA_23.ag_step.
      + eapply BtA_23.ag_step; [apply agree_out_refl | exact HAG03 |].
        intros x Hx. (try rewrite !BtA_25.in_franges_app in Hx); rewrite !BtA_25.in_franges_app. clear - Hx; tauto.
      + exact HWW.
      + intros x Hx. (try rewrite !BtA_25.in_franges_app in Hx); rewrite !BtA_25.in_franges_app. clear - Hx; tauto.
    - exact HAG4.
    - intros x Hx. (try rewrite !BtA_25.in_franges_app in Hx); rewrite !BtA_25.in_franges_app. clear - Hx; tauto. }
  assert (HSKF : stk_shz0 s6a_segs m' sp BT_FRAME6a).
  { unfold stk_shz0. apply BtA_25.shz0_of_bytes; [unfold BT_FRAME6a, HIGHMEM_LO in *; lia | lia | unfold BT_FRAME6a; lia |].
    intros x Hx. rewrite shadow_of_div in Hx. unfold nshz in Hx.
    rewrite !Z.shiftr_div_pow2 in Hx by (unfold BT_FRAME6a, HIGHMEM_LO in *; lia).
    rewrite Z2Nat.id in Hx by (unfold BT_FRAME6a, HIGHMEM_LO in *; Z.div_mod_to_equations; lia).
    change (2 ^ 3) with 8 in Hx.
    destruct (Z_lt_dec (bv_unsigned x) ((sa - 4192) / 8 + 2147450880)) as [A1|A1];
      [|destruct (Z_lt_dec (bv_unsigned x) ((sa - 96) / 8 + 2147450880)) as [A2|A2];
        [|destruct (Z_lt_dec (bv_unsigned x) (sa / 8 + 2147450880)) as [A3|A3]]].
    - rewrite (HALL x).
      + apply (BtA_25.shz0_bytes mem (sp - BT_FRAME6a) BT_FRAME6a); [unfold BT_FRAME6a, HIGHMEM_LO in *; lia | lia
                                                                 | unfold BT_FRAME6a; lia | exact HSK |].
        rewrite shadow_of_div. unfold nshz. rewrite !Z.shiftr_div_pow2 by (unfold BT_FRAME6a, HIGHMEM_LO in *; lia).
        rewrite Z2Nat.id by (unfold BT_FRAME6a, HIGHMEM_LO in *; Z.div_mod_to_equations; lia).
        change (2 ^ 3) with 8. lia.
      + subst FBa. unfold GC, fake_out, stk_out, SM_STK, BtA_23.WW, Callee6a.AM_STK.
        rewrite !BtA_25.in_franges_app. cbn [in_franges]. rewrite !shadow_of_div. unfold nshz.
        rewrite !Z.shiftr_div_pow2 by (unfold BT_FRAME6a, HIGHMEM_LO in *; lia).
        unfold amem_rng, SHB, AFake_iface.FAKESZ, BT_FRAME6a, HIGHMEM_LO, dsl_SIZE in *. change (2 ^ 3) with 8.
        clear - Hx A1 SH1 SH2 SA1 SA2 FP HSP1 HAS AR; Z.div_mod_to_equations; lia.
    - rewrite (HAG4 x).
      + apply (BtA_25.shz0_bytes m4 (FBa - Callee6a.AM_STK) Callee6a.AM_STK);
          [subst FBa; unfold Callee6a.AM_STK, BT_FRAME6a, HIGHMEM_LO in *; lia | subst FBa; unfold Callee6a.AM_STK; lia
          | unfold Callee6a.AM_STK; lia | exact HSK4 |].
        subst FBa. rewrite shadow_of_div. unfold nshz, Callee6a.AM_STK.
        rewrite !Z.shiftr_div_pow2 by (unfold BT_FRAME6a, HIGHMEM_LO in *; lia).
        rewrite Z2Nat.id by (unfold BT_FRAME6a, HIGHMEM_LO in *; Z.div_mod_to_equations; lia).
        change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
      + subst FBa. cbn [in_franges]. unfold BT_FRAME6a, HIGHMEM_LO in *. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. lia.
    - set (i := bv_unsigned x - SHF FBa).
      assert (Hi : 0 <= i < 12) by (subst i FBa; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
      pose proof (cell1_byte m' (SHF FBa + i) (HZC i Hi)) as E.
      replace (zw (SHF FBa + i)) with x in E; [apply E; subst FBa; change (2 ^ 3) with 8; unfold BT_FRAME6a, HIGHMEM_LO in *;
                                              Z.div_mod_to_equations; lia|].
      apply bv_eq. pose proof (bv_unsigned_in_range 64 x) as Rx. change (bv_modulus 64) with (2 ^ 64) in Rx.
      rewrite u_zw_small by (subst i FBa; lia). subst i. lia.
    - rewrite (HALL x).
      + apply (BtA_25.shz0_bytes mem (sp - BT_FRAME6a) BT_FRAME6a); [unfold BT_FRAME6a, HIGHMEM_LO in *; lia | lia
                                                                 | unfold BT_FRAME6a; lia | exact HSK |].
        rewrite shadow_of_div. unfold nshz. rewrite !Z.shiftr_div_pow2 by (unfold BT_FRAME6a, HIGHMEM_LO in *; lia).
        rewrite Z2Nat.id by (unfold BT_FRAME6a, HIGHMEM_LO in *; Z.div_mod_to_equations; lia).
        change (2 ^ 3) with 8. lia.
      + subst FBa. unfold GC, fake_out, stk_out, SM_STK, BtA_23.WW, Callee6a.AM_STK.
        rewrite !BtA_25.in_franges_app. cbn [in_franges]. rewrite !shadow_of_div. unfold nshz.
        rewrite !Z.shiftr_div_pow2 by (unfold BT_FRAME6a, HIGHMEM_LO in *; lia).
        unfold amem_rng, SHB, AFake_iface.FAKESZ, BT_FRAME6a, HIGHMEM_LO, dsl_SIZE in *. change (2 ^ 3) with 8.
        clear - Hx A1 A2 A3 SH1 SH2 SA1 SA2 FP HSP1 HAS AR; Z.div_mod_to_equations; lia. }
  exists R, m'.
  split.
  { eapply mstepsF_trans; [exact Hms01|]. eapply mstepsF_trans; [exact Hms2|].
    eapply mstepsF_trans; [exact Hms3 | exact Hms4]. }
  split.
  { apply (BtA_25.BR_narrow F EXT mem0 S p PBL m' (build_tree ds t) HB').
    intros x Hx HnF. pose proof (ext_rng _ Hx) as (E1 & E2).
    assert (HX : shadow_of (sp - BT_FRAME6a) <= bv_unsigned x
                 < shadow_of (sp - BT_FRAME6a) + Z.of_nat (nshz (sp - BT_FRAME6a) BT_FRAME6a))
      by (unfold EXT in Hx; cbn [in_franges] in Hx; lia).
    rewrite (BtA_25.shz0_bytes m' (sp - BT_FRAME6a) BT_FRAME6a ltac:(unfold BT_FRAME6a, HIGHMEM_LO in *; lia)
               ltac:(lia) ltac:(unfold BT_FRAME6a; lia) HSKF x HX).
    rewrite <- (BtA_25.shz0_bytes mem (sp - BT_FRAME6a) BT_FRAME6a ltac:(unfold BT_FRAME6a, HIGHMEM_LO in *; lia)
               ltac:(lia) ltac:(unfold BT_FRAME6a; lia) HSK x HX).
    pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HBR) as (_ & _ & _ & _ & HAGF & _).
    apply HAGF. exact HnF. }
  split; [exact HRC'|].
  (* m2 .. m': the      , the walk, the epilogue *)
  assert (HAGW : agree_out ([(sa - 4096, 8)] ++ BtA_23.WW S sa FBa FBa ++ [(SHF FBa, 12); (FBa, 8)]) m2 m').
  { eapply BtA_23.ag_step.
    + eapply BtA_23.ag_step; [eapply BtA_23.ag_step; [apply agree_out_refl | exact HAG3 |] | exact HWW |].
      * intros x Hx. (try rewrite !BtA_25.in_franges_app in Hx); rewrite !BtA_25.in_franges_app. clear - Hx; tauto.
      * intros x Hx. (try rewrite !BtA_25.in_franges_app in Hx); rewrite !BtA_25.in_franges_app. clear - Hx; tauto.
    + exact HAG4.
    + intros x Hx. (try rewrite !BtA_25.in_franges_app in Hx); rewrite !BtA_25.in_franges_app. clear - Hx; tauto. }
  split.
  { apply (heap_keep L RNG st LB m2 m' ([(sa - 4096, 8)] ++ BtA_23.WW S sa FBa FBa ++ [(SHF FBa, 12); (FBa, 8)]) HAH2).
    - exact HAGW.
    - intros x Hx. apply (BtA_23.grows_of RNG _ _ _ _ _ _ Hms4). apply (BtA_23.grows_of RNG _ _ _ _ _ _ Hms3).
      apply G23. exact Hx.
    - intros r Hr. apply in_app_iff in Hr. destruct Hr as [Hr|Hr]; [destruct Hr as [<-|[]] | apply in_app_iff in Hr;
        destruct Hr as [Hr|Hr]; [unfold BtA_23.WW, Callee6a.AM_STK in Hr | ]].
      + cbn [fst snd]. apply acr_stack; unfold BT_FRAME6a in *; lia.
      + subst FBa. destruct Hr as [<-|[<-|[<-|[<-|[<-|[]]]]]]; cbn [fst snd].
        * destruct HLIVE as (b & Hb & Hb1 & Hb2). exact (acr_block LB b S dsl_SIZE Hb Hb1 Hb2).
        * apply acr_stack; unfold BT_FRAME6a in *; lia.
        * apply acr_stack; unfold BT_FRAME6a in *; lia.
        * apply acr_stack_sh; unfold AsanEmbed.ASHOFF, BT_FRAME6a in *; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia.
        * apply acr_stack; unfold BT_FRAME6a in *; lia.
      + subst FBa. destruct Hr as [<-|[<-|[]]]; cbn [fst snd].
        * apply acr_stack_sh; unfold AsanEmbed.ASHOFF, BT_FRAME6a in *; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia.
        * apply acr_stack; unfold BT_FRAME6a in *; lia. }
  split; [exact (keep_realA m2 m' HAGW HKO2)|].
  split; [exact HSKF|].
  destruct HRES as (W2 & W8 & W9 & W18 & W19 & W20 & W21 & W22 & W23 & W24 & W25 & W26 & W27).
  split; [rewrite W2, P2; reflexivity|].
  apply (frame_fix R regs 2%bv); [rewrite W2, P2; reflexivity|].
  apply (frame_fix R regs 8%bv); [exact W8|]. apply (frame_fix R regs 9%bv); [exact W9|].
  apply (frame_fix R regs 18%bv); [exact W18|]. apply (frame_fix R regs 19%bv); [exact W19|].
  apply (frame_fix R regs 20%bv); [exact W20|]. apply (frame_fix R regs 21%bv); [exact W21|].
  apply (frame_fix R regs 22%bv); [exact W22|]. apply (frame_fix R regs 23%bv); [exact W23|].
  apply (frame_fix R regs 24%bv); [exact W24|]. apply (frame_fix R regs 25%bv); [exact W25|].
  apply (frame_fix R regs 26%bv); [exact W26|]. apply (frame_fix R regs 27%bv); [exact W27|].
  intros r Hr.
  rewrite (HfrE r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr3 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr2 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  apply Hfr01. eapply reg_in_sub; [|exact Hr]; reflexivity.
Qed.

End Main.
End Asm.
End FXG.
