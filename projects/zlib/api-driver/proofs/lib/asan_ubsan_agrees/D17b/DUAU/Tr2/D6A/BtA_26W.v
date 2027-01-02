(*                                (                  ,                    ;                      ,                     ; AU r2
   = the ASan+UBSan pin, lps         ): D17b/DUAU/Tr2/D6A/BtA_26W.v by the 11-15 BOTH ROUTE from the unreplayed       text
   D17b/Both/D6A/BtA_26W.v md5                                  (five-pattern guard OK):                                      +
                  , then                +                 (                  ). Dis compare (                  ): build_tree
   (8372 / 8372 bytes) and pqdownheap (1260 / 1260) are EQUAL (symbolic) on the AU r2 pin and the 11-15 Both 17b asan-ubsan
   build; __asan_stack_malloc_1 EQUAL (         's compare). port_r4: defl/both/port-bt*.tsv; retarget_r5 over the      AddrAU.
   Hand edits after the port: retarget_r5 FIXED (           ): the 11-15 image top -> AddrAU.img_hi (2 lines). Symbol plus
   offset only. *)
(*                                 (           , symbol plus offset only, comments too): 3 comment spot(s) holding absolute addresses in the inherited comments renamed BY HAND to the AddrAU names the code uses (                   ); code unchanged. *)
(*                                    (                   rule;                      ): the 11-15 decimal values retarget_r5 leaves, by AddrAU names in the placed ASan twin's spellings: 1 x the 11-15 image range; 2 x the 11-15 shadow of static_l_desc; 2 x the 11-15 shadow of _dist_code; 1 x the image floor (BtA_26W). The u16 bounds `< 65536` stay. *)
(*            (shared C5               , rules                ):                            ,                 11-15 text                         (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                   (S4 of             , on             's both layer), the both image: the WALK part of
   D6A/BtA_26.v (Section Main: the layer statement's context, the call phase entry .. f + 0x74, and the facts
   both frame paths use), given to me by seat G's stop line (         ). Made by                             
   from the ASan walk half as seat G's split tool cut it (g/both/split/out/BtA_26W.v         ) by counted
   replacements, after seat G's rows 58-61 (                  , ruled          ):
   - the Require lines of bound texts take `.Both.`; the three image lemmas SDA_rngA, EXP_rngW, slen_posA are
     cited from BtA_23W (the split);
   - row 58: HRI's number (the image range's end; on AU HRI is rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo)); sa = Z.land (sp - 480) (-32); sa_f's bounds sp - 511 .. sp - 480;
   - row 59: CALLCLOB (x27 where the ASan list had x19 and x26); call_phase's post: x27 holds the shadow base,
     `getr R1 19 = zw S` is gone, S's frame cell `cell s6a_segs m2 (sa + 280) 8 S` is new (hd_A's conjunct, kept
     across stack_malloc's writes), the frame window is 480;
   - row 60: GC's window 480; win_real is gone; desc_rng / tab_rng's numbers; c280_keep is new;
   - row 61: walk_ctx gives the both BTHa's two fields more (bta_hi from sp_hi, bta_img from HIMG and ext_rng).
   Beyond the rows (said to            in my rows note): the image's top (the ASan image's) is the both image's top here (AU: AddrAU.img_hi), in
   fake_place's statement (Both/AsanW/ABase AIMG_HI) and in walk_pre's proof; tab_facts' proof names
   d_extra_dbits (the address of extra_dbits on each image; AU: AddrAU.d_extra_dbits); the kit half's heap_keep and
   acr_stack are closed lemmas of Both/D6A/BtA_26 after the split and are named here through two Local
   Abbreviations; every lemma carries `Proof using` (the arity rule: BtA_27 / BtA_28 cite these heads by
   position) with the ASan text's argument lists as D6A/BtA_27 l.108-124 names them, and HIMG one more in
   walk_ctx. The comments below are the ASan text's. *)
(* reloc14 a6cc2c35663157ae94140b6f690ec5ca *)
(*         (ASan trees.c,          ): build_tree on the dsl ASan image, part 26: the assembly. The head (BtA_24), the
   stack_malloc call (stack_malloc_run6aPFk 1), the frame selection (BtA_24), the walk (BtA_23, with F widened by the
   frame's shadow), the epilogue (BtA_20) and the heap predicate (FrameHeapA.aheap_frame_a, fake_release_a), against
   TreesApiF6a.build_tree_run6aF with the r6 premises asked of unit-d (aheap_frame_a; the pending buffer, the frame
   window and the fake region in the client windows). F4 (         , build_tree_run6aF r8): call_phase also gives the
   keep of the live blocks up to +0x74 (the head's stack stores, stack_malloc's fk_keep) and the fresh frame's
   placement apart from them, which the two paths turn into the post's fk_keep_out. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel DSLayout BitsLib BuildTreeLib TreesRod MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees TreeModel SendModel GenBitlenModel
  CompressModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Frame Step CellBridge Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrInitApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import BtFrameFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRodA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameHeapA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_10. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_18. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_20. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_23. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_23W. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_24. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_25.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtKeepA.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import BtA_26.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

Local Abbreviation FKBa c F := (ABase.mkABlock (ABase.ABFake c) F (AFake_iface.fk_fsize c)).

Section Asm.
Variable AHEAPa : ABase.alayout -> footprint -> AsanCtrl.astate -> list ABase.ablock -> (word -> option byte) -> Prop.
Variable CI : list (Z * Z).
Hypothesis HFH : FrameHeapA.aheap_frame_a AHEAPa CI.
(*         the kit half's two lemmas of its Section Asm, closed by the split (as D6A/BtA_27 l.46-47 names them) *)
Local Abbreviation heap_keep := (BtA_26.heap_keep AHEAPa CI HFH).
Local Abbreviation acr_stack := (BtA_26.acr_stack CI).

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
Hypothesis HRI : rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo).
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
Proof using HAS HSP1 HAF.
  pose proof ATOP_range as AR. pose proof HAF as X. pose proof HSP1 as Y.
  unfold ATOP_MIN, ATOP_MAX, amem_rng, SHB, HIGHMEM_LO, BT_FRAME6a in *. (clear - X Y; lia).
Qed.

Definition sa : Z := Z.land (sp - 480) (-32).
Lemma sa_f : sa mod 32 = 0 /\ sp - 511 <= sa <= sp - 480.
Proof using HAS HSP1 HAF.
  pose proof sp_hi as H. unfold sa. rewrite land_m32. unfold HIGHMEM_LO, BT_FRAME6a in H.
  clear - H. pose proof (Z.mod_pos_bound (sp - 480) 32 ltac:(lia)) as M.
  replace (sp - 480 - (sp - 480) mod 32) with (32 * ((sp - 480) / 32)) by (rewrite Z.mod_eq by lia; lia).
  split; [rewrite Z.mul_comm, Z.mod_mul by lia; reflexivity|].
  pose proof (Z.mod_eq (sp - 480) 32 ltac:(lia)). (clear - M H0; lia).
Qed.

Lemma fake_place : (AddrAU.img_hi <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ <= 0x7fff7000)
  \/ (0x10007fff8000 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP).
Proof using HFKB. pose proof HFKB as H. unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS in H. exact H. Qed.

(* entry .. +0x74: the head, then stack_malloc_1 (n = 96, class 1) *)
Definition CALLCLOB : list reg :=
  [1; 2; 5; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15; 16; 17; 18; 27; 28; 29; 30; 31]%bv.

Lemma call_phase : exists R1 m2 Fk,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.A6A_BUILD_TREE) mem OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R1 ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x74)) : word) m2 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw Fk /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sa /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sa
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BuildTreeLib.dsc_off t) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880
  /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CALLCLOB = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_20.SAV sp m2 regs
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m2 (sa + 280) 8 S
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out ([(sp - 480, 480)] ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_out L ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out sa OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.SM_STK) mem m2
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StoreOk.mem_grows mem m2
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m2 sa OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.SM_STK /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m2
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fk_keep_out [(sp - 480, 480)] LB mem m2
  /\ ((Fk = 0 /\ AHEAPa L RNG st LB m2)
      \/ (0 < Fk /\ Fk mod 64 = 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk Fk (Fk + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 1)
          /\ AHEAPa L RNG st (FKBa 1 Fk :: LB) m2
          /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m2 Fk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m2 Fk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 1)
          /\ (exists (j0 j1 j2 : word) (junk : list byte),
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m2 Fk
                  [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 j0; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 j1; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 j2; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 1 - 32)) junk;
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fflag L 1 Fk))])
          /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + 36864 <= Fk
          /\ Fk + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ
          /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + 4096 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fflag L 1 Fk < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + 36864
          /\ (forall a, (Fk <= a < Fk + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 1 \/ a = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fflag L 1 Fk) ->
                        ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_block LB a)
          /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fflag L 1 Fk) 1)).
Proof using HFH HSM HLb Hcf P10 P11 P2 P1 HAH P4 HRT HMI HAS HSK HSP1 HSP2 HRI HRF HAFK HAF HFKB.
  pose proof sp_hi as (SH1 & SH2). pose proof sa_f as (SA1 & SA2).
  pose proof Hcf as (Hsp' & HFf & MF0 & HfS & HfP). unfold BT_FRAME6a in *.
  pose proof HLb as (HS' & HPB' & _). unfold dsl_SIZE in HS'.
  pose proof (BuildTree6u_1.dsc_off_val t) as (Hdo & _).
  pose proof ATOP_range as AR. unfold ATOP_MIN, ATOP_MAX, HIGHMEM_LO in *.
  destruct (BtA_24.hd_A mem S (S + dsc_off t) ra sp RNG HRT ltac:(unfold HIGHMEM_LO; (clear - SH1 SH2; lia))
              ltac:(eapply mapped_sub; [exact MF0 | lia | lia]) HRI ltac:(eapply rng_sub; [exact HRF | lia | lia])
              regs P10 P11 P1 P2 ltac:((clear - HS'; lia)) ltac:((clear - HS' Hdo; lia)))
    as (R0 & m1 & Hms0 & HSAV1 & HC280 & HAG1 & G1 & G2 & G8 & G9 & G18 & G27 & G10 & Hfr0).
  fold sa in G2, G9, HC280.
  assert (NOI1 : forall x, in_franges [(sp - 480, 480)] x -> ~ (IMG6A_LO <= x < IMG6A_HI)).
  { intros x Hx Hi. cbn [in_franges] in Hx. unfold IMG6A_LO, IMG6A_HI in Hi. (clear - SH1 Hx Hi; lia). }
  pose proof (DeflKitA6a.rt_cellsA_agree _ mem m1 HRT HAG1 NOI1) as HRT1.
  pose proof HRT1 as (HSB1 & HUO1 & _).
  assert (HMI1 : Mem.mem_inv s6a_segs m1).
  { apply (proj1 rom_local6a_mem_inv mem m1 HMI). intros x Hx. apply HAG1. intro Hin. exact (NOI1 _ Hin Hx). }
  assert (G01 : mem_grows mem m1) by exact (BtA_23.grows_of RNG _ _ _ _ _ _ Hms0).
  assert (HAH1 : AHEAPa L RNG st LB m1).
  { apply (heap_keep L RNG st LB mem m1 _ HAH HAG1 G01).
    intros r [<-|[]]. cbn [fst snd]. apply acr_stack; (clear - SH2 HSP1; lia). }
  (* the frame's shadow is 0 at entry, and the head's stores are client bytes *)
  assert (HSK1 : stk_shz0 s6a_segs m1 sa SM_STK).
  { unfold stk_shz0, SM_STK. apply BtA_25.shz0_of_bytes; [(clear - SA2 Hsp'; lia) | (clear - SH2 SA2; lia) | lia |].
    intros x Hx. rewrite (HAG1 x).
    - apply (BtA_25.shz0_bytes mem (sp - 4608) 4608 ltac:((clear - Hsp'; lia)) ltac:((clear - SH2; lia)) ltac:(lia) HSK).
      rewrite !shadow_of_div in Hx |- *. unfold nshz in Hx |- *. rewrite !Z.shiftr_div_pow2 in Hx |- * by lia.
      rewrite !Z2Nat.id in Hx |- * by (Z.div_mod_to_equations; lia). change (2 ^ 3) with 8 in Hx |- *.
      clear - SA2 Hx. Z.div_mod_to_equations. lia.
    - cbn [in_franges]. rewrite !shadow_of_div in Hx. unfold nshz in Hx. rewrite !Z.shiftr_div_pow2 in Hx by lia.
      rewrite !Z2Nat.id in Hx by (Z.div_mod_to_equations; lia). change (2 ^ 3) with 8 in Hx.
      clear - SH1 SA2 Hx. Z.div_mod_to_equations. lia. }
  assert (EPC : zw (A_STKMALLOC 1) = ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f___asan_stack_malloc_1) : word)) by (apply bv_eq; vm_compute; reflexivity).
  assert (ERA : ret_ok (zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x74)))) by (unfold ret_ok; apply bv_eq; vm_compute; reflexivity).
  destruct (HSM L RNG st LB m1 R0 sa 96 (zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x74)))
              ltac:(unfold stkm_class; lia) HAH1 HUO1 HSB1 HMI1 ltac:(unfold SM_STK; (clear - HSP1 SA2; lia)) ltac:((clear - HSP2 SA2; lia)) HSK1
              ltac:(unfold SM_STK; intros x Hx; apply G01; apply MF0; (clear - SA2 Hx; lia))
              ltac:(unfold AFake_iface.fk_fsize; cbn; lia) ERA G1 G2
              (eq_trans (Hfr0 4%bv eq_refl) P4) G10 HRI HAFK
              ltac:(eapply rng_sub; [exact HRF | unfold SM_STK; (clear - SA2; lia) | unfold SM_STK; (clear - SA2; lia)]))
    as (R1 & m2 & Fk & Hms1 & G10' & G2' & Hfr1 & HAG2 & HFK2 & HGR2 & HSK2 & HMI2 & HCASE).
  exists R1, m2, Fk.
  split.
  { replace (zw A6A_BUILD_TREE) with ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree) : word) by (apply bv_eq; vm_compute; reflexivity).
    eapply mstepsF_trans; [exact Hms0|]. rewrite <- EPC.
    replace ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x74)) : word) with (zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x74)))
      by (apply bv_eq; vm_compute; reflexivity).
    exact Hms1. }
  split; [exact G10'|]. split; [exact G2'|].
  split; [rewrite (Hfr1 8%bv eq_refl); exact G8|]. split; [rewrite (Hfr1 9%bv eq_refl); exact G9|].
  split; [rewrite (Hfr1 18%bv eq_refl); exact G18|].
  split; [rewrite (Hfr1 27%bv eq_refl); exact G27|].
  split.
  { intros r Hr. rewrite (Hfr1 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
    apply Hfr0. eapply reg_in_sub; [|exact Hr]; reflexivity. }
  split.
  { (* the saved registers lie in [sp - 104, sp), apart from the fake region, its shadow, and stack_malloc's window *)
    pose proof fake_place as FP.
    destruct HSAV1 as (V1 & V8 & V9 & V18 & V19 & V20 & V21 & V22 & V23 & V24 & V25 & V26 & V27).
    assert (Ho : forall a v, sp - 104 <= a -> a + 8 <= sp -> cell s6a_segs m1 a 8 v -> cell s6a_segs m2 a 8 v).
    { intros a v Ha1 Ha2 Hc. apply (cell_agree_out s6a_segs _ m1 m2 a 8 v HAG2); [| (clear - Hsp' Ha1; lia) | cbn; (clear - Hsp' Ha2; lia) | exact Hc].
      intros x Hx Hin. unfold fake_out, stk_out, SM_STK in Hin. apply BtA_25.in_franges_app in Hin.
      cbn [in_franges] in Hin. rewrite !shadow_of_div in Hin. unfold nshz in Hin. rewrite !Z.shiftr_div_pow2 in Hin by lia.
      unfold AFake_iface.FAKESZ in *. change (2 ^ 3) with 8 in Hin. clear - HSP1 SA2 FP Ha1 Hx Hin. Z.div_mod_to_equations. lia. }
    unfold BtA_20.SAV. repeat split; (apply Ho; [lia | lia | assumption]). }
  split.
  { (*       , the both image (row 59): S's frame cell [sa + 280, sa + 288), the head's store, lies above
       stack_malloc's window and apart from the fake region and the two shadows *)
    pose proof fake_place as FP.
    apply (cell_agree_out s6a_segs _ m1 m2 (sa + 280) 8 S HAG2); [| (clear - SA2 Hsp'; lia) | cbn; (clear - SA2 Hsp'; lia) | exact HC280].
    intros x Hx Hin. unfold fake_out, stk_out, SM_STK in Hin. apply BtA_25.in_franges_app in Hin.
    cbn [in_franges] in Hin. rewrite !shadow_of_div in Hin. unfold nshz in Hin. rewrite !Z.shiftr_div_pow2 in Hin by lia.
    unfold AFake_iface.FAKESZ in *. change (2 ^ 3) with 8 in Hin. clear - HSP1 SA2 FP Hx Hin. Z.div_mod_to_equations. lia. }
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
Definition GC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges := [(sp - 480, 480)] ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_out L ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out sa OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.SM_STK.

(* the frame's shadow bytes: in the gap, above the fake region's shadow *)
Lemma ext_rng : forall x, in_franges EXT x ->
  (sp - BT_FRAME6a) / 8 + SHB <= x < sp / 8 + SHB + 1 /\ 0x7fff8000 <= x < 0x10007fff8000.
Proof using HAS HSP1 HAF.
  intros x Hx. pose proof sp_hi as (SH1 & SH2). unfold EXT in Hx. cbn [in_franges] in Hx.
  destruct Hx as [Hx|[]]. rewrite shadow_of_div in Hx. unfold nshz in Hx. rewrite !Z.shiftr_div_pow2 in Hx by (unfold BT_FRAME6a, HIGHMEM_LO in *; lia).
  rewrite Z2Nat.id in Hx by (unfold BT_FRAME6a, HIGHMEM_LO in *; Z.div_mod_to_equations; lia).
  unfold BT_FRAME6a, HIGHMEM_LO, SHB in *. change (2 ^ 3) with 8 in Hx. split; (clear - SH1 SH2 Hx; Z.div_mod_to_equations; lia).
Qed.

(* every range of GC ++ more is apart from the image, its shadow; and lies inside F ++ EXT *)
Lemma gc_noimg : forall x, in_franges GC x -> ~ (IMG6A_LO <= x < IMG6A_HI).
Proof using HAS HSP1 HAF HFKB.
  intros x Hx Hi. pose proof sp_hi as (SH1 & SH2). pose proof sa_f as (SA1 & SA2). pose proof fake_place as FP.
  unfold GC, fake_out, stk_out, SM_STK in Hx. rewrite !BtA_25.in_franges_app in Hx. cbn [in_franges] in Hx.
  rewrite !shadow_of_div in Hx. unfold nshz in Hx. rewrite !Z.shiftr_div_pow2 in Hx by lia.
  unfold IMG6A_LO, IMG6A_HI, AFake_iface.FAKESZ, BT_FRAME6a, HIGHMEM_LO in *. change (2 ^ 3) with 8 in Hx.
  clear - Hx Hi SH1 SA2 FP. Z.div_mod_to_equations. lia.
Qed.

Lemma gc_in_F' : forall x, in_franges GC x -> in_franges (F ++ EXT) x.
Proof using Hcf HFK HAS HSP1 HRFs HRSs HAF.
  intros x Hx. pose proof sp_hi as (SH1 & SH2). pose proof sa_f as (SA1 & SA2).
  pose proof Hcf as (_ & HFf & _). unfold BT_FRAME6a in HFf.
  unfold GC in Hx. apply BtA_25.in_franges_app in Hx. destruct Hx as [Hx|Hx].
  - apply BtA_25.in_franges_app_l. apply HFf. cbn [in_franges] in Hx. (clear - Hx; lia).
  - apply BtA_25.in_franges_app in Hx. destruct Hx as [Hx|Hx].
    + apply BtA_25.in_franges_app_l. apply HFK. exact Hx.
    + unfold stk_out, SM_STK in Hx. cbn [in_franges] in Hx. destruct Hx as [Hx|[Hx|[]]].
      * apply BtA_25.in_franges_app_l. apply HFf. (clear - Hx SA2; lia).
      * apply BtA_25.in_franges_app. right. unfold EXT. cbn [in_franges]. left.
        rewrite !shadow_of_div in *. unfold nshz in *. rewrite !Z.shiftr_div_pow2 in * by (unfold BT_FRAME6a, HIGHMEM_LO in *; lia).
        rewrite !Z2Nat.id in * by (unfold BT_FRAME6a, HIGHMEM_LO in *; Z.div_mod_to_equations; lia).
        unfold BT_FRAME6a, HIGHMEM_LO in *. change (2 ^ 3) with 8 in *. clear - Hx SA2. Z.div_mod_to_equations. lia.
Qed.

(* the image's static data's shadow, for this tree *)
Lemma tab_facts : forall m, trees_tab_shz m ->
  shz0 s6a_segs m (SDAa t) 32 /\ (STP R6a t <> 0 -> shz0 s6a_segs m (STP R6a t) (4 * BtA_2.slenA t))
  /\ shz s6a_segs m (EXP R6a t) (4 * (sd_elems t - sd_extra_base t)).
Proof using Type.
  intros m (T1 & T2 & T3 & T4 & T5 & T6 & T7 & T8 & T9 & T10 & T11 & T12 & T13).
  clear - t T1 T2 T7 T8 T9 T11 T12 T13. destruct t.
  - split; [exact T11|]. split; [intros _; exact T1 | exact T7].
  - split; [exact T12|]. split; [intros _; exact T2 | exact (shz0_shz s6a_segs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_extra_dbits 120 ltac:(lia) ltac:(lia) T8)].
  - split; [exact T13|]. split; [intros H; exfalso; apply H; reflexivity | exact T9].
Qed.

Lemma al_fake8 : ABase.al_fake L mod 8 = 0.
Proof using L S rc. unfold ABase.al_fake. Z.div_mod_to_equations. lia. Qed.

(* the call's writes and the       miss a client range apart from the frame and the fake region, and its shadow *)
Lemma gcp_disj_cl : forall a n, amem_rng a n -> (a + n <= sp - BT_FRAME6a \/ sp <= a) ->
  (a + n <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= a) ->
  disj_franges (GC ++ [(sa - 4096, 8)]) a n.
Proof using HAS HSP1 HAF HFKB.
  intros a n HA HF HK x Hx Hin. pose proof sp_hi as (SH1 & SH2). pose proof sa_f as (SA1 & SA2).
  pose proof fake_place as FP.
  unfold GC, fake_out, stk_out, SM_STK in Hin. rewrite !BtA_25.in_franges_app in Hin. cbn [in_franges] in Hin.
  rewrite !shadow_of_div in Hin. unfold nshz in Hin. rewrite !Z.shiftr_div_pow2 in Hin by lia.
  unfold amem_rng, SHB, AFake_iface.FAKESZ, BT_FRAME6a, HIGHMEM_LO in *. change (2 ^ 3) with 8 in Hin.
  clear - HA HF HK Hx Hin SH1 SH2 SA2 FP. Z.div_mod_to_equations. lia.
Qed.

Lemma gcp_disj_sh : forall P n, amem_rng P n -> 0 < n -> (P + n <= sp - BT_FRAME6a \/ sp <= P) ->
  (P + n <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= P) ->
  disj_franges (GC ++ [(sa - 4096, 8)]) (shadow_of P) (Z.of_nat (nshz P n)).
Proof using HAS HSP1 HAF HFKB.
  intros P n HA Hn HF HK x Hx Hin. pose proof sp_hi as (SH1 & SH2). pose proof sa_f as (SA1 & SA2).
  pose proof fake_place as FP. pose proof al_fake8 as AF8.
  assert (HP : 0 <= P /\ P + n <= 2 ^ 47) by (unfold amem_rng, SHB, HIGHMEM_LO in HA; (clear - HA; lia)).
  rewrite shadow_of_div in Hx. unfold nshz in Hx. rewrite !Z.shiftr_div_pow2 in Hx by lia.
  rewrite Z2Nat.id in Hx by ((clear - Hx; Z.div_mod_to_equations; lia)). change (2 ^ 3) with 8 in Hx.
  assert (XB : P / 8 + 2147450880 <= x <= (P + n - 1) / 8 + 2147450880) by (clear - Hx; lia).
  assert (XG : 2147450880 <= x < 17592186044416 + 2147450880)
    by (clear - XB HP Hn; Z.div_mod_to_equations; lia).
  clear Hx.
  unfold GC, fake_out, stk_out, SM_STK in Hin. rewrite !BtA_25.in_franges_app in Hin. cbn [in_franges] in Hin.
  unfold AFake_iface.FAKESZ, BT_FRAME6a, HIGHMEM_LO in *.
  destruct Hin as [[[H|[]]|[[H|[H|[]]]|[H|[H|[]]]]]|[H|[]]].
  - (clear - H SH1 XG; lia).
  - destruct FP as [FP|FP]; (clear - H FP XG; lia).
  - rewrite shadow_of_div in H. change (2 ^ 3) with 8 in H. clear - H XB HK AF8 HP Hn.
    clear - HK H AF8 XB. Z.div_mod_to_equations. lia.
  - (clear - H SH1 SA2 XG; lia).
  - rewrite shadow_of_div in H. unfold nshz in H. rewrite !Z.shiftr_div_pow2 in H by lia.
    change (2 ^ 3) with 8 in H. clear - H XB HF SA1 SA2 HP Hn SH1.
    clear - HF H SA1 SA2 XB. Z.div_mod_to_equations. lia.
  - (clear - H SH1 SA2 XG; lia).
Qed.

(*       , seat G's row 60 (the both image): S's frame cell [sa + 280, sa + 288), which the head wrote, is kept by
   the real path's       store at sa - 4096 (l.131480 `sd zero,0(sp)`) *)
Lemma c280_keep : forall m2 m3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(sa - 4096, 8)] m2 m3 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m2 (sa + 280) 8 S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m3 (sa + 280) 8 S.
Proof using HAS HSP1 HAF.
  intros m2 m3 HAG3 HC. pose proof sp_hi as (SH1 & SH2). pose proof sa_f as (SA1 & SA2).
  unfold HIGHMEM_LO, BT_FRAME6a in *.
  apply (cell_agree_out s6a_segs _ m2 m3 (sa + 280) 8 S HAG3); [| (clear - SH1 SA2; lia) | cbn; (clear - SH2 SA2; lia) | exact HC].
  intros x Hx Hin. cbn [in_franges] in Hin. (clear - Hx Hin; lia).
Qed.

Lemma desc_rng : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (AddrAU.d_static_l_desc / 2 ^ 3 + 2147450880) 25.
Proof using HRDESC.
  replace (AddrAU.d_static_l_desc / 2 ^ 3 + 2147450880) with DESC_SH_LO by (vm_compute; reflexivity). replace 25 with (DESC_SH_HI - DESC_SH_LO) by (vm_compute; reflexivity).
  exact HRDESC.
Qed.
Lemma tab_rng : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (AddrAU.d__dist_code / 2 ^ 3 + 2147450880) 425.
Proof using HRTAB.
  replace (AddrAU.d__dist_code / 2 ^ 3 + 2147450880) with TAB_SH_LO by (vm_compute; reflexivity). replace 425 with (TAB_SH_HI - TAB_SH_LO) by (vm_compute; reflexivity).
  exact HRTAB.
Qed.

(* the walk's context on either frame: everything but the frame-specific facts *)
Lemma walk_ctx : forall m3, agree_out (GC ++ [(sa - 4096, 8)]) mem m3 -> mem_grows mem m3 ->
  BtA_1.BTHa (F ++ EXT) mem0 m3 S p PBL ds ra sp sa RNG.
Proof using HLb HFS Hret HS8 HBR HRC Hcf HFK HSF HPF HSZ HAS HIMG HSP1 HRI HRF HRFs HRS HRSs HPBA HAF HFKB.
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
      apply BtA_25.in_franges_app_l. apply HFf. cbn [in_franges] in Hx. pose proof SA. unfold BT_FRAME6a in *. (clear - Hx H; lia).
    + apply gcp_disj_cl; [exact HAS | exact HfS | exact HSF].
    + apply gcp_disj_cl; [exact HPBA | exact HfP | exact HPF].
  - apply (trees_rod_far _ mem m3 HRC HAG3). intros x Hx. apply BtA_25.in_franges_app in Hx.
    destruct Hx as [Hx|Hx]; [exact (gc_noimg x Hx)|]. cbn [in_franges] in Hx. pose proof SA.
    unfold IMG6A_LO, IMG6A_HI, BT_FRAME6a, HIGHMEM_LO in *. (clear - SH1 Hx H; lia).
  - apply (shz0_agree s6a_segs _ mem m3 S dsl_SIZE HAG3); [| exact HSZ].
    apply gcp_disj_sh; [exact HAS | unfold dsl_SIZE; lia | exact HfS | exact HSF].
  - exact HAS.
  - exact HAF.
  - exact SA.
  - exact HRI.
  - exact HRF.
  - exact HRS.
  - exact HRSs.
  - (*       , the both BTHa's bta_hi *) exact SH1.
  - (*       , the both BTHa's bta_img: F by the layer's premise, the frame's shadow by ext_rng *)
    intros x Hx Hi. apply BtA_25.in_franges_app in Hx. destruct Hx as [Hx|Hx]; [exact (HIMG x Hx Hi)|].
    pose proof (ext_rng x Hx) as (_ & E2). unfold IMG6A_LO, IMG6A_HI in Hi. (clear - Hi E2; lia).
Qed.

(* the walk's other premises that hold on either frame *)
Lemma walk_pre : forall m3, agree_out (GC ++ [(sa - 4096, 8)]) mem m3 -> mem_grows mem m3 ->
  shz0 s6a_segs m3 (SDAa t) 32 /\ (STP R6a t <> 0 -> shz0 s6a_segs m3 (STP R6a t) (4 * BtA_2.slenA t))
  /\ shz s6a_segs m3 (EXP R6a t) (4 * (sd_elems t - sd_extra_base t))
  /\ rt_cellsA m3 /\ Mem.mem_inv s6a_segs m3 /\ rwin m3 S dsl_SIZE.
Proof using Hcf HRT HMI HAS HRW HTT HSP1 HAF HFKB.
  intros m3 HAG3 G03. pose proof sp_hi as (SH1 & SH2). pose proof sa_f as SA.
  pose proof Hcf as (Hsp' & HFf & MF0 & HfS & HfP). unfold BT_FRAME6a in *.
  destruct (tab_facts mem HTT) as (TSD & TST & TEX).
  assert (DI : forall a n, AddrAU.img_lo <= a -> a + n <= AddrAU.img_hi -> 0 < n ->
             disj_franges (GC ++ [(sa - 4096, 8)]) (shadow_of a) (Z.of_nat (nshz a n))).
  { intros a n H1 H2 H3. pose proof fake_place as FP. apply gcp_disj_sh; [unfold amem_rng, SHB; (clear - H1 H2; lia) | (clear - H3; lia) | unfold BT_FRAME6a, HIGHMEM_LO in *; (clear - SH1 H2; lia) |].
    destruct FP as [FP|FP]; unfold AFake_iface.FAKESZ, HIGHMEM_LO in *; (clear - H2 FP; lia). }
  assert (NOI : forall x, in_franges (GC ++ [(sa - 4096, 8)]) x -> ~ (IMG6A_LO <= x < IMG6A_HI)).
  { intros x Hx. apply BtA_25.in_franges_app in Hx. destruct Hx as [Hx|Hx]; [exact (gc_noimg x Hx)|].
    cbn [in_franges] in Hx. unfold IMG6A_LO, IMG6A_HI, HIGHMEM_LO in *. (clear - SH1 SA Hx; lia). }
  pose proof (BtA_23W.EXP_rngW t) as REX. pose proof (BtA_23W.SDA_rngA t) as RSD.
  split; [apply (shz0_agree s6a_segs _ mem m3 _ _ HAG3 (DI (SDAa t) 32 ltac:((clear - RSD; lia)) ltac:((clear - RSD; lia)) ltac:(lia)) TSD)|].
  split.
  { intros Hs. pose proof (BtA_2.STP_rodA t Hs) as RST. pose proof (BtA_23W.slen_posA t) as RSL.
    apply (shz0_agree s6a_segs _ mem m3 _ _ HAG3
             (DI (STP R6a t) (4 * BtA_2.slenA t) ltac:((clear - RST; lia)) ltac:((clear - RST; lia)) ltac:((clear - RSL; lia))) (TST Hs)). }
  split; [apply (shz_agree s6a_segs _ mem m3 (EXP R6a t) (4 * (sd_elems t - sd_extra_base t)) ltac:((clear - REX; lia)) ltac:((clear - REX; lia)) HAG3
                   (DI (EXP R6a t) (4 * (sd_elems t - sd_extra_base t)) ltac:((clear - REX; lia)) ltac:((clear - REX; lia)) ltac:((clear - REX; lia))) TEX)|].
  split; [exact (DeflKitA6a.rt_cellsA_agree _ mem m3 HRT HAG3 NOI)|].
  split.
  { apply (proj1 rom_local6a_mem_inv mem m3 HMI). intros x Hx. apply HAG3. intro Hin. exact (NOI _ Hin Hx). }
  exact (BtA_23.rwin_grow S mem m3 dsl_SIZE HRW G03).
Qed.

End Main.
End Asm.
End FXG.
