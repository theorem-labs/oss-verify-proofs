(*            (shared C5               , rules                ):                            ,                 11-15 text                         (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*     (          P1,               ): the 11-15 decimal address literals named in          's ASan r2 forms (AddrAU names;
   addr! = Lib.AddrEval, the value as a literal): image range img_lo / img_hi, A_SHGOT / A_SHVAR, img_hi / 8, the order table
   d_inflateBack__order; values (u16 bounds, loop bounds, FAKESZ / 8) are kept. *)
(* RETARGET (          P1, claim                         ): AddrAU names by                    the 11-15 AddrA aliases
   d_inflate__fixedtables__* / d_infback__fixedtables__* (:= d_lenfix / d_distfix, 11-15 AddrA l.14783-14786) -> AddrAU
   d_lenfix / d_distfix; names only AddrAUo defines (struct size / offsets,           G1) -> AddrAUo. *)
(* unit-d (Both/ layer,           ;             's        "yours"): the both image's twin of           's ASan              the same proof with the both image's top AddrAU.img_hi = ABase.AIMG_HI =          (       ; ASan         ) and the both texts' paths (                ,                        ,                      ); the stack bound ZiBackStmtA.IB_STACK_A is 640 + 16384 on both images (the save area 608 + 31 < 640). The template's header follows. *)
(*            (ZIB_A, E3 part b,           ): the walk's context [ibctx] for inflateBack's call on the dsl ASan image,
   the ASan twin of                     The values: sp, the entry registers, strm pv, the state S, the ctx cp, the
   window w (32 KiB), next_in nin (NN bytes), in()'s bytes inp (INN), the fake frame F __asan_stack_malloc_0 gave
   `next`, and the callees' sp FA (the save area's realigned base). The facts are the statement's
   (DUA/Zi/ZiBackStmtA.inflateBack_stmtA), with the heap's blocks below ATOP (AMalloc_iface.AI_block_bounds) and apart
   from F (AI_blocks_disjoint, AI_blocks_nodup) given as two block laws; NN / INN abstract the two zlengths. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiBackStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require AddrAUo.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Module ZB := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr * Z * Z)%type.
#[local] Abbreviation ab_addr := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr.
#[local] Abbreviation ab_size := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size.

(* a fact kept out of lia's sight until a goal names it *)
Definition hidb (P : Prop) : Prop := P.
Ltac hide_disjb := repeat match goal with H : ?A \/ ?B |- _ => change (hidb (A \/ B)) in H end.

(** J6BP/IbE3ap.apart_pw, restated: a range none of whose points satisfies [P] is apart from a range all of whose points
    do (an empty range by its start point) *)
Lemma apart_pwA : forall a n X k (P : Z -> Prop), 0 <= n -> 0 < k -> (forall x, X <= x < X + k -> P x) ->
  (n = 0 -> ~ P a) -> (forall x, a <= x < a + n -> ~ P x) -> a + n <= X \/ X + k <= a.
Proof.
  intros a n X k P Hn Hk HP H0 H.
  destruct (Z_le_gt_dec (a + n) X) as [E|E]; [left; exact E|].
  destruct (Z_le_gt_dec (X + k) a) as [E'|E']; [right; exact E'|].
  exfalso. destruct (Z.eq_dec n 0) as [Z0|Z0].
  - apply (H0 Z0). apply HP. lia.
  - apply (H (Z.max a X)); [lia|]. apply HP. lia.
Qed.

Lemma zbXA_strm : forall BM pv cp w ist x, pv <= x < pv + 112 -> ZB.zbXA BM pv cp w ist x.
Proof. intros. unfold ZB.zbXA, LibRepA.fp_strmA. left. lia. Qed.
Lemma zbXA_ctx : forall BM pv cp w ist x, cp <= x < cp + 48 -> ZB.zbXA BM pv cp w ist x.
Proof. intros. unfold ZB.zbXA, ZB.IBC_SIZE_A. right; left. lia. Qed.
Lemma zbXA_win : forall BM pv cp w ist x, w <= x < w + 32768 -> ZB.zbXA BM pv cp w ist x.
Proof. intros. unfold ZB.zbXA, ZB.WIN_A. right; right; left. lia. Qed.
Lemma zbXA_blk : forall BM pv cp w ist x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.fp_blksA BM (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.inf_blksA ist) x -> ZB.zbXA BM pv cp w ist x.
Proof. intros. unfold ZB.zbXA. right; right; right. assumption. Qed.

(** a range inside one block of a list whose blocks all miss [F, F + 64) misses it *)
Lemma ihl_apart : forall (LBk : list ablock) P n F,
  (forall b, In b LBk -> ab_addr b + ab_size b <= F \/ F + 64 <= ab_addr b) -> ZB.in_heap_listA LBk P n ->
  P + n <= F \/ F + 64 <= P.
Proof. intros LBk P n F H (b & Hb & B1 & B2). destruct (H b Hb); lia. Qed.

(** both image: the shadow of a range ending at or below an 8-aligned X lies below X's (no margin: X is a granule's
    start; ZiBackStmtA.IB_STACK_A leaves the both save area one byte of slack, not eight) *)
Lemma sh_below8 : forall P len X, 0 <= P -> 0 <= len -> X mod 8 = 0 -> P + len <= X ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz P len) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of X.
Proof.
  intros P len X HP Hl HX H. unfold shadow_of, nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  assert (A1 : (P + len - 1) / 8 - P / 8 + 1 >= 0) by (Z.div_mod_to_equations; lia).
  rewrite Z2Nat.id by lia. Z.div_mod_to_equations. lia.
Qed.

(** the shadow of a range below CS - 8 lies below CS's; a 16 KiB stack's lies below the shadow of anything at or above
    its top *)
Lemma sh_below : forall P len X, 0 <= P -> 0 <= len -> P + len + 8 <= X ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz P len) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of X.
Proof.
  intros P len X HP Hl HX. unfold shadow_of, nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  assert (A1 : (P + len - 1) / 8 - P / 8 + 1 >= 0) by (Z.div_mod_to_equations; lia).
  rewrite Z2Nat.id by lia. Z.div_mod_to_equations. lia.
Qed.

Lemma sh_above : forall X P, 0 <= X -> X mod 8 = 0 -> X + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_CSTK <= P ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of X + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz X OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_CSTK) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P.
Proof.
  intros X P HX H8 HP. unfold shadow_of, nshz, IB_CSTK in *. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  assert (E : (X + 16384 - 1) / 8 - X / 8 + 1 = 2048) by (Z.div_mod_to_equations; lia).
  rewrite E. change (Z.of_nat (Z.to_nat 2048)) with 2048. Z.div_mod_to_equations. lia.
Qed.

Lemma sh_byte_below : forall a X, 0 <= a -> a + 64 <= X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a + 8 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of X.
Proof.
  intros a X Ha HX. unfold shadow_of. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  Z.div_mod_to_equations. lia.
Qed.

Section E3bA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

  Lemma e3_ctxA : forall (BM : N -> option ablk3) (LB : list ablk3) (LBk : list ablock) (R0 : bvmap 5 word)
      (sp lo pv S w cp inp nin INN NN F : Z) (ist : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state),
    bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 1) mod 2 = 0 ->
    (* the blocks: below ATOP, apart from `next`'s fake frame; the caller's heap blocks among them *)
    (forall b, In b LBk -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI <= ab_addr b /\ 0 <= ab_size b
                           /\ ab_addr b + ab_size b <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP) ->
    (forall b, In b LBk -> ab_addr b + ab_size b <= F \/ F + 64 <= ab_addr b) ->
    (forall blk, In blk LB -> In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock blk) LBk) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk F (F + 64) -> F mod 64 = 0 ->
    (* the state *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.grant_atA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.HOOK_HDR_A BM (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_self_blk ist) S ZB.ISTATE_SIZE_A ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S ZB.ISTATE_SIZE_A -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= S -> S mod 16 = 0 ->
    (forall b blk, In b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.inf_blksA ist) -> BM b = Some blk -> In blk LB) ->
    (* the stack *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 <= lo -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= lo -> lo + ZB.IB_STACK_A <= sp -> sp <= 2 ^ 47 -> sp mod 16 = 0 ->
    (* strm, the ctx, the window *)
    0 < pv -> pv mod 8 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng pv 112 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= pv -> (pv + 112 <= lo \/ sp <= pv) ->
    ZB.in_heap_listA LBk pv 112 ->
    0 < cp -> cp mod 8 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng cp 48 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= cp -> (cp + 48 <= lo \/ sp <= cp) ->
    ZB.in_heap_listA LBk cp 48 ->
    0 < w -> w mod 8 = 0 ->
    (exists b, In b LB /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b <= w /\ w + 32768 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size b) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng w 32768 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= w ->
    (* in()'s bytes and next_in's *)
    0 < inp -> 0 <= INN < 2 ^ 31 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng inp INN -> (0 < INN -> ZB.in_heap_listA LBk inp INN) ->
    (sp <= inp \/ inp + INN <= lo) -> inp + INN < 2 ^ 47 ->
    0 <= nin -> 0 <= NN < 2 ^ 31 -> (0 < NN -> 0 < nin) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng nin NN -> (0 < NN -> ZB.in_heap_listA LBk nin NN) ->
    (sp <= nin \/ nin + NN <= lo) -> nin + NN < 2 ^ 47 ->
    (* what the call writes, pairwise apart and apart from both inputs *)
    (pv + 112 <= cp \/ cp + 48 <= pv) -> (pv + 112 <= w \/ w + 32768 <= pv) -> (cp + 48 <= w \/ w + 32768 <= cp) ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.fp_blksA BM (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.inf_blksA ist) a ->
       ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.fp_strmA pv a /\ ~ (cp <= a < cp + 48) /\ ~ (w <= a < w + 32768)) ->
    (forall a, inp <= a < inp + INN -> ~ ZB.zbXA BM pv cp w ist a) -> (INN = 0 -> ~ ZB.zbXA BM pv cp w ist inp) ->
    (forall a, nin <= a < nin + NN -> ~ ZB.zbXA BM pv cp w ist a) ->
    (NN = 0 -> nin = 0 \/ ~ ZB.zbXA BM pv cp w ist nin) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibctx (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBCV sp R0 pv S cp w 32768 nin inp INN NN F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.fa_of sp)).
  Proof.
    intros BM LB LBk R0 sp lo pv S w cp inp nin INN NN F ist RAm HBB HFD HLB ABK F64 GA SAM SI S16 LBin
      AL HL LS SP47 SPm PV0 PVm PVA PVI PVL PVH CP0 CPm CPA CPI CPL CPH W0 Wm WB WAM WI
      IP0 INNb IPA IPH IPL IP47 NI0 NNb NIp NIA NIH NIL NI47 DZC DZW DCW DFB DIN E0 DNIN N0.
    (* every disjunction out of lia's sight from the start; a step that needs one names it *)
    change (hidb (0 < NN -> 0 < nin)) in NIp. hide_disjb.
    pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi.
    pose proof (fa_of_bounds sp) as (Fa1 & Fa2). unfold IB_SAVE in Fa1.
    unfold ZB.IB_STACK_A in LS.
    assert (Ei : AddrAU.img_hi = (addr! AddrAU.img_hi)) by reflexivity.
    (* the state's block *)
    destruct GA as (blk & Eb & ES & EN).
    assert (IB : In blk LB) by (apply (LBin (is_self_blk ist)); [left; reflexivity | exact Eb]).
    pose proof (HBB _ (HLB blk IB)) as (SB1 & SB2 & SB3). pose proof (HFD _ (HLB blk IB)) as SBF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in SB1, SB2, SB3, SBF.
    unfold A_hookStmt.HOOK_HDR_A in ES. unfold ZB.ISTATE_SIZE_A in EN, SAM. change AddrAUo.osz_inflate_state with 7176 in EN, SAM.
    assert (SA : S + 7176 <= ATOP) by lia.
    assert (SF : S + 7176 <= F \/ F + 64 <= S) by (destruct SBF; lia). hide_disjb.
    assert (SFB : forall x, S <= x < S + 7176 -> LibRepA.fp_blksA BM (LibRepA.inf_blksA ist) x).
    { intros x Hx. exists (is_self_blk ist), blk. split; [left; reflexivity|]. split; [exact Eb|].
      unfold ArmStmtA.ab3_addr, ArmStmtA.ab3_size. lia. }
    clear Eb ES EN IB SB1 SB2 SB3 SBF LBin.
    (* the window's block *)
    destruct WB as (bw & IW & W1 & W2).
    pose proof (HBB _ (HLB bw IW)) as (WB1 & WB2 & WB3). pose proof (HFD _ (HLB bw IW)) as WBF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in WB1, WB2, WB3, WBF.
    unfold ArmStmtA.ab3_addr, ArmStmtA.ab3_size in W1, W2.
    assert (WA : w + 32768 <= ATOP) by lia.
    assert (WF : w + 32768 <= F \/ F + 64 <= w) by (destruct WBF; lia). hide_disjb.
    clear IW W1 W2 WB1 WB2 WB3 WBF HLB.
    (* `next`'s frame *)
    assert (FB : AddrAU.img_hi <= F /\ F + 64 <= ATOP).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in ABK. lia. }
    assert (FAM : amem_rng F 64).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in ABK.
      unfold amem_rng, SHB, HIGHMEM_LO. lia. }
    pose proof (ihl_apart LBk pv 112 F HFD PVH) as PVF.
    pose proof (ihl_apart LBk cp 48 F HFD CPH) as CPF.
    assert (IPF : INN = 0 \/ inp + INN <= F \/ F + 64 <= inp).
    { destruct (Z.eq_dec INN 0) as [E|E]; [left; exact E| right]. apply (ihl_apart LBk inp INN F HFD). apply IPH. lia. }
    assert (NIF : NN = 0 \/ nin + NN <= F \/ F + 64 <= nin).
    { destruct (Z.eq_dec NN 0) as [E|E]; [left; exact E| right]. apply (ihl_apart LBk nin NN F HFD). apply NIH. lia. }
    clear IPH NIH PVH CPH HFD HBB. hide_disjb.
    (* the pairwise separations *)
    assert (HIX : forall X k, 0 < k -> (forall x, X <= x < X + k -> ZB.zbXA BM pv cp w ist x) ->
                  inp + INN <= X \/ X + k <= inp).
    { intros X k Hk HX. exact (apart_pwA inp INN X k (ZB.zbXA BM pv cp w ist) ltac:(lia) Hk HX E0 DIN). }
    assert (HNX : forall X k, 0 <= X -> 0 < k -> (forall x, X <= x < X + k -> ZB.zbXA BM pv cp w ist x) ->
                  nin + NN <= X \/ X + k <= nin).
    { intros X k HX0 Hk HX. destruct (Z.eq_dec NN 0) as [Z0|Z0].
      - destruct (N0 Z0) as [Ez | Hn]; [left; lia|].
        exact (apart_pwA nin NN X k (ZB.zbXA BM pv cp w ist) ltac:(lia) Hk HX (fun _ => Hn) DNIN).
      - exact (apart_pwA nin NN X k (ZB.zbXA BM pv cp w ist) ltac:(lia) Hk HX (fun E => ltac:(lia)) DNIN). }
    assert (HSZ : S + 7176 <= pv \/ pv + 112 <= S).
    { apply (apart_pwA S 7176 pv 112 (fun x => pv <= x < pv + 112)); [lia | lia | intros x Hx; exact Hx | lia |].
      intros x Hx. exact (proj1 (DFB x (SFB x Hx))). }
    assert (HSC : S + 7176 <= cp \/ cp + 48 <= S).
    { apply (apart_pwA S 7176 cp 48 (fun x => cp <= x < cp + 48)); [lia | lia | intros x Hx; exact Hx | lia |].
      intros x Hx. exact (proj1 (proj2 (DFB x (SFB x Hx)))). }
    assert (HSW : S + 7176 <= w \/ w + 32768 <= S).
    { apply (apart_pwA S 7176 w 32768 (fun x => w <= x < w + 32768)); [lia | lia | intros x Hx; exact Hx | lia |].
      intros x Hx. exact (proj2 (proj2 (DFB x (SFB x Hx)))). }
    pose proof (HIX pv 112 ltac:(lia) (zbXA_strm BM pv cp w ist)) as HIZ.
    pose proof (HIX S 7176 ltac:(lia) (fun x Hx => zbXA_blk BM pv cp w ist x (SFB x Hx))) as HIS.
    pose proof (HIX cp 48 ltac:(lia) (zbXA_ctx BM pv cp w ist)) as HIC.
    pose proof (HIX w 32768 ltac:(lia) (zbXA_win BM pv cp w ist)) as HIW.
    pose proof (HNX pv 112 ltac:(lia) ltac:(lia) (zbXA_strm BM pv cp w ist)) as HNZ.
    pose proof (HNX S 7176 ltac:(lia) ltac:(lia) (fun x Hx => zbXA_blk BM pv cp w ist x (SFB x Hx))) as HNS.
    pose proof (HNX cp 48 ltac:(lia) ltac:(lia) (zbXA_ctx BM pv cp w ist)) as HNC.
    pose proof (HNX w 32768 ltac:(lia) ltac:(lia) (zbXA_win BM pv cp w ist)) as HNW.
    clear HIX HNX SFB DFB DIN E0 DNIN N0. hide_disjb.
    (* the image's static ranges, for bx_am and the shadow separations *)
    assert (IMG : forall a n, 0 <= a -> a + n <= AddrAU.img_hi -> 0 <= n -> amem_rng a n).
    { intros a n H0 H1 H2. unfold amem_rng, SHB. left. lia. }
    assert (ELF : IB_LENFIX = AddrAU.d_lenfix) by reflexivity.
    assert (BLF : 0 <= IB_LENFIX /\ IB_LENFIX + 2048 + 8 <= AddrAU.img_hi) by (split; vm_compute; congruence).
    assert (BDF : 0 <= IB_DISTFIX /\ IB_DISTFIX + 128 + 8 <= AddrAU.img_hi) by (split; vm_compute; congruence).
    assert (BOR : 0 <= IB_ORDER /\ IB_ORDER + 38 + 8 <= AddrAU.img_hi) by (split; vm_compute; congruence).
    assert (BSG : 0 <= A_SHGOT /\ A_SHGOT + 8 <= AddrAU.img_hi) by (split; vm_compute; congruence).
    assert (BSV : 0 <= A_SHVAR /\ A_SHVAR + 8 <= AddrAU.img_hi) by (split; vm_compute; congruence).
    clear ELF.
    set (FA := fa_of sp) in *.
    assert (CS0 : HIGHMEM_LO <= FA - IB_CSTK) by (unfold IB_CSTK; lia).
    assert (CS8 : (FA - IB_CSTK) mod 8 = 0) by (clear - Fa2; unfold IB_CSTK; Z.div_mod_to_equations; lia).
    assert (FA16 : FA mod 16 = 0) by (clear - Fa2; Z.div_mod_to_equations; lia).
    (* the shadow separations, one per range *)
    assert (SHX : forall P len, 0 <= P -> 0 <= len -> (P + len <= FA - IB_CSTK \/ sp <= P) ->
              shadow_of (FA - IB_CSTK) + Z.of_nat (nshz (FA - IB_CSTK) IB_CSTK) <= shadow_of P
              \/ shadow_of P + Z.of_nat (nshz P len) <= shadow_of (FA - IB_CSTK)).
    { intros P len HP Hl [H | H].
      - right. apply sh_below8; [lia | lia | exact CS8 | lia].
      - left. apply sh_above; [unfold IB_CSTK; lia | exact CS8 | unfold IB_CSTK; lia]. }
    assert (NN2 : nin + NN <= FA - IB_CSTK \/ sp <= nin) by (unfold hidb in NIL; unfold IB_CSTK; lia).
    assert (IN2 : inp + INN <= FA - IB_CSTK \/ sp <= inp) by (unfold hidb in IPL; unfold IB_CSTK; lia).
    hide_disjb.
    constructor;
      cbn [bc_sp bc_R0 bc_ZP bc_S bc_CP bc_W bc_WN bc_NIN bc_INP bc_INN bc_NN bc_NF bc_CSP]; fold FA;
      try unfold IB_SAVE; try unfold IB_NFR; try unfold IB_CSTK in *.
    - exact RAm.
    - lia.
    - split; [lia|]. split; [lia|]. clear - F64. Z.div_mod_to_equations. lia.
    - split; [lia|]. split; [lia| exact FA16].
    - unfold amem_rng, SHB, HIGHMEM_LO in PVA. lia.
    - unfold amem_rng, SHB, HIGHMEM_LO in SAM. lia.
    - unfold amem_rng, SHB, HIGHMEM_LO in CPA. lia.
    - unfold amem_rng, SHB, HIGHMEM_LO in WAM. lia.
    - left; lia.
    - left; lia.
    - left; lia.
    - intros x Hx. unfold hidb in PVL, PVF. lia.
    - intros x Hx. unfold hidb in SF. lia.
    - intros x Hx. unfold hidb in CPL, CPF. lia.
    - intros x Hx. unfold hidb in WF. lia.
    - intros x Hx. unfold hidb in IPL, IPF. lia.
    - intros x Hx. unfold hidb in NIL, NIF. lia.
    - unfold hidb in HSZ. lia.
    - exact DZC.
    - exact DZW.
    - exact HSC.
    - exact HSW.
    - exact DCW.
    - lia.
    - exact HIZ.
    - exact HIS.
    - exact HIC.
    - exact HIW.
    - unfold hidb in NIp. split; [lia|]. split; [lia|]. split; [lia|]. exact NIp.
    - exact HNZ.
    - exact HNS.
    - exact HNC.
    - exact HNW.
    - exact PVI.
    - exact CPI.
    - exact SI.
    - exact WI.
    - split; [unfold amem_rng; right; lia|].
      split; [unfold amem_rng; right; lia|].
      split; [exact FAM|]. split; [exact PVA|]. split; [exact SAM|]. split; [exact CPA|]. split; [exact WAM|].
      split; [exact IPA|]. split; [exact NIA|].
      split; [apply IMG; lia|]. split; [apply IMG; lia|]. split; [apply IMG; lia|].
      split; [apply IMG; lia| apply IMG; lia].
    - right. apply sh_byte_below; lia.
    - intros P len HPl.
      repeat destruct HPl as [HPl | HPl]; injection HPl as E1 E2; subst P len; apply SHX; try lia;
        first [ exact IN2 | exact NN2 | (unfold hidb in PVL; lia) | (unfold hidb in CPL; lia) ].
    - lia.
    - rewrite Z.add_mod by lia. rewrite Wm. reflexivity.
  Qed.
End E3bA.
