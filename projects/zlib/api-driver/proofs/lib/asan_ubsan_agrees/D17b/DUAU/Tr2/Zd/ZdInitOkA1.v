(*            (shared C5               , rules                ):                              ,                 11-15 text                               (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*          (               ),           , D2W share (                                 ; owner         ): the WRITER of
   this AU text (                       row Zd/ZdInitOkA[1-3]). Base:         's port copy                                 
   (port_r4 +            , retarget_r5). PROOF-ONLY speed edits for      (the port: 92 s, worst sentence 33 s): six alignment
   facts proved once in an empty context (m16_32_16A .. m8_2mulA, applied by the Local Ltac zmA) replace
   Z.div_mod_to_equations over the tail's whole context; `clear - <facts>` before the placement goals' lia and before tauto;
   bmap5A rewrites one comparison at a time. Statements, Definitions and Section binders are unchanged against that copy
   (                    0 differences; the 6 lemmas are the only additions);                            This text does not
   Require Lib.LiaTuning itself (                  ); the guarded `first [clear - <facts>; lia | lia]` cuts keep plain lia
   as the fallback. *)
(*                             (      ): over                                                                 1 border Require(s) re-pointed at the twin's D17b/ texts, 2 line(s) changed; nothing else differs *)
(*        (                ), seat of              (lent by             ),             the BOTH twin of                    
   (template md5                                 ; rule 4c): the Require lines and the whole-path names of bound texts
   are re-bound to their Both twins; every head is the template's word for word. The template's head follows. *)
(*              (ASan deflate, deflateInit2_'s whole call,           ): the success tail's representation. All five grants
   made (the state struct and window / prev / head / pending_buf), deflateInit2_'s stores done (A_diStmt.adi_ok), the
   heap list with the five new blocks first: the entry form ZdInitRstA.srep_defA_atI0 of U's twin
   (ZdInitRepA.init_srepI0A), with the blocks, apartness, placement and shadow read off the heap interface (U's
   ZdInit2U success tail, SR0):
   - [all_apart_blocksA]: ranges inside distinct listed heap blocks are pairwise apart (U's ZdInitLibU.all_apart_blocks);
   - [bmap5A]: the table with the five grants in front names them (ids distinct);
   - [ok_repA]: the representation at the tail jump to deflateReset. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState Deflate DeflInitLib.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DS6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdInitRstA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdInitRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_diStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import ZdEndA2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdInitRepU.
(*           no Require of Lib.LiaTuning here (                  ). *)   (*                the pruning lia *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation mem := (word -> option byte).

(** the table with five entries in front names them *)
Lemma bmap5A : forall (b4 b3 b2 b1 b0 : N) (q4 q3 q2 q1 q0 : aptrA * Z) (k4 k3 k2 k1 k0 : ablk3) bl LBL,
  List.NoDup [b4; b3; b2; b1; b0] ->
  let BL := (b4, q4) :: (b3, q3) :: (b2, q2) :: (b1, q1) :: (b0, q0) :: bl in
  let LL := k4 :: k3 :: k2 :: k1 :: k0 :: LBL in
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA BL LL b4 = Some k4 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA BL LL b3 = Some k3 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA BL LL b2 = Some k2 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA BL LL b1 = Some k1
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA BL LL b0 = Some k0.
Proof.
  intros b4 b3 b2 b1 b0 q4 q3 q2 q1 q0 k4 k3 k2 k1 k0 bl LBL ND BL LL.
  apply NoDup_cons_iff in ND as [N4 ND]. apply NoDup_cons_iff in ND as [N3 ND].
  apply NoDup_cons_iff in ND as [N2 ND]. apply NoDup_cons_iff in ND as [N1 _].
  cbn [In] in N4, N3, N2, N1.
  subst BL LL. destruct q4, q3, q2, q1, q0. cbn [bmapA].
  rewrite !N.eqb_refl.
  (*                each comparison rewritten once (was a destruct + subst per comparison) *)
  assert (NE : forall x y : N, x <> y -> N.eqb x y = false) by (intros x y H; apply N.eqb_neq; exact H).
  repeat match goal with |- context [N.eqb ?x ?y] =>
    rewrite (NE x y) by (intros E; rewrite E in *; clear - N4 N3 N2 N1; tauto) end.
  repeat split.
Qed.

(**                the alignment facts the representation needs, each proved once in an empty context (the 11-15 text ran
    Z.div_mod_to_equations over the whole tail's context, 4 - 33 s a sentence) *)
Lemma m16_32_16A : forall x, x mod 16 = 0 -> (x + 32) mod 16 = 0. Proof. intros x H. Z.div_mod_to_equations. lia. Qed.
Lemma m16_32_8A : forall x, x mod 16 = 0 -> (x + 32) mod 8 = 0. Proof. intros x H. Z.div_mod_to_equations. lia. Qed.
Lemma m16_8A : forall x, x mod 16 = 0 -> x mod 8 = 0. Proof. intros x H. Z.div_mod_to_equations. lia. Qed.
Lemma m8_mul2A : forall x, x mod 8 = 0 -> (x * 2) mod 8 = 0. Proof. intros x H. Z.div_mod_to_equations. lia. Qed.
Lemma m8_mul4A : forall x, x mod 8 = 0 -> (x * 4) mod 8 = 0. Proof. intros x H. Z.div_mod_to_equations. lia. Qed.
Lemma m8_2mulA : forall x, x mod 8 = 0 -> (2 * x) mod 8 = 0. Proof. intros x H. Z.div_mod_to_equations. lia. Qed.
Local Ltac zmA := first [ apply m16_32_16A; assumption | apply m16_32_8A; assumption | apply m16_8A; assumption
                        | apply m8_mul2A; assumption | apply m8_mul4A; assumption | apply m8_2mulA; assumption
                        | reflexivity ].

Section Kit.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).

  (** one range against the later ones *)
  Lemma apart_oneA : forall L RNG st LB (m : mem) (b : ablk3) (ra rn : Z) (bs : list ablk3) (rs : list (Z * Z)),
    AHEAPa L RNG st LB m -> In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock b) LB -> (forall b', In b' bs -> In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock b') LB) ->
    ~ In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock b) (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock bs) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b <= ra -> ra + rn <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size b -> 0 <= rn ->
    Forall2 (fun b r => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b <= fst r /\ fst r + snd r <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size b /\ 0 <= snd r) bs rs ->
    Forall (fun bk => ra + rn <= fst bk \/ fst bk + snd bk <= ra) rs.
  Proof.
    intros L RNG st LB m b ra rn bs rs HA IB IN NI R1 R2 R3 F2.
    induction F2 as [|b' r' bs' rs' Hbr' F2' IH']; [constructor|].
    constructor.
    - assert (NE : to_ablock b <> to_ablock b') by (intros E; apply NI; left; rewrite E; reflexivity).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HA
                    IB (IN b' (or_introl eq_refl)) NE) as DJ.
      destruct b as [[p A] n], b' as [[p' A'] n']. unfold ab3_addr, ab3_size in *. cbn in DJ, Hbr', R1, R2 |- *. lia.
    - apply IH'; [intros x Hx; apply IN; right; exact Hx| intros X; apply NI; right; exact X].
  Qed.

  (** ranges inside distinct listed heap blocks are pairwise apart *)
  Lemma all_apart_blocksA : forall L RNG st LB (m : mem) (bs : list ablk3) (rs : list (Z * Z)),
    AHEAPa L RNG st LB m -> (forall b, In b bs -> In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock b) LB) -> List.NoDup (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock bs) ->
    Forall2 (fun b r => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b <= fst r /\ fst r + snd r <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size b /\ 0 <= snd r) bs rs ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.all_apartA rs.
  Proof.
    intros L RNG st LB m bs rs HA IN ND F2. induction F2 as [|b r bs rs Hbr F2 IH]; [exact I|].
    destruct r as [ra rn]. cbn [ZdRepA.all_apartA map fst snd] in *. apply NoDup_cons_iff in ND as [NI ND].
    destruct Hbr as (R1 & R2 & R3).
    split; [| apply IH; [intros b' Hb'; apply IN; right; exact Hb'| exact ND]].
    exact (apart_oneA L RNG st LB m b ra rn bs rs HA (IN b (or_introl eq_refl)) (fun b' H => IN b' (or_intror H)) NI
             R1 R2 R3 F2).
  Qed.

  (** the success tail's representation: the twin's entry form at the tail jump *)
  Lemma ok_repA : forall L RNG st (LB LBL : list ablk3) (FK : list ablock) (m : mem) (bl : list (N * (aptrA * Z)))
      (HA : Z -> option Z) za zf (b0 b1 b2 b3 b4 : N) (p0 pW pP pH pB : aptrA) (A0 AW AP AH AB : Z)
      (body bW bP bH bB : list byte) (bz : ablk3) cs pv wr wb9 ml lv st0,
    AHEAPa L RNG st (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock ([(pB, AB, 32 + Z.shiftl 1 (ml + 6) * 4); (pH, AH, 32 + Z.shiftl 1 (ml + 7) * 2);
                                     (pP, AP, 32 + Z.shiftl 1 wb9 * 2); (pW, AW, 32 + Z.shiftl 1 wb9 * 2);
                                     (p0, A0, 32 + 1 * 5968)] ++ LB ++ LBL) ++ FK) m ->
    List.NoDup [b4; b3; b2; b1; b0] ->
    In bz LB -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr bz <= pv -> pv + 112 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr bz + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size bz ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pv [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 48 (repeat (Z_to_bv 8 0) 48)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 48) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.adi_strm 0 (A0 + 32) za zf 0) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 88) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 24 (repeat (Z_to_bv 8 0) 24)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (A0 + 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.adi_ok body pv wr wb9 ml lv st0 (AW + 32) (AP + 32) (AH + 32) (AB + 32)) ->
    length body = 5968%nat ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (AW + 32) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat (Z.shiftl 1 wb9 * 2)) bW] -> length bW = Z.to_nat (Z.shiftl 1 wb9 * 2) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (AP + 32) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat (Z.shiftl 1 wb9 * 2)) bP] -> length bP = Z.to_nat (Z.shiftl 1 wb9 * 2) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (AH + 32) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat (Z.shiftl 1 (ml + 7) * 2)) bH] ->
    length bH = Z.to_nat (Z.shiftl 1 (ml + 7) * 2) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (AB + 32) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat (Z.shiftl 1 (ml + 6) * 4)) bB] ->
    length bB = Z.to_nat (Z.shiftl 1 (ml + 6) * 4) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pv 112 ->
    0 <= wr <= 2 -> 9 <= wb9 <= 15 -> 1 <= ml <= 9 -> 0 <= lv <= 9 ->
    0 < pv -> pv mod 8 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng pv 112 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= pv ->
    let TW := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitRepU.twinI body bW bP bH bB b0 b1 b2 b3 b4 cs wr wb9 ml lv st0 (AB + 32) in
    let BL := (b4, (pB, 32 + Z.shiftl 1 (ml + 6) * 4)) :: (b3, (pH, 32 + Z.shiftl 1 (ml + 7) * 2))
              :: (b2, (pP, 32 + Z.shiftl 1 wb9 * 2)) :: (b1, (pW, 32 + Z.shiftl 1 wb9 * 2)) :: (b0, (p0, 32 + 1 * 5968)) :: bl in
    let LL := [(pB, AB, 32 + Z.shiftl 1 (ml + 6) * 4); (pH, AH, 32 + Z.shiftl 1 (ml + 7) * 2);
               (pP, AP, 32 + Z.shiftl 1 wb9 * 2); (pW, AW, 32 + Z.shiftl 1 wb9 * 2); (p0, A0, 32 + 1 * 5968)] ++ LBL in
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitRstA.srep_defA_atI0 za zf 32 m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA BL LL) HA pv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm0 TW (A0 + 32)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.DSP pv (AW + 32) (AP + 32) (AH + 32) (AB + 32)) 0.
  Proof.
    intros L RNG st LB LBL FK m bl HA za zf b0 b1 b2 b3 b4 p0 pW pP pH pB A0 AW AP AH AB body bW bP bH bB bz cs pv wr wb9
      ml lv st0 HP ND IZ Z1 Z2 ZS0 ZSW ZS88 DS LEN CW LW CP LP CH LH CB LB' SHZ WR WB ML LV PV0 PV8 PVR PVI TW BL LL.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    set (WS := Z.shiftl 1 wb9) in *. set (HS := Z.shiftl 1 (ml + 7)) in *. set (LBS := Z.shiftl 1 (ml + 6)) in *.
    assert (EWS : WS = 2 ^ wb9) by (unfold WS; apply Z.shiftl_1_l).
    assert (EHS : HS = 2 ^ (ml + 7)) by (unfold HS; apply Z.shiftl_1_l).
    assert (ELB : LBS = 2 ^ (ml + 6)) by (unfold LBS; apply Z.shiftl_1_l).
    assert (WSR : 512 <= WS <= 2 ^ 15) by (rewrite EWS; split; [change 512 with (2 ^ 9)|]; apply Z.pow_le_mono_r; lia).
    assert (HSR : 256 <= HS <= 2 ^ 16) by (rewrite EHS; split; [change 256 with (2 ^ 8)|]; apply Z.pow_le_mono_r; lia).
    assert (LBR : 128 <= LBS <= 2 ^ 15) by (rewrite ELB; split; [change 128 with (2 ^ 7)|]; apply Z.pow_le_mono_r; lia).
    assert (WS8 : WS mod 8 = 0) by (rewrite EWS; replace wb9 with (3 + (wb9 - 3)) by lia; rewrite Z.pow_add_r by lia;
                                     rewrite Z.mul_comm; apply Z.mod_mul; lia).
    assert (HS8 : HS mod 8 = 0) by (rewrite EHS; replace (ml + 7) with (3 + (ml + 4)) by lia; rewrite Z.pow_add_r by lia;
                                     rewrite Z.mul_comm; apply Z.mod_mul; lia).
    assert (LB8 : LBS mod 8 = 0) by (rewrite ELB; replace (ml + 6) with (3 + (ml + 3)) by lia; rewrite Z.pow_add_r by lia;
                                      rewrite Z.mul_comm; apply Z.mod_mul; lia).
    (* the six blocks' facts *)
    assert (INL : forall b, In b ([(pB, AB, 32 + LBS * 4); (pH, AH, 32 + HS * 2); (pP, AP, 32 + WS * 2);
                                   (pW, AW, 32 + WS * 2); (p0, A0, 32 + 1 * 5968)] ++ LB ++ LBL) ->
                       In (to_ablock b) (map to_ablock ([(pB, AB, 32 + LBS * 4); (pH, AH, 32 + HS * 2);
                                   (pP, AP, 32 + WS * 2); (pW, AW, 32 + WS * 2); (p0, A0, 32 + 1 * 5968)] ++ LB ++ LBL) ++ FK))
      by (intros b Hb; apply in_or_app; left; apply in_map; exact Hb).
    destruct (ablk3_factsA AI _ _ _ _ _ (pB, AB, 32 + LBS * 4) HP (INL _ ltac:(left; reflexivity)))
      as (KB & NB1 & TB & MB & _ & _ & SB).
    destruct (ablk3_factsA AI _ _ _ _ _ (pH, AH, 32 + HS * 2) HP (INL _ ltac:(right; left; reflexivity)))
      as (KH & NH1 & TH & MH & _ & _ & SH).
    destruct (ablk3_factsA AI _ _ _ _ _ (pP, AP, 32 + WS * 2) HP (INL _ ltac:(right; right; left; reflexivity)))
      as (KP & NP1 & TP & MP & _ & _ & SP).
    destruct (ablk3_factsA AI _ _ _ _ _ (pW, AW, 32 + WS * 2) HP (INL _ ltac:(right; right; right; left; reflexivity)))
      as (KW & NW1 & TW' & MW & _ & _ & SW).
    destruct (ablk3_factsA AI _ _ _ _ _ (p0, A0, 32 + 1 * 5968) HP (INL _ ltac:(right; right; right; right; left; reflexivity)))
      as (KS & NS1 & TS & MS & _ & _ & SS).
    unfold ab3_addr, ab3_size in KB, NB1, TB, MB, SB, KH, NH1, TH, MH, SH, KP, NP1, TP, MP, SP, KW, NW1, TW', MW, SW,
      KS, NS1, TS, MS, SS.
    cbn [fst snd] in KB, NB1, TB, MB, SB, KH, NH1, TH, MH, SH, KP, NP1, TP, MP, SP, KW, NW1, TW', MW, SW, KS, NS1, TS, MS, SS.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in KB, KH, KP, KW, KS.
    (* the table's lookups *)
    destruct (bmap5A b4 b3 b2 b1 b0 (pB, 32 + LBS * 4) (pH, 32 + HS * 2) (pP, 32 + WS * 2) (pW, 32 + WS * 2)
                (p0, 32 + 1 * 5968) (pB, AB, 32 + LBS * 4) (pH, AH, 32 + HS * 2) (pP, AP, 32 + WS * 2)
                (pW, AW, 32 + WS * 2) (p0, A0, 32 + 1 * 5968) bl LBL ND) as (L4 & L3 & L2 & L1 & L0).
    change (bmapA BL LL b4 = Some (pB, AB, 32 + LBS * 4)) in L4.
    change (bmapA BL LL b3 = Some (pH, AH, 32 + HS * 2)) in L3.
    change (bmapA BL LL b2 = Some (pP, AP, 32 + WS * 2)) in L2.
    change (bmapA BL LL b1 = Some (pW, AW, 32 + WS * 2)) in L1.
    change (bmapA BL LL b0 = Some (p0, A0, 32 + 1 * 5968)) in L0.
    (* the representation *)
    assert (PLA : ZdInitRstA.dsk_placeA TW (A0 + 32) (DSP pv (AW + 32) (AP + 32) (AH + 32) (AB + 32))).
    { (* placement *)
      unfold ZdInitRstA.dsk_placeA, ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE.
      change (arr_len (ds_window TW)) with (2 * WS). change (arr_len (ds_prev TW)) with WS.
      change (arr_len (ds_head TW)) with HS. change (arr_len (ds_pending_buf TW)) with (LBS * 4).
      cbn [p_window p_prev p_head p_pending_buf p_strm]. unfold amem_rng, SHB, HIGHMEM_LO in PVR |- *.
      clear - KB KH KP KW KS TB TH TP TW' TS MB MH MP MW MS NB1 NH1 NP1 NW1 NS1 ALO AHI PVR PVI WSR HSR LBR.
      repeat split; first [zmA | lia]. }
    assert (BLA : ZdRepA.dsk_blocksA 32 (bmapA BL LL) TW (A0 + 32) (DSP pv (AW + 32) (AP + 32) (AH + 32) (AB + 32))).
    { (* the five blocks, as the table names them *)
      unfold ZdRepA.dsk_blocksA, ZdRepA.sgrant_atA, ZRepA.grant_atA.
      change (ds_self_blk TW) with b0. change (ds_window_blk TW) with (Some b1). change (ds_prev_blk TW) with (Some b2).
      change (ds_head_blk TW) with (Some b3). change (ds_pending_buf_blk TW) with (Some b4).
      change (arr_len (ds_window TW)) with (2 * WS). change (arr_len (ds_prev TW)) with WS.
      change (arr_len (ds_head TW)) with HS. change (arr_len (ds_pending_buf TW)) with (LBS * 4).
      cbn [p_window p_prev p_head p_pending_buf]. unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE.
      split; [exists (p0, A0, 32 + 1 * 5968); split; [exact L0| cbn; lia]|].
      split; [exists b1; split; [reflexivity|]; exists (pW, AW, 32 + WS * 2); split; [exact L1| cbn; lia]|].
      split; [exists b2; split; [reflexivity|]; exists (pP, AP, 32 + WS * 2); split; [exact L2| cbn; lia]|].
      split; [exists b3; split; [reflexivity|]; exists (pH, AH, 32 + HS * 2); split; [exact L3| cbn; lia]|].
      split; [exists b4; split; [reflexivity|]; exists (pB, AB, 32 + LBS * 4); split; [exact L4| cbn; lia]|].
      intros b blk Hb Lb. unfold ZdRepA.blk_outA.
      change (def_blksA TW) with [b0; b1; b2; b3; b4] in Hb.
      destruct Hb as [<-|[<-|[<-|[<-|[<-|[]]]]]];
        [rewrite L0 in Lb| rewrite L1 in Lb| rewrite L2 in Lb| rewrite L3 in Lb| rewrite L4 in Lb];
        injection Lb as <-; cbn; lia. }
    assert (APA : ZdRepA.dsk_apartA pv (A0 + 32) (DSP pv (AW + 32) (AP + 32) (AH + 32) (AB + 32)) TW).
    { (* the six ranges apart: six distinct heap blocks *)
      unfold ZdRepA.dsk_apartA, ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE.
      change (arr_len (ds_window TW)) with (2 * WS). change (arr_len (ds_prev TW)) with WS.
      change (arr_len (ds_head TW)) with HS. change (arr_len (ds_pending_buf TW)) with (LBS * 4).
      cbn [p_window p_prev p_head p_pending_buf].
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as NDH.
      rewrite !map_app in NDH. apply NoDup_app_remove_r in NDH.
      rewrite app_assoc in NDH. apply NoDup_app_remove_r in NDH.
      apply (all_apart_blocksA L RNG st _ m
               [bz; (p0, A0, 32 + 1 * 5968); (pW, AW, 32 + WS * 2); (pP, AP, 32 + WS * 2); (pH, AH, 32 + HS * 2);
                (pB, AB, 32 + LBS * 4)] _ HP).
      + intros b Hb. apply INL. apply in_or_app.
        destruct Hb as [<-|Hb]; [right; apply in_or_app; left; exact IZ| left; cbn [In] in Hb |- *; clear - Hb; tauto].
      + apply NoDup_cons.
        * intros X. pose proof (in_map to_ablock LB bz IZ) as IB.
          apply (LibRepAP.nodup_app_disjA _ _ (to_ablock bz) NDH); [| exact IB].
          cbn [map In] in X |- *. clear - X. tauto.
        * apply NoDup_app_remove_r in NDH.
          cbn [map] in NDH |- *. apply NoDup_rev in NDH. cbn [rev app] in NDH. exact NDH.
      + destruct bz as [[pz Az] nz]. unfold ab3_addr, ab3_size in Z1, Z2.
        repeat apply Forall2_cons; try apply Forall2_nil; unfold ab3_addr, ab3_size; cbn [fst snd] in *; first [clear - Z1 Z2 KB KH KP KW KS TB TH TP TW' TS MB MH MP MW MS NB1 NH1 NP1 NW1 NS1 ALO AHI PVR PVI WSR HSR LBR; lia | lia]. }
    assert (SHA : ZdRepA.dsk_shA m TW (A0 + 32) (DSP pv (AW + 32) (AP + 32) (AH + 32) (AB + 32))).
    { (* the zero shadow *)
      unfold ZdRepA.dsk_shA, ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE.
      change (arr_len (ds_window TW)) with (2 * WS). change (arr_len (ds_prev TW)) with WS.
      change (arr_len (ds_head TW)) with HS. change (arr_len (ds_pending_buf TW)) with (LBS * 4).
      cbn [p_window p_prev p_head p_pending_buf p_strm].
      split; [exact SHZ|].
      split; [eapply (shz0_of_ablockA m A0 (32 + 1 * 5968)); [exact SS| first [zmA | lia] ..]|].
      split; [eapply (shz0_of_ablockA m AW (32 + WS * 2)); [exact SW| first [zmA | lia] ..]|].
      split; [eapply (shz0_of_ablockA m AP (32 + WS * 2)); [exact SP| first [zmA | lia] ..]|].
      split; [eapply (shz0_of_ablockA m AH (32 + HS * 2)); [exact SH| first [zmA | lia] ..]|].
      eapply (shz0_of_ablockA m AB (32 + LBS * 4)); [exact SB| first [zmA | lia] ..]. }
    exact (ZdInitRepA.init_srepI0A m (bmapA BL LL) HA za zf 32 (A0 + 32) body bW bP bH bB b0 b1 b2 b3 b4 cs wr wb9 ml lv
             st0 pv (AW + 32) (AP + 32) (AH + 32) (AB + 32) _ _ _ _ ZS0 ZSW ZS88 DS LEN CW LW
             ltac:(rewrite Z2Nat.id by (first [clear - WSR HSR LBR; lia | lia]); first [clear - WSR HSR LBR; lia | lia]) CP LP ltac:(rewrite Z2Nat.id by (first [clear - WSR HSR LBR; lia | lia]); first [clear - WSR HSR LBR; lia | lia])
             CH LH ltac:(rewrite Z2Nat.id by (first [clear - WSR HSR LBR; lia | lia]); first [clear - WSR HSR LBR; lia | lia]) CB LB' ltac:(rewrite Z2Nat.id by (first [clear - WSR HSR LBR; lia | lia]); first [clear - WSR HSR LBR; lia | lia])
             WR WB ML LV PV0 PV8 ltac:(unfold amem_rng, SHB, HIGHMEM_LO in PVR; first [clear - PVR PVI ALO AHI; lia | lia]) ltac:(first [clear; lia | clear - WSR HSR LBR ALO AHI PVR PVI KB KH KP KW KS; lia | lia])
             ltac:(first [zmA | clear - KB KH KP KW KS TB TH TP TW' TS ALO AHI WSR HSR LBR; lia | lia]) PLA BLA APA SHA).
  Qed.
End Kit.
