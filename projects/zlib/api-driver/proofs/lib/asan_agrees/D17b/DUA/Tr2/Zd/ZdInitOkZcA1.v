(*                     (                   ; C5 DUA group A10,                  ): r2 port of         D17b/DUA/Zd/ZdInitOkZcA1.v by           's relabel_a1 + repath_a1 (base md5         ); hand rows:      speed (                    +                     ): Require Import LiaTuning and a text-local lia that tries               's unguarded relevance prune first, the plain lia after; the placement sweep as 22 single-goal sentences (alignment facts first, then the block facts, then the original wide forms; all: fallback), as in ZdInitOkA1 (a112: 7.7 s); BYTECMP: the deflate functions of api-driver.asan are equal to               ; statements and proofs as 11-15. *)
(*              (zc item 3): the zc twin of ZdInitOkA1 (                 , then by hand): zcalloc / zcfree, no header, errno's cell beside          's. NEW. *)
(*              (ASan deflate, deflateInit2_'s whole call,           ): the success tail's representation. All five grants
   made (the state struct and window / prev / head / pending_buf), deflateInit2_'s stores done (A_diStmt.adi_ok), the
   heap list with the five new blocks first: the entry form ZdInitRstA.srep_defA_atI0 of U's twin
   (ZdInitRepA.init_srepI0A), with the blocks, apartness, placement and shadow read off the heap interface (U's
   ZdInit2U success tail, SR0):
   - [all_apart_blocksA]: ranges inside distinct listed heap blocks are pairwise apart (U's ZdInitLibU.all_apart_blocks);
   - [bmap5A]: the table with the five grants in front names them (ids distinct);
   - [ok_repA]: the representation at the tail jump to deflateReset. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState Deflate DeflInitLib.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require ZcHookA ZcHkStmtIA ZcStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd Require ZdInitModelHzU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Monad AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DS6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA ZdInitRstA ZdInitRepA A_diStmt ZdInitRepZcA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require Import ZdEndA2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd Require ZdInitRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import LiaTuning.
Local Ltac prune_rel_ug := ltac2:(Ltac2.Control.enter (fun _ =>
  Ltac2.Std.clear (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.LiaTuning.rv4_ids Ltac2.Init.false (Ltac2.Control.hyps ())))).
Local Ltac rlia := prune_rel_ug; zify_noeuclid_nosat; Z.euclidean_division_equations_cleanup; xlia zchecker.
Local Ltac lia ::= first [ rlia | (Zify.zify; xlia zchecker) ].
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation mem := (word -> option byte).

(** the table with five entries in front names them *)
Lemma bmap5A : forall (b4 b3 b2 b1 b0 : N) (q4 q3 q2 q1 q0 : aptrA * Z) (k4 k3 k2 k1 k0 : ablk3) bl LBL,
  List.NoDup [b4; b3; b2; b1; b0] ->
  let BL := (b4, q4) :: (b3, q3) :: (b2, q2) :: (b1, q1) :: (b0, q0) :: bl in
  let LL := k4 :: k3 :: k2 :: k1 :: k0 :: LBL in
  bmapA BL LL b4 = Some k4 /\ bmapA BL LL b3 = Some k3 /\ bmapA BL LL b2 = Some k2 /\ bmapA BL LL b1 = Some k1
  /\ bmapA BL LL b0 = Some k0.
Proof.
  intros b4 b3 b2 b1 b0 q4 q3 q2 q1 q0 k4 k3 k2 k1 k0 bl LBL ND BL LL.
  apply NoDup_cons_iff in ND as [N4 ND]. apply NoDup_cons_iff in ND as [N3 ND].
  apply NoDup_cons_iff in ND as [N2 ND]. apply NoDup_cons_iff in ND as [N1 _].
  cbn [In] in N4, N3, N2, N1.
  subst BL LL. destruct q4, q3, q2, q1, q0. cbn [bmapA].
  rewrite !N.eqb_refl.
  repeat match goal with |- context [N.eqb ?x ?y] =>
    let E := fresh in destruct (N.eqb_spec x y) as [E|E]; [subst; tauto|] end.
  repeat split.
Qed.

Section Kit.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).

  (** one range against the later ones (over listed blocks of any kind: the z_stream's may be a fake frame) *)
  Lemma apart_oneA : forall L RNG st LB (m : mem) (b : ablock) (ra rn : Z) (bs : list ablock) (rs : list (Z * Z)),
    AHEAPa L RNG st LB m -> In b LB -> (forall b', In b' bs -> In b' LB) -> ~ In b bs ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b <= ra ->
    ra + rn <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b
               + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size b -> 0 <= rn ->
    Forall2 (fun b r => OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b <= fst r
                        /\ fst r + snd r <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b
                                            + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size b /\ 0 <= snd r) bs rs ->
    Forall (fun bk => ra + rn <= fst bk \/ fst bk + snd bk <= ra) rs.
  Proof.
    intros L RNG st LB m b ra rn bs rs HA IB IN NI R1 R2 R3 F2.
    induction F2 as [|b' r' bs' rs' Hbr' F2' IH']; [constructor|].
    constructor.
    - assert (NE : b <> b') by (intros E; apply NI; left; rewrite E; reflexivity).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HA
                    IB (IN b' (or_introl eq_refl)) NE) as DJ.
      lia.
    - apply IH'; [intros x Hx; apply IN; right; exact Hx| intros X; apply NI; right; exact X].
  Qed.

  (** ranges inside distinct listed blocks are pairwise apart *)
  Lemma all_apart_blocksA : forall L RNG st LB (m : mem) (bs : list ablock) (rs : list (Z * Z)),
    AHEAPa L RNG st LB m -> (forall b, In b bs -> In b LB) -> List.NoDup bs ->
    Forall2 (fun b r => OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b <= fst r
                        /\ fst r + snd r <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b
                                            + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size b /\ 0 <= snd r) bs rs ->
    ZdRepA.all_apartA rs.
  Proof.
    intros L RNG st LB m bs rs HA IN ND F2. induction F2 as [|b r bs rs Hbr F2 IH]; [exact I|].
    destruct r as [ra rn]. cbn [ZdRepA.all_apartA map fst snd] in *. apply NoDup_cons_iff in ND as [NI ND].
    destruct Hbr as (R1 & R2 & R3).
    split; [| apply IH; [intros b' Hb'; apply IN; right; exact Hb'| exact ND]].
    exact (apart_oneA L RNG st LB m b ra rn bs rs HA (IN b (or_introl eq_refl)) (fun b' H => IN b' (or_intror H)) NI
             R1 R2 R3 F2).
  Qed.

  (** the success tail's representation: the twin's entry form at the tail jump *)
  Lemma ok_repA {jz0 jz1 : list byte} : forall L RNG st (LB LBL : list ablk3) (FK : list ablock) (m : mem) (bl : list (N * (aptrA * Z)))
      (HA : Z -> option Z) za zf (b0 b1 b2 b3 b4 : N) (p0 pW pP pH pB : aptrA) (A0 AW AP AH AB : Z)
      (body bW bP bH bB : list byte) (bz : ablock) cs pv wr wb9 ml lv st0,
    AHEAPa L RNG st (map to_ablock ([(pB, AB, Z.shiftl 1 (ml + 6) * 4); (pH, AH, Z.shiftl 1 (ml + 7) * 2);
                                     (pP, AP, Z.shiftl 1 wb9 * 2); (pW, AW, Z.shiftl 1 wb9 * 2);
                                     (p0, A0, 1 * 5968)] ++ LB ++ LBL) ++ FK) m ->
    List.NoDup [b4; b3; b2; b1; b0] ->
    In bz (map to_ablock LB ++ FK) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr bz <= pv -> pv + 112 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr bz + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size bz ->
    rw_cells psegs m pv [CB 48 jz0] ->
    rw_cells psegs m (pv + 48) (A_diStmt.adi_strm 0 (A0) za zf 0) ->
    rw_cells psegs m (pv + 88) [CB 24 jz1] ->
    rw_cells psegs m (A0) (A_diStmt.adi_ok body pv wr wb9 ml lv st0 (AW) (AP) (AH) (AB)) ->
    length body = 5968%nat ->
    rw_cells psegs m (AW) [CB (Z.to_nat (Z.shiftl 1 wb9 * 2)) bW] -> length bW = Z.to_nat (Z.shiftl 1 wb9 * 2) ->
    rw_cells psegs m (AP) [CB (Z.to_nat (Z.shiftl 1 wb9 * 2)) bP] -> length bP = Z.to_nat (Z.shiftl 1 wb9 * 2) ->
    rw_cells psegs m (AH) [CB (Z.to_nat (Z.shiftl 1 (ml + 7) * 2)) bH] ->
    length bH = Z.to_nat (Z.shiftl 1 (ml + 7) * 2) ->
    rw_cells psegs m (AB) [CB (Z.to_nat (Z.shiftl 1 (ml + 6) * 4)) bB] ->
    length bB = Z.to_nat (Z.shiftl 1 (ml + 6) * 4) ->
    shz0 psegs m pv 112 ->
    0 <= wr <= 2 -> 9 <= wb9 <= 15 -> 1 <= ml <= 9 -> 0 <= lv <= 9 ->
    0 < pv -> pv mod 8 = 0 -> amem_rng pv 112 -> AddrA.img_hi <= pv ->
    let TW := ZdInitRepU.twinI body bW bP bH bB b0 b1 b2 b3 b4 cs wr wb9 ml lv st0 (AB) in
    let BL := (b4, (pB, Z.shiftl 1 (ml + 6) * 4)) :: (b3, (pH, Z.shiftl 1 (ml + 7) * 2))
              :: (b2, (pP, Z.shiftl 1 wb9 * 2)) :: (b1, (pW, Z.shiftl 1 wb9 * 2)) :: (b0, (p0, 1 * 5968)) :: bl in
    let LL := [(pB, AB, Z.shiftl 1 (ml + 6) * 4); (pH, AH, Z.shiftl 1 (ml + 7) * 2);
               (pP, AP, Z.shiftl 1 wb9 * 2); (pW, AW, Z.shiftl 1 wb9 * 2); (p0, A0, 1 * 5968)] ++ LBL in
    ZdInitRstA.srep_defA_atI0 za zf 0 m (bmapA BL LL) HA pv (ZdInitRepZcA.zjA jz0 jz1) TW (A0)
      (DSP pv (AW) (AP) (AH) (AB)) 0.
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
    assert (INL : forall b, In b ([(pB, AB, LBS * 4); (pH, AH, HS * 2); (pP, AP, WS * 2);
                                   (pW, AW, WS * 2); (p0, A0, 1 * 5968)] ++ LB ++ LBL) ->
                       In (to_ablock b) (map to_ablock ([(pB, AB, LBS * 4); (pH, AH, HS * 2);
                                   (pP, AP, WS * 2); (pW, AW, WS * 2); (p0, A0, 1 * 5968)] ++ LB ++ LBL) ++ FK))
      by (intros b Hb; apply in_or_app; left; apply in_map; exact Hb).
    destruct (ablk3_factsA AI _ _ _ _ _ (pB, AB, LBS * 4) HP (INL _ ltac:(left; reflexivity)))
      as (KB & NB1 & TB & MB & _ & _ & SB).
    destruct (ablk3_factsA AI _ _ _ _ _ (pH, AH, HS * 2) HP (INL _ ltac:(right; left; reflexivity)))
      as (KH & NH1 & TH & MH & _ & _ & SH).
    destruct (ablk3_factsA AI _ _ _ _ _ (pP, AP, WS * 2) HP (INL _ ltac:(right; right; left; reflexivity)))
      as (KP & NP1 & TP & MP & _ & _ & SP).
    destruct (ablk3_factsA AI _ _ _ _ _ (pW, AW, WS * 2) HP (INL _ ltac:(right; right; right; left; reflexivity)))
      as (KW & NW1 & TW' & MW & _ & _ & SW).
    destruct (ablk3_factsA AI _ _ _ _ _ (p0, A0, 1 * 5968) HP (INL _ ltac:(right; right; right; right; left; reflexivity)))
      as (KS & NS1 & TS & MS & _ & _ & SS).
    unfold ab3_addr, ab3_size in KB, NB1, TB, MB, SB, KH, NH1, TH, MH, SH, KP, NP1, TP, MP, SP, KW, NW1, TW', MW, SW,
      KS, NS1, TS, MS, SS.
    cbn [fst snd] in KB, NB1, TB, MB, SB, KH, NH1, TH, MH, SH, KP, NP1, TP, MP, SP, KW, NW1, TW', MW, SW, KS, NS1, TS, MS, SS.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in KB, KH, KP, KW, KS.
    (* the table's lookups *)
    destruct (bmap5A b4 b3 b2 b1 b0 (pB, LBS * 4) (pH, HS * 2) (pP, WS * 2) (pW, WS * 2)
                (p0, 1 * 5968) (pB, AB, LBS * 4) (pH, AH, HS * 2) (pP, AP, WS * 2)
                (pW, AW, WS * 2) (p0, A0, 1 * 5968) bl LBL ND) as (L4 & L3 & L2 & L1 & L0).
    change (bmapA BL LL b4 = Some (pB, AB, LBS * 4)) in L4.
    change (bmapA BL LL b3 = Some (pH, AH, HS * 2)) in L3.
    change (bmapA BL LL b2 = Some (pP, AP, WS * 2)) in L2.
    change (bmapA BL LL b1 = Some (pW, AW, WS * 2)) in L1.
    change (bmapA BL LL b0 = Some (p0, A0, 1 * 5968)) in L0.
    (* the representation *)
    assert (PLA : ZdInitRstA.dsk_placeA TW (A0) (DSP pv (AW) (AP) (AH) (AB))).
    { (* placement *)
      unfold ZdInitRstA.dsk_placeA, ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE.
      change (arr_len (ds_window TW)) with (2 * WS). change (arr_len (ds_prev TW)) with WS.
      change (arr_len (ds_head TW)) with HS. change (arr_len (ds_pending_buf TW)) with (LBS * 4).
      cbn [p_window p_prev p_head p_pending_buf p_strm]. unfold amem_rng, SHB, HIGHMEM_LO in PVR |- *.
      repeat split. only 1: first [ (clear - MB MH MP MW MS PV8; Z.div_mod_to_equations; lia) | (clear - KB KH KP KW KS NB1 NH1 NP1 NW1 NS1 TB TH TP TW' TS MB MH MP MW MS PV0 PV8 PVR PVI WSR HSR LBR WS8 HS8 LB8 ALO AHI EWS EHS ELB; first [ lia | (Z.div_mod_to_equations; lia) ]) | lia | (Z.div_mod_to_equations; lia) ]. only 1: first [ (clear - MB MH MP MW MS PV8; Z.div_mod_to_equations; lia) | (clear - KB KH KP KW KS NB1 NH1 NP1 NW1 NS1 TB TH TP TW' TS MB MH MP MW MS PV0 PV8 PVR PVI WSR HSR LBR WS8 HS8 LB8 ALO AHI EWS EHS ELB; first [ lia | (Z.div_mod_to_equations; lia) ]) | lia | (Z.div_mod_to_equations; lia) ]. only 1: first [ (clear - MB MH MP MW MS PV8; Z.div_mod_to_equations; lia) | (clear - KB KH KP KW KS NB1 NH1 NP1 NW1 NS1 TB TH TP TW' TS MB MH MP MW MS PV0 PV8 PVR PVI WSR HSR LBR WS8 HS8 LB8 ALO AHI EWS EHS ELB; first [ lia | (Z.div_mod_to_equations; lia) ]) | lia | (Z.div_mod_to_equations; lia) ]. only 1: first [ (clear - MB MH MP MW MS PV8; Z.div_mod_to_equations; lia) | (clear - KB KH KP KW KS NB1 NH1 NP1 NW1 NS1 TB TH TP TW' TS MB MH MP MW MS PV0 PV8 PVR PVI WSR HSR LBR WS8 HS8 LB8 ALO AHI EWS EHS ELB; first [ lia | (Z.div_mod_to_equations; lia) ]) | lia | (Z.div_mod_to_equations; lia) ]. only 1: first [ (clear - MB MH MP MW MS PV8; Z.div_mod_to_equations; lia) | (clear - KB KH KP KW KS NB1 NH1 NP1 NW1 NS1 TB TH TP TW' TS MB MH MP MW MS PV0 PV8 PVR PVI WSR HSR LBR WS8 HS8 LB8 ALO AHI EWS EHS ELB; first [ lia | (Z.div_mod_to_equations; lia) ]) | lia | (Z.div_mod_to_equations; lia) ]. only 1: first [ (clear - MB MH MP MW MS PV8; Z.div_mod_to_equations; lia) | (clear - KB KH KP KW KS NB1 NH1 NP1 NW1 NS1 TB TH TP TW' TS MB MH MP MW MS PV0 PV8 PVR PVI WSR HSR LBR WS8 HS8 LB8 ALO AHI EWS EHS ELB; first [ lia | (Z.div_mod_to_equations; lia) ]) | lia | (Z.div_mod_to_equations; lia) ]. only 1: first [ (clear - MB MH MP MW MS PV8; Z.div_mod_to_equations; lia) | (clear - KB KH KP KW KS NB1 NH1 NP1 NW1 NS1 TB TH TP TW' TS MB MH MP MW MS PV0 PV8 PVR PVI WSR HSR LBR WS8 HS8 LB8 ALO AHI EWS EHS ELB; first [ lia | (Z.div_mod_to_equations; lia) ]) | lia | (Z.div_mod_to_equations; lia) ]. only 1: first [ (clear - MB MH MP MW MS PV8; Z.div_mod_to_equations; lia) | (clear - KB KH KP KW KS NB1 NH1 NP1 NW1 NS1 TB TH TP TW' TS MB MH MP MW MS PV0 PV8 PVR PVI WSR HSR LBR WS8 HS8 LB8 ALO AHI EWS EHS ELB; first [ lia | (Z.div_mod_to_equations; lia) ]) | lia | (Z.div_mod_to_equations; lia) ]. only 1: first [ (clear - MB MH MP MW MS PV8; Z.div_mod_to_equations; lia) | (clear - KB KH KP KW KS NB1 NH1 NP1 NW1 NS1 TB TH TP TW' TS MB MH MP MW MS PV0 PV8 PVR PVI WSR HSR LBR WS8 HS8 LB8 ALO AHI EWS EHS ELB; first [ lia | (Z.div_mod_to_equations; lia) ]) | lia | (Z.div_mod_to_equations; lia) ]. only 1: first [ (clear - MB MH MP MW MS PV8; Z.div_mod_to_equations; lia) | (clear - KB KH KP KW KS NB1 NH1 NP1 NW1 NS1 TB TH TP TW' TS MB MH MP MW MS PV0 PV8 PVR PVI WSR HSR LBR WS8 HS8 LB8 ALO AHI EWS EHS ELB; first [ lia | (Z.div_mod_to_equations; lia) ]) | lia | (Z.div_mod_to_equations; lia) ]. only 1: first [ (clear - MB MH MP MW MS PV8; Z.div_mod_to_equations; lia) | (clear - KB KH KP KW KS NB1 NH1 NP1 NW1 NS1 TB TH TP TW' TS MB MH MP MW MS PV0 PV8 PVR PVI WSR HSR LBR WS8 HS8 LB8 ALO AHI EWS EHS ELB; first [ lia | (Z.div_mod_to_equations; lia) ]) | lia | (Z.div_mod_to_equations; lia) ]. only 1: first [ (clear - MB MH MP MW MS PV8; Z.div_mod_to_equations; lia) | (clear - KB KH KP KW KS NB1 NH1 NP1 NW1 NS1 TB TH TP TW' TS MB MH MP MW MS PV0 PV8 PVR PVI WSR HSR LBR WS8 HS8 LB8 ALO AHI EWS EHS ELB; first [ lia | (Z.div_mod_to_equations; lia) ]) | lia | (Z.div_mod_to_equations; lia) ]. only 1: first [ (clear - MB MH MP MW MS PV8; Z.div_mod_to_equations; lia) | (clear - KB KH KP KW KS NB1 NH1 NP1 NW1 NS1 TB TH TP TW' TS MB MH MP MW MS PV0 PV8 PVR PVI WSR HSR LBR WS8 HS8 LB8 ALO AHI EWS EHS ELB; first [ lia | (Z.div_mod_to_equations; lia) ]) | lia | (Z.div_mod_to_equations; lia) ]. only 1: first [ (clear - MB MH MP MW MS PV8; Z.div_mod_to_equations; lia) | (clear - KB KH KP KW KS NB1 NH1 NP1 NW1 NS1 TB TH TP TW' TS MB MH MP MW MS PV0 PV8 PVR PVI WSR HSR LBR WS8 HS8 LB8 ALO AHI EWS EHS ELB; first [ lia | (Z.div_mod_to_equations; lia) ]) | lia | (Z.div_mod_to_equations; lia) ]. only 1: first [ (clear - MB MH MP MW MS PV8; Z.div_mod_to_equations; lia) | (clear - KB KH KP KW KS NB1 NH1 NP1 NW1 NS1 TB TH TP TW' TS MB MH MP MW MS PV0 PV8 PVR PVI WSR HSR LBR WS8 HS8 LB8 ALO AHI EWS EHS ELB; first [ lia | (Z.div_mod_to_equations; lia) ]) | lia | (Z.div_mod_to_equations; lia) ]. only 1: first [ (clear - MB MH MP MW MS PV8; Z.div_mod_to_equations; lia) | (clear - KB KH KP KW KS NB1 NH1 NP1 NW1 NS1 TB TH TP TW' TS MB MH MP MW MS PV0 PV8 PVR PVI WSR HSR LBR WS8 HS8 LB8 ALO AHI EWS EHS ELB; first [ lia | (Z.div_mod_to_equations; lia) ]) | lia | (Z.div_mod_to_equations; lia) ]. only 1: first [ (clear - MB MH MP MW MS PV8; Z.div_mod_to_equations; lia) | (clear - KB KH KP KW KS NB1 NH1 NP1 NW1 NS1 TB TH TP TW' TS MB MH MP MW MS PV0 PV8 PVR PVI WSR HSR LBR WS8 HS8 LB8 ALO AHI EWS EHS ELB; first [ lia | (Z.div_mod_to_equations; lia) ]) | lia | (Z.div_mod_to_equations; lia) ]. only 1: first [ (clear - MB MH MP MW MS PV8; Z.div_mod_to_equations; lia) | (clear - KB KH KP KW KS NB1 NH1 NP1 NW1 NS1 TB TH TP TW' TS MB MH MP MW MS PV0 PV8 PVR PVI WSR HSR LBR WS8 HS8 LB8 ALO AHI EWS EHS ELB; first [ lia | (Z.div_mod_to_equations; lia) ]) | lia | (Z.div_mod_to_equations; lia) ]. only 1: first [ (clear - MB MH MP MW MS PV8; Z.div_mod_to_equations; lia) | (clear - KB KH KP KW KS NB1 NH1 NP1 NW1 NS1 TB TH TP TW' TS MB MH MP MW MS PV0 PV8 PVR PVI WSR HSR LBR WS8 HS8 LB8 ALO AHI EWS EHS ELB; first [ lia | (Z.div_mod_to_equations; lia) ]) | lia | (Z.div_mod_to_equations; lia) ]. only 1: first [ (clear - MB MH MP MW MS PV8; Z.div_mod_to_equations; lia) | (clear - KB KH KP KW KS NB1 NH1 NP1 NW1 NS1 TB TH TP TW' TS MB MH MP MW MS PV0 PV8 PVR PVI WSR HSR LBR WS8 HS8 LB8 ALO AHI EWS EHS ELB; first [ lia | (Z.div_mod_to_equations; lia) ]) | lia | (Z.div_mod_to_equations; lia) ]. only 1: first [ (clear - MB MH MP MW MS PV8; Z.div_mod_to_equations; lia) | (clear - KB KH KP KW KS NB1 NH1 NP1 NW1 NS1 TB TH TP TW' TS MB MH MP MW MS PV0 PV8 PVR PVI WSR HSR LBR WS8 HS8 LB8 ALO AHI EWS EHS ELB; first [ lia | (Z.div_mod_to_equations; lia) ]) | lia | (Z.div_mod_to_equations; lia) ]. only 1: first [ (clear - MB MH MP MW MS PV8; Z.div_mod_to_equations; lia) | (clear - KB KH KP KW KS NB1 NH1 NP1 NW1 NS1 TB TH TP TW' TS MB MH MP MW MS PV0 PV8 PVR PVI WSR HSR LBR WS8 HS8 LB8 ALO AHI EWS EHS ELB; first [ lia | (Z.div_mod_to_equations; lia) ]) | lia | (Z.div_mod_to_equations; lia) ]. all: (Z.div_mod_to_equations; lia). }
    assert (BLA : ZdRepA.dsk_blocksA 0 (bmapA BL LL) TW (A0) (DSP pv (AW) (AP) (AH) (AB))).
    { (* the five blocks, as the table names them *)
      unfold ZdRepA.dsk_blocksA, ZdRepA.sgrant_atA, ZRepA.grant_atA.
      change (ds_self_blk TW) with b0. change (ds_window_blk TW) with (Some b1). change (ds_prev_blk TW) with (Some b2).
      change (ds_head_blk TW) with (Some b3). change (ds_pending_buf_blk TW) with (Some b4).
      change (arr_len (ds_window TW)) with (2 * WS). change (arr_len (ds_prev TW)) with WS.
      change (arr_len (ds_head TW)) with HS. change (arr_len (ds_pending_buf TW)) with (LBS * 4).
      cbn [p_window p_prev p_head p_pending_buf]. unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE.
      split; [exists (p0, A0, 1 * 5968); split; [exact L0| cbn; lia]|].
      split; [exists b1; split; [reflexivity|]; exists (pW, AW, WS * 2); split; [exact L1| cbn; lia]|].
      split; [exists b2; split; [reflexivity|]; exists (pP, AP, WS * 2); split; [exact L2| cbn; lia]|].
      split; [exists b3; split; [reflexivity|]; exists (pH, AH, HS * 2); split; [exact L3| cbn; lia]|].
      split; [exists b4; split; [reflexivity|]; exists (pB, AB, LBS * 4); split; [exact L4| cbn; lia]|].
      intros b blk Hb Lb. unfold ZdRepA.blk_outA.
      change (def_blksA TW) with [b0; b1; b2; b3; b4] in Hb.
      destruct Hb as [<-|[<-|[<-|[<-|[<-|[]]]]]];
        [rewrite L0 in Lb| rewrite L1 in Lb| rewrite L2 in Lb| rewrite L3 in Lb| rewrite L4 in Lb];
        injection Lb as <-; cbn; lia. }
    assert (APA : ZdRepA.dsk_apartA pv (A0) (DSP pv (AW) (AP) (AH) (AB)) TW).
    { (* the six ranges apart: six distinct heap blocks *)
      unfold ZdRepA.dsk_apartA, ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE.
      change (arr_len (ds_window TW)) with (2 * WS). change (arr_len (ds_prev TW)) with WS.
      change (arr_len (ds_head TW)) with HS. change (arr_len (ds_pending_buf TW)) with (LBS * 4).
      cbn [p_window p_prev p_head p_pending_buf].
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as NDH.
      set (G5 := [(pB, AB, LBS * 4); (pH, AH, HS * 2); (pP, AP, WS * 2); (pW, AW, WS * 2); (p0, A0, 1 * 5968)]) in *.
      assert (IZ' : In bz (map to_ablock (G5 ++ LB ++ LBL) ++ FK)).
      { rewrite !map_app. apply in_app_or in IZ as [IZ0|IZ0];
          [apply in_or_app; left; apply in_or_app; right; apply in_or_app; left; exact IZ0
          | apply in_or_app; right; exact IZ0]. }
      assert (NZ : ~ In bz (map to_ablock G5)).
      { intros X. apply in_app_or in IZ as [IZ0|IZ0].
        - pose proof NDH as N1. rewrite !map_app in N1. apply NoDup_app_remove_r in N1.
          apply (LibRepAP.nodup_app_disjA _ _ bz N1); [exact X| apply in_or_app; left; exact IZ0].
        - apply (LibRepAP.nodup_app_disjA _ _ bz NDH); [rewrite map_app; apply in_or_app; left; exact X| exact IZ0]. }
      assert (ND5 : List.NoDup (map to_ablock G5)).
      { pose proof NDH as N1. rewrite !map_app in N1. apply NoDup_app_remove_r in N1. apply NoDup_app_remove_r in N1.
        exact N1. }
      apply (all_apart_blocksA L RNG st _ m
               (bz :: map to_ablock [(p0, A0, 1 * 5968); (pW, AW, WS * 2); (pP, AP, WS * 2); (pH, AH, HS * 2);
                                     (pB, AB, LBS * 4)]) _ HP).
      + intros b Hb. destruct Hb as [<-|Hb]; [exact IZ'|].
        apply in_map_iff in Hb as (k & <- & Hk). apply INL. apply in_or_app; left. unfold G5. cbn [In] in Hk |- *.
        repeat (destruct Hk as [Hk|Hk]; [subst k; repeat (first [left; reflexivity| right])|]); destruct Hk.
      + apply NoDup_cons.
        * intros X. apply NZ. apply in_map_iff in X as (k & <- & Hk). apply in_map. unfold G5. cbn [In] in Hk |- *.
          repeat (destruct Hk as [Hk|Hk]; [subst k; repeat (first [left; reflexivity| right])|]); destruct Hk.
        * pose proof ND5 as NR. apply NoDup_rev in NR. rewrite <- map_rev in NR. unfold G5 in NR. cbn [rev app] in NR.
          exact NR.
      + cbn [map]. repeat apply Forall2_cons; try apply Forall2_nil;
          cbn [to_ablock OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr
               OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size fst snd] in *; lia. }
    assert (SHA : ZdRepA.dsk_shA m TW (A0) (DSP pv (AW) (AP) (AH) (AB))).
    { (* the zero shadow *)
      unfold ZdRepA.dsk_shA, ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE.
      change (arr_len (ds_window TW)) with (2 * WS). change (arr_len (ds_prev TW)) with WS.
      change (arr_len (ds_head TW)) with HS. change (arr_len (ds_pending_buf TW)) with (LBS * 4).
      cbn [p_window p_prev p_head p_pending_buf p_strm].
      split; [exact SHZ|].
      split; [eapply (shz0_of_ablockA m A0 (1 * 5968)); [exact SS| lia| lia| Z.div_mod_to_equations; lia| lia| lia
                                                              | Z.div_mod_to_equations; lia| reflexivity| lia]|].
      split; [eapply (shz0_of_ablockA m AW (WS * 2)); [exact SW| lia| lia| Z.div_mod_to_equations; lia| lia| lia
                                                           | Z.div_mod_to_equations; lia| Z.div_mod_to_equations; lia| lia]|].
      split; [eapply (shz0_of_ablockA m AP (WS * 2)); [exact SP| lia| lia| Z.div_mod_to_equations; lia| lia| lia
                                                           | Z.div_mod_to_equations; lia| Z.div_mod_to_equations; lia| lia]|].
      split; [eapply (shz0_of_ablockA m AH (HS * 2)); [exact SH| lia| lia| Z.div_mod_to_equations; lia| lia| lia
                                                           | Z.div_mod_to_equations; lia| Z.div_mod_to_equations; lia| lia]|].
      eapply (shz0_of_ablockA m AB (LBS * 4)); [exact SB| lia| lia| Z.div_mod_to_equations; lia| lia| lia
                                                     | Z.div_mod_to_equations; lia| Z.div_mod_to_equations; lia| lia]. }
    exact (ZdInitRepZcA.init_srepI0Z m (bmapA BL LL) HA za zf 0 (A0) body bW bP bH bB b0 b1 b2 b3 b4 cs wr wb9 ml lv
             st0 pv (AW) (AP) (AH) (AB) _ _ _ _ ZS0 ZSW ZS88 DS LEN CW LW
             ltac:(rewrite Z2Nat.id by lia; lia) CP LP ltac:(rewrite Z2Nat.id by lia; lia)
             CH LH ltac:(rewrite Z2Nat.id by lia; lia) CB LB' ltac:(rewrite Z2Nat.id by lia; lia)
             WR WB ML LV PV0 PV8 ltac:(unfold amem_rng, SHB, HIGHMEM_LO in PVR; lia) ltac:(lia)
             ltac:(Z.div_mod_to_equations; lia) PLA BLA APA SHA).
  Qed.
End Kit.
