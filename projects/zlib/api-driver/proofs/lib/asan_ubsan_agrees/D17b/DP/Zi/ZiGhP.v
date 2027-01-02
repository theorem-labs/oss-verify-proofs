(* mmap-port            (the team     's        move): ZI_GH_P, plain arm 18's inflateGetHeader contract
   (ZiStmt2DP.inflateGetHeader_stmtP) on the concrete srep_infP (ZiRepP) and header record (ZtHrepP), set-15 / env12.
   The plain inflateGetHeader is 25 instructions: the state check, the wrap test (wrap & 2), then state->head = hp
   and head->done = 0. The second store needs two facts the statement lacks (mmap-port       ,        asked of
               ): the header struct is in a block of LB, and the header's ranges are apart. Until the ruling lands this
   file proves [inflateGetHeader_stmtP2], the statement with those two premises. NEW.
   r2 (          ,             's        "texts match word for word"): stmtP2's premises in ZiStmt2DP r7's order
   (hrep, (a), (b), then the footprint), so the top binds ZI_GH_P by `exact ZiGhP.zi_gh_P2` once r7 lays.
   r3 (          , the window takes pc-inflate's gh-r11b, ZiStmt2DP r7b,                    ): back to r1's order,
   r7b's (hrep, the footprint, (a), (b)); the proof is unchanged. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateApi2 InflateIeq GzHeader.
Import -(notations) ZIface InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP ZRepP ZRepLawsP RMalloc_ifaceP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZtHrepP.   (*      ZtHrepP -> Tr2 *) From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZtRepP.   (*      ZtRepP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.   (* image-free tactics, as the plain arms use *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.   (*      LibRepP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import ZiStmtDP ZiStmt2DP.   (*      ZiStmtDP ZiStmt2DP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require IS6P ZiRepP ZiLawsP ZiEndWalkPProof. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZiKillP.   (*      ZiKillP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import ZiCopyWalkPLem.   (* bf / bt, apart_of_pointwise, rclient_range_statics *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import ZiApiKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
(*                          speed (         step 1, proof-only): lia without zify_cheap_cleanup, as the 11-15 plain arms *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Open Scope Z_scope.
(*               speed: lia over the context without its disjunctions / negations first; when that fails, plain lia *)
Local Ltac lia_nd := first [ (repeat match goal with H : _ \/ _ |- _ => clear H | H : ~ _ |- _ => clear H end); lia | lia ].

#[local] Abbreviation mem := (word -> option byte).

(** the wrap test: [lbu 16(state) ; andi 2] reads bit 1 of the int *)
Lemma land2_zx8 : forall w, Z.land (bv_unsigned (zx8 (Z_to_bv 64 w))) 2 = Z.land w 2.
Proof.
  intros w. unfold zx8. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  apply Z.bits_inj'. intros n Hn. rewrite !Z.land_spec.
  destruct (Z.eq_dec n 1) as [->|N1].
  - rewrite !Z.mod_pow2_bits_low by lia. reflexivity.
  - replace (Z.testbit 2 n) with false; [rewrite !andb_false_r; reflexivity|].
    change 2 with (2^1). rewrite Z.pow2_bits_eqb by lia. symmetry. apply Z.eqb_neq. lia.
Qed.

Lemma land2_b2z : forall w, Z.land w 2 = 2 * Z.b2z (Z.testbit w 1).
Proof.
  intros w. apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec.
  destruct (Z.eq_dec n 1) as [->|N1].
  - destruct (Z.testbit w 1); reflexivity.
  - replace (Z.testbit 2 n) with false.
    + rewrite andb_false_r. destruct (Z.testbit w 1); cbn [Z.b2z]; [|rewrite Z.mul_0_r; symmetry; apply Z.testbit_0_l].
      change (2 * 1) with (2^1). rewrite Z.pow2_bits_eqb by lia. symmetry. apply Z.eqb_neq. lia.
    + change 2 with (2^1). rewrite Z.pow2_bits_eqb by lia. symmetry. apply Z.eqb_neq. lia.
Qed.

(** the header struct lies apart from the state struct (a grant of the stream's blocks) and from the z_stream *)
Lemma hdr_apartP : forall (L : N -> option block) (HA : Z -> option Z) pv ist hid hp h S,
  HA hid = Some hp ->
  (forall a, ZtHrepP.hfp HA hid h a -> ~ fp_strm pv a /\ ~ fp_blks L (inf_blks ist) a) ->
  ZRepP.grant_at L (is_self_blk ist) S ZiRepP.IS_SIZE ->
  (hp + 80 <= S \/ S + 7176 <= hp) /\ (hp + 80 <= pv \/ pv + 112 <= hp).
Proof.
  intros L HA pv ist hid hp h S EHA HFP GS. split.
  - apply apart_of_pointwise; [lia| lia|]. intros a Ha Hb. apply (proj2 (HFP a (hfp_structP HA hid h hp a EHA Ha))).
    apply (ZRepLawsP.grant_in L (is_self_blk ist) S ZiRepP.IS_SIZE a);
      [exact GS| apply ZiLawsP.in_inf_self| unfold ZiRepP.IS_SIZE, ISLayout.isl_SIZE; lia].
  - apply apart_of_pointwise; [lia| lia|]. intros a Ha Hb. apply (proj1 (HFP a (hfp_structP HA hid h hp a EHA Ha))).
    unfold fp_strm. change (Z.of_N SIZEOF_z_stream) with 112. lia.
Qed.

Section GhP.
  Context {rc : runConstT}.

  (** ZiStmt2DP.inflateGetHeader_stmtP on (ZiRepP.srep_inf, ZtHrepP.hrep, ZtHrepP.hfp), with the two premises asked for
      at         [HBLK] the header struct lies in a block of LB; [HAP] the header's ranges are apart *)
  Definition inflateGetHeader_stmtP2 : Prop :=
    forall (st : PState) (LB : list block) (L : N -> option block) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word) (fc : bv 32) (errv : word)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo ab pv hp hid : Z) (z : zstrm) (ist : inflate_state) (h : gz_header),
      zi_pure_pre ZiRepP.srep_inf st LB L HA pv lo ab z ist m errv ra sp tp fc ->
      hid <> 0 -> HA hid = Some hp -> 0 < hp < 2^64 -> ZtHrepP.hrep m HA hid h ->
      (forall a, ZtHrepP.hfp HA hid h a -> ~ fp_strm pv a /\ ~ fp_blks L (inf_blks ist) a) ->
      (exists b, In b LB /\ blk_addr b <= hp /\ hp + 80 <= blk_addr b + blk_size b) ->
      ZtRepP.ranges_apart (ZtRepP.head_ranges HA (hid, h)) ->
      evt psegs
        (fun ms' => let '(ist_r, h') := InflateApi2.inflateGetHeader_m ist hid h in let '(ist', rcv) := ist_r in
           -2^31 <= rcv < 2^31
           /\ zi_pure_postP ZiRepP.srep_inf (fun a => X_state L ist a \/ ZtHrepP.hfp HA hid h a) st LB ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F
                L HA pv lo ab m rcv z ist' (fun m' => ZtHrepP.hrep m' HA hid h') ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 hp) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 P_INFLATEGETHEADER) fc None m (seg_rom psegs)).

  (** the store path's post in a small context: after state->head = hp (S + 56) and head->done = 0 (hp + 72) *)
  Lemma gh_store_post : forall (st : PState) (LB : list block) (L : N -> option block) (HA : Z -> option Z) (m m1 : mem)
      (SPz ab pv : Z) (z : zstrm) (ist st' : inflate_state) (hid hp : Z) (h : gz_header) (S W h0 : Z) (errv : word),
    RHEAP st LB m -> munch [(S + 56, S + 64); (hp + 72, hp + 76)] m m1 -> wmono psegs m m1 ->
    rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab -> ATOP <= SPz -> SPz <= ab ->
    InflateIeq.SEQ ist st' -> ZiSeqR.rqp st' = ZiSeqR.rqp ist -> ZiRepP.srep_inf_at m L HA pv z st' S W h0 ->
    (forall b blk, In b (inf_blks ist) -> L b = Some blk -> In blk LB) ->
    hid <> 0 -> HA hid = Some hp -> 0 < hp < 2^64 -> ZtHrepP.hrep m HA hid h ->
    (forall a, ZtHrepP.hfp HA hid h a -> ~ fp_strm pv a /\ ~ fp_blks L (inf_blks ist) a) ->
    (exists b, In b LB /\ blk_addr b <= hp /\ hp + 80 <= blk_addr b + blk_size b) ->
    ZtRepP.ranges_apart (ZtRepP.head_ranges HA (hid, h)) ->
    rw_cells psegs m1 (S + 56) [C8 (Z_to_bv 64 hp)] -> rw_cells psegs m1 (hp + 72) [C4 (Z_to_bv 64 0)] ->
    RHEAP st LB m1 /\ rw_cells psegs m1 RERRNO [C4 errv] /\ rauxv_ok m1 ab
    /\ rpres LB SPz (fun a => X_state L ist a \/ ZtHrepP.hfp HA hid h a) m m1
    /\ ZiRepP.srep_inf m1 L HA pv z (iset_head ist hid) /\ ZtHrepP.hrep m1 HA hid (gzh_set_done h 0).
  Proof.
    intros st LB L HA m m1 SPz ab pv z ist st' hid hp h S W h0 errv HP MU WM ERR AUX ASP SPAB SQ RQ SAt IBL HID0 EHA HPR HR
      HFP HBLK HAP HDC DNC.
    pose proof (@ATOP_lo rc) as AL.
    destruct (ZiKillP.seq_core3 ist st' SQ) as (_ & ESB & EWB).
    pose proof SAt as (ZS & _ & SC & _ & _ & RG & BLK & _ & APt & IV).
    pose proof IV as (S8 & (S0 & _) & SHI & _). unfold ZiRepP.IS_SIZE, ISLayout.isl_SIZE in SHI.
    pose proof HR as (HI0 & _).
    pose proof BLK as (GS & _). rewrite ESB in GS.
    destruct (hdr_apartP L HA pv ist hid hp h S EHA HFP GS) as (HSAP & HPAP).
    (* the two stores are client writes: the state struct's block and the header's block are LB's *)
    destruct (struct_blkP L LB ist S GS IBL) as (sb & SBin & SB0 & SB1). unfold ZiRepP.IS_SIZE, ISLayout.isl_SIZE in SB1.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ sb HP SBin) as (BR0 & BR1 & BR2 & BR3 & _).
    destruct HBLK as (hb & HBin & HB0 & HB1).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ hb HP HBin) as (KR0 & KR1 & KR2 & KR3 & _).
    assert (RRS : rclient_range LB SPz S 7176) by (right; right; exists sb; split; [exact SBin| lia]).
    assert (RRH : rclient_range LB SPz hp 80) by (right; right; exists hb; split; [exact HBin| lia]).
    pose proof (rclient_range_statics _ _ _ _ _ _ HP RRS ltac:(lia) ASP) as (DE & DA).
    pose proof (rclient_range_statics _ _ _ _ _ _ HP RRH ltac:(lia) ASP) as (DE2 & DA2).
    clear RRS RRH.
    assert (WOK1 : rclient_write_ok LB (S + 56, S + 64)) by (right; right; exists sb; cbn [fst snd]; split; [exact SBin| lia]).
    assert (WOK2 : rclient_write_ok LB (hp + 72, hp + 76)) by (right; right; exists hb; cbn [fst snd]; split; [exact HBin| lia]).
    pose proof (munch_agP _ m m1 MU) as AGm.
    assert (HC8 : MemRel.cell psegs m1 (S + 56) 8 hp)
      by (pose proof (CellBridge.rw_cells_C8_cell psegs _ _ _ HDC) as C; rewrite unsigned_lit in C by (clear - HPR; lia); exact C).
    split; [eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM| constructor; [exact WOK1| constructor; [exact WOK2| constructor]]]|].
    split; [eapply rw_cells_transport; [exact ERR| exact MU| exact WM| cbn [disjoint_from]; simpl_sizes; lia]|].
    split; [eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM| constructor; [cbn [fst snd]; lia| constructor; [cbn [fst snd]; lia| constructor]]]|].
    split.
    { eapply rpres_of_munch'; [exact MU| exact WM|]. intros a Ha HC HX. cbn [outside]. split; [|split; [|exact I]].
      - intros Hin. apply HX. left. unfold X_state.
        apply (ZRepLawsP.grant_in L (is_self_blk ist) S ZiRepP.IS_SIZE a);
          [exact GS| apply ZiLawsP.in_inf_self| unfold ZiRepP.IS_SIZE, ISLayout.isl_SIZE; lia].
      - intros Hin. apply HX. right. apply (hfp_structP HA hid h hp a EHA). lia. }
    split.
    { (* srep_inf at the new state: the head id is hid, its cell holds hp *)
      unfold ZiRepP.srep_inf, ZiRepP.srep_inf_hz, ZiRepP.srep_inf_x, ZiRepP.srep_inf_x_hz.
      exists (iset_head st' hid). split; [split; [apply seq_upd_headP; exact SQ| exact RQ]|].
      exists S, W, hp.
      pose proof APt as (APS & APW). unfold ZiRepP.IS_SIZE, ISLayout.isl_SIZE in APS, APW.
      eapply srep_inf_at_updWP with (Wr := [(S + 56, S + 64); (hp + 72, hp + 76)]);
        [exact SAt| exact AGm| exact WM| | | | | | reflexivity| reflexivity| reflexivity| reflexivity| reflexivity
        | reflexivity| exact RG| exact IV].
      - intros x Hx. cbn [outside]. split; [lia| split; [lia| exact I]].
      - intros WNZ x Hx. destruct (APW WNZ) as (_ & APWS).
        pose proof BLK as (_ & GW). unfold ZRepP.ogrant_at, ZRepP.ogrant_at_hz in GW.
        destruct (is_window_blk st') as [wb|] eqn:EWB'; [|exfalso; exact (WNZ GW)].
        assert (NH : ~ (hp <= x < hp + 80)).
        { intros Hh. apply (proj2 (HFP x (hfp_structP HA hid h hp x EHA Hh))).
          apply (ZRepLawsP.grant_in L wb W (arr_len (is_window st')) x);
            [exact GW| apply ZiLawsP.in_inf_win; congruence| exact Hx]. }
        cbn [outside]. split; [clear - Hx APWS NH; lia| split; [clear - Hx APWS NH; lia| exact I]].   (*            the window / S / head facts only (was 6.7 s) *)
      - apply (ZRepLawsP.zsrep_agree m m1 pv S z ZS). intros x Hx.
        pose proof ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & _ & PVH).
        apply AGm; [clear - Hx PV0 PVH APS HPAP; lia| cbn [outside];
                    split; [clear - Hx PV0 PVH APS HPAP; lia| split; [clear - Hx PV0 PVH APS HPAP; lia| exact I]]].   (*            pv / S / header facts only (was 3.4 s) *)
      - cbn [is_head iset_head]. unfold ZRepP.gzh_addr. rewrite (proj2 (Z.eqb_neq _ _) HID0).
        split; [exact HI0| split; [exact EHA| exact HPR]].
      - eapply is6_fupdWP; [exact SC| lia| unfold ZiRepP.IS_SIZE, ISLayout.isl_SIZE; lia| exact AGm|].
        unfold IS6P.is6_layout, IS6P.is6_vals, ISLayout.isl_layout, ISLayout.isl_vals. cbn [fupdWP].
        fupdWP_go ltac:(exact HC8). }
    apply (hrep_done0P m m1 HA hid h hp HR EHA HAP); [|exact DNC].
    intros x Hx HD Hf. apply AGm; [exact Hx|]. cbn [outside]. split; [|split; [exact HD| exact I]].
    intros Hin. apply (proj2 (HFP x Hf)).
    apply (ZRepLawsP.grant_in L (is_self_blk ist) S ZiRepP.IS_SIZE x);
      [exact GS| apply ZiLawsP.in_inf_self| unfold ZiRepP.IS_SIZE, ISLayout.isl_SIZE; lia].
  Qed.

  Theorem zi_gh_P2 : inflateGetHeader_stmtP2.
  Proof.
    unfold inflateGetHeader_stmtP2.
    assert (RC0 : -2^31 <= Z_STREAM_ERROR < 2^31 /\ -2^31 <= Z_OK < 2^31) by (unfold Z_STREAM_ERROR, Z_OK; lia).
    intros until h. intros PRE HID0 EHA HPR HR HFP HBLK HAP.
    destruct PRE as (SR & HP & ERR & AUX & MI & ST & ATL & LOSP & SPAB & AB & SP16 & TP & RAE & FRM & PVz & PV8z & PVR & IBL).
    pose proof SR as SR0.
    destruct (srep_inf_openP_r _ _ _ _ _ _ SR) as (st' & S & W & h0 & (SQ & RQ) & SAt & ZS4 & SM & WRS & S8 & SLO & SHI & PV0 & PV8 & PVH & MR).
    destruct (ZiKillP.seq_core3 ist st' SQ) as (EMD & ESB & EWB).
    assert (EWR : is_wrap st' = is_wrap ist).
    { destruct SQ as (E & _). unfold InflateIeq.icoreq in E. injection E. intros. assumption. }
    pose proof SAt as (_ & _ & SC & _ & _ & RG & BLK & _ & APt & _).
    pose proof (IS6P.is6_wrap _ _ _ _ SC) as CWR. cbn [is_wrap iset_head] in CWR.
    assert (WRC : rw_cells psegs m (S + 16) [C4 (Z_to_bv 64 (is_wrap st'))]) by (eapply ZiKillP.cell_rw_C4; [exact CWR| exact WRS| lia| lia]).
    rewrite EWR in WRC.
    pose proof (IS6P.is6_head _ _ _ _ SC) as CHD. cbn [is_head iset_head] in CHD.
    assert (HDC : rw_cells psegs m (S + 56) [C8 (Z_to_bv 64 h0)]) by (eapply ZiKillP.cell_rw_C8; [exact CHD| exact WRS| lia| lia]).
    pose proof HR as (HI0 & (hs & Ehs & GC) & _).
    assert (Ehh : hs = hp) by congruence. subst hs.
    pose proof GC as (G0 & G8 & GH & ex & nm & cm & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & DNC & _).
    (* the state struct is the grant of is_self_blk; the header struct lies apart from it and from the z_stream *)
    pose proof BLK as (GS & _). rewrite ESB in GS.
    destruct (hdr_apartP L HA pv ist hid hp h S EHA HFP GS) as (HSAP & HPAP).
    apply ZiEndWalkPProof.zs4_cells_split in ZS4. destruct ZS4 as (ZST & ZZA & ZZF & ZOP).
    apply ZiEndWalkPProof.strm_mode_split in SM. destruct SM as (ISTRM & IMODE).
    pose proof (@ATOP_lo rc) as AL. unfold HEAD, SYNC in MR.
    apply c4_split1P in WRC.
    pose proof (munch_refl [(S + 56, S + 64); (hp + 72, hp + 76)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    assert (ERRh : hide (rw_cells psegs m RERRNO [C4 errv])) by exact ERR. clear ERR.
    (* mv a2,a0 ; li a0,-2 ; beqz a2 *)
    zstep. zstep. zstep. bf B0.
    (* ld a3,64(a2) zalloc ; beqz ; ld a3,72(a2) zfree ; beqz ; ld a3,56(a2) state ; beqz *)
    zstep. zstep. bf B1. zstep. zstep. bf B2. zstep. zstep. bf B3.
    (* ld a4,0(a3) strm ; beq a4,a2 (taken) *)
    zstep. zstep. bt B4.
    (* lw a2,8(a3) mode ; lui ; addi ; addw ; li 31 ; bltu (not taken) *)
    zstep. rewrite (Stdio_pure.sx32_small (is_mode ist)) by lia.
    zstep. zstep. zstep. zstep. zstep.
    rewrite (ZiEndWalkPProof.swrap_mode_e (is_mode ist)) by lia. rewrite (ZiEndWalkPProof.mode_ltu_e (is_mode ist)) by lia. bf B5.
    (* lbu a2,16(a3) ; andi a2,a2,2 ; beqz a2 *)
    zstep. zstep. zstep.
    rewrite !land2_zx8, land2_b2z.
    assert (CK : Inflate.inflateStateCheck ist = false).
    { unfold Inflate.inflateStateCheck. apply orb_false_iff. unfold HEAD, SYNC. split; apply Z.ltb_ge; lia. }
    unfold InflateApi2.inflateGetHeader_m. rewrite CK, land2_b2z.
    destruct (Z.testbit (is_wrap ist) 1) eqn:TB; cbn [Z.b2z Z.mul Z.eqb].
    - bf B6.
      (* li a0,0 ; sd a1,48(a3) ; sw zero,72(a1) ; ret *)
      clear ZST ZZA ZZF ZOP ISTRM IMODE WRC.
      zstep. zstep. zstep. zstep. apply evt_done. change (2 =? 0) with false. cbv beta iota.
      split; [exact (proj2 RC0)|].
      unfold ZI_STACK_P in LOSP. unfold hide in ERRh.
      destruct (gh_store_post st LB L HA m m1 (bv_unsigned sp) ab pv z ist st' hid hp h S W h0 errv HP MU WM ERRh AUX
                  ltac:(clear - ATL LOSP; lia) SPAB SQ RQ SAt IBL HID0 EHA HPR HR HFP HBLK HAP HDC DNC)
        as (HP1 & ERR1 & AUX1 & RP1 & SR1 & HR1).
      unfold zi_pure_postP. do 17 eexists.
      split; [reflexivity|]. split; [exact FRM|]. split; [exact HP1|]. split; [exact ERR1|]. split; [exact AUX1|].
      split; [exact MI|]. split; [exact ST|]. split; [exact RP1|]. split; [exact SR1| exact HR1].
    - bt B6.
      (* ret with a0 = Z_STREAM_ERROR *)
      zstep. apply evt_done. cbv beta iota. split; [exact (proj1 RC0)|].
      unfold zi_pure_postP. do 17 eexists.
      split; [reflexivity|]. split; [exact FRM|]. split; [exact HP|]. split; [exact ERRh|]. split; [exact AUX|].
      split; [exact MI|]. split; [exact ST|]. split; [apply rpres_refl|]. split; [exact SR0| exact HR].
  Qed.
End GhP.
