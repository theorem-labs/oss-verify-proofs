(*            (shared C5               , rules                ):                             ,                 11-15 text                          (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* DRAFT of the both twin (b3, seat of             ): NOT BUILT, NOT REVIEWED. Made by                   from the ASan template                (md5         ) with the patch list                             (0 patches). A MECHANICAL twin: no patch; only the Require rules and the whole-image constants. Every statement is the template's, word for word. *)
(* ZIB_A, A-CB (g-residue,           ): in() serves bytes at one of inflateBack's PULL points (the twin of IbIn6a's
   in_null_call): ib_in runs on the callees' stack over the ctx and leaves its ra slot, the ctx's served flag and next
   = INP, which is IbMem6a.ibmem_pull's memory. Every PULL site of every arm calls in() this way. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCb6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbIn6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section InServed.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Variable RNG : footprint.
  Hypothesis FP : IBFP v RNG.
  Local Abbreviation CSP := (bc_CSP v). Local Abbreviation CP := (bc_CP v). Local Abbreviation NF := (bc_NF v).

  Lemma in_served_call : forall (ra : Z) (b : ibst) (I : Z) (R : bvmap 5 word) (M : word -> option byte) (bs : list Z),
    ret_ok (zw ra) -> IBMEM v b I M -> getr R 2 = zw CSP ->
    getr R 10 = zw CP -> getr R 11 = zw (NF + 32) -> getr R 1 = zw ra ->
    b_i b = (false, bs) -> bs <> [] ->
    exists R2, mstepsF s6a_segs RNG (mkst R (zw AddrAU.f_ib_in) M s6a_rom)
                      (mkst R2 (zw ra)
                            (wbytes (wbytes (wbytes M (zw (CSP - 8)) (Z_to_le_bytes 8 (bv_unsigned (zw ra))))
                                            (zw (CP + 12)) (Z_to_le_bytes 4 1))
                                    (zw (NF + 32)) (Z_to_le_bytes 8 (bc_INP v))) s6a_rom)
      /\ getr R2 10 = zw (zlength bs) /\ (forall k, reg_in k [10; 12; 13; 14; 15; 16; 17]%bv = false -> getr R2 k = getr R k).
  Proof.
    intros ra b I R M bs RET HM G2 G10 G11 G1 Hbi Hne.
    pose proof (bx_CP v C) as (CC1 & CC2 & CC3). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_CSP v C) as (CC'1 & CC'2 & CC'3). pose proof (bx_INP v C) as (CI1 & CI2 & CI3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & _).
    pose proof (bm_ctx _ _ _ _ HM) as (Cinp & Cinn & Csrv & _). rewrite Hbi in Cinn, Csrv. cbn [fst snd] in Cinn, Csrv.
    destruct (bm_inp _ _ _ _ HM ltac:(rewrite Hbi; reflexivity)) as [Hlen _]. rewrite Hbi in Hlen. cbn [snd] in Hlen.
    pose proof (bm_sh _ _ _ _ HM) as (G1s & G2s & _ & _ & Zc & _ & _ & _ & _ & _ & _ & Nsh & _).
    unfold IB_CSTK, IB_NFR in *.
    assert (Hnpa : (NF + 32) mod 8 = 0).
    { rewrite Zplus_mod. replace (NF mod 8) with 0; [reflexivity|].
      rewrite <- (Z.mod_mod NF 8) by lia. replace NF with (32 * (NF / 32) + NF mod 32) at 1 by (symmetry; apply Z.div_mod; lia).
      rewrite CNF3. Z.div_mod_to_equations. lia. }
    assert (DCs : CSP <= CP \/ CP + 48 <= CSP - 8).
    { assert (P : forall x, CP <= x < CP + 48 -> ~ (CSP - 16384 <= x < CSP - 16384 + 16384)).
      { intros x Hx. pose proof (proj1 (bx_d_sC v C x Hx)) as H. unfold IB_CSTK in H. lia. }
      pose proof (ptw_iv CP 48 (CSP - 16384) 16384 ltac:(lia) ltac:(lia) P). lia. }
    assert (DNs : CSP <= NF + 32 \/ NF + 32 + 8 <= CSP - 8) by (pose proof (bx_d_NC v C); unfold IB_CSTK, IB_NFR in *; lia).
    assert (DCN : CP + 48 <= NF + 32 \/ NF + 32 + 8 <= CP).
    { assert (P : forall x, CP <= x < CP + 48 -> ~ (NF <= x < NF + 64)).
      { intros x Hx. pose proof (proj2 (proj2 (bx_d_sC v C x Hx))) as H. unfold IB_NFR in H. lia. }
      pose proof (ptw_iv CP 48 NF 64 ltac:(lia) ltac:(lia) P). lia. }
    assert (Sc : forall y, shadow_of CP <= y < shadow_of CP + Z.of_nat (nshz CP 48) ->
                  ~ (CSP - 16384 <= y < CSP - 16384 + 16384) /\ ~ (CP <= y < CP + 48)).
    { intros y Hy. split.
      - intros Hin. apply (ShadowSym.shadow_rng_apart (CSP - 16384) 16384 CP 48 Am_C Am_P ltac:(lia) y Hy). left. exact Hin.
      - intros Hin. apply (ShadowSym.shadow_rng_apart CP 48 CP 48 Am_P Am_P ltac:(lia) y Hy). left. exact Hin. }
    assert (N6 : Z.of_nat (nshz CP 48) = 6).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. replace (CP + 48 - 1) with (CP + 47) by lia.
      rewrite (ShadowSym.shr3_add_off CP 47 CC3). change (47 / 8) with 5. rewrite Z2Nat.id by lia. lia. }
    rewrite N6 in Sc.
    assert (D4 : shadow_of CP + 6 <= CSP - 8 \/ CSP <= shadow_of CP).
    { pose proof (Sc (shadow_of CP) ltac:(lia)) as (S1 & _). pose proof (Sc (shadow_of CP + 5) ltac:(lia)) as (S2 & _).
      lia. }
    assert (D6 : shadow_of CP + 6 <= CP \/ CP + 48 <= shadow_of CP).
    { pose proof (Sc (shadow_of CP) ltac:(lia)) as (_ & S1). pose proof (Sc (shadow_of CP + 5) ltac:(lia)) as (_ & S2).
      lia. }
    pose proof (shadow_apart_or NF 64 (CSP - 16384) 16384 (NF + 32) Am_N Am_C ltac:(lia)) as D5.
    pose proof (shadow_apart_or NF 64 CP 48 (NF + 32) Am_N Am_P ltac:(lia)) as D7.
    assert (Hcp59 : CP + 48 < 2 ^ 59) by (clear - Am_P; unfold amem_rng, SHB, HIGHMEM_LO in Am_P; lia).
    destruct (ib_in_run RNG M R CSP CP (NF + 32) (bc_INP v) false bs _
                G10 G11 G1 RET G2 ltac:(lia) CC3 ltac:(lia) ltac:(lia) Hnpa ltac:(lia) ltac:(lia) CC'3
                ltac:(lia) ltac:(lia) Cinp Cinn Csrv G1s G2s Zc Nsh DCs DNs DCN D4 ltac:(lia) D6 ltac:(lia)
                ltac:(intros x Hx; apply (bm_map_cs _ _ _ _ HM); unfold IB_CSTK; lia)
                ltac:(intros x Hx; apply (bm_map_C _ _ _ _ HM); lia)
                ltac:(intros x Hx; apply (bm_map_N _ _ _ _ HM); unfold IB_NFR; lia)
                (fp_cstk16 v RNG FP C) (fp_CP v RNG FP) (fp_nfslot v RNG FP) (fp_img v RNG FP) (fp_shCP v RNG FP C)
                (fp_shNF v RNG FP C))
      as (R2 & MS2 & R2_10 & FR2).
    destruct bs as [|x bs']; [contradiction|].
    exists R2. split; [exact MS2|]. split; [exact R2_10 | exact FR2].
  Qed.
End InServed.
End FXG.
