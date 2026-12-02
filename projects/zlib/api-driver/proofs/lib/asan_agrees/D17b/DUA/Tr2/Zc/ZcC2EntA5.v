(* reloc14 3d0ae62ff775213a381eed18e5b2b2f9 *)
(* unit-d            (ZC on ASan, W1 block 1e): compress2 from __asan_stack_malloc_2's return (+0x80) to deflateInit2_'s
   entry, at the machine-state level (evtF over MS): c2_ea1 (the fake frame's header and shadow), c2_ea2 (the check
   of *destLen, frame 48, *destLen := 0), __asan_memset(stream + 64, 0, 24) (D6A/CalleeR6a's contract, a Section hypothesis
   here; AsanCalleeR6a proves it), c2_ea3 (deflateInit_'s arguments) and deflateInit_'s seven instructions (c2_dij).
   The post: the registers deflateInit2_zcA takes and the callee-saved ones compress2 reads after it, the frame's
   cells, the z_stream as deflateInit_ takes it (ZcHkStmtA.zc_strm0A), the fake frame's flag word, and how the
   memory relates to the call's. NEW. *)
(* zlib 1.4 (              ,           ): compress2_z's segments (      's 1.4 c2_ea1 / c2_ea2): the 1.4 register roles
   (s6 = source, s8 = dest, s11 = the shadow base), NF parked at FA + 48 in c2_ea1, dest stored at FA + 24 in c2_ea2
   (one more written range), the argument checks' facts (0 < src, 0 < dst, 0 <= slen) as new premises; the header
   names compress2_z (descriptor AddrA.a_compress2_z_3, pc cell f_compress2_z); the post adds the FA + 24 cell. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase ABytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA ShadowWrA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1 ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA Callee6a CalleeF6a CalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.CkP Require BridgeKit RegsFull.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require Import ZcKitA ZcKitA2 ZcC2EntA1 ZcC2EntA2 ZcC2EntA3 ZcC2EntA4 ZcC2EntA5a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdDeflRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require CellBridge Step Mem MState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require IbRt6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ShadowKitA.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(*               steps 1 + 3 (                      method, text-local; measured against the plain build) *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Local Ltac dlia_l := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.LiaTuning.dlia.
(*               (            , statements unchanged): the two in_franges goals below are `H : A1 \/ .. \/ An \/ False |-
   A1 \/ .. \/ An \/ ..`; tauto took 10.4 s and > 30 s there (it unfolds the Z order inside each range). disj_find picks the
   disjunct H proves; each case of H is closed by it, the False case by contradiction. *)
Local Ltac disj_find H := first [ exact H | left; exact H | right; disj_find H ].
Local Ltac disj_close H := repeat (destruct H as [H|H]; [solve [disj_find H]|]); contradiction.

Module OP := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.
Module BK := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.CkP.BridgeKit.
Module RF := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.CkP.RegsFull.
#[local] Abbreviation mem := (word -> option byte).

Lemma ret_pc_c2ms_ret : ret_pc (zw pcz_c2ms_ret) = zw pcz_c2ms_ret.
Proof. apply bv_eq. vm_compute. reflexivity. Qed.

(** the stream's three zero shadow bytes (zalloc / zfree / opaque's granules) among c2_ea1's fourteen *)
Lemma c2_shz_strm : forall (m : mem) F, 0 <= F -> F mod 64 = 0 -> F + 256 <= 2 ^ 47 ->
  (forall i, 4 <= i < 18 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.cell s6a_segs m (zfsh F + i) 1 0) -> shz0 s6a_segs m (F + 96) 24.
Proof.
  intros m F H0 H64 HT C. replace 24 with (8 * 3) by lia.
  apply zc_shz0_of_cells; [lia | Z.div_mod_to_equations; lia | lia | lia |].
  intros i Hi. replace ((F + 96) / 2 ^ 3 + 2147450880 + i) with (zfsh F + (12 + i)).
  - apply C. lia.
  - unfold zfsh. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

Section Mid.
  Context {rc : runConstT}.
  Hypothesis AMEMSET : CalleeR6a.asan_memset_run6aR.

  (** at deflateInit2_'s entry: the registers, the frame's cells, the z_stream, the flag word; the memory *)
  Definition c2_mid_post (FR : bvmap 5 word) (fc : bv 32) (R : bvmap 5 word) (M : mem)
      (SP FA F dst src dlc slen level dlen : Z) (fl : word) (ms' : machine_state) : Prop :=
    exists (R' : bvmap 5 word) (M' : mem) (a b : list byte),
      ms' = MS R' FR (zw pcz_di2) fc None M' (seg_rom psegs) /\ RF.rfull R'
      /\ getr R' 1 = zw pcz_c2di_ret /\ getr R' 2 = zw FA /\ getr R' 10 = zw (F + 32) /\ getr R' 11 = zw level
      /\ getr R' 12 = zw 8 /\ getr R' 13 = zw 15 /\ getr R' 14 = zw 8 /\ getr R' 15 = zw 0
      /\ getr R' 16 = zw AddrA.d_compress____str /\ getr R' 17 = zw 112
      /\ getr R' 8 = zw SP /\ getr R' 9 = zw FA /\ getr R' 18 = zw F /\ getr R' 19 = zw dlc /\ getr R' 20 = zw slen
      /\ getr R' 21 = zw dlen /\ getr R' 22 = zw src /\ getr R' 23 = zw level /\ getr R' 24 = zw (F + 32)
      /\ getr R' 25 = zw (zfsh F) /\ getr R' 26 = zw F /\ getr R' 27 = zw (dlc / 2 ^ 3 + 2147450880)
      /\ getr R' 3 = getr R 3 /\ getr R' 4 = getr R 4
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.cell s6a_segs M' F 8 1102416563 (* the ASan frame magic, ASpFrame.A_TR_MAGIC; same Z term as the hex form *) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.cell s6a_segs M' (F + 8) 8 AddrA.a_compress2_z_3
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.cell s6a_segs M' (F + 16) 8 AddrA.f_compress2_z
      /\ (forall i, 4 <= i < 18 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.cell s6a_segs M' (zfsh F + i) 1 0)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.cell s6a_segs M' (FA + 48) 8 F /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.cell s6a_segs M' (FA + 24) 8 dst /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.cell s6a_segs M' dlc 8 0
      /\ rw_cells psegs M' (F + 32) [CB 64 a; C8 (zw 0); C8 (zw 0); C8 (zw 0); CB 24 b]
      /\ rw_cells psegs M' (F + 248) [C8 fl]
      /\ agree_out ([(F, 24); (zfsh F, 24); (FA + 48, 8); (FA + 24, 8); (dlc, 8); (F + 96, 24)]
                    ++ stk_out FA Callee6a.AM_STK) M M'
      /\ (forall x : word, M x <> None -> M' x <> None)
      /\ Mem.mem_inv s6a_segs M' /\ RtCellsA.rt_cellsA M' /\ stk_shz0 s6a_segs M' FA Callee6a.AM_STK.

  Lemma c2_mid : forall (RNG : footprint) (FR : bvmap 5 word) (fc : bv 32) (R : bvmap 5 word) (M : mem)
      (SP FA F dst src dlc slen level dlen : Z) (j0 j1 j2 : word) (junk : list byte) (fl : word),
    RF.rfull R ->
    getr R 2 = zw FA -> getr R 8 = zw SP -> getr R 9 = zw FA -> getr R 10 = zw F -> getr R 19 = zw dlc ->
    getr R 20 = zw slen -> getr R 22 = zw src -> getr R 23 = zw level -> getr R 24 = zw dst -> getr R 27 = zw SHB ->
    (* the frame *)
    FA = fz_of SP -> SP mod 16 = 0 -> HIGHMEM_LO + 4096 <= FA -> SP <= 2 ^ 47 ->
    (* the fake frame, below the stack window *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk F (F + 256) -> F mod 64 = 0 -> F + 256 <= FA - 4096 ->
    rw_cells psegs M F [C8 j0; C8 j1; C8 j2; CB 224 junk; C8 fl] -> shw s6a_segs M F 256 ->
    (* *destLen *)
    AddrA.img_hi <= dlc -> dlc + 8 <= 2 ^ 47 -> dlc mod 8 = 0 -> 0 <= dlen < 2 ^ 63 -> amem_rng dlc 8 ->
    (dlc + 8 <= F \/ F + 256 <= dlc) -> (dlc + 8 <= FA - 4096 \/ SP <= dlc) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.cell s6a_segs M dlc 8 dlen -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.cell s6a_segs M (dlc / 2 ^ 3 + 2147450880) 1 0 -> mapped M dlc 8 ->
    (* zlib 1.4: compress2_z's argument checks pass (source and dest non-NULL here) *)
    0 < src < 2 ^ 47 -> 0 <= slen < 2 ^ 47 -> 0 < dst < 2 ^ 47 ->
    (* the stack *)
    mapped M (FA - 4096) (SP - FA + 4096) -> stk_shz0 s6a_segs M FA Callee6a.AM_STK ->
    RtCellsA.rt_cellsA M -> Mem.mem_inv s6a_segs M ->
    (* the footprint *)
    rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) -> rng RNG (FA - 4096) (SP - FA + 4096) -> rng RNG F 256 -> rng RNG (zfsh F) 32 ->
    rng RNG dlc 8 -> rng RNG (dlc / 2 ^ 3 + 2147450880) 1 -> CalleeF6a.win_shad_rng RNG (F + 96) 24 ->
    evtF psegs RNG (c2_mid_post FR fc R M SP FA F dst src dlc slen level dlen fl)
      (MS R FR (zw pcz_c2ret0) fc None M (seg_rom psegs)).
  Proof.
    intros RNG FR fc R M SP FA F dst src dlc slen level dlen j0 j1 j2 junk fl
      HRF H2 H8 H9 H10 H19 H20 H22 H23 H24 H27 EFA SP16 HFA HSP ABK F64 FSEP FRC SWF
      HD1 HD2 HD8 HDL DAM DF DS CD CDS MD HSRC HSL HDST MST STZ RT MI RIMG RST RFF RFS RD RDS RWS.
    pose proof (fz_of_bounds SP) as (Fa1 & Fa2). rewrite <- EFA in Fa1, Fa2. unfold ZC_SAVE in Fa1.
    let eiw := eval vm_compute in (AddrA.d___asan_option_detect_stack_use_after_return + 68) in assert (Ei : eiw < AddrA.img_hi) by (vm_compute; reflexivity).
    assert (Ei2 : AddrA.img_hi < 2 ^ 31) by (vm_compute; reflexivity).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in ABK.
    pose proof (@ATOP_hi rc) as AHi. unfold HIGHMEM_LO in HFA. unfold amem_rng, HIGHMEM_LO, SHB in DAM.
    let v := eval vm_compute in AddrA.img_hi in assert (Eih : AddrA.img_hi = v) by reflexivity.
    assert (FB : AddrA.img_hi <= F /\ F + 256 <= 2 ^ 47) by lia.
    destruct FB as (FB1 & FB2).
    assert (FD : 0 <= F / 2 ^ 3 /\ F / 2 ^ 3 + 32 <= 2 ^ 44) by (change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
    assert (DD : 0 <= dlc / 2 ^ 3 < 2 ^ 44) by (change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
    assert (ZS : zfsh F = shadow_of F) by (rewrite shadow_of_div; reflexivity).
    (* the fake frame's shadow is mapped (its writable window) *)
    assert (MSF : mapped M (zfsh F) 32).
    { pose proof SWF as SW. unfold shw in SW. replace (Z.of_nat (nshz F 256)) with 32 in SW.
      - rewrite <- ZS in SW. apply ZdDeflRepA.mapped_of_wr_atA; [exact SW|]. right. unfold zfsh. lia.
      - unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    assert (MFF : mapped M F 256).
    { pose proof FRC as (_ & W). cbn [cells_size csize] in W. apply ZdDeflRepA.mapped_of_wr_atA; [exact W | right; lia]. }
    (* the dlc shadow byte apart from the frame's shadow *)
    assert (DSH : dlc / 2 ^ 3 + 2147450880 + 1 <= zfsh F \/ zfsh F + 24 <= dlc / 2 ^ 3 + 2147450880).
    { unfold zfsh. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    (* A1: the header, the shadow *)
    destruct (@c2_ea1 (OP.mkFP FR fc) RNG M R F dlc FA src slen H10 H27 H19 H9 H22 H20 FB1 ltac:(lia)
                ltac:(Z.div_mod_to_equations; lia) ltac:(lia) ltac:(lia) ltac:(lia) HSRC HSL
                ltac:(unfold zfsh; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia)
                ltac:(right; lia)
                ltac:(right; unfold zfsh; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia)
                ltac:(intros x Hx; apply MFF; lia)
                ltac:(intros x Hx; apply MSF; lia) ltac:(intros x Hx; apply MST; lia)
                ltac:(eapply rng_sub; [exact RFF | lia | lia])
                ltac:(eapply rng_sub; [exact RFS | lia | lia]) ltac:(eapply rng_sub; [exact RST | lia | lia]))
      as (R1 & M1 & MS1 & R1_18 & R1_26 & R1_25 & R1_27 & FR1 & CH0 & CH8 & CH16 & CFA1 & SH0 & AG1 & G1).
    assert (CD1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.cell s6a_segs M1 dlc 8 dlen).
    { eapply cell_agree_out; [exact AG1 | | lia | lia | exact CD].
      intros x Hx Hin. cbn [in_franges] in Hin. unfold zfsh in Hin. cbn in Hx. change (2 ^ 3) with 8 in Hin.
      Z.div_mod_to_equations. lia. }
    assert (CDS1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.cell s6a_segs M1 (dlc / 2 ^ 3 + 2147450880) 1 0).
    { eapply cell_agree_out; [exact AG1 | | lia | lia | exact CDS].
      intros x Hx Hin. cbn [in_franges] in Hin. cbn in Hx. unfold zfsh in DSH, Hin.
      clear - Hx Hin DSH ABK HD1 HD2 Eih HFA DD. change (2 ^ 3) with 8 in *. Z.div_mod_to_equations. lia. }
    (* A2: *destLen, frame 48, memset's arguments *)
    destruct (@c2_ea2 (OP.mkFP FR fc) RNG M1 R1 FA F dlc dlen dst
                ltac:(rewrite FR1 by reflexivity; exact H9) R1_26 ltac:(rewrite FR1 by reflexivity; exact H19) R1_27
                ltac:(rewrite FR1 by reflexivity; exact H24) HDST
                ltac:(lia) ltac:(lia) FB1 ltac:(lia) HD1 HD2 HD8 HDL ltac:(lia)
                ltac:(right; change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia) CDS1 CD1
                ltac:(intros x Hx; apply G1, MST; lia) ltac:(intros x Hx; apply G1, MD; lia)
                ltac:(eapply rng_sub; [exact RST | lia | lia]) RD RDS)
      as (R2 & M2 & MS2 & R2_1 & R2_10 & R2_11 & R2_12 & R2_21 & R2_24 & FR2 & CFA & CDL & AG2 & G2).
    pose proof (mstepsF_trans _ _ _ _ _ MS1 MS2) as MS12. clear MS1 MS2.
    (* the memory at memset's call *)
    assert (AG12 : agree_out [(F, 24); (zfsh F, 24); (FA + 48, 8); (FA + 24, 8); (dlc, 8)] M M2).
    { intros x Hx. rewrite (AG2 x), (AG1 x); [reflexivity| |]; intros Hin; apply Hx; cbn [in_franges] in Hin |- *; disj_close Hin. }
    assert (G12 : forall x : word, M x <> None -> M2 x <> None) by (intros x Hx; apply G2, G1, Hx).
    assert (MI2 : Mem.mem_inv s6a_segs M2).
    { eapply IbRt6a.mem_inv_agree; [exact AG12 | | exact MI]. intros x Hx. cbn [in_franges] in Hx.
      destruct Hx as [Hx|[Hx|[Hx|[Hx|[Hx|[]]]]]]; [apply MFF | apply MSF | apply MST | apply MST | apply MD]; lia. }
    assert (RT2 : RtCellsA.rt_cellsA M2).
    { eapply IbRt6a.rt_cellsA_agree; [exact AG12 | | exact RT]. intros x Hx Hin. cbn [in_franges] in Hin.
      unfold zfsh in Hin. lia. }
    assert (STZ2 : stk_shz0 s6a_segs M2 FA Callee6a.AM_STK).
    { unfold stk_shz0 in STZ |- *. eapply (shz0_agree s6a_segs _ M M2); [exact AG12 | | exact STZ].
      intros x Hx Hin. cbn [in_franges] in Hin. unfold Callee6a.AM_STK, nshz, shadow_of, SHB, zfsh in *.
      rewrite !Z.shiftr_div_pow2 in Hx by lia. change (2 ^ 3) with 8 in *. Z.div_mod_to_equations. lia. }
    assert (SZM : shz0 s6a_segs M2 (F + 96) 24).
    { apply c2_shz_strm; [lia | exact F64 | lia |]. intros i Hi.
      eapply cell_agree_out; [exact AG2 | | unfold zfsh; lia | unfold zfsh; cbn; lia | exact (SH0 i Hi)].
      intros x Hx Hin. cbn [in_franges] in Hin. cbn in Hx. unfold zfsh in Hx. lia. }
    assert (SWM : shw s6a_segs M2 (F + 64) 64).
    { apply (IbRt6a.shw_grow M M2 _ _ G12). eapply ShadowKitA.shw_sub; [| | | | | exact SWF]; lia. }
    assert (MF2 : forall x : word, F <= bv_unsigned x < F + 256 -> M2 x <> None) by (intros x Hx; apply G12, MFF, Hx).
    destruct (zc_rw_cb_of_wview M2 (F + 96) 24 ltac:(lia) ltac:(lia) ltac:(right; lia)
                ltac:(intros a Ha; rewrite ref_wview_overlay by (rewrite wa_unsigned by lia; lia);
                      apply MF2; rewrite wa_unsigned by lia; lia))
      as (j96 & RW96).
    (* the run so far, then memset *)
    eapply (zc_evtF_of_mstepsF_mkR' psegs RNG _ R FR (zw pcz_c2ret0) (zw pcz_amset) fc M M2 (seg_rom psegs) R2 HRF MS12).
    intros x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
      x31 ER2.
    destruct (BK.getr_mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                x27 x28 x29 x30 x31)
      as (g1 & g2 & g3 & g4 & _ & _ & _ & g8 & g9 & g10 & g11 & g12 & _ & _ & _ & _ & _ & g18 & g19 & g20 & g21 & g22
          & g23 & g24 & g25 & g26 & g27 & _).
    subst R2.
    rewrite g1 in R2_1. rewrite g10 in R2_10. rewrite g11 in R2_11. rewrite g12 in R2_12. rewrite g21 in R2_21.
    rewrite g24 in R2_24.
    (* the callee-saved registers through A1 / A2 *)
    assert (X2 : x2 = zw FA) by (rewrite <- g2; rewrite FR2 by reflexivity; rewrite FR1 by reflexivity; exact H2).
    assert (X3 : x3 = getr R 3) by (rewrite <- g3; rewrite FR2 by reflexivity; rewrite FR1 by reflexivity; reflexivity).
    assert (X4 : x4 = getr R 4) by (rewrite <- g4; rewrite FR2 by reflexivity; rewrite FR1 by reflexivity; reflexivity).
    assert (X8 : x8 = zw SP) by (rewrite <- g8; rewrite FR2 by reflexivity; rewrite FR1 by reflexivity; exact H8).
    assert (X9 : x9 = zw FA) by (rewrite <- g9; rewrite FR2 by reflexivity; rewrite FR1 by reflexivity; exact H9).
    assert (X18 : x18 = zw F) by (rewrite <- g18; rewrite FR2 by reflexivity; exact R1_18).
    assert (X19 : x19 = zw dlc) by (rewrite <- g19; rewrite FR2 by reflexivity; rewrite FR1 by reflexivity; exact H19).
    assert (X20 : x20 = zw slen) by (rewrite <- g20; rewrite FR2 by reflexivity; rewrite FR1 by reflexivity; exact H20).
    assert (X22 : x22 = zw src) by (rewrite <- g22; rewrite FR2 by reflexivity; rewrite FR1 by reflexivity; exact H22).
    assert (X23 : x23 = zw level) by (rewrite <- g23; rewrite FR2 by reflexivity; rewrite FR1 by reflexivity; exact H23).
    assert (X25 : x25 = zw (zfsh F)) by (rewrite <- g25; rewrite FR2 by reflexivity; exact R1_25).
    assert (X26 : x26 = zw F) by (rewrite <- g26; rewrite FR2 by reflexivity; exact R1_26).
    assert (X27 : x27 = zw (dlc / 2 ^ 3 + 2147450880)) by (rewrite <- g27; rewrite FR2 by reflexivity; exact R1_27).
    clear g1 g2 g3 g4 g8 g9 g10 g11 g12 g18 g19 g20 g21 g22 g23 g24 g25 g26 g27 FR1 FR2.
    subst x1 x2 x8 x9 x10 x11 x12 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27.
    assert (UFA : bv_unsigned (zw FA) = FA) by (apply u_zw_small; lia).
    eapply evtF_cut.
    { eapply (AMEMSET RNG _ (zw FA) x3 x4 x5 x6 x7 (zw SP) (zw FA) _ _ _ x13 x14 x15 x16 x17 (zw F) (zw dlc) (zw slen)
                (zw dlen) (zw src) (zw level) (zw (F + 32)) (zw (zfsh F)) (zw F) (zw (dlc / 2 ^ 3 + 2147450880))
                x28 x29 x30 x31 FR fc M2 (F + 96) 0 24 j96); rewrite ?UFA.
      - lia.
      - lia.
      - lia.
      - lia.
      - exact RW96.
      - intros _. split; [apply (shz0_shz s6a_segs); [lia | lia | exact SZM]|].
        split; [unfold amem_rng, HIGHMEM_LO, SHB; lia|]. split; [lia|]. exists (F + 64), (F + 128).
        split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|]. split; [lia|]. split; [lia|].
        replace (F + 128 - (F + 64)) with 64 by lia. exact SWM.
      - exact RT2.
      - exact MI2.
      - unfold Callee6a.AM_STK, HIGHMEM_LO. lia.
      - lia.
      - exact STZ2.
      - intros x Hx. apply G12, MST. unfold Callee6a.AM_STK in Hx. lia.
      - left. unfold Callee6a.AM_STK. lia.
      - replace (F + 32 + 64) with (F + 96) by lia. reflexivity.
      - reflexivity.
      - reflexivity.
      - exact RIMG.
      - eapply rng_sub; [exact RST | unfold Callee6a.AM_STK; lia | unfold Callee6a.AM_STK; lia].
      - eapply rng_sub; [exact RFF | lia | lia].
      - intros _. exact RWS. }
    intros ms3 POST3.
    destruct POST3 as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & M3 & -> & RWZ & AG3 & STZ3
                       & G3 & MI3).
    rewrite UFA in AG3, STZ3.
    rewrite ret_pc_c2ms_ret.
    (* c2_ea3 and deflateInit_ *)
    set (R3 := mkR (zw pcz_c2ms_ret) (zw FA) x3 x4 t0 t1 t2 (zw SP) (zw FA) (Z_to_bv 64 (F + 96)) a1 a2 a3 a4 a5 a6 a7
                 (zw F) (zw dlc) (zw slen) (zw dlen) (zw src) (zw level) (zw (F + 32)) (zw (zfsh F)) (zw F)
                 (zw (dlc / 2 ^ 3 + 2147450880)) t3 t4 t5 t6).
    destruct (@c2_ea3 (OP.mkFP FR fc) RNG M3 R3 F ltac:(reflexivity) ltac:(lia))
      as (R4 & MS4 & R4_1 & R4_10 & R4_11 & R4_12 & R4_13 & FR4).
    destruct (@c2_dij (OP.mkFP FR fc) RNG M3 R4) as (R5 & MS5 & R5_12 & R5_13 & R5_14 & R5_15 & R5_16 & R5_17 & FR5).
    pose proof (mstepsF_trans _ _ _ _ _ MS4 MS5) as MS45. clear MS4 MS5.
    assert (RF5 : RF.rfull R5).
    { pose proof (RF.msteps_rfull s6a_segs _ _ (mstepsF_msteps s6a_segs RNG _ _ MS45) (RF.rfull_mkR _ _ _ _ _ _ _ _ _ _ _ _
                    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)) as X. cbn [ms_regs OP.mkst] in X.
      destruct X as (y1 & y2 & y3 & y4 & y5 & y6 & y7 & y8 & y9 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y18
                     & y19 & y20 & y21 & y22 & y23 & y24 & y25 & y26 & y27 & y28 & y29 & y30 & y31 & E5).
      rewrite E5. apply RF.rfull_mkR. }
    rewrite !BK.mkst_MS in MS45.
    (* the memory at deflateInit2_'s entry *)
    assert (AG3' : agree_out ((F + 96, 24) :: stk_out FA Callee6a.AM_STK) M2 M3) by exact AG3.
    assert (AGT : agree_out ([(F, 24); (zfsh F, 24); (FA + 48, 8); (FA + 24, 8); (dlc, 8); (F + 96, 24)]
                             ++ stk_out FA Callee6a.AM_STK) M M3).
    { intros x Hx. rewrite (AG3 x), (AG12 x); [reflexivity| |]; intros Hin; apply Hx; cbn [in_franges app] in Hin |- *;
        disj_close Hin. }
    assert (G13 : forall x : word, M x <> None -> M3 x <> None) by (intros x Hx; apply G3, G12, Hx).
    assert (D3 : forall a, F <= a < F + 24 \/ zfsh F <= a < zfsh F + 24 \/ FA + 48 <= a < FA + 56 \/ dlc <= a < dlc + 8
                   \/ FA + 24 <= a < FA + 32 ->
                   ~ in_franges ((F + 96, 24) :: stk_out FA Callee6a.AM_STK) a).
    { intros a Ha Hin. cbn [in_franges stk_out] in Hin. unfold Callee6a.AM_STK, shadow_of, SHB, nshz, zfsh in *.
      rewrite !Z.shiftr_div_pow2 in Hin by lia. change (2 ^ 3) with 8 in *. Z.div_mod_to_equations.
      (*                one lia per case of Ha (the single lia split Ha x Hin x the separations: 3.1-4.0 s u) *)
      destruct Ha as [Ha|[Ha|[Ha|[Ha|Ha]]]].
      5: lia. 4: lia. 3: lia. 2: lia. 1: lia. }
    assert (TR3 : forall a n v, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.cell s6a_segs M2 a n v -> 0 <= a -> a + Z.of_nat n <= 2 ^ 64 ->
              (forall x, a <= x < a + Z.of_nat n -> ~ in_franges ((F + 96, 24) :: stk_out FA Callee6a.AM_STK) x) ->
              OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.cell s6a_segs M3 a n v).
    { intros a n v C K0 K1 K. eapply cell_agree_out; [exact AG3 | intros x Hx; exact (K x Hx) | exact K0 | exact K1 | exact C]. }
    assert (TR2 : forall a n v, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.cell s6a_segs M1 a n v -> 0 <= a -> a + Z.of_nat n <= 2 ^ 64 ->
              (forall x, a <= x < a + Z.of_nat n -> ~ in_franges [(FA + 24, 8); (dlc, 8)] x) ->
              OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.cell s6a_segs M2 a n v).
    { intros a n v C K0 K1 K. eapply cell_agree_out; [exact AG2 | intros x Hx; exact (K x Hx) | exact K0 | exact K1 | exact C]. }
    assert (MF3 : forall a, F <= a < F + 256 -> wview psegs M3 (wa a) <> None).
    { intros a Ha. rewrite ref_wview_overlay by (rewrite wa_unsigned by lia; lia). apply G13, MFF.
      rewrite wa_unsigned by lia. lia. }
    destruct (zc_rw_cb_of_wview M3 (F + 32) 64 ltac:(lia) ltac:(lia) ltac:(right; lia)
                ltac:(intros a Ha; apply MF3; lia)) as (ja & RWa).
    destruct (zc_rw_cb_of_wview M3 (F + 120) 24 ltac:(lia) ltac:(lia) ltac:(right; lia)
                ltac:(intros a Ha; apply MF3; lia)) as (jb & RWb).
    assert (RWfl : rw_cells psegs M3 (F + 248) [C8 fl]).
    { change [C8 j0; C8 j1; C8 j2; CB 224 junk; C8 fl] with ([C8 j0; C8 j1; C8 j2; CB 224 junk] ++ [C8 fl]) in FRC.
      apply (proj1 (ABytes.rw_cells_app psegs M F _ _)) in FRC. destruct FRC as (_ & FL0).
      cbn [cells_size csize] in FL0. replace (F + Z.of_nat (8 + (8 + (8 + (224 + 0))))) with (F + 248) in FL0 by lia.
      eapply (ShadowKitA.rw_cells_agree psegs _ M M3); [exact FL0 | exact AGT |].
      intros x Hx Hin. cbn [cells_size csize in_franges app stk_out] in Hx, Hin.
      unfold Callee6a.AM_STK, shadow_of, SHB, nshz, zfsh in *. rewrite !Z.shiftr_div_pow2 in Hin by lia.
      change (2 ^ 3) with 8 in *. Z.div_mod_to_equations. lia. }
    exists (MS R5 FR (zw pcz_di2) fc None M3 (seg_rom psegs)). split; [exact MS45|].
    exists R5, M3, ja, jb. split; [reflexivity|]. split; [exact RF5|].
    (* the registers *)
    split; [exact (eq_trans (FR5 1%bv eq_refl) R4_1)|].
    split; [exact (eq_trans (FR5 2%bv eq_refl) (FR4 2%bv eq_refl))|].
    split; [exact (eq_trans (FR5 10%bv eq_refl) R4_10)|].
    split; [exact (eq_trans (FR5 11%bv eq_refl) R4_11)|].
    split; [exact R5_12|]. split; [exact R5_13|]. split; [exact R5_14|]. split; [exact R5_15|].
    split; [exact (eq_trans R5_16 R4_12)|]. split; [exact (eq_trans R5_17 R4_13)|].
    split; [exact (eq_trans (FR5 8%bv eq_refl) (FR4 8%bv eq_refl))|].
    split; [exact (eq_trans (FR5 9%bv eq_refl) (FR4 9%bv eq_refl))|].
    split; [exact (eq_trans (FR5 18%bv eq_refl) (FR4 18%bv eq_refl))|].
    split; [exact (eq_trans (FR5 19%bv eq_refl) (FR4 19%bv eq_refl))|].
    split; [exact (eq_trans (FR5 20%bv eq_refl) (FR4 20%bv eq_refl))|].
    split; [exact (eq_trans (FR5 21%bv eq_refl) (FR4 21%bv eq_refl))|].
    split; [exact (eq_trans (FR5 22%bv eq_refl) (FR4 22%bv eq_refl))|].
    split; [exact (eq_trans (FR5 23%bv eq_refl) (FR4 23%bv eq_refl))|].
    split; [exact (eq_trans (FR5 24%bv eq_refl) (FR4 24%bv eq_refl))|].
    split; [exact (eq_trans (FR5 25%bv eq_refl) (FR4 25%bv eq_refl))|].
    split; [exact (eq_trans (FR5 26%bv eq_refl) (FR4 26%bv eq_refl))|].
    split; [exact (eq_trans (FR5 27%bv eq_refl) (FR4 27%bv eq_refl))|].
    split; [exact (eq_trans (eq_trans (FR5 3%bv eq_refl) (FR4 3%bv eq_refl)) X3)|].
    split; [exact (eq_trans (eq_trans (FR5 4%bv eq_refl) (FR4 4%bv eq_refl)) X4)|].
    (* the cells *)
    assert (DH : forall o, 0 <= o -> o + 8 <= 24 -> forall x, F + o <= x < F + o + Z.of_nat 8 ->
                   ~ in_franges [(FA + 24, 8); (dlc, 8)] x /\ ~ in_franges ((F + 96, 24) :: stk_out FA Callee6a.AM_STK) x).
    { intros o Ho1 Ho2 x Hx. cbn in Hx. split.
      - intros Hin. cbn [in_franges] in Hin.
        (*                the six facts it needs (was a whole-context lia, 3.9 s u) *)
        first [ (clear - Hx Ho1 Ho2 Hin FSEP DF; lia) | lia ].
      - apply D3. dlia_l. }
    split; [apply TR3; [apply TR2; [exact CH0 | lia | lia | intros x Hx; apply (DH 0); lia] | lia | lia
                       | intros x Hx; apply (DH 0); lia]|].
    split; [apply TR3; [apply TR2; [exact CH8 | lia | lia | intros x Hx; apply (DH 8); lia] | lia | lia
                       | intros x Hx; apply (DH 8); lia]|].
    split; [apply TR3; [apply TR2; [exact CH16 | lia | lia | intros x Hx; apply (DH 16); lia] | lia | lia
                       | intros x Hx; apply (DH 16); lia]|].
    split.
    { intros i Hi. unfold zfsh in *. apply TR3; [apply TR2; [exact (SH0 i Hi) | lia | lia |] | lia | lia |].
      - intros x Hx Hin. cbn in Hx, Hin. lia.
      - intros x Hx. apply D3. cbn in Hx. unfold zfsh.
        (*                the shadow-range disjunct directly from Hx / Hi (was a whole-context lia, 4.3 s u) *)
        first [ (right; left; clear - Hx Hi; lia) | lia ]. }
    split; [apply TR3; [apply TR2; [exact CFA1 | lia | lia | intros x Hx Hin; cbn [in_franges] in Hin; cbn in Hx; lia]
                       | lia | lia | intros x Hx; apply D3; cbn in Hx; lia]|].
    split; [apply TR3; [exact CFA | lia | lia | intros x Hx; apply D3; cbn in Hx; lia]|].
    split; [apply TR3; [exact CDL | lia | lia | intros x Hx; apply D3; cbn in Hx; lia]|].
    split.
    { apply zc_strm_of_pieces; [exact RWa | | replace (F + 32 + 88) with (F + 120) by lia; exact RWb].
      replace (F + 32 + 64) with (F + 96) by lia. exact RWZ. }
    split; [exact RWfl|].
    split; [exact AGT|]. split; [exact G13|]. split; [exact MI3|].
    split; [| exact STZ3].
    eapply IbRt6a.rt_cellsA_agree; [exact AG3 | | exact RT2]. intros x Hx Hin.
    cbn [in_franges stk_out] in Hin. unfold Callee6a.AM_STK, shadow_of, SHB, nshz in Hin.
    rewrite !Z.shiftr_div_pow2 in Hin by lia. change (2 ^ 3) with 8 in Hin. Z.div_mod_to_equations. lia.
  Qed.
End Mid.
