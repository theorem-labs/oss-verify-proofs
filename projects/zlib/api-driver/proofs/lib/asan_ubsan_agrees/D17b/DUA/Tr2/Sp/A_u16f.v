(*           (           )             WHOLE RETARGET to the r2 ASan pin (api r2         , ASan         ,
   lps         ) of 11-15         D17b/DUA/Sp/A_u16f.v (md5                                 ); names kept (   (c)); module paths by                  
   dsl_u16 is byte-equal 11-15 / r2 (           , api-driver.asan); the walk reads the entry as AddrA.f_dsl_u16 (r2 AddrA). *)
(*           (ASan VM reads, family (a), r2             the footprint form,                      , A_flag r3's premises;
   pchk also states the payload shadow byte's footprint): dsl_u16 on the set-16 dsl ASan image, the twin of            's
   dsl_u16_spec (its model u16_val / u16_pc, imported), in A_flag's form (supersedes the DUA/A_u16 spike, whose post had
   VAT only). The ASan body checks the shadow of V's pc (+16), frame_end (+32) and prog (+0), and of each operand byte;
   the operand bytes' shadow check splits on a whole granule (byte 0) or the payload's partial last one. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require Import A_u16 ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.Sp Require Import A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u32. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import H_u16.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition A_DSL_U16F : Z := AddrA.f_dsl_u16.

(* the payload byte's shadow check at P + o, ending at the byte's load in both granule cases (two goals) *)
Ltac pchk P len o r LAST SZU EPB SPB NB NBR :=
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
    let SZPc := fresh "SZPc" in
    assert (SZPc : shz psegs mc P len) by (exists r; split; [exact LAST| unfold id in EPB; unfold shadow_of; rewrite <- EPB; exact SZU]);
    let ks := fresh "ks" in let RDP := fresh "RDP" in let AOK := fresh "AOK" in
    destruct (shz_read psegs mc P len (P + o) ltac:(lia) ltac:(lia) ltac:(lia) SZPc ltac:(lia)) as (ks & RDP & AOK);
    unfold shadow_of in RDP; clear SZPc;
    let QS := fresh "QS" in set (QS := Z.shiftr (P + o) 3 + SHB) in *;
    let RDQ := fresh "RDQ" in
    assert (RDQ : ov_read_bytes psegs mc (wa QS) 1 = Some [Z_to_bv 8 ks]) by (rewrite ov_rdn, rdn_unfold, RDP; reflexivity);
    (* r3: the shadow byte lies in the payload shadow's footprint *)
    let QSI := fresh "QSin" in
    assert (QSI : SPB <= QS /\ QS + 1 <= SPB + NB)
      by (unfold QS; unfold id in EPB, NBR; rewrite EPB, NBR; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
          assert (P / 8 <= (P + o) / 8) by (apply Z.div_le_mono; lia);
          assert ((P + o) / 8 <= (P + len - 1) / 8) by (apply Z.div_le_mono; lia); lia);
    zstep;
    let K0 := fresh "K0" in let KN := fresh "KN" in
    destruct (Z.eqb_spec ks 0) as [K0|KN];
    [ subst ks; zstep; if_false
    | let KR := fresh "KR" in assert (KR : 1 <= ks <= 7) by (destruct AOK as [? | (? & ?)]; lia);
      rewrite (sxb_small ks) by lia; zstep; let K3 := fresh "K3" in brF_t K3; clear K3; zstep; zstep;
      rewrite (lts_land7 (P + o) ks) by (try (destruct AOK as [? | (? & ?)]); lia) ]
  end.

(* the ASan body also uses a4 .. a7 *)
Definition dsl_u16_postA (x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (ra : word) (sp vA : Z) (v : vmc) (payload : list byte) (lo : Z) (m : word -> option byte)
    : machine_state -> Prop :=
  fun ms' => exists (x1 x11 x12 x13 x14 x15 x16 x17 : word) (m' : word -> option byte),
    ms' = MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (u16_val v payload)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(vA + 16, vA + 24); (sp - 16, sp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ VAT psegs m' vA (set_pc v (u16_pc v payload)) /\ u8ro psegs m' (mv_prog v) payload /\ stk psegs m' lo sp
    /\ shbase_ok psegs m' /\ shz0 psegs m' vA VSIZE /\ shz psegs m' (mv_prog v) (mv_prog_len v).

Section U16A.
  Context {rc : runConstT}.

  Lemma dsl_u16_specA : forall (RNG : footprint) (sp vA : Z) (v : vmc) (payload : list byte) (lo : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) payload -> mem_inv psegs m -> u8_pre vA v payload ->
    stk psegs m lo sp -> lo + 16 <= sp -> ATOP <= lo ->
    (sp <= vA \/ vA + VSIZE <= sp - 16) -> mv_prog v + mv_prog_len v <= lo -> 0 < mv_prog_len v ->
    shbase_ok psegs m -> shz0 psegs m vA VSIZE -> shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) -> AddrA.img_hi <= vA ->
    (* r2: the footprint, as A_flag r3's *)
    rng RNG lo (sp - lo) -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    evtF psegs RNG (dsl_u16_postA x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc x1 sp vA v payload lo m)
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_DSL_U16F) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE ST LO LOA SEPV SEPP PLP SHB0 SZV SZP RV RP VIM FSTK FIMG FV FVS FP FPS.
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
    pose proof (wf_h_len v WF) as HL. pose proof (wf_pc v WF) as Rpc. pose proof (wf_prog_len v WF) as Rpl. pose proof (wf_prog v WF) as Rpg.
    pose proof (wf_frame_end v WF) as Rfe. unfold zu64 in Rpc, Rpl, Rpg, Rfe.
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
    pose proof (@ATOP_lo rc) as ALO.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : 0 <= sp <= 2^64) by (destruct ST as (? & ? & _); lia).
    pose proof SHB0 as [GOT SHV]. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.ShadowA.A_SHVAR in GOT, SHV.
    assert (N81 : nshz vA 648 = 81%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace ((vA + 648 - 1) / 8 - vA / 8 + 1) with 81 by (Z.div_mod_to_equations; lia). reflexivity. }
    unfold shz0 in SZV. rewrite N81 in SZV. unfold shadow_of in SZV.
    rewrite N81 in FVS. unfold shadow_of in FVS, FPS. change (Z.of_nat 81) with 81 in FVS.
    assert (HN81 : Z.of_nat (length (repeat (Z_to_bv 8 0) 81)) = 81) by (rewrite repeat_length; reflexivity).
    assert (SV1 : Z.shiftr vA 3 + SHB + 81 <= sp - 16).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SV0 : 0 <= Z.shiftr vA 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (PB47 : mv_prog v + mv_prog_len v <= 2 ^ 47) by (unfold amem_rng, SHB in RP; lia).
    destruct SZP as (r & LAST & SZU). unfold shadow_of in SZU.
    assert (NBv : Z.of_nat (length (shz_bytes (mv_prog v) (mv_prog_len v) r))
                  = (mv_prog v + mv_prog_len v - 1) / 8 - mv_prog v / 8 + 1).
    { unfold shz_bytes, nshz. rewrite length_app, repeat_length. cbn [length].
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    (* r2: the payload shadow's footprint in the same length form *)
    assert (HNS : Z.of_nat (nshz (mv_prog v) (mv_prog_len v)) = Z.of_nat (length (shz_bytes (mv_prog v) (mv_prog_len v) r))).
    { rewrite NBv. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      rewrite Z2Nat.id; [reflexivity|]. Z.div_mod_to_equations. lia. }
    rewrite HNS in FPS. clear HNS.
    assert (SP0 : 0 <= Z.shiftr (mv_prog v) 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SP1 : Z.shiftr (mv_prog v) 3 + SHB + Z.of_nat (length (shz_bytes (mv_prog v) (mv_prog_len v) r)) <= sp - 16).
    { rewrite NBv. unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SVR : (Z.shiftr vA 3 + SHB + 81 <= vA
                   /\ Z.shiftr (mv_prog v) 3 + SHB + Z.of_nat (length (shz_bytes (mv_prog v) (mv_prog_len v) r)) <= vA)
                  \/ (vA + 648 <= Z.shiftr vA 3 + SHB /\ vA + 648 <= Z.shiftr (mv_prog v) 3 + SHB)).
    { rewrite NBv. unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    set (NB := Z.of_nat (length (shz_bytes (mv_prog v) (mv_prog_len v) r))) in *.
    assert (HNB : Z.of_nat (length (shz_bytes (mv_prog v) (mv_prog_len v) r)) = NB) by reflexivity.
    clearbody NB. assert (NBR : id (NB = (mv_prog v + mv_prog_len v - 1) / 8 - mv_prog v / 8 + 1)) by exact NBv. clear NBv.
    set (SV := Z.shiftr vA 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr vA 3 + SHB)) by reflexivity. clearbody SV.
    set (SPB := Z.shiftr (mv_prog v) 3 + SHB) in *. assert (EPB : id (SPB = Z.shiftr (mv_prog v) 3 + SHB)) by reflexivity.
    clearbody SPB.
    pose proof (munch_refl [(vA + 16, vA + 24); (sp - 16, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    unfold A_DSL_U16F.
    (* add sp,-16 ; sd ra,8(sp) ; auipc ; ld GOT ; ld shadow base ; mv a1,a0 ; addi a0,a0,16 ; srl ; add *)
    zstep. carve_frame 16%nat ST. zstep.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    (* lbu shadow(V+16) ; bnez ; addi a2,a1,32 ; srl ; add ; lbu shadow(V+32) ; bnez *)
    vsh vA 16 SV ESV. shz_rd SZV 2. zstep. zstep. if_false.
    zstep. zstep. zstep. vsh vA 32 SV ESV. shz_rd SZV 4. zstep. zstep. if_false.
    (* ld fe ; ld pc ; bgeu pc,fe *)
    zstep. zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT1|GE1]; [destruct (Z.ltb_spec (mv_pc v + 1) (mv_frame_end v)) as [LT2|GE2]|].
    - (* two bytes *)
      brF_f K2. clear K2.
      (* srl ; add ; lbu shadow(V) ; bnez ; lbu shadow(V+16) ; bnez *)
      zstep. zstep. replace (Z.shiftr vA 3 + SHB) with SV by (unfold id in ESV; lia). shz_rd SZV 0. fix0. zstep. zstep. if_false.
      shz_rd SZV 2. zstep. zstep. if_false.
      (* ld prog ; addi pc+1 ; sd pc+1 ; add prog+pc ; srl ; add ; the shadow check *)
      zstep. zstep. zstep. zstep. zstep. zstep.
      pchk (mv_prog v) (mv_prog_len v) (mv_pc v) r LAST SZU EPB SPB NB NBR.
      (* lbu byte 1 ; j ; lbu shadow(V+16) ; bnez ; ld pc+1 ; bgeu (not taken) *)
      all: destruct (nth_error_in payload (mv_pc v) ltac:(lia) ltac:(lia)) as (b1 & NB1 & ZB1).
      all: pose proof (u8ro_read psegs _ (mv_prog v) payload (mv_pc v) b1 (wa (mv_prog v + mv_pc v)) PB NB1 ltac:(lia) eq_refl) as RB1.
      all: zstep; zstep.
      all: shz_rd SZV 2; zstep; zstep; if_false.
      all: zstep; zstep; brF_f K4; clear K4.
      (* srl ; add ; lbu shadow(V) ; bnez ; lbu shadow(V+16) ; bnez *)
      all: zstep; zstep; replace (Z.shiftr vA 3 + SHB) with SV by (unfold id in ESV; lia); shz_rd SZV 0; fix0; zstep; zstep; if_false.
      all: shz_rd SZV 2; zstep; zstep; if_false.
      (* ld prog ; addi pc+2 ; sd ; add prog+pc+1 ; srl ; add ; the shadow check *)
      all: zstep.   (*           (    speed): the 11-15 sentence of six zsteps split up *)
      all: zstep.
      all: zstep.
      all: zstep; zstep; zstep.
      all: pchk (mv_prog v) (mv_prog_len v) (mv_pc v + 1) r LAST SZU EPB SPB NB NBR.
      (* lbu byte 2 ; sll 8 ; j ; or ; ld ra ; addi sp ; ret *)
      all: destruct (nth_error_in payload (mv_pc v + 1) ltac:(lia) ltac:(lia)) as (b2 & NB2 & ZB2).
      all: pose proof (u8ro_read psegs _ (mv_prog v) payload (mv_pc v + 1) b2 (wa (mv_prog v + (mv_pc v + 1))) PB NB2 ltac:(lia) eq_refl) as RB2.
      all: zstep; zstep.   (*           (    speed): the 11-15 sentence of four zsteps split in two *)
      all: zstep; zstep.
      all: zstep; release_frame FR ST sp; zstep; zstep.
      all: apply evtF_done; unfold dsl_u16_postA.
      all: pose proof (bv_unsigned_in_range 8 b1) as R1; pose proof (bv_unsigned_in_range 8 b2) as R2;
             unfold bv_modulus in R1, R2; change (2 ^ Z.of_N 8) with 256 in R1, R2.
      all: replace (Z.lor (Z.shiftl (bv_unsigned b2) 8 mod 18446744073709551616) (bv_unsigned b1)) with (u16_val v payload);
             [| unfold u16_val, u16_fun, obyte;
                replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia);
                replace (mv_pc v + 1 <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia);
                cbn [fst]; rewrite ZB1, ZB2, Z.shiftl_mul_pow2 by lia; change (2 ^ 8) with 256;
                rewrite Z.mod_small by lia; rewrite (lor_bytes (bv_unsigned b1) (bv_unsigned b2)) by lia; lia ].
      all: do 9 eexists; split; [reflexivity|].
      all: split; [exact MU|]; split; [exact WM|]; split; [exact MI|]; split; [| split; [exact PB| split; [exact ST| shfin GOT SHV N81 SZV ESV r LAST SZU EPB]]].
      all: replace (set_pc v (u16_pc v payload)) with (set_pc v (mv_pc v + 2));
             [| f_equal; unfold u16_pc, u16_fun, obyte;
                replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia);
                replace (mv_pc v + 1 <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia);
                cbn [snd]; lia ].
      all: vat_close; exact V.
    - (* one byte *)
      brF_f K2. clear K2.
      zstep. zstep. replace (Z.shiftr vA 3 + SHB) with SV by (unfold id in ESV; lia). shz_rd SZV 0. fix0. zstep. zstep. if_false.
      shz_rd SZV 2. zstep. zstep. if_false.
      zstep. zstep. zstep. zstep. zstep. zstep.
      pchk (mv_prog v) (mv_prog_len v) (mv_pc v) r LAST SZU EPB SPB NB NBR.
      all: destruct (nth_error_in payload (mv_pc v) ltac:(lia) ltac:(lia)) as (b1 & NB1 & ZB1).
      all: pose proof (u8ro_read psegs _ (mv_prog v) payload (mv_pc v) b1 (wa (mv_prog v + mv_pc v)) PB NB1 ltac:(lia) eq_refl) as RB1.
      all: zstep; zstep.
      all: shz_rd SZV 2; zstep; zstep; if_false.
      (* ld pc+1 ; bgeu (taken: the frame ends after one byte) ; li a0,0 ; or ; epilogue *)
      all: zstep; zstep; brF_t K4; clear K4.
      all: zstep; zstep; zstep; release_frame FR ST sp; zstep; zstep.
      all: apply evtF_done; unfold dsl_u16_postA.
      all: pose proof (bv_unsigned_in_range 8 b1) as R1; unfold bv_modulus in R1; change (2 ^ Z.of_N 8) with 256 in R1.
      all: replace (Z.lor 0 (bv_unsigned b1)) with (u16_val v payload);
             [| unfold u16_val, u16_fun, obyte;
                replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia);
                replace (mv_pc v + 1 <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia);
                cbn [fst]; rewrite ZB1, Z.lor_0_l; lia ].
      all: do 9 eexists; split; [reflexivity|].
      all: split; [exact MU|]; split; [exact WM|]; split; [exact MI|]; split; [| split; [exact PB| split; [exact ST| shfin GOT SHV N81 SZV ESV r LAST SZU EPB]]].
      all: replace (set_pc v (u16_pc v payload)) with (set_pc v (mv_pc v + 1));
             [| f_equal; unfold u16_pc, u16_fun, obyte;
                replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia);
                replace (mv_pc v + 1 <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia);
                cbn [snd]; lia ].
      all: vat_close; exact V.
    - (* no byte: li a2,0 ; lbu shadow(V+16) ; bnez ; ld pc ; bgeu (taken) ; li a0,0 ; or ; epilogue *)
      brF_t K2. clear K2.
      zstep. shz_rd SZV 2. zstep. zstep. if_false.
      zstep. zstep. brF_t K3. clear K3.
      zstep. zstep. zstep. release_frame FR ST sp. zstep. zstep.
      apply evtF_done. unfold dsl_u16_postA.
      assert (E0 : (mv_pc v <? mv_frame_end v) = false) by (apply Z.ltb_ge; lia).
      assert (UV0 : u16_val v payload = 0).
      { unfold u16_val, u16_fun, obyte. rewrite E0. cbn zeta iota. rewrite E0. reflexivity. }
      rewrite UV0.
      do 9 eexists. split; [reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [| split; [exact PB| split; [exact ST| shfin GOT SHV N81 SZV ESV r LAST SZU EPB]]].
      replace (set_pc v (u16_pc v payload)) with v.
      2: { unfold u16_pc, u16_fun, obyte. rewrite E0. cbn zeta iota. rewrite E0. cbn [snd]. destruct v; reflexivity. }
      vat_close. exact V.
  Qed.
End U16A.
