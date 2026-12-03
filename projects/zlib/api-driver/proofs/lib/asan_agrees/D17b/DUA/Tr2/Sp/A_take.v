(*                          (                   ;              FREE,                  ; api r2          ASAN, pin         ,
   lps         ): D17b/DUA/Tr2/Sp/A_take.v, module OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_take = the r2 port of
           D17b/DUA/Sp/A_take.v (replay 0; dsl_take_specA, the dsl_take site proof), names kept. Base made by       's       
   recipe:           's               (no literal to map, empty log),              (6 From / 2 qualified rewrites: the r2
   ASan vocabulary paths D17b/DUA/Tr2{,/Sp}),              apply           (0 renames: .str.28 is SAME in r2, the "" that
   dsl_take returns past the frame); neither hand row occurs. dsl_take is byte-identical code on the r2 ASan pin (          ).
   My only edits (     speed, no statement touched): in the slice branch, the five-step `all: zstep; ...` sentence is one step
   per sentence, and the two stores (sd (V+16), sd a2,0(s0)) are stepped one goal per sentence (`1: zstep. 2: zstep.`).
   Constants of the statement: AddrA.f_dsl_take, AddrA.d___str__28, VSIZE, the 48 / 64-byte frames. *)
(*           (ASan VM reads, family (a), r2             the footprint form,                      , A_u16f r2's premises
   plus the out slot OA and its shadow byte): dsl_take on the set-16 dsl ASan image, the twin of             's
   dsl_take_spec (its model take_w / take_vmc / take_rem, imported). On ASan dsl_take calls dsl_u16 (A_u16f), checks
   the shadow of V's pc / frame_end / prog and of the out slot OA, and returns ASan's "" (.str.28) past the frame:
   take_ptrA is take_ptr with that address. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import A_u16 ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_flag A_u16f A_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import U_u8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import U_u32. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import H_u16. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import H_take.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition A_DSL_TAKE : Z := AddrA.f_dsl_take.
Definition A_EMPTY_STR : Z := AddrA.d___str__28.     (** the "" dsl_take returns past the frame (.rodata) *)

Definition take_ptrA (v : vmc) (payload : list byte) : Z :=
  let pc1 := u16_pc v payload in
  if pc1 <? mv_frame_end v then mv_prog v + pc1 else A_EMPTY_STR.

(* the shadow address of V's field at literal offset c, in the form shz_rd's read facts name (base + k) *)
Ltac vsh2 x c :=
  let k := eval vm_compute in (c / 8) in
  shr3_lit x c;
  replace (Z.shiftr x 3 + k + SHB) with (Z.shiftr x 3 + SHB + k) by lia.

(* dsl_u16's a1 .. a7 and dsl_take's own a0 .. a6 *)
Definition dsl_take_postA (x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (ra : word) (sp vA OA : Z) (v : vmc) (payload : list byte) (cap lo : Z) (m : word -> option byte)
    : machine_state -> Prop :=
  fun ms' => exists (x1 x11 x12 x13 x14 x15 x16 x17 : word) (m' : word -> option byte),
    ms' = MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (take_ptrA v payload)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(vA + 16, vA + 24); (OA, OA + 8); (sp - 64, sp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ VAT psegs m' vA (take_vmc v payload cap) /\ u8ro psegs m' (mv_prog v) payload /\ stk psegs m' lo sp
    /\ rw_cells psegs m' OA [C8 (Z_to_bv 64 (take_w v payload cap))]
    /\ shbase_ok psegs m' /\ shz0 psegs m' vA VSIZE /\ shz psegs m' (mv_prog v) (mv_prog_len v) /\ shz0 psegs m' OA 8.

Section TakeA.
  Context {rc : runConstT}.

  Lemma dsl_take_specA : forall (RNG : footprint) (sp vA OA : Z) (v : vmc) (payload : list byte) (cap lo : Z) (junk : word) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) payload -> mem_inv psegs m -> u8_pre vA v payload ->
    0 <= cap <= 65535 ->
    rw_cells psegs m OA [C8 junk] -> OA mod 8 = 0 -> (OA + 8 <= vA \/ vA + VSIZE <= OA) -> (OA + 8 <= sp - 64 \/ sp <= OA) ->
    (OA + 8 <= mv_prog v \/ mv_prog v + mv_prog_len v <= OA) ->
    stk psegs m lo sp -> lo + 64 <= sp -> ATOP <= lo ->
    (sp <= vA \/ vA + VSIZE <= sp - 64) -> mv_prog v + mv_prog_len v <= lo -> 0 < mv_prog_len v ->
    shbase_ok psegs m -> shz0 psegs m vA VSIZE -> shz psegs m (mv_prog v) (mv_prog_len v) -> shz0 psegs m OA 8 ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) -> amem_rng OA 8 -> AddrA.img_hi <= vA -> AddrA.img_hi <= OA ->
    (* r2: the footprint, as A_u16f r2's, plus the out slot and its shadow byte *)
    rng RNG lo (sp - lo) -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    rng RNG OA 8 -> rng RNG (shadow_of OA) 1 ->
    evtF psegs RNG (dsl_take_postA x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc x1 sp vA OA v payload cap lo m)
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 cap) (Z_to_bv 64 OA) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_DSL_TAKE) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE CAP OC OAL OSV OSS OSP ST LO LOA SEPV SEPP PLP SHB0 SZV SZP SZO RV RP RO VIM OIM
      FSTK FIMG FV FVS FP FPS FO FOS.
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
    pose proof (wf_pc v WF) as Rpc. pose proof (wf_prog_len v WF) as Rpl. pose proof (wf_prog v WF) as Rpg.
    pose proof (wf_frame_end v WF) as Rfe. unfold zu64 in Rpc, Rpl, Rpg, Rfe.
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB. pose proof (rw_cells_bound _ _ _ _ OC) as OB. cbn [cells_size csize Nat.add] in OB.
    pose proof (@ATOP_lo rc) as ALO.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : 0 <= sp <= 2^64) by (destruct ST as (? & ? & _); lia).
    assert (VB47 : vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB in RV; lia).
    assert (PB47 : mv_prog v + mv_prog_len v <= 2 ^ 47) by (unfold amem_rng, SHB in RP; lia).
    assert (OB47 : OA + 8 <= 2 ^ 47) by (unfold amem_rng, SHB in RO; lia).
    pose proof (munch_refl [(vA + 16, vA + 24); (OA, OA + 8); (sp - 64, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    assert (BAND : forall x, SHB <= x < HIGHMEM_LO -> outside [(vA + 16, vA + 24); (OA, OA + 8); (sp - 64, sp)] x).
    { intros x Hx. cbn [outside]. unfold amem_rng, SHB, HIGHMEM_LO in *. repeat split; try exact I; lia. }
    assert (N81 : nshz vA 648 = 81%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace ((vA + 648 - 1) / 8 - vA / 8 + 1) with 81 by (Z.div_mod_to_equations; lia). reflexivity. }
    assert (N1 : nshz OA 8 = 1%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace ((OA + 8 - 1) / 8 - OA / 8 + 1) with 1 by (Z.div_mod_to_equations; lia). reflexivity. }
    pose proof SHB0 as [GOT SHV]. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ShadowA.A_SHVAR in GOT, SHV.
    (* r2: the shadow footprints in the walk's address form *)
    assert (FVS' : rng RNG (Z.shiftr vA 3 + SHB) 81) by (rewrite N81 in FVS; unfold shadow_of in FVS; exact FVS).
    assert (FOS' : rng RNG (Z.shiftr OA 3 + SHB) 1) by (unfold shadow_of in FOS; exact FOS).
    vat_open V.
    unfold A_DSL_TAKE.
    (* add sp,-48 ; 5 saves ; mv s0,a2 ; mv s2,a1 ; auipc ; ld GOT ; ld s3 = shadow base ; mv s1,a0 ; jal dsl_u16 *)
    zstep. carve_frame 48%nat ST. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) => assert (V1 : VAT psegs mx vA v) by (vat_close; exact V) end. clear V.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      assert (SZV1 : shz0 psegs mx vA 648) by (eapply shz0_munch; [lia| lia| lia| exact BAND| exact SZV| exact MU]);
      assert (SZP1 : shz psegs mx (mv_prog v) (mv_prog_len v)) by (eapply shz_munch; [lia| lia| lia| exact BAND| exact SZP| exact MU]) end.
    call (dsl_u16_specA RNG (sp + -48) vA v payload lo);
      [exact V1| exact PB| exact MI| exact PRE| exact ST| lia| exact LOA| unfold VSIZE; lia| exact SEPP| exact PLP| split; [exact GOT| exact SHV]
      | exact SZV1| exact SZP1| exact RV| exact RP| exact VIM|].
    rename PC into V2. rename PC0 into PB2. rename PC1 into ST2. rename PC2 into SHB2. rename PC3 into SZV2. rename POST into SZP2.
    rename MI0 into MI.
    pose proof (u16_bounds (mv_frame_end v) payload (mv_pc v) PCFE) as [RU PU].
    change (fst (u16_fun (mv_frame_end v) payload (mv_pc v))) with (u16_val v payload) in RU.
    change (snd (u16_fun (mv_frame_end v) payload (mv_pc v))) with (u16_pc v payload) in PU.
    unfold shz0, VSIZE in SZV2. rewrite N81 in SZV2. unfold shadow_of in SZV2.
    vat_open V2.
    (* addi a1,s1,16 ; srl ; add ; lbu shadow(V+16) ; bnez ; addi a2,s1,32 ; srl ; add ; lbu shadow(V+32) ; bnez *)
    zstep. zstep. zstep. vsh2 vA 16. shz_rd SZV2 2. zstep. zstep. if_false.
    zstep. zstep. zstep. vsh2 vA 32. shz_rd SZV2 4. zstep. zstep. if_false.
    (* ld fe ; ld pc1 ; bgeu pc1,fe *)
    zstep. zstep. zstep.
    destruct (Z.ltb_spec (u16_pc v payload) (mv_frame_end v)) as [LT|GE].
    - (* bytes left: the slice *)
      brF_f K1. clear K1.
      (* addi s2,1 ; lui ; addi ; and ; and ; remuw *)
      zstep. zstep. zstep. zstep. zstep. zstep. rewrite take_rem by lia.
      pose proof (Z.mod_pos_bound (u16_val v payload) (cap + 1) ltac:(lia)) as WB.
      (* sub a2 = fe - pc1 ; bltu avail,want *)
      zstep. zstep.
      remember (Z.min ((u16_val v payload) mod (cap + 1)) (mv_frame_end v - u16_pc v payload)) as w eqn:Ew.
      assert (Hw : 0 <= w /\ u16_pc v payload + w <= mv_frame_end v /\ w <= cap) by (subst w; lia).
      assert (TW : take_w v payload cap = w).
      { unfold take_w. replace (u16_pc v payload <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; exact LT).
        exact (eq_sym Ew). }
      assert (TP : take_ptrA v payload = mv_prog v + u16_pc v payload).
      { unfold take_ptrA. replace (u16_pc v payload <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; exact LT). reflexivity. }
      assert (TV : take_vmc v payload cap = set_pc v (u16_pc v payload + w)) by (unfold take_vmc; rewrite TW; reflexivity).
      destruct (Z.ltb_spec (mv_frame_end v - u16_pc v payload) ((u16_val v payload) mod (cap + 1))) as [AW|WA].
      all: [> brF_t K4; clear K4; replace (Z_to_bv 64 (mv_frame_end v - u16_pc v payload)) with (Z_to_bv 64 w) by (f_equal; lia)
           | brF_f K4; clear K4; zstep; replace (Z_to_bv 64 ((u16_val v payload) mod (cap + 1))) with (Z_to_bv 64 w) by (f_equal; lia) ].
      (* srl ; add ; lbu shadow(V) ; bnez ; lbu shadow(V+16) ; bnez *)
      all: zstep; zstep; shz_rd SZV2 0; fix0; zstep; zstep; if_false.
      all: shz_rd SZV2 2; zstep; zstep; if_false.
      (* ld prog ; add prog+pc1 ; add pc1+w ; sd (V+16) ; j (r2       one step per sentence) *)
      all: zstep. all: zstep. all: zstep. 1: zstep. 2: zstep. all: zstep.   (* the store sd (V+16): one goal per sentence *)
      (* srl a1,s0 ; add ; lbu shadow(OA) ; bnez ; sd a2,0(s0) *)
      all: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
             assert (SZOc : u8ro psegs mc (Z.shiftr OA 3 + SHB) (repeat (Z_to_bv 8 0) 1))
               by (pose proof (shz0_munch psegs _ m mc OA 8 ltac:(lia) ltac:(lia) ltac:(lia) BAND SZO MU) as H;
                   unfold shz0 in H; rewrite N1 in H; unfold shadow_of in H; exact H) end.
      all: zstep; zstep; shz_rd SZOc 0; fix0; zstep; zstep; if_false.
      1: zstep. 2: zstep.   (* the store sd a2,0(s0): one goal per sentence (r2     ) *)
      (* ld ra ; ld s0 ; ld s1 ; ld s2 ; ld s3 ; addi sp ; ret *)
      all: zstep; zstep; zstep; zstep; zstep; release_frame FR ST2 sp; zstep; zstep.
      all: apply evtF_done; unfold dsl_take_postA; rewrite TP, TV, TW; unfold VSIZE.
      all: do 9 eexists; split; [reflexivity|].
      all: split; [exact MU|]; split; [exact WM|]; split; [exact MI|].
      all: split; [vat_close; replace (u16_pc v payload + w) with (w + u16_pc v payload) by lia; exact V2|].
      all: split; [exact PB2|]; split; [exact ST2|]; split; [exact OC|].
      all: split; [split; [exact GOT| exact SHV]|].
      all: split; [eapply shz0_munch; [lia| lia| lia| exact BAND| exact SZV| exact MU]|].
      all: split; [eapply shz_munch; [lia| lia| lia| exact BAND| exact SZP| exact MU]|].
      all: eapply shz0_munch; [lia| lia| lia| exact BAND| exact SZO| exact MU].
    - (* past the frame: w = 0, the "" *)
      brF_t K1. clear K1.
      zstep. zstep. zstep.
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
        assert (SZOc : u8ro psegs mc (Z.shiftr OA 3 + SHB) (repeat (Z_to_bv 8 0) 1))
          by (pose proof (shz0_munch psegs _ m mc OA 8 ltac:(lia) ltac:(lia) ltac:(lia) BAND SZO MU) as H;
              unfold shz0 in H; rewrite N1 in H; unfold shadow_of in H; exact H) end.
      zstep. zstep. shz_rd SZOc 0. fix0. zstep. zstep. if_false.
      zstep.
      zstep. zstep. zstep. zstep. zstep. release_frame FR ST2 sp. zstep. zstep.
      assert (TW0 : take_w v payload cap = 0)
        by (unfold take_w; replace (u16_pc v payload <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; exact GE); reflexivity).
      assert (TP0 : take_ptrA v payload = A_EMPTY_STR)
        by (unfold take_ptrA; replace (u16_pc v payload <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; exact GE); reflexivity).
      apply evtF_done. unfold dsl_take_postA. rewrite TP0. unfold take_vmc. rewrite TW0, Z.add_0_r. unfold VSIZE.
      do 9 eexists. split; [reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
      split; [vat_close; exact V2|].
      split; [exact PB2|]. split; [exact ST2|]. split; [exact OC|].
      split; [split; [exact GOT| exact SHV]|].
      split; [eapply shz0_munch; [lia| lia| lia| exact BAND| exact SZV| exact MU]|].
      split; [eapply shz_munch; [lia| lia| lia| exact BAND| exact SZP| exact MU]|].
      eapply shz0_munch; [lia| lia| lia| exact BAND| exact SZO| exact MU].
  Qed.
End TakeA.
