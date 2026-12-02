(* reloc14 e26ce8f792623c6ac8cad858dfd0cbf0 *)
(*              (ASan deflateParams, the raw walks, part 4,           ): the stores, ZdPrimeA1's recipe over
   ZdParamsA1's frame and A_drF's configuration-row reads: [apa_setA] + 0x374, s->level = level and the level's
   configuration_table row (max_lazy_match, good_match, nice_match, max_chain_length), on to + 0x44c; [apa_finA] + 0x44c,
   s->strategy = strategy and the return of Z_OK through the epilogue. U: DU/Zd/ZdParamsRawU.dp_set / dp_same. *)
(*                        (                          , the end of           's cfg chain): the r2 port of        
   D17b/DUA/Zd/ZdParamsA4.v (replay 0) to D17b/DUA/Tr2/Zd/ZdParamsA4.v, from           's base relabel/e12x         
   (relabel_a1 + repath_a1), then by hand (     the 11-15 DECIMAL image and shadow addresses by name):
   - apa_setA's premise on the image's shadow (11-15: two decimals) is
     rng RNG (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo), the form of the placed
     Zd/ZdParamsStmtA and of ZdParamsA2.apa_cmpA; the walk computes it to numbers at its start;
   - proof only: the remember line names the configuration table; cfg_shv after each A_dkitF.cfg_shc_* rewrite (its
     RETARGET r1 right side); DJC (the state apart from the table's shadow) states that shadow as computed, no literal. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA DeflPremA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require A_u16.                           (* shz_rd *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_hclearA A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require Import A_drkStmt A_dkitF A_drStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require A_drF ZdParamsA1 ZdParamsA2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_rd H k := A_u16.shz_rd H k.
(*             r2 port: A_dkitF's cfg_shc_* now end in shadow_of AddrA.d_configuration_table + 2 * l; bring it to the
   computed form apa_setA gives the table's shadow fact SZC *)
Local Ltac cfg_shv :=
  unfold shadow_of, SHB;
  let v := eval vm_compute in (Z.shiftr AddrA.d_configuration_table 3 + 2147450880) in
  change (Z.shiftr AddrA.d_configuration_table 3 + 2147450880) with v.

Section Walk.
Context {rc : runConstT}.

(** the level and its configuration_table row.                  , zlib 1.4 image (deflateParams at [a1115]): this
    block is at [a1115] = + 0x394 (1.3.1: + 0x374) and the strategy store at [a1115] = + 0x46c (1.3.1: + 0x44c); the
    instructions are the same *)
Lemma apa_setA : forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (S lvl strategy : Z) (Q : machine_state -> Prop)
    (m : mem) (bs ml pm ma ss msx la pl mc mlz lv st gm nm : word)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x13 x14 x15 x16 x17 x19 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) -> rng RNG S 5968 -> rng RNG (shadow_of S) 746 ->
  rng RNG (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo) ->
  0 < S -> S mod 8 = 0 -> amem_rng S 5968 -> AddrA.img_hi <= S -> mem_inv psegs m ->
  rw_cells psegs m (S + 152) (drA_ms bs ml pm ma ss msx la pl mc mlz lv st gm nm) ->
  ro_cells psegs m (AddrA.d_configuration_table + 16 * lvl) (cfgA_row lvl) ->
  shz0 psegs m S 5968 -> shz0 psegs m AddrA.d_configuration_table 160 -> 0 <= lvl <= 9 ->
  (forall (m' : mem) (z10 z11 z13 z14 : word),
     munch [(S + 152, S + 212)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     rw_cells psegs m' (S + 152)
       (drA_ms bs ml pm ma ss msx la pl (Z_to_bv 64 (cfgA_chain lvl)) (Z_to_bv 64 (cfgA_lazy lvl)) (Z_to_bv 64 lvl) st
               (Z_to_bv 64 (cfgA_good lvl)) (Z_to_bv 64 (cfgA_nice lvl))) ->
     evtF psegs RNG Q
       (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S) z10 z11 (Z_to_bv 64 strategy) z13 z14 x15 x16 x17
                (Z_to_bv 64 (S + 196)) x19 (Z_to_bv 64 2147450880) x21 (Z_to_bv 64 (shadow_of (S + 196)))
                x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 (AddrA.f_deflateParams + 0x46c)) fc None m' (seg_rom psegs))) ->
  evtF psegs RNG Q
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S) x10 (Z_to_bv 64 lvl) (Z_to_bv 64 strategy) x13 x14 x15 x16 x17
             (Z_to_bv 64 (S + 196)) x19 (Z_to_bv 64 2147450880) x21 (Z_to_bv 64 (shadow_of (S + 196)))
             x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 (AddrA.f_deflateParams + 0x394)) fc None m (seg_rom psegs)).
Proof.
  intros RNG F fc S lvl strategy Q m bs ml pm ma ss msx la pl mc mlz lv st gm nm x1 x2 x3 x4 x5 x6 x7 x8 x10 x13 x14 x15
    x16 x17 x19 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 RIMG RS RSS RCS S0 S8 SM SI MI CM CR SZS SZC LVR K.
  unfold drA_ms, cfgA_row in *.
  assert (SR : 0 < S /\ S + 5968 <= 2 ^ 47) by (clear - S0 SM; unfold amem_rng, SHB, HIGHMEM_LO in SM; lia).
  unfold shz0 in SZS, SZC. rewrite (nshz_al S 5968) in SZS by (clear - S0 S8; Z.div_mod_to_equations; lia).
  rewrite (nshz_al AddrA.d_configuration_table 160) in SZC by (vm_compute; try reflexivity; discriminate).
  change (Z.to_nat (5968 / 8)) with 746%nat in SZS. change (Z.to_nat (160 / 8)) with 20%nat in SZC.
  unfold shadow_of in SZS, SZC, RSS, RCS, K |- *. unfold SHB in SZS, SZC, RSS, RCS, K |- *.
  let v := eval vm_compute in (Z.shiftr AddrA.d_configuration_table 3 + 2147450880) in
    change (Z.shiftr AddrA.d_configuration_table 3 + 2147450880) with v in SZC.
  (*             r2 port: the image's shadow range in numbers, as the 11-15 premise had it *)
  let lo := eval vm_compute in (Z.shiftr AddrA.img_lo 3 + 2147450880) in
    change (Z.shiftr AddrA.img_lo 3 + 2147450880) with lo in RCS.
  let hi := eval vm_compute in (Z.shiftr AddrA.img_hi 3 + 2147450880) in
    change (Z.shiftr AddrA.img_hi 3 + 2147450880) with hi in RCS.
  assert (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  assert (HN20 : Z.of_nat (length (repeat (Z_to_bv 8 0) 20)) = 20) by (rewrite repeat_length; reflexivity).
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  assert (SVSB : 2147450880 <= SVS /\ SVS + 746 <= 17594333495296)
    by (unfold id in ESVS; rewrite ESVS, Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (DJS : S + 5968 <= SVS \/ SVS + 746 <= S)
    by (clear - SM SVSB; unfold amem_rng, SHB, HIGHMEM_LO in SM; lia).
  (*             r2 port: the table's 20 shadow bytes, their start computed (the 11-15 text had the two decimals) *)
  let v := eval vm_compute in (Z.shiftr AddrA.d_configuration_table 3 + 2147450880) in
  assert (DJC : S + 5968 <= v \/ v + 20 <= S)
    by (clear - SM; unfold amem_rng, SHB, HIGHMEM_LO in SM; lia).
  assert (E196 : Z.shiftr (S + 196) 3 + 2147450880 = SVS + 24)
    by (unfold id in ESVS; rewrite ESVS; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        clear - S8 S0; Z.div_mod_to_equations; lia).
  rewrite E196 in K |- *.
  pose proof (munch_refl [(S + 152, S + 212)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* lb shadow(S + 196) ; bnez ; sw level *)
  sh_rd SZS 24. zstep. replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false. zstep.
  (* sll a0,a1,4 ; auipc ; add a1 = configuration_table ; add a0,a1,a0 ; add a1,a0,2 ; srl ; add ;
     lb shadow(cfg + 16 lvl + 2) ; bnez *)
  zstep. rewrite (shl4_mul lvl) by lia. zstep. zstep. zstep.
  remember (AddrA.d_configuration_table + 16 * lvl) as cb eqn:Ecb in *. zstep. zstep. zstep.
  rewrite (cfg_shc_d cb lvl 2 Ecb) by lia. cfg_shv. sh_rd SZC (2 * lvl). zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false.
  (* add a3,s1,192 ; srl ; add ; lb shadow(S + 192) ; lhu max_lazy ; bnez ; sw *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 192) 24. sh_rd SZS 24. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. zstep. if_false. zstep.
  (* srl a1,a0,3 ; add ; lb shadow(cfg + 16 lvl) ; bnez *)
  zstep. zstep. rewrite (cfg_shc_0 cb lvl Ecb) by lia. cfg_shv. sh_rd SZC (2 * lvl). zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false.
  (* add a1,s1,204 ; srl ; add ; lb shadow(S + 204) ; lhu good ; bnez ; sw *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 204) 25. sh_rd SZS 25. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. zstep. if_false. zstep.
  (* add a1,a0,4 ; srl ; add ; lb shadow(cfg + 16 lvl + 4) ; bnez *)
  zstep. zstep. zstep. rewrite (cfg_shc_d cb lvl 4 Ecb) by lia. cfg_shv. sh_rd SZC (2 * lvl). zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false.
  (* add a3,s1,208 ; srl ; add ; lb shadow(S + 208) ; lhu nice ; bnez ; sw *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 208) 26. sh_rd SZS 26. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. zstep. if_false. zstep.
  (* add a0,a0,6 ; srl ; add ; lb shadow(cfg + 16 lvl + 6) ; bnez *)
  zstep. zstep. zstep. rewrite (cfg_shc_d cb lvl 6 Ecb) by lia. cfg_shv. sh_rd SZC (2 * lvl). zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false.
  (* add a1,s1,188 ; srl ; add ; lb shadow(S + 188) ; lhu chain ; bnez ; sw *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 188) 23. sh_rd SZS 23. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. zstep. if_false. zstep.
  pose proof (A_drF.cfgA_bounds lvl LVR) as (BG & BL & BN & BC).
  rewrite (zx16_small (cfgA_good lvl)), (zx16_small (cfgA_lazy lvl)), (zx16_small (cfgA_nice lvl)),
    (zx16_small (cfgA_chain lvl)) in CM by lia.
  eapply K; [exact MU | exact WM | exact MI | exact CM].
Qed.

(** + 0x46c (1.4): s->strategy = strategy, then the epilogue with Z_OK *)
Lemma apa_finA : forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo S strategy : Z) (Q : machine_state -> Prop)
    (m : mem) (j : list byte) (bs ml pm ma ss msx la pl mc mlz lv st gm nm : word)
    (x1f x8f x9f x18f x19f x20f x21f x22f x23f x24f x25f : word)
    (x1 x3 x4 x5 x6 x7 x10 x11 x13 x14 x15 x16 x17 x9 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  lo + 96 <= sp -> sp mod 16 = 0 -> sp <= 2 ^ 47 -> HIGHMEM_LO <= sp - 96 ->
  rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) -> rng RNG (sp - 96) 96 -> rng RNG S 5968 -> rng RNG (shadow_of S) 746 ->
  0 < S -> S mod 8 = 0 -> amem_rng S 5968 -> AddrA.img_hi <= S -> (S + 5968 <= lo \/ sp <= S) ->
  stk psegs m lo (sp - 96) -> mem_inv psegs m ->
  ZdParamsA1.apaA_frame sp m j x1f x8f x9f x18f x19f x20f x21f x22f x23f x24f x25f ->
  rw_cells psegs m (S + 152) (drA_ms bs ml pm ma ss msx la pl mc mlz lv st gm nm) ->
  shz0 psegs m S 5968 -> -2 ^ 31 <= strategy < 2 ^ 31 ->
  (forall m' : mem,
     munch [(S + 152, S + 212)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo sp ->
     rw_cells psegs m' (S + 152) (drA_ms bs ml pm ma ss msx la pl mc mlz lv (Z_to_bv 64 strategy) gm nm) ->
     Q (MS (mkR x1f (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8f x9f (Z_to_bv 64 0) x11 (Z_to_bv 64 strategy) x13 x14 x15 x16 x17
               x18f x19f x20f x21f x22f x23f x24f x25f x26 x27 x28 x29 x30 x31) F (ret_pc x1f) fc None m' (seg_rom psegs))) ->
  evtF psegs RNG Q
    (MS (mkR x1 (Z_to_bv 64 (sp - 96)) x3 x4 x5 x6 x7 (Z_to_bv 64 (S + 200)) x9 x10 x11 (Z_to_bv 64 strategy) x13 x14
             x15 x16 x17 x18 x19 (Z_to_bv 64 2147450880) (Z_to_bv 64 (shadow_of (S + 200))) x22 x23 x24 x25
             x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 (AddrA.f_deflateParams + 0x46c)) fc None m (seg_rom psegs)).
Proof.
  intros RNG F fc sp lo S strategy Q m j bs ml pm ma ss msx la pl mc mlz lv st gm nm x1f x8f x9f x18f x19f x20f x21f x22f
    x23f x24f x25f x1 x3 x4 x5 x6 x7 x10 x11 x13 x14 x15 x16 x17 x9 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    LO SP16 SPH SPL RIMG RSTK RS RSS S0 S8 SM SI SA ST MI FR CM SZS STR K.
  unfold drA_ms, ZdParamsA1.apaA_frame in *. unfold HIGHMEM_LO in SPL.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SR : 0 < S /\ S + 5968 <= 2 ^ 47) by (clear - S0 SM; unfold amem_rng, SHB, HIGHMEM_LO in SM; lia).
  unfold shz0 in SZS. rewrite (nshz_al S 5968) in SZS by (clear - S0 S8; Z.div_mod_to_equations; lia).
  change (Z.to_nat (5968 / 8)) with 746%nat in SZS.
  unfold shadow_of in SZS, RSS |- *. unfold SHB in SZS, RSS |- *.
  assert (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  assert (SVSB : 2147450880 <= SVS /\ SVS + 746 <= 17594333495296)
    by (unfold id in ESVS; rewrite ESVS, Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (DJS : S + 5968 <= SVS \/ SVS + 746 <= S)
    by (clear - SM SVSB; unfold amem_rng, SHB, HIGHMEM_LO in SM; lia).
  pose proof (munch_refl [(S + 152, S + 212)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* lb shadow(S + 200) ; bnez ; li a0,0 ; sw strategy ; j epilogue *)
  sh_atx ESVS SVS S (S + 200) 25. sh_rd SZS 25. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false. zstep. zstep. zstep.
  (* the 11 restores ; add sp,96 ; ret *)
  do 12 zstep. release_frame FR ST sp. zstep. apply evtF_done.
  try (match goal with |- context [Z_to_bv 64 (?a + 96)] => replace (a + 96) with sp by lia end).
  eapply K; [exact MU | exact WM | exact MI | exact ST | exact CM].
Qed.

End Walk.
